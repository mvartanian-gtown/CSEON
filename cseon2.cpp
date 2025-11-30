#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <climits>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <fcntl.h>
#include <filesystem>
#include <format>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <list>
#include <math.h>
#include <ranges>
#include <regex>
#include <signal.h>
#include <smmintrin.h>
#include <sstream>
#include <streambuf>
#include <string>
#include <string_view>
#include <sys/mman.h>
#include <sys/random.h>
#include <sys/resource.h>
#include <sys/stat.h>
#include <sys/time.h>
#include <sys/types.h>
#include <thread>
#include <time.h>
#include <unistd.h>
#define ZSTD_STATIC_LINKING_ONLY
#include <vector>
#include <wmmintrin.h>
#include <zstd.h>

#include "boost_unordered.hpp"

#define XXH_INLINE_ALL
#define XXH_CPU_LITTLE_ENDIAN 1
#include "xxhash.h"

using namespace std;

const char *BADMAGIC = "CSSEONX";
const char *MAGIC = "CSSEON2";
const char *BLOCKBEG = "BLOCKBG";
const char *BLOCKEND = "BLOCKEN";

const bool DEBUG = false;
// const uint64_t MASK =       0xFF'FFFF'FFFFULL; // 20=40 trailing (LSB) //
// static const uint64_t MASK = 0xFF'FFFF'FFFF'FFFFULL; // 56=28

static const uint64_t REF_K = 20;
static const uint64_t MASK = ( 1ULL << ( 2 * REF_K ) ) - 1;

static const uint64_t REF8 = 13;
static const uint64_t MASK8 = ( 1ULL << ( 2 * REF8 ) ) - 1;
static const size_t TRUNCATE = ( 1ULL << 36 ) / ( 8 * ( MASK8 + 1 ) ); // 64 GB
// 1ff'ffff'ffff
// 1ff'ffff'ffff

static const size_t OP = 0zu;
static const size_t COM = 1;
static const size_t RLE = 2;
static const size_t ASCII = 3;
static const size_t ID = 4;
static const size_t OP_LF = 5;
static const size_t SEQ = 6;
// opcodes must be <=7
static const size_t MATCH = 99; // unused

static const size_t LZ_OP = 7;
static const size_t LZ_IDX = 8;
static const size_t LZ_IDX_LEN = 9;
static const size_t LZ_REF_DELTA = 10;
static const size_t LZ_REF_LEN = 11;
static const size_t LZ_ACGT = 12;
static const size_t LZ_ACGT_LEN = 13;
static const size_t MAX_OP = 13;
static const vector<size_t> LZ_STREAMS
    = { LZ_OP, LZ_IDX, LZ_IDX_LEN, LZ_REF_DELTA, LZ_REF_LEN, LZ_ACGT, LZ_ACGT_LEN };

struct Toc {
    uint64_t uncomp_size = 0;
    uint64_t comp_size = 0;
    uint64_t hash = 0;
};


/*
  8 CSSEON2\0
  8 total uncompressed size
  8 hash

  8 # TOCs
  TOC
    8 uint64_t uncomp_size = 0;
    8 uint64_t comp_size = 0;
    8 uint64_t hash = 0;

  8 BLOCKBEG
  X bbuf
  8 BLOCKEND
  ...
  8 BLOCKBEG
  X bbuf
  8 BLOCKEND
  ...
 */

static double dtime ( const timeval &beg, const timeval &end )
{
    return ( end.tv_sec - beg.tv_sec ) + 1e-6 * ( end.tv_usec - beg.tv_usec );
}

#if 0
static uint64_t complement ( const uint64_t na )
{
    // A 00 -> T 10
    // C 01 -> G 11
    // G 11 -> C 01
    // T 10 -> A 00
    // 10'10'10'10=0xaa
    return na ^ 0xaa'aa'aa'aa'aa'aa'aa'aa;
}
#endif

char complement_char ( const char in )
{
    static bool init = false;
    static char lookup[256];
    if ( !init ) [[unlikely]] {
        memset ( lookup, 0, sizeof ( lookup ) );
        lookup['A'] = 'T';
        lookup['C'] = 'G';
        lookup['G'] = 'C';
        lookup['T'] = 'A';
        lookup['N'] = 'N';
        lookup['a'] = 't';
        lookup['c'] = 'g';
        lookup['g'] = 'c';
        lookup['t'] = 'a';
        lookup['n'] = 'n';
        init = true;
    }

    const char out = lookup[(uint8_t)in];

    if ( out == '\0' ) {
        cerr << format ( "Bogus char {}\n", in );
        abort ();
    }

    return out;
    /*
    // 65    41    A '0b1000001' 00001
    // 67    43    C '0b1000011' 00011
    // 71    47    G '0b1000111' 00111
    // 84    54    T '0b1010100' 10100
    switch ( in ) {
    case 'A': return 'T';
    case 'C': return 'G';
    case 'G': return 'C';
    case 'T': return 'A';
    default: // cerr << format ( "Bogus char {}\n", in );
        return in;
        // abort ();
    }
    */
}

static uint64_t reverse_na ( const uint64_t na )
{
    // TODO: AVX-512 version
    static const unsigned char lookup[] = { 0x00, 0x40, 0x80, 0xc0, 0x10, 0x50, 0x90, 0xd0, 0x20,
        0x60, 0xa0, 0xe0, 0x30, 0x70, 0xb0, 0xf0, 0x04, 0x44, 0x84, 0xc4, 0x14, 0x54, 0x94, 0xd4,
        0x24, 0x64, 0xa4, 0xe4, 0x34, 0x74, 0xb4, 0xf4, 0x08, 0x48, 0x88, 0xc8, 0x18, 0x58, 0x98,
        0xd8, 0x28, 0x68, 0xa8, 0xe8, 0x38, 0x78, 0xb8, 0xf8, 0x0c, 0x4c, 0x8c, 0xcc, 0x1c, 0x5c,
        0x9c, 0xdc, 0x2c, 0x6c, 0xac, 0xec, 0x3c, 0x7c, 0xbc, 0xfc, 0x01, 0x41, 0x81, 0xc1, 0x11,
        0x51, 0x91, 0xd1, 0x21, 0x61, 0xa1, 0xe1, 0x31, 0x71, 0xb1, 0xf1, 0x05, 0x45, 0x85, 0xc5,
        0x15, 0x55, 0x95, 0xd5, 0x25, 0x65, 0xa5, 0xe5, 0x35, 0x75, 0xb5, 0xf5, 0x09, 0x49, 0x89,
        0xc9, 0x19, 0x59, 0x99, 0xd9, 0x29, 0x69, 0xa9, 0xe9, 0x39, 0x79, 0xb9, 0xf9, 0x0d, 0x4d,
        0x8d, 0xcd, 0x1d, 0x5d, 0x9d, 0xdd, 0x2d, 0x6d, 0xad, 0xed, 0x3d, 0x7d, 0xbd, 0xfd, 0x02,
        0x42, 0x82, 0xc2, 0x12, 0x52, 0x92, 0xd2, 0x22, 0x62, 0xa2, 0xe2, 0x32, 0x72, 0xb2, 0xf2,
        0x06, 0x46, 0x86, 0xc6, 0x16, 0x56, 0x96, 0xd6, 0x26, 0x66, 0xa6, 0xe6, 0x36, 0x76, 0xb6,
        0xf6, 0x0a, 0x4a, 0x8a, 0xca, 0x1a, 0x5a, 0x9a, 0xda, 0x2a, 0x6a, 0xaa, 0xea, 0x3a, 0x7a,
        0xba, 0xfa, 0x0e, 0x4e, 0x8e, 0xce, 0x1e, 0x5e, 0x9e, 0xde, 0x2e, 0x6e, 0xae, 0xee, 0x3e,
        0x7e, 0xbe, 0xfe, 0x03, 0x43, 0x83, 0xc3, 0x13, 0x53, 0x93, 0xd3, 0x23, 0x63, 0xa3, 0xe3,
        0x33, 0x73, 0xb3, 0xf3, 0x07, 0x47, 0x87, 0xc7, 0x17, 0x57, 0x97, 0xd7, 0x27, 0x67, 0xa7,
        0xe7, 0x37, 0x77, 0xb7, 0xf7, 0x0b, 0x4b, 0x8b, 0xcb, 0x1b, 0x5b, 0x9b, 0xdb, 0x2b, 0x6b,
        0xab, 0xeb, 0x3b, 0x7b, 0xbb, 0xfb, 0x0f, 0x4f, 0x8f, 0xcf, 0x1f, 0x5f, 0x9f, 0xdf, 0x2f,
        0x6f, 0xaf, 0xef, 0x3f, 0x7f, 0xbf, 0xff };
    /*
        static bool init = false;
        if (!init) [[unlikely]]
        {
            for (int i = 0; i != 256; ++i)
            {
                uint8_t m = 0;
                // 7 6 -> 1 0
                m |= (i >> 6) & 0b00'00'00'11;
                // 5 4 -> 3 2
                m |= (i >> 2) & 0b00'00'11'00;
                // 3 2 -> 5 4
                m |= (i << 2) & 0b00'11'00'00;
                // 1 0 -> 7 6
                m |= (i << 6) & 0b11'00'00'00;
                lookup[i] = m;
            }
            init = true;

            FILE *fout = fopen("reverse", "wb");
            fwrite(&lookup, 1, 256, fout);
            fclose(fout);
        }
    */

    uint64_t r = 0;
    for ( int i = 0; i < 64; i += 8 ) {
        uint8_t l = lookup[( na >> ( 56 - i ) ) & 0xff];
        r |= (uint64_t)l << i;
    }

    return r;
}

bool isACGT ( unsigned char c )
{
    static bool init = false;
    static vector<bool> is ( 256, false );

    if ( !init ) [[unlikely]] {
        is['A'] = true;
        is['C'] = true;
        is['G'] = true;
        is['T'] = true;
        init = true;
    }

    return is[c];
}

bool isACGNT ( unsigned char c )
{
    static bool init = false;
    static uint8_t is[256];

    if ( !init ) [[unlikely]] {
        memset ( &is, 0, 256 );
        is['A'] = true;
        is['C'] = true;
        is['G'] = true;
        is['N'] = true;
        is['T'] = true;
        init = true;
    }

    return is[c];
}


static uint64_t kmerize ( const uint64_t na, const char next )
{
    /* https://theses.hal.science/tel-04186037v1/document
       However, another encoding scheme {A = 0,
       C = 1, G = 3, T = 2} is sometimes
       preferred because it corresponds to the
       2nd and 3rd bits in the ASCII
       representation of nucleotides. and,shift
       A='0b1000001' 00
       C='0b1000011' 01
       T='0b1010100' 10
       G='0b1000111' 11
     */
    const uint64_t nt = ( next & 0b110 ) >> 1;
    const uint64_t ret = na << 2 | nt;

    return ret;
}

#if 0
static uint64_t nt2na ( const string_view &s )
{
    if ( s.size () != 32 ) [[unlikely]] {
        cerr << format ( "nt2na Bad string size: {}={}\n", s, s.size () );
        abort ();
    }

    uint64_t na = 0;
    for ( unsigned int i = 0; i != 32; ++i ) { na = kmerize ( na, s[i] ); }

    return na;
}
#endif

static string natostr ( const uint64_t na )
{
    char buf[32];
    const char *lookup = "ACTG";
    for ( auto i = 0; i != 32; ++i ) {
        auto v = na >> ( ( 31 - i ) * 2 ) & 0b11; // 62
        const char l = lookup[v];
        buf[i] = l;
    }

    return string ( buf, 32 );
}

static string strtona4 ( string &in )
{
    vector<int> lookup ( 256 );

    lookup['A'] = 0;
    lookup['C'] = 1;
    lookup['G'] = 2;
    lookup['N'] = 3;
    lookup['T'] = 4;

    if ( in.size () == 0 ) return in;

    while ( in.size () % 4 != 0 ) // pad with As
        in.push_back ( 'A' );

    // AA = 'A' + 5*0 + 0 = 'A'
    // AC = 'A' + 5*0 + 1 = 'B'
    // AT = 'A' + 5*0 + 4 = 'E'
    // CA = 'A' + 5*1 + 0 = 'F'
    // CC = 'A' + 5*1 + 1 = 'G'
    // CT = 'A' + 5*1 + 4 = 'J'
    // GA = 'A' + 5*2 + 0 = 'K'
    // TT = 'A' + 5*4 + 4 = 'Y'
    string out;
    out.reserve ( in.size () / 2 + 1 );
    for ( size_t i = 0; i < in.size () - 1; i += 2 ) {
        int b = 'A' + lookup[in[i]] * 5 + lookup[in[i + 1]];

        out += (char)b;
    }
    return out;
}

static string strfromna4_2 ( const string &in )
{
    // Uses 256KBof L1D$, which should be too much (typically 32-48KB), but
    // we only actually populate and use 4^4=256 or 5^4=625 cache lines
    // Realistically, only 25 or so cache lines actually hot
    if ( in.size () == 0 ) return in;

    if ( in.size () % 2 != 0 ) {
        cerr << format ( "Bogus na4 length={}\n", in.size () );
        return in;
    }

    static bool init = false;
    static char tbl[65526][4];
    if ( !init ) [[unlikely]] {
        const char *lookup = "ACGNT";
        for ( int i = 0; i != 5; ++i )
            for ( int j = 0; j != 5; ++j )
                for ( int k = 0; k != 5; ++k )
                    for ( int l = 0; l != 5; ++l ) {
                        int b1 = i * 5 + j;
                        b1 += 'A';
                        int b2 = k * 5 + l;
                        b2 += 'A';
                        size_t idx = b1 * 256 + b2;

                        char a = lookup[i];
                        char b = lookup[j];
                        char c = lookup[k];
                        char d = lookup[l];
                        tbl[idx][0] = a;
                        tbl[idx][1] = b;
                        tbl[idx][2] = c;
                        tbl[idx][3] = d;
                    }

        init = true;
    }

    string out ( in.size () * 2, '_' );

    const size_t inlen = in.size ();
    char *pout = out.data ();
    const char *pin = in.data ();
#pragma GCC unroll 4
    for ( size_t i = 0; i != inlen; i += 2 ) {
        const char l1 = *pin;
        ++pin;
        const char l2 = *pin;
        ++pin;

        size_t idx = l1 * 256 + l2;

        *pout = tbl[idx][0];
        ++pout;
        *pout = tbl[idx][1];
        ++pout;
        *pout = tbl[idx][2];
        ++pout;
        *pout = tbl[idx][3];
        ++pout;
    }

    return out;
}

static string strfromna4 ( const string &in )
{
    const char *lookup = "ACGNT";
    if ( in.size () == 0 ) return in;

    static bool init = false;
    static char tbl[256][2];
    if ( !init ) [[unlikely]] {
        size_t idx = 'A';
        for ( int i = 0; i != 5; ++i )
            for ( int j = 0; j != 5; ++j ) {
                char a = lookup[i];
                char b = lookup[j];
                tbl[idx][0] = a;
                tbl[idx][1] = b;
                ++idx;
            }

        init = true;
    }

    if ( in.size () % 2 != 0 ) { cerr << "strfromna4 should be multiple of 2\n"; }

    string out ( in.size () * 2, '_' );

    const size_t inlen = in.size ();
    char *pout = out.data ();
    const char *pin = in.data ();
#pragma GCC unroll 2
    for ( size_t i = 0; i != inlen; ++i ) {
        const char l = *pin;
        ++pin;

        *pout = tbl[(size_t)l][0];
        ++pout;
        *pout = tbl[(size_t)l][1];
        ++pout;
    }

    return out;
}

static uint64_t get_varint ( FILE *fin )
{
    uint8_t op = 0;
    size_t fret = fread ( &op, sizeof ( op ), 1, fin );
    if ( fret != 1 ) {
        perror ( "fread failed" );
        return 0;
    }

    if ( op <= 252 ) return op;
    if ( op == 253 ) {
        uint16_t v = 0;
        fret = fread ( &v, sizeof ( v ), 1, fin );
        if ( fret != 1 ) {
            perror ( "fread failed" );
            return 0;
        }
        return v;
    }
    if ( op == 254 ) {
        uint32_t v = 0;
        fret = fread ( &v, sizeof ( v ), 1, fin );
        if ( fret != 1 ) {
            perror ( "fread failed" );
            return 0;
        }
        return v;
    }
    if ( op == 255 ) {
        uint64_t v = 0;
        fret = fread ( &v, sizeof ( v ), 1, fin );
        if ( fret != 1 ) {
            perror ( "fread failed" );
            return 0;
        }
        return v;
    }

    return 0;
}

static uint64_t get_64bits ( FILE *fin )
{
    uint64_t v = 0;
    size_t fret = fread ( &v, sizeof ( v ), 1, fin );
    if ( fret != 1 ) {
        perror ( "fread failed" );
        return 0;
    }

    return v;
}

static string get_8bytes ( FILE *fin )
{
    char v[8];
    size_t fret = fread ( &v, sizeof ( v ), 1, fin );
    if ( fret != 1 ) {
        perror ( "fread failed" );
        return "";
    }

    return string ( v, 8 );
}

#if 0
static void get_block ( FILE *fin, string &out )
{
    size_t sz = get_varint ( fin );
    out.resize ( sz );

    size_t fret = fread ( out.data (), sz, 1, fin );
    if ( fret != 1 ) {
        perror ( "fread failed" );
        out.clear ();
        return;
    }
}
#endif

static uint64_t parse_varint ( const string &seq, size_t &where )
{
    uint8_t op = seq[where];
    ++where;

    // if ( op == 0 ) cerr << "parse_varint empty op\n";

    if ( op <= 252 ) { return op; }

    uint64_t val = 0;

    if ( op == 253 ) {
        uint16_t v = 0;
        memcpy ( &v, &seq[where], sizeof ( v ) );
        where += 2;
        val = v;
        return val;
    }

    if ( op == 254 ) {
        uint32_t v = 0;
        memcpy ( &v, &seq[where], sizeof ( v ) );
        where += 4;
        val = v;
        return val;
    }

    if ( op != 255 ) cerr << format ( "parse_varint bogus op:{}\n", op );

    uint64_t v = 0;
#if 0
    memcpy ( &v, &seq[where], sizeof ( v ) );
    where += 8;
#endif
    memcpy ( &v, &seq[where], 5 );
    where += 5;

    val = v;

    if ( val == 0 ) cerr << format ( "parse_varint found 0 in large varint: op={}\n", op );
    return val;
}

static void varint2str ( string &out, uint64_t val )
{
    // <=252 = 1
    //   253 = 2
    //   254 = 4
    //   255 = 8

    // if ( val == 0 ) cerr << format ( "varint2str(0)\n" );

    if ( val <= 252 ) {
        uint8_t op = val;
        out += (unsigned char)op;
        return;
    }

    if ( val <= 65535 ) {
        out += (unsigned char)253;
        const uint16_t v = val;
        out.append ( (const char *)&v, sizeof ( v ) );
        return;
    }

    if ( val <= 4294967295 ) {
        out += (unsigned char)254;
        const uint32_t v = val;
        out.append ( (const char *)&v, sizeof ( v ) );
        return;
    }

    if ( val >= ( 1ULL << 40 ) ) {
        cerr << format ( "varint2str warning: Too large val: {}\n", val );
    }
    out += (unsigned char)255;
    const uint64_t v = val;
#if 0
    out.append ( (const char *)&v, sizeof ( v ) );
#endif
    out.append ( (const char *)&v, 5 );
}

static void emit_varint ( FILE *fout, const uint64_t val )
{
    // <=252 = 1
    //   253 = 2
    //   254 = 4
    //   255 = 8
    if ( val <= 252 ) {
        uint8_t op = val;
        size_t fret = fwrite ( &op, sizeof ( op ), 1, fout );
        if ( fret != 1 ) { perror ( "fwrite failed " ); }
        return;
    }

    if ( val <= 65535 ) {
        uint8_t op = 253;
        size_t fret = fwrite ( &op, sizeof ( op ), 1, fout );
        if ( fret != 1 ) { perror ( "fwrite failed " ); }

        uint16_t v = val;
        fret = fwrite ( &v, sizeof ( v ), 1, fout );
        if ( fret != 1 ) { perror ( "fwrite failed " ); }
        return;
    }

    if ( val <= 4294967295ULL ) {
        uint8_t op = 254;
        size_t fret = fwrite ( &op, sizeof ( op ), 1, fout );
        if ( fret != 1 ) { perror ( "fwrite failed " ); }

        uint32_t v = val;
        fret = fwrite ( &v, sizeof ( v ), 1, fout );
        if ( fret != 1 ) { perror ( "fwrite failed " ); }
        return;
    }

    {
        uint8_t op = 255;
        size_t fret = fwrite ( &op, sizeof ( op ), 1, fout );
        if ( fret != 1 ) { perror ( "fwrite failed " ); }

        uint64_t v = val;
        fret = fwrite ( &v, sizeof ( v ), 1, fout );
        if ( fret != 1 ) { perror ( "fwrite failed " ); }
        return;
    }
}

#if 0
static void emit_block ( FILE *fout, const string &out )
{
    emit_varint ( fout, out.size () );
    const size_t fret = fwrite ( out.data (), out.size (), 1, fout );
    if ( fret != 1 ) { perror ( "fwrite failed " ); }
}
#endif

static void emit_8bytes ( FILE *fout, const char *val )
{
    const size_t fret = fwrite ( val, 8, 1, fout );
    if ( fret != 1 ) { perror ( "fwrite failed " ); }
}

static void emit_64bits ( FILE *fout, uint64_t val )
{
    const size_t fret = fwrite ( &val, 8, 1, fout );
    if ( fret != 1 ) { perror ( "fwrite failed " ); }
}


#if 0
static string strtona3 ( const string &in )
{
    vector<int> lookup ( 256 );

    lookup['A'] = 0;
    lookup['C'] = 1;
    lookup['G'] = 2;
    lookup['N'] = 3;
    lookup['T'] = 4;

    string out;
    for ( size_t i = 0; i < in.size () - 2; i += 3 ) {
        int b = lookup[in[i]] * 25 + lookup[in[i + 1]] * 5
            + lookup[in[i + 2]] * 1;

        out += b;
    }

    return out;
}

static string int2bin ( int64_t x ) { return format ( "{:x}", x ); }
#endif

static void *mmap_file ( const string &fname, size_t &sz )
{
    sz = 0;
    if ( !filesystem::exists ( fname ) ) {
        cerr << format ( "File not found: {}\n", fname );
        return NULL;
    }
    sz = filesystem::file_size ( fname );
    const int fin = open ( fname.data (), O_RDONLY, 0 );
    if ( fin == -1 ) {
        perror ( "Couldn't open file" );
        return NULL;
    }

    void *map = mmap ( NULL, sz, PROT_READ, MAP_SHARED, fin, 0 );
    if ( map == MAP_FAILED ) {
        perror ( "Couldn't mmap file" );
        return NULL;
    }

    close ( fin );

    cerr << format ( "Mapped {:12} bytes of {}\n", sz, fname );

    return map;
}

static uint64_t hash_file ( const string &fname )
{
    size_t in_sz = 0;
    const char *infile = (const char *)mmap_file ( fname, in_sz );

    uint64_t hash = XXH3_64bits ( infile, in_sz );
    if ( in_sz == 0 ) hash = 0;

    cerr << format ( "Hash of {}'s {} bytes was {:x}\n", fname, in_sz, hash );
    return hash;
}

static void safe_pread ( const int fd, string &data, const size_t size, const off_t offset )
{
    if ( data.size () < size ) data.resize ( size );

    size_t remain = size;
    size_t off = 0;
    do {
        const ssize_t res = pread ( fd, data.data () + off, remain, offset + off );
        if ( res == -1 ) {
            perror ( "pread failure\n" );
            return;
        }

        remain -= res;
        off += res;
        if ( remain > 0 )
            cerr << format ( "Partial pread of {}:received {}, {} to go\n", size, res, remain );
    } while ( remain > 0 );
}

static void safe_pwrite ( const int fd, const string data, off_t offset )
{
    size_t remain = data.size ();

    do {
        const ssize_t res = pwrite ( fd, data.data (), remain, offset );
        if ( res == -1 ) {
            perror ( "pwrite 1 failure\n" );
            return;
        }

        remain -= res;
        offset += res;
        if ( remain > 0 )
            cerr << format ( "Partial pwrite of {} {}/{}\n", data.size (), res, remain );
    } while ( remain > 0 );
}

int index ( const char *fname )
{
    const size_t truncate = 20;
    srandom ( time ( 0 ) );
    size_t ref_sz = 0;
    const char *ref = (const char *)mmap_file ( fname, ref_sz );
    if ( ref == NULL ) {
        cerr << format ( "Couldn't open {}\n", fname );
        return 1;
    }

    if ( ref_sz <= 32 ) {
        cerr << format ( "Bogus reference size {}\n", ref_sz );
        return 1;
    }

    cerr << format ( "Reference size is {}, mask for k={} is {:x}\n", ref_sz, REF_K, MASK );
    cerr << format ( "Creating flat_map...\n" );
    boost::unordered_flat_map<uint64_t, vector<size_t>> kmers;

    int c = 0;
    size_t ref_idx = 0;
    uint64_t kmer = 0;

    cerr << "Kmerizing...\n";
    for ( ref_idx = 0; ref_idx != REF_K; ++ref_idx ) {
        c = ref[ref_idx];
        kmer = kmerize ( kmer, c );
    }

    while ( ref_idx != ref_sz ) {
        c = ref[ref_idx++];
        kmer = kmerize ( kmer, c );
        kmer &= MASK;

        if ( kmer == 0 ) // AAAAAA
            continue;

        if ( ref_idx % 100'000'000 == 0 ) {
            cerr << format ( "{} kmers, {} unique\n", ref_idx, kmers.size () );
        }

        if ( kmers[kmer].size () > truncate ) continue;

        kmers[kmer].push_back ( ref_idx - REF_K );
    }

    cerr << format ( "{} kmers, {} unique, hash buckets={} hash load={}\n", ref_idx, kmers.size (),
        kmers.bucket_count (), kmers.load_factor () );

    cerr << format ( "Creating huge vector of size {}...\n", ref_sz * 2 );

    vector<uint64_t> hashs ( ref_sz * 2 ); // About 85% uniques, 50% occupancy
    const auto hash_sz = hashs.size ();

    cerr << "hashing\n";

    uint64_t toomanyprobes = 0;
    uint64_t totalprobes = 0;
    uint64_t cnt = 0;

    for ( auto it = kmers.begin (); it != kmers.end (); ++it ) {
        const auto key = it->first;
        const auto val = it->second;

        for ( const auto pos : val ) {
            if ( pos == 0 ) continue;
            const uint64_t hash = XXH3_64bits ( &key, sizeof ( key ) );

            uint64_t probes = 0;
            uint64_t bucket = 0;
            // while ( probes < truncate ) {
            while ( true ) {
                bucket = ( hash + probes ) % hash_sz;
                if ( hashs[bucket] == 0 ) break;
                ++probes;
            }

            if ( probes > truncate ) {
                cerr << format ( "Too many ({}) probes with {}, val={}\n", probes, natostr ( key ),
                    val.size () );
                ++toomanyprobes;
            }

            totalprobes += probes;
            if ( hashs[bucket] == 0 )
                hashs[bucket] = pos;
            else {
                ++toomanyprobes;
                cerr << format ( "Too many ({}) probes with {}, val={}\n", probes, natostr ( key ),
                    val.size () );
            }

            if ( cnt++ % 100'000'000 == 0 ) [[unlikely]] {
                cerr << format ( "cnt={}M kmer='{}' "
                                 "na={:x}\thash={:x}\tbucket={:"
                                 "x}\t"
                                 "totalprobes={} "
                                 "toomanyprobes={}\n",
                    cnt / 1'000'000, natostr ( key ), key, hash, bucket, totalprobes,
                    toomanyprobes );
            }
        }

        ++cnt;
    }

    string outfname = fname;
    outfname += ".hashtbl";

    cerr << "Hashed\n";

    FILE *fout = fopen ( outfname.data (), "wb" );
    if ( fout == NULL ) {
        perror ( "Couldn't create" );
        cerr << "Couldn't create " << outfname << "\n";
        return 1;
    }

    cerr << "Outputting " << hashs.size () << " entries\n";
    size_t fret = fwrite ( hashs.data (), 8 * hashs.size (), 1, fout );
    if ( fret != 1 ) { perror ( "fwrite failed " ); }
    cerr << "Finished writing\n";
    fclose ( fout );

    cerr << "Done, sending kill to self\n";
    kill ( getpid (), SIGKILL );

    return 0;
}

int index8 ( const char *fname )
{
    srandom ( 0 );

    size_t ref_sz = 0;
    const char *ref = (const char *)mmap_file ( fname, ref_sz );
    if ( ref == NULL ) {
        cerr << format ( "Couldn't open {}\n", fname );
        return 1;
    }

    if ( ref_sz <= 32 ) {
        cerr << format ( "Bogus reference size {}\n", ref_sz );
        return 1;
    }

    cerr << format ( "Reference size is {}, mask for k={} is {:x}, truncate is {}\n", ref_sz, REF8,
        MASK8, TRUNCATE );

    vector<vector<size_t>> buckets ( MASK8 + 1, vector<size_t> ( 0 ) );
    for ( auto &b : buckets ) b.reserve ( TRUNCATE * 2 );

    cerr << "Kmerizing...\n";
    size_t ref_idx = 0;
    uint64_t kmer = 0;
    // for ( ref_idx = 0; ref_idx != REF8 + 8; ++ref_idx ) {
    for ( ref_idx = 0; ref_idx < 500; ++ref_idx ) {
        const int c = ref[ref_idx];
        kmer = kmerize ( kmer, c );
    }
    size_t longest = 0;
    while ( ref_idx < ref_sz - 64 ) {
        const int c = ref[ref_idx];
        kmer = kmerize ( kmer, c );
        kmer &= MASK8;

        if ( ref_idx % 100'000'000 == 0 ) { cerr << format ( "{} kmers\n", ref_idx ); }

        buckets[kmer].push_back ( 1 + ref_idx - REF8 );

        // if ( ref_idx > 4730 && ref_idx < 4740 ) cerr << format ( "at {}: {}\n", ref_idx, natostr
        // ( kmer ) );
        if ( buckets[kmer].size () > longest ) {
            longest = buckets[kmer].size ();
            if ( longest % 100000 == 0 )
                cerr << format ( "Longest is {} ({}), len={}\n", kmer, natostr ( kmer ), longest );
        }
        ++ref_idx;
    }

    cerr << "Normalizing...\n";
    int unders = 0, overs = 0;
    for ( auto &b : buckets ) {
        while ( b.size () > TRUNCATE ) {
            const size_t w = random () % TRUNCATE;
            const size_t t = b[b.size () - 1];
            b[b.size () - 1] = b[w];
            b[w] = t;

            b.pop_back ();
            ++overs;
        }

        while ( b.size () < TRUNCATE ) {
            b.push_back ( 0 );
            ++unders;
        }

        if ( b.size () != TRUNCATE ) cerr << format ( "Bad size:{}\n", b.size () );
    }

    cerr << format ( "{} unders, {} overs\n", unders, overs );

    cerr << "Sorting...\n";
    for ( auto &b : buckets ) sort ( b.begin (), b.end () );

    cerr << "\n";
    for ( size_t i = 0; i != 50; ++i ) cerr << format ( "{} ", buckets[12345][i] );
    cerr << "\n";
    for ( size_t i = 0; i != 50; ++i ) cerr << format ( "{} ", buckets[43690][i] );
    cerr << "\n";

    cerr << "Writing\n";
    string outfname = fname;
    outfname += format ( ".hashtbl_{}", REF8 );
    FILE *fout = fopen ( outfname.data (), "wb" );
    if ( fout == NULL ) {
        perror ( "Couldn't create" );
        cerr << "Couldn't create " << outfname << "\n";
        return 1;
    }
    for ( const auto &b : buckets ) {
        const size_t fret = fwrite ( b.data (), 8 * b.size (), 1, fout );
        if ( fret != 1 ) perror ( "fwrite failed" );
    }

    cerr << "Finished writing\n";
    fclose ( fout );
    cerr << "Finished closing\n";
    cerr << "Done\n";
    // cerr << "sending kill to self\n";
    // kill ( getpid (), SIGKILL );

    return 0;
}

static void decompress_lzdict (
    const int thrd_id, const char *refs, const size_t ref_sz, vector<string> &streams )
{
    streams[SEQ].reserve ( 1'000'000 );
    string &out = streams[SEQ];
    size_t lz_acgt_idx = 0;
    size_t lz_idx = 0;
    size_t lz_len_idx = 0;
    size_t lz_ref_delta_idx = 0;
    size_t lz_ref_len_idx = 0;
    size_t lz_acgt_len_idx = 0;
    size_t prev_match = 0;
    ssize_t delta = 0;
    ssize_t len = 0;
    ssize_t strt = 0;

    // cerr << format ( "  #{} decompress_lzdict starting\n", thrd_id );

    for ( const auto op : streams[LZ_OP] ) {
        switch ( op ) {
            // Lit, Ziv, FRCO
        case 'N': out += 'N'; break;
        case 'L':
            len = parse_varint ( streams[LZ_ACGT_LEN], lz_acgt_len_idx );
            if ( lz_acgt_idx > streams[LZ_ACGT].size () )
                cerr << format (
                    "Bad lz_acgt_idx: {} > {}\n", lz_acgt_idx, streams[LZ_ACGT].size () );
            out.append ( &streams[LZ_ACGT][lz_acgt_idx], len );
            lz_acgt_idx += len;
            // out += streams[LZ_ACGT][lz_acgt_idx++];
            break;
        case 'Z':
            delta = parse_varint ( streams[LZ_IDX], lz_idx );
            if ( delta == 0 )
                cerr << format ( "0 delta for LZ {} {}\n", lz_idx, streams[LZ_IDX].size () );

            len = parse_varint ( streams[LZ_IDX_LEN], lz_len_idx );
            strt = out.size () - delta;

            // cerr << format ( "out LZ {}: {} {} (diff={}) bene={:.2f}\n", idx, lz.idx, lz.len,
            // lz_delta, lz.bene );
            // cerr << format ( "in LZ  {}: {} {}\n", out.size (), delta, len );

            if ( strt < 0 || len > 65536 || strt + len > (ssize_t)out.size () ) {
                cerr << format ( "LZ Bogus size: cur={} strt={} delta={} len={}\n", out.size (),
                    strt, delta, len );
                return;
            }
            out.append ( out.data () + strt, len );
            break;
        case 'F':
            delta = parse_varint ( streams[LZ_REF_DELTA], lz_ref_delta_idx );
            if ( delta % 2 ) {
                delta -= 1;
                delta = -delta;
                delta /= 2;
            } else {
                delta /= 2;
            }
            len = parse_varint ( streams[LZ_REF_LEN], lz_ref_len_idx );
            strt = prev_match + delta;

            // cerr << format ( "in REF: delta={} {} prev_match={}\n", delta, len, prev_match );

            if ( len > 65536 || strt < 0 || strt > (ssize_t)ref_sz
                || ( strt + len ) > (ssize_t)ref_sz ) {
                cerr << format ( "  #{}  REF Bogus start: strt={} delta={} len={}\n", thrd_id, strt,
                    delta, len );
                return;
            }

            out.append ( refs + strt, len );
            prev_match = strt;
            break;
        default: cerr << format ( "Unknown op: {}\n", op ); return;
        }
    }

    // cerr << format ( "  #{} decompress_lzdict ending\n", thrd_id );
}


static void decomp_helper ( int thrd_id, int fin, int fout, const char *refs, size_t ref_sz,
    size_t comp_start, size_t comp_end, size_t uncomp_begin, size_t uncomp_end,
    uint64_t uncomp_hash )
{
    //    if ( DEBUG ) [[unlikely]]
    cerr << format ( "\nStarting decomp_helper #{:2} from {} to "
                     "{}, uncomp from {} to {}\n",
        thrd_id, comp_start, comp_end, uncomp_begin, uncomp_end );


    bool check_hash = false;
    if ( getenv ( "CSSEON_NOHASH" ) == NULL ) check_hash = true;
    if ( uncomp_hash == 0 ) {
        cerr << "Hash not set in file, skipping check\n";
        check_hash = false;
    }

    char beg[8];
    if ( pread ( fin, beg, 8, comp_start ) != 8 ) {
        cerr << format ( "couldn't read BLOCKBEG\n" );
        return;
    }
    comp_start += 8;
    if ( memcmp ( beg, BLOCKBEG, 8 ) != 0 ) {
        cerr << format ( "No BLOCKBEG\n" );
        return;
    } else
        cerr << format ( "  #{:2} Found BLOCKBEG\n", thrd_id );

    if ( pread ( fin, beg, 8, comp_end - 8 ) != 8 ) {
        cerr << format ( "couldn't read BLOCKEND\n" );
        return;
    }
    if ( memcmp ( beg, BLOCKEND, 8 ) != 0 ) {
        cerr << format ( "No BLOCKEND\n" );
        return;
    } else
        cerr << format ( "  #{:2} Found BLOCKEND\n", thrd_id );

    vector<string> streams ( MAX_OP + 1 );
    size_t off = comp_start;
    { // to reclaim buf
        string buf;
        for ( size_t s = 0; s != streams.size (); ++s ) {
            uint64_t zsz2 = 0;
            if ( pread ( fin, &zsz2, 8, off ) != 8 ) {
                cerr << format ( "  #{} Couldn't read zsz2 into buffer\n", thrd_id );
                return;
            }
            off += 8;
            // cerr << format ( "zsz2={}\n", zsz2 );

            ssize_t zsize = comp_end - comp_start;
            zsize = zsz2;

            if ( zsize < 8 || zsize > 100'000'000'000 ) {
                cerr << format ( "  #{}  Bogus zsize {:x}\n", thrd_id, zsize );
                return;
            }

            if ( (ssize_t)buf.size () < zsize ) buf.resize ( zsize, '\0' );

            safe_pread ( fin, buf, zsize, off );

            // cerr << format ( "zbuffer size is {}\n", zsize );
            off += zsize;

            unsigned long long uncomp_size = ZSTD_getFrameContentSize ( buf.data (), buf.size () );

            if ( uncomp_size == ZSTD_CONTENTSIZE_UNKNOWN
                || uncomp_size == ZSTD_CONTENTSIZE_ERROR ) {
                cerr << format ( "  #{} Bad zstd size {} {}\n", thrd_id, uncomp_size,
                    ZSTD_getErrorName ( uncomp_size ) );
                return;
            }

            streams[s] = string ( uncomp_size, '\0' );

            zsize = ZSTD_decompress ( streams[s].data (), streams[s].size (), buf.data (), zsize );
            if ( ZSTD_isError ( zsize ) ) {
                cerr << format ( "  #{} zstd error: {}\n", thrd_id, ZSTD_getErrorName ( zsize ) );
                return;
            }

            // cerr << format ( "  #{} Stream {} size is {}\n", thrd_id, s,
            // streams[s].size () );
        }
    }

    // int64_t prev_match = 0;
    if ( streams[SEQ].empty () ) {
        cerr << format ( "  #{:2} Using decompress_lzdict", thrd_id );
        decompress_lzdict ( thrd_id, refs, ref_sz, streams );

        // We're done with the LZ streams now, have SEQ
        for ( const auto &r : LZ_STREAMS ) {
            streams[r].clear ();
            streams[r].shrink_to_fit ();
        }
    } else
        cerr << format ( "  #{:2} Skipping decompress_lzdict\n", thrd_id );

    // Optimal seems to be between 256KB and 4MB
    string out;
    const size_t write_sz = 1'048'576;
    out.reserve ( write_sz + 4096 );

    string hash_buf;
    if ( check_hash ) hash_buf.reserve ( uncomp_end - uncomp_begin + 4096 );

    size_t com_idx = 0, seq_idx = 0, rle_idx = 0, ascii_idx = 0, id_idx = 0,
           op_idx = 0; //, match_idx = 0;

    size_t offset = 0;
    size_t bytes_written = 0;
    while ( op_idx < streams[OP].size () ) [[likely]] {
        const uint8_t opcode = streams[OP][op_idx++];
        const uint8_t op = opcode >> 5;
        size_t num = opcode & 0b000'11111;

        if ( num <= 27 ) {
            num = num;
        } else if ( num == 28 ) {
            num = (uint8_t)streams[OP][op_idx + 0];
            op_idx += 1;
        } else if ( num == 29 ) {
            num = (uint8_t)streams[OP][op_idx + 0] * ( 1ULL << 8 )
                + (uint8_t)streams[OP][op_idx + 1];
            op_idx += 2;
        } else if ( num == 30 ) {
            num = (uint8_t)streams[OP][op_idx + 0] * ( 1ULL << 24 )
                + (uint8_t)streams[OP][op_idx + 1] * ( 1ULL << 16 )
                + (uint8_t)streams[OP][op_idx + 2] * ( 1ULL << 8 )
                + (uint8_t)streams[OP][op_idx + 3];
            op_idx += 4;
        } else if ( num == 31 ) {
            num = (uint8_t)streams[OP][op_idx + 0] * ( 1ULL << 56 )
                + (uint8_t)streams[OP][op_idx + 1] * ( 1ULL << 48 )
                + (uint8_t)streams[OP][op_idx + 2] * ( 1ULL << 40 )
                + (uint8_t)streams[OP][op_idx + 3] * ( 1ULL << 32 )
                + (uint8_t)streams[OP][op_idx + 4] * ( 1ULL << 24 )
                + (uint8_t)streams[OP][op_idx + 5] * ( 1ULL << 16 )
                + (uint8_t)streams[OP][op_idx + 6] * ( 1ULL << 8 )
                + (uint8_t)streams[OP][op_idx + 7] * ( 1ULL << 0 );
            op_idx += 8;
        }

        // cerr << format ( "in op op={} num={}\n", op, num );

        switch ( op ) {
        case OP: cerr << "Can't have OP\n"; return;
        case COM:
            out.push_back ( ' ' );
            out.append ( streams[COM], com_idx, num );
            // out.push_back ( '\n' );
            com_idx += num;
            break;
        case SEQ:
            if ( seq_idx >= streams[SEQ].size () ) [[unlikely]] {
                cerr << format ( "Bad SEQ: {} > {}\n", seq_idx, streams[SEQ].size () );
                return;
            }
            out.append ( streams[SEQ], seq_idx, num );
            seq_idx += num;
            break;
        case RLE:
            // cerr << format ( "RLE {} of {}, rle_idx=\n", num,
            // streams[RLE][rle_idx], rle_idx );
            if ( rle_idx > streams[RLE].size () ) [[unlikely]] {
                cerr << format ( "  #{:2} Bad RLE: {} > {} for {}\n", thrd_id, rle_idx,
                    streams[RLE].size (), num );
                return;
            }
            out.append ( num, (char)streams[RLE][rle_idx] );
            ++rle_idx;
            break;
        case ASCII:
            out.append ( streams[ASCII], ascii_idx, num );
            ascii_idx += num;
            break;
        case ID:
            out.push_back ( '@' );
            if ( id_idx + num > streams[ID].size () ) [[unlikely]] {
                cerr << format (
                    "  #{:2} Bad ID: {} > {} for {}\n", thrd_id, id_idx, streams[ID].size (), num );
                return;
            }
            out.append ( streams[ID], id_idx, num );
            id_idx += num;
            break;

#if 0
        case MATCH: {
            num += 20;
            char type = streams[MATCH][match_idx];
            // [FC]0abc[FC]...
            // cerr << format ( "Match type='{}' len={}\n", type, num );
            // F586c6f7F6435ff4dF-37d1cce5Fd608
            match_idx++;
            string dstr;
            while ( match_idx < streams[MATCH].size () && streams[MATCH][match_idx] != 'F'
                && streams[MATCH][match_idx] != 'C' ) {
                dstr += streams[MATCH][match_idx];
                match_idx++;
            }
            // cerr << format ( "Match delta='{}'\n", dstr );
            int64_t delta = 0;
            stringstream ss;
            ss << hex << dstr;
            ss >> delta;
            // cerr << format ( "Match delta={}\n", delta );
            int64_t loc = prev_match + delta;
            // cerr << format ( "loc={}\n", loc );
            if ( loc + num >= ref_sz ) {
                cerr << format ( "Illegal ref: {} >= {}\n", loc + num, ref_sz );
                return;
            }

            if ( type == 'F' ) {
                out.append ( &refs[loc], num );
                prev_match = loc + num - 1;
            } else if ( type == 'C' ) {
                size_t comp_start = out.size ();
                out.append ( &refs[loc], num );
                size_t comp_end = out.size ();
                for ( size_t i = comp_start; i != comp_end; ++i )
                    out[i] = complement_char ( out[i] );
                prev_match = loc + num - 1;
            } else {
                cerr << format ( "Unsupported type {}\n", type );
            }
            /*
            streams[MATCH] += format ( "{} {:x} ", best_match.type, delta );
            prev_match = best_match.idx + best_match.len - 1; idx +=
            best_match.len;
            */
        } break;
#endif
        case OP_LF: out.push_back ( '\n' ); break;

        default: cerr << format ( "Bogus op {}\n", op ); return;
        }

        // cerr << format ( "out='{}'\n", out );

        if ( out.size () >= write_sz ) [[unlikely]] {
            safe_pwrite ( fout, out, uncomp_begin + offset );
            bytes_written += out.size ();
            offset += out.size ();
            if ( check_hash ) hash_buf += out;
            out.clear ();
        }
    }

    safe_pwrite ( fout, out, uncomp_begin + offset );
    bytes_written += out.size ();
    if ( check_hash ) hash_buf += out;

    if ( bytes_written != ( 1 + uncomp_end - uncomp_begin ) ) {
        cerr << format ( "Wrong number of bytes written ({}). Should be {}\n", bytes_written,
            1 + uncomp_end - uncomp_begin );
    } else
        cerr << format ( "  #{:2} Correct # of bytes written: {}\n", thrd_id, bytes_written );

    if ( check_hash ) {
        uint64_t hash = XXH3_64bits ( hash_buf.data (), hash_buf.size () );

        //        cerr << format ( "  {} uncompressed XXH3 hash is {:x}, ",
        //        thrd_id, hash );
        if ( hash != uncomp_hash ) {
            cerr << format ( "  #{} **** hash mismatch {:x}!=orig {:x}, len={}\n", thrd_id, hash,
                uncomp_hash, hash_buf.size () );
        } else
            cerr << format ( "  #{:2} hash OK: {:x}\n", thrd_id, hash );
    } else
        cerr << "Skipping hash check\n";

    cerr << format ( "  #{:2} decomp_helper finished\n", thrd_id );

    return;
}

static int decompress ( const string &reference, const string &infname )
{
    timeval beg, end;
    gettimeofday ( &beg, NULL );

    size_t ref_sz = 0;
    const char *refs = (const char *)mmap_file ( reference, ref_sz );

    FILE *fin = fopen ( infname.data (), "rb" );
    if ( fin == NULL ) {
        cerr << format ( "Couldn't open {} for reading\n", infname );
        return 1;
    }

    const string goodmagic = string ( MAGIC, 8 );
    const string magic = get_8bytes ( fin );
    if ( magic != goodmagic ) {
        cerr << format ( "Magic failure: {}\n", magic );
        return 1;
    }

    const uint64_t orig_hash = get_64bits ( fin );
    const uint64_t orig_out_sz = get_varint ( fin );

    if ( orig_out_sz > 1ULL << 42 ) {
        cerr << format ( "Warning: large or questionable size: {}\n", orig_out_sz );
    }

    const uint64_t toc_size = get_varint ( fin );

    if ( toc_size == 0 || toc_size > 1000 ) {
        cerr << format ( "Warning questionable toc_size: {}\n", toc_size );
    }

    cerr << format ( "TOC size is {}\n", toc_size );

    vector<Toc> tocs;

    size_t out_sz = 0;
    for ( uint64_t i = 0; i != toc_size; ++i ) {
        Toc ent;
        if ( fread ( &ent, sizeof ( ent ), 1, fin ) != 1 ) {
            perror ( "Couldn't create .decomp.tmp output file" );
            return 1;
        }
        tocs.push_back ( ent );
        cerr << format ( "\tBlock {} uncomp_size={} comp_size={} hash={:x}\n", i, ent.uncomp_size,
            ent.comp_size, ent.hash );
        out_sz += ent.uncomp_size;
    }

    if ( orig_out_sz != out_sz ) {
        cerr << format ( "Orig size {} != {}\n", orig_out_sz, out_sz );
        return 1;
    }

    cerr << format ( "out_sz={}\n", out_sz );

    const string tmpfname = infname + ".decomp.tmp";
    // tmpfname = "/dev/null";

    const int fout = open ( tmpfname.data (), O_CREAT | O_TRUNC | O_RDWR, S_IRUSR | S_IWUSR );
    if ( fout == -1 ) {
        perror ( "Couldn't create .decomp.tmp output file" );
        return 1;
    }

    cerr << "Decompression starting\n";
    vector<thread> threads ( tocs.size () );

    size_t uncomp_begin = 0;
    for ( size_t blk_num = 0; blk_num != tocs.size (); ++blk_num ) {
        auto blk = tocs[blk_num];

        const size_t comp_start = ftell ( fin );
        const size_t comp_end = comp_start + blk.comp_size;
        const size_t uncomp_end = uncomp_begin + blk.uncomp_size - 1;

        cerr << format ( "Data starts at {}\n", ftell ( fin ) );
        cerr << format ( "Starting thread #{:2}\n", blk_num );

        threads[blk_num] = thread ( decomp_helper, blk_num, fileno ( fin ), fout, refs, ref_sz,
            comp_start, comp_end, uncomp_begin, uncomp_end, blk.hash );

        fseek ( fin, blk.comp_size, SEEK_CUR );
        uncomp_begin += blk.uncomp_size;
    }

    cerr << "Waiting...\n";
    for ( int i = threads.size () - 1; i >= 0; --i ) threads[i].join ();

    cerr << "All decompression threads completed.\n";

    cerr << "Closing...\n";
    if ( close ( fout ) != 0 ) perror ( "Close failed" );

    const string outfname = infname + ".decomp";

    if ( getenv ( "CSSEON_NOHASH" ) == NULL && orig_hash != 0 ) {
        const uint64_t final_hash = hash_file ( tmpfname );

        if ( orig_hash != final_hash ) {
            cerr << format (
                "**** Hash mismatch: orig {:x} != decomp {:x}\n", orig_hash, final_hash );
            return 1;
        }
        cerr << format ( "Hash OK, renaming {} to {}...\n", tmpfname, outfname );
    } else
        cerr << format ( "Hash check skipped\n" );

    if ( rename ( tmpfname.data (), outfname.data () ) != 0 ) {
        perror ( "Couldn't rename file" );
        return 1;
    }

    gettimeofday ( &end, NULL );
    const double elaps = dtime ( beg, end );

    struct rusage usage;
    timeval tv_zero;
    tv_zero.tv_sec = 0;
    tv_zero.tv_usec = 0;
    getrusage ( RUSAGE_SELF, &usage );
    const double usertime = dtime ( tv_zero, usage.ru_utime );

    cerr << format ( "Decompression ended, took {:.2f} wall "
                     "seconds ({:.2f} user)\n",
        elaps, usertime );

    return 0;
}


static void outop ( string &ops, const size_t opcode, const size_t num, size_t &num_lits )
{
    if ( num_lits > 0 ) {
        size_t tmp = 0;
        outop ( ops, ASCII, num_lits, tmp );
        num_lits = 0;
    }

    if ( opcode > 7 || num_lits > 4'000'000'000 ) {
        cerr << format ( "Bad op or len opcode={} len={}\n", opcode, num_lits );
        abort ();
    }

    uint8_t op = opcode << 5;

    if ( num == 0 && opcode != COM ) {
        cerr << format ( "num=0 for opcode={}\n", opcode );
        abort ();
    }
    // cerr << format ( "outop op={} num={}\n", opcode, num );
    // 0..27
    // 28 = 1 byte
    // 29 = 2 bytes
    // 30 = 4 bytes
    // 31 = 8 bytes
    if ( num <= 27 ) {
        op |= num;
        ops.push_back ( op );
    } else if ( num <= 255 ) {
        op |= 28;
        ops.push_back ( op );
        ops.push_back ( 0xff & ( num >> 0 ) );
    } else if ( num <= 65535 ) {
        op |= 29;
        ops.push_back ( op );
        ops.push_back ( 0xff & ( num >> 8 ) );
        ops.push_back ( 0xff & ( num >> 0 ) );
    } else if ( num <= 4294967296 ) {
        op |= 30;
        ops.push_back ( op );
        ops.push_back ( 0xff & ( num >> 24 ) );
        ops.push_back ( 0xff & ( num >> 16 ) );
        ops.push_back ( 0xff & ( num >> 8 ) );
        ops.push_back ( 0xff & ( num >> 0 ) );
    } else {
        op |= 31;
        ops.push_back ( op );
        ops.push_back ( 0xff & ( num >> 56 ) );
        ops.push_back ( 0xff & ( num >> 48 ) );
        ops.push_back ( 0xff & ( num >> 40 ) );
        ops.push_back ( 0xff & ( num >> 32 ) );
        ops.push_back ( 0xff & ( num >> 24 ) );
        ops.push_back ( 0xff & ( num >> 16 ) );
        ops.push_back ( 0xff & ( num >> 8 ) );
        ops.push_back ( 0xff & ( num >> 0 ) );
    }
}

struct RefMatch {
    uint64_t idx = 0;
    uint64_t len = 0;
    double bene = 0.0;
    char type = 'X'; // FRCO L
};

RefMatch ref_search_fwd ( const int thrd_id, const char *refs, const size_t refs_size,
    const uint64_t *ref_hash, const size_t ref_hash_sz, const char *in, const uint64_t in_sz,
    const uint64_t idx, const int64_t prev_match )
{
    RefMatch rm;

    //    cerr << format ( "in_sz is {}, refs_size is {}, ref_hash_sz is {}\n",
    //    in_sz, refs_size, ref_hash_sz );
    if ( idx > in_sz - 30 ) return rm;

    uint64_t na = 0;
    for ( auto i = 0; i != REF_K; ++i ) na = kmerize ( na, in[idx + i] );

    //    cerr << format ( "\t{} Fwd Searching for {}...\n", idx, natostr ( na )
    //    );
    const uint64_t namask = na & MASK;
    const uint64_t hash = XXH3_64bits ( &namask, sizeof ( namask ) );
    uint64_t bucket = hash % ( ref_hash_sz / 8 );
    double best_bene = 0.0;
    uint64_t best_idx = 0;
    uint64_t best_len = 0;

    int probes = 0;
    while ( ref_hash[bucket] ) {
        ++probes;
        uint64_t in_idx = idx;
        uint64_t poss_idx = ref_hash[bucket];
        int64_t matchlen = 0;

        while ( in_idx + matchlen < in_sz && poss_idx + matchlen < refs_size
            && refs[poss_idx + matchlen] == in[in_idx + matchlen] ) {
            ++matchlen;
        }

        if ( matchlen >= 14 ) {
            const ssize_t delta = poss_idx - prev_match;
            // double bits = 6 + 1.05 * log2 ( fabs ( delta ) ) + 1.2 * log2 ( matchlen - 17 )
            // + 2.1;

            double bits;
            if ( delta > 0 && delta < 120 )
                bits = 7;
            else if ( delta < 0 && delta > -120 )
                bits = 22;
            else if ( abs ( delta ) < 65536 )
                bits = 22;
            else
                bits = 38;

            bits += 2;                                   // op
            bits += 7;                                   // len, 6.88-7.04
            const double bene = (double)matchlen / bits; // Bases per bit
            if ( bene > best_bene ) {
                best_bene = bene;
                best_idx = poss_idx;
                best_len = matchlen;
            }
        }
        ++bucket;
    }

    // if ( best_len > 10 && best_len < 20 ) cerr << format ( "Warning: Ref short match {}\n",
    // best_len );
    rm.idx = best_idx;
    rm.len = best_len;
    rm.bene = best_bene;
    rm.type = 'F';

    if ( rm.len > 0 )
        if ( DEBUG )
            cerr << format ( "\t #{} idx={} {} fwd match at after {} probes @ {} "
                             "best_len={}, bene={:.2f}\n",
                thrd_id, idx, natostr ( na ), probes, rm.idx, rm.len, rm.bene );

    return rm;
}

RefMatch ref_search_fwd2 ( const int thrd_id, const char *refs, const size_t refs_size,
    const uint64_t *ref_hash, const size_t ref_hash_sz, const char *in, const uint64_t in_sz,
    const uint64_t idx, const int64_t prev_match )
{
    RefMatch rm;

    //    cerr << format ( "in_sz is {}, refs_size is {}, ref_hash_sz is {}\n",
    //    in_sz, refs_size, ref_hash_sz );
    if ( idx > in_sz - 30 ) return rm;

    uint64_t na = 0;
    for ( auto i = 0; i != REF8; ++i ) na = kmerize ( na, in[idx + i] );

    const uint64_t namask = na & MASK8;

    // string now ( &in[idx], 8 );
    //  cerr << format ( "\t{} Fwd2 Searching for {} {} namask={}...\n", idx, now, natostr ( na ),
    //  namask );

    const uint64_t *begin = ref_hash + ( namask * TRUNCATE );
    // cerr << format ( "Begin is {}\n", (size_t)( begin - ref_hash ) );

    double best_bene = 0.0;
    uint64_t best_idx = 0;
    uint64_t best_len = 0;

    //    size_t bail = 500;
    for ( size_t probes = 0; probes != TRUNCATE; ++probes ) {
        if ( probes * sizeof ( size_t ) > ref_hash_sz ) {
            cerr << format ( "Bogus probe: {}\n", probes );
        }

        const size_t poss_idx = begin[probes]; //+ 1;
        // cerr << format ( "poss_idx={}\n", poss_idx );
        if ( poss_idx <= 8 ) continue;
        // cerr << format ( "probe {}: poss_idx={}\n", probes, poss_idx );
        // memcpy ( &poss_idx, begin + probes * sizeof(size_t), 8 );

        if ( poss_idx > refs_size - 32 ) {
            cerr << format ( "#{} Bogus poss_idx: {} > {}\n", thrd_id, poss_idx, refs_size );
            return rm;
        }

#if 0
        // Only look at nearby
        if ( (int)poss_idx < prev_match - 1000 ) continue;
        if ( --bail == 0 ) break;
#endif
        uint64_t in_idx = idx;
        int64_t matchlen = 0;

#if 0
        if ( refs[poss_idx] != in[in_idx] ) {
            cerr << format (
                "Bad index: {} != {} at {}/{}\n", refs[poss_idx], in[in_idx], poss_idx, in_idx );
            cerr << format ( "refs: {} {} {} {}\n", refs[poss_idx], refs[poss_idx + 1],
                refs[poss_idx + 2], refs[poss_idx + 3] );
            cerr << format (
                "in: {} {} {} {}\n", in[in_idx], in[in_idx + 1], in[in_idx + 2], in[in_idx + 3] );
            return rm;
        }
#endif
        while ( ( in_idx + matchlen ) < in_sz && ( poss_idx + matchlen ) < refs_size
            && refs[poss_idx + matchlen] == in[in_idx + matchlen] ) {
            ++matchlen;
        }

#if 0
        if ( matchlen > 0 && (uint64_t)matchlen < REF8 ) {
            string ins ( &in[in_idx], 16 );
            string rs ( &refs[poss_idx], 16 );
            cerr << format ( "Short find {} in_idx={} poss_idx={} in_sz={} refs_size={} {} {}\n",
                matchlen, in_idx, poss_idx, in_sz, refs_size, ins, rs );
        }
#endif

        if ( matchlen >= 8 ) {
            // cerr << format ( "Found {} at {}\n", matchlen, poss_idx );
            const ssize_t delta = poss_idx - prev_match;
            // double bits = 6 + 1.05 * log2 ( fabs ( delta ) ) + 1.2 * log2 ( matchlen - 17 )
            // + 2.1;

            double bits;
            if ( delta > 0 && delta < 120 )
                bits = 7;
            else if ( delta < 0 && delta > -120 )
                bits = 22;
            else if ( abs ( delta ) < 65536 )
                bits = 22;
            else
                bits = 38;

            bits += 2; // op
            bits += 7; // len

            const double bene = (double)matchlen / bits; // Bases per bit

            if ( bene > best_bene ) {
                best_bene = bene;
                best_idx = poss_idx;
                best_len = matchlen;
            }
        }
    }

    // if ( best_len > 10 && best_len < 20 ) cerr << format ( "Warning: Ref short match {}\n",
    // best_len );
    rm.idx = best_idx;
    rm.len = best_len;
    rm.bene = best_bene;
    rm.type = 'F';

    return rm;
}

void compress_lzdict ( const int thrd_id, const char *refs, const size_t ref_sz,
    const uint64_t *ref_hash, const size_t ref_hash_sz, vector<string> &streams )
{
    const string &seq = streams[SEQ];

    const size_t BUCKETS = MASK8 + 1;
    const size_t MAX_CHAIN = TRUNCATE / 4;

    cerr << format ( "  #{:2} lzdict seq is {}, window approx {}, {} buckets, chain is {}\n",
        thrd_id, seq.size (), BUCKETS * MAX_CHAIN, BUCKETS, MAX_CHAIN );
    vector<size_t> htable ( BUCKETS * MAX_CHAIN );
    // array<array<size_t>> htable ( BUCKETS, array<size_t> ( MAX_CHAIN ) );
    vector<size_t> roll ( BUCKETS );

    // auto htable=new size_t[BUCKETS][MAX_CHAIN]();
    // vector <size_t> buf(BUCKETS*MAX_CHAIN);
    // auto htable = mdspan ( buf.data (), BUCKETS, MAX_CHAIN );
    cerr << format ( "  #{:2} htables allocated {} slots ({} MB)\n", thrd_id, htable.size (),
        sizeof ( size_t ) * htable.size () / ( 1024 * 1024 ) );

    size_t idx = 0;
    size_t last_hash = 0;
    size_t prev_match = 0;
    size_t pending_acgt = 0;
    while ( idx < seq.size () ) [[likely]] {
        if ( idx % 100'000'000 == 0 ) {
            cerr << format ( "  #{:2} compress_lzdict() {}/{} ({:2.2f}%)\n", thrd_id, idx,
                seq.size (), 100.0 * idx / seq.size () );
        }

        if ( seq[idx] == 'N' ) {
            if ( pending_acgt ) {
                streams[LZ_OP] += 'L';
                varint2str ( streams[LZ_ACGT_LEN], pending_acgt );
                pending_acgt = 0;
            }
            streams[LZ_OP] += 'N';
            ++idx;
            continue;
        }

        RefMatch lz;
        RefMatch rf = ref_search_fwd2 ( thrd_id, refs, ref_sz, ref_hash, ref_hash_sz, seq.data (),
            seq.size (), idx, prev_match );

        while ( last_hash + REF8 + 1 < idx ) [[likely]] {
            uint64_t na = 0;
            for ( auto i = 0; i != REF8; ++i ) na = kmerize ( na, seq[last_hash + i] );
            const uint64_t hash = XXH3_64bits ( &na, sizeof ( na ) );
            const uint64_t bucket = hash % BUCKETS;

            const size_t r = roll[bucket];
            // htable[bucket][r] = last_hash;
            htable[bucket * MAX_CHAIN + r] = last_hash;
            roll[bucket] = ( r + 1 ) % MAX_CHAIN;

            ++last_hash;
        }

        if ( idx < seq.size () - REF8 ) [[likely]] {
            uint64_t na = 0;
            for ( auto i = 0; i != REF8; ++i ) na = kmerize ( na, seq[idx + i] );
            const uint64_t hash = XXH3_64bits ( &na, sizeof ( na ) );
            const uint64_t bucket = hash % BUCKETS;

            for ( auto i = 0; i != MAX_CHAIN; ++i ) {
                const size_t w = ( bucket * MAX_CHAIN ) + i;
                if ( w > htable.size () ) {
                    cerr << format ( "Out of range: {} {} {}\n", w, bucket, i );
                }
                const size_t poss = htable[w];
                if ( poss == 0 ) continue;

                if ( poss >= last_hash ) {
                    cerr << format ( "poss {} >= last_hash {}\n", poss, last_hash );
                    return;
                }

                size_t poss_len = 0;

                while ( poss + poss_len < last_hash && seq[poss + poss_len] == seq[idx + poss_len] )
                    ++poss_len;

                if ( poss_len >= 8 && poss > ( idx - 16 ) )
                    cerr << format ( "Close LZ find: {} {}\n", poss, idx );

                // cerr << format ( "At {}, Possible hit at {}, len={}\n", idx,
                // poss, poss_len );

                // const double bits = 6 + 1.05 * log2 ( fabs ( idx - poss ) ) + 1.2 * log2 (
                // poss_len - 7 ) + 2.1;
                double bits = 2 + 7;
                if ( idx - poss < 250 )
                    bits += 7;
                else if ( idx - poss < 65000 )
                    bits += 24;
                else
                    bits += 40;
                const double bene = poss_len / bits; // Bases per bit

                if ( bene > lz.bene ) {
                    lz.idx = poss;
                    lz.len = poss_len;
                    lz.bene = bene;
                    lz.type = 'Z';
                }
            }

            if ( lz.bene > 0 && DEBUG )
                cerr << format ( "  best lz match at {}, len={}\n", lz.idx, lz.len );
        }

        if ( lz.bene > 0 || rf.bene > 0 )
            if ( DEBUG ) //|| rf.bene >= 0.5 )
                cerr << format ( "At {}, best lz bene is {:.2f} (len={:2}), ref bene "
                                 "is {:.2f} (len={:2})\n",
                    idx, lz.bene, lz.len, rf.bene, rf.len );

        /*
            0.5=621
            0.6=619
            0.7=616
            0.8=615
            0.9=621
        */
        if ( lz.bene >= 0.8 || rf.bene >= 0.8 ) {
            if ( lz.bene > rf.bene ) {
                if ( lz.len < 8 ) cerr << format ( "Warning: lz short match {}\n", lz.len );
                if ( pending_acgt ) {
                    streams[LZ_OP] += 'L';
                    varint2str ( streams[LZ_ACGT_LEN], pending_acgt );
                    pending_acgt = 0;
                }
                streams[LZ_OP] += lz.type;
                const size_t lz_delta = idx - lz.idx;
                if ( lz_delta < 16 ) {
                    cerr << format ( "Small LZ delta {}\n", lz_delta );
                    return;
                }
                varint2str ( streams[LZ_IDX], lz_delta );
                varint2str ( streams[LZ_IDX_LEN], lz.len );

                idx += lz.len;
                if ( DEBUG )
                    // cerr << format ( "out LZ {}: {} {} (diff={}) bene={:.2f}\n", idx, lz.idx,
                    // lz.len, lz_delta, lz.bene );
                    cerr << format ( "out LZ {} {} {}\n", idx, lz_delta, lz.len );
            } else {
                if ( pending_acgt ) {
                    streams[LZ_OP] += 'L';
                    varint2str ( streams[LZ_ACGT_LEN], pending_acgt );
                    pending_acgt = 0;
                }
                streams[LZ_OP] += rf.type;
                ssize_t delta = (ssize_t)rf.idx - (ssize_t)prev_match;
                if ( delta < 0 ) {
                    delta = llabs ( delta );
                    delta *= 2;
                    delta += 1;
                } else {
                    delta *= 2;
                }

                //                if (delta==0) cerr << format("Zero REF delta\n");

                varint2str ( streams[LZ_REF_DELTA], delta );
                varint2str ( streams[LZ_REF_LEN], rf.len );

                if ( rf.len < 8 ) {
                    cerr << format (
                        "Warning: Short ({}) reference short match at {} (delta={:9}), ", rf.len,
                        rf.idx, delta );
                    const string sub ( &refs[rf.idx], rf.len );
                    cerr << format ( " ref was {}\n", sub );
                    cerr << format ( "\tlz.bene={:.2f} rf.bene={:.2f}\n", lz.bene, rf.bene );
                }

                if ( DEBUG )
                    cerr << format ( "out REF: {} {} (delta={}) bene={:.2f} prev_match={}\n",
                        rf.idx, rf.len, delta, rf.bene, prev_match );

                prev_match = rf.idx;
                idx += rf.len;
            }
        } else {
            streams[LZ_ACGT] += seq[idx];
            ++pending_acgt;
            ++idx;
        }
    }
    if ( pending_acgt ) {
        streams[LZ_OP] += 'L';
        varint2str ( streams[LZ_ACGT_LEN], pending_acgt );
        pending_acgt = 0;
    }

    cerr << format ( "  #{:2} compress_lzdict() compressed {} bytes\n", thrd_id, idx );

    cerr << format ( "  #{:2} Verifying compress_lzdict()...\n", thrd_id );
    const string orig_seq ( streams[SEQ] );
    streams[SEQ].clear ();

    const uint64_t orig_hash = XXH3_64bits ( orig_seq.data (), orig_seq.size () );

    decompress_lzdict ( thrd_id, refs, ref_sz, streams );

    const string new_seq ( streams[SEQ] );
    // streams[SEQ].clear ();

    const uint64_t new_hash = XXH3_64bits ( new_seq.data (), new_seq.size () );

    if ( orig_seq.size () != new_seq.size () ) {
        cerr << format (
            "  #{:2} **** Size mismatch: {} != {}\n", thrd_id, orig_seq.size (), new_seq.size () );
        return;
    }

    if ( orig_hash != new_hash ) {
        cerr << format (
            "    #{:2} **** lzcompress mismatch {:x}!={:x}\n", thrd_id, orig_hash, new_hash );
        return;
    }
    cerr << format ( "  #{:2} lzcompress hash OK {:x}=={:x}\n", thrd_id, orig_hash, new_hash );
}

static void compress_helper ( const int thrd_id, const char *in, const char *refs,
    const size_t ref_sz, const uint64_t *ref_hash, const size_t ref_hash_sz, const size_t start,
    const size_t end, string &out, Toc &toc )
{
    int clevel = ZSTD_maxCLevel ();
    const char *CSSEON_LEVEL = "CSSEON_LEVEL";
    if ( getenv ( CSSEON_LEVEL ) != NULL ) { clevel = atoi ( getenv ( CSSEON_LEVEL ) ); }

    //    cerr << format ( "zstd version is {}, compression level={}\n",
    //    ZSTD_versionString (), clevel );

    size_t idx = start;
    size_t blk_end = end + 1;

    cerr << format ( "    Started compression thread #{:2} from {:12} to {:12} (size={})\n",
        thrd_id, start, end, end - start + 1 );

    toc.comp_size = 0;
    toc.hash = 0;
    if ( getenv ( "CSSEON_NOHASH" ) == NULL ) {
        toc.hash = XXH3_64bits ( in + start, end - start + 1 );
        cerr << format ( "  #{:2} uncompressed XXH3 hash is {:16x} len={}\n", thrd_id, toc.hash,
            end - start + 1 );
    }

    vector<string> streams ( MAX_OP + 1 );
    for ( auto &s : streams ) s.reserve ( ( end - start ) / 8 );

    size_t num_lits = 0;
    string acgts;
    acgts.reserve ( 5000 );

    while ( idx < blk_end ) [[likely]] {
        { // LF
            if ( in[idx] == '\n' ) {
                outop ( streams[OP], OP_LF, 1, num_lits ); // length doesn't matter
                ++idx;
                continue;
            }
        }

        { // RLE
            uint64_t rep_len = 0;
            const char rep_base = in[idx];
            while ( idx + rep_len < blk_end && in[idx + rep_len] == rep_base ) { ++rep_len; }

            if ( rep_len > 8 ) {
                outop ( streams[OP], RLE, rep_len, num_lits );
                streams[RLE] += rep_base;
                idx += rep_len;

                //                if ( rep_base != '?' )
                //                    cerr << format ( "RLE {} of {}\n",
                //                    rep_len, rep_base );

                continue;
            }
        }

        {
            if ( idx < blk_end - 4 && in[idx] == '@' ) {
                ++idx; // skip @
                size_t idlen = 0;
                while ( idx < blk_end && in[idx] != ' ' && in[idx] != '\n' ) {
                    streams[ID] += in[idx];
                    ++idlen;
                    ++idx;
                }
                outop ( streams[OP], ID, idlen, num_lits );

                if ( idx < blk_end && in[idx] == ' ' ) {
                    ++idx; // skip space
                    idlen = 0;
                    while ( idx < blk_end && in[idx] != '\n' ) {
                        streams[COM] += in[idx];
                        ++idlen;
                        ++idx;
                    }

                    outop ( streams[OP], COM, idlen, num_lits );
                }
            }
        }

        if ( idx < ( blk_end - 8 ) && isACGNT ( in[idx] ) && isACGNT ( in[idx + 4] )
            && isACGNT ( in[idx + 7] ) ) {
            while ( idx < blk_end && isACGNT ( in[idx] ) ) {
                acgts += in[idx];
                ++idx;
            } // while isACGNT

            if ( !acgts.empty () ) {
                outop ( streams[OP], SEQ, acgts.size (), num_lits );
                streams[SEQ] += acgts;
                acgts.clear ();
            }
        } // if ACGNT

        { // Other
            if ( idx < blk_end && in[idx] != '\n' ) {
                num_lits++;
                streams[ASCII] += in[idx];
                ++idx;
            }
        }
    } // idx < blk_end

    if ( idx != blk_end )
        cerr << format ( "Compressed too far: idx={} blk_end={}, last={} {} {}\n", idx, blk_end,
            in[idx - 2], in[idx - 1], in[idx] );

    cerr << format (
        "  #{:2} Compressing from {:12} to {:12} = {} bytes\n", thrd_id, start, idx, idx - start );

    if ( num_lits ) {
        size_t tmp = 0;
        outop ( streams[OP], ASCII, num_lits, tmp );
    }

    if ( streams[0].empty () ) {
        cerr << "No ops\n";

        return;
    }
    cerr << format ( "  #{:2} First stage compression, seq={}\n", thrd_id, streams[SEQ].size () );

    compress_lzdict ( thrd_id, refs, ref_sz, ref_hash, ref_hash_sz, streams );
#if 0
    streams[LZ_ACGT] = strtona4 ( streams[LZ_ACGT] );
    // streams[SEQ] = strtona3 ( streams[SEQ] );
#endif

    size_t maxbuf = 0;
    for ( const auto &s : streams ) { maxbuf = max ( maxbuf, s.size () ); }

    string buf ( ZSTD_compressBound ( maxbuf ), '\0' );

    vector<string> cstreams ( MAX_OP + 1 );

    int snum = 0;
    for ( auto &s : streams ) {
        string desc;
        bool use_hex = false;
        switch ( snum ) {
        case OP:
            desc = "OP";
            use_hex = true;
            break;
        case COM: desc = "COM"; break;
        case SEQ: desc = "SEQ"; break;
        case RLE: desc = "RLE"; break;
        case ASCII: desc = "ASCII"; break;
        case ID: desc = "ID"; break;
        case MATCH: desc = "MATCH"; break;
        case OP_LF: desc = "OP_LF"; break;
        case LZ_OP: desc = "LZ_OP"; break;
        case LZ_IDX:
            desc = "LZ_IDX";
            use_hex = true;
            break;
        case LZ_IDX_LEN:
            desc = "LZ_IDX_LEN";
            use_hex = true;
            break;
        case LZ_REF_DELTA:
            desc = "LZ_REF_DELTA";
            use_hex = true;
            break;
        case LZ_REF_LEN:
            desc = "LZ_REF_LEN";
            use_hex = true;
            break;
        case LZ_ACGT: desc = "LZ_ACGT"; break;
        case LZ_ACGT_LEN:
            desc = "LZ_ACGT_LEN";
            use_hex = true;
            break;
        default: desc = "UNKNOWN"; use_hex = false;
        }

        int stream_level = clevel;
        switch ( snum ) {
        case OP:
            if ( clevel < 13 ) stream_level = 1;
            break;
        case COM:
            if ( clevel < 6 ) stream_level = 1;
            stream_level = 20;
            break;
        case SEQ:
            if ( clevel < 15 ) stream_level += 1;
            if ( clevel < 9 ) stream_level = 2;
            break;
        case RLE: stream_level = 9; break;
        case ASCII: stream_level = 1; break;
        case ID:
            if ( clevel < 13 ) stream_level = 3;
            stream_level = 18;
            break;
        case MATCH: stream_level -= 1; break;
        case LZ_IDX_LEN: stream_level = 22; break;
        case LZ_REF_LEN: stream_level = 1; break;
        case LZ_ACGT_LEN: stream_level = 1; break;
        }
        stream_level = max ( stream_level, 1 );
        stream_level = min ( stream_level, ZSTD_maxCLevel () );

        const size_t zsize
            = ZSTD_compress ( buf.data (), buf.size (), s.data (), s.size (), stream_level );
        if ( ZSTD_isError ( zsize ) ) {
            cerr << format ( "zstd error {}\n", ZSTD_getErrorName ( zsize ) );
            return;
        }

        cstreams[snum] = string ( buf.data (), zsize );

        if ( use_hex ) {
            cerr << format ( "  #{:2} stream#{} {}:\t ", thrd_id, snum, desc );
            for ( size_t i = 0; i != s.size (); ++i ) {
                cerr << format ( "{:x} ", (uint8_t)s[i] );
                if ( i > 30 ) break;
            }
            cerr << "\n";
        } else {
            cerr << format ( "  #{:2} stream#{} {}:\t {:.100s}\n", thrd_id, snum, desc, s );
        }
        cerr << format ( "    #{:2} {}\tcompressed: {:10} in {:10} ({:.2f}) out @ level {}\n",
            thrd_id, desc, s.size (), zsize, (float)zsize / (float)s.size (), stream_level );

        s.clear ();
        s.shrink_to_fit ();

        ++snum;
    }

    if ( cstreams.size () != streams.size () ) {
        cerr << format ( "stream size mismatch {}!={}\n", cstreams.size (), streams.size () );
        return;
    }

    streams.clear ();

    size_t lz_total = 0;
    for ( const auto &r : LZ_STREAMS ) { lz_total += cstreams[r].size (); }

    cerr << format ( "  #{:2} compressed SEQ size is   {:9}\n      compressed LZ_* sizes is {:9}\n",
        thrd_id, cstreams[SEQ].size (), lz_total );

    if ( cstreams[SEQ].size () >= lz_total ) {
        cerr << format ( "  #{:2}          Using LZ\n", thrd_id );
        // cstreams[SEQ].clear ();
        cstreams[SEQ] = cstreams[OP_LF];
    } else {
        cerr << format ( "  #{:2}          Using SEQ\n", thrd_id );
        for ( const auto &r : LZ_STREAMS ) {
            // cstreams[r].clear ();
            cstreams[r] = cstreams[OP_LF];
        }
    }

    out.reserve ( ( end - start ) / 10 );
    out.append ( BLOCKBEG, 8 );
    for ( size_t i = 0; i != cstreams.size (); ++i ) {
        const size_t zsize = cstreams[i].size ();
        const string zsz ( (const char *)&zsize, 8 );
        if ( DEBUG ) cerr << format ( "       Appending {} bytes\n", zsize );
        out.append ( zsz );
        out.append ( cstreams[i] );
        cstreams[i].clear ();
        cstreams[i].shrink_to_fit ();
    }
    out.append ( BLOCKEND, 8 );

    toc.comp_size = out.size ();

    cerr << format ( "  #{:2} Compression thread done,  comp_size={}\n", thrd_id, toc.comp_size );
    return;
}

static int compress ( const string &reference, const string &fname )
{
    timeval beg, end;
    gettimeofday ( &beg, NULL );
    size_t in_sz = 0, ref_sz = 0, ref_hash_sz = 0;
    char *refs = (char *)mmap_file ( reference, ref_sz );
    const string hashtbl = format ( "{}.hashtbl_{}", reference, REF8 );
    uint64_t *ref_hash = (uint64_t *)mmap_file ( hashtbl, ref_hash_sz );
    char *in = (char *)mmap_file ( fname, in_sz );

    madvise ( (void *)in, in_sz, MADV_SEQUENTIAL );
    madvise ( (void *)refs, ref_sz, MADV_RANDOM );
    madvise ( (void *)ref_hash, ref_hash_sz, MADV_RANDOM );

    // const uint64_t hash = hash_file ( fname );

    uint64_t hash = 0;

    if ( getenv ( "CSSEON_NOHASH" ) == NULL ) {
        hash = XXH3_64bits ( in, in_sz );
        cerr << format ( "Hash of {}'s {} bytes was {:x}\n", fname, in_sz, hash );
    } else
        cerr << "CSSEON_NOHASH set, skipping hash\n";

    // ops, lits, offs, lens
    FILE *fout = fopen ( ( fname + ".cseon.tmp" ).data (), "wb" );
    emit_8bytes ( fout, BADMAGIC );
    emit_64bits ( fout, hash );
    emit_varint ( fout, in_sz );

    int num_threads = 4;
    if ( getenv ( "CSSEON_THREADS" ) != NULL ) {
        num_threads = atoi ( getenv ( "CSSEON_THREADS" ) );
        cerr << format ( "Using {} threads from $CSSEON_THREADS\n", num_threads );
    } else
        cerr << format ( "Using {} threads\n", num_threads );

    size_t blk_size = 50'000'000;
    // size_t blk_size = 500'000'000;
    if ( in_sz > num_threads * blk_size )
        blk_size = ( in_sz + num_threads ) / num_threads;
    else
        blk_size = in_sz;

    size_t remain = in_sz;
    vector<Toc> tocs;
    while ( remain > 0 ) {
        auto sz = min ( blk_size, remain );
        remain -= sz;
        Toc ent;
        ent.uncomp_size = sz;
        cerr << format (
            "\tBlock #{:2} size is {:12}, remaining is {:12}\n", tocs.size (), sz, remain );
        tocs.push_back ( ent );
    }

    num_threads = tocs.size ();

    vector<thread> threads ( tocs.size () );
    size_t toc_size = tocs.size ();
    emit_varint ( fout, toc_size );
    cerr << "Compression starting\n";

    size_t idx = 0;
    vector<string> outs ( tocs.size () );
    int thrd_id = 0;
    for ( auto &blk : tocs ) {
        const size_t start = idx;
        const size_t end = idx + blk.uncomp_size - 1;
        idx += blk.uncomp_size;
        cerr << format ( "    Starting block #{:2} @ {}/{} ({:.4}%), size={}\n", thrd_id, start,
            in_sz, 100.0 * start / in_sz, blk.uncomp_size );

        threads[thrd_id] = thread ( compress_helper, thrd_id, in, refs, ref_sz, ref_hash,
            ref_hash_sz, start, end, ref ( outs[thrd_id] ), ref ( blk ) );

        ++thrd_id;
        usleep ( 100000 );
    }
    cerr << "Waiting...\n";
    for ( int i = threads.size () - 1; i >= 0; --i ) threads[i].join ();
    cerr << "All threads completed\n";

    cerr << "Writing TOC:\n";
    size_t toc_start = ftell ( fout );
    for ( auto blk : tocs ) {
        cerr << format ( "\tWriting TOC: uncomp_size={}, comp_size={} hash={:x}\n", blk.uncomp_size,
            blk.comp_size, blk.hash );
        fwrite ( &blk, 1, sizeof ( blk ), fout );
    }

    cerr << format ( "TOC from {} to {}\n", toc_start, ftell ( fout ) );

    thrd_id = 0;
    for ( const auto &out : outs ) {
        cerr << format (
            " Writing #{} from {} to {}\n", thrd_id, ftell ( fout ), ftell ( fout ) + out.size () );

        size_t fret = fwrite ( out.data (), out.size (), 1, fout );
        if ( fret != 1 ) {
            perror ( "fread failed" );
            return 1;
        }

        cerr << format ( " End of block at {}, comp_size is {}\n", ftell ( fout ), out.size () );
        tocs[thrd_id].comp_size = out.size ();
        ++thrd_id;
    }

    if ( !filesystem::exists ( fname ) ) {
        cerr << format ( "File disappeared: {}\n", fname );
        return 1;
    }

    const size_t now_sz = filesystem::file_size ( fname );
    if ( now_sz != in_sz ) {
        cerr << format ( "File {} changed size from {} to "
                         "{} during compression\n",
            fname, in_sz, now_sz );
        return 1;
    }

    if ( getenv ( "CSSEON_NOHASH" ) == NULL ) {
        if ( hash_file ( fname ) != hash ) {
            cerr << "File hash changed during compression\n";
            return 1;
        }
    }

    rewind ( fout );
    emit_8bytes ( fout, MAGIC );
    fclose ( fout );

    const size_t comp_sz = filesystem::file_size ( fname + ".cseon.tmp" );

    if ( rename ( ( fname + ".cseon.tmp" ).data (), ( fname + ".cseon" ).data () ) != 0 ) {
        perror ( "Couldn't rename file" );
        return 1;
    }

    gettimeofday ( &end, NULL );
    const double elaps = dtime ( beg, end );

    struct rusage usage;
    timeval tv_zero;
    tv_zero.tv_sec = 0;
    tv_zero.tv_usec = 0;
    getrusage ( RUSAGE_SELF, &usage );
    const double usertime = dtime ( tv_zero, usage.ru_utime );

    cerr << format ( "Compression ended, with {} threads took {:.1f} wall "
                     "seconds ({:.1f} user). Original was {} MB, compressed is {} MB. Compression "
                     "ratio is {:.3f}\n",
        num_threads, elaps, usertime, in_sz / ( 1024 * 1024 ), comp_sz / ( 1024 * 1024 ),
        (double)comp_sz / (double)in_sz );

    return 0;
}

#if 0
static RefMatch ref_search_comp ( const char *refs, size_t refs_size,
    const uint64_t *ref_hash, const char *in, const uint64_t in_sz,
    uint64_t idx, int64_t prev_match )
{
    uint64_t na = 0;
    for ( auto i = 0; i != 20; ++i ) na = kmerize ( na, in[idx + i] );

    na = complement ( na );

    // cerr << format ( "\t{} Comp Searching for {}...\n", idx, natostr ( na ));

    const uint64_t namask = na & MASK;
    const uint64_t hash = XXH3_64bits ( &namask, sizeof ( namask ) );
    uint64_t bucket = hash % MOD;
    double best_bene = 0.0;
    uint64_t best_idx = 0;
    uint64_t best_len = 0;

    while ( ref_hash[bucket] ) {
        uint64_t in_idx = idx;
        uint64_t poss_idx = ref_hash[bucket];
        int64_t matchlen = 0;

        while ( in_idx + matchlen < in_sz && poss_idx + matchlen < refs_size
            && complement_char ( refs[poss_idx + matchlen] )
                == in[in_idx + matchlen] ) {
            ++matchlen;
        }

        // cerr << format ( "\tidx={} comp match @ {} matchlen={} bucket={},
        // best_len={}\n", idx, poss_idx, matchlen, bucket, best_len );

        if ( matchlen >= 20 ) {
            ssize_t delta = poss_idx - prev_match;
            double bits = 6 + 1.05 * log2 ( fabs ( delta ) )
                + 1.2 * log2 ( matchlen - 17 ) + 2.1;
            if ( delta < 0 ) { bits += 6; }
            double bene = matchlen / bits; // Bases per bit
            if ( DEBUG )
                cerr << format ( "\tlen={}, comp bits={} "
                                 "compbene={}\n",
                    matchlen, bits, bene );
            if ( bene > best_bene ) {
                best_bene = bene;
                best_idx = poss_idx;
                best_len = matchlen;
            }
        }
        ++bucket;
    }

    RefMatch rm;
    rm.idx = best_idx;
    rm.len = best_len;
    rm.bene = best_bene;
    rm.type = 'C';

    return rm;
}

static RefMatch ref_search_rev ( const char *refs, size_t refs_size,
    const uint64_t *ref_hash, const char *in,
    __attribute__ ( ( __unused__ ) ) const uint64_t in_sz, uint64_t idx,
    int64_t prev_match )
{
    uint64_t na = 0;
    for ( auto i = 0; i != 20; ++i ) na = kmerize ( na, in[idx + i] );
    // cerr << format ( "\nrev fwd is {}\n", natostr ( na ) );
    na = reverse_na ( na ) >> 24;
    // cerr << format ( "rev {:x} is {}\n", na, natostr ( na ) );
    // cerr << format ( "rev={}\n", natostr ( reverse_na ( na ) ) );

    const uint64_t namask = na & MASK;
    const uint64_t hash = XXH3_64bits ( &namask, sizeof ( namask ) );
    uint64_t bucket = hash % MOD;
    double best_bene = 0.0;
    uint64_t best_idx = 0;
    uint64_t best_len = 0;

    // if ( !ref_hash[bucket] ) cerr << format ( "Miss {}\n", bucket );
    while ( ref_hash[bucket] ) {
        // cerr << format ( "rev pos @[{}]={}\n", bucket, ref_hash[bucket] );

        uint64_t in_idx = idx + 20;
        uint64_t poss_idx = ref_hash[bucket];
        int64_t matchlen = 0;

        string next20 ( &refs[poss_idx], 20 );
        // cerr << format ( "@ref[{}]={}\n", poss_idx, next20 );

        while ( in_idx + matchlen > 0 && poss_idx + matchlen > 0
            && poss_idx + matchlen < refs_size
            && refs[20 + poss_idx + matchlen] == in[in_idx + matchlen] ) {
            --matchlen;
        }

        matchlen = abs ( matchlen );

        // cerr << format ( "\tidx={} rev match @ {} matchlen={} bucket={},
        // best_len={}\n", idx, poss_idx, matchlen, bucket, best_len );

        if ( matchlen > 17 ) {
            int64_t delta = poss_idx - prev_match;
            double bits = 6 + 1.05 * log2 ( fabs ( delta ) )
                + 1.2 * log2 ( matchlen - 17 ) + 2.1;
            if ( delta < 0 ) { bits += 6; }
            double bene = matchlen / bits; // Bases per bit
            if ( bene > best_bene ) {
                best_bene = bene;
                best_idx = poss_idx;
                best_len = matchlen;
            }
        }
        ++bucket;
    }

    RefMatch rm;
    rm.idx = best_idx;
    rm.len = best_len;
    rm.bene = best_bene;
    rm.type = 'R';

    return rm;
}

static RefMatch ref_search_revcomp ( const char *refs, size_t refs_size,
    const uint64_t *ref_hash, const char *in,
    __attribute__ ( ( __unused__ ) ) const uint64_t in_sz, uint64_t idx,
    int64_t prev_match )
{
    uint64_t na = 0;
    for ( auto i = 0; i != 20; ++i ) na = kmerize ( na, in[idx + i] );
    // cerr << format ( "\nrev fwd is {}\n", natostr ( na ) );
    na = complement ( na );
    na = reverse_na ( na ) >> 24;
    // cerr << format ( "rev {:x} is {}\n", na, natostr ( na ) );
    // cerr << format ( "rev={}\n", natostr ( reverse_na ( na ) ) );

    const uint64_t namask = na & MASK;
    const uint64_t hash = XXH3_64bits ( &namask, sizeof ( namask ) );
    uint64_t bucket = hash % MOD;
    double best_bene = 0.0;
    uint64_t best_idx = 0;
    uint64_t best_len = 0;

    // if ( !ref_hash[bucket] ) cerr << format ( "Miss {}\n", bucket );
    while ( ref_hash[bucket] ) {
        // cerr << format ( "rev pos @[{}]={}\n", bucket, ref_hash[bucket] );

        uint64_t in_idx = idx + 20;
        uint64_t poss_idx = ref_hash[bucket];
        int64_t matchlen = 0;

        string next20 ( &refs[poss_idx], 20 );
        // cerr << format ( "@ref[{}]={}\n", poss_idx, next20 );

        while ( in_idx + matchlen > 0 && poss_idx + matchlen > 0
            && poss_idx + matchlen < refs_size
            && refs[20 + poss_idx + matchlen]
                == complement_char ( in[in_idx + matchlen] ) ) {
            --matchlen;
        }

        matchlen = abs ( matchlen );

        // cerr << format ( "\tidx={} rev match @ {} matchlen={} bucket={},
        // best_len={}\n", idx, poss_idx, matchlen, bucket, best_len );

        if ( matchlen > 17 ) {
            int64_t delta = poss_idx - prev_match;
            double bits = 6 + 1.05 * log2 ( fabs ( delta ) )
                + 1.2 * log2 ( matchlen - 17 ) + 2.1;
            if ( delta < 0 ) { bits += 6; }
            double bene = matchlen / bits; // Bases per bit
            if ( bene > best_bene ) {
                best_bene = bene;
                best_idx = poss_idx;
                best_len = matchlen;
            }
        }
        ++bucket;
    }

    RefMatch rm;
    rm.idx = best_idx;
    rm.len = best_len;
    rm.bene = best_bene;
    rm.type = 'O';

    return rm;
}
#endif


static int test ()
{
    string in = "ACGTNAACCGTNNTANTTCACAGNCTTTGAAATAAGATGAAGAACTGGT";
    string out = strtona4 ( in );
    string back = strfromna4 ( out );
    if ( in != back ) {
        cerr << format ( "'{}' !=\n'{}'\n", in, back );
        return 1;
    }

    back = strfromna4_2 ( out );
    if ( in != back ) {
        cerr << format ( "_2\n'{}' !=\n'{}'\n", in, back );
        return 1;
    }


    sleep ( 5 );
    for ( int i = 0; i != 255; ++i ) {
        bool is = isACGT ( (unsigned char)i );
        switch ( i ) {
        case 'A':
        case 'C':
        case 'G':
        case 'T':
            if ( !is ) {
                cerr << format ( "isACGT failed "
                                 "false {}={}\n",
                    i, is );
                return 1;
            }
            break;
        default:
            if ( is ) {
                cerr << format ( "isACGT failed "
                                 "true {}={}\n",
                    i, is );
                return 1;
            }
        }
    }
    cout << natostr ( 0 ) << "\n";
    cout << natostr ( 1 ) << "\n";
    cout << natostr ( 2 ) << "\n";
    cout << natostr ( 3 ) << "\n";
    cout << natostr ( 4 ) << "\n";
    cout << natostr ( 0xfffffffffffffffc ) << "\n";
    cout << natostr ( 0xfffffffffffffffd ) << "\n";
    cout << natostr ( 0xfffffffffffffffe ) << "\n";
    cout << natostr ( 0xffffffffffffffff ) << "\n";

    vector<string> kmers = { "ACCCTAACCCTAACCCTAACCCTAACCCTAAC", "TGAGCGTGTCTGTATCAAAGTTAATCAATCCT",
        "CCCTAACCCTAACCCTAACCCTAACCCTAACC", "TTTGCAAGAGAAGCCACCGCAATGAGAAGGCC",
        "TTTCTTTATTTTTTAAAACCATTTAGAATAAG", "TTTAGTCATCTTTCACAACCCATTTCTGTTAT",
        "TTGTCCCACATCGGGCTGCTAGATCCGTCGCT", "TCTTCCATTACTGCTACAACTCAAGGTGGCCC",
        "TCTAAATGTGAAAATAAATAGAAATGACATGA", "TCATATTTGCTACAACATGGAAGACCTGTGAA",
        "TCACAGTCTTTGAAATAAGATGAAGAACTGGT", "TAAATGTACTTACTGAAAGGAAAATAGAATAA",
        "GAGAGGCAGAGCCCCATGGAAGTTCTCTGGCT", "GAAATATGAAGTATTCATAAAGCCAAAATTCA",
        "CTGAAAACAGTCTCTGTTTCCCTATTATTACC", "CCCCCTCTCTAATCCTCCTCCCACCCCCTTAT",
        "CATGTGCCGGTTTGTTACATAGGTAAACATGT", "CAACACAGAAACAGTTGAGGATGACCAACCCG",
        "ATTGTGCTATAAGGAGTCTTTTCTCTAGCTGA", "ACCCTGTAAAGATCAAATGCCCCATATGTCAA",
        "ACCCTCGCGGTACCCTCAGCCGGCCCGCCCGC", "ACCCTAACCCTAACCCTAACCCTAACCCAACC",
        "ACCCTAACCCTAACCCTAACCCCTAACCCTAA", "ACCCTAACCCTAACCCTAACCCAACCCTAACC",
        "ACCCTAACCCTAACCCTAACACCCTAACCCTA", "ACCCTAACCCTAACCCCTAACCCTAACCCTAA",
        "ACCCTAACCCTAACCCAACCCTAACCCTAACC", "ACCCTAACCCTAACACCCTAACCCTAACCCTA",
        "ACCCTAACCCCTAACCCTAACCCTAACCCTAA", "ACCCTAACCCCTAACCCTAACCCTAAACCCTA",
        "ACCCTAACCCAACCCTAACCCTAACCCTAACC", "ACCCTAACACCCTAACCCTAACCCTAACCCTA",
        "ACCCTAACAACCCTAACCCTAACCCTAACAAC", "ACCCTAAACCCTAAACCCTAACCCTAACCCTA",
        "ACCCCTAACCCTAACCCTAACCCTAACCCTCG", "ACCCCTAACCCTAACCCTAACCCTAACCCTAA",
        "ACCCCTAACCCTAACCCTAAACCCTAAACCCT", "ACCCCTAACCCCTAACCCTAACCCTAACCCTA",
        "ACCCAACCCTAACCCTAACCCTAACCCTAACC", "ACACCCTAACCCTAACCCTAACCCTAACCCTA",
        "TAACCCTAACCCTAACCCTAACCCTAAAAAAA", "TAACCCTAACCCTAACCCCTAACCCTAAAAAA",
        "TAACCCTAACCCTAACCCCTAAAAAACCCTAA", "TAACCCTAACCCTAACCCCTTAAAAACCCTAA",
        "ACAACCCTAACCCTAACCCTAACAACCCTAAC" };


    uint64_t na1 = time ( NULL );
    for ( size_t i = 0; i != 1'000'000'000'000; ++i ) {
        if ( getrandom ( &na1, 8, 0 ) != 8 ) {
            cerr << "getrandom failed\n";
            return 1;
        }
        const string s1 = natostr ( na1 );

        const uint64_t na2 = reverse_na ( na1 );
        const string s2 = natostr ( na2 );

        const uint64_t na3 = reverse_na ( na2 );

        if ( na1 != na3 ) {
            cerr << format ( "na1 {} != {}\n", s1, s2 );
            abort ();
        }

        string srev = s1;
        reverse ( srev.begin (), srev.end () );

        if ( srev != s2 ) {
            cerr << format ( "srev {} != {}\n", s1, srev );
            abort ();
        }

        if ( i % 10'000'000 == 0 ) {
            cerr << format ( "{}\t{:016x}\t{:016x}\t{}\t{:"
                             "016x}\t{}\t{}\n",
                i, na1, na3, s1, na2, s2, srev );
        }
        // nt2na
    }

    cerr << "reverse passed\n";

    return 0;
}

int main ( int argc, const char *argv[] )
{
    if ( argc == 2 && !strcmp ( argv[1], "test" ) ) { return test (); }

    if ( argc == 3 && !strcmp ( argv[1], "index" ) ) { return index ( argv[2] ); }
    if ( argc == 3 && !strcmp ( argv[1], "index8" ) ) { return index8 ( argv[2] ); }
    if ( argc == 4 && !strcmp ( argv[1], "compress" ) ) { return compress ( argv[2], argv[3] ); }
    if ( argc == 4 && !strcmp ( argv[1], "decompress" ) ) {
        return decompress ( argv[2], argv[3] );
    }

    cerr << "Usage: " << argv[0] << " "
         << "{ test | \n"
         << "  index |\n"
         << "  compress | \n"
         << "  decompress\n"
         << "}\n";

    return 1;
}
