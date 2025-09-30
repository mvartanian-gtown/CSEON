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
#include <zstd.h>
// #include <unordered_set>
#include <vector>
#include <wmmintrin.h>

#include "boost_unordered.hpp"

#include "BS_thread_pool.hpp"

#define XXH_INLINE_ALL
#define XXH_CPU_LITTLE_ENDIAN 1
#include "xxhash.h"

// #include "bff.hpp"
#include "bff_bit.hpp"

using namespace std;

// g++  --std=c++20 -I$HOME/xxHash -I$HOME -L$HOME -march=native -Wall -Wextra
// -Walloc-zero -Wcast-qual -Wdouble-promotion -Wduplicated-branches
// -Wduplicated-cond -Wfloat-equal -Wformat=2 -Wformat-signedness -Wlogical-op
// -Wshadow -Wswitch-enum -Wunused-macros -Wwrite-strings
// -Werror=format-security -D_GLIBCXX_ASSERTIONS -lm -lzstd -O3 -pthread -o
// ~/cseon ~/cseon.cpp

const bool DEBUG = false;
const bool CKSUM = true;

// const uint64_t MOD = 5'600'000'000 * 2; // 5.6GB entries in hmcsea, *2
// const uint64_t MOD = 21'828'694'295 * 3;
const uint64_t MOD = 5'000'000'000 * 3;
// const uint64_t MOD = 29'000'000'000ULL * 3;
//  const uint64_t MOD = 8'000'000'000ULL * 3;
//   const uint64_t MASK = 0xFFFF'FFFF'FF00'0000ULL; // 20=40 leading (MSB) bits
const uint64_t MASK = 0xFF'FFFF'FFFFULL; // 20=40 trailing (LSB) bits

const char *BADMAGIC = "CSSEONX";
const char *MAGIC = "CSSEON1";
const char *BLOCKBEG = "BLOCKBG";
const char *BLOCKEND = "BLOCKEN";
const char *ZMAGIC = "CSSEONZ";

const size_t OP = 0;
const size_t COM = 1;
const size_t SEQ = 2;
const size_t RLE = 3;
const size_t ASCII = 4;
const size_t ID = 5;
const size_t MATCH = 6;
const size_t LF = 7;

uint64_t hash_file ( const string &fname );

static double dtime ( const timeval &beg, const timeval &end )
{
    return ( end.tv_sec - beg.tv_sec ) + 1e-6 * ( end.tv_usec - beg.tv_usec );
}

uint64_t murmur64 ( uint64_t h )
{
    h ^= h >> 33;
    h *= UINT64_C ( 0xff51afd7ed558ccd );
    h ^= h >> 33;
    h *= UINT64_C ( 0xc4ceb9fe1a85ec53 );
    h ^= h >> 33;
    return h;
}

uint64_t hash2_na ( const uint64_t na )
{
    const uint64_t mul1 = 0xffa0'4e67'b3c9'5d85ULL;
    const uint64_t lo = na ^ mul1; // AAAA... very common
    const __uint128_t t = (__uint128_t)lo * (__uint128_t)mul1;
    const uint64_t lowt = t;
    const uint64_t hit = t >> 64;
    const uint64_t i1 = rotr (
        hit, ( lowt >> 58 ) ); // Data dependent rotation, spec might need <=64
    const uint64_t ret = i1 ^ lowt;

    return ret;
}

uint64_t hash3_na ( const uint64_t na )
{
    const uint64_t mul1 = 0xffa0'4e67'b3c9'5d85ULL;
    const uint64_t lo = na ^ mul1; // AAAA... very common
    const __uint128_t t = (__uint128_t)lo * (__uint128_t)mul1;
    const uint64_t lowt = t;
    const uint64_t hit = t >> 64;
    const uint64_t comb = lowt ^ hit;
    const uint64_t ret = rotr (
        comb, ( lowt >> 58 ) ); // Data dependent rotation, spec might need <=64

    return ret;
}

uint64_t hash4_na ( const uint64_t na )
{
    const uint64_t mul1 = 0xffa0'4e67'b3c9'5d91ULL;
    const uint64_t lo = na ^ mul1; // AAAA... very common
    const __uint128_t t = (__uint128_t)lo * (__uint128_t)mul1;
    const uint64_t lowt = t;
    const uint64_t hit = t >> 64;
    // const uint64_t comb = rotr ( lowt + hit, hit & 63 );
    const uint64_t comb = rotr ( lowt + hit, 33 );
    // const uint64_t comb = rotr ( lowt + hit, 31 ); // + rotr ( lowt, 33 ); //
    // +
    //  rotr ( hit, 31 )
    //);

    return comb;
}

uint32_t hash3_na_test ( const uint32_t na )
{
    const uint64_t mul1 = 4016303747ULL;
    const uint64_t lo = na ^ mul1; // AAAA... very common
    const uint64_t t = lo * mul1;
    const uint64_t lowt = t & 0xFFFFFFFF;
    const uint64_t hit = t >> 32;
    const uint32_t comb = lowt + hit;      //^ hit;
    const uint32_t rotamt = ( hit & 0x0 ); // lowt >> 27;             // lowt
                                           // >> 27;
    const uint32_t ret = rotr ( comb, ( rotamt ) ); // Data dependent rotation,
                                                    // spec might need <=64

    if ( na % 4'000'000 == 0 || na < 10 )
        cout << format ( "na={:x} lo={:x} t={:x} lowt={:x} hit={:x} comb={:x} "
                         "rot={} ret={:x}\n",
            na, lo, t, lowt, hit, comb, rotamt, (uint32_t)ret );

    return (uint32_t)ret;
}

uint64_t complement ( const uint64_t na )
{
    // A 00 -> T 10
    // C 01 -> G 11
    // G 11 -> C 01
    // T 10 -> A 00
    // 10'10'10'10=0xaa
    return na ^ 0xaa'aa'aa'aa'aa'aa'aa'aa;
}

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

uint64_t reverse_na ( const uint64_t na )
{
    // TODO: AVX-512 version
    static const unsigned char lookup[] = { 0x00, 0x40, 0x80, 0xc0, 0x10, 0x50,
        0x90, 0xd0, 0x20, 0x60, 0xa0, 0xe0, 0x30, 0x70, 0xb0, 0xf0, 0x04, 0x44,
        0x84, 0xc4, 0x14, 0x54, 0x94, 0xd4, 0x24, 0x64, 0xa4, 0xe4, 0x34, 0x74,
        0xb4, 0xf4, 0x08, 0x48, 0x88, 0xc8, 0x18, 0x58, 0x98, 0xd8, 0x28, 0x68,
        0xa8, 0xe8, 0x38, 0x78, 0xb8, 0xf8, 0x0c, 0x4c, 0x8c, 0xcc, 0x1c, 0x5c,
        0x9c, 0xdc, 0x2c, 0x6c, 0xac, 0xec, 0x3c, 0x7c, 0xbc, 0xfc, 0x01, 0x41,
        0x81, 0xc1, 0x11, 0x51, 0x91, 0xd1, 0x21, 0x61, 0xa1, 0xe1, 0x31, 0x71,
        0xb1, 0xf1, 0x05, 0x45, 0x85, 0xc5, 0x15, 0x55, 0x95, 0xd5, 0x25, 0x65,
        0xa5, 0xe5, 0x35, 0x75, 0xb5, 0xf5, 0x09, 0x49, 0x89, 0xc9, 0x19, 0x59,
        0x99, 0xd9, 0x29, 0x69, 0xa9, 0xe9, 0x39, 0x79, 0xb9, 0xf9, 0x0d, 0x4d,
        0x8d, 0xcd, 0x1d, 0x5d, 0x9d, 0xdd, 0x2d, 0x6d, 0xad, 0xed, 0x3d, 0x7d,
        0xbd, 0xfd, 0x02, 0x42, 0x82, 0xc2, 0x12, 0x52, 0x92, 0xd2, 0x22, 0x62,
        0xa2, 0xe2, 0x32, 0x72, 0xb2, 0xf2, 0x06, 0x46, 0x86, 0xc6, 0x16, 0x56,
        0x96, 0xd6, 0x26, 0x66, 0xa6, 0xe6, 0x36, 0x76, 0xb6, 0xf6, 0x0a, 0x4a,
        0x8a, 0xca, 0x1a, 0x5a, 0x9a, 0xda, 0x2a, 0x6a, 0xaa, 0xea, 0x3a, 0x7a,
        0xba, 0xfa, 0x0e, 0x4e, 0x8e, 0xce, 0x1e, 0x5e, 0x9e, 0xde, 0x2e, 0x6e,
        0xae, 0xee, 0x3e, 0x7e, 0xbe, 0xfe, 0x03, 0x43, 0x83, 0xc3, 0x13, 0x53,
        0x93, 0xd3, 0x23, 0x63, 0xa3, 0xe3, 0x33, 0x73, 0xb3, 0xf3, 0x07, 0x47,
        0x87, 0xc7, 0x17, 0x57, 0x97, 0xd7, 0x27, 0x67, 0xa7, 0xe7, 0x37, 0x77,
        0xb7, 0xf7, 0x0b, 0x4b, 0x8b, 0xcb, 0x1b, 0x5b, 0x9b, 0xdb, 0x2b, 0x6b,
        0xab, 0xeb, 0x3b, 0x7b, 0xbb, 0xfb, 0x0f, 0x4f, 0x8f, 0xcf, 0x1f, 0x5f,
        0x9f, 0xdf, 0x2f, 0x6f, 0xaf, 0xef, 0x3f, 0x7f, 0xbf, 0xff };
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

/*
uint64_t reverse3(const uint64_t na)
{
    uint64_t r = 0;
    uint64_t n = 0;

#define F(i) \
    do \
    { \
        n = na >> (i * 2) & 0b11; \
        n = n << ((31 - i) * 2); \
        r |= n; \ } while (0);

    F(0)
    F(1)
    F(2)
    F(3)
    F(4)
    F(5)
    F(6)
    F(7)
    F(8)
    F(9)
    F(10)
    F(11)
    F(12)
    F(13)
    F(14)
    F(15)
    F(16)
    F(17)
    F(18)
    F(19)
    F(20)
    F(21)
    F(22)
    F(23)
    F(24)
    F(25)
    F(26)
    F(27)
    F(29)
    F(29)
    F(30)
    F(31)

    return r;
}

uint64_t reverse4(const uint64_t na)
{
    uint64_t r = 0;

    for (uint64_t i = 0; i != 32; ++i)
    {
        uint64_t n = na >> (i * 2) & 0b11; // 0 2 4 6
        n = n << ((31 - i) * 2);           // 62 60 58
        r |= n;
    }

    return r;
}
*/

uint64_t kmerize ( const uint64_t na, const char next )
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

uint64_t nt2na ( const string_view &s )
{
    if ( s.size () != 32 ) [[unlikely]] {
        cerr << format ( "nt2na Bad string size: {}={}\n", s, s.size () );
        abort ();
    }

    uint64_t na = 0;
    for ( unsigned int i = 0; i != 32; ++i ) { na = kmerize ( na, s[i] ); }

    return na;
}

string natostr ( const uint64_t na )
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

string strtona4 ( string &in )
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

string strfromna4_2 ( const string &in )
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

string strfromna4 ( const string &in )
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

    if ( in.size () % 2 != 0 ) {
        cerr << "strfromna4 should be multiple of 2\n";
    }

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

string strtona3 ( const string &in )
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

string int2bin ( int64_t x ) { return format ( "{:x}", x ); }

int prehash ( const char *fname )
{
    FILE *fin = fopen ( fname, "r" );
    if ( fin == NULL ) {
        cerr << format ( "Couldn't open {}\n", fname );
        return 1;
    }

    uint64_t kmer = 0;
    uint64_t pos = 0;
    while ( true ) {
        int c = getc ( fin );
        if ( c == EOF ) { break; }
        kmer = kmerize ( kmer, c );

        kmer &= MASK;

        const uint64_t hash = hash3_na ( kmer );
        const uint64_t bucket = hash % MOD;

        if ( pos >= 32 ) [[likely]] {
            printf ( "%lu,%lu\n", bucket, pos - 32 );
        }
        ++pos;

        if ( pos % 100'000'000 == 0 ) {
            cerr << format ( "pos={}M kmer='{}' "
                             "na={:x}\thash={:x}"
                             "\tbucket={}\n",
                pos / 1'000'000, natostr ( kmer ), kmer, hash, bucket );
        }
    }

    cerr << format ( "Done: {} \n", pos );
    fclose ( fin );
    return 0;
}


int allhash ( const char *fname )
{
    FILE *fin = fopen ( fname, "r" );
    if ( fin == NULL ) {
        cerr << format ( "Couldn't open {}\n", fname );
        return 1;
    }

    string outfname = fname;
    outfname += ".hashtbl";
    size_t isize = ( sizeof ( uint64_t ) * MOD );
    cerr << "hashing\n";

    int fout = open (
        outfname.data (), O_CREAT | O_TRUNC | O_RDWR, S_IRUSR | S_IWUSR );
    if ( fout == -1 ) {
        perror ( "Couldn't create file" );
        return 1;
    }

    cerr << format ( "fallocating {}\n", isize );

    int ret = posix_fallocate ( fout, 0, isize );
    if ( ret != 0 ) {
        perror ( "posix_fallocate failed\n" );
        return 1;
    }
    cerr << "mmap-ing " << outfname << ", size=" << isize << "\n";
    void *map = mmap ( NULL, isize, PROT_READ | PROT_WRITE,
        MAP_SHARED | MAP_POPULATE, fout, 0 );
    if ( map == MAP_FAILED ) {
        perror ( "Couldn't mmap file" );
        return 1;
    }

    uint64_t *hashs = (uint64_t *)map;
    uint64_t toomanyprobes = 0;
    uint64_t totalprobes = 0;
    uint64_t kmer = 0;
    uint64_t pos = 0;
    int c = 0;

    for ( int i = 0; i != 20; ++i ) {
        c = getc ( fin );
        if ( c == EOF ) { return 0; }
        kmer = kmerize ( kmer, c );
        ++pos;
    }

    while ( true ) {
        c = getc ( fin );
        if ( c == EOF ) { break; }
        kmer = kmerize ( kmer, c );
        kmer &= MASK;

        const uint64_t hash = hash3_na ( kmer );

        uint64_t probes = 0;
        uint64_t bucket = 0;
        while ( probes < 10 ) {
            bucket = ( hash + probes ) % MOD;
            if ( !hashs[bucket] ) break;
            ++probes;
        }

        totalprobes += probes;
        if ( !hashs[bucket] )
            hashs[bucket] = ( pos - 19 );
        else
            ++toomanyprobes;

        if ( pos % 100'000'000 == 0 ) [[unlikely]] {
            cerr << format ( "pos={}M kmer='{}' "
                             "na={:x}\thash={:x}\tbucket={:"
                             "x}\t"
                             "totalprobes={} "
                             "toomanyprobes={}\n",
                pos / 1'000'000, natostr ( kmer ), kmer, hash, bucket,
                totalprobes, toomanyprobes );
        }

        ++pos;
    }

    cerr << format ( "Done: {} \n", pos );
    fclose ( fin );
    close ( fout );
    return 0;
}

int allhash2 ( const char *fname )
{
    FILE *fin = fopen ( fname, "r" );
    if ( fin == NULL ) {
        cerr << format ( "Couldn't open {}\n", fname );
        return 1;
    }

    string outfname = fname;
    outfname += ".hashtbl";

    cerr << "Creating huge vector...\n";
    vector<uint64_t> hashs ( MOD );

    cerr << "hashing\n";

    uint64_t toomanyprobes = 0;
    uint64_t totalprobes = 0;
    uint64_t kmer = 0;
    uint64_t pos = 0;
    int c = 0;

    for ( int i = 0; i != 20; ++i ) {
        c = getc ( fin );
        if ( c == EOF ) { return 0; }
        kmer = kmerize ( kmer, c );
        ++pos;
    }

    while ( true ) {
        c = getc ( fin );
        if ( c == EOF ) { break; }
        kmer = kmerize ( kmer, c );

        const uint64_t hash = murmur64 ( kmer & MASK );

        uint64_t probes = 0;
        uint64_t bucket = 0;
        while ( probes < 10 ) {
            bucket = ( hash + probes ) % MOD;
            if ( hashs[bucket] == 0 ) break;
            ++probes;
        }

        totalprobes += probes;
        if ( hashs[bucket] == 0 )
            hashs[bucket] = ( pos - 19 );
        else
            ++toomanyprobes;

        if ( pos % 100'000'000 == 0 ) [[unlikely]] {
            cerr << format ( "pos={}M kmer='{}' "
                             "na={:x}\thash={:x}\tbucket={:"
                             "x}\t"
                             "totalprobes={} "
                             "toomanyprobes={}\n",
                pos / 1'000'000, natostr ( kmer ), kmer, hash, bucket,
                totalprobes, toomanyprobes );
        }

        ++pos;
    }

    cerr << "Hashed\n";
    fclose ( fin );

    FILE *fout = fopen ( outfname.data (), "wb" );
    if ( fout == NULL ) {
        perror ( "Couldn't create" );
        cerr << "Couldn't create " << outfname << "\n";
        return 1;
    }

    cerr << "Outputting " << hashs.size () << " entries\n";

    size_t fret = fwrite ( hashs.data (), 1, 8 * hashs.size (), fout );
    if ( fret != 8 * hashs.size () ) { perror ( "fwrite failed " ); }

    cerr << format ( "Done: {} \n", pos );
    fclose ( fout );
    return 0;
}

int posthash ( const char *fname )
{
    // $ tail /xfs/big_refs.prehash.sort
    // 137438953414,1555217909
    FILE *fin = fopen ( fname, "r" );
    if ( fin == NULL ) {
        cerr << format ( "Couldn't open {}\n", fname );
        return 1;
    }

    string outfname = fname;
    outfname += ".hashtbl";
    size_t isize = ( 8 * MOD );
    int fout = open (
        outfname.data (), O_CREAT | O_TRUNC | O_RDWR, S_IRUSR | S_IWUSR );
    if ( fout == -1 ) {
        perror ( "Couldn't create file" );
        return 1;
    }

    cerr << "fallocating\n";
    posix_fallocate ( fout, 0, isize );

    cerr << "mmap-ing " << outfname << ", size=" << isize << "\n";
    // void *map = mmap(NULL, isize, PROT_READ |
    // PROT_WRITE, MAP_SHARED | MAP_POPULATE,
    // fout, 0);
    void *map
        = mmap ( NULL, isize, PROT_READ | PROT_WRITE, MAP_SHARED, fout, 0 );
    if ( map == MAP_FAILED ) {
        perror ( "Couldn't mmap file" );
        return 1;
    }
    close ( fout );
    madvise ( (void *)map, isize, MADV_SEQUENTIAL );

    uint64_t *hashs = (uint64_t *)map;

    uint64_t lines = 0;
    uint64_t skipped = 0;
    uint64_t toomanyprobes = 0;
    char line[100];
    while ( fgets ( line, sizeof ( line ), fin ) != NULL ) {
        uint64_t bucket = 0;
        uint64_t pos = 0;

        if ( sscanf ( line, "%lu,%lu\n", &bucket, &pos ) != 2 ) {
            ++skipped;
            continue;
        }
        ++lines;

        uint64_t probes = 0;
        while ( hashs[bucket + probes] && probes < 30 ) {
            ++probes;
            //            cerr << format("Probe
            //            {} hash {}\n", probes,
            //            hash);
        }

        hashs[bucket + probes] = pos;

        toomanyprobes = max ( probes, toomanyprobes );
        if ( lines % 100'000'000 == 0 ) {
            cerr << format ( "lines={}M, skipped={}, "
                             "toomanyprobes={}, pos={}, "
                             "bucket={:x}\n",
                lines / 1'000'000, skipped, toomanyprobes, pos,
                bucket + probes );
        }
    }

    cerr << format ( "Done: {} lines\n", lines );
    // munmap(map, isize);
    return 0;
}

uint64_t snps ( const uint64_t na )
{
    uint64_t hashmin = hash2_na ( na );

    uint64_t m1 = 0b01;
    uint64_t m2 = 0b10;
    uint64_t m3 = 0b11;

    uint64_t h = 0;
    for ( int pos = 0; pos != 32; ++pos ) {
        h = hash2_na ( na ^ m1 );
        hashmin = min ( hashmin, h );

        h = hash2_na ( na ^ m2 );
        hashmin = min ( hashmin, h );

        h = hash2_na ( na ^ m3 );
        hashmin = min ( hashmin, h );

        m1 <<= 2;
        m2 <<= 2;
        m3 <<= 2;
        /*
        uint64_t h1 = na ^ m1;
        m1 <<= 2;
        h1 = hash2_na(h1);

        uint64_t h2 = na ^ m2;
        m2 <<= 2;
        h2 = hash2_na(h2);

        uint64_t h3 = na ^ m3;
        m3 <<= 2;
        h3 = hash2_na(h3);

        h2 = min(h1, h2);
        h3 = min(h3, h2);
        hashmin = min(hashmin, h3);
        */
        /*
        hashmin = min(hashmin, h1);
        hashmin = min(hashmin, h2);
        hashmin = min(hashmin, h3);
        */
    }
    return hashmin;
}

int build_common_hash ( const char *fname )
{
    // Most popular kmers are hashed first so
    // probes aren't as painful on those hits
    // 220,549,690 is 82% of 256M 2^28
    // 423,146,177 is 78% of 512M 2^29
    const uint64_t slots = 1 << 29;
    const uint64_t mask = slots - 1;
    vector<uint64_t> hashtable ( slots );

    ifstream fin ( fname );
    cerr << format ( "Hashing duplicates from "
                     "{}, slots={}, mask={:x}\n",
        fname, slots, mask );
    uint64_t recs = 0;
    uint64_t toomanyprobes = 0;
    string line;
    while ( getline ( fin, line ) ) {
        ++recs;
        const uint64_t kmer = nt2na ( line );
        const uint64_t comp = complement ( kmer );
        const uint64_t rev = reverse_na ( kmer );
        const uint64_t revcomp = reverse_na ( comp );

        uint64_t canon_kmer = min ( kmer, comp );
        canon_kmer = min ( canon_kmer, rev );
        canon_kmer = min ( canon_kmer, revcomp );

        uint64_t bucket = hash2_na ( kmer ) & mask;
        uint64_t probes = 0;
        while ( hashtable[bucket] != 0 ) {
            bucket = ( bucket + 1 ) & mask;
            ++probes;
        }

        hashtable[bucket] = kmer;

        if ( probes > toomanyprobes ) {
            toomanyprobes = probes;
            cerr << format ( "recs={} toomanyprobes={} "
                             "str={}\tcanon_kmer={:x}\thash={:x}, "
                             "bucket={}\n",
                recs, toomanyprobes, line, kmer, hash2_na ( canon_kmer ),
                bucket );
        }
    }

    string outfname ( fname );
    outfname += ".hash";
    FILE *fout = fopen ( outfname.data (), "wb" );
    fprintf ( stderr, "Dumping %lu records...\n", recs );
    size_t fret = fwrite ( hashtable.data (), 1, 8 * hashtable.size (), fout );
    if ( fret != 8 * hashtable.size () ) { perror ( "fwrite failed " ); }
    cerr << "Dumped\n";

    return 0;
}

void *mmap_file ( const string &fname, size_t &sz )
{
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

    // void *map = mmap ( NULL, sz, PROT_READ, MAP_SHARED | MAP_POPULATE, fin, 0
    // );
    void *map = mmap ( NULL, sz, PROT_READ, MAP_SHARED, fin, 0 );
    // void *map = mmap ( NULL, sz, PROT_READ,
    // MAP_SHARED, fin, 0 );
    if ( map == MAP_FAILED ) {
        perror ( "Couldn't mmap file" );
        return NULL;
    }

    close ( fin );

    cerr << format ( "Mapped {} bytes of {}\n", sz, fname );

    return map;
}

bool hash_contains (
    const uint64_t kmer, const uint64_t *hashmap, uint64_t mask )
{
    uint64_t bucket = hash2_na ( kmer );
    while ( true ) {
        bucket &= mask;
        uint64_t v = hashmap[bucket];
        if ( v == 0 ) { return false; }
        if ( v == kmer ) { return true; }

        ++bucket;
    }
}

// const uint64_t BLOOM_BITS =  8 * 1024 * 1024 * 8; // L3 cache size
const uint64_t BLOOM_BITS = 256 * 1024 * 8; // L2 cache size
// column 0 -> bit 0
int bloom_index ( const char *dir, const char *accession )
{
    const string acc = accession;
    const string basedir = dir;

    char buf[65536];
    if ( setvbuf ( stdin, buf, _IOFBF, sizeof ( buf ) ) != 0 ) {
        perror ( "setvbuf failed" ); // POSIX version
                                     // sets errno
        return 1;
    }

    int c = 0;
    uint64_t kmer = 0;
    for ( int i = 0; i != 31; ++i ) {
        c = getchar_unlocked ();
        kmer = kmerize ( kmer, c );
    }

    vector<uint8_t> bloom ( BLOOM_BITS / 8 );
    for ( size_t i = 0; i != bloom.size (); ++i ) { bloom[i] = 0; }

    uint64_t total_kmers = 0;
    uint64_t seg_kmers = 0;
    uint64_t segments = 1;
    uint64_t segment_start = total_kmers;
    while ( ( c = getchar_unlocked () ) != EOF ) [[likely]] {
        if ( c < 'A' ) [[unlikely]] {
            cerr << format ( "Unknown nucleotide: {}\n", c );
            break;
        }
        ++total_kmers;
        kmer = kmerize ( kmer, c );

        const uint64_t h = hash2_na ( kmer );
        const uint64_t bucket = h % BLOOM_BITS;

        // cerr << format("bucket of kmer {} is
        // {}\n", kmer, bucket);

        uint8_t v = bloom[bucket / 8];
        v |= ( 1 << ( bucket % 8 ) );
        bloom[bucket / 8] = v;

        ++seg_kmers;

        bool dump = false;
        if ( seg_kmers % 1024 == 0 ) {
            int counts = 0;
            const uint64_t *u = (uint64_t *)bloom.data ();
            counts += popcount ( u[0] );
            counts += popcount ( u[1] );
            counts += popcount ( u[2] );
            counts += popcount ( u[3] );
            if ( counts >= 128 ) {
                // cerr << format("popcounts
                // {}\n", counts);
                dump = true;
            }
        }

        // if (seg_kmers == 46'516'320)
        // [[unlikely]]
        if ( dump ) [[unlikely]] {
            const string f
                = format ( "{}/{}_{:012}", basedir, acc, segment_start );
            segment_start = total_kmers;
            // cerr << format("Dumping segment
            // ({} to {}\n", seg_kmers, f);

            ++segments;
            FILE *fout = fopen ( f.data (), "wb" );
            if ( fout == NULL ) [[unlikely]] {
                perror ( "Couldn't create file" );
                return 1;
            }
            const size_t fret
                = fwrite ( bloom.data (), 1, bloom.size (), fout );
            if ( fret != bloom.size () ) [[unlikely]] {
                perror ( "fwrite failed " );
            }

            for ( size_t i = 0; i != bloom.size (); ++i ) { bloom[i] = 0; }
            fclose ( fout );
            seg_kmers = 0;
        }
    }

    const string f = format ( "{}/{}_{:012}", basedir, acc, segment_start );
    // cerr << format("Dumping segment to
    // {}.\n", f);
    FILE *fout = fopen ( f.data (), "wb" );
    if ( fout == NULL ) {
        perror ( "Couldn't create file" );
        return 1;
    }
    const size_t fret = fwrite ( bloom.data (), 1, bloom.size (), fout );
    if ( fret != bloom.size () ) { perror ( "fwrite failed " ); }
    fclose ( fout );

    cerr << format ( "Bloom indexed {}:{} "
                     "kmers into {} segments\n",
        acc, total_kmers, segments );

    return 0;
}

#define BFF_SIZE 62'398'888 // Gives a 64MB array

int bff_search ( const char *c_index, const char *c_search )
{
    const string index_fname ( c_index );
    const string search ( c_search );

    if ( search.size () < 32 ) {
        cerr << format ( "Index {} too short\n", search );
        return 1;
    }

    size_t index_sz = 0;
    const uint8_t *index_map = (const uint8_t *)mmap_file ( c_index, index_sz );
    size_t num_cols = 8 * index_sz / 67108864;
    cerr << format ( "Index size is {} ({} bit cols)\n", index_sz, num_cols );

    string index_manifest_fname = index_fname + ".manifest";

    ifstream fin ( index_manifest_fname );

    vector<string> manifest;
    string line;
    while ( getline ( fin, line ) ) { manifest.push_back ( line ); }

    cerr << format ( "Loaded {} manifest\n", manifest.size () );

    if ( num_cols != manifest.size () ) {
        cerr << format (
            "num_cols {} != manifest.size {}\n", num_cols, manifest.size () );
        return 1;
    }

    cerr << "Building fake BFF\n";

    SimpleMixSplit *hasher = new SimpleMixSplit ();
    hasher->seed = 12345;

    xorbinaryfusefilter_lowmem4wise::XorBinaryFuseFilter<uint64_t, uint8_t>
        bff ( BFF_SIZE );
    delete bff.hasher;
    bff.hasher = hasher;
    bff.segmentCountLength = 66912256;
    bff.segmentLength = 65536;
    bff.segmentLengthMask = 65535;
    /*
        bff.AddAll ( kmers_vec, 0, kmers_vec.size () );
        auto points = bff.Hash_points ( 4 );
        for ( auto &i : points ) cerr << format ( "point {}\n", i );
    */

    // Split search into k-mers and canonicalize

    vector<unsigned char> hits ( num_cols, 1 );
    for ( size_t s = 0; s != search.size () - 31; ++s ) {
        string s_kmer = search.substr ( s, 32 );
        uint64_t na = nt2na ( s_kmer );
        uint64_t comp = complement ( na );
        uint64_t rev = reverse_na ( na );
        uint64_t revcomp = reverse_na ( comp );

        uint64_t canon_kmer = min ( na, comp );
        canon_kmer = min ( canon_kmer, rev );
        canon_kmer = min ( canon_kmer, revcomp );
        cerr << format ( "kmer {} is {}\n\tcanon is {} {}\n", s, s_kmer,
            canon_kmer, natostr ( canon_kmer ) );

        auto points = bff.Hash_points ( canon_kmer );

        for ( auto &point : points ) {
            cerr << format ( "\tpoint {}\n", point );

            vector<unsigned char> col;
            for ( size_t i = 0; i != num_cols; ++i ) {
                unsigned char cell = index_map[point * ( num_cols / 8 ) + i];
                unsigned char bit = ( cell >> ( i % 8 ) ) & 1;
                col.push_back ( bit );
            }

            cerr << "\tcol:  ";
            for ( size_t i = 0; i != num_cols; ++i )
                cerr << format ( "{} ", col[i] );
            cerr << "\n";

            for ( size_t i = 0; i != num_cols; ++i ) { hits[i] &= col[i]; }

            cerr << "\thits: ";
            for ( size_t i = 0; i != num_cols; ++i )
                cerr << format ( "{} ", hits[i] );
            cerr << "\n";
        }

        for ( size_t i = 0; i != num_cols; ++i ) {
            if ( hits[i] )
                cerr << format ( "Found {} @ {} {}\n", s_kmer, i, manifest[i] );
        }
    }
    return 0;
}

int bff_merge ( const char *zout, const char *zleft, const char *zright )
{
    const string s_out ( zout );
    const string s_left ( zleft );
    const string s_right ( zright );

    size_t left_sz;
    size_t right_sz;

    uint8_t *left = (uint8_t *)mmap_file ( s_left, left_sz );
    uint8_t *right = (uint8_t *)mmap_file ( s_right, right_sz );

    unlink ( s_out.data () );
    int fout
        = open ( s_out.data (), O_CREAT | O_TRUNC | O_RDWR, S_IRUSR | S_IWUSR );
    if ( fout == -1 ) {
        perror ( "Couldn't create file" );
        return 1;
    }

    const size_t out_sz = left_sz + right_sz;
    cerr << format ( "fallocating {}+{}={}\n", left_sz, right_sz, out_sz );

    const int ret = posix_fallocate ( fout, 0, out_sz );
    if ( ret != 0 ) {
        perror ( "posix_fallocate failed\n" );
        return 1;
    }
    cerr << "mmap-ing " << s_out << ", size=" << out_sz << "\n";
    void *map = mmap ( NULL, out_sz, PROT_READ | PROT_WRITE,
        MAP_SHARED | MAP_POPULATE, fout, 0 );
    if ( map == MAP_FAILED ) {
        perror ( "Couldn't mmap file" );
        return 1;
    }
    close ( fout );
    uint8_t *out = (uint8_t *)map;

    const size_t left_stride = left_sz / ( BFF_SIZE );
    const size_t right_stride = right_sz / ( BFF_SIZE );
    cerr << format (
        "left_stride={} right_stride={}\n", left_stride, right_stride );
    for ( size_t i = 0; i != BFF_SIZE; ++i ) {
        memcpy ( out, left, left_stride );
        left += left_stride;
        out += left_stride;
        memcpy ( out, right, right_stride );
        right += right_stride;
        out += right_stride;
    }

    const string left_manifest = s_left + ".manifest";
    const string right_manifest = s_right + ".manifest";
    const string out_manifest = s_out + ".manifest";

    ifstream lfile ( left_manifest );
    ifstream rfile ( right_manifest );
    unlink ( out_manifest.data () );
    ofstream ofile ( out_manifest );

    string line;
    while ( getline ( lfile, line ) ) { ofile << line << "\n"; }

    while ( getline ( rfile, line ) ) { ofile << line << "\n"; }

    return 0;
}

int bff_transpose ( const char *argv[] )
{
    string outfname ( argv[2] );
    vector<string> bff_bit_fnames;

    // 0      1             2   3-11
    // csseon bff_transpose out 8
    for ( size_t i = 3; i != 11; ++i ) bff_bit_fnames.push_back ( argv[i] );

    if ( bff_bit_fnames.size () != 8 ) {
        cerr << format ( "Need eight files {}\n", bff_bit_fnames.size () );
        return 1;
    }

    vector<const unsigned char *> bff_maps;
    for ( size_t i = 0; i != 8; ++i ) {
        size_t sz = 0;
        const void *map = mmap_file ( bff_bit_fnames[i], sz );
        if ( sz != 8388608 ) {
            cerr << format ( "Bad bit size: {} {}\n", bff_bit_fnames[i], sz );
            return 1;
        }
        bff_maps.push_back ( (const unsigned char *)map );
    }

    ofstream out_file ( outfname );
    // fingerprint[0] fingerprint[1] ... fingerprint[7] fingerprint[8] ...

    // File0: 01234567 89012345 ...
    // File1: 01234567 89012345 ...

    // outfile: File00 File10 File20 ... File70
    //          File01 File11 File21 ... File71
    //          File02 File12 File22 ... File72
    //          ...    ...    ...    ... ...
    //          File07 File17 File27 ... File77
    //          File08 File18 File28 ... File78
    //          File09 File19 File29 ... File79
    //          ...    ...    ...    ... ...
    //          File64m

    for ( int row = 0; row != 8388608 * 8; ++row ) {
        unsigned char comb_byte = 0;
        int srcbit = row % 8;
        for ( int col = 0; col != 8; ++col ) {
            unsigned char cell = bff_maps[col][row / 8];
            int bit = ( cell >> ( 7 - srcbit ) ) & 1;

            bit = bit << ( 7 - col );
            comb_byte |= bit;
        }
        out_file.put ( comb_byte );
    }

    ofstream out_manifest ( outfname + ".manifest" );
    const string bff_bits = "bff_bits";
    // std::regex bff_bits ( bff_bits);
    const string manifest = "manifest";
    for ( const string &f : bff_bit_fnames ) {
        // SRR17004030_11139273616.manifest
        auto repstart = f.find ( bff_bits );
        if ( repstart == string::npos ) {
            cerr << format ( "Couldn't find '{}'\n", bff_bits );
            return 1;
        }

        string manifname = f.substr ( 0, repstart ) + manifest;

        //        string manifname = std::regex_replace ( f, bff_bits,
        //        "manifest" );
        ifstream fin ( manifname );
        string line;
        while ( getline ( fin, line ) ) { out_manifest << line << "\n"; }
    }

    return 0;
}

int dump_filter ( boost::unordered_flat_set<uint64_t> &kmers,
    const size_t start_batch, const string &dir, const string &accession )
{
    cerr << format ( "\tBuilding BFF...\n" );

    uint64_t rand_kmer = start_batch; // seed RNG
    // Fill with random kmers
    if ( kmers.size () < BFF_SIZE ) {
        cerr << "\t\tPadding kmers...\n";
        while ( kmers.size () < BFF_SIZE ) {
            rand_kmer = hash3_na ( rand_kmer );
            kmers.insert ( rand_kmer );
        }
    }
    if ( kmers.size () != BFF_SIZE ) {
        cerr << "kmers wrong size\n";
        return 1;
    }

    vector<uint64_t> kmers_vec ( kmers.begin (), kmers.end () );
    kmers.clear ();

    /*
    class SimpleMixSplit

        public:
        uint64_t seed;

    template <typename ItemType, typename FingerprintType, typename
    HashFamily = SimpleMixSplit> class XorBinaryFuseFilter
        size_t size;
        size_t arrayLength;
        size_t segmentCount;
        size_t segmentCountLength;
        size_t segmentLength;
        size_t segmentLengthMask;
        static constexpr size_t arity = 4;
        FingerprintType *fingerprints;

        HashFamily *hasher;
        size_t hashIndex{0};
    */

    cerr << format ( "\tBuilding BFF with {} elements, start is at {}\n",
        kmers_vec.size (), start_batch );

    SimpleMixSplit *hasher = new SimpleMixSplit ();
    hasher->seed = 12345;

    xorbinaryfusefilter_lowmem4wise::XorBinaryFuseFilter<uint64_t, uint8_t>
        bff ( kmers_vec.size () );
    delete bff.hasher;
    bff.hasher = hasher;
    bff.AddAll ( kmers_vec, 0, kmers_vec.size () );
    cerr << format ( "\t\tBuilt BFF {}\n\t\tSizeInBytes={}", bff.Info (),
        bff.SizeInBytes () );
    cerr << format ( "\t\tBFF size={} arrayLength={}\n\t\tsegmentCount={} "
                     "segmentCountLength={} "
                     "segmentLength={} segmentLengthMask={} arity={}\n",
        bff.size, bff.arrayLength, bff.segmentCount, bff.segmentCountLength,
        bff.segmentLength, bff.segmentLengthMask, bff.arity );

    // for ( size_t i = 0; i != bff.arrayLength; ++i ) bff.fingerprints[i]
    // &= 0x1;

    // auto samps = ranges::take_view ( kmers_vec, 5 );
    vector<uint64_t> samps ( kmers_vec.begin (), kmers_vec.begin () + 5 );
    /*
    samps.push_back ( 1234567 );
    samps.push_back ( 1234568 );
    samps.push_back ( 1234569 );
    samps.push_back ( 1234570 );
    samps.push_back ( 1234571 );
    samps.push_back ( 1234572 );
    samps.push_back ( 1234573 );
    for ( auto i : samps ) {
        auto points = bff.Hash_points ( i );
        for ( auto i : points ) { cerr << format ( "point {}\n", i ); }
        if ( bff.Contain ( i ) == xorbinaryfusefilter_lowmem4wise::Ok )
            cerr << format ( "\t\t\tBFF found {}\n", i );
        else if ( i > 1235000 )
            cerr << format ( "\t\t\tBFF didn't find {}\n", i );
    }
    */

    const string accfile = filesystem::path ( accession ).stem ();
    const string bfffilename
        = format ( "{}/{}_{}.bff_bits", dir, accfile, start_batch );
    cerr << format ( "\t\tDumping BFF bits to {}\n", bfffilename );
    ofstream bff_file ( bfffilename );
    if ( bff.fingerprints.size () % 8 != 0 ) {
        cerr << format ( "fingerprints not a multiple of 8: {}\n",
            bff.fingerprints.size () );
        return 1;
    }

    unsigned char b = 0;
    int bits = 0;
    for ( size_t i = 0; i != bff.fingerprints.size (); ++i ) {
        // fingerprint[0] fingerprint[1] ... fingerprint[7] fingerprint[8]
        // ...
        b = b << 1;
        b |= bff.fingerprints[i];
        ++bits;
        if ( bits == 8 ) {
            bff_file.put ( b );
            bits = 0;
            b = 0;
        }
    }

    const string manifest_filename
        = format ( "{}/{}_{}.manifest", dir, accfile, start_batch );
    ofstream manifestfile ( manifest_filename );
    manifestfile << format ( "{}_{}\n", accfile, start_batch );
    cerr << "\n";

    return 0;
}

int bff_index ( const char *dir, const char *accession )
{
    const string acc = accession;
    const string basedir = dir;

    boost::unordered_flat_set<uint64_t> kmers;
    kmers.reserve ( 1'000'000 );

    FILE *fin = fopen ( accession, "r" );
    if ( fin == NULL ) {
        cerr << format ( "Couldn't open {}\n", accession );
        return 1;
    }

    const uint64_t slots = 1 << 29;
    const uint64_t mask = slots - 1;

    size_t commons_size = 0;
    uint64_t *commons
        = (uint64_t *)mmap_file ( "/panfs/traces01.be-md.ncbi.nlm.nih.gov/"
                                  "strides-analytics/ref.87.not1.hash",
            commons_size );

    char buf[65536];
    if ( setvbuf ( stdin, buf, _IOFBF, sizeof ( buf ) ) != 0 ) {
        perror ( "setvbuf failed" ); // POSIX version
                                     // sets errno
        return 1;
    }

    int c = 0;
    uint64_t kmer = 0;
    for ( int i = 0; i != 31; ++i ) {
        c = fgetc ( fin );
        kmer = kmerize ( kmer, c );
    }

    uint64_t total_kmers = 0;
    uint64_t start_batch = 0;
    uint64_t in_batch = 0;
    uint64_t in_batches = 0;
    uint64_t common_kmers = 0;
    uint64_t total_batches = 0;
    uint64_t uniq_kmers = 0;

    const string accfile = filesystem::path ( accession ).filename ();
    const string samplefilename = format ( "{}/{}.sample", dir, accfile );
    cerr << format ( "samplefile is {}\n", samplefilename );
    ofstream samplefile ( samplefilename );


    timeval beg, end;
    gettimeofday ( &beg, NULL );

    while ( ( c = fgetc ( fin ) ) != EOF ) [[likely]] {
        if ( c < 'A' ) [[unlikely]] {
            cerr << format ( "Unknown nucleotide: {}\n", c );
            break;
        }
        ++total_kmers;
        kmer = kmerize ( kmer, c );
        uint64_t comp = complement ( kmer );
        uint64_t rev = reverse_na ( kmer );
        uint64_t revcomp = reverse_na ( comp );

        uint64_t canon_kmer = min ( kmer, comp );
        canon_kmer = min ( canon_kmer, rev );
        canon_kmer = min ( canon_kmer, revcomp );

        if ( total_kmers % 10'000'000 == 0 ) {
            gettimeofday ( &end, NULL );

            double elaps = dtime ( beg, end );
            gettimeofday ( &beg, NULL );
            float commons_pct = 100.0 * common_kmers / total_kmers;
            cerr << format (
                "\ttotal={}, commons={} ({:.2}%) in_batch={} ({:.2f} wall)",
                total_kmers, common_kmers, commons_pct, in_batch, elaps );
            /*
               \tkmer={:016x} "
               "rev={:016x} comp={:016x} "
               "recvomp={:016x} canon={:016x} "
                kmer, rev, comp, revcomp, canon_kmer,
                */
            cerr << format ( "\tkmer.size={}\n", kmers.size () );
            samplefile << format ( "{}\n", natostr ( kmer ) );
            samplefile.flush ();
        }

        const uint64_t h = hash2_na ( canon_kmer );
        uint64_t bucket = h & mask;

        // cerr << format ( "hash={:x} bucket={}\n", h, bucket );

        bool found = false;
        while ( !found && commons[bucket] ) {
            if ( commons[bucket] == canon_kmer ) found = true;

            ++bucket;
            bucket = bucket & mask;
        }

        if ( found || canon_kmer == 0 ) {
            //            cerr << format ( "common {:016x} {}\n",
            //            canon_kmer, natostr ( canon_kmer ) );
            ++common_kmers;
            continue;
        }

        if ( canon_kmer == 0 ) cerr << "Zero?\n";

        kmers.insert ( canon_kmer );
        ++in_batch;
        ++in_batches;

        if ( kmers.size () == BFF_SIZE ) {
            ++total_batches;
            uniq_kmers += kmers.size ();
            dump_filter ( kmers, start_batch, dir, accession );
            start_batch = total_kmers;
            // Handle k-mers spanning two regions
            if ( fseek ( fin, -64, SEEK_CUR ) != 0 ) {
                perror ( "Couldn't rewind file\n" );
                return 1;
            }
            for ( int i = 0; i != 31; ++i ) {
                c = fgetc ( fin );
                kmer = kmerize ( kmer, c );
            }

            in_batch = 0;
        }
    }

    uniq_kmers += kmers.size ();
    dump_filter ( kmers, start_batch, dir, accession );
    ++total_batches;
    cerr << format ( "Finished {}: total={}, commons={} in_batches={} uniqs={} "
                     "batches={} uniq_kmers={}\n",
        accession, total_kmers, common_kmers, in_batches, kmers.size (),
        total_batches, uniq_kmers );


    return 0;
}

int transpose ( const char *manifest, const char *outputfile )
{
    list<string> segment_names;
    char buf[65536];

    ifstream fin ( manifest );
    string line;
    while ( getline ( fin, line ) ) { segment_names.push_back ( line ); }

    cerr << format (
        "Read {} segments from {}\n", segment_names.size (), manifest );
    if ( segment_names.size () != 8 ) {
        cerr << "Should be 8\n";
        return 1;
    }

    string accs = outputfile;
    accs += ".accs";

    FILE *faccs = fopen ( accs.data (), "w" );
    vector<vector<uint8_t>> segments ( 8 );
    size_t row, col;
    cerr << "Loading ";
    for ( row = 0; row != 8; ++row ) {
        string segment = segment_names.front ();
        segment_names.pop_front ();
        cerr << format ( "{} \t", segment );
        fprintf ( faccs, "%s\n", segment.data () );

        FILE *fin = fopen ( segment.data (), "rb" );
        if ( fin == NULL ) [[unlikely]] {
            perror ( "Couldn't open file" );
            return 1;
        }

        if ( setvbuf ( fin, buf, _IOFBF, sizeof ( buf ) ) != 0 ) [[unlikely]] {
            perror ( "setvbuf failed" ); // POSIX
                                         // version
                                         // sets
                                         // errno
            return 1;
        }

        segments[row].reserve ( BLOOM_BITS / 8 );
        for ( col = 0; col != BLOOM_BITS / 8; ++col ) {
            segments[row].push_back ( fgetc ( fin ) );
        }
        fclose ( fin );
        //        cerr << format(" loaded {}\n",
        //        segments[row].size());
    }
    cerr << format ( "Loaded {} segments\n", segments.size () );
    fclose ( faccs );

    cerr << "Transposing...\t";
    vector<uint8_t> transpose;
    transpose.reserve ( BLOOM_BITS * 8 / 8 );

    //       0 1 2 3 ... 2M
    // SRR1  1 0 0 1
    // SRR2  0 1 1 0
    // SRR3  0 1 0 1
    // ...
    // SRR8  0 1 1 1
    for ( col = 0; col != BLOOM_BITS; ++col ) {
        uint8_t coltot = 0;
        for ( row = 0; row != 8; ++row ) {
            const uint8_t v = segments[row][col / 8];
            uint8_t v2 = v & ( 1 << ( col % 8 ) );
            v2 = v2 >> ( col % 8 );
            // coltot = ?rotr(coltot,1); // 63
            // 62 61 ... 0 row 0 -> bit 0
            coltot |= v2 << row;
            if ( v2 ) {
                // cerr << format("row={} col={}
                // v={} v2={} coltot={}\n", row,
                // col, v, v2, coltot);
            }
        }
        //        cerr <<
        //        format("coltot[{:7}]={:064b}\n",
        //        col, coltot);
        transpose.push_back ( coltot );
    }

    cerr << format ( "transpose.size()={}\n", transpose.size () );
    // 0   SRR1=1 SRR2=0 SRR3=1 ... SRR64=0
    // 1   SRR1=0 SRR2=1 SRR3=0 ... SRR64=1
    // 2M  SRR1=1 SRR2=1 SRR3=1 ... SRR64=1

    for ( uint64_t i = 0; i != transpose.size (); ++i ) {
        if ( transpose[i] ) {
            // cerr <<
            // format("transpose[{}]={}\n", i,
            // transpose[i]);
        }
    }
    string trans = outputfile;
    trans += ".trans";
    FILE *fout = fopen ( trans.data (), "wb" );
    if ( setvbuf ( fout, buf, _IOFBF, sizeof ( buf ) ) != 0 ) [[unlikely]] {
        perror ( "setvbuf failed" ); // POSIX version
                                     // sets errno
        return 1;
    }

    const size_t fret
        = fwrite ( transpose.data (), 1, transpose.size (), fout );
    if ( fret != transpose.size () ) [[unlikely]] {
        perror ( "fwrite failed " );
    }

    fclose ( fout );
    return 0;
}

int merge ( const char *left, const char *right, const char *outputfile )
{
    const string left_name = left;
    const string right_name = right;
    const string out_name = outputfile;

    list<string> segment_names;
    char buf[65536];

    const string outaccs = out_name + ".accs";
    FILE *faccs = fopen ( outaccs.data (), "w" );

    const string leftaccs = left_name + ".accs";
    const string rightaccs = right_name + ".accs";

    string line;
    ifstream fleft ( leftaccs );
    while ( getline ( fleft, line ) ) {
        fprintf ( faccs, "%s\n", line.data () );
    }

    ifstream fright ( rightaccs );
    while ( getline ( fright, line ) ) {
        fprintf ( faccs, "%s\n", line.data () );
    }
    fclose ( faccs );

    size_t leftsize = 0;
    size_t rightsize = 0;
    uint8_t *lefts = (uint8_t *)mmap_file ( left_name + ".trans", leftsize );
    uint8_t *rights = (uint8_t *)mmap_file ( right_name + ".trans", rightsize );

    const string outtrans = out_name + ".trans";

    FILE *ftrans = fopen ( outtrans.data (), "wb" );
    if ( setvbuf ( ftrans, buf, _IOFBF, sizeof ( buf ) ) != 0 ) [[unlikely]] {
        perror ( "setvbuf failed" ); // POSIX version
                                     // sets errno
        return 1;
    }

    const uint64_t lstep = leftsize / BLOOM_BITS;
    const uint64_t rstep = rightsize / BLOOM_BITS;

    cerr << format ( "Left {} step is {}, right "
                     "{} step is {} -> {}\n",
        leftaccs, lstep, rightaccs, rstep, out_name );

    for ( size_t i = 0; i != BLOOM_BITS; ++i ) {
        fwrite_unlocked ( lefts, 1, lstep, ftrans );
        fwrite_unlocked ( rights, 1, rstep, ftrans );
        lefts += lstep;
        rights += rstep;
    }

    fclose ( ftrans );
    return 0;
}

int index ( const char *dir, const char *accession )
{
    const string acc = accession;
    const string basedir = dir;

    const uint64_t DUMP_SZ = 48 * 4096;

    int c = 0;
    uint64_t kmer = 0;
    for ( int i = 0; i != 31; ++i ) {
        c = getchar_unlocked ();
        kmer = kmerize ( kmer, c );
    }

    vector<FILE *> fouts ( 4096, NULL );

    vector<vector<uint64_t>> kmers ( 4096 );
    for ( size_t i = 0; i != kmers.size (); ++i ) {
        kmers[i].reserve ( DUMP_SZ );
    }

    uint64_t total_kmers = 0;
    while ( ( c = getchar_unlocked () ) != EOF ) [[likely]] {
        ++total_kmers;
        kmer = kmerize ( kmer, c );

        const uint64_t lsb = kmer & 0xfff;

        kmers[lsb].push_back ( kmer );
        if ( kmers[lsb].size () >= DUMP_SZ ) [[unlikely]] {
            const string f = format ( "{}/{:03x}/{}", basedir, lsb, acc );
            FILE *fout = fouts[lsb];
            if ( fout == NULL ) {
                filesystem::create_directories (
                    format ( "{}/{:03x}", basedir, lsb ) );

                fout = fopen ( f.data (), "wb" );
                if ( fout == NULL ) {
                    perror ( "Couldn't create "
                             "file" );
                    return 1;
                }
                fouts[lsb] = fout;
            }
            const size_t fret = fwrite (
                kmers[lsb].data (), 1, 8 * kmers[lsb].size (), fout );
            if ( fret != 8 * kmers[lsb].size () ) {
                perror ( "fwrite failed " );
            }
            kmers[lsb].clear ();
        }
    }

    for ( int lsb = 0; lsb != 4096; ++lsb ) {
        if ( kmers[lsb].size () == 0 ) { continue; }

        const string f = format ( "{}/{:03x}/{}", basedir, lsb, acc );
        FILE *fout = fouts[lsb];
        if ( fout == NULL ) {
            filesystem::create_directories (
                format ( "{}/{:03x}", basedir, lsb ) );

            fout = fopen ( f.data (), "wb" );
            if ( fout == NULL ) {
                perror ( "Couldn't create file" );
                return 1;
            }
            fouts[lsb] = fout;
        }
        const size_t fret
            = fwrite ( kmers[lsb].data (), 1, 8 * kmers[lsb].size (), fout );
        if ( fret != 8 * kmers[lsb].size () ) { perror ( "fwrite failed " ); }
        kmers[lsb].clear ();
        fclose ( fout );
    }
    cerr << format ( "Indexed {} kmers from {}\n", total_kmers, acc );

    return 0;
}

int query ( const char *index, const char *qstr )
{
    const string index_name = index;
    const string accs = index_name + ".accs";

    const string qry = qstr;
    if ( qry.size () < 32 ) {
        cerr << format ( "Query string too short {}\n", qry.size () );
        return 1;
    }

    vector<string> docs;
    ifstream faccs ( accs );
    string line;
    while ( getline ( faccs, line ) ) { docs.push_back ( line ); }
    cerr << format ( "Loaded {} accesions\n", docs.size () );

    vector<int> counts ( docs.size () );
    // vector <uint8_t> buf(docs.size());

    size_t transsize;
    uint8_t *trans = (uint8_t *)mmap_file ( index_name + ".trans", transsize );

    cerr << format ( "transsize is {}\n", transsize );

    if ( transsize / ( BLOOM_BITS / 8 ) != docs.size () ) {
        cerr << format ( "Size mismatch: transsize={} "
                         "docs.size={}\n",
            transsize, docs.size () );
        return 1;
    }

    const uint64_t docs_bits = transsize / BLOOM_BITS;
    const uint64_t docs_bytes = docs_bits / 8;
    cerr << format ( "transsize={} doc_bits={} "
                     "doc_bytes={}\n",
        transsize, docs_bits, docs_bytes );

    int queries = 0;
    for ( size_t i = 0; i != qry.size () - 32; ++i ) {
        string kmerstr = qry.substr ( i, 32 );
        cerr << format ( "query #{}:{}\t", i + 1, kmerstr );
        const uint64_t kmer = nt2na ( kmerstr );
        const uint64_t h = hash2_na ( kmer );
        const uint64_t bucket = h % BLOOM_BITS;
        cerr << format ( "kmer={} bucket={}\n", kmer, bucket );

        // uint8_t *bits = &trans[bucket *
        // docs_bytes];
        uint8_t *bits = &trans[bucket * docs_bits];
        cerr << format ( "bits={:08b}\n", bits[0] );
        for ( size_t b = 0; b != docs.size (); ++b ) {
            uint8_t v = bits[b / 8];
            v &= ( 1 << ( b % 8 ) );
            v = v >> ( b % 8 ) & 1;
            cerr << format ( "b={} v={:b}\n", b, v );

            counts[b] += v;
        }
        ++queries;
    }

    for ( size_t i = 0; i != docs.size (); ++i ) {
        cerr << format ( "i={} {} {}\n", i, counts[i], docs[i] );
    }
    cerr << format ( "{} queries\n", queries );

    return 0;
}

struct RefMatch {
    uint64_t idx = 0;
    uint64_t len = 0;
    double bene = 0.0;
    char type = 'X'; // FRCO
};

static RefMatch ref_search_fwd ( const char *refs, size_t refs_size,
    const uint64_t *ref_dict, const char *in, const uint64_t in_sz,
    uint64_t idx, int64_t prev_match )
{
    uint64_t na = 0;
    for ( auto i = 0; i != 20; ++i ) na = kmerize ( na, in[idx + i] );

    // cerr << format ( "\t{} Fwd Searching for
    // {}...\n", idx, natostr ( na ) );
    const uint64_t hash = murmur64 ( na & MASK );
    uint64_t bucket = hash % MOD;
    double best_bene = 0.0;
    uint64_t best_idx = 0;
    uint64_t best_len = 0;

    while ( ref_dict[bucket] ) {
        uint64_t in_idx = idx;
        uint64_t poss_idx = ref_dict[bucket];
        int64_t matchlen = 0;

        while ( in_idx + matchlen < in_sz && poss_idx + matchlen < refs_size
            && refs[poss_idx + matchlen] == in[in_idx + matchlen] ) {
            ++matchlen;
        }

        if ( matchlen >= 10 ) {
            /*
            cerr << format (
                "\tidx={} fwd match @ {}
            matchlen={} bucket={},
            best_len={}\n", idx, poss_idx,
            matchlen, bucket, best_len );
                */
            ssize_t delta = poss_idx - prev_match;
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
    rm.type = 'F';

    return rm;
}

static RefMatch ref_search_comp ( const char *refs, size_t refs_size,
    const uint64_t *ref_dict, const char *in, const uint64_t in_sz,
    uint64_t idx, int64_t prev_match )
{
    uint64_t na = 0;
    for ( auto i = 0; i != 20; ++i ) na = kmerize ( na, in[idx + i] );

    na = complement ( na );

    // cerr << format ( "\t{} Comp Searching for {}...\n", idx, natostr ( na ));

    const uint64_t hash = murmur64 ( na & MASK );
    uint64_t bucket = hash % MOD;
    double best_bene = 0.0;
    uint64_t best_idx = 0;
    uint64_t best_len = 0;

    while ( ref_dict[bucket] ) {
        uint64_t in_idx = idx;
        uint64_t poss_idx = ref_dict[bucket];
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
    const uint64_t *ref_dict, const char *in,
    __attribute__ ( ( __unused__ ) ) const uint64_t in_sz, uint64_t idx,
    int64_t prev_match )
{
    uint64_t na = 0;
    for ( auto i = 0; i != 20; ++i ) na = kmerize ( na, in[idx + i] );
    // cerr << format ( "\nrev fwd is {}\n", natostr ( na ) );
    na = reverse_na ( na ) >> 24;
    // cerr << format ( "rev {:x} is {}\n", na, natostr ( na ) );
    // cerr << format ( "rev={}\n", natostr ( reverse_na ( na ) ) );

    const uint64_t hash = murmur64 ( na & MASK );
    uint64_t bucket = hash % MOD;
    double best_bene = 0.0;
    uint64_t best_idx = 0;
    uint64_t best_len = 0;

    // if ( !ref_dict[bucket] ) cerr << format ( "Miss {}\n", bucket );
    while ( ref_dict[bucket] ) {
        // cerr << format ( "rev pos @[{}]={}\n", bucket, ref_dict[bucket] );

        uint64_t in_idx = idx + 20;
        uint64_t poss_idx = ref_dict[bucket];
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
    const uint64_t *ref_dict, const char *in,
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

    const uint64_t hash = murmur64 ( na & MASK );
    uint64_t bucket = hash % MOD;
    double best_bene = 0.0;
    uint64_t best_idx = 0;
    uint64_t best_len = 0;

    // if ( !ref_dict[bucket] ) cerr << format ( "Miss {}\n", bucket );
    while ( ref_dict[bucket] ) {
        // cerr << format ( "rev pos @[{}]={}\n", bucket, ref_dict[bucket] );

        uint64_t in_idx = idx + 20;
        uint64_t poss_idx = ref_dict[bucket];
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

const vector<string> load_context_12 ( const char *fname )
{
    vector<string> contexts;
    contexts.reserve ( 1 << 24 );

    ifstream fin ( fname );
    string str;
    while ( getline ( fin, str ) ) { contexts.push_back ( str ); }

    cerr << format ( "Loaded {} contexts from {}\n", contexts.size (), fname );

    return contexts;
}

int context12 (
    const vector<string> &contexts, const string &prev12, const char actual )
{
    if ( prev12.size () != 12 ) {
        cerr << "Size must be 12\n";
        return -1;
    }

    // TODO: Replace with kmerize
    string l ( 20, 'A' );
    l += prev12;
    uint64_t na = nt2na ( l );
    auto guesses = contexts[na];
    size_t ord = guesses.find ( actual );
    cerr << format ( "\t\tlooking up {}, {} = "
                     "{} {} actual={} {}\n",
        prev12, l, na, guesses, actual, ord );
    return ord;
}

int compress ( const string &reference, const string &fname )
{
    size_t in_sz, ref_sz, hash_sz;
    auto contexts = load_context_12 ( "/panfs/"
                                      "traces01.be-md.ncbi.nlm.nih.gov/"
                                      "strides-analytics/context_12.out" );
    char *refs = (char *)mmap_file ( reference, ref_sz );
    // const string
    // refhash=reference+".hashtbl";
    uint64_t *ref_dict
        = (uint64_t *)mmap_file ( reference + ".hashtbl", hash_sz );
    char *in = (char *)mmap_file ( fname, in_sz );

    madvise ( (void *)in, in_sz, MADV_SEQUENTIAL );
    madvise ( (void *)refs, ref_sz, MADV_RANDOM );
    madvise ( (void *)ref_dict, hash_sz, MADV_RANDOM );

    // ops, lits, offs, lens
    FILE *fop = fopen ( ( fname + "_ops" ).data (), "wb" );
    FILE *flit = fopen ( ( fname + "_justlits" ).data (), "wb" );
    FILE *fcontext = fopen ( ( fname + "_context" ).data (), "wb" );
    FILE *flen = fopen ( ( fname + "_ref_lens" ).data (), "wb" );
    FILE *fdelta = fopen ( ( fname + "_ref_delta" ).data (), "wb" );

    int64_t prev_match = 0;
    size_t idx = 0;
    while ( idx <= in_sz - 1 ) {
        // benes are nucleotides/bit
        double rep_bene = 0.0;

        char rep_base = '\0';
        uint64_t rep_len = 0;

        if ( idx % 1'000'000 == 0 ) [[unlikely]] {
            cerr << format ( "idx={} {:.4}%\n", idx, 100.0 * idx / in_sz );
        }

        // RLE
        rep_base = in[idx];
        while ( idx + rep_len < in_sz && in[idx + rep_len] == rep_base ) {
            ++rep_len;
        }
        const double rep_bits
            = 8.5 + 1.2 * log2 ( rep_len ) + 2.1; // Only worthwhile >=10
        rep_bene = rep_len / rep_bits;
        // If not IUPAC, must use
        if ( rep_base != 'A' && rep_base != 'C' && rep_base != 'G'
            && rep_base != 'T' ) {
            rep_bene = INFINITY;
        }

        // Reference
        RefMatch fwd = {}, rev = {}, comp = {}, revcomp = {};

        // Not near end of accession
        double match_bene = 0.0;
        RefMatch best_match = {};
        if ( idx > 32 && idx < ( in_sz - 32 ) && rep_len <= 20 ) [[likely]] {
            fwd = ref_search_fwd (
                refs, ref_sz, ref_dict, in, in_sz, idx, prev_match );
            comp = ref_search_comp (
                refs, ref_sz, ref_dict, in, in_sz, idx, prev_match );
            // rev = ref_search_rev ( refs,
            // ref_dict, in, in_sz, idx,
            // prev_match
            // ); revcomp = ref_search_revcomp(
            // refs, ref_dict, in, in_sz, idx,
            // prev_match );

            match_bene = max ( match_bene, fwd.bene );
            match_bene = max ( match_bene, rev.bene );
            match_bene = max ( match_bene, comp.bene );
            match_bene = max ( match_bene, revcomp.bene );
            if ( match_bene >= 0.0 )
                cerr << format ( "match_bene={} fwd={}@{} "
                                 "rev={} comp={} ({}) {}\n",
                    match_bene, fwd.len, fwd.idx, rev.len, comp.len, comp.bene,
                    comp.type );

            if ( match_bene <= fwd.bene ) {
                best_match = fwd;
            } else if ( match_bene <= rev.bene ) {
                best_match = rev;
            } else if ( match_bene <= comp.bene ) {
                best_match = comp;
            } else if ( match_bene <= revcomp.bene ) {
                best_match = revcomp;
            }
        }

        double lit_bene = 1.0 / 1.6;
        /*
        if ( best_match.bene > 0 ) {
            // realistically, we'll see 4-5
        literals before R/RLE lit_bene =
        best_match.len / ( 1.6 * best_match.len
        );
        }
        */
        cerr << format ( "lit_bene={}\n", lit_bene );

        double best_bene = 0.0;
        best_bene = max ( best_bene, rep_bene );
        best_bene = max ( best_bene, lit_bene );
        best_bene = max ( best_bene, match_bene );

        // Ops are P (repeat) L (literal) F
        // (forward) O (cOmplement) R //
        // (Reverse)
        if ( rep_bene >= best_bene ) {
            /*
            int lit;
            switch ( rep_base ) {
            case 'A': lit = 0; break;
            case 'C': lit = 1; break;
            case 'G': lit = 2; break;
            case 'T': lit = 3; break;
            case 'N': lit = 4; break;
            default: cerr << format ( "Unknown
            lit: {}\n", rep_base ); return 1;
            }
            */
            fprintf ( fop, "P%c%s", rep_base, int2bin ( rep_len ).data () );
            // cout << format ( "RLE {}{}\n",
            // rep_base, rep_len );
            cout << format ( "\nRLE {}\n", rep_len );

            idx += rep_len;
        } else if ( lit_bene >= best_bene ) {
            string prev12;
            if ( idx >= 12 ) [[likely]] {
                prev12 = string ( in + idx - 12, 12 );
            } else {
                prev12 = "AAAAAAAAAAAA";
            }

            // char lit = in[idx]; //
            // context12(contexts, prev12,
            // in[idx]);
            char lit = context12 ( contexts, prev12, in[idx] );
            cout << format ( "{}", lit );
            // fputc ( lit, fop );
            // fputc(in[idx], fop);
            // fputc(in[idx],flit);
            fputc ( 'L', fop ); // Distinguisn
                                // non-IUPAC
                                // from opcodes
            fputc ( '0' + lit, fcontext );
            fputc ( in[idx], flit );

            idx += 1;
        } else if ( match_bene >= best_bene ) {
            ssize_t delta = best_match.idx - prev_match;
            // cout << format ( "HIT:{},{}
            // {}\n", best_match.idx,
            // best_match.len, best_match.type
            // );
            cout << format ( "\nMatch {}\n", best_match.len );
            fputc ( best_match.type, fop );
            // , not necessary if negative delta
            fprintf ( fdelta, "%s,", int2bin ( delta ).data () );
            fprintf ( flen, "%s,", int2bin ( best_match.len - 18 ).data () );
            prev_match = best_match.idx + best_match.len - 1;

            idx += best_match.len;
        } else {
            cerr << "Huh\n";
        }
    }

    fclose ( fop );
    // fclose(flit);
    fclose ( flen );
    fclose ( fdelta );

    return 0;
}

void emit_varint ( uint64_t v, FILE *fop )
{
    uint8_t op = 0;

    do {
        if ( v >= 128 ) {
            op = 0b1000'0000;
        } else {
            op = 0b0000'0000;
        }
        op |= ( v & 0b0111'1111 );
        if ( DEBUG ) cerr << format ( "  emit_varint v={} op={}\n", v, op );
        fputc ( op, fop );
        v = v >> 7;
    } while ( v );
}

void emit_varint_zstd ( uint64_t v, string &ops )
{
    uint8_t op = 0;
    size_t bytes = 0;

    if ( DEBUG ) cerr << format ( "  emit_varint value={}", v );
    do {
        if ( v >= 128 ) {
            op = 0b1000'0000;
        } else {
            op = 0b0000'0000;
        }
        op |= ( v & 0b0111'1111 );
        ops.push_back ( op );
        ++bytes;
        v = v >> 7;
    } while ( v );
    if ( DEBUG ) cerr << format ( " bytes={}\n", bytes );
}

size_t read_varint ( const uint8_t *in, size_t &idx )
{
    size_t v = 0;
    uint8_t shift = 0;
    while ( true ) {
        uint8_t op = in[idx];
        // cerr << format ( "read_varint op={:x}
        // idx={} v={}\n", op, idx, v );
        ++idx;

        if ( op >= 128 ) { // more to come
            op &= 0b0111'1111;
            size_t v2 = op;
            v += ( v2 << shift );
            shift += 7;
        } else {
            size_t v2 = op;
            v += ( v2 << shift );
            // cerr << format ( "returning
            // v={}\n", v );
            return v;
        }
    }
}

void emit_oplen ( uint8_t op, uint64_t len, FILE *fop )
{
    // op is first 3 bits
    // len is next 5, 0..30 = len, 31=varint
    if ( len <= 30 ) {
        op |= len;
        if ( DEBUG )
            cerr << format ( "\temit_oplen short op={:x} "
                             "len={} pos={}\n",
                op, len, ftell ( fop ) );
        fputc ( op, fop );
    } else {
        if ( DEBUG )
            cerr << format ( "\temit_oplen long op={:x} "
                             "len={} pos={}\n",
                op, len, ftell ( fop ) );
        op |= 0b000'11111; // 31
        fputc ( op, fop );
        emit_varint ( len - 31, fop );
    }
}

void emit_oplen_zstd ( uint8_t op, const uint64_t len, string &ops )
{
    // ops.push_back ( '$' );
    // op is first 3 bits
    // len is next 5, 0..30 = len, 31=varint
    if ( len <= 30 ) {
        op |= len;
        ops.push_back ( op );
        if ( DEBUG )
            cerr << format ( "\temit_oplen short op={:x} "
                             "len={}\n",
                op, len );
    } else {
        op |= 0b000'11111; // 31
        ops.push_back ( op );
        if ( DEBUG )
            cerr << format ( "\temit_oplen long op={:x} "
                             "len={}\n",
                op, len );
        emit_varint_zstd ( len - 31, ops );
    }
}

size_t read_oplen ( const uint8_t *in, size_t &idx )
{
    size_t v = in[idx] & 0b000'11111;
    // cerr << format ( "read_oplen {}\n", v );
    ++idx;
    if ( v <= 30 ) return v;

    return read_varint ( in, idx ) + 31;
}

void emit_lits ( string &lits, FILE *fop )
{
    if ( lits.empty () ) {
        cerr << format ( "Lits empty\n" );
        abort ();
    }
    if ( lits.size () > 65 * 4 ) {
        cerr << format ( "Lits too long\n" );
        abort ();
    }

    if ( lits.size () % 4 != 0 ) {
        cerr << format ( "Lits not 4\n" );
        abort ();
    }

    size_t start = ftell ( fop );
    uint8_t op = 0b01 << 6;
    op |= lits.size ();
    fputc ( op, fop );

    op = 0;
    for ( size_t i = 0; i != lits.size (); i += 4 ) {
        op = kmerize ( op, lits[i + 0] );
        op = kmerize ( op, lits[i + 1] );
        op = kmerize ( op, lits[i + 2] );
        op = kmerize ( op, lits[i + 3] );
        fputc ( op, fop );
        op = 0;
    }

    if ( DEBUG )
        cout << format ( "Emitting {} literals\t({} "
                         "bytes)\n",
            lits.size (), ftell ( fop ) - start );

    lits.clear ();
}


void emit_acgts ( string &lits, FILE *fop )
{
    if ( lits.empty () ) return;

    // size_t start = ftell ( fop );

    uint8_t op = 0;
    if ( lits.size () == 1 ) {
        op = 0b000'00000; // 000 0
        op = kmerize ( op, lits[0] );
        fputc ( op, fop );
    } else if ( lits.size () == 2 ) {
        op = 0b000'10000; // 000 1
        op = kmerize ( op, lits[0] );
        op = kmerize ( op, lits[1] );
        fputc ( op, fop );
    } else // 3..
    {
        op = 0b0010'0000; // 010 = 0x20
        emit_oplen ( op, lits.size () - 3, fop );
        op = 0;
        size_t i = 0;
        while ( i != lits.size () ) {
            op = kmerize ( op, lits[i] );
            ++i;
            if ( i % 4 == 0 ) {
                fputc ( op, fop );
                op = 0;
            }
        }
        if ( i % 4 != 0 ) fputc ( op, fop );
    }
    if ( DEBUG ) cout << format ( "ACGTs: {}\n", lits.size () );

    lits.clear ();
}

void emit_acgts_zstd ( string &lits, string &ops )
{
    if ( lits.empty () ) return;

    if ( DEBUG ) cout << format ( "ACGTs: {}\t{}\n", lits.size (), lits );

    // size_t start = ops.size ();
    uint8_t op = 0;
    if ( lits.size () == 1 ) {
        // ops.push_back ( '$' );
        op = kmerize ( op, lits[0] );
        op |= 0b000'00000; // 000 0
        ops.push_back ( op );
    } else if ( lits.size () == 2 ) {
        // ops.push_back ( '$' );
        op = kmerize ( op, lits[0] );
        op = kmerize ( op, lits[1] );
        op |= 0b000'10000; // 000 1
        ops.push_back ( op );
    } else // 3..
    {
        op = 0b0010'0000; // 010 = 0x20
        emit_oplen_zstd ( op, lits.size () - 3, ops );
        op = 0;
        size_t i = 0;
        while ( i != lits.size () ) {
            op = kmerize ( op, lits[i] );
            ++i;
            if ( i % 4 == 0 ) {
                ops.push_back ( op );
                op = 0;
            }
        }
        if ( i % 4 != 0 ) ops.push_back ( op );
    }

    lits.clear ();
}

int compress_byte ( const string &reference, const string &fname )
{
    size_t in_sz = 0, ref_sz = 0, hash_sz = 0;
    char *refs = (char *)mmap_file ( reference, ref_sz );
    uint64_t *ref_dict
        = (uint64_t *)mmap_file ( reference + ".hashtbl", hash_sz );
    char *in = (char *)mmap_file ( fname, in_sz );

    madvise ( (void *)in, in_sz, MADV_SEQUENTIAL );
    madvise ( (void *)refs, ref_sz, MADV_RANDOM );
    madvise ( (void *)ref_dict, hash_sz, MADV_RANDOM );

    // ops, lits, offs, lens
    FILE *fop = fopen ( ( fname + "_byte" ).data (), "wb" );

    int64_t prev_match = 0;
    size_t idx = 0;
    string lits;
    while ( idx <= in_sz - 1 ) {
        if ( idx % 1'000'000 == 0 ) [[unlikely]] {
            cerr << format ( "idx={} {:.4}%\n", idx, 100.0 * idx / in_sz );
        }

        char rep_base = '\0';
        uint64_t rep_len = 0;

        // RLE
        rep_base = in[idx];
        while ( idx + rep_len < in_sz && in[idx + rep_len] == rep_base
            && rep_len <= 64 ) {
            ++rep_len;
        }
        bool must_rle = false;
        // If not IUPAC, must use
        if ( rep_base != 'A' && rep_base != 'C' && rep_base != 'G'
            && rep_base != 'T' ) {
            must_rle = true;
        }

        if ( idx >= in_sz - 4 ) // Near end,
                                // can't consume
                                // 4 literals
            must_rle = true;

        // Reference
        RefMatch fwd = {}, rev = {}, comp = {}, revcomp = {};

        // Not near end of accession
        RefMatch best_match = {};
        if ( idx < ( in_sz - 32 ) ) [[likely]] {
            fwd = ref_search_fwd (
                refs, ref_sz, ref_dict, in, in_sz, idx, prev_match );
            comp = ref_search_comp (
                refs, ref_sz, ref_dict, in, in_sz, idx, prev_match );

            double match_bene = 0.0;
            match_bene = max ( match_bene, fwd.bene );
            match_bene = max ( match_bene, rev.bene );
            match_bene = max ( match_bene, comp.bene );
            match_bene = max ( match_bene, revcomp.bene );
            if ( match_bene >= 0.0 )
                cerr << format ( "match_bene={} fwd={}@{} "
                                 "rev={} comp={} ({}) {}\n",
                    match_bene, fwd.len, fwd.idx, rev.len, comp.len, comp.bene,
                    comp.type );

            if ( match_bene <= fwd.bene ) {
                best_match = fwd;
            } else if ( match_bene <= rev.bene ) {
                best_match = rev;
            } else if ( match_bene <= comp.bene ) {
                best_match = comp;
            } else if ( match_bene <= revcomp.bene ) {
                best_match = revcomp;
            }
        }


        // Ops are P (repeat) L (literal) F
        // (forward) O (cOmplement) R //
        // (Reverse)
        uint8_t op = 0;
        if ( must_rle || rep_len >= 8 ) // TODO
                                        // Tune
        {
            if ( lits.size () ) emit_lits ( lits, fop );
            cout << format (
                "RLE {} of {} must={}\n", rep_len, rep_base, must_rle );
            if ( rep_len == 0 || rep_len > 65 ) {
                cerr << format ( "Bogus rep_len {}\n", rep_len );
                return 1;
            }

            op = 0b00 << 6;
            op |= rep_len;
            fputc ( op, fop );
            fputc ( rep_base, fop );

            idx += rep_len;
        } else if ( best_match.len >= 20 ) { // TODO Tune
            if ( best_match.type == 'F' )
                op = 0b10 << 6;
            else if ( best_match.type == 'O' )
                op = 0b11 << 6;
            else {
                cerr << format ( "Unknown match_type {}\n", best_match.type );
            }
            ssize_t delta = best_match.idx - prev_match;
            // 20..83 -> 0..63
            if ( best_match.len < 20 ) {
                cerr << format ( "match_len too short {}\n", best_match.len );
                return 1;
            }
            // best_match.len = min (
            // best_match.len, (uint64_t)84 );
            if ( lits.size () ) emit_lits ( lits, fop );
            cout << format ( "Match len={} @ {} delta={}, "
                             "prev_match={}\n",
                best_match.len, best_match.idx, delta, prev_match );

            prev_match = best_match.idx + best_match.len - 1;
            idx += best_match.len;

            size_t bytes = 2; // op/short length
            best_match.len -= 20;
            op |= best_match.len % 64;
            if ( best_match.len >= 64 ) {
                bytes += 2; // long length
                fputc ( best_match.len % 256, fop );
                fputc ( best_match.len / 256, fop );
                // TODO: Handle next segment
            }
            fputc ( op, fop );
            // varint delta
            uint8_t d1 = 0b0000'0000;
            // Final Sign 6
            if ( delta < 0 ) {
                d1 |= 0b0100'0000;
                delta = -delta;
            }
            if ( delta < 64 ) d1 |= 0b1000'0000;
            d1 |= delta % 64;
            delta /= 64;
            fputc ( d1, fop );
            // Final 7
            while ( delta > 0 ) {
                d1 = delta % 128;
                if ( delta <= 128 )
                    d1 |= 0b1000'0000; // final
                                       // bit
                                       // set
                delta /= 128;
                fputc ( d1, fop );
                ++bytes;
            }
            cerr << format ( "match output bytes={}\n", bytes );
        } else {
            // RLE should prevent being near end
            // of in
            // TODO: Check that all ACGT
            lits += in[++idx];
            lits += in[++idx];
            lits += in[++idx];
            lits += in[++idx];

            idx += 4;
            if ( lits.size () == 64 ) emit_lits ( lits, fop );
        }
    }

    if ( lits.size () ) emit_lits ( lits, fop );
    fclose ( fop );

    return 0;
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

int compress_match ( const string &reference, const string &fname )
{
    size_t in_sz = 0, ref_sz = 0, hash_sz = 0;
    char *refs = (char *)mmap_file ( reference, ref_sz );
    uint64_t *ref_dict
        = (uint64_t *)mmap_file ( reference + ".hashtbl", hash_sz );
    char *in = (char *)mmap_file ( fname, in_sz );

    madvise ( (void *)in, in_sz, MADV_SEQUENTIAL );
    madvise ( (void *)refs, ref_sz, MADV_RANDOM );
    madvise ( (void *)ref_dict, hash_sz, MADV_RANDOM );

    // ops, lits, offs, lens
    FILE *fop = fopen ( ( fname + "_match" ).data (), "wb" );

    // bene is symbols/bit
    int64_t prev_match = 0;
    size_t idx = 0;
    while ( idx < in_sz ) {
        if ( false || idx % 1'000'000 == 0 ) [[unlikely]] {
            cerr << format ( "idx={} {:.4}%\n", idx, 100.0 * idx / in_sz );
        }

        // Reference
        {
            RefMatch best_match = {};
            double match_bene = 0.0;
            if ( isACGT ( in[idx] ) ) // ref_search
                                      // will compare
                                      // subsequent
                                      // characters
            {
                // Not near end of accession
                if ( idx > 32 && idx < ( in_sz - 32 ) ) [[likely]] {
                    RefMatch fwd = {}, rev = {}, comp = {}, revcomp = {};

                    fwd = ref_search_fwd (
                        refs, ref_sz, ref_dict, in, in_sz, idx, prev_match );
                    comp = ref_search_comp (
                        refs, ref_sz, ref_dict, in, in_sz, idx, prev_match );
                    rev = ref_search_rev (
                        refs, ref_sz, ref_dict, in, in_sz, idx, prev_match );
                    revcomp = ref_search_revcomp (
                        refs, ref_sz, ref_dict, in, in_sz, idx, prev_match );

                    match_bene = max ( match_bene, fwd.bene );
                    match_bene = max ( match_bene, comp.bene );
                    match_bene = max ( match_bene, rev.bene );
                    match_bene = max ( match_bene, revcomp.bene );
                    if ( match_bene > 0.0 )

                        cerr << format ( "\tmatch_bene={} "
                                         "fwd={}@{}={} "
                                         "rev={}@{}={} "
                                         "comp={}@{}={} "
                                         "recvomp={}@{}={}"
                                         "\n",
                            match_bene, fwd.len, fwd.idx, fwd.bene, rev.len,
                            rev.idx, rev.bene, comp.len, comp.idx, comp.bene,
                            revcomp.len, revcomp.idx, revcomp.bene );


                    if ( match_bene <= fwd.bene ) {
                        best_match = fwd;
                    } else if ( match_bene <= rev.bene ) {
                        best_match = rev;
                    } else if ( match_bene <= comp.bene ) {
                        best_match = comp;
                    } else if ( match_bene <= revcomp.bene ) {
                        best_match = revcomp;
                    }
                }
            }

            if ( best_match.len >= 20 ) {
                /*
                uint8_t op = 0;
                switch ( best_match.type ) {
                case 'F': op = 0b100'00000;
                break; case 'R': op =
                0b101'00000; break; case 'C': op
                = 0b110'00000; break; case 'O':
                op = 0b111'00000; break;
                default:
                    cerr << format (
                        "Unknown match_type
                {}\n", best_match.type ); abort
                ();
                }
                */

                /*
                                fputc ( '\0', fop );
                                fputc ( best_match.type, fop );
                                emit_varint ( best_match.len, fop );
                */
                ssize_t delta = best_match.idx - prev_match;
                prev_match = best_match.idx + best_match.len - 1;

                cout << format ( "idx={} Match: type {} len={} @ "
                                 "{} delta={}\n",
                    idx, best_match.type, best_match.len, best_match.idx,
                    delta );

                if ( delta < 0 )
                    delta = ( delta * -2 ) + 1; // negative=odd
                                                // -1=3, -2=5,
                                                // -3=7,
                                                // ...
                else
                    delta = delta * 2; // positive=even
                                       // 0=2, 1=4, 2=6,
                                       // ....

                //               emit_varint ( delta, fop );

                idx += best_match.len;
                continue;
            }
        }

        //        fputc ( in[idx], fop );
        idx += 1;
    }

    fclose ( fop );

    return 0;
}

int compress_file ( const string &reference, const string &fname )
{
    size_t in_sz = 0, ref_sz = 0, hash_sz = 0;
    char *refs = (char *)mmap_file ( reference, ref_sz );
    uint64_t *ref_dict
        = (uint64_t *)mmap_file ( reference + ".hashtbl", hash_sz );
    char *in = (char *)mmap_file ( fname, in_sz );

    madvise ( (void *)in, in_sz, MADV_SEQUENTIAL );
    madvise ( (void *)refs, ref_sz, MADV_RANDOM );
    madvise ( (void *)ref_dict, hash_sz, MADV_RANDOM );

    // ops, lits, offs, lens
    FILE *fop = fopen ( ( fname + "_byte" ).data (), "wb" );

    size_t fret = fwrite ( BADMAGIC, 1, 8, fop );
    if ( fret != 8 ) {
        perror ( "fwrite failed " );
        return 1;
    }
    fret = fwrite ( &in_sz, 1, 8, fop );
    if ( fret != 8 ) {
        perror ( "fwrite failed " );
        return 1;
    }

    // bene is symbols/bit
    int64_t prev_match = 0;
    size_t idx = 0;
    string acgts;

    uint32_t comp_size = 0;
    uint32_t uncomp_size = 0;
    size_t comp_start = ftell ( fop );
    size_t uncomp_start = 0;

    // 8MAGIC 8SIZE 4comp_size 4uncomp_size ...
    //              ^ comp_start ^ comp_end
    fret = fwrite ( &comp_size, 1, 4,
        fop ); // Fill in later
    fret = fwrite ( &uncomp_size, 1, 4, fop );
    while ( idx < in_sz ) {
        if ( ( idx - uncomp_start ) >= 10'000'000 || idx == in_sz - 1 )
            [[unlikely]] {
            emit_acgts ( acgts, fop );
            size_t comp_end = ftell ( fop );
            fseek ( fop, comp_start, SEEK_SET );

            comp_size = (uint32_t)( comp_end - comp_start );
            fwrite ( &comp_size, 1, 4, fop );

            uncomp_size = idx - uncomp_start;
            fwrite ( &uncomp_size, 1, 4, fop );
            uncomp_start = idx;

            cerr << format ( "idx={} {:.4}% comp_end={}", idx,
                100.0 * idx / in_sz, comp_end );
            cerr << format ( "\tcomp_start={} comp_size={}, "
                             "uncomp_size={} ratio={:.2}%\n",
                comp_start, comp_size, uncomp_size,
                100.0 * comp_size / uncomp_size );

            fseek ( fop, 0, SEEK_END );
            comp_start = ftell ( fop );
            uint32_t zero = 0;
            fret = fwrite ( &zero, 1, 4,
                fop ); // Fill in later
            fret = fwrite ( &zero, 1, 4, fop );
            cerr << format ( "Writing block of "
                             "uncomp_size={} comp_size={}\n",
                uncomp_size, comp_size );

            // Reset state
            prev_match = 0;
        }

        {
            // RLE
            char rep_base = '\0';
            uint64_t rep_len = 0;
            rep_base = in[idx];
            while ( idx + rep_len < in_sz && in[idx + rep_len] == rep_base ) {
                ++rep_len;
            }

            if ( ( !isACGT ( rep_base ) && rep_len > 4 )
                || ( isACGT ( rep_base ) && rep_len >= 8 ) ) {
                emit_acgts ( acgts, fop );

                if ( DEBUG )
                    cout << format ( "Emitting RLE {} "
                                     "{}\t({} bytes)\n",
                        rep_base, rep_len, rep_len + 1 );

                uint8_t op = 0b011'00000;
                emit_oplen ( op, rep_len - 1, fop );
                fputc ( rep_base, fop );
                idx += rep_len;

                continue;
            }
        }

        {
            // ASCII literals
            uint64_t lits_len = 0;
            while ( lits_len < 1000 && idx + lits_len < in_sz
                && !isACGT ( in[idx + lits_len] ) ) {
                ++lits_len;
            }

            if ( lits_len > 0 ) {
                emit_acgts ( acgts, fop );

                if ( DEBUG )
                    cout << format ( "Emitting ASCII: "
                                     "{}\t({} bytes)\n",
                        lits_len, lits_len + 1 );

                uint8_t op = 0b010'00000;
                emit_oplen ( op, lits_len - 1, fop );
                for ( size_t i = 0; i != lits_len; ++i )
                    fputc ( in[idx + i], fop );
                idx += lits_len;

                continue;
            }
        }

        // Reference
        {
            RefMatch best_match = {};
            double match_bene = 0.0;
            if ( isACGT ( in[idx] ) ) // ref_search
                                      // will compare
                                      // subsequent
                                      // characters
            {
                // Not near end of accession
                if ( idx < ( in_sz - 32 ) ) [[likely]] {
                    RefMatch fwd = {}, rev = {}, comp = {}, revcomp = {};

                    fwd = ref_search_fwd (
                        refs, ref_sz, ref_dict, in, in_sz, idx, prev_match );
                    comp = ref_search_comp (
                        refs, ref_sz, ref_dict, in, in_sz, idx, prev_match );

                    match_bene = max ( match_bene, fwd.bene );
                    match_bene = max ( match_bene, rev.bene );
                    match_bene = max ( match_bene, comp.bene );
                    match_bene = max ( match_bene, revcomp.bene );
                    if ( match_bene >= 0.0 )
                        if ( DEBUG )
                            cerr << format ( "\tmatch_bene={"
                                             "} fwd={}@{} "
                                             "rev={} "
                                             "comp={} ({}) "
                                             "{}\n",
                                match_bene, fwd.len, fwd.idx, rev.len, comp.len,
                                comp.bene, comp.type );

                    if ( match_bene <= fwd.bene ) {
                        best_match = fwd;
                    } else if ( match_bene <= rev.bene ) {
                        best_match = rev;
                    } else if ( match_bene <= comp.bene ) {
                        best_match = comp;
                    } else if ( match_bene <= revcomp.bene ) {
                        best_match = revcomp;
                    }
                }
            }

            ssize_t delta = best_match.idx - prev_match;
            // Assume in middle of literal
            // To beat:
            // varint(20) must fit in 2 bytes
            // (1+1+2) varint(24) must fit in 3
            // bytes (1+1+3) varint(28) must fit
            // in 4 bytes (1+1+4) varint(32)
            // must fit in 5 bytes (1+1+5),
            // which it always will
            if ( ( best_match.len >= 20 && llabs ( delta ) < ( 1 << 13 ) )
                || ( best_match.len >= 24 && llabs ( delta ) < ( 1 << 20 ) ) ||
                // ( best_match.len >= 28 &&
                // llabs ( delta ) < ( 1 << 27 )
                // ) ||
                ( best_match.len >= 32 ) ) {
                emit_acgts ( acgts, fop );

                size_t start = ftell ( fop );
                uint8_t op = 0;
                switch ( best_match.type ) {
                case 'F': op = 0b100'00000; break;
                case 'R': op = 0b101'00000; break;
                case 'C': op = 0b110'00000; break;
                case 'O': op = 0b111'00000; break;
                default:
                    cerr << format ( "Unknown match_type "
                                     "{}\n",
                        best_match.type );
                    abort ();
                }
                emit_oplen ( op, best_match.len - 20, fop );
                ssize_t delta = best_match.idx - prev_match;
                prev_match = best_match.idx + best_match.len - 1;

                if ( DEBUG )
                    cout << format ( "Match: type {} "
                                     "op={:x} len={} @ {} "
                                     "delta={}\t",
                        best_match.type, op, best_match.len, best_match.idx,
                        delta );

                if ( delta < 0 )
                    delta = ( delta * -2 ) + 1; // negative=odd
                                                // -1=3, -2=5,
                                                // -3=7,
                                                // ...
                else
                    delta = delta * 2; // positive=even
                                       // 0=2, 1=4, 2=6,
                                       // ....

                if ( DEBUG )
                    cout << format ( "\t({} bytes)\n", ftell ( fop ) - start );
                emit_varint ( delta, fop );

                idx += best_match.len;
                continue;
            }
        }

        // ACGT literal
        if ( isACGT ( in[idx] ) ) {
            acgts += in[idx];
            idx += 1;

            // Might as well fill the byte
            if ( acgts.size () > 2 && ( acgts.size () % 4 != 0 ) && idx < in_sz
                && isACGT ( in[idx] ) )
                acgts += in[idx++];
            if ( acgts.size () > 2 && ( acgts.size () % 4 != 0 ) && idx < in_sz
                && isACGT ( in[idx] ) )
                acgts += in[idx++];
            if ( acgts.size () > 2 && ( acgts.size () % 4 != 0 ) && idx < in_sz
                && isACGT ( in[idx] ) )
                acgts += in[idx++];

            if ( acgts.size () >= 1'000'000 ) // reduce memory
                emit_acgts ( acgts, fop );
        }
    }

    emit_acgts ( acgts, fop );

    size_t comp_end = ftell ( fop );
    fseek ( fop, comp_start, SEEK_SET );

    comp_size = (uint32_t)( comp_end - comp_start );
    fwrite ( &comp_size, 1, 4, fop );

    uncomp_size = idx - uncomp_start;
    cerr << format ( "{} / {} Final ratio={:.3}%\n", ftell ( fop ), in_sz,
        100.0 * ftell ( fop ) / in_sz );
    cerr << format ( "Writing block of uncomp_size={} "
                     "comp_size={}\n",
        uncomp_size, comp_size );

    fwrite ( &uncomp_size, 1, 4, fop );
    rewind ( fop );
    fwrite ( MAGIC, 1, 8, fop );

    fclose ( fop );

    return 0;
}

int write_block (
    FILE *fop, string &ops, const size_t start_idx, const size_t end_idx )
{
    if ( ops.empty () ) return 1;
    if ( DEBUG )
        cerr << format ( "Zstd version is {} bound={}\n", ZSTD_versionString (),
            ZSTD_compressBound ( ops.size () ) );

    size_t uncomp_size = end_idx - start_idx;
    size_t comp_size = ops.size ();
    cerr << format ( "Writing block of uncomp_size={} "
                     "comp_size={}\n",
        uncomp_size, comp_size );

    string buf ( ZSTD_compressBound ( ops.size () ), ' ' );
    size_t zsize = ZSTD_compress (
        buf.data (), buf.size (), ops.data (), ops.size (), 21 );

    if ( ZSTD_isError ( zsize ) ) {
        cerr << format ( "zstd error {}\n", ZSTD_getErrorName ( zsize ) );
        return 1;
    } else {
        cerr << format ( "zstd output {} bytes\n", zsize );
    }

    fwrite ( &zsize, 1, 4, fop );
    fwrite ( &uncomp_size, 1, 4, fop );
    fwrite ( buf.data (), 1, zsize, fop );
    ops.clear ();

    return 0;
}

int compress_zstd ( const string &reference, const string &fname )
{
    size_t in_sz = 0, ref_sz = 0, hash_sz = 0;
    char *refs = (char *)mmap_file ( reference, ref_sz );
    uint64_t *ref_dict
        = (uint64_t *)mmap_file ( reference + ".hashtbl", hash_sz );
    char *in = (char *)mmap_file ( fname, in_sz );

    madvise ( (void *)in, in_sz, MADV_SEQUENTIAL );
    madvise ( (void *)refs, ref_sz, MADV_RANDOM );
    madvise ( (void *)ref_dict, hash_sz, MADV_RANDOM );

    // ops, lits, offs, lens
    FILE *fop = fopen ( ( fname + "_byte" ).data (), "wb" );

    size_t fret = fwrite ( BADMAGIC, 1, 8, fop );
    if ( fret != 8 ) {
        perror ( "fwrite failed " );
        return 1;
    }
    fret = fwrite ( &in_sz, 1, 8, fop );
    if ( fret != 8 ) {
        perror ( "fwrite failed " );
        return 1;
    }

    uint64_t hash = 0;
    if ( CKSUM ) hash = hash_file ( fname );

    fret = fwrite ( &hash, 1, 8, fop );
    if ( fret != 8 ) {
        perror ( "fwrite failed " );
        return 1;
    }

    // bene is symbols/bit
    int64_t prev_match = 0;
    size_t idx = 0;
    string acgts;
    string ops;

    size_t uncomp_start = 0;

    ops.reserve ( 1'000'000 );

    timeval beg, end;

    gettimeofday ( &beg, NULL );
    cerr << "Compression starting\n";

    // 8MAGIC 8SIZE 4comp_size 4uncomp_size ...
    //              ^ comp_start ^ comp_end
    while ( idx < in_sz ) {
        if ( DEBUG )
            if ( ops.size () > 1 )
                cerr << format (
                    "idx={} op={:x}\n", idx, ops[ops.size () - 1] );
        if ( ( idx - uncomp_start ) >= 200'000'000 || idx == in_sz - 1 )
            [[unlikely]] {
            emit_acgts_zstd ( acgts, ops );
            write_block ( fop, ops, uncomp_start, idx );
            // Reset state
            uncomp_start = idx;
            prev_match = 0;
        }

        {
            // RLE
            uint64_t rep_len = 0;
            const char rep_base = in[idx];
            while ( idx + rep_len < in_sz && in[idx + rep_len] == rep_base ) {
                ++rep_len;
            }

            if ( ( !isACGT ( rep_base ) && rep_len > 4 )
                || ( isACGT ( rep_base ) && rep_len >= 8 ) ) {
                emit_acgts_zstd ( acgts, ops );

                if ( DEBUG )
                    cout << format ( "Emitting RLE {} "
                                     "{}\t({} bytes)\n",
                        rep_base, rep_len, rep_len + 1 );

                uint8_t op = 0b011'00000;
                emit_oplen_zstd ( op, rep_len - 1, ops );
                ops.push_back ( rep_base );
                idx += rep_len;

                continue;
            } else {
                if ( DEBUG ) cerr << "Not worth RLE\n";
            }
        }

        {
            // Non ACGT literals
            uint64_t lits_len = 0;
            int runs = 0;
            // while ( lits_len < 1000 && idx +
            // lits_len < in_sz && !isACGT (
            // in[idx + lits_len] ) )
            while ( lits_len < 1000 && idx + lits_len < in_sz ) {
                if ( isACGT ( in[idx + lits_len] ) ) {
                    ++runs;
                    if ( runs == 3 ) {
                        lits_len -= 2;
                        break;
                    }
                } else
                    runs = 0;

                // RLE check
                /*
                if ( in[idx + lits_len] == in[idx + lits_len + 1]
                    && in[idx + lits_len] == in[idx + lits_len + 2]
                    && in[idx + lits_len] == in[idx + lits_len + 3] ) {
                    lits_len = max ( lits_len, (uint64_t)4 );
                    break;
                }
                */

                ++lits_len;
            }

            if ( lits_len > 0 ) {
                emit_acgts_zstd ( acgts, ops );

                if ( DEBUG )
                    cout << format ( "Emitting ASCII: "
                                     "{}\t({} bytes)\n",
                        lits_len, lits_len + 1 );

                uint8_t op = 0b010'00000;
                emit_oplen_zstd ( op, lits_len - 1, ops );
                for ( size_t i = 0; i != lits_len; ++i )
                    ops.push_back ( in[idx + i] );
                idx += lits_len;

                continue;
            }
        }

        // Reference
        {
            RefMatch best_match = {};
            double match_bene = 0.0;
            if ( isACGT ( in[idx] ) ) // ref_search
                                      // will compare
                                      // subsequent
                                      // characters
            {
                // Not near end of accession
                if ( idx < ( in_sz - 32 ) ) [[likely]] {
                    RefMatch fwd = {}, rev = {}, comp = {}, revcomp = {};

                    fwd = ref_search_fwd (
                        refs, ref_sz, ref_dict, in, in_sz, idx, prev_match );
                    comp = ref_search_comp (
                        refs, ref_sz, ref_dict, in, in_sz, idx, prev_match );

                    match_bene = max ( match_bene, fwd.bene );
                    match_bene = max ( match_bene, rev.bene );
                    match_bene = max ( match_bene, comp.bene );
                    match_bene = max ( match_bene, revcomp.bene );
                    if ( match_bene >= 0.0 )
                        if ( DEBUG )
                            cerr << format ( "\tmatch_bene={"
                                             "} fwd={}@{} "
                                             "rev={} "
                                             "comp={} ({}) "
                                             "{}\n",
                                match_bene, fwd.len, fwd.idx, rev.len, comp.len,
                                comp.bene, comp.type );

                    if ( match_bene <= fwd.bene ) {
                        best_match = fwd;
                    } else if ( match_bene <= rev.bene ) {
                        best_match = rev;
                    } else if ( match_bene <= comp.bene ) {
                        best_match = comp;
                    } else if ( match_bene <= revcomp.bene ) {
                        best_match = revcomp;
                    }
                }
            }

            ssize_t delta = best_match.idx - prev_match;
            // Assume in middle of literal
            // To beat:
            // varint(20) must fit in 2 bytes
            // (1+1+2) varint(24) must fit in 3
            // bytes (1+1+3) varint(28) must fit
            // in 4 bytes (1+1+4) varint(32)
            // must fit in 5 bytes (1+1+5),
            // which it always will
            if ( ( best_match.len >= 20 && llabs ( delta ) < ( 1 << 13 ) )
                || ( best_match.len >= 24 && llabs ( delta ) < ( 1 << 20 ) ) ||
                // ( best_match.len >= 28 &&
                // llabs ( delta ) < ( 1 << 27 )
                // ) ||
                ( best_match.len >= 32 ) ) {
                emit_acgts_zstd ( acgts, ops );

                uint8_t op = 0;
                switch ( best_match.type ) {
                case 'F': op = 0b100'00000; break;
                case 'R': op = 0b101'00000; break;
                case 'C': op = 0b110'00000; break;
                case 'O': op = 0b111'00000; break;
                default:
                    cerr << format ( "Unknown match_type "
                                     "{}\n",
                        best_match.type );
                    abort ();
                }
                emit_oplen_zstd ( op, best_match.len - 20, ops );
                ssize_t delta = best_match.idx - prev_match;
                prev_match = best_match.idx + best_match.len - 1;

                if ( DEBUG )
                    cout << format ( "Match: type {} "
                                     "op={:x} len={} @ {} "
                                     "delta={}\n",
                        best_match.type, op, best_match.len, best_match.idx,
                        delta );
                cout << format ( "Match: {},{},{}\n", best_match.type,
                    best_match.idx, best_match.len );

                if ( delta < 0 )
                    delta = ( delta * -2 ) + 1; // negative=odd
                                                // -1=3, -2=5,
                                                // -3=7,
                                                // ...
                else
                    delta = delta * 2; // positive=even
                                       // 0=2, 1=4, 2=6,
                                       // ....

                emit_varint_zstd ( delta, ops );

                idx += best_match.len;
                continue;
            }
        }

        // ACGT literal
        if ( isACGT ( in[idx] ) ) {
            acgts += in[idx];
            idx += 1;

            // Might as well fill the byte
            if ( acgts.size () > 2 && ( acgts.size () % 4 != 0 ) && idx < in_sz
                && isACGT ( in[idx] ) )
                acgts += in[idx++];
            if ( acgts.size () > 2 && ( acgts.size () % 4 != 0 ) && idx < in_sz
                && isACGT ( in[idx] ) )
                acgts += in[idx++];
            if ( acgts.size () > 2 && ( acgts.size () % 4 != 0 ) && idx < in_sz
                && isACGT ( in[idx] ) )
                acgts += in[idx++];

            if ( acgts.size () >= 1'000'000 ) // reduce memory
                emit_acgts_zstd ( acgts, ops );
        }
    }

    if ( idx != in_sz ) {
        cerr << format ( "size mismatch idx={} in_sz={}\n", idx, in_sz );
    }

    emit_acgts_zstd ( acgts, ops );

    write_block ( fop, ops, uncomp_start, idx );

    size_t now_sz = filesystem::file_size ( fname );
    if ( now_sz != in_sz ) {
        cerr << format ( "File {} changed size from {} to "
                         "{} during compression\n",
            fname, in_sz, now_sz );
        return 1;
    }

    if ( CKSUM ) {
        if ( hash_file ( fname ) != hash ) {
            cerr << "File hash changed during compression\n";
            return 1;
        }
    }

    rewind ( fop );
    fwrite ( ZMAGIC, 1, 8, fop );

    fclose ( fop );

    gettimeofday ( &end, NULL );
    double elaps = dtime ( beg, end );

    struct rusage usage;
    timeval tv_zero;
    tv_zero.tv_sec = 0;
    tv_zero.tv_usec = 0;
    getrusage ( RUSAGE_SELF, &usage );
    double usertime = dtime ( tv_zero, usage.ru_utime );

    cerr << format ( "Compression ended, took {:.2f} wall "
                     "seconds ({:.2f} user)\n",
        elaps, usertime );

    return 0;
}

void decomp_helper ( int thrd_id, const uint8_t *in, char *out,
    const char *refs, size_t ref_sz, size_t comp_start, size_t comp_end,
    size_t uncomp_start, size_t uncomp_end )
{
    /*
    A='0b1000001' 00
    C='0b1000011' 01
    T='0b1010100' 10
    G='0b1000111' 11

    l=['A','C','T','G']
    for x1 in l:
     for x2 in l:
      for x3 in l:
       for x4 in l:
        print(f"{x1}{x2}{x3}{x4}",end="")
    */
    static const char *n1 = "ACTG";
    static const char *n2 = "AAACATAGCACCCTCGTATCTTTGGAGCGTGG";
    static const char *n4 = "AAAAAAACAAATAAAGAACAAACCAACTAACGAATA"
                            "AATCAATTAATGAAGAAAGCAAGTAAGGACAA"
                            "ACACACATACAGACCAACCCACCTACCGACTAACTC"
                            "ACTTACTGACGAACGCACGTACGGATAAATAC"
                            "ATATATAGATCAATCCATCTATCGATTAATTCATTT"
                            "ATTGATGAATGCATGTATGGAGAAAGACAGAT"
                            "AGAGAGCAAGCCAGCTAGCGAGTAAGTCAGTTAGTG"
                            "AGGAAGGCAGGTAGGGCAAACAACCAATCAAG"
                            "CACACACCCACTCACGCATACATCCATTCATGCAGA"
                            "CAGCCAGTCAGGCCAACCACCCATCCAGCCCA"
                            "CCCCCCCTCCCGCCTACCTCCCTTCCTGCCGACCGC"
                            "CCGTCCGGCTAACTACCTATCTAGCTCACTCC"
                            "CTCTCTCGCTTACTTCCTTTCTTGCTGACTGCCTGT"
                            "CTGGCGAACGACCGATCGAGCGCACGCCCGCT"
                            "CGCGCGTACGTCCGTTCGTGCGGACGGCCGGTCGGG"
                            "TAAATAACTAATTAAGTACATACCTACTTACG"
                            "TATATATCTATTTATGTAGATAGCTAGTTAGGTCAA"
                            "TCACTCATTCAGTCCATCCCTCCTTCCGTCTA"
                            "TCTCTCTTTCTGTCGATCGCTCGTTCGGTTAATTAC"
                            "TTATTTAGTTCATTCCTTCTTTCGTTTATTTC"
                            "TTTTTTTGTTGATTGCTTGTTTGGTGAATGACTGAT"
                            "TGAGTGCATGCCTGCTTGCGTGTATGTCTGTT"
                            "TGTGTGGATGGCTGGTTGGGGAAAGAACGAATGAAG"
                            "GACAGACCGACTGACGGATAGATCGATTGATG"
                            "GAGAGAGCGAGTGAGGGCAAGCACGCATGCAGGCCA"
                            "GCCCGCCTGCCGGCTAGCTCGCTTGCTGGCGA"
                            "GCGCGCGTGCGGGTAAGTACGTATGTAGGTCAGTCC"
                            "GTCTGTCGGTTAGTTCGTTTGTTGGTGAGTGC"
                            "GTGTGTGGGGAAGGACGGATGGAGGGCAGGCCGGCT"
                            "GGCGGGTAGGTCGGTTGGTGGGGAGGGCGGGT"
                            "GGGG";
    static char comp[256];
    // memset(comp,'A',sizeof(comp));
    comp['A'] = 'T';
    comp['C'] = 'G';
    comp['G'] = 'C';
    comp['T'] = 'A';

    if ( DEBUG ) [[unlikely]]
        cerr << format ( "\nstarting decomp_helper #{} from {} to "
                         "{}, uncomp from {} to {}\n",
            thrd_id, comp_start, comp_end, uncomp_start, uncomp_end );

    auto comp_sz = 1024 + uncomp_end - uncomp_start;
#if 0
    string buf ( comp_sz, ' ' );
    size_t zstd_ret = ZSTD_decompress (
        buf.data (), buf.size (), in + comp_start, comp_end - comp_start );
    if ( ZSTD_isError ( zstd_ret ) ) {
        cerr << format (
            "zstd decomp error {}\n", ZSTD_getErrorName ( zstd_ret ) );
        return;
    }
    in = (const uint8_t *)buf.data ();
#else
    // cerr << format ( "mallocing {}\n", comp_sz );
    void *buf = malloc ( comp_sz );
    size_t zstd_ret = ZSTD_decompress (
        buf, comp_sz, in + comp_start, comp_end - comp_start );
    if ( ZSTD_isError ( zstd_ret ) ) {
        cerr << format (
            "zstd decomp error {}\n", ZSTD_getErrorName ( zstd_ret ) );
        return;
    }
    in = (const uint8_t *)buf;
#endif

    if ( DEBUG )
        cerr << format ( "ZSTD_decompressed {} bytes to {} bytes\n",
            comp_end - comp_start, zstd_ret );

    size_t idx = 0;
    int64_t prev_match = 0;
    int64_t match_idx = 0;
    int64_t delta = 0;


    while ( idx < zstd_ret ) [[likely]] {
        if ( uncomp_start > uncomp_end ) [[unlikely]] {
            cerr << format ( "Gone past end of "
                             "uncomp {} {}\n",
                uncomp_start, uncomp_end );
            return;
        }
        uint8_t op = in[idx];

        /*
                cerr << "In: ";
                for ( int i = 0; i != 10; ++i )
                    cerr << format ( "{:2x} ", in[idx + i] );
                cerr << "\n";
        */
        /*
        ++idx;
        if ( op != '$' ) {
            cerr << format ( "Bogus op={:x}\n", op );
            exit ( 1 );
            return;
        }
        */
        op = in[idx];
        if ( DEBUG ) [[unlikely]]
            cerr << format ( "idx={} comp_end={} uncomp_start={} op={:x}\n",
                idx, comp_end, uncomp_start, op );
        size_t num = 0;
        char c = 0;

        // op = op >> 4; op &= 0xf;

        switch ( op >> 4 ) {
        case 0b0000: // Single ACGT
            c = n1[op & 0b11];
            out[uncomp_start] = c;
            ++idx;
            ++uncomp_start;
            if ( DEBUG ) [[unlikely]]
                cerr << format ( "ACGTs: {}\n", 1 );
            break;
        case 0b0001: // Two ACGT
            memcpy ( out + uncomp_start, &n2[2 * ( op & 0b1111 )], 2 );
            ++idx;
            uncomp_start += 2;
            if ( DEBUG ) [[unlikely]]
                cerr << format ( "ACGTs: {}\n", 2 );
            break;
        case 0b0010: // 3+ ACGT literals
        case 0b0011:
            num = read_oplen ( in, idx );
            num += 3;
            if ( DEBUG ) [[unlikely]]
                cerr << format ( "ACGTs: {}\n", num );
            while ( num >= 4 ) {
                op = in[idx];
                memcpy ( out + uncomp_start, &n4[op * 4], 4 );
                ++idx;
                uncomp_start += 4;
                num -= 4;
            }
            // handle 3,2,1 leftovers
            if ( num > 0 ) {
                const char *lookup = "ACTG";
                op = in[idx];
                ++idx;
                if ( num == 3 ) {
                    out[uncomp_start++] = lookup[( op >> 4 ) & 0b11];
                    out[uncomp_start++] = lookup[( op >> 2 ) & 0b11];
                    out[uncomp_start++] = lookup[( op >> 0 ) & 0b11];
                } else if ( num == 2 ) {
                    out[uncomp_start++] = lookup[( op >> 2 ) & 0b11];
                    out[uncomp_start++] = lookup[( op >> 0 ) & 0b11];
                } else {
                    out[uncomp_start++] = lookup[( op >> 0 ) & 0b11];
                }
            }

            break;
        case 0b0100: // 1+ ASCII literals
        case 0b0101:
            num = read_oplen ( in, idx );
            num += 1;
            // TODO happy path if num <=32
            memcpy ( out + uncomp_start, in + idx, num );
            uncomp_start += num;
            idx += num;
            if ( DEBUG ) [[unlikely]]
                cerr << format ( "ASCII: {}\n", num );
            break;
        case 0b0110: // 1+ RLE literal
        case 0b0111:
            num = read_oplen ( in, idx );
            num += 1;
            c = in[idx];
            ++idx;
            memset ( out + uncomp_start, c, num );
            uncomp_start += num;
            if ( DEBUG ) [[unlikely]]
                cerr << format ( "RLE: {} of {}\n", num, c );
            break;


        case 0b1000: // Forward 20+
        case 0b1001:
            num = read_oplen ( in, idx ) + 20;
            delta = read_varint ( in, idx );
            if ( delta % 2 == 0 ) // even
                delta /= 2;
            else // odd
                delta = -1 * ( ( delta - 1 ) / 2 );

            match_idx = prev_match + delta;
            // Match: F,19534830634,93,delta=13787968137

            prev_match = match_idx + num - 1;

            if ( match_idx < 0 || match_idx > (int64_t)ref_sz ) [[unlikely]] {
                cerr << format ( "Bad match_idx {}\n", match_idx );
                // return;
            }

            // TODO Happy path
            memcpy ( out + uncomp_start, refs + match_idx, num );
            uncomp_start += num;

            if ( DEBUG ) [[unlikely]]
                cerr << format (
                    "Match: F,{},{}\tdelta={}\n", match_idx, num, delta );

            break;
        case 0b1010: // Reverse
        case 0b1011:
            cerr << format ( "Reverse match? {}\n", idx );
            num = read_oplen ( in, idx ) + 20;
            delta = read_varint ( in, idx );
            if ( DEBUG ) [[unlikely]]
                cerr << format ( "R num={} delta={} "
                                 "idx={}\n",
                    num, delta, idx );

            return;
            break;

        case 0b1100: // Complement
        case 0b1101:
            num = read_oplen ( in, idx ) + 20;
            delta = read_varint ( in, idx );
            if ( DEBUG ) [[unlikely]]
                cerr << format ( "delta={}\n", delta );
            if ( delta % 2 == 0 ) // even
                delta /= 2;
            else // odd
                delta = -1 * ( ( delta - 1 ) / 2 );

            match_idx = prev_match + delta;
            // ssize_t delta = best_match.idx -
            // prev_match;
            if ( DEBUG ) [[unlikely]]
                cerr << format ( "C Match len={} @ {} "
                                 "delta={}, prev_match={}\n",
                    num, match_idx, delta, prev_match );
            prev_match = match_idx + num - 1;

            if ( match_idx < 0 || match_idx > (int64_t)ref_sz ) [[unlikely]] {
                cerr << format ( "Bad match_idx {}\n", match_idx );
                // return;
            }

            // TODO Happy path
            memcpy ( out + uncomp_start, refs + match_idx, num );
            for ( size_t i = 0; i != num; ++i )
                out[uncomp_start + i] = comp[(size_t)out[uncomp_start + i]];
            uncomp_start += num;

            break;
        case 0b1110: // Reverse Complement
        case 0b1111:
            num = read_oplen ( in, idx ) + 20;
            delta = read_varint ( in, idx );
            if ( DEBUG ) [[unlikely]]
                cerr << format ( "RC op={:x} num={} "
                                 "delta={}\n",
                    op, num, delta );
            break;

        default: cerr << format ( "Unknown opcode {}\n", op ); exit ( 1 );
        }
    }
    // free(buf);
    if ( DEBUG ) cerr << format ( "decomp_helper #{} finished\n", thrd_id );

    return;
}

void decomp_helper5 ( int thrd_id, int fin, int fout, const char *refs,
    size_t ref_sz, size_t comp_start, size_t comp_end, size_t uncomp_begin,
    size_t uncomp_end, uint64_t uncomp_hash )
{
    //    if ( DEBUG ) [[unlikely]]
    cerr << format ( "\nStarting decomp_helper #{} from {} to "
                     "{}, uncomp from {} to {}\n",
        thrd_id, comp_start, comp_end, uncomp_begin, uncomp_end );

    vector<string> streams ( 7 );
    size_t off = comp_start;
    size_t offset = 0;
    { // to reclaim buf
        string buf;
        for ( size_t s = 0; s != 7; ++s ) {
            ssize_t zsize = comp_start;
            if ( pread ( fin, &zsize, 8, off ) != 8 ) {
                cerr << "Couldn't read zsize\n";
                return;
            }
            // cerr << format ( "zsize={}\n", zsize );

            if ( zsize < 8 || zsize > 100'000'000'000 ) {
                cerr << format ( "Bogus zsize {:x}\n", zsize );
                return;
            }

            if ( (ssize_t)buf.size () < zsize ) buf.resize ( zsize, ' ' );
            off += 8;

            if ( pread ( fin, buf.data (), zsize, off ) != zsize ) {
                cerr << "Couldn't read into buffer\n";
                return;
            }
            off += zsize;

            unsigned long long uncomp_size
                = ZSTD_getFrameContentSize ( buf.data (), buf.size () );

            if ( uncomp_size == ZSTD_CONTENTSIZE_UNKNOWN
                || uncomp_size == ZSTD_CONTENTSIZE_ERROR ) {
                cerr << format ( "Bad zstd size {}\n", uncomp_size );
                return;
            }

            streams[s] = string ( uncomp_size, ' ' );

            zsize = ZSTD_decompress (
                streams[s].data (), streams[s].size (), buf.data (), zsize );
            if ( ZSTD_isError ( zsize ) ) {
                cerr << format (
                    "zstd error: {}\n", ZSTD_getErrorName ( zsize ) );
                return;
            }

            cerr << format ( "  #{} Stream {} size is {}\n", thrd_id, s,
                streams[s].size () );
        }
    }

    int64_t prev_match = 0;
#if 0
    streams[SEQ] = strfromna4_2 ( streams[SEQ] );
#endif

    string out;
    const size_t write_sz = 1'048'576; // Optimal seems to be between 256KB and
                                       // 4MB
    // out.reserve ( 16 + uncomp_end - uncomp_begin );
    out.reserve ( write_sz + 4096 );

    size_t com_idx = 0, seq_idx = 0, rle_idx = 0, ascii_idx = 0, id_idx = 0,
           op_idx = 0, match_idx = 0;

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

        // cerr << format ( "OP={} num={}\n", op, num );

        switch ( op ) {
        case OP: cerr << "Can't have OP\n"; return;
        case COM:
            out.push_back ( ' ' );
            out.append ( streams[COM], com_idx, num );
            // out.push_back ( '\n' );
            com_idx += num;
            break;
        case SEQ:
            out.append ( streams[SEQ], seq_idx, num );
            seq_idx += num;
            break;
        case RLE:
            // cerr << format ( "RLE {} of {}, rle_idx=\n", num,
            // streams[RLE][rle_idx], rle_idx );
            out.append ( num, (char)streams[RLE][rle_idx] );
            ++rle_idx;
            break;
        case ASCII:
            out.append ( streams[ASCII], ascii_idx, num );
            ascii_idx += num;
            break;
        case ID:
            out.push_back ( '@' );
            out.append ( streams[ID], id_idx, num );
            id_idx += num;
            break;
        case MATCH: {
            num += 20;
            char type = streams[MATCH][match_idx];
            // [FC]0abc[FC]...
            // cerr << format ( "Match type='{}' len={}\n", type, num );
            // F586c6f7F6435ff4dF-37d1cce5Fd608
            match_idx++;
            string dstr;
            while ( match_idx < streams[MATCH].size ()
                && streams[MATCH][match_idx] != 'F'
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
        case LF: out.push_back ( '\n' ); break;
        default: cerr << format ( "Bogus op {}\n", op ); return;
        }

        // cerr << format ( "out='{}'\n", out );

        if ( out.size () >= write_sz ) [[unlikely]] {
            ssize_t res = pwrite (
                fout, out.data (), out.size (), uncomp_begin + offset );
            if ( res != (ssize_t)out.size () ) {
                perror ( "pwrite 1 failure\n" );
            }
            offset += out.size ();

            out.clear ();
        }
    }

    if ( getenv ( "CSSEON_NOHASH" ) != NULL ) {
        uint64_t hash = XXH3_64bits ( out.data (), out.size () );

        cerr << format (
            "  {} uncompressed XXH3 hash is {:x}, ", thrd_id, hash );
        if ( hash != uncomp_hash ) {
            cerr << format ( "hash mismatch {:x}!={:x}\n", hash, uncomp_hash );
        } else
            cerr << "hash OK\n";
    } else
        cerr << "CSSEON_NOHASH set, skipping hash check\n";

    size_t remain = out.size ();
    if ( out.size () != 1 + uncomp_end - uncomp_begin )
        cerr << format ( "  {} pwriting {} bytes, should be {}\n", thrd_id,
            out.size (), 1 + uncomp_end - uncomp_begin );

    while ( remain ) {
        cerr << format ( "  {} pwriting {} bytes\n", thrd_id, out.size () );
        ssize_t res
            = pwrite ( fout, out.data (), remain, uncomp_begin + offset );
        if ( res == -1 ) {
            perror ( "pwrite 2 failure\n" );
            remain = 0;
        } else {
            remain -= res;
            offset += res;
            if ( remain > 0 )
                cerr << format ( "  {} pwrite partial {}\n", thrd_id, res );
        }
    }
    cerr << format ( "decomp_helper #{} finished\n", thrd_id );

    return;
}

struct Toc {
    uint64_t uncomp_size = 0;
    uint64_t comp_size = 0;
    uint64_t hash = 0;
};

int decompress_cseon ( const string &reference, const string &fname )
{
    timeval beg, end;
    gettimeofday ( &beg, NULL );

    size_t in_sz = 0, ref_sz = 0;
    const char *refs = (const char *)mmap_file ( reference, ref_sz );
    const uint8_t *const in
        = (const uint8_t *)mmap_file ( fname + "_byte", in_sz );

    const uint8_t *cur = in;
    if ( memcmp ( cur, ZMAGIC, 8 ) != 0 ) {
        cerr << "Magic failure\n";
        return 1;
    }
    cur += 8;

    uint64_t toc_size = 0;
    memcpy ( &toc_size, cur, 8 );
    cerr << format ( "TOC size is {}\n", toc_size );
    cur += 8;

    vector<Toc> tocs;

    size_t out_sz = 0;
    for ( uint64_t i = 0; i != toc_size; ++i ) {
        Toc ent;
        memcpy ( (void *)&ent, (const void *)cur, sizeof ( ent ) );
        cur += sizeof ( ent );
        tocs.push_back ( ent );
        cerr << format ( "\tBlock {}: uncomp_size={} comp_size={} hash={}\n", i,
            ent.uncomp_size, ent.comp_size, ent.hash );
        out_sz += ent.uncomp_size;
    }

    cerr << format ( "out_sz={}\n", out_sz );

    string outfname = fname + "_decomp";
    int fout = open (
        outfname.data (), O_CREAT | O_TRUNC | O_RDWR, S_IRUSR | S_IWUSR );
    if ( fout == -1 ) {
        perror ( "Couldn't create file" );
        return 1;
    }

    size_t alloc_sz = ( ( out_sz + 4096 - 1 ) / 4096 ) * 4096;
    cerr << format ( "fallocating {}\n", alloc_sz );

    int ret = posix_fallocate ( fout, 0, alloc_sz );
    // int ret = ftruncate ( fout, alloc_sz );
    if ( ret != 0 ) {
        perror ( "posix_fallocate failed\n" );
        return 1;
    }
    cerr << "mmap-ing " << outfname << ", size=" << out_sz << "\n";
    char *out = (char *)mmap (
        NULL, out_sz + 4096, PROT_READ | PROT_WRITE, MAP_SHARED, fout, 0 );
    // | MAP_POPULATE?
    if ( out == MAP_FAILED ) {
        perror ( "Couldn't mmap file" );
        return 1;
    }

    cerr << "Decompression starting\n";
    int threads = 0;

    if ( getenv ( "CSSEON_THREADS" ) != NULL ) {
        threads = atoi ( getenv ( "CSSEON_THREADS" ) );
        cerr << format ( "Using {} threads from $CSSEON_THREADS\n", threads );
    }

    BS::thread_pool pool ( threads );
    cerr << format (
        "Thread pool started with {} threads\n", pool.get_thread_count () );

    size_t block_begin = 0;

    int thrd_id = 0;
    for ( size_t blk_num = 0; blk_num != tocs.size (); ++blk_num ) {
        auto blk = tocs[blk_num];
        if ( DEBUG )
            cerr << format (
                "Block {} uncomp starts at {}: comp_sz={} uncomp_sz={}\n",
                blk_num, block_begin, blk.comp_size, blk.uncomp_size );

        if ( memcmp ( cur, BLOCKBEG, 8 ) != 0 ) {
            cerr << "Blockbeg failed\n";
            return 1;
        } else {
            if ( DEBUG ) cerr << "\tBlockbeg found\n";
            cur += 8;
        }

        ++thrd_id;
        auto comp_start = cur - in;
        auto comp_end = cur + blk.comp_size - in;
        auto block_end = block_begin + blk.uncomp_size;
        pool.detach_task ( [thrd_id, in, out, refs, ref_sz, comp_start,
                               comp_end, block_begin, block_end] {
            decomp_helper ( thrd_id, in, out, refs, ref_sz, comp_start,
                comp_end, block_begin, block_end );
        } );

        cur += blk.comp_size;
        if ( memcmp ( cur, BLOCKEND, 8 ) != 0 ) {
            cerr << "Blockend failed\n";
            return 1;
        } else {
            if ( DEBUG ) cerr << "\tBlockend found\n";
        }
        cur += 8;

        block_begin += blk.uncomp_size;
    }

    cerr << format ( "blocks={} tasks queued={} "
                     "running={} total={}\n",
        tocs.size (), pool.get_tasks_queued (), pool.get_tasks_running (),
        pool.get_tasks_total () );
    cerr << "Waiting...";
    pool.wait ();

    cerr << "All decompression threads completed, truncating...\n";

    munmap ( out, out_sz );

    if ( ftruncate ( fout, out_sz ) ) {
        perror ( "Couldn't ftruncate" );
        return 1;
    }
    close ( fout );

    gettimeofday ( &end, NULL );
    double elaps = dtime ( beg, end );

    struct rusage usage;
    timeval tv_zero;
    tv_zero.tv_sec = 0;
    tv_zero.tv_usec = 0;
    getrusage ( RUSAGE_SELF, &usage );
    double usertime = dtime ( tv_zero, usage.ru_utime );

    cerr << format ( "Decompression ended, took {:.2f} wall "
                     "seconds ({:.2f} user)\n",
        elaps, usertime );

    return 1;
}


int decompress_cseon2 ( const string &reference, const string &fname )
{
    size_t in_sz = 0, ref_sz = 0;
    const char *refs = (const char *)mmap_file ( reference, ref_sz );
    const uint8_t *const in
        = (const uint8_t *)mmap_file ( fname + "_byte", in_sz );

    const uint8_t *cur = in;
    if ( memcmp ( cur, ZMAGIC, 8 ) != 0 ) {
        cerr << "Magic failure\n";
        return 1;
    }
    cur += 8;

    uint64_t toc_size = 0;
    memcpy ( &toc_size, cur, 8 );
    cerr << format ( "TOC size is {}\n", toc_size );
    cur += 8;

    vector<Toc> tocs;

    size_t out_sz = 0;
    for ( uint64_t i = 0; i != toc_size; ++i ) {
        Toc ent;
        memcpy ( (void *)&ent, (const void *)cur, sizeof ( ent ) );
        cur += sizeof ( ent );
        tocs.push_back ( ent );
        cerr << format ( "\tBlock {}: uncomp_size={} comp_size={} hash={}\n", i,
            ent.uncomp_size, ent.comp_size, ent.hash );
        out_sz += ent.uncomp_size;
    }

    cerr << format ( "out_sz={}\n", out_sz );

    string outfname = fname + "_decomp";
    int fout = open (
        outfname.data (), O_CREAT | O_TRUNC | O_RDWR, S_IRUSR | S_IWUSR );
    if ( fout == -1 ) {
        perror ( "Couldn't create file" );
        return 1;
    }

    size_t alloc_sz = ( ( out_sz + 4096 - 1 ) / 4096 ) * 4096;
    cerr << format ( "fallocating {}\n", alloc_sz );

    int ret = posix_fallocate ( fout, 0, alloc_sz );
    // int ret = ftruncate ( fout, alloc_sz );
    if ( ret != 0 ) {
        perror ( "posix_fallocate failed\n" );
        return 1;
    }
    cerr << "mmap-ing '" << outfname << "', size=" << out_sz << "\n";
    char *out = (char *)mmap (
        NULL, out_sz + 4096, PROT_READ | PROT_WRITE, MAP_SHARED, fout, 0 );
    // | MAP_POPULATE?
    if ( out == MAP_FAILED ) {
        perror ( "Couldn't mmap file" );
        return 1;
    }

    cerr << "Decompression starting\n";
    timeval beg, end;
    gettimeofday ( &beg, NULL );

    size_t block_begin = 0;

    vector<thread> threads ( tocs.size () );

    for ( size_t blk_num = 0; blk_num != tocs.size (); ++blk_num ) {
        auto blk = tocs[blk_num];
        if ( DEBUG )
            cerr << format (
                "Block {} uncomp starts at {}: comp_sz={} uncomp_sz={}\n",
                blk_num, block_begin, blk.comp_size, blk.uncomp_size );

        if ( memcmp ( cur, BLOCKBEG, 8 ) != 0 ) {
            cerr << "Blockbeg failed\n";
            return 1;
        } else {
            if ( DEBUG ) cerr << "\tBlockbeg found\n";
            cur += 8;
        }

        auto comp_start = cur - in;
        auto comp_end = cur + blk.comp_size - in;
        auto block_end = block_begin + blk.uncomp_size;

        if ( DEBUG ) cerr << format ( "Starting thread #{}\n", blk_num );
        threads[blk_num] = thread ( decomp_helper, blk_num, in, out, refs,
            ref_sz, comp_start, comp_end, block_begin, block_end );

        cur += blk.comp_size;
        if ( memcmp ( cur, BLOCKEND, 8 ) != 0 ) {
            cerr << "Blockend failed\n";
            return 1;
        } else {
            if ( DEBUG ) cerr << "\tBlockend found\n";
        }
        cur += 8;

        block_begin += blk.uncomp_size;
    }

    cerr << "Waiting...";
    //    if ( usleep ( 900'000 ) ) perror ( "usleep" );
    for ( int i = threads.size () - 1; i >= 0; --i ) threads[i].join ();

    //    for ( auto &th : threads ) { th.join (); }

    cerr << "All decompression threads completed, truncating...\n";

    munmap ( out, out_sz );

    if ( ftruncate ( fout, out_sz ) ) {
        perror ( "Couldn't ftruncate" );
        return 1;
    }
    close ( fout );

    gettimeofday ( &end, NULL );
    double elaps = dtime ( beg, end );

    struct rusage usage;
    timeval tv_zero;
    tv_zero.tv_sec = 0;
    tv_zero.tv_usec = 0;
    getrusage ( RUSAGE_SELF, &usage );
    double usertime = dtime ( tv_zero, usage.ru_utime );

    cerr << format ( "Decompression ended, took {:.2f} wall "
                     "seconds ({:.2f} user)\n",
        elaps, usertime );

    return 1;
}

/*
    ++cur;


    size_t idx = 0;
    for ( auto &blk : tocs ) {
        cerr << format ( "Starting block @ {}/{} ({:.4}%), size={}\n", idx,
            in_sz, 100.0 * idx / in_sz, blk.uncomp_size );

        size_t blk_end = idx + blk.uncomp_size;


        size_t out_sz = 0;
        memcpy ( &out_sz, in + 8, 8 );

        uint64_t hash = 0;
        memcpy ( &hash, in + 16, 8 );
        cerr << format ( "File hash is {:x}\n", hash );


        for ( auto &blk : tocs ) {
            // 0.. 7  8..15  16..23  16..19     20..23
            // 24    V in_sz 8MAGIC 8SIZE  HASH
            // 4comp_size 4uncomp_size ZSTD  ...
            //                       ^ comp_start ^
            //                       comp_end
            size_t blocks = 0;
            while ( comp_end < in_sz ) {
                memcpy ( &comp_size, in + comp_start, 4 );
                memcpy ( &uncomp_size, in + comp_start + 4, 4 );
                comp_start += 8;
                cerr << format (
                    "comp_size={} uncomp_size={}\n", comp_size, uncomp_size );

                if ( comp_size > 100'000'000 || uncomp_size > 100'000'000
                    || comp_size <= 0 || uncomp_size <= 0 ) {
                    cerr << format ( "Likely file corruption "
                                     "comp_size={} uncomp_size={}\n",
                        comp_size, uncomp_size );
                }

                unsigned long long zsize
                    = ZSTD_getFrameContentSize ( in + comp_start, comp_size );

                if ( zsize == ZSTD_CONTENTSIZE_UNKNOWN
                    || zsize == ZSTD_CONTENTSIZE_ERROR ) {
                    cerr << format ( "Bad zstd size {}\n", zsize );
                    return 1;
                }

                comp_end = comp_start + comp_size;
                uncomp_end += uncomp_size;
                ++thrd_id,
                    pool.detach_task ( [thrd_id, in, out, refs, ref_sz,
                                           comp_start, comp_end, uncomp_start,
                                           uncomp_end] {
                        decomp_helper ( thrd_id, in, out, refs, ref_sz,
                            comp_start, comp_end, uncomp_start, uncomp_end );
                    } );
                comp_start += comp_size;
                uncomp_start += uncomp_size;
                ++blocks;
                // sleep ( 5 );
            }

            cerr << format ( "blocks={} tasks queued={} "
                             "running={} total={}\n",
                blocks, pool.get_tasks_queued (), pool.get_tasks_running (),
                pool.get_tasks_total () );
            cerr << "Waiting...";
            pool.wait ();
                 return 0;
        }
*/

int compress_cseon ( const string &reference, const string &fname )
{
    size_t in_sz = 0, ref_sz = 0, hash_sz = 0;
    char *refs = (char *)mmap_file ( reference, ref_sz );
    uint64_t *ref_dict
        = (uint64_t *)mmap_file ( reference + ".hashtbl", hash_sz );
    char *in = (char *)mmap_file ( fname, in_sz );

    madvise ( (void *)in, in_sz, MADV_SEQUENTIAL );
    madvise ( (void *)refs, ref_sz, MADV_RANDOM );
    madvise ( (void *)ref_dict, hash_sz, MADV_RANDOM );

    const uint64_t hash = hash_file ( fname );

    unsigned int min_match = 70;
    if ( getenv ( "CSSEON_MINMATCH" ) != NULL ) {
        min_match = atoi ( getenv ( "CSSEON_MINMATCH" ) );
    }

    FILE *fannot = fopen ( ( fname + ".annot" ).data (), "w" );
    // ops, lits, offs, lens
    FILE *fop = fopen ( ( fname + "_byte.tmp" ).data (), "wb" );

    size_t fret = fwrite ( BADMAGIC, 1, 8, fop );
    if ( fret != 8 ) {
        perror ( "fwrite failed " );
        return 1;
    }

    // const int64_t blk_size = 1 << 26;
    // const int64_t blk_size = (in_sz+20) / 10;
    const size_t blk_size = max ( (size_t)1 << 20, 1024 + ( in_sz ) / 8 );

    size_t remain = in_sz;
    vector<Toc> tocs;
    Toc ent;
    while ( remain > 0 ) {
        auto sz = min ( blk_size, remain );
        remain -= sz;
        ent.uncomp_size = sz;
        tocs.push_back ( ent );
        cerr << format ( "\tBlock size is {}, remaining is {}\n", sz, remain );
    }

    size_t toc_size = tocs.size ();
    fwrite ( &toc_size, 1, 8, fop );
    size_t toc_start = ftell ( fop );

    for ( auto blk : tocs ) { fwrite ( &blk, 1, sizeof ( blk ), fop ); }

    timeval beg, end;
    gettimeofday ( &beg, NULL );
    cerr << "Compression starting\n";
    uint64_t match_cnt = 0, match_sum = 0;

    size_t idx = 0;
    for ( auto &blk : tocs ) {
        cerr << format ( "\nStarting block @ {}/{} ({:.4}%), size={}\n", idx,
            in_sz, 100.0 * idx / in_sz, blk.uncomp_size );

        size_t blk_end = idx + blk.uncomp_size;

        // bene is symbols/bit
        int64_t prev_match = 0;
        string acgts;
        string ops;
        ops.reserve ( blk_size );

        while ( idx < blk_end ) {
            { // RLE
                uint64_t rep_len = 0;
                const char rep_base = in[idx];
                while (
                    idx + rep_len < blk_end && in[idx + rep_len] == rep_base ) {
                    ++rep_len;
                }

                if ( ( !isACGT ( rep_base ) && rep_len > 4 )
                    || ( isACGT ( rep_base ) && rep_len >= 8 ) ) {
                    emit_acgts_zstd ( acgts, ops );
                    if ( DEBUG )
                        cerr << format ( "RLE: {} of {}\n", rep_len, rep_base );

                    uint8_t op = 0b011'00000;
                    emit_oplen_zstd ( op, rep_len - 1, ops );
                    ops.push_back ( rep_base );
                    idx += rep_len;

                    continue;
                } else {
                    // if ( DEBUG ) cerr << format("Not worth RLE:
                    // {}\n",);
                }
            }

            { // Non ACGT literals
                uint64_t lits_len = 0;
                bool leave = false;
                while (
                    lits_len < 10000 && idx + lits_len < blk_end && !leave ) {
                    // lookahead
                    if ( idx + lits_len < blk_end - 5 ) {
                        if ( ( isACGT ( in[idx + lits_len + 0] )
                                 && isACGT ( in[idx + lits_len + 1] )
                                 && isACGT ( in[idx + lits_len + 2] )
                                 && isACGT ( in[idx + lits_len + 3] ) )
                            || (
                                // RLE check
                                in[idx + lits_len] == in[idx + lits_len + 1]
                                && in[idx + lits_len] == in[idx + lits_len + 2]
                                && in[idx + lits_len] == in[idx + lits_len + 3]
                                && in[idx + lits_len]
                                    == in[idx + lits_len + 4] ) )
                            leave = true;
                    }
                    ++lits_len;
                }
                if ( leave ) --lits_len;

                if ( lits_len > 0 ) {
                    emit_acgts_zstd ( acgts, ops );
                    if ( DEBUG ) cerr << format ( "ASCII: {}\n", lits_len );
                    uint8_t op = 0b010'00000;
                    emit_oplen_zstd ( op, lits_len - 1, ops );
                    for ( size_t i = 0; i != lits_len; ++i )
                        ops.push_back ( in[idx + i] );
                    idx += lits_len;

                    continue;
                }
            }

            { // Reference
                if ( idx > 32 && idx < ( blk_end - 32 ) ) [[likely]] {
                    // if ( false ) {
                    RefMatch fwd = {}, rev = {}, comp = {}, revcomp = {},
                             best_match = {};

                    fwd = ref_search_fwd (
                        refs, ref_sz, ref_dict, in, blk_end, idx, prev_match );
                    comp = ref_search_comp (
                        refs, ref_sz, ref_dict, in, blk_end, idx, prev_match );
                    /* TODO
                    rev = ref_search_rev (
                        refs, ref_sz, ref_dict, in, blk_end, idx, prev_match );
                    revcomp = ref_search_revcomp (
                        refs, ref_sz, ref_dict, in, blk_end, idx, prev_match );
                        */

                    double match_bene = 0.0;
                    match_bene = max ( match_bene, fwd.bene );
                    match_bene = max ( match_bene, comp.bene );
                    match_bene = max ( match_bene, rev.bene );
                    match_bene = max ( match_bene, revcomp.bene );

                    if ( match_bene > 0.0 ) {
                        if ( DEBUG )
                            cerr << format ( "\tmatch_bene={:.2} "
                                             "fwd={}@{}={:.2} "
                                             "rev={}@{}={:.2} "
                                             "comp={}@{}={:.2} "
                                             "recvomp={}@{}={:.2}"
                                             "\n",
                                match_bene, fwd.len, fwd.idx, fwd.bene, rev.len,
                                rev.idx, rev.bene, comp.len, comp.idx,
                                comp.bene, revcomp.len, revcomp.idx,
                                revcomp.bene );
                    }

                    if ( match_bene <= fwd.bene ) {
                        best_match = fwd;
                    } else if ( match_bene <= rev.bene ) {
                        best_match = rev;
                    } else if ( match_bene <= comp.bene ) {
                        best_match = comp;
                    } else if ( match_bene <= revcomp.bene ) {
                        best_match = revcomp;
                    }

                    if ( best_match.len >= min_match ) {
                        if ( best_match.idx > 50000000000 )
                            cerr << format (
                                "Bogus match delta {}\n", best_match.idx );

                        ssize_t delta = best_match.idx - prev_match;

                        if ( DEBUG )
                            cerr << format ( "\tidx={} Potential match: "
                                             "type {} len={} @ "
                                             "{} delta={}\n",
                                idx, best_match.type, best_match.len,
                                best_match.idx, delta );


                        // Assume in middle of literal
                        // To beat:
                        // varint(20) must fit in 2 bytes
                        // (1+1+2) varint(24) must fit in 3
                        // bytes (1+1+3) varint(28) must fit
                        // in 4 bytes (1+1+4) varint(32)
                        // must fit in 5 bytes (1+1+5),
                        // which it always will
                        if ( ( best_match.len >= 23 // 20
                                 && llabs ( delta ) < ( 1 << 13 ) )
                            || ( best_match.len >= 24
                                && llabs ( delta ) < ( 1 << 20 ) )
                            || ( best_match.len >= 32 ) ) {
                            emit_acgts_zstd ( acgts, ops );

                            uint8_t op = 0;
                            switch ( best_match.type ) {
                            case 'F': op = 0b100'00000; break;
                            case 'R': op = 0b101'00000; break;
                            case 'C': op = 0b110'00000; break;
                            case 'O': op = 0b111'00000; break;
                            default:
                                cerr << format ( "Unknown match_type "
                                                 "{}\n",
                                    best_match.type );
                                abort ();
                            }

                            fprintf ( fannot, "%lu,%lu\n", best_match.idx,
                                best_match.len );

                            if ( DEBUG )
                                cerr << format ( "Match: {},{},{}\tdelta={}\n",
                                    best_match.type, best_match.idx,
                                    best_match.len, delta );

                            if ( delta < 0 )
                                delta = ( delta * -2 ) + 1; // negative=odd
                                                            // -1=3, -2=5,
                                                            // -3=7,
                                                            // ...
                            else
                                delta = delta * 2; // positive=even
                                                   // 0=2, 1=4, 2=6,
                                                   // ....

                            emit_oplen_zstd ( op, best_match.len - 20, ops );
                            emit_varint_zstd ( delta, ops );

                            prev_match = best_match.idx + best_match.len - 1;
                            idx += best_match.len;

                            ++match_cnt;
                            match_sum += best_match.len;

                            continue;
                        }
                    }
                }
            }

            { // ACGT literal
                if ( idx < blk_end && isACGT ( in[idx] ) ) {
                    acgts += in[idx];
                    idx += 1;

                    // Might as well fill the byte
                    if ( acgts.size () > 2 && ( acgts.size () % 4 != 0 )
                        && idx < blk_end && isACGT ( in[idx] ) )
                        acgts += in[idx++];
                    if ( acgts.size () > 2 && ( acgts.size () % 4 != 0 )
                        && idx < blk_end && isACGT ( in[idx] ) )
                        acgts += in[idx++];
                    if ( acgts.size () > 2 && ( acgts.size () % 4 != 0 )
                        && idx < blk_end && isACGT ( in[idx] ) )
                        acgts += in[idx++];

                    if ( acgts.size () >= 1'000'000 ) // reduce memory
                        emit_acgts_zstd ( acgts, ops );
                }
            }
        }

        emit_acgts_zstd ( acgts, ops );

        blk.hash = 0; // TODO

        if ( ops.empty () ) return 1;

        if ( DEBUG ) {
            cerr << format ( "ops.size={}\n", ops.size () );
            cerr << format ( "zstd version is {} bound={}\n",
                ZSTD_versionString (), ZSTD_compressBound ( ops.size () ) );
        }

        string buf ( ZSTD_compressBound ( ops.size () ), ' ' );
        size_t zsize = ZSTD_compress (
            buf.data (), buf.size (), ops.data (), ops.size (), 21 );

        if ( ZSTD_isError ( zsize ) ) {
            cerr << format ( "zstd error {}\n", ZSTD_getErrorName ( zsize ) );
            return 1;
        } else {
            cerr << format (
                "Ending block raw:{} in:{} output: {} bytes {:.2}% {:.2}%\n",
                blk.uncomp_size, ops.size (), zsize,
                100.0 * ops.size () / blk.uncomp_size,
                100.0 * zsize / blk.uncomp_size );
        }

        blk.comp_size = zsize;

        fwrite ( BLOCKBEG, 1, 8, fop );
        fwrite ( buf.data (), 1, zsize, fop );
        ops.clear ();
        fwrite ( BLOCKEND, 1, 8, fop );
    }

    if ( !filesystem::exists ( fname ) ) {
        cerr << format ( "File disappeared: {}\n", fname );
        return 1;
    }

    size_t now_sz = filesystem::file_size ( fname );
    if ( now_sz != in_sz ) {
        cerr << format ( "File {} changed size from {} to "
                         "{} during compression\n",
            fname, in_sz, now_sz );
        return 1;
    }

    if ( hash_file ( fname ) != hash ) {
        cerr << "File hash changed during compression\n";
        return 1;
    }

    fseek ( fop, toc_start, SEEK_SET );
    for ( auto &blk : tocs ) {
        cerr << format ( "\tWriting TOC: uncomp_size={}, comp_size={}\n",
            blk.uncomp_size, blk.comp_size );
        fwrite ( &blk, 1, sizeof ( blk ), fop );
    }

    rewind ( fop );
    fwrite ( ZMAGIC, 1, 8, fop );

    fclose ( fop );

    if ( rename ( ( fname + "_byte.tmp" ).data (), ( fname + "_byte" ).data () )
        != 0 ) {
        perror ( "Couldn't rename file" );
        return 1;
    }

    gettimeofday ( &end, NULL );
    double elaps = dtime ( beg, end );

    struct rusage usage;
    timeval tv_zero;
    tv_zero.tv_sec = 0;
    tv_zero.tv_usec = 0;
    getrusage ( RUSAGE_SELF, &usage );
    double usertime = dtime ( tv_zero, usage.ru_utime );

    cerr << format ( "{} matches of {} bytes\n", match_cnt, match_sum );

    cerr << format ( "Compression ended, took {:.2f} wall "
                     "seconds ({:.2f} user)\n",
        elaps, usertime );

    return 0;
}

int compress_cseon2 ( const string &reference, const string &fname )
{
    size_t in_sz = 0, ref_sz = 0, hash_sz = 0;
    char *refs = (char *)mmap_file ( reference, ref_sz );
    uint64_t *ref_dict
        = (uint64_t *)mmap_file ( reference + ".hashtbl", hash_sz );
    char *in = (char *)mmap_file ( fname, in_sz );

    madvise ( (void *)in, in_sz, MADV_SEQUENTIAL );
    madvise ( (void *)refs, ref_sz, MADV_RANDOM );
    madvise ( (void *)ref_dict, hash_sz, MADV_RANDOM );

    const uint64_t hash = hash_file ( fname );

    unsigned int min_match = 70;
    if ( getenv ( "CSSEON_MINMATCH" ) != NULL ) {
        min_match = atoi ( getenv ( "CSSEON_MINMATCH" ) );
    }

    // ops, lits, offs, lens
    FILE *fop = fopen ( ( fname + "_byte2.tmp" ).data (), "wb" );

    size_t fret = fwrite ( BADMAGIC, 1, 8, fop );
    if ( fret != 8 ) {
        perror ( "fwrite failed " );
        return 1;
    }

    const size_t blk_size = max ( (size_t)1 << 23, 1024 + ( in_sz ) / 1 );

    size_t remain = in_sz;
    vector<Toc> tocs;
    Toc ent;
    while ( remain > 0 ) {
        auto sz = min ( blk_size, remain );
        remain -= sz;
        ent.uncomp_size = sz;
        tocs.push_back ( ent );
        cerr << format ( "\tBlock size is {}, remaining is {}\n", sz, remain );
    }

    size_t toc_size = tocs.size ();
    fwrite ( &toc_size, 1, 8, fop );
    size_t toc_start = ftell ( fop );

    for ( auto blk : tocs ) { fwrite ( &blk, 1, sizeof ( blk ), fop ); }

    timeval beg, end;
    gettimeofday ( &beg, NULL );
    cerr << "Compression starting\n";

    uint64_t match_cnt = 0, match_sum = 0;

    size_t idx = 0;
    for ( auto &blk : tocs ) {
        cerr << format ( "\nStarting block @ {}/{} ({:.4}%), size={}\n", idx,
            in_sz, 100.0 * idx / in_sz, blk.uncomp_size );

        size_t blk_end = idx + blk.uncomp_size;

        // bene is symbols/bit
        int64_t prev_match = 0;
        string ops;

        string allasciis;
        string allacgts;
        string acgts;

        while ( idx < blk_end ) {
            // ASCII
            if ( !isACGT ( in[idx] ) ) {
                string asciis;
                while ( idx < blk_end
                    && !( isACGT ( in[idx] ) && isACGT ( in[idx + 3] ) ) ) {
                    asciis += in[idx];
                    ++idx;
                }

                ops.append ( format ( "0{},", asciis.size () ) );
                allasciis += asciis;
                asciis.clear ();
                continue;
            }

            while ( idx < blk_end && isACGT ( in[idx] ) ) { // Reference
                if ( idx > 32 && idx < ( blk_end - 32 ) ) [[likely]] {
                    RefMatch fwd = {}, comp = {}, best_match = {};

                    fwd = ref_search_fwd (
                        refs, ref_sz, ref_dict, in, blk_end, idx, prev_match );
                    comp = ref_search_comp (
                        refs, ref_sz, ref_dict, in, blk_end, idx, prev_match );

                    double match_bene = 0.0;
                    match_bene = max ( match_bene, fwd.bene );
                    match_bene = max ( match_bene, comp.bene );

                    if ( match_bene <= fwd.bene ) {
                        best_match = fwd;
                    } else if ( match_bene <= comp.bene ) {
                        best_match = comp;
                    }

                    if ( best_match.len >= min_match ) {
                        if ( best_match.idx > 50000000000 )
                            cerr << format (
                                "Bogus match delta {}\n", best_match.idx );

                        char op = 'X';
                        switch ( best_match.type ) {
                        case 'F': op = '3'; break;
                        case 'R': op = '4'; break;
                        case 'C': op = '5'; break;
                        case 'O': op = '6'; break;
                        default:
                            cerr << format ( "Unknown match_type "
                                             "{}\n",
                                best_match.type );
                            abort ();
                        }

                        if ( !acgts.empty () ) {
                            ops.append ( format ( "1{},", acgts.size () ) );
                            allacgts += acgts;
                            acgts.clear ();
                        }

                        ++match_cnt;
                        match_sum += best_match.len;

                        ssize_t delta = best_match.idx - prev_match;

                        ops.append ( format (
                            "{}{},{},", op, delta, best_match.len - 70 ) );
                        cerr << format (
                            "{}{},{}\n", op, delta, best_match.len );

                        prev_match = best_match.idx + best_match.len - 1;
                        idx += best_match.len;

                        continue;
                    }
                }

                acgts += in[idx];
                idx += 1;
            }

            if ( !acgts.empty () ) {
                ops.append ( format ( "1{},", acgts.size () ) );
                allacgts += acgts;
                acgts.clear ();
            }
        }

        ops.append ( format ( "1{},", acgts.size () ) );

        blk.hash = 0; // TODO
        blk.comp_size = 0;

        if ( ops.empty () ) return 1;

        fwrite ( BLOCKBEG, 1, 8, fop );

        size_t maxbuf = max ( ops.size (), acgts.size () );
        maxbuf = max ( maxbuf, allasciis.size () );
        maxbuf = max ( maxbuf, allacgts.size () );

        string buf ( ZSTD_compressBound ( maxbuf ), ' ' );

        size_t zsize = ZSTD_compress (
            buf.data (), buf.size (), ops.data (), ops.size (), 21 );
        if ( ZSTD_isError ( zsize ) ) {
            cerr << format ( "zstd error {}\n", ZSTD_getErrorName ( zsize ) );
            return 1;
        }
        fwrite ( &zsize, 1, 8, fop );
        fwrite ( buf.data (), 1, zsize, fop );
        cerr << format ( "Ops compress: {} in {} out\n", ops.size (), zsize );
        blk.comp_size += zsize;


        zsize = ZSTD_compress (
            buf.data (), buf.size (), allacgts.data (), allacgts.size (), 21 );
        if ( ZSTD_isError ( zsize ) ) {
            cerr << format ( "zstd error {}\n", ZSTD_getErrorName ( zsize ) );
            return 1;
        }
        fwrite ( &zsize, 1, 8, fop );
        fwrite ( buf.data (), 1, zsize, fop );
        cerr << format (
            "ACGT compress: {} in {} out\n", allacgts.size (), zsize );
        blk.comp_size += zsize;
        fwrite ( allacgts.data (), 1, zsize, fop );


        zsize = ZSTD_compress ( buf.data (), buf.size (), allasciis.data (),
            allasciis.size (), 21 );
        if ( ZSTD_isError ( zsize ) ) {
            cerr << format ( "zstd error {}\n", ZSTD_getErrorName ( zsize ) );
            return 1;
        }
        fwrite ( &zsize, 1, 8, fop );
        fwrite ( buf.data (), 1, zsize, fop );
        cerr << format ( "compress: {} in {} out\n", allasciis.size (), zsize );

        blk.comp_size += zsize;

        fwrite ( BLOCKEND, 1, 8, fop );

        ofstream acgt ( "acgts" );
        acgt << allacgts;
        ofstream ascii ( "ascii" );
        ascii << allasciis;
    }

    if ( !filesystem::exists ( fname ) ) {
        cerr << format ( "File disappeared: {}\n", fname );
        return 1;
    }

    size_t now_sz = filesystem::file_size ( fname );
    if ( now_sz != in_sz ) {
        cerr << format ( "File {} changed size from {} to "
                         "{} during compression\n",
            fname, in_sz, now_sz );
        return 1;
    }

    if ( hash_file ( fname ) != hash ) {
        cerr << "File hash changed during compression\n";
        return 1;
    }

    fseek ( fop, toc_start, SEEK_SET );
    for ( auto &blk : tocs ) {
        cerr << format ( "\tWriting TOC: uncomp_size={}, comp_size={}\n",
            blk.uncomp_size, blk.comp_size );
        fwrite ( &blk, 1, sizeof ( blk ), fop );
    }

    rewind ( fop );
    fwrite ( ZMAGIC, 1, 8, fop );

    fclose ( fop );

    if ( rename (
             ( fname + "_byte2.tmp" ).data (), ( fname + "_byte2" ).data () )
        != 0 ) {
        perror ( "Couldn't rename file" );
        return 1;
    }

    gettimeofday ( &end, NULL );
    double elaps = dtime ( beg, end );

    struct rusage usage;
    timeval tv_zero;
    tv_zero.tv_sec = 0;
    tv_zero.tv_usec = 0;
    getrusage ( RUSAGE_SELF, &usage );
    double usertime = dtime ( tv_zero, usage.ru_utime );

    cerr << format ( "Compression ended, took {:.2f} wall "
                     "seconds ({:.2f} user)\n",
        elaps, usertime );

    return 0;
}

int compress_cseon3 ( const string &reference, const string &fname )
{
    size_t in_sz = 0, ref_sz = 0, hash_sz = 0;
    char *refs = (char *)mmap_file ( reference, ref_sz );
    uint64_t *ref_dict
        = (uint64_t *)mmap_file ( reference + ".hashtbl", hash_sz );
    char *in = (char *)mmap_file ( fname, in_sz );

    madvise ( (void *)in, in_sz, MADV_SEQUENTIAL );
    madvise ( (void *)refs, ref_sz, MADV_RANDOM );
    madvise ( (void *)ref_dict, hash_sz, MADV_RANDOM );

    const uint64_t hash = hash_file ( fname );

    unsigned int min_match = 70;
    if ( getenv ( "CSSEON_MINMATCH" ) != NULL ) {
        min_match = atoi ( getenv ( "CSSEON_MINMATCH" ) );
    }

    // ops, lits, offs, lens
    FILE *fop = fopen ( ( fname + "_byte3.tmp" ).data (), "wb" );

    size_t fret = fwrite ( BADMAGIC, 1, 8, fop );
    if ( fret != 8 ) {
        perror ( "fwrite failed " );
        return 1;
    }

    const size_t blk_size = max ( (size_t)1 << 23, 1024 + ( in_sz ) / 1 );

    size_t remain = in_sz;
    vector<Toc> tocs;
    Toc ent;
    while ( remain > 0 ) {
        auto sz = min ( blk_size, remain );
        remain -= sz;
        ent.uncomp_size = sz;
        tocs.push_back ( ent );
        cerr << format ( "\tBlock size is {}, remaining is {}\n", sz, remain );
    }

    size_t toc_size = tocs.size ();
    fwrite ( &toc_size, 1, 8, fop );
    size_t toc_start = ftell ( fop );

    for ( auto blk : tocs ) { fwrite ( &blk, 1, sizeof ( blk ), fop ); }

    timeval beg, end;
    gettimeofday ( &beg, NULL );
    cerr << "Compression starting\n";

    size_t idx = 0;
    for ( auto &blk : tocs ) {
        cerr << format ( "\nStarting block @ {}/{} ({:.4}%), size={}\n", idx,
            in_sz, 100.0 * idx / in_sz, blk.uncomp_size );

        size_t blk_end = idx + blk.uncomp_size;

        // bene is symbols/bit
        int64_t prev_match = 0;
        string asciis;
        string allasciis;

        string ops;

        while ( idx < blk_end ) {
            { // Reference
                if ( idx < ( blk_end - 32 ) ) [[likely]] {
                    RefMatch fwd = {}, rev = {}, comp = {}, revcomp = {},
                             best_match = {};

                    fwd = ref_search_fwd (
                        refs, ref_sz, ref_dict, in, blk_end, idx, prev_match );
                    comp = ref_search_comp (
                        refs, ref_sz, ref_dict, in, blk_end, idx, prev_match );

                    double match_bene = 0.0;
                    match_bene = max ( match_bene, fwd.bene );
                    match_bene = max ( match_bene, comp.bene );
                    match_bene = max ( match_bene, rev.bene );
                    match_bene = max ( match_bene, revcomp.bene );

                    if ( match_bene <= fwd.bene ) {
                        best_match = fwd;
                    } else if ( match_bene <= rev.bene ) {
                        best_match = rev;
                    } else if ( match_bene <= comp.bene ) {
                        best_match = comp;
                    } else if ( match_bene <= revcomp.bene ) {
                        best_match = revcomp;
                    }

                    if ( best_match.len >= min_match ) {
                        if ( best_match.idx > 50000000000 )
                            cerr << format (
                                "Bogus match delta {}\n", best_match.idx );
                        ssize_t delta = best_match.idx - prev_match;

                        if ( ( best_match.len >= 23 // 20
                                 && llabs ( delta ) < ( 1 << 13 ) )
                            || ( best_match.len >= 24
                                && llabs ( delta ) < ( 1 << 20 ) )
                            || ( best_match.len >= 32 ) ) {
                            char op = 'X';
                            switch ( best_match.type ) {
                            case 'F': op = '3'; break;
                            case 'R': op = '4'; break;
                            case 'C': op = '5'; break;
                            case 'O': op = '6'; break;
                            default:
                                cerr << format ( "Unknown match_type "
                                                 "{}\n",
                                    best_match.type );
                                abort ();
                            }

                            if ( !asciis.empty () ) {
                                ops.append (
                                    format ( "0{},", asciis.size () ) );
                                allasciis.append ( asciis );
                                asciis.clear ();
                            }

                            ops.append ( format (
                                "{}{},{},", op, delta, best_match.len - 20 ) );

                            prev_match = best_match.idx + best_match.len - 1;
                            idx += best_match.len;

                            continue;
                        }
                    }
                }
            }


            { // ACGT literals
                asciis.push_back ( in[idx] );
                ++idx;
            }
        }

        ops.append ( format ( "0{},", asciis.size () ) );
        allasciis.append ( asciis );

        blk.hash = 0; // TODO
        blk.comp_size = 0;

        if ( ops.empty () ) return 1;

        fwrite ( BLOCKBEG, 1, 8, fop );

        size_t maxbuf = max ( ops.size (), allasciis.size () );

        string buf ( ZSTD_compressBound ( maxbuf ), ' ' );

        size_t zsize = ZSTD_compress (
            buf.data (), buf.size (), ops.data (), ops.size (), 21 );
        if ( ZSTD_isError ( zsize ) ) {
            cerr << format ( "zstd error {}\n", ZSTD_getErrorName ( zsize ) );
            return 1;
        }
        fwrite ( &zsize, 1, 8, fop );
        fwrite ( buf.data (), 1, zsize, fop );
        cerr << format ( "Ops compress: {} in {} out\n", ops.size (), zsize );
        blk.comp_size += zsize;

        zsize = ZSTD_compress ( buf.data (), buf.size (), allasciis.data (),
            allasciis.size (), 21 );
        if ( ZSTD_isError ( zsize ) ) {
            cerr << format ( "zstd error {}\n", ZSTD_getErrorName ( zsize ) );
            return 1;
        }
        fwrite ( &zsize, 1, 8, fop );
        fwrite ( buf.data (), 1, zsize, fop );
        cerr << format (
            "ASCII compress: {} in {} out\n", allasciis.size (), zsize );
        blk.comp_size += zsize;

        fwrite ( BLOCKEND, 1, 8, fop );
    }

    if ( !filesystem::exists ( fname ) ) {
        cerr << format ( "File disappeared: {}\n", fname );
        return 1;
    }

    size_t now_sz = filesystem::file_size ( fname );
    if ( now_sz != in_sz ) {
        cerr << format ( "File {} changed size from {} to "
                         "{} during compression\n",
            fname, in_sz, now_sz );
        return 1;
    }

    if ( hash_file ( fname ) != hash ) {
        cerr << "File hash changed during compression\n";
        return 1;
    }

    fseek ( fop, toc_start, SEEK_SET );
    for ( auto &blk : tocs ) {
        cerr << format ( "\tWriting TOC: uncomp_size={}, comp_size={}\n",
            blk.uncomp_size, blk.comp_size );
        fwrite ( &blk, 1, sizeof ( blk ), fop );
    }

    rewind ( fop );
    fwrite ( ZMAGIC, 1, 8, fop );

    fclose ( fop );

    if ( rename (
             ( fname + "_byte3.tmp" ).data (), ( fname + "_byte3" ).data () )
        != 0 ) {
        perror ( "Couldn't rename file" );
        return 1;
    }

    gettimeofday ( &end, NULL );
    double elaps = dtime ( beg, end );

    struct rusage usage;
    timeval tv_zero;
    tv_zero.tv_sec = 0;
    tv_zero.tv_usec = 0;
    getrusage ( RUSAGE_SELF, &usage );
    double usertime = dtime ( tv_zero, usage.ru_utime );

    cerr << format ( "Compression ended, took {:.2f} wall "
                     "seconds ({:.2f} user)\n",
        elaps, usertime );

    return 0;
}

int compress_cseon4 ( const string &reference, const string &fname )
{
    size_t in_sz = 0, ref_sz = 0, hash_sz = 0;
    char *refs = (char *)mmap_file ( reference, ref_sz );
    uint64_t *ref_dict
        = (uint64_t *)mmap_file ( reference + ".hashtbl", hash_sz );
    char *in = (char *)mmap_file ( fname, in_sz );

    madvise ( (void *)in, in_sz, MADV_SEQUENTIAL );
    madvise ( (void *)refs, ref_sz, MADV_RANDOM );
    madvise ( (void *)ref_dict, hash_sz, MADV_RANDOM );

    const uint64_t hash = hash_file ( fname );

    unsigned int min_match = 70;
    if ( getenv ( "CSSEON_MINMATCH" ) != NULL ) {
        min_match = atoi ( getenv ( "CSSEON_MINMATCH" ) );
    }

    // ops, lits, offs, lens
    FILE *fop = fopen ( ( fname + "_byte4.tmp" ).data (), "wb" );

    size_t fret = fwrite ( BADMAGIC, 1, 8, fop );
    if ( fret != 8 ) {
        perror ( "fwrite failed " );
        return 1;
    }

    cerr << format ( "zstd version is {}\n", ZSTD_versionString () );
    const size_t blk_size = max ( (size_t)1 << 23, 1024 + ( in_sz ) / 1 );

    size_t remain = in_sz;
    vector<Toc> tocs;
    Toc ent;
    while ( remain > 0 ) {
        auto sz = min ( blk_size, remain );
        remain -= sz;
        ent.uncomp_size = sz;
        tocs.push_back ( ent );
        cerr << format ( "\tBlock size is {}, remaining is {}\n", sz, remain );
    }

    size_t toc_size = tocs.size ();
    fwrite ( &toc_size, 1, 8, fop );
    size_t toc_start = ftell ( fop );

    for ( auto blk : tocs ) { fwrite ( &blk, 1, sizeof ( blk ), fop ); }

    timeval beg, end;
    gettimeofday ( &beg, NULL );
    cerr << "Compression starting\n";

    size_t idx = 0;
    for ( auto &blk : tocs ) {
        cerr << format ( "\nStarting block @ {}/{} ({:.4}%), size={}\n", idx,
            in_sz, 100.0 * idx / in_sz, blk.uncomp_size );

        size_t blk_end = idx + blk.uncomp_size;
        blk.hash = XXH3_64bits ( &in[idx], blk.uncomp_size );
        cerr << format ( "Block XXH3 hash is {:x}\n", blk.hash );

        int64_t prev_match = 0;

        const size_t OP = 0;
        const size_t COM = 1;
        const size_t SEQ = 2;
        const size_t RLE = 3;
        const size_t ASCII = 4;
        const size_t ID = 5;
        const size_t MATCH = 6;
        const size_t LF = 9;
        vector<string> streams ( 7 );

        while ( idx < blk_end ) {
            { // LF
                if ( in[idx] == '\n' ) {
                    streams[OP] += format ( "{}", LF );
                    ++idx;
                    continue;
                }
            }

            { // RLE
                uint64_t rep_len = 0;
                const char rep_base = in[idx];
                while (
                    idx + rep_len < in_sz && in[idx + rep_len] == rep_base ) {
                    ++rep_len;
                }

                if ( rep_len > 8 ) {
                    streams[OP] += format ( "{}{:x} ", RLE, rep_len - 1 );
                    streams[RLE] += rep_base;
                    idx += rep_len;

                    continue;
                }
            }

            {                           // HDR
                if ( in[idx] == '@' ) { // || in[idx] == ';' || in[idx] == '>' )
                                        // {
                    ++idx;              // skip at
                    size_t idlen = 0;
                    while ( in[idx] != ' ' && in[idx] != '\n' ) {
                        streams[ID] += in[idx];
                        ++idlen;
                        ++idx;
                    }
                    if ( idlen ) streams[OP] += format ( "{}{:x} ", ID, idlen );

                    idlen = 0;
                    while ( in[idx] != '\n' ) {
                        streams[COM] += in[idx];
                        ++idlen;
                        ++idx;
                    }
                    ++idx; // skip newline
                    if ( idlen ) {
                        streams[OP] += format ( "{}{:x} ", COM, idlen );
                        ++idx;
                    }
                    continue;
                }
            }


            if ( idx < ( blk_end - 8 ) && isACGNT ( in[idx] )
                && isACGNT ( in[idx + 4] ) && isACGNT ( in[idx + 7] ) ) {
                string acgts;

                while ( isACGNT ( in[idx] ) && idx < ( blk_end - 32 ) ) {
                    // Reference
                    RefMatch fwd = {}, comp = {}, best_match = {};

                    fwd = ref_search_fwd (
                        refs, ref_sz, ref_dict, in, blk_end, idx, prev_match );
                    comp = ref_search_comp (
                        refs, ref_sz, ref_dict, in, blk_end, idx, prev_match );

                    double match_bene = 0.0;
                    match_bene = max ( match_bene, fwd.bene );
                    match_bene = max ( match_bene, comp.bene );

                    if ( match_bene <= fwd.bene ) {
                        best_match = fwd;
                    } else if ( match_bene <= comp.bene ) {
                        best_match = comp;
                    }

                    if ( best_match.len >= min_match ) {
                        if ( best_match.idx > 50000000000 )
                            cerr << format (
                                "Bogus match delta {}\n", best_match.idx );
                        ssize_t delta = best_match.idx - prev_match;

                        char op = 'X';
                        switch ( best_match.type ) {
                        case 'F': op = '5'; break;
                        case 'R': op = '6'; break;
                        case 'C': op = '7'; break;
                        case 'O': op = '8'; break;
                        default:
                            cerr << format ( "Unknown match_type "
                                             "{}\n",
                                best_match.type );
                            abort ();
                        }

                        if ( !acgts.empty () ) {
                            streams[OP]
                                += format ( "{}{:x} ", SEQ, acgts.size () );
                            streams[SEQ] += acgts;
                            acgts.clear ();
                        }

                        streams[OP] += format ( "{} ", MATCH );
                        streams[MATCH] += format (
                            "{}{:x} {:x} ", op, delta, best_match.len - 20 );

                        prev_match = best_match.idx + best_match.len - 1;
                        idx += best_match.len;
                    } else
                        acgts += in[idx++];
                } // while isACGT

                if ( !acgts.empty () ) {
                    streams[OP] += format ( "{}{:x} ", SEQ, acgts.size () );
                    streams[SEQ] += acgts;
                    acgts.clear ();
                }

                continue;
            } // if ACGNT

            { // Other
                if ( in[idx] != '\n' ) {
                    // streams[OP] += format ( "{} ", ASCII );
                    streams[OP] += format ( " ", ASCII );
                    streams[ASCII] += in[idx++];
                }
                /*
                  string ascii;
                  while ( in[idx] != '\n' && idx < blk_end ) {
                      ascii += in[idx++];
                  }
                  //streams[OP] += format ( "{}{} ", ASCII, ascii.size () );
                  streams[OP] += format ( " {:x} ", ascii.size () );
                  streams[ASCII] += ascii;
                  */
            }
        } // idx < blk_end

        blk.comp_size = 0;

        if ( streams[0].empty () ) return 1;

        streams[SEQ] = strtona4 ( streams[SEQ] );
        // streams[SEQ] = strtona3 ( streams[SEQ] );

        fwrite ( BLOCKBEG, 1, 8, fop );

        size_t maxbuf = 0;
        for ( const auto &s : streams ) { maxbuf = max ( maxbuf, s.size () ); }

        string buf ( ZSTD_compressBound ( maxbuf ), ' ' );

        int snum = 0;
        for ( const auto &s : streams ) {
            cerr << format ( "Stream {}: {:.98s}\n", snum, s );

            string diag = format ( "/tmp/{}", snum );
            FILE *fdig = fopen ( diag.data (), "wb" );
            fwrite ( s.data (), 1, s.size (), fdig );
            fclose ( fdig );

            size_t zsize = ZSTD_compress (
                buf.data (), buf.size (), s.data (), s.size (), 21 );
            if ( ZSTD_isError ( zsize ) ) {
                cerr << format (
                    "zstd error {}\n", ZSTD_getErrorName ( zsize ) );
                return 1;
            }
            fwrite ( &zsize, 1, 8, fop );
            fwrite ( buf.data (), 1, zsize, fop );
            cerr << format ( "\tcompress: {} in {} out\n", s.size (), zsize );
            blk.comp_size += zsize;

            ZSTD_CCtx *zstd_ctx = ZSTD_createCCtx ();
            if ( zstd_ctx == NULL ) cerr << "Can't create ZSTD context\n";

            // ZSTD_CCtx_params *params = ZSTD_createCCtxParams ();

            size_t zres;
            zres = ZSTD_CCtx_setParameter (
                zstd_ctx, ZSTD_c_compressionLevel, ZSTD_maxCLevel () );
            if ( ZSTD_isError ( zres ) )
                cerr << format (
                    "ZSTD error: {}\n", ZSTD_getErrorName ( zres ) );


            zres = ZSTD_CCtx_setParameter (
                zstd_ctx, ZSTD_c_strategy, ZSTD_btultra2 );
            if ( ZSTD_isError ( zres ) )
                cerr << format (
                    "ZSTD error: {}\n", ZSTD_getErrorName ( zres ) );

            zres = ZSTD_CCtx_setParameter (
                zstd_ctx, ZSTD_c_windowLog, ZSTD_WINDOWLOG_MAX );
            if ( ZSTD_isError ( zres ) )
                cerr << format (
                    "ZSTD error: {}\n", ZSTD_getErrorName ( zres ) );

            zres = ZSTD_CCtx_setParameter (
                zstd_ctx, ZSTD_c_enableLongDistanceMatching, 1 );
            if ( ZSTD_isError ( zres ) )
                cerr << format (
                    "ZSTD error: {}\n", ZSTD_getErrorName ( zres ) );

            zres = ZSTD_compress2 (
                zstd_ctx, buf.data (), buf.size (), s.data (), s.size () );
            if ( ZSTD_isError ( zres ) )
                cerr << format (
                    "ZSTD error: {}\n", ZSTD_getErrorName ( zres ) );

            cerr << format ( "compress2 size ={}\n", zres );


            /*
                    ZSTD_CCtx_params* const cctxParams =
               ZSTD_createCCtxParams(); if (cctxParams == NULL) cerr <<
               "ZSTD_createCCtxParams() failed!";
            ZSTD_CCtxParams_setParameter (
                cctxParams, ZSTD_c_compressionLevel, 21 );
        ZSTD_CCtxParams_setParameter(cctxParams, ZSTD_c_windowLog,
ZSTD_WINDOWLOG_MAX) ); ZSTD_CCtx *const cctx = ZSTD_createCCtx (); if ( cctx ==
NULL ) cerr << "ZSTD_createCCtx() failed!";
        ZSTD_CCtx_setParametersUsingCCtxParams(cctx, cctxParams) );
        {
            ZSTD_inBuffer inBuff = { s.data (), s.size (), 0 };
            ZSTD_outBuffer outBuff = { buf.data (), buf.size (), 0 };
            CHECK_ZSTD ( ZSTD_compressStream ( cctx, &outBuff, &inBuff ) );
            size_t const remaining = ZSTD_endStream ( cctx, &outBuff );
            size_t compressedSize = outBuff.pos;
            cerr << format (
                "Remaining {} size {}\n", remaining, compressedSize );
        }
        */

            // ZSTD_freeCCtxParams ( params );
            ZSTD_freeCCtx ( zstd_ctx );
            ++snum;
        }

        fwrite ( BLOCKEND, 1, 8, fop );
    } // TOC

    if ( !filesystem::exists ( fname ) ) {
        cerr << format ( "File disappeared: {}\n", fname );
        return 1;
    }

    size_t now_sz = filesystem::file_size ( fname );
    if ( now_sz != in_sz ) {
        cerr << format ( "File {} changed size from {} to "
                         "{} during compression\n",
            fname, in_sz, now_sz );
        return 1;
    }

    if ( hash_file ( fname ) != hash ) {
        cerr << "File hash changed during compression\n";
        return 1;
    }

    fseek ( fop, toc_start, SEEK_SET );
    for ( auto &blk : tocs ) {
        cerr << format ( "\tWriting TOC: uncomp_size={}, comp_size={}\n",
            blk.uncomp_size, blk.comp_size );
        fwrite ( &blk, 1, sizeof ( blk ), fop );
    }

    rewind ( fop );
    fwrite ( ZMAGIC, 1, 8, fop );

    fclose ( fop );

    if ( rename (
             ( fname + "_byte4.tmp" ).data (), ( fname + "_byte4" ).data () )
        != 0 ) {
        perror ( "Couldn't rename file" );
        return 1;
    }

    gettimeofday ( &end, NULL );
    double elaps = dtime ( beg, end );

    struct rusage usage;
    timeval tv_zero;
    tv_zero.tv_sec = 0;
    tv_zero.tv_usec = 0;
    getrusage ( RUSAGE_SELF, &usage );
    double usertime = dtime ( tv_zero, usage.ru_utime );

    cerr << format ( "Compression ended, took {:.2f} wall "
                     "seconds ({:.2f} user)\n",
        elaps, usertime );

    return 0;
}

void outop (
    string &ops, const int opcode, const ssize_t num, size_t &num_lits )
{
    if ( num_lits > 0 ) {
        size_t tmp = 0;
        outop ( ops, ASCII, num_lits, tmp );
        num_lits = 0;
    }

    if ( opcode < 0 || opcode > 7 || num < 0 )
        cerr << format ( "Bad op or len {} {}\n", opcode, num );

    uint8_t op = opcode << 5;

    // cerr << format("outop op={} num={}\n", opcode, num);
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

void falloc_thread ( const int fout, const size_t out_sz )
{
    const size_t alloc_sz = ( ( out_sz + 4096 - 1 ) / 4096 ) * 4096;
    cerr << "fallocating\n";
    const int ret = posix_fallocate ( fout, 0, alloc_sz );
    if ( ret != 0 ) {
        perror ( "posix_fallocate failed\n" );
    } else {
        cerr << format ( "fallocated {} bytes\n", alloc_sz );
    }
}

int decompress_cseon5 ( const string &reference, const string &fname )
{
    timeval beg, end;
    gettimeofday ( &beg, NULL );

    size_t ref_sz = 0;
    const char *refs = (const char *)mmap_file ( reference, ref_sz );

    string infname = fname + "_byte5";
    FILE *fin = fopen ( infname.data (), "rb" );
    if ( fin == NULL ) {
        cerr << format ( "Couldn't open {} for reading\n", infname );
        return 1;
    }

    uint64_t magic = 0;
    if ( fread ( &magic, 1, 8, fin ) != 8 ) {
        cerr << format ( "Couldn't read magic\n" );
        return 1;
    }

    if ( memcmp ( &magic, ZMAGIC, 8 ) != 0 ) {
        cerr << "Magic failure\n";
        return 1;
    }

    uint64_t toc_size = 0;
    fread ( &toc_size, 1, sizeof ( toc_size ), fin );
    cerr << format ( "TOC size is {}\n", toc_size );

    vector<Toc> tocs;

    size_t out_sz = 0;
    for ( uint64_t i = 0; i != toc_size; ++i ) {
        Toc ent;
        fread ( &ent, 1, sizeof ( ent ), fin );
        tocs.push_back ( ent );
        cerr << format ( "\tBlock {}: uncomp_size={} comp_size={} hash={:x}\n",
            i, ent.uncomp_size, ent.comp_size, ent.hash );
        out_sz += ent.uncomp_size;
    }

    cerr << format ( "out_sz={}\n", out_sz );

    string outfname = fname + "_decomp.tmp";
    // outfname = "/dev/null";

    int fout = open (
        outfname.data (), O_CREAT | O_TRUNC | O_RDWR, S_IRUSR | S_IWUSR );
    if ( fout == -1 ) {
        perror ( "Couldn't create file" );
        return 1;
    }

#if 0
    size_t alloc_sz = ( ( out_sz + 4096 - 1 ) / 4096 ) * 4096;
    cerr << format ( "fallocating {}\n", alloc_sz );

    int ret = posix_fallocate ( fout, 0, alloc_sz );
    // int ret = ftruncate ( fout, alloc_sz );
    if ( ret != 0 ) {
        perror ( "posix_fallocate failed\n" );
        return 1;
    }
#endif

    cerr << "Decompression starting\n";
    size_t uncomp_begin = 0;

#if 0
    thread t1 = thread ( falloc_thread, fout, out_sz );
    t1.detach (); // Don't care
#endif

    vector<thread> threads ( tocs.size () );

    for ( size_t blk_num = 0; blk_num != tocs.size (); ++blk_num ) {
        auto blk = tocs[blk_num];

        char blockbeg[8];
        fread ( &blockbeg, 1, 8, fin );
        if ( memcmp ( blockbeg, BLOCKBEG, 8 ) != 0 ) {
            cerr << format ( "Blockbeg failed at {}\n", ftell ( fin ) );
            return 1;
        } else {
            if ( DEBUG ) cerr << "\tBlockbeg found\n";
        }

        const auto comp_start = ftell ( fin );
        const auto comp_end = comp_start + blk.comp_size;
        const auto uncomp_end = uncomp_begin + blk.uncomp_size - 1;

        cerr << format ( "Starting thread #{}\n", blk_num );
        threads[blk_num] = thread ( decomp_helper5, blk_num, fileno ( fin ),
            fout, refs, ref_sz, comp_start, comp_end, uncomp_begin, uncomp_end,
            blk.hash );

        fseek ( fin, 64 + blk.comp_size, SEEK_CUR );
        uncomp_begin += blk.uncomp_size;
    }

    cerr << "Waiting...";
    for ( int i = threads.size () - 1; i >= 0; --i ) threads[i].join ();

    cerr << "All decompression threads completed.\n";
#if 0
    cerr << "Truncating...\n";
    int ret = ftruncate ( fout, out_sz );
    if ( ret ) {
        perror ( "Couldn't ftruncate" );
        return 1;
    }
#endif
    cerr << "Closing...\n";
    close ( fout );

    cerr << "Renaming...\n";

    if ( rename (
             ( fname + "_decomp.tmp" ).data (), ( fname + "_decomp" ).data () )
        != 0 ) {
        perror ( "Couldn't rename file" );
        return 1;
    }

    gettimeofday ( &end, NULL );
    double elaps = dtime ( beg, end );

    struct rusage usage;
    timeval tv_zero;
    tv_zero.tv_sec = 0;
    tv_zero.tv_usec = 0;
    getrusage ( RUSAGE_SELF, &usage );
    double usertime = dtime ( tv_zero, usage.ru_utime );

    cerr << format ( "Decompression ended, took {:.2f} wall "
                     "seconds ({:.2f} user)\n",
        elaps, usertime );

    return 1;
}


void cseon5_helper ( const int thrd_id, const char *in, const char *refs,
    const size_t ref_sz, const uint64_t *ref_dict, const size_t start,
    const size_t end, string &out, uint64_t &hash )
{
    unsigned int min_match = 70;
    if ( getenv ( "CSSEON_MINMATCH" ) != NULL ) {
        min_match = atoi ( getenv ( "CSSEON_MINMATCH" ) );
    }

    int clevel = ZSTD_maxCLevel ();
    const char *CSSEON_LEVEL = "CSSEON_LEVEL";
    if ( getenv ( CSSEON_LEVEL ) != NULL ) {
        clevel = atoi ( getenv ( CSSEON_LEVEL ) );
    }

    if ( clevel > 9 ) min_match = 220;

    size_t check_interval = 1;
    size_t match_check = 0;
    switch ( clevel ) {
    case 1:
    case 2:
    case 3: check_interval = 500ULL; break;
    case 4:
    case 5:
    case 6: check_interval = 20; break;
    case 7:
    case 8:
    case 9: check_interval = 5; break;
    case 10:
    case 11:
    case 12:
    case 13: check_interval = 2; break;
    default: check_interval = 1;
    }

    size_t idx = start;
    size_t blk_end = end;

    cerr << format (
        "    Started compression thread #{} from {} to {} (size={})\n", thrd_id,
        start, end, end - start );

    hash = XXH3_64bits ( in + start, end - start );
    cerr << format ( "  {} uncompressed XXH3 hash is {:x}\n", thrd_id, hash );

    vector<string> streams ( 7 );
    for ( auto &s : streams ) s.reserve ( ( end - start ) / 8 );

    int64_t prev_match = 0;
    size_t num_lits = 0;
    string acgts;
    acgts.reserve ( 3000 );

    while ( idx < blk_end ) [[likely]] {
        { // LF
            if ( in[idx] == '\n' ) [[unlikely]] {
                outop ( streams[OP], LF, 0, num_lits );
                ++idx;
                continue;
            }
        }

        { // RLE
            uint64_t rep_len = 0;
            const char rep_base = in[idx];
            while ( idx + rep_len < blk_end && in[idx + rep_len] == rep_base ) {
                ++rep_len;
            }

            if ( rep_len > 8 ) [[unlikely]] {
                outop ( streams[OP], RLE, rep_len, num_lits );
                streams[RLE] += rep_base;
                idx += rep_len;

                continue;
            }
        }

        {
            if ( idx < blk_end - 4 && in[idx] == '@' ) [[unlikely]] {
                ++idx; // skip @
                size_t idlen = 0;
                while ( in[idx] != ' ' && in[idx] != '\n' ) {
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

        if ( idx < ( blk_end - 8 ) && isACGNT ( in[idx] )
            && isACGNT ( in[idx + 4] ) && isACGNT ( in[idx + 7] ) ) {
            while ( isACGNT ( in[idx] ) && idx < ( blk_end - 32 ) ) [[likely]] {
                if ( ++match_check >= check_interval ) {
                    // cerr << format ( "Check {}\n", idx );
                    match_check = 0;
                    // Reference
                    RefMatch fwd = {}, comp = {}, best_match = {};

                    fwd = ref_search_fwd (
                        refs, ref_sz, ref_dict, in, blk_end, idx, prev_match );
                    comp = ref_search_comp (
                        refs, ref_sz, ref_dict, in, blk_end, idx, prev_match );

                    double match_bene = 0.0;
                    match_bene = max ( match_bene, fwd.bene );
                    match_bene = max ( match_bene, comp.bene );

                    if ( match_bene <= fwd.bene ) {
                        best_match = fwd;
                    } else if ( match_bene <= comp.bene ) {
                        best_match = comp;
                    }

                    if ( best_match.len >= min_match ) {
                        // cerr << format ( "match at {} len={}\n", idx,
                        // best_match.len );
                        if ( best_match.idx > 50000000000 )
                            cerr << format (
                                "Bogus match delta {}\n", best_match.idx );
                        ssize_t delta = best_match.idx - prev_match;
                        // cerr << format ( "best_match.idx={}\n",
                        // best_match.idx );

                        if ( !acgts.empty () ) {
                            outop ( streams[OP], SEQ, acgts.size (), num_lits );
                            streams[SEQ] += acgts;
                            acgts.clear ();
                        }

                        outop (
                            streams[OP], MATCH, best_match.len - 20, num_lits );
                        streams[MATCH]
                            += format ( "{}{:x}", best_match.type, delta );

                        prev_match = best_match.idx + best_match.len - 1;
                        idx += best_match.len;

                        continue; // while is
                    } // found match
                } // match_check

                acgts += in[idx];
                idx++;
            } // while isACGT

            if ( !acgts.empty () ) {
                outop ( streams[OP], SEQ, acgts.size (), num_lits );
                streams[SEQ] += acgts;
                acgts.clear ();
            }
        } // if ACGNT

        { // Other
            if ( in[idx] != '\n' ) [[likely]] {
                num_lits++;
                streams[ASCII] += in[idx++];
            }
        }
    } // idx < blk_end

    if ( num_lits ) {
        size_t tmp = 0;
        outop ( streams[OP], ASCII, num_lits, tmp );
    }


    if ( streams[0].empty () ) return;
#if 0
        streams[SEQ] = strtona4 ( streams[SEQ] );
#endif
    // streams[SEQ] = strtona3 ( streams[SEQ] );

    out.append ( BLOCKBEG, 8 );

    size_t maxbuf = 0;
    for ( const auto &s : streams ) { maxbuf = max ( maxbuf, s.size () ); }

    string buf ( ZSTD_compressBound ( maxbuf ), ' ' );

    cerr << format ( "zstd version is {}, compression level={}\n",
        ZSTD_versionString (), clevel );

    int snum = 0;
    for ( auto &s : streams ) {
        string desc;
        switch ( snum ) {
        case COM: desc = "COM"; break;
        case SEQ: desc = "SEQ"; break;
        case RLE: desc = "RLE"; break;
        case ASCII: desc = "ASCII"; break;
        case ID: desc = "ID"; break;
        case MATCH: desc = "MATCH"; break;
        case LF: desc = "LF"; break;
        default: desc = "UNKNOWN";
        }

        if ( snum == 0 ) {
            cerr << format ( "Stream#{} OP:\t ", snum );
            for ( size_t i = 0; i != s.size (); ++i ) {
                cerr << format ( "{:x} ", (unsigned uint8_t)s[i] );
                if ( i > 40 ) break;
            }
            cerr << "\n";
        } else {
            cerr << format ( "Stream#{} {}:\t {:.120s}\n", snum, desc, s );
        }

        int stream_level = clevel;
        switch ( snum ) {
        case OP:
            if ( clevel < 13 ) stream_level = 1;
            break;
        case COM:
            if ( clevel < 6 ) stream_level = 1;
            break;
        case SEQ:
            if ( clevel < 15 ) stream_level += 1;
            if ( clevel < 9 ) stream_level = 2;
            break;
        case RLE: stream_level = 9; break;
        case ASCII: stream_level = 1; break;
        case ID:
            if ( clevel < 13 ) stream_level = 3;
            break;
        case MATCH: stream_level -= 1;
        }
        stream_level = max ( stream_level, 1 );
        stream_level = min ( stream_level, ZSTD_maxCLevel () );

        size_t zsize = ZSTD_compress (
            buf.data (), buf.size (), s.data (), s.size (), stream_level );
        if ( ZSTD_isError ( zsize ) ) {
            cerr << format ( "zstd error {}\n", ZSTD_getErrorName ( zsize ) );
            return;
        }
        out.append ( (const char *)&zsize, 8 );
        out.append ( buf.data (), zsize );
        cerr << format ( "\tcompress: {:10} in {:10} out @ {}\n", s.size (),
            zsize, stream_level );

        s.clear ();
        s.shrink_to_fit ();

        ++snum;
    }

    out.append ( BLOCKEND, 8 );

    cerr << format (
        "    Compression thread #{} done, comp_sz={}\n", thrd_id, out.size () );
    return;
}

int compress_cseon5_thread ( const string &reference, const string &fname )
{
    timeval beg, end;
    gettimeofday ( &beg, NULL );
    size_t in_sz = 0, ref_sz = 0, hash_sz = 0;
    char *refs = (char *)mmap_file ( reference, ref_sz );
    uint64_t *ref_dict
        = (uint64_t *)mmap_file ( reference + ".hashtbl", hash_sz );
    char *in = (char *)mmap_file ( fname, in_sz );

    madvise ( (void *)in, in_sz, MADV_SEQUENTIAL );
    madvise ( (void *)refs, ref_sz, MADV_RANDOM );
    madvise ( (void *)ref_dict, hash_sz, MADV_RANDOM );

    const uint64_t hash = hash_file ( fname );

    // ops, lits, offs, lens
    FILE *fout = fopen ( ( fname + "_byte5.tmp" ).data (), "wb" );

    size_t fret = fwrite ( BADMAGIC, 1, 8, fout );
    if ( fret != 8 ) {
        perror ( "fwrite failed " );
        return 1;
    }

    int num_threads = 4;
    if ( getenv ( "CSSEON_THREADS" ) != NULL ) {
        num_threads = atoi ( getenv ( "CSSEON_THREADS" ) );
        cerr << format (
            "Using {} threads from $CSSEON_THREADS\n", num_threads );
    } else
        cerr << format ( "Using {} threads\n", num_threads );

    size_t blk_size = 500'000'000;
    if ( in_sz > num_threads * blk_size )
        blk_size = ( in_sz + num_threads ) / num_threads;
    else
        blk_size = in_sz;
    // const size_t blk_size = max ( (size_t)1 << 23, ( in_sz + 4 ) / 1 );

    size_t remain = in_sz;
    vector<Toc> tocs;
    Toc ent;
    while ( remain > 0 ) {
        auto sz = min ( blk_size, remain );
        remain -= sz;
        ent.uncomp_size = sz;
        tocs.push_back ( ent );
        cerr << format ( "\tBlock size is {}, remaining is {}\n", sz, remain );
    }

    vector<thread> threads ( tocs.size () );
    size_t toc_size = tocs.size ();
    fwrite ( &toc_size, 1, 8, fout );
    size_t toc_start = ftell ( fout );

    for ( auto blk : tocs ) { fwrite ( &blk, 1, sizeof ( blk ), fout ); }

    cerr << "Compression starting\n";

    vector<size_t> counts ( 9 );
    vector<size_t> bytes ( 9 );

    size_t idx = 0;
    vector<string> outs ( tocs.size () );
    int thrd_id = 0;
    for ( auto &blk : tocs ) {
        size_t start = idx;
        size_t end = idx + blk.uncomp_size;
        idx += blk.uncomp_size;
        cerr << format ( "\n    Starting block @ {}/{} ({:.4}%), size={}\n",
            start, in_sz, 100.0 * start / in_sz, end - start );

        threads[thrd_id] = thread ( cseon5_helper, thrd_id, in, refs, ref_sz,
            ref_dict, start, end, ref ( outs[thrd_id] ), ref ( blk.hash ) );

        ++thrd_id;
    } // TOC
    cerr << "Waiting...\n";
    for ( int i = threads.size () - 1; i >= 0; --i ) threads[i].join ();
    cerr << "Threads completed\n";

    thrd_id = 0;
    for ( const auto &out : outs ) {
        fwrite ( out.data (), 1, out.size (), fout );
        tocs[thrd_id].comp_size = out.size ();
        ++thrd_id;
    }

    if ( !filesystem::exists ( fname ) ) {
        cerr << format ( "File disappeared: {}\n", fname );
        return 1;
    }

    size_t now_sz = filesystem::file_size ( fname );
    if ( now_sz != in_sz ) {
        cerr << format ( "File {} changed size from {} to "
                         "{} during compression\n",
            fname, in_sz, now_sz );
        return 1;
    }

    if ( hash_file ( fname ) != hash ) {
        cerr << "File hash changed during compression\n";
        return 1;
    }

    fseek ( fout, toc_start, SEEK_SET );
    for ( auto &blk : tocs ) {
        cerr << format (
            "\tWriting TOC: uncomp_size={}, comp_size={} hash={:x}\n",
            blk.uncomp_size, blk.comp_size, blk.hash );
        fwrite ( &blk, 1, sizeof ( blk ), fout );
    }

    rewind ( fout );
    fwrite ( ZMAGIC, 1, 8, fout );

    fclose ( fout );

    if ( rename (
             ( fname + "_byte5.tmp" ).data (), ( fname + "_byte5" ).data () )
        != 0 ) {
        perror ( "Couldn't rename file" );
        return 1;
    }

    gettimeofday ( &end, NULL );
    double elaps = dtime ( beg, end );

    struct rusage usage;
    timeval tv_zero;
    tv_zero.tv_sec = 0;
    tv_zero.tv_usec = 0;
    getrusage ( RUSAGE_SELF, &usage );
    double usertime = dtime ( tv_zero, usage.ru_utime );

    cerr << format ( "Compression ended, took {:.2f} wall "
                     "seconds ({:.2f} user)\n",
        elaps, usertime );

    return 0;
}

int compress_cseon5 ( const string &reference, const string &fname )
{
    timeval beg, end;
    gettimeofday ( &beg, NULL );
    size_t in_sz = 0, ref_sz = 0, hash_sz = 0;
    char *refs = (char *)mmap_file ( reference, ref_sz );
    uint64_t *ref_dict
        = (uint64_t *)mmap_file ( reference + ".hashtbl", hash_sz );
    char *in = (char *)mmap_file ( fname, in_sz );

    madvise ( (void *)in, in_sz, MADV_SEQUENTIAL );
    madvise ( (void *)refs, ref_sz, MADV_RANDOM );
    madvise ( (void *)ref_dict, hash_sz, MADV_RANDOM );

    const uint64_t hash = hash_file ( fname );

    unsigned int min_match = 70;
    if ( getenv ( "CSSEON_MINMATCH" ) != NULL ) {
        min_match = atoi ( getenv ( "CSSEON_MINMATCH" ) );
    }

    int clevel = ZSTD_maxCLevel ();
    const char *CSSEON_LEVEL = "CSSEON_LEVEL";
    if ( getenv ( CSSEON_LEVEL ) != NULL ) {
        clevel = atoi ( getenv ( CSSEON_LEVEL ) );
    }

    if ( clevel > 9 ) min_match = 220;

    size_t check_interval = 1;
    size_t match_check = 0;
    switch ( clevel ) {
    case 1:
    case 2:
    case 3: check_interval = 500ULL; break;
    case 4:
    case 5:
    case 6: check_interval = 20; break;
    case 7:
    case 8:
    case 9: check_interval = 5; break;
    case 10:
    case 11:
    case 12:
    case 13: check_interval = 2; break;
    default: check_interval = 1;
    }

    // ops, lits, offs, lens
    FILE *fop = fopen ( ( fname + "_byte5.tmp" ).data (), "wb" );

    size_t fret = fwrite ( BADMAGIC, 1, 8, fop );
    if ( fret != 8 ) {
        perror ( "fwrite failed " );
        return 1;
    }


    int threads = 4;
    if ( getenv ( "CSSEON_THREADS" ) != NULL ) {
        threads = atoi ( getenv ( "CSSEON_THREADS" ) );
        cerr << format ( "Using {} threads from $CSSEON_THREADS\n", threads );
    } else
        cerr << format ( "Using {} threads\n", threads );

    size_t blk_size = 500'000'000;
    if ( in_sz > threads * blk_size )
        blk_size = ( in_sz + threads ) / threads;
    else
        blk_size = in_sz;
    // const size_t blk_size = max ( (size_t)1 << 23, ( in_sz + 4 ) / 1 );

    size_t remain = in_sz;
    vector<Toc> tocs;
    Toc ent;
    while ( remain > 0 ) {
        auto sz = min ( blk_size, remain );
        remain -= sz;
        ent.uncomp_size = sz;
        tocs.push_back ( ent );
        cerr << format ( "\tBlock size is {}, remaining is {}\n", sz, remain );
    }

    size_t toc_size = tocs.size ();
    fwrite ( &toc_size, 1, 8, fop );
    size_t toc_start = ftell ( fop );

    for ( auto blk : tocs ) { fwrite ( &blk, 1, sizeof ( blk ), fop ); }

    cerr << "Compression starting\n";

    vector<size_t> counts ( 9 );
    vector<size_t> bytes ( 9 );
    string acgts;
    acgts.reserve ( 3000 );

    size_t idx = 0;
    for ( auto &blk : tocs ) {
        cerr << format ( "\nStarting block @ {}/{} ({:.4}%), size={}\n", idx,
            in_sz, 100.0 * idx / in_sz, blk.uncomp_size );

        size_t num_lits = 0;
        int64_t prev_match = 0;
        size_t blk_end = idx + blk.uncomp_size;
        blk.hash = XXH3_64bits ( &in[idx], blk.uncomp_size );
        cerr << format ( "Block XXH3 hash is {:x}\n", blk.hash );

        vector<string> streams ( 7 );
        for ( auto &s : streams ) s.reserve ( blk.uncomp_size / 10 );

        while ( idx < blk_end ) {
            { // LF
                if ( in[idx] == '\n' ) {
                    outop ( streams[OP], LF, 0, num_lits );
                    counts[OP]++;
                    counts[LF]++;
                    bytes[LF] += 1;
                    ++idx;
                    continue;
                }
            }

            { // RLE
                uint64_t rep_len = 0;
                const char rep_base = in[idx];
                while (
                    idx + rep_len < blk_end && in[idx + rep_len] == rep_base ) {
                    ++rep_len;
                }

                if ( rep_len > 8 ) {
                    outop ( streams[OP], RLE, rep_len, num_lits );
                    counts[OP]++;
                    counts[RLE]++;
                    bytes[RLE] += rep_len;
                    streams[RLE] += rep_base;
                    idx += rep_len;

                    continue;
                }
            }

            {
                if ( idx < blk_end - 4 && in[idx] == '@' ) {
                    ++idx; // skip @
                    size_t idlen = 0;
                    while ( in[idx] != ' ' && in[idx] != '\n' ) {
                        streams[ID] += in[idx];
                        ++idlen;
                        ++idx;
                    }
                    outop ( streams[OP], ID, idlen, num_lits );
                    counts[OP]++;
                    counts[ID]++;
                    bytes[ID] += idlen;

                    if ( idx < blk_end && in[idx] == ' ' ) {
                        ++idx; // skip space
                        idlen = 0;
                        while ( idx < blk_end && in[idx] != '\n' ) {
                            streams[COM] += in[idx];
                            ++idlen;
                            ++idx;
                        }

                        outop ( streams[OP], COM, idlen, num_lits );
                        counts[OP]++;
                        counts[COM]++;
                        bytes[COM] += idlen;
                    }
                }
            }

            if ( idx < ( blk_end - 8 ) && isACGNT ( in[idx] )
                && isACGNT ( in[idx + 4] ) && isACGNT ( in[idx + 7] ) ) {
                while ( isACGNT ( in[idx] ) && idx < ( blk_end - 32 ) ) {
                    if ( ++match_check >= check_interval ) {
                        // cerr << format ( "Check {}\n", idx );
                        match_check = 0;
                        // Reference
                        RefMatch fwd = {}, comp = {}, best_match = {};

                        fwd = ref_search_fwd ( refs, ref_sz, ref_dict, in,
                            blk_end, idx, prev_match );
                        comp = ref_search_comp ( refs, ref_sz, ref_dict, in,
                            blk_end, idx, prev_match );

                        double match_bene = 0.0;
                        match_bene = max ( match_bene, fwd.bene );
                        match_bene = max ( match_bene, comp.bene );

                        if ( match_bene <= fwd.bene ) {
                            best_match = fwd;
                        } else if ( match_bene <= comp.bene ) {
                            best_match = comp;
                        }

                        if ( best_match.len >= min_match ) {
                            // cerr << format ( "match at {} len={}\n", idx,
                            // best_match.len );
                            if ( best_match.idx > 50000000000 )
                                cerr << format (
                                    "Bogus match delta {}\n", best_match.idx );
                            ssize_t delta = best_match.idx - prev_match;
                            // cerr << format ( "best_match.idx={}\n",
                            // best_match.idx );

                            if ( !acgts.empty () ) {
                                outop (
                                    streams[OP], SEQ, acgts.size (), num_lits );
                                streams[SEQ] += acgts;
                                counts[OP]++;
                                counts[SEQ]++;
                                bytes[SEQ] += acgts.size ();
                                acgts.clear ();
                            }

                            outop ( streams[OP], MATCH, best_match.len - 20,
                                num_lits );
                            counts[OP]++;
                            counts[MATCH]++;
                            bytes[MATCH] += best_match.len;
                            streams[MATCH]
                                += format ( "{}{:x}", best_match.type, delta );

                            prev_match = best_match.idx + best_match.len - 1;
                            idx += best_match.len;

                            continue; // while is
                        } // found match
                    } // match_check

                    acgts += in[idx];
                    idx++;
                } // while isACGT

                if ( !acgts.empty () ) {
                    outop ( streams[OP], SEQ, acgts.size (), num_lits );
                    streams[SEQ] += acgts;
                    counts[OP]++;
                    counts[SEQ]++;
                    bytes[SEQ] += acgts.size ();
                    acgts.clear ();
                }
            } // if ACGNT

            { // Other
                if ( in[idx] != '\n' ) {
                    num_lits++;
                    streams[ASCII] += in[idx++];
                    bytes[ASCII]++;
                }
            }
        } // idx < blk_end

        if ( num_lits ) {
            size_t tmp = 0;
            outop ( streams[OP], ASCII, num_lits, tmp );
            counts[OP]++;
            counts[ASCII]++;
            bytes[ASCII] += num_lits;
        }

        blk.comp_size = 0;

        if ( streams[0].empty () ) return 1;
#if 0
        streams[SEQ] = strtona4 ( streams[SEQ] );
#endif
        // streams[SEQ] = strtona3 ( streams[SEQ] );

        cerr << format ( "OPS:   {} {}\n", counts[OP], bytes[OP] );
        cerr << format ( "COM:   {} {}\n", counts[COM], bytes[COM] );
        cerr << format ( "SEQ:   {} {}\n", counts[SEQ], bytes[SEQ] );
        cerr << format ( "RLE:   {} {}\n", counts[RLE], bytes[RLE] );
        cerr << format ( "ASCII: {} {}\n", counts[ASCII], bytes[ASCII] );
        cerr << format ( "ID:    {} {}\n", counts[ID], bytes[ID] );
        cerr << format ( "MATCH: {} {}\n", counts[MATCH], bytes[MATCH] );
        cerr << format ( "LF:    {} {}\n", counts[LF], bytes[LF] );

        fwrite ( BLOCKBEG, 1, 8, fop );

        size_t maxbuf = 0;
        for ( const auto &s : streams ) { maxbuf = max ( maxbuf, s.size () ); }

        string buf ( ZSTD_compressBound ( maxbuf ), ' ' );

        cerr << format ( "zstd version is {}, compression level={}\n",
            ZSTD_versionString (), clevel );

        int snum = 0;
        for ( const auto &s : streams ) {
            string desc;
            switch ( snum ) {
            case COM: desc = "COM"; break;
            case SEQ: desc = "SEQ"; break;
            case RLE: desc = "RLE"; break;
            case ASCII: desc = "ASCII"; break;
            case ID: desc = "ID"; break;
            case MATCH: desc = "MATCH"; break;
            case LF: desc = "LF"; break;
            default: desc = "UNKNOWN";
            }

            if ( snum == 0 ) {
                cerr << format ( "Stream#{} OP:\t ", snum );
                for ( size_t i = 0; i != s.size (); ++i ) {
                    cerr << format ( "{:x} ", (unsigned uint8_t)s[i] );
                    if ( i > 40 ) break;
                }
                cerr << "\n";
            } else {
                cerr << format ( "Stream#{} {}:\t {:.120s}\n", snum, desc, s );
            }
#if 0
            string diag = format ( "/tmp/{}", snum );
            FILE *fdig = fopen ( diag.data (), "wb" );
            fwrite ( s.data (), 1, s.size (), fdig );
            fclose ( fdig );
#endif

            int stream_level = clevel;
            switch ( snum ) {
            case OP:
                if ( clevel < 13 ) stream_level = 1;
                break;
            case COM:
                if ( clevel < 6 ) stream_level = 1;
                break;
            case SEQ:
                if ( clevel < 15 ) stream_level += 1;
                if ( clevel < 9 ) stream_level = 2;
                break;
            case RLE: stream_level = 9; break;
            case ASCII: stream_level = 1; break;
            case ID:
                if ( clevel < 13 ) stream_level = 3;
                break;
            case MATCH: stream_level -= 1;
            }
            stream_level = max ( stream_level, 1 );
            stream_level = min ( stream_level, ZSTD_maxCLevel () );

            size_t zsize = ZSTD_compress (
                buf.data (), buf.size (), s.data (), s.size (), stream_level );

            if ( ZSTD_isError ( zsize ) ) {
                cerr << format (
                    "zstd error {}\n", ZSTD_getErrorName ( zsize ) );
                return 1;
            }
            fwrite ( &zsize, 1, 8, fop );
            fwrite ( buf.data (), 1, zsize, fop );
            cerr << format ( "\tcompress: {:10} in {:10} out @ {}\n", s.size (),
                zsize, stream_level );
            blk.comp_size += zsize;
#if 0

            ZSTD_CCtx *zstd_ctx = ZSTD_createCCtx ();
            if ( zstd_ctx == NULL ) cerr << "Can't create ZSTD context\n";


            size_t zres;
            zres = ZSTD_CCtx_setParameter (
                zstd_ctx, ZSTD_c_compressionLevel, 1 );
            // ZSTD_maxCLevel () );
            if ( ZSTD_isError ( zres ) )
                cerr << format (
                    "ZSTD error: {}\n", ZSTD_getErrorName ( zres ) );


            zres = ZSTD_CCtx_setParameter (
                zstd_ctx, ZSTD_c_strategy, ZSTD_btultra2 );
            if ( ZSTD_isError ( zres ) )
                cerr << format (
                    "ZSTD error: {}\n", ZSTD_getErrorName ( zres ) );

            zres = ZSTD_CCtx_setParameter (
                zstd_ctx, ZSTD_c_checksumFlag, 0);
            if ( ZSTD_isError ( zres ) )
                cerr << format (
                    "ZSTD error: {}\n", ZSTD_getErrorName ( zres ) );

            zres = ZSTD_CCtx_setParameter (
                zstd_ctx, ZSTD_c_windowLog, ZSTD_WINDOWLOG_MAX );
            if ( ZSTD_isError ( zres ) )
                cerr << format (
                    "ZSTD error: {}\n", ZSTD_getErrorName ( zres ) );

            zres = ZSTD_CCtx_setParameter (
                zstd_ctx, ZSTD_c_enableLongDistanceMatching, 1 );
            if ( ZSTD_isError ( zres ) )
                cerr << format (
                    "ZSTD error: {}\n", ZSTD_getErrorName ( zres ) );

            zres = ZSTD_compress2 (
                zstd_ctx, buf.data (), buf.size (), s.data (), s.size () );
            if ( ZSTD_isError ( zres ) )
                cerr << format (
                    "ZSTD error: {}\n", ZSTD_getErrorName ( zres ) );

            cerr << format ( "compress2 size ={}\n", zres );

            ZSTD_freeCCtx ( zstd_ctx );
#endif
            ++snum;
        }

        cerr << format ( "Writing blockend at {}\n", ftell ( fop ) );
        fwrite ( BLOCKEND, 1, 8, fop );
    } // TOC

    if ( !filesystem::exists ( fname ) ) {
        cerr << format ( "File disappeared: {}\n", fname );
        return 1;
    }

    size_t now_sz = filesystem::file_size ( fname );
    if ( now_sz != in_sz ) {
        cerr << format ( "File {} changed size from {} to "
                         "{} during compression\n",
            fname, in_sz, now_sz );
        return 1;
    }

    if ( hash_file ( fname ) != hash ) {
        cerr << "File hash changed during compression\n";
        return 1;
    }

    fseek ( fop, toc_start, SEEK_SET );
    for ( auto &blk : tocs ) {
        cerr << format (
            "\tWriting TOC: uncomp_size={}, comp_size={} hash={:x}\n",
            blk.uncomp_size, blk.comp_size, blk.hash );
        fwrite ( &blk, 1, sizeof ( blk ), fop );
    }

    rewind ( fop );
    fwrite ( ZMAGIC, 1, 8, fop );

    fclose ( fop );

    if ( rename (
             ( fname + "_byte5.tmp" ).data (), ( fname + "_byte5" ).data () )
        != 0 ) {
        perror ( "Couldn't rename file" );
        return 1;
    }

    gettimeofday ( &end, NULL );
    double elaps = dtime ( beg, end );

    struct rusage usage;
    timeval tv_zero;
    tv_zero.tv_sec = 0;
    tv_zero.tv_usec = 0;
    getrusage ( RUSAGE_SELF, &usage );
    double usertime = dtime ( tv_zero, usage.ru_utime );

    cerr << format ( "Compression ended, took {:.2f} wall "
                     "seconds ({:.2f} user)\n",
        elaps, usertime );

    return 0;
}

int decompress_file ( const string &reference, const string &fname )
{
    size_t in_sz = 0, ref_sz = 0;
    const char *refs = (const char *)mmap_file ( reference, ref_sz );
    const uint8_t *in = (const uint8_t *)mmap_file ( fname + "_byte", in_sz );

    //    if ( madvise ( (void *)refs, ref_sz,
    //    MADV_HUGEPAGE ) ) perror ( "madvise"
    //    );

    if ( memcmp ( in + 0, MAGIC, 8 ) != 0
        && memcmp ( in + 0, ZMAGIC, 8 ) != 0 ) {
        if ( memcmp ( in + 0, BADMAGIC, 8 ) == 0 )
            cerr << "Magic failure, partial "
                    "file\n";
        else
            cerr << "Magic failure\n";
        return 1;
    }

    size_t out_sz = 0;
    memcpy ( &out_sz, in + 8, 8 );

    uint64_t hash = 0;
    memcpy ( &hash, in + 16, 8 );
    cerr << format ( "File hash is {:x}\n", hash );

    string outfname = fname + "_decomp";
    int fout = open (
        outfname.data (), O_CREAT | O_TRUNC | O_RDWR, S_IRUSR | S_IWUSR );
    if ( fout == -1 ) {
        perror ( "Couldn't create file" );
        return 1;
    }

    cerr << format ( "fallocating {}\n", out_sz + 4096 );

    int ret = posix_fallocate ( fout, 0, out_sz + 4096 );
    if ( ret != 0 ) {
        perror ( "posix_fallocate failed\n" );
        return 1;
    }
    cerr << "mmap-ing " << outfname << ", size=" << out_sz << "\n";
    char *out = (char *)mmap (
        NULL, out_sz + 4096, PROT_READ | PROT_WRITE, MAP_SHARED, fout, 0 );
    // | MAP_POPULATE?
    if ( out == MAP_FAILED ) {
        perror ( "Couldn't mmap file" );
        return 1;
    }

    int threads = 0;
    // BS::thread_pool pool ( 1 );
    if ( getenv ( "CSSEON_THREADS" ) != NULL ) {
        threads = atoi ( getenv ( "CSSEON_THREADS" ) );
        cerr << format ( "Using {} threads from $CSSEON_THREADS\n", threads );
    }

    BS::thread_pool pool ( threads );
    cerr << format (
        "Thread pool started with {} threads\n", pool.get_thread_count () );
    std::atomic<int> dones { 0 };

    size_t comp_start = 0;
    size_t comp_end = 0;
    size_t uncomp_start = 0;
    size_t uncomp_end = 0;
    int comp_size = 0;
    int uncomp_size = 0;

    comp_start = 24; // Skip magic, total size,
                     // hash
    int thrd_id = 0;
    // 0.. 7  8..15  16..23  16..19     20..23
    // 24    V in_sz 8MAGIC 8SIZE  HASH
    // 4comp_size 4uncomp_size ZSTD  ...
    //                       ^ comp_start ^
    //                       comp_end
    size_t blocks = 0;
    while ( comp_end < in_sz ) {
        memcpy ( &comp_size, in + comp_start, 4 );
        memcpy ( &uncomp_size, in + comp_start + 4, 4 );
        comp_start += 8;
        cerr << format (
            "comp_size={} uncomp_size={}\n", comp_size, uncomp_size );

        if ( comp_size > 100'000'000 || uncomp_size > 100'000'000
            || comp_size <= 0 || uncomp_size <= 0 ) {
            cerr << format ( "Likely file corruption "
                             "comp_size={} uncomp_size={}\n",
                comp_size, uncomp_size );
        }

        unsigned long long zsize
            = ZSTD_getFrameContentSize ( in + comp_start, comp_size );

        if ( zsize == ZSTD_CONTENTSIZE_UNKNOWN
            || zsize == ZSTD_CONTENTSIZE_ERROR ) {
            cerr << format ( "Bad zstd size {}\n", zsize );
            return 1;
        }

        comp_end = comp_start + comp_size;
        uncomp_end += uncomp_size;
        /*
                cerr << format (
                    "comp_start={} comp_end={}
           uncomp_start={} uncomp_end={}\n",
                    comp_start, comp_end,
           uncomp_start, uncomp_end );
        */
        ++thrd_id,
            pool.detach_task ( [thrd_id, in, out, refs, ref_sz, comp_start,
                                   comp_end, uncomp_start, uncomp_end] {
                decomp_helper ( thrd_id, in, out, refs, ref_sz, comp_start,
                    comp_end, uncomp_start, uncomp_end );
            } );
        comp_start += comp_size;
        uncomp_start += uncomp_size;
        ++blocks;
        // sleep ( 5 );
    }

    cerr << format ( "blocks={} tasks queued={} "
                     "running={} total={}\n",
        blocks, pool.get_tasks_queued (), pool.get_tasks_running (),
        pool.get_tasks_total () );
    cerr << "Waiting...";
    pool.wait ();
    cerr << "pool done, truncating\n";
    munmap ( out, out_sz );

    ret = ftruncate ( fout, out_sz );
    if ( ret ) {
        perror ( "Couldn't ftruncate" );
        return 1;
    }
    close ( fout );
    return 0;
}

int compress_byte3 ( const string &reference, const string &fname )
{
    size_t in_sz = 0, ref_sz = 0, hash_sz = 0;
    char *refs = (char *)mmap_file ( reference, ref_sz );
    uint64_t *ref_dict
        = (uint64_t *)mmap_file ( reference + ".hashtbl", hash_sz );
    char *in = (char *)mmap_file ( fname, in_sz );

    madvise ( (void *)in, in_sz, MADV_SEQUENTIAL );
    madvise ( (void *)refs, ref_sz, MADV_RANDOM );
    madvise ( (void *)ref_dict, hash_sz, MADV_RANDOM );

    // ops, lits, offs, lens
    FILE *fop = fopen ( ( fname + "_byte" ).data (), "wb" );

    // bene is symbols/bit
    int64_t prev_match = 0;
    size_t idx = 0;
    string acgts;
    while ( idx < in_sz ) {
        if ( true || idx % 1'000'000 == 0 ) [[unlikely]] {
            cerr << format ( "idx={} {:.4}%\n", idx, 100.0 * idx / in_sz );
        }

        {
            // RLE
            char rep_base = '\0';
            uint64_t rep_len = 0;
            rep_base = in[idx];
            while ( idx + rep_len < in_sz && in[idx + rep_len] == rep_base ) {
                ++rep_len;
            }

            if ( rep_len > 4 ) // TODO: Tune
            {
                emit_acgts ( acgts, fop );

                cerr << format ( "RLE {} {}\n", rep_base, rep_len );

                uint8_t op = 0b011'00000;
                emit_oplen ( op, rep_len - 1, fop );
                fputc ( rep_base, fop );
                idx += rep_len;

                continue;
            }
        }

        {
            // ASCII literals
            uint64_t lits_len = 0;
            while ( ( lits_len < in_sz ) && !isACGT ( in[idx + lits_len] ) ) {
                ++lits_len;
            }

            if ( lits_len > 0 ) {
                emit_acgts ( acgts, fop );

                cerr << format ( "Emitting ASCII: {}\n", lits_len );

                uint8_t op = 0b001'00000;
                emit_oplen ( op, lits_len - 1, fop );
                for ( size_t i = 0; i != lits_len; ++i )
                    fputc ( in[idx + i], fop );
                idx += lits_len;

                continue;
            }
        }

        // Reference
        {
            RefMatch best_match = {};
            double match_bene = 0.0;
            if ( isACGT ( in[idx] ) ) // ref_search
                                      // will compare
                                      // subsequent
                                      // characters
            {
                // Not near end of accession
                if ( idx < ( in_sz - 32 ) ) [[likely]] {
                    RefMatch fwd = {}, rev = {}, comp = {}, revcomp = {};

                    fwd = ref_search_fwd (
                        refs, ref_sz, ref_dict, in, in_sz, idx, prev_match );
                    comp = ref_search_comp (
                        refs, ref_sz, ref_dict, in, in_sz, idx, prev_match );

                    match_bene = max ( match_bene, fwd.bene );
                    match_bene = max ( match_bene, rev.bene );
                    match_bene = max ( match_bene, comp.bene );
                    match_bene = max ( match_bene, revcomp.bene );
                    if ( match_bene >= 0.0 )
                        cerr << format ( "\tmatch_bene={} "
                                         "fwd={}@{} rev={} "
                                         "comp={} ({}) {}\n",
                            match_bene, fwd.len, fwd.idx, rev.len, comp.len,
                            comp.bene, comp.type );

                    if ( match_bene <= fwd.bene ) {
                        best_match = fwd;
                    } else if ( match_bene <= rev.bene ) {
                        best_match = rev;
                    } else if ( match_bene <= comp.bene ) {
                        best_match = comp;
                    } else if ( match_bene <= revcomp.bene ) {
                        best_match = revcomp;
                    }
                }
            }

            if ( best_match.len >= 20 ) {
                emit_acgts ( acgts, fop );

                uint8_t op = 0;
                switch ( best_match.type ) {
                case 'F': op = 0b100'00000; break;
                case 'R': op = 0b101'00000; break;
                case 'O': op = 0b110'00000; break;
                case 'C': op = 0b111'00000; break;
                default:
                    cerr << format ( "Unknown match_type "
                                     "{}\n",
                        best_match.type );
                    abort ();
                }
                emit_oplen ( op, best_match.len - 20, fop );
                ssize_t delta = best_match.idx - prev_match;
                prev_match = best_match.idx + best_match.len - 1;

                cerr << format ( "Match: type {} len={} @ "
                                 "{} delta={}\n",
                    best_match.type, best_match.len, best_match.idx, delta );

                if ( delta < 0 )
                    delta = ( delta * -2 ) + 1; // negative=odd
                                                // -1=3, -2=5,
                                                // -3=7,
                                                // ...
                else
                    delta = delta * 2; // positive=even
                                       // 0=2, 1=4, 2=6,
                                       // ....

                emit_varint ( delta, fop );

                idx += best_match.len;
                continue;
            }
        }

        // ACGT literal
        if ( isACGT ( in[idx] ) ) {
            acgts += in[idx];
            idx += 1;

            // Might as well fill the byte
            if ( acgts.size () > 2 && ( acgts.size () % 4 != 0 ) && idx < in_sz
                && isACGT ( in[idx] ) )
                acgts += in[idx++];
            if ( acgts.size () > 2 && ( acgts.size () % 4 != 0 ) && idx < in_sz
                && isACGT ( in[idx] ) )
                acgts += in[idx++];
            if ( acgts.size () > 2 && ( acgts.size () % 4 != 0 ) && idx < in_sz
                && isACGT ( in[idx] ) )
                acgts += in[idx++];

            if ( acgts.size () > 1'000'000 ) // reduce memory
                emit_acgts ( acgts, fop );
        }
    }

    emit_acgts ( acgts, fop );
    fclose ( fop );

    return 0;
}

int compress2 ( const string &reference, const string &fname )
{
    size_t in_sz, ref_sz, hash_sz;
    char *refs = (char *)mmap_file ( reference, ref_sz );
    uint64_t *ref_dict
        = (uint64_t *)mmap_file ( reference + ".hashtbl", hash_sz );
    char *in = (char *)mmap_file ( fname, in_sz );

    madvise ( (void *)in, in_sz, MADV_SEQUENTIAL );
    madvise ( (void *)refs, ref_sz, MADV_RANDOM );
    madvise ( (void *)ref_dict, hash_sz, MADV_RANDOM );

    FILE *fop = fopen ( ( fname + "_ops2" ).data (), "wb" );

    int64_t prev_match = 0;
    size_t idx = 0;
    while ( idx <= in_sz - 1 ) {
        // benes are nucleotides/bit

        if ( idx % 1'000'000 == 0 ) [[unlikely]] {
            cerr << format ( "idx={} {:.4}%\n", idx, 100.0 * idx / in_sz );
        }

        // Reference
        RefMatch fwd = {}, rev = {}, comp = {}, revcomp = {};

        // Not near end of accession
        double match_bene = 0.0;
        RefMatch best_match = {};
        if ( idx < ( in_sz - 32 ) ) [[likely]] {
            fwd = ref_search_fwd (
                refs, ref_sz, ref_dict, in, in_sz, idx, prev_match );
            comp = ref_search_comp (
                refs, ref_sz, ref_dict, in, in_sz, idx, prev_match );
            // rev = ref_search_rev ( refs,
            // ref_dict, in, in_sz, idx,
            // prev_match
            // ); revcomp = ref_search_revcomp(
            // refs, ref_dict, in, in_sz, idx,
            // prev_match );

            match_bene = max ( match_bene, fwd.bene );
            match_bene = max ( match_bene, rev.bene );
            match_bene = max ( match_bene, comp.bene );
            match_bene = max ( match_bene, revcomp.bene );
            if ( match_bene >= 0.0 )
                cerr << format ( "match_bene={} fwd={}@{} "
                                 "rev={} comp={} ({}) {}\n",
                    match_bene, fwd.len, fwd.idx, rev.len, comp.len, comp.bene,
                    comp.type );

            if ( match_bene <= fwd.bene ) {
                best_match = fwd;
            } else if ( match_bene <= rev.bene ) {
                best_match = rev;
            } else if ( match_bene <= comp.bene ) {
                best_match = comp;
            } else if ( match_bene <= revcomp.bene ) {
                best_match = revcomp;
            }
        }

        double lit_bene = 1.0 / 1.6;
        cerr << format ( "lit_bene={}\n", lit_bene );

        double best_bene = 0.0;
        best_bene = max ( best_bene, lit_bene );
        best_bene = max ( best_bene, match_bene );

        // Ops are P (repeat) L (literal) F
        // (forward) O (cOmplement) R //
        // (Reverse)
        if ( lit_bene >= best_bene ) {
            char lit = in[idx];
            fputc ( lit, fop ); // Distinguisn
                                // non-IUPAC
                                // from opcodes

            idx += 1;
        } else if ( match_bene >= best_bene ) {
            ssize_t delta = best_match.idx - prev_match;
            fprintf ( fop, "\n%sA%s\n", int2bin ( delta ).data (),
                int2bin ( best_match.len - 18 ).data () );
            prev_match = best_match.idx + best_match.len - 1;

            idx += best_match.len;
        } else {
            cerr << "Huh\n";
        }
    }

    fclose ( fop );

    return 0;
}

int consensus ( const string &fname )
{
    size_t in_sz, ref_sz, hash_sz;
    char *in = (char *)mmap_file ( fname, in_sz );
    uint64_t *ref_dict = (uint64_t *)mmap_file (
        "/tmp/vartanianmh/huge_ref.fix.hashtbl", hash_sz );
    char *refs = (char *)mmap_file ( "/tmp/vartanianmh/huge_ref.fix", ref_sz );

    madvise ( (void *)in, in_sz, MADV_SEQUENTIAL );
    madvise ( (void *)ref_dict, hash_sz, MADV_RANDOM );
    madvise ( (void *)refs, ref_sz, MADV_RANDOM );

    size_t idx = 0;
    while ( idx <= in_sz - 20 ) {
        [[likely]] if ( idx % 1'000'000 == 0 ) [[unlikely]] {
            cerr << format ( "idx={} {:.4}%\n", idx, 100.0 * idx / in_sz );
        }

        uint64_t na = 0;
        for ( auto i = 0; i != 20; ++i ) na = kmerize ( na, in[idx + i] );
        na = na & MASK;

        cerr << format ( "{} Searching for {}...", idx, natostr ( na ) );
        const uint64_t hash = hash3_na ( na & MASK );
        uint64_t bucket = hash % MOD;

        cerr << format (
            "bucket={} ref_dict[bucket]={}\n", bucket, ref_dict[bucket] );

        while ( ref_dict[bucket] ) {
            uint64_t in_idx = idx;
            uint64_t poss_idx = ref_dict[bucket];
            int64_t matchlen = 0;

            while ( in_idx + matchlen < in_sz
                && refs[poss_idx + matchlen] == in[in_idx + matchlen] ) {
                ++matchlen;
            }

            if ( matchlen >= 10 ) {
                cout << format ( "\t{}@{}\n", matchlen, poss_idx );
            }
            ++bucket;
        }
        ++idx;
    }

    return 0;
}

/*
int index2(const char *dir, const char *accession)
{
    const string acc = accession;

    const string basedir = dir;
    vector<uint64_t> pos(4096);
    vector<uint64_t *> buf(4096);

    for (int i = 0; i != 4096; ++i)
    {
        void *memptr = NULL;
        if (posix_memalign(&memptr, 4096, 1024 * 64))
        {
            cerr << "Couldn't memalign\n";
            return 1;
        }
        buf[i] = (uint64_t *)memptr;
        pos[i] = 0;
    }

    int c = 0;
    uint64_t kmer = 0;
    for (int i = 0; i != 31; ++i)
    {
        c = getchar_unlocked();
        kmer = kmerize(kmer, c);
    }
    uint64_t total_kmers = 0;
    while ((c = getchar_unlocked()) != EOF) [[likely]]
    {
        ++total_kmers;
        kmer = kmerize(kmer, c);

        const uint64_t lsb = kmer & 0xfff;

        buf[lsb][pos[lsb]] = kmer;
        ++pos[lsb];

        if (pos[lsb] == 8192)
        {
            const string f = format("{}/{:03x}/{}", basedir, lsb, acc);
            filesystem::create_directories(format("{}/{:03x}", basedir,
lsb));

            int fout = open(f.data(), O_WRONLY | O_APPEND | O_CREAT |
O_DIRECT, S_IRUSR | S_IWUSR); if (fout == 0)
            {
                perror("Couldn't create file");
                return 1;
            }

            ssize_t res = write(fout, buf[lsb], 65536);
            if (res != 65536)
            {
                perror("fwrite failed ");
                return 1;
            }
            close(fout);

            pos[lsb] = 0;
        }
    }

    for (int lsb = 0; lsb != 4096; ++lsb)
    {
    }

    return 0;
}
*/

uint64_t hash_file ( const string &fname )
{
    size_t in_sz = 0;
    const char *infile = (const char *)mmap_file ( fname, in_sz );
    ssize_t remain = in_sz;

    __m128i h0 = _mm_set1_epi64x ( in_sz );
    __m128i h1 = _mm_set1_epi64x ( in_sz + 1 );
    __m128i h2 = _mm_set1_epi64x ( in_sz + 2 );
    __m128i h3 = _mm_set1_epi64x ( in_sz + 3 );

    // mmap is always a multiple of 4096
    while ( remain > 0 ) {
        const __m128i *s128 = reinterpret_cast<const __m128i *> ( infile );
        remain -= 64;
        infile += 64;

        auto in0 = _mm_loadu_si128 ( s128 + 0 );
        auto in1 = _mm_loadu_si128 ( s128 + 1 );
        auto in2 = _mm_loadu_si128 ( s128 + 2 );
        auto in3 = _mm_loadu_si128 ( s128 + 3 );

        h0 = _mm_aesenc_si128 ( h0, in0 );
        h1 = _mm_aesenc_si128 ( h1, in1 );
        h2 = _mm_aesenc_si128 ( h2, in2 );
        h3 = _mm_aesenc_si128 ( h3, in3 );
    }

    h0 = _mm_aesenc_si128 ( h0, h1 );
    h2 = _mm_aesenc_si128 ( h2, h3 );
    h0 = _mm_aesenc_si128 ( h0, h2 );

    /*
    h0 ^= h2;
    h1 ^= h3;
    h0 = _mm_aesenc_si128 ( h0, h1 );
    h0 = _mm_aesenc_si128 ( h0, h1 );
    */

    uint64_t hash = static_cast<uint64_t> ( _mm_cvtsi128_si64 ( h0 ) );

    cerr << format ( "Hash of {}'s {} bytes was {:x}\n", fname, in_sz, hash );
    return hash;
}

uint64_t hash_file2 ( const string &fname )
{
    size_t in_sz = filesystem::file_size ( fname );
    ssize_t remain = in_sz;
    FILE *fin = fopen ( fname.data (), "r" );

    __m128i h0 = _mm_set1_epi64x ( in_sz );
    __m128i h1 = _mm_set1_epi64x ( in_sz + 1 );
    __m128i h2 = _mm_set1_epi64x ( in_sz + 2 );
    __m128i h3 = _mm_set1_epi64x ( in_sz + 3 );

    while ( remain > 0 ) {
        char buf[64];
        if ( fread ( buf, 1, 64, fin ) != 64 ) { perror ( "fread" ); }
        const __m128i *s128 = reinterpret_cast<const __m128i *> ( buf );
        remain -= 64;

        auto in0 = _mm_loadu_si128 ( s128 + 0 );
        auto in1 = _mm_loadu_si128 ( s128 + 1 );
        auto in2 = _mm_loadu_si128 ( s128 + 2 );
        auto in3 = _mm_loadu_si128 ( s128 + 3 );

        h0 = _mm_aesenc_si128 ( h0, in0 );
        h1 = _mm_aesenc_si128 ( h1, in1 );
        h2 = _mm_aesenc_si128 ( h2, in2 );
        h3 = _mm_aesenc_si128 ( h3, in3 );
    }

    h0 = _mm_aesenc_si128 ( h0, h1 );
    h2 = _mm_aesenc_si128 ( h2, h3 );
    h0 = _mm_aesenc_si128 ( h0, h2 );

    /*
    h0 ^= h2;
    h1 ^= h3;
    h0 = _mm_aesenc_si128 ( h0, h1 );
    h0 = _mm_aesenc_si128 ( h0, h1 );
    */

    uint64_t hash = static_cast<uint64_t> ( _mm_cvtsi128_si64 ( h0 ) );

    cerr << format ( "Hash of {}'s {} bytes was {:x}\n", fname, in_sz, hash );
    return hash;
}

int test_hash ()
{
    vector<uint32_t> cnt ( 4 * 1024 * 1024 * 1024ULL );
    cerr << "Hash testing...\n";

    for ( uint32_t in = 0; in != UINT_MAX; ++in ) {
        // uint32_t out = hash3_na_test ( in );
        uint32_t out = hash4_na ( in );
        // uint32_t out = murmur64 ( in );
        if ( out == 0 || ( in % 10'000'000 == 0 ) ) {
            cerr << format ( "hash({:8x})={:8x}\n", in, out );
        } else {
            if ( cnt[out] != 0 ) {
                cerr << format ( "collide in={:8x} out={:8x} "
                                 "in2={:8x}\n",
                    in, out, cnt[out] );
                // return 1;
            } else
                cnt[out] = in;
        }
    }

    return 0;
}

int test ()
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

    cout << format ( "hash3_na={:016x}\n", hash3_na ( 0x1234'5678'9abc'def ) );
    cout << format ( "hash3_na={:016x}\n", hash3_na ( 0x2234'5678'9abc'def ) );
    cout << format ( "hash3_na={:016x}\n", hash3_na ( 0x3234'5678'9abc'def ) );
    cout << format ( "hash3_na={:016x}\n", hash3_na ( 0x4234'5678'9abc'def ) );
    cout << format ( "hash3_na={:016x}\n", hash3_na ( 0x5234'5678'9abc'def ) );
    cout << format ( "hash3_nd={:016x}\n",
        hash3_na ( 0x3234'5678'9abc'def ) ^ hash3_na ( 0x1234'5678'9abc'def ) );
    for ( uint64_t i = 0; i < 20; ++i ) {
        cout << format ( "hash3_na({:3})={:016x}\n", i, hash3_na ( i ) );
    }

    vector<string> kmers = { "ACCCTAACCCTAACCCTAACCCTAACCCTAAC",
        "TGAGCGTGTCTGTATCAAAGTTAATCAATCCT", "CCCTAACCCTAACCCTAACCCTAACCCTAACC",
        "TTTGCAAGAGAAGCCACCGCAATGAGAAGGCC", "TTTCTTTATTTTTTAAAACCATTTAGAATAAG",
        "TTTAGTCATCTTTCACAACCCATTTCTGTTAT", "TTGTCCCACATCGGGCTGCTAGATCCGTCGCT",
        "TCTTCCATTACTGCTACAACTCAAGGTGGCCC", "TCTAAATGTGAAAATAAATAGAAATGACATGA",
        "TCATATTTGCTACAACATGGAAGACCTGTGAA", "TCACAGTCTTTGAAATAAGATGAAGAACTGGT",
        "TAAATGTACTTACTGAAAGGAAAATAGAATAA", "GAGAGGCAGAGCCCCATGGAAGTTCTCTGGCT",
        "GAAATATGAAGTATTCATAAAGCCAAAATTCA", "CTGAAAACAGTCTCTGTTTCCCTATTATTACC",
        "CCCCCTCTCTAATCCTCCTCCCACCCCCTTAT", "CATGTGCCGGTTTGTTACATAGGTAAACATGT",
        "CAACACAGAAACAGTTGAGGATGACCAACCCG", "ATTGTGCTATAAGGAGTCTTTTCTCTAGCTGA",
        "ACCCTGTAAAGATCAAATGCCCCATATGTCAA", "ACCCTCGCGGTACCCTCAGCCGGCCCGCCCGC",
        "ACCCTAACCCTAACCCTAACCCTAACCCAACC", "ACCCTAACCCTAACCCTAACCCCTAACCCTAA",
        "ACCCTAACCCTAACCCTAACCCAACCCTAACC", "ACCCTAACCCTAACCCTAACACCCTAACCCTA",
        "ACCCTAACCCTAACCCCTAACCCTAACCCTAA", "ACCCTAACCCTAACCCAACCCTAACCCTAACC",
        "ACCCTAACCCTAACACCCTAACCCTAACCCTA", "ACCCTAACCCCTAACCCTAACCCTAACCCTAA",
        "ACCCTAACCCCTAACCCTAACCCTAAACCCTA", "ACCCTAACCCAACCCTAACCCTAACCCTAACC",
        "ACCCTAACACCCTAACCCTAACCCTAACCCTA", "ACCCTAACAACCCTAACCCTAACCCTAACAAC",
        "ACCCTAAACCCTAAACCCTAACCCTAACCCTA", "ACCCCTAACCCTAACCCTAACCCTAACCCTCG",
        "ACCCCTAACCCTAACCCTAACCCTAACCCTAA", "ACCCCTAACCCTAACCCTAAACCCTAAACCCT",
        "ACCCCTAACCCCTAACCCTAACCCTAACCCTA", "ACCCAACCCTAACCCTAACCCTAACCCTAACC",
        "ACACCCTAACCCTAACCCTAACCCTAACCCTA", "TAACCCTAACCCTAACCCTAACCCTAAAAAAA",
        "TAACCCTAACCCTAACCCCTAACCCTAAAAAA", "TAACCCTAACCCTAACCCCTAAAAAACCCTAA",
        "TAACCCTAACCCTAACCCCTTAAAAACCCTAA",
        "ACAACCCTAACCCTAACCCTAACAACCCTAAC" };

    for ( const auto &s : kmers ) {
        cout << format (
            "hash3_na({})={:016x}\n", s, hash3_na ( nt2na ( s ) ) );
    }

    for ( int i = 0; i != 50'000'000; ++i ) {
        const uint64_t na = hash3_na ( i );
        const string s1 = natostr ( na );
        const uint64_t na2 = nt2na ( s1 );

        if ( na != na2 ) {
            cerr << format ( "na={} na2={} s1={}\n", na, na2, s1 );
        }
    }
    cerr << "natostr/nt2na passed\n";

    uint64_t na1 = time ( NULL );
    for ( size_t i = 0; i != 1'000'000'000'000; ++i ) {
        if ( getrandom ( &na1, 8, 0 ) != 8 ) {
            cerr << "getrandom failed\n";
            return 1;
        }
        // na1 = hash2_na(na1);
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

    if ( argc == 3 && !strcmp ( argv[1], "build_common_hash" ) ) {
        return build_common_hash ( argv[2] );
    }

    if ( argc == 4 && !strcmp ( argv[1], "index" ) ) {
        return index ( argv[2], argv[3] );
    }

    if ( argc == 4 && !strcmp ( argv[1], "bloom_index" ) ) {
        return bloom_index ( argv[2], argv[3] );
    }

    if ( argc == 4 && !strcmp ( argv[1], "transpose" ) ) {
        return transpose ( argv[2], argv[3] );
    }

    if ( argc == 5 && !strcmp ( argv[1], "merge" ) ) {
        return merge ( argv[2], argv[3], argv[4] );
    }

    if ( argc == 4 && !strcmp ( argv[1], "query" ) ) {
        return query ( argv[2], argv[3] );
    }

    if ( argc == 3 && !strcmp ( argv[1], "prehash" ) ) {
        return prehash ( argv[2] );
    }

    if ( argc == 3 && !strcmp ( argv[1], "posthash" ) ) {
        return posthash ( argv[2] );
    }

    if ( argc == 3 && !strcmp ( argv[1], "allhash" ) ) {
        return allhash ( argv[2] );
    }

    if ( argc == 3 && !strcmp ( argv[1], "allhash2" ) ) {
        return allhash2 ( argv[2] );
    }

    if ( argc == 4 && !strcmp ( argv[1], "compress" ) ) {
        return compress ( argv[2], argv[3] );
    }

    if ( argc == 4 && !strcmp ( argv[1], "compress2" ) ) {
        return compress2 ( argv[2], argv[3] );
    }

    if ( argc == 4 && !strcmp ( argv[1], "compress_byte" ) ) {
        return compress_byte ( argv[2], argv[3] );
    }

    if ( argc == 4 && !strcmp ( argv[1], "compress_byte3" ) ) {
        return compress_byte3 ( argv[2], argv[3] );
    }

    if ( argc == 4 && !strcmp ( argv[1], "compress_match" ) ) {
        return compress_match ( argv[2], argv[3] );
    }

    if ( argc == 4 && !strcmp ( argv[1], "compress_file" ) ) {
        return compress_file ( argv[2], argv[3] );
    }

    if ( argc == 4 && !strcmp ( argv[1], "compress_zstd" ) ) {
        return compress_zstd ( argv[2], argv[3] );
    }

    if ( argc == 4 && !strcmp ( argv[1], "compress_cseon" ) ) {
        return compress_cseon ( argv[2], argv[3] );
    }

    if ( argc == 4 && !strcmp ( argv[1], "compress_cseon2" ) ) {
        return compress_cseon2 ( argv[2], argv[3] );
    }

    if ( argc == 4 && !strcmp ( argv[1], "compress_cseon3" ) ) {
        return compress_cseon3 ( argv[2], argv[3] );
    }

    if ( argc == 4 && !strcmp ( argv[1], "compress_cseon4" ) ) {
        return compress_cseon4 ( argv[2], argv[3] );
    }

    if ( argc == 4 && !strcmp ( argv[1], "compress_cseon5" ) ) {
        return compress_cseon5 ( argv[2], argv[3] );
    }

    if ( argc == 4 && !strcmp ( argv[1], "compress_cseon5_thread" ) ) {
        return compress_cseon5_thread ( argv[2], argv[3] );
    }

    if ( argc == 4 && !strcmp ( argv[1], "decompress_file" ) ) {
        return decompress_file ( argv[2], argv[3] );
    }

    if ( argc == 4 && !strcmp ( argv[1], "decompress_cseon" ) ) {
        return decompress_cseon ( argv[2], argv[3] );
    }

    if ( argc == 4 && !strcmp ( argv[1], "decompress_cseon2" ) ) {
        return decompress_cseon2 ( argv[2], argv[3] );
    }

    if ( argc == 4 && !strcmp ( argv[1], "decompress_cseon5" ) ) {
        return decompress_cseon5 ( argv[2], argv[3] );
    }

    if ( argc == 3 && !strcmp ( argv[1], "consensus" ) ) {
        return consensus ( argv[2] );
    }

    if ( argc == 3 && !strcmp ( argv[1], "hash_file" ) ) {
        return hash_file ( argv[2] );
    }

    if ( argc == 3 && !strcmp ( argv[1], "hash_file2" ) ) {
        return hash_file2 ( argv[2] );
    }

    if ( argc == 2 && !strcmp ( argv[1], "test_hash" ) ) {
        return test_hash ();
    }

    if ( argc == 4 && !strcmp ( argv[1], "bff_index" ) ) {
        return bff_index ( argv[2], argv[3] );
    }

    // csseon bff_transpose out 8
    if ( argc == 1 + 1 + 1 + 8 && !strcmp ( argv[1], "bff_transpose" ) ) {
        return bff_transpose ( argv );
    }

    if ( argc == 4 && !strcmp ( argv[1], "bff_search" ) ) {
        return bff_search ( argv[2], argv[3] );
    }

    if ( argc == 5 && !strcmp ( argv[1], "bff_merge" ) ) {
        return bff_merge ( argv[2], argv[3], argv[4] );
    }

    cerr << "Usage: " << argv[0] << " "
         << "{ test | \n"
         << "  build_common_hash file |\n"
         << "  prehash file | \n"
         << "  index dir accesssion | \n"
         << "  transpose manifest | \n"
         << "  merge left right out| \n"
         << "  query index_file string| \n"
         << "  bff_index acgt_file | \n"
         << "  bff_transpose out in1 in2 ... in8 | \n"
         << "  bff_merge out left right | \n"
         << "  bff_search index acgt_string | \n"
         << "}\n";

    return 1;
}
