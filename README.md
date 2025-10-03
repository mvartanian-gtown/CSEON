# CSEON
Cheaply Storing Exabytes of Nucleotides

# Compiling code
You'll need the following dependencies
* Zstandard (typically installed on most systems)
  * https://github.com/facebook/zstd
* xxHash
  * https://github.com/Cyan4973/xxHash
* thread-pool (no longer used but still needed to compile)
  * https://github.com/bshoshany/thread-pool
```
$ make
```
# Building static DNA dictionary index
```
$ cseon allhash2 mgd3
```
