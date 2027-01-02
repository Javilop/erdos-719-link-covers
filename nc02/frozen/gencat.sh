#!/bin/bash
# our catalogue: connected linear p-row packings on n points, nauty-genbg incidence graphs (points first, then rows)
cd "$(dirname "$0")"; mkdir -p cat; cd cat
g() { nauty-genbg -c -Z1 -d1:3 -D$1:3 $2 $1 $((3*$1)):$((3*$1)) > p$1n$2.g6 2> p$1n$2.err; echo "p=$1 n=$2 $(wc -l < p$1n$2.g6)"; }
for p in 3 4 5 6 7; do for n in $(seq 3 $((2*p+1))); do g $p $n; done; done
for n in $(seq 3 17); do g 8 $n; done
for n in $(seq 3 19); do g 9 $n; done
find . -name 'p*.g6' -empty -delete
