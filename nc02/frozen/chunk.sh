#!/bin/bash
# chunk.sh RANGE R K : NC02 frozen NineCheck-premise exclusion (NC01 program + priority rule) on classes i = R (mod K) of RANGE
# RANGE in base37 base8 rem8 low9 high9. Needs cat/ from gencat.sh (hash-checked) and python-sat.
set -e
cd "$(dirname "$0")"
sha256sum -c --quiet hashes_frozen.txt || { echo "program files differ from the frozen ones"; exit 2; }
( cd cat && sha256sum -c --quiet ../catalogue.sha256 ) || { echo "catalogue differs"; exit 2; }
L=$1; R=$2; K=$3
mklist() { : > lists/$1.txt; shift; for f in "$@"; do n=${f#p*n}; n=${n%.g6}; awk -v n=$n '{print n, $0}' cat/$f >> lists/$L.txt; done; }
mkdir -p lists
if [ ! -s lists/$L.txt ]; then
  case $L in
    base37) mklist base37 $(for p in 3 4 5 6 7; do for n in $(seq 3 $((2*p+1))); do echo p${p}n$n.g6; done; done);;
    base8) mklist base8 $(for n in $(seq 3 10); do echo p8n$n.g6; done);;
    rem8) mklist rem8 $(for n in $(seq 11 17); do echo p8n$n.g6; done);;
    low9) mklist low9 $(for n in $(seq 3 12); do echo p9n$n.g6; done);;
    high9) mklist high9 $(for n in $(seq 13 19); do echo p9n$n.g6; done);;
  esac
fi
grep " lists/$L.txt" lists.sha256 | sha256sum -c --quiet || { echo "list differs"; exit 2; }
export NC_TL=${NC_TL:-600}
python3 -I run_chunk3.py lists/$L.txt $R $K chunk_${L}_${R}_${K}.log
{ echo "program $(sha256sum nc.py nc3.py rkey.py run_chunk3.py | awk '{print $1}' | tr '\n' ' ')"
  echo "list $(sha256sum lists/$L.txt | awk '{print $1}')"
  echo "lines $(wc -l < chunk_${L}_${R}_${K}.log)"
  echo "verdicts_sha256 $(awk '{$9=""; print}' chunk_${L}_${R}_${K}.log | sort -n | sha256sum | awk '{print $1}')"
  echo "not_excluded $(awk '$3!="EXCL"' chunk_${L}_${R}_${K}.log | wc -l)"
  python3 -c 'import pysat,sys; print("pysat", pysat.__version__, "python", sys.version.split()[0])'
  echo "nauty $(nauty-genbg --version 2>&1 | head -1)"; } > chunk_${L}_${R}_${K}.head
