#!/usr/bin/env bash
# Run in a clean Linux job with the pinned graph generators and CaDiCaL on PATH.
set -euo pipefail
out=$(mktemp -d)
driver=short/priority/driver.py
python3 -IBS "$driver" --controls
jobs=3
pids=()
ledgers=()
for ((i=0;i<jobs;i++)); do
    file="$out/shard-$i"
    ledgers+=("$file")
    python3 -IBS "$driver" --part "$i" --parts "$jobs" --ledger "$file" &
    pids+=("$!")
done
result=0
for pid in "${pids[@]}"; do
    wait "$pid" || result=1
done
if ((result!=0)); then exit 1; fi
python3 -IBS "$driver" --audit "${ledgers[@]}"
