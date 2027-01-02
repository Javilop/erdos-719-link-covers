#!/usr/bin/env python3
"""NC02 run_chunk3.py LIST R K LOG : classes of LIST (lines 'n g6') with index i % K == R, appended to LOG; resumable
(skips indices already in LOG). Output: idx n verdict it pack link cov imp secs why.  Program: nc3.solve2 (min mode)."""
import sys, time, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from nc import rows_from_bipartite, check_packing_input
from nc3 import solve2
lst, R, K, log = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
done = set()
if os.path.exists(log):
    for l in open(log):
        if l.strip() and not l.startswith('#'): done.add(int(l.split()[0]))
out = open(log, 'a')
for i, line in enumerate(open(lst)):
    if i % K != R or i in done: continue
    n_, g = line.split(); n = int(n_)
    rows = rows_from_bipartite(g, n); check_packing_input(rows, n)
    t0 = time.time(); v, st, B, why = solve2(rows, n)
    out.write('%d %d %s %d %d %d %d %d %.3f %s\n' % (i, n, v, st['it'], st['pack'], st['link'], st['cov'], st.get('imp', 0), time.time() - t0, why)); out.flush()
