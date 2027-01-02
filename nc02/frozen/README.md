# Erdős #719, u3qaa6: our own exclusion for the four NineCheck premises, with the priority rule (frozen 2 January 2027)

Written by referee seat NC02. It is NC01's program (written from the Lean definitions in erdos-719-link-covers at
e22bfdf, without opening the author's programs) plus the score rule of short/priority/README.md at de343b9 (read; the
author's implementation files were NOT opened). The Lean files are identical at e22bfdf and de343b9.

## Files (hashes in hashes_frozen.txt; chunk.sh refuses to run if any differs)
- nc.py: NC01's exact core (reference; used for controls and the graph6 reader).
- nc3.py: the search. NC01's nc2.py (SAT with lazy packing, cuts, covers, minimality rules R1 and R2') plus:
  for k <= 4 non-row triples, pairwise sharing no pair, touching exactly k rows D in total, the swap of D for them is
  forbidden when the new packing is disconnected, or spans all n points and has a strictly smaller key. k <= 2 eagerly,
  k <= 4 lazily on each solver model. Ties are never forbidden.
- rkey.py: key = (e, -t.t, -t.a, -a.a, -tr A^3, -tr A^4, -tr A^5, -tr A^6) of the row graph.
- run_chunk3.py: resumable runner (one line per class: idx n verdict it pack link cov imp secs why).
- gencat.sh + catalogue.sha256 (nauty-genbg catalogue), lists.sha256 (range lists), chunk.sh RANGE R K.
Needs Python 3.10+, python-sat (CaDiCaL 1.5.3 and Minicard through PySAT), numpy, nauty-genbg.

## Use
    ./gencat.sh                # once; chunk.sh checks the catalogue digest
    ./chunk.sh high9 R K       # classes i with i % K == R of the range; writes chunk_<range>_<R>_<K>.log and .head
Ranges: base37 (1,772), base8 (385), rem8 (14,458), low9 (27,579), high9 (160,428). A class counts as excluded only if
its line says EXCL. UNRES (time cap, NC_TL, default 600 s) is not an exclusion. `NC_TIP=1` adds the two-tip rule (sound for
Failures; see the NC02 ledger) without changing any file, but it did NOT close the one unresolved sample (LowNine 21786 was
still UNRES after 1,500 s with it). Expect a residual list of UNRES classes, mostly LowNine on 12 points (1 of 202 in our
sample, so very roughly 100-200 of 27,579); they need a stronger method, not just a longer cap.

## Measured here (one core of a shared box; 200-class stride samples, offset 3; final nc3.py 6bb3750f...)
| range | classes | sample | excluded | mean s | median s | max s | projected core-hours |
|---|---:|---:|---:|---:|---:|---:|---:|
| BaseCases (3-8 rows) | 2,157 | 216 | 216 | 0.22 | 0.15 | 1.7 | 0.1 (8 rows run in full here: 385/385 EXCL, 1,184 s) |
| RemainingEight | 14,458 | 201 | 201 | 0.81 | 0.43 | 24.8 | 3.3 |
| LowNine | 27,579 | 202 | 201 (+1 UNRES at 600 s) | 7.6 | 0.15 | 602 | 35-60 |
| HighNine | 160,428 | 201 | 201 | 1.83 | 1.10 | 51.9 | about 80 |
Total about 120-145 core-hours, far above the 6 core-hours available here. LowNine on 12 points has a heavy tail.

## Suggested split (if the main seat decides to send it)
rem8 K=4, low9 K=40, high9 K=48 (each chunk roughly 1-3 hours at the speed above; resumable), base37/base8 K=1.
Our side afterwards: coverage check of every log against the lists, the .head hashes, and a random recomputation here.
