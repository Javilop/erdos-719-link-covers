# Replaying the 188,007 nine-row classes

[The 26 December review](https://erdosproblemaday.com/submission/xhqdnr)
distinguishes checking the catalogue from eliminating its classes.
Here are two ways to inspect the latter. Only the first reruns the search.
The [workflow](.github/workflows/verify.yml) is manually dispatched. The
additional Python checks on this page are separate from that workflow.

## Run the eliminations locally

Use Python 3.10+, C++20 with 128-bit unsigned integers and CaDiCaL 2.1.2
(the binary supplied with Lean 4.33.1). The two groups below need no
graph generator. Use a fresh directory for the two output files, as
the driver writes the ledgers on successful completion. From this
repository's root in Bash run

```bash
set -euo pipefail
out=$(mktemp -d)
export JOBS=2
cadical --version
python3 -I -B -O ci/check_nine.py --group high --ledger "$out/high.txt"
python3 -I -B -O ci/check_nine.py --group low --ledger "$out/low.txt"
python3 -I -B -O ci/check_nine.py --combine "$out/low.txt" "$out/high.txt"
python3 -I -B ci/ledger9.py --local "$out/low.txt" "$out/high.txt"
```

The groups can run in either order. The 25 December run used two
workers and took about 11 minutes for high and 22 for low. The high
group includes the propositional proofs. For a smaller check, append
`--part 0 --parts 4` to the high command or `--part 0 --parts 6` to the
low command, using different ledger names. Each part still regenerates
the catalogue. A single part covers only its own residue class.

1. [check_nine.py](ci/check_nine.py) rebuilds the catalogue in each
   group, checks its fixed SHA-256 and derives each support size by
   taking the population count of the union of the nine row masks.
2. [nine.cpp](src/nine.cpp), lines 941–961, restarts inconclusive
   branches from the initial state. The low group (9–12 points) ends
   with an unlimited direct search at depth four if necessary. The
   high group (13–19 points) exports unresolved cases after depth
   three. Early limits never count as exclusions.
3. [certify.py](ci/certify.py) rebuilds necessary clauses for each
   export. A model or work limit at depth three triggers a fresh
   depth-four export. [rup.cpp](src/rup.cpp) checks the proof of
   contradiction, including the empty clause, for each successful
   refutation. Only checked proofs reach the final ledger. The driver
   discards the temporary formulas and traces on exit.
4. The driver checks membership in the selected class set and pairs
   each export with its verification record. It emits one line per
   class, giving the zero-based index, support size, final stage and
   direct-search call count. Stages 2–4 are direct and 13–14 represent
   checked proofs at depths three and four.

The [paper's table](nine.tex), lines 238–260, and the original workflow
give 27,579 low classes and 160,428 high classes. Of the 188,007 classes,
187,457 were direct and 550 required propositional proofs. The archived
run records 517 proofs at depth three and 33 at depth four.

## Check archived per-class records

The [17 December run](https://github.com/Javilop/erdos-719-link-covers/actions/runs/50181211500)
used commit `6929656f4423321bcf5b69bb7e81b2a28060f6a1`.
The [subsequent guide revision](https://github.com/Javilop/erdos-719-link-covers/compare/6929656f4423321bcf5b69bb7e81b2a28060f6a1...15abfac3ed5bbeb6ff795d2143eb126435fd45c9)
changed only documentation and the file manifest. While GitHub retains
the artifacts (30 days configured), use an authenticated GitHub CLI in
Bash. For a later run substitute its ID and full commit. Keep the
downloaded files separate from the checkout.

```bash
set -euo pipefail
archive=$(mktemp -d)
gh run download 50181211500 --repo Javilop/erdos-719-link-covers \
  --pattern 'nine-*' --dir "$archive"
python3 -I -B ci/ledger9.py --artifacts "$archive" 6929656f4423321bcf5b69bb7e81b2a28060f6a1
python3 -I -B -O ci/check_nine.py --combine "$archive"/nine-*/rows-*.txt
```

The eleven artifacts contain ten ledgers (six low, four high). The
data job has no elimination ledger. [ledger9.py](ci/ledger9.py)
checks all eleven revision labels, the group and residue of every
index, the stage ranges and nonnegative call counts. Both modes
require every index exactly once. The support sequence in index order,
one byte per class, must match a digest computed from the catalogue.
This catches even a swap of different support sizes preserving totals.

The program prints two SHA-256 values for comparison. Records are sorted
by index within each group, with decimal integers separated by one space
and a final LF per record. These are the archived values, including the
call counts. These fingerprints identify the recorded run. A changed
search order or solver can affect the records.

| Group | Normalised ledger SHA-256 |
|---|---|
| low | `e8aa85d311373e8ecdfc5772167735c1057c7480face16431d2eeb1e8e7051f7` |
| high | `2db6c30354e24a2f6bd794ec0802fb73613410e59ac92e0c8af73a56dfcd83d6` |

The records account for classes. They cannot establish that a search
branch was sound or replace the discarded proof traces. Use the first
route to regenerate those checks. The independent catalogue, graph
checks and negative controls are in `ci/check_nine.py --group data`,
which requires nauty. See the [README](README.md) for the other finite
inputs, including `src/audita10.py` and `ci/check_levels.py`, and for
the 18 Lean controls after the build.

## Separate check of the cut bound

Run `python3 -I -B ci/cut51.py` with the standard library only. This
replays §6.2 of the [guide](VERIFICATION-GUIDE-xhqdnr.md) and checks
the example and the six packings printed in [CUT-MARGIN.md](CUT-MARGIN.md).
It does not use any of the nine-row ledgers.

- In the complement on the s active vertices, grow missing edges up
  to the first possible counterexample, with maximum degree s−6.
  Removing a missing edge preserves every condition. Thus if a larger
  counterexample exists this level must be nonempty.
- For each cut, start with the number of internal pairs of the complete
  graph minus 21. Adding a missing internal pair drops this slack by one.
  `tight` groups cuts with equal slack into integer bitsets. Discard a
  cut once its slack is at least the number of missing edges still to
  add. Only zero-slack cuts forbid the next internal deletion. Fixing
  one vertex on one side halves the earlier cut counts to 462 and 1,749.
- `canonical` refines vertex cells by neighbour counts and branches
  over unresolved choices. Twins can be exchanged by a transposition
  preserving the graph. Every returned tuple is a full relabelled
  adjacency matrix, so distinct isomorphism classes cannot be merged.
- Both terminal levels are empty. All preceding levels, including
  zero missing edges, are checked for the degree and cost conclusions.
  The example gets a separate direct check over all 4,096 cuts and its
  packing certificate is read from the note.

Javi Lopez, with assistance from Anthropic's Claude on the original
cut computation and OpenAI Codex on the standalone implementation,
ledger audit and reproduction instructions. These checks are outside
the Lean kernel.
