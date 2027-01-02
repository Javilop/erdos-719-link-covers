# Pair covers of triples and triple covers of four-sets

**Javi Lopez · 17 December 2026** · [Paper](paper.pdf) · [TeX](paper.tex) · [Supplement](eight.pdf) · [Supplement TeX](eight.tex) · [Nine and nineteen](nine.pdf) · [TeX](nine.tex) · [Public verification](https://github.com/Javilop/erdos-719-link-covers/actions/workflows/verify.yml)

[Row-graph test for all four inputs to NineCheck](short/priority/README.md) · [Reproduction](short/priority/driver.py) · [Public calculation](.github/workflows/priority.yml). A variable-size exchange test uses a relabelling-invariant score on at most nine rows. The finite computations remain separate from the Lean implication.

[Strict cover through seven in the irreducible connected case](neutral/README.md) · [Calculation](neutral/strict.py) · [Rebuild](.github/workflows/neutral.yml). This gives a shorter final step for Theorem 3 of [dd9k5x](https://erdosproblemaday.com/submission/dd9k5x).

[NC02 independent replay](nc02/README.md) · [Raw calculation batches](https://github.com/Javilop/erdos-719-link-covers/actions/workflows/nc02.yml). The Erdős Problem a Day referee supplied this second implementation. Only EXCL lines count toward the finite check.

[Short proof for the small packing cases](short/SHORT.md) · [Lean implication](short/ShortChain.lean) · [Rebuild](.github/workflows/short.yml). A single exchange search covers the 2,157 small cases. This route to the four triple inputs does not need the level replay or the separate ten-point programs. The large eight- and nine-row searches are still required.

[**Packing nine triples and nineteen four-sets**](nine.pdf) extends the previous limits of [eight and sixteen](eight.pdf). The new proof also gives the ordinary pair-cover bound on ten points for every packing number.

For a family of $k$-sets, let $\nu$ denote the maximum number of members that can be chosen without a common $(k-1)$-face between any two. Let $\tau$ be the minimum number of faces needed to cover the family by containment. The families below are arbitrary. They need not arise from cliques of a graph or hypergraph.

| Family | Hypothesis | Result |
| --- | --- | --- |
| Triples | $\nu \le 9$ | $\tau \le 2\nu$ |
| Triples | At most 10 points | $\tau \le 2\nu$ |
| Four-sets | $\nu \le 19$ **or** at most 11 points | $\tau \le 3\nu$ |
| $k$-sets, $k \ge 4$ | Every component of each final ordered link has packing number at most 19 or uses at most 11 points | $\tau \le (k-1)\nu$ |

For the last row, group members by their first $k-4$ points in a fixed order. Remove that prefix, and split the remaining four-sets into components by shared triples. The two conditions may apply to different components. Section 11 of the [latest paper](nine.pdf) gives the deduction.

**Application to [Erdős #719](https://www.erdosproblems.com/719).** The Erdős–Sauer decomposition bound follows for every $r\ge 3$ on $n\le r+8$ vertices, including rank three on eleven vertices. It also follows at any order if at most nineteen edge-disjoint simplices can be packed, or under the local condition of the last row applied to the family of simplex vertex sets. These are partial results for #719. The four-set theorem extends the [earlier result through packing number eight](https://github.com/Javilop/erdos-719-small-packings) by a different argument.

## What is checked

The [thirteen-page paper](paper.pdf) gives the initial bounds seven and fourteen. Its two finite steps have separate C++ computations. All certificates here are integers. The programs do not use a linear programming solver, randomized tests or a floating-point threshold.

* **Ten points, Sections 3–6.** [diez.cpp](src/diez.cpp) builds graphs by degree and checks the price inequalities. [contraste10.cpp](src/contraste10.cpp) reads independent graph lists from nauty, enumerates link matchings directly and uses a different search for the third matching support. The two programs agree on 29 summaries. Both must reject a truncated price file and edits breaking each side of the price argument.
* **Arbitrary order, Sections 7–9.** [seven.cpp](src/seven.cpp) regenerates [6,457 levels](levels.txt) byte for byte. [replay.cpp](src/replay.cpp) reconstructs all connected packings by a different canonicalization, checks coverage of the table and tests the exchange restriction at each level. It must reject a missing entry, a duplicate and a constant-level table.
* **Four-sets, Sections 10–12.** The proof is by hand. As a supplementary test [choices.cpp](src/choices.cpp) checks the simultaneous choice assertion in Section 11 on 1,453,169 lists of codes. It compares codes using the two conflict rules proved there.

### Supplement on eight and sixteen

[Sections 2–4](eight.pdf) choose a spanning maximum packing of eight triples and rule it out by exchanges of at most four rows. [eight.cpp](src/eight.cpp) eliminates all 14,458 connected classes on 11 to 17 points. [classes.cpp](src/classes.cpp) independently checks the catalogue of 14,843 classes before the order restriction. It checks the enumeration, while the branching proof runs in the first program. [The test script](ci/check_eight.py) also rejects four corruptions of the catalogue and a premature termination of the final search. Sections 5–6 give the new saving in the links and the proof for four-sets by hand.

### Supplement on nine and nineteen

[Sections 2–5](nine.pdf) extend the ordinary pair-cover result to all triple families with packing number at most nine. [nine.cpp](src/nine.cpp) generated 188,007 connected packings up to isomorphism. [classes9.cpp](src/classes9.cpp) regenerated the catalogue independently. In the local check, direct search eliminated 187,457 classes. For the other 550, [certify.py](ci/certify.py) generated necessary Boolean constraints. CaDiCaL produced proof traces and [rup.cpp](src/rup.cpp) verified the deductions through the empty clause. The checker uses only reverse unit propagation. Traces are regenerated and checked during the run, then discarded. The workflow retains a per-class ledger.

[Sections 6–10](nine.pdf) use a property of the links that survives deleting **any** maximum packing. The argument for nineteen uses [graphs9.cpp](src/graphs9.cpp) for two small graph-link bounds, the twelve-point cut bound and the block systems. The [driver](ci/check_nine.py) tests six deliberate corruptions of the class list, a proof or its input. The proof of this supplement consists of the mathematical argument and the finite checks in C++ and Python.

## Lean 4 proofs of the reductions

[Bridge.lean](formal/Bridge.lean) gives the reductions for all three papers. Each proof lists the finite statements it uses. The mathematical arguments in the papers and the separate C++ and Python checks establish these inputs outside the Lean kernel.

| Input | Exact requirement | Use |
| --- | --- | --- |
| [TenCheck](formal/Back.lean) | In every family of triples on `Fin 10`, there is a packing whose removal leaves a family covered by at most twice as many pairs as packed triples. This input does not require the packing to be maximum. | Gives the order bound on its own. |
| [SevenCheck](formal/Fourteen.lean) | Every family of triples on `Fin 15` of packing number at most seven has a pair cover of size at most twice its packing number. | Together with `TenCheck`, gives the original packing bounds through seven and fourteen. |
| [EightCheck](formal/Extension.lean) | Every family of triples on Fin 17 of packing number at most eight has a pair cover of size at most twice its packing number. | Replaces SevenCheck in the supplement, giving the bounds through eight and sixteen. |
| [NineCheck](formal/Nine.lean) | The ordinary pair-cover inequality for triple families on `Fin 19` with packing number at most nine. | Gives the same inequality at any order through nine. |
| [LinkGraphCheck](formal/FiniteGraph.lean) | On at most eleven active points, graphs with no matching reduction satisfy the lower bounds from Section 2, and those satisfying the [deletion condition](formal/Grow.lean) satisfy the weaker bound used at the end of Section 9. | Graph link sizes in the second supplement. |
| [CutGraphCheck](formal/FiniteGraph.lean) | On eleven or twelve points, minimum degree at least five and at least 21 internal edges in every bipartition imply the edge, degree and correction bounds in Sections 7 and 9. | Shadow sizes in the second supplement. |

The written proof of `NineCheck` uses the result through eight, hence the earlier seven-row bound and the ordinary ten-point bound through packing size eight. The latter is the second sentence of Theorem 1(a), stronger than the allowance used for `TenCheck` in that range. The nine-row argument also uses the ordinary graph-link bounds of Section 2. The cut and block arguments for nineteen are separate. See [the corrected cut margin](CUT-MARGIN.md) for a sharper graph-only calculation.

Each input is a parameter of the relevant theorems. None is declared as an axiom. An axiom report for an implication certifies the deduction while leaving the premises visible.

* [Support.lean](formal/Support.lean) proves Lemma 5. More generally, [finite_triples](formal/Fourteen.lean) reduces the bound for any fixed packing limit $b$ at arbitrary order to $2b+1$ points. It uses no finite computation.
* [Selection.lean](formal/Selection.lean), [Augment.lean](formal/Augment.lean) and [Buy.lean](formal/Buy.lean) prove the simultaneous choice and Lemma 6, without invoking the code-list test.
* [Pin.lean](formal/Pin.lean) proves the counting contradiction in Section 12. [Mixed.lean](formal/Mixed.lean) passes from four-sets to arbitrary ordered links.
* [Bridge.lean](formal/Bridge.lean) displays all additional conditions in the order of the quantifiers used by [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/7f9b65c76dcfa68df420cf2418345bcdad40c19d/FormalConjectures/ErdosProblems/719.lean). [The upstream check](ci/upstream.py) compares five definitions and the restricted conclusions bytewise or after folding whitespace as appropriate.

For the supplement, [OneMore.lean](formal/OneMore.lean) saves a face at one extra row. [Broad.lean](formal/Broad.lean), [Nondiscount.lean](formal/Nondiscount.lean) and [Bill.lean](formal/Bill.lean) implement Section 5 with a sufficient test for the saving. A book with at most one possible private tip missing must be clean. This is enough for the sum, since all other books supply at most $n-6$ private members. The simultaneous choice theorem from the original proof replaces the direct three-position count. [Sixteen.lean](formal/Sixteen.lean) concludes the contradiction and [Extension.lean](formal/Extension.lean) applies it at every rank. The Lean reductions to Fin 10 and Fin 17 include the full analytic step to sixteen. The finite computations are checked separately in C++.

For nine and nineteen the inputs are exactly `NineCheck`, `LinkGraphCheck` and `CutGraphCheck`. Both graph statements use the fixed type `Fin 12`. The finite checks and the arguments in Sections 2–5, 7–9 of [nine.pdf](nine.pdf) justify them. [Bisect.lean](formal/Bisect.lean) derives the ordinary ten-point result from the nine-row input and a balanced cut. [Locate.lean](formal/Locate.lean) transfers all maximum-packing deletions to twelve points. [Shadow.lean](formal/Shadow.lean) proves that each cut provides a cover. The kernel checks the two block systems on [twelve](formal/Twelve.lean) and [thirteen](formal/Thirteen.lean) points and [the average over permutations](formal/Orbit.lean). [Squeeze.lean](formal/Squeeze.lean) combines the density estimates with the upper bounds 184 and 209. [Nineteen.lean](formal/Nineteen.lean) gives the local and global conclusions.

The [verification workflow](.github/workflows/verify.yml) runs the Lean job and the computational checks at the same revision. The Lean job builds 65 project modules, inspects the axiom reports for 328 declarations, tests eighteen alterations of the hypotheses or conclusion and replays the project in a fresh kernel.

From a new clone with Lean 4.33.1 available through elan, use the following commands. The first command fetches only the pinned Git revisions in the lockfile. The upstream check additionally needs Python 3 and curl.

```bash
python3 -B ci/fetch.py
python3 -B ci/upstream.py --upstream
cd formal
lake exe cache get $(cat MathlibModules.txt)
lake build --wfail
lake env lean -DwarningAsError=true Audit.lean > ../axioms.txt
python3 -B ../ci/upstream.py --axioms ../axioms.txt
python3 -B ../ci/negative-lean.py
lake env leanchecker --fresh -v Audit
```

## Reproduce the finite checks

Use Python 3.10 or later and GCC or Clang with C++20 and unsigned 128-bit integers. Install [nauty](https://pallini.di.uniroma1.it/) for the second ten-point check. On Ubuntu the package is `nauty`. The scripts accept `nauty-geng` or `geng` on the path, or `GENG` pointing to the binary. For the nine-row run, also add CaDiCaL 2.1.2 to the path. The binary in the pinned Lean 4.33.1 release has this version. Run from the repository root.

```bash
sha256sum --check SHA256SUMS
JOBS=4 python3 -B -O src/audita10.py
JOBS=4 python3 -B -O ci/check_levels.py
JOBS=4 python3 -B -O ci/check_eight.py
JOBS=4 python3 -B -O ci/check_nine.py
c++ -O3 -std=c++20 src/choices.cpp -o choices
./choices
```

On macOS use `shasum -a 256 -c SHA256SUMS`. If needed pass `-isystem "$(xcrun --show-sdk-path)/usr/include/c++/v1"` to the last compile command. For the scripts set `CXX` and `CXXFLAGS` to override the compiler and optimization flags. The scripts keep checks active under Python optimization. Both supplement drivers explicitly enable C++ assertions. The computations can run independently.

The first ten-point verifier can also run by itself without nauty.

```bash
cd src
c++ -O3 -std=c++20 -pthread diez.cpp -o diez
./diez 4
```

A [separate verification guide](VERIFICATION-GUIDE-xhqdnr.md) maps the six finite inputs to the paper sections and programs that establish them. It also records a local Lean rebuild, a local rerun of these checks and independent reproductions, including a direct check of `CutGraphCheck`.

### Reproduce the two elimination groups without nauty

[The nine-row replay](NINE-REPLAY.md) separates the 188,007 eliminations from catalogue and graph checks. It also explains how to check the original GitHub artifacts while they remain available. A ledger records outcomes and cannot replace a proof trace. The new [ledger audit](ci/ledger9.py) and the separate command `python3 -I -B ci/cut51.py` for the [cut bound](CUT-MARGIN.md) run outside the existing workflow.

## Data and attribution

* Files `src/Y3.dat` through `src/Y6.dat` have 12 integer key–price rows each. For packing sizes 7 through 9 the files contain a dummy entry and 1,044 integer prices in the order of Section 6. The verifier checks the inequalities from the prices themselves.
* Each line in `levels.txt` contains packing size, ambient order, elimination level and the rows. The characters `0` through `9` and `A` through `E` denote points 0 through 14. For example, `09A` denotes the triple on points 0, 9 and 10.
* The [sources](THIRD-PARTY-NOTICES.md) include the preceding results and computational dependencies. Javi Lopez directed the work and used OpenAI Codex extensively in developing the proofs, writing and testing programs, searching the literature and preparing the manuscript.
* [MIT](LICENSE) covers original code. See [the formal sources](THIRD-PARTY-NOTICES.md#formal-sources) for the extracted Apache 2.0 material. [CC BY 4.0](LICENSE-DATA) covers all three manuscripts and original accompanying data where applicable.
