# Link covers: the six finite inputs, their programs, a local Lean rebuild and a local rerun

Repository `Javilop/erdos-719-link-covers`. Submitted commit `055b73d` (paper.pdf, run 50136864542). Reviewed Lean commit `6929656f4423321bcf5b69bb7e81b2a28060f6a1` (17 Dec, run 50181211500, all 16 jobs green). The 25 December guide at `15abfac` left the programs, papers and Lean sources unchanged. EPAD row [xhqdnr](https://erdosproblemaday.com/submission/xhqdnr). The original guide used the page as fetched on 25 December. Its 20 Dec update concerns a separate supplement (sparse shadows, `e8f4488`) that is not in this repository and is not covered here.

**The 18 December review (PARTIAL).** It audited the Lean reductions from CI and says:

> "The finite inputs TenCheck, SevenCheck, EightCheck, NineCheck and two graph checks stay outside Lean; we audited their CI job outcomes but did not rerun them."
> "Not checked. No rerun here, no Lean rebuild, and the C++-to-Lean correspondence is unchecked."

The author's account covers those three points at `6929656`: the correspondence (§§3–4), a rerun (§§5–6) and a Lean rebuild (§2).

**26 December update.** EPAD reported rebuilding Lean and rerunning the eight-row checks and nine-row data group, including the graph runs. The review distinguished these from the nine-row elimination, the ten-point checks, the Lean negative controls and the independent replay of the levels. The verdict remained PARTIAL. The correction to §6.2 below concerns a numerical margin in this guide. The paper and the six Lean hypotheses stand as before.

**Summary of what we found:**
- **Lean rebuilt locally.** 65 modules with warnings as errors; 328 axiom reports, standard axioms only; 18 of 18 altered statements rejected; fresh kernel replay passed.
- **Correspondence.** Each Lean input is a plain restriction of a theorem of the papers to a fixed ground set (`Fin 10`, `Fin 15`, `Fin 17`, `Fin 19`) or a finite graph statement on `Fin 12`. For the four triple inputs, the programs certify finite lemmas *inside* the written proofs, not the Lean predicate itself. So the chain is program → paper section → Lean statement. Our rule-by-rule comparison identified four wording or dependency points, G1–G4 below.
- **Rerun of the repository's checks.** On 25 December the local checks covered the level certificate (6,457 levels, two programs), the eight-row elimination (14,458 packings), both ten-point programs (29 summaries matched), and all 188,007 nine-row classes, including the 550 propositional refutations checked by `rup.cpp`. Only `graphs9` modes 10–12 were not run, because they read nauty output (§5.2).
- **Our own code.** Independent catalogues (14,843 eight-row and 188,007 nine-row classes, every support count equal), the link table for q ≤ 9 from the Lean definitions, the ten-point prices for p ≤ 6, 376 level lines, and a partial independent elimination of the nine-row classes on ≤ 10 points (37 inconclusive, §6.1). **New on 25 December:** all three conjuncts of `CutGraphCheck` by an exhaustive pruned search that uses neither nauty nor the repository's program (§6.2).

**What is still outside Lean:** all six finite inputs. They rest on the written arguments plus the programs. The trust chain G1 matters for users of `NineCheck`: its written proof uses the eight-, seven- and ten-point computations as well.

## 1. The claims and their inputs

| Lean theorem (Bridge.lean) | Inputs | Paper result |
|---|---|---|
| `on_eight_extra` (L9) | TenCheck | #719 for every r ≥ 3 on n ≤ r+8 vertices (paper.tex Corollary 4, L124–129) |
| `with_local_condition`, `with_fourteen` (L17, L25) | TenCheck, SevenCheck | #719 when at most 14 simplices pack; Theorem 3 (L107–113) |
| `with_local_sixteen`, `with_sixteen` (L34, L42) | TenCheck, EightCheck | eight.tex Corollary 3 (16) |
| `with_local_nineteen`, `with_nineteen` (L51, L59) | NineCheck, LinkGraphCheck, CutGraphCheck | nine.tex Corollary 3 (19) |

The triple theorems behind the inputs:
- paper.tex Theorem 1 (L69–77): (a) on at most ten points some maximum packing P has τ(H∖P) ≤ 2p, and p ≠ 9 gives τ(H) ≤ 2p; (b) p ≤ 7 gives τ ≤ 2p on any number of points.
- eight.tex Theorem 1 (L68–70): ν ≤ 8 gives τ ≤ 2ν.
- nine.tex Theorem 1 (L69–71): ν ≤ 9 gives τ ≤ 2ν. This is the "[nine, Thm 1]" that other #719 rows cite.

## 2. Local Lean rebuild (25 Dec)

- **Setup.** Lean 4.33.1 (819816b) and Mathlib `0df444a` from a local cache, the exact revisions of `lake-manifest.json`. No downloads. Each module was compiled with `lean -DwarningAsError=true` in dependency order (the equivalent of `lake build --wfail`). `SHA256SUMS`: 111 files OK.
- **Build.** 65 of 65 modules, 75 s wall with two workers.
- **Axioms.** `Audit.lean` prints 328 reports. `ci/upstream.py --axioms` passed: "328 reports checked. Only standard axioms." 326 use `[propext, Classical.choice, Quot.sound]`; `three_impossible` and `Tile.order_iff` use `[propext]` only.
- **Controls.** `ci/negative-lean.py` (run through a `lake env` stand-in that only sets the search path): 18 unchanged copies accepted, then all 18 edits rejected. The edits cover every input (each replaced by `True`), every global and local packing bound, the local orders, the order n ≤ r+8, the rank and one strict inequality.
- **Kernel replay.** `leanchecker --fresh -v Audit` exited 0 ("replaying Audit with --fresh").
- **Trust grep.** No `sorry`, `admit`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque` or `axiom` declaration in `formal/`.
- Not rerun: `ci/upstream.py --upstream`, which fetches the pinned Formal Conjectures file. CI ran it.

**What the kernel certifies.** Each Bridge theorem follows from the inputs named in its signature. Every input is an explicit parameter, never an axiom. The 18 controls show that the statements are sensitive to each input and bound.

## 3. The correspondence, input by input

"Bridge" is the step from the paper theorem to the Lean predicate. `Paid 2 H` (Divisions.lean:10) unfolds to: some packing M ⊆ H and at most 2|M| pairs covering H. `Touch` (Packing.lean:10) on 3-sets means "share a pair". So `Paid 2` is τ ≤ 2ν.

| Input | Lean (file:line) | Paper statement proved | Programs | Program certifies | Bridge |
|---|---|---|---|---|---|
| TenCheck | Back.lean:79; `Allowance` WeakLinks.lean:67 | paper.tex Thm 1(a), first sentence, on `Fin 10` | `diez.cpp`, `contraste10.cpp`, `audita10.py` | finite steps of §§3–6 | Trivial: take M = P |
| SevenCheck | Fourteen.lean:14 | Thm 1(b) on `Fin 15` | `seven.cpp`, `replay.cpp`, `levels.txt` | the level certificate of §§7–9 | Trivial restriction |
| EightCheck | Extension.lean:12 | eight.tex Thm 1 on `Fin 17` | `eight.cpp`, `classes.cpp` | elimination of §§2–4 | Trivial restriction |
| NineCheck | Nine.lean:11 | nine.tex Thm 1 on `Fin 19` | `nine.cpp`, `certify.py` + CaDiCaL + `rup.cpp`, `classes9.cpp` | elimination of §§3–5 | Trivial restriction; `finite_triples` (Fourteen.lean:19) lifts it back to any order |
| LinkGraphCheck | FiniteGraph.lean:14 | nine.tex §2 table; the `Rich` line of §9 | `graphs9.cpp` modes 10, 11 (+ the q ≤ 9 table of paper.tex L192–208) | δ ≥ 2 graphs with ≤ q+4 edges are reducible, q = 10, 11 | The §2 table gives the ordinary bounds. The Rich clause needs the argument of §§8–9 below. |
| CutGraphCheck | FiniteGraph.lean:26 | nine.tex §7 (L308–350) and §9 | `graphs9.cpp` mode 12 | a cut with ≤ 20 internal pairs for every 16-absent-pair graph on 12 points with max degree 6 | First conjunct after a monotone step; the other two by short arguments |

**Consequences.**
- Programs ↔ Lean is not a direct match for the four triple inputs. A human must check program ↔ paper section, and that is what §4 records. The paper theorems then give the Lean predicates in one line each.
- The paper chain runs opposite to Lean (gap G1 below). nine.tex L137–138 uses eight.tex Theorem 1; eight.tex L97–99 and L211–213 use paper.tex Theorem 1 (the ordinary ten-point bound for p ≤ 8 and part (b)). In Lean, `NineCheck` implies the other three (`nine_pays_ten`, Bisect.lean:43; `finite_triples`). No circularity: the papers cite only earlier pinned versions.
- `on_eight_extra` rests on TenCheck alone, so on paper.tex §§3–6 and `diez.cpp`/`contraste10.cpp` only.

## 4. Each program against its paper section

Each row is a finite lemma handed to a program, or a hand step the programs rely on. "Match" means that every deletion, ban, cut, cover or branch in the code is an instance of a rule stated in the text, with the same quantifiers, and that the search is exhaustive.

| # | Paper lines | Step | Code | Verdict |
|---|---|---|---|---|
| T1 | paper.tex 192–208 | No irreducible graph link on ≤ 4 points; q = 5–9: 3/4/109/406/87,252 classes, δ = 3, 4, 2, 2, 2, λ = 8, 12, 12, 15, 14 | diez.cpp 107–124, 273–321; contraste10.cpp 186–244 | Match. `hard()` in diez keeps a superset (sound); contraste10 is exact |
| T2 | 224–228, 311–318 | 1,044 seven-site types, keys 100f+10b+c | diez 151–237; contraste 98–181 | Match |
| T3 | 228–235 | f, b ≥ 1 at every incidence; positive price sum ⇒ p mixed edges | diez 294, 405–600; contraste 329, 434–643 | Match. The second graph runs over all labellings |
| T4 | 245–264 | Minimum price totals per centre | diez 288–309; contraste 332–348 | Match |
| T5 | 209–212, 265–284 | Shadow bounds; absent triple (AAA/ABD give 9 mixed edges, ABB gives 8) | diez 310–381, 601–612; contraste 354–420, 644–655 | Match. Degree sequences re-derived by hand |
| T6 | 286–309 | p = 9 allowance: cut cost 20 + (\|S\|−4)², 195 links at q = 8, 2(−125) + 8·34 > 0 | diez 253–271; contraste 247–272 | Match |
| S1 | 348–384 | Lemma 5: a union-maximal maximum packing spans (hand) | premise of seven/eight/nine | Correct (G2) |
| S2 | 387–439 | Level lists, branching, tips, supports, small components | seven.cpp 215–598; replay.cpp 225–403 | Match. Each program applies a subset of the stated necessary conditions |
| S3 | 441–480 | One level per class and ambient order; the round-ℓ test eliminates every class | seven 599–670; replay 406–475; check_levels.py 42–60 | Match |
| E1 | eight.tex 203–213 | Catalogue 14,843; 1/30/354 classes on 8/9/10 points skipped; 14,458 remain | eight.cpp 136–176, 887–940; classes.cpp 56–169 | Match |
| E2 | 112–142 | Priority (meeting pairs, then canonical code); exchange bans for j ≤ 4; no ban when support is lost | eight 40–116, 309–360, 644–753 | Match. `Canonical` is an isomorphism invariant |
| E3 | 153–186 | Completions; link table; δ ≥ 3 rule; small components | eight 223–282, 417–521 | Match (G3) |
| E4 | 188–231 | Balanced cut ≥ 17 expected pairs; checked covers of ≤ 16 pairs; branching; unresolved means failure | eight 490–638, 680–942 | Match. The probability formula is exact |
| N1 | nine.tex 92–104 | Links of a fewest-triples counterexample are irreducible (hand) | premise | Correct |
| N2 | 106–128 | Table q = 5–11; λ(10) = 15, λ(11) = 16 | nine.cpp 275–283, 458–503; graphs9.cpp 31–54, 132–137 | Match. Only lower bounds, only q ≤ 11 |
| N3 | 130–133 | Small components: G − X has fewer than \|X\| components of order ≤ 2 | nine 225–267 (7 ≤ q ≤ 10, 2 ≤ \|X\| ≤ q/2) | Match. The restriction only weakens the test |
| N4 | 155–162 | Catalogue of connected nine-row packings: 188,007 | nine 136–176, 962–984; classes9.cpp 56–169 | Match |
| N5 | 146–153, 164–172 | Exchange bans j ≤ 4 (Lemma 5 of paper.tex at ν = 9, G2) | nine 322–387, 670–792 | Match |
| N6 | 180–201 | Completions (G3); support test; balanced cut ≥ 19; covers ≤ 18 | nine 464–545, 594–664, 805–819 | Match. m = 9 enters only as 18 and 19 |
| N7 | 203–236 | Exhaustive search; limits are inconclusive; CNF of rows, exchanges, completions and three irreducibility clauses; RUP-checked UNSAT | nine 820–961, 1058–1063; certify.py 44–155; rup.cpp 18–97 | Match. The CNF has no cost bound; rup.cpp is a sound RUP checker |
| N8 | 238–262 | Counts table, each class once, 550 propositional | check_nine.py 24, 132–151 | Match |
| C1 | nine.tex §2, §9 | LinkGraphCheck | graphs9 modes 10, 11 | Ordinary table for q = 10, 11. See the separate argument for the last clause below. |
| C2 | §7, §9 | CutGraphCheck | graphs9 mode 12 | Match for the first conjunct at s = 12. Independently reproduced in full (§6.2) |

**The last clause of C1.** The graph runs do not test `Rich`. Apply [nine.tex](nine.tex), lines 377–420, to a graph satisfying `Rich` as defined in [Grow.lean](formal/Grow.lean), lines 11–16. A single edge, or a matching J with the indicated cover of size at most |J|+2, extends to a matching K whose deletion leaves no reduction. No active vertex disappears because the original minimum degree is at least two. This gives exactly the residual graph used in §9. On five or six vertices, apply the singleton case at each vertex and the residual minimum degree to obtain completeness. The same works inside either of two five-vertex components. In the remaining cases the large matching of §8 and the cover estimate of §9 give the bounds 15, 19, 18, 20, 20 on seven through eleven vertices. They imply the required inequality, including the allowance of two at eleven vertices.

**Clarifications:**
- **G1 (trust chain).** NineCheck's written proof uses EightCheck's (nine.tex L137–138), and through it SevenCheck's and the ten-point ordinary bound. The nine-row proof also uses the §2 ordinary graph bounds, including `graphs9` modes 10 and 11. The cut and block arguments for nineteen in §§7–10, and the supplementary `choices.cpp` check, are separate from the proof for nine.
- **G2.** paper.tex Lemma 5 sits in a section that opens with "p ≤ 7" (L339) but is applied at p = 8 and p = 9. Its proof (L352–384) uses only minimality in a class closed under residuals. The proof uses no numerical cap on the packing size, so the same exchanges and reduction apply to the minimal counterexamples at eight and nine.
- **G3.** "Two distinct outside completions" (eight.tex L154–156, nine.tex L182–183) must mean two completion *points*, as in paper.tex L177–180 and as the code encodes (`eight.cpp:447`, `nine.cpp:473`).
- **G4.** EightCheck's and SevenCheck's written proofs use the ten-point *ordinary* bound (Thm 1(a), second sentence), not TenCheck. The same diez/contraste10 run certifies both, so nothing new must be computed. Only the dependency map should name it.
- **Terse but fine:** the small-component test runs on a restricted range only; a connected replacement that loses support gives no ban (stated in eight.tex L141 only); the δ ≥ 3 rule is described in eight.tex L176–178 only; CI keeps C++ assertions live (`-UNDEBUG`, `#error` on NDEBUG).

## 5. Local re-execution of the repository's checks (25 Dec)

Apple clang 21, `JOBS=2`, Python with `-B -O` as in CI. CaDiCaL 2.1.2 is the binary bundled with the local Lean 4.33.1. We did not use nauty; §5.2 says how the two nauty steps were handled.

**5.1 Results.**

| Check | Result | Wall |
|---|---|---|
| `ci/check_levels.py` | `seven.cpp` regenerated the table: "Same table. SHA256 ba685376…". `replay.cpp`: "All 6457 levels independently verified". Three altered tables rejected | 159 s |
| `choices.cpp` | "All 1453169 code lists admit compatible choices." | 1 s |
| `ci/check_eight.py` | "Eliminated 14458 packings on 11 through 17 points"; `classes.cpp`: 14,843 classes, "Every class represented exactly once"; five controls rejected | 156 s |
| `diez.cpp` alone (`./diez 2`) | "All finite checks passed". Positive sums checked: 354 / 349 / 325 / 237 (p = 3–6) and 68,572,691 / 67,036,453 / 14,906,639 (p = 7–9) | 45 s |
| `src/audita10.py` (diez + contraste10, graph lists from §5.2) | `diez`: "All finite checks passed." `contraste10`: "Independent verification passed." "Matched 29 summaries including 7 lower-price and 7 positive-triple rows." Both programs rejected all three altered tables | 555 s |
| `check_nine.py`, catalogue and controls | Catalogue hash `ea374d26…`, 188,007 classes; `classes9.cpp`: "Every class represented exactly once"; `graphs9` block systems on 12/13/14 points (51/65/91 blocks); six controls rejected | 97 s |
| `check_nine.py --group low` (supports 9–12) | "All 27579 classes in this run eliminated" (supports 9–12: 12, 448, 5,293, 21,826; no propositional stage) | 1,317 s |
| `check_nine.py --group high` (supports 13–19, CNF + CaDiCaL + `rup.cpp`) | "All 160428 classes in this run eliminated"; 550 classes went to CNF; CaDiCaL refuted every one and `rup.cpp` checked every proof: "All 550 exported classes checked" (517 at depth 3, 33 at depth 4) | 650 s |
| `check_nine.py --combine` of both ledgers | "All 188007 classes in this run eliminated", with every support total equal to the catalogue | — |

**5.2 The two nauty steps.**
- `audita10.py` reads three graph lists from `geng`: all graphs on 7 points, graphs with minimum degree ≥ 1 on 2–9 points, and graphs with minimum degree ≥ 5 on 6–10 points. We gave it lists from our own generator instead (edge augmentation with our own canonical form; minimum degree ≥ 5 on 10 points via complements of maximum degree ≤ 4). `contraste10.cpp` asserts every list size (1,044; 1, 2, 7, 23, 122, 888, 11,302, 262,322; 1, 4, 46, 1,165, 108,376), so a wrong count would have stopped it. Counts alone do not rule out a missing class offset by a duplicate.
- `graphs9.cpp` modes 10, 11 and 12 read `geng` output (11,058, 34,050 and 2,743,400 graphs). We did not run them. Mode 12 is replaced by a direct proof of the Lean statement (§6.2). For modes 10 and 11 the counts equal the "ordinary" column of f2baa5's `ci/graphs.py`, a different program that EPAD reran; our own code covers q ≤ 9 (§6.1).

## 6. Independent checks with our own code

All of this is our own code, written from the papers and the Lean text, not from the repository's programs. The historical scripts named below were separate from this repository. [The standalone cut replay](ci/cut51.py) now reproduces §6.2. The other scripts in §6.1 remain separate.

**6.1 Reruns on 25 Dec of our earlier scripts** (same results as on 24 Dec).

| Script | Claim | Result |
|---|---|---|
| `packings.py` | Catalogues (own individualisation-refinement canonical form) | 14,843 eight-row and 188,007 nine-row classes; every support count equal to `check_nine.py` (12, 448, 5,293, …, 355 on 9–19 points). 79 s on two cores |
| `link_lemmas.py` | Link table and the lemmas behind N3, N6 and the CNF clauses, q ≤ 8 | No irreducible link for q ≤ 4; 3, 4, 109, 406 classes at q = 5–8 with minimum degree 3, 4, 2, 2 and at least 8, 12, 12, 15 edges, as in the table; 0 violations |
| `ten_small.py` | T1–T6 at small orders | 1,044 seven-site classes; incidence keys within the 12 listed; 195 links at q = 8 without a cheap cut (paper.tex L305); positive price multisets 354, 349, 325, 237 for p = 3–6 with 0 greedy failures; 0 failures in T6 |
| `arith_checks.py`, `arith_ab.py` | Tables, the cut probabilities, the p = 9 cost formula, the level table | All items pass: count tables (550 propositional, 14,458 eight-row eliminations), exact cut probabilities (n = 9–19 and 11–17), the p = 9 total 2(−125) + 8·34 > 0, and `levels.txt` reproduces the §9 table (6,457 lines) |

**From 24 Dec (not rerun on 25 Dec):**
- `lean_graph_preds.py` evaluates the literal Lean predicates (`NoLinkReduction`, `StableAt`, `Rich`, `Floors`) on every graph with q ≤ 9. No violation of the LinkGraphCheck or DeletionCheck conclusions; irreducible classes 3, 4, 109, 406, 87,252.
- `levels_small.py`, our own implementation of §8 with the full small-component test, eliminated every class of 376 of the 6,457 lines (p = 5, n = 11; p = 6, n = 11, 12).
- `elim_small.py`, an independent elimination of the nine-row classes on ≤ 10 points with our own priority: all 12 classes on 9 points (cut bound) and 411 of 448 on 10 points. The other 37 hit our node cap; they are inconclusive, not counterexamples.
- `support_test_port.py`: `nine.cpp`'s support test agrees with the paper's specification on 1,000 random instances; 562 genuine irreducible links embedded in larger links are never eliminated.

**6.2 CutGraphCheck by an exhaustive pruned search (new).** `cut51.py` works from the Lean statement only.
- Write H for the absent pairs on the s active points (s = 11 or 12). A counterexample to the first conjunct has |H| ≥ C(s,2) − 50 and maximum degree ≤ s − 6.
- Putting absent pairs back into Q keeps every hypothesis, so a counterexample with exactly C(s,2) − 50 absent pairs exists if any does.
- The property "maximum degree ≤ s − 6 and every cut keeps ≥ 21 present pairs inside its parts" survives deleting edges of H. So we grow such graphs one edge at a time, up to isomorphism, testing all relevant cuts (3,498 for s = 12; 924 for s = 11).
- **s = 12:** 1, 2, 5, 11, 26, 68, 174, 481, 1,389, 3,622, 7,634, 8,404, 2,718, 75, 2 graphs at 1–15 absent pairs, and **none at 16**. The first nine counts equal the numbers of all graphs with maximum degree 6 on 12 points, as they must. 42 s.
- **s = 11:** none at 5 absent pairs.
- **Hence 51 ≤ |Q|.** The levels also list *every* graph satisfying the hypotheses, so the other two conjuncts can be read off:
  - s = 11 allows at most 4 absent pairs, so every degree is at least 10 − 4 = 6;
  - s = 12: 194 + 2k ≤ 4|Q| holds at every level, where k counts points of degree 11. **Correction.** At |Q| = 51 the value 4|Q| − 2k is 204. Its minimum is 202, attained at |Q| = 52 with k = 3. The [calculation and example](CUT-MARGIN.md) also show why that example is excluded by the stronger conditions on the triple family in §9.
- So **CutGraphCheck is proved by our code without nauty and without `graphs9.cpp`**. It agrees with the repository's mode 12 and with the short arguments of nine.tex §§7 and 9.

## 7. Conclusion for the reviewer

**The three points left open on 18 December:**
- **Lean rebuild:** done locally; 65 modules, 328 standard axiom reports, 18 controls, fresh replay (§2).
- **Rerun:** every finite check ran locally and passed, except `graphs9` modes 10, 11 and 12 (§5). Independently: both catalogues, the q ≤ 9 link table and CutGraphCheck in full (§6).
- **C++-to-Lean correspondence:** checked. Each program certifies exactly the finite steps its paper section hands to it (§4), and each paper theorem gives its Lean input as a plain restriction (§3).

**What needs attention:**
- Four wording or trust-map gaps (G1–G4), one sentence each. G1 records the earlier inputs used in the proof of NineCheck.

**Honest limits:**
- The finite inputs remain outside Lean. Sections 3–6 describe the author's reading and checks, including the exceptions below.
- `graphs9` modes 10–12 read nauty output and were omitted from our 25 December run. EPAD reported running all three in the 26 December update.
- Our own reproductions of the price guarantees (p ≤ 6), the levels (n ≤ 12) and the ten-point eliminations are partial. The full computations are the repository's programs, rerun locally in §5.

---

Prepared on 25 December 2026 with assistance from Anthropic's Claude. Later clarifications and the margin correction with assistance from OpenAI Codex.
