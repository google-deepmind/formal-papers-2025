# Space-Time Trade-off in Bounded Iterated Memory (`arXiv:2509.13157`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Guillermo Toyos-Marfurt and Petr Kuznetsov,
*"Space-Time Trade-off in Bounded Iterated Memory"* (`arXiv:2509.13157`), verified with zero `sorry`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope & Summary

This formalization covers all definitions, models, and sound results of `arXiv:2509.13157`,
together with a repaired version of Algorithm 2 / Lemma 7 and formal counterexample theorems
refuting the claims in `main.tex` that do not hold as stated:

- **Sound results proved in full**: chromatic complexes, chromatic subdivisions, `IC`/`IAS`/`IIS`
  write-read patterns with trace-level operational equivalences and strict separation
  `IIS ⊊ IAS ⊊ IC`, full-information protocols `FI_P`, generic `ITER` protocols (Algorithm 1),
  distinguishability (Definitions 1–3), Lemma 2 (`lemma_FIP_prop_mesh`), Lemma 3
  (`lemma_FIP_prop_cap`), Lemma 4 (`lemma_NP_hard`), the valid combinatorial core of Lemma 5
  (`combinatorial_min_rounds`), the valid single-round (`R = 1`) case of Theorem 1
  (`theorem_encodings_one_round`), Lemma 6 (`lemma_lateResultLowerBound`), repaired Algorithm 2
  and Lemma 7 (`lemma_greedyStar_covers`), and Theorem 3 (`theorem_gs_gives_collect`).
- **Refuted results (0-`sorry` disproofs under standard Lean axioms)**: Lemma 1, Theorem 1 (for
  `R ≥ 2`), Corollary 1, Lemma 5 (as a protocol lower bound), Theorem 2, Corollary 2, literal
  Algorithm 2 termination, Lemma 8 (and its 4-outer-iteration proof claim), and the lower bounds
  of Theorems 4 and 5 (see `## Formalization Notes`).
- **Omitted downstream results**: the upper-bound assertions of Theorem 4 and Theorem 5 depend
  strictly on refuted Lemma 1 and Lemma 8 and are omitted.

## Source & Attribution

- **Title**: *Space-Time Trade-off in Bounded Iterated Memory*
- **Author(s)**: Guillermo Toyos-Marfurt, Petr Kuznetsov
- **Copyright**: Copyright © 2025 Guillermo Toyos-Marfurt, Petr Kuznetsov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.13157 (`arXiv:2509.13157v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

The notes below document mathematical discrepancies observed between the compiled source
(`main.tex`, `arXiv:2509.13157`) and the verified Lean 4 theorems, together with each compiling
counterexample (proved under all standing and local hypotheses as a public zero-`sorry` theorem
under standard Lean axioms) or repair.

1. **Corner degree growth in iterated chromatic subdivisions (Lemma 1, `lemma:asymp_boundf`,
   `main.tex:309-314`)**:
   Lemma 1 states that `deg(Ch^r(K), v) = O((n!)^{r-1} · 2^n · n)` for an `n`-dimensional complex
   `K`, `r > 1`, and `v ∈ V(K)`. In `Papers.arxiv_2509_13157.FullInfo`, we prove the exact
   one-step formula `deg(Ch(K), v_1) = ∑_{σ ∈ K, v ∈ σ} (|σ| - 1)`
   (`deg_chromaticSubdiv_corner`), the exact `n = 2` formula `deg(Ch^r(Δ²), v_r) = 3^r + 1`
   (`deg_iterChromaticSubdiv_stdSimplex_two`), and for every `n ≥ 2` and `r ≥ 1` the lower bound
   `deg(Ch^r(Δ^n), v_r) ≥ n · (n! + 1)^{r - 1}` (`deg_iterChromaticSubdiv_stdSimplex_ge`). Because
   `(n! + 1)^{r - 1} / (n!)^{r - 1} → ∞` as `r → ∞`, the claimed `O((n!)^{r-1} · 2^n · n)` bound
   fails for every `n ≥ 2` (`Papers.arxiv_2509_13157.refute_lemma_asymp_boundf`).

2. **Multi-round streaming vs. single-round vertex distinguishability (Theorem 1,
   `theorem:encodings`, `main.tex:607-616`; Corollary 1, `corollary:distset`, `main.tex:682-687`;
   Lemma 5, `lemma:min_rounds`, `main.tex:717-732`)**:
   - The single-round (`R = 1`) case of Theorem 1 holds and is proved in
     `Papers.arxiv_2509_13157.theorem_encodings_one_round`.
   - The pure combinatorial bound of Lemma 5 holds whenever an encoding sequence `ωs` satisfies
     `D(ωs, I) = I` and uses at most `2^b - 1` non-`⊥` symbols per round, and is proved in
     `Papers.arxiv_2509_13157.combinatorial_min_rounds` and
     `Papers.arxiv_2509_13157.combinatorial_min_rounds_ceil`.
   - For `R ≥ 2` rounds, however, an `ITER` protocol need not distinguish every vertex of a face in
     a single round: process `0` can stream its input one bit per round across `m` rounds while
     never writing `⊥`. On the `2^m`-leaf chromatic star `bitStarComplex m` (`n = 2`), the
     `m`-round `2`-bit protocol `bitStreamProtocol m` achieves an exact carrier-preserving
     chromatic isomorphism `ProtocolMapIso P _ (bitStarComplex m) 1` for every
     `P ∈ {IC, IAS, IIS}` (`bitStreamProtocol_iso`), yet no leaf is distinguishable in any single
     round even under raw Definition 1 (`bitStreamProtocol_leaf_not_distinguishable`). Instantiating
     `m = 2` refutes Theorem 1 (`Papers.arxiv_2509_13157.refute_theorem_encodings`) and Corollary 1
     (`Papers.arxiv_2509_13157.refute_corollary_distset`); instantiating `m = 6` (`deg = 64`,
     `R = 6 < ⌈64 / 6⌉ = 11`) refutes Lemma 5 as a protocol lower bound
     (`Papers.arxiv_2509_13157.refute_lemma_min_rounds`).

3. **NP-hardness proof of bounded distinguishable cover (Lemma 4, `NP`, `main.tex:691-695`)**:
   The informal proof sketch (`main.tex:696-707`) cites a reduction from Set Cover that does not
   preserve the chromatic-complex and bit-budget constraints as sketched. The statement of Lemma 4
   itself is true for every `b > 0`: `Papers.arxiv_2509_13157.lemma_NP_hard` proves `NP`-hardness
   of `DistCoverProblem b` via an explicit polynomial-time reduction `G ↦ (graphToComplex G, 3)`
   from `Cslib.Complexity.KColoring (3 * (2^b - 1))` (`mem_KColoring_iff_graphToDistCover`).

4. **Asymptotic lower bounds on the standard simplex (Theorem 2, `theorem:final_low`,
   `main.tex:795-804`; Corollary 2, `main.tex:807-809`; Theorems 4–5 lower bounds,
   `main.tex:1014-1046`)**:
   Because every vertex of the standard simplex `Δ^d` is already uniquely determined by its process
   color, the `1`-round, `1`-bit protocol `simplexOneRoundProtocol d` simulates `FI_P^1(Δ^d)`
   (`simplexOneRoundProtocol_iso`), and the `2`-round, `(d + 1)`-bit protocol
   `simplexTwoRoundProtocol d` simulates `FI_P^2(Δ^d)` (`simplexTwoRoundProtocol_iso`) for every
   `P ∈ {IC, IAS, IIS}`. These protocols violate the asymptotic lower bounds of Theorem 2
   (`Papers.arxiv_2509_13157.refute_theorem_final_low`), both parts of Corollary 2
   (`Papers.arxiv_2509_13157.refute_corollary_bit_complexity`), and the lower bounds of Theorem 4
   (`Papers.arxiv_2509_13157.refute_theorem_finalbound_IC_lower`) and Theorem 5
   (`Papers.arxiv_2509_13157.refute_theorem_finalbound_Snap_lower`) on `n`-dimensional /
   `(n - 1)`-dimensional complexes for arbitrarily large `n`. Downstream results not formalized
   because they depend on refuted Lemma 1 and Lemma 8: the upper-bound assertions of Theorem 4
   (`theorem:finalbound_IC`, `main.tex:1024`) and Theorem 5 (`theorem:finalbound_Snap`,
   `main.tex:1044`).

5. **Literal Algorithm 2 termination and Greedy Star repair (Algorithm 2, `alg:greedyCover`,
   `main.tex:822-849`; Lemma 7, `main.tex:851-866`; Theorem 3, `theorem:gs_gives_collect`,
   `main.tex:951-999`)**:
   - Line `V_u ← V_u ∪ V(S)` in the literal pseudocode of Algorithm 2 (`main.tex:836`) removes all
     vertices of each chosen star from the candidate set `V`. On the 6-vertex chromatic path
     `path6Complex` with vertex order `[0, 5, 2, 1, 3, 4]`, this empties `V` after 2 outer
     iterations while leaving the edge `{3, 4}` uncovered forever
     (`Papers.arxiv_2509_13157.refute_alg_greedyCover_terminates`).
   - Replacing `V_u ← V_u ∪ V(S)` with `V_u ← V_u ∪ {v}` (matching the proof text at `main.tex:859`)
     and assigning globally unique encodings to active vertices in each round (matching
     `main.tex:863, 927`, avoiding collisions between distance-4 stars that share a common
     neighbor) yields a terminating algorithm (`greedyStarFaceRounds`) that covers every face of
     any finite chromatic complex `I` in at most `|V(I)|` rounds
     (`Papers.arxiv_2509_13157.lemma_greedyStar_covers`).
   - Using this repaired Greedy Star sequence, the `IC` protocol `gsProtocol I order` induces a
     carrier-preserving chromatic isomorphism `ProtocolMapIso .ic (gsProtocol I order) I 1`
     (`Papers.arxiv_2509_13157.theorem_gs_gives_collect`), where the write-completion order of a
     covering round `kStar` directly witnesses `IsICScheduleOn` for the accumulated views.

6. **Round-count upper bound of Greedy Star (Lemma 8, `lemma:max_rounds_star`,
   `main.tex:879-888`)**:
   - Lemma 8 claims an encoding sequence of length at most `4 ⌈max_v deg(I, v) / (n (2^b - 1))⌉`.
     On the 10-leaf single-color star `monoColorStar 8 10` (`n = 10` process colors,
     `max_v deg(I, v) = 10`, `b = 1` bit), the claimed bound is `4`, yet every `1`-bit covering
     sequence requires at least `10` rounds (and even under raw Definition 1 with 2 values, at
     least `5` rounds), proved in `Papers.arxiv_2509_13157.refute_lemma_max_rounds_star`.
   - Furthermore, the claim in the proof of Lemma 8 (`main.tex:901`) that the outer `while` loop
     performs at most `4` iterations fails on the complete bipartite complex `K_{5,5}`
     (`completeBipartiteComplex 5`), where every outer iteration selects at most one star and at
     least `5 > 4` iterations are required for every vertex enumeration
     (`Papers.arxiv_2509_13157.refute_greedyStar_four_outer_iterations`).

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2509_13157.lean` | Public umbrella re-exporting all submodules |
| `Papers/arxiv_2509_13157/Defs.lean` | Chromatic complexes, `Ch^r`, `IC`/`IAS`/`IIS`, `FI_P^r`, `IterProtocol`, `ProtocolMapIso`, Definitions 1–3 |
| `Papers/arxiv_2509_13157/OperationalTraces.lean` | Trace-level equivalences for `IC`/`IAS` and strict separation `IIS ⊊ IAS ⊊ IC` |
| `Papers/arxiv_2509_13157/FullInfo.lean` | Lemmas 2, 3, and 6; exact subdivision corner degrees; refutation of Lemma 1 |
| `Papers/arxiv_2509_13157/NecessaryCondition.lean` | Combinatorial Lemma 5; single-round Theorem 1; refutations of Theorem 1, Corollary 1, Lemma 5 |
| `Papers/arxiv_2509_13157/SimplexLowerBounds.lean` | 1-round and 2-round simplex protocols; refutations of Theorem 2, Corollary 2, Theorems 4–5 (lower) |
| `Papers/arxiv_2509_13157/NPHardness.lean` | Lemma 4 (`NP`-hardness via `KColoring` reduction) |
| `Papers/arxiv_2509_13157/GreedyStar.lean` | Literal Algorithm 2 disproof; repaired Algorithm 2 & Lemma 7; Lemma 8 refutation; Theorem 3 |

## Source-to-Lean Coverage

| Source Item (`main.tex`) | Status | Lean Declaration(s) (`Papers.arxiv_2509_13157.*`) |
| :--- | :--- | :--- |
| Lemma 1 (`lemma:asymp_boundf`, L309–314) | Refuted | `refute_lemma_asymp_boundf`, `deg_iterChromaticSubdiv_stdSimplex_two`, `deg_iterChromaticSubdiv_stdSimplex_ge` |
| Algorithm 1 (`alg:IterMemory_algo`, L370–384) | Formalized | `IterProtocol`, `IterProtocol.runRound`, `IterProtocol.runFinal`, `IterProtocol.protocolComplex` |
| Lemma 2 (`lemma:FIP_prop_mesh`, L490–497) | Proved | `lemma_FIP_prop_mesh`, `iterFIStep_no_solo_edge` |
| Lemma 3 (`lemma:FIP_prop_cap`, L515–520) | Proved | `lemma_FIP_prop_cap`, `iterFIStep_inter_eq` |
| Definition 1 (`def:disting`, L553–556) | Formalized | `IsVertexDistinguishableRaw`, `IsVertexDistinguishable` |
| Definition 2 (`def:disting_simplex`, L558–560) | Formalized | `IsSubcomplexDistinguishable`, `IsFaceDistinguishable`, `IsFaceDistinguishableRaw` |
| Theorem 1 (`theorem:encodings`, L607–616) | Refuted (`R ≥ 2`); Proved (`R = 1`) | `refute_theorem_encodings`, `theorem_encodings_one_round` |
| Definition 3 (`def:disting_subcomplex`, L668–676) | Formalized | `distinguishableSubcomplex` |
| Corollary 1 (`corollary:distset`, L682–687) | Refuted | `refute_corollary_distset` |
| Lemma 4 (`NP`, L691–695) | Proved | `lemma_NP_hard`, `mem_KColoring_iff_graphToDistCover`, `nonvacuity_distCoverProblem_K3` |
| Lemma 5 (`lemma:min_rounds`, L717–732) | Refuted (protocol); Proved (combinatorial) | `refute_lemma_min_rounds`, `combinatorial_min_rounds`, `combinatorial_min_rounds_ceil` |
| Lemma 6 (`lemma:lateResultLowerBound`, L756–763) | Proved | `lemma_lateResultLowerBound` |
| Theorem 2 (`theorem:final_low`, L795–804) | Refuted | `refute_theorem_final_low` |
| Corollary 2 (L807–809) | Refuted | `refute_corollary_bit_complexity` |
| Algorithm 2 (`alg:greedyCover`, L822–849) | Disproved (literal); Repaired | `algGreedyCoverLiteralIter`, `refute_alg_greedyCover_terminates`, `greedyStarFaceRounds` |
| Lemma 7 (L851–853) | Proved (repaired) | `lemma_greedyStar_covers`, `nonvacuity_greedyStar_path6` |
| Lemma 8 (`lemma:max_rounds_star`, L879–888) | Refuted | `refute_lemma_max_rounds_star`, `refute_greedyStar_four_outer_iterations` |
| Theorem 3 (`theorem:gs_gives_collect`, L951–958) | Proved | `gsProtocol`, `theorem_gs_gives_collect`, `nonvacuity_greedyStar_path6` |
| Theorem 4 (`theorem:finalbound_IC`, L1014–1026) | Refuted (lower); Omitted (upper) | `refute_theorem_finalbound_IC_lower` (upper bound depends on refuted Lemmas 1 and 8) |
| Theorem 5 (`theorem:finalbound_Snap`, L1028–1046) | Refuted (lower); Omitted (upper) | `refute_theorem_finalbound_Snap_lower` (upper bound depends on refuted Lemmas 1 and 8) |

## Upstream Libraries Reused

- **Mathlib**: `PreAbstractSimplicialComplex`, `Finset`, `Fintype`, `Set.ncard`, real logarithms
  and Archimedean properties.
- **TauCeti**: `TauCeti.AlgebraicTopology.SimplicialComplex.LinkStar` (simplicial complex star and
  link foundations).
- **CslibFrontier**:
  - `Cslib.Distributed.SetAgreement.IsImmediateSnapshotOn`
    (`CslibFrontier.Computability.Distributed.SetAgreement.ImmediateSnapshot`) for `IsIISScheduleOn`.
  - `Cslib.Complexity.NPHard`, `Cslib.Complexity.PolyTimeReducible`,
    `Cslib.Complexity.KColoring`, `Cslib.Complexity.KColoring_npHard`, and
    `Turing.MultiTapeTM.ComputableInPolyTime` for Lemma 4 (`NPHardness.lean`).
