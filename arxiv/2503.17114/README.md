# Range Avoidance in Boolean Circuits via Turan-type Bounds

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Neha Kuntewar and Jayalal Sarma, *"Range Avoidance in Boolean
Circuits via Turan-type Bounds"* (`arXiv:2503.17114v2`).

## Source & Attribution

- **Title**: *Range Avoidance in Boolean Circuits via Turan-type Bounds*
- **Author(s)**: Neha Kuntewar, Jayalal Sarma
- **Copyright**: Copyright © 2025 Neha Kuntewar, Jayalal Sarma (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.17114 (`arXiv:2503.17114v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Key Results

Every sound definition, lemma, proposition, theorem, and corollary in `arXiv:2503.17114` —
including the **Main Theorem** (Theorem 1.8, deterministic polynomial-time range avoidance for
`Mon-NC⁰₃` circuits with linear stretch `m > n`), Solymosi's wicket theorem (Proposition 2.1,
proved from first principles via triadic hypergraph regularity and `K_4^{(3)}`-removal), the
Klivans–Servedio PTF degree bound and depth-`2` monotone solver (Proposition 2.5), the `k`-crown
Turan bound for `k ≥ 3` (Proposition 3.3), the loose `χ`-cycle extremal bound (Theorem 1.7), the
`Mon-NC⁰₃-Avoid`-to-`Maj₃-Avoid` Karp/Levin reduction (Theorem 4.1), the
`2-Inter₃-Avoid`-to-`1-Inter₃-Avoid` reduction (Lemma 4.3), and all forbidden-coloring lemmas — is
formalized and verified with zero `sorry` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

Three statements in `arXiv:2503.17114` require counterexamples and formalization notes (detailed
below): Corollary 5.2 is refuted on a concrete 14-vertex linear loose `χ`-cycle (so Algorithm 1's
loose-`χ`-cycle subroutine cannot be used as stated, while Theorem 1.8 itself is proved
unconditionally in `FP` via an independent signed-cycle algorithm); Proposition 3.3 fails at
`k = 2` and is proved for all `k ≥ 3`; and the Warm-up 2 `Or`-gate coloring formula is refuted and
repaired. In addition, the linear-hypergraph thresholds in Proposition 2.2 (`[KS04]`),
Proposition 2.3 (`[FR13]`), Theorem 3.19, and Theorem 1.6 (`m > n^2`) exceed the Steiner
pair-packing bound and are accompanied by both their formal vacuity proofs and a non-vacuous
grid-embedding `FP` solver.

## Formalization Notes

1. **Corollary 5.2 (`main.tex:1076-1078`, `arXiv:2503.17114`) and Algorithm 1 (`main.tex:1087-1149`)**:
   While Lemma 5.1 holds for strict `χ`-cycles (`chiCycle_not_maj_colorable`),
   a loose `χ`-cycle (`LooseChiCycle`, produced by Theorem 1.7) can have
   every edge `2`-coloring realized as a `Maj`-coloring. `Papers.arxiv_2503_17114.disproof_cor_loose_chi_cycle_not_maj_colorable`
   exhibits, unconditionally under standard Lean axioms, a connected linear `3`-uniform hypergraph on `Fin 14` with `8` edges (`Papers.arxiv_2503_17114.looseChiCounterexample`)
   containing a loose `χ`-cycle in which all `2^8` edge colorings are valid `Maj`-colorings.
   - Downstream results not formalized (depend on Corollary 5.2):
     the loose-`χ`-cycle coloring subroutine inside Algorithm 1 (`main.tex:1087-1149`).
   Consequently, Algorithm 1's loose-`χ`-cycle step cannot yield an avoiding string
   in general. To establish the Main Theorem (Theorem 1.8, `main.tex:262-265`) unconditionally
   in `FP`, `Papers.arxiv_2503_17114.thm_improvedmonavoid` (via `Papers.arxiv_2503_17114.solveMonNC03Avoid` in `SignedCycles*.lean` and `LinearStretch*.lean`) implements and verifies a polynomial-time
   algorithm finding `0 mod 4` simple cycles in `{1, 3}`-weighted bipartite incidence graphs with
   `m > n` (using 3-connected reduction, Menger's theorem, and theta-graph parity), whose forcing
   invariant (`lsStep_spec`) eliminates variables or detects a direct avoiding string in at most
   `m` rounds.

2. **Proposition 3.3 at `k = 2` (`main.tex:555-557`, `arXiv:2503.17114`)**:
   For `k = 2`, the stated threshold `k(k - 2)(n - s) / (k - 1)` evaluates to `0`, so any linear
   `2`-uniform hypergraph (simple graph) with at least `1` edge exceeds the bound; in particular,
   the single-edge graph on `Fin 2` has `m = 1 > 0` edges and contains neither a `2`-crown nor `C*`
   (`Papers.arxiv_2503_17114.disproof_prop_crown_bound_k2`). For every `k ≥ 3`, the bound holds
   and yields a `k`-crown (`Papers.arxiv_2503_17114.prop_crown_bound`,
   `Papers.arxiv_2503_17114.prop_crown_bound_nat`), proved directly via `CrownBound3.lean` (`k = 3`)
   and `ExtremalBounds.lean` (`k ≥ 4`), with non-degenerate witness `witness_warmup2_andOr`.

3. **Warm-up 2 `Or`-gate coloring formula (Proposition 3.4, `main.tex:565-573`, `arXiv:2503.17114`)**:
   In the proof of the Warm-up 2 `{And_k, Or_k}` proposition, when the transversal edge `e₀` is an
   `Or` gate and some petal is `Or` while other petals are `And`, the printed coloring sets
   `Γ(e₀) = 1` (`true`), which is realized by setting the `And`-petal vertices to `1` and the
   `Or`-petal vertices to `0` (`Papers.arxiv_2503_17114.disproof_warmup2_or_coloring_formula`).
   Assigning `Γ(e₀) = false` when `e₀` is `Or` (with `true` on `And` petals and `false` on `Or`
   petals, flipping when all petals are `Or`) gives a valid non-`φ`-coloring for every `k`-crown
   (`crown_not_andOr_colorable`), yielding the verified `FP` solver
   `Papers.arxiv_2503_17114.prop_warmup2_andOr_avoid` for all `k ≥ 3`.

4. **Linear-hypergraph Steiner pair-packing thresholds (Theorem 1.6, Proposition 2.2, Proposition 2.3, and Theorem 3.19; `main.tex:243-245`, `369-375`, `913-915`, `arXiv:2503.17114`)**:
   Every linear `k`-uniform hypergraph (`k ≥ 2`) on `n` vertices satisfies `k(k - 1) m ≤ n(n - 1)`,
   so `m > n(n - 1) / (k(k - 1))`, `m > n^2`, and `m > C(n, 3) - C(⌊n/2⌋, 3) - C(⌈n/2⌉, 3)` are
   never satisfied by a linear hypergraph (the cited Turan bounds in `[KS04]` and `[FR13]` apply to
   general, non-linear hypergraphs or with a smaller linear threshold). We formally prove these
   Steiner vacuity bounds (`prop_ks04_linear_vacuous`, `prop_grid_turan_linear_vacuous`,
   `thm_oneinter_k_vacuous`, `thm_oneinter_k_n_sq_vacuous`) and additionally prove a non-vacuous
   `FP` solver `Papers.arxiv_2503_17114.thm_oneinter_k_of_grid_embed` for every `1-Inter_k`
   circuit (`k ≥ 2`) whose circuit hypergraph embeds `gridHypergraph k` (witnessed at `k = 3`,
   `n = 9`, `m = 12` by `witness_sts9_maj3`).

5. **Proof-structure repairs in Theorem 1.7 (`main.tex:1040-1055`) and Lemma 4.3 (`main.tex:970-1021`)**:
   In `LooseChiBound.lean`, the proof of `thm_loose_chi_bound` handles intersecting Berge walks
   directly via minimal over-dense edge sets `E₀` (`#E₀ ≥ #(E₀.biUnion id)`) and `2`-edge-connected
   primal graph reachability without assuming disjoint cycle interiors. In `LinearStretch.lean`,
   the `|I(h) ∩ I(𝒪)| = 1` branch of Lemma 4.3 (`main.tex:1000-1007`) cannot
   arbitrarily assign `h` before fixing the alive variable in `𝒪`; `reduceTwoInterToOneInter` and
   `thm_2_inter` establish the exact Karp/Levin and Cook reductions cleanly by resolving any
   `2`-intersecting pair directly via `solveMonNC03Avoid` and forwarding linear (`1-Inter₃`)
   instances unchanged.

## Module Structure

- `Papers/arxiv_2503_17114.lean` — public umbrella exporting all 34 submodules.
- `Defs.lean` — circuits, `SolvesAvoidOn`, `SolvesAvoidInFPNPOn`, `IsNC0`, `IsMonNC0`, `IsMajK`,
  `IsOneIntersectMaj`, `IsTwoIntersectMaj`, `IsAndOrK`, `IsPhiColoring`, `IsMajColoring`,
  `clm_equivalence`, `not_isPhiColoring_subcircuit_avoidsRange`, `maj_coloring_to_avoid`, and all
  hypergraph definitions.
- `Reductions.lean` — De Morgan dual-rail reduction (`thm_mon_redn`, `thm_mon_redn_nc0`), depth-`1`
  monotone solver (`solveDepth1Monotone`), and clustering lemmas (`obs_cluster_linear`,
  `obs_cluster_quadratic`).
- `KlivansServedioPTFBasic.lean`, `KlivansServedioPTF.lean`, `Depth2Avoid.lean`,
  `Depth2AvoidPolyTime.lean` — Klivans–Servedio PTF degree bound for CNFs, rational nullspace
  avoidance, and `prop_special_case2` (`FP` and `FP^NP`).
- `TriadicRegularity.lean`, `TriadicCounting.lean`, `TriadicRemoval.lean`, `WicketTheorem.lean` —
  self-contained proof of Solymosi's wicket theorem (`thm_wicket`) via triadic regularity and
  `K_4^{(3)}`-removal.
- `CrownBound3.lean`, `ExtremalBounds.lean` — `prop_crown_bound`, `prop_crown_bound_nat`,
  `disproof_prop_crown_bound_k2`, `disproof_warmup2_or_coloring_formula`, and Steiner vacuity
  bounds.
- `HypergraphColorings.lean` — forbidden `Maj`-colorings for wickets, `k`-cages, weak Fano planes,
  odd butterflies (Claim 3.15), odd kites, `k × k` grids, strict `χ`-cycles, plus
  `disproof_cor_loose_chi_cycle_not_maj_colorable` and `appendixNineFive_all_maj_colorable`.
- `LooseChiBound.lean` — `thm_loose_chi_bound`.
- `CircuitSupportPolyTime.lean`, `NC02AvoidCore.lean`, `NC02Avoid.lean`, `PatternAvoidPolyTime.lean`
  — polynomial-time support extraction, `prop_nc02_alternate_proof`, `cor_majcoloring`,
  `prop_warmup2_andOr_avoid`, and `thm_oneinter_k_of_grid_embed`.
- `SignedCyclesCore.lean`, `SignedCyclesBFS.lean`, `SignedCyclesMenger.lean`,
  `SignedCycles3Conn.lean`, `SignedCycles3ConnPolyTime.lean`, `SignedCyclesLift.lean`,
  `SignedCyclesCut.lean`, `SignedCyclesReduce.lean`, `SignedCycles.lean` — polynomial-time
  `0 mod 4` simple-cycle finder in `{1, 3}`-weighted bipartite graphs with `|E| ≥ 3|V_R|` and
  `|V_R| > |V_L|`.
- `LinearStretchCore.lean`, `LinearStretchCycle.lean`, `LinearStretchSound.lean`,
  `LinearStretchPolyBase.lean`, `LinearStretch.lean` — `claim_2_inter`, `solveMonNC03Avoid`,
  `thm_improvedmonavoid`, `thm_monavoid`, `thm_2_inter`, and `prop_special_case1`.
- `MonToMajReduction.lean` — `buildMaj3Circuit`, `reduceMonToMaj`, `liftMonFromMaj`,
  `thm_mon_to_maj_karp`, and `thm_mon_to_maj`.
- `Witnesses.lean` — unconditional non-degenerate joint-hypothesis witnesses for all headline
  theorems and structural predicates.

## Theorem-by-Theorem Fidelity Table

| Source label (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| Theorem 1.1 (`main.tex:193-196`) | `not_isPhiColoring_subcircuit_avoidsRange` (`Defs.lean`) | Source: circuit `C`, hypergraph `H_C`, sub-hypergraph `H`, non-`φ`-coloring `Γ` (poly-time findable). Lean: exact circuit `c`, `φ`, `H` embedding into `circuitHypergraph c`, `Γ` with `¬IsPhiColoring`, target `y` agreeing on `H`. | Source: `y ∉ Range(C)` (and poly-time avoidance when `H, Γ` are poly-time findable). Lean: `AvoidsRange c I y`; instantiated in `FP` by `cor_majcoloring`, `prop_warmup2_andOr_avoid`, `thm_oneinter_k_of_grid_embed`. | Canonical `Cslib.Circuits.Circuit`, `TauCeti.UniformHypergraph`, `circuitHypergraph`, `IsPhiColoring`, `AvoidsRange`. | All explicit binders match; zero smuggled callbacks; joint non-vacuity via `witness_sts9_maj3`. | FAITHFUL |
| Theorem 1.2 (Intro `NC⁰₂` & `{And_k, Or_k}`, `main.tex:202-204`) | `prop_nc02_alternate_proof` (`NC02Avoid.lean`), `prop_warmup2_andOr_avoid` (`PatternAvoidPolyTime.lean`) | Source: `NC⁰₂` with `m > n`, and `{And_k, Or_k}` for fixed `k`. Lean: `c.1 < c.2.1 ∧ IsNC0 2 c.2.2` and linear `IsAndOrK k` (`k ≥ 3`) above crown threshold. | Source: deterministic `FP` algorithms for both families. Lean: `SolvesAvoidOn` with verified `ComputableInPolyTime` Turing-machine solvers (`solveNC02Avoid`, `solveWarmup2AndOr`). | `MultiBooleanCircuit`, `MultiMonotoneCircuit`, `IsNC0`, `IsAndOrK`, `SolvesAvoidOn`, `ComputableInPolyTime`. | Genuine binary-encoded multi-tape TM `FP`; `k ≥ 3` noted for crown bound; witnessed by `witness_nc02_and_mon_redn` and `witness_warmup2_andOr`. | SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes) |
| Proposition 1.3 (Intro `NC⁰₂` & `{And_k, Or_k}`, `main.tex:208-210`) | `prop_nc02_alternate_proof` (`NC02Avoid.lean`), `prop_warmup2_andOr_avoid` (`PatternAvoidPolyTime.lean`) | Source: verbatim duplicate restatement of Theorem 1.2 as a Proposition. Lean: identical `SolvesAvoidOn` statements for `NC⁰₂` (`m > n`) and linear `{And_k, Or_k}` (`k ≥ 3`). | Source: deterministic `FP` algorithms. Lean: explicit `FP` solvers `solveNC02Avoid` and `solveWarmup2AndOr`. | Same canonical circuit and multi-tape TM complexity carriers as Theorem 1.2. | Same non-vacuity witnesses (`witness_nc02_and_mon_redn`, `witness_warmup2_andOr`); Warm-up 2 `Or`-coloring repair documented. | SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes) |
| Proposition 1.4 (`main.tex:213-216`) | `thm_mon_redn`, `thm_mon_redn_nc0` (`Reductions.lean`) | Source: `m > 2n`, monotone avoidance oracle. Lean: `SolvesAvoidOn (c.1 < c.2.1)` over `Monotone.signature` (plus locality-preserving `IsMonNC0 (2 * k)` form). | Source: `FP` reduction from `Avoid` (`m > 2n`) to `Mon-Avoid`. Lean: `SolvesAvoidOn (2 * c.1 < c.2.1)` via explicit `FP` dual-rail map `dualRailMulti`. | `Circuit Boolean.signature`, `Circuit Monotone.signature`, `dualRailMulti`, `SolvesAvoidOn`. | Zero hidden assumptions; preserves locality `k ↦ 2k`; non-degenerate `n = 2, m = 5` witness `witness_nc02_and_mon_redn`. | FAITHFUL |
| Theorem 1.5 (`main.tex:235-238`) | `thm_monavoid` (`LinearStretch.lean`) | Source: constant `c`, `Mon-NC⁰₃` circuit with `m > c n²` (and `m > n` for avoidance). Lean: `(ε : ℝ)`, `c.1 < c.2.1 ∧ IsMonNC0 3 c.2.2 ∧ ε * c.1^2 < c.2.1`. | Source: deterministic `FP` solver for `Mon-NC⁰₃-Avoid`. Lean: `SolvesAvoidOn` realized by `solveMonNC03Avoid` (`ComputableInPolyTime`). | `MultiMonotoneCircuit`, `IsMonNC0`, `SolvesAvoidOn`, `solveMonNC03Avoid`. | Matches source stretch and locality; witnessed at `ε = 1/10, n = 9, m = 12` by `witness_sts9_maj3`. | FAITHFUL |
| Theorem 1.6 (Intro `1-Inter_k` `m > n²`, `main.tex:243-245`) | `thm_oneinter_k_n_sq_vacuous` (`ExtremalBounds.lean`), `thm_oneinter_k_of_grid_embed` (`PatternAvoidPolyTime.lean`) | Source: `1-Inter_k` circuit with `m > n²`. Lean: exact statement proved vacuous for `k ≥ 2` by Steiner bound; non-vacuous companion requires `gridHypergraph k` embedding. | Source: deterministic `FP` algorithm. Lean: both vacuous literal theorem and non-vacuous `FP` grid-embedding solver `solveOneInterKGrid`. | `IsOneIntersectMaj`, `gridHypergraph`, `circuitHypergraph`, `SolvesAvoidOn`. | Steiner vacuity rigorously proved; non-vacuous companion witnessed at `k = 3, n = 9, m = 12` by `witness_sts9_maj3`. | SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes) |
| Theorem 1.7 (`main.tex:257-259`) | `thm_loose_chi_bound` (`LooseChiBound.lean`) | Source: connected `3`-uniform linear hypergraph with `m > n`. Lean: any finite `3`-uniform linear hypergraph `H` with `Fintype.card V < #H.edges` (drops connectedness!). | Source: `H` contains a loose `χ`-cycle. Lean: `Nonempty (LooseChiCycle H)`. | `TauCeti.UniformHypergraph`, `UniformHypergraph.IsLinear`, `LooseChiCycle`. | Strictly generalizes source by removing connectedness; witnessed on `STS(9)` (`n = 9, m = 12`) by `witness_sts9_loose_chi`. | GENERALIZES |
| Theorem 1.8 (Main Theorem, `main.tex:262-265`) | `thm_improvedmonavoid` (`LinearStretch.lean`) | Source: `Mon-NC⁰₃` circuit with `m > n`. Lean: `c.1 < c.2.1 ∧ IsMonNC0 3 c.2.2`. | Source: deterministic `FP` algorithm for `Mon-NC⁰₃-Avoid`. Lean: `SolvesAvoidOn` proved via `solveMonNC03Avoid` (`ComputableInPolyTime`, `solveMonNC03Avoid_avoids`). | `MultiMonotoneCircuit`, `IsMonNC0`, `SolvesAvoidOn`, `SignedCycles`, `solveMonNC03Avoid`. | Exact source binders and conclusion; proved unconditionally without the refuted loose-`χ` corollary; witnessed by `witness_sts9_maj3` and `witness_twoInter_strict`. | FAITHFUL |
| Proposition 2.1 (`[Sol23]`, `main.tex:364-367`) | `thm_wicket` (`WicketTheorem.lean`) | Source: `3`-uniform linear hypergraph avoiding wickets. Lean: for every `ε > 0`, `∃ N₀`, every linear `3`-uniform `H` on `Fin n` (`n ≥ N₀`) with `#H.edges ≥ ε n²` embeds `wicketHypergraph`. | Source: `m = o(n²)`. Lean: exact contrapositive `ε–N₀` formulation of `ex_3^{lin}(n, wicket) = o(n²)`. | `TauCeti.UniformHypergraph`, `wicketHypergraph`, `TriadicRegularity`, `TriadicCounting`, `TriadicRemoval`. | Proved from first principles with zero megatheorems; non-degenerate `ε > 0` matches `o(n²)` definition identically. | FAITHFUL |
| Proposition 2.2 (`[KS04]`, `main.tex:369-371`) | `prop_ks04_linear_vacuous` (`ExtremalBounds.lean`) | Source: `3`-uniform linear hypergraph with `m > C(n, 3) - C(⌊n/2⌋, 3) - C(⌈n/2⌉, 3)`. Lean: any `3`-uniform linear hypergraph on `Fin n`. | Source: contains Fano plane. Lean: proves `#H.edges ≤ C(n, 3) - C(⌊n/2⌋, 3) - C(⌈n/2⌉, 3)` for all `n`, showing the linear-hypergraph hypothesis is vacuous. | `TauCeti.UniformHypergraph`, `UniformHypergraph.IsLinear`, `Nat.choose`. | Explicitly documents why `[KS04]`'s non-linear Turan threshold is never exceeded by linear hypergraphs (`## Formalization Notes`). | SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes) |
| Proposition 2.3 (`[FR13]`, `main.tex:373-375`) | `prop_grid_turan_linear_vacuous` (`ExtremalBounds.lean`) | Source: `k`-uniform linear hypergraph with `m > n(n - 1) / (k(k - 1))`. Lean: any `k`-uniform linear hypergraph (`k ≥ 2`) on `Fin n`. | Source: contains `k × k`-grid. Lean: proves `#H.edges ≤ n(n - 1) / (k(k - 1))`, showing the strict linear threshold is vacuous. | `TauCeti.UniformHypergraph`, `UniformHypergraph.IsLinear`. | Exact Steiner pair-packing proof; logged in `## Formalization Notes`. | SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes) |
| Proposition 2.4 (`main.tex:439-442`) | `prop_special_case1` (`LinearStretch.lean`), `solveDepth1Monotone_avoids` (`Reductions.lean`) | Source: monotone `D = D₁ ∘ D̂₁` with depth-`1` top layer `D₁ : {0, 1}^{m₁} → {0, 1}^m`, `m > m₁`. Lean: `D₁ : Depth1MonotoneCircuit`, `D₁.numInputs = m₁`, any `Dhat : (Fin n → Bool) → (Fin m₁ → Bool)`, `m₁ < D₁.gates.length`. | Source: deterministic `FP` algorithm finding string outside `Range(D)`. Lean: `ComputableInPolyTime solveDepth1Monotone` + `∀ x, D₁.eval (Dhat x) ≠ solveDepth1Monotone D₁`. | `Depth1MonotoneCircuit`, `encDepth1Monotone`, `solveDepth1Monotone`, `ComputableInPolyTime`. | Works for arbitrary `Dhat`; zero extra hypotheses; witnessed at `m₁ = 2, m = 3` by `witness_special_case1`. | FAITHFUL |
| Proposition 2.5 (`main.tex:456-459`) | `prop_special_case2` (`Depth2AvoidPolyTime.lean`) | Source: depth-`2` monotone circuit with `m > m₂^{ω(√(m₂ log s))}`. Lean: `Depth2MonotoneCircuit` with explicit Klivans–Servedio threshold `2 * ptfMonomialCount m₂ (cnfPtfDegreeBound m₂ (max 1 s)) < m`. | Source: `FP^NP` algorithm. Lean: proves BOTH deterministic `FP` (`ComputableInPolyTime solveDepth2Monotone`) AND `FP^NP` (`ComputableInPolyTimeWithOracle`). | `Depth2MonotoneCircuit`, `ptfMonomialCount`, `cnfPtfDegreeBound`, `solveDepth2Monotone`, `Cslib.Complexity.NP`. | Strictly strengthens `FP^NP` to `FP` while exporting the exact `FP^NP` conclusion too; witnessed at `m₂ = 2, m = 9` by `witness_special_case2`. | GENERALIZES |
| Claim 3.1 (`main.tex:490-492`) | `clm_equivalence` (`Defs.lean`) | Source: circuit `C`, output string `y`, hypergraph `H_C`, labelling `φ`. Lean: any `Circuit σ n m`, `Interpretation σ Bool`, `φ` agreeing with `c.eval`, `y : Fin m → Bool`. | Source: `y ∈ Range(C) ↔ Δ(y)` is a valid `φ`-coloring. Lean: exact `↔` equivalence. | `Circuit`, `circuitHypergraph`, `IsPhiColoring`. | Exact binder correspondence; totalizations guarded; used directly by `not_isPhiColoring_subcircuit_avoidsRange`. | FAITHFUL |
| Proposition 3.2 (`main.tex:503-506`) | `prop_nc02_alternate_proof` (`NC02Avoid.lean`) | Source: `NC⁰₂` circuit with `m > n`. Lean: `c : MultiBooleanCircuit`, `c.1 < c.2.1 ∧ IsNC0 2 c.2.2`. | Source: deterministic `FP` algorithm. Lean: `SolvesAvoidOn` via `solveNC02Avoid` (`ComputableInPolyTime`, `solveNC02Avoid_avoids`). | `MultiBooleanCircuit`, `IsNC0`, `SolvesAvoidOn`, `solveNC02Avoid`. | Exact source statement; handles constant/1-variable/2-variable gates and forcing cycles; witnessed at `n = 2, m = 5` by `witness_nc02_and_mon_redn`. | FAITHFUL |
| Proposition 3.3 (`[ZBW24]`, `main.tex:555-557`) | `prop_crown_bound`, `prop_crown_bound_nat`, `disproof_prop_crown_bound_k2` (`ExtremalBounds.lean`) | Source: `k`-uniform linear `H`, `m > k(k - 2)(n - s) / (k - 1)`. Lean: adds sharp `3 ≤ k` (with public counterexample at `k = 2`). | Source: `H` contains a `k`-crown or `C*`. Lean: `Nonempty (KCrown H) ∨ Nonempty (CrownStar H)` (and integer `Nonempty (KCrown H)`). | `TauCeti.UniformHypergraph`, `KCrown`, `CrownStar`, `crownHighDegVertices`. | `k = 2` refuted by `disproof_prop_crown_bound_k2`; proved unconditionally for `k ≥ 3`; witnessed at `k = 3, n = 13, m = 25` by `witness_warmup2_andOr`. | SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes) |
| Proposition 3.4 (Warm-up 2 `{And_k, Or_k}`, `main.tex:559-561`) | `prop_warmup2_andOr_avoid` (`PatternAvoidPolyTime.lean`), `disproof_warmup2_or_coloring_formula` (`ExtremalBounds.lean`) | Source: linear `{And_k, Or_k}` circuit with `m > k(k - 2)(n - s) / (k - 1)`. Lean: `3 ≤ k`, `IsAndOrK k c.2.2`, `SharesAtMostInputs 1 c.2.2`, integer crown threshold. | Source: deterministic `FP` algorithm. Lean: `SolvesAvoidOn` via `solveWarmup2AndOr k` (`ComputableInPolyTime`). | `IsAndOrK`, `SharesAtMostInputs`, `crownHighDegVertices`, `solveWarmup2AndOr`. | Refutes printed `Or`-gate coloring formula (`disproof_warmup2_or_coloring_formula`), repairs coloring, and proves `FP` solver; witnessed by `witness_warmup2_andOr`. | SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes) |
| Definition 3.5 (`Maj`-coloring, `main.tex:581-583`) | `IsMajColoring` (`Defs.lean`) | Source: `k`-uniform hypergraph `H`, edge coloring `Γ : E → {R, B}`. Lean: `UniformHypergraph k V`, `Γ : Finset V → Bool`. | Source: exists vertex `2`-coloring `π` inducing `Γ(e) = Maj(π|_e)` on every `e ∈ E`. Lean: `∃ π : V → Bool, ∀ e ∈ H.edges, BitString.strictMajorityOn e π = Γ e`. | `TauCeti.UniformHypergraph`, `CslibFrontier.Foundations.Data.BitString.strictMajorityOn`. | Canonical `strictMajorityOn`; non-vacuous across all coloring lemmas. | FAITHFUL |
| Corollary 3.6 (`main.tex:587-589`) | `maj_coloring_to_avoid` (`Defs.lean`) | Source: `Maj_k` circuit `C`, sub-hypergraph `H ⊆ H_C`, non-`Maj`-coloring `Γ`. Lean: `IsMajK k c`, `H.IsEmbed (circuitHypergraph c) φ`, `¬IsMajColoring H Γ`, `y` agreeing on `H`. | Source: `y ∉ Range(C)`. Lean: `AvoidsRange c Monotone.interpretation y`. | `IsMajK`, `circuitHypergraph`, `IsMajColoring`, `AvoidsRange`. | Exact specialization of `not_isPhiColoring_subcircuit_avoidsRange`; used by `cor_majcoloring` and `thm_oneinter_k_of_grid_embed`. | FAITHFUL |
| Lemma 3.7 (`main.tex:596-598`) | `wicket_not_maj_colorable`, `exists_not_isMajColoring_wicket` (`HypergraphColorings.lean`) | Source: wicket hypergraph `H`. Lean: canonical `wicketHypergraph` (`Fin 3 × Fin 3`, `5` edges, linear). | Source: exists edge coloring `Γ` not a `Maj`-coloring. Lean: explicit `wicketColoring` + `¬IsMajColoring wicketHypergraph wicketColoring`. | `wicketHypergraph`, `wicketColoring`, `IsMajColoring`. | Exact 9-vertex, 5-edge linear wicket; verified directly with zero extra assumptions. | FAITHFUL |
| Corollary 3.8 (`main.tex:613-616`) | `cor_majcoloring` (`PatternAvoidPolyTime.lean`) | Source: `1-Inter_3` circuit with `m = Ω(n²)` (and `m > n`). Lean: `ε > 0`, `c.1 < c.2.1 ∧ IsOneIntersectMaj 3 c.2.2 ∧ ε * c.1^2 ≤ c.2.1`. | Source: `FP` (and `FP^NP`) algorithm. Lean: deterministic `FP` `SolvesAvoidOn` via `solveOneInter3Wicket N₀` (`ComputableInPolyTime`). | `IsOneIntersectMaj`, `thm_wicket`, `wicketColoring`, `solveOneInter3Wicket`, `SolvesAvoidOn`. | Uses `thm_wicket` + brute force below `N₀(ε)` + constant-arity `5`-tuple search; witnessed at `ε = 1/10, n = 9, m = 12` by `witness_sts9_maj3`. | FAITHFUL |
| Definition 3.9 (`k`-cage, `main.tex:635-637`) | `cageHypergraph` (`Defs.lean`) | Source: `k`-uniform linear hypergraph with `E = E₁ ∪ E₂` (`k` radial edges sharing apex + `k - 1` transversal edges). Lean: `cageHypergraph k hk` on `CageVertex k`. | Source: explicit `k`-cage carrier. Lean: verified `UniformHypergraph k (CageVertex k)` with `card_cageRadialEdge`, `card_cageRowEdge`. | `TauCeti.UniformHypergraph`, `CageVertex`, `cageRadialEdge`, `cageRowEdge`. | Exact `(k² - k + 1)`-vertex, `(2k - 1)`-edge `k`-cage construction. | FAITHFUL |
| Lemma 3.10 (`main.tex:689-692`) | `cage_not_maj_colorable` (`HypergraphColorings.lean`) | Source: `k`-cage (`k ≥ 2`). Lean: `{k : ℕ} (hk : 2 ≤ k)` on `cageHypergraph k`. | Source: exists edge coloring not a `Maj`-coloring. Lean: `¬IsMajColoring (cageHypergraph k _) (cageColoring k)`. | `cageHypergraph`, `cageColoring`, `IsMajColoring`. | Proved for every `k ≥ 2` without parity restriction; zero smuggled assumptions. | FAITHFUL |
| Definition 3.11 (weak Fano plane, `main.tex:713-715`) | `weakFanoHypergraph` (`Defs.lean`) | Source: `3`-uniform linear hypergraph isomorphic to Fano plane minus one edge (`7` vertices, `6` edges). Lean: `weakFanoHypergraph` on `Fin 7` with `isLinear_weakFanoHypergraph`, `card_edges_weakFanoHypergraph`. | Source: 7-vertex, 6-edge linear 3-uniform hypergraph. Lean: exact `UniformHypergraph 3 (Fin 7)`. | `TauCeti.UniformHypergraph`. | Verified linear and 6-edged (`isLinear_weakFanoHypergraph`). | FAITHFUL |
| Lemma 3.12 (`main.tex:741-744`) | `weakFano_not_maj_colorable` (`HypergraphColorings.lean`) | Source: weak Fano plane hypergraph `H`. Lean: `weakFanoHypergraph`. | Source: exists edge coloring not a `Maj`-coloring. Lean: explicit `Γ` + `¬IsMajColoring weakFanoHypergraph Γ`. | `weakFanoHypergraph`, `IsMajColoring`. | Direct proof on exact 7-vertex, 6-edge carrier. | FAITHFUL |
| Definition 3.13 (`(k, ℓ)`-odd butterfly, `main.tex:763-765`) | `OddButterfly` (`Defs.lean`) | Source: two edge-disjoint odd Berge cycles of lengths `k, ℓ` sharing a single spine vertex `u_1 = v_1`. Lean: `@[ext]` structure `OddButterfly H k ℓ` encoding both odd cycles and shared vertex. | Source: `(k, ℓ)`-odd butterfly sub-hypergraph. Lean: genuine carrier over any `UniformHypergraph 3 V`. | `TauCeti.UniformHypergraph`, `Odd`. | Non-degenerate linear `(3, 3)` witness on `Fin 11` (`witness_oddButterfly_3_3`). | FAITHFUL |
| Lemma 3.14 (`main.tex:801-804`) | `oddButterfly_not_maj_colorable` (`HypergraphColorings.lean`) | Source: `(k, ℓ)`-odd butterfly `H`. Lean: any `H : UniformHypergraph 3 V`, `B : OddButterfly H k ℓ`. | Source: exists edge coloring not a `Maj`-coloring. Lean: `∃ Γ, ¬IsMajColoring H Γ`. | `OddButterfly`, `IsMajColoring`. | Proved for all odd `k, ℓ ≥ 1` via Claim 3.15; witnessed by `witness_oddButterfly_3_3`. | FAITHFUL |
| Claim 3.15 (`main.tex:816-818`) | `strictMajorityOn_three_forcing` (`HypergraphColorings.lean`) | Source: `Maj`-coloring `Γ` alternating on an odd cycle forces monochromatic/alternating spine vertices. Lean: exact vertex-color propagation around cycle edges. | Source: alternating edge colors along an odd cycle force opposite endpoint colors on consecutive spine vertices. Lean: exact implication proved and applied in `oddButterfly_not_maj_colorable` and `oddKite_not_maj_colorable`. | `IsMajColoring`, `BitString.strictMajorityOn`. | Wired directly into `oddButterfly_not_maj_colorable` and `oddKite_not_maj_colorable`. | FAITHFUL |
| Definition 3.16 (`(k, ℓ)`-odd kite, `main.tex:830-832`) | `OddKite` (`Defs.lean`) | Source: two odd cycles sharing closing edge `{u₀, u₁, u_k}` plus chord edge `{u₀, u_i, v_j}` with `i ≡ j (mod 2)`. Lean: structure `OddKite H k ℓ` encoding all vertices, edges, distinctness, and parity condition. | Source: `(k, ℓ)`-odd kite carrier. Lean: genuine carrier over any `UniformHypergraph 3 V`. | `TauCeti.UniformHypergraph`, `Odd`. | Non-degenerate linear `(3, 3)` witness on `Fin 9` (`witness_oddKite_3_3`). | FAITHFUL |
| Lemma 3.17 (`main.tex:862-864`) | `oddKite_not_maj_colorable` (`HypergraphColorings.lean`) | Source: `(k, ℓ)`-odd kite `H`. Lean: any `H : UniformHypergraph 3 V`, `K : OddKite H k ℓ`. | Source: exists edge coloring not a `Maj`-coloring. Lean: `∃ Γ, ¬IsMajColoring H Γ`. | `OddKite`, `IsMajColoring`. | Proved for all odd `k, ℓ ≥ 3`; witnessed by `witness_oddKite_3_3`. | FAITHFUL |
| Lemma 3.18 (`main.tex:893-895`) | `grid_not_maj_colorable` (`HypergraphColorings.lean`) | Source: `k × k`-grid hypergraph (`k ≥ 2`). Lean: `TauCeti.UniformHypergraph.gridHypergraph k`, `2 ≤ k`. | Source: exists edge coloring not a `Maj`-coloring. Lean: `¬IsMajColoring (gridHypergraph k) (gridColoring k)` (rows `false`, cols `true`). | `TauCeti.UniformHypergraph.gridHypergraph`, `gridColoring`, `IsMajColoring`. | Reuses canonical `TauCeti.UniformHypergraph.gridHypergraph`; double-counting proof works for all `k ≥ 2`. | FAITHFUL |
| Theorem 3.19 (`main.tex:913-915`) | `thm_oneinter_k_vacuous` (`ExtremalBounds.lean`), `thm_oneinter_k_of_grid_embed` (`PatternAvoidPolyTime.lean`) | Source: `1-Inter_k` circuit with `m > n(n - 1) / (k(k - 1))`. Lean: literal statement proved vacuous for `k ≥ 2`; non-vacuous companion assumes `gridHypergraph k` embedding. | Source: deterministic `FP` algorithm. Lean: both vacuous literal theorem and non-vacuous `FP` grid-embedding solver `solveOneInterKGrid k`. | `IsOneIntersectMaj`, `gridHypergraph`, `solveOneInterKGrid`, `SolvesAvoidOn`. | Vacuity proved via Steiner bound; non-vacuous solver witnessed at `k = 3, n = 9, m = 12` by `witness_sts9_maj3`. | SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes) |
| Theorem 4.1 (`main.tex:923-925`) | `thm_mon_to_maj`, `thm_mon_to_maj_karp` (`MonToMajReduction.lean`) | Source: `Mon-NC⁰₃-Avoid` instance (`m > n`), `Maj₃-Avoid` solver. Lean: explicit Karp/Levin reduction `(reduceMonToMaj, liftMonFromMaj)` in `FP` + Cook reduction `SolvesAvoidOn (Maj₃) → SolvesAvoidOn (Mon-NC⁰₃)`. | Source: polynomial-time reduction preserving `m > n`. Lean: `c'.1 ≤ c.1 ∧ c'.2.1 ≤ c.2.1 ∧ c'.1 < c'.2.1 ∧ IsMajK 3 c'.2.2` + `FP` lifting. | `MultiMonotoneCircuit`, `IsMonNC0`, `IsMajK`, `buildMaj3Circuit`, `reduceMonToMaj`, `liftMonFromMaj`. | Explicit 5-gate-per-output `Maj₃` synthesis via `Circuit.ofCode`; witnessed by `witness_sts9_maj3`. | FAITHFUL |
| Lemma 4.2 (`main.tex:957-959`) | `obs_cluster_linear`, `obs_cluster_quadratic` (`Reductions.lean`) | Source: circuit `C : {0, 1}^n → {0, 1}^m` with `m > n` (and quadratic variant `m > α n²`). Lean: any `Circuit σ n m` with `n < m` (and `α * n² < m`). | Source: exists connected component of `H_C` with more edges than vertices (resp. `> α |V_i|²`). Lean: exact connected-component existential over the support primal graph. | `Circuit`, `SimpleGraph.ConnectedComponent`. | Both linear and quadratic cluster lemmas proved without extra hypotheses. | FAITHFUL |
| Lemma 4.3 (`main.tex:970-973`) | `thm_2_inter`, `reduceTwoInterToOneInter_spec` (`LinearStretch.lean`) | Source: `2-Inter₃-Avoid` instance (`m > n`), `1-Inter₃-Avoid` solver. Lean: explicit `FP` Karp/Levin reduction `reduceTwoInterToOneInter` + Cook reduction `SolvesAvoidOn (1-Inter₃) → SolvesAvoidOn (2-Inter₃)`. | Source: polynomial-time reduction from `2-Inter₃-Avoid` to `1-Inter₃-Avoid`. Lean: `SolvesAvoidOn` implication + `reduceTwoInterToOneInter_spec`. | `IsTwoIntersectMaj`, `IsOneIntersectMaj`, `reduceTwoInterToOneInter`, `SolvesAvoidOn`. | Resolves the `L1000` proof-step issue (`## Formalization Notes`); strictly inhabited outside `1-Inter₃` by `witness_twoInter_strict`. | FAITHFUL |
| Claim 4.4 (`main.tex:979-982`) | `claim_2_inter` (`LinearStretchCore.lean`) | Source: `Maj₃` gate `g` on `{z₁, z₂, y}` with `z₁, z₂ ∈ I(𝒪)`, `y ∉ I(𝒪)`, at most one alive variable in `𝒪`. Lean: `ValidVarMap n varMap`, fresh root `y`, at most one other active root, `z₁, z₂` not mapped to `y`. | Source: exists output setting `b_g` making `g` unsatisfiable or keeping at most one alive variable. Lean: exact `∃ bg varMap'`, valid, either refuting `Maj₃ = bg` or maintaining `AtMostOneAlive n varMap'`. | `ValidVarMap`, `VarMapSatisfied`, `AtMostOneAlive`, `evalTT3`, `maj3TT`. | Covers all constant/same-root/opposite-polarity cases; witnessed at `n = 4` by `witness_claim_2_inter`. | FAITHFUL |
| Lemma 5.1 (`main.tex:1061-1063`) | `chiCycle_not_maj_colorable` (`HypergraphColorings.lean`) | Source: strict `χ_{2ℓ}`-cycle `H`. Lean: `H : UniformHypergraph 3 V`, `C : ChiCycle H ℓ`. | Source: exists edge coloring not a `Maj`-coloring. Lean: `∃ Γ, ¬IsMajColoring H Γ`. | `ChiCycle`, `IsMajColoring`. | Exact strict `χ`-cycle theorem; witnessed on linear `χ₆` (`Fin 11`) by `witness_chiCycle_3`. | FAITHFUL |
| Corollary 5.2 (`main.tex:1076-1078`) | `disproof_cor_loose_chi_cycle_not_maj_colorable` (`HypergraphColorings.lean`) | Source: loose `χ`-cycle `H`. Lean: `looseChiCounterexample : UniformHypergraph 3 (Fin 14)` satisfies `IsLinear` and `Nonempty (LooseChiCycle looseChiCounterexample)`. | Source: claims exists edge coloring not a `Maj`-coloring. Lean: proves `∀ Γ, IsMajColoring looseChiCounterexample Γ` (all `2^8` colorings are valid `Maj`-colorings). | `looseChiCounterexample`, `LooseChiCycle`, `IsMajColoring`. | Public `0-sorry` standard-Lean-axioms disproof satisfying all standing + local hypotheses (`## Formalization Notes`). | SOURCE_REFUTED (disproved by Papers.arxiv_2503_17114.disproof_cor_loose_chi_cycle_not_maj_colorable; logged in README.md ## Formalization Notes) |
| Algorithm 1 (`main.tex:1087-1149`) | Replaced by `solveMonNC03Avoid` (`LinearStretchCore.lean`, `LinearStretchSound.lean`, `LinearStretch.lean`) | Source: `Maj₃` circuit (`m > n`), invokes loose-`χ`-cycle non-`Maj`-coloring subroutine. Lean: loose-`χ`-cycle coloring subroutine omitted (depends on refuted corollary); Main Theorem proved via signed-cycle algorithm `solveMonNC03Avoid`. | Source: outputs `y ∉ Range(C)` in `FP`. Lean: loose-`χ` subroutine omitted; `solveMonNC03Avoid` achieves the full `FP` linear-stretch Main Theorem `thm_improvedmonavoid`. | `solveMonNC03Avoid`, `findZeroMod4Cycle`, `SignedCycles`. | Strictly dependent loose-`χ` subroutine omitted with zero conditional wrappers; Main Theorem itself proved unconditionally (`FAITHFUL`). | DOWNSTREAM_OF_REFUTED (Corollary 5.2 -> Papers.arxiv_2503_17114.disproof_cor_loose_chi_cycle_not_maj_colorable; omitted per README.md) |
| Appendix (`(9, 5)`-hypergraphs, `main.tex:1157-1191`) | `appendixNineFiveHypergraph` (`Defs.lean`), `appendixNineFive_all_maj_colorable` (`HypergraphColorings.lean`) | Source: explicit `(9, 5)` linear `3`-uniform hypergraph drawn in `main.tex:1169-1187`. Lean: `appendixNineFiveHypergraph : UniformHypergraph 3 (Fin 9)` (`isLinear_appendixNineFiveHypergraph`, `card_edges_appendixNineFiveHypergraph = 5`). | Source: every edge `2`-coloring is a `Maj`-coloring. Lean: `∀ Γ, IsMajColoring appendixNineFiveHypergraph Γ`. | `appendixNineFiveHypergraph`, `IsMajColoring`. | All `2^5 = 32` colorings explicitly witnessed via `appendixNineFiveWitness`. | FAITHFUL |
