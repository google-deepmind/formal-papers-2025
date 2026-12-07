# Improved Additive Approximation Algorithms for APSP (`arXiv:2511.04775`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of all definitions, lemmas, corollaries, claims, and theorems in
*"Improved Additive Approximation Algorithms for APSP"* (`arXiv:2511.04775`), proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`s.

## Source & Attribution

- **Title**: *Improved Additive Approximation Algorithms for APSP*
- **Author(s)**: Ce Jin, Yael Kirkpatrick, Michał Stawarz, Virginia Vassilevska Williams
- **Copyright**: Copyright © 2025 Ce Jin, Yael Kirkpatrick, Michał Stawarz, Virginia Vassilevska Williams (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.04775 (`arXiv:2511.04775v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

Every compiled mathematical claim in `main.tex` is formalized in
`namespace Papers.arxiv_2511_04775` and re-exported by `Papers.arxiv_2511_04775`:

- **Theorem 1.1** (`thm_mainplus2`, `thm_mainplus2_general`, `thm_mainplus2_square_omega`):
  randomized $+2$-approximate APSP in general 5-term rectangular matrix multiplication time, in
  square-MM time $O(n^{2 + (\omega - 1)/(\omega + 3) + \varepsilon})$ (beating $\omega$ iff
  $\omega > \sqrt{5}$ and tending to $2.2$ as $\omega \to 2$), and unconditionally in
  $O(n^{2.22548})$ worst-case time with success probability $\ge 1 - (n + 1)^{-c}$.
- **Theorem 1.2** (`thm_mainplus2k`, `exists_unique_plus2k_exponent`): deterministic
  $+2k$-approximate APSP for every $k \ge 2$ and $\varepsilon > 0$ in
  $O(n^{2 + x / (k + 1) + \varepsilon})$ time, where $x \in (0, 1)$ is the unique solution to
  $1 + x = \omega(1 - \frac{k - 1}{k + 1} x, 1 - x, \frac{k}{k + 1} x)$.
- **Corollary 3.2** (`cor_warmup`, `cor_warmup_general`, `cor_warmup_square_omega`): deterministic
  warm-up $+2$-approximate APSP in general rectangular time, in square-MM time
  $O(n^{2 + 1 / (6 - \omega) + \varepsilon})$, and unconditionally in $O(n^{2.2548})$ time.
- **Unconditional rectangular matrix multiplication bounds**: instead of assuming published
  rectangular matrix multiplication exponents as axioms, `RectMatMulASI.lean`,
  `CoppersmithWinograd.lean`, `CoppersmithWinogradLaser.lean`, and `CoppersmithWinogradBounds.lean`
  prove the required rectangular exponent bounds (`rectOmega ℂ 1 0.491 0.2545 < 1.509`,
  `rectOmega ℂ 1 0.5492 1 < 2.0729`, and `rectOmega ℂ 0.2254 0.3967 0.2254 < 0.6762`) directly
  from the Coppersmith–Winograd laser method and rectangular Schönhage asymptotic sum inequality
  under standard Lean axioms.

## Source-to-Lean Mapping

All 17 compiled definitions, lemmas, corollaries, claims, and theorems in `main.tex` are covered:

| Source Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2511_04775.*`) | Module |
| :--- | :--- | :--- |
| Theorem 1.1 (`thm:mainplus2`, L206, L647–700) | `thm_mainplus2`, `thm_mainplus2_general`, `thm_mainplus2_square_omega`, `square_omega_lt_omega_iff_gt_sqrt_five`, `tendsto_square_omega_two` | `PlusTwoMain` |
| Theorem 1.2 (`thm:mainplus2k`, L216, L792–813) | `thm_mainplus2k`, `exists_unique_plus2k_exponent` | `PlusTwoK`, `RectMatMul` |
| Lemma 2.1 (`lem:sparse`, L311–315) | `lem_sparse` | `SparseAPSP` |
| Corollary 2.2 (`cor:sparse`, L319–322) | `cor_sparse` | `SparseAPSP` |
| Lemma 2.3 (`lem:dethittingset`, L326–330) | `lem_dethittingset`, `detHittingSetOnAdj_spec` | `GraphTools` |
| Definition 2.4 (`min-plus`, L336–338) | `minPlusMulTop`, `minPlusMulInt` | `Defs` |
| Lemma 2.5 (`lem:fastminplus`, L342–344) | `lem_fastminplus` | `MinPlus` |
| Lemma 2.6 (`lem:decomp`, L353–369) | `lem_decomp`, `clusterDecompOnAdj_spec` | `GraphTools` |
| Lemma 2.7 (`lem:minplus`, L374–391) | `lem_minplus` | `MinPlus` |
| Lemma 3.1 (`lem:new`, L403–409, L440–465) | `lem_new` | `PlusTwoWarmup` |
| Corollary 3.2 (`cor:warmup`, L415–433) | `cor_warmup`, `cor_warmup_general`, `cor_warmup_square_omega` | `PlusTwoWarmup` |
| Lemma 3.3 (`lem:extendtoall`, L466–495) | `lem_extendtoall`, `lem_extendtoall_on_adj` | `PlusTwoCommon` |
| Lemma 3.4 (`lem:minplusgroups`, L508–618) | `lem_minplusgroups` | `MinPlusGroups` |
| Lemma 3.5 (`lem:newnew`, L622–643) | `lem_newnew` | `PlusTwoMainBase` |
| Lemma 4.1 (`lem:newgeneral`, L713–720) | `lem_newgeneral`, `lem_newgeneral_lowDeg` | `PlusTwoWarmup` |
| Lemma 4.2 (`lem:generalizetok`, L724–766) | `lem_generalizetok`, `lem_generalizetok_atLeastDeg`, `lem_generalizetok_on_adj` | `PlusTwoK` |
| Claim 4.3 (`claim`, L745–764) | `claim_generalizetok` | `PlusTwoK` |

## Operational Model & Conventions

- **Query and cost model (`Defs.lean`)**: Deterministic algorithms are modeled as
  `Cslib.Algorithms.Lean.Query.FreeM` programs (`GraphProg n α` and `MatrixProg n₁ n₂ n₃ α`)
  emitting explicit typed operations (`GraphOp`: degree queries, adjacency-list queries, Dijkstra
  searches evaluated via `Cslib.Algorithms.Dijkstra.Instance.dist`, rectangular complex matrix
  multiplications charged at `rectMatMulSize ℂ`, and explicit work charges; `MatrixOp`: entry
  reads, rectangular complex matrix multiplications, and explicit work charges). Randomized
  algorithms (`RandGraphProg`, `RandMatrixProg`) are `PMF` distributions over deterministic
  programs, with worst-case cost proved for every program in the `PMF` support.
- **Rectangular matrix multiplication (`Defs.lean`, `RectMatMul.lean`)**: `rectMatMulSize K n₁ n₂ n₃`
  is the minimum arithmetic circuit size (over `CslibFrontier`'s `ArithCircuit`) computing the
  `n₁ × n₂` by `n₂ × n₃` matrix product over `K`, and `rectOmega K γ₁ γ₂ γ₃` is the infimum of
  admissible exponents `c` such that `rectMatMulSize K ⌈n^γ₁⌉ ⌈n^γ₂⌉ ⌈n^γ₃⌉ ≤ C * n^c` for all
  `n ≥ 1`. `rectOmega_one_one_one` connects `rectOmega K 1 1 1` directly to
  `CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.omega K`.
- **Disconnected graphs and `ℕ∞` distances**: Graph distances are valued in `ℕ∞` via Mathlib's
  `SimpleGraph.edist` (`⊤` for unreachable pairs). Integer distance encodings (`edistToInt`) map
  unreachable pairs to the sentinel `3 * n` and decode entries `≥ n` back to `⊤` (`intToEdist`),
  preserving triangle inequalities and bounded-difference bounds on both connected and disconnected
  graphs.
- **Lemma 4.2 maximum-degree convention**: In `main.tex:733`, the proof of Lemma 4.2 invokes the
  standing convention that the input graph has maximum degree at most `2 * D`. We formalize both
  `lem_generalizetok_atLeastDeg` (for `distAtLeastDeg G D` on arbitrary graphs with zero
  maximum-degree hypothesis) and `lem_generalizetok` (for `distDegRange G D` under
  `∀ x, G.degree x ≤ 2 * D`, where `distAtLeastDeg G D = distDegRange G D`). Theorem 1.2
  (`thm_mainplus2k`) works for all unweighted undirected graphs with no maximum-degree restriction
  by operating on `lowDegGraph G (2 * D)`.
- **Asymptotic $+\varepsilon$ in Theorem 1.2**: Following `main.tex:332` (which defines
  $\omega(\gamma_1, \gamma_2, \gamma_3)$ with a $+\varepsilon$ slack) and `main.tex:812`
  ($\widetilde{O}(n^{2 + x / (k + 1)})$), `thm_mainplus2k` establishes the exact bound
  $O(n^{2 + x / (k + 1) + \varepsilon})$ for every $\varepsilon > 0$.
- **Concrete non-degenerate witnesses (`Witnesses.lean`)**: `witness_graph_theorems` and
  `witness_matrix_theorems` jointly inhabit the main theorems and predicates on a non-regular,
  non-complete 6-vertex mixed-degree graph (`witnessGraph6`, degrees `4, 2, 3, 1, 1, 1`) and
  non-zero, non-constant `4 × 3` and `3 × 4` group-bounded-difference integer matrices.

## Upstream Library Reuse

- **`Cslib`**: `Cslib.Algorithms.Lean.Query.FreeM`, `Cslib.Probability.PMF` (`PMF.uniformOfFinset`).
- **`CslibFrontier`**: `CslibFrontier.Algorithms.Dijkstra.Defs`,
  `CslibFrontier.Computability.Circuit.Arithmetic{,.MatrixMultiplication.Exponent,.Synthesis}`,
  `CslibFrontier.Computability.Circuit.{FanIn,Inputization,Synthesis}`,
  `CslibFrontier.Foundations.Algebra.Tropical`,
  `CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds`,
  `CslibFrontier.Foundations.Combinatorics.SimpleGraph.Metric`,
  `CslibFrontier.Foundations.LinearAlgebra.Tensor.{Basic,Degeneration,Round}`,
  `CslibFrontier.Foundations.NumberTheory.{PrimeCollision,PrimeWindow}`,
  `CslibFrontier.Tactic.LinarithCast`.
- **`Mathlib`**: `SimpleGraph` and metric (`SimpleGraph.edist`, `SimpleGraph.Walk`), `Matrix`,
  `PMF`, `Behrend` (Salem–Spencer sets in the Coppersmith–Winograd laser method), `Real.rpow`,
  and `IntermediateValue`.
