# `arxiv-2508.09918`: Detectability via Observability in a Nonuniform Framework

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record five mathematical statement discrepancies identified while formalizing the compiled LaTeX source (`SCL-detectability.tex`, `arXiv:2508.09918v1`, submitted 2025-08-13) of Ignacio Huerta and Pablo Monzón, *Detectability via observability in a nonuniform framework: dual relationship with controllability and stabilizability*. Every discrepancy below is accompanied by a compiling counterexample on locally bounded measurable linear time-varying systems in `Papers/arxiv_2508_09918/ErrataCounterexamples.lean`.

---

### 1. Pointwise vs. Uniform Window Threshold `σ₀(t)` in NUCC and NUCO

- **Source location (`arXiv:2508.09918v1`)**: Definition 5 (Eqs. (2.8)–(2.9), L592–608), Definition 6 (Eqs. (2.11)–(2.12), L637–653), Definition 8 (Eqs. (3.14)–(3.15), L913–926), Lemma 1 (with Eq. (2.10), L613–620), Theorem 1 (L629–633), Theorem 2 (L657–661), Theorem 6 (L954–962), Theorem 7 (L1040–1043), and Theorem 9 (L1839–1842).
- **Note**: Definitions 5, 6, and 8 quantify the Gramian window threshold pointwise in `t` ("for any `t ∈ J`, there exists `σ₀(t) > 0` such that for every `σ ≥ σ₀(t)`..."), without requiring `σ₀(t)` to be bounded (equivalently constant) on `J`. When `σ₀(t)` is allowed to grow with `|t|`, the literal statements of Lemma 1, Theorems 1, 2, 6, 7, and 9 do not hold (note that Theorem 5 for the adjoint system *does* remain valid even with pointwise `σ₀(t)`):
  - **Counterexample 1a** (`erratum_1a_pointwise_nucc_not_nonuniformKalman`): The smooth scalar system `A(t) = 4 t³`, `B(t) = exp(t⁴)` has `Φ_A(t, s) = exp(t⁴ - s⁴)`, `W(t, t + σ) = σ exp(2 t⁴)`, and `K(t, t + σ) = σ exp(2 (t + σ)⁴)`. With `μ₀ = μ₁ = μ̃₀ = μ̃₁ = 0`, `α₀(σ) = β₀(σ) = σ`, `α₁(σ) = σ exp(2 σ⁴)`, `β₁(σ) = σ exp(32 σ⁴)`, and `σ₀(t) = |t| + 1`, the system satisfies pointwise NUCC on both `ℝ` and `[0, +∞)`, yet `Φ_A(τ + 1, τ) = exp(4 τ³ + 6 τ² + 4 τ + 1)` violates the nonuniform Kalman condition (Eq. (2.10)), giving a counterexample to Lemma 1, Theorem 1, Theorem 2 (and via adjoint duality, Theorem 7) under pointwise `σ₀(t)`.
  - **Counterexample 1b** (`erratum_1b_pointwise_nuco_dual_not_controllable`): The globally bounded scalar system `A(t) = 0`, `C(t) = 1_{(0, +∞)}(t)` satisfies pointwise NUCO on `ℝ` with `σ₀(t) = 2 |t| + 1` (`σ / 2 ≤ M(t, t + σ) = N(t, t + σ) ≤ σ`), yet its dual system `(A_d, B_d) = (0, 1_{(-∞, 0)})` has `W_d(0, σ) = 0` for all `σ > 0` and is not even controllable at `t = 0`, giving a counterexample to Theorem 6 under pointwise `σ₀(t)`.
  - **Counterexample 1c** (`erratum_1c_pointwise_nuco_ubg_not_nued`): The globally bounded scalar system `A(t) = 1`, `C(t) = 1_{⋃_{k ≥ 1} [k!, k! + 1]}(t)` has constant plant (hence UBG and NUBG) and satisfies pointwise NUCO on `ℝ`, yet on every gap `[k! + 1, (k + 1)!]` we have `C ≡ 0` and `Φ_{A - LC}((k + 1)!, k! + 1) = exp(k · k! - 1)` for every observer gain `L`, so the system is not NUED, giving a counterexample to Theorem 9 under pointwise `σ₀(t)`.
- **Formalized statement**: Replacing the pointwise threshold `∀ t ∈ J, ∃ σ₀(t) > 0` by a uniform threshold `∃ σ₀ > 0, ∀ t ∈ J` (`IsNUCCOn`, `IsNUCOOn` in `NonuniformObservability.lean`; also noted in Example 1, L1253) restores Lemma 1, Theorems 1, 2, 5, 6, 7, and Theorems 9 and 10 (see also Item 4 below). Both the uniform-threshold definitions (`IsNUCCOn`, `IsNUCOOn`) and the literal pointwise definitions (`IsPointwiseNUCCOn`, `IsPointwiseNUCOOn`) are formalized.

---

### 2. Forward vs. Backward Windows in Half-Line Duality

- **Source location (`arXiv:2508.09918v1`)**: Remark 5 (L1028–1031), Example 2 (L1278–1285), and Example 3 (L1304–1311).
- **Note**: Theorem 3 (Eqs. (3.8)–(3.9), L725–741) gives the exact identities `M(t, t + σ) = K_d(-t - σ, -t)` and `N(t, t + σ) = W_d(-t - σ, -t)`. When `t` ranges over a positive half-line `[c, +∞)` and `σ > 0`, the time-reversed interval `[-t - σ, -t]` is a *backward* window `[u - σ, u]` with right endpoint `u = -t ∈ (-∞, -c]`, rather than a forward window `[u, u + σ]` (which exits `(-∞, -c]` for `u` near `-c`).
  - **Counterexample** (`erratum_2_halfline_dual_not_forward_nucc`): The scalar system `A(t) = 0`, `C(t) = 1_{[0, +∞)}(t)` is both UCO and NUCO on `[0, +∞)`, whereas its dual `(0, 1_{(-∞, 0]})` satisfies `W_d(0, σ) = 0` for all `σ > 0`, so it is not forward-controllable (hence not forward-NUCC) on `(-∞, 0]`; it is instead *backward*-NUCC on `(-∞, 0]`.
- **Formalized statement**: On `J = ℝ`, uniform-threshold forward NUCO/NUCC and dual NUCC/NUCO coincide via `u = -t - σ` (`theorem_6_dual_nuco_iff_nucc`, `figure_1_nuco_nucc_square`). On half-lines `J = [c, +∞)`, Remark 5 and the negative-half-line systems of Examples 2 and 3 are formalized using the backward-window predicates `IsBackwardNUCCOn` / `IsBackwardNUCOOn` on `(-∞, -c]` (`theorem_6_dual_halfline_iff_backward`, `figure_1_halfline_square`, `example_2_backward_nuco_neg`, `example_3_dual_neg`).

---

### 3. Missing Strict Stability Condition `δ < β` in NUES Duality (Theorem 8)

- **Source location (`arXiv:2508.09918v1`)**: Definition 11 (with Eq. (5.2), L1744–1750), Remark 9 (L1752–1754), Definition 12 (with Eq. (5.3), L1756–1762), and Theorem 8 (L1785–1833).
- **Note**: Definition 11 allows arbitrary nonuniformity `δ ≥ 0` (Remark 9 explicitly notes that the condition `δ ∈ [0, β)` from [HMR, Def. 15 ii)] is dropped). In the proof of Theorem 8 (L1801, L1810, L1819, L1829), the triangle inequality is applied with a sign reversal: `exp(δ |t|) ≤ exp(-δ (s - t)) exp(δ |s|)` for `t ≤ s`, whereas the valid inequality is `|t| ≤ |s| + (s - t)`, giving `exp(δ |t|) ≤ exp(+δ (s - t)) exp(δ |s|)` and decay rate `β - δ` rather than `β + δ`. Consequently, without `δ < β`, none of the equivalences in Theorem 8 hold.
  - **Counterexample** (`erratum_3_weak_nues_not_adjoint_or_dual`): The smooth globally bounded scalar system `V(t) = -tanh(t)` has transition matrix `Φ_V(t, s) = cosh(s) / cosh(t)`, which satisfies forward NUES (`IsNUESForwardWith V 2 1 2`, with `β = 1`, `δ = 2`), yet both its adjoint and dual systems equal `\dot{x} = tanh(t) x`, whose transition matrices satisfy `Ψ_a(-R, 0) = Ψ_d(R, 0) = cosh(R) → +∞` as `R → +∞`; thus the adjoint is not backward NUES and the dual is not forward NUES.
- **Formalized statement**: Under the strong nonuniform exponential stability condition `0 ≤ δ < β` (`IsStrongNUESForward`, `IsStrongNUESBackward`), the corrected triangle inequality yields all four duality implications (`theorem_8_forward_to_adjoint_backward`, `theorem_8_adjoint_backward_to_forward`, `theorem_8_forward_to_dual_forward`, `theorem_8_dual_forward_to_forward`) with exact decay rate `β - δ > 0`. In the proof of Theorem 9 (`theorem_9_nuco_implies_nued`), choosing the Riccati shift parameter `ℒ > 2 θ₁ + θ₂` (and `ℒ > 3 θ₁ + 2 θ₂` for strong NUED) ensures `β_d = ℒ - θ₁ > θ₁ + θ₂ = δ_d`, so Theorem 8 applies rigorously to transfer dual stabilizability to detectability.

---

### 4. Riccati Positivity in Theorem 10, Sign Typo in Lemma 4, and Proof-Sketch Gap in Theorem 9

- **Source location (`arXiv:2508.09918v1`)**: Eq. (6.1) (L1851–1857), Theorem 9 (L1839–1842, L2250–2275), Theorem 10 (L1860–1877), and Lemma 4 (with Eq. (6.8), L2080–2088).
- **Discrepancies**:
  1. **Riccati solution positivity (Theorem 10, L1869–1870)**: Theorem 10 refers to "a solution `t ↦ S_ℒ(t)` of the Riccati equation (6.1)" without specifying positive semidefiniteness. An arbitrary solution of (6.1) need not be positive semidefinite and need not yield a stabilizing feedback `F = (1/2) Bᵀ S_ℒ`.
     - **Counterexample** (`erratum_4a_negative_riccati_solution_destabilizes`): For `A(t) = 0`, `B(t) = 1` (which is locally bounded measurable, satisfies `HasNUBGOn`, and satisfies `IsNUCCOn`), and any `ℒ > 0`, the constant negative matrix `S_-(t) = (ℒ - √(ℒ² + 1)) I < 0` solves (6.1) globally, yet `F = (1/2) Bᵀ S_-` produces the strictly unstable closed-loop plant `A - B F = ((√(ℒ² + 1) - ℒ) / 2) I > 0`, which is not forward NUES.
  2. **Sign typo in Lemma 4 (Eq. (6.8), L2085)**: The displayed inequality prints `exp((ℒ/2 - θ₁)(t - s) + (θ₁ + θ₂)|s|)`, omitting the minus sign before `(ℒ/2 - θ₁)(t - s)`. The surrounding text ("shifted control system (6.7) is NUES") and the immediate deduction on L2241–2244 (multiplying by `exp(-(ℒ/2)(t - s))` to obtain `exp(-(ℒ - θ₁)(t - s))`) confirm the intended decaying exponent `-(ℒ/2 - θ₁)(t - s)`.
  3. **Proof-sketch gap regarding NUBG `(H1)` in Theorem 9 (L2263)**: The proof of Theorem 9 invokes Theorem 10 on the dual system `(A_d, B_d)`, whose stated hypotheses include **(H1)** (nonuniform bounded growth on `ℝ`). Even under uniform-threshold NUCO on `ℝ`, the nonuniform Kalman property implied by Lemma 1 / Theorem 7 is strictly weaker than NUBG. However, Theorem 9 itself still holds without assuming `HasNUBGOn`, because the nonuniform Kalman property suffices directly to bound the shifted state-energy Gramian on the fixed NUCO/NUCC horizon `σ₀` (see `lemma_2_shifted_state_energy_bounds_of_kalman` in `Stability.lean`).
     - **Counterexample** (`erratum_4b_nuco_not_nubg`): The smooth scalar system `A(t) = d/dt (√(1 + t²) log(2 + t²))`, `C(t) = 1` satisfies the nonuniform Kalman condition and uniform-threshold NUCO on `ℝ` (`σ₀ = 1`), yet `Φ_A(t, 0) = exp(√(1 + t²) log(2 + t²) - log 2)` grows super-exponentially in `t` and fails NUBG on `ℝ` (while remaining strongly NUED via `L(t) = A(t) + 1`).
- **Formalized statement**:
  - `RiccatiGlobal.lean` constructs the canonical global symmetric positive-semidefinite Carathéodory Riccati solution `globalPosSemidefRiccati A B ℒ` (`isRiccatiSolution_globalPosSemidefRiccati`), and `Detectability.lean` proves both Lemma 4 (with the corrected decaying exponent `-(ℒ/2 - θ₁)(t - s)`) and Theorem 10 both for any global symmetric positive-semidefinite Carathéodory solution (`lemma_4_shifted_stabilization_of_riccati`, `theorem_10_nucc_stabilizability_of_riccati`) and unconditionally via `globalPosSemidefRiccati` (`lemma_4_shifted_stabilization`, `theorem_10_nucc_stabilizability`).
  - Theorem 9 (`theorem_9_nuco_implies_strong_nued`, `theorem_9_nuco_implies_nued`) is proved directly from uniform-threshold `IsNUCOOn A C univ` alone (without requiring `HasNUBGOn A univ`) by combining `theorem_6_dual_nuco_iff_nucc`, `lemma_1_nucc_kalman`, `lemma_2_shifted_state_energy_bounds_of_kalman`, the Ikeda–Riccati stabilization argument, and `theorem_8_dual_very_strong_forward_imp_strong_forward`.

---

### 5. Typographical Discrepancies in Examples 1, 2, 4, and 5

- **Source locations (`arXiv:2508.09918v1`)**:
  - **Example 5 (Section 6.3, L2410–2418)**: For `A(t) = diag(-t², t²)` and `C(t) = (0, 1)`, the text prints `L(t) = (0, -2 h(t))ᵀ` (with `h(t) = t²`) and asserts `A(t) - L(t) C(t) = diag(-h(t), -h(t))`. With the printed negative sign, `A(t) - L(t) C(t) = diag(-t², 3 t²)`, whose transition matrix blows up like `exp(t³)` and is not forward NUES (`erratum_5_example5_printed_observer_unstable`). Using the intended gain `L(t) = (0, 2 t²)ᵀ` yields `A(t) - L(t) C(t) = diag(-t², -t²)`, which is uniformly exponentially stable (hence forward NUES with the paper's constants `K = e³`, `α = μ = 1/3`, as well as covering the omitted `s = 0` case between Cases 2 and 3; proved in `example_5_closed_loop_ues_and_nues` and `example_5_nued_not_nuco`).
  - **Example 4 (L1315)**: Prints the nonlinear ODE `\dot{x} = -x sin(x)` where the intended linear time-varying plant matching the transition matrix `Φ(t, s) = exp(t cos t - s cos s + sin s - sin t)` (L1319) is `\dot{x} = -t sin(t) x` (`example4A` in `Examples.lean`).
  - **Example 1 (L1221–1249)** and **Example 2 (L1272–1276)**: Minor intermediate algebraic slips (`c₀², c₁²` in place of `c₀, c₁` in Example 1's integral bounds; strict `<` at `t = 1` and `t + 1` in place of `t + σ` in Example 2's NUCO check) do not affect the stated conclusions, which are proved with exact constants in `Examples.lean`.

## Source & Attribution

- **Title**: *Detectability via observability in a nonuniform framework: dual relationship with controllability and stabilizability*
- **Author(s)**: Ignacio Huerta, Pablo Monzón
- **Copyright**: Copyright © 2025 Ignacio Huerta, Pablo Monzón (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.09918 (`arXiv:2508.09918v1`, submitted 2025-08-13); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of the compiled results in `arXiv:2508.09918v1` (`SCL-detectability.tex`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or megatheorems. All declarations live inside `namespace Papers.arxiv_2508_09918` and are re-exported by `Papers/arxiv_2508_09918.lean`.

The formalization models linear time-varying (LTV) systems on finite-dimensional Euclidean spaces (`EuclideanSpace ℝ ι`, matrices `Matrix ι ι ℝ` with the `L²` operator norm and Loewner order) with Carathéodory (locally bounded measurable) coefficient matrices `A, B, C`. It establishes:

1. **Carathéodory Transition Matrices & Gramian Duality** (`Propagator.lean`, `Gramians.lean`): existence, uniqueness, cocycle property, invertibility, a.e. and classical derivatives, Grönwall bounds, scalar shift identities, adjoint/dual systems and transition matrix identities (Eqs. (3.4)–(3.7)), controllability and observability Gramians `W, K, M, N`, and Theorem 3 (Eqs. (3.8)–(3.9)).
2. **Complete & Uniform Controllability/Observability** (`Observability.lean`, `NonuniformObservability.lean`): Definitions 1–3 and 7, equivalence of Kalman's condition and uniform bounded growth (UBG), Propositions 1–2, Remark 6, and Theorem 4, proved uniformly on `ℝ` and on any half-line `[c, +∞)` or `(-∞, c]`.
3. **Nonuniform Controllability, Observability & Duality** (`NonuniformObservability.lean`): Definitions 4–6 and 8 (providing both the repaired uniform-window threshold `∃ σ₀ > 0` and the literal pointwise threshold `∀ t, ∃ σ₀(t) > 0`, as well as backward-window half-line variants), Lemma 1 (with Eq. (2.10)), Theorems 1–2, Theorems 5–6, Remark 5, the Figure 1 duality square, and Theorem 7.
4. **Carathéodory Differential Riccati Theory & Ikeda Bounds** (`RiccatiBasic.lean`, `RiccatiFiniteHorizon.lean`, `RiccatiIkeda.lean`, `RiccatiGlobal.lean`): self-contained proofs of the completion-of-squares LQR identity, global finite-horizon backward Riccati solutions `Π(t, T)` with horizon monotonicity, Ikeda's two-sided Loewner bounds `D⁻¹(t) ≤ S(t) ≤ E(t)`, and monotone convergence to the global positive-semidefinite infinite-horizon Carathéodory solution `S_ℒ(t) = lim_{T → +∞} Π(t, T)`.
5. **Section 4 Examples & Strict Hierarchy** (`Examples.lean`): Examples 1–4, Remark 7, and the formal strict-inclusion witness `UCO ⊊ NUCO ⊊ CO` (`section_4_strict_hierarchy`).
6. **Nonuniform Exponential Stability, Duality & Auxiliary Bounds** (`Stability.lean`): Definitions 9–13 (UES, UED, weak and strong forward/backward NUES, NUED), Remark 9 (`δ < β`), Theorem 8, Lemma 2 (together with nonuniform-Kalman state-energy bounds `lemma_2_shifted_state_energy_bounds_of_kalman`), Proposition 3 (both Carathéodory AC and `C¹`), and Lemma 3.
7. **Riccati Stabilization, Main Detectability Theorem & Counterexample** (`Detectability.lean`): Lemma 4 (with Eq. (6.8)), Theorem 10, the main theorem Theorem 9 (Figure 2: uniform-threshold NUCO on `ℝ` implies strong NUED directly via duality, the nonuniform Kalman property, and Ikeda–Riccati stabilization, without an extra NUBG assumption), Example 5 (Section 6.3), and Remark 12.
8. **Statement Discrepancies & Intended-Domain Witnesses** (`ErrataCounterexamples.lean`, `## Formalization Notes`): compiling counterexamples on locally bounded measurable systems for five discrepancies identified in `arXiv:2508.09918v1`, plus intended-domain non-vacuity witnesses applying Theorems 9 and 10 to the non-UCO, NUBG+NUCO system of Example 4.

## Module Map

| File | Scope | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2508_09918.lean` | Umbrella export | Re-exports all 12 modules |
| `Papers/arxiv_2508_09918/Propagator.lean` | LTV Carathéodory propagator | `IsLocallyBoundedMeasurable`, `transitionMatrix`, `transitionMatrix_mul`, `transitionMatrix_add_smul_one` |
| `Papers/arxiv_2508_09918/Gramians.lean` | Adjoint/dual systems, Gramians, Thm. 3 | `adjointA`, `dualA`, `ctrlGramian`, `obsGramian`, `theorem_3_gramian_duality` |
| `Papers/arxiv_2508_09918/Observability.lean` | CC/CO, Kalman/UBG, UCC, Props. 1–2 | `ControllableAt`, `ObservableAt`, `HasUBGOn`, `IsUCCOn`, `proposition_1_ucc_mono_sigma`, `proposition_1_ucc_kalman`, `proposition_2_ucc_iff` |
| `Papers/arxiv_2508_09918/NonuniformObservability.lean` | UCO, NUBG, NUCC, NUCO, Lem. 1, Thms. 1–2, 4–7 | `IsUCOOn`, `HasNUBGOn`, `HasNonuniformKalmanOn`, `IsNUCCOn`, `IsNUCOOn`, `lemma_1_nucc_kalman`, `theorem_1_nucc_iff_r0plus`, `theorem_2_nucc_iff`, `theorem_4_uco_iff`, `theorem_5_adjoint_nuco_iff_nucc`, `theorem_6_dual_nuco_iff_nucc`, `figure_1_nuco_nucc_square`, `theorem_7_nuco_iff` |
| `Papers/arxiv_2508_09918/RiccatiBasic.lean` | Differential Riccati equation & LQR | `riccatiRHS`, `IsRiccatiSolutionOn`, `IsRiccatiSolution`, `stateEnergyGramian`, `riccati_completion_of_squares` |
| `Papers/arxiv_2508_09918/RiccatiFiniteHorizon.lean` | Finite-horizon Riccati family | `finiteHorizonRiccati`, `isRiccatiSolutionOn_finiteHorizonRiccati`, `finiteHorizonRiccati_mono` |
| `Papers/arxiv_2508_09918/RiccatiIkeda.lean` | Ikeda two-sided Loewner bounds | `posDef_stateEnergyGramian`, `ikedaUpperMat`, `ikedaLowerScalar`, `ikeda_riccati_upper_bound`, `ikeda_riccati_lower_bound` |
| `Papers/arxiv_2508_09918/RiccatiGlobal.lean` | Infinite-horizon Riccati limit | `globalPosSemidefRiccati`, `tendsto_finiteHorizonRiccati`, `isRiccatiSolution_globalPosSemidefRiccati` |
| `Papers/arxiv_2508_09918/Examples.lean` | Section 4 Examples 1–4 & hierarchy | `example_1_nuco_of_nubg_output_bounds`, `example_2_uco`, `example_3_obs_co_not_uco_not_nuco`, `example_4_nuco_and_co`, `example_4_not_uco`, `section_4_strict_hierarchy` |
| `Papers/arxiv_2508_09918/Stability.lean` | UES/UED/NUES/NUED, Thm. 8, Lems. 2–3, Prop. 3 | `IsUES`, `IsUED`, `IsNUESForward`, `IsStrongNUESForward`, `IsNUED`, `theorem_8_strong_forward_imp_dual_forward`, `theorem_8_dual_strong_forward_imp_forward`, `lemma_2_state_energy_bounds`, `lemma_2_shifted_state_energy_bounds_of_kalman`, `proposition_3_lyapunov_nues`, `lemma_3_shifted_nucc` |
| `Papers/arxiv_2508_09918/Detectability.lean` | Lem. 4, Thms. 9–10, Ex. 5 & Rem. 12 | `lemma_4_shifted_stabilization`, `theorem_10_nucc_stabilizability`, `theorem_9_nuco_implies_strong_nued`, `theorem_9_nuco_implies_nued`, `example_5_nued_not_nuco`, `remark_12_dual_stabilizable_not_nucc` |
| `Papers/arxiv_2508_09918/ErrataCounterexamples.lean` | Formalization notes counterexamples & non-vacuity | `erratum_1a_*` through `erratum_5_*`, `nonvacuity_theorem_9_example4`, `nonvacuity_theorem_10_dual_example4` |
