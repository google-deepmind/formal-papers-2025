# Formalization of `arXiv:2503.19231v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below are to `main.tex` (`arXiv:2503.19231v1`, submitted 2025-03-25), verified strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Each mathematical discrepancy listed in Sections 1–4 is backed by a compiling counterexample in Lean satisfying all standing hypotheses of the paper ($d \ge 2$, $c_0(n) \ne 0$, $c_d(n) \ne 0$, and $a_0 \ne 0$).

---

### 1. Subsection 2.1 (`\label{eq:Gret_sol}`, lines 217–220 & 228): Omitted Causal Cutoff in the Retarded Green's Function

- **Compiled source statement**: Equation `\label{eq:Gret_sol}` (line 219) defines
  $$G_r(n, m) = \frac{1}{c_0(m)} \frac{\Delta_r(n)}{\Delta_r(m)}$$
  globally for all $n, m \in \mathbb{Z}$ without a piecewise cutoff, while line 228 states $G_r(n, m) = 0$ if $n < m$ and `\label{eq:diff_eq_Gret}` (line 190) requires $(L_{d, c} G_r(\cdot, m))(n) = \delta_{m, n}$.
- **Note**: The determinant $\Delta_r(n)$ is a linear combination of the homogeneous basis $(F_0, \dots, F_{d-1})$ whose rows constrain only the $d - 1$ points $n \in [m - d + 1, m - 1]$. Below that window ($n \le m - d$), the un-cutoff ratio `retardedGreenRaw` is generally nonzero, and because $n \mapsto c_0(m)^{-1}\Delta_r(n)/\Delta_r(m)$ solves the homogeneous difference equation at every $n \in \mathbb{Z}$, applying the difference operator at $n = m$ gives $0$ rather than $\delta_{m, m} = 1$.
- **Lean counterexample** ([`LinearDifferenceGreen.lean`](Papers/arxiv_2503_19231/LinearDifferenceGreen.lean), `Papers.arxiv_2503_19231.erratum_raw_retarded_ne_zero_at_sub_order`): On the order-$2$ Legendre-type variable-coefficient equation $c_0(n) = 2n - 1$, $c_1(n) = -4n$, $c_2(n) = 2n + 1$ over $\mathbb{Q}$ (`ex3Coeffs`, whose leading and trailing coefficients are odd integers, hence everywhere nonzero on $\mathbb{Z}$, with fundamental basis $F_0(n) = 1$, $F_1(n) = (n + 1)^2$, `ex3Basis`), for every $m \in \mathbb{Z}$:
  - at $n = m - 2 < m$, `retardedGreenRaw 2 ex3Basis (ex3Coeffs 0) (m - 2) m = -1 / (2 * m + 1) ≠ 0`, and
  - at $n = m$, `evalOp 2 ex3Coeffs (fun n ↦ retardedGreenRaw ... n m) m = 0 ≠ 1`.
- **Formal repair**: `Papers.arxiv_2503_19231.retardedGreen` sets $G_r(n, m) = 0$ for $n < m$ and $c_0(m)^{-1}\Delta_r(n)/\Delta_r(m)$ for $m \le n$. It agrees with `retardedGreenRaw` on $n \ge m - d + 1$ (`Papers.arxiv_2503_19231.retardedGreen_eq_raw_of_sub_le`) and satisfies both `\label{eq:diff_eq_Gret}` (`retardedGreen_delta_eq`) and boundary uniqueness (`retardedGreen_unique_from_boundary`).

---

### 2. Subsection 2.2 (`\label{eq:Gadv_sol}`, lines 263–266 & 274): Omitted Anticausal Cutoff in the Advanced Green's Function

- **Compiled source statement**: Equation `\label{eq:Gadv_sol}` (line 265) defines
  $$G_a(n, m) = \frac{1}{c_d(m + d)} \frac{\Delta_a(n)}{\Delta_a(m)}$$
  globally for all $n, m \in \mathbb{Z}$ without a piecewise cutoff, while line 274 states $G_a(n, m) = 0$ if $n > m$ and line 236 requires $(L_{d, c} G_a(\cdot, m))(n + d) = \delta_{m, n}$.
- **Note**: The un-cutoff ratio `advancedGreenRaw` vanishes only on the $d - 1$ points $n \in [m + 1, m + d - 1]$. For $n \ge m + d > m$, it is generally nonzero, and because $n \mapsto c_d(m + d)^{-1}\Delta_a(n)/\Delta_a(m)$ satisfies the homogeneous equation everywhere on $\mathbb{Z}$, applying the shifted difference operator at $n = m$ (evaluating `evalOp` at $m + d$) yields $0 \ne 1$.
- **Lean counterexamples** ([`LinearDifferenceGreen.lean`](Papers/arxiv_2503_19231/LinearDifferenceGreen.lean), `Papers.arxiv_2503_19231.erratum_raw_advanced_ne_zero_at_add_order` and `Papers.arxiv_2503_19231.erratum_raw_advanced_ne_zero_neg_node`): On the same nondegenerate order-$2$ operator (`ex3Coeffs`, `ex3Basis`) over $\mathbb{Q}$, for every $m \in \mathbb{Z}$:
  - at $n = m + 2 > m$, `advancedGreenRaw` evaluates to `-1 / (2 * m + 3) ≠ 0`, and its shifted operator at $m + 2$ evaluates to `0 ≠ 1`;
  - specializing to negative nodes $m = -3 < 0$ and $n = -1 < 0$ (satisfying $m < n$ and Subsection 2.2's setting $m < 0$, $n < 0$), `advancedGreenRaw ... (-1) (-3) = 1 / 3 ≠ 0` while `evalOp ... (-1) = 0 ≠ 1`.
- **Formal repair**: `Papers.arxiv_2503_19231.advancedGreen` sets $G_a(n, m) = 0$ for $m < n$ and $c_d(m + d)^{-1}\Delta_a(n)/\Delta_a(m)$ for $n \le m$, agreeing with `advancedGreenRaw` on $n \le m + d - 1$ (`Papers.arxiv_2503_19231.advancedGreen_eq_raw_of_le_add`) and satisfying `advancedGreen_shift_delta_eq` and `advancedGreen_unique_from_boundary`.

---

### 3. Section 4 (`\label{eq:Gret_const_coeff}`, lines 396–406 & 464–467): Omitted Causal Cutoff and Left Endpoint `[m - d, m - 1]`

- **Compiled source statement**: The proposition at lines 396–406 writes
  $$G_r(n, m) = B_{d - 1}(d - 1 + n - m)$$
  (repeated in `\label{eq:Gret_sol_constcoeff}`, line 466) and asserts in the proof (line 405) that the right-hand side equals zero for $n \in [m - d, m - 1]$.
- **Note**:
  1. Only the $d - 1$ indices $n \in [m - d + 1, m - 1]$ shift $d - 1 + n - m$ into $[0, d - 2]$, where $B_{d - 1}$ vanishes. At the left endpoint $n = m - d$ of $[m - d, m - 1]$, the expression evaluates to $B_{d - 1}(-1) = a_0^{-1} \ne 0$ (which line 432 itself computes).
  2. Below $m - d$ ($n < m$), the un-cutoff expression $B_{d - 1}(d - 1 + n - m)$ is generally nonzero and satisfies the homogeneous equation globally, so evaluating the difference operator at $n = m$ gives $0 \ne 1$.
- **Lean counterexample** ([`ConstantCoefficients.lean`](Papers/arxiv_2503_19231/ConstantCoefficients.lean), `Papers.arxiv_2503_19231.erratum_prop_retardedGreen_unCutoff_ne_zero`): For $d = 2$ and $a = (-1, 2)$ over $\mathbb{Q}$ ($f(n) - 2 f(n - 1) + f(n - 2) = 0$, $a_0 = -1 \ne 0$, $B_1(n) = n$), at every $m \in \mathbb{Z}$:
  - $B_1(1 + (m - 2) - m) = B_1(-1) = -1 \ne 0$ at $n = m - 2 = m - d \in [m - d, m - 1]$,
  - $B_1(1 + (m - 3) - m) = -2 \ne 0$ at $n = m - 3 < m$, and
  - `evalOp 2 (constCoeffs 2 a) (fun n ↦ B₁ (1 + n - m)) m = 0 ≠ 1`.
- **Formal repair**: `Papers.arxiv_2503_19231.prop_retardedGreen_constCoeffs` and `prop_retardedGreen_proof_steps` impose the causal cutoff `if n < m then 0 else B_{d - 1}(d - 1 + n - m)` and prove vanishing on the sharp $(d - 1)$-point window $[m - d + 1, m - 1]$ (with $g(m - d) = a_0^{-1}$).

---

### 4. Section 4 (`\label{eq:Gadv_const_coeff}`, lines 416–435 & 487–490): Omitted Anticausal Cutoff and Vanishing Claim for $0 \ge n > m$

- **Compiled source statement**: The proposition at lines 416–435 writes
  $$G_a(n, m) = -B_{d - 1}(n - m - 1)$$
  (repeated in `\label{eq:Gadv_sol_constcoeff}`, line 489) and asserts in the proof (line 434) that the right-hand side is zero for $0 \ge n > m$.
- **Note**:
  1. The expression $-B_{d - 1}(n - m - 1)$ vanishes on the $(d - 1)$-point window $n \in [m + 1, m + d - 1]$, not on all $0 \ge n > m$. Whenever $m \le -d$, indices $n$ satisfying $m + d \le n \le 0$ fulfill $0 \ge n > m$ yet fail vanishing: at $n = m + d$, $-B_{d - 1}(d - 1) = -1 \ne 0$, and for $n > m + d$ the expression is generally nonzero.
  2. Omitting the anticausal cutoff $m < n \mapsto 0$ makes $n \mapsto -B_{d - 1}(n - m - 1)$ a global homogeneous solution, so its difference operator at $m + d$ gives $0 \ne 1$.
- **Lean counterexample** ([`ConstantCoefficients.lean`](Papers/arxiv_2503_19231/ConstantCoefficients.lean), `Papers.arxiv_2503_19231.erratum_prop_advancedGreen_unCutoff_ne_zero`): For $d = 2$ and $a = (-1, 2)$ over $\mathbb{Q}$ ($B_1(n) = n$):
  - taking $m = -3$ and $n = 0$ satisfies $-3 < 0 \le 0$ (i.e. $0 \ge n > m$), yet `-B₁ (0 - (-3) - 1) = -2 ≠ 0`;
  - for every $m \in \mathbb{Z}$ at $n = m + 3 > m$, `-B₁ ((m + 3) - m - 1) = -2 ≠ 0`, and `evalOp 2 (constCoeffs 2 a) (fun n ↦ -B₁ (n - m - 1)) (m + 2) = 0 ≠ 1`.
- **Formal repair**: `Papers.arxiv_2503_19231.prop_advancedGreen_constCoeffs` and `prop_advancedGreen_proof_steps` apply the anticausal cutoff `if m < n then 0 else -B_{d - 1}(n - m - 1)` and prove vanishing on $[m + 1, m + d - 1]$ (which covers all $0 \ge n > m$ under the conditional guard $1 - d \le m$).

---

### Minor Typographical Notation Slips (Handled Silently in Formalization)

The following five minor typographical slips in `main.tex` are clear from their immediate surrounding equations and are normalized in the Lean statements:
- **Line 249 (Subsection 2.2)**: writes $G_r(n, m)$ in prose where $G_a(n, m)$ is meant.
- **Line 427 (Section 4)**: writes $a_0(n)$ for the constant trailing coefficient $a_0$.
- **Line 551 (Section 6)**: writes $r(n) = 1/n$ in prose where `\label{eq:ex2}` (line 548) and lines 545, 560–570 specify $r(n) = 2^n$.
- **Line 577 (Section 6)**: writes $B_d(-i)$ instead of $B_{d - 1}(-i) = B_1(-i)$ (evaluated as $B_1(-i) = -i$ on line 578).
- **Lines 669 & 699 (Section 7)**: line 669 writes $P_a(n) = \sum_{m = n}^{-1} G_r(n, m) r(m)$ instead of $\sum_{m = n}^{-1} G_a(n, m) r(m + 2)$ (line 671 evaluates $G_a(n, m) \cdot 3$), and line 699 writes $P_r(n)$ on the left-hand side instead of $P_a(n)$.

## Source & Attribution

- **Title**: *Solutions of inhomogeneous linear difference equations using Green's functions*
- **Author(s)**: S. R. Mane
- **Copyright**: Copyright © 2025 S. R. Mane (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.19231v1 (`arXiv:2503.19231v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This directory contains a complete Lean 4 formalization of S. R. Mane, *"Solutions of inhomogeneous linear difference equations using Green's functions"* (`arXiv:2503.19231v1`, submitted 2025-03-25; `main.tex`). All formalized statements, proofs, examples, and counterexamples are proved **strictly under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms or external postulates.

All mathematical results from Sections 1–7 of the source paper are formalized inside `namespace Papers.arxiv_2503_19231` and built on general, universe-polymorphic library carriers in `Mathlib`, `TauCeti`, and `PaperLib`:
- Section 1 supplies the motivating ODE Green's integral formula and constant-coefficient translation invariance (`G(x, x') = G(x - x')`), formalized in `WronskianOdeGreen.lean`, while its historical survey of prior literature (Kelley–Peterson, Birkhoff, Trjitzinsky, Harris–Sibuya, Van der Cruyssen, Wimp–Zeilberger, Culmer–Harris, Mallik) and Section 8 prose conclusions are expository rather than formalizable theorem claims.
- Section 2, Section 3, Section 4, and Sections 5–7 (`\label{sec:ex1}`–`\label{sec:ex3}`) are formalized line-by-line, including all intermediate algebraic derivations in Examples #1–#3.
- Four omitted causal/anticausal cutoffs and interval slips in the paper's Green's function formulas are documented with compiling Lean counterexamples and amended statements in `## Formalization Notes`.

## Module Layout

### Shared Foundations (`PaperLib/`)

The general two-sided linear difference theory and higher-order ODE Wronskian/Green's function theory reside in reusable, universe-polymorphic `PaperLib` leaf modules built on top of `Mathlib` and `TauCeti`:

- [`PaperLib.Algebra.LinearRecurrence.TwoSidedDifference`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Algebra/LinearRecurrence/TwoSidedDifference.lean): order-`d` two-sided difference operator `evalOp` / `linearOp` on `ℤ → K`, `IsHomSol`, `IsInhomSol`, `homSolSpace`, forward/backward propagation `solveFrom`, `toWindowEquiv` (`finrank = d`), canonical basis `canonBasis`, `complementarySol`, and constant-coefficient embedding `constCoeffs` (bridging to `Mathlib.Algebra.LinearRecurrence`).
- [`PaperLib.Algebra.LinearRecurrence.Casoratian`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Algebra/LinearRecurrence/Casoratian.lean): `casoratianMatrix`, `casoratian`, one-step Abel–Liouville recurrence (`mul_casoratian_add_one`, `casoratian_add_one`), linear-independence equivalence (`casoratian_ne_zero_iff_linearIndependent`), homogeneous-solution properties (`isHomSol_det_of_initRows_const`), and basis invariance of normalized Casoratian ratios (`casoratian_div_invariant`).
- [`PaperLib.Analysis.ODE.GreenFunction`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/ODE/GreenFunction.lean): `wronskianNumeratorMatrix` and `wronskianNumerator` over `Real.smoothWronskianMatrix` / `Real.smoothWronskian` (`PaperLib.Analysis.Approximation.ChebyshevSystem`), companion-matrix Cauchy uniqueness (via `TauCeti.eq_linearPropagator_apply`), Wronskian nonvanishing and ratio invariance, `ODE.retardedGreen`, `ODE.advancedGreen`, derivative jump conditions, `ODE.greenParticular`, and concrete second-order witnesses.

### Paper Modules (`Papers/arxiv_2503_19231/`)

- [`Papers/arxiv_2503_19231.lean`](Papers/arxiv_2503_19231/): Umbrella module re-exporting all four paper modules (`Papers.arxiv_2503_19231`).
- [`LinearDifferenceGreen.lean`](Papers/arxiv_2503_19231/LinearDifferenceGreen.lean) (Section 2, lines 142–295): Descending-coefficient expansion (`evalOp_eq_split`, `eq_diff_eq_inhom`, `eq_diff_eq_hom`), basis span and canonical basis (`fundamental_solutions_span`, `canonical_basis_properties`, `full_solution_decomp`), retarded and advanced Casoratian determinants and cutoff Green's functions (`retardedDet`, `advancedDet`, `retardedGreen`, `advancedGreen`, `retardedGreen_vanishes_window`, `retardedGreen_delta_eq`, `retardedGreen_unique_from_boundary`, `retarded_particular_solves`, and advanced counterparts), three-zone full solution (`full_solution_piecewise_solves`, `full_solution_piecewise_unique`), basis invariance (`determinant_ratios_basis_invariant`, `green_functions_basis_invariant`), variable-coefficient witness `nonvacuity_ex3Witness`, and Section 2 formalization notes counterexamples.
- [`WronskianOdeGreen.lean`](Papers/arxiv_2503_19231/WronskianOdeGreen.lean) (Section 3, lines 296–356, and Section 1 ODE setup, lines 110–117): Descending-order ODE bridge (`paperOdeCoeffs`, `nthOrderLinearOp_paperOdeCoeffs`), Wronskian nonvanishing and ratio invariance (`ode_wronskian_ne_zero`, `ode_wronskian_ratio_basis_invariant`) on `Real.smoothWronskian`, `odeRetardedGreen` and `odeAdvancedGreen` with `C^d` continuity, jump conditions, and particular integral solutions (`odeRetardedGreen_particular_solves`, `odeAdvancedGreen_particular_solves`, `ode_green_particular_solves_global`), constant-coefficient translation invariance (`odeRetardedGreen_constCoeffs_translation`, `odeAdvancedGreen_constCoeffs_translation`), and concrete witness `paperOde_expHyperbolic_witness`.
- [`ConstantCoefficients.lean`](Papers/arxiv_2503_19231/ConstantCoefficients.lean) (Section 4, lines 358–492): Wolfram's constant-coefficient operator (`evalOp_constCoeffs_eq`, `complementarySol_constCoeffs_decomp`), retarded and advanced Green's specializations (`prop_retardedGreen_constCoeffs`, `prop_advancedGreen_constCoeffs`, `retardedParticular_eq_wolfram_sum`, `advancedParticular_eq_wolfram_sum`), full three-branch solution `wolframSol` (`wolfram_full_solution_solves`, `wolfram_full_solution_unique`), translation invariance (`translation_invariance_constCoeffs`), determinant-ratio derivations (`retardedDet_canonBasis_zero_shift`, `advancedDet_canonBasis_rev_zero`, `wolfram_corollary_canonBasis_zero`), repeated-root non-vacuity witness, and Section 4 formalization notes counterexamples.
- [`WorkedExamples.lean`](Papers/arxiv_2503_19231/WorkedExamples.lean) (Sections 5–7, lines 495–706):
  - **Example #1** (`f(n) = 2f(n - 1) - f(n - 2) + n`): `ex1_charPoly`, `ex1_homSol_linear_iff`, `ex1_canonBasis_eq`, `ex1_forcing_resonant`, `ex1PartSol_direct_sol`, `ex1_retarded_derivation`, `ex1_advanced_derivation`, `ex1_green_full_sol`.
  - **Example #2** (`f(n) = 2f(n - 1) - f(n - 2) + 2^n`): `ex2_forcing_nonresonant`, `ex2PartSol_closed_form`, `ex2PartSol_direct_sol`, `ex2_retarded_derivation`, `ex2_advanced_derivation`, `ex2_green_full_sol`.
  - **Example #3** (`(2n - 1)f(n) - 4n f(n - 1) + (2n + 1)f(n - 2) = 3`): `ex3_basis_not_canon`, `ex3_forcing_resonant`, `ex3PartSol_direct_sol`, explicit Green's kernels `retardedGreen_ex3Basis` and `advancedGreen_ex3Basis`, `ex3S1`–`ex3S4` with telescoping partial-fraction evaluations (`ex3_S1_eval`–`ex3_S4_eval`), `ex3_retarded_derivation`, `ex3_advanced_derivation`, `ex3_green_full_sol`, and scalar extension to any characteristic-zero field (`ex3_charZero_field`).

## Building & Checking

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2503_19231'
lake exe axioms --module 'Papers.arxiv_2503_19231'
```
