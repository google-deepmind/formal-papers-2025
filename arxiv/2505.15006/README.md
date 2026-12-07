# On the Equilibria Computation of Set-Valued Lur'e Dynamical Systems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On the Equilibria Computation of Set-Valued Lur'e Dynamical Systems*
- **Author(s)**: Phan Quoc Khanh, Le Ba Khiet
- **Copyright**: Copyright © 2025 Phan Quoc Khanh, Le Ba Khiet (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.15006 (`arXiv:2505.15006v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` constitute an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete, `sorry`-free Lean 4 formalization of Phan Quoc Khanh and Le Ba Khiet's paper *On the Equilibria Computation of Set-Valued Lur'e Dynamical Systems* (`arXiv:2505.15006v1`), verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

All declarations are scoped inside `namespace Papers.arxiv_2505_15006` and built on canonical Hilbert-space and monotone-operator carriers (`Mathlib`, `TauCeti`, and `PaperLib.Optimization.MonotoneOperator.MetricResolvent`).

## Module Structure

- [`Papers/arxiv_2505_15006/Defs.lean`](Papers/arxiv_2505_15006/Defs.lean): Section 2 operator definitions, positive definiteness and semi-coercivity, Minty's theorem (compiled Proposition 1), metric resolvent characterization (compiled Proposition 2), $P$-passivity (Definition 1 & Remark 2), Lur'e equilibria, Euler discretizations, and standing Assumptions 1–3, 1', and 4.
- [`Papers/arxiv_2505_15006/Equilibria.lean`](Papers/arxiv_2505_15006/Equilibria.lean): Section 3 resolvent formula for $(\mathcal{F}^{-1} + D)^{-1}$ (Lemma 1 / compiled Lemma 3), Algorithm 1 and weak/finite-dimensional strong convergence (Theorem 1 / compiled Theorem 4), kernel and Lipschitz structural lemmas (Lemmas 2–4 / compiled Lemmas 5–7), maximal monotonicity of the preconditioned Lur'e operator (Lemma 5 / compiled Lemma 8), and Algorithm 2 proximal point convergence (Theorem 2 / compiled Theorem 9).
- [`Papers/arxiv_2505_15006/QuasiVariationalInequalities.lean`](Papers/arxiv_2505_15006/QuasiVariationalInequalities.lean): Section 4 equivalence between specialized Lur'e inclusions and quasi-variational inequalities (Proposition 3 / compiled Proposition 10 & Remark 6), normal-cone resolvent formula (Corollary 1 / compiled Corollary 11), inverse moduli (Lemma 6 / compiled Lemma 12), and reduction to a strongly monotone variational inequality (Proposition 4 / compiled Proposition 13).
- [`Papers/arxiv_2505_15006/NashAndNumericalExample.lean`](Papers/arxiv_2505_15006/NashAndNumericalExample.lean): Section 5 Nash quasi-equilibria (Definition 2), separable QVI reduction (Example 1), composite and bilinear inclusion reductions (Example 2), and Section 6 two-dimensional Lur'e system verification, convergence, and divergence analysis at $\gamma = 0.5$.

## Correspondence with `arXiv:2505.15006v1`

| Paper Result (Compiled Counter) | Lean Declaration(s) |
| --- | --- |
| Minty's theorem (Proposition 1) | `isMaximalMonotone_iff_exists_range_add_smul_eq_univ` |
| Metric resolvent characterization (Proposition 2) | `metricResolvent_singleValued_fullDomain_lipschitz`, `MonotoneOperator.IsMaximalMonotone.eq_metricResolvent_iff` |
| $P$-passivity (Definition 1) | `IsPPassive`, `isPPassive_iff`, `IsPPassive.isMonotoneOperator_comp`, `IsPPassive.isPosSemidef_D` |
| Linear $P$-passivity LMI (Remark 2) | `isPPassive_linear_iff_block_posSemidef` |
| Standing Assumptions 1–3, 1', 4 | `Assumption1`, `Assumption2`, `Assumption3`, `Assumption1Prime`, `Assumption4` |
| Resolvent of $(\mathcal{F}^{-1} + D)^{-1}$ (Lemma 1 / Lemma 3) | `invAddSmulOp`, `isPosDefWith_invAddSmulOp`, `lemma1_resolvent_invAdd_iff`, `resolvent_invAdd_eq` |
| Algorithm 1 & Theorem 1 (Theorem 4) | `alg1Midpoint`, `alg1Step`, `alg1Iter`, `theorem1_alg1_weak_convergence`, `theorem1_alg1_strong_convergence_of_finiteDimensional` |
| $\ker(D + D^*) \subseteq \ker(P B - C^*)$ (Lemma 2 / Lemma 5) | `lemma2_ker_add_adjoint_subset_ker_sub` |
| $\langle D y, y \rangle = 0 \implies y \in \ker(D + D^*)$ (Lemma 3 / Lemma 6) | `lemma3_mem_ker_add_adjoint_of_inner_eq_zero` |
| Single-valuedness & Lipschitz bound on $g$ (Lemma 4 / Lemma 7) | `lemma4_nonmonotonePart_singleValued_and_lipschitzOn` |
| Maximal monotonicity of $\mathcal{H}$ (Lemma 5 / Lemma 8) | `precondLureOp`, `lemma5_isMaximalMonotone_precondLureOp` |
| Algorithm 2 & Theorem 2 (Theorem 9) | `alg2Iter`, `theorem2_alg2_weak_convergence`, `theorem2_alg2_strong_convergence_of_finiteDimensional` |
| QVI equivalence & Remark (Proposition 3 / Proposition 10 & Remark 6) | `qviMovingSet`, `IsQVISol`, `remark_inclusion_iff_shifted_op`, `proposition3_inclusion_iff_qvi` |
| Resolvent of $(N_\Omega^{-1} + D)^{-1}$ (Corollary 1 / Corollary 11) | `corollary1_resolvent_normalConeInvAdd` |
| Moduli of $f^{-1}$ (Lemma 6 / Lemma 12) | `lemma6_inv_stronglyMonotone_and_lipschitz` |
| Dual strongly monotone VI & uniqueness (Proposition 4 / Proposition 13) | `dualResolvOp`, `mem_opInv_invAdd_ofFun_iff`, `proposition4_qvi_iff_dual_stronglyMonotone_vi` |
| Nash quasi-equilibrium (Definition 2) | `IsNashQuasiEquilibrium` |
| Separable Nash QVI (Example 1) | `blockDiagOp`, `example1_separable_nashQuasiEquilibrium_iff_qvi` |
| Composite & bilinear Nash games (Example 2) | `subdifferentialProd`, `example2_isMaximalMonotone_subdifferentialProd`, `example2_isMaximalMonotone_subdifferentialProd_of_finiteDimensional`, `example2_composite_nashQuasiEquilibrium_iff_inclusion`, `example2_bilinear_nashQuasiEquilibrium_iff_lureInclusion` |
| Section 6 ($\mathbb{R}^2$ example & convergence) | `ex6f`, `ex6D`, `ex6Sign`, `ex6F`, `ex6_isMaximalMonotone_F`, `ex6_assumptions_1_2_3`, `ex6_zero_is_unique_equilibrium`, `ex6_alg1_converges_to_zero`, `ex6_alg1_converges_to_zero_at_one_twentieth`, `ex6_alg1_diverges_at_half` |

## Formalization Notes

- **Theorem 1 (`theorem1_alg1_weak_convergence`, `theorem1_alg1_strong_convergence_of_finiteDimensional`, compiled Theorem 4, `Khanh_Khiet_2025.tex:469–471`)**: The source statement leaves the existence of at least one equilibrium point and the Tseng step-size range implicit from the cited splitting theorem. The formalization states both hypotheses explicitly: `(equilibriumSet f B C D F).Nonempty` (mathematically necessary for convergence to an equilibrium point) and `0 < γ` with `γ * (‖P‖ * L_f) < 1`.
- **Theorem 2 (`theorem2_alg2_weak_convergence`, `theorem2_alg2_strong_convergence_of_finiteDimensional`, compiled Theorem 9, `Khanh_Khiet_2025.tex:597–599`)**: Similarly, the proximal point convergence theorem explicitly includes `(equilibriumSet f B C D F).Nonempty` and `0 < γ` (stated in Algorithm 2, `Khanh_Khiet_2025.tex:591`), which are standard standing requirements of the proximal point method.
- **Lemma 5 (`lemma5_isMaximalMonotone_precondLureOp`, compiled Lemma 8, `Khanh_Khiet_2025.tex:560–566`)**: Because the single-valued operator $g(x) = P f(x) + (P B - C^*)(\mathcal{F}^{-1} + D)^{-1}(C x)$ is a priori defined on $\mathrm{dom}((\mathcal{F}^{-1} + D)^{-1} C)$, the formal proof extends $g$ to a globally Lipschitz map on $H_1$ via Kirszbraun's theorem before applying Minty's surjectivity characterization.
- **Corollary 1 (`corollary1_resolvent_normalConeInvAdd`, compiled Corollary 11, `Khanh_Khiet_2025.tex:636–638`)**: Explicitly carries the Sections 2–4 standing assumptions that $\Omega$ is nonempty, closed, and convex (`Khanh_Khiet_2025.tex:345,609`, so $N_\Omega$ is maximal monotone) and that $D$ is positive semidefinite (`Khanh_Khiet_2025.tex:414`).
- **Proposition 4 (`proposition4_qvi_iff_dual_stronglyMonotone_vi`, compiled Proposition 13, `Khanh_Khiet_2025.tex:653–661`)**: Explicitly carries the Sections 1–4 standing assumptions that $\Omega$ is nonempty, closed, and convex, $D$ is positive semidefinite, and $f$ is $\mu$-strongly monotone ($\mu > 0$) and $L$-Lipschitz continuous ($L \ge 0$, `Khanh_Khiet_2025.tex:270,643`). The theorem exposes both strong monotonicity and Lipschitz continuity of $(f^{-1} + D)^{-1}$ (`dualResolvOp`, characterized relationally by `mem_opInv_invAdd_ofFun_iff`), the equivalence with the dual strongly monotone variational inequality, and uniqueness of both $y^*$ and $x^*$.
- **Example 2 (`example2_isMaximalMonotone_subdifferentialProd`, `Khanh_Khiet_2025.tex:738–767`)**: Generalizes the finite-dimensional setting $\mathbb{R}^{n \times m}$ to arbitrary real Hilbert spaces $H_i$, where `Continuous (h i)` is mathematically required for $\partial h_i$ to be maximal monotone. On finite-dimensional spaces (matching $\mathbb{R}^n$ in the paper), continuity follows automatically from convexity on `Set.univ`, as proved in `example2_isMaximalMonotone_subdifferentialProd_of_finiteDimensional`.
- **Section 6 Numerical Example (`ex6_alg1_converges_to_zero`, `ex6_alg1_diverges_at_half`, `Khanh_Khiet_2025.tex:808`)**: For the $\mathbb{R}^2$ system, the manuscript prints $\gamma = 0.5$ for Algorithm 1 starting at $x_0 = (1, 2)^\top$. Because $\|f\| > 9$ (with $L_f = 10$ and $P = I$), $\gamma = 0.5$ exceeds the Theorem 1 step-size bound $(\|P\| L_f)^{-1} = 0.1$ and fails to converge to the unique equilibrium $(0, 0)$ (formally proved in `ex6_alg1_diverges_at_half`, showing $\|x_n\| \ge 2$ for all $n$). Algorithm 1 converges strongly to $(0, 0)$ for every step size $0 < \gamma < (\|P\| L_f)^{-1}$ (`ex6_alg1_converges_to_zero`, e.g., $\gamma = 0.05$ in `ex6_alg1_converges_to_zero_at_one_twentieth`).

## Scope Notes

- All mathematical definitions, lemmas, propositions, theorems, corollaries, and examples in Sections 1–6 are formalized and proved under standard Lean axioms.
- Empirical trajectory plots (Figures 1 and 2 illustrating explicit Euler divergence versus Algorithm 1 convergence) are outside the formal theorem scope; the underlying $\mathbb{R}^2$ system, Assumptions 1–3, unique equilibrium $x^* = (0, 0)$, Algorithm 1 convergence for $0 < \gamma < 0.1$, and divergence at $\gamma = 0.5$ are formally verified in `NashAndNumericalExample.lean`.
