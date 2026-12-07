# Prüfer Transformation and Spectral Analysis for a Sturm--Liouville-Type Equation (`arXiv:2508.12369v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of *Prüfer Transformation and Spectral Analysis for a Sturm--Liouville-Type Equation* by Shalmali Bandyopadhyay, F. Ayça Çetinkaya, and Tom Cuchta (`arXiv:2508.12369v2`, updated `2025-12-30`).

## Formalization Notes

Discrepancy identified between `PruferCTSarXiv.tex` (`arXiv:2508.12369v2`) and the verified mathematical statements under the paper's standing assumptions, together with compiling counterexamples and the amended formulation proved under standard Lean axioms. Source equation and theorem numbering follows the compiled LaTeX output (`\numberwithin{equation}{section}`: `(1.1)`, `(2.1)`–`(2.11)`, `(3.1)`–`(3.10)`, Remark 3.1, Theorem 3.2, Remark 3.3, Theorems 3.4–3.6).

### 1. Theorem 3.6 (Eigenvalue criterion via the phase function, Section 3.3)

- **Source location**: `PruferCTSarXiv.tex`, lines 774–851 (Theorem 3.6).
- **Note**: In `arXiv:2508.12369v2`, Theorem 3.6 updates the phase ODE `(3.9)` to the decoupled linear Prüfer phase equation, pairs it with the linear amplitude ODE `(3.10)` ($r(a; \lambda) = r_0 > 0$), and strengthens the criterion to *if and only if*. However, line 807 (and lines 838–850 of the proof) still states $\theta(b; \lambda) = n\pi$ for a **positive** integer $n \in \mathbb{N}$, arguing that replacing $y$ by $-y$ shifts $\theta$ by $\pi$ to yield $n > 0$. Because $\theta(a; \lambda) = 0$ is fixed in `(3.9)` and $\theta'(x)\big|_{\theta = m\pi} = -1/p(x) < 0$ for $p > 0$ on $[a, b]$ ($a < b$), every solution $\theta(x; \lambda)$ of `(3.9)` satisfies $\theta(x; \lambda) < 0$ on $(a, b]$. Consequently, $\theta(b; \lambda) = n\pi$ is impossible for every $n \in \mathbb{N}$ (both $n = 0$ and $n \ge 1$), while Dirichlet eigenvalues occur precisely when $\theta(b; \lambda) = -k\pi$ for some positive integer $k \ge 1$ (equivalently, $\theta(b; \lambda) = m\pi$ for some $m \in \mathbb{Z}$). On $[0, \pi]$, both the self-adjoint problem ($p = 1, s = 0, q = 0, \omega = 1, \lambda = 1$) and the non-self-adjoint problem ($p = 1, s = 1, q = 0, \omega = 1, \lambda = 2$) have Dirichlet eigenfunction $y(x) = \sin x$ with $\theta(\pi; \lambda) = -\pi$.
- **Formalized counterexample, repair, and eigenfunction construction** (`Papers/arxiv_2508_12369/PhaseCriterion.lean`):
  - `dirichletPhaseFromZero_ne_nat_mul_pi` and `thm_phasefunction_counterexample` (universal proof that $\theta(b; \lambda) \ne n\pi$ for all $n \in \mathbb{N}$, together with the explicit self-adjoint and non-self-adjoint eigenvalue witnesses).
  - `isQuasiSLDirichletEigenvalue_iff_linearPruferPhase` and `isQuasiSLDirichletEigenvalue_iff_linearPruferPhase_int` (sharp `iff` criterion via $\theta(b; \lambda) = -k\pi$ for $k \ge 1$, equivalently $m\pi$ for $m \in \mathbb{Z}$).
  - `dirichletAmpFromInit` and `isDirichletEigenpair_of_dirichletPhaseFromZero` (explicit eigenfunction $y(x) = r(x; \lambda)\sin\theta(x; \lambda)$ satisfying `(3.10)` with $r(a; \lambda) = r_0 > 0$).

## Source & Attribution

- **Title**: *Prüfer Transformation and Spectral Analysis for a Sturm--Liouville-Type Equation*
- **Author(s)**: Shalmali Bandyopadhyay, F. Ayça Çetinkaya, Tom Cuchta
- **Copyright**: Copyright © 2025 Shalmali Bandyopadhyay, F. Ayça Çetinkaya, Tom Cuchta (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.12369 (`arXiv:2508.12369v2`, updated `2025-12-30`); arXiv math.CA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live strictly in `namespace Papers.arxiv_2508_12369` and are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using canonical Mathlib, `TauCeti`, and `PaperLib` carriers (`W1p0 volume (TauCeti.PDE.intervalDomain a b) 2`, `IsCoercive.exists_hilbertBasis_forall_apply_eq_smul_inner`, `ODE.nonautFlow`, `ODE.ode_comparison_*`, and `TauCeti.norm_le_gronwallBound_of_norm_deriv_le`). Source theorem and equation numbering follows the compiled `arXiv:2508.12369v2` LaTeX output (`(1.1)`, `(2.1)`–`(2.11)`, `(3.1)`–`(3.10)`, Remark 3.1, Theorem 3.2, Remark 3.3, Theorems 3.4–3.6). The remaining sign discrepancy in Theorem 3.6 (`PruferCTSarXiv.tex:774–851`) is recorded with compiling counterexamples and the amended `iff` theorem in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Source Coverage | Main Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2508_12369.lean` | Umbrella export | Re-exports all eight modules |
| `Papers/arxiv_2508_12369/PruferSystem.lean` | §2.1–§2.3, §3 opening, eqs. `(1.1)`, `(2.1)`–`(2.11)`, Theorem 2.1, Lemma 2.2, Corollary 2.3 | `IsLinearQuasiSLSolOn`, `IsLinearPruferSystemSolOn`, `prufer_system_equivalence`, `linearPruferPhaseLipConstSup`, `abs_linearPruferPhaseRHS_sub_le_sup`, `existsUnique_linearPruferPhase_Icc`, `existsUnique_linearPruferAmp_Icc`, `IsQuasiSLEigenSolOn`, `linear_quasi_sl_prufer_benchmark_Icc` |
| `Papers/arxiv_2508_12369/OscillationAndZeros.lean` | §3, Remark 3.1 (`(3.1)`), §3.1 (`(3.2)`), Theorem 3.2 | `quasiMomentum`, `quasiWronskian`, `hasDerivWithinAt_quasiWronskian`, `quasiWronskian_sub_eq_integral`, `linearQuasiSL_sturm_comparison_Ioc`, `linearQuasiSL_sturm_comparison_Ioo`, `eigenPhaseFun`, `IsKthEigenZero`, `isKthEigenZero_iff_eigenPhaseFun`, `eigen_zero_strict_anti_lam`, `eigen_zero_strict_anti_lam_benchmark` |
| `Papers/arxiv_2508_12369/PhaseCriterion.lean` | §3.2 eqs. `(3.3)`–`(3.6)`, §3.3 eqs. `(3.9)`–`(3.10)`, Theorem 3.6 | `integratingFactor`, `tildeCoeff`, `isQuasiSLEigenSolOn_iff_tilde_selfAdjoint_Icc`, `nthDirichletEigenvalue_eq_tilde_selfAdjoint`, `dirichletPhaseFromZero`, `dirichletAmpFromInit`, `dirichletPhaseFromZero_ne_nat_mul_pi`, `thm_phasefunction_counterexample`, `isQuasiSLDirichletEigenvalue_iff_linearPruferPhase`, `isDirichletEigenpair_of_dirichletPhaseFromZero`, `nthDirichletEigenvalue`, `nthDirichletEigenvalue_strictMono` |
| `Papers/arxiv_2508_12369/IntervalSobolevBridge.lean` | §3.2 Sobolev & Rayleigh setup (Remark 3.3) | `quasiSLNumerator`, `quasiSLDenominator`, `quasiSLRayleighQuotient`, `quasiSLMinimaxValue`, `quasiSLMaximinValue`, `quasiSLBilin`, `quasiSLInner`, weak IBP and `C^1` eigenfunction regularity |
| `Papers/arxiv_2508_12369/SelfAdjointForm.lean` | §3.2 spectral operator setup | `vsBilinOn`, `vsInnerOn`, `exists_shift_bounds_on`, `IsNormalizedEigenpair`, `exists_normalized_eigensequence`, `quasiSL_eigensequence_orthogonal` |
| `Papers/arxiv_2508_12369/SpectralExpansion.lean` | §3.2 Hilbert basis completeness | `exists_quasiSL_spectral_expansion_on` |
| `Papers/arxiv_2508_12369/VariationalSpectrum.lean` | §3.2 Rayleigh quotient `(3.3)` & Remark 3.3 | `rayleighQuotient_integratingFactor_eq`, `nthDirichletEigenvalue_eq_minimax`, `nthDirichletEigenvalue_eq_maximin`, `quasiSLMinimaxValue_eq_maximin` |
| `Papers/arxiv_2508_12369/EigenvalueBounds.lean` | §3.2 eqs. `(3.7)`–`(3.8)`, Theorems 3.4–3.5 | `nthDirichletEigenvalue_inv_weight_eq`, `nthDirichletEigenvalue_ge_lower_bound` (Theorem 3.4), `nthDirichletEigenvalue_le_upper_bound` (Theorem 3.5), `nonSelfAdjoint_eigenvalue_bounds_benchmark` |
