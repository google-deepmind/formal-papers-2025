# Optimal Algorithms for Nonlinear Estimation with Convex Models

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Simon Foucart's paper *Optimal Algorithms for Nonlinear Estimation with Convex Models* (`arXiv:2512.20826v1`).

## Source & Attribution

- **Title**: Optimal Algorithms for Nonlinear Estimation with Convex Models
- **Author**: Simon Foucart (Texas A&M University)
- **Copyright**: Copyright © 2025 Simon Foucart (retained under CC BY 4.0)
- **Source**: [arXiv:2512.20826](https://arxiv.org/abs/2512.20826) (`arXiv:2512.20826v1`, posted 2025-12-23, `math.FA`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) ([legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work and this formalization are provided without warranties of any kind (see Section 5 of the CC BY 4.0 legalcode).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2512_20826/*.lean` and `README.md`) is an AI-generated adaptation translating the mathematical definitions, statements, and proofs of the source preprint into Lean 4.
- **Non-Endorsement Notice**: No endorsement by, or affiliation with, the original author or copyright holder is implied.

## Scope & Coverage

- **Formalized coverage**: All formal mathematical definitions, lemmas, propositions, theorems, and remarks in Sections 1, 2.1, 2.2, 2.3, 3.1, 3.2, and 3.3 of `OR_NonlinearQ_v3.tex` (`arXiv:2512.20826v1`), together with unconditional non-degenerate joint-hypothesis witnesses on genuine spaces (`EuclideanSpace ℝ (Fin d)`, `ℓ_∞^2`) and a verified analytic separation witness in `ℓ_∞^2` establishing strict suboptimality of the plug-in estimator (`e(δ^{plug}) > e_♭`).
- **External numerical scripts**: The external MATLAB numerical scripts (`https://github.com/foucart/COR`) referenced in Sections 3.2 and 3.3 are outside the Lean formalization scope.

## Formalization Notes

1. **Finite-codimensional infimum extension (Lemma 2, `OR_NonlinearQ_v3.tex:591--648`, `arXiv:2512.20826v1`)**:
   - In Section 2.2, Lemma 2 states that for any real vector space $V$, finite-codimensional subspace $U = \ker(\eta_1) \cap \cdots \cap \ker(\eta_m)$, family of linear functionals $(\mu_i)_{i \in I} \subseteq V^*$, and sublinear functional $\rho : V \to \mathbb{R}$ satisfying $\inf_{i \in I} \mu_i(u) \le \rho(u)$ for all $u \in U$, there exist $c_1, \dots, c_m \in \mathbb{R}$ such that $\inf_{i \in I} \mu_i(v) + \sum_{k=1}^m c_k \eta_k(v) \le \rho(v)$ for all $v \in V$.
   - Without assuming either that $I$ is finite or that $\{\mu_i(v) : i \in I\}$ is bounded below for every $v \in V$, the conclusion fails even when $\inf_{i \in I} \mu_i(u)$ is finite everywhere on $U$ (and even in `EReal` where $-\infty$ is distinct from $0$): on $V = \mathbb{R} \times \mathbb{R}$, $m = 1$, $\eta_1(x, y) = y$, $I = \mathbb{N}$, $\mu_n(x, y) = x / (n + 1) - n y$, and $\rho = 0$, the family is bounded below and satisfies $\inf_n \mu_n(u) = \min(u.1, 0) \le 0$ on $\ker(\eta_1) = \mathbb{R} \times \{0\}$, yet at $v_N = (N(N+1), -1)$ one has $\inf_n \mu_n(v_N) \ge N$, ruling out every $c \in \mathbb{R}$.
   - Both real-valued and `EReal`-valued counterexamples are formalized in [`HahnBanachInfimum.lean`](Papers/arxiv_2512_20826/HahnBanachInfimum.lean) (`Papers.arxiv_2512_20826.lemHB_counterexample`, `Papers.arxiv_2512_20826.lemHB_counterexample_ereal`), alongside the sharp repaired statements adding either pointwise lower boundedness on $V$ or finiteness of $I$ (`Papers.arxiv_2512_20826.exists_coeff_iInf_add_le_sublinear`, `Papers.arxiv_2512_20826.exists_coeff_iInf_add_le_sublinear_finite`).
   - Theorems 1 (`SupLinear.lean`) and 3 (`MixedSupInf.lean`), as well as Section 3.1 (`FixedErrorProg.lean`, `ConvexPrograms.lean`), are proved directly on nonempty convex sets $K$ in arbitrary real vector spaces via finite-dimensional concave-convex separation (`Papers.arxiv_2512_20826.exists_linear_sep_of_concave_convex`) and Sion minimax (`Optimization.forall_exists_le_iff_exists_forall_le_of_convexOn_concaveOn`), without requiring $K$ to be absorbing.
2. **Notational alignments in `OR_NonlinearQ_v3.tex` (`arXiv:2512.20826v1`)**:
   - Line 1105 (Section 3.1, Proposition 6): the constraint display writes $\tau^{(a_\star, b_\star)} \in \mathcal{S}^{I_{b_\star}}$, whereas the dual sum in line 1114 runs over $j \in J_{b_\star}$; `Papers.arxiv_2512_20826.IsMixedSupInfProgFeasible` uses `Convexity.StdSimplex ℝ (J_ b)`.
   - Line 1311 (Section 3.3, optimal-estimation SOCP): the second orthogonality condition writes $\tau^{(i_\star)}_i$ for the simplex variable denoted $\sigma^{(i_\star)}_i$ in lines 1303 and 1314; `Papers.arxiv_2512_20826.IsApprOptSOCPFeasible` uses `σ iStar`.
   - Line 1385 (Section 3.3, Remark): $\Delta^{\mathrm{opt}}$ refers to the optimal affine map $\Delta^{\mathrm{opti}}$ introduced in line 1367 (`Papers.arxiv_2512_20826.apprOptRecovery`).
3. **Section 2.3 $\ell_p^m$ noise-ball radius (`OR_NonlinearQ_v3.tex:831--839`)**:
   - In addition to the unit-ball specialization $\mathcal{E} = B_p^m$ (`lpUnitBall`), the support-function formulas and Section 3.1 convex-program tightenings are formalized for arbitrary radius $\varepsilon \ge 0$ ($\mathcal{E} = \varepsilon B_p^m$, `lpBall`) in `Separation.lean` (`supportFun_lpBall_radius`, `supportFun_prod_lpBall_radius`, `esupportFun_prod_lpBall_radius`) and `ConvexPrograms.lean` (`isSupLinearProgFeasible_prod_lpBall_radius_iff`, `isMixedSupInfProgFeasible_prod_lpBall_radius_iff`).

## Module Structure

| Module | Source Section(s) | Key Contents |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2512_20826/Defs.lean) | Sections 1, 2.1–2.3 | `worstCaseError`, `eWorstCaseError`, `intrinsicError`, `eIntrinsicError`, `IsConsistent`, `supportFun` / `esupportFun`, `supAffineFun`, `infAffineFun`, `supInfAffineFun`, `IsSupLinear`, `IsInfLinear`, `IsSupInfLinear`, `IsInfSupLinear`, `inexactObs`, `lpUnitBall`, `lpBall` |
| [`Separation.lean`](Papers/arxiv_2512_20826/Separation.lean) | Sections 1, 2.1, 2.3 | `intrinsicError_le_worstCaseError`, `worstCaseError_comp_le_two_mul_intrinsicError`, `intrinsicError_eq_sSup_sub`, `supportFun_lpBall`, `supportFun_lpBall_radius`, `supportFun_prod_lpBall`, `supportFun_prod_lpBall_radius`, `exists_linear_sep_of_concave_convex`, non-vacuity witnesses |
| [`SupLinear.lean`](Papers/arxiv_2512_20826/SupLinear.lean) | Sections 1, 2.1, 2.3 | Smolyak's linear recovery (`optimal_linear_of_linear_symmetric`), Sukharev's affine recovery (`optimal_affine_of_linear`), Theorem 1 (`optimal_supAffine_of_supLinear`), norm dual representations, inf-linear duality, `inexact_optimal_supAffine` |
| [`HahnBanachInfimum.lean`](Papers/arxiv_2512_20826/HahnBanachInfimum.lean) | Section 2.2 | Lemma 2 sharp repairs (`exists_coeff_iInf_add_le_sublinear*`) & counterexamples (`lemHB_counterexample*`) |
| [`MixedSupInf.lean`](Papers/arxiv_2512_20826/MixedSupInf.lean) | Sections 2.2, 2.3 | Theorem 3 (`optimal_supInfAffine_of_supInf_infSup`), `kthLargest` (`γ^\downarrow_ℓ`), difference of suprema, `inexact_optimal_supInfAffine`, `kthLargest` non-vacuity witness |
| [`FixedErrorProg.lean`](Papers/arxiv_2512_20826/FixedErrorProg.lean) | Section 3.1 | `Convexity.StdSimplex` variational identities, minimax threshold swap, Proposition 4 (`IsFixedErrorProgFeasible`, `worstCaseError_supAffineFun_eq_sInf`), non-vacuity witness |
| [`ConvexPrograms.lean`](Papers/arxiv_2512_20826/ConvexPrograms.lean) | Sections 2.3, 3.1 | Proposition 5 (`IsSupLinearProgFeasible`) & `K × B_p^m` / `K × ε B_p^m` tightening, Proposition 6 (`IsMixedSupInfProgFeasible`) & `K × B_p^m` / `K × ε B_p^m` tightening, binomial counts, non-vacuity witnesses |
| [`Polytopal.lean`](Papers/arxiv_2512_20826/Polytopal.lean) | Section 3.2 | `ℓ_1^N`--`ℓ_∞^N` pairing (`linfPairing`), `polytopeModel`, LP support-function duality, `IsPolytopeOptLPFeasible`, (12) (`IsPolytopeFixedLPFeasible`) |
| [`PolytopalFullApprox.lean`](Papers/arxiv_2512_20826/PolytopalFullApprox.lean) | Section 3.2 Remark | `linfAffineRecovery`, Sukharev `ℓ_∞^N` full approximation `Γ = id` LP (`IsPolytopeFullApproxLPFeasible`), plug-in gap witness (`exists_polytopeModel_plugIn_gt_optimal`), non-vacuity witness |
| [`HilbertAppr.lean`](Papers/arxiv_2512_20826/HilbertAppr.lean) | Section 3.3 | `apprModel`, Hilbert & RKHS support functions, optimal and (13) SOCPs (`IsApprOptSOCPFeasible`, `IsApprFixedSOCPFeasible`) |
| [`HilbertChebyshev.lean`](Papers/arxiv_2512_20826/HilbertChebyshev.lean) | Section 3.3 Remark | `crossGramian`, `chebyshevRecovery`, `apprOptRecovery`, `InnerProductSpace.chebyshevCenter` fiber identity, full optimality, plug-in SOCP form, non-vacuity witness |

## Building & Checking

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2512_20826
lake exe axioms --module Papers.arxiv_2512_20826.HilbertChebyshev
```
