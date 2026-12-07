# Uniform Nonlinear Szemerédi Theorem for Corners in Finite Fields (`arXiv:2501.04887v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical discrepancies identified in Zi Li Lim, *Uniform nonlinear Szemerédi theorem for corners in finite fields* (`arXiv:2501.04887v1`), where a compiled claim in the source paper does not hold as stated without an additional hypothesis.

### 1. Missing non-constancy hypothesis in Proposition 5.3

- **Location in compiled source**: Section 5 (Degree lowering), Proposition 5.3 (`main.tex` lines 1230–1242).
- **Statement in source**:
  > Let $P(t) \in \mathbb{Q}(t)$ be a rational function over $\mathbb{Q}$.
  > 1. For all $1$-bounded functions $f_0, f_1 : \mathbb{F}_p^2 \to \mathbb{C}$, we have
  >    $$\mathbb{E}_{x_1, x_2, y} f_0(x_1, x_2) f_1(x_1 + P(y), x_2) = \mathbb{E}_{x_1, x_2}\bigl(f_0(x_1, x_2) \mathbb{E}_a f_1(a, x_2)\bigr) + O(p^{-1/2}).$$
  > 2. For all $1$-bounded functions $f_0, f_1 : \mathbb{F}_p^2 \to \mathbb{C}$, we have
  >    $$\mathbb{E}_{x_1, x_2, y} f_0(x_1, x_2) f_1(x_1, x_2 + P(y)) = \mathbb{E}_{x_1, x_2}\bigl(f_0(x_1, x_2) \mathbb{E}_a f_1(x_1, a)\bigr) + O(p^{-1/2}).$$
- **Note**:
  The statement omits the hypothesis that $P(t) \in \mathbb{Q}(t)$ is non-constant ($P(t) \notin \mathbb{Q}$). When $P(t) = c \in \mathbb{Q}$ is constant (in particular, $P(t) = 0$), the left-hand side evaluates $f_1(x_1 + c, x_2)$ independently of $y$ rather than averaging over $a \in \mathbb{F}_p$. Taking $P(t) = 0$, $f_0(x_1, x_2) = e_p(-x_1)$, and $f_1(x_1, x_2) = e_p(x_1)$ for any prime $p$ gives left-hand side
  $$\mathbb{E}_{x_1, x_2, y} f_0(x_1, x_2) f_1(x_1, x_2) = \mathbb{E}_{x_1, x_2, y} 1 = 1$$
  while $\mathbb{E}_a e_p(a) = 0$ makes the main term $0$, leaving an error of norm $1 \neq O(p^{-1/2})$ for every prime $p$.
- **Lean counterexample**:
  `Papers.arxiv_2501_04887.counterexample_prop_two_terms_const` in `Papers/arxiv_2501_04887/TwoTermEigen.lean` proves that for `P = 0`, every `C : ℝ` fails the `O(p⁻¹/²)` bound for infinitely many primes `p`, producing explicit `1`-bounded `f₀, f₁ : ZMod p × ZMod p → ℂ` with `‖twoTermHorizOp 0 p f₀ f₁ - 𝔼 x₁ : ZMod p, 𝔼 x₂ : ZMod p, f₀ (x₁, x₂) * (𝔼 a : ZMod p, f₁ (a, x₂))‖ = 1 > C * p⁻¹/²`.
- **Formalization**:
  Add the non-constancy hypothesis `¬ ∃ c : ℚ, P = RatFunc.C c` (`P ∉ ℚ`). Under this hypothesis (which holds in the paper's applications to `P, Q, 1` linearly independent over `ℚ`, and is assumed in the cited Hong–Lim Proposition 5.1), both parts of Proposition 5.3 hold unconditionally (`prop_two_terms_first` and `prop_two_terms_second` in `Papers/arxiv_2501_04887/TwoTermEigen.lean`).

## Source & Attribution

- **Title**: *Uniform nonlinear Szemer\'{e}di theorem for corners in finite fields*
- **Author(s)**: Zi Li Lim
- **Copyright**: Copyright © 2025 Zi Li Lim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.04887 (`arXiv:2501.04887v1`); arXiv math.NT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete Lean 4 formalization of Zi Li Lim's preprint *Uniform nonlinear Szemerédi theorem for corners in finite fields* (`arXiv:2501.04887v1`), proved entirely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems or conjectures.

For any rational functions $P(t), Q(t) \in \mathbb{Q}(t)$ such that $P(t), Q(t), 1$ are $\mathbb{Q}$-linearly independent, Theorem 1.1 establishes the uniform asymptotic formula
$$\mathbb{E}_{x_1, x_2, y} f_0(x_1, x_2) f_1(x_1 + P(y), x_2) f_2(x_1, x_2 + Q(y)) = \mathbb{E}_{x_1, x_2}\bigl(f_0(x_1, x_2) \mathbb{E}_a f_1(a, x_2) \mathbb{E}_b f_2(x_1, b)\bigr) + O_{P,Q}(p^{-1/40960})$$
for all $1$-bounded functions $f_0, f_1, f_2 : \mathbb{F}_p^2 \to \mathbb{C}$, yielding Corollary 1.4 with power-saving density threshold $\delta = |A|/p^2 \ge C_0 p^{-1/122880}$ (and at least $c p^3 \delta^3$ corners, including non-degenerate corners).

## Module Map & Paper Correspondence

| Lean Module | Paper Section | Main Theorems & Definitions |
| --- | --- | --- |
| `Papers/arxiv_2501_04887/Defs.lean` | §2 (Convention) | `ratNum`, `ratDen`, `ratEval`, `nonPoleFinset`, `l2Norm`, `L2Norm`, `L4Norm`, `fourier2`, `diffOp`, `u2Vert`, `u2Horiz`, `u1Horiz`, `cornerOp`, `cornerMainTerm`, `rothVarietyFinset`, `rothVarietyCard` |
| `Papers/arxiv_2501_04887/DiscreteFourier.lean` | §2.2 | `stdAddChar_add_mul`, `stdAddChar_neg_eq_conj`, `fourier1_def`, `fourier1_inversion`, `fourier1_parseval`, `fourier2_inversion`, `fourier2_parseval`, `fourier2_trigonometric`, `fourier2_swap`, `parseval3` |
| `Papers/arxiv_2501_04887/FourierPET.lean` | §3 (Algebraic geometry PET induction) | `prop_PET`, `prop_Fourier1`, `prop_Fourier2`, `thm_PET`, `thm_PETdual` |
| `Papers/arxiv_2501_04887/RothJacobian.lean` | §4 Steps 1–2 | `rothJacMatrix`, `prop_Jac`, `rothD3Matrix` |
| `Papers/arxiv_2501_04887/RothLogDeriv.lean` | §4 Step 3 | `linearIndependent_deriv_logDeriv_of_linearIndependent`, `exists_nonPole_det2_ne_zero`, `exists_nonPole_d3_ne_zero` |
| `Papers/arxiv_2501_04887/RothSpreadingOut.lean` | §4 Spreading-out | `exists_goodPrime_modulus`, `card_filter_ratEval_eq_le`, `card_filter_jx_eq_zero_le`, `card_filter_d3_eq_zero_le` |
| `Papers/arxiv_2501_04887/RothSubvarieties.lean` | §4 Steps 1–2, 4, 8 | Cleared integer polynomial systems (`rothClearedPolys`, `zPrimeClearedPolys`, `xParamClearedPolys`, `wParamClearedPolys`), Jacobian rank bounds, and `ZMod p` open-locus bridges |
| `Papers/arxiv_2501_04887/RothFiberBounds.lean` | §4 Steps 4–8 | `roth_first_eight_eqs`, `card_roth_of_first_eight_mem`, `card_roth_of_last_eight_mem`, `card_xFiber_sp_le`, `card_wFiber_sp_le`, `card_zPrime_derivZero_le`, `card_roth_yi_zero_le` |
| `Papers/arxiv_2501_04887/DimensionEstimates.lean` | §4 Theorem 4.2 | `card_roth_gen_le`, `card_zPrime_gen_le`, `card_xFiber_le`, `card_zPrime_sp_le`, `card_wFiber_le`, `card_roth_y910_le`, `thm_dim` |
| `Papers/arxiv_2501_04887/TwoTermEigen.lean` | §5 (Degree lowering) | `IsFirstCoordEigenfunction`, `IsSecondCoordEigenfunction`, `prop_inverse_first`, `prop_inverse_second`, `prop_two_terms_first`, `prop_two_terms_second`, `counterexample_prop_two_terms_const`, `thm_degree_one` |
| `Papers/arxiv_2501_04887/DegreeLowering.lean` | §5 Theorem 5.4 | `dualF1`, `u2Horiz_to_u1Horiz_step`, `u1Horiz_dualF1_sq_eq_cornerOp`, `thm_degree_two`, `thm_degree_three`, `thm_degree` |
| `Papers/arxiv_2501_04887/Main.lean` | §1 (Theorem 1.1, Corollary 1.4) | `thm_main`, `cornerMainTerm_indicator_re_ge`, `cornerConfigFinset`, `cor_main`, `cor_main_nondegenerate`, and concrete witnesses `linearIndependent_X_X_sq_one`, `linearIndependent_cubic_example`, `linearIndependent_ratFunc_example`, `thm_main_X_X_sq`, `cor_main_X_X_sq`, `thm_main_ratFunc_example`, `cor_main_ratFunc_example` |
| `Papers/arxiv_2501_04887.lean` | — | Top-level re-export umbrella |

Reusable paper-independent infrastructure authored in `PaperLib/`:

- `PaperLib/Dynamics/NilfactorGowers/SubgroupBoxNorm.lean`: subgroup box norms `AddCommGroup.subgroupBoxNorm`, basic norm bounds, and coordinate-product specializations.
- `PaperLib/AlgebraicGeometry/LangWeilHypersurface/JacobianSmoothBound.lean`: uniform mod-`p` point-count bounds `O(p^{n - r})` on smooth open loci cut out by Jacobian rank `≥ r` (unparametric and parametric).

## Scope

- All formal results in `Papers/arxiv_2501_04887/` are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).
- One source discrepancy is documented in `## Formalization Notes`: Proposition 5.3 omits the tacit hypothesis that $P(t) \in \mathbb{Q}(t)$ is non-constant (`¬ ∃ c : ℚ, P = RatFunc.C c`), which is formally refuted for `P = 0` (`counterexample_prop_two_terms_const`) and repaired in `prop_two_terms_first` / `prop_two_terms_second`. All main theorems (`thm_dim`, `thm_degree`, `thm_main`, `cor_main`) already assume `LinearIndependent ℚ ![P, Q, 1]`, which implies both `P` and `Q` are non-constant.
