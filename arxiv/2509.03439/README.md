# Concentration Inequalities for Sub-Weibull Random Tensors (`arXiv:2509.03439v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Concentration Inequalities for Sub-Weibull Random Tensors*
- **Author(s)**: Yunfan Zhao
- **Copyright**: Copyright © 2026 Yunfan Zhao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.03439 (`arXiv:2509.03439v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This package formalizes the sound definitions, geometric bounds, Hanson–Wright quadratic-form concentration inequalities, and martingale quadratic decompositions in *Concentration Inequalities for Sub-Weibull Random Tensors* (`arXiv:2509.03439v2`), inside `namespace Papers.arxiv_2509_03439` and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Probabilistic setting and tensor setup** (Section 2, Definitions `def:2.1`–`def:2.4`; Section 4 `goodEvent`; Section 5 `def:5.1`): sub-Weibull Orlicz norms `IsSubWeibull` / `IsClassSAlpha` bridged to `ProbabilityTheory.psiOrliczNorm`, simple random tensors `simpleRandomTensor` / `IsSimpleRandomTensor` via `Matrix.outerProd` and `Matrix.tensorEuclideanEquiv`, Euclidean functions `IsEuclideanFunctionOf` / `IsEuclideanFunction` (including norm, orthogonal projection, and linear-marginal examples), `varianceProxy` and `operatorScale`, the partial-product good event `goodEvent`, and the natural tensor filtration `tensorFiltration` and martingale differences `tensorMartingaleDiff`, with an unconditional non-vacuity witness (`standing_nonvacuity_witness`).
- **Sub-Weibull Hanson–Wright inequality across the full range $0 < \alpha \le 2$** (Section 3, Theorem `thm:3.1`, `main.tex:178-183`): diagonal concentration for $0 < \alpha \le 2$, full sub-Gaussian Hanson–Wright at $\alpha = 2$, Bourgain selector decoupling in $L^p$ ($p \ge 1$), sub-exponential ($0 < \alpha \le 1$) and interpolation ($1 < \alpha < 2$) $2^k$-moment inductions via truncation and Herbst concentration on product spaces, symmetrization to centered coordinates, and the unified two-regime tail bound `hanson_wright_subWeibull` (and `hanson_wright_subWeibull_ge_one` on $1 \le \alpha \le 2$).
- **Geometry of high-dimensional sub-Weibull tensors** (Section 4, Lemma `lem:4.1` and Proposition `prop:4.2`): two-regime Euclidean norm concentration (`lemma_4_1_norm_concentration`) and the generalized maximal inequality on simple random tensors (`prop_4_2_generalized_maximal_inequality`).
- **Martingale analysis of Euclidean functions** (Section 5, Lemma `lem:5.2` and the sound pointwise bounds in Proposition `prop:5.4`): construction and $\mathcal{F}_k$-measurability, symmetry, and positive semidefiniteness of the conditional effective matrix $Q_k$ (`effectiveMatrix`), exact quadratic decomposition of Doob increments (`lem_5_2_quadratic_decomposition`), and unconditional pointwise bounds on $x_k^{\top} Q_k x_k$ and $\|Q_k\|_{\mathrm{op}}$ (`quadFormVec_effectiveMatrix_le`, `opNorm_effectiveMatrix_le`).
- **Counterexamples to literal claims in Sections 5–6**: formal standard-Lean-axioms disproofs of the literal statements of Theorem 5.3 (`thm:5.3`), Proposition 5.4 (`prop:5.4`), and Theorem 6.1 (`thm:6.1`); see `## Formalization Notes` below.

## Formalization Notes

During formalization of `main.tex` (`arXiv:2509.03439v2`), three literal statements in Sections 5 and 6 were found to admit counterexamples under all standing assumptions and are documented with standard-Lean-axioms disproofs in `Papers/arxiv_2509_03439/Counterexamples.lean`:

1. **Theorem 5.3 (`thm:5.3`, `main.tex:358-367`, `arXiv:2509.03439v2`)**:
   - *Manuscript statement*: For a martingale difference sequence $(\Delta_k)_{k=1}^d$ satisfying $\sum_{k=1}^d \mathbb{E}[\Delta_k^2 \mid \mathcal{F}_{k-1}] \le V$ a.s. and $\mathbb{P}(|\Delta_k| > u \mid \mathcal{F}_{k-1}) \le 2\exp(-(u/K)^\beta)$ a.s., the theorem asserts $\mathbb{P}(|\sum_{k=1}^d \Delta_k| > t) \le 2\exp(-t^2/(4V)) + 2 d \exp(-c(t/K)^\beta)$ with a universal constant $c > 0$.
   - *Counterexample*: Taking i.i.d. centered $\mathrm{Bernoulli}(1/d)$ increments ($\beta = 1$, $V = 1$, $K = 2/\log(2d)$, so $\sum \mathbb{E}[\Delta_k^2] \le 1$ and $\|\Delta_k\|_{\psi_1} \le K$), the sum $\sum_{k=1}^d \Delta_k$ has expectation $0$ and Poisson-type fluctuations of order $m$ with probability $\gtrsim (e m)^{-m}$, whereas for $t = m - 2$ and large $d$ the right-hand side decays as $2 e^{-(m-2)^2/4} + 2 d e^{-c(m-2)\log(2d)/2} \ll (em)^{-m}$. `Papers.arxiv_2509_03439.thm_5_3_literal_false` proves this for every $c > 0$.
   - *Downstream results not formalized (depend on `thm:5.3`)*: literal martingale-concentration conclusion of `thm:6.1` (`thm:6.1` itself is also negated as a conjunction).

2. **Proposition 5.4 (`prop:5.4`, `main.tex:404-409`, `arXiv:2509.03439v2`)**:
   - *Manuscript statement*: On the good event $\mathcal{E} = \{\omega : \max_k \prod_{j \neq k} \|x_j(\omega)\|_2 \le C_0 n^{(d-1)/2}\}$, the proposition asserts the conditional operator-norm bound $\|Q_k(\omega)\|_{\mathrm{op}} \le \|A\|^2 C_0^2 n^{d-1}$.
   - *Counterexample*: Because $\mathcal{E}$ only bounds $(d-1)$-fold products $\prod_{j \neq m} \|x_j(\omega)\|_2$ rather than prefix products $\prod_{j < k} \|x_j(\omega)\|_2$, a vanishing future mode can force all $(d-1)$-fold products to vanish even while a past mode is arbitrarily large, whereas $Q_k(\omega)$ integrates out future modes $j > k$ in expectation ($\prod_{j > k} \mathbb{E}[\|x_j\|_2^2] = n^{d-1-k}$). Choosing $n = 1$, $d = 3$, $A = \mathrm{id}$, $f(z) = \|z\|$, $k = 1$ (the middle mode), $M = 2 C_0$, and i.i.d. coordinates with the unit-variance ($\mathbb{E}[x_j^2] = 1$) symmetric three-point distribution on $\{-M, 0, M\}$ with probabilities $(1/(2M^2), 1 - 1/M^2, 1/(2M^2))$, the singleton event $S = \{\omega_0\}$ at $\omega_0 = (-M, 0, 0)$ has positive probability $\mu(S) = (1/(2M^2))(1 - 1/M^2)^2 > 0$ and satisfies $\omega_0 \in \mathcal{E}$ (all $2$-fold products vanish), yet $\|Q_1(\omega_0)\|_{\mathrm{op}} = M^2 \cdot \mathbb{E}[|x_2|^2] = 4 C_0^2 > C_0^2 = \|A\|^2 C_0^2 n^{d-1}$ for every $\alpha \in [1, 2]$ and $C_0 > 1$ (`Papers.arxiv_2509_03439.prop_5_4_literal_false`). The sound unconditional bounds `quadFormVec_effectiveMatrix_le` and `opNorm_effectiveMatrix_le` (in terms of $\prod_{j < k} \|x_j(\omega)\|_2^2 \cdot n^{d-1-k}$) are formalized in `MartingaleAnalysis.lean`.
   - *Downstream results not formalized (depend on `prop:5.4`)*: literal conditional operator-norm step in `thm:6.1` (`thm:6.1` itself is also negated).

3. **Theorem 6.1 (`thm:6.1`, `main.tex:465-471`, `arXiv:2509.03439v2`)**:
   - *Manuscript statement*: The second clause of Theorem 6.1 asserts $\mathbb{P}(\mathcal{E}^c) \le 2 d \exp(-c n^{\alpha/2})$ for a universal constant $c > 0$ depending only on $\alpha$ and $K$, uniformly over all $n, d \in \mathbb{N}$ and all simple random tensors of class $\mathcal{S}_\alpha$ with $\psi_\alpha$-norm $\le K$ (omitting the $d \le d_0(n, \alpha)$ regime restriction from Proposition `prop:4.2`).
   - *Counterexample*: Taking one coordinate per mode distributed as $\{-\sqrt{2}, 0, \sqrt{2}\}$ with probabilities $(1/4, 1/2, 1/4)$ and the remaining $n - 1$ coordinates as Rademacher $\pm 1$ variables yields centered, unit-variance independent coordinates with fixed $K = \sqrt{2}/(\log 2)^{1/\alpha}$. Then $\|x_j\|_2^2 - n \in \{-1, +1\}$ is Rademacher, so choosing $d = R s^2 + 1$ with $n = 4s$ large makes $\mathbb{P}(\prod_{j=1}^{d-1} \|x_j\|_2 > C_0 n^{(d-1)/2}) \ge (3/32)^R > 2 d \exp(-c n^{\alpha/2})$ for every $c > 0$, $\alpha \in [1, 2]$, and $C_0 > 1$ (`Papers.arxiv_2509_03439.thm_6_1_literal_false` and `Papers.arxiv_2509_03439.thm_6_1_literal_conjunction_false`).
   - *Downstream results not formalized (depend on `thm:6.1`)*: None (final main result in `main.tex`).

## Module Map

| File | Paper Coverage | Key Declarations (`namespace Papers.arxiv_2509_03439`) |
| :--- | :--- | :--- |
| `Papers/arxiv_2509_03439.lean` | Umbrella export | Publicly imports all 11 modules below |
| `Papers/arxiv_2509_03439/Basic.lean` | Section 2 (`def:2.1`–`def:2.4`), `goodEvent` (`prop:4.2`), Section 5 (`def:5.1`) | `IsSubWeibull`, `IsClassSAlpha`, `eOrliczPsiNorm_le_iff_integral_exp_le_two`, `simpleTensorVec`, `simpleRandomTensor`, `IsSimpleRandomTensor`, `IsEuclideanFunctionOf`, `IsEuclideanFunction`, `varianceProxy`, `operatorScale`, `goodEvent`, `tensorSigma`, `tensorFiltration`, `tensorMartingaleDiff` |
| `Papers/arxiv_2509_03439/HansonWrightBase.lean` | Section 3 shared infrastructure (`0 < α ≤ 2`) | `hanson_wright_diag_tail`, `hanson_wright_alpha_two`, `selector_coupled_eq_decoupled_abs_pow`, `rpow_integral_quadForm_offDiag_le_decoupled`, `hanson_wright_offDiag_tail_of_moments`, `hanson_wright_of_diag_and_offDiag` |
| `Papers/arxiv_2509_03439/HansonWrightSubExp.lean` | Section 3, `thm:3.1` (`0 < α ≤ 1`) | `offDiagMomentConst`, `hanson_wright_offDiag_moments_subExp`, `hanson_wright_offDiag_tail_subExp`, `hanson_wright_subExp` |
| `Papers/arxiv_2509_03439/HansonWrightInterpPrep.lean` | Section 3, `thm:3.1` (`1 < α < 2` prep) | `lpVecNorm`, `alphaConj`, `cLinInterp`, `boxEnt`, `fClamp`, `fClampInf`, `linear_lp_moment_bound_interp`, `herbst_lp_pos_bound` |
| `Papers/arxiv_2509_03439/HansonWrightInterpTrunc.lean` | Section 3, `thm:3.1` (`1 < α < 2` truncation) | `truncY`, `truncZ`, `cDiagInterp`, `cExpY`, `cTailZ`, `diag_centered_lp_bound`, `expected_lpVecNorm_truncY_le`, `herbst_lp_truncY_le`, `tail_truncZ_expected_sq_le` |
| `Papers/arxiv_2509_03439/HansonWrightInterpMoments.lean` | Section 3, `thm:3.1` (`1 < α < 2` symmetric induction) | `cInterpSymm`, `cInterpSymm_pos`, `hanson_wright_offDiag_moments_interp_symm` |
| `Papers/arxiv_2509_03439/HansonWrightInterp.lean` | Section 3, `thm:3.1` (`1 < α < 2` symmetrization & tail) | `interpOffDiagMomentConst`, `interpOffDiagMomentConst_pos`, `hanson_wright_offDiag_moments_interp`, `hanson_wright_offDiag_tail_interp`, `hanson_wright_interp` |
| `Papers/arxiv_2509_03439/HansonWright.lean` | Section 3, Theorem 3.1 (`thm:3.1`, `0 < α ≤ 2`) | `hanson_wright_diag_tail_bound`, `hanson_wright_offDiag_tail_lt_two`, `hanson_wright_subWeibull`, `hanson_wright_subWeibull_ge_one` |
| `Papers/arxiv_2509_03439/TensorGeometry.lean` | Section 4 (`lem:4.1`, `prop:4.2`) | `lemma_4_1_norm_concentration`, `measureReal_abs_norm_sub_sqrt_ge_rpow_le`, `memOrliczPsi_norm_sub_sqrt`, `integral_norm_sub_sqrt_le_zero`, `prop_4_2_generalized_maximal_inequality` |
| `Papers/arxiv_2509_03439/MartingaleAnalysis.lean` | Section 5 (`lem:5.2`, sound `prop:5.4` bounds) | `simpleTensorSlice`, `simpleTensorWith`, `effectiveMatrix`, `effectiveMatrix_isSymm`, `effectiveMatrix_posSemidef`, `lem_5_2_quadratic_decomposition`, `quadFormVec_effectiveMatrix_le`, `opNorm_effectiveMatrix_le` |
| `Papers/arxiv_2509_03439/Counterexamples.lean` | Section 2 remarks, non-vacuity witness, Sections 5–6 counterexamples | `norm_isEuclideanFunction`, `proj_isEuclideanFunction`, `abs_inner_isEuclideanFunction`, `standing_nonvacuity_witness`, `thm_5_3_literal_false`, `prop_5_4_literal_false`, `thm_6_1_literal_false`, `thm_6_1_literal_conjunction_false` |

## Upstream PaperLib Modules

This formalization imports reusable paper-independent modules from `PaperLib`:

- `PaperLib/LinearAlgebra/TensorProduct/OuterProduct.lean`
- `PaperLib/Probability/Concentration/HansonWright/Basic.lean`
- `PaperLib/Probability/Concentration/HansonWright/Orlicz.lean`
- `PaperLib/Probability/Concentration/Quadratic/HansonWrightBound.lean`
- `PaperLib/Probability/Concentration/SubWeibullSum.lean`
- `PaperLib/Probability/Moments/OrliczPsiNorm.lean`
- `PaperLib/Probability/Moments/SubGaussianMoments.lean`
- `PaperLib/Probability/Moments/SubWeibullMomentsExt.lean`
