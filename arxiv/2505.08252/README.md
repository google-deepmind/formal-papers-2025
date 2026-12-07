# On the Cauchy Problem for the Langevin-Type Fractional Equation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yusuf Fayziev and Shakhnoza Jumaeva, *"On the Cauchy problem for the
Langevin-type fractional equation"* (`arXiv:2505.08252v1`), proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Reference source: Yusuf Fayziev and Shakhnoza Jumaeva, *"On the Cauchy problem for the
Langevin-type fractional equation"*, `arXiv:2505.08252v1` (`main.tex`).

### 1. Boundary Condition $\operatorname{Re} \beta > \lfloor \operatorname{Re} \gamma \rfloor_+ + 1$ in Lemma 2.4

- **Location**: `main.tex`, Section 2, Lemma 2.4 (lines 194–199).
- **Note**: Lemma 2.4 states that for $\operatorname{Re} \gamma > 0$, $\operatorname{Re} \beta > 0$, and $\lambda \in \mathbb{R}$, the Caputo fractional derivative satisfies
  $$D_t^\gamma\left(t^{\beta-1} E_{\alpha,\beta}(\lambda t^\alpha)\right) = t^{\beta-\gamma-1} E_{\alpha,\beta-\gamma}(\lambda t^\alpha).$$
  This identity holds in full complex generality ($\gamma \in \mathbb{C}$, $\operatorname{Re} \beta > 0$, $\lambda \in \mathbb{C}$) for the Riemann–Liouville differintegral ${}^{\mathrm{RL}}D_t^\gamma$ (`MeasureTheory.complexRLDifferintegral_cpow_mul_mittagLeffler`, along with real-order `MeasureTheory.riemannLiouvilleDeriv_cpow_mul_mittagLeffler_complex` and `MeasureTheory.riemannLiouvilleDeriv_rpow_mul_mittagLeffler`), and for the Caputo derivative $D_t^\gamma = I_{0^+}^{m-\gamma} \frac{\mathrm{d}^m}{\mathrm{d}t^m}$ ($m = \lfloor \operatorname{Re} \gamma \rfloor_+ + 1$) whenever $\operatorname{Re} \beta > m$ (in particular $\operatorname{Re} \beta > 1$ when $0 < \operatorname{Re} \gamma < 1$, since $s^{\beta - 1} E_{\alpha, \beta}(\lambda s^\alpha)$ vanishes at $s = 0$). However, at $\beta = 1$ (and for $0 < \operatorname{Re} \beta < 1$), $s^{\beta - 1} E_{\alpha, \beta}(\lambda s^\alpha)$ does not vanish at $s = 0$: for $\beta = 1$, $E_{\alpha, 1}(0) = 1$, so by Lemma 2.3
  $$D_t^\gamma E_{\alpha, 1}(\lambda t^\alpha) = \lambda t^{\alpha - \gamma} E_{\alpha, \alpha - \gamma + 1}(\lambda t^\alpha) = t^{-\gamma} E_{\alpha, 1 - \gamma}(\lambda t^\alpha) - \frac{t^{-\gamma}}{\Gamma(1 - \gamma)} \ne t^{-\gamma} E_{\alpha, 1 - \gamma}(\lambda t^\alpha).$$
- **Counterexample and formalization**: `Papers.arxiv_2505_08252.MeasureTheory.caputoDeriv_mittagLefflerOne_ne_riemannLiouvilleDeriv_witness` (`Papers/arxiv_2505_08252/MittagLefflerEstimates.lean`) proves that at $\alpha = \gamma = 1/2$, $\lambda = 1$, and $t = 1$, the Caputo derivative of $s \mapsto s^{1 - 1} E_{1/2, 1}(s^{1/2})$ equals $E_{1/2, 1}(1)$ whereas its Riemann–Liouville derivative equals $E_{1/2, 1/2}(1)$, and the two values are unequal. Full complex-order Caputo identities for $\operatorname{Re} \gamma \ge 0$ and $\operatorname{Re} \beta > \lfloor \operatorname{Re} \gamma \rfloor_+ + 1$ (and $0 < \operatorname{Re} \gamma < 1$, $\operatorname{Re} \beta > 1$) are proved in `MeasureTheory.complexCaputoDeriv_cpow_mul_mittagLeffler_of_lt_re` and `MeasureTheory.complexCaputoDeriv_cpow_mul_mittagLeffler_of_one_lt_re`, alongside real-$\gamma$ specializations `MeasureTheory.caputoDeriv_cpow_mul_mittagLeffler_of_one_lt_re`, `MeasureTheory.caputoDerivOrder_cpow_mul_mittagLeffler_of_lt_re`, `MeasureTheory.caputoDeriv_rpow_mul_mittagLeffler_of_one_lt`, and `MeasureTheory.caputoDeriv_ofReal_rpow_mul_mittagLeffler_of_one_lt`; for $\beta = 1$, the general-$\gamma$ corrected formula is proved for $\operatorname{Re} \gamma \ge 0$ and $\alpha > \lfloor \operatorname{Re} \gamma \rfloor_+$ in `MeasureTheory.complexCaputoDeriv_mittagLefflerOne_cpow` (with the $\gamma = \alpha$ eigenfunction case of Lemma 2.3 in `MeasureTheory.caputoDeriv_mittagLefflerOne_rpow`).

### 2. Regularity of $D_t^\alpha u$ for General Continuous Forcing $f \in C([0, T]; D(A^\varepsilon))$ in Definition 1.1 & Theorem 1.2

- **Location**: `main.tex`, Section 1, Definition 1.1 (lines 124–125) and Theorem 1.2 (lines 134–144), and Section 3 (lines 411–428).
- **Note**: In Section 1 (lines 99–102), the Caputo derivative of order $\rho \in (0, 1)$ is defined via the classical first derivative $D_t^\rho h(t) = I_t^{1-\rho} h'(t)$, and Definition 1.1 requires $D_t^\alpha u \in C([0, T]; H)$ and $D_t^\beta(D_t^\alpha u), D_t^\beta(A u) \in C((0, T]; H)$. For general $\psi \in H$ and $f \in C([0, T]; D(A^\varepsilon))$ without additional temporal differentiability of $f$ (or domain regularity $\psi \in D(A)$), the series
  $$g(t) = \sum_{k=1}^\infty \left[\psi_k E_{\alpha,1}(-\lambda_k t^\alpha) + \int_0^t f_k(\eta)(t - \eta)^{\beta - 1} E_{\alpha, \beta}(-\lambda_k(t - \eta)^\alpha)\,\mathrm{d}\eta\right] v_k$$
  belongs to $C([0, T]; H)$ and solves the regularized Caputo system with separated continuous regularized $\beta$-derivatives $dg, dAu \in C((0, T]; H)$ satisfying $\frac{\mathrm{d}}{\mathrm{d}t} I_{0^+}^{1-\alpha}(u - \varphi)(t) = g(t)$, $\frac{\mathrm{d}}{\mathrm{d}t} I_{0^+}^{1-\beta}(g - \psi)(t) = dg(t)$, $\frac{\mathrm{d}}{\mathrm{d}t} I_{0^+}^{1-\beta}(A u - A \varphi)(t) = dAu(t)$ on $(0, T)$, and $dg(t) + dAu(t) = f(t)$ on $(0, T]$, whereas the literal Bochner Caputo derivative $I_{0^+}^{1-\beta} g'(t)$ requires $g \in AC([0, T]; H)$ (which can fail when $f$ is merely continuous, e.g., for $A = \mathrm{id}$ on $\mathbb{C}$ with $\varphi = \psi = 0$ and a continuous non-differentiable forcing $f$).
- **Resolution in Formalization**: Both formulations are formalized in full:
  - `IsRegularizedHilbertLangevinSol` (`Papers/arxiv_2505_08252/HilbertLangevinRegularized.lean`) captures the regularized Caputo formulation with separated continuous regularized $\beta$-derivatives $dg, dAu \in C((0, T]; H)$ (`hilbertLangevinApplyBetaDeriv`) valid for all $\varphi \in D(A)$, $\psi \in H$, and $f \in C([0, T]; D(A^\varepsilon))$, with full existence (`hilbertLangevinSol_isRegularizedHilbertLangevinSol`) and uniqueness (`eq_hilbertLangevinSol_of_isRegularizedHilbertLangevinSol`).
  - `IsStrictHilbertLangevinSol` (`Papers/arxiv_2505_08252/HilbertLangevin.lean`) formalizes the literal Bochner Caputo formulation `caputoDeriv β 0 (caputoDeriv α 0 u)` and `caputoDeriv β 0 (Au)`, proving that every strict solution is a regularized solution (`IsStrictHilbertLangevinSol.toRegularized`), is unconditionally unique (`eq_hilbertLangevinSol_of_isStrictHilbertLangevinSol`), and exists literally for all $\varphi, \psi \in D(A)$ and homogeneous forcing $f = 0$ (`hilbertLangevinSol_isStrictHilbertLangevinSol_zero`, instantiated on an infinite-dimensional Sturm–Liouville operator in `sturmLiouville_wellPosed_witness`).
  - In `Papers/arxiv_2505_08252/HilbertLangevinStrict.lean`, literal Bochner Caputo strict existence (`IsStrictHilbertLangevinSol`) is also proved for all $\varphi, \psi \in D(A)$ and inhomogeneous differentiable forcing with $f(0) \in D(A^\varepsilon)$ and $f' \in C([0, T]; D(A^\varepsilon))$ (`hilbertLangevinSol_isStrictHilbertLangevinSol_of_hasDerivWithinAt`), in particular for $f \in C^1([0, T]; D(A^\varepsilon))$ (`hilbertLangevinSol_isStrictHilbertLangevinSol_of_contDiffOn`), together with a concrete nonzero-forcing Sturm–Liouville witness (`sturmLiouville_inhomog_strict_witness`).

### 3. Regularized-Caputo and Strict-Caputo Formulations in Lemma 2.5

- **Location**: `main.tex`, Section 2, Lemma 2.5 and Eq. (2.1) (the scalar auxiliary Cauchy problem, lines 202–218).
- **Note**: Lemma 2.5 assumes only $f \in C[0, T]$ with $0 < \alpha, \beta < 1$. When $\alpha + \beta < 1$, the explicit solution `Complex.scalarLangevinSol` need not belong to $AC([0, T]; \mathbb{C})$, and for general continuous $f \in C([0, T]; \mathbb{C})$ its Caputo derivative $D_t^\alpha y$ need not be differentiable.
- **Resolution in Formalization**:
  - In `Papers/arxiv_2505_08252/ScalarLangevin.lean`, full existence and uniqueness for all $f \in C([0, T]; \mathbb{C})$ are proved in the regularized Caputo sense `Complex.IsRegularizedScalarLangevinSol` (`Complex.scalarLangevinSol_isRegularizedScalarLangevinSol`, `Complex.eq_scalarLangevinSol_of_isRegularizedScalarLangevinSol`) with separated continuous regularized $\beta$-derivatives `dg, dy ∈ C((0, T]; ℂ)` (`Complex.scalarLangevinBetaDeriv`). For the literal Bochner Caputo formulation `Complex.IsStrictScalarLangevinSol`, `ScalarLangevin.lean` proves embedding into regularized solutions (`Complex.IsStrictScalarLangevinSol.toRegularized`) and unconditional uniqueness (`Complex.eq_scalarLangevinSol_of_isStrictScalarLangevinSol`).
  - In `Papers/arxiv_2505_08252/ScalarLangevinStrict.lean`, literal Bochner Caputo strict existence (`Complex.IsStrictScalarLangevinSol`) is proved whenever `f` is differentiable on $[0, T]$ with continuous derivative (`Complex.scalarLangevinSol_isStrictScalarLangevinSol_of_hasDerivWithinAt`), in particular for $f \in C^1([0, T]; \mathbb{C})$ (`Complex.scalarLangevinSol_isStrictScalarLangevinSol_of_contDiffOn`) and $f = 0$ (`Complex.scalarLangevinSol_isStrictScalarLangevinSol_zero`).

## Source & Attribution

- **Title**: *On the Cauchy problem for the Langevin-type fractional equation*
- **Author(s)**: Yusuf Fayziev, Shakhnoza Jumaeva
- **Copyright**: Copyright © 2025 Yusuf Fayziev, Shakhnoza Jumaeva (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.08252v1 (`arXiv:2505.08252v1`); DOI: https://doi.org/10.29229/uzmj.2025-2-10; Uzbek Math. J. 69 (2025) 109-118
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Overview

All definitions, lemmas, and theorems in `main.tex` are formalized
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in namespace
`Papers.arxiv_2505_08252`:

- **Eq. (1.1) & Definition 1.1**: Two-order Caputo fractional Langevin Cauchy problem (Eq. (1.1))
  $D_t^\beta(D_t^\alpha u(t)) + D_t^\beta(A u(t)) = f(t)$ ($0 < t \le T$), $u(+0) = \varphi$,
  $D_t^\alpha u(+0) = \psi$ for $0 < \alpha, \beta < 1$ and an unbounded positive self-adjoint
  operator $A : D(A) \to H$ with complete orthonormal eigenbasis $\{v_k\}_{k \in \mathbb{N}}$ and
  eigenvalues $\lambda_k > 0$, together with its solution notion (Definition 1.1).
- **Theorem 1.2 & Eq. (1.2)**: Explicit eigenfunction series solution `hilbertLangevinSol` (Eq. (1.2)),
  existence and uniqueness of regularized Caputo solutions (`IsRegularizedHilbertLangevinSol`)
  for all $\varphi \in D(A)$, $\psi \in H$, $0 < \varepsilon < 1$, and
  $f \in C([0, T]; D(A^\varepsilon))$, uniqueness of literal Bochner Caputo solutions
  (`IsStrictHilbertLangevinSol`), literal Bochner Caputo existence for all $\varphi, \psi \in D(A)$
  with homogeneous forcing $f = 0$ as well as inhomogeneous forcing with $f(0) \in D(A^\varepsilon)$
  and $f' \in C([0, T]; D(A^\varepsilon))$, and concrete infinite-dimensional Sturm–Liouville
  witnesses on $\ell^2(\mathbb{N}; \mathbb{C})$ with $\lambda_k = (k + 1)^2$.
- **Lemmas 2.1–2.6**: Mittag–Leffler decay estimates (Lemmas 2.1–2.2), Caputo derivative
  identities (Lemmas 2.3–2.4, including complex-order $\gamma$ and complex $(\beta, \lambda)$
  generalizations, the $\operatorname{Re} \beta > \lfloor \operatorname{Re} \gamma \rfloor_+ + 1$
  hypothesis repair, and the $\beta = 1$ identity and counterexample documented in `## Formalization Notes`),
  scalar two-order Caputo Langevin explicit solution with regularized and strict well-posedness
  (Lemma 2.5), and the fractional $D(A^\varepsilon)$ Duhamel energy estimate (Lemma 2.6, for all $\mu \in \mathbb{C}$).

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2505_08252/MittagLefflerEstimates.lean` | Lemmas 2.1–2.4, complex-order $(\gamma, \beta, \lambda)$ generalizations, higher-order Caputo identities, and $\beta = 1$ boundary identity & witness |
| `Papers/arxiv_2505_08252/HilbertOperatorCalculus.lean` | Spectral fractional powers $A^\varepsilon$, generalized Minkowski $L^2$ inequality, Hilbert AC calculus, and eigenbasis termwise Caputo differentiation |
| `Papers/arxiv_2505_08252/FractionalEnergyEstimate.lean` | Lemma 2.6 ($\mu \in \mathbb{C}$) and compact $\ell^2$ tail convergence |
| `Papers/arxiv_2505_08252/SpectralSeriesEstimates.lean` | Uniform Mittag–Leffler estimates and eigenfunction series tail bounds |
| `Papers/arxiv_2505_08252/ScalarLangevin.lean` | Lemma 2.5, scalar uniqueness, regularized scalar existence, and strict-to-regularized embedding |
| `Papers/arxiv_2505_08252/ScalarLangevinStrict.lean` | Strict literal Bochner Caputo scalar existence for $C^1$, continuously differentiable, and zero forcing |
| `Papers/arxiv_2505_08252/HilbertLangevinRegularized.lean` | Explicit series `hilbertLangevinSol` (Eq. (1.2)), `hilbertLangevinAlphaDeriv`, `hilbertLangevinApplyBetaDeriv`, $D(A)$ regularity, and Theorem 1.2 regularized well-posedness |
| `Papers/arxiv_2505_08252/HilbertLangevin.lean` | Literal Bochner Caputo `IsStrictHilbertLangevinSol`, uniqueness, homogeneous existence, and Sturm–Liouville non-vacuity witness |
| `Papers/arxiv_2505_08252/HilbertLangevinStrict.lean` | Inhomogeneous strict literal Bochner Caputo existence for differentiable and $C^1([0, T]; D(A^\varepsilon))$ forcing and nonzero-forcing Sturm–Liouville witness |

## Source-to-Lean Correspondence

| Compiled TeX Item | Lean Declaration(s) |
|:--- |:--- |
| Eq. (1.1) (Cauchy Problem) & Definition 1.1 | `IsStrictHilbertLangevinSol`, `IsRegularizedHilbertLangevinSol` |
| Theorem 1.2 & Eq. (1.2) (Series Formula) | `hilbertLangevinSol`, `hilbertLangevinAlphaDeriv`, `hilbertLangevinApplyBetaDeriv`, `hilbertLangevinSol_isRegularizedHilbertLangevinSol`, `eq_hilbertLangevinSol_of_isRegularizedHilbertLangevinSol`, `eq_hilbertLangevinSol_of_isStrictHilbertLangevinSol`, `hilbertLangevinSol_isStrictHilbertLangevinSol_zero`, `hilbertLangevinSol_isStrictHilbertLangevinSol_of_hasDerivWithinAt`, `hilbertLangevinSol_isStrictHilbertLangevinSol_of_contDiffOn`, `sturmLiouville_wellPosed_witness`, `sturmLiouville_inhomog_strict_witness` |
| Lemma 2.1 | `Complex.exists_norm_mittagLeffler_neg_uniform_le`, `Complex.exists_norm_mittagLeffler_neg_le`, `Real.exists_abs_mittagLeffler_neg_uniform_le`, `Real.exists_abs_mittagLeffler_neg_le` |
| Lemma 2.2 | `Complex.exists_norm_rpow_mul_mittagLeffler_neg_le_of_nonneg`, `Complex.exists_norm_rpow_mul_mittagLeffler_neg_le`, `Real.exists_abs_rpow_mul_mittagLeffler_neg_le_of_nonneg`, `Real.exists_abs_rpow_mul_mittagLeffler_neg_le` |
| Lemma 2.3 | `MeasureTheory.caputoDeriv_ofReal_mittagLefflerOne_rpow`, `MeasureTheory.caputoDeriv_cpow_mittagLefflerOne_rpow`, `MeasureTheory.caputoDeriv_mittagLefflerOne_rpow`, `MeasureTheory.caputoDerivOrder_mittagLefflerOne_rpow_pos` |
| Lemma 2.4 | `MeasureTheory.complexRLDifferintegral_cpow_mul_mittagLeffler`, `MeasureTheory.complexCaputoDeriv_cpow_mul_mittagLeffler_of_lt_re`, `MeasureTheory.complexCaputoDeriv_cpow_mul_mittagLeffler_of_one_lt_re`, `MeasureTheory.complexCaputoDeriv_mittagLefflerOne_cpow`, `MeasureTheory.caputoDeriv_cpow_mul_mittagLeffler_of_one_lt_re`, `MeasureTheory.caputoDerivOrder_cpow_mul_mittagLeffler_of_lt_re`, `MeasureTheory.caputoDeriv_rpow_mul_mittagLeffler_of_one_lt`, `MeasureTheory.caputoDeriv_ofReal_rpow_mul_mittagLeffler_of_one_lt`, `MeasureTheory.riemannLiouvilleDeriv_cpow_mul_mittagLeffler_complex`, `MeasureTheory.riemannLiouvilleDeriv_rpow_mul_mittagLeffler`, `MeasureTheory.caputoDeriv_mittagLefflerOne_ne_riemannLiouvilleDeriv_witness` |
| Lemma 2.5 | `Complex.scalarLangevinSol`, `Complex.scalarLangevinAlphaDeriv`, `Complex.scalarLangevinBetaDeriv`, `Complex.IsRegularizedScalarLangevinSol`, `Complex.scalarLangevinSol_isRegularizedScalarLangevinSol`, `Complex.eq_scalarLangevinSol_of_isRegularizedScalarLangevinSol`, `Complex.IsStrictScalarLangevinSol`, `Complex.IsStrictScalarLangevinSol.toRegularized`, `Complex.scalarLangevinSol_strict_deriv_data_of_hasDerivWithinAt`, `Complex.scalarLangevinSol_isStrictScalarLangevinSol_of_hasDerivWithinAt`, `Complex.scalarLangevinSol_isStrictScalarLangevinSol_of_contDiffOn`, `Complex.scalarLangevinSol_isStrictScalarLangevinSol_zero`, `Complex.eq_scalarLangevinSol_of_isStrictScalarLangevinSol` |
| Lemma 2.6 | `tsum_norm_mul_rpow_mittagLeffler_integral_le`, `tsum_norm_mul_rpow_mittagLeffler_integral_tail_le`, `exists_tsum_norm_mul_rpow_mittagLeffler_integral_tail_lt` |
