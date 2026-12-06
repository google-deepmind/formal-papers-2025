# On the Cauchy Problem for the Langevin-Type Fractional Equation

Lean 4 formalization of Yusuf Fayziev and Shakhnoza Jumaeva, *"On the Cauchy problem for the
Langevin-type fractional equation"* (`arXiv:2505.08252`), proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Reference source: Yusuf Fayziev and Shakhnoza Jumaeva, *"On the Cauchy problem for the
Langevin-type fractional equation"*, `arXiv:2505.08252` (`main.tex`).

### 1. Boundary Condition $\beta > 1$ and Real-Parameter Scope in Lemma 2.4

- **Location**: `main.tex`, Section 2, Lemma 2.4 (lines 194–199).
- **Note**: Lemma 2.4 states that for $\operatorname{Re} \gamma > 0$, $\operatorname{Re} \beta > 0$, and $\lambda \in \mathbb{R}$, the Caputo fractional derivative satisfies
  $$D_t^\gamma\left(t^{\beta-1} E_{\alpha,\beta}(\lambda t^\alpha)\right) = t^{\beta-\gamma-1} E_{\alpha,\beta-\gamma}(\lambda t^\alpha).$$
  This identity holds for the Riemann–Liouville fractional derivative ${}^{\mathrm{RL}}D_t^\gamma$ across $\beta > 0$ (`MeasureTheory.riemannLiouvilleDeriv_rpow_mul_mittagLeffler`), and for the Caputo derivative $D_t^\gamma = I_{0^+}^{1-\gamma} \frac{\mathrm{d}}{\mathrm{d}t}$ whenever $\beta > 1$ (since $s^{\beta - 1} E_{\alpha, \beta}(\lambda s^\alpha)$ vanishes at $s = 0$). However, at $\beta = 1$ (and for $0 < \beta < 1$), $s^{\beta - 1} E_{\alpha, \beta}(\lambda s^\alpha)$ does not vanish at $s = 0$: for $\beta = 1$, $E_{\alpha, 1}(0) = 1$, so by Lemma 2.3
  $$D_t^\gamma E_{\alpha, 1}(\lambda t^\alpha) = \lambda t^{\alpha - \gamma} E_{\alpha, \alpha - \gamma + 1}(\lambda t^\alpha) = t^{-\gamma} E_{\alpha, 1 - \gamma}(\lambda t^\alpha) - \frac{t^{-\gamma}}{\Gamma(1 - \gamma)} \ne t^{-\gamma} E_{\alpha, 1 - \gamma}(\lambda t^\alpha).$$
  In addition, the Lean formalization restricts the fractional orders $\operatorname{Re} \gamma > 0$ and $\operatorname{Re} \beta > 0$ to real parameters $\gamma \in (0, 1)$ (matching Section 1's definition of $D_t^\rho$ for $\rho \in (0, 1)$) and real $\beta$ ($\beta > 0$ for Riemann–Liouville and $\beta > 1$ for Caputo), while generalizing $\lambda$ to $\mathbb{C}$ (with real specializations).
- **Counterexample and formalization**: `Papers.arxiv_2505_08252.MeasureTheory.caputoDeriv_mittagLefflerOne_ne_riemannLiouvilleDeriv_witness` (`Papers/arxiv-2505.08252/MittagLefflerEstimates.lean`) proves that at $\alpha = \gamma = 1/2$, $\lambda = 1$, and $t = 1$, the Caputo derivative of $s \mapsto s^{1 - 1} E_{1/2, 1}(s^{1/2})$ equals $E_{1/2, 1}(1)$ whereas its Riemann–Liouville derivative equals $E_{1/2, 1/2}(1)$, and the two values are unequal. For $\beta > 1$, the exact Caputo formula is proved in `MeasureTheory.caputoDeriv_rpow_mul_mittagLeffler_of_one_lt` and `MeasureTheory.caputoDeriv_ofReal_rpow_mul_mittagLeffler_of_one_lt`, and for $\beta = 1$ the corrected formula is proved in `MeasureTheory.caputoDeriv_mittagLefflerOne_rpow`.

### 2. Regularity of $D_t^\alpha u$ for General Continuous Forcing $f \in C([0, T]; D(A^\varepsilon))$ in Definition 1.1 & Theorem 1.2

- **Location**: `main.tex`, Section 1, Definition 1.1 (lines 124–125) and Theorem 1.2 (lines 134–144), and Section 3 (lines 411–428).
- **Note**: In Section 1 (lines 99–102), the Caputo derivative of order $\rho \in (0, 1)$ is defined via the classical first derivative $D_t^\rho h(t) = I_t^{1-\rho} h'(t)$, and Definition 1.1 requires $D_t^\alpha u \in C([0, T]; H)$ and $D_t^\beta(D_t^\alpha u) \in C((0, T]; H)$. For general $\psi \in H$ and $f \in C([0, T]; D(A^\varepsilon))$ without additional temporal differentiability of $f$ (or domain regularity $\psi \in D(A)$), the series
  $$g(t) = \sum_{k=1}^\infty \left[\psi_k E_{\alpha,1}(-\lambda_k t^\alpha) + \int_0^t f_k(\eta)(t - \eta)^{\beta - 1} E_{\alpha, \beta}(-\lambda_k(t - \eta)^\alpha)\,\mathrm{d}\eta\right] v_k$$
  belongs to $C([0, T]; H)$ and solves the regularized Caputo system $\frac{\mathrm{d}}{\mathrm{d}t} I_{0^+}^{1-\alpha}(u - \varphi)(t) = g(t)$ and $\frac{\mathrm{d}}{\mathrm{d}t}[I_{0^+}^{1-\beta}(g - \psi) + I_{0^+}^{1-\beta}(A u - A \varphi)](t) = f(t)$ on $(0, T)$, whereas the literal Bochner Caputo derivative $I_{0^+}^{1-\beta} g'(t)$ requires $g \in AC([0, T]; H)$ (which can fail when $f$ is merely continuous, e.g., for $A = \mathrm{id}$ on $\mathbb{C}$ with $\varphi = \psi = 0$ and a continuous non-differentiable forcing $f$).
- **Resolution in Formalization**: Both formulations are formalized in full:
  - `IsRegularizedHilbertLangevinSol` (`Papers/arxiv-2505.08252/HilbertLangevinRegularized.lean`) captures the integrated/regularized Caputo formulation valid for all $\varphi \in D(A)$, $\psi \in H$, and $f \in C([0, T]; D(A^\varepsilon))$, with full existence (`hilbertLangevinSol_isRegularizedHilbertLangevinSol`) and uniqueness (`eq_hilbertLangevinSol_of_isRegularizedHilbertLangevinSol`).
  - `IsStrictHilbertLangevinSol` (`Papers/arxiv-2505.08252/HilbertLangevin.lean`) formalizes the literal Bochner Caputo formulation `caputoDeriv β 0 (caputoDeriv α 0 u)`, proving that every strict solution is a regularized solution (`IsStrictHilbertLangevinSol.toRegularized`), is unconditionally unique (`eq_hilbertLangevinSol_of_isStrictHilbertLangevinSol`), and exists literally for all $\varphi, \psi \in D(A)$ and homogeneous forcing $f = 0$ (`hilbertLangevinSol_isStrictHilbertLangevinSol_zero`, instantiated on an infinite-dimensional Sturm–Liouville operator in `sturmLiouville_wellPosed_witness`).

### 3. Regularized-Caputo Formulation and Uniqueness-Only Strict Coverage in Lemma 2.5

- **Location**: `main.tex`, Section 2, Lemma 2.5 and Eq. (2.1) (the scalar auxiliary Cauchy problem, lines 202–218).
- **Note**: Lemma 2.5 assumes only $f \in C[0, T]$ with $0 < \alpha, \beta < 1$. When $\alpha + \beta < 1$, the explicit solution `Complex.scalarLangevinSol` need not belong to $AC([0, T]; \mathbb{C})$, and for general continuous $f \in C([0, T]; \mathbb{C})$ its Caputo derivative $D_t^\alpha y$ need not be differentiable.
- **Resolution in Formalization**: In `Papers/arxiv-2505.08252/ScalarLangevin.lean`, full existence and uniqueness for all $f \in C([0, T]; \mathbb{C})$ are proved in the regularized Caputo sense `Complex.IsRegularizedScalarLangevinSol` (`Complex.scalarLangevinSol_isRegularizedScalarLangevinSol`, `Complex.eq_scalarLangevinSol_of_isRegularizedScalarLangevinSol`). For the literal Bochner Caputo formulation `Complex.IsStrictScalarLangevinSol`, the formalization proves embedding into regularized solutions (`Complex.IsStrictScalarLangevinSol.toRegularized`) and unconditional uniqueness (`Complex.eq_scalarLangevinSol_of_isStrictScalarLangevinSol`), without proving strict scalar existence for general continuous $f$ in `ScalarLangevin.lean`.

## Source & Attribution

- **Title**: *On the Cauchy problem for the Langevin-type fractional equation*
- **Author(s)**: Yusuf Fayziev, Shakhnoza Jumaeva
- **Copyright**: Copyright © 2025 Yusuf Fayziev, Shakhnoza Jumaeva (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.08252v2 (`arXiv:2505.08252v2`); DOI: https://doi.org/10.29229/uzmj.2025-2-10; Uzbek Math. J. 69 (2025) 109-118
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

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
  (`IsStrictHilbertLangevinSol`), literal Bochner Caputo existence for homogeneous forcing $f = 0$
  with $\varphi, \psi \in D(A)$, and a concrete infinite-dimensional Sturm–Liouville witness on
  $\ell^2(\mathbb{N}; \mathbb{C})$ with $\lambda_k = (k + 1)^2$.
- **Lemmas 2.1–2.6**: Mittag–Leffler decay estimates (Lemmas 2.1–2.2), Caputo derivative
  identities (Lemmas 2.3–2.4, including the $\beta > 1$ hypothesis repair and $\beta = 1$
  counterexample documented in `## Formalization Notes`), scalar two-order Caputo Langevin explicit solution
  and regularized well-posedness (Lemma 2.5), and the fractional $D(A^\varepsilon)$ Duhamel energy estimate
  (Lemma 2.6).

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv-2505.08252.lean` | Top-level umbrella re-exporting all submodules |
| `Papers/arxiv-2505.08252/MittagLefflerEstimates.lean` | Lemmas 2.1–2.4 and $\beta = 1$ boundary witness |
| `Papers/arxiv-2505.08252/HilbertOperatorCalculus.lean` | Spectral fractional powers $A^\varepsilon$, generalized Minkowski $L^2$ inequality, Hilbert AC calculus, and eigenbasis termwise Caputo differentiation |
| `Papers/arxiv-2505.08252/FractionalEnergyEstimate.lean` | Lemma 2.6 and compact $\ell^2$ tail convergence |
| `Papers/arxiv-2505.08252/SpectralSeriesEstimates.lean` | Uniform Mittag–Leffler estimates and eigenfunction series tail bounds |
| `Papers/arxiv-2505.08252/ScalarLangevin.lean` | Lemma 2.5, scalar uniqueness, and regularized scalar existence |
| `Papers/arxiv-2505.08252/HilbertLangevinRegularized.lean` | Explicit series `hilbertLangevinSol` (Eq. (1.2)), `hilbertLangevinAlphaDeriv`, $D(A)$ regularity, and Theorem 1.2 regularized well-posedness |
| `Papers/arxiv-2505.08252/HilbertLangevin.lean` | Literal Bochner Caputo `IsStrictHilbertLangevinSol`, uniqueness, homogeneous existence, and Sturm–Liouville non-vacuity witness |

## Source-to-Lean Correspondence

| Compiled TeX Item | Lean Declaration(s) |
|:--- |:--- |
| Eq. (1.1) (Cauchy Problem) & Definition 1.1 | `IsStrictHilbertLangevinSol`, `IsRegularizedHilbertLangevinSol` |
| Theorem 1.2 & Eq. (1.2) (Series Formula) | `hilbertLangevinSol`, `hilbertLangevinAlphaDeriv`, `hilbertLangevinSol_isRegularizedHilbertLangevinSol`, `eq_hilbertLangevinSol_of_isRegularizedHilbertLangevinSol`, `eq_hilbertLangevinSol_of_isStrictHilbertLangevinSol`, `hilbertLangevinSol_isStrictHilbertLangevinSol_zero`, `sturmLiouville_wellPosed_witness` |
| Lemma 2.1 | `Complex.exists_norm_mittagLeffler_neg_uniform_le`, `Complex.exists_norm_mittagLeffler_neg_le`, `Real.exists_abs_mittagLeffler_neg_uniform_le`, `Real.exists_abs_mittagLeffler_neg_le` |
| Lemma 2.2 | `Complex.exists_norm_rpow_mul_mittagLeffler_neg_le_of_nonneg`, `Complex.exists_norm_rpow_mul_mittagLeffler_neg_le`, `Real.exists_abs_rpow_mul_mittagLeffler_neg_le_of_nonneg`, `Real.exists_abs_rpow_mul_mittagLeffler_neg_le` |
| Lemma 2.3 | `MeasureTheory.caputoDeriv_ofReal_mittagLefflerOne_rpow`, `MeasureTheory.caputoDeriv_cpow_mittagLefflerOne_rpow`, `MeasureTheory.caputoDeriv_mittagLefflerOne_rpow`, `MeasureTheory.caputoDerivOrder_mittagLefflerOne_rpow_pos` |
| Lemma 2.4 | `MeasureTheory.caputoDeriv_rpow_mul_mittagLeffler_of_one_lt`, `MeasureTheory.caputoDeriv_ofReal_rpow_mul_mittagLeffler_of_one_lt`, `MeasureTheory.riemannLiouvilleDeriv_rpow_mul_mittagLeffler`, `MeasureTheory.caputoDeriv_mittagLefflerOne_ne_riemannLiouvilleDeriv_witness` |
| Lemma 2.5 | `Complex.scalarLangevinSol`, `Complex.scalarLangevinSol_isRegularizedScalarLangevinSol`, `Complex.eq_scalarLangevinSol_of_isRegularizedScalarLangevinSol`, `Complex.IsStrictScalarLangevinSol`, `Complex.IsStrictScalarLangevinSol.toRegularized`, `Complex.eq_scalarLangevinSol_of_isStrictScalarLangevinSol` |
| Lemma 2.6 | `tsum_norm_mul_rpow_mittagLeffler_integral_le`, `tsum_norm_mul_rpow_mittagLeffler_integral_tail_le`, `exists_tsum_norm_mul_rpow_mittagLeffler_integral_tail_lt` |
