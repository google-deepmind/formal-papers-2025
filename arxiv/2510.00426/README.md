# Homogeneous fractional integral operators on weighted Lebesgue, Morrey and Campanato spaces (`arXiv:2510.00426v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following formalization notes document the global-integrability repairs and convention clarifications relative to the compiled LaTeX source `Yang2.tex` of Jingliang Du and Hua Wang, *"Homogeneous fractional integral operators on weighted Lebesgue, Morrey and Campanato spaces"* (`arXiv:2510.00426v1`). Each global-integrability discrepancy is verified by a compiling Lean 4 counterexample on $\mathbb{R}^2$ in `Papers/arxiv_2510_00426/Examples.lean` and repaired in the formalization.

---

### 1. Global $L^1(\mathbb{R}^n)$ Integrability in Weighted Morrey and Campanato Spaces

- **Source location**: `Yang2.tex`, Section 1, weighted Morrey space $\mathcal{M}^{p,\kappa}(\omega, \nu)$ (line 151, in contrast to `"locally integrable functions"` on line 141), Definition 1.4 (lines 174–181), and Definition 1.5 (lines 183–190) (`arXiv:2510.00426v1`).
- **Note**: Line 151 and Definitions 1.4 and 1.5 define the weighted Morrey space $\mathcal{M}^{p,\kappa}(\omega, \nu)$ and the Campanato spaces $\mathcal{C}^{\gamma,\ell}_\omega$ and $\mathcal{C}^{\gamma,\ell}(\nu)$ as sets of "all integrable functions" on $\mathbb{R}^n$ (i.e., $L^1(\mathbb{R}^n)$) with finite seminorm, rather than locally integrable functions $L^1_{\mathrm{loc}}(\mathbb{R}^n)$. However, nonzero functions in Morrey and Campanato spaces—and in particular fractional integrals $T_{\Omega,\alpha} f$ of nonzero nonnegative compactly supported functions—need not belong to $L^1(\mathbb{R}^n)$ because $|T_{\Omega,\alpha} f(x)| \gtrsim |x|^{-(n-\alpha)}$ as $|x| \to \infty$ (with $n - \alpha < n$).
- **Lean counterexamples**:
  - `Papers.arxiv_2510_00426.not_integrable_one_add_norm_inv` in `Papers/arxiv_2510_00426/Examples.lean` proves that $f(y) = (1 + |y|)^{-1} \in \mathcal{M}^{3/2, 1/3}(\mathbb{R}^2)$ satisfies `¬ Integrable (fun y ↦ (1 + ‖y‖)⁻¹) volume`.
  - `Papers.arxiv_2510_00426.counterexample_homogFracIntegral_ball_not_integrable` in `Papers/arxiv_2510_00426/Examples.lean` proves that on $\mathbb{R}^2$ with $\Omega \equiv 1$, $\alpha = 1$, and $f = \mathbf{1}_{B(0, 1)}$, the Riesz potential $T_{1,1} f$ satisfies $T_{1,1} f(x) \ge \frac{2}{3} m(B(0, 1)) |x|^{-1}$ for $|x| > 2$ and therefore `¬ Integrable (homogFracIntegral (fun _ ↦ 1) 1 ((Metric.ball 0 1).indicator 1)) volume`.
- **Formalization**: In `Papers/arxiv_2510_00426/Defs.lean`, `MemWeightedMorrey`, `MemCampanatoRespectWeight`, and `MemWeightedCampanato` require `LocallyIntegrable · volume` together with finiteness of the respective seminorms, matching the standard Morrey and Campanato space definitions (`Yang2.tex:141`) and ensuring that constant functions, Morrey functions such as $(1 + |y|)^{-1}$, and fractional integrals $T_{\Omega,\alpha} f$ belong to the respective spaces.

---

### 2. Everywhere Divergence of the Unmodified Integral $T_{\Omega,\alpha} f(x)$ in Theorem 2.3

- **Source location**: `Yang2.tex`, Section 2, Theorem 2.3 (line 234) and Section 4 (lines 428–619) (`arXiv:2510.00426v1`).
- **Note**: Theorem 2.3 states boundedness of the unmodified homogeneous fractional integral operator
  $$T_{\Omega,\alpha} f(x) := \int_{\mathbb{R}^n} \frac{\Omega(x - y)}{|x - y|^{n - \alpha}} f(y)\,dy$$
  for all $f \in L^p(\omega^p)$ with $n / \alpha < p < \infty$ and $\omega^{s'} \in A(p / s', \infty)$. When $p > n / \alpha$, the kernel $|x - y|^{-(n - \alpha)}$ fails to belong to $L^{p'}(\mathbb{R}^n)$ at infinity (since $(n - \alpha) p' < n$), so the raw integral defining $T_{\Omega,\alpha} f(x)$ diverges everywhere on $\mathbb{R}^n$ for general $f \in L^p(\omega^p)$.
- **Lean counterexample**: `Papers.arxiv_2510_00426.counterexample_thm1_unmodified_everywhere_divergent` in `Papers/arxiv_2510_00426/Examples.lean` verifies all hypotheses of Theorem 2.3 on $\mathbb{R}^2$ for $\alpha = 1$, $s = \infty$, $\beta = 1$, $\ell = 1$, $p = 3$, $\Omega \equiv 1$, $\omega \equiv 1$, and $f(y) = (1 + |y|)^{-1} \in L^3(\mathbb{R}^2)$, and proves that for every $x \in \mathbb{R}^2$, `¬ Integrable (fun y ↦ 1 / ‖x - y‖ ^ ((2 : ℝ) - 1) * (1 + ‖y‖)⁻¹) volume`.
- **Formalization**: Following Ding and Lu (reference `[4]` in the paper), `Papers/arxiv_2510_00426/Theorem1.lean` establishes Theorem 2.3 in two complementary forms:
  1. `modifiedHomogFracIntegral_memCampanatoRespectWeight` proves almost-everywhere well-definedness and $L^p(\omega^p) \to \mathcal{C}^{\gamma,\ell}_\omega$ boundedness on all of $L^p(\omega^p)$ for the modified operator
     $$\widetilde{T}_{\Omega,\alpha} f(x) := \int_{\mathbb{R}^n} \left(\frac{\Omega(x - y)}{|x - y|^{n - \alpha}} - \frac{\Omega(-y)}{|y|^{n - \alpha}} \chi_{\{|y| \ge 1\}}(y)\right) f(y)\,dy.$$
  2. `homogFracIntegral_memCampanatoRespectWeight_of_support` proves almost-everywhere well-definedness and the same uniform $L^p(\omega^p) \to \mathcal{C}^{\gamma,\ell}_\omega$ seminorm bound for the unmodified operator $T_{\Omega,\alpha}$ on all boundedly supported functions $f \in L^p(\omega^p)$.

---

### 3. Everywhere Divergence of the Unmodified Integral $T_{\Omega,\alpha} f(x)$ in Theorem 2.5

- **Source location**: `Yang2.tex`, Section 2, Theorem 2.5 (line 246) and Section 5 (lines 623–805) (`arXiv:2510.00426v1`).
- **Note**: Theorem 2.5 states boundedness of the unmodified operator $T_{\Omega,\alpha}$ on the entire weighted Morrey space $\mathcal{M}^{p,\kappa}(\omega^p, \omega^q)$ when $p / q < \kappa < 1$. Because $\kappa > p / q = 1 - \alpha p / n$ permits slower decay at infinity than $L^{n / \alpha}(\mathbb{R}^n)$, the unmodified integral defining $T_{\Omega,\alpha} f(x)$ again diverges everywhere on $\mathbb{R}^n$ for general $f \in \mathcal{M}^{p,\kappa}(\omega^p, \omega^q)$.
- **Lean counterexample**: `Papers.arxiv_2510_00426.counterexample_thm2_unmodified_everywhere_divergent` in `Papers/arxiv_2510_00426/Examples.lean` verifies all hypotheses of Theorem 2.5 on $\mathbb{R}^2$ for $\alpha = 1$, $s = \infty$, $\beta = 1$, $\ell = 1$, $p = 3 / 2$, $q = 6$, $\kappa = 1 / 3$, $\Omega \equiv 1$, $\omega \equiv 1$, and $f(y) = (1 + |y|)^{-1} \in \mathcal{M}^{3/2, 1/3}(\mathbb{R}^2)$, and proves that for every $x \in \mathbb{R}^2$, `¬ Integrable (fun y ↦ 1 / ‖x - y‖ ^ ((2 : ℝ) - 1) * (1 + ‖y‖)⁻¹) volume`.
- **Formalization**: `Papers/arxiv_2510_00426/Theorem2.lean` establishes Theorem 2.5 in two complementary forms:
  1. `modifiedHomogFracIntegral_memWeightedCampanato` proves almost-everywhere well-definedness and $\mathcal{M}^{p,\kappa}(\omega^p, \omega^q) \to \mathcal{C}^{\gamma_*,\ell}(\omega^q)$ boundedness on all of $\mathcal{M}^{p,\kappa}(\omega^p, \omega^q)$ for $\widetilde{T}_{\Omega,\alpha}$.
  2. `homogFracIntegral_memWeightedCampanato_of_support` proves almost-everywhere well-definedness and the same uniform $\mathcal{M}^{p,\kappa}(\omega^p, \omega^q) \to \mathcal{C}^{\gamma_*,\ell}(\omega^q)$ seminorm bound for the unmodified operator $T_{\Omega,\alpha}$ on all boundedly supported functions $f \in \mathcal{M}^{p,\kappa}(\omega^p, \omega^q)$.

---

### 4. Sphere Measure, $L^\infty$-Rotation Modulus, Dimension Range, and Redundant Hypotheses

- **Source locations**: `Yang2.tex`, Section 1 (line 62), Section 2 (Definition 2.1, Eq. (2.2) on line 219; Theorems 2.3 and 2.5 on lines 234 and 246), and Section 3 (Lemma 3.1, lines 287–288) (`arXiv:2510.00426v1`).
- **Unnormalized Hausdorff sphere measure (`Defs.lean`, `sphereMeasure`)**: Line 62 describes $d\sigma$ as "the normalized Lebesgue measure" on $\mathbb{S}^{n-1}$, while the polar-coordinate calculation in Lemma 3.1 (lines 287–288) uses the unnormalized surface measure $dx = \varrho^{n-1}\,d\varrho\,d\sigma(x')$ without an extra $|\mathbb{S}^{n-1}|$ factor. Accordingly, `sphereMeasure n` is defined as the unnormalized $(n - 1)$-dimensional Euclidean Hausdorff surface measure `(μHE[n - 1]).restrict (Metric.sphere 0 1)` (total mass $|\mathbb{S}^{n-1}| = 2\pi^{n/2}/\Gamma(n/2)$). Because this differs from probability-normalized surface measure by the constant factor $|\mathbb{S}^{n-1}| > 0$, all $L^s(\mathbb{S}^{n-1})$ memberships, $\mathfrak{D}_{s;\beta}$ conditions, and norm inequalities agree up to a positive constant.
- **Essential supremum in $\omega_\infty(\delta)$ (`Defs.lean`, `rotationModulus`)**: For $s = \infty$, Eq. (2.2) (line 219) writes the pointwise supremum $\sup_{|\rho| < \delta,\, x' \in \mathbb{S}^{n-1}} |\Omega(\rho x') - \Omega(x')|$. `rotationModulus ⊤ Ω δ` uses the `sphereMeasure n` essential supremum `eLpNorm _ ⊤ (sphereMeasure n)`, which is invariant on `sphereMeasure n`-null sets (`rotationModulus_congr_ae`) and bounded above by the pointwise supremum, making the formalized $\mathfrak{D}_{\infty;\beta}$ hypothesis strictly weaker (and Theorems 2.3 and 2.5 strictly more general).
- **Dimension range and redundant/unused hypotheses (`Theorem1.lean`, `Theorem2.lean`)**: All results are proved for ambient dimension $n \ge 1$ (generalizing $n \ge 2$ on line 62). Both main theorems omit the redundant hypothesis $\alpha < 1 + n / p$ (proved automatically in `alpha_lt_one_add_div_of_gamma_lt_beta` and `alpha_lt_one_add_div_of_lt_div`), and Theorem 2.5 omits the unused upper bound $\kappa < 1$ (note that $\tau \gamma_* < \beta \le 1$ with $\tau \ge 1$ still enforces $0 < \gamma_* < 1$).

## Source & Attribution

- **Title**: *Homogeneous fractional integral operators on weighted Lebesgue, Morrey and Campanato spaces*
- **Author(s)**: Jingliang Du, Hua Wang
- **Copyright**: Copyright © 2025 Jingliang Du, Hua Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.00426 (`arXiv:2510.00426v1`); arXiv math.CA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of Jingliang Du and Hua Wang, *"Homogeneous fractional integral operators on weighted Lebesgue, Morrey and Campanato spaces"* (`arXiv:2510.00426v1`, compiled TeX source `Yang2.tex`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Every definition, preliminary lemma (Lemmas 3.1–3.5), and main boundedness theorem (Theorems 2.3 and 2.5) is formalized on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`EuclideanSpace ℝ (Fin n)`, Lebesgue `volume`, $(n - 1)$-dimensional Hausdorff surface measure `sphereMeasure n`, `TauCeti.specialOrthogonalGroup`, `MeasureTheory.IsMuckenhouptWeight`, `TauCeti.MemBMO`, `TauCeti.lintegral_Lp_lintegral_le`, and `ENNReal.HolderConjugate`), with all declarations isolated inside `namespace Papers.arxiv_2510_00426`.

### Summary of Main Results

1. **Weighted Lebesgue-to-Campanato Boundedness (`Theorem1.lean`, Theorem 2.3)**:
   For $n \ge 1$, $0 < \alpha < n$, $1 \le \ell < n / (n - \alpha)$, $n / (n - \alpha) \le s \le \infty$, $0 < \beta \le 1$, $n / \alpha < p < \infty$, $\gamma := \alpha - n / p < \beta$, $\Omega \in \mathfrak{D}_{s;\beta}$, and $\omega^{s'} \in A(p / s', \infty)$:
   - `modifiedHomogFracIntegral_memCampanatoRespectWeight` proves that the Ding--Lu modified operator $\widetilde{T}_{\Omega,\alpha}$ is well-defined almost everywhere on $\mathbb{R}^n$ and bounded from $L^p(\omega^p)$ to $\mathcal{C}^{\gamma,\ell}_\omega$.
   - `homogFracIntegral_memCampanatoRespectWeight_of_support` proves that the unmodified operator $T_{\Omega,\alpha}$ is well-defined almost everywhere and satisfies the same uniform seminorm bound on all boundedly supported functions $f \in L^p(\omega^p)$.
   - `alpha_lt_one_add_div_of_gamma_lt_beta` proves that the condition $\alpha < 1 + n / p$ stated in Theorem 2.3 of `arXiv:2510.00426v1` follows automatically from $\gamma = \alpha - n / p < \beta \le 1$.

2. **Weighted Morrey-to-Campanato Boundedness (`Theorem2.lean`, Theorem 2.5)**:
   For $n \ge 1$, $0 < \alpha < n$, $1 \le \ell < n / (n - \alpha)$, $n / (n - \alpha) < s \le \infty$, $0 < \beta \le 1$, $s' \le p < n / \alpha$, $1 / q = 1 / p - \alpha / n$, $p / q < \kappa$, $\gamma_* := \alpha - (1 - \kappa) n / p$ with $\tau \gamma_* < \beta$ (where $\tau = 1 + (q / s') / (p / s')'$ for $s' < p$ and $\tau = 1$ for $s' = p$), $\Omega \in \mathfrak{D}_{s;\beta}$, and $\omega^{s'} \in A(p / s', q / s')$:
   - `modifiedHomogFracIntegral_memWeightedCampanato` proves that $\widetilde{T}_{\Omega,\alpha}$ is well-defined almost everywhere and bounded from $\mathcal{M}^{p,\kappa}(\omega^p, \omega^q)$ to $\mathcal{C}^{\gamma_*,\ell}(\omega^q)$ (generalizing Theorem 2.5 by omitting the redundant hypothesis $\alpha < 1 + n / p$ and the unused upper bound $\kappa < 1$).
   - `homogFracIntegral_memWeightedCampanato_of_support` proves the same uniform seminorm bound for the unmodified operator $T_{\Omega,\alpha}$ on boundedly supported inputs in $\mathcal{M}^{p,\kappa}(\omega^p, \omega^q)$.

3. **Formalization Notes & Intended-Domain Witnesses (`Examples.lean`, `## Formalization Notes`)**:
   Three global-integrability issues in `Yang2.tex:151`, Definitions 1.4–1.5, and Theorems 2.3 and 2.5 of `arXiv:2510.00426v1` are documented with compiling counterexamples on $\mathbb{R}^2$ in `Examples.lean` and repaired via `LocallyIntegrable` Morrey/Campanato spaces and the Ding--Lu modification $\widetilde{T}_{\Omega,\alpha}$ (or bounded-support restriction for $T_{\Omega,\alpha}$); see `## Formalization Notes`. In addition, `thm1_intendedDomain_joint_witness` and `thm2_intendedDomain_joint_witness` verify joint satisfiability of all hypotheses on $\mathbb{R}^2$ with a non-constant angular kernel $\Omega(x) = x_0 / |x| \in \mathfrak{D}_{4;\beta}$ ($s = 4 < \infty$) and non-constant Euclidean power weights $|x|^\eta$.

## Module Structure

| Module | Source Correspondence (`Yang2.tex`) | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2510_00426/Defs.lean` | Sections 1–2 (Defs. 1.1–1.5, Def. 2.1, Remarks 2.2, 2.4, 2.6) | Weighted Lebesgue, weighted BMO, $A_p$, $A(p, q)$, $A(p, \infty)$, weighted Morrey $\mathcal{M}^{p,\kappa}$, Campanato spaces $\mathcal{C}^{\gamma,\ell}_\omega$ and $\mathcal{C}^{\gamma,\ell}(\nu)$, rotation modulus $\omega_s(\delta)$, $\mathfrak{D}_{s;\beta}$, $T_{\Omega,\alpha}$, and $\widetilde{T}_{\Omega,\alpha}$. |
| `Papers/arxiv_2510_00426/WeightLemmas.lean` | Section 3 (Lemmas 3.4–3.5) | Open-ball and global doubling for $A_p$ weights, equivalence $\omega \in A(p, q) \iff \omega^q \in A_\tau$, weighted ball $L^{s'}$ and $L^1$ estimates, and Euclidean power-weight criteria. |
| `Papers/arxiv_2510_00426/KernelLemmas.lean` | Section 3 (Lemmas 3.1–3.3) | Polar-coordinate local $L^\ell$ kernel bounds (Lemma 3.1), $L^s$ annulus translation estimates under $\mathfrak{D}_s$ (Lemma 3.2), and dyadic annulus difference bounds under $\mathfrak{D}_{s;\beta}$ (Lemma 3.3). |
| `Papers/arxiv_2510_00426/OperatorBounds.lean` | Sections 4–5 (local/tail decomposition) | Local Minkowski $L^\ell$ ball-oscillation estimates, dyadic tail sum convergence, a.e. and local integrability of $\widetilde{T}_{\Omega,\alpha} f$, and a.e. equivalence modulo constants with $T_{\Omega,\alpha} f$ on boundedly supported inputs. |
| `Papers/arxiv_2510_00426/Theorem1.lean` | Sections 2 & 4 (Theorem 2.3) | Weighted Lebesgue-to-Campanato boundedness $\widetilde{T}_{\Omega,\alpha}, T_{\Omega,\alpha} : L^p(\omega^p) \to \mathcal{C}^{\gamma,\ell}_\omega$. |
| `Papers/arxiv_2510_00426/Theorem2.lean` | Sections 2 & 5 (Theorem 2.5) | Weighted Morrey-to-Campanato boundedness $\widetilde{T}_{\Omega,\alpha}, T_{\Omega,\alpha} : \mathcal{M}^{p,\kappa}(\omega^p, \omega^q) \to \mathcal{C}^{\gamma_*,\ell}(\omega^q)$. |
| `Papers/arxiv_2510_00426/Examples.lean` | Sections 1–2 (Counterexamples & witnesses) | Compiling counterexamples for the global-integrability formalization notes and joint intended-domain witnesses on $\mathbb{R}^2$. |
