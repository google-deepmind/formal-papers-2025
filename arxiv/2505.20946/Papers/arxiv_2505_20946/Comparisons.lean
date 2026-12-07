module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caner Tanış, Yasin Asar, "Almost Unbiased
   Liu Type Estimator in Bell Regression Model: Theory, Simulation and Application",
   arXiv:2505.20946, https://arxiv.org/abs/2505.20946v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.BlockBorder
public import Papers.arxiv_2505_20946.Estimators

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.List.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theoretical Comparisons and Optimal Biasing Parameter in Bell Regression

Formalizes Section 3 (`\ref{sec:comp}`) and Subsection 3.1 (`\ref{d_est}`) of Tanış and Asar
(`arXiv:2505.20946`), together with the empirical parameter formula Eq. (38):

- **Squared bias comparisons**: Exact spectral differences and repaired strict superiority
  theorems comparing LTE, AULTE, and MAULTE (`\ref{sb:LTE:AULTE}`, `\ref{sb:LTE:MAULTE}`,
  `\ref{sb:AULTE:MAULTE}`).
- **Scalar variance comparison**: Exact variance difference and superiority of AULTE over LTE
  (`Theorem \ref{var:LTE:AULTE}`).
- **Trenkler–Toutenburg (1990) MMSE dominance criterion** (`Lemma \ref{lemma: 3.1}`): Equivalence
  between $(D + a_1 a_1^\top) - a_2 a_2^\top \succ 0$ and $a_2^\top (D + a_1 a_1^\top)^{-1} a_2 < 1$
  for positive definite $D \succ 0$.
- **Matrix MSE (MMSE) superiority theorems**: Necessary and sufficient quadratic-form conditions
  for MMSE dominance between LTE, AULTE, and MAULTE (`\ref{MMSE:LTE:AULTE}`,
  `\ref{MMSE:LTE:MAULTE}`, `\ref{mmse:AULTE:MAULTE}`).
- **Optimal biasing parameter $d_{\mathrm{opt}}$** (`Subsection \ref{d_est}`, Eq. (`\ref{dopt}`)):
  First derivative $\partial \mathrm{MSE}(\hat{\beta}_{\mathrm{AULTE}})/\partial d$, exact
  stationarity of the individual component minimizers, and the median estimator $d_{\mathrm{opt}}$.

## Main declarations

- `Papers.arxiv_2505_20946.squaredBias_lte_sub_aulte_eq`,
  `Papers.arxiv_2505_20946.squaredBias_aulte_lt_lte`: squared bias comparison between LTE and
  AULTE (`Theorem \ref{sb:LTE:AULTE}`, with non-degeneracy conditions $k + d \ne 0$ and
  $\beta \ne 0$).
- `Papers.arxiv_2505_20946.lteMaulteBiasPoly`,
  `Papers.arxiv_2505_20946.squaredBias_lte_sub_maulte_eq`,
  `Papers.arxiv_2505_20946.squaredBias_maulte_lt_lte`: squared bias comparison between LTE and
  MAULTE (repaired `Theorem \ref{sb:LTE:MAULTE}`).
- `Papers.arxiv_2505_20946.aulteMaulteBiasPoly`,
  `Papers.arxiv_2505_20946.squaredBias_aulte_sub_maulte_eq`,
  `Papers.arxiv_2505_20946.squaredBias_maulte_lt_aulte`: squared bias comparison between AULTE
  and MAULTE (repaired `Theorem \ref{sb:AULTE:MAULTE}`).
- `Papers.arxiv_2505_20946.variance_lte_sub_aulte_eq`,
  `Papers.arxiv_2505_20946.variance_aulte_lt_lte`: scalar variance comparison between LTE and
  AULTE (`Theorem \ref{var:LTE:AULTE}`).
- `Papers.arxiv_2505_20946.posDef_sub_vecMulVec_iff`: Trenkler–Toutenburg (1990) positive
  definite MMSE difference lemma (`Lemma \ref{lemma: 3.1}`).
- `Papers.arxiv_2505_20946.mmse_lte_sub_aulte_posDef_iff`,
  `Papers.arxiv_2505_20946.mmse_lte_sub_maulte_posDef_iff`,
  `Papers.arxiv_2505_20946.mmse_aulte_sub_maulte_posDef_iff`: MMSE dominance theorems
  (`Theorem \ref{MMSE:LTE:AULTE}`, repaired `Theorem \ref{MMSE:LTE:MAULTE}`, and repaired
  `Theorem \ref{mmse:AULTE:MAULTE}`).
- `Papers.arxiv_2505_20946.hasDerivAt_aulteMse`,
  `Papers.arxiv_2505_20946.aulteOptimalDComponent`,
  `Papers.arxiv_2505_20946.aulteOptimalDComponent_stationary`,
  `Papers.arxiv_2505_20946.aulteOptimalD`, `Papers.arxiv_2505_20946.lteRecommendedD`:
  derivative of $\mathrm{MSE}(\hat{\beta}_{\mathrm{AULTE}})$, componentwise stationary points,
  and median estimator $d_{\mathrm{opt}}$ (`Subsection \ref{d_est}`, Eq. (`\ref{dopt}`)).

## Source correspondence

From `main.tex` (`arXiv:2505.20946`):

- Section 3 (`\label{sb:LTE:AULTE}`, Eq. (30)): `squaredBias_lte_sub_aulte_eq`,
  `squaredBias_aulte_le_lte`, `squaredBias_aulte_lt_lte`.
- Section 3 (`\label{sb:LTE:MAULTE}`, Eqs. (31)–(32)): `lteMaulteBiasPoly`,
  `squaredBias_lte_sub_maulte_eq`, `squaredBias_maulte_lt_lte`.
- Section 3 (`\label{sb:AULTE:MAULTE}`, Eqs. (33)–(34)): `aulteMaulteBiasPoly`,
  `squaredBias_aulte_sub_maulte_eq`, `squaredBias_maulte_lt_aulte`.
- Section 3: `variance_lte_sub_aulte_eq`, `variance_aulte_lt_lte`.
- Section 3: `posDef_sub_vecMulVec_iff`.
- Section 3:
  `covDiffLteAulte`, `covDiffLteMaulte`, `covDiffAulteMaulte`,
  `mmse_lte_sub_aulte_posDef_iff`, `mmse_lte_sub_maulte_posDef_iff`,
  `mmse_aulte_sub_maulte_posDef_iff`.
- Subsection 3.1 (`\label{d_est}`, Eq. (`\ref{dopt}`)): `hasDerivAt_aulteMse`,
  `aulteOptimalDComponent`, `aulteOptimalDComponent_stationary`, `sampleMedian`,
  `aulteOptimalD`, `lteRecommendedD`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2505_20946/Errata.lean` for compiling
counterexamples to the unguarded/sign-inverted statements of Theorems `\ref{sb:LTE:AULTE}`,
`\ref{sb:LTE:MAULTE}`, `\ref{sb:AULTE:MAULTE}`, `\ref{MMSE:LTE:MAULTE}`, and
`\ref{mmse:AULTE:MAULTE}` in `arXiv:2505.20946`.
-/

@[expose] public section

open scoped Matrix BigOperators

namespace Papers.arxiv_2505_20946

/-! ### Helper Lemma for Nonzero Canonical Coordinates -/

private lemma exists_alpha_sq_pos {p : ℕ} (S : BellSpectralSetup p) (hbeta : S.beta ≠ 0) :
    ∃ j : Fin p, 0 < S.alpha j ^ 2 := by
  have halpha : S.alpha ≠ 0 := by
    intro h0
    exact hbeta (S.alpha_eq_zero_iff.mp h0)
  obtain ⟨j, hj⟩ := Function.ne_iff.mp halpha
  exact ⟨j, sq_pos_of_ne_zero hj⟩

/-! ### Squared Bias Comparisons (`\ref{sb:LTE:AULTE}`, `\ref{sb:LTE:MAULTE}`) -/

/-- Exact spectral difference between the squared biases of LTE and AULTE
(Section 3, Eq. (30)):
$$\|\mathrm{Bias}(\hat{\beta}_{\mathrm{LTE}})\|_2^2 -
\|\mathrm{Bias}(\hat{\beta}_{\mathrm{AULTE}})\|_2^2 =
(k + d)^2 \sum_{j=1}^p \alpha_j^2
\frac{(\lambda_j - d)(\lambda_j + d + 2k)}{(\lambda_j + k)^4}.$$ -/
theorem squaredBias_lte_sub_aulte_eq {p : ℕ} (S : BellSpectralSetup p) {k : ℝ} (hk : 0 < k)
    (d : ℝ) :
    lteSquaredBias S.V k d S.beta - aulteSquaredBias S.V k d S.beta =
      (k + d) ^ 2 *
        ∑ j : Fin p,
          S.alpha j ^ 2 * ((S.lam j - d) * (S.lam j + d + 2 * k)) / (S.lam j + k) ^ 4 := by
  have hne : ∀ j : Fin p, S.lam j + k ≠ 0 := fun j ↦ by linarith [S.lam_pos j]
  rw [lteSquaredBias_eq_sum S hk d, aulteSquaredBias_eq_sum S hk d, add_comm d k,
    show (k + d) ^ 4 = (k + d) ^ 2 * (k + d) ^ 2 by ring, mul_assoc, ← mul_sub]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  field_simp [hne j]
  ring

/-- Non-strict squared-bias dominance of AULTE over LTE whenever
$(\lambda_j - d)(\lambda_j + d + 2k) > 0$ for all $j$. -/
theorem squaredBias_aulte_le_lte {p : ℕ} (S : BellSpectralSetup p) {k : ℝ} (hk : 0 < k) (d : ℝ)
    (hd : ∀ j : Fin p, 0 < (S.lam j - d) * (S.lam j + d + 2 * k)) :
    aulteSquaredBias S.V k d S.beta ≤ lteSquaredBias S.V k d S.beta := by
  rw [← sub_nonneg, squaredBias_lte_sub_aulte_eq S hk d]
  refine mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun j _ ↦ ?_)
  have hden : 0 < (S.lam j + k) ^ 4 := by positivity [S.lam_pos j]
  exact div_nonneg (mul_nonneg (sq_nonneg _) (hd j).le) hden.le

/-- **Squared-bias superiority of AULTE over LTE** (repaired `Theorem \ref{sb:LTE:AULTE}`):
if $k > 0$, $k + d \ne 0$, $\beta \ne 0$, and $(\lambda_j - d)(\lambda_j + d + 2k) > 0$ for all
$j = 1, \dots, p$, then
$$\|\mathrm{Bias}(\hat{\beta}_{\mathrm{LTE}})\|_2^2 -
\|\mathrm{Bias}(\hat{\beta}_{\mathrm{AULTE}})\|_2^2 > 0.$$ -/
theorem squaredBias_aulte_lt_lte {p : ℕ} (S : BellSpectralSetup p) {k : ℝ} (hk : 0 < k) (d : ℝ)
    (hkd : k + d ≠ 0) (hbeta : S.beta ≠ 0)
    (hd : ∀ j : Fin p, 0 < (S.lam j - d) * (S.lam j + d + 2 * k)) :
    0 < lteSquaredBias S.V k d S.beta - aulteSquaredBias S.V k d S.beta := by
  rw [squaredBias_lte_sub_aulte_eq S hk d]
  refine mul_pos (sq_pos_of_ne_zero hkd) ?_
  obtain ⟨j₀, hj₀⟩ := exists_alpha_sq_pos S hbeta
  refine Finset.sum_pos' (fun j _ ↦ ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩
  · have hden : 0 < (S.lam j + k) ^ 4 := by positivity [S.lam_pos j]
    exact div_nonneg (mul_nonneg (sq_nonneg _) (hd j).le) hden.le
  · have hden : 0 < (S.lam j₀ + k) ^ 4 := by positivity [S.lam_pos j₀]
    exact div_pos (mul_pos hj₀ (hd j₀)) hden

/-- Quartic sign-determining polynomial $f_j(d)$ governing the squared-bias difference between
LTE and MAULTE (Section 3, Eq. (`\ref{g: bias: maulte:lte}`)):
$$f_j(d) = (\lambda_j - d)(k + d)
\bigl(d^2 - d(\lambda_j - k) - 2\lambda_j^2 - 5k\lambda_j - 2k^2\bigr).$$ -/
def lteMaulteBiasPoly (lam_j k d : ℝ) : ℝ :=
  (lam_j - d) * (k + d) *
    (d ^ 2 - d * (lam_j - k) - 2 * lam_j ^ 2 - 5 * k * lam_j - 2 * k ^ 2)

lemma lteMaulteBiasPoly_def (lam_j k d : ℝ) :
    lteMaulteBiasPoly lam_j k d =
      (lam_j - d) * (k + d) *
        (d ^ 2 - d * (lam_j - k) - 2 * lam_j ^ 2 - 5 * k * lam_j - 2 * k ^ 2) :=
  rfl

/-- Complete root factorization of $f_j(d)$:
$f_j(d) = (\lambda_j - d)(k + d)(d - (2\lambda_j + k))(d + \lambda_j + 2k)$. -/
theorem lteMaulteBiasPoly_eq_factor (lam_j k d : ℝ) :
    lteMaulteBiasPoly lam_j k d =
      (lam_j - d) * (k + d) * (d - (2 * lam_j + k)) * (d + lam_j + 2 * k) := by
  unfold lteMaulteBiasPoly
  ring

/-- Positivity of $f_j(d)$ on the two open intervals $(-\lambda_j - 2k, -k)$ and
$(\lambda_j, 2\lambda_j + k)$ for $\lambda_j > 0, k > 0$. -/
theorem lteMaulteBiasPoly_pos_of_mem_intervals {lam_j k d : ℝ} (hlam : 0 < lam_j) (hk : 0 < k)
    (hd : (-lam_j - 2 * k < d ∧ d < -k) ∨ (lam_j < d ∧ d < 2 * lam_j + k)) :
    0 < lteMaulteBiasPoly lam_j k d := by
  rw [lteMaulteBiasPoly_eq_factor]
  rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have ha : 0 < lam_j - d := by linarith
    have hb : k + d < 0 := by linarith
    have hc : d - (2 * lam_j + k) < 0 := by linarith
    have he : 0 < d + lam_j + 2 * k := by linarith
    have hbc : 0 < (k + d) * (d - (2 * lam_j + k)) := mul_pos_of_neg_of_neg hb hc
    rw [mul_assoc (lam_j - d)]
    exact mul_pos (mul_pos ha hbc) he
  · have ha : lam_j - d < 0 := by linarith
    have hb : 0 < k + d := by linarith
    have hc : d - (2 * lam_j + k) < 0 := by linarith
    have he : 0 < d + lam_j + 2 * k := by linarith
    have hac : 0 < (lam_j - d) * (d - (2 * lam_j + k)) := mul_pos_of_neg_of_neg ha hc
    have hfull :
        (lam_j - d) * (k + d) * (d - (2 * lam_j + k)) * (d + lam_j + 2 * k) =
          ((lam_j - d) * (d - (2 * lam_j + k))) * (k + d) * (d + lam_j + 2 * k) := by ring
    rw [hfull]
    exact mul_pos (mul_pos hac hb) he

/-- Exact spectral difference between the squared biases of LTE and MAULTE
(Section 3, Eq. (31)):
$$\|\mathrm{Bias}(\hat{\beta}_{\mathrm{LTE}})\|_2^2 -
\|\mathrm{Bias}(\hat{\beta}_{\mathrm{MAULTE}})\|_2^2 =
\sum_{j=1}^p \frac{(k + d)^2 \alpha_j^2 f_j(d)}{(\lambda_j + k)^6}.$$ -/
theorem squaredBias_lte_sub_maulte_eq {p : ℕ} (S : BellSpectralSetup p) {k : ℝ} (hk : 0 < k)
    (d : ℝ) :
    lteSquaredBias S.V k d S.beta - maulteSquaredBias S.V k d S.beta =
      ∑ j : Fin p,
        ((k + d) ^ 2 * S.alpha j ^ 2 * lteMaulteBiasPoly (S.lam j) k d) / (S.lam j + k) ^ 6 := by
  have hne : ∀ j : Fin p, S.lam j + k ≠ 0 := fun j ↦ by linarith [S.lam_pos j]
  rw [lteSquaredBias_eq_sum S hk d, maulteSquaredBias_eq_sum S hk d, add_comm d k,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  unfold lteMaulteBiasPoly
  field_simp [hne j]
  ring

/-- **Squared-bias superiority of MAULTE over LTE** (repaired `Theorem \ref{sb:LTE:MAULTE}`):
if $k > 0$, $\beta \ne 0$, and for every $j = 1, \dots, p$ either
$-\lambda_j - 2k < d < -k$ or $\lambda_j < d < 2\lambda_j + k$, then
$$\|\mathrm{Bias}(\hat{\beta}_{\mathrm{LTE}})\|_2^2 -
\|\mathrm{Bias}(\hat{\beta}_{\mathrm{MAULTE}})\|_2^2 > 0.$$ -/
theorem squaredBias_maulte_lt_lte {p : ℕ} (S : BellSpectralSetup p) {k : ℝ} (hk : 0 < k) (d : ℝ)
    (hbeta : S.beta ≠ 0)
    (hd : ∀ j : Fin p,
      (-S.lam j - 2 * k < d ∧ d < -k) ∨ (S.lam j < d ∧ d < 2 * S.lam j + k)) :
    0 < lteSquaredBias S.V k d S.beta - maulteSquaredBias S.V k d S.beta := by
  rw [squaredBias_lte_sub_maulte_eq S hk d]
  obtain ⟨j₀, hj₀⟩ := exists_alpha_sq_pos S hbeta
  have hkd : k + d ≠ 0 := by
    rcases hd j₀ with ⟨_, h2⟩ | ⟨h1, _⟩ <;> linarith [S.lam_pos j₀]
  refine Finset.sum_pos' (fun j _ ↦ ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩
  · have hf := (lteMaulteBiasPoly_pos_of_mem_intervals (S.lam_pos j) hk (hd j)).le
    have hden : 0 < (S.lam j + k) ^ 6 := by positivity [S.lam_pos j]
    exact div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hf) hden.le
  · have hf := lteMaulteBiasPoly_pos_of_mem_intervals (S.lam_pos j₀) hk (hd j₀)
    have hden : 0 < (S.lam j₀ + k) ^ 6 := by positivity [S.lam_pos j₀]
    exact div_pos (mul_pos (mul_pos (sq_pos_of_ne_zero hkd) hj₀) hf) hden

/-- Quartic sign-determining polynomial $g_j(d)$ governing the squared-bias difference between
AULTE and MAULTE (Section 3, Eq. (`\ref{g: bias: maulte:aulte}`)):
$$g_j(d) = (d^2 - 2d\lambda_j - 2k^2 - 4k\lambda_j - \lambda_j^2)
(\lambda_j - d)(2k + d + \lambda_j).$$ -/
def aulteMaulteBiasPoly (lam_j k d : ℝ) : ℝ :=
  (d ^ 2 - 2 * d * lam_j - 2 * k ^ 2 - 4 * k * lam_j - lam_j ^ 2) *
    (lam_j - d) * (2 * k + d + lam_j)

lemma aulteMaulteBiasPoly_def (lam_j k d : ℝ) :
    aulteMaulteBiasPoly lam_j k d =
      (d ^ 2 - 2 * d * lam_j - 2 * k ^ 2 - 4 * k * lam_j - lam_j ^ 2) *
        (lam_j - d) * (2 * k + d + lam_j) := rfl

/-- Completed-square factorization of $g_j(d)$:
$g_j(d) = \bigl((d - \lambda_j)^2 - 2(\lambda_j + k)^2\bigr)(\lambda_j - d)(2k + d + \lambda_j)$. -/
theorem aulteMaulteBiasPoly_eq_factor (lam_j k d : ℝ) :
    aulteMaulteBiasPoly lam_j k d =
      ((d - lam_j) ^ 2 - 2 * (lam_j + k) ^ 2) * (lam_j - d) * (2 * k + d + lam_j) := by
  unfold aulteMaulteBiasPoly
  ring

/-- Positivity of $g_j(d)$ on the two open intervals
$(-\lambda_j - 2k, \lambda_j - \sqrt{2}(\lambda_j + k))$ and
$(\lambda_j, \lambda_j + \sqrt{2}(\lambda_j + k))$ for $\lambda_j > 0, k > 0$. -/
theorem aulteMaulteBiasPoly_pos_of_mem_intervals {lam_j k d : ℝ} (hlam : 0 < lam_j) (hk : 0 < k)
    (hd : (-lam_j - 2 * k < d ∧ d < lam_j - Real.sqrt 2 * (lam_j + k)) ∨
          (lam_j < d ∧ d < lam_j + Real.sqrt 2 * (lam_j + k))) :
    0 < aulteMaulteBiasPoly lam_j k d := by
  rw [aulteMaulteBiasPoly_eq_factor]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hrt : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hpos1 : 0 < lam_j - d := by
      have : Real.sqrt 2 * (lam_j + k) > 0 := by positivity
      linarith
    have hpos2 : 0 < 2 * k + d + lam_j := by linarith
    have hlt_abs : Real.sqrt 2 * (lam_j + k) < lam_j - d := by linarith
    have hquad : 0 < (d - lam_j) ^ 2 - 2 * (lam_j + k) ^ 2 := by
      have hsq_lt : (Real.sqrt 2 * (lam_j + k)) ^ 2 < (lam_j - d) ^ 2 :=
        sq_lt_sq.mpr (by rw [abs_of_pos (by positivity), abs_of_pos hpos1]; exact hlt_abs)
      nlinarith [show (Real.sqrt 2 * (lam_j + k)) ^ 2 = 2 * (lam_j + k) ^ 2 by
        calc (Real.sqrt 2 * (lam_j + k)) ^ 2 = Real.sqrt 2 ^ 2 * (lam_j + k) ^ 2 := by ring
        _ = 2 * (lam_j + k) ^ 2 := by rw [hsq2],
        show (d - lam_j) ^ 2 = (lam_j - d) ^ 2 by ring]
    exact mul_pos (mul_pos hquad hpos1) hpos2
  · have hneg1 : lam_j - d < 0 := by linarith
    have hpos2 : 0 < 2 * k + d + lam_j := by linarith
    have hpos_diff : 0 < d - lam_j := by linarith
    have hlt_abs : d - lam_j < Real.sqrt 2 * (lam_j + k) := by linarith
    have hquad_neg : (d - lam_j) ^ 2 - 2 * (lam_j + k) ^ 2 < 0 := by
      have hsq_lt : (d - lam_j) ^ 2 < (Real.sqrt 2 * (lam_j + k)) ^ 2 :=
        sq_lt_sq.mpr (by rw [abs_of_pos hpos_diff, abs_of_pos (by positivity)]; exact hlt_abs)
      nlinarith [show (Real.sqrt 2 * (lam_j + k)) ^ 2 = 2 * (lam_j + k) ^ 2 by
        calc (Real.sqrt 2 * (lam_j + k)) ^ 2 = Real.sqrt 2 ^ 2 * (lam_j + k) ^ 2 := by ring
        _ = 2 * (lam_j + k) ^ 2 := by rw [hsq2]]
    exact mul_pos (mul_pos_of_neg_of_neg hquad_neg hneg1) hpos2

/-- Exact spectral difference between the squared biases of AULTE and MAULTE
(Section 3, Eq. (33)):
$$\|\mathrm{Bias}(\hat{\beta}_{\mathrm{AULTE}})\|_2^2 -
\|\mathrm{Bias}(\hat{\beta}_{\mathrm{MAULTE}})\|_2^2 =
\sum_{j=1}^p \frac{(k + d)^2 \alpha_j^2 g_j(d)}{(\lambda_j + k)^6}.$$ -/
theorem squaredBias_aulte_sub_maulte_eq {p : ℕ} (S : BellSpectralSetup p) {k : ℝ} (hk : 0 < k)
    (d : ℝ) :
    aulteSquaredBias S.V k d S.beta - maulteSquaredBias S.V k d S.beta =
      ∑ j : Fin p,
        ((k + d) ^ 2 * S.alpha j ^ 2 * aulteMaulteBiasPoly (S.lam j) k d) / (S.lam j + k) ^ 6 := by
  have hne : ∀ j : Fin p, S.lam j + k ≠ 0 := fun j ↦ by linarith [S.lam_pos j]
  rw [aulteSquaredBias_eq_sum S hk d, maulteSquaredBias_eq_sum S hk d,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  unfold aulteMaulteBiasPoly
  field_simp [hne j]
  ring

/-- **Squared-bias superiority of MAULTE over AULTE** (repaired `Theorem \ref{sb:AULTE:MAULTE}`):
if $k > 0$, $\beta \ne 0$, and for every $j = 1, \dots, p$ either
$-\lambda_j - 2k < d < \lambda_j - \sqrt{2}(\lambda_j + k)$ or
$\lambda_j < d < \lambda_j + \sqrt{2}(\lambda_j + k)$, then
$$\|\mathrm{Bias}(\hat{\beta}_{\mathrm{AULTE}})\|_2^2 -
\|\mathrm{Bias}(\hat{\beta}_{\mathrm{MAULTE}})\|_2^2 > 0.$$ -/
theorem squaredBias_maulte_lt_aulte {p : ℕ} (S : BellSpectralSetup p) {k : ℝ} (hk : 0 < k) (d : ℝ)
    (hbeta : S.beta ≠ 0)
    (hd : ∀ j : Fin p,
      (-S.lam j - 2 * k < d ∧ d < S.lam j - Real.sqrt 2 * (S.lam j + k)) ∨
      (S.lam j < d ∧ d < S.lam j + Real.sqrt 2 * (S.lam j + k))) :
    0 < aulteSquaredBias S.V k d S.beta - maulteSquaredBias S.V k d S.beta := by
  rw [squaredBias_aulte_sub_maulte_eq S hk d]
  obtain ⟨j₀, hj₀⟩ := exists_alpha_sq_pos S hbeta
  have hrt : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hkd : k + d ≠ 0 := by
    rcases hd j₀ with ⟨_, h2⟩ | ⟨h1, _⟩
    · nlinarith [S.lam_pos j₀]
    · linarith [S.lam_pos j₀]
  refine Finset.sum_pos' (fun j _ ↦ ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩
  · have hg := (aulteMaulteBiasPoly_pos_of_mem_intervals (S.lam_pos j) hk (hd j)).le
    have hden : 0 < (S.lam j + k) ^ 6 := by positivity [S.lam_pos j]
    exact div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hg) hden.le
  · have hg := aulteMaulteBiasPoly_pos_of_mem_intervals (S.lam_pos j₀) hk (hd j₀)
    have hden : 0 < (S.lam j₀ + k) ^ 6 := by positivity [S.lam_pos j₀]
    exact div_pos (mul_pos (mul_pos (sq_pos_of_ne_zero hkd) hj₀) hg) hden

/-! ### Scalar Variance Comparison (`Theorem \ref{var:LTE:AULTE}`) -/

/-- Exact spectral difference between the scalar variances of LTE and AULTE
(Section 3, lines 639–641):
$$\mathrm{Var}(\hat{\beta}_{\mathrm{LTE}}) - \mathrm{Var}(\hat{\beta}_{\mathrm{AULTE}}) =
\sum_{j=1}^p \frac{(\lambda_j - d)^2}{\lambda_j (\lambda_j + k)^4}
\bigl(-(k + d)(2\lambda_j + 3k + d)\bigr).$$ -/
theorem variance_lte_sub_aulte_eq {p : ℕ} (S : BellSpectralSetup p) {k : ℝ} (hk : 0 < k) (d : ℝ) :
    lteVariance S.V k d - aulteVariance S.V k d =
      ∑ j : Fin p,
        ((S.lam j - d) ^ 2 * (-(k + d) * (2 * S.lam j + 3 * k + d))) /
          (S.lam j * (S.lam j + k) ^ 4) := by
  have hlam : ∀ j : Fin p, S.lam j ≠ 0 := fun j ↦ (S.lam_pos j).ne'
  have hlk : ∀ j : Fin p, S.lam j + k ≠ 0 := fun j ↦ by linarith [S.lam_pos j]
  rw [lteVariance_eq_sum S hk d, aulteVariance_eq_sum S hk d, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  field_simp [hlam j, hlk j]
  ring

/-- **Scalar variance superiority of AULTE over LTE** (Section 3, `Theorem \ref{var:LTE:AULTE}`):
for $p \ge 1$ (`[Nonempty (Fin p)]`) and $k > 0$, if $-(k + d)(2\lambda_j + 3k + d) > 0$ for all
$j = 1, \dots, p$, then
$$\mathrm{Var}(\hat{\beta}_{\mathrm{LTE}}) - \mathrm{Var}(\hat{\beta}_{\mathrm{AULTE}}) > 0.$$ -/
theorem variance_aulte_lt_lte {p : ℕ} [Nonempty (Fin p)] (S : BellSpectralSetup p) {k : ℝ}
    (hk : 0 < k) (d : ℝ)
    (hd : ∀ j : Fin p, 0 < -(k + d) * (2 * S.lam j + 3 * k + d)) :
    0 < lteVariance S.V k d - aulteVariance S.V k d := by
  rw [variance_lte_sub_aulte_eq S hk d]
  refine Finset.sum_pos (fun j _ ↦ ?_) Finset.univ_nonempty
  have hprod := hd j
  have hdj_ne : S.lam j - d ≠ 0 := by
    intro h0
    have hd_eq : S.lam j = d := sub_eq_zero.mp h0
    subst hd_eq
    have hpos : 0 < (k + S.lam j) * (2 * S.lam j + 3 * k + S.lam j) := by
      nlinarith [S.lam_pos j]
    linarith
  have hnum : 0 < (S.lam j - d) ^ 2 * (-(k + d) * (2 * S.lam j + 3 * k + d)) :=
    mul_pos (sq_pos_of_ne_zero hdj_ne) hprod
  have hden : 0 < S.lam j * (S.lam j + k) ^ 4 := by positivity [S.lam_pos j]
  exact div_pos hnum hden

/-! ### Trenkler–Toutenburg (1990) MMSE Dominance Lemma (`Lemma \ref{lemma: 3.1}`) -/

private lemma posSemidef_vecMulVec_self {p : ℕ} (a : Fin p → ℝ) :
    (Matrix.vecMulVec a a).PosSemidef := by
  refine .of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (by ext i j; simp [Matrix.vecMulVec_apply, mul_comm]))
    fun x ↦ ?_
  have hquad : x ⬝ᵥ (Matrix.vecMulVec a a *ᵥ x) = (a ⬝ᵥ x) ^ 2 := by
    calc
      x ⬝ᵥ (Matrix.vecMulVec a a *ᵥ x)
        = ∑ i : Fin p, x i * ∑ j : Fin p, a i * a j * x j := rfl
      _ = ∑ i : Fin p, (a i * x i) * ∑ j : Fin p, a j * x j := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (∑ i : Fin p, a i * x i) * ∑ j : Fin p, a j * x j :=
        (Finset.sum_mul Finset.univ (fun i ↦ a i * x i) _).symm
      _ = (a ⬝ᵥ x) ^ 2 := by simp [dotProduct, sq]
  simpa [star_trivial, hquad] using sq_nonneg (a ⬝ᵥ x)

/-- **Trenkler and Toutenburg (1990) MMSE dominance criterion**
(Section 3, `Lemma \ref{lemma: 3.1}`):
if $D = \mathrm{Cov}(\hat{\beta}_1) - \mathrm{Cov}(\hat{\beta}_2) \succ 0$ is positive definite and
$a_1 = \mathrm{bias}(\hat{\beta}_1)$, $a_2 = \mathrm{bias}(\hat{\beta}_2)$, then
$$a_2^\top (D + a_1 a_1^\top)^{-1} a_2 < 1 \iff
\mathrm{MMSE}(\hat{\beta}_1) - \mathrm{MMSE}(\hat{\beta}_2) \succ 0.$$ -/
theorem posDef_sub_vecMulVec_iff {p : ℕ} {D : Matrix (Fin p) (Fin p) ℝ} (hD : D.PosDef)
    (a₁ a₂ : Fin p → ℝ) :
    a₂ ⬝ᵥ ((D + Matrix.vecMulVec a₁ a₁)⁻¹ *ᵥ a₂) < 1 ↔
      ((D + Matrix.vecMulVec a₁ a₁) - Matrix.vecMulVec a₂ a₂).PosDef := by
  set M₁ : Matrix (Fin p) (Fin p) ℝ := D + Matrix.vecMulVec a₁ a₁
  have hM₁_symm : M₁.IsSymm :=
    (Matrix.isHermitian_iff_isSymm.mp hD.isHermitian).add
      (Matrix.isHermitian_iff_isSymm.mp (posSemidef_vecMulVec_self a₁).isHermitian)
  have hM₁ : M₁.PosDef := by
    refine .of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hM₁_symm) fun x hx ↦ ?_
    rw [star_trivial, Matrix.add_mulVec, dotProduct_add]
    have h1 : 0 < x ⬝ᵥ (D *ᵥ x) := by simpa [star_trivial] using hD.dotProduct_mulVec_pos hx
    have h2 : 0 ≤ x ⬝ᵥ (Matrix.vecMulVec a₁ a₁ *ᵥ x) := by
      simpa [star_trivial] using (posSemidef_vecMulVec_self a₁).dotProduct_mulVec_nonneg x
    linarith
  have hM₁_mul_inv : M₁ *ᵥ (M₁⁻¹ *ᵥ a₂) = a₂ := by
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv M₁ ((Matrix.isUnit_iff_isUnit_det M₁).mp hM₁.isUnit),
      Matrix.one_mulVec]
  have hquad_sub : ∀ x : Fin p → ℝ,
      x ⬝ᵥ ((M₁ - Matrix.vecMulVec a₂ a₂) *ᵥ x) = x ⬝ᵥ (M₁ *ᵥ x) - (a₂ ⬝ᵥ x) ^ 2 := by
    intro x
    rw [Matrix.sub_mulVec, dotProduct_sub]
    congr 1
    calc
      x ⬝ᵥ (Matrix.vecMulVec a₂ a₂ *ᵥ x)
        = ∑ i : Fin p, x i * ∑ j : Fin p, a₂ i * a₂ j * x j := rfl
      _ = ∑ i : Fin p, (a₂ i * x i) * ∑ j : Fin p, a₂ j * x j := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (∑ i : Fin p, a₂ i * x i) * ∑ j : Fin p, a₂ j * x j :=
        (Finset.sum_mul Finset.univ (fun i ↦ a₂ i * x i) _).symm
      _ = (a₂ ⬝ᵥ x) ^ 2 := by simp [dotProduct, sq]
  set q : ℝ := a₂ ⬝ᵥ (M₁⁻¹ *ᵥ a₂)
  have hq_nonneg : 0 ≤ q := by
    have h0 : 0 ≤ (M₁⁻¹ *ᵥ a₂) ⬝ᵥ (M₁ *ᵥ (M₁⁻¹ *ᵥ a₂)) := by
      simpa [star_trivial] using hM₁.posSemidef.dotProduct_mulVec_nonneg (M₁⁻¹ *ᵥ a₂)
    rwa [hM₁_mul_inv, dotProduct_comm] at h0
  constructor
  · intro hq
    have hdiff_symm : (M₁ - Matrix.vecMulVec a₂ a₂).IsSymm :=
      hM₁_symm.sub (Matrix.isHermitian_iff_isSymm.mp (posSemidef_vecMulVec_self a₂).isHermitian)
    refine .of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hdiff_symm) fun x hx ↦ ?_
    rw [star_trivial, hquad_sub]
    set r : ℝ := x ⬝ᵥ (M₁ *ᵥ x)
    have hr : 0 < r := by simpa [star_trivial] using hM₁.dotProduct_mulVec_pos hx
    have hcs_gen : ∀ c : ℝ, 0 ≤ r - 2 * c * (a₂ ⬝ᵥ x) + c ^ 2 * q := by
      intro c
      have hy := hM₁.posSemidef.dotProduct_mulVec_nonneg (x - c • (M₁⁻¹ *ᵥ a₂))
      rw [star_trivial, Matrix.mulVec_sub, Matrix.mulVec_smul, hM₁_mul_inv,
        sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct, dotProduct_smul,
        dotProduct_smul, smul_dotProduct] at hy
      have hcross : (M₁⁻¹ *ᵥ a₂) ⬝ᵥ (M₁ *ᵥ x) = a₂ ⬝ᵥ x := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM₁_symm.eq, hM₁_mul_inv]
      rw [hcross, dotProduct_comm x a₂,
        show (M₁⁻¹ *ᵥ a₂) ⬝ᵥ a₂ = q from dotProduct_comm _ _] at hy
      simp only [smul_eq_mul] at hy
      linarith
    rcases eq_or_lt_of_le hq_nonneg with hq0 | hq_pos
    · have hax0 : a₂ ⬝ᵥ x = 0 := by
        by_contra hne
        have h := hcs_gen ((r + 1) / (2 * (a₂ ⬝ᵥ x)))
        rw [← hq0, mul_zero, add_zero] at h
        have hcancel : 2 * ((r + 1) / (2 * (a₂ ⬝ᵥ x))) * (a₂ ⬝ᵥ x) = r + 1 := by
          field_simp [hne]
        linarith
      rw [hax0]
      nlinarith
    · have h := hcs_gen ((a₂ ⬝ᵥ x) / q)
      have hsim :
          (r - 2 * ((a₂ ⬝ᵥ x) / q) * (a₂ ⬝ᵥ x) + ((a₂ ⬝ᵥ x) / q) ^ 2 * q) * q =
            q * r - (a₂ ⬝ᵥ x) ^ 2 := by
        field_simp [hq_pos.ne']
        ring
      have hmul_nonneg : 0 ≤ q * r - (a₂ ⬝ᵥ x) ^ 2 := by
        rw [← hsim]
        exact mul_nonneg h hq_pos.le
      nlinarith
  · intro hdiff
    set w : Fin p → ℝ := M₁⁻¹ *ᵥ a₂
    have hw_mul : M₁ *ᵥ w = a₂ := hM₁_mul_inv
    have hqw : a₂ ⬝ᵥ w = q := rfl
    have hquad_w : w ⬝ᵥ (M₁ *ᵥ w) = q := by
      rw [hw_mul, dotProduct_comm]
    by_cases hw : w = 0
    · have : q = 0 := by simp [q, w, hw]
      linarith
    · have hpos := hdiff.dotProduct_mulVec_pos hw
      rw [star_trivial, hquad_sub, hquad_w, hqw] at hpos
      have hq_pos : 0 < q := by
        have := hM₁.dotProduct_mulVec_pos hw
        rwa [star_trivial, hquad_w] at this
      nlinarith

/-! ### Matrix MSE (MMSE) Dominance Theorems (`\ref{MMSE:LTE:AULTE}`, `\ref{MMSE:LTE:MAULTE}`) -/

/-- Covariance difference $S_1 = \mathrm{Cov}(\hat{\beta}_{\mathrm{LTE}}) -
\mathrm{Cov}(\hat{\beta}_{\mathrm{AULTE}})$ (Section 3, `Theorem \ref{MMSE:LTE:AULTE}`). -/
noncomputable def covDiffLteAulte {p : ℕ} (V : Matrix (Fin p) (Fin p) ℝ) (k d : ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  lteCov V k d - aulteCov V k d

/-- Covariance difference $S_2 = \mathrm{Cov}(\hat{\beta}_{\mathrm{LTE}}) -
\mathrm{Cov}(\hat{\beta}_{\mathrm{MAULTE}})$ (Section 3, `Theorem \ref{MMSE:LTE:MAULTE}`). -/
noncomputable def covDiffLteMaulte {p : ℕ} (V : Matrix (Fin p) (Fin p) ℝ) (k d : ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  lteCov V k d - maulteCov V k d

/-- Covariance difference $S_3 = \mathrm{Cov}(\hat{\beta}_{\mathrm{AULTE}}) -
\mathrm{Cov}(\hat{\beta}_{\mathrm{MAULTE}})$ (Section 3, `Theorem \ref{mmse:AULTE:MAULTE}`). -/
noncomputable def covDiffAulteMaulte {p : ℕ} (V : Matrix (Fin p) (Fin p) ℝ) (k d : ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  aulteCov V k d - maulteCov V k d

theorem covDiffLteAulte_eq_spectralDiag {p : ℕ} (S : BellSpectralSetup p) {k : ℝ} (hk : 0 < k)
    (d : ℝ) :
    covDiffLteAulte S.V k d =
      S.spectralDiag (fun j ↦
        ((S.lam j - d) ^ 2 * (-(k + d) * (2 * S.lam j + 3 * k + d))) /
          (S.lam j * (S.lam j + k) ^ 4)) := by
  have hlam : ∀ j : Fin p, S.lam j ≠ 0 := fun j ↦ (S.lam_pos j).ne'
  have hlk : ∀ j : Fin p, S.lam j + k ≠ 0 := fun j ↦ by linarith [S.lam_pos j]
  rw [covDiffLteAulte, lteCov_eq_spectralDiag S hk d, aulteCov_eq_spectralDiag S hk d,
    S.spectralDiag_sub]
  congr 1; ext j
  field_simp [hlam j, hlk j]
  ring

theorem covDiffLteAulte_posDef {p : ℕ} (S : BellSpectralSetup p) {k : ℝ} (hk : 0 < k) (d : ℝ)
    (hd : ∀ j : Fin p, 0 < -(k + d) * (2 * S.lam j + 3 * k + d)) :
    (covDiffLteAulte S.V k d).PosDef := by
  rw [covDiffLteAulte_eq_spectralDiag S hk d, S.spectralDiag_posDef_iff]
  intro j
  have hprod := hd j
  have hdj_ne : S.lam j - d ≠ 0 := by
    intro h0
    have hd_eq : S.lam j = d := sub_eq_zero.mp h0
    subst hd_eq
    have hpos : 0 < (k + S.lam j) * (2 * S.lam j + 3 * k + S.lam j) := by
      nlinarith [S.lam_pos j]
    linarith
  have hnum : 0 < (S.lam j - d) ^ 2 * (-(k + d) * (2 * S.lam j + 3 * k + d)) :=
    mul_pos (sq_pos_of_ne_zero hdj_ne) hprod
  have hden : 0 < S.lam j * (S.lam j + k) ^ 4 := by positivity [S.lam_pos j]
  exact div_pos hnum hden

/-- **MMSE superiority of AULTE over LTE** (Section 3, `Theorem \ref{MMSE:LTE:AULTE}`):
if $k > 0$ and $-(k + d)(2\lambda_j + 3k + d) > 0$ for all $j = 1, \dots, p$, then
$$\mathrm{MMSE}(\hat{\beta}_{\mathrm{LTE}}) - \mathrm{MMSE}(\hat{\beta}_{\mathrm{AULTE}}) \succ 0
\iff b_{\mathrm{AULTE}}^\top (S_1 + b_{\mathrm{LTE}} b_{\mathrm{LTE}}^\top)^{-1}
b_{\mathrm{AULTE}} < 1.$$ -/
theorem mmse_lte_sub_aulte_posDef_iff {p : ℕ} (S : BellSpectralSetup p) {k : ℝ} (hk : 0 < k)
    (d : ℝ) (hd : ∀ j : Fin p, 0 < -(k + d) * (2 * S.lam j + 3 * k + d)) :
    (lteMmse S.V k d S.beta - aulteMmse S.V k d S.beta).PosDef ↔
      aulteBias S.V k d S.beta ⬝ᵥ
        ((covDiffLteAulte S.V k d +
            Matrix.vecMulVec (lteBias S.V k d S.beta) (lteBias S.V k d S.beta))⁻¹ *ᵥ
          aulteBias S.V k d S.beta) < 1 := by
  have hdiff : lteMmse S.V k d S.beta - aulteMmse S.V k d S.beta =
      (covDiffLteAulte S.V k d +
        Matrix.vecMulVec (lteBias S.V k d S.beta) (lteBias S.V k d S.beta)) -
      Matrix.vecMulVec (aulteBias S.V k d S.beta) (aulteBias S.V k d S.beta) := by
    simp only [lteMmse_def, aulteMmse_def, covDiffLteAulte]
    abel
  rw [hdiff]
  exact (posDef_sub_vecMulVec_iff (covDiffLteAulte_posDef S hk d hd)
    (lteBias S.V k d S.beta) (aulteBias S.V k d S.beta)).symm

theorem covDiffLteMaulte_eq_spectralDiag {p : ℕ} (S : BellSpectralSetup p) {k : ℝ} (hk : 0 < k)
    (d : ℝ) :
    covDiffLteMaulte S.V k d =
      S.spectralDiag (fun j ↦
        ((S.lam j - d) ^ 2 * (k + d) ^ 2 * (2 * (S.lam j + k) ^ 2 - (d + k) ^ 2)) /
          (S.lam j * (S.lam j + k) ^ 6)) := by
  have hlam : ∀ j : Fin p, S.lam j ≠ 0 := fun j ↦ (S.lam_pos j).ne'
  have hlk : ∀ j : Fin p, S.lam j + k ≠ 0 := fun j ↦ by linarith [S.lam_pos j]
  rw [covDiffLteMaulte, lteCov_eq_spectralDiag S hk d, maulteCov_eq_spectralDiag S hk d,
    S.spectralDiag_sub]
  congr 1; ext j
  have hd1 : S.lam j * (S.lam j + k) ^ 2 ≠ 0 := mul_ne_zero (hlam j) (pow_ne_zero 2 (hlk j))
  have hd2 : S.lam j * (S.lam j + k) ^ 6 ≠ 0 := mul_ne_zero (hlam j) (pow_ne_zero 6 (hlk j))
  rw [div_sub_div _ _ hd1 hd2, div_eq_div_iff (mul_ne_zero hd1 hd2) hd2]
  ring

theorem covDiffLteMaulte_posDef {p : ℕ} (S : BellSpectralSetup p) {k : ℝ} (hk : 0 < k) (d : ℝ)
    (hkd : k + d ≠ 0)
    (hd : ∀ j : Fin p,
      -k - Real.sqrt 2 * (S.lam j + k) < d ∧ d < -k + Real.sqrt 2 * (S.lam j + k) ∧
      d ≠ S.lam j) :
    (covDiffLteMaulte S.V k d).PosDef := by
  rw [covDiffLteMaulte_eq_spectralDiag S hk d, S.spectralDiag_posDef_iff]
  intro j
  rcases hd j with ⟨h1, h2, hne⟩
  have hlam : 0 < S.lam j := S.lam_pos j
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos_r : 0 < Real.sqrt 2 * (S.lam j + k) :=
    mul_pos (Real.sqrt_pos.mpr (by norm_num)) (add_pos hlam hk)
  have habs : |d + k| < Real.sqrt 2 * (S.lam j + k) :=
    abs_lt.mpr ⟨by linarith, by linarith⟩
  have hsq_lt : (d + k) ^ 2 < 2 * (S.lam j + k) ^ 2 := by
    have h1' : (d + k) ^ 2 < (Real.sqrt 2 * (S.lam j + k)) ^ 2 :=
      sq_lt_sq.mpr (by rw [abs_of_pos hpos_r]; exact habs)
    nlinarith [show (Real.sqrt 2 * (S.lam j + k)) ^ 2 = 2 * (S.lam j + k) ^ 2 by
      calc (Real.sqrt 2 * (S.lam j + k)) ^ 2 = Real.sqrt 2 ^ 2 * (S.lam j + k) ^ 2 := by ring
      _ = 2 * (S.lam j + k) ^ 2 := by rw [hsq2]]
  have hnum : 0 <
      (S.lam j - d) ^ 2 * (k + d) ^ 2 * (2 * (S.lam j + k) ^ 2 - (d + k) ^ 2) :=
    mul_pos
      (mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne.symm)) (sq_pos_of_ne_zero hkd))
      (sub_pos.mpr hsq_lt)
  have hden : 0 < S.lam j * (S.lam j + k) ^ 6 := by positivity
  exact div_pos hnum hden

/-- **MMSE superiority of MAULTE over LTE** (repaired `Theorem \ref{MMSE:LTE:MAULTE}`):
if $k > 0$, $k + d \ne 0$, and $-k - \sqrt{2}(\lambda_j + k) < d < -k + \sqrt{2}(\lambda_j + k)$
with $d \ne \lambda_j$ for all $j = 1, \dots, p$, then
$$\mathrm{MMSE}(\hat{\beta}_{\mathrm{LTE}}) - \mathrm{MMSE}(\hat{\beta}_{\mathrm{MAULTE}}) \succ 0
\iff b_{\mathrm{MAULTE}}^\top (S_2 + b_{\mathrm{LTE}} b_{\mathrm{LTE}}^\top)^{-1}
b_{\mathrm{MAULTE}} < 1.$$ -/
theorem mmse_lte_sub_maulte_posDef_iff {p : ℕ} (S : BellSpectralSetup p) {k : ℝ} (hk : 0 < k)
    (d : ℝ) (hkd : k + d ≠ 0)
    (hd : ∀ j : Fin p,
      -k - Real.sqrt 2 * (S.lam j + k) < d ∧ d < -k + Real.sqrt 2 * (S.lam j + k) ∧
      d ≠ S.lam j) :
    (lteMmse S.V k d S.beta - maulteMmse S.V k d S.beta).PosDef ↔
      maulteBias S.V k d S.beta ⬝ᵥ
        ((covDiffLteMaulte S.V k d +
            Matrix.vecMulVec (lteBias S.V k d S.beta) (lteBias S.V k d S.beta))⁻¹ *ᵥ
          maulteBias S.V k d S.beta) < 1 := by
  have hdiff : lteMmse S.V k d S.beta - maulteMmse S.V k d S.beta =
      (covDiffLteMaulte S.V k d +
        Matrix.vecMulVec (lteBias S.V k d S.beta) (lteBias S.V k d S.beta)) -
      Matrix.vecMulVec (maulteBias S.V k d S.beta) (maulteBias S.V k d S.beta) := by
    simp only [lteMmse_def, maulteMmse_def, covDiffLteMaulte]
    abel
  rw [hdiff]
  exact (posDef_sub_vecMulVec_iff (covDiffLteMaulte_posDef S hk d hkd hd)
    (lteBias S.V k d S.beta) (maulteBias S.V k d S.beta)).symm

theorem covDiffAulteMaulte_eq_spectralDiag {p : ℕ} (S : BellSpectralSetup p) {k : ℝ} (hk : 0 < k)
    (d : ℝ) :
    covDiffAulteMaulte S.V k d =
      S.spectralDiag (fun j ↦
        ((S.lam j - d) ^ 2 * (S.lam j + 2 * k + d) ^ 2 * (k + d) * (2 * S.lam j + k - d)) /
          (S.lam j * (S.lam j + k) ^ 6)) := by
  have hlam : ∀ j : Fin p, S.lam j ≠ 0 := fun j ↦ (S.lam_pos j).ne'
  have hlk : ∀ j : Fin p, S.lam j + k ≠ 0 := fun j ↦ by linarith [S.lam_pos j]
  rw [covDiffAulteMaulte, aulteCov_eq_spectralDiag S hk d, maulteCov_eq_spectralDiag S hk d,
    S.spectralDiag_sub]
  congr 1; ext j
  field_simp [hlam j, hlk j]
  ring

theorem covDiffAulteMaulte_posDef {p : ℕ} (S : BellSpectralSetup p) {k : ℝ} (hk : 0 < k) (d : ℝ)
    (hd : ∀ j : Fin p, 0 < (k + d) * (2 * S.lam j + k - d) ∧ d ≠ S.lam j) :
    (covDiffAulteMaulte S.V k d).PosDef := by
  rw [covDiffAulteMaulte_eq_spectralDiag S hk d, S.spectralDiag_posDef_iff]
  intro j
  rcases hd j with ⟨hprod, hne⟩
  have hsum_pos : 0 < (k + d) + (2 * S.lam j + k - d) := by linarith [S.lam_pos j]
  have hkd_pos : 0 < k + d := by
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with h0 | hlt
    · simp [h0] at hprod
    · have hother : 2 * S.lam j + k - d < 0 :=
        neg_of_mul_pos_right hprod hlt.le
      linarith
  have hpos3 : 0 < S.lam j + 2 * k + d := by linarith [S.lam_pos j]
  have hnum : 0 <
      (S.lam j - d) ^ 2 * (S.lam j + 2 * k + d) ^ 2 * (k + d) * (2 * S.lam j + k - d) := by
    have h1 : 0 < (S.lam j - d) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne.symm)
    have h2 : 0 < (S.lam j + 2 * k + d) ^ 2 := sq_pos_of_ne_zero hpos3.ne'
    calc
      0 < ((S.lam j - d) ^ 2 * (S.lam j + 2 * k + d) ^ 2) *
            ((k + d) * (2 * S.lam j + k - d)) :=
        mul_pos (mul_pos h1 h2) hprod
      _ = (S.lam j - d) ^ 2 * (S.lam j + 2 * k + d) ^ 2 * (k + d) * (2 * S.lam j + k - d) := by
        ring
  have hden : 0 < S.lam j * (S.lam j + k) ^ 6 := by positivity [S.lam_pos j]
  exact div_pos hnum hden

/-- **MMSE superiority of MAULTE over AULTE** (repaired `Theorem \ref{mmse:AULTE:MAULTE}`):
if $k > 0$ and $(k + d)(2\lambda_j + k - d) > 0$ with $d \ne \lambda_j$ for all $j = 1, \dots, p$,
then
$$\mathrm{MMSE}(\hat{\beta}_{\mathrm{AULTE}}) - \mathrm{MMSE}(\hat{\beta}_{\mathrm{MAULTE}}) \succ 0
\iff b_{\mathrm{MAULTE}}^\top (S_3 + b_{\mathrm{AULTE}} b_{\mathrm{AULTE}}^\top)^{-1}
b_{\mathrm{MAULTE}} < 1.$$ -/
theorem mmse_aulte_sub_maulte_posDef_iff {p : ℕ} (S : BellSpectralSetup p) {k : ℝ} (hk : 0 < k)
    (d : ℝ) (hd : ∀ j : Fin p, 0 < (k + d) * (2 * S.lam j + k - d) ∧ d ≠ S.lam j) :
    (aulteMmse S.V k d S.beta - maulteMmse S.V k d S.beta).PosDef ↔
      maulteBias S.V k d S.beta ⬝ᵥ
        ((covDiffAulteMaulte S.V k d +
            Matrix.vecMulVec (aulteBias S.V k d S.beta) (aulteBias S.V k d S.beta))⁻¹ *ᵥ
          maulteBias S.V k d S.beta) < 1 := by
  have hdiff : aulteMmse S.V k d S.beta - maulteMmse S.V k d S.beta =
      (covDiffAulteMaulte S.V k d +
        Matrix.vecMulVec (aulteBias S.V k d S.beta) (aulteBias S.V k d S.beta)) -
      Matrix.vecMulVec (maulteBias S.V k d S.beta) (maulteBias S.V k d S.beta) := by
    simp only [aulteMmse_def, maulteMmse_def, covDiffAulteMaulte]
    abel
  rw [hdiff]
  exact (posDef_sub_vecMulVec_iff (covDiffAulteMaulte_posDef S hk d hd)
    (aulteBias S.V k d S.beta) (maulteBias S.V k d S.beta)).symm

/-! ### Optimal Biasing Parameter $d_{\mathrm{opt}}$ (`Subsection \ref{d_est}`) -/

private lemma hasDerivAt_aulteMseTerm {lam_j alpha_j k d : ℝ} (hlam : lam_j ≠ 0)
    (hlk : lam_j + k ≠ 0) :
    HasDerivAt
      (fun x ↦
        ((lam_j - x) ^ 2 * (lam_j + x + 2 * k) ^ 2) / (lam_j * (lam_j + k) ^ 4) +
          (k + x) ^ 4 * (alpha_j ^ 2 / (lam_j + k) ^ 4))
      ((4 * (k + d) / (lam_j * (lam_j + k) ^ 4)) *
        (-((lam_j - d) * (lam_j + 2 * k + d)) + (k + d) ^ 2 * lam_j * alpha_j ^ 2))
      d := by
  have hd1 : HasDerivAt (fun x : ℝ ↦ lam_j - x) (-1) d := by
    convert (hasDerivAt_const d lam_j).sub (hasDerivAt_id d) using 1 <;> first | rfl | norm_num
  have hd2 : HasDerivAt (fun x : ℝ ↦ lam_j + x + 2 * k) 1 d := by
    convert ((hasDerivAt_const d lam_j).add (hasDerivAt_id d)).add_const (2 * k) using 1 <;>
      first | rfl | norm_num
  have hd3 : HasDerivAt (fun x : ℝ ↦ k + x) 1 d := by
    convert (hasDerivAt_const d k).add (hasDerivAt_id d) using 1 <;> first | rfl | norm_num
  have hvar : HasDerivAt
      (fun x ↦ ((lam_j - x) ^ 2 * (lam_j + x + 2 * k) ^ 2) / (lam_j * (lam_j + k) ^ 4))
      ((2 * (lam_j - d) ^ 1 * (-1) * (lam_j + d + 2 * k) ^ 2 +
          (lam_j - d) ^ 2 * (2 * (lam_j + d + 2 * k) ^ 1 * 1)) /
        (lam_j * (lam_j + k) ^ 4)) d :=
    ((hd1.pow 2).mul (hd2.pow 2)).div_const (lam_j * (lam_j + k) ^ 4)
  have hbias : HasDerivAt
      (fun x ↦ (k + x) ^ 4 * (alpha_j ^ 2 / (lam_j + k) ^ 4))
      (4 * (k + d) ^ 3 * 1 * (alpha_j ^ 2 / (lam_j + k) ^ 4)) d :=
    (hd3.pow 4).mul_const (alpha_j ^ 2 / (lam_j + k) ^ 4)
  convert hvar.add hbias using 1
  field_simp [hlam, hlk]
  ring

/-- First partial derivative $\frac{\partial \mathrm{MSE}(\hat{\beta}_{\mathrm{AULTE}})}
{\partial d}$ with respect to the biasing parameter $d$ (Subsection 3.1, lines 772–787):
$$\frac{\partial \mathrm{MSE}(\hat{\beta}_{\mathrm{AULTE}})}{\partial d} =
\sum_{j=1}^p \frac{4(k + d)}{\lambda_j (\lambda_j + k)^4}
\bigl(-(\lambda_j - d)(\lambda_j + 2k + d) + (k + d)^2 \lambda_j \alpha_j^2\bigr).$$ -/
theorem hasDerivAt_aulteMse {p : ℕ} (S : BellSpectralSetup p) {k : ℝ} (hk : 0 < k) (d : ℝ) :
    HasDerivAt (fun x ↦ aulteMse S.V k x S.beta)
      (∑ j : Fin p,
        (4 * (k + d) / (S.lam j * (S.lam j + k) ^ 4)) *
          (-((S.lam j - d) * (S.lam j + 2 * k + d)) +
            (k + d) ^ 2 * S.lam j * S.alpha j ^ 2))
      d := by
  have hfn : (fun x ↦ aulteMse S.V k x S.beta) =
      fun x ↦ ∑ j : Fin p,
        (((S.lam j - x) ^ 2 * (S.lam j + x + 2 * k) ^ 2) / (S.lam j * (S.lam j + k) ^ 4) +
          (k + x) ^ 4 * (S.alpha j ^ 2 / (S.lam j + k) ^ 4)) := by
    ext x
    rw [aulteMse_eq_sum S hk x, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [hfn]
  have hsum : HasDerivAt
      (∑ j ∈ (Finset.univ : Finset (Fin p)), fun x ↦
        ((S.lam j - x) ^ 2 * (S.lam j + x + 2 * k) ^ 2) / (S.lam j * (S.lam j + k) ^ 4) +
          (k + x) ^ 4 * (S.alpha j ^ 2 / (S.lam j + k) ^ 4))
      (∑ j : Fin p,
        (4 * (k + d) / (S.lam j * (S.lam j + k) ^ 4)) *
          (-((S.lam j - d) * (S.lam j + 2 * k + d)) +
            (k + d) ^ 2 * S.lam j * S.alpha j ^ 2))
      d :=
    HasDerivAt.sum fun j _ ↦
      hasDerivAt_aulteMseTerm (S.lam_pos j).ne' (by linarith [S.lam_pos j])
  convert hsum using 1
  ext x
  simp

/-- Componentwise stationary value of $d$ minimizing the $j$-th summand of
$\mathrm{MSE}(\hat{\beta}_{\mathrm{AULTE}})$ (Subsection 3.1, Eq. (`\ref{dopt}`)):
$$d_j = -k + \frac{(\lambda_j + k)\sqrt{1 + \lambda_j \alpha_j^2}}{1 + \lambda_j \alpha_j^2}.$$ -/
noncomputable def aulteOptimalDComponent (lam_j alpha_j k : ℝ) : ℝ :=
  -k + (lam_j + k) * Real.sqrt (1 + lam_j * alpha_j ^ 2) / (1 + lam_j * alpha_j ^ 2)

lemma aulteOptimalDComponent_def (lam_j alpha_j k : ℝ) :
    aulteOptimalDComponent lam_j alpha_j k =
      -k + (lam_j + k) * Real.sqrt (1 + lam_j * alpha_j ^ 2) / (1 + lam_j * alpha_j ^ 2) := rfl

/-- Each component $d_j = \mathrm{aulteOptimalDComponent}(\lambda_j, \alpha_j, k)$ satisfies
$k + d_j > 0$ and solves the $j$-th stationary equation
$-(\lambda_j - d_j)(\lambda_j + 2k + d_j) + (k + d_j)^2 \lambda_j \alpha_j^2 = 0$
(Subsection 3.1, lines 785–793). -/
theorem aulteOptimalDComponent_stationary {lam_j alpha_j k : ℝ} (hlam : 0 < lam_j) (hk : 0 < k) :
    let d_j := aulteOptimalDComponent lam_j alpha_j k
    0 < k + d_j ∧
      -((lam_j - d_j) * (lam_j + 2 * k + d_j)) + (k + d_j) ^ 2 * lam_j * alpha_j ^ 2 = 0 := by
  intro d_j
  have hpos : 0 < 1 + lam_j * alpha_j ^ 2 := by positivity
  have hsqrt_pos : 0 < Real.sqrt (1 + lam_j * alpha_j ^ 2) := Real.sqrt_pos.mpr hpos
  have hkd : k + d_j =
      (lam_j + k) * Real.sqrt (1 + lam_j * alpha_j ^ 2) / (1 + lam_j * alpha_j ^ 2) := by
    simp only [d_j, aulteOptimalDComponent_def]
    ring
  refine ⟨by rw [hkd]; positivity, ?_⟩
  have hquad_factor :
      -((lam_j - d_j) * (lam_j + 2 * k + d_j)) + (k + d_j) ^ 2 * lam_j * alpha_j ^ 2 =
        (k + d_j) ^ 2 * (1 + lam_j * alpha_j ^ 2) - (lam_j + k) ^ 2 := by
    ring
  rw [hquad_factor, hkd]
  have hsq : Real.sqrt (1 + lam_j * alpha_j ^ 2) ^ 2 = 1 + lam_j * alpha_j ^ 2 :=
    Real.sq_sqrt hpos.le
  calc
    ((lam_j + k) * Real.sqrt (1 + lam_j * alpha_j ^ 2) / (1 + lam_j * alpha_j ^ 2)) ^ 2 *
        (1 + lam_j * alpha_j ^ 2) - (lam_j + k) ^ 2
      = (lam_j + k) ^ 2 * Real.sqrt (1 + lam_j * alpha_j ^ 2) ^ 2 /
          (1 + lam_j * alpha_j ^ 2) - (lam_j + k) ^ 2 := by
        field_simp [hpos.ne']
    _ = (lam_j + k) ^ 2 * (1 + lam_j * alpha_j ^ 2) / (1 + lam_j * alpha_j ^ 2) -
          (lam_j + k) ^ 2 := by
        rw [hsq]
    _ = 0 := by
        field_simp [hpos.ne']
        ring

/-- Sample median of a finite family `v : Fin p → ℝ`, computed from the sorted order statistics
(average of the two middle order statistics when $p$ is even, and the middle order statistic when
$p$ is odd). -/
noncomputable def sampleMedian {p : ℕ} (v : Fin p → ℝ) : ℝ :=
  let s := (List.ofFn v).mergeSort (· ≤ ·)
  if p % 2 = 1 then
    s.getD (p / 2) 0
  else
    (s.getD (p / 2 - 1) 0 + s.getD (p / 2) 0) / 2

/-- Recommended biasing parameter $d_{\mathrm{opt}}$ for AULTE (Subsection 3.1, Eq. (`\ref{dopt}`)):
$$d_{\mathrm{opt}} = \mathrm{median}_{1 \le j \le p}\left( -k +
\frac{(\lambda_j + k)\sqrt{1 + \lambda_j \alpha_j^2}}{1 + \lambda_j \alpha_j^2} \right).$$ -/
noncomputable def aulteOptimalD {p : ℕ} (S : BellSpectralSetup p) (k : ℝ) : ℝ :=
  sampleMedian (fun j : Fin p ↦ aulteOptimalDComponent (S.lam j) (S.alpha j) k)

/-- Literature LTE biasing parameter $d_{\mathrm{LTE}}$ of Işılar and Bulut (2022) used in
Section 4 (Eq. (38)):
$$d_{\mathrm{LTE}} = \frac{\sum_{j=1}^p (1 - k \hat{\alpha}_j^2) / (\lambda_j + k)^2}
{\sum_{j=1}^p (1 + \lambda_j \hat{\alpha}_j^2) / (\lambda_j (\lambda_j + k)^2)}.$$ -/
noncomputable def lteRecommendedD {p : ℕ} (lam alphaHat : Fin p → ℝ) (k : ℝ) : ℝ :=
  (∑ j : Fin p, (1 - k * alphaHat j ^ 2) / (lam j + k) ^ 2) /
    (∑ j : Fin p, (1 + lam j * alphaHat j ^ 2) / (lam j * (lam j + k) ^ 2))

end Papers.arxiv_2505_20946
