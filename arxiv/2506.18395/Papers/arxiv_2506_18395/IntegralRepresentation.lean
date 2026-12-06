module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong Ziwei, Zheng Zhiyong, "The second
   moment of Ramanujan sums", arXiv:2506.18395, https://arxiv.org/abs/2506.18395. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_18395.ComplexRamanujanZeta
public import Papers.arxiv_2506_18395.WeightAndMellin

import PaperLib.NumberTheory.LSeries.AnalyticIdentities
import TauCeti.NumberTheory.LSeries.RiemannZeta

/-!
# Integral Representations and Decomposition Terms for the Smoothed Second Moment

This module formalizes the vertical contour-integral framework, the unconditional bound on
`‖ζ(s)‖⁻¹` in the half-plane `Re s > 1`, the Mellin integral representations for the inner
Ramanujan sum and for the auxiliary function `H(s₁, s₂; y)`, the double vertical integral
representation of the smoothed second moment `smoothedSecondMoment W x y`, and the five
decomposition integrals `C₁, C₂, C₃, C₄, R` arising after shifting the `s₃` contour.

## Main declarations

- `Papers.arxiv_2506_18395.verticalIntegral`,
  `Papers.arxiv_2506_18395.doubleVerticalIntegral`: normalized vertical contour integrals
  `(2πi)⁻¹ ∫_{(c)} F(s) ds` and `(2πi)⁻² ∫_{(c₁)} ∫_{(c₂)} F(s₁, s₂) ds₂ ds₁`, with `_def`,
  congruence, linearity, finite-sum, norm, and product-factorization lemmas.
- `Papers.arxiv_2506_18395.inv_norm_riemannZeta_le_of_one_lt`,
  `Papers.arxiv_2506_18395.exists_inv_norm_riemannZeta_le_of_one_lt`,
  `Papers.arxiv_2506_18395.norm_riemannZeta_le_of_one_lt`: unconditional bounds for
  `‖riemannZeta s‖⁻¹` and `‖riemannZeta s‖` in `Re s > 1`.
- `Papers.arxiv_2506_18395.ramanujanSum_mellin_eq`: Mellin contour-integral representation of
  `∑' q, c_q(n) W(q / x)`.
- `Papers.arxiv_2506_18395.ramanujanH`,
  `Papers.arxiv_2506_18395.ramanujanH_eq_series`,
  `Papers.arxiv_2506_18395.norm_ramanujanH_le`,
  `Papers.arxiv_2506_18395.smoothedSecondMoment_eq_doubleVerticalIntegral`: definition and
  Dirichlet-series representation of `H(s₁, s₂; y)`, uniform vertical bound, and the double
  vertical integral representation of `smoothedSecondMoment W x y`.
- `Papers.arxiv_2506_18395.termC1`, `Papers.arxiv_2506_18395.termC2`,
  `Papers.arxiv_2506_18395.termC3`, `Papers.arxiv_2506_18395.termC4`,
  `Papers.arxiv_2506_18395.termR`: the five contour-integral terms in the shifted decomposition
  of `smoothedSecondMoment W x y`, with `_def` lemmas and the identification between
  `smoothedSecondMoment` and `termR` at `c₃' = c₃ > 1`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2506.18395v3`):
- Section 2.2 (`Ramanujan's identity`, eq. `\eqref{H}`): `ramanujanSum_mellin_eq`, `ramanujanH`,
  `ramanujanH_eq_series`, `smoothedSecondMoment_eq_doubleVerticalIntegral`.
- Section 3.1 (`Expression for C(x, y)`): `termC1`, `termC2`, `termC3`, `termC4`, `termR`.
-/

public section

open Filter MeasureTheory
open scoped ArithmeticFunction.Moebius LSeries.notation ContDiff

namespace Papers.arxiv_2506_18395

/-! ### Normalized vertical contour integrals -/

section VerticalIntegrals

/-- Normalized single vertical contour integral along `Re s = c`, representing
`(2πi)⁻¹ ∫_{(c)} F(s) ds = (2π)⁻¹ ∫_{-∞}^∞ F(c + i t) dt`. -/
@[expose] noncomputable def verticalIntegral (F : ℂ → ℂ) (c : ℝ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, F ((c : ℂ) + (t : ℂ) * Complex.I)

/-- Definitional unfolding of `verticalIntegral`. -/
theorem verticalIntegral_def (F : ℂ → ℂ) (c : ℝ) :
    verticalIntegral F c =
      (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, F ((c : ℂ) + (t : ℂ) * Complex.I) :=
  rfl

/-- Normalized double vertical contour integral with outer line `Re s₁ = c₁` and inner line
`Re s₂ = c₂`, representing `(2πi)⁻² ∫_{(c₁)} ∫_{(c₂)} F(s₁, s₂) ds₂ ds₁`. -/
@[expose] noncomputable def doubleVerticalIntegral (F : ℂ → ℂ → ℂ) (c₁ c₂ : ℝ) : ℂ :=
  verticalIntegral (fun s₁ ↦ verticalIntegral (fun s₂ ↦ F s₁ s₂) c₂) c₁

/-- Definitional unfolding of `doubleVerticalIntegral`. -/
theorem doubleVerticalIntegral_def (F : ℂ → ℂ → ℂ) (c₁ c₂ : ℝ) :
    doubleVerticalIntegral F c₁ c₂ =
      verticalIntegral (fun s₁ ↦ verticalIntegral (fun s₂ ↦ F s₁ s₂) c₂) c₁ :=
  rfl

/-- Congruence along the vertical line `Re s = c` in `verticalIntegral`. -/
theorem verticalIntegral_congr {F G : ℂ → ℂ} {c : ℝ}
    (h : ∀ t : ℝ, F ((c : ℂ) + (t : ℂ) * Complex.I) = G ((c : ℂ) + (t : ℂ) * Complex.I)) :
    verticalIntegral F c = verticalIntegral G c := by
  simp only [verticalIntegral_def]
  congr 1
  exact integral_congr_ae (.of_forall h)

/-- Congruence along `Re s = c` stated via `s.re = c`. -/
theorem verticalIntegral_congr_of_re {F G : ℂ → ℂ} {c : ℝ}
    (h : ∀ s : ℂ, s.re = c → F s = G s) :
    verticalIntegral F c = verticalIntegral G c :=
  verticalIntegral_congr fun t ↦ h _ (by simp)

/-- Left scalar multiplication pulls out of `verticalIntegral`. -/
theorem verticalIntegral_const_mul (a : ℂ) (F : ℂ → ℂ) (c : ℝ) :
    verticalIntegral (fun s ↦ a * F s) c = a * verticalIntegral F c := by
  rw [verticalIntegral_def, verticalIntegral_def, integral_const_mul]
  ring

/-- Right scalar multiplication pulls out of `verticalIntegral`. -/
theorem verticalIntegral_mul_const (F : ℂ → ℂ) (a : ℂ) (c : ℝ) :
    verticalIntegral (fun s ↦ F s * a) c = verticalIntegral F c * a := by
  rw [verticalIntegral_def, verticalIntegral_def, integral_mul_const]
  ring

/-- Negation pulls out of `verticalIntegral`. -/
theorem verticalIntegral_neg (F : ℂ → ℂ) (c : ℝ) :
    verticalIntegral (fun s ↦ -F s) c = -verticalIntegral F c := by
  rw [verticalIntegral_def, verticalIntegral_def, integral_neg, mul_neg]

/-- Additivity of `verticalIntegral` for vertically integrable functions. -/
theorem verticalIntegral_add {F G : ℂ → ℂ} {c : ℝ}
    (hF : Complex.VerticalIntegrable F c) (hG : Complex.VerticalIntegrable G c) :
    verticalIntegral (fun s ↦ F s + G s) c = verticalIntegral F c + verticalIntegral G c := by
  rw [verticalIntegral_def, verticalIntegral_def, verticalIntegral_def, integral_add hF hG,
    mul_add]

/-- Subtractivity of `verticalIntegral` for vertically integrable functions. -/
theorem verticalIntegral_sub {F G : ℂ → ℂ} {c : ℝ}
    (hF : Complex.VerticalIntegrable F c) (hG : Complex.VerticalIntegrable G c) :
    verticalIntegral (fun s ↦ F s - G s) c = verticalIntegral F c - verticalIntegral G c := by
  rw [verticalIntegral_def, verticalIntegral_def, verticalIntegral_def, integral_sub hF hG,
    mul_sub]

/-- Finite additivity of `verticalIntegral` for vertically integrable functions. -/
theorem verticalIntegral_finset_sum {ι : Type*} (s : Finset ι) {F : ι → ℂ → ℂ} {c : ℝ}
    (hF : ∀ i ∈ s, Complex.VerticalIntegrable (F i) c) :
    verticalIntegral (fun z ↦ ∑ i ∈ s, F i z) c = ∑ i ∈ s, verticalIntegral (F i) c := by
  simp_rw [verticalIntegral_def]
  rw [integral_finsetSum s hF, Finset.mul_sum]

/-- Norm bound for `verticalIntegral`. -/
theorem norm_verticalIntegral_le (F : ℂ → ℂ) (c : ℝ) :
    ‖verticalIntegral F c‖ ≤
      (2 * Real.pi)⁻¹ * ∫ t : ℝ, ‖F ((c : ℂ) + (t : ℂ) * Complex.I)‖ := by
  rw [verticalIntegral_def, norm_mul, norm_inv, Complex.norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
    (inv_nonneg.mpr Real.two_pi_pos.le)

/-- Factorization of a product of two normalized vertical integrals into a
`doubleVerticalIntegral`. -/
theorem verticalIntegral_mul_verticalIntegral (F G : ℂ → ℂ) (c d : ℝ) :
    verticalIntegral F c * verticalIntegral G d =
      doubleVerticalIntegral (fun s₁ s₂ ↦ F s₁ * G s₂) c d := by
  rw [doubleVerticalIntegral_def, verticalIntegral_def, verticalIntegral_def]
  simp_rw [verticalIntegral_def]
  rw [mul_assoc, ← integral_mul_const]
  congr 1
  refine integral_congr_ae (.of_forall fun t₁ ↦ ?_)
  dsimp only
  rw [mul_left_comm, ← integral_const_mul]

/-- Congruence along the vertical lines `Re s₁ = c₁` and `Re s₂ = c₂` in
`doubleVerticalIntegral`. -/
theorem doubleVerticalIntegral_congr {F G : ℂ → ℂ → ℂ} {c₁ c₂ : ℝ}
    (h : ∀ t₁ t₂ : ℝ,
      F ((c₁ : ℂ) + (t₁ : ℂ) * Complex.I) ((c₂ : ℂ) + (t₂ : ℂ) * Complex.I) =
      G ((c₁ : ℂ) + (t₁ : ℂ) * Complex.I) ((c₂ : ℂ) + (t₂ : ℂ) * Complex.I)) :
    doubleVerticalIntegral F c₁ c₂ = doubleVerticalIntegral G c₁ c₂ := by
  simp only [doubleVerticalIntegral_def]
  refine verticalIntegral_congr fun t₁ ↦ ?_
  exact verticalIntegral_congr fun t₂ ↦ h t₁ t₂

/-- Congruence for `doubleVerticalIntegral` stated via `s₁.re = c₁` and `s₂.re = c₂`. -/
theorem doubleVerticalIntegral_congr_of_re {F G : ℂ → ℂ → ℂ} {c₁ c₂ : ℝ}
    (h : ∀ s₁ s₂ : ℂ, s₁.re = c₁ → s₂.re = c₂ → F s₁ s₂ = G s₁ s₂) :
    doubleVerticalIntegral F c₁ c₂ = doubleVerticalIntegral G c₁ c₂ :=
  doubleVerticalIntegral_congr fun t₁ t₂ ↦ h _ _ (by simp) (by simp)

/-- Left scalar multiplication pulls out of `doubleVerticalIntegral`. -/
theorem doubleVerticalIntegral_const_mul (a : ℂ) (F : ℂ → ℂ → ℂ) (c₁ c₂ : ℝ) :
    doubleVerticalIntegral (fun s₁ s₂ ↦ a * F s₁ s₂) c₁ c₂ =
      a * doubleVerticalIntegral F c₁ c₂ := by
  rw [doubleVerticalIntegral_def, doubleVerticalIntegral_def]
  simp_rw [verticalIntegral_const_mul]

/-- Right scalar multiplication pulls out of `doubleVerticalIntegral`. -/
theorem doubleVerticalIntegral_mul_const (F : ℂ → ℂ → ℂ) (a : ℂ) (c₁ c₂ : ℝ) :
    doubleVerticalIntegral (fun s₁ s₂ ↦ F s₁ s₂ * a) c₁ c₂ =
      doubleVerticalIntegral F c₁ c₂ * a := by
  rw [doubleVerticalIntegral_def, doubleVerticalIntegral_def]
  simp_rw [verticalIntegral_mul_const]

/-- Additivity of `doubleVerticalIntegral` under inner and outer vertical integrability. -/
theorem doubleVerticalIntegral_add {F G : ℂ → ℂ → ℂ} {c₁ c₂ : ℝ}
    (hF_in : ∀ t₁ : ℝ,
      Complex.VerticalIntegrable (fun s₂ ↦ F ((c₁ : ℂ) + (t₁ : ℂ) * Complex.I) s₂) c₂)
    (hG_in : ∀ t₁ : ℝ,
      Complex.VerticalIntegrable (fun s₂ ↦ G ((c₁ : ℂ) + (t₁ : ℂ) * Complex.I) s₂) c₂)
    (hF_out :
      Complex.VerticalIntegrable (fun s₁ ↦ verticalIntegral (fun s₂ ↦ F s₁ s₂) c₂) c₁)
    (hG_out :
      Complex.VerticalIntegrable (fun s₁ ↦ verticalIntegral (fun s₂ ↦ G s₁ s₂) c₂) c₁) :
    doubleVerticalIntegral (fun s₁ s₂ ↦ F s₁ s₂ + G s₁ s₂) c₁ c₂ =
      doubleVerticalIntegral F c₁ c₂ + doubleVerticalIntegral G c₁ c₂ := by
  rw [doubleVerticalIntegral_def, doubleVerticalIntegral_def, doubleVerticalIntegral_def,
    ← verticalIntegral_add hF_out hG_out]
  exact verticalIntegral_congr fun t₁ ↦ verticalIntegral_add (hF_in t₁) (hG_in t₁)

/-- Subtractivity of `doubleVerticalIntegral` under inner and outer vertical integrability. -/
theorem doubleVerticalIntegral_sub {F G : ℂ → ℂ → ℂ} {c₁ c₂ : ℝ}
    (hF_in : ∀ t₁ : ℝ,
      Complex.VerticalIntegrable (fun s₂ ↦ F ((c₁ : ℂ) + (t₁ : ℂ) * Complex.I) s₂) c₂)
    (hG_in : ∀ t₁ : ℝ,
      Complex.VerticalIntegrable (fun s₂ ↦ G ((c₁ : ℂ) + (t₁ : ℂ) * Complex.I) s₂) c₂)
    (hF_out :
      Complex.VerticalIntegrable (fun s₁ ↦ verticalIntegral (fun s₂ ↦ F s₁ s₂) c₂) c₁)
    (hG_out :
      Complex.VerticalIntegrable (fun s₁ ↦ verticalIntegral (fun s₂ ↦ G s₁ s₂) c₂) c₁) :
    doubleVerticalIntegral (fun s₁ s₂ ↦ F s₁ s₂ - G s₁ s₂) c₁ c₂ =
      doubleVerticalIntegral F c₁ c₂ - doubleVerticalIntegral G c₁ c₂ := by
  rw [doubleVerticalIntegral_def, doubleVerticalIntegral_def, doubleVerticalIntegral_def,
    ← verticalIntegral_sub hF_out hG_out]
  exact verticalIntegral_congr fun t₁ ↦ verticalIntegral_sub (hF_in t₁) (hG_in t₁)

/-- Finite additivity of `doubleVerticalIntegral` under inner and outer vertical integrability. -/
theorem doubleVerticalIntegral_finset_sum {ι : Type*} (s : Finset ι) {F : ι → ℂ → ℂ → ℂ}
    {c₁ c₂ : ℝ}
    (h_in : ∀ i ∈ s, ∀ t₁ : ℝ,
      Complex.VerticalIntegrable (fun s₂ ↦ F i ((c₁ : ℂ) + (t₁ : ℂ) * Complex.I) s₂) c₂)
    (h_out : ∀ i ∈ s,
      Complex.VerticalIntegrable (fun s₁ ↦ verticalIntegral (fun s₂ ↦ F i s₁ s₂) c₂) c₁) :
    doubleVerticalIntegral (fun s₁ s₂ ↦ ∑ i ∈ s, F i s₁ s₂) c₁ c₂ =
      ∑ i ∈ s, doubleVerticalIntegral (F i) c₁ c₂ := by
  simp only [doubleVerticalIntegral_def]
  rw [← verticalIntegral_finset_sum s h_out]
  exact verticalIntegral_congr fun t₁ ↦
    verticalIntegral_finset_sum s fun i hi ↦ h_in i hi t₁

end VerticalIntegrals

/-! ### Unconditional `Re s > 1` bounds on `ζ(s)` and `1 / ζ(s)` -/

section ReciprocalZetaBounds

/-- Unconditional upper bound on `‖ζ(s)‖⁻¹` for `Re s > 1` via the Möbius Dirichlet series:
`‖riemannZeta s‖⁻¹ ≤ (riemannZeta s.re).re`. -/
theorem inv_norm_riemannZeta_le_of_one_lt {s : ℂ} (hs : 1 < s.re) :
    ‖riemannZeta s‖⁻¹ ≤ (riemannZeta s.re).re := by
  rw [← norm_inv, ← PaperLib.ArithmeticFunction.LSeries_moebius hs, LSeries]
  have hsum_L : Summable (LSeries.term ↗μ s) :=
    ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs
  have hsum_rpow : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-s.re)) :=
    (TauCeti.hasSum_nat_rpow_neg_riemannZeta_re hs).summable
  refine (norm_tsum_le_tsum_norm hsum_L.norm).trans ?_
  rw [← (TauCeti.hasSum_nat_rpow_neg_riemannZeta_re hs).tsum_eq]
  refine hsum_L.norm.tsum_le_tsum (fun n ↦ ?_) hsum_rpow
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Real.zero_rpow (by linarith : -s.re ≠ 0)]
  · rw [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_intCast,
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
      div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg n)]
    have hμ : |(μ n : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    exact mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg n) _) hμ

/-- Unconditional upper bound on `‖ζ(s)‖` for `Re s > 1`:
`‖riemannZeta s‖ ≤ (riemannZeta s.re).re`. -/
theorem norm_riemannZeta_le_of_one_lt {s : ℂ} (hs : 1 < s.re) :
    ‖riemannZeta s‖ ≤ (riemannZeta s.re).re := by
  rw [← LSeries_one_eq_riemannZeta hs, LSeries]
  have hsum_L : Summable (LSeries.term 1 s) := LSeriesSummable_one_iff.mpr hs
  have hsum_rpow : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-s.re)) :=
    (TauCeti.hasSum_nat_rpow_neg_riemannZeta_re hs).summable
  refine (norm_tsum_le_tsum_norm hsum_L.norm).trans ?_
  rw [← (TauCeti.hasSum_nat_rpow_neg_riemannZeta_re hs).tsum_eq]
  refine hsum_L.norm.tsum_le_tsum (fun n ↦ ?_) hsum_rpow
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Real.zero_rpow (by linarith : -s.re ≠ 0)]
  · rw [LSeries.term_of_ne_zero hn, Pi.one_apply, norm_div, norm_one,
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
      one_div, Real.rpow_neg (Nat.cast_nonneg n)]

/-- Monotonicity of `σ ↦ (riemannZeta σ).re` for `1 < c ≤ d`. -/
theorem riemannZeta_re_le_of_le {c d : ℝ} (hc : 1 < c) (hcd : c ≤ d) :
    (riemannZeta d).re ≤ (riemannZeta c).re := by
  have hd : 1 < d := hc.trans_le hcd
  have hsum_c := TauCeti.hasSum_nat_rpow_neg_riemannZeta_re hc
  have hsum_d := TauCeti.hasSum_nat_rpow_neg_riemannZeta_re hd
  rw [← hsum_c.tsum_eq, ← hsum_d.tsum_eq]
  refine hsum_d.summable.tsum_le_tsum (fun n ↦ ?_) hsum_c.summable
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Real.zero_rpow (by linarith : -c ≠ 0), Real.zero_rpow (by linarith : -d ≠ 0)]
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
    exact Real.rpow_le_rpow_of_exponent_le hn1 (neg_le_neg hcd)

/-- Uniform upper bound `‖riemannZeta s‖⁻¹ ≤ (riemannZeta c).re` on `Re s ≥ c > 1`. -/
theorem inv_norm_riemannZeta_le_of_le_re {c : ℝ} (hc : 1 < c) {s : ℂ} (hs : c ≤ s.re) :
    ‖riemannZeta s‖⁻¹ ≤ (riemannZeta c).re :=
  (inv_norm_riemannZeta_le_of_one_lt (hc.trans_le hs)).trans (riemannZeta_re_le_of_le hc hs)

/-- Existential uniform bound on `‖riemannZeta s‖⁻¹` on `Re s ≥ c` for any `1 < c`. -/
theorem exists_inv_norm_riemannZeta_le_of_one_lt {c : ℝ} (hc : 1 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, c ≤ s.re → ‖riemannZeta s‖⁻¹ ≤ C :=
  ⟨(riemannZeta c).re, riemannZeta_re_pos_of_one_lt hc,
    fun _ hs ↦ inv_norm_riemannZeta_le_of_le_re hc hs⟩

/-- Uniform upper bound `‖riemannZeta s‖ ≤ (riemannZeta c).re` on `Re s ≥ c > 1`. -/
theorem norm_riemannZeta_le_of_le_re {c : ℝ} (hc : 1 < c) {s : ℂ} (hs : c ≤ s.re) :
    ‖riemannZeta s‖ ≤ (riemannZeta c).re :=
  (norm_riemannZeta_le_of_one_lt (hc.trans_le hs)).trans (riemannZeta_re_le_of_le hc hs)

/-- Existential uniform bound on `‖riemannZeta s‖` on `Re s ≥ c` for any `1 < c`. -/
theorem exists_norm_riemannZeta_le_of_one_lt {c : ℝ} (hc : 1 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, c ≤ s.re → ‖riemannZeta s‖ ≤ C :=
  ⟨(riemannZeta c).re, riemannZeta_re_pos_of_one_lt hc,
    fun _ hs ↦ norm_riemannZeta_le_of_le_re hc hs⟩

end ReciprocalZetaBounds

/-! ### Mellin integral representation of the inner Ramanujan sum -/

section InnerRamanujanMellin

private lemma ofReal_div_cpow_neg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (s : ℂ) :
    ((a / b : ℝ) : ℂ) ^ (-s) = (a : ℂ) ^ (-s) * (b : ℂ) ^ s := by
  rw [div_eq_mul_inv, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg ha (inv_nonneg.mpr hb.le)]
  congr 1
  have hb0 : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have hmul : (b : ℂ) ^ (-s) * ((b⁻¹ : ℝ) : ℂ) ^ (-s) = 1 := by
    rw [← Complex.mul_cpow_ofReal_nonneg hb.le (inv_nonneg.mpr hb.le), ← Complex.ofReal_mul,
      mul_inv_cancel₀ hb.ne', Complex.ofReal_one, Complex.one_cpow]
  calc ((b⁻¹ : ℝ) : ℂ) ^ (-s)
      = ((b : ℂ) ^ s * (b : ℂ) ^ (-s)) * ((b⁻¹ : ℝ) : ℂ) ^ (-s) := by
        rw [← Complex.cpow_add _ _ hb0, add_neg_cancel, Complex.cpow_zero, one_mul]
    _ = (b : ℂ) ^ s * ((b : ℂ) ^ (-s) * ((b⁻¹ : ℝ) : ℂ) ^ (-s)) := by ring
    _ = (b : ℂ) ^ s := by rw [hmul, mul_one]

private lemma continuous_cpow_vertical {a : ℂ} (ha : a ≠ 0) (c : ℝ) :
    Continuous (fun t : ℝ ↦ a ^ ((c : ℂ) + (t : ℂ) * Complex.I)) := by
  simp_rw [Complex.cpow_def_of_ne_zero ha]
  fun_prop

private lemma continuous_riemannZeta_comp {g : ℝ → ℂ} (hg : Continuous g)
    (hre : ∀ t : ℝ, 1 < (g t).re) :
    Continuous (fun t : ℝ ↦ riemannZeta (g t)) := by
  rw [continuous_iff_continuousAt]
  intro t
  have hne1 : g t ≠ 1 := fun h ↦ by
    have := hre t
    rw [h, Complex.one_re] at this
    exact lt_irrefl 1 this
  exact (differentiableAt_riemannZeta hne1).continuousAt.comp (f := g) hg.continuousAt

private lemma continuous_inv_riemannZeta_comp {g : ℝ → ℂ} (hg : Continuous g)
    (hre : ∀ t : ℝ, 1 < (g t).re) :
    Continuous (fun t : ℝ ↦ (riemannZeta (g t))⁻¹) :=
  (continuous_riemannZeta_comp hg hre).inv₀ fun t ↦
    riemannZeta_ne_zero_of_one_lt_re (hre t)

private lemma verticalIntegrable_complexSigma_div_riemannZeta_mul (n : ℕ) {x c : ℝ}
    (hx : 0 < x) (hc : 1 < c) {W : ℝ → ℝ} (hW_diff : ContDiff ℝ ∞ W)
    (hW_supp : HasCompactSupport W) (hW_pos : tsupport W ⊆ Set.Ioi 0) :
    Complex.VerticalIntegrable
      (fun s ↦ ArithmeticFunction.complexSigma (1 - s) n / riemannZeta s *
        (x : ℂ) ^ s * mellinW W s) c := by
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦
        ArithmeticFunction.complexSigma (1 - ((c : ℂ) + (t : ℂ) * Complex.I)) n /
          riemannZeta ((c : ℂ) + (t : ℂ) * Complex.I) *
          (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) *
          mellinW W ((c : ℂ) + (t : ℂ) * Complex.I)) volume := by
    have hsig : Continuous fun t : ℝ ↦
        ArithmeticFunction.complexSigma (1 - ((c : ℂ) + (t : ℂ) * Complex.I)) n := by
      simp_rw [ArithmeticFunction.complexSigma_apply]
      refine continuous_finsetSum n.divisors fun d hd ↦ ?_
      have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hd).ne'
      simp_rw [Complex.cpow_def_of_ne_zero hd0]
      fun_prop
    have hζ_inv := continuous_inv_riemannZeta_comp
      (by fun_prop : Continuous fun t : ℝ ↦ (c : ℂ) + (t : ℂ) * Complex.I)
      fun t ↦ by simpa using hc
    have hx_cont : Continuous fun t : ℝ ↦ (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) :=
      continuous_cpow_vertical (Complex.ofReal_ne_zero.mpr hx.ne') c
    have hm_cont : Continuous fun t : ℝ ↦ mellinW W ((c : ℂ) + (t : ℂ) * Complex.I) :=
      (differentiable_mellinW hW_diff hW_supp hW_pos).continuous.comp (by fun_prop)
    simp_rw [div_eq_mul_inv]
    exact (((hsig.mul hζ_inv).mul hx_cont).mul hm_cont).aestronglyMeasurable
  let M : ℝ := (n.divisors.card : ℝ) * (riemannZeta c).re * x ^ c
  have hW_int := (verticalIntegrable_mellinW hW_diff hW_supp hW_pos c).norm.const_mul M
  refine hW_int.mono' hmeas (.of_forall fun t ↦ ?_)
  have hs_re : ((c : ℂ) + (t : ℂ) * Complex.I).re = c := by simp
  have h1s_re : (1 - ((c : ℂ) + (t : ℂ) * Complex.I)).re ≤ 0 := by
    simp only [Complex.sub_re, Complex.one_re, hs_re]
    linarith
  have hsig_bd : ‖ArithmeticFunction.complexSigma (1 - ((c : ℂ) + (t : ℂ) * Complex.I)) n‖ ≤
      (n.divisors.card : ℝ) :=
    norm_complexSigma_le_divisor_count h1s_re n
  have hζ_bd : ‖riemannZeta ((c : ℂ) + (t : ℂ) * Complex.I)‖⁻¹ ≤ (riemannZeta c).re :=
    inv_norm_riemannZeta_le_of_le_re hc (by simp)
  have hx_bd : ‖(x : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I)‖ = x ^ c := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx, hs_re]
  rw [norm_mul, norm_mul, norm_div, hx_bd]
  have h1 : ‖ArithmeticFunction.complexSigma (1 - ((c : ℂ) + (t : ℂ) * Complex.I)) n‖ /
      ‖riemannZeta ((c : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      (n.divisors.card : ℝ) * (riemannZeta c).re := by
    rw [div_eq_mul_inv]
    exact mul_le_mul hsig_bd hζ_bd (inv_nonneg.mpr (norm_nonneg _)) (Nat.cast_nonneg _)
  have h2 : ‖ArithmeticFunction.complexSigma (1 - ((c : ℂ) + (t : ℂ) * Complex.I)) n‖ /
      ‖riemannZeta ((c : ℂ) + (t : ℂ) * Complex.I)‖ * x ^ c ≤ M :=
    mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hx.le c)
  exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)

/-- Mellin contour-integral representation for the inner smoothed Ramanujan sum:
for `1 ≤ n`, `0 < x`, `1 < c`, and smooth compactly supported `W` in `(0, ∞)`,
`∑' q, c_q(n) W(q / x) = (2πi)⁻¹ ∫_{(c)} (σ_{1 - s}(n) / ζ(s)) x^s Ŵ(s) ds`. -/
theorem ramanujanSum_mellin_eq {n : ℕ} (hn : 1 ≤ n) {x c : ℝ} (hx : 0 < x) (hc : 1 < c)
    {W : ℝ → ℝ} (hW_diff : ContDiff ℝ ∞ W) (hW_supp : HasCompactSupport W)
    (hW_pos : tsupport W ⊆ Set.Ioi 0) :
    ∑' q : ℕ, ramanujanSum q n * (W (q / x) : ℂ) =
      verticalIntegral
        (fun s ↦ ArithmeticFunction.complexSigma (1 - s) n / riemannZeta s *
          (x : ℂ) ^ s * mellinW W s) c := by
  let F : ℕ → ℝ → ℂ := fun q t ↦
    (ramanujanSum q n / (q : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I)) *
      (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) *
      mellinW W ((c : ℂ) + (t : ℂ) * Complex.I)
  have hterm (q : ℕ) :
      ramanujanSum q n * (W (q / x) : ℂ) = (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, F q t := by
    rcases eq_or_ne q 0 with rfl | hq
    · simp [F]
    · have hqx : 0 < (q : ℝ) / x := div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq)) hx
      rw [← mellinW_eq_mellinInv_integral hW_diff hW_supp hW_pos c hqx,
        mul_left_comm, ← integral_const_mul]
      congr 1
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      simp only [F]
      rw [ofReal_div_cpow_neg (Nat.cast_nonneg q) hx ((c : ℂ) + (t : ℂ) * Complex.I),
        Complex.cpow_neg, div_eq_mul_inv, Complex.ofReal_natCast]
      ring
  have hF_int (q : ℕ) : Integrable (F q) volume := by
    rcases eq_or_ne q 0 with rfl | hq
    · simp [F]
    · have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq
      have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
      have hmeas : AEStronglyMeasurable (F q) volume := by
        have hq_cont : Continuous fun t : ℝ ↦ ((q : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I))⁻¹ := by
          simp_rw [← Complex.cpow_neg, Complex.cpow_def_of_ne_zero hq0]
          fun_prop
        have hx_cont : Continuous fun t : ℝ ↦ (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) :=
          continuous_cpow_vertical hx0 c
        have hm_cont : Continuous fun t : ℝ ↦ mellinW W ((c : ℂ) + (t : ℂ) * Complex.I) :=
          (differentiable_mellinW hW_diff hW_supp hW_pos).continuous.comp (by fun_prop)
        simp_rw [F, div_eq_mul_inv]
        exact (((continuous_const.mul hq_cont).mul hx_cont).mul hm_cont).aestronglyMeasurable
      have hq_pos : 0 < q := Nat.pos_of_ne_zero hq
      let Mq : ℝ := ‖ramanujanSum q n‖ / (q : ℝ) ^ c * x ^ c
      refine ((verticalIntegrable_mellinW hW_diff hW_supp hW_pos c).norm.const_mul Mq).mono'
        hmeas (.of_forall fun t ↦ ?_)
      have hs_re : ((c : ℂ) + (t : ℂ) * Complex.I).re = c := by simp
      simp only [F, norm_mul, norm_div]
      rw [Complex.norm_natCast_cpow_of_pos hq_pos, Complex.norm_cpow_eq_rpow_re_of_pos hx, hs_re]
  have hF_sum : Summable fun q : ℕ ↦ ∫ t : ℝ, ‖F q t‖ := by
    let S : ℝ := (∑ d ∈ n.divisors, (d : ℝ)) * x ^ c *
      ∫ t : ℝ, ‖mellinW W ((c : ℂ) + (t : ℂ) * Complex.I)‖
    have hsum_rpow : Summable (fun q : ℕ ↦ S * (q : ℝ) ^ (-c)) :=
      ((TauCeti.hasSum_nat_rpow_neg_riemannZeta_re hc).summable).mul_left S
    refine Summable.of_nonneg_of_le (fun q ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun q ↦ ?_) hsum_rpow
    rcases eq_or_ne q 0 with rfl | hq
    · simp [F, Real.zero_rpow (by linarith : -c ≠ 0)]
    · have hq_pos : 0 < q := Nat.pos_of_ne_zero hq
      have hnorm_eq : (fun t : ℝ ↦ ‖F q t‖) =
          fun t : ℝ ↦ (‖ramanujanSum q n‖ * (q : ℝ) ^ (-c) * x ^ c) *
            ‖mellinW W ((c : ℂ) + (t : ℂ) * Complex.I)‖ := by
        ext t
        have hs_re : ((c : ℂ) + (t : ℂ) * Complex.I).re = c := by simp
        simp only [F, norm_mul, norm_div]
        rw [Complex.norm_natCast_cpow_of_pos hq_pos, Complex.norm_cpow_eq_rpow_re_of_pos hx,
          hs_re, div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg q)]
      rw [hnorm_eq, integral_const_mul]
      have hbd1 : ‖ramanujanSum q n‖ ≤ ∑ d ∈ n.divisors, (d : ℝ) :=
        norm_ramanujanSum_le_sigma_one q hn
      have hbd2 : ‖ramanujanSum q n‖ * (q : ℝ) ^ (-c) * x ^ c *
          ∫ t : ℝ, ‖mellinW W ((c : ℂ) + (t : ℂ) * Complex.I)‖ ≤ S * (q : ℝ) ^ (-c) := by
        have _hq_nn : 0 ≤ (q : ℝ) ^ (-c) := Real.rpow_nonneg (Nat.cast_nonneg q) _
        have _hx_nn : 0 ≤ x ^ c := Real.rpow_nonneg hx.le c
        have _hi_nn : 0 ≤ ∫ t : ℝ, ‖mellinW W ((c : ℂ) + (t : ℂ) * Complex.I)‖ :=
          integral_nonneg fun _ ↦ norm_nonneg _
        dsimp only [S]
        calc ‖ramanujanSum q n‖ * (q : ℝ) ^ (-c) * x ^ c *
              ∫ t : ℝ, ‖mellinW W ((c : ℂ) + (t : ℂ) * Complex.I)‖
            ≤ (∑ d ∈ n.divisors, (d : ℝ)) * (q : ℝ) ^ (-c) * x ^ c *
                ∫ t : ℝ, ‖mellinW W ((c : ℂ) + (t : ℂ) * Complex.I)‖ := by
              gcongr
          _ = (∑ d ∈ n.divisors, (d : ℝ)) * x ^ c *
                (∫ t : ℝ, ‖mellinW W ((c : ℂ) + (t : ℂ) * Complex.I)‖) * (q : ℝ) ^ (-c) := by
              ring
      exact hbd2
  have hsum_int : Summable (fun q : ℕ ↦ ∫ t : ℝ, F q t) :=
    (hasSum_integral_of_summable_integral_norm hF_int hF_sum).summable
  simp_rw [hterm]
  rw [hsum_int.tsum_mul_left, integral_tsum_of_summable_integral_norm hF_int hF_sum,
    verticalIntegral_def]
  congr 1
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  let s : ℂ := (c : ℂ) + (t : ℂ) * Complex.I
  have hs : 1 < s.re := by simpa [s] using hc
  have hts : (∑' q : ℕ, F q t) =
      (∑' q : ℕ, ramanujanSum q n / (q : ℂ) ^ s) * (x : ℂ) ^ s * mellinW W s := by
    simp only [F, s, mul_assoc]
    rw [tsum_mul_right]
  rw [hts, tsum_ramanujanSum_div_cpow hn hs]

end InnerRamanujanMellin

/-! ### The `H(s₁, s₂; y)` integral, double vertical integral, and decomposition terms -/

section DoubleVerticalIntegralAndTerms

/-- The auxiliary vertical integral `H(s₁, s₂; y)` along `Re s₃ = c₃`:
`H(s₁, s₂; y) = (2πi)⁻¹ ∫_{(c₃)} (ζ(s₃) ζ(s₃+s₁-1) ζ(s₃+s₂-1) ζ(s₃+s₁+s₂-2) /`
`ζ(2s₃+s₁+s₂-2)) Ŵ(s₃) y^{s₃} ds₃`. -/
@[expose] noncomputable def ramanujanH (W : ℝ → ℝ) (s₁ s₂ : ℂ) (y c₃ : ℝ) : ℂ :=
  verticalIntegral
    (fun s₃ ↦
      riemannZeta s₃ * riemannZeta (s₃ + s₁ - 1) * riemannZeta (s₃ + s₂ - 1) *
        riemannZeta (s₃ + s₁ + s₂ - 2) / riemannZeta (2 * s₃ + s₁ + s₂ - 2) *
        mellinW W s₃ * (y : ℂ) ^ s₃)
    c₃

/-- Definitional unfolding of `ramanujanH`. -/
theorem ramanujanH_def (W : ℝ → ℝ) (s₁ s₂ : ℂ) (y c₃ : ℝ) :
    ramanujanH W s₁ s₂ y c₃ =
      verticalIntegral
        (fun s₃ ↦
          riemannZeta s₃ * riemannZeta (s₃ + s₁ - 1) * riemannZeta (s₃ + s₂ - 1) *
            riemannZeta (s₃ + s₁ + s₂ - 2) / riemannZeta (2 * s₃ + s₁ + s₂ - 2) *
            mellinW W s₃ * (y : ℂ) ^ s₃)
        c₃ :=
  rfl

private lemma summable_divisor_count_sq_div_rpow {c : ℝ} (hc : 1 < c) :
    Summable (fun n : ℕ ↦ (n.divisors.card : ℝ) ^ 2 / (n : ℝ) ^ c) := by
  have hL := (LSeriesSummable_pmul_complexSigma (a := 0) (b := 0) (s := (c : ℂ))
    (by simp [hc])).norm
  refine hL.congr fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Real.zero_rpow (by linarith : c ≠ 0)]
  · rw [LSeries.term_of_ne_zero hn, ArithmeticFunction.pmul_apply, norm_div, norm_mul,
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
    have h0 : ArithmeticFunction.complexSigma (0 : ℂ) n = (n.divisors.card : ℂ) := by
      rw [ArithmeticFunction.complexSigma_apply]
      simp
    simp [h0, sq]

/-- Dirichlet-series identity for `ramanujanH`: for `1 < Re s₁`, `1 < Re s₂`, `1 < c₃`, `0 < y`,
and smooth compactly supported `W` in `(0, ∞)`,
`∑' n, σ_{1 - s₁}(n) σ_{1 - s₂}(n) W(n / y) = ramanujanH W s₁ s₂ y c₃`. -/
theorem ramanujanH_eq_series {s₁ s₂ : ℂ} (hs₁ : 1 < s₁.re) (hs₂ : 1 < s₂.re)
    {y c₃ : ℝ} (hy : 0 < y) (hc₃ : 1 < c₃) {W : ℝ → ℝ} (hW_diff : ContDiff ℝ ∞ W)
    (hW_supp : HasCompactSupport W) (hW_pos : tsupport W ⊆ Set.Ioi 0) :
    ∑' n : ℕ, ArithmeticFunction.complexSigma (1 - s₁) n *
        ArithmeticFunction.complexSigma (1 - s₂) n * (W (n / y) : ℂ) =
      ramanujanH W s₁ s₂ y c₃ := by
  let G : ℕ → ℝ → ℂ := fun n t ↦
    (ArithmeticFunction.complexSigma (1 - s₁) n * ArithmeticFunction.complexSigma (1 - s₂) n /
      (n : ℂ) ^ ((c₃ : ℂ) + (t : ℂ) * Complex.I)) *
      mellinW W ((c₃ : ℂ) + (t : ℂ) * Complex.I) *
      (y : ℂ) ^ ((c₃ : ℂ) + (t : ℂ) * Complex.I)
  have hterm (n : ℕ) :
      ArithmeticFunction.complexSigma (1 - s₁) n *
        ArithmeticFunction.complexSigma (1 - s₂) n * (W (n / y) : ℂ) =
      (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, G n t := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [G]
    · have hny : 0 < (n : ℝ) / y := div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hy
      rw [← mellinW_eq_mellinInv_integral hW_diff hW_supp hW_pos c₃ hny,
        mul_left_comm, ← integral_const_mul]
      congr 1
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      simp only [G]
      rw [ofReal_div_cpow_neg (Nat.cast_nonneg n) hy ((c₃ : ℂ) + (t : ℂ) * Complex.I),
        Complex.cpow_neg, div_eq_mul_inv, Complex.ofReal_natCast]
      ring
  have hG_int (n : ℕ) : Integrable (G n) volume := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [G]
    · have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
      have hmeas : AEStronglyMeasurable (G n) volume := by
        have hn_cont : Continuous fun t : ℝ ↦ ((n : ℂ) ^ ((c₃ : ℂ) + (t : ℂ) * Complex.I))⁻¹ := by
          simp_rw [← Complex.cpow_neg, Complex.cpow_def_of_ne_zero hn0]
          fun_prop
        have hy_cont : Continuous fun t : ℝ ↦ (y : ℂ) ^ ((c₃ : ℂ) + (t : ℂ) * Complex.I) :=
          continuous_cpow_vertical hy0 c₃
        have hm_cont : Continuous fun t : ℝ ↦ mellinW W ((c₃ : ℂ) + (t : ℂ) * Complex.I) :=
          (differentiable_mellinW hW_diff hW_supp hW_pos).continuous.comp (by fun_prop)
        simp_rw [G, div_eq_mul_inv]
        exact (((continuous_const.mul hn_cont).mul hm_cont).mul hy_cont).aestronglyMeasurable
      have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
      let Mn : ℝ := ‖ArithmeticFunction.complexSigma (1 - s₁) n *
        ArithmeticFunction.complexSigma (1 - s₂) n‖ / (n : ℝ) ^ c₃ * y ^ c₃
      refine ((verticalIntegrable_mellinW hW_diff hW_supp hW_pos c₃).norm.const_mul Mn).mono'
        hmeas (.of_forall fun t ↦ ?_)
      have hs_re : ((c₃ : ℂ) + (t : ℂ) * Complex.I).re = c₃ := by simp
      simp only [G]
      rw [norm_mul, norm_mul, norm_div]
      rw [Complex.norm_natCast_cpow_of_pos hn_pos, Complex.norm_cpow_eq_rpow_re_of_pos hy, hs_re]
      exact le_of_eq (by dsimp only [Mn]; ring)
  have hG_sum : Summable fun n : ℕ ↦ ∫ t : ℝ, ‖G n t‖ := by
    let I : ℝ := ∫ t : ℝ, ‖mellinW W ((c₃ : ℂ) + (t : ℂ) * Complex.I)‖
    let S : ℝ := y ^ c₃ * I
    have hsum_d := (summable_divisor_count_sq_div_rpow hc₃).mul_left S
    refine Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) hsum_d
    rcases eq_or_ne n 0 with rfl | hn
    · simp [G, Real.zero_rpow (by linarith : c₃ ≠ 0)]
    · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
      have hnorm_eq : (fun t : ℝ ↦ ‖G n t‖) =
          fun t : ℝ ↦ (‖ArithmeticFunction.complexSigma (1 - s₁) n‖ *
            ‖ArithmeticFunction.complexSigma (1 - s₂) n‖ / (n : ℝ) ^ c₃ * y ^ c₃) *
            ‖mellinW W ((c₃ : ℂ) + (t : ℂ) * Complex.I)‖ := by
        ext t
        have hs_re : ((c₃ : ℂ) + (t : ℂ) * Complex.I).re = c₃ := by simp
        simp only [G, norm_mul, norm_div]
        rw [Complex.norm_natCast_cpow_of_pos hn_pos, Complex.norm_cpow_eq_rpow_re_of_pos hy, hs_re]
        ring
      rw [hnorm_eq, integral_const_mul]
      have hs₁' : (1 - s₁).re ≤ 0 := by simp; linarith
      have hs₂' : (1 - s₂).re ≤ 0 := by simp; linarith
      have hbd1 : ‖ArithmeticFunction.complexSigma (1 - s₁) n‖ ≤ (n.divisors.card : ℝ) :=
        norm_complexSigma_le_divisor_count hs₁' n
      have hbd2 : ‖ArithmeticFunction.complexSigma (1 - s₂) n‖ ≤ (n.divisors.card : ℝ) :=
        norm_complexSigma_le_divisor_count hs₂' n
      have hmul_bd : ‖ArithmeticFunction.complexSigma (1 - s₁) n‖ *
          ‖ArithmeticFunction.complexSigma (1 - s₂) n‖ ≤ (n.divisors.card : ℝ) ^ 2 := by
        rw [sq]
        exact mul_le_mul hbd1 hbd2 (norm_nonneg _) (Nat.cast_nonneg _)
      have _hnc_nn : 0 ≤ (n : ℝ) ^ c₃ := Real.rpow_nonneg (Nat.cast_nonneg n) _
      have _hy_nn : 0 ≤ y ^ c₃ := Real.rpow_nonneg hy.le c₃
      have _hI_nn : 0 ≤ I := integral_nonneg fun _ ↦ norm_nonneg _
      calc ‖ArithmeticFunction.complexSigma (1 - s₁) n‖ *
            ‖ArithmeticFunction.complexSigma (1 - s₂) n‖ / (n : ℝ) ^ c₃ * y ^ c₃ * I
          ≤ (n.divisors.card : ℝ) ^ 2 / (n : ℝ) ^ c₃ * y ^ c₃ * I := by
            gcongr
        _ = S * ((n.divisors.card : ℝ) ^ 2 / (n : ℝ) ^ c₃) := by
            dsimp only [S]; ring
  have hsum_int : Summable (fun n : ℕ ↦ ∫ t : ℝ, G n t) :=
    (hasSum_integral_of_summable_integral_norm hG_int hG_sum).summable
  simp_rw [hterm]
  rw [hsum_int.tsum_mul_left, integral_tsum_of_summable_integral_norm hG_int hG_sum,
    ramanujanH_def, verticalIntegral_def]
  congr 1
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  let s₃ : ℂ := (c₃ : ℂ) + (t : ℂ) * Complex.I
  have hs₃_re : s₃.re = c₃ := by simp [s₃]
  have hs₃ : max 1 (max (2 - s₁.re) (max (2 - s₂.re) (3 - (s₁.re + s₂.re)))) < s₃.re := by
    rw [hs₃_re]
    refine max_lt hc₃ (max_lt (by linarith) (max_lt (by linarith) (by linarith)))
  have hts : (∑' n : ℕ, G n t) =
      (∑' n : ℕ, ArithmeticFunction.complexSigma (1 - s₁) n *
        ArithmeticFunction.complexSigma (1 - s₂) n / (n : ℂ) ^ s₃) *
        mellinW W s₃ * (y : ℂ) ^ s₃ := by
    simp only [G, s₃, mul_assoc]
    rw [tsum_mul_right]
  rw [hts, tsum_complexSigma_mul_div_cpow hs₃]

/-- Uniform upper bound on `‖ramanujanH W s₁ s₂ y c₃‖` when `1 < c₁ ≤ Re s₁`, `1 < c₂ ≤ Re s₂`,
`1 < c₃`, and `0 < y`. -/
theorem norm_ramanujanH_le {c₁ c₂ c₃ y : ℝ} (hc₁ : 1 < c₁) (hc₂ : 1 < c₂) (hc₃ : 1 < c₃)
    (hy : 0 < y) {s₁ s₂ : ℂ} (hs₁ : c₁ ≤ s₁.re) (hs₂ : c₂ ≤ s₂.re) (W : ℝ → ℝ) :
    ‖ramanujanH W s₁ s₂ y c₃‖ ≤
      (2 * Real.pi)⁻¹ * ((riemannZeta c₃).re * (riemannZeta (c₃ + c₁ - 1)).re *
        (riemannZeta (c₃ + c₂ - 1)).re * (riemannZeta (c₃ + c₁ + c₂ - 2)).re *
        (riemannZeta (2 * c₃ + c₁ + c₂ - 2)).re * y ^ c₃) *
        ∫ t : ℝ, ‖mellinW W ((c₃ : ℂ) + (t : ℂ) * Complex.I)‖ := by
  have h1 : 1 < c₃ + c₁ - 1 := by linarith
  have h2 : 1 < c₃ + c₂ - 1 := by linarith
  have h3 : 1 < c₃ + c₁ + c₂ - 2 := by linarith
  have h4 : 1 < 2 * c₃ + c₁ + c₂ - 2 := by linarith
  have hc1' : ((c₃ + c₁ - 1 : ℝ) : ℂ) = (c₃ : ℂ) + (c₁ : ℂ) - 1 := by push_cast; rfl
  have hc2' : ((c₃ + c₂ - 1 : ℝ) : ℂ) = (c₃ : ℂ) + (c₂ : ℂ) - 1 := by push_cast; rfl
  have hc3' : ((c₃ + c₁ + c₂ - 2 : ℝ) : ℂ) = (c₃ : ℂ) + (c₁ : ℂ) + (c₂ : ℂ) - 2 := by
    push_cast; rfl
  have hc4' : ((2 * c₃ + c₁ + c₂ - 2 : ℝ) : ℂ) = 2 * (c₃ : ℂ) + (c₁ : ℂ) + (c₂ : ℂ) - 2 := by
    push_cast; rfl
  have p0 : 0 < (riemannZeta c₃).re := riemannZeta_re_pos_of_one_lt hc₃
  have p1 : 0 < (riemannZeta ((c₃ : ℂ) + (c₁ : ℂ) - 1)).re := by
    rw [← hc1']; exact riemannZeta_re_pos_of_one_lt h1
  have p2 : 0 < (riemannZeta ((c₃ : ℂ) + (c₂ : ℂ) - 1)).re := by
    rw [← hc2']; exact riemannZeta_re_pos_of_one_lt h2
  have p3 : 0 < (riemannZeta ((c₃ : ℂ) + (c₁ : ℂ) + (c₂ : ℂ) - 2)).re := by
    rw [← hc3']; exact riemannZeta_re_pos_of_one_lt h3
  have p4 : 0 < (riemannZeta (2 * (c₃ : ℂ) + (c₁ : ℂ) + (c₂ : ℂ) - 2)).re := by
    rw [← hc4']; exact riemannZeta_re_pos_of_one_lt h4
  let Z : ℝ → ℂ := fun t ↦
    riemannZeta ((c₃ : ℂ) + (t : ℂ) * Complex.I) *
      riemannZeta ((c₃ : ℂ) + (t : ℂ) * Complex.I + s₁ - 1) *
      riemannZeta ((c₃ : ℂ) + (t : ℂ) * Complex.I + s₂ - 1) *
      riemannZeta ((c₃ : ℂ) + (t : ℂ) * Complex.I + s₁ + s₂ - 2) /
      riemannZeta (2 * ((c₃ : ℂ) + (t : ℂ) * Complex.I) + s₁ + s₂ - 2) *
      (y : ℂ) ^ ((c₃ : ℂ) + (t : ℂ) * Complex.I)
  let F : ℝ → ℂ := fun t ↦ Z t * mellinW W ((c₃ : ℂ) + (t : ℂ) * Complex.I)
  have hF_eq : ∀ t : ℝ,
      riemannZeta ((c₃ : ℂ) + (t : ℂ) * Complex.I) *
          riemannZeta ((c₃ : ℂ) + (t : ℂ) * Complex.I + s₁ - 1) *
          riemannZeta ((c₃ : ℂ) + (t : ℂ) * Complex.I + s₂ - 1) *
          riemannZeta ((c₃ : ℂ) + (t : ℂ) * Complex.I + s₁ + s₂ - 2) /
          riemannZeta (2 * ((c₃ : ℂ) + (t : ℂ) * Complex.I) + s₁ + s₂ - 2) *
          mellinW W ((c₃ : ℂ) + (t : ℂ) * Complex.I) *
          (y : ℂ) ^ ((c₃ : ℂ) + (t : ℂ) * Complex.I) = F t := fun t ↦ by
    simp only [F, Z]; ring
  let M : ℝ := (riemannZeta c₃).re * (riemannZeta ((c₃ : ℂ) + (c₁ : ℂ) - 1)).re *
    (riemannZeta ((c₃ : ℂ) + (c₂ : ℂ) - 1)).re *
    (riemannZeta ((c₃ : ℂ) + (c₁ : ℂ) + (c₂ : ℂ) - 2)).re *
    (riemannZeta (2 * (c₃ : ℂ) + (c₁ : ℂ) + (c₂ : ℂ) - 2)).re * y ^ c₃
  have hM_nn : 0 ≤ M := by
    have _py := Real.rpow_nonneg hy.le c₃
    dsimp only [M]
    positivity
  have hRHS_nn : 0 ≤ (2 * Real.pi)⁻¹ * M *
      ∫ t : ℝ, ‖mellinW W ((c₃ : ℂ) + (t : ℂ) * Complex.I)‖ :=
    mul_nonneg (mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le) hM_nn)
      (integral_nonneg fun _ ↦ norm_nonneg _)
  by_cases hintF : Integrable (fun t : ℝ ↦ ‖F t‖) volume
  · have hZ_bd : ∀ t : ℝ, ‖Z t‖ ≤ M := fun t ↦ by
      have hs₃_re : ((c₃ : ℂ) + (t : ℂ) * Complex.I).re = c₃ := by simp
      have b0 : ‖riemannZeta ((c₃ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ (riemannZeta c₃).re :=
        norm_riemannZeta_le_of_le_re hc₃ (by simp)
      have b1 : ‖riemannZeta ((c₃ : ℂ) + (t : ℂ) * Complex.I + s₁ - 1)‖ ≤
          (riemannZeta ((c₃ : ℂ) + (c₁ : ℂ) - 1)).re := by
        rw [← hc1']; exact norm_riemannZeta_le_of_le_re h1 (by simp; linarith)
      have b2 : ‖riemannZeta ((c₃ : ℂ) + (t : ℂ) * Complex.I + s₂ - 1)‖ ≤
          (riemannZeta ((c₃ : ℂ) + (c₂ : ℂ) - 1)).re := by
        rw [← hc2']; exact norm_riemannZeta_le_of_le_re h2 (by simp; linarith)
      have b3 : ‖riemannZeta ((c₃ : ℂ) + (t : ℂ) * Complex.I + s₁ + s₂ - 2)‖ ≤
          (riemannZeta ((c₃ : ℂ) + (c₁ : ℂ) + (c₂ : ℂ) - 2)).re := by
        rw [← hc3']; exact norm_riemannZeta_le_of_le_re h3 (by simp; linarith)
      have b4 : ‖riemannZeta (2 * ((c₃ : ℂ) + (t : ℂ) * Complex.I) + s₁ + s₂ - 2)‖⁻¹ ≤
          (riemannZeta (2 * (c₃ : ℂ) + (c₁ : ℂ) + (c₂ : ℂ) - 2)).re := by
        rw [← hc4']; exact inv_norm_riemannZeta_le_of_le_re h4 (by simp; linarith)
      have by_eq : ‖(y : ℂ) ^ ((c₃ : ℂ) + (t : ℂ) * Complex.I)‖ = y ^ c₃ := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hy, hs₃_re]
      simp only [Z, norm_mul, norm_inv, by_eq, div_eq_mul_inv]
      dsimp only [M]
      gcongr
    have hpt : ∀ t : ℝ, ‖F t‖ ≤ M * ‖mellinW W ((c₃ : ℂ) + (t : ℂ) * Complex.I)‖ := fun t ↦ by
      rw [show F t = Z t * mellinW W ((c₃ : ℂ) + (t : ℂ) * Complex.I) from rfl, norm_mul]
      exact mul_le_mul_of_nonneg_right (hZ_bd t) (norm_nonneg _)
    let K₀ : ℝ :=
      ((riemannZeta c₃).re * (riemannZeta ((c₃ : ℂ) + (c₁ : ℂ) - 1)).re *
        (riemannZeta ((c₃ : ℂ) + (c₂ : ℂ) - 1)).re *
        (riemannZeta ((c₃ : ℂ) + (c₁ : ℂ) + (c₂ : ℂ) - 2)).re *
        (riemannZeta (2 * (c₃ : ℂ) + (c₁ : ℂ) + (c₂ : ℂ) - 2)).re)⁻¹ * y ^ c₃
    have hK₀_pos : 0 < K₀ := by
      have _py : 0 < y ^ c₃ := Real.rpow_pos_of_pos hy c₃
      dsimp only [K₀]
      positivity
    have hZ_low : ∀ t : ℝ, K₀ ≤ ‖Z t‖ := fun t ↦ by
      have hr0 : 1 < ((c₃ : ℂ) + (t : ℂ) * Complex.I).re := by simpa using hc₃
      have hr1 : 1 < ((c₃ : ℂ) + (t : ℂ) * Complex.I + s₁ - 1).re := by simp; linarith
      have hr2 : 1 < ((c₃ : ℂ) + (t : ℂ) * Complex.I + s₂ - 1).re := by simp; linarith
      have hr3 : 1 < ((c₃ : ℂ) + (t : ℂ) * Complex.I + s₁ + s₂ - 2).re := by simp; linarith
      have hr4 : 1 < (2 * ((c₃ : ℂ) + (t : ℂ) * Complex.I) + s₁ + s₂ - 2).re := by simp; linarith
      have a0 : (riemannZeta c₃).re⁻¹ ≤ ‖riemannZeta ((c₃ : ℂ) + (t : ℂ) * Complex.I)‖ :=
        inv_le_of_inv_le₀ (norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_lt_re hr0))
          (inv_norm_riemannZeta_le_of_le_re hc₃ (by simp))
      have a1 : (riemannZeta ((c₃ : ℂ) + (c₁ : ℂ) - 1)).re⁻¹ ≤
          ‖riemannZeta ((c₃ : ℂ) + (t : ℂ) * Complex.I + s₁ - 1)‖ :=
        inv_le_of_inv_le₀ (norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_lt_re hr1))
          (by rw [← hc1']; exact inv_norm_riemannZeta_le_of_le_re h1 (by simp; linarith))
      have a2 : (riemannZeta ((c₃ : ℂ) + (c₂ : ℂ) - 1)).re⁻¹ ≤
          ‖riemannZeta ((c₃ : ℂ) + (t : ℂ) * Complex.I + s₂ - 1)‖ :=
        inv_le_of_inv_le₀ (norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_lt_re hr2))
          (by rw [← hc2']; exact inv_norm_riemannZeta_le_of_le_re h2 (by simp; linarith))
      have a3 : (riemannZeta ((c₃ : ℂ) + (c₁ : ℂ) + (c₂ : ℂ) - 2)).re⁻¹ ≤
          ‖riemannZeta ((c₃ : ℂ) + (t : ℂ) * Complex.I + s₁ + s₂ - 2)‖ :=
        inv_le_of_inv_le₀ (norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_lt_re hr3))
          (by rw [← hc3']; exact inv_norm_riemannZeta_le_of_le_re h3 (by simp; linarith))
      have a4 : (riemannZeta (2 * (c₃ : ℂ) + (c₁ : ℂ) + (c₂ : ℂ) - 2)).re⁻¹ ≤
          ‖riemannZeta (2 * ((c₃ : ℂ) + (t : ℂ) * Complex.I) + s₁ + s₂ - 2)‖⁻¹ :=
        inv_anti₀ (norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_lt_re hr4))
          (by rw [← hc4']; exact norm_riemannZeta_le_of_le_re h4 (by simp; linarith))
      have hs₃_re : ((c₃ : ℂ) + (t : ℂ) * Complex.I).re = c₃ := by simp
      have by_eq : ‖(y : ℂ) ^ ((c₃ : ℂ) + (t : ℂ) * Complex.I)‖ = y ^ c₃ := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hy, hs₃_re]
      simp only [Z, norm_mul, norm_inv, by_eq, div_eq_mul_inv]
      dsimp only [K₀]
      simp only [mul_inv]
      gcongr
    have hZ_cont : Continuous Z := by
      have hc0 := continuous_riemannZeta_comp
        (by fun_prop : Continuous fun t : ℝ ↦ (c₃ : ℂ) + (t : ℂ) * Complex.I)
        fun t ↦ by simpa using hc₃
      have hc1 := continuous_riemannZeta_comp
        (by fun_prop : Continuous fun t : ℝ ↦ (c₃ : ℂ) + (t : ℂ) * Complex.I + s₁ - 1)
        fun t ↦ by simp; linarith
      have hc2 := continuous_riemannZeta_comp
        (by fun_prop : Continuous fun t : ℝ ↦ (c₃ : ℂ) + (t : ℂ) * Complex.I + s₂ - 1)
        fun t ↦ by simp; linarith
      have hc3 := continuous_riemannZeta_comp
        (by fun_prop : Continuous fun t : ℝ ↦ (c₃ : ℂ) + (t : ℂ) * Complex.I + s₁ + s₂ - 2)
        fun t ↦ by simp; linarith
      have hc4_inv := continuous_inv_riemannZeta_comp
        (by fun_prop : Continuous fun t : ℝ ↦
          2 * ((c₃ : ℂ) + (t : ℂ) * Complex.I) + s₁ + s₂ - 2)
        fun t ↦ by simp; linarith
      have hy_cont := continuous_cpow_vertical (Complex.ofReal_ne_zero.mpr hy.ne') c₃
      simp only [Z, div_eq_mul_inv]
      exact ((((hc0.mul hc1).mul hc2).mul hc3).mul hc4_inv).mul hy_cont
    have hmeas_m : AEStronglyMeasurable
        (fun t : ℝ ↦ ‖mellinW W ((c₃ : ℂ) + (t : ℂ) * Complex.I)‖) volume := by
      have hm_eq : (fun t : ℝ ↦ ‖mellinW W ((c₃ : ℂ) + (t : ℂ) * Complex.I)‖) =
          fun t : ℝ ↦ ‖F t‖ * (‖Z t‖)⁻¹ := by
        ext t
        have hZ_ne : ‖Z t‖ ≠ 0 := (hK₀_pos.trans_le (hZ_low t)).ne'
        simp only [F, norm_mul]
        field_simp [hZ_ne]
      rw [hm_eq]
      have hZ_inv_cont : Continuous fun t : ℝ ↦ (‖Z t‖)⁻¹ :=
        hZ_cont.norm.inv₀ fun t ↦ (hK₀_pos.trans_le (hZ_low t)).ne'
      exact hintF.aestronglyMeasurable.mul hZ_inv_cont.aestronglyMeasurable
    have hint : Integrable (fun t : ℝ ↦ ‖mellinW W ((c₃ : ℂ) + (t : ℂ) * Complex.I)‖) volume := by
      refine (hintF.const_mul K₀⁻¹).mono' hmeas_m (.of_forall fun t ↦ ?_)
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      have hZ_ne : 0 < ‖Z t‖ := hK₀_pos.trans_le (hZ_low t)
      have hinv_le : (‖Z t‖)⁻¹ ≤ K₀⁻¹ := inv_anti₀ hK₀_pos (hZ_low t)
      calc ‖mellinW W ((c₃ : ℂ) + (t : ℂ) * Complex.I)‖
          = ‖F t‖ * (‖Z t‖)⁻¹ := by
            simp only [F, norm_mul]
            field_simp [hZ_ne.ne']
        _ ≤ ‖F t‖ * K₀⁻¹ := mul_le_mul_of_nonneg_left hinv_le (norm_nonneg _)
        _ = K₀⁻¹ * ‖F t‖ := mul_comm _ _
    have hi := integral_mono hintF (hint.const_mul M) hpt
    rw [integral_const_mul] at hi
    rw [ramanujanH_def]
    refine (norm_verticalIntegral_le _ c₃).trans ?_
    simp_rw [hF_eq]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr Real.two_pi_pos.le)
  · have hzero : ramanujanH W s₁ s₂ y c₃ = 0 := by
      rw [ramanujanH_def, verticalIntegral_def]
      simp_rw [hF_eq]
      rw [integral_undef (mt Integrable.norm hintF), mul_zero]
    rw [hzero, norm_zero]
    dsimp only [M] at hRHS_nn
    simpa [mul_assoc] using hRHS_nn

/-- Double vertical contour-integral representation for `smoothedSecondMoment W x y`:
for `0 < x`, `0 < y`, `1 < c₁`, `1 < c₂`, `1 < c₃`, and smooth compactly supported `W` in
`(0, ∞)`, `smoothedSecondMoment W x y` equals
`(2πi)⁻² ∫_{(c₁)} ∫_{(c₂)} (H(s₁, s₂; y) / (ζ(s₁) ζ(s₂))) x^{s₁+s₂} Ŵ(s₁) Ŵ(s₂) ds₂ ds₁`. -/
theorem smoothedSecondMoment_eq_doubleVerticalIntegral {x y c₁ c₂ c₃ : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hc₁ : 1 < c₁) (hc₂ : 1 < c₂) (hc₃ : 1 < c₃)
    {W : ℝ → ℝ} (hW_diff : ContDiff ℝ ∞ W) (hW_supp : HasCompactSupport W)
    (hW_pos : tsupport W ⊆ Set.Ioi 0) :
    smoothedSecondMoment W x y =
      doubleVerticalIntegral
        (fun s₁ s₂ ↦
          ramanujanH W s₁ s₂ y c₃ / (riemannZeta s₁ * riemannZeta s₂) *
            (x : ℂ) ^ (s₁ + s₂) * mellinW W s₁ * mellinW W s₂)
        c₁ c₂ := by
  obtain ⟨a, b, ha, _, hsub, hzero⟩ := exists_Icc_subset_Ioi_of_tsupport hW_supp hW_pos
  have hW_Ioc : Function.support W ⊆ Set.Ioc 0 b := fun t ht ↦
    ⟨ha.trans_le (hsub (subset_tsupport W ht)).1, (hsub (subset_tsupport W ht)).2⟩
  have hvanish : ∀ {z : ℝ} {k : ℕ}, 0 < z → k ∉ Finset.Icc 1 ⌊b * z⌋₊ → W (k / z) = 0 := by
    intro z k hz hk
    simp only [Finset.mem_Icc, not_and_or, not_le] at hk
    rcases hk with hk0 | hkB
    · have hk' : k = 0 := by omega
      subst hk'
      rw [Nat.cast_zero, zero_div]
      exact hzero 0 fun h ↦ (lt_irrefl (0 : ℝ)) (ha.trans_le h.1)
    · exact hzero _ fun h ↦ not_lt_of_ge h.2 ((lt_div_iff₀ hz).mpr (Nat.lt_of_floor_lt hkB))
  rw [smoothedSecondMoment_eq_finset_sum hx hy hW_Ioc]
  let K : ℕ → ℂ → ℂ → ℂ := fun n s₁ s₂ ↦
    (ArithmeticFunction.complexSigma (1 - s₁) n *
        ArithmeticFunction.complexSigma (1 - s₂) n * (W (n / y) : ℂ)) /
      (riemannZeta s₁ * riemannZeta s₂) * (x : ℂ) ^ (s₁ + s₂) * mellinW W s₁ * mellinW W s₂
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hK_factor (n : ℕ) (s₁ s₂ : ℂ) :
      K n s₁ s₂ =
        ((ArithmeticFunction.complexSigma (1 - s₁) n / riemannZeta s₁ *
            (x : ℂ) ^ s₁ * mellinW W s₁) * (W (n / y) : ℂ)) *
          (ArithmeticFunction.complexSigma (1 - s₂) n / riemannZeta s₂ *
            (x : ℂ) ^ s₂ * mellinW W s₂) := by
    simp only [K, Complex.cpow_add _ _ hx0]
    ring
  have h_term (n : ℕ) (hn : n ∈ Finset.Icc 1 ⌊b * y⌋₊) :
      (∑ q ∈ Finset.Icc 1 ⌊b * x⌋₊, ramanujanSum q n * (W (q / x) : ℂ)) ^ 2 *
          (W (n / y) : ℂ) =
        doubleVerticalIntegral (K n) c₁ c₂ := by
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hsum_q :
        (∑ q ∈ Finset.Icc 1 ⌊b * x⌋₊, ramanujanSum q n * (W (q / x) : ℂ)) =
          ∑' q : ℕ, ramanujanSum q n * (W (q / x) : ℂ) :=
      (tsum_eq_sum fun q hq ↦ by simp [hvanish hx hq]).symm
    have hm₁ := ramanujanSum_mellin_eq hn1 hx hc₁ hW_diff hW_supp hW_pos
    have hm₂ := ramanujanSum_mellin_eq hn1 hx hc₂ hW_diff hW_supp hW_pos
    rw [hsum_q, sq]
    conv_lhs =>
      arg 1; arg 1; rw [hm₁]
    conv_lhs =>
      arg 1; arg 2; rw [hm₂]
    rw [verticalIntegral_mul_verticalIntegral, ← doubleVerticalIntegral_mul_const]
    refine doubleVerticalIntegral_congr fun t₁ t₂ ↦ ?_
    rw [hK_factor n _ _]
    ring
  rw [Finset.sum_congr rfl h_term]
  have h_in (n : ℕ) (_ : n ∈ Finset.Icc 1 ⌊b * y⌋₊) (t₁ : ℝ) :
      Complex.VerticalIntegrable (fun s₂ ↦ K n ((c₁ : ℂ) + (t₁ : ℂ) * Complex.I) s₂) c₂ := by
    simp_rw [hK_factor n]
    exact (verticalIntegrable_complexSigma_div_riemannZeta_mul n hx hc₂ hW_diff hW_supp
      hW_pos).const_mul _
  have h_out (n : ℕ) (_ : n ∈ Finset.Icc 1 ⌊b * y⌋₊) :
      Complex.VerticalIntegrable (fun s₁ ↦ verticalIntegral (fun s₂ ↦ K n s₁ s₂) c₂) c₁ := by
    have hrew : (fun s₁ ↦ verticalIntegral (fun s₂ ↦ K n s₁ s₂) c₂) =
        fun s₁ ↦ (ArithmeticFunction.complexSigma (1 - s₁) n / riemannZeta s₁ *
          (x : ℂ) ^ s₁ * mellinW W s₁) *
          ((W (n / y) : ℂ) * verticalIntegral
            (fun s₂ ↦ ArithmeticFunction.complexSigma (1 - s₂) n / riemannZeta s₂ *
              (x : ℂ) ^ s₂ * mellinW W s₂) c₂) := by
      ext s₁
      simp_rw [hK_factor n]
      rw [verticalIntegral_const_mul]
      ring
    rw [hrew]
    exact (verticalIntegrable_complexSigma_div_riemannZeta_mul n hx hc₁ hW_diff hW_supp
      hW_pos).mul_const _
  rw [← doubleVerticalIntegral_finset_sum (Finset.Icc 1 ⌊b * y⌋₊) h_in h_out]
  refine doubleVerticalIntegral_congr fun t₁ t₂ ↦ ?_
  let s₁ : ℂ := (c₁ : ℂ) + (t₁ : ℂ) * Complex.I
  let s₂ : ℂ := (c₂ : ℂ) + (t₂ : ℂ) * Complex.I
  have hs₁ : 1 < s₁.re := by simpa [s₁] using hc₁
  have hs₂ : 1 < s₂.re := by simpa [s₂] using hc₂
  have hsum_n :
      ∑ n ∈ Finset.Icc 1 ⌊b * y⌋₊,
          ArithmeticFunction.complexSigma (1 - s₁) n *
            ArithmeticFunction.complexSigma (1 - s₂) n * (W (n / y) : ℂ) =
        ramanujanH W s₁ s₂ y c₃ := by
    rw [← ramanujanH_eq_series hs₁ hs₂ hy hc₃ hW_diff hW_supp hW_pos]
    exact (tsum_eq_sum fun n hn ↦ by simp [hvanish hy hn]).symm
  dsimp only [K]
  rw [← hsum_n, Finset.sum_div, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]

/-- The main double-integral term `C₁` after shifting `s₃` past `1`. -/
@[expose] noncomputable def termC1 (W : ℝ → ℝ) (x y c₁ c₂ : ℝ) : ℂ :=
  doubleVerticalIntegral
    (fun s₁ s₂ ↦
      riemannZeta (s₁ + s₂ - 1) / riemannZeta (s₁ + s₂) * (y : ℂ) * mellinW W 1 *
        (x : ℂ) ^ (s₁ + s₂) * mellinW W s₁ * mellinW W s₂)
    c₁ c₂

/-- Definitional unfolding of `termC1`. -/
theorem termC1_def (W : ℝ → ℝ) (x y c₁ c₂ : ℝ) :
    termC1 W x y c₁ c₂ =
      doubleVerticalIntegral
        (fun s₁ s₂ ↦
          riemannZeta (s₁ + s₂ - 1) / riemannZeta (s₁ + s₂) * (y : ℂ) * mellinW W 1 *
            (x : ℂ) ^ (s₁ + s₂) * mellinW W s₁ * mellinW W s₂)
        c₁ c₂ :=
  rfl

/-- The double-integral term `C₂` from the residue at `s₃ = 2 - s₂`. -/
@[expose] noncomputable def termC2 (W : ℝ → ℝ) (x y c₁ c₂ : ℝ) : ℂ :=
  doubleVerticalIntegral
    (fun s₁ s₂ ↦
      riemannZeta (2 - s₂) * riemannZeta (1 - s₂ + s₁) /
          (riemannZeta (2 + s₁ - s₂) * riemannZeta s₂) *
        (y : ℂ) ^ (2 - s₂) * mellinW W (2 - s₂) * (x : ℂ) ^ (s₁ + s₂) *
        mellinW W s₁ * mellinW W s₂)
    c₁ c₂

/-- Definitional unfolding of `termC2`. -/
theorem termC2_def (W : ℝ → ℝ) (x y c₁ c₂ : ℝ) :
    termC2 W x y c₁ c₂ =
      doubleVerticalIntegral
        (fun s₁ s₂ ↦
          riemannZeta (2 - s₂) * riemannZeta (1 - s₂ + s₁) /
              (riemannZeta (2 + s₁ - s₂) * riemannZeta s₂) *
            (y : ℂ) ^ (2 - s₂) * mellinW W (2 - s₂) * (x : ℂ) ^ (s₁ + s₂) *
            mellinW W s₁ * mellinW W s₂)
        c₁ c₂ :=
  rfl

/-- The secondary double-integral term `C₃` from the residue at `s₃ = 2 - s₁`. -/
@[expose] noncomputable def termC3 (W : ℝ → ℝ) (x y c₁ c₂ : ℝ) : ℂ :=
  doubleVerticalIntegral
    (fun s₁ s₂ ↦
      riemannZeta (2 - s₁) * riemannZeta (1 - s₁ + s₂) /
          (riemannZeta (2 + s₂ - s₁) * riemannZeta s₁) *
        (y : ℂ) ^ (2 - s₁) * mellinW W (2 - s₁) * (x : ℂ) ^ (s₁ + s₂) *
        mellinW W s₁ * mellinW W s₂)
    c₁ c₂

/-- Definitional unfolding of `termC3`. -/
theorem termC3_def (W : ℝ → ℝ) (x y c₁ c₂ : ℝ) :
    termC3 W x y c₁ c₂ =
      doubleVerticalIntegral
        (fun s₁ s₂ ↦
          riemannZeta (2 - s₁) * riemannZeta (1 - s₁ + s₂) /
              (riemannZeta (2 + s₂ - s₁) * riemannZeta s₁) *
            (y : ℂ) ^ (2 - s₁) * mellinW W (2 - s₁) * (x : ℂ) ^ (s₁ + s₂) *
            mellinW W s₁ * mellinW W s₂)
        c₁ c₂ :=
  rfl

/-- The double-integral term `C₄` from the residue at `s₃ = 3 - s₁ - s₂`. -/
@[expose] noncomputable def termC4 (W : ℝ → ℝ) (x y c₁ c₂ : ℝ) : ℂ :=
  doubleVerticalIntegral
    (fun s₁ s₂ ↦
      riemannZeta (3 - s₁ - s₂) * riemannZeta (2 - s₁) * riemannZeta (2 - s₂) /
          (riemannZeta (4 - (s₁ + s₂)) * riemannZeta s₁ * riemannZeta s₂) *
        (y : ℂ) ^ (3 - s₂ - s₁) * (x : ℂ) ^ (s₁ + s₂) *
        mellinW W (3 - s₁ - s₂) * mellinW W s₁ * mellinW W s₂)
    c₁ c₂

/-- Definitional unfolding of `termC4`. -/
theorem termC4_def (W : ℝ → ℝ) (x y c₁ c₂ : ℝ) :
    termC4 W x y c₁ c₂ =
      doubleVerticalIntegral
        (fun s₁ s₂ ↦
          riemannZeta (3 - s₁ - s₂) * riemannZeta (2 - s₁) * riemannZeta (2 - s₂) /
              (riemannZeta (4 - (s₁ + s₂)) * riemannZeta s₁ * riemannZeta s₂) *
            (y : ℂ) ^ (3 - s₂ - s₁) * (x : ℂ) ^ (s₁ + s₂) *
            mellinW W (3 - s₁ - s₂) * mellinW W s₁ * mellinW W s₂)
        c₁ c₂ :=
  rfl

/-- The triple-integral remainder term `R` on the shifted `s₃`-contour `Re s₃ = c₃'`. -/
@[expose] noncomputable def termR (W : ℝ → ℝ) (x y c₁ c₂ c₃' : ℝ) : ℂ :=
  doubleVerticalIntegral
    (fun s₁ s₂ ↦
      verticalIntegral
        (fun s₃ ↦
          riemannZeta s₃ * riemannZeta (s₃ + s₁ - 1) * riemannZeta (s₃ + s₂ - 1) *
              riemannZeta (s₃ + s₁ + s₂ - 2) /
              (riemannZeta (2 * s₃ + s₁ + s₂ - 2) * riemannZeta s₁ * riemannZeta s₂) *
            (y : ℂ) ^ s₃ * (x : ℂ) ^ (s₁ + s₂) *
            mellinW W s₃ * mellinW W s₁ * mellinW W s₂)
        c₃')
    c₁ c₂

/-- Definitional unfolding of `termR`. -/
theorem termR_def (W : ℝ → ℝ) (x y c₁ c₂ c₃' : ℝ) :
    termR W x y c₁ c₂ c₃' =
      doubleVerticalIntegral
        (fun s₁ s₂ ↦
          verticalIntegral
            (fun s₃ ↦
              riemannZeta s₃ * riemannZeta (s₃ + s₁ - 1) * riemannZeta (s₃ + s₂ - 1) *
                  riemannZeta (s₃ + s₁ + s₂ - 2) /
                  (riemannZeta (2 * s₃ + s₁ + s₂ - 2) * riemannZeta s₁ * riemannZeta s₂) *
                (y : ℂ) ^ s₃ * (x : ℂ) ^ (s₁ + s₂) *
                mellinW W s₃ * mellinW W s₁ * mellinW W s₂)
            c₃')
        c₁ c₂ :=
  rfl

/-- Expressing `termR` in terms of `ramanujanH` by pulling the `(s₁, s₂)` factors outside the
inner `s₃`-integral. -/
theorem termR_eq_doubleVerticalIntegral_ramanujanH (W : ℝ → ℝ) (x y c₁ c₂ c₃' : ℝ) :
    termR W x y c₁ c₂ c₃' =
      doubleVerticalIntegral
        (fun s₁ s₂ ↦
          ramanujanH W s₁ s₂ y c₃' / (riemannZeta s₁ * riemannZeta s₂) *
            (x : ℂ) ^ (s₁ + s₂) * mellinW W s₁ * mellinW W s₂)
        c₁ c₂ := by
  rw [termR_def]
  refine doubleVerticalIntegral_congr fun t₁ t₂ ↦ ?_
  let s₁ : ℂ := (c₁ : ℂ) + (t₁ : ℂ) * Complex.I
  let s₂ : ℂ := (c₂ : ℂ) + (t₂ : ℂ) * Complex.I
  change verticalIntegral (fun s₃ ↦ _) c₃' =
    ramanujanH W s₁ s₂ y c₃' / (riemannZeta s₁ * riemannZeta s₂) *
      (x : ℂ) ^ (s₁ + s₂) * mellinW W s₁ * mellinW W s₂
  rw [ramanujanH_def, div_eq_mul_inv, mul_assoc, mul_assoc, mul_assoc,
    ← verticalIntegral_mul_const]
  refine verticalIntegral_congr fun t₃ ↦ ?_
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- Before shifting the `s₃` contour (for `1 < c₁, 1 < c₂, 1 < c₃`), `smoothedSecondMoment W x y`
equals `termR W x y c₁ c₂ c₃`. -/
theorem smoothedSecondMoment_eq_termR {x y c₁ c₂ c₃ : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hc₁ : 1 < c₁) (hc₂ : 1 < c₂) (hc₃ : 1 < c₃)
    {W : ℝ → ℝ} (hW_diff : ContDiff ℝ ∞ W) (hW_supp : HasCompactSupport W)
    (hW_pos : tsupport W ⊆ Set.Ioi 0) :
    smoothedSecondMoment W x y = termR W x y c₁ c₂ c₃ := by
  rw [smoothedSecondMoment_eq_doubleVerticalIntegral hx hy hc₁ hc₂ hc₃ hW_diff hW_supp hW_pos,
    termR_eq_doubleVerticalIntegral_ramanujanH]

end DoubleVerticalIntegralAndTerms

end Papers.arxiv_2506_18395
