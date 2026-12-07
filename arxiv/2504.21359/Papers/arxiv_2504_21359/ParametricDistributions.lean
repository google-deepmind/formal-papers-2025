module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Kondo, Sachiko Nakajima, Makiko
   Sasada, "Ultra-Discretization of Yang-Baxter Maps, Probability Distributions and Independence
   Preserving Property", arXiv:2504.21359 (v3), https://arxiv.org/abs/2504.21359v3, DOI:
   https://doi.org/10.3842/SIGMA.2025.084. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.GeneralizedInverseGaussian
public import PaperLib.Probability.Distributions.Scheffe
public import TauCeti.Probability.Distributions.AsymmetricLaplace.Basic
public import TauCeti.Probability.Distributions.BetaPrime.Basic
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.Gamma.Basic
public import Papers.arxiv_2504_21359.ModelDefs

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Parametric Probability Distributions and Canonical Upstream Bridges

This module establishes kernel integrability, strict positivity of normalizing constants,
probability-measure normalization, positive-orthant support (`ν (Set.Iic 0) = 0`), atomlessness and
non-Dirac properties, the shifted-and-truncated exponential characterization of `mExpGIG`, and
bridges to canonical upstream probability distributions (`expMeasure`, `gigMeasure`,
`betaPrimeMeasure`, and `asymmetricLaplaceMeasure`) for the seven parametric families (`sExp`,
`gBe'`, `K`, `GIG`, `mExpB`, `mExpK`, `mExpGIG`) of Kondo, Nakajima, and Sasada
(`arXiv:2504.21359v3`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2504_21359.nullSingletonClass_withDensity_volume`,
  `Papers.arxiv_2504_21359.isNonDirac_toProbabilityMeasure_withDensity`,
  `Papers.arxiv_2504_21359.isNonDirac_posRealProbOfMeasure_withDensity`
* `Papers.arxiv_2504_21359.gaMeasure_Iic_zero`,
  `Papers.arxiv_2504_21359.sExpNormConst_eq`,
  `Papers.arxiv_2504_21359.sExpPDFReal_eq`,
  `Papers.arxiv_2504_21359.isProbabilityMeasure_sExpMeasure`,
  `Papers.arxiv_2504_21359.sExpMeasure_eq_map_expMeasure`
* `Papers.arxiv_2504_21359.gigParamKernel_eq_gigKernel`,
  `Papers.arxiv_2504_21359.gigParamMeasure_eq_gigMeasure`,
  `Papers.arxiv_2504_21359.isProbabilityMeasure_gigParamMeasure`,
  `Papers.arxiv_2504_21359.gigParamMeasure_Iic_zero`
* `Papers.arxiv_2504_21359.integrable_gBePrimeKernel`,
  `Papers.arxiv_2504_21359.isProbabilityMeasure_gBePrimeMeasure`,
  `Papers.arxiv_2504_21359.gBePrimeMeasure_Iic_zero`,
  `Papers.arxiv_2504_21359.gBePrimeMeasure_one_one_eq_betaPrimeMeasure`
* `Papers.arxiv_2504_21359.integrable_kummerKernel`,
  `Papers.arxiv_2504_21359.isProbabilityMeasure_kummerMeasure`,
  `Papers.arxiv_2504_21359.kummerMeasure_Iic_zero`
* `Papers.arxiv_2504_21359.integrable_mExpBKernel`,
  `Papers.arxiv_2504_21359.isProbabilityMeasure_mExpBMeasure`,
  `Papers.arxiv_2504_21359.mExpBMeasure_zero_zero_eq_asymmetricLaplaceMeasure`
* `Papers.arxiv_2504_21359.integrable_mExpKKernel`,
  `Papers.arxiv_2504_21359.isProbabilityMeasure_mExpKMeasure`
* `Papers.arxiv_2504_21359.integrable_mExpGIGKernel`,
  `Papers.arxiv_2504_21359.isProbabilityMeasure_mExpGIGMeasure`,
  `Papers.arxiv_2504_21359.mExpGIGPDFReal_eq_indicator`,
  `Papers.arxiv_2504_21359.support_mExpGIGMeasure`,
  `Papers.arxiv_2504_21359.mExpGIGMeasure_eq_cond_sExpMeasure`

## Source correspondence

* `sigma25-084.tex`:
  Section 3.2 (definitions and properties of `Ga`, `sExp`, `gBe'`, `K`, `GIG`, `mExpB`, `mExpK`,
  `mExpGIG`, shifted/truncated exponential remark for `mExpGIG`, and `Be'` / `AL` specializations,
  lines 510--570 and 637).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_21359

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Topology

/-! ### 1. General `withDensity`, non-Dirac, and normalized-kernel helpers -/

/-- Any measure `volume.withDensity f` on `ℝ` has null singletons. -/
theorem nullSingletonClass_withDensity_volume (f : ℝ → ℝ≥0∞) :
    NullSingletonClass (volume.withDensity f) :=
  inferInstance

/-- Any probability measure of the form `volume.withDensity f` on `ℝ` is non-Dirac. -/
theorem isNonDirac_toProbabilityMeasure_withDensity (f : ℝ → ℝ≥0∞)
    [IsProbabilityMeasure (volume.withDensity f)] :
    IsNonDirac (volume.withDensity f).toProbabilityMeasure := by
  rw [isNonDirac_iff]
  intro x hx
  rw [Measure.coe_toProbabilityMeasure] at hx
  have h0 : (volume.withDensity f) {x} = 0 := measure_singleton x
  rw [hx, Measure.dirac_apply' x (measurableSet_singleton x), Set.indicator_of_mem rfl,
    Pi.one_apply] at h0
  exact one_ne_zero h0

/-- Any atomless Borel probability measure on `ℝ` supported on `(0, ∞)` restricts to a non-Dirac
probability measure on `PosReal`. -/
theorem isNonDirac_posRealProbOfMeasure (ν : Measure ℝ) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] (hpos : ν (Set.Iic 0) = 0) :
    IsNonDirac (posRealProbOfMeasure ν hpos) := by
  rw [isNonDirac_iff]
  intro x hx
  have hmap := congrArg (fun m : Measure PosReal ↦ m.map Subtype.val) hx
  rw [map_subtype_val_posRealProbOfMeasure ν hpos,
    Measure.map_dirac' measurable_subtype_coe] at hmap
  have h0 : ν {(x : ℝ)} = 0 := measure_singleton (x : ℝ)
  rw [hmap, Measure.dirac_apply' (x : ℝ) (measurableSet_singleton _),
    Set.indicator_of_mem rfl, Pi.one_apply] at h0
  exact one_ne_zero h0

/-- Any probability measure `volume.withDensity f` on `ℝ` vanishing on `(-∞, 0]` restricts to a
non-Dirac probability measure on `PosReal`. -/
theorem isNonDirac_posRealProbOfMeasure_withDensity (f : ℝ → ℝ≥0∞)
    [IsProbabilityMeasure (volume.withDensity f)]
    (hpos : (volume.withDensity f) (Set.Iic 0) = 0) :
    IsNonDirac (posRealProbOfMeasure (volume.withDensity f) hpos) :=
  isNonDirac_posRealProbOfMeasure (volume.withDensity f) hpos

/-- A Lebesgue density vanishing on `(-∞, 0]` assigns zero mass to `Set.Iic 0`. -/
theorem withDensity_ofReal_Iic_zero {f : ℝ → ℝ} (hf : ∀ x ≤ 0, f x = 0) :
    (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (Set.Iic 0) = 0 := by
  rw [withDensity_apply _ measurableSet_Iic,
    setLIntegral_congr_fun measurableSet_Iic fun x hx ↦ by rw [hf x hx, ENNReal.ofReal_zero],
    lintegral_zero]

/-- If a nonnegative integrable kernel `k : ℝ → ℝ` is continuous and strictly positive on a
nonempty open interval `(c, d)`, then `0 < ∫ x, k x`. -/
theorem integral_pos_of_continuousOn_Ioo {k : ℝ → ℝ} {c d : ℝ}
    (hk_int : Integrable k) (hk_nn : ∀ x, 0 ≤ k x) (hcd : c < d)
    (hk_cont : ContinuousOn k (Ioo c d)) (hk_pos : ∀ x ∈ Ioo c d, 0 < k x) :
    0 < ∫ x, k x := by
  let a' : ℝ := (2 * c + d) / 3
  let b' : ℝ := (c + 2 * d) / 3
  have ha'b' : a' < b' := by dsimp only [a', b']; linarith
  have hsub : Icc a' b' ⊆ Ioo c d := fun x hx ↦
    ⟨by dsimp only [a'] at hx; linarith [hx.1], by dsimp only [b'] at hx; linarith [hx.2]⟩
  obtain ⟨x₀, hx₀, hmin⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ha'b'.le) (hk_cont.mono hsub)
  have hx₀_pos : 0 < k x₀ := hk_pos x₀ (hsub hx₀)
  let g : ℝ → ℝ := (Icc a' b').indicator fun _ ↦ k x₀
  have hg_int : Integrable g :=
    (integrableOn_const (by simp [Real.volume_Icc])).integrable_indicator measurableSet_Icc
  have hle : ∀ x, g x ≤ k x := fun x ↦ by
    by_cases hx : x ∈ Icc a' b'
    · rw [show g x = k x₀ from indicator_of_mem hx (fun _ ↦ k x₀)]
      exact hmin hx
    · rw [show g x = 0 from indicator_of_notMem hx (fun _ ↦ k x₀)]
      exact hk_nn x
  have hg_pos : 0 < ∫ x, g x := by
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, Measure.real_def,
      Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr ha'b'.le)]
    exact mul_pos (sub_pos.mpr ha'b') hx₀_pos
  exact hg_pos.trans_le (integral_mono hg_int hk_int hle)

/-- Normalizing a nonnegative integrable kernel `k` with `0 < ∫ y, k y` yields a Lebesgue density
probability measure. -/
theorem isProbabilityMeasure_withDensity_div {k : ℝ → ℝ}
    (hk_int : Integrable k) (hk_nn : ∀ x, 0 ≤ k x) (hZ : 0 < ∫ x, k x) :
    IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (k x / ∫ y, k y)) :=
  MeasureTheory.isProbabilityMeasure_withDensity_ofReal
    (hk_int.div_const _)
    (ae_of_all _ fun x ↦ div_nonneg (hk_nn x) hZ.le)
    (by rw [integral_div, div_self hZ.ne'])

private lemma continuousOn_rpow_const_of_pos {f : ℝ → ℝ} {s : Set ℝ}
    (hf : ContinuousOn f s) (hpos : ∀ x ∈ s, 0 < f x) (r : ℝ) :
    ContinuousOn (fun x ↦ f x ^ r) s :=
  fun x hx ↦ (hf x hx).rpow continuousWithinAt_const (Or.inl (hpos x hx).ne')

private lemma rpow_le_max_of_mem_Icc {u A B : ℝ} (hA : 0 < A) (hu : u ∈ Icc A B) (r : ℝ) :
    u ^ r ≤ max (A ^ r) (B ^ r) := by
  have hu_pos : 0 < u := hA.trans_le hu.1
  rcases le_or_gt 0 r with hr | hr
  · exact (Real.rpow_le_rpow hu_pos.le hu.2 hr).trans (le_max_right _ _)
  · have hneg : A ^ (-r) ≤ u ^ (-r) := Real.rpow_le_rpow hA.le hu.1 (by linarith)
    have hinv : (u ^ (-r))⁻¹ ≤ (A ^ (-r))⁻¹ :=
      inv_anti₀ (Real.rpow_pos_of_pos hA _) hneg
    rw [← Real.rpow_neg hu_pos.le, ← Real.rpow_neg hA.le, neg_neg] at hinv
    exact hinv.trans (le_max_left _ _)

private lemma integrable_of_Iic_Ioo_Ioi {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (h1 : IntegrableOn f (Iic a)) (h2 : IntegrableOn f (Ioo a b))
    (h3 : IntegrableOn f (Ioi b)) : Integrable f := by
  rw [← integrableOn_univ]
  have hci : IntegrableOn f (Ici b) :=
    (integrableOn_Ici_iff_integrableOn_Ioi (by simp)).mpr h3
  have h23 : IntegrableOn f (Ioi a) := by
    rw [← Ioo_union_Ici_eq_Ioi hab]
    exact h2.union hci
  rw [← Iic_union_Ioi (a := a)]
  exact h1.union h23

private lemma rpow_mul_one_add_mul_inv_rpow {x q : ℝ} (hx : 0 < x) (hq : 0 < q)
    (lam b : ℝ) :
    x ^ (lam - 1) * (1 + q * x⁻¹) ^ (-b + lam / 2) =
      x ^ (b + lam / 2 - 1) * (x + q) ^ (-b + lam / 2) := by
  have hxq : 0 < x + q := add_pos hx hq
  have hrew : 1 + q * x⁻¹ = (x + q) * x⁻¹ := by field_simp [hx.ne']
  rw [hrew, Real.mul_rpow hxq.le (inv_pos.mpr hx).le, Real.inv_rpow hx.le,
    ← Real.rpow_neg hx.le]
  calc x ^ (lam - 1) * ((x + q) ^ (-b + lam / 2) * x ^ (-(-b + lam / 2)))
      = (x ^ (lam - 1) * x ^ (-(-b + lam / 2))) * (x + q) ^ (-b + lam / 2) := by ring
    _ = x ^ (b + lam / 2 - 1) * (x + q) ^ (-b + lam / 2) := by
        rw [← Real.rpow_add hx]
        congr 2
        ring

/-! ### 2. Gamma and shifted exponential distributions (`gaMeasure`, `sExpMeasure`) -/

/-- The Gamma distribution `gaMeasure lam a` assigns zero mass to `(-∞, 0]` for all parameters. -/
theorem gaMeasure_Iic_zero (lam a : ℝ) : gaMeasure lam a (Set.Iic 0) = 0 := by
  have hae := TauCeti.Probability.ae_pos_gammaMeasure lam a
  rw [ae_iff] at hae
  have hset : {x : ℝ | ¬ 0 < x} = Set.Iic 0 := by ext x; simp
  rwa [hset] at hae

/-- `sExpKernel lam a` is nonnegative everywhere. -/
theorem sExpKernel_nonneg (lam a x : ℝ) : 0 ≤ sExpKernel lam a x := by
  rw [sExpKernel_def]
  split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

/-- `sExpKernel lam a` is Borel measurable. -/
theorem measurable_sExpKernel (lam a : ℝ) : Measurable (sExpKernel lam a) := by
  rw [funext (sExpKernel_def lam a)]
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id) (by fun_prop)
    measurable_const

/-- For `0 < lam`, the unnormalized shifted exponential kernel `sExpKernel lam a` is integrable. -/
theorem integrable_sExpKernel {lam : ℝ} (hlam : 0 < lam) (a : ℝ) :
    Integrable (sExpKernel lam a) := by
  have heq : sExpKernel lam a = (Ioi a).indicator (fun x ↦ Real.exp ((-lam) * x)) := by
    ext x
    simp [sExpKernel_def, indicator, mem_Ioi]
  rw [heq, integrable_indicator_iff measurableSet_Ioi]
  exact integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam) a

/-- Exact normalizing constant `∫_{x > a} e^{-lam * x} dx = e^{-lam * a} / lam` for `0 < lam`. -/
theorem sExpNormConst_eq {lam : ℝ} (hlam : 0 < lam) (a : ℝ) :
    sExpNormConst lam a = Real.exp (-lam * a) / lam := by
  rw [sExpNormConst_def]
  have hshift : ∀ x : ℝ, sExpKernel lam a x = Real.exp (-lam * a) * sExpKernel lam 0 (x - a) := by
    intro x
    simp only [sExpKernel_def, sub_pos]
    split_ifs with hax
    · rw [← Real.exp_add]
      congr 1
      ring
    · simp
  simp_rw [hshift]
  rw [integral_const_mul, integral_sub_right_eq_self (fun y ↦ sExpKernel lam 0 y) a]
  have hind : sExpKernel lam 0 = (Ioi (0 : ℝ)).indicator (fun y ↦ Real.exp (-lam * y)) := by
    ext y
    simp [sExpKernel_def, indicator, mem_Ioi]
  have h0 : ∫ y, sExpKernel lam 0 y = lam⁻¹ := by
    rw [hind, integral_indicator measurableSet_Ioi]
    have hgamma := integral_exp_neg_mul_rpow one_pos hlam
    have hcongr : EqOn (fun y : ℝ ↦ Real.exp (-lam * y))
        (fun y : ℝ ↦ Real.exp (-lam * y ^ (1 : ℝ))) (Ioi 0) :=
      fun y _ ↦ by dsimp only; rw [Real.rpow_one]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, hgamma]
    simp only [div_one, Real.rpow_neg_one]
    have hG2 : Real.Gamma (1 + 1) = 1 := by
      rw [Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
    rw [hG2, mul_one]
  rw [h0, div_eq_mul_inv]

/-- Strict positivity of `sExpNormConst lam a` for `0 < lam`. -/
theorem sExpNormConst_pos {lam : ℝ} (hlam : 0 < lam) (a : ℝ) :
    0 < sExpNormConst lam a := by
  rw [sExpNormConst_eq hlam a]
  exact div_pos (Real.exp_pos _) hlam

/-- Explicit formula for the normalized shifted exponential density `sExpPDFReal lam a` when
`0 < lam`. -/
theorem sExpPDFReal_eq {lam : ℝ} (hlam : 0 < lam) (a x : ℝ) :
    sExpPDFReal lam a x = if a < x then lam * Real.exp (-lam * (x - a)) else 0 := by
  rw [sExpPDFReal_def, ite_eq_left hlam, sExpKernel_def, sExpNormConst_eq hlam a]
  split_ifs with hax
  · rw [div_div_eq_mul_div, mul_comm _ lam, mul_div_assoc, ← Real.exp_sub]
    congr 2
    ring
  · simp

/-- For `0 < lam`, `sExpMeasure lam a` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_sExpMeasure {lam : ℝ} (hlam : 0 < lam) (a : ℝ) :
    IsProbabilityMeasure (sExpMeasure lam a) := by
  rw [sExpMeasure_def]
  have hpdf : ∀ x, sExpPDFReal lam a x = sExpKernel lam a x / ∫ y, sExpKernel lam a y := fun x ↦ by
    rw [sExpPDFReal_def, ite_eq_left hlam, sExpNormConst_def]
  simp_rw [hpdf]
  exact isProbabilityMeasure_withDensity_div
    (integrable_sExpKernel hlam a) (sExpKernel_nonneg lam a)
    (by rw [← sExpNormConst_def]; exact sExpNormConst_pos hlam a)

/-- Canonical bridge: for `0 < lam`, `sExpMeasure lam a` is the translation pushforward of
`ProbabilityTheory.expMeasure lam` by `y ↦ a + y`. -/
theorem sExpMeasure_eq_map_expMeasure {lam : ℝ} (hlam : 0 < lam) (a : ℝ) :
    sExpMeasure lam a = (ProbabilityTheory.expMeasure lam).map (fun y ↦ a + y) := by
  have hfun : (fun y : ℝ ↦ a + y) = (· + a) := funext fun y ↦ add_comm a y
  rw [hfun, TauCeti.Probability.expMeasure_eq_withDensity,
    MeasureTheory.Measure.map_add_right_withDensity, sExpMeasure_def]
  refine withDensity_congr_ae ?_
  have ha_ae : ∀ᵐ x : ℝ ∂volume, x ≠ a := by rw [ae_iff]; simp
  filter_upwards [ha_ae] with x hxa
  rw [sExpPDFReal_eq hlam a x, ProbabilityTheory.exponentialPDF_eq]
  rcases lt_or_gt_of_ne hxa with hlt | hgt
  · have hn1 : ¬ a < x := not_lt.mpr hlt.le
    have hn2 : ¬ 0 ≤ x - a := not_le.mpr (sub_neg.mpr hlt)
    simp [hn1, hn2]
  · have hp2 : 0 ≤ x - a := (sub_pos.mpr hgt).le
    rw [ite_eq_left hgt, ite_eq_left hp2]
    congr 3
    ring

/-! ### 3. Generalized inverse Gaussian distribution (`gigParamMeasure`) -/

/-- Exact kernel bridge from the 5-parameter `gigParamKernel` to `ProbabilityTheory.gigKernel`. -/
theorem gigParamKernel_eq_gigKernel (lam a b p q x : ℝ) :
    gigParamKernel lam a b p q x = ProbabilityTheory.gigKernel lam (2 * a * p) (2 * b * q) x := by
  rw [gigParamKernel_def, ProbabilityTheory.gigKernel_def]
  split_ifs with hx
  · congr 2
    rw [div_eq_mul_inv]
    ring
  · rfl

/-- `gigParamKernel` is nonnegative everywhere. -/
theorem gigParamKernel_nonneg (lam a b p q x : ℝ) :
    0 ≤ gigParamKernel lam a b p q x := by
  rw [gigParamKernel_eq_gigKernel]
  exact ProbabilityTheory.gigKernel_nonneg _ _ _ _

/-- For `0 < p`, `0 < q`, `0 < a`, and `0 < b`, `gigParamKernel lam a b p q` is integrable. -/
theorem integrable_gigParamKernel (lam : ℝ) {a b p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b) :
    Integrable (gigParamKernel lam a b p q) := by
  rw [funext (gigParamKernel_eq_gigKernel lam a b p q), ← integrableOn_univ,
    ← Iic_union_Ioi (a := (0 : ℝ))]
  have h1 : IntegrableOn (ProbabilityTheory.gigKernel lam (2 * a * p) (2 * b * q)) (Iic 0) :=
    integrableOn_zero.congr_fun
      (fun x hx ↦ (ProbabilityTheory.gigKernel_of_nonpos _ _ _ hx).symm) measurableSet_Iic
  have h2 : IntegrableOn (ProbabilityTheory.gigKernel lam (2 * a * p) (2 * b * q)) (Ioi 0) :=
    ProbabilityTheory.integrableOn_gigKernel_Ioi lam (by positivity) (by positivity)
  exact h1.union h2

/-- Bridge from `gigParamNormConst` to `ProbabilityTheory.gigNormConst` for positive parameters. -/
theorem gigParamNormConst_eq_gigNormConst (lam : ℝ) {a b p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b) :
    gigParamNormConst lam a b p q =
      ProbabilityTheory.gigNormConst lam (2 * a * p) (2 * b * q) := by
  rw [gigParamNormConst_def]
  simp_rw [gigParamKernel_eq_gigKernel]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0 : ℝ))
    fun x hx ↦ ProbabilityTheory.gigKernel_of_nonpos _ _ _ (not_lt.mp hx)]
  exact ProbabilityTheory.integral_gigKernel_Ioi lam (by positivity) (by positivity)

/-- Strict positivity of `gigParamNormConst` for `0 < p`, `0 < q`, `0 < a`, and `0 < b`. -/
theorem gigParamNormConst_pos (lam : ℝ) {a b p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b) :
    0 < gigParamNormConst lam a b p q := by
  rw [gigParamNormConst_eq_gigNormConst lam hp hq ha hb]
  exact ProbabilityTheory.gigNormConst_pos lam (by positivity) (by positivity)

/-- Canonical measure bridge: for `0 < p`, `0 < q`, `0 < a`, and `0 < b`,
`gigParamMeasure lam a b p q = ProbabilityTheory.gigMeasure lam (2 * a * p) (2 * b * q)`. -/
theorem gigParamMeasure_eq_gigMeasure (lam : ℝ) {a b p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b) :
    gigParamMeasure lam a b p q =
      ProbabilityTheory.gigMeasure lam (2 * a * p) (2 * b * q) := by
  have hap : 0 < 2 * a * p := by positivity
  have hbq : 0 < 2 * b * q := by positivity
  rw [gigParamMeasure_def, ProbabilityTheory.gigMeasure_eq_withDensity]
  congr 1
  ext x
  rw [ProbabilityTheory.gigPDF_eq_ofReal]
  congr 1
  rw [gigParamPDFReal_def, ite_eq_left ⟨hp, hq, ha, hb⟩, gigParamKernel_eq_gigKernel,
    gigParamNormConst_eq_gigNormConst lam hp hq ha hb]
  rcases le_or_gt x 0 with hx | hx
  · rw [ProbabilityTheory.gigKernel_of_nonpos _ _ _ hx, zero_div,
      ProbabilityTheory.gigPDFReal_of_nonpos _ _ _ hx]
  · rw [ProbabilityTheory.gigPDFReal_eq_div_of_pos lam hap hbq hx]

/-- For `0 < p`, `0 < q`, `0 < a`, and `0 < b`, `gigParamMeasure lam a b p q` is a probability
measure. -/
theorem isProbabilityMeasure_gigParamMeasure (lam : ℝ) {a b p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b) :
    IsProbabilityMeasure (gigParamMeasure lam a b p q) := by
  rw [gigParamMeasure_eq_gigMeasure lam hp hq ha hb]
  exact ProbabilityTheory.isProbabilityMeasure_gigMeasure lam (by positivity) (by positivity)

/-- `gigParamMeasure lam a b p q` assigns zero mass to `(-∞, 0]` for all parameters. -/
@[simp] theorem gigParamMeasure_Iic_zero (lam a b p q : ℝ) :
    gigParamMeasure lam a b p q (Set.Iic 0) = 0 := by
  rw [gigParamMeasure_def]
  refine withDensity_ofReal_Iic_zero fun x hx ↦ ?_
  rw [gigParamPDFReal_def, gigParamKernel_def, ite_eq_right (not_lt.mpr hx), zero_div, ite_self]

/-! ### 4. Generalized beta prime distribution (`gBePrimeMeasure`) -/

/-- For `0 ≤ p` and `0 ≤ q`, `gBePrimeKernel lam a b p q` is nonnegative everywhere. -/
theorem gBePrimeKernel_nonneg (lam a b : ℝ) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (x : ℝ) :
    0 ≤ gBePrimeKernel lam a b p q x := by
  rw [gBePrimeKernel_def]
  split_ifs with hx
  · have h1 : 0 < 1 + p * x := by linarith [mul_nonneg hp hx.le]
    have h2 : 0 < 1 + q * x⁻¹ := by linarith [mul_nonneg hq (inv_pos.mpr hx).le]
    positivity
  · exact le_rfl

/-- `gBePrimeKernel lam a b p q` is Borel measurable. -/
theorem measurable_gBePrimeKernel (lam a b p q : ℝ) :
    Measurable (gBePrimeKernel lam a b p q) := by
  rw [funext (gBePrimeKernel_def lam a b p q)]
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id) (by fun_prop)
    measurable_const

/-- For `0 < p`, `0 < q`, `-b < lam / 2`, and `lam / 2 < a`, `gBePrimeKernel lam a b p q` is
Lebesgue integrable on `ℝ`. -/
theorem integrable_gBePrimeKernel {lam a b p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hba : -b < lam / 2) (hla : lam / 2 < a) :
    Integrable (gBePrimeKernel lam a b p q) := by
  have hm : Measurable (gBePrimeKernel lam a b p q) := measurable_gBePrimeKernel lam a b p q
  have hIic : IntegrableOn (gBePrimeKernel lam a b p q) (Iic 0) :=
    integrableOn_zero.congr_fun
      (fun x hx ↦ by rw [gBePrimeKernel_def, ite_eq_right (not_lt.mpr hx)]) measurableSet_Iic
  have hIoo : IntegrableOn (gBePrimeKernel lam a b p q) (Ioo 0 1) := by
    let C₁ : ℝ := max (1 ^ (-a - lam / 2)) ((1 + p) ^ (-a - lam / 2))
    let C₂ : ℝ := max (q ^ (-b + lam / 2)) ((1 + q) ^ (-b + lam / 2))
    have hdom : IntegrableOn (fun x : ℝ ↦ (C₁ * C₂) * x ^ (b + lam / 2 - 1)) (Ioo 0 1) :=
      ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith)).const_mul _
    refine hdom.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [Real.norm_of_nonneg (gBePrimeKernel_nonneg lam a b hp.le hq.le x),
      gBePrimeKernel_def, ite_eq_left hx.1]
    have hrew : x ^ (lam - 1) * (1 + p * x) ^ (-a - lam / 2) * (1 + q * x⁻¹) ^ (-b + lam / 2) =
        (1 + p * x) ^ (-a - lam / 2) *
          (x ^ (b + lam / 2 - 1) * (x + q) ^ (-b + lam / 2)) := by
      rw [← rpow_mul_one_add_mul_inv_rpow hx.1 hq lam b]
      ring
    rw [hrew]
    have hb1 : (1 + p * x) ^ (-a - lam / 2) ≤ C₁ :=
      rpow_le_max_of_mem_Icc zero_lt_one ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩ _
    have hb2 : (x + q) ^ (-b + lam / 2) ≤ C₂ :=
      rpow_le_max_of_mem_Icc hq ⟨by linarith [hx.1], by linarith [hx.2]⟩ _
    have hc1_nn : 0 ≤ C₁ := le_trans (by positivity) (le_max_left _ _)
    calc (1 + p * x) ^ (-a - lam / 2) * (x ^ (b + lam / 2 - 1) * (x + q) ^ (-b + lam / 2))
        = ((1 + p * x) ^ (-a - lam / 2) * (x + q) ^ (-b + lam / 2)) * x ^ (b + lam / 2 - 1) := by
            ring
      _ ≤ (C₁ * C₂) * x ^ (b + lam / 2 - 1) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hx.1.le _)
            exact mul_le_mul hb1 hb2 (Real.rpow_nonneg (add_pos hx.1 hq).le _) hc1_nn
  have hIoi : IntegrableOn (gBePrimeKernel lam a b p q) (Ioi 1) := by
    let D₁ : ℝ := max (1 ^ (-a - lam / 2)) ((1 + p⁻¹) ^ (-a - lam / 2))
    let D₂ : ℝ := max (1 ^ (-b + lam / 2)) ((1 + q) ^ (-b + lam / 2))
    let K : ℝ := p ^ (-a - lam / 2) * D₁ * D₂
    have hdom : IntegrableOn (fun x : ℝ ↦ K * x ^ (lam / 2 - a - 1)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul K
    refine hdom.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 1 < x)
    have hx0 : 0 < x := zero_lt_one.trans hx
    have hxinv_le : x⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx.le
    rw [Real.norm_of_nonneg (gBePrimeKernel_nonneg lam a b hp.le hq.le x),
      gBePrimeKernel_def, ite_eq_left hx0]
    have hpx_pos : 0 < p * x := mul_pos hp hx0
    have h1px : (1 + p * x) ^ (-a - lam / 2) =
        p ^ (-a - lam / 2) * x ^ (-a - lam / 2) * (1 + (p * x)⁻¹) ^ (-a - lam / 2) := by
      have hfac : 1 + p * x = (p * x) * (1 + (p * x)⁻¹) := by field_simp [hpx_pos.ne']; ring
      rw [hfac, Real.mul_rpow hpx_pos.le (by positivity), Real.mul_rpow hp.le hx0.le]
    have hxpow : x ^ (lam - 1) * x ^ (-a - lam / 2) = x ^ (lam / 2 - a - 1) := by
      rw [← Real.rpow_add hx0]; congr 1; ring
    have hd1 : (1 + (p * x)⁻¹) ^ (-a - lam / 2) ≤ D₁ := by
      refine rpow_le_max_of_mem_Icc zero_lt_one ⟨le_add_of_nonneg_right (by positivity), ?_⟩ _
      rw [mul_inv]
      have hle : p⁻¹ * x⁻¹ ≤ p⁻¹ * 1 := mul_le_mul_of_nonneg_left hxinv_le (inv_pos.mpr hp).le
      linarith
    have hd2 : (1 + q * x⁻¹) ^ (-b + lam / 2) ≤ D₂ :=
      rpow_le_max_of_mem_Icc zero_lt_one
        ⟨le_add_of_nonneg_right (by positivity), by nlinarith [hq, hxinv_le]⟩ _
    have hd1_nn : 0 ≤ D₁ := le_trans (by positivity) (le_max_left _ _)
    calc x ^ (lam - 1) * (1 + p * x) ^ (-a - lam / 2) * (1 + q * x⁻¹) ^ (-b + lam / 2)
        = (p ^ (-a - lam / 2) * ((1 + (p * x)⁻¹) ^ (-a - lam / 2) *
            (1 + q * x⁻¹) ^ (-b + lam / 2))) * (x ^ (lam - 1) * x ^ (-a - lam / 2)) := by
              rw [h1px]; ring
      _ = (p ^ (-a - lam / 2) * ((1 + (p * x)⁻¹) ^ (-a - lam / 2) *
            (1 + q * x⁻¹) ^ (-b + lam / 2))) * x ^ (lam / 2 - a - 1) := by rw [hxpow]
      _ ≤ K * x ^ (lam / 2 - a - 1) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hx0.le _)
            dsimp only [K]
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul hd1 hd2 (by positivity) hd1_nn) (by positivity)
  exact integrable_of_Iic_Ioo_Ioi zero_lt_one hIic hIoo hIoi

/-- Strict positivity of `gBePrimeNormConst` for `0 < p`, `0 < q`, `-b < lam / 2`, `lam / 2 < a`. -/
theorem gBePrimeNormConst_pos {lam a b p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hba : -b < lam / 2) (hla : lam / 2 < a) :
    0 < gBePrimeNormConst lam a b p q := by
  rw [gBePrimeNormConst_def]
  refine integral_pos_of_continuousOn_Ioo (integrable_gBePrimeKernel hp hq hba hla)
    (gBePrimeKernel_nonneg lam a b hp.le hq.le) zero_lt_one ?_ ?_
  · refine ContinuousOn.congr
      (f := fun x : ℝ ↦ x ^ (lam - 1) * (1 + p * x) ^ (-a - lam / 2) *
        (1 + q * x⁻¹) ^ (-b + lam / 2)) ?_
      (fun x hx ↦ by rw [gBePrimeKernel_def, ite_eq_left hx.1])
    have hc1 := continuousOn_rpow_const_of_pos (f := fun x : ℝ ↦ x) (s := Ioo (0 : ℝ) 1)
      continuousOn_id (fun x hx ↦ hx.1) (lam - 1)
    have hc2 := continuousOn_rpow_const_of_pos (f := fun x : ℝ ↦ 1 + p * x) (s := Ioo (0 : ℝ) 1)
      (by fun_prop) (fun x hx ↦ by nlinarith [hx.1, hp]) (-a - lam / 2)
    have hc3 := continuousOn_rpow_const_of_pos (f := fun x : ℝ ↦ 1 + q * x⁻¹) (s := Ioo (0 : ℝ) 1)
      (continuousOn_const.add (continuousOn_const.mul
        (continuousOn_inv₀.mono fun x (hx : x ∈ Ioo (0 : ℝ) 1) ↦ hx.1.ne')))
      (fun x hx ↦ by have hx0 : 0 < x := hx.1; positivity) (-b + lam / 2)
    exact (hc1.mul hc2).mul hc3
  · intro x hx
    have hx0 : 0 < x := hx.1
    rw [gBePrimeKernel_def, ite_eq_left hx0]
    have h1 : 0 < 1 + p * x := by nlinarith
    have h2 : 0 < 1 + q * x⁻¹ := by positivity
    positivity

/-- For `0 < p`, `0 < q`, `-b < lam / 2`, and `lam / 2 < a`, `gBePrimeMeasure lam a b p q` is a
probability measure. -/
theorem isProbabilityMeasure_gBePrimeMeasure {lam a b p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hba : -b < lam / 2) (hla : lam / 2 < a) :
    IsProbabilityMeasure (gBePrimeMeasure lam a b p q) := by
  rw [gBePrimeMeasure_def]
  have hpdf : ∀ x, gBePrimePDFReal lam a b p q x =
      gBePrimeKernel lam a b p q x / ∫ y, gBePrimeKernel lam a b p q y := fun x ↦ by
    rw [gBePrimePDFReal_def, ite_eq_left ⟨hp, hq, hba, hla⟩, gBePrimeNormConst_def]
  simp_rw [hpdf]
  exact isProbabilityMeasure_withDensity_div
    (integrable_gBePrimeKernel hp hq hba hla)
    (gBePrimeKernel_nonneg lam a b hp.le hq.le)
    (by rw [← gBePrimeNormConst_def]; exact gBePrimeNormConst_pos hp hq hba hla)

/-- `gBePrimeMeasure lam a b p q` assigns zero mass to `(-∞, 0]` for all parameters. -/
@[simp] theorem gBePrimeMeasure_Iic_zero (lam a b p q : ℝ) :
    gBePrimeMeasure lam a b p q (Set.Iic 0) = 0 := by
  rw [gBePrimeMeasure_def]
  refine withDensity_ofReal_Iic_zero fun x hx ↦ ?_
  rw [gBePrimePDFReal_def, gBePrimeKernel_def, ite_eq_right (not_lt.mpr hx), zero_div, ite_self]

/-- Canonical beta-prime specialization: for `-b < lam / 2` and `lam / 2 < a`,
`gBePrimeMeasure lam a b 1 1 = TauCeti.Probability.betaPrimeMeasure (b + lam / 2) (a - lam / 2)`. -/
theorem gBePrimeMeasure_one_one_eq_betaPrimeMeasure {lam a b : ℝ}
    (hba : -b < lam / 2) (hla : lam / 2 < a) :
    gBePrimeMeasure lam a b 1 1 =
      TauCeti.Probability.betaPrimeMeasure (b + lam / 2) (a - lam / 2) := by
  set α' : ℝ := b + lam / 2
  set β' : ℝ := a - lam / 2
  have hα' : 0 < α' := by dsimp only [α']; linarith
  have hβ' : 0 < β' := by dsimp only [β']; linarith
  have hB_pos : 0 < ProbabilityTheory.beta α' β' := ProbabilityTheory.beta_pos hα' hβ'
  have hker : ∀ x : ℝ,
      gBePrimeKernel lam a b 1 1 x =
        ProbabilityTheory.beta α' β' * TauCeti.Probability.betaPrimePDFReal α' β' x := by
    intro x
    rcases le_or_gt x 0 with hx | hx
    · rw [gBePrimeKernel_def, ite_eq_right (not_lt.mpr hx),
        TauCeti.Probability.betaPrimePDFReal_of_nonpos hx, mul_zero]
    · rw [gBePrimeKernel_def, ite_eq_left hx,
        TauCeti.Probability.betaPrimePDFReal_of_pos hα' hβ' hx]
      have hrew := rpow_mul_one_add_mul_inv_rpow hx zero_lt_one lam b
      rw [one_mul] at hrew
      have hlhs : x ^ (lam - 1) * (1 + 1 * x) ^ (-a - lam / 2) * (1 + 1 * x⁻¹) ^ (-b + lam / 2) =
          x ^ (α' - 1) * ((1 + x) ^ (-a - lam / 2) * (1 + x) ^ (-b + lam / 2)) := by
        rw [one_mul, one_mul, show x ^ (lam - 1) * (1 + x) ^ (-a - lam / 2) *
            (1 + x⁻¹) ^ (-b + lam / 2) =
            (x ^ (lam - 1) * (1 + x⁻¹) ^ (-b + lam / 2)) * (1 + x) ^ (-a - lam / 2) by ring,
          hrew, add_comm x 1]
        dsimp only [α']
        ring
      rw [hlhs, ← Real.rpow_add (by linarith : 0 < 1 + x),
        show -a - lam / 2 + (-b + lam / 2) = -α' - β' by dsimp only [α', β']; ring,
        mul_div_cancel₀ _ hB_pos.ne']
  have hint_bp : Integrable (TauCeti.Probability.betaPrimePDFReal α' β') := by
    have h := (integrable_gBePrimeKernel zero_lt_one zero_lt_one hba hla).const_mul
      (ProbabilityTheory.beta α' β')⁻¹
    refine h.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [hker x, inv_mul_cancel_left₀ hB_pos.ne']
  have hone_bp : ∫ x, TauCeti.Probability.betaPrimePDFReal α' β' x = 1 := by
    have hprob := TauCeti.Probability.isProbabilityMeasure_betaPrimeMeasure hα' hβ'
    have hu := hprob.measure_univ
    rw [TauCeti.Probability.betaPrimeMeasure_eq_withDensity,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hu
    simp_rw [TauCeti.Probability.betaPrimePDF_eq_ofReal] at hu
    rw [← ofReal_integral_eq_lintegral_ofReal hint_bp
      (ae_of_all _ (TauCeti.Probability.betaPrimePDFReal_nonneg α' β'))] at hu
    exact ENNReal.ofReal_eq_one.mp hu
  have hnorm : gBePrimeNormConst lam a b 1 1 = ProbabilityTheory.beta α' β' := by
    rw [gBePrimeNormConst_def]
    simp_rw [hker]
    rw [integral_const_mul, hone_bp, mul_one]
  rw [gBePrimeMeasure_def, TauCeti.Probability.betaPrimeMeasure_eq_withDensity]
  congr 1
  ext x
  rw [TauCeti.Probability.betaPrimePDF_eq_ofReal, gBePrimePDFReal_def,
    ite_eq_left ⟨zero_lt_one, zero_lt_one, hba, hla⟩, hker x, hnorm,
    mul_div_cancel_left₀ _ hB_pos.ne']

/-! ### 5. Kummer distribution of Type 2 (`kummerMeasure`) -/

/-- For `0 ≤ q`, `kummerKernel lam a b p q` is nonnegative everywhere. -/
theorem kummerKernel_nonneg (lam a b p : ℝ) {q : ℝ} (hq : 0 ≤ q) (x : ℝ) :
    0 ≤ kummerKernel lam a b p q x := by
  rw [kummerKernel_def]
  split_ifs with hx
  · have h2 : 0 < 1 + q * x⁻¹ := by linarith [mul_nonneg hq (inv_pos.mpr hx).le]
    positivity
  · exact le_rfl

/-- `kummerKernel lam a b p q` is Borel measurable. -/
theorem measurable_kummerKernel (lam a b p q : ℝ) :
    Measurable (kummerKernel lam a b p q) := by
  rw [funext (kummerKernel_def lam a b p q)]
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id) (by fun_prop)
    measurable_const

/-- For `0 < p`, `0 < q`, `0 < a`, and `-b < lam / 2`, `kummerKernel lam a b p q` is Lebesgue
integrable on `ℝ`. -/
theorem integrable_kummerKernel {lam a b p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hba : -b < lam / 2) :
    Integrable (kummerKernel lam a b p q) := by
  have hm : Measurable (kummerKernel lam a b p q) := measurable_kummerKernel lam a b p q
  have hIic : IntegrableOn (kummerKernel lam a b p q) (Iic 0) :=
    integrableOn_zero.congr_fun
      (fun x hx ↦ by rw [kummerKernel_def, ite_eq_right (not_lt.mpr hx)]) measurableSet_Iic
  have hIoo : IntegrableOn (kummerKernel lam a b p q) (Ioo 0 1) := by
    let C₂ : ℝ := max (q ^ (-b + lam / 2)) ((1 + q) ^ (-b + lam / 2))
    have hdom : IntegrableOn (fun x : ℝ ↦ C₂ * x ^ (b + lam / 2 - 1)) (Ioo 0 1) :=
      ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith)).const_mul _
    refine hdom.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hx0 : 0 < x := hx.1
    rw [Real.norm_of_nonneg (kummerKernel_nonneg lam a b p hq.le x),
      kummerKernel_def, ite_eq_left hx0]
    have hapx : 0 < a * p * x := mul_pos (mul_pos ha hp) hx0
    have hexp : Real.exp (-a * p * x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hb2 : (x + q) ^ (-b + lam / 2) ≤ C₂ :=
      rpow_le_max_of_mem_Icc hq ⟨by linarith [hx0], by linarith [hx.2]⟩ _
    calc x ^ (lam - 1) * Real.exp (-a * p * x) * (1 + q * x⁻¹) ^ (-b + lam / 2)
        = Real.exp (-a * p * x) * (x ^ (lam - 1) * (1 + q * x⁻¹) ^ (-b + lam / 2)) := by ring
      _ = Real.exp (-a * p * x) * (x ^ (b + lam / 2 - 1) * (x + q) ^ (-b + lam / 2)) := by
            rw [rpow_mul_one_add_mul_inv_rpow hx0 hq lam b]
      _ ≤ 1 * (x ^ (b + lam / 2 - 1) * C₂) := by
            refine mul_le_mul hexp ?_ (by positivity) zero_le_one
            exact mul_le_mul_of_nonneg_left hb2 (Real.rpow_nonneg hx0.le _)
      _ = C₂ * x ^ (b + lam / 2 - 1) := by ring
  have hIoi : IntegrableOn (kummerKernel lam a b p q) (Ioi 1) := by
    obtain ⟨k, hk⟩ := exists_nat_ge (lam - 1)
    let D₂ : ℝ := max (1 ^ (-b + lam / 2)) ((1 + q) ^ (-b + lam / 2))
    have hdom0 : IntegrableOn (fun x : ℝ ↦ x ^ k * Real.exp (-(a * p * x))) (Ioi 1) :=
      (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi k (mul_pos ha hp)).mono_set
        (Ioi_subset_Ioi zero_le_one)
    have hdom : IntegrableOn (fun x : ℝ ↦ D₂ * (x ^ k * Real.exp (-(a * p * x)))) (Ioi 1) :=
      hdom0.const_mul D₂
    refine hdom.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 1 < x)
    have hx0 : 0 < x := zero_lt_one.trans hx
    have hxinv_le : x⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx.le
    rw [Real.norm_of_nonneg (kummerKernel_nonneg lam a b p hq.le x),
      kummerKernel_def, ite_eq_left hx0]
    have hxpow : x ^ (lam - 1) ≤ x ^ k := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hx.le hk
    have hd2 : (1 + q * x⁻¹) ^ (-b + lam / 2) ≤ D₂ :=
      rpow_le_max_of_mem_Icc zero_lt_one
        ⟨le_add_of_nonneg_right (by positivity), by nlinarith [hq, hxinv_le]⟩ _
    have hd2_nn : 0 ≤ D₂ := le_trans (by positivity) (le_max_left _ _)
    rw [show -a * p * x = -(a * p * x) by ring]
    calc x ^ (lam - 1) * Real.exp (-(a * p * x)) * (1 + q * x⁻¹) ^ (-b + lam / 2)
        = (1 + q * x⁻¹) ^ (-b + lam / 2) * (x ^ (lam - 1) * Real.exp (-(a * p * x))) := by ring
      _ ≤ D₂ * (x ^ k * Real.exp (-(a * p * x))) :=
          mul_le_mul hd2 (mul_le_mul_of_nonneg_right hxpow (Real.exp_pos _).le)
            (by positivity) hd2_nn
  exact integrable_of_Iic_Ioo_Ioi zero_lt_one hIic hIoo hIoi

/-- Strict positivity of `kummerNormConst` for `0 < p`, `0 < q`, `0 < a`, and `-b < lam / 2`. -/
theorem kummerNormConst_pos {lam a b p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hba : -b < lam / 2) :
    0 < kummerNormConst lam a b p q := by
  rw [kummerNormConst_def]
  refine integral_pos_of_continuousOn_Ioo (integrable_kummerKernel hp hq ha hba)
    (kummerKernel_nonneg lam a b p hq.le) zero_lt_one ?_ ?_
  · refine ContinuousOn.congr
      (f := fun x : ℝ ↦ x ^ (lam - 1) * Real.exp (-a * p * x) * (1 + q * x⁻¹) ^ (-b + lam / 2))
      ?_ (fun x hx ↦ by rw [kummerKernel_def, ite_eq_left hx.1])
    have hc1 := continuousOn_rpow_const_of_pos (f := fun x : ℝ ↦ x) (s := Ioo (0 : ℝ) 1)
      continuousOn_id (fun x hx ↦ hx.1) (lam - 1)
    have hc2 : ContinuousOn (fun x : ℝ ↦ Real.exp (-a * p * x)) (Ioo 0 1) :=
      (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-a * p * x)).continuousOn
    have hc3 := continuousOn_rpow_const_of_pos (f := fun x : ℝ ↦ 1 + q * x⁻¹) (s := Ioo (0 : ℝ) 1)
      (continuousOn_const.add (continuousOn_const.mul
        (continuousOn_inv₀.mono fun x (hx : x ∈ Ioo (0 : ℝ) 1) ↦ hx.1.ne')))
      (fun x hx ↦ by have hx0 : 0 < x := hx.1; positivity) (-b + lam / 2)
    exact (hc1.mul hc2).mul hc3
  · intro x hx
    have hx0 : 0 < x := hx.1
    rw [kummerKernel_def, ite_eq_left hx0]
    have h2 : 0 < 1 + q * x⁻¹ := by positivity
    positivity

/-- For `0 < p`, `0 < q`, `0 < a`, and `-b < lam / 2`, `kummerMeasure lam a b p q` is a
probability measure. -/
theorem isProbabilityMeasure_kummerMeasure {lam a b p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hba : -b < lam / 2) :
    IsProbabilityMeasure (kummerMeasure lam a b p q) := by
  rw [kummerMeasure_def]
  have hpdf : ∀ x, kummerPDFReal lam a b p q x =
      kummerKernel lam a b p q x / ∫ y, kummerKernel lam a b p q y := fun x ↦ by
    rw [kummerPDFReal_def, ite_eq_left ⟨hp, hq, ha, hba⟩, kummerNormConst_def]
  simp_rw [hpdf]
  exact isProbabilityMeasure_withDensity_div
    (integrable_kummerKernel hp hq ha hba)
    (kummerKernel_nonneg lam a b p hq.le)
    (by rw [← kummerNormConst_def]; exact kummerNormConst_pos hp hq ha hba)

/-- `kummerMeasure lam a b p q` assigns zero mass to `(-∞, 0]` for all parameters. -/
@[simp] theorem kummerMeasure_Iic_zero (lam a b p q : ℝ) :
    kummerMeasure lam a b p q (Set.Iic 0) = 0 := by
  rw [kummerMeasure_def]
  refine withDensity_ofReal_Iic_zero fun x hx ↦ ?_
  rw [kummerPDFReal_def, kummerKernel_def, ite_eq_right (not_lt.mpr hx), zero_div, ite_self]

/-! ### 6. Mixed exponential distributions (`mExpB`, `mExpK`, `mExpGIG`) -/

/-- `mExpBKernel` is nonnegative everywhere. -/
theorem mExpBKernel_nonneg (lam a b p q x : ℝ) :
    0 ≤ mExpBKernel lam a b p q x := by
  rw [mExpBKernel_def]
  refine mul_nonneg (mul_nonneg (Real.exp_pos _).le ?_) ?_
  · exact add_nonneg (by split_ifs <;> positivity) (by split_ifs <;> positivity)
  · exact add_nonneg (by split_ifs <;> positivity) (by split_ifs <;> positivity)

/-- `mExpBKernel` is Borel measurable. -/
theorem measurable_mExpBKernel (lam a b p q : ℝ) :
    Measurable (mExpBKernel lam a b p q) := by
  rw [funext (mExpBKernel_def lam a b p q)]
  have m1 : Measurable fun x : ℝ ↦ if x < -p then Real.exp ((a + lam / 2) * (x + p)) else 0 :=
    Measurable.ite (measurableSet_lt measurable_id measurable_const) (by fun_prop)
      measurable_const
  have m2 : Measurable fun x : ℝ ↦ if -p < x then (1 : ℝ) else 0 :=
    Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
      measurable_const
  have m3 : Measurable fun x : ℝ ↦ if x < q then (1 : ℝ) else 0 :=
    Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
      measurable_const
  have m4 : Measurable fun x : ℝ ↦ if q < x then Real.exp (-(b - lam / 2) * (x - q)) else 0 :=
    Measurable.ite (measurableSet_lt measurable_const measurable_id) (by fun_prop)
      measurable_const
  exact ((by fun_prop : Measurable fun x : ℝ ↦ Real.exp (-lam * x)).mul (m1.add m2)).mul
    (m3.add m4)

/-- For `-b < lam / 2` and `lam / 2 < a`, `mExpBKernel lam a b p q` is Lebesgue integrable. -/
theorem integrable_mExpBKernel {lam a b : ℝ} (hba : -b < lam / 2) (hla : lam / 2 < a)
    (p q : ℝ) : Integrable (mExpBKernel lam a b p q) := by
  let A : ℝ := min (-p) q - 1
  let B : ℝ := max (-p) q + 1
  have hAB : A < B := by dsimp only [A, B]; linarith [@min_le_max _ _ (-p) q]
  have hm : Measurable (mExpBKernel lam a b p q) := measurable_mExpBKernel lam a b p q
  have hIic : IntegrableOn (mExpBKernel lam a b p q) (Iic A) := by
    have hexp : IntegrableOn
        (fun x : ℝ ↦ Real.exp ((a + lam / 2) * p) * Real.exp ((a - lam / 2) * x)) (Iic A) :=
      (TauCeti.integrableOn_exp_mul_Iic_iff.mpr (by linarith : 0 < a - lam / 2)).const_mul _
    refine hexp.congr_fun (fun x (hx : x ≤ A) ↦ ?_) measurableSet_Iic
    have hxp : x < -p := by dsimp only [A] at hx; linarith [min_le_left (-p) q]
    have hxq : x < q := by dsimp only [A] at hx; linarith [min_le_right (-p) q]
    dsimp only
    rw [← Real.exp_add, mExpBKernel_def, ite_eq_left hxp, ite_eq_right (not_lt_of_gt hxp),
      ite_eq_left hxq, ite_eq_right (not_lt_of_gt hxq), add_zero, add_zero, mul_one,
      ← Real.exp_add]
    congr 1
    ring
  have hIoo : IntegrableOn (mExpBKernel lam a b p q) (Ioo A B) := by
    let H : ℝ → ℝ := fun x ↦ Real.exp (-lam * x) *
      (Real.exp ((a + lam / 2) * (x + p)) + 1) * (1 + Real.exp (-(b - lam / 2) * (x - q)))
    have hH : IntegrableOn H (Ioo A B) :=
      ((by fun_prop : Continuous H).continuousOn.integrableOn_compact isCompact_Icc).mono_set
        Ioo_subset_Icc_self
    refine hH.mono' hm.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mExpBKernel_nonneg lam a b p q x), mExpBKernel_def]
    dsimp only [H]
    have hle1 : (if x < -p then Real.exp ((a + lam / 2) * (x + p)) else 0) +
        (if -p < x then (1 : ℝ) else 0) ≤ Real.exp ((a + lam / 2) * (x + p)) + 1 :=
      add_le_add (by split_ifs; exacts [le_rfl, (Real.exp_pos _).le])
        (by split_ifs; exacts [le_rfl, zero_le_one])
    have hle2 : (if x < q then (1 : ℝ) else 0) +
        (if q < x then Real.exp (-(b - lam / 2) * (x - q)) else 0) ≤
        1 + Real.exp (-(b - lam / 2) * (x - q)) :=
      add_le_add (by split_ifs; exacts [le_rfl, zero_le_one])
        (by split_ifs; exacts [le_rfl, (Real.exp_pos _).le])
    have hnn2 : 0 ≤ (if x < q then (1 : ℝ) else 0) +
        (if q < x then Real.exp (-(b - lam / 2) * (x - q)) else 0) :=
      add_nonneg (by split_ifs <;> positivity) (by split_ifs <;> positivity)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hle1 (Real.exp_pos _).le) hle2 hnn2
      (by positivity)
  have hIoi : IntegrableOn (mExpBKernel lam a b p q) (Ioi B) := by
    have hexp : IntegrableOn
        (fun x : ℝ ↦ Real.exp ((b - lam / 2) * q) * Real.exp (-(b + lam / 2) * x)) (Ioi B) :=
      (integrableOn_exp_mul_Ioi (by linarith : -(b + lam / 2) < 0) B).const_mul _
    refine hexp.congr_fun (fun x (hx : B < x) ↦ ?_) measurableSet_Ioi
    have hxp : -p < x := by dsimp only [B] at hx; linarith [le_max_left (-p) q]
    have hxq : q < x := by dsimp only [B] at hx; linarith [le_max_right (-p) q]
    dsimp only
    rw [← Real.exp_add, mExpBKernel_def, ite_eq_right (not_lt_of_gt hxp), ite_eq_left hxp,
      ite_eq_right (not_lt_of_gt hxq), ite_eq_left hxq, zero_add, zero_add, mul_one,
      ← Real.exp_add]
    congr 1
    ring
  exact integrable_of_Iic_Ioo_Ioi hAB hIic hIoo hIoi

/-- Strict positivity of `mExpBNormConst` for `-b < lam / 2` and `lam / 2 < a`. -/
theorem mExpBNormConst_pos {lam a b : ℝ} (hba : -b < lam / 2) (hla : lam / 2 < a)
    (p q : ℝ) : 0 < mExpBNormConst lam a b p q := by
  rw [mExpBNormConst_def]
  let M : ℝ := max (-p) q
  have hEq : EqOn (fun x : ℝ ↦ Real.exp (-lam * x) * Real.exp (-(b - lam / 2) * (x - q)))
      (mExpBKernel lam a b p q) (Ioo (M + 1) (M + 2)) := by
    intro x hx
    have hxp : -p < x := by dsimp only [M] at hx; linarith [le_max_left (-p) q, hx.1]
    have hxq : q < x := by dsimp only [M] at hx; linarith [le_max_right (-p) q, hx.1]
    rw [mExpBKernel_def, ite_eq_right (not_lt_of_gt hxp), ite_eq_left hxp,
      ite_eq_right (not_lt_of_gt hxq), ite_eq_left hxq, zero_add, zero_add, mul_one]
  refine integral_pos_of_continuousOn_Ioo (integrable_mExpBKernel hba hla p q)
    (mExpBKernel_nonneg lam a b p q) (by linarith : M + 1 < M + 2)
    ((by fun_prop : Continuous fun x : ℝ ↦
      Real.exp (-lam * x) * Real.exp (-(b - lam / 2) * (x - q))).continuousOn.congr hEq.symm)
    fun x hx ↦ by rw [← hEq hx]; positivity

/-- For `-b < lam / 2` and `lam / 2 < a`, `mExpBMeasure lam a b p q` is a probability measure. -/
theorem isProbabilityMeasure_mExpBMeasure {lam a b : ℝ} (hba : -b < lam / 2) (hla : lam / 2 < a)
    (p q : ℝ) : IsProbabilityMeasure (mExpBMeasure lam a b p q) := by
  rw [mExpBMeasure_def]
  have hpdf : ∀ x, mExpBPDFReal lam a b p q x =
      mExpBKernel lam a b p q x / ∫ y, mExpBKernel lam a b p q y := fun x ↦ by
    rw [mExpBPDFReal_def, ite_eq_left ⟨hba, hla⟩, mExpBNormConst_def]
  simp_rw [hpdf]
  exact isProbabilityMeasure_withDensity_div
    (integrable_mExpBKernel hba hla p q) (mExpBKernel_nonneg lam a b p q)
    (by rw [← mExpBNormConst_def]; exact mExpBNormConst_pos hba hla p q)

/-- Canonical asymmetric-Laplace specialization: for `-b < lam / 2` and `lam / 2 < a`,
`mExpBMeasure lam a b 0 0` equals
`TauCeti.Probability.asymmetricLaplaceMeasure 0 (a - lam / 2) (b + lam / 2)`. -/
theorem mExpBMeasure_zero_zero_eq_asymmetricLaplaceMeasure {lam a b : ℝ}
    (hba : -b < lam / 2) (hla : lam / 2 < a) :
    mExpBMeasure lam a b 0 0 =
      TauCeti.Probability.asymmetricLaplaceMeasure 0 (a - lam / 2) (b + lam / 2) := by
  set l : ℝ := a - lam / 2
  set r : ℝ := b + lam / 2
  have hl : 0 < l := by dsimp only [l]; linarith
  have hr : 0 < r := by dsimp only [r]; linarith
  have hlr_pos : 0 < (l + r) / (l * r) := by positivity
  have hae0 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by rw [ae_iff]; simp
  have hker_ae : mExpBKernel lam a b 0 0 =ᵐ[volume]
      fun x ↦ ((l + r) / (l * r)) * TauCeti.Probability.asymmetricLaplacePDFReal 0 l r x := by
    filter_upwards [hae0] with x hx0
    rcases lt_or_gt_of_ne hx0 with hx | hx
    · have hxp : x < -(0 : ℝ) := by simpa using hx
      rw [mExpBKernel_def, ite_eq_left hxp, ite_eq_right (not_lt_of_gt hxp), ite_eq_left hx,
        ite_eq_right (not_lt_of_gt hx),
        TauCeti.Probability.asymmetricLaplacePDFReal_of_le hl hr hx.le]
      simp only [add_zero, sub_zero, mul_one]
      rw [← Real.exp_add, show -lam * x + (a + lam / 2) * x = l * x by dsimp only [l]; ring]
      field_simp [hl.ne', hr.ne', (add_pos hl hr).ne']
    · have hxp : -(0 : ℝ) < x := by simpa using hx
      rw [mExpBKernel_def, ite_eq_right (not_lt_of_gt hxp), ite_eq_left hxp,
        ite_eq_right (not_lt_of_gt hx), ite_eq_left hx,
        TauCeti.Probability.asymmetricLaplacePDFReal_of_lt hl hr hx]
      simp only [zero_add, sub_zero, mul_one]
      rw [← Real.exp_add, show -lam * x + -(b - lam / 2) * x = -(r * x) by dsimp only [r]; ring]
      field_simp [hl.ne', hr.ne', (add_pos hl hr).ne']
  have hnorm : mExpBNormConst lam a b 0 0 = (l + r) / (l * r) := by
    rw [mExpBNormConst_def, integral_congr_ae hker_ae, integral_const_mul,
      TauCeti.Probability.integral_asymmetricLaplacePDFReal hl hr 0, mul_one]
  rw [mExpBMeasure_def, TauCeti.Probability.asymmetricLaplaceMeasure_eq_withDensity]
  refine withDensity_congr_ae ?_
  filter_upwards [hker_ae] with x hkx
  rw [TauCeti.Probability.asymmetricLaplacePDF_eq_ofReal, mExpBPDFReal_def,
    ite_eq_left ⟨hba, hla⟩, hkx, hnorm, mul_div_cancel_left₀ _ hlr_pos.ne']

/-- `mExpKKernel` is nonnegative everywhere. -/
theorem mExpKKernel_nonneg (lam a b p q x : ℝ) :
    0 ≤ mExpKKernel lam a b p q x := by
  rw [mExpKKernel_def]
  refine mul_nonneg (mul_nonneg (Real.exp_pos _).le (by split_ifs <;> positivity)) ?_
  exact add_nonneg (by split_ifs <;> positivity) (by split_ifs <;> positivity)

/-- `mExpKKernel` is Borel measurable. -/
theorem measurable_mExpKKernel (lam a b p q : ℝ) :
    Measurable (mExpKKernel lam a b p q) := by
  rw [funext (mExpKKernel_def lam a b p q)]
  have m1 : Measurable fun x : ℝ ↦ if -p - a < x then (1 : ℝ) else 0 :=
    Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
      measurable_const
  have m2 : Measurable fun x : ℝ ↦ if x < q then (1 : ℝ) else 0 :=
    Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
      measurable_const
  have m3 : Measurable fun x : ℝ ↦ if q < x then Real.exp (-(b - lam / 2) * (x - q)) else 0 :=
    Measurable.ite (measurableSet_lt measurable_const measurable_id) (by fun_prop)
      measurable_const
  exact ((by fun_prop : Measurable fun x : ℝ ↦ Real.exp (-lam * x)).mul m1).mul (m2.add m3)

/-- For `-b < lam / 2`, `mExpKKernel lam a b p q` is Lebesgue integrable. -/
theorem integrable_mExpKKernel {lam b : ℝ} (hba : -b < lam / 2) (a p q : ℝ) :
    Integrable (mExpKKernel lam a b p q) := by
  let A : ℝ := -p - a
  let B : ℝ := max (-p - a) q + 1
  have hAB : A < B := by dsimp only [A, B]; linarith [le_max_left (-p - a) q]
  have hm : Measurable (mExpKKernel lam a b p q) := measurable_mExpKKernel lam a b p q
  have hIic : IntegrableOn (mExpKKernel lam a b p q) (Iic A) :=
    integrableOn_zero.congr_fun
      (fun x (hx : x ≤ A) ↦ by
        rw [mExpKKernel_def, ite_eq_right (not_lt.mpr hx), mul_zero, zero_mul])
      measurableSet_Iic
  have hIoo : IntegrableOn (mExpKKernel lam a b p q) (Ioo A B) := by
    let H : ℝ → ℝ := fun x ↦ Real.exp (-lam * x) * (1 + Real.exp (-(b - lam / 2) * (x - q)))
    have hH : IntegrableOn H (Ioo A B) :=
      ((by fun_prop : Continuous H).continuousOn.integrableOn_compact isCompact_Icc).mono_set
        Ioo_subset_Icc_self
    refine hH.mono' hm.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mExpKKernel_nonneg lam a b p q x), mExpKKernel_def]
    dsimp only [H]
    have h1 : Real.exp (-lam * x) * (if -p - a < x then (1 : ℝ) else 0) ≤ Real.exp (-lam * x) := by
      split_ifs <;> simp [(Real.exp_pos _).le]
    have hle2 : (if x < q then (1 : ℝ) else 0) +
        (if q < x then Real.exp (-(b - lam / 2) * (x - q)) else 0) ≤
        1 + Real.exp (-(b - lam / 2) * (x - q)) :=
      add_le_add (by split_ifs; exacts [le_rfl, zero_le_one])
        (by split_ifs; exacts [le_rfl, (Real.exp_pos _).le])
    have hnn2 : 0 ≤ (if x < q then (1 : ℝ) else 0) +
        (if q < x then Real.exp (-(b - lam / 2) * (x - q)) else 0) :=
      add_nonneg (by split_ifs <;> positivity) (by split_ifs <;> positivity)
    exact mul_le_mul h1 hle2 hnn2 (Real.exp_pos _).le
  have hIoi : IntegrableOn (mExpKKernel lam a b p q) (Ioi B) := by
    have hexp : IntegrableOn
        (fun x : ℝ ↦ Real.exp ((b - lam / 2) * q) * Real.exp (-(b + lam / 2) * x)) (Ioi B) :=
      (integrableOn_exp_mul_Ioi (by linarith : -(b + lam / 2) < 0) B).const_mul _
    refine hexp.congr_fun (fun x (hx : B < x) ↦ ?_) measurableSet_Ioi
    have hxp : -p - a < x := by dsimp only [B] at hx; linarith [le_max_left (-p - a) q]
    have hxq : q < x := by dsimp only [B] at hx; linarith [le_max_right (-p - a) q]
    dsimp only
    rw [← Real.exp_add, mExpKKernel_def, ite_eq_left hxp, ite_eq_right (not_lt_of_gt hxq),
      ite_eq_left hxq, mul_one, zero_add, ← Real.exp_add]
    congr 1
    ring
  exact integrable_of_Iic_Ioo_Ioi hAB hIic hIoo hIoi

/-- Strict positivity of `mExpKNormConst` for `-b < lam / 2`. -/
theorem mExpKNormConst_pos {lam b : ℝ} (hba : -b < lam / 2) (a p q : ℝ) :
    0 < mExpKNormConst lam a b p q := by
  rw [mExpKNormConst_def]
  let B : ℝ := max (-p - a) q + 1
  have hEq : EqOn (fun x : ℝ ↦ Real.exp (-lam * x) * Real.exp (-(b - lam / 2) * (x - q)))
      (mExpKKernel lam a b p q) (Ioo B (B + 1)) := by
    intro x hx
    have hxp : -p - a < x := by dsimp only [B] at hx; linarith [le_max_left (-p - a) q, hx.1]
    have hxq : q < x := by dsimp only [B] at hx; linarith [le_max_right (-p - a) q, hx.1]
    rw [mExpKKernel_def, ite_eq_left hxp, ite_eq_right (not_lt_of_gt hxq), ite_eq_left hxq,
      mul_one, zero_add]
  refine integral_pos_of_continuousOn_Ioo (integrable_mExpKKernel hba a p q)
    (mExpKKernel_nonneg lam a b p q) (by linarith : B < B + 1)
    ((by fun_prop : Continuous fun x : ℝ ↦
      Real.exp (-lam * x) * Real.exp (-(b - lam / 2) * (x - q))).continuousOn.congr hEq.symm)
    fun x hx ↦ by rw [← hEq hx]; positivity

/-- For `-b < lam / 2`, `mExpKMeasure lam a b p q` is a probability measure. -/
theorem isProbabilityMeasure_mExpKMeasure {lam b : ℝ} (hba : -b < lam / 2) (a p q : ℝ) :
    IsProbabilityMeasure (mExpKMeasure lam a b p q) := by
  rw [mExpKMeasure_def]
  have hpdf : ∀ x, mExpKPDFReal lam a b p q x =
      mExpKKernel lam a b p q x / ∫ y, mExpKKernel lam a b p q y := fun x ↦ by
    rw [mExpKPDFReal_def, ite_eq_left hba, mExpKNormConst_def]
  simp_rw [hpdf]
  exact isProbabilityMeasure_withDensity_div
    (integrable_mExpKKernel hba a p q) (mExpKKernel_nonneg lam a b p q)
    (by rw [← mExpKNormConst_def]; exact mExpKNormConst_pos hba a p q)

/-- Indicator representation of `mExpGIGKernel` on the open interval `Ioo (-p - a) (b + q)`. -/
theorem mExpGIGKernel_eq_indicator (lam a b p q x : ℝ) :
    mExpGIGKernel lam a b p q x =
      (Ioo (-p - a) (b + q)).indicator (fun y ↦ Real.exp (-lam * y)) x := by
  rw [mExpGIGKernel_def, indicator]
  by_cases h1 : -p - a < x <;> by_cases h2 : x < b + q <;> simp [h1, h2]

/-- `mExpGIGKernel` is nonnegative everywhere. -/
theorem mExpGIGKernel_nonneg (lam a b p q x : ℝ) :
    0 ≤ mExpGIGKernel lam a b p q x := by
  rw [mExpGIGKernel_eq_indicator]
  exact indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) x

/-- `mExpGIGKernel` is Lebesgue integrable on `ℝ` for all parameters. -/
theorem integrable_mExpGIGKernel (lam a b p q : ℝ) :
    Integrable (mExpGIGKernel lam a b p q) := by
  rw [funext (mExpGIGKernel_eq_indicator lam a b p q), integrable_indicator_iff measurableSet_Ioo]
  exact ((by fun_prop : Continuous fun y : ℝ ↦ Real.exp (-lam * y)).continuousOn
    |>.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self

/-- Strict positivity of `mExpGIGNormConst` when `0 < a + b + p + q` (`-p - a < b + q`). -/
theorem mExpGIGNormConst_pos (lam : ℝ) {a b p q : ℝ} (hsum : 0 < a + b + p + q) :
    0 < mExpGIGNormConst lam a b p q := by
  rw [mExpGIGNormConst_def]
  have hlt : -p - a < b + q := by linarith
  have hEq : EqOn (fun y : ℝ ↦ Real.exp (-lam * y)) (mExpGIGKernel lam a b p q)
      (Ioo (-p - a) (b + q)) := fun y hy ↦ by
    rw [mExpGIGKernel_eq_indicator, indicator_of_mem hy]
  exact integral_pos_of_continuousOn_Ioo (integrable_mExpGIGKernel lam a b p q)
    (mExpGIGKernel_nonneg lam a b p q) hlt
    ((by fun_prop : Continuous fun y : ℝ ↦ Real.exp (-lam * y)).continuousOn.congr hEq.symm)
    fun y hy ↦ by rw [← hEq hy]; positivity

/-- For `0 < a + b + p + q`, `mExpGIGMeasure lam a b p q` is a probability measure. -/
theorem isProbabilityMeasure_mExpGIGMeasure (lam : ℝ) {a b p q : ℝ}
    (hsum : 0 < a + b + p + q) :
    IsProbabilityMeasure (mExpGIGMeasure lam a b p q) := by
  rw [mExpGIGMeasure_def]
  have hpdf : ∀ x, mExpGIGPDFReal lam a b p q x =
      mExpGIGKernel lam a b p q x / ∫ y, mExpGIGKernel lam a b p q y := fun x ↦ by
    rw [mExpGIGPDFReal_def, ite_eq_left hsum, mExpGIGNormConst_def]
  simp_rw [hpdf]
  exact isProbabilityMeasure_withDensity_div
    (integrable_mExpGIGKernel lam a b p q) (mExpGIGKernel_nonneg lam a b p q)
    (by rw [← mExpGIGNormConst_def]; exact mExpGIGNormConst_pos lam hsum)

/-- Normalized density of `mExpGIG` as a truncated exponential density supported on the bounded
open interval `Ioo (-p - a) (b + q)` when `0 < a + b + p + q`. -/
theorem mExpGIGPDFReal_eq_indicator (lam : ℝ) {a b p q : ℝ} (hsum : 0 < a + b + p + q)
    (x : ℝ) :
    mExpGIGPDFReal lam a b p q x =
      (Ioo (-p - a) (b + q)).indicator
        (fun y ↦ Real.exp (-lam * y) / mExpGIGNormConst lam a b p q) x := by
  rw [mExpGIGPDFReal_def, ite_eq_left hsum, mExpGIGKernel_eq_indicator]
  by_cases hx : x ∈ Ioo (-p - a) (b + q)
  · rw [indicator_of_mem hx, indicator_of_mem hx]
  · rw [indicator_of_notMem hx, indicator_of_notMem hx, zero_div]

/-- `mExpGIGPDFReal` is Borel measurable for all parameters. -/
theorem measurable_mExpGIGPDFReal (lam a b p q : ℝ) :
    Measurable (mExpGIGPDFReal lam a b p q) := by
  by_cases hsum : 0 < a + b + p + q
  · rw [funext (mExpGIGPDFReal_eq_indicator lam hsum)]
    exact (by fun_prop : Measurable fun y : ℝ ↦
      Real.exp (-lam * y) / mExpGIGNormConst lam a b p q).indicator measurableSet_Ioo
  · have hzero : mExpGIGPDFReal lam a b p q = 0 := funext fun x ↦ by
      rw [mExpGIGPDFReal_def, ite_eq_right hsum]; rfl
    rw [hzero]
    exact measurable_const

/-- Function support of `mExpGIGPDFReal lam a b p q` equals `Ioo (-p - a) (b + q)` when
`0 < a + b + p + q`. -/
theorem support_mExpGIGPDFReal (lam : ℝ) {a b p q : ℝ} (hsum : 0 < a + b + p + q) :
    Function.support (mExpGIGPDFReal lam a b p q) = Ioo (-p - a) (b + q) := by
  ext x
  rw [Function.mem_support, mExpGIGPDFReal_eq_indicator lam hsum x]
  by_cases hx : x ∈ Ioo (-p - a) (b + q)
  · simp [hx, (div_pos (Real.exp_pos _) (mExpGIGNormConst_pos lam hsum)).ne']
  · simp [hx]

/-- Topological measure support of `mExpGIGMeasure lam a b p q` equals `Icc (-p - a) (b + q)` when
`0 < a + b + p + q`. -/
theorem support_mExpGIGMeasure (lam : ℝ) {a b p q : ℝ} (hsum : 0 < a + b + p + q) :
    (mExpGIGMeasure lam a b p q).support = Icc (-p - a) (b + q) := by
  have hlt : -p - a < b + q := by linarith
  have hm : Measurable fun x ↦ ENNReal.ofReal (mExpGIGPDFReal lam a b p q x) :=
    (measurable_mExpGIGPDFReal lam a b p q).ennreal_ofReal
  have hsupp : Function.support (fun x ↦ ENNReal.ofReal (mExpGIGPDFReal lam a b p q x)) =
      Ioo (-p - a) (b + q) := by
    ext x
    rw [Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le,
      mExpGIGPDFReal_eq_indicator lam hsum x]
    by_cases hx : x ∈ Ioo (-p - a) (b + q)
    · simp [hx, div_pos (Real.exp_pos _) (mExpGIGNormConst_pos lam hsum)]
    · simp [hx]
  rw [mExpGIGMeasure_def,
    MeasureTheory.Measure.support_withDensity_eq_closure hm isOpen_Ioo hsupp,
    closure_Ioo hlt.ne]

/-- Shifted-and-truncated exponential characterization of `mExpGIG`: for `0 < lam` and
`0 < a + b + p + q`, `mExpGIGMeasure lam a b p q` is the shifted exponential measure
`sExpMeasure lam (-p - a)` conditioned (truncated) on `Iio (b + q)`. -/
theorem mExpGIGMeasure_eq_cond_sExpMeasure {lam a b p q : ℝ}
    (hlam : 0 < lam) (hsum : 0 < a + b + p + q) :
    mExpGIGMeasure lam a b p q =
      ProbabilityTheory.cond (sExpMeasure lam (-p - a)) (Set.Iio (b + q)) := by
  have hZ_gig : 0 < mExpGIGNormConst lam a b p q := mExpGIGNormConst_pos lam hsum
  have hZ_sExp : 0 < sExpNormConst lam (-p - a) := sExpNormConst_pos hlam (-p - a)
  have hker_eq : ∀ x ∈ Set.Iio (b + q),
      sExpPDFReal lam (-p - a) x = mExpGIGKernel lam a b p q x / sExpNormConst lam (-p - a) := by
    intro x (hx : x < b + q)
    rw [sExpPDFReal_def, ite_eq_left hlam, sExpKernel_def, mExpGIGKernel_def, ite_eq_left hx,
      mul_one]
    split_ifs <;> simp
  have hs_mass : sExpMeasure lam (-p - a) (Set.Iio (b + q)) =
      ENNReal.ofReal (mExpGIGNormConst lam a b p q / sExpNormConst lam (-p - a)) := by
    rw [sExpMeasure_def, withDensity_apply _ measurableSet_Iio,
      setLIntegral_congr_fun measurableSet_Iio fun x hx ↦ by rw [hker_eq x hx]]
    have hcompl : ∀ x ∉ Set.Iio (b + q),
        ENNReal.ofReal (mExpGIGKernel lam a b p q x / sExpNormConst lam (-p - a)) = 0 := by
      intro x hx
      rw [mem_Iio] at hx
      rw [mExpGIGKernel_def, ite_eq_right hx, mul_zero, zero_div, ENNReal.ofReal_zero]
    have hlint : ∫⁻ x in Set.Iio (b + q),
        ENNReal.ofReal (mExpGIGKernel lam a b p q x / sExpNormConst lam (-p - a)) =
        ∫⁻ x, ENNReal.ofReal (mExpGIGKernel lam a b p q x / sExpNormConst lam (-p - a)) := by
      rw [← lintegral_indicator measurableSet_Iio]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : x ∈ Set.Iio (b + q)
      · simp [hx]
      · simp [hx, hcompl x hx]
    rw [hlint, ← ofReal_integral_eq_lintegral_ofReal
      ((integrable_mExpGIGKernel lam a b p q).div_const _)
      (ae_of_all _ fun x ↦ div_nonneg (mExpGIGKernel_nonneg lam a b p q x) hZ_sExp.le),
      integral_div, ← mExpGIGNormConst_def]
  ext t ht
  rw [ProbabilityTheory.cond_apply measurableSet_Iio, hs_mass, sExpMeasure_def,
    withDensity_apply _ (measurableSet_Iio.inter ht), mExpGIGMeasure_def, withDensity_apply _ ht]
  have hcongr_inter : ∫⁻ x in Set.Iio (b + q) ∩ t,
      ENNReal.ofReal (sExpPDFReal lam (-p - a) x) =
      ∫⁻ x in t, ENNReal.ofReal (mExpGIGKernel lam a b p q x / sExpNormConst lam (-p - a)) := by
    rw [← lintegral_indicator (measurableSet_Iio.inter ht), ← lintegral_indicator ht]
    refine lintegral_congr fun x ↦ ?_
    by_cases hxt : x ∈ t
    · by_cases hxb : x < b + q
      · have hmem : x ∈ Set.Iio (b + q) ∩ t := ⟨hxb, hxt⟩
        rw [indicator_of_mem hmem, indicator_of_mem hxt, hker_eq x hxb]
      · have hnmem : x ∉ Set.Iio (b + q) ∩ t := fun h ↦ hxb h.1
        rw [indicator_of_notMem hnmem, indicator_of_mem hxt, mExpGIGKernel_def, ite_eq_right hxb,
          mul_zero, zero_div, ENNReal.ofReal_zero]
    · have hnmem : x ∉ Set.Iio (b + q) ∩ t := fun h ↦ hxt h.2
      rw [indicator_of_notMem hnmem, indicator_of_notMem hxt]
  rw [hcongr_inter]
  set c : ℝ := mExpGIGNormConst lam a b p q / sExpNormConst lam (-p - a)
  have hc_pos : 0 < c := div_pos hZ_gig hZ_sExp
  have hdiv : ∀ x : ℝ, ENNReal.ofReal (mExpGIGKernel lam a b p q x / sExpNormConst lam (-p - a)) =
      ENNReal.ofReal c * ENNReal.ofReal (mExpGIGPDFReal lam a b p q x) := by
    intro x
    rw [mExpGIGPDFReal_def, ite_eq_left hsum, ← ENNReal.ofReal_mul hc_pos.le]
    congr 1
    dsimp only [c]
    field_simp [hZ_gig.ne', hZ_sExp.ne']
  simp_rw [hdiv]
  rw [lintegral_const_mul _ (measurable_mExpGIGPDFReal lam a b p q).ennreal_ofReal,
    ← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hc_pos).ne' ENNReal.ofReal_ne_top,
    one_mul]

end Papers.arxiv_2504_21359
