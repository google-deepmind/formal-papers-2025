module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seokhun Park, Insung Kong, Yongchan Choi,
   Chanmoo Park, Yongdai Kim, "Tensor Product Neural Networks for Functional ANOVA Model",
   arXiv:2502.15215 (v5), https://arxiv.org/abs/2502.15215. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Papers.arxiv_2502_15215.Defs
public import TauCeti.Probability.Cdf
public import TauCeti.Probability.Quantile

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Probability.Density

/-!
# Quantile Partitions, Sigmoid Bump Basis, and Tail/Interior Bounds

Formalization of the bounded-density interval partition, the 1D sigmoid bump partition of unity,
and Lemma A.1 (`\label{lemma_ec_upp}`) from Appendix A.1 of Park–Kong–Choi–Park–Kim,
"Tensor Product Neural Networks for Functional ANOVA Model" (`arXiv:2502.15215v5`).

## Main declarations

* `Papers.«arxiv-2502.15215».quantilePartition`: the equal-probability quantile partition
  $\chi_0, \dots, \chi_K$ of $[a, b]$ with respect to a bounded-density measure $\mu_0$.
* `Papers.«arxiv-2502.15215».partitionCell`: the partition cells $\Omega_k$ covering $[a, b]$.
* `Papers.«arxiv-2502.15215».bumpBasis`: the 1D sigmoid bump functions $\ell_k(x)$ forming a
  continuous partition of unity on $\mathbb{R}$.
* `Papers.«arxiv-2502.15215».ecLowerConst`, `Papers.«arxiv-2502.15215».lemma_ec_upp_out`,
  `Papers.«arxiv-2502.15215».lemma_ec_upp_in`, `Papers.«arxiv-2502.15215».lemma_ec_upp`:
  Lemma A.1 bounding the exterior tail integral above by $2 p_U / K^2$ and the interior cell
  integral below by $C_0 / K$ for all $K \ge 1$.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Finset
open scoped ENNReal Topology

namespace Papers.arxiv_2502_15215

section BoundedDensity

/-- A measure presented by a density `ρ` on `[a, b]` is absolutely continuous with respect to
Lebesgue measure. -/
lemma absolutelyContinuous_volume_of_withDensity_Icc {μ₀ : Measure ℝ} {a b : ℝ} {ρ : ℝ → ℝ}
    (hμ : μ₀ = (volume.restrict (Set.Icc a b)).withDensity (fun x ↦ ENNReal.ofReal (ρ x))) :
    μ₀ ≪ volume := by
  rw [hμ]
  exact (withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous

/-- A measure with density supported on `[a, b]` has no atoms. -/
lemma nullSingletonClass_withDensity_Icc {μ₀ : Measure ℝ} {a b : ℝ} {ρ : ℝ → ℝ}
    (hμ : μ₀ = (volume.restrict (Set.Icc a b)).withDensity (fun x ↦ ENNReal.ofReal (ρ x))) :
    NullSingletonClass μ₀ :=
  ⟨fun x ↦ absolutelyContinuous_volume_of_withDensity_Icc hμ (measure_singleton x)⟩

/-- A measure presented by a density restricted to `[a, b]` vanishes outside `[a, b]`. -/
lemma measure_compl_Icc_eq_zero {μ₀ : Measure ℝ} {a b : ℝ} {ρ : ℝ → ℝ}
    (hμ : μ₀ = (volume.restrict (Set.Icc a b)).withDensity (fun x ↦ ENNReal.ofReal (ρ x))) :
    μ₀ (Set.Icc a b)ᶜ = 0 := by
  rw [hμ]
  refine withDensity_absolutelyContinuous _ _ ?_
  rw [Measure.restrict_apply measurableSet_Icc.compl, compl_inter_self, measure_empty]

/-- Almost every point under a measure with density on `[a, b]` lies in `[a, b]`. -/
lemma ae_mem_Icc_of_withDensity_Icc {μ₀ : Measure ℝ} {a b : ℝ} {ρ : ℝ → ℝ}
    (hμ : μ₀ = (volume.restrict (Set.Icc a b)).withDensity (fun x ↦ ENNReal.ofReal (ρ x))) :
    ∀ᵐ x ∂μ₀, x ∈ Set.Icc a b :=
  mem_ae_iff.mpr (measure_compl_Icc_eq_zero hμ)

private lemma isFiniteMeasure_volume_restrict_Icc (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (Set.Icc a b)) :=
  ⟨by simp [Real.volume_Icc]⟩

private lemma integrable_bounded_Icc {a b pL pU : ℝ} {ρ : ℝ → ℝ}
    (hρm : AEMeasurable ρ (volume.restrict (Set.Icc a b)))
    (hρb : ∀ x ∈ Set.Icc a b, pL ≤ ρ x ∧ ρ x ≤ pU) :
    Integrable ρ (volume.restrict (Set.Icc a b)) := by
  have hfin : IsFiniteMeasure (volume.restrict (Set.Icc a b)) :=
    isFiniteMeasure_volume_restrict_Icc a b
  refine Integrable.of_bound hρm.aestronglyMeasurable (max |pL| |pU|) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  have hx' := hρb x hx
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [neg_abs_le pL, le_max_left |pL| |pU|],
    by linarith [le_abs_self pU, le_max_right |pL| |pU|]⟩

private lemma ae_nonneg_restrict_Icc {a b pL pU : ℝ} {ρ : ℝ → ℝ} (hpL : 0 ≤ pL)
    (hρb : ∀ x ∈ Set.Icc a b, pL ≤ ρ x ∧ ρ x ≤ pU) :
    0 ≤ᵐ[volume.restrict (Set.Icc a b)] ρ := by
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  exact hpL.trans (hρb x hx).1

/-- Upper and lower measure bounds for measurable subsets `s ⊆ [a, b]` under a bounded density. -/
lemma measureReal_subset_Icc_bounds {μ₀ : Measure ℝ} {a b pL pU : ℝ} {ρ : ℝ → ℝ}
    (hμ : μ₀ = (volume.restrict (Set.Icc a b)).withDensity (fun x ↦ ENNReal.ofReal (ρ x)))
    (hpL : 0 ≤ pL) (hρm : AEMeasurable ρ (volume.restrict (Set.Icc a b)))
    (hρb : ∀ x ∈ Set.Icc a b, pL ≤ ρ x ∧ ρ x ≤ pU) {s : Set ℝ} (hs : MeasurableSet s)
    (hsub : s ⊆ Set.Icc a b) :
    pL * volume.real s ≤ μ₀.real s ∧ μ₀.real s ≤ pU * volume.real s := by
  have hint : IntegrableOn ρ s (volume.restrict (Set.Icc a b)) :=
    (integrable_bounded_Icc hρm hρb).integrableOn
  have hnn : 0 ≤ᵐ[(volume.restrict (Set.Icc a b)).restrict s] ρ :=
    ae_restrict_of_ae (ae_nonneg_restrict_Icc hpL hρb)
  have hrest : (volume.restrict (Set.Icc a b)).restrict s = volume.restrict s := by
    rw [Measure.restrict_restrict hs, inter_eq_left.mpr hsub]
  have hreal : μ₀.real s = ∫ x in s, ρ x := by
    rw [hμ, TauCeti.Probability.measureReal_withDensity_ofReal hnn hs hρm.restrict]
    simp only [hrest]
  have hfin : IsFiniteMeasure (volume.restrict s) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact lt_of_le_of_lt (measure_mono hsub) (by simp [Real.volume_Icc])⟩
  have hint_s : IntegrableOn ρ s volume := by rwa [IntegrableOn, ← hrest]
  have hcL : IntegrableOn (fun _ : ℝ ↦ pL) s volume := integrable_const pL
  have hcU : IntegrableOn (fun _ : ℝ ↦ pU) s volume := integrable_const pU
  rw [hreal]
  constructor
  · calc
      pL * volume.real s = ∫ _ in s, pL := by simp [smul_eq_mul, mul_comm]
      _ ≤ ∫ x in s, ρ x := integral_mono_ae hcL hint_s
          ((ae_restrict_mem hs).mono fun x hx ↦ (hρb x (hsub hx)).1)
  · calc
      ∫ x in s, ρ x ≤ ∫ _ in s, pU := integral_mono_ae hint_s hcU
          ((ae_restrict_mem hs).mono fun x hx ↦ (hρb x (hsub hx)).2)
      _ = pU * volume.real s := by simp [smul_eq_mul, mul_comm]

/-- Measure bounds for half-open intervals `Ioc u v ⊆ [a, b]`. -/
lemma measureReal_Ioc_bounds {μ₀ : Measure ℝ} {a b pL pU : ℝ} {ρ : ℝ → ℝ}
    (hμ : μ₀ = (volume.restrict (Set.Icc a b)).withDensity (fun x ↦ ENNReal.ofReal (ρ x)))
    (hpL : 0 ≤ pL) (hρm : AEMeasurable ρ (volume.restrict (Set.Icc a b)))
    (hρb : ∀ x ∈ Set.Icc a b, pL ≤ ρ x ∧ ρ x ≤ pU) {u v : ℝ}
    (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b) :
    pL * (v - u) ≤ μ₀.real (Set.Ioc u v) ∧ μ₀.real (Set.Ioc u v) ≤ pU * (v - u) := by
  have hsub : Set.Ioc u v ⊆ Set.Icc a b := fun x hx ↦ ⟨hau.trans hx.1.le, hx.2.trans hvb⟩
  have hvol : volume.real (Set.Ioc u v) = v - u := by
    simp [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr huv)]
  simpa [hvol] using measureReal_subset_Icc_bounds hμ hpL hρm hρb measurableSet_Ioc hsub

/-- Measure bounds for closed intervals `Icc u v ⊆ [a, b]`. -/
lemma measureReal_Icc_bounds {μ₀ : Measure ℝ} {a b pL pU : ℝ} {ρ : ℝ → ℝ}
    (hμ : μ₀ = (volume.restrict (Set.Icc a b)).withDensity (fun x ↦ ENNReal.ofReal (ρ x)))
    (hpL : 0 ≤ pL) (hρm : AEMeasurable ρ (volume.restrict (Set.Icc a b)))
    (hρb : ∀ x ∈ Set.Icc a b, pL ≤ ρ x ∧ ρ x ≤ pU) {u v : ℝ}
    (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b) :
    pL * (v - u) ≤ μ₀.real (Set.Icc u v) ∧ μ₀.real (Set.Icc u v) ≤ pU * (v - u) := by
  have hns : NullSingletonClass μ₀ := nullSingletonClass_withDensity_Icc hμ
  rw [← measureReal_congr Ioc_ae_eq_Icc]
  exact measureReal_Ioc_bounds hμ hpL hρm hρb hau huv hvb

/-- Measure bounds for half-open intervals `Ico u v ⊆ [a, b]`. -/
lemma measureReal_Ico_bounds {μ₀ : Measure ℝ} {a b pL pU : ℝ} {ρ : ℝ → ℝ}
    (hμ : μ₀ = (volume.restrict (Set.Icc a b)).withDensity (fun x ↦ ENNReal.ofReal (ρ x)))
    (hpL : 0 ≤ pL) (hρm : AEMeasurable ρ (volume.restrict (Set.Icc a b)))
    (hρb : ∀ x ∈ Set.Icc a b, pL ≤ ρ x ∧ ρ x ≤ pU) {u v : ℝ}
    (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b) :
    pL * (v - u) ≤ μ₀.real (Set.Ico u v) ∧ μ₀.real (Set.Ico u v) ≤ pU * (v - u) := by
  have hns : NullSingletonClass μ₀ := nullSingletonClass_withDensity_Icc hμ
  rw [measureReal_congr Ico_ae_eq_Ioc]
  exact measureReal_Ioc_bounds hμ hpL hρm hρb hau huv hvb

/-- Upper bound for a set integral of a nonnegative function against a bounded-density measure on
`[a, b]`. -/
lemma setIntegral_le_mul_setIntegral_volume_of_withDensity_Icc {μ₀ : Measure ℝ} {a b pL pU : ℝ}
    {ρ : ℝ → ℝ}
    (hμ : μ₀ = (volume.restrict (Set.Icc a b)).withDensity (fun x ↦ ENNReal.ofReal (ρ x)))
    (hab : a ≤ b) (hpL : 0 ≤ pL) (hρm : AEMeasurable ρ (volume.restrict (Set.Icc a b)))
    (hρb : ∀ x ∈ Set.Icc a b, pL ≤ ρ x ∧ ρ x ≤ pU) {s : Set ℝ} (hs : MeasurableSet s)
    {g : ℝ → ℝ} (hg_nonneg : ∀ x, 0 ≤ g x) (hg_int : IntegrableOn g s volume) :
    ∫ x in s, g x ∂μ₀ ≤ pU * ∫ x in s, g x := by
  have hpU : 0 ≤ pU := hpL.trans ((hρb a ⟨le_rfl, hab⟩).1.trans (hρb a ⟨le_rfl, hab⟩).2)
  have h_ind : Integrable (s.indicator g) volume := (integrable_indicator_iff hs).mpr hg_int
  have h_ind_icc : IntegrableOn (s.indicator g) (Set.Icc a b) volume := h_ind.integrableOn
  have h_prod_int : IntegrableOn (fun x ↦ ρ x * s.indicator g x) (Set.Icc a b) volume := by
    refine (h_ind_icc.const_mul pU).mono'
      (hρm.mul h_ind_icc.aestronglyMeasurable.aemeasurable).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    have hgx : 0 ≤ s.indicator g x := indicator_nonneg (fun y _ ↦ hg_nonneg y) x
    have hρx := hρb x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hpL.trans hρx.1), abs_of_nonneg hgx]
    exact mul_le_mul_of_nonneg_right hρx.2 hgx
  rw [← integral_indicator hs, hμ,
    TauCeti.Probability.integral_withDensity_ofReal hρm (ae_nonneg_restrict_Icc hpL hρb)]
  simp_rw [smul_eq_mul]
  calc
    ∫ x in Set.Icc a b, ρ x * s.indicator g x
      ≤ ∫ x in Set.Icc a b, pU * s.indicator g x := by
        refine integral_mono_ae h_prod_int (h_ind_icc.const_mul pU) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
        exact mul_le_mul_of_nonneg_right (hρb x hx).2
          (indicator_nonneg (fun y _ ↦ hg_nonneg y) x)
    _ = pU * ∫ x in Set.Icc a b, s.indicator g x := integral_const_mul pU _
    _ ≤ pU * ∫ x, s.indicator g x := by
        refine mul_le_mul_of_nonneg_left ?_ hpU
        exact setIntegral_le_integral h_ind
          (ae_of_all _ fun x ↦ indicator_nonneg (fun y _ ↦ hg_nonneg y) x)
    _ = pU * ∫ x in s, g x := by rw [integral_indicator hs]

end BoundedDensity

section QuantilePartition

/-- Equal-probability quantile partition `χ_0, ..., χ_K` of `[a, b]` with respect to `μ₀`. -/
def quantilePartition (μ₀ : Measure ℝ) (a b : ℝ) (K k : ℕ) : ℝ :=
  if k = 0 then a else if K ≤ k then b else μ₀.quantile ((k : ℝ) / K)

/-- Unfolding lemma for `quantilePartition`. -/
lemma quantilePartition_def (μ₀ : Measure ℝ) (a b : ℝ) (K k : ℕ) :
    quantilePartition μ₀ a b K k =
      if k = 0 then a else if K ≤ k then b else μ₀.quantile ((k : ℝ) / K) := rfl

/-- The initial endpoint of `quantilePartition` is `a`. -/
@[simp]
lemma quantilePartition_zero (μ₀ : Measure ℝ) (a b : ℝ) (K : ℕ) :
    quantilePartition μ₀ a b K 0 = a := rfl

/-- For `0 < K` and `K ≤ k`, `quantilePartition` evaluates to `b`. -/
lemma quantilePartition_of_ge (μ₀ : Measure ℝ) (a b : ℝ) {K k : ℕ} (hK : 0 < K) (hk : K ≤ k) :
    quantilePartition μ₀ a b K k = b := by
  have hk0 : k ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le hK hk)
  simp [quantilePartition_def, hk0, hk]

/-- The final endpoint of `quantilePartition` for `0 < K` is `b`. -/
@[simp]
lemma quantilePartition_last (μ₀ : Measure ℝ) (a b : ℝ) {K : ℕ} (hK : 0 < K) :
    quantilePartition μ₀ a b K K = b :=
  quantilePartition_of_ge μ₀ a b hK le_rfl

/-- At interior indices `0 < k < K`, `quantilePartition` is the `(k / K)`-quantile of `μ₀`. -/
lemma quantilePartition_of_lt (μ₀ : Measure ℝ) (a b : ℝ) {K k : ℕ} (hk0 : 0 < k) (hkK : k < K) :
    quantilePartition μ₀ a b K k = μ₀.quantile ((k : ℝ) / K) := by
  simp [quantilePartition_def, hk0.ne', not_le.mpr hkK]

/-- Every node of `quantilePartition` lies in `[a, b]`. -/
lemma quantilePartition_mem_Icc {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀] {a b : ℝ}
    (hcompl : μ₀ (Set.Icc a b)ᶜ = 0) (hab : a ≤ b) {K k : ℕ} (hK : 1 ≤ K) :
    quantilePartition μ₀ a b K k ∈ Set.Icc a b := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp [hab]
  rcases le_or_gt K k with hkK | hkK
  · rw [quantilePartition_of_ge μ₀ a b hK hkK]
    exact ⟨hab, le_rfl⟩
  · rw [quantilePartition_of_lt μ₀ a b hk0 hkK]
    have h0 : 0 < (k : ℝ) / K := div_pos (Nat.cast_pos.mpr hk0) (Nat.cast_pos.mpr hK)
    have h1 : (k : ℝ) / K < 1 := (div_lt_one (Nat.cast_pos.mpr hK)).mpr (Nat.cast_lt.mpr hkK)
    exact ordConnected_Icc.quantile_mem (mem_ae_iff.mpr hcompl) h0 h1

/-- For an atomless probability measure carried by `[a, b]`, `cdf μ₀ (χ k) = k / K`. -/
lemma cdf_quantilePartition {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀] [NullSingletonClass μ₀]
    {a b : ℝ} (hcompl : μ₀ (Set.Icc a b)ᶜ = 0) {K k : ℕ} (hK : 1 ≤ K) (hk : k ≤ K) :
    cdf μ₀ (quantilePartition μ₀ a b K k) = (k : ℝ) / K := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp only [quantilePartition_zero, Nat.cast_zero, zero_div]
    have hIio : μ₀ (Set.Iio a) = 0 :=
      measure_mono_null (t := (Set.Icc a b)ᶜ)
        (fun _ hx hmem ↦ (not_le.mpr hx) hmem.1) hcompl
    exact Measure.cdf_eq_zero_of_measure_Iio_eq_zero μ₀ hIio
  rcases eq_or_lt_of_le hk with rfl | hkK
  · rw [quantilePartition_last μ₀ a b hK, div_self (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hK))]
    have hae : ∀ᵐ x ∂μ₀, x ≤ b := Filter.Eventually.mono (mem_ae_iff.mpr hcompl) fun _ hx ↦ hx.2
    exact Measure.cdf_eq_one_of_ae_le μ₀ hae
  · rw [quantilePartition_of_lt μ₀ a b hk0 hkK]
    have h0 : 0 < (k : ℝ) / K := div_pos (Nat.cast_pos.mpr hk0) (Nat.cast_pos.mpr hK)
    have h1 : (k : ℝ) / K < 1 := (div_lt_one (Nat.cast_pos.mpr hK)).mpr (Nat.cast_lt.mpr hkK)
    exact Measure.cdf_quantile_of_noAtoms μ₀ h0 h1

/-- The quantile partition nodes are strictly increasing on `{0, ..., K}`. -/
lemma strictMonoOn_quantilePartition {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    [NullSingletonClass μ₀] {a b : ℝ} (hcompl : μ₀ (Set.Icc a b)ᶜ = 0) {K : ℕ} (hK : 1 ≤ K) :
    StrictMonoOn (quantilePartition μ₀ a b K) (Set.Iic K) := by
  intro k₁ hk₁ k₂ hk₂ hk₁₂
  have hlt : cdf μ₀ (quantilePartition μ₀ a b K k₁) <
      cdf μ₀ (quantilePartition μ₀ a b K k₂) := by
    rw [cdf_quantilePartition hcompl hK hk₁, cdf_quantilePartition hcompl hK hk₂]
    exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hk₁₂) (Nat.cast_pos.mpr hK)
  exact (monotone_cdf μ₀).reflect_lt hlt

/-- Each half-open step `[χ k, χ (k + 1))` of the quantile partition has probability `1 / K`. -/
lemma measureReal_Ico_quantilePartition {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    [NullSingletonClass μ₀] {a b : ℝ} (hcompl : μ₀ (Set.Icc a b)ᶜ = 0) {K k : ℕ} (hK : 1 ≤ K)
    (hk : k < K) :
    μ₀.real (Set.Ico (quantilePartition μ₀ a b K k)
      (quantilePartition μ₀ a b K (k + 1))) = 1 / (K : ℝ) := by
  have hle : quantilePartition μ₀ a b K k ≤ quantilePartition μ₀ a b K (k + 1) :=
    ((strictMonoOn_quantilePartition hcompl hK) hk.le hk (Nat.lt_succ_self k)).le
  rw [measureReal_congr Ico_ae_eq_Ioc, Measure.measureReal_Ioc_eq_cdf_sub μ₀ hle,
    cdf_quantilePartition hcompl hK (Nat.succ_le_of_lt hk),
    cdf_quantilePartition hcompl hK hk.le]
  push_cast
  ring

/-- Each closed step `[χ k, χ (k + 1)]` of the quantile partition has probability `1 / K`. -/
lemma measureReal_Icc_quantilePartition {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    [NullSingletonClass μ₀] {a b : ℝ} (hcompl : μ₀ (Set.Icc a b)ᶜ = 0) {K k : ℕ} (hK : 1 ≤ K)
    (hk : k < K) :
    μ₀.real (Set.Icc (quantilePartition μ₀ a b K k)
      (quantilePartition μ₀ a b K (k + 1))) = 1 / (K : ℝ) := by
  rw [← measureReal_congr Ico_ae_eq_Icc]
  exact measureReal_Ico_quantilePartition hcompl hK hk

/-- Lower and upper step-length bounds `1 / (pU * K) ≤ χ (k + 1) - χ k ≤ 1 / (pL * K)`. -/
lemma quantilePartition_step_bounds {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀] {a b pL pU : ℝ}
    {ρ : ℝ → ℝ}
    (hμ : μ₀ = (volume.restrict (Set.Icc a b)).withDensity (fun x ↦ ENNReal.ofReal (ρ x)))
    (hab : a < b) (hpL : 0 < pL) (hρm : AEMeasurable ρ (volume.restrict (Set.Icc a b)))
    (hρb : ∀ x ∈ Set.Icc a b, pL ≤ ρ x ∧ ρ x ≤ pU) {K k : ℕ} (hK : 1 ≤ K) (hk : k < K) :
    1 / (pU * (K : ℝ)) ≤
      quantilePartition μ₀ a b K (k + 1) - quantilePartition μ₀ a b K k ∧
    quantilePartition μ₀ a b K (k + 1) - quantilePartition μ₀ a b K k ≤
      1 / (pL * (K : ℝ)) := by
  have hns : NullSingletonClass μ₀ := nullSingletonClass_withDensity_Icc hμ
  have hcompl : μ₀ (Set.Icc a b)ᶜ = 0 := measure_compl_Icc_eq_zero hμ
  have hpU : 0 < pU :=
    hpL.trans_le ((hρb a ⟨le_rfl, hab.le⟩).1.trans (hρb a ⟨le_rfl, hab.le⟩).2)
  have hmem₁ := quantilePartition_mem_Icc hcompl hab.le hK (k := k)
  have hmem₂ := quantilePartition_mem_Icc hcompl hab.le hK (k := k + 1)
  have hle : quantilePartition μ₀ a b K k ≤ quantilePartition μ₀ a b K (k + 1) :=
    ((strictMonoOn_quantilePartition hcompl hK) hk.le hk (Nat.lt_succ_self k)).le
  have hbounds := measureReal_Ico_bounds hμ hpL.le hρm hρb hmem₁.1 hle hmem₂.2
  rw [measureReal_Ico_quantilePartition hcompl hK hk] at hbounds
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  constructor
  · rw [div_le_iff₀ (mul_pos hpU hKpos)]
    calc
      (1 : ℝ) = (1 / (K : ℝ)) * K := by field_simp
      _ ≤ (pU * (quantilePartition μ₀ a b K (k + 1) - quantilePartition μ₀ a b K k)) * K :=
        mul_le_mul_of_nonneg_right hbounds.2 hKpos.le
      _ = (quantilePartition μ₀ a b K (k + 1) - quantilePartition μ₀ a b K k) *
          (pU * K) := by ring
  · rw [le_div_iff₀ (mul_pos hpL hKpos)]
    calc
      (quantilePartition μ₀ a b K (k + 1) - quantilePartition μ₀ a b K k) * (pL * K)
        = (pL * (quantilePartition μ₀ a b K (k + 1) -
            quantilePartition μ₀ a b K k)) * K := by ring
      _ ≤ (1 / (K : ℝ)) * K := mul_le_mul_of_nonneg_right hbounds.1 hKpos.le
      _ = 1 := by field_simp

/-- The `k`-th cell `Ω_k` of an interval partition `χ`: half-open `[χ k, χ (k + 1))` for
`k + 1 < K`, and closed `[χ (K - 1), χ K]` on the final cell. -/
def partitionCell (χ : ℕ → ℝ) (K : ℕ) (k : Fin K) : Set ℝ :=
  if (k : ℕ) + 1 = K then Set.Icc (χ k) (χ (k + 1)) else Set.Ico (χ k) (χ (k + 1))

/-- Unfolding lemma for `partitionCell`. -/
lemma partitionCell_def (χ : ℕ → ℝ) (K : ℕ) (k : Fin K) :
    partitionCell χ K k =
      if (k : ℕ) + 1 = K then Set.Icc (χ k) (χ (k + 1)) else Set.Ico (χ k) (χ (k + 1)) := rfl

/-- Every `partitionCell` is measurable. -/
lemma measurableSet_partitionCell (χ : ℕ → ℝ) (K : ℕ) (k : Fin K) :
    MeasurableSet (partitionCell χ K k) := by
  rw [partitionCell_def]
  split_ifs
  · exact measurableSet_Icc
  · exact measurableSet_Ico

/-- Every `partitionCell χ K k` is contained in `[χ k, χ (k + 1)]`. -/
lemma partitionCell_subset_Icc_step (χ : ℕ → ℝ) (K : ℕ) (k : Fin K) :
    partitionCell χ K k ⊆ Set.Icc (χ k) (χ (k + 1)) := by
  rw [partitionCell_def]
  split_ifs
  · exact Subset.rfl
  · exact Set.Ico_subset_Icc_self

/-- Every `partitionCell χ K k` contains `[χ k, χ (k + 1))`. -/
lemma Ico_subset_partitionCell (χ : ℕ → ℝ) (K : ℕ) (k : Fin K) :
    Set.Ico (χ k) (χ (k + 1)) ⊆ partitionCell χ K k := by
  rw [partitionCell_def]
  split_ifs
  · exact Set.Ico_subset_Icc_self
  · exact Subset.rfl

/-- For a monotone sequence `χ` on `{0, ..., K}`, every `partitionCell` lies in `[χ 0, χ K]`. -/
lemma partitionCell_subset_Icc {χ : ℕ → ℝ} {K : ℕ} (hχ : MonotoneOn χ (Set.Iic K)) (k : Fin K) :
    partitionCell χ K k ⊆ Set.Icc (χ 0) (χ K) := by
  intro x hx
  have hstep := partitionCell_subset_Icc_step χ K k hx
  exact ⟨(hχ (Nat.zero_le K) k.isLt.le (Nat.zero_le _)).trans hstep.1,
    hstep.2.trans (hχ (Nat.succ_le_of_lt k.isLt) (Set.mem_Iic.mpr le_rfl)
      (Nat.succ_le_of_lt k.isLt))⟩

/-- Distinct `partitionCell`s of a monotone partition are pairwise disjoint. -/
lemma pairwise_disjoint_partitionCell {χ : ℕ → ℝ} {K : ℕ} (hχ : MonotoneOn χ (Set.Iic K)) :
    Pairwise fun i j ↦ Disjoint (partitionCell χ K i) (partitionCell χ K j) := by
  intro i j hij
  wlog hij_lt : i < j
  · exact (this hχ hij.symm (lt_of_le_of_ne (not_lt.mp hij_lt) hij.symm)).symm
  refine Set.disjoint_left.mpr fun x hxi hxj ↦ ?_
  have hi_ne : (i : ℕ) + 1 ≠ K := Nat.ne_of_lt (lt_of_le_of_lt hij_lt j.isLt)
  simp only [partitionCell_def, hi_ne, ↓reduceIte] at hxi
  have hxj' := partitionCell_subset_Icc_step χ K j hxj
  have hmono : χ ((i : ℕ) + 1) ≤ χ j := hχ (Nat.succ_le_of_lt i.isLt) j.isLt.le hij_lt
  linarith [hxi.2, hxj'.1]

/-- For `1 ≤ K` and a monotone sequence `χ` on `{0, ..., K}`, every `x ∈ [χ 0, χ K]` belongs
to `partitionCell χ K r` for some `r : Fin K`. -/
lemma mem_partitionCell_iff_exists {χ : ℕ → ℝ} {K : ℕ} (hK : 1 ≤ K)
    (hχ : MonotoneOn χ (Set.Iic K)) (x : ℝ) :
    x ∈ Set.Icc (χ 0) (χ K) ↔ ∃ r : Fin K, x ∈ partitionCell χ K r := by
  refine ⟨fun hx ↦ ?_, fun ⟨r, hr⟩ ↦ partitionCell_subset_Icc hχ r hr⟩
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · refine ⟨⟨K - 1, Nat.sub_lt hK zero_lt_one⟩, ?_⟩
    simp only [partitionCell_def, Nat.sub_add_cancel hK, ↓reduceIte, Set.mem_Icc, le_rfl,
      and_true]
    exact hχ (Nat.sub_le K 1) (Set.mem_Iic.mpr le_rfl) (Nat.sub_le K 1)
  · let s : Finset (Fin K) := Finset.univ.filter (fun k : Fin K ↦ x < χ ((k : ℕ) + 1))
    have hs_ne : s.Nonempty := by
      refine ⟨⟨K - 1, Nat.sub_lt hK zero_lt_one⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      simpa [Nat.sub_add_cancel hK] using hlt
    let r : Fin K := s.min' hs_ne
    have hr_lt : x < χ ((r : ℕ) + 1) := (Finset.mem_filter.mp (Finset.min'_mem s hs_ne)).2
    have hr_le : χ r ≤ x := by
      rcases Nat.eq_zero_or_pos (r : ℕ) with hr0 | hr0
      · simpa [hr0] using hx.1
      · have hr' : (⟨(r : ℕ) - 1, lt_of_le_of_lt (Nat.sub_le _ _) r.isLt⟩ : Fin K) < r :=
          Nat.sub_lt hr0 zero_lt_one
        have hnot : ¬ (⟨(r : ℕ) - 1, lt_of_le_of_lt (Nat.sub_le _ _) r.isLt⟩ : Fin K) ∈ s :=
          fun hm ↦ not_lt_of_ge (Finset.min'_le s _ hm) hr'
        simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, not_lt,
          Nat.sub_add_cancel hr0] at hnot
        exact hnot
    exact ⟨r, Ico_subset_partitionCell χ K r ⟨hr_le, hr_lt⟩⟩

/-- Every `partitionCell` of the quantile partition has probability `1 / K`. -/
lemma measureReal_partitionCell {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    [NullSingletonClass μ₀] {a b : ℝ} (hcompl : μ₀ (Set.Icc a b)ᶜ = 0) {K : ℕ} (hK : 1 ≤ K)
    (k : Fin K) :
    μ₀.real (partitionCell (quantilePartition μ₀ a b K) K k) = 1 / (K : ℝ) := by
  rw [partitionCell_def]
  split_ifs
  · exact measureReal_Icc_quantilePartition hcompl hK k.isLt
  · exact measureReal_Ico_quantilePartition hcompl hK k.isLt

end QuantilePartition

section BumpBasis

/-- The 1D sigmoid bump basis function `ℓ_k(x)` for a partition `χ` of `K` cells with scale
parameter `γ`. For `K ≤ 1` it is identically `1`; otherwise `ℓ_0(x) = 1 - σ((x - χ 1)/γ)`,
`ℓ_{K-1}(x) = σ((x - χ (K-1))/γ)`, and `ℓ_k(x) = σ((x - χ k)/γ) - σ((x - χ (k+1))/γ)`. -/
def bumpBasis (χ : ℕ → ℝ) (γ : ℝ) (K : ℕ) (k : Fin K) (x : ℝ) : ℝ :=
  if K ≤ 1 then 1 else
  if (k : ℕ) = 0 then 1 - Real.sigmoid ((x - χ 1) / γ)
  else if (k : ℕ) + 1 = K then Real.sigmoid ((x - χ (K - 1)) / γ)
  else Real.sigmoid ((x - χ k) / γ) - Real.sigmoid ((x - χ (k + 1)) / γ)

/-- Unfolding lemma for `bumpBasis`. -/
lemma bumpBasis_def (χ : ℕ → ℝ) (γ : ℝ) (K : ℕ) (k : Fin K) :
    bumpBasis χ γ K k = fun x ↦
      if K ≤ 1 then 1 else
      if (k : ℕ) = 0 then 1 - Real.sigmoid ((x - χ 1) / γ)
      else if (k : ℕ) + 1 = K then Real.sigmoid ((x - χ (K - 1)) / γ)
      else Real.sigmoid ((x - χ k) / γ) - Real.sigmoid ((x - χ (k + 1)) / γ) := rfl

/-- Evaluation of `bumpBasis` when `K ≤ 1`. -/
lemma bumpBasis_of_le_one (χ : ℕ → ℝ) (γ : ℝ) {K : ℕ} (hK : K ≤ 1) (k : Fin K) (x : ℝ) :
    bumpBasis χ γ K k x = 1 := by
  simp [bumpBasis, hK]

/-- Evaluation of `bumpBasis` at the first index `k = 0` when `2 ≤ K`. -/
lemma bumpBasis_zero (χ : ℕ → ℝ) (γ : ℝ) {K : ℕ} (hK : 2 ≤ K) {k : Fin K}
    (hk : (k : ℕ) = 0) (x : ℝ) :
    bumpBasis χ γ K k x = 1 - Real.sigmoid ((x - χ 1) / γ) := by
  have hK1 : ¬ K ≤ 1 := by omega
  simp [bumpBasis, hK1, hk]

/-- Evaluation of `bumpBasis` at the last index `k + 1 = K` when `2 ≤ K`. -/
lemma bumpBasis_last (χ : ℕ → ℝ) (γ : ℝ) {K : ℕ} (hK : 2 ≤ K) {k : Fin K}
    (hk : (k : ℕ) + 1 = K) (x : ℝ) :
    bumpBasis χ γ K k x = Real.sigmoid ((x - χ (K - 1)) / γ) := by
  have hK1 : ¬ K ≤ 1 := by omega
  have hk0 : (k : ℕ) ≠ 0 := by omega
  simp [bumpBasis, hK1, hk0, hk]

/-- Evaluation of `bumpBasis` at an interior index `0 < k` and `k + 1 < K`. -/
lemma bumpBasis_mid (χ : ℕ → ℝ) (γ : ℝ) {K : ℕ} {k : Fin K} (hk0 : 0 < (k : ℕ))
    (hk1 : (k : ℕ) + 1 < K) (x : ℝ) :
    bumpBasis χ γ K k x =
      Real.sigmoid ((x - χ k) / γ) - Real.sigmoid ((x - χ (k + 1)) / γ) := by
  have hK1 : ¬ K ≤ 1 := by omega
  have hk0' : (k : ℕ) ≠ 0 := hk0.ne'
  have hk1' : (k : ℕ) + 1 ≠ K := hk1.ne
  simp [bumpBasis, hK1, hk0', hk1']

/-- Each `bumpBasis` function is continuous on `ℝ`. -/
lemma continuous_bumpBasis (χ : ℕ → ℝ) (γ : ℝ) (K : ℕ) (k : Fin K) :
    Continuous (bumpBasis χ γ K k) := by
  rw [bumpBasis_def]
  split_ifs
  · exact continuous_const
  · exact continuous_const.sub
      (continuous_sigmoid.comp ((continuous_id.sub continuous_const).div_const γ))
  · exact continuous_sigmoid.comp ((continuous_id.sub continuous_const).div_const γ)
  · exact (continuous_sigmoid.comp ((continuous_id.sub continuous_const).div_const γ)).sub
      (continuous_sigmoid.comp ((continuous_id.sub continuous_const).div_const γ))

/-- Each `bumpBasis` function is measurable. -/
lemma measurable_bumpBasis (χ : ℕ → ℝ) (γ : ℝ) (K : ℕ) (k : Fin K) :
    Measurable (bumpBasis χ γ K k) :=
  (continuous_bumpBasis χ γ K k).measurable

/-- For `0 < γ` and a monotone partition `χ`, `bumpBasis χ γ K k x ≥ 0`. -/
lemma bumpBasis_nonneg {χ : ℕ → ℝ} {γ : ℝ} {K : ℕ} (hγ : 0 < γ)
    (hχ : MonotoneOn χ (Set.Iic K)) (k : Fin K) (x : ℝ) :
    0 ≤ bumpBasis χ γ K k x := by
  rw [bumpBasis_def]
  split_ifs
  · exact zero_le_one
  · exact sub_nonneg.mpr (Real.sigmoid_le_one _)
  · exact Real.sigmoid_nonneg _
  · refine sub_nonneg.mpr (Real.sigmoid_monotone ?_)
    refine div_le_div_of_nonneg_right ?_ hγ.le
    exact sub_le_sub_left (hχ k.isLt.le (Nat.succ_le_of_lt k.isLt) (Nat.le_succ _)) x

/-- For `0 < γ` and a strictly monotone partition `χ`, `bumpBasis χ γ K k x > 0`. -/
lemma bumpBasis_pos {χ : ℕ → ℝ} {γ : ℝ} {K : ℕ} (hγ : 0 < γ)
    (hχ : StrictMonoOn χ (Set.Iic K)) (k : Fin K) (x : ℝ) :
    0 < bumpBasis χ γ K k x := by
  rw [bumpBasis_def]
  split_ifs
  · exact zero_lt_one
  · exact sub_pos.mpr (Real.sigmoid_lt_one _)
  · exact Real.sigmoid_pos _
  · refine sub_pos.mpr (Real.sigmoid_strictMono ?_)
    refine div_lt_div_of_pos_right ?_ hγ
    exact sub_lt_sub_left (hχ k.isLt.le (Nat.succ_le_of_lt k.isLt) (Nat.lt_succ_self _)) x

/-- Every `bumpBasis` function is bounded above by `1`. -/
lemma bumpBasis_le_one (χ : ℕ → ℝ) (γ : ℝ) (K : ℕ) (k : Fin K) (x : ℝ) :
    bumpBasis χ γ K k x ≤ 1 := by
  rw [bumpBasis_def]
  split_ifs
  · exact le_rfl
  · linarith [Real.sigmoid_nonneg ((x - χ 1) / γ)]
  · exact Real.sigmoid_le_one _
  · linarith [Real.sigmoid_le_one ((x - χ k) / γ), Real.sigmoid_nonneg ((x - χ (k + 1)) / γ)]

/-- Every `bumpBasis` function satisfies `|bumpBasis χ γ K k x| ≤ 1`. -/
lemma abs_bumpBasis_le_one (χ : ℕ → ℝ) (γ : ℝ) (K : ℕ) (k : Fin K) (x : ℝ) :
    |bumpBasis χ γ K k x| ≤ 1 := by
  rw [abs_le]
  refine ⟨?_, bumpBasis_le_one χ γ K k x⟩
  rw [bumpBasis_def]
  split_ifs
  · linarith
  · linarith [Real.sigmoid_le_one ((x - χ 1) / γ)]
  · linarith [Real.sigmoid_nonneg ((x - χ (K - 1)) / γ)]
  · linarith [Real.sigmoid_nonneg ((x - χ k) / γ), Real.sigmoid_le_one ((x - χ (k + 1)) / γ)]

/-- Each `bumpBasis` function is integrable against any finite measure. -/
lemma integrable_bumpBasis (μ₀ : Measure ℝ) [IsFiniteMeasure μ₀] (χ : ℕ → ℝ) (γ : ℝ) (K : ℕ)
    (k : Fin K) :
    Integrable (bumpBasis χ γ K k) μ₀ :=
  Integrable.of_bound (measurable_bumpBasis χ γ K k).aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact abs_bumpBasis_le_one χ γ K k x)

/-- For `1 ≤ K`, the bump basis forms a partition of unity:
`∑ k : Fin K, bumpBasis χ γ K k x = 1`. -/
lemma sum_bumpBasis_eq_one (χ : ℕ → ℝ) (γ : ℝ) {K : ℕ} (hK : 1 ≤ K) (x : ℝ) :
    ∑ k : Fin K, bumpBasis χ γ K k x = 1 := by
  rcases eq_or_lt_of_le hK with rfl | hK2
  · simp [bumpBasis_of_le_one χ γ le_rfl]
  let F : ℕ → ℝ := fun k ↦
    if k = 0 then 1 else if K ≤ k then 0 else Real.sigmoid ((x - χ k) / γ)
  have hK0 : K ≠ 0 := Nat.ne_of_gt hK
  have hterm : ∀ k : Fin K, bumpBasis χ γ K k x = F k - F (k + 1) := fun k ↦ by
    rcases Nat.eq_zero_or_pos (k : ℕ) with hk0 | hk0
    · rw [bumpBasis_zero χ γ hK2 hk0 x]
      have h1 : ¬ K ≤ 1 := by omega
      simp [F, hk0, h1]
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt k.isLt) with hk1 | hk1
      · rw [bumpBasis_last χ γ hK2 hk1 x]
        have hk_eq : (k : ℕ) = K - 1 := by omega
        have hKm : K - 1 ≠ 0 := by omega
        have hKle : ¬ K ≤ K - 1 := by omega
        simp [F, hKm, hKle, hk_eq, Nat.sub_add_cancel (le_of_lt hK2), hK0]
      · rw [bumpBasis_mid χ γ hk0 hk1 x]
        have hnot₁ : ¬ K ≤ (k : ℕ) := not_le.mpr k.isLt
        have hnot₂ : ¬ K ≤ (k : ℕ) + 1 := not_le.mpr hk1
        simp [F, hk0.ne', hnot₁, hnot₂]
  simp_rw [hterm, Fin.sum_univ_eq_sum_range (fun k ↦ F k - F (k + 1)) K,
    Finset.sum_range_sub' F K]
  simp [F, hK0]

/-- Upper bound for `bumpBasis` by a left sigmoid tail when `2 ≤ K` and `0 < k`. -/
lemma bumpBasis_le_sigmoid_of_pos_index (χ : ℕ → ℝ) (γ : ℝ) {K : ℕ} (hK : 2 ≤ K) {k : Fin K}
    (hk0 : 0 < (k : ℕ)) (x : ℝ) :
    bumpBasis χ γ K k x ≤ Real.sigmoid ((x - χ k) / γ) := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt k.isLt) with hk1 | hk1
  · rw [bumpBasis_last χ γ hK hk1 x, show K - 1 = (k : ℕ) by omega]
  · rw [bumpBasis_mid χ γ hk0 hk1 x]
    linarith [Real.sigmoid_nonneg ((x - χ (k + 1)) / γ)]

/-- Upper bound for `bumpBasis` by a right sigmoid tail when `2 ≤ K` and `k + 1 < K`. -/
lemma bumpBasis_le_one_sub_sigmoid_of_lt (χ : ℕ → ℝ) (γ : ℝ) {K : ℕ} (hK : 2 ≤ K) {k : Fin K}
    (hk1 : (k : ℕ) + 1 < K) (x : ℝ) :
    bumpBasis χ γ K k x ≤ 1 - Real.sigmoid ((x - χ (k + 1)) / γ) := by
  rcases Nat.eq_zero_or_pos (k : ℕ) with hk0 | hk0
  · rw [bumpBasis_zero χ γ hK hk0 x, hk0, zero_add]
  · rw [bumpBasis_mid χ γ hk0 hk1 x]
    linarith [Real.sigmoid_le_one ((x - χ k) / γ)]

/-- Elementary exponential bound on the logistic sigmoid: `σ(u) ≤ exp(u)`. -/
lemma sigmoid_le_exp (u : ℝ) : Real.sigmoid u ≤ Real.exp u := by
  rw [Real.sigmoid_def]
  calc
    (1 + Real.exp (-u))⁻¹ ≤ (Real.exp (-u))⁻¹ :=
      inv_anti₀ (Real.exp_pos (-u)) (le_add_of_nonneg_left zero_le_one)
    _ = Real.exp u := by rw [Real.exp_neg, inv_inv]

/-- Exponential tail bound for `1 - σ(u)`. -/
lemma one_sub_sigmoid_le_exp_neg (u : ℝ) : 1 - Real.sigmoid u ≤ Real.exp (-u) := by
  rw [← Real.sigmoid_neg]
  exact sigmoid_le_exp (-u)

private lemma exp_neg_div_hasDerivAt (c : ℝ) {γ : ℝ} (hγ : 0 < γ) (x : ℝ) :
    HasDerivAt (fun t ↦ -γ * Real.exp (-(t - c) / γ)) (Real.exp (-(x - c) / γ)) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ -(t - c) / γ) (-1 / γ) x :=
    ((hasDerivAt_id x).sub_const c).neg.div_const γ
  have hexp := hlin.exp.const_mul (-γ)
  have hsimp : -γ * (Real.exp (-(x - c) / γ) * (-1 / γ)) = Real.exp (-(x - c) / γ) := by
    have hγne : γ ≠ 0 := hγ.ne'
    field_simp
  rwa [hsimp] at hexp

private lemma exp_neg_div_tendsto (c : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun x ↦ -γ * Real.exp (-(x - c) / γ)) atTop (𝓝 0) := by
  have harg : Tendsto (fun x : ℝ ↦ -(x - c) / γ) atTop atBot := by
    have hmul : Tendsto (fun x : ℝ ↦ (-γ⁻¹) * x) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr (inv_pos.mpr hγ))
    have heq : (fun x : ℝ ↦ -(x - c) / γ) = fun x ↦ (-γ⁻¹) * x + c / γ := by
      ext x; ring
    rw [heq]
    exact hmul.atBot_add tendsto_const_nhds
  simpa using (tendsto_exp_atBot.comp harg).const_mul (-γ)

/-- Integrability of `exp (-(x - c) / γ)` on `[c, ∞)` for `0 < γ`. -/
lemma integrableOn_exp_neg_div_Ici {c γ : ℝ} (hγ : 0 < γ) :
    IntegrableOn (fun x ↦ Real.exp (-(x - c) / γ)) (Set.Ici c) volume := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  exact integrableOn_Ioi_deriv_of_nonneg' (fun x _ ↦ exp_neg_div_hasDerivAt c hγ x)
    (fun x _ ↦ (Real.exp_pos _).le) (exp_neg_div_tendsto c hγ)

/-- Exact integral `∫ x in [c, ∞), exp (-(x - c) / γ) = γ` for `0 < γ`. -/
lemma integral_exp_neg_div_Ici {c γ : ℝ} (hγ : 0 < γ) :
    ∫ x in Set.Ici c, Real.exp (-(x - c) / γ) = γ := by
  rw [integral_Ici_eq_integral_Ioi']
  · have hval := integral_Ioi_of_hasDerivAt_of_nonneg' (a := c)
      (fun x _ ↦ exp_neg_div_hasDerivAt c hγ x)
      (fun x _ ↦ (Real.exp_pos _).le) (exp_neg_div_tendsto c hγ)
    simpa using hval
  · simp

/-- Integrability of `1 - σ((x - c) / γ)` on `[c, ∞)` with respect to Lebesgue measure. -/
lemma integrableOn_one_sub_sigmoid_Ici {c γ : ℝ} (hγ : 0 < γ) :
    IntegrableOn (fun x ↦ 1 - Real.sigmoid ((x - c) / γ)) (Set.Ici c) volume := by
  have hcont : Continuous fun x : ℝ ↦ 1 - Real.sigmoid ((x - c) / γ) :=
    continuous_const.sub
      (continuous_sigmoid.comp ((continuous_id.sub continuous_const).div_const γ))
  refine (integrableOn_exp_neg_div_Ici hγ).mono' hcont.aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (sub_nonneg.mpr (Real.sigmoid_le_one _))]
  have hle := one_sub_sigmoid_le_exp_neg ((x - c) / γ)
  rwa [← neg_div] at hle

/-- Tail integral bound `∫ x in [c, ∞), (1 - σ((x - c) / γ)) ≤ γ`. -/
lemma integral_one_sub_sigmoid_Ici_le {c γ : ℝ} (hγ : 0 < γ) :
    ∫ x in Set.Ici c, (1 - Real.sigmoid ((x - c) / γ)) ≤ γ := by
  calc
    ∫ x in Set.Ici c, (1 - Real.sigmoid ((x - c) / γ))
      ≤ ∫ x in Set.Ici c, Real.exp (-(x - c) / γ) := by
        refine integral_mono (integrableOn_one_sub_sigmoid_Ici hγ)
          (integrableOn_exp_neg_div_Ici hγ) fun x ↦ ?_
        have hle := one_sub_sigmoid_le_exp_neg ((x - c) / γ)
        rwa [← neg_div] at hle
    _ = γ := integral_exp_neg_div_Ici hγ

/-- Integrability of `σ((x - c) / γ)` on `(-∞, c]` with respect to Lebesgue measure. -/
lemma integrableOn_sigmoid_Iic {c γ : ℝ} (hγ : 0 < γ) :
    IntegrableOn (fun x ↦ Real.sigmoid ((x - c) / γ)) (Set.Iic c) volume := by
  have hmp : MeasurePreserving Neg.neg (volume : Measure ℝ) volume :=
    Measure.measurePreserving_neg volume
  have hemb : MeasurableEmbedding (Neg.neg : ℝ → ℝ) := (Homeomorph.neg ℝ).measurableEmbedding
  have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Iic c = Set.Ici (-c) := by ext x; simp
  have hcomp : (fun x ↦ Real.sigmoid ((x - c) / γ)) ∘ (Neg.neg : ℝ → ℝ) =
      fun x ↦ 1 - Real.sigmoid ((x - (-c)) / γ) := by
    ext x; simp only [Function.comp_apply, ← Real.sigmoid_neg]; congr 1; ring
  rw [← hmp.integrableOn_comp_preimage hemb, hpre, hcomp]
  exact integrableOn_one_sub_sigmoid_Ici hγ

/-- Tail integral bound `∫ x in (-∞, c], σ((x - c) / γ) ≤ γ`. -/
lemma integral_sigmoid_Iic_le {c γ : ℝ} (hγ : 0 < γ) :
    ∫ x in Set.Iic c, Real.sigmoid ((x - c) / γ) ≤ γ := by
  have hmp : MeasurePreserving Neg.neg (volume : Measure ℝ) volume :=
    Measure.measurePreserving_neg volume
  have hemb : MeasurableEmbedding (Neg.neg : ℝ → ℝ) := (Homeomorph.neg ℝ).measurableEmbedding
  have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Iic c = Set.Ici (-c) := by ext x; simp
  have h_eq : ∫ x in Set.Iic c, Real.sigmoid ((x - c) / γ) =
      ∫ x in Set.Ici (-c), (1 - Real.sigmoid ((x - (-c)) / γ)) := by
    rw [← hmp.setIntegral_preimage_emb hemb _ (Set.Iic c), hpre]
    refine setIntegral_congr_fun measurableSet_Ici fun x _ ↦ ?_
    rw [← Real.sigmoid_neg]; congr 1; ring
  rw [h_eq]
  exact integral_one_sub_sigmoid_Ici_le hγ

/-- Tail integral bound against `μ₀`: `∫ x in (-∞, c], σ((x - c) / γ) ∂μ₀ ≤ pU * γ`. -/
lemma setIntegral_sigmoid_Iic_le {μ₀ : Measure ℝ} {a b pL pU : ℝ} {ρ : ℝ → ℝ}
    (hμ : μ₀ = (volume.restrict (Set.Icc a b)).withDensity (fun x ↦ ENNReal.ofReal (ρ x)))
    (hab : a ≤ b) (hpL : 0 ≤ pL) (hρm : AEMeasurable ρ (volume.restrict (Set.Icc a b)))
    (hρb : ∀ x ∈ Set.Icc a b, pL ≤ ρ x ∧ ρ x ≤ pU) {c γ : ℝ} (hγ : 0 < γ) :
    ∫ x in Set.Iic c, Real.sigmoid ((x - c) / γ) ∂μ₀ ≤ pU * γ := by
  have hpU : 0 ≤ pU := hpL.trans ((hρb a ⟨le_rfl, hab⟩).1.trans (hρb a ⟨le_rfl, hab⟩).2)
  have h1 := setIntegral_le_mul_setIntegral_volume_of_withDensity_Icc hμ hab hpL hρm hρb
    (s := Set.Iic c) measurableSet_Iic (g := fun x ↦ Real.sigmoid ((x - c) / γ))
    (fun _ ↦ Real.sigmoid_nonneg _) (integrableOn_sigmoid_Iic hγ)
  exact h1.trans (mul_le_mul_of_nonneg_left (integral_sigmoid_Iic_le hγ) hpU)

/-- Tail integral bound against `μ₀`: `∫ x in [c, ∞), (1 - σ((x - c) / γ)) ∂μ₀ ≤ pU * γ`. -/
lemma setIntegral_one_sub_sigmoid_Ici_le {μ₀ : Measure ℝ} {a b pL pU : ℝ} {ρ : ℝ → ℝ}
    (hμ : μ₀ = (volume.restrict (Set.Icc a b)).withDensity (fun x ↦ ENNReal.ofReal (ρ x)))
    (hab : a ≤ b) (hpL : 0 ≤ pL) (hρm : AEMeasurable ρ (volume.restrict (Set.Icc a b)))
    (hρb : ∀ x ∈ Set.Icc a b, pL ≤ ρ x ∧ ρ x ≤ pU) {c γ : ℝ} (hγ : 0 < γ) :
    ∫ x in Set.Ici c, (1 - Real.sigmoid ((x - c) / γ)) ∂μ₀ ≤ pU * γ := by
  have hpU : 0 ≤ pU := hpL.trans ((hρb a ⟨le_rfl, hab⟩).1.trans (hρb a ⟨le_rfl, hab⟩).2)
  have h1 := setIntegral_le_mul_setIntegral_volume_of_withDensity_Icc hμ hab hpL hρm hρb
    (s := Set.Ici c) measurableSet_Ici (g := fun x ↦ 1 - Real.sigmoid ((x - c) / γ))
    (fun _ ↦ sub_nonneg.mpr (Real.sigmoid_le_one _))
    (integrableOn_one_sub_sigmoid_Ici hγ)
  exact h1.trans (mul_le_mul_of_nonneg_left (integral_one_sub_sigmoid_Ici_le hγ) hpU)

end BumpBasis

section LemmaEcUpp

/-- Explicit lower-bound constant `C₀ = (pL / (2 * pU)) * (2 * σ(1 / (4 * pU)) - 1)` for Lemma
A.1 (`lemma_ec_upp`), independent of `K` and `k`. -/
def ecLowerConst (pL pU : ℝ) : ℝ :=
  (pL / (2 * pU)) * (2 * Real.sigmoid (1 / (4 * pU)) - 1)

/-- Unfolding lemma for `ecLowerConst`. -/
lemma ecLowerConst_def (pL pU : ℝ) :
    ecLowerConst pL pU = (pL / (2 * pU)) * (2 * Real.sigmoid (1 / (4 * pU)) - 1) := rfl

/-- Positivity of `ecLowerConst pL pU` whenever `0 < pL` and `0 < pU`. -/
lemma ecLowerConst_pos {pL pU : ℝ} (hpL : 0 < pL) (hpU : 0 < pU) :
    0 < ecLowerConst pL pU := by
  rw [ecLowerConst_def]
  have h1 : 0 < pL / (2 * pU) := div_pos hpL (by positivity)
  have hs : (2 : ℝ)⁻¹ < Real.sigmoid (1 / (4 * pU)) := by
    rw [← Real.sigmoid_zero]
    exact Real.sigmoid_strictMono (div_pos one_pos (by positivity))
  have h2 : 0 < 2 * Real.sigmoid (1 / (4 * pU)) - 1 := by linarith
  exact mul_pos h1 h2

private lemma setIntegral_union_le_of_nonneg {μ : Measure ℝ} {f : ℝ → ℝ}
    (hf : Integrable f μ) (hf_nn : ∀ x, 0 ≤ f x) {s t : Set ℝ}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    ∫ x in s ∪ t, f x ∂μ ≤ ∫ x in s, f x ∂μ + ∫ x in t, f x ∂μ := by
  rw [← Set.union_sdiff_self, setIntegral_union disjoint_sdiff_self_right (ht.diff hs)
    hf.integrableOn hf.integrableOn]
  exact add_le_add le_rfl
    (setIntegral_mono_set hf.integrableOn (ae_of_all _ hf_nn) Set.sdiff_subset.eventuallySubset)

private lemma setIntegral_Iio_bumpBasis_le {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    {a b pL pU : ℝ} {ρ : ℝ → ℝ}
    (hμ : μ₀ = (volume.restrict (Set.Icc a b)).withDensity (fun x ↦ ENNReal.ofReal (ρ x)))
    (hab : a < b) (hpL : 0 < pL) (hρm : AEMeasurable ρ (volume.restrict (Set.Icc a b)))
    (hρb : ∀ x ∈ Set.Icc a b, pL ≤ ρ x ∧ ρ x ≤ pU) {K : ℕ} (hK : 2 ≤ K) (k : Fin K) :
    let χ := quantilePartition μ₀ a b K
    let γ := (K : ℝ)⁻¹ ^ 3
    ∫ x in Set.Iio (χ k), bumpBasis χ γ K k x ∂μ₀ ≤ pU * γ := by
  intro χ γ
  have hcompl : μ₀ (Set.Icc a b)ᶜ = 0 := measure_compl_Icc_eq_zero hμ
  have hpU : 0 < pU :=
    hpL.trans_le ((hρb a ⟨le_rfl, hab.le⟩).1.trans (hρb a ⟨le_rfl, hab.le⟩).2)
  have hγ : 0 < γ := pow_pos (inv_pos.mpr (Nat.cast_pos.mpr (by omega))) 3
  have hint_bb : Integrable (bumpBasis χ γ K k) μ₀ := integrable_bumpBasis μ₀ χ γ K k
  have hsig_int : Integrable (fun x ↦ Real.sigmoid ((x - χ k) / γ)) μ₀ :=
    Integrable.of_bound
      (continuous_sigmoid.comp
        ((continuous_id.sub continuous_const).div_const γ)).aestronglyMeasurable
      1 (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (Real.sigmoid_nonneg _)]
        exact Real.sigmoid_le_one _)
  rcases Nat.eq_or_lt_of_le (Nat.zero_le (k : ℕ)) with hk0 | hk0
  · have hχeq : χ k = a := by dsimp [χ]; rw [← hk0, quantilePartition_zero]
    have hIio : μ₀ (Set.Iio (χ k)) = 0 := by
      rw [hχeq]
      exact measure_mono_null (t := (Set.Icc a b)ᶜ)
        (fun _ hx hmem ↦ (not_le.mpr hx) hmem.1) hcompl
    rw [setIntegral_measure_zero _ hIio]
    exact mul_nonneg hpU.le hγ.le
  · calc
      ∫ x in Set.Iio (χ k), bumpBasis χ γ K k x ∂μ₀
        ≤ ∫ x in Set.Iio (χ k), Real.sigmoid ((x - χ k) / γ) ∂μ₀ :=
          setIntegral_mono_on hint_bb.integrableOn hsig_int.integrableOn measurableSet_Iio
            fun x _ ↦ bumpBasis_le_sigmoid_of_pos_index χ γ hK hk0 x
      _ ≤ ∫ x in Set.Iic (χ k), Real.sigmoid ((x - χ k) / γ) ∂μ₀ :=
          setIntegral_mono_set hsig_int.integrableOn
            (ae_of_all _ fun _ ↦ Real.sigmoid_nonneg _) Set.Iio_subset_Iic_self.eventuallySubset
      _ ≤ pU * γ := setIntegral_sigmoid_Iic_le hμ hab.le hpL.le hρm hρb hγ

/-- First part of Lemma A.1 (`\label{lemma_ec_upp}`): for all `1 ≤ K` and `k : Fin K`, the
exterior integral of `bumpBasis` off `partitionCell` is at most `2 * pU / K ^ 2`. -/
lemma lemma_ec_upp_out {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀] {a b pL pU : ℝ} {ρ : ℝ → ℝ}
    (hμ : μ₀ = (volume.restrict (Set.Icc a b)).withDensity (fun x ↦ ENNReal.ofReal (ρ x)))
    (hab : a < b) (hpL : 0 < pL) (hρm : AEMeasurable ρ (volume.restrict (Set.Icc a b)))
    (hρb : ∀ x ∈ Set.Icc a b, pL ≤ ρ x ∧ ρ x ≤ pU) {K : ℕ} (hK : 1 ≤ K) (k : Fin K) :
    let χ := quantilePartition μ₀ a b K
    let γ := (K : ℝ)⁻¹ ^ 3
    ∫ x in (partitionCell χ K k)ᶜ, bumpBasis χ γ K k x ∂μ₀ ≤ 2 * pU / (K : ℝ) ^ 2 := by
  intro χ γ
  have hns : NullSingletonClass μ₀ := nullSingletonClass_withDensity_Icc hμ
  have hcompl : μ₀ (Set.Icc a b)ᶜ = 0 := measure_compl_Icc_eq_zero hμ
  have hpU : 0 < pU :=
    hpL.trans_le ((hρb a ⟨le_rfl, hab.le⟩).1.trans (hρb a ⟨le_rfl, hab.le⟩).2)
  have hγ : 0 < γ := pow_pos (inv_pos.mpr (Nat.cast_pos.mpr hK)) 3
  have hχ : MonotoneOn χ (Set.Iic K) := (strictMonoOn_quantilePartition hcompl hK).monotoneOn
  have hγ_le : γ ≤ 1 / (K : ℝ) ^ 2 := by
    dsimp [γ]
    rw [inv_pow, one_div]
    exact inv_anti₀ (pow_pos (Nat.cast_pos.mpr hK) 2)
      (by have hK1 : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr hK; nlinarith [sq_nonneg (K : ℝ)])
  have h2pU : 2 * pU * γ ≤ 2 * pU / (K : ℝ) ^ 2 := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hγ_le (by positivity)
  have hint_bb : Integrable (bumpBasis χ γ K k) μ₀ := integrable_bumpBasis μ₀ χ γ K k
  rcases eq_or_lt_of_le hK with rfl | hK2
  · have hcell : partitionCell χ 1 k = Set.Icc a b := by
      simp [partitionCell_def, χ]
    rw [hcell, setIntegral_measure_zero _ hcompl]
    positivity
  · have hleft : ∫ x in Set.Iio (χ k), bumpBasis χ γ K k x ∂μ₀ ≤ pU * γ :=
      setIntegral_Iio_bumpBasis_le hμ hab hpL hρm hρb hK2 k
    rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt k.isLt) with hk1 | hk1
    · have hkeq : (k : ℕ) + 1 = K := hk1
      have hcell : (partitionCell χ K k)ᶜ = Set.Iio (χ k) ∪ Set.Ioi (χ (k + 1)) := by
        rw [partitionCell_def, ite_eq_left_iff.mpr fun h ↦ absurd hkeq h]
        ext x
        rcases lt_or_ge x (χ k) with h | h
        · simp [h, h.not_ge]
        · simp [h]
      have hIoi : μ₀ (Set.Ioi (χ (k + 1))) = 0 := by
        have hχeq : χ ((k : ℕ) + 1) = b := by
          dsimp [χ]; rw [hkeq, quantilePartition_last μ₀ a b hK]
        rw [hχeq]
        exact measure_mono_null (t := (Set.Icc a b)ᶜ)
          (fun _ hx hmem ↦ (not_le.mpr hx) hmem.2) hcompl
      calc
        ∫ x in (partitionCell χ K k)ᶜ, bumpBasis χ γ K k x ∂μ₀
          ≤ ∫ x in Set.Iio (χ k), bumpBasis χ γ K k x ∂μ₀ +
              ∫ x in Set.Ioi (χ (k + 1)), bumpBasis χ γ K k x ∂μ₀ := by
            rw [hcell]
            exact setIntegral_union_le_of_nonneg hint_bb (bumpBasis_nonneg hγ hχ k)
              measurableSet_Iio measurableSet_Ioi
        _ = ∫ x in Set.Iio (χ k), bumpBasis χ γ K k x ∂μ₀ := by
            rw [setIntegral_measure_zero _ hIoi, add_zero]
        _ ≤ pU * γ := hleft
        _ ≤ 2 * pU * γ := by nlinarith
        _ ≤ 2 * pU / (K : ℝ) ^ 2 := h2pU
    · have hcell : (partitionCell χ K k)ᶜ = Set.Iio (χ k) ∪ Set.Ici (χ (k + 1)) := by
        rw [partitionCell_def, ite_eq_right_iff.mpr fun h ↦ absurd h hk1.ne]
        ext x
        rcases lt_or_ge x (χ k) with h | h
        · simp [h, h.not_ge]
        · simp [h]
      have h1sig_int : Integrable (fun x ↦ 1 - Real.sigmoid ((x - χ (k + 1)) / γ)) μ₀ :=
        (integrable_const 1).sub <| Integrable.of_bound
          (continuous_sigmoid.comp
            ((continuous_id.sub continuous_const).div_const γ)).aestronglyMeasurable
          1 (ae_of_all _ fun x ↦ by
            rw [Real.norm_of_nonneg (Real.sigmoid_nonneg _)]
            exact Real.sigmoid_le_one _)
      have hright : ∫ x in Set.Ici (χ (k + 1)), bumpBasis χ γ K k x ∂μ₀ ≤ pU * γ := by
        calc
          ∫ x in Set.Ici (χ (k + 1)), bumpBasis χ γ K k x ∂μ₀
            ≤ ∫ x in Set.Ici (χ (k + 1)), (1 - Real.sigmoid ((x - χ (k + 1)) / γ)) ∂μ₀ :=
              setIntegral_mono_on hint_bb.integrableOn h1sig_int.integrableOn
                measurableSet_Ici fun x _ ↦ bumpBasis_le_one_sub_sigmoid_of_lt χ γ hK2 hk1 x
          _ ≤ pU * γ := setIntegral_one_sub_sigmoid_Ici_le hμ hab.le hpL.le hρm hρb hγ
      calc
        ∫ x in (partitionCell χ K k)ᶜ, bumpBasis χ γ K k x ∂μ₀
          ≤ ∫ x in Set.Iio (χ k), bumpBasis χ γ K k x ∂μ₀ +
              ∫ x in Set.Ici (χ (k + 1)), bumpBasis χ γ K k x ∂μ₀ := by
            rw [hcell]
            exact setIntegral_union_le_of_nonneg hint_bb (bumpBasis_nonneg hγ hχ k)
              measurableSet_Iio measurableSet_Ici
        _ ≤ pU * γ + pU * γ := add_le_add hleft hright
        _ = 2 * pU * γ := by ring
        _ ≤ 2 * pU / (K : ℝ) ^ 2 := h2pU

/-- Explicit second part of Lemma A.1 (`\label{lemma_ec_upp}`): for all `1 ≤ K` and `k : Fin K`,
the interior integral of `bumpBasis` over `partitionCell` is at least `ecLowerConst pL pU / K`. -/
lemma ecLowerConst_le_setIntegral_bumpBasis {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    {a b pL pU : ℝ} {ρ : ℝ → ℝ}
    (hμ : μ₀ = (volume.restrict (Set.Icc a b)).withDensity (fun x ↦ ENNReal.ofReal (ρ x)))
    (hab : a < b) (hpL : 0 < pL) (hρm : AEMeasurable ρ (volume.restrict (Set.Icc a b)))
    (hρb : ∀ x ∈ Set.Icc a b, pL ≤ ρ x ∧ ρ x ≤ pU) {K : ℕ} (hK : 1 ≤ K) (k : Fin K) :
    let χ := quantilePartition μ₀ a b K
    let γ := (K : ℝ)⁻¹ ^ 3
    ecLowerConst pL pU / (K : ℝ) ≤
      ∫ x in partitionCell χ K k, bumpBasis χ γ K k x ∂μ₀ := by
  intro χ γ
  have hns : NullSingletonClass μ₀ := nullSingletonClass_withDensity_Icc hμ
  have hcompl : μ₀ (Set.Icc a b)ᶜ = 0 := measure_compl_Icc_eq_zero hμ
  have hpU : 0 < pU :=
    hpL.trans_le ((hρb a ⟨le_rfl, hab.le⟩).1.trans (hρb a ⟨le_rfl, hab.le⟩).2)
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hγ : 0 < γ := pow_pos (inv_pos.mpr hKpos) 3
  have hχ : MonotoneOn χ (Set.Iic K) := (strictMonoOn_quantilePartition hcompl hK).monotoneOn
  let L : ℝ := χ (k + 1) - χ k
  have hL : 1 / (pU * (K : ℝ)) ≤ L :=
    (quantilePartition_step_bounds hμ hab hpL hρm hρb hK k.isLt).1
  let u : ℝ := χ k + L / 4
  let v : ℝ := χ (k + 1) - L / 4
  have hLpos : 0 < L := lt_of_lt_of_le (div_pos one_pos (mul_pos hpU hKpos)) hL
  have huv : u ≤ v := by dsimp [u, v, L]; linarith
  have hsub_cell : Set.Icc u v ⊆ partitionCell χ K k := fun x hx ↦
    Ico_subset_partitionCell χ K k ⟨by dsimp [u] at hx; linarith [hx.1],
      by dsimp [v] at hx; linarith [hx.2]⟩
  have hmem₁ := quantilePartition_mem_Icc hcompl hab.le hK (k := k)
  have hmem₂ := quantilePartition_mem_Icc hcompl hab.le hK (k := k + 1)
  have hmeas_uv : pL * (v - u) ≤ μ₀.real (Set.Icc u v) :=
    (measureReal_Icc_bounds hμ hpL.le hρm hρb
      (by dsimp [u]; linarith [hmem₁.1]) huv (by dsimp [v]; linarith [hmem₂.2])).1
  have hvu : 1 / (2 * pU * (K : ℝ)) ≤ v - u := by
    have hvu_eq : v - u = L / 2 := by dsimp [u, v, L]; ring
    rw [hvu_eq]
    calc
      1 / (2 * pU * (K : ℝ)) = (1 / (pU * (K : ℝ))) / 2 := by ring
      _ ≤ L / 2 := div_le_div_of_nonneg_right hL zero_le_two
  have hK2 : (1 : ℝ) ≤ (K : ℝ) ^ 2 := by
    have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
    nlinarith
  have hc_bound : ∀ x ∈ Set.Icc u v,
      2 * Real.sigmoid (1 / (4 * pU)) - 1 ≤ bumpBasis χ γ K k x := fun x hx ↦ by
    have hx_lo : 1 / (4 * pU) ≤ (x - χ k) / γ := by
      have hx1 : 1 / (4 * pU * (K : ℝ)) ≤ x - χ k := by
        dsimp [u] at hx
        calc
          1 / (4 * pU * (K : ℝ)) = (1 / (pU * (K : ℝ))) / 4 := by ring
          _ ≤ L / 4 := div_le_div_of_nonneg_right hL (by positivity)
          _ ≤ x - χ k := by linarith [hx.1]
      have hdiv := div_le_div_of_nonneg_right hx1 hγ.le
      have hcalc : (1 / (4 * pU * (K : ℝ))) / γ = (K : ℝ) ^ 2 / (4 * pU) := by
        dsimp [γ]; field_simp
      rw [hcalc] at hdiv
      exact (div_le_div_of_nonneg_right hK2 (by positivity)).trans hdiv
    have hx_hi : (x - χ (k + 1)) / γ ≤ -(1 / (4 * pU)) := by
      have hx2 : x - χ (k + 1) ≤ -(1 / (4 * pU * (K : ℝ))) := by
        dsimp [v] at hx
        calc
          x - χ (k + 1) ≤ -(L / 4) := by linarith [hx.2]
          _ ≤ -((1 / (pU * (K : ℝ))) / 4) :=
            neg_le_neg (div_le_div_of_nonneg_right hL (by positivity))
          _ = -(1 / (4 * pU * (K : ℝ))) := by ring
      have hdiv := div_le_div_of_nonneg_right hx2 hγ.le
      have hcalc : (-(1 / (4 * pU * (K : ℝ)))) / γ = -((K : ℝ) ^ 2 / (4 * pU)) := by
        dsimp [γ]; field_simp
      rw [hcalc] at hdiv
      exact hdiv.trans (neg_le_neg (div_le_div_of_nonneg_right hK2 (by positivity)))
    rw [bumpBasis_def]
    split_ifs with hKle hk0 hk1
    · linarith [Real.sigmoid_lt_one (1 / (4 * pU))]
    · have hχ1 : χ 1 = χ ((k : ℕ) + 1) := by rw [hk0, zero_add]
      rw [hχ1]
      have hsig := Real.sigmoid_monotone hx_hi
      rw [Real.sigmoid_neg] at hsig
      linarith [Real.sigmoid_le_one (1 / (4 * pU))]
    · have hk_eq : K - 1 = k := by omega
      rw [hk_eq]
      linarith [Real.sigmoid_monotone hx_lo, Real.sigmoid_le_one (1 / (4 * pU))]
    · have hsig1 := Real.sigmoid_monotone hx_lo
      have hsig2 := Real.sigmoid_monotone hx_hi
      rw [Real.sigmoid_neg] at hsig2
      linarith
  have hc_pos : 0 ≤ 2 * Real.sigmoid (1 / (4 * pU)) - 1 := by
    have hs : (2 : ℝ)⁻¹ < Real.sigmoid (1 / (4 * pU)) := by
      rw [← Real.sigmoid_zero]
      exact Real.sigmoid_strictMono (div_pos one_pos (by positivity))
    linarith
  have hint_bb := integrable_bumpBasis μ₀ χ γ K k
  calc
    ecLowerConst pL pU / (K : ℝ)
      = (2 * Real.sigmoid (1 / (4 * pU)) - 1) * (pL * (1 / (2 * pU * (K : ℝ)))) := by
        rw [ecLowerConst_def]; ring
    _ ≤ (2 * Real.sigmoid (1 / (4 * pU)) - 1) * (pL * (v - u)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvu hpL.le) hc_pos
    _ ≤ (2 * Real.sigmoid (1 / (4 * pU)) - 1) * μ₀.real (Set.Icc u v) :=
        mul_le_mul_of_nonneg_left hmeas_uv hc_pos
    _ = ∫ _ in Set.Icc u v, (2 * Real.sigmoid (1 / (4 * pU)) - 1) ∂μ₀ := by
        simp [smul_eq_mul, mul_comm]
    _ ≤ ∫ x in Set.Icc u v, bumpBasis χ γ K k x ∂μ₀ :=
        setIntegral_mono_on (integrable_const _).integrableOn hint_bb.integrableOn
          measurableSet_Icc hc_bound
    _ ≤ ∫ x in partitionCell χ K k, bumpBasis χ γ K k x ∂μ₀ :=
        setIntegral_mono_set hint_bb.integrableOn
          (ae_of_all _ fun x ↦ bumpBasis_nonneg hγ hχ k x) hsub_cell.eventuallySubset

/-- Second part of Lemma A.1 (`\label{lemma_ec_upp}`): there exists `C₀ > 0` (depending only on
`pL` and `pU`) such that for all `1 ≤ K` and `k : Fin K`, the interior integral of `bumpBasis`
over `partitionCell` is at least `C₀ / K`. -/
lemma lemma_ec_upp_in {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀] {a b pL pU : ℝ} {ρ : ℝ → ℝ}
    (hμ : μ₀ = (volume.restrict (Set.Icc a b)).withDensity (fun x ↦ ENNReal.ofReal (ρ x)))
    (hab : a < b) (hpL : 0 < pL) (hρm : AEMeasurable ρ (volume.restrict (Set.Icc a b)))
    (hρb : ∀ x ∈ Set.Icc a b, pL ≤ ρ x ∧ ρ x ≤ pU) :
    ∃ C₀ > 0, ∀ (K : ℕ), 1 ≤ K → ∀ (k : Fin K),
      let χ := quantilePartition μ₀ a b K
      let γ := (K : ℝ)⁻¹ ^ 3
      C₀ / (K : ℝ) ≤ ∫ x in partitionCell χ K k, bumpBasis χ γ K k x ∂μ₀ := by
  have hpU : 0 < pU :=
    hpL.trans_le ((hρb a ⟨le_rfl, hab.le⟩).1.trans (hρb a ⟨le_rfl, hab.le⟩).2)
  exact ⟨ecLowerConst pL pU, ecLowerConst_pos hpL hpU,
    fun K hK k ↦ ecLowerConst_le_setIntegral_bumpBasis hμ hab hpL hρm hρb hK k⟩

/-- Lemma A.1 (`\label{lemma_ec_upp}`): uniform exterior upper bound `2 * pU / K ^ 2` and
interior lower bound `C₀ / K` for the 1D sigmoid bump basis across all `1 ≤ K` and `k : Fin K`. -/
lemma lemma_ec_upp {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀] {a b pL pU : ℝ} {ρ : ℝ → ℝ}
    (hμ : μ₀ = (volume.restrict (Set.Icc a b)).withDensity (fun x ↦ ENNReal.ofReal (ρ x)))
    (hab : a < b) (hpL : 0 < pL) (hρm : AEMeasurable ρ (volume.restrict (Set.Icc a b)))
    (hρb : ∀ x ∈ Set.Icc a b, pL ≤ ρ x ∧ ρ x ≤ pU) :
    ∃ C₀ > 0, ∀ (K : ℕ), 1 ≤ K → ∀ (k : Fin K),
      let χ := quantilePartition μ₀ a b K
      let γ := (K : ℝ)⁻¹ ^ 3
      ∫ x in (partitionCell χ K k)ᶜ, bumpBasis χ γ K k x ∂μ₀ ≤ 2 * pU / (K : ℝ) ^ 2 ∧
      C₀ / (K : ℝ) ≤ ∫ x in partitionCell χ K k, bumpBasis χ γ K k x ∂μ₀ := by
  obtain ⟨C₀, hC₀, hin⟩ := lemma_ec_upp_in hμ hab hpL hρm hρb
  exact ⟨C₀, hC₀, fun K hK k ↦ ⟨lemma_ec_upp_out hμ hab hpL hρm hρb hK k, hin K hK k⟩⟩

/-- Global integral lower bound `ecLowerConst pL pU / K ≤ ∫ x, bumpBasis χ γ K k x ∂μ₀`. -/
lemma ecLowerConst_div_le_integral_bumpBasis {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    {a b pL pU : ℝ} {ρ : ℝ → ℝ}
    (hμ : μ₀ = (volume.restrict (Set.Icc a b)).withDensity (fun x ↦ ENNReal.ofReal (ρ x)))
    (hab : a < b) (hpL : 0 < pL) (hρm : AEMeasurable ρ (volume.restrict (Set.Icc a b)))
    (hρb : ∀ x ∈ Set.Icc a b, pL ≤ ρ x ∧ ρ x ≤ pU) {K : ℕ} (hK : 1 ≤ K) (k : Fin K) :
    let χ := quantilePartition μ₀ a b K
    let γ := (K : ℝ)⁻¹ ^ 3
    ecLowerConst pL pU / (K : ℝ) ≤ ∫ x, bumpBasis χ γ K k x ∂μ₀ := by
  intro χ γ
  have hcompl : μ₀ (Set.Icc a b)ᶜ = 0 := measure_compl_Icc_eq_zero hμ
  have hns : NullSingletonClass μ₀ := nullSingletonClass_withDensity_Icc hμ
  have hχ : MonotoneOn χ (Set.Iic K) := (strictMonoOn_quantilePartition hcompl hK).monotoneOn
  have hγ : 0 < γ := pow_pos (inv_pos.mpr (Nat.cast_pos.mpr hK)) 3
  calc
    ecLowerConst pL pU / (K : ℝ)
      ≤ ∫ x in partitionCell χ K k, bumpBasis χ γ K k x ∂μ₀ :=
        ecLowerConst_le_setIntegral_bumpBasis hμ hab hpL hρm hρb hK k
    _ ≤ ∫ x, bumpBasis χ γ K k x ∂μ₀ :=
        setIntegral_le_integral (integrable_bumpBasis μ₀ χ γ K k)
          (ae_of_all _ fun x ↦ bumpBasis_nonneg hγ hχ k x)

/-- Positivity of the expectation `∫ x, bumpBasis χ γ K k x ∂μ₀` for all `1 ≤ K` and
`k : Fin K`. -/
lemma integral_bumpBasis_pos {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀] {a b pL pU : ℝ}
    {ρ : ℝ → ℝ}
    (hμ : μ₀ = (volume.restrict (Set.Icc a b)).withDensity (fun x ↦ ENNReal.ofReal (ρ x)))
    (hab : a < b) (hpL : 0 < pL) (hρm : AEMeasurable ρ (volume.restrict (Set.Icc a b)))
    (hρb : ∀ x ∈ Set.Icc a b, pL ≤ ρ x ∧ ρ x ≤ pU) {K : ℕ} (hK : 1 ≤ K) (k : Fin K) :
    let χ := quantilePartition μ₀ a b K
    let γ := (K : ℝ)⁻¹ ^ 3
    0 < ∫ x, bumpBasis χ γ K k x ∂μ₀ := by
  intro χ γ
  have hpU : 0 < pU :=
    hpL.trans_le ((hρb a ⟨le_rfl, hab.le⟩).1.trans (hρb a ⟨le_rfl, hab.le⟩).2)
  have hpos : 0 < ecLowerConst pL pU / (K : ℝ) :=
    div_pos (ecLowerConst_pos hpL hpU) (Nat.cast_pos.mpr hK)
  exact hpos.trans_le (ecLowerConst_div_le_integral_bumpBasis hμ hab hpL hρm hρb hK k)

end LemmaEcUpp

end Papers.arxiv_2502_15215
