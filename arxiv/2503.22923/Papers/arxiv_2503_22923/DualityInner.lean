module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yufeng Yang, Yi Zhou, Zhaosong Lu, "Nested
   Stochastic Algorithm for Generalized Sinkhorn distance-Regularized Distributionally Robust
   Optimization", arXiv:2503.22923v2, https://arxiv.org/abs/2503.22923v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_22923.DualityWeak
public import TauCeti.Probability.Quantile

import Mathlib.Analysis.Convex.Deriv

/-!
# Inner Strong Duality and Quantile Reformulation for Generalized Sinkhorn DRO

Measurable rational selection, inner strong duality (`innerPrimalSup = dualPsi`), and the
data-processing and inverse-CDF (`Measure.quantile`) reformulations (`arXiv:2503.22923v2`,
Theorem `\ref{thm: dual formulation}`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2503_22923.withDensity_le_innerPrimalSup`: bounded-density lower bound on
  `innerPrimalSup`.
* `Papers.arxiv_2503_22923.dualPsi_le_bounded_sup`: upper bound on `dualPsi` by bounded
  nonnegative `ν`-densities via convex support and measurable rational selection.
* `Papers.arxiv_2503_22923.innerPrimalSup_eq_dualPsi`: inner strong duality
  `innerPrimalSup = dualPsi`.
* `Papers.arxiv_2503_22923.dualInnerObj_eq_setIntegral_quantile`: inverse-CDF representation of
  `dualInnerObj` via `Measure.quantile`.
* `Papers.arxiv_2503_22923.innerPrimalSup_eq_lawSup_eq_quantileSup_eq_dualPsi`: equivalence of
  inner primal supremum, pushforward supremum, quantile supremum on `(0, 1)`, and `dualPsi`.

## Source correspondence

From `main.tex` (`arXiv:2503.22923v2`):

* Theorem `\ref{thm: dual formulation}` (inner conditional strong duality and quantile
  reformulation): `innerPrimalSup_eq_dualPsi`, `dualInnerObj_eq_setIntegral_quantile`,
  `innerPrimalSup_eq_lawSup_eq_quantileSup_eq_dualPsi`.

## Formalization Notes

None in this module.
-/

public section
noncomputable section

namespace Papers.arxiv_2503_22923

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set TauCeti
open scoped ENNReal Topology

section Helpers

private lemma measurable_comp_nonneg {Ω : Type*} [MeasurableSpace Ω] {r : Ω → ℝ} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Ici 0)) (hr_m : Measurable r) (hr_nn : ∀ ξ, 0 ≤ r ξ) :
    Measurable (fun ξ ↦ g (r ξ)) :=
  (continuousOn_iff_continuous_domRestrict.mp hg).measurable.comp (hr_m.subtype_mk (h := hr_nn))

private lemma integrable_comp_bdd_nonneg {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsFiniteMeasure ν] {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Ici 0)) {r : Ω → ℝ}
    (hr_m : Measurable r) (hr_nn : ∀ ξ, 0 ≤ r ξ) {C : ℝ} (hrC : ∀ ξ, r ξ ≤ C) :
    Integrable (fun ξ ↦ g (r ξ)) ν :=
  let ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg.mono (Icc_subset_Ici_self : Set.Icc (0 : ℝ) C ⊆ Set.Ici 0))
  (integrable_const B).mono' (measurable_comp_nonneg hg hr_m hr_nn).aestronglyMeasurable
    (ae_of_all _ fun ξ ↦ hB (r ξ) ⟨hr_nn ξ, hrC ξ⟩)

private lemma integrable_mul_bdd_nonneg {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {h r : Ω → ℝ} (hh : Integrable h ν) (hr_m : Measurable r) (hr_nn : ∀ ξ, 0 ≤ r ξ) {C : ℝ}
    (hrC : ∀ ξ, r ξ ≤ C) :
    Integrable (fun ξ ↦ r ξ * h ξ) ν ∧ Integrable (fun ξ ↦ h ξ * r ξ) ν :=
  have h1 := hh.bdd_mul hr_m.aestronglyMeasurable
    (ae_of_all _ fun ξ ↦ by rw [Real.norm_of_nonneg (hr_nn ξ)]; exact hrC ξ)
  ⟨h1, h1.congr (ae_of_all _ fun _ ↦ mul_comm _ _)⟩

private lemma measurable_choice_fin {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [AddCommMonoid β] [MeasurableAdd₂ β] {k : α → ℕ} {N : ℕ} (hk_m : Measurable k)
    (hk_le : ∀ a, k a ≤ N) {F : ℕ → α → β} (hF : ∀ j, Measurable (F j)) :
    Measurable (fun a ↦ F (k a) a) := by
  rw [show (fun a ↦ F (k a) a) =
      fun a ↦ ∑ j ∈ Finset.range (N + 1), if k a = j then F j a else 0 from
    funext fun a ↦ by
      rw [Finset.sum_eq_single (k a) (fun b _ hb ↦ by simp [hb.symm])
        (fun hm ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (hk_le a))) hm)]
      simp]
  exact Finset.measurable_sum _ fun j _ ↦
    Measurable.ite (hk_m (MeasurableSet.singleton j)) (hF j) measurable_const

private lemma measurable_runningArgmax {α : Type*} [MeasurableSpace α] (G : ℕ → α → ℝ)
    (hG : ∀ j, Measurable (G j)) : ∃ k : ℕ → α → ℕ, ∀ n, Measurable (k n) ∧
      (∀ a, k n a ≤ n) ∧ (∀ a j, j ≤ n → G j a ≤ G (k n a) a) := by
  let k : ℕ → α → ℕ := Nat.rec (fun _ ↦ 0) fun n prev a ↦
    if G (prev a) a < G (n + 1) a then n + 1 else prev a
  refine ⟨k, fun n ↦ ?_⟩
  induction n with
  | zero =>
    exact ⟨measurable_const, fun _ ↦ le_rfl, fun a j hj ↦ by
      rcases Nat.le_zero.mp hj with rfl
      exact le_rfl⟩
  | succ n ih =>
    obtain ⟨hm, hle, hmax⟩ := ih
    refine ⟨Measurable.ite (measurableSet_lt (measurable_choice_fin hm hle hG) (hG (n + 1)))
      measurable_const hm, fun a ↦ ?_, fun a j hj ↦ ?_⟩
    · dsimp [k]
      split_ifs <;> [exact le_rfl; exact (hle a).trans (Nat.le_succ _)]
    · dsimp [k]
      rcases eq_or_lt_of_le hj with rfl | hlt
      · split_ifs with hlt2 <;> [exact le_rfl; exact le_of_not_gt hlt2]
      · split_ifs with hlt2
        · exact (hmax a j (Nat.lt_succ_iff.mp hlt)).trans hlt2.le
        · exact hmax a j (Nat.lt_succ_iff.mp hlt)

end Helpers

section InnerStrongDuality

variable {E Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {lam beta : ℝ}
  {ell : E → Ω → ℝ} {c : Ω → Ω → ℝ} {f fStar : ℝ → ℝ}

/-- For any bounded normalized nonnegative density `r` with respect to `ν`, the density
measure `ν.withDensity (fun ξ ↦ ENNReal.ofReal (r ξ))` achieves the corresponding conditional
DRO objective and lies below `innerPrimalSup`. -/
theorem withDensity_le_innerPrimalSup [IsProbabilityMeasure ν] (hlam : 0 < lam)
    (hbeta : 0 < beta) {ζ : Ω} {x : E} (hf : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0)
    (hf0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    (hconj : ∀ v, fenchelConjNonneg f v = (fStar v : EReal))
    (hell : Integrable (fun ξ ↦ ell x ξ) ν) (hc : Integrable (fun ξ ↦ c ζ ξ) ν)
    (hfStar0 : Integrable (fun ξ ↦
      lam * beta * fStar ((ell x ξ - lam * c ζ ξ - 0) / (lam * beta))) ν)
    {r : Ω → ℝ} (hr_m : Measurable r) (hr_nn : ∀ ξ, 0 ≤ r ξ) {C : ℝ} (hrC : ∀ ξ, r ξ ≤ C)
    (hr_int : ∫ ξ, r ξ ∂ν = 1) :
    let q := ν.withDensity (fun ξ ↦ ENNReal.ofReal (r ξ))
    ∫ ξ, ((ell x ξ - lam * c ζ ξ) * r ξ - lam * beta * f (r ξ)) ∂ν =
      (∫ ξ, (ell x ξ - lam * c ζ ξ) ∂q) - lam * beta * (fDiv f q ν).toReal ∧
    ∫ ξ, ((ell x ξ - lam * c ζ ξ) * r ξ - lam * beta * f (r ξ)) ∂ν ≤
      innerPrimalSup ν lam beta ell c f ζ x := by
  intro q
  obtain ⟨hq_p, hq_ac, hfDiv_lt, hfDiv_val, hq_int⟩ :=
    withDensity_bdd_props hf hf1 hf0 hr_m hr_nn hrC hr_int
  have hh : Integrable (fun ξ ↦ ell x ξ - lam * c ζ ξ) ν := hell.sub (hc.const_mul lam)
  obtain ⟨hhq, hhq_val⟩ := hq_int hh
  have heq : ∫ ξ, ((ell x ξ - lam * c ζ ξ) * r ξ - lam * beta * f (r ξ)) ∂ν =
      (∫ ξ, (ell x ξ - lam * c ζ ξ) ∂q) - lam * beta * (fDiv f q ν).toReal := by
    rw [integral_sub (integrable_mul_bdd_nonneg hh hr_m hr_nn hrC).2
      ((integrable_comp_bdd_nonneg ν (continuousOn_Ici_of_convexOn hf hf0)
        hr_m hr_nn hrC).const_mul _), integral_const_mul, hhq_val, hfDiv_val]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _)
  refine ⟨heq, heq ▸ ?_⟩
  rw [innerPrimalSup_def]
  refine le_csSup ⟨dualInnerObj ν lam beta ell c fStar ζ x 0, ?_⟩
    ⟨q, hq_p, hq_ac, hhq, hfDiv_lt, rfl⟩
  rintro _ ⟨q', _, hqν', hhq', hfDiv', rfl⟩
  rw [dualInnerObj_def]
  exact inner_fenchel_bound hlam hbeta hf hf1 hf0 hconj hqν' hhq' hfDiv' 0 hfStar0

private lemma inner_valueFn_props [IsProbabilityMeasure ν] (hlam : 0 < lam) (hbeta : 0 < beta)
    {h : Ω → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f) (hf0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    (hconj : ∀ v, fenchelConjNonneg f v = (fStar v : EReal)) (hh : Integrable h ν)
    (hfStar0 : Integrable (fun ξ ↦ lam * beta * fStar ((h ξ - 0) / (lam * beta))) ν) :
    let Sp (s : ℝ) : Set ℝ := { v : ℝ | ∃ r : Ω → ℝ, Measurable r ∧ (∀ ξ, 0 ≤ r ξ) ∧
      (∃ C, ∀ ξ, r ξ ≤ C) ∧ (∫ ξ, r ξ ∂ν = s) ∧
      v = ∫ ξ, (lam * beta * f (r ξ) - h ξ * r ξ) ∂ν }
    (∀ s ≥ 0, (Sp s).Nonempty ∧ BddBelow (Sp s)) ∧
      ConvexOn ℝ (Set.Ici 0) (fun s ↦ sInf (Sp s)) := by
  intro Sp
  have hlb := mul_pos hlam hbeta
  have hhc := continuousOn_Ici_of_convexOn hf hf0
  have hint_comb : ∀ (g : Ω → ℝ) (Kg : ℝ), Measurable g → (∀ ξ, 0 ≤ g ξ) →
      (∀ ξ, g ξ ≤ Kg) → Integrable (fun ξ ↦ lam * beta * f (g ξ) - h ξ * g ξ) ν :=
    fun g Kg hm hnn hK ↦
      ((integrable_comp_bdd_nonneg ν hhc hm hnn hK).const_mul _).sub
        (integrable_mul_bdd_nonneg hh hm hnn hK).2
  have h_all : ∀ s ≥ 0, (Sp s).Nonempty ∧ BddBelow (Sp s) := fun s hs ↦ by
    refine ⟨⟨lam * beta * f s - s * ∫ ξ, h ξ ∂ν, fun _ ↦ s, measurable_const, fun _ ↦ hs,
      ⟨s, fun _ ↦ le_rfl⟩, by simp, ?_⟩,
      ⟨-∫ ξ, lam * beta * fStar ((h ξ - 0) / (lam * beta)) ∂ν, ?_⟩⟩
    · rw [integral_sub (integrable_const _) (hh.mul_const s), integral_const, probReal_univ,
        integral_mul_const]
      simp [mul_comm]
    · rintro _ ⟨r, hr_m, hr_nn, ⟨C, hrC⟩, _, rfl⟩
      simpa only [Pi.neg_apply, integral_neg] using integral_mono hfStar0.neg
        (hint_comb r C hr_m hr_nn hrC) fun ξ ↦ by
          have h1 := fenchelYoung_scaled hconj hlb (h ξ) (r ξ) (hr_nn ξ)
          simp only [Pi.neg_apply, sub_zero]
          linarith
  refine ⟨h_all, convex_Ici 0, fun s₁ hs₁ s₂ hs₂ u v hu hv huv ↦ ?_⟩
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · obtain rfl : v = 1 := by linarith
    simp
  rcases eq_or_lt_of_le hv with rfl | hv_pos
  · obtain rfl : u = 1 := by linarith
    simp
  have hs_nn := add_nonneg (mul_nonneg hu hs₁) (mul_nonneg hv hs₂)
  have h1 : ∀ v₁ ∈ Sp s₁, ∀ v₂ ∈ Sp s₂, sInf (Sp (u * s₁ + v * s₂)) ≤ u * v₁ + v * v₂ := by
    rintro _ ⟨r₁, hm₁, hnn₁, ⟨C₁, hC₁⟩, hint₁, rfl⟩
      _ ⟨r₂, hm₂, hnn₂, ⟨C₂, hC₂⟩, hint₂, rfl⟩
    let r : Ω → ℝ := fun ξ ↦ u * r₁ ξ + v * r₂ ξ
    have hrm : Measurable r := (measurable_const.mul hm₁).add (measurable_const.mul hm₂)
    have hrnn : ∀ ξ, 0 ≤ r ξ := fun ξ ↦
      add_nonneg (mul_nonneg hu (hnn₁ ξ)) (mul_nonneg hv (hnn₂ ξ))
    have hrC : ∀ ξ, r ξ ≤ u * C₁ + v * C₂ := fun ξ ↦
      add_le_add (mul_le_mul_of_nonneg_left (hC₁ ξ) hu) (mul_le_mul_of_nonneg_left (hC₂ ξ) hv)
    have hr_val : ∫ ξ, r ξ ∂ν = u * s₁ + v * s₂ := by
      rw [integral_add ((Integrable.of_mem_Icc 0 C₁ hm₁.aemeasurable (ae_of_all _ fun ξ ↦
          ⟨hnn₁ ξ, hC₁ ξ⟩)).const_mul u) ((Integrable.of_mem_Icc 0 C₂ hm₂.aemeasurable
          (ae_of_all _ fun ξ ↦ ⟨hnn₂ ξ, hC₂ ξ⟩)).const_mul v), integral_const_mul,
        integral_const_mul, hint₁, hint₂]
    have i1 := (hint_comb r₁ C₁ hm₁ hnn₁ hC₁).const_mul u
    have i2 := (hint_comb r₂ C₂ hm₂ hnn₂ hC₂).const_mul v
    have hint := integral_mono (hint_comb r (u * C₁ + v * C₂) hrm hrnn hrC) (i1.add i2) fun ξ ↦ by
      have hcv := hf.2 (hnn₁ ξ) (hnn₂ ξ) hu hv huv
      simp only [smul_eq_mul] at hcv
      have hmul := mul_le_mul_of_nonneg_left hcv hlb.le
      dsimp [r]
      linarith
    simp only [Pi.add_apply] at hint
    rw [integral_add i1 i2, integral_const_mul, integral_const_mul] at hint
    exact (csInf_le (h_all _ hs_nn).2
      ⟨r, hrm, hrnn, ⟨u * C₁ + v * C₂, hrC⟩, hr_val, rfl⟩).trans hint
  have h2 : ∀ v₂ ∈ Sp s₂, sInf (Sp (u * s₁ + v * s₂)) ≤ u * sInf (Sp s₁) + v * v₂ :=
    fun v₂ h ↦ by
      have hle : (sInf (Sp (u * s₁ + v * s₂)) - v * v₂) / u ≤ sInf (Sp s₁) :=
        le_csInf (h_all s₁ hs₁).1 fun v₁ hv₁ ↦
          (div_le_iff₀ hu_pos).mpr (by linarith [h1 v₁ hv₁ v₂ h])
      rw [div_le_iff₀ hu_pos] at hle
      linarith
  have h3 : (sInf (Sp (u * s₁ + v * s₂)) - u * sInf (Sp s₁)) / v ≤ sInf (Sp s₂) :=
    le_csInf (h_all s₂ hs₂).1 fun v₂ hv₂ ↦ (div_le_iff₀ hv_pos).mpr (by linarith [h2 v₂ hv₂])
  rw [div_le_iff₀ hv_pos] at h3
  simp only [smul_eq_mul]
  linarith

private lemma convex_support_at_one {p : ℝ → ℝ} (hp : ConvexOn ℝ (Set.Ici 0) p) :
    ∀ s ≥ 0, p 1 + derivWithin p (Set.Iio 1) 1 * (s - 1) ≤ p s := fun s hs ↦ by
  have h1 : (1 : ℝ) ∈ interior (Set.Ici (0 : ℝ)) := by simp
  rcases lt_trichotomy s 1 with hlt | rfl | hgt
  · have hm := mul_le_mul_of_nonneg_right
      (hp.slope_le_leftDeriv_of_mem_interior (mem_Ici.mpr hs) h1 hlt) (sub_pos.mpr hlt).le
    rw [slope_def_field, div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'] at hm
    linarith
  · simp
  · have hm := mul_le_mul_of_nonneg_right ((hp.leftDeriv_le_rightDeriv_of_mem_interior h1).trans
      (hp.rightDeriv_le_slope_of_mem_interior h1 (mem_Ici.mpr hs) hgt)) (sub_pos.mpr hgt).le
    rw [slope_def_field, div_mul_cancel₀ _ (sub_pos.mpr hgt).ne'] at hm
    linarith

/-- Upper bound on `dualPsi` by the supremum of the conditional primal objective over bounded
nonnegative `ν`-densities. -/
theorem dualPsi_le_bounded_sup [IsProbabilityMeasure ν] (hlam : 0 < lam) (hbeta : 0 < beta)
    {ζ : Ω} {x : E} (hf : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0)
    (hf0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    (hconj : ∀ v, fenchelConjNonneg f v = (fStar v : EReal))
    (hell : Integrable (fun ξ ↦ ell x ξ) ν) (hc : Integrable (fun ξ ↦ c ζ ξ) ν)
    (hfStar : ∀ η, Integrable (fun ξ ↦
      lam * beta * fStar ((ell x ξ - lam * c ζ ξ - η) / (lam * beta))) ν) :
    dualPsi ν lam beta ell c fStar ζ x ≤ sSup { v : ℝ | ∃ r : Ω → ℝ, Measurable r ∧
      (∀ ξ, 0 ≤ r ξ) ∧ (∃ C, ∀ ξ, r ξ ≤ C) ∧ (∫ ξ, r ξ ∂ν = 1) ∧
      v = ∫ ξ, ((ell x ξ - lam * c ζ ξ) * r ξ - lam * beta * f (r ξ)) ∂ν } := by
  set h : Ω → ℝ := fun ξ ↦ ell x ξ - lam * c ζ ξ
  have hh : Integrable h ν := hell.sub (hc.const_mul lam)
  have hhc := continuousOn_Ici_of_convexOn hf hf0
  have hlb := mul_pos hlam hbeta
  obtain ⟨hp_all, hp_cvx⟩ := inner_valueFn_props hlam hbeta hf hf0 hconj hh (hfStar 0)
  let Sp (s : ℝ) : Set ℝ := { v : ℝ | ∃ r : Ω → ℝ, Measurable r ∧ (∀ ξ, 0 ≤ r ξ) ∧
    (∃ C, ∀ ξ, r ξ ≤ C) ∧ (∫ ξ, r ξ ∂ν = s) ∧ v = ∫ ξ, (lam * beta * f (r ξ) - h ξ * r ξ) ∂ν }
  let a := derivWithin (fun s ↦ sInf (Sp s)) (Set.Iio 1) 1
  let η := -a
  let BddSet : Set ℝ := { v : ℝ | ∃ r : Ω → ℝ, Measurable r ∧ (∀ ξ, 0 ≤ r ξ) ∧
    (∃ C, ∀ ξ, r ξ ≤ C) ∧ (∫ ξ, r ξ ∂ν = 1) ∧
    v = ∫ ξ, (h ξ * r ξ - lam * beta * f (r ξ)) ∂ν }
  have hp1_le : -sSup BddSet ≤ sInf (Sp 1) := by
    refine le_csInf (hp_all 1 zero_le_one).1 ?_
    rintro _ ⟨r, hr_m, hr_nn, ⟨C, hrC⟩, hr_int, rfl⟩
    have hBdd : BddAbove BddSet := ⟨∫ ξ, lam * beta * fStar ((h ξ - 0) / (lam * beta)) ∂ν, by
      rintro _ ⟨r', hm', hnn', ⟨C', hC'⟩, _, rfl⟩
      exact integral_mono ((integrable_mul_bdd_nonneg hh hm' hnn' hC').2.sub
        ((integrable_comp_bdd_nonneg ν hhc hm' hnn' hC').const_mul _)) (hfStar 0) fun ξ ↦ by
        simpa [sub_zero] using fenchelYoung_scaled hconj hlb (h ξ) (r' ξ) (hnn' ξ)⟩
    have hle := le_csSup hBdd ⟨r, hr_m, hr_nn, ⟨C, hrC⟩, hr_int, rfl⟩
    have hfr := integrable_comp_bdd_nonneg ν hhc hr_m hr_nn hrC
    have hhr := (integrable_mul_bdd_nonneg hh hr_m hr_nn hrC).2
    rw [show (∫ ξ, lam * beta * f (r ξ) - h ξ * r ξ ∂ν) =
      -(∫ ξ, h ξ * r ξ - lam * beta * f (r ξ) ∂ν) from by
        rw [integral_sub (hfr.const_mul _) hhr, integral_sub hhr (hfr.const_mul _)]
        ring]
    linarith
  have hr_bound : ∀ (r : Ω → ℝ) (_ : Measurable r) (hr_nn : ∀ ξ, 0 ≤ r ξ) {C : ℝ}
      (_ : ∀ ξ, r ξ ≤ C), (∫ ξ, ((h ξ - η) * r ξ - lam * beta * f (r ξ)) ∂ν) + η ≤
        sSup BddSet := by
    intro r hr_m hr_nn C hrC
    set C' := max 0 C
    have hrC' : ∀ ξ, r ξ ≤ C' := fun ξ ↦ (hrC ξ).trans (le_max_right _ _)
    have hr_L1 := Integrable.of_mem_Icc (μ := ν) 0 C' hr_m.aemeasurable
      (ae_of_all _ fun ξ ↦ ⟨hr_nn ξ, hrC' ξ⟩)
    have hneg_int : Integrable (fun ξ ↦ -(lam * beta * f (r ξ) - h ξ * r ξ)) ν :=
      (((integrable_comp_bdd_nonneg ν hhc hr_m hr_nn hrC').const_mul (lam * beta)).sub
        (integrable_mul_bdd_nonneg hh hr_m hr_nn hrC').2).neg
    have hle := (convex_support_at_one hp_cvx _ (integral_nonneg hr_nn)).trans
      (csInf_le (hp_all _ (integral_nonneg hr_nn)).2 ⟨r, hr_m, hr_nn, ⟨C', hrC'⟩, rfl, rfl⟩)
    have hid : (∫ ξ, ((h ξ - η) * r ξ - lam * beta * f (r ξ)) ∂ν) + η =
        -(∫ ξ, (lam * beta * f (r ξ) - h ξ * r ξ) ∂ν) + a * ((∫ ξ, r ξ ∂ν) - 1) := by
      rw [show (fun ξ ↦ (h ξ - η) * r ξ - lam * beta * f (r ξ)) =
          fun ξ ↦ -(lam * beta * f (r ξ) - h ξ * r ξ) + a * r ξ from funext fun ξ ↦ by
            dsimp [η]
            ring,
        integral_add hneg_int (hr_L1.const_mul a), integral_neg, integral_const_mul]
      dsimp [η]
      ring
    rw [hid]
    linarith
  obtain ⟨e, he⟩ := exists_surjective_nat ℚ
  let q : ℕ → ℝ := fun k ↦ if k = 0 then 0 else max 0 (e (k - 1) : ℝ)
  have hq_nn : ∀ k, 0 ≤ q k := fun k ↦ by
    dsimp [q]
    split_ifs <;> [exact le_rfl; exact le_max_left _ _]
  let h_meas := hh.aestronglyMeasurable.mk h
  have hh_eq := hh.aestronglyMeasurable.ae_eq_mk
  have hh_m : Measurable h_meas := hh.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  let φ : Ω → ℝ → ℝ := fun ξ t ↦ (h_meas ξ - η) * t - lam * beta * f t
  obtain ⟨k_sel, hk_props⟩ := measurable_runningArgmax (fun j ξ ↦ φ ξ (q j)) fun j ↦
    ((hh_m.sub measurable_const).mul measurable_const).sub measurable_const
  let r_seq : ℕ → Ω → ℝ := fun n ξ ↦ q (k_sel n ξ)
  let M_seq : ℕ → Ω → ℝ := fun n ξ ↦ φ ξ (r_seq n ξ)
  have hr_m : ∀ n, Measurable (r_seq n) := fun n ↦
    (measurable_from_nat (f := q)).comp (hk_props n).1
  have hr_C : ∀ n ξ, r_seq n ξ ≤ (Finset.range (n + 1)).sup'
      ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n)⟩ q := fun n ξ ↦
    Finset.le_sup' q (Finset.mem_range.mpr (Nat.lt_succ_of_le ((hk_props n).2.1 ξ)))
  have hM_m : ∀ n, Measurable (M_seq n) := fun n ↦
    ((hh_m.sub measurable_const).mul (hr_m n)).sub
      (measurable_const.mul (measurable_comp_nonneg hhc (hr_m n) fun _ ↦ hq_nn _))
  have hM_le : ∀ n ξ, M_seq n ξ ≤ lam * beta * fStar ((h_meas ξ - η) / (lam * beta)) :=
    fun n ξ ↦ fenchelYoung_scaled hconj hlb (h_meas ξ - η) (r_seq n ξ) (hq_nn _)
  have hfStar_m : Integrable (fun ξ ↦ lam * beta * fStar ((h_meas ξ - η) / (lam * beta))) ν :=
    (hfStar η).congr (hh_eq.mono fun ξ hξ ↦ by dsimp only [h, h_meas] at hξ ⊢; rw [← hξ])
  have hM_lim : ∀ ξ, Tendsto (fun n ↦ M_seq n ξ) atTop
      (𝓝 (lam * beta * fStar ((h_meas ξ - η) / (lam * beta)))) := fun ξ ↦ by
    refine tendsto_order.2 ⟨fun b hb ↦ ?_, fun b hb ↦ Eventually.of_forall fun n ↦
      (hM_le n ξ).trans_lt hb⟩
    have hsup : ((b / (lam * beta) : ℝ) : EReal) <
        fenchelConjNonneg f ((h_meas ξ - η) / (lam * beta)) := by
      rw [hconj, EReal.coe_lt_coe_iff]
      exact (div_lt_iff₀' hlb).mpr hb
    rw [fenchelConjNonneg_eq_iSup, lt_iSup_iff] at hsup
    obtain ⟨⟨t, ht⟩, hlt⟩ := hsup
    have ht_φ : b < φ ξ t := by
      have hm := mul_lt_mul_of_pos_left (EReal.coe_lt_coe_iff.mp hlt) hlb
      rwa [mul_div_cancel₀ _ hlb.ne', mul_sub, ← mul_assoc, mul_div_cancel₀ _ hlb.ne'] at hm
    obtain ⟨ε, hε, hε_sub⟩ := Metric.mem_nhdsWithin_iff.mp ((((continuous_const.mul
      continuous_id).continuousOn.sub (continuousOn_const.mul hhc)) t ht).preimage_mem_nhdsWithin
        (isOpen_Ioi.mem_nhds ht_φ))
    obtain ⟨r₀, htr₀, hrt⟩ := exists_rat_btwn (lt_add_of_pos_right t hε)
    obtain ⟨k, hk⟩ := he r₀
    have hk' : q (k + 1) = (r₀ : ℝ) := by simp [q, hk, (ht.trans_lt htr₀).le]
    exact eventually_atTop.mpr ⟨k + 1, fun n hn ↦ (hε_sub ⟨by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr htr₀)]
      linarith, (ht.trans_lt htr₀).le⟩).trans_le (hk' ▸ (hk_props n).2.2 ξ (k + 1) hn)⟩
  let dom : Ω → ℝ := fun ξ ↦
    max |-(lam * beta * f 0)| |lam * beta * fStar ((h_meas ξ - η) / (lam * beta))|
  have htend := tendsto_integral_of_dominated_convergence dom
    (fun n ↦ (hM_m n).aestronglyMeasurable) ((integrable_const _).sup hfStar_m.abs)
    (fun n ↦ ae_of_all _ fun ξ ↦ by
      rw [Real.norm_eq_abs, abs_le]
      refine ⟨?_, (hM_le n ξ).trans ((le_abs_self _).trans (le_max_right _ _))⟩
      have h1 := neg_abs_le (-(lam * beta * f 0))
      have h2 : |-(lam * beta * f 0)| ≤ dom ξ := le_max_left _ _
      have h3 := (hk_props n).2.2 ξ 0 (Nat.zero_le n)
      simp only [q, ↓reduceIte, φ, mul_zero, zero_sub] at h3
      change -(dom ξ) ≤ φ ξ (r_seq n ξ)
      linarith)
    (ae_of_all _ hM_lim)
  have hlim_le : (∫ ξ, lam * beta * fStar ((h_meas ξ - η) / (lam * beta)) ∂ν) + η ≤
      sSup BddSet :=
    le_of_tendsto (htend.add tendsto_const_nhds) (Eventually.of_forall fun n ↦ by
      have hc_eq : (∫ ξ, M_seq n ξ ∂ν) =
          ∫ ξ, ((h ξ - η) * r_seq n ξ - lam * beta * f (r_seq n ξ)) ∂ν :=
        integral_congr_ae (hh_eq.symm.mono fun ξ hξ ↦ by
          dsimp only [M_seq, φ, h_meas] at hξ ⊢
          rw [hξ])
      rw [hc_eq]
      exact hr_bound (r_seq n) (hr_m n) (fun _ ↦ hq_nn _) (hr_C n))
  have hdual_eq : dualInnerObj ν lam beta ell c fStar ζ x η =
      (∫ ξ, lam * beta * fStar ((h_meas ξ - η) / (lam * beta)) ∂ν) + η := by
    rw [dualInnerObj_def]
    congr 1
    exact integral_congr_ae (hh_eq.mono fun ξ hξ ↦ by dsimp only [h, h_meas] at hξ ⊢; rw [← hξ])
  rw [← hdual_eq] at hlim_le
  rw [dualPsi_def]
  exact (csInf_le (dualInnerObj_bddBelow hlam hbeta hf1 hconj hell hc hfStar) ⟨η, rfl⟩).trans
    hlim_le

/-- Inner strong duality: for fixed `ζ`, the inner conditional DRO supremum equals `dualPsi`. -/
theorem innerPrimalSup_eq_dualPsi [IsProbabilityMeasure ν] (hlam : 0 < lam) (hbeta : 0 < beta)
    {ζ : Ω} {x : E} (hf : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0)
    (hf0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    (hconj : ∀ v, fenchelConjNonneg f v = (fStar v : EReal))
    (hell : Integrable (fun ξ ↦ ell x ξ) ν) (hc : Integrable (fun ξ ↦ c ζ ξ) ν)
    (hfStar : ∀ η, Integrable (fun ξ ↦
      lam * beta * fStar ((ell x ξ - lam * c ζ ξ - η) / (lam * beta))) ν) :
    innerPrimalSup ν lam beta ell c f ζ x = dualPsi ν lam beta ell c fStar ζ x := by
  refine le_antisymm (innerPrimalSup_le_dualPsi hlam hbeta hf hf1 hf0 hconj hell hc hfStar)
    ((dualPsi_le_bounded_sup hlam hbeta hf hf1 hf0 hconj hell hc hfStar).trans (csSup_le
      ⟨∫ ξ, (ell x ξ - lam * c ζ ξ) ∂ν, fun _ ↦ 1, measurable_const, fun _ ↦ zero_le_one,
        ⟨1, fun _ ↦ le_rfl⟩, by simp, by simp [hf1]⟩ ?_))
  rintro _ ⟨r, hr_m, hr_nn, ⟨C, hrC⟩, hr_int, rfl⟩
  exact (withDensity_le_innerPrimalSup hlam hbeta hf hf1 hf0 hconj hell hc (hfStar 0) hr_m hr_nn
    hrC hr_int).2

/-- Inverse-CDF representation of `dualInnerObj` via `Measure.quantile` of
`ℓ(x; ·) - λ c(ζ, ·)`. -/
theorem dualInnerObj_eq_setIntegral_quantile [IsProbabilityMeasure ν] (lam beta : ℝ)
    (ell : E → Ω → ℝ) (c : Ω → Ω → ℝ)
    (hconj : ∀ v, fenchelConjNonneg f v = (fStar v : EReal)) (ζ : Ω) (x : E) (η : ℝ)
    (hm : Measurable (fun ξ ↦ ell x ξ - lam * c ζ ξ)) :
    let h : Ω → ℝ := fun ξ ↦ ell x ξ - lam * c ζ ξ
    dualInnerObj ν lam beta ell c fStar ζ x η =
      (∫ u in Set.Ioo (0 : ℝ) 1,
        lam * beta * fStar (((ν.map h).quantile u - η) / (lam * beta))) + η := by
  intro h
  have : IsProbabilityMeasure (ν.map h) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hg : Continuous (fun t : ℝ ↦ lam * beta * fStar ((t - η) / (lam * beta))) :=
    continuous_const.mul ((continuous_fStar_of_conj hconj).comp
      ((continuous_id.sub continuous_const).div_const _))
  rw [dualInnerObj_def]
  congr 1
  rw [← integral_map hm.aemeasurable hg.aestronglyMeasurable]
  conv_lhs => rw [← Measure.map_quantile_volume_Ioo (ν.map h)]
  rw [integral_map (Measure.measurable_quantile _).aemeasurable hg.aestronglyMeasurable]

/-- Data-processing and inverse-CDF reformulation of inner strong duality: the inner primal
supremum, pushforward supremum, quantile supremum on `(0, 1)`, and `dualPsi` coincide. -/
theorem innerPrimalSup_eq_lawSup_eq_quantileSup_eq_dualPsi [IsProbabilityMeasure ν]
    (hlam : 0 < lam) (hbeta : 0 < beta) {ζ : Ω} {x : E} (hf : ConvexOn ℝ (Set.Ici 0) f)
    (hf1 : f 1 = 0) (hf0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    (hconj : ∀ v, fenchelConjNonneg f v = (fStar v : EReal))
    (hm : Measurable (fun ξ ↦ ell x ξ - lam * c ζ ξ))
    (hell : Integrable (fun ξ ↦ ell x ξ) ν) (hc : Integrable (fun ξ ↦ c ζ ξ) ν)
    (hfStar : ∀ η, Integrable (fun ξ ↦
      lam * beta * fStar ((ell x ξ - lam * c ζ ξ - η) / (lam * beta))) ν) :
    let h : Ω → ℝ := fun ξ ↦ ell x ξ - lam * c ζ ξ
    let μν : Measure ℝ := ν.map h
    let U : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
    innerPrimalSup ν lam beta ell c f ζ x =
      innerPrimalSup μν lam beta (fun _ t ↦ t) (fun _ _ ↦ 0) f (0 : ℝ) x ∧
    innerPrimalSup μν lam beta (fun _ t ↦ t) (fun _ _ ↦ 0) f (0 : ℝ) x =
      innerPrimalSup U lam beta (fun _ u ↦ μν.quantile u) (fun _ _ ↦ 0) f (0 : ℝ) x ∧
    innerPrimalSup U lam beta (fun _ u ↦ μν.quantile u) (fun _ _ ↦ 0) f (0 : ℝ) x =
      dualPsi ν lam beta ell c fStar ζ x := by
  intro h μν U
  have : IsProbabilityMeasure μν :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure U := ⟨by simp [U]⟩
  have hid_int : Integrable (fun t : ℝ ↦ t) μν :=
    (integrable_map_measure aestronglyMeasurable_id hm.aemeasurable).mpr
      (hell.sub (hc.const_mul lam))
  have hg_cont : ∀ η, Continuous (fun t : ℝ ↦ lam * beta * fStar ((t - η) / (lam * beta))) :=
    fun η ↦ continuous_const.mul ((continuous_fStar_of_conj hconj).comp
      ((continuous_id.sub continuous_const).div_const _))
  have hfStar_law : ∀ η, Integrable (fun t ↦ lam * beta * fStar ((t - lam * (0 : ℝ) - η) /
      (lam * beta))) μν := fun η ↦ by
    simpa only [mul_zero, sub_zero] using
      (integrable_map_measure (hg_cont η).aestronglyMeasurable hm.aemeasurable).mpr (hfStar η)
  have hfStar_q : ∀ η, Integrable (fun u ↦ lam * beta * fStar ((μν.quantile u - lam * (0 : ℝ) -
      η) / (lam * beta))) U := fun η ↦
    ((integrable_map_measure (hg_cont η).aestronglyMeasurable
      (Measure.measurable_quantile μν).aemeasurable).mp (by
        rw [Measure.map_quantile_volume_Ioo μν]
        exact (hfStar_law η).congr (ae_of_all _ fun t ↦ by simp))).congr
      (ae_of_all _ fun u ↦ by simp)
  have h1 := innerPrimalSup_eq_dualPsi hlam hbeta hf hf1 hf0 hconj hell hc hfStar
  have h2 := innerPrimalSup_eq_dualPsi (ell := fun _ (t : ℝ) ↦ t) (c := fun _ _ ↦ (0 : ℝ))
    hlam hbeta hf hf1 hf0 hconj hid_int (integrable_zero _ _ _) hfStar_law (ζ := (0 : ℝ)) (x := x)
  have h3 := innerPrimalSup_eq_dualPsi (ell := fun _ (u : ℝ) ↦ μν.quantile u)
    (c := fun _ _ ↦ (0 : ℝ)) hlam hbeta hf hf1 hf0 hconj
    ((Measure.integrableOn_quantile_iff μν).mpr hid_int) (integrable_zero _ _ _) hfStar_q
    (ζ := (0 : ℝ)) (x := x)
  have hd12 : dualPsi μν lam beta (fun _ t ↦ t) (fun _ _ ↦ 0) fStar (0 : ℝ) x =
      dualPsi ν lam beta ell c fStar ζ x := by
    rw [dualPsi_def, dualPsi_def]
    congr 1
    ext v
    refine exists_congr fun η ↦ ?_
    simp only [dualInnerObj_def, mul_zero, sub_zero]
    rw [integral_map hm.aemeasurable (hg_cont η).aestronglyMeasurable]
  have hd23 : dualPsi U lam beta (fun _ u ↦ μν.quantile u) (fun _ _ ↦ 0) fStar (0 : ℝ) x =
      dualPsi ν lam beta ell c fStar ζ x := by
    rw [dualPsi_def, dualPsi_def]
    congr 1
    ext v
    refine exists_congr fun η ↦ ?_
    dsimp only [U, μν, h]
    rw [dualInnerObj_eq_setIntegral_quantile lam beta ell c hconj ζ x η hm]
    simp only [dualInnerObj_def, mul_zero, sub_zero]
  exact ⟨h1.trans (h2.trans hd12).symm, (h2.trans hd12).trans (h3.trans hd23).symm, h3.trans hd23⟩

end InnerStrongDuality

end Papers.arxiv_2503_22923
