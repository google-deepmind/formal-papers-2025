module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakob R. Juergens, "Jackknife Variance
   Estimation for Hájek-Dominated Generalized U-Statistics", arXiv:2509.12356,
   https://arxiv.org/abs/2509.12356. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_12356.GenUStatAssumptions
public import Papers.arxiv_2509_12356.DNNHajekDominance

import PaperLib.Probability.Copula.Measure
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Papers.arxiv_2509_12356.HoeffdingDecomp
import Papers.arxiv_2509_12356.HoeffdingVariance
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Single-Scale DNN Selector Moments and First-Order Hoeffding Projection

Formalization of the single-scale distributional nearest-neighbor (DNN) selector-profile moments,
the explicit first-order Hoeffding projection representation and bias-variance bounds, asymptotic
Hájek dominance, and the row-wise $L^r$ square-LLN condition under standard Lean axioms.

## Main declarations

- `integral_dnnSelectorProfile_rpow`, `integral_dnnSelectorProfile_mul_rpow`: exact moments
  $\int q_s(u)^a\,\varphi(du)$ and $\int q_s(u)^a q_t(u)^b\,\varphi(du)$
  (`lem:dnn_selector_profile`).
- `dnnFirstProjTail`, `dnnFirstProjBias`, `measurable_dnnFirstProjTail`,
  `measurable_dnnFirstProjBias`, `hoeffdingKernel_one_dnnKernel_eq`,
  `hoeffdingProjVar_one_dnnKernel_eq`: first-order Hoeffding kernel decomposition
  $h_s^{(1)}(z) = q_s(x_1)\varepsilon + b_s(x_1)$ and orthogonal variance decomposition
  (`lem:psi_s_1`).

## Source correspondence

From `arXiv:2509.12356` (`Parts/Supp_DNN_HajekDominance.tex`,
`Parts/Supp_TDNN_Expectations.tex`) under standard Lean axioms:

- Lemma 16: `integral_dnnSelectorProfile_rpow`, `integral_dnnSelectorProfile_mul_rpow`.
- Lemma 13: `dnnFirstProjTail`, `dnnFirstProjBias`, `hoeffdingKernel_one_dnnKernel_eq`,
  `hoeffdingProjVar_one_dnnKernel_eq`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal unitInterval Topology

namespace Papers.arxiv_2509_12356

/-! ### 1. Selector Profile Moments (`lem:dnn_selector_profile`) -/

section SelectorProfileMoments

variable {k : ℕ} {φ : Measure (EuclideanSpace ℝ (Fin k))}
  {f μ σSq : EuclideanSpace ℝ (Fin k) → ℝ}
  {P_XY : Measure (EuclideanSpace ℝ (Fin k) × ℝ)}

/-- Exact cross-moment formula for powers of single-scale DNN selector profiles. -/
theorem integral_dnnSelectorProfile_mul_rpow
    (hM : IsNprModel φ f μ σSq P_XY) (x : EuclideanSpace ℝ (Fin k))
    {s t : ℕ} (_hs : 1 ≤ s) (_ht : 1 ≤ t) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (_hab : 0 < a + b) :
    ∫ u, dnnSelectorProfile φ s x u ^ a * dnnSelectorProfile φ t x u ^ b ∂φ =
      (a * ((s - 1 : ℕ) : ℝ) + b * ((t - 1 : ℕ) : ℝ) + 1)⁻¹ := by
  have := hM.prob_φ
  have hlaw : HasLaw (fun u ↦ φ.real (Metric.closedBall x (dist x u))) unitUniformMeasure φ :=
    ⟨(measurable_measureReal_closedBall_dist φ x).aemeasurable,
      hM.map_measureReal_closedBall_dist x⟩
  let F : ℝ → ℝ := fun y ↦ ((1 - y) ^ (s - 1)) ^ a * ((1 - y) ^ (t - 1)) ^ b
  have hF_meas : Measurable F :=
    (((continuous_const.sub continuous_id).pow (s - 1)).measurable.pow_const a).mul
      (((continuous_const.sub continuous_id).pow (t - 1)).measurable.pow_const b)
  have hcomp : ∫ u, dnnSelectorProfile φ s x u ^ a * dnnSelectorProfile φ t x u ^ b ∂φ =
      ∫ y, F y ∂unitUniformMeasure := by
    simp_rw [dnnSelectorProfile_apply]
    exact hlaw.integral_comp hF_meas.aestronglyMeasurable
  let p : ℝ := a * ((s - 1 : ℕ) : ℝ) + b * ((t - 1 : ℕ) : ℝ)
  have hp0 : 0 ≤ p :=
    add_nonneg (mul_nonneg ha (Nat.cast_nonneg _)) (mul_nonneg hb (Nat.cast_nonneg _))
  have hae : F =ᵐ[unitUniformMeasure] fun y ↦ (1 - y) ^ p := by
    filter_upwards [ae_mem_Ioo_unitUniformMeasure] with y hy
    have hy1 : 0 < 1 - y := sub_pos.mpr hy.2
    dsimp only [F, p]
    rw [← Real.rpow_natCast (1 - y) (s - 1), ← Real.rpow_natCast (1 - y) (t - 1),
      ← Real.rpow_mul hy1.le, ← Real.rpow_mul hy1.le,
      mul_comm ((s - 1 : ℕ) : ℝ) a, mul_comm ((t - 1 : ℕ) : ℝ) b, ← Real.rpow_add hy1]
  rw [hcomp, integral_congr_ae hae, integral_unitUniformMeasure,
    intervalIntegral.integral_comp_sub_left (fun z ↦ z ^ p) (1 : ℝ)]
  simp only [sub_self, sub_zero, integral_rpow (Or.inl (by linarith : (-1 : ℝ) < p))]
  rw [Real.one_rpow, Real.zero_rpow (by linarith : p + 1 ≠ 0), sub_zero, one_div]

/-- Exact moment formula for a power of the single-scale DNN selector profile. -/
theorem integral_dnnSelectorProfile_rpow
    (hM : IsNprModel φ f μ σSq P_XY) (x : EuclideanSpace ℝ (Fin k))
    {s : ℕ} (hs : 1 ≤ s) {a : ℝ} (ha : 0 < a) :
    ∫ u, dnnSelectorProfile φ s x u ^ a ∂φ = (a * ((s - 1 : ℕ) : ℝ) + 1)⁻¹ := by
  have h := integral_dnnSelectorProfile_mul_rpow hM x hs (le_refl 1) ha.le le_rfl
    (by linarith)
  simpa using h

end SelectorProfileMoments

/-! ### 2. First Hoeffding Projection, Orthogonality, and Bias Bound (`lem:psi_s_1`) -/

section FirstHoeffdingProjection

variable {k : ℕ} {φ : Measure (EuclideanSpace ℝ (Fin k))}
  {f μ σSq : EuclideanSpace ℝ (Fin k) → ℝ}
  {P_XY : Measure (EuclideanSpace ℝ (Fin k) × ℝ)}

/-- Expected remaining-sample contribution in the conditional expectation of `dnnKernel` given one
observation. -/
noncomputable def dnnFirstProjTail (φ : Measure (EuclideanSpace ℝ (Fin k)))
    (μ : EuclideanSpace ℝ (Fin k) → ℝ) (s : ℕ) (x u : EuclideanSpace ℝ (Fin k)) : ℝ :=
  if hs : 1 ≤ s then
    ∫ X' : Fin (s - 1) → EuclideanSpace ℝ (Fin k),
      ∑ j : Fin (s - 1),
        dnnSelector x
            (joinTuple hs (fun _ ↦ (u, (0 : ℝ))) (fun r ↦ (X' r, (0 : ℝ))))
            (Fin.cast (by omega) j.succ) *
          μ (X' j)
      ∂(Measure.pi fun _ : Fin (s - 1) ↦ φ)
  else 0

/-- Unfolding lemma for `dnnFirstProjTail`. -/
lemma dnnFirstProjTail_def (φ : Measure (EuclideanSpace ℝ (Fin k)))
    (μ : EuclideanSpace ℝ (Fin k) → ℝ) (s : ℕ) (x u : EuclideanSpace ℝ (Fin k)) :
    dnnFirstProjTail φ μ s x u =
      if hs : 1 ≤ s then
        ∫ X' : Fin (s - 1) → EuclideanSpace ℝ (Fin k),
          ∑ j : Fin (s - 1),
            dnnSelector x
                (joinTuple hs (fun _ ↦ (u, (0 : ℝ))) (fun r ↦ (X' r, (0 : ℝ))))
                (Fin.cast (by omega) j.succ) *
              μ (X' j)
          ∂(Measure.pi fun _ : Fin (s - 1) ↦ φ)
      else 0 := (rfl)

lemma dnnFirstProjTail_of_le (φ : Measure (EuclideanSpace ℝ (Fin k)))
    (μ : EuclideanSpace ℝ (Fin k) → ℝ) {s : ℕ} (hs : 1 ≤ s)
    (x u : EuclideanSpace ℝ (Fin k)) :
    dnnFirstProjTail φ μ s x u =
      ∫ X' : Fin (s - 1) → EuclideanSpace ℝ (Fin k),
        ∑ j : Fin (s - 1),
          dnnSelector x
              (joinTuple hs (fun _ ↦ (u, (0 : ℝ))) (fun r ↦ (X' r, (0 : ℝ))))
              (Fin.cast (by omega) j.succ) *
            μ (X' j)
        ∂(Measure.pi fun _ : Fin (s - 1) ↦ φ) := by
  rw [dnnFirstProjTail_def]; split_ifs; rfl

/-- Centered covariate bias term in the first-order Hoeffding projection of `dnnKernel`. -/
noncomputable def dnnFirstProjBias (φ : Measure (EuclideanSpace ℝ (Fin k)))
    (μ : EuclideanSpace ℝ (Fin k) → ℝ) (s : ℕ) (x u : EuclideanSpace ℝ (Fin k)) : ℝ :=
  if 1 ≤ s then
    μ u * dnnSelectorProfile φ s x u + dnnFirstProjTail φ μ s x u -
      (s : ℝ) * ∫ v, μ v * dnnSelectorProfile φ s x v ∂φ
  else 0

/-- Unfolding lemma for `dnnFirstProjBias`. -/
lemma dnnFirstProjBias_def (φ : Measure (EuclideanSpace ℝ (Fin k)))
    (μ : EuclideanSpace ℝ (Fin k) → ℝ) (s : ℕ) (x u : EuclideanSpace ℝ (Fin k)) :
    dnnFirstProjBias φ μ s x u =
      if 1 ≤ s then
        μ u * dnnSelectorProfile φ s x u + dnnFirstProjTail φ μ s x u -
          (s : ℝ) * ∫ v, μ v * dnnSelectorProfile φ s x v ∂φ
      else 0 := (rfl)

lemma dnnFirstProjBias_of_le (φ : Measure (EuclideanSpace ℝ (Fin k)))
    (μ : EuclideanSpace ℝ (Fin k) → ℝ) {s : ℕ} (hs : 1 ≤ s)
    (x u : EuclideanSpace ℝ (Fin k)) :
    dnnFirstProjBias φ μ s x u =
      μ u * dnnSelectorProfile φ s x u + dnnFirstProjTail φ μ s x u -
        (s : ℝ) * ∫ v, μ v * dnnSelectorProfile φ s x v ∂φ := by
  rw [dnnFirstProjBias_def]; split_ifs; rfl

/-- Borel measurability of `dnnFirstProjTail φ μ s x`. -/
theorem measurable_dnnFirstProjTail (φ : Measure (EuclideanSpace ℝ (Fin k))) [SigmaFinite φ]
    {μ : EuclideanSpace ℝ (Fin k) → ℝ} (hμ : Measurable μ) (s : ℕ)
    (x : EuclideanSpace ℝ (Fin k)) :
    Measurable (dnnFirstProjTail φ μ s x) := by
  by_cases hs : 1 ≤ s
  · rw [show dnnFirstProjTail φ μ s x = fun u ↦
        ∫ X' : Fin (s - 1) → EuclideanSpace ℝ (Fin k),
          ∑ j : Fin (s - 1),
            dnnSelector x
                (joinTuple hs (fun _ ↦ (u, (0 : ℝ))) (fun r ↦ (X' r, (0 : ℝ))))
                (Fin.cast (by omega) j.succ) *
              μ (X' j)
          ∂(Measure.pi fun _ : Fin (s - 1) ↦ φ) from
        funext (dnnFirstProjTail_of_le φ μ hs x)]
    let F : EuclideanSpace ℝ (Fin k) × (Fin (s - 1) → EuclideanSpace ℝ (Fin k)) → ℝ :=
      fun p ↦ ∑ j : Fin (s - 1),
        dnnSelector x (joinTuple hs (fun _ ↦ (p.1, (0 : ℝ))) (fun r ↦ (p.2 r, (0 : ℝ))))
          (Fin.cast (by omega) j.succ) * μ (p.2 j)
    have h1 : Measurable (fun p : EuclideanSpace ℝ (Fin k) ×
        (Fin (s - 1) → EuclideanSpace ℝ (Fin k)) ↦
        (fun _ : Fin 1 ↦ (p.1, (0 : ℝ)))) :=
      measurable_pi_iff.mpr fun _ ↦ measurable_fst.prodMk measurable_const
    have h2 : Measurable (fun p : EuclideanSpace ℝ (Fin k) ×
        (Fin (s - 1) → EuclideanSpace ℝ (Fin k)) ↦
        (fun r : Fin (s - 1) ↦ (p.2 r, (0 : ℝ)))) :=
      measurable_pi_iff.mpr fun r ↦ ((measurable_pi_apply r).comp measurable_snd).prodMk
        measurable_const
    have hjoin := (measurable_joinTuple hs).comp (h1.prodMk h2)
    have hF : Measurable F := Finset.measurable_sum _ fun j _ ↦
      ((measurable_dnnSelector x _).comp hjoin).mul
        (hμ.comp ((measurable_pi_apply j).comp measurable_snd))
    exact hF.stronglyMeasurable.integral_prod_right.measurable
  · have hzero : dnnFirstProjTail φ μ s x = fun _ ↦ 0 := funext fun u ↦ by
      rw [dnnFirstProjTail_def]; split_ifs; rfl
    rw [hzero]; exact measurable_const

/-- Borel measurability of `dnnFirstProjBias φ μ s x`. -/
theorem measurable_dnnFirstProjBias (φ : Measure (EuclideanSpace ℝ (Fin k))) [SigmaFinite φ]
    {μ : EuclideanSpace ℝ (Fin k) → ℝ} (hμ : Measurable μ) (s : ℕ)
    (x : EuclideanSpace ℝ (Fin k)) :
    Measurable (dnnFirstProjBias φ μ s x) := by
  by_cases hs : 1 ≤ s
  · rw [show dnnFirstProjBias φ μ s x = fun u ↦
        μ u * dnnSelectorProfile φ s x u + dnnFirstProjTail φ μ s x u -
          (s : ℝ) * ∫ v, μ v * dnnSelectorProfile φ s x v ∂φ from
        funext (dnnFirstProjBias_of_le φ μ hs x)]
    exact ((hμ.mul (measurable_dnnSelectorProfile φ s x)).add
      (measurable_dnnFirstProjTail φ hμ s x)).sub measurable_const
  · have hzero : dnnFirstProjBias φ μ s x = fun _ ↦ 0 := funext fun u ↦ by
      rw [dnnFirstProjBias_def]; split_ifs; rfl
    rw [hzero]; exact measurable_const

private lemma dnnSelector_eq_of_fst_eq {s : ℕ} (x : EuclideanSpace ℝ (Fin k))
    {D₁ D₂ : Fin s → EuclideanSpace ℝ (Fin k) × ℝ} (h : ∀ r, (D₁ r).1 = (D₂ r).1)
    (i : Fin s) : dnnSelector x D₁ i = dnnSelector x D₂ i := by
  simp only [dnnSelector_apply, show (fun r ↦ (D₁ r).1) = fun r ↦ (D₂ r).1 from funext h]

private lemma joinTuple_one_fst_eq {s : ℕ} (hs : 1 ≤ s) (z : EuclideanSpace ℝ (Fin k) × ℝ)
    (Z' : Fin (s - 1) → EuclideanSpace ℝ (Fin k) × ℝ) (r : Fin s) :
    (joinTuple hs (fun _ ↦ z) Z' r).1 =
      (joinTuple hs (fun _ ↦ (z.1, (0 : ℝ))) (fun j ↦ ((Z' j).1, (0 : ℝ))) r).1 := by
  rcases Nat.eq_zero_or_pos r.1 with hr0 | hrpos
  · have hr : r = Fin.castLE hs 0 := Fin.ext hr0
    rw [hr, joinTuple_castAdd, joinTuple_castAdd]
  · have hr : r = Fin.cast (Nat.add_sub_cancel' hs) (Fin.natAdd 1 ⟨r.1 - 1, by omega⟩) :=
      Fin.ext (by simp; omega)
    rw [hr, joinTuple_natAdd, joinTuple_natAdd]

/-- Product indicator expression for the first coordinate of `dnnSelector` on a joined sample. -/
lemma dnnSelector_joinTuple_zero_eq_prod_ite {s : ℕ} (hs : 1 ≤ s)
    (x u : EuclideanSpace ℝ (Fin k)) (X' : Fin (s - 1) → EuclideanSpace ℝ (Fin k)) :
    dnnSelector x (joinTuple hs (fun _ ↦ (u, (0 : ℝ))) (fun r ↦ (X' r, (0 : ℝ))))
        (Fin.castLE hs 0) =
      ∏ r : Fin (s - 1), if dist x u < dist x (X' r) then (1 : ℝ) else 0 := by
  classical
  have hiff : (∀ i : Fin s, i ≠ Fin.castLE hs 0 →
      dist x (joinTuple hs (fun _ ↦ (u, (0 : ℝ))) (fun r ↦ (X' r, (0 : ℝ)))
          (Fin.castLE hs 0)).1 <
        dist x (joinTuple hs (fun _ ↦ (u, (0 : ℝ))) (fun r ↦ (X' r, (0 : ℝ))) i).1) ↔
      ∀ r : Fin (s - 1), dist x u < dist x (X' r) := by
    rw [joinTuple_castAdd]
    constructor
    · intro h r
      have hi_ne : Fin.cast (Nat.add_sub_cancel' hs) (Fin.natAdd 1 r) ≠ Fin.castLE hs 0 := by
        intro heq; have := congrArg Fin.val heq; simp at this
      have hlt := h _ hi_ne
      rwa [joinTuple_natAdd] at hlt
    · intro h i hi_ne
      have hi0 : 0 < i.1 := by
        rcases Nat.eq_zero_or_pos i.1 with h0 | hpos
        · exact absurd (Fin.ext h0) hi_ne
        · exact hpos
      have hi_eq : i = Fin.cast (Nat.add_sub_cancel' hs) (Fin.natAdd 1 ⟨i.1 - 1, by omega⟩) :=
        Fin.ext (by simp; omega)
      rw [hi_eq, joinTuple_natAdd]
      exact h ⟨i.1 - 1, by omega⟩
  rw [dnnSelector_eq_ite_lt]
  split_ifs with h1
  · exact (Finset.prod_eq_one fun r _ ↦ by simp [hiff.mp h1 r]).symm
  · have h2 : ¬ ∀ r : Fin (s - 1), dist x u < dist x (X' r) := fun hr ↦ h1 (hiff.mpr hr)
    push Not at h2
    rcases h2 with ⟨r, hr⟩
    exact (Finset.prod_eq_zero (Finset.mem_univ r) (by simp [not_lt.mpr hr])).symm

/-- Expected first-coordinate selector weight equals `dnnSelectorProfile`. -/
lemma integral_dnnSelector_joinTuple_zero_eq_profile
    (hM : IsNprModel φ f μ σSq P_XY) {s : ℕ} (hs : 1 ≤ s)
    (x u : EuclideanSpace ℝ (Fin k)) :
    ∫ X' : Fin (s - 1) → EuclideanSpace ℝ (Fin k),
      dnnSelector x (joinTuple hs (fun _ ↦ (u, (0 : ℝ))) (fun r ↦ (X' r, (0 : ℝ))))
        (Fin.castLE hs 0) ∂(Measure.pi fun _ : Fin (s - 1) ↦ φ) =
      dnnSelectorProfile φ s x u := by
  have := hM.prob_φ
  simp_rw [dnnSelector_joinTuple_zero_eq_prod_ite hs x u]
  rw [integral_fintype_prod_eq_pow
    (fun v : EuclideanSpace ℝ (Fin k) ↦ if dist x u < dist x v then (1 : ℝ) else 0),
    Fintype.card_fin]
  have hsingle : (∫ v : EuclideanSpace ℝ (Fin k),
      if dist x u < dist x v then (1 : ℝ) else 0 ∂φ) =
      1 - φ.real (Metric.closedBall x (dist x u)) := by
    have hind : (fun v : EuclideanSpace ℝ (Fin k) ↦
        if dist x u < dist x v then (1 : ℝ) else 0) =
        (Metric.closedBall x (dist x u))ᶜ.indicator (fun _ ↦ (1 : ℝ)) := by
      ext v; by_cases hv : dist x u < dist x v
      · have hmem : v ∈ (Metric.closedBall x (dist x u))ᶜ := by
          simp [Metric.mem_closedBall, dist_comm, hv]
        simp [hv, hmem]
      · have hmem : v ∉ (Metric.closedBall x (dist x u))ᶜ := by
          simp [Metric.mem_closedBall, dist_comm, not_lt.mp hv]
        simp [hv, hmem]
    rw [hind, integral_indicator measurableSet_closedBall.compl, setIntegral_const, smul_eq_mul,
      mul_one, probReal_compl_eq_one_sub measurableSet_closedBall]
  rw [hsingle, dnnSelectorProfile_apply]

/-- Integrability of the weighted `μ` summand on a joined sample. -/
lemma integrable_joinTuple_mul_mu (hM : IsNprModel φ f μ σSq P_XY) {s : ℕ} (hs : 1 ≤ s)
    (x u : EuclideanSpace ℝ (Fin k)) (j : Fin (s - 1)) :
    Integrable (fun X' : Fin (s - 1) → EuclideanSpace ℝ (Fin k) ↦
      dnnSelector x (joinTuple hs (fun _ ↦ (u, (0 : ℝ))) (fun r ↦ (X' r, (0 : ℝ))))
        (Fin.cast (by omega) j.succ) * μ (X' j))
      (Measure.pi fun _ : Fin (s - 1) ↦ φ) := by
  have := hM.prob_φ
  have hμj : Integrable (fun X' : Fin (s - 1) → EuclideanSpace ℝ (Fin k) ↦ μ (X' j))
      (Measure.pi fun _ ↦ φ) :=
    (measurePreserving_eval (fun _ : Fin (s - 1) ↦ φ) j).integrable_comp_of_integrable
      hM.integrable_mu
  have hm_join : Measurable (fun X' : Fin (s - 1) → EuclideanSpace ℝ (Fin k) ↦
      joinTuple hs (fun _ ↦ (u, (0 : ℝ))) (fun r ↦ (X' r, (0 : ℝ)))) :=
    (measurable_joinTuple hs).comp (measurable_const.prodMk
      (measurable_pi_iff.mpr fun r ↦ (measurable_pi_apply r).prodMk measurable_const))
  refine hμj.bdd_mul (c := (1 : ℝ))
    ((measurable_dnnSelector x _).comp hm_join).aestronglyMeasurable
    (Eventually.of_forall fun X' ↦ ?_)
  rw [Real.norm_of_nonneg (dnnSelector_nonneg x _ _)]
  exact dnnSelector_le_one x _ _

private lemma integral_joinTuple_succ_mul_Y (hM : IsNprModel φ f μ σSq P_XY) {s : ℕ}
    (hs : 1 ≤ s) (x : EuclideanSpace ℝ (Fin k)) (z : EuclideanSpace ℝ (Fin k) × ℝ)
    (j : Fin (s - 1)) :
    ∫ Z' : Fin (s - 1) → EuclideanSpace ℝ (Fin k) × ℝ,
      dnnSelector x (joinTuple hs (fun _ ↦ z) Z') (Fin.cast (by omega) j.succ) * (Z' j).2
      ∂(Measure.pi fun _ : Fin (s - 1) ↦ P_XY) =
      ∫ X' : Fin (s - 1) → EuclideanSpace ℝ (Fin k),
        dnnSelector x (joinTuple hs (fun _ ↦ (z.1, (0 : ℝ))) (fun r ↦ (X' r, (0 : ℝ))))
          (Fin.cast (by omega) j.succ) * μ (X' j)
        ∂(Measure.pi fun _ : Fin (s - 1) ↦ φ) := by
  have := hM.prob_φ; have := hM.prob_P_XY
  let π_P : Measure (Fin (s - 1) → EuclideanSpace ℝ (Fin k) × ℝ) := Measure.pi fun _ ↦ P_XY
  let π_rest : Measure ({r : Fin (s - 1) // r ≠ j} → EuclideanSpace ℝ (Fin k) × ℝ) :=
    Measure.pi fun _ ↦ P_XY
  let eSplit := Equiv.piSplitAt j (fun _ : Fin (s - 1) ↦ EuclideanSpace ℝ (Fin k) × ℝ)
  have hmp : MeasurePreserving eSplit π_P (P_XY.prod π_rest) :=
    TauCeti.measurePreserving_piSplitAt (fun _ ↦ P_XY) j
  let reassemble : ({r : Fin (s - 1) // r ≠ j} → EuclideanSpace ℝ (Fin k) × ℝ) →
      EuclideanSpace ℝ (Fin k) → (Fin (s - 1) → EuclideanSpace ℝ (Fin k) × ℝ) :=
    fun w v r ↦ if h : r = j then (v, (0 : ℝ)) else ((w ⟨r, h⟩).1, (0 : ℝ))
  have hreass_meas : Measurable (fun q : (EuclideanSpace ℝ (Fin k) × ℝ) ×
      ({r : Fin (s - 1) // r ≠ j} → EuclideanSpace ℝ (Fin k) × ℝ) ↦
      reassemble q.2 q.1.1) := by
    refine measurable_pi_iff.mpr fun r ↦ ?_
    by_cases h : r = j
    · simp only [reassemble, h, ↓reduceDIte]
      exact (measurable_fst.comp measurable_fst).prodMk measurable_const
    · simp only [reassemble, h, ↓reduceDIte]
      exact (measurable_fst.comp ((measurable_pi_apply (⟨r, h⟩ : {r // r ≠ j})).comp
        measurable_snd)).prodMk measurable_const
  let G₁ : (EuclideanSpace ℝ (Fin k) × ℝ) ×
      ({r : Fin (s - 1) // r ≠ j} → EuclideanSpace ℝ (Fin k) × ℝ) → ℝ :=
    fun q ↦ dnnSelector x (joinTuple hs (fun _ ↦ (z.1, (0 : ℝ))) (reassemble q.2 q.1.1))
      (Fin.cast (by omega) j.succ) * q.1.2
  let G₂ : (EuclideanSpace ℝ (Fin k) × ℝ) ×
      ({r : Fin (s - 1) // r ≠ j} → EuclideanSpace ℝ (Fin k) × ℝ) → ℝ :=
    fun q ↦ dnnSelector x (joinTuple hs (fun _ ↦ (z.1, (0 : ℝ))) (reassemble q.2 q.1.1))
      (Fin.cast (by omega) j.succ) * μ q.1.1
  have hjoin_meas : Measurable (fun q : (EuclideanSpace ℝ (Fin k) × ℝ) ×
      ({r : Fin (s - 1) // r ≠ j} → EuclideanSpace ℝ (Fin k) × ℝ) ↦
      joinTuple hs (fun _ ↦ (z.1, (0 : ℝ))) (reassemble q.2 q.1.1)) :=
    (measurable_joinTuple hs).comp (measurable_const.prodMk hreass_meas)
  have hsel_meas : Measurable (fun q : (EuclideanSpace ℝ (Fin k) × ℝ) ×
      ({r : Fin (s - 1) // r ≠ j} → EuclideanSpace ℝ (Fin k) × ℝ) ↦
      dnnSelector x (joinTuple hs (fun _ ↦ (z.1, (0 : ℝ))) (reassemble q.2 q.1.1))
        (Fin.cast (by omega) j.succ)) :=
    (measurable_dnnSelector x _).comp hjoin_meas
  have hG₁_int : Integrable G₁ (P_XY.prod π_rest) := by
    refine (hM.integrable_Y.comp_fst π_rest).bdd_mul (c := (1 : ℝ))
      hsel_meas.aestronglyMeasurable (Eventually.of_forall fun q ↦ ?_)
    rw [Real.norm_of_nonneg (dnnSelector_nonneg x _ _)]
    exact dnnSelector_le_one x _ _
  have hG₂_int : Integrable G₂ (P_XY.prod π_rest) := by
    refine ((hM.memLp_mu_fst.integrable one_le_two).comp_fst π_rest).bdd_mul (c := (1 : ℝ))
      hsel_meas.aestronglyMeasurable (Eventually.of_forall fun q ↦ ?_)
    rw [Real.norm_of_nonneg (dnnSelector_nonneg x _ _)]
    exact dnnSelector_le_one x _ _
  have heq₁ : ∫ Z' : Fin (s - 1) → EuclideanSpace ℝ (Fin k) × ℝ,
      dnnSelector x (joinTuple hs (fun _ ↦ z) Z') (Fin.cast (by omega) j.succ) * (Z' j).2 ∂π_P =
      ∫ q, G₁ q ∂(P_XY.prod π_rest) := by
    rw [← hmp.hasLaw.integral_comp hG₁_int.aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun Z' ↦ ?_)
    have heq_sel : dnnSelector x (joinTuple hs (fun _ ↦ z) Z') (Fin.cast (by omega) j.succ) =
        dnnSelector x (joinTuple hs (fun _ ↦ (z.1, (0 : ℝ)))
          (reassemble (eSplit Z').2 (eSplit Z').1.1)) (Fin.cast (by omega) j.succ) := by
      refine dnnSelector_eq_of_fst_eq x (fun r ↦ ?_) _
      rw [joinTuple_one_fst_eq hs z Z' r]
      have hre : (fun j' ↦ ((Z' j').1, (0 : ℝ))) = reassemble (eSplit Z').2 (eSplit Z').1.1 := by
        ext r'
        · dsimp only [reassemble, eSplit]; split_ifs with h <;> simp [h]
        · dsimp only [reassemble]; split_ifs <;> rfl
      rw [hre]
    simp only [Function.comp_apply, G₁]
    rw [heq_sel]; rfl
  have heq₂ : ∫ Z' : Fin (s - 1) → EuclideanSpace ℝ (Fin k) × ℝ,
      dnnSelector x (joinTuple hs (fun _ ↦ z) Z') (Fin.cast (by omega) j.succ) *
        μ (Z' j).1 ∂π_P =
      ∫ q, G₂ q ∂(P_XY.prod π_rest) := by
    rw [← hmp.hasLaw.integral_comp hG₂_int.aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun Z' ↦ ?_)
    have heq_sel : dnnSelector x (joinTuple hs (fun _ ↦ z) Z') (Fin.cast (by omega) j.succ) =
        dnnSelector x (joinTuple hs (fun _ ↦ (z.1, (0 : ℝ)))
          (reassemble (eSplit Z').2 (eSplit Z').1.1)) (Fin.cast (by omega) j.succ) := by
      refine dnnSelector_eq_of_fst_eq x (fun r ↦ ?_) _
      rw [joinTuple_one_fst_eq hs z Z' r]
      have hre : (fun j' ↦ ((Z' j').1, (0 : ℝ))) = reassemble (eSplit Z').2 (eSplit Z').1.1 := by
        ext r'
        · dsimp only [reassemble, eSplit]; split_ifs with h <;> simp [h]
        · dsimp only [reassemble]; split_ifs <;> rfl
      rw [hre]
    simp only [Function.comp_apply, G₂]
    rw [heq_sel]; rfl
  have hmid : ∫ q, G₁ q ∂(P_XY.prod π_rest) = ∫ q, G₂ q ∂(P_XY.prod π_rest) := by
    rw [integral_prod_symm _ hG₁_int, integral_prod_symm _ hG₂_int]
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    let g_w : EuclideanSpace ℝ (Fin k) → ℝ := fun v ↦
      dnnSelector x (joinTuple hs (fun _ ↦ (z.1, (0 : ℝ))) (reassemble w v))
        (Fin.cast (by omega) j.succ)
    have hreass_w : Measurable (fun v : EuclideanSpace ℝ (Fin k) ↦ reassemble w v) := by
      refine measurable_pi_iff.mpr fun r ↦ ?_
      by_cases h : r = j
      · have hr : (fun v ↦ reassemble w v r) = fun v ↦ (v, (0 : ℝ)) :=
          funext fun v ↦ by simp [reassemble, h]
        rw [hr]; exact measurable_id.prodMk measurable_const
      · have hr : (fun v ↦ reassemble w v r) = fun _ ↦ ((w ⟨r, h⟩).1, (0 : ℝ)) :=
          funext fun v ↦ by simp [reassemble, h]
        rw [hr]; exact measurable_const
    have hg_meas : Measurable g_w :=
      (measurable_dnnSelector x _).comp ((measurable_joinTuple hs).comp
        (measurable_const.prodMk hreass_w))
    have hg_bdd : ∃ C, ∀ v, |g_w v| ≤ C :=
      ⟨1, fun v ↦ by rw [abs_of_nonneg (dnnSelector_nonneg x _ _)]; exact dnnSelector_le_one x _ _⟩
    change ∫ y : EuclideanSpace ℝ (Fin k) × ℝ, g_w y.1 * y.2 ∂P_XY =
      ∫ y : EuclideanSpace ℝ (Fin k) × ℝ, g_w y.1 * μ y.1 ∂P_XY
    rw [hM.integral_mul_Y_eq hg_meas hg_bdd]
    exact (hM.measurePreserving_fst.hasLaw.integral_comp
      (hg_meas.mul hM.measurable_mu).aestronglyMeasurable).symm
  have hpush : ∫ Z' : Fin (s - 1) → EuclideanSpace ℝ (Fin k) × ℝ,
      dnnSelector x (joinTuple hs (fun _ ↦ z) Z') (Fin.cast (by omega) j.succ) *
        μ (Z' j).1 ∂π_P =
      ∫ X' : Fin (s - 1) → EuclideanSpace ℝ (Fin k),
        dnnSelector x (joinTuple hs (fun _ ↦ (z.1, (0 : ℝ))) (fun r ↦ (X' r, (0 : ℝ))))
          (Fin.cast (by omega) j.succ) * μ (X' j)
        ∂(Measure.pi fun _ : Fin (s - 1) ↦ φ) := by
    have hlaw_fst : HasLaw (fun (Z' : Fin (s - 1) → EuclideanSpace ℝ (Fin k) × ℝ) r ↦ (Z' r).1)
        (Measure.pi fun _ : Fin (s - 1) ↦ φ) π_P :=
      hasLaw_pi_fst hM (iIndepFun_pi fun _ ↦ measurable_id.aemeasurable)
        (fun r ↦ (measurePreserving_eval (fun _ : Fin (s - 1) ↦ P_XY) r).hasLaw)
    have hint_phi := integrable_joinTuple_mul_mu hM hs x z.1 j
    have hcongr : (fun Z' : Fin (s - 1) → EuclideanSpace ℝ (Fin k) × ℝ ↦
        dnnSelector x (joinTuple hs (fun _ ↦ z) Z') (Fin.cast (by omega) j.succ) * μ (Z' j).1) =
        fun Z' ↦ dnnSelector x (joinTuple hs (fun _ ↦ (z.1, (0 : ℝ)))
          (fun r ↦ ((Z' r).1, (0 : ℝ)))) (Fin.cast (by omega) j.succ) * μ (Z' j).1 :=
      funext fun Z' ↦ congrArg (· * μ (Z' j).1)
        (dnnSelector_eq_of_fst_eq x (joinTuple_one_fst_eq hs z Z') _)
    rw [hcongr]
    exact hlaw_fst.integral_comp hint_phi.aestronglyMeasurable
  exact heq₁.trans (hmid.trans (heq₂.symm.trans hpush))

/-- Exact representation of the first-order Hoeffding projection of `dnnKernel` (`lem:psi_s_1`):
$h_s^{(1)}(x; z) = q_s(z_1)(z_2 - \mu(z_1)) + b_s(z_1)$ for $s \ge 1$. -/
theorem hoeffdingKernel_one_dnnKernel_eq (hM : IsNprModel φ f μ σSq P_XY)
    (x : EuclideanSpace ℝ (Fin k)) {s : ℕ} (hs : 1 ≤ s)
    (z : EuclideanSpace ℝ (Fin k) × ℝ) :
    hoeffdingKernel P_XY (Measure.dirac ()) s (dnnKernel x) 1 (fun _ ↦ z) =
      dnnSelectorProfile φ s x z.1 * (z.2 - μ z.1) + dnnFirstProjBias φ μ s x z.1 := by
  have := hM.prob_φ; have := hM.prob_P_XY
  let π_P : Measure (Fin (s - 1) → EuclideanSpace ℝ (Fin k) × ℝ) := Measure.pi fun _ ↦ P_XY
  let eFin : Fin ((s - 1) + 1) ≃ Fin s := finCongr (by omega)
  have he0 : eFin 0 = Fin.castLE hs 0 := Fin.ext rfl
  have hesucc : ∀ j : Fin (s - 1), eFin j.succ = Fin.cast (by omega) j.succ := fun _ ↦ Fin.ext rfl
  have hsplit_fun : (fun Z' : Fin (s - 1) → EuclideanSpace ℝ (Fin k) × ℝ ↦
      dnnKernel x (joinTuple hs (fun _ ↦ z) Z') ()) = fun Z' ↦
      dnnSelector x (joinTuple hs (fun _ ↦ z) Z') (Fin.castLE hs 0) * z.2 +
        ∑ j : Fin (s - 1), dnnSelector x (joinTuple hs (fun _ ↦ z) Z')
          (Fin.cast (by omega) j.succ) * (Z' j).2 := by
    ext Z'
    rw [dnnKernel_eq_sum, ← eFin.sum_comp, Fin.sum_univ_succ, he0]
    simp only [hesucc]
    rw [joinTuple_castAdd]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj_eq : Fin.cast (by omega) j.succ =
        Fin.cast (Nat.add_sub_cancel' hs) (Fin.natAdd 1 j) := Fin.ext (by simp; omega)
    rw [hj_eq, joinTuple_natAdd]
  have hm_join : Measurable (fun Z' : Fin (s - 1) → EuclideanSpace ℝ (Fin k) × ℝ ↦
      joinTuple hs (fun _ ↦ z) Z') :=
    (measurable_joinTuple hs).comp (measurable_const.prodMk measurable_id)
  have h0_int : Integrable (fun Z' : Fin (s - 1) → EuclideanSpace ℝ (Fin k) × ℝ ↦
      dnnSelector x (joinTuple hs (fun _ ↦ z) Z') (Fin.castLE hs 0) * z.2) π_P := by
    refine (integrable_const z.2).bdd_mul (c := (1 : ℝ))
      ((measurable_dnnSelector x _).comp hm_join).aestronglyMeasurable
      (Eventually.of_forall fun Z' ↦ ?_)
    rw [Real.norm_of_nonneg (dnnSelector_nonneg x _ _)]
    exact dnnSelector_le_one x _ _
  have hj_int : ∀ j : Fin (s - 1),
      Integrable (fun Z' : Fin (s - 1) → EuclideanSpace ℝ (Fin k) × ℝ ↦
        dnnSelector x (joinTuple hs (fun _ ↦ z) Z') (Fin.cast (by omega) j.succ) * (Z' j).2)
        π_P := fun j ↦ by
    have hYj : Integrable (fun Z' : Fin (s - 1) → EuclideanSpace ℝ (Fin k) × ℝ ↦ (Z' j).2)
        π_P :=
      (measurePreserving_eval (fun _ ↦ P_XY) j).integrable_comp_of_integrable hM.integrable_Y
    refine hYj.bdd_mul (c := (1 : ℝ))
      ((measurable_dnnSelector x _).comp hm_join).aestronglyMeasurable
      (Eventually.of_forall fun Z' ↦ ?_)
    rw [Real.norm_of_nonneg (dnnSelector_nonneg x _ _)]
    exact dnnSelector_le_one x _ _
  have hsum_int := integrable_finset_sum_fun (Finset.univ : Finset (Fin (s - 1)))
    fun j _ ↦ hj_int j
  have hI0 : ∫ Z', dnnSelector x (joinTuple hs (fun _ ↦ z) Z') (Fin.castLE hs 0) * z.2 ∂π_P =
      dnnSelectorProfile φ s x z.1 * z.2 := by
    rw [integral_mul_const]
    congr 1
    have hcongr : (fun Z' : Fin (s - 1) → EuclideanSpace ℝ (Fin k) × ℝ ↦
        dnnSelector x (joinTuple hs (fun _ ↦ z) Z') (Fin.castLE hs 0)) =
        fun Z' ↦ dnnSelector x (joinTuple hs (fun _ ↦ (z.1, (0 : ℝ)))
          (fun r ↦ ((Z' r).1, (0 : ℝ)))) (Fin.castLE hs 0) :=
      funext fun Z' ↦ dnnSelector_eq_of_fst_eq x (joinTuple_one_fst_eq hs z Z') _
    have hlaw_fst : HasLaw (fun (Z' : Fin (s - 1) → EuclideanSpace ℝ (Fin k) × ℝ) r ↦ (Z' r).1)
        (Measure.pi fun _ : Fin (s - 1) ↦ φ) π_P :=
      hasLaw_pi_fst hM (iIndepFun_pi fun _ ↦ measurable_id.aemeasurable)
        (fun r ↦ (measurePreserving_eval (fun _ : Fin (s - 1) ↦ P_XY) r).hasLaw)
    have hm_phi : Measurable (fun X' : Fin (s - 1) → EuclideanSpace ℝ (Fin k) ↦
        dnnSelector x (joinTuple hs (fun _ ↦ (z.1, (0 : ℝ))) (fun r ↦ (X' r, (0 : ℝ))))
          (Fin.castLE hs 0)) :=
      (measurable_dnnSelector x _).comp ((measurable_joinTuple hs).comp
        (measurable_const.prodMk (measurable_pi_iff.mpr fun r ↦
          (measurable_pi_apply r).prodMk measurable_const)))
    rw [hcongr]
    exact (hlaw_fst.integral_comp hm_phi.aestronglyMeasurable).trans
      (integral_dnnSelector_joinTuple_zero_eq_profile hM hs x z.1)
  have hItail : ∫ Z', ∑ j : Fin (s - 1),
      dnnSelector x (joinTuple hs (fun _ ↦ z) Z') (Fin.cast (by omega) j.succ) * (Z' j).2 ∂π_P =
      dnnFirstProjTail φ μ s x z.1 := by
    rw [integral_finset_sum_fun _ fun j _ ↦ hj_int j,
      Finset.sum_congr rfl fun j _ ↦ integral_joinTuple_succ_mul_Y hM hs x z j,
      dnnFirstProjTail_of_le φ μ hs,
      ← integral_finset_sum_fun Finset.univ fun j _ ↦ integrable_joinTuple_mul_mu hM hs x z.1 j]
  have hprod_eq : (∫ p : (Fin (s - 1) → EuclideanSpace ℝ (Fin k) × ℝ) × Unit,
      dnnKernel x (joinTuple hs (fun _ ↦ z) p.1) p.2 ∂(π_P.prod (Measure.dirac ()))) =
      ∫ Z' : Fin (s - 1) → EuclideanSpace ℝ (Fin k) × ℝ,
        dnnKernel x (joinTuple hs (fun _ ↦ z) Z') () ∂π_P := by
    have hfun_eq : (fun p : (Fin (s - 1) → EuclideanSpace ℝ (Fin k) × ℝ) × Unit ↦
        dnnKernel x (joinTuple hs (fun _ ↦ z) p.1) p.2) =
        fun p ↦ dnnKernel x (joinTuple hs (fun _ ↦ z) p.1) () := funext fun _ ↦ rfl
    have hmp_fst : MeasurePreserving Prod.fst (π_P.prod (Measure.dirac ())) π_P :=
      measurePreserving_fst
    have hm_ker : Measurable (fun Z' : Fin (s - 1) → EuclideanSpace ℝ (Fin k) × ℝ ↦
        dnnKernel x (joinTuple hs (fun _ ↦ z) Z') ()) :=
      (measurable_dnnKernel x).comp hm_join
    rw [hfun_eq]
    simpa only [Function.comp_apply] using
      hmp_fst.hasLaw.integral_comp hm_ker.aestronglyMeasurable
  rw [hoeffdingKernel_one, hoeffdingCondProj_of_le P_XY (Measure.dirac ()) hs, hprod_eq,
    hsplit_fun, integral_add h0_int hsum_int, hI0, hItail, integral_dnnKernel_eq hM x hs,
    dnnFirstProjBias_of_le φ μ hs]
  ring

/-- Square-integrability of the first-order Hoeffding bias `dnnFirstProjBias φ μ s x` under `φ`. -/
lemma memLp_dnnFirstProjBias (hM : IsNprModel φ f μ σSq P_XY)
    (x : EuclideanSpace ℝ (Fin k)) (s : ℕ) :
    MemLp (dnnFirstProjBias φ μ s x) 2 φ := by
  have := hM.prob_φ
  by_cases hs : 1 ≤ s
  · let π' : Measure (Fin (s - 1) → EuclideanSpace ℝ (Fin k)) := Measure.pi fun _ ↦ φ
    let C_tail : ℝ := ((s - 1 : ℕ) : ℝ) * ∫ v, |μ v| ∂φ
    have htail_bdd : ∀ u, |dnnFirstProjTail φ μ s x u| ≤ C_tail := fun u ↦ by
      rw [dnnFirstProjTail_of_le φ μ hs]
      have hint1 : Integrable (fun X' : Fin (s - 1) → EuclideanSpace ℝ (Fin k) ↦
          ∑ j : Fin (s - 1),
            dnnSelector x (joinTuple hs (fun _ ↦ (u, (0 : ℝ))) (fun r ↦ (X' r, (0 : ℝ))))
              (Fin.cast (by omega) j.succ) * μ (X' j)) π' :=
        integrable_finset_sum_fun _ fun j _ ↦ integrable_joinTuple_mul_mu hM hs x u j
      have hμ_int : ∀ j : Fin (s - 1),
          Integrable (fun X' : Fin (s - 1) → EuclideanSpace ℝ (Fin k) ↦ |μ (X' j)|) π' :=
        fun j ↦ ((measurePreserving_eval (fun _ : Fin (s - 1) ↦ φ) j).integrable_comp_of_integrable
          hM.integrable_mu).abs
      have hint2 : Integrable (fun X' : Fin (s - 1) → EuclideanSpace ℝ (Fin k) ↦
          ∑ j : Fin (s - 1), |μ (X' j)|) π' := integrable_finset_sum_fun _ fun j _ ↦ hμ_int j
      have hpt : ∀ X' : Fin (s - 1) → EuclideanSpace ℝ (Fin k),
          |∑ j : Fin (s - 1),
            dnnSelector x (joinTuple hs (fun _ ↦ (u, (0 : ℝ))) (fun r ↦ (X' r, (0 : ℝ))))
              (Fin.cast (by omega) j.succ) * μ (X' j)| ≤ ∑ j : Fin (s - 1), |μ (X' j)| :=
        fun X' ↦ (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul, abs_of_nonneg (dnnSelector_nonneg x _ _)]
          exact mul_le_of_le_one_left (abs_nonneg _) (dnnSelector_le_one x _ _))
      calc |∫ X', ∑ j : Fin (s - 1),
            dnnSelector x (joinTuple hs (fun _ ↦ (u, (0 : ℝ))) (fun r ↦ (X' r, (0 : ℝ))))
              (Fin.cast (by omega) j.succ) * μ (X' j) ∂π'|
          ≤ ∫ X', |∑ j : Fin (s - 1),
            dnnSelector x (joinTuple hs (fun _ ↦ (u, (0 : ℝ))) (fun r ↦ (X' r, (0 : ℝ))))
              (Fin.cast (by omega) j.succ) * μ (X' j)| ∂π' := abs_integral_le_integral_abs
        _ ≤ ∫ X', ∑ j : Fin (s - 1), |μ (X' j)| ∂π' := integral_mono hint1.abs hint2 hpt
        _ = ∑ j : Fin (s - 1), ∫ X', |μ (X' j)| ∂π' :=
            integral_finset_sum_fun _ fun j _ ↦ hμ_int j
        _ = C_tail := by
            have heval : ∀ j : Fin (s - 1), ∫ X', |μ (X' j)| ∂π' = ∫ v, |μ v| ∂φ := fun j ↦
              (measurePreserving_eval (fun _ : Fin (s - 1) ↦ φ) j).hasLaw.integral_comp
                (continuous_abs.measurable.comp hM.measurable_mu).aestronglyMeasurable
            simp_rw [heval, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            rfl
    have htail_lp : MemLp (dnnFirstProjTail φ μ s x) 2 φ :=
      MemLp.of_bound (measurable_dnnFirstProjTail φ hM.measurable_mu s x).aestronglyMeasurable
        C_tail (Eventually.of_forall fun u ↦ by rw [Real.norm_eq_abs]; exact htail_bdd u)
    have hqμ_lp : MemLp (fun u ↦ μ u * dnnSelectorProfile φ s x u) 2 φ := by
      refine hM.memLp_mu.mono
        (hM.measurable_mu.mul (measurable_dnnSelectorProfile φ s x)).aestronglyMeasurable
        (Eventually.of_forall fun u ↦ ?_)
      have hbd := dnnSelectorProfile_nonneg_le_one φ s x u
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hbd.1]
      exact mul_le_of_le_one_right (abs_nonneg _) hbd.2
    rw [show dnnFirstProjBias φ μ s x = fun u ↦
        μ u * dnnSelectorProfile φ s x u + dnnFirstProjTail φ μ s x u -
          (s : ℝ) * ∫ v, μ v * dnnSelectorProfile φ s x v ∂φ from
        funext (dnnFirstProjBias_of_le φ μ hs x)]
    exact (hqμ_lp.add htail_lp).sub (memLp_const _)
  · have hzero : dnnFirstProjBias φ μ s x = fun _ ↦ 0 := funext fun u ↦ by
      rw [dnnFirstProjBias_def]; split_ifs; rfl
    rw [hzero]; exact memLp_const 0

/-- Exact orthogonal decomposition of the first-order Hoeffding projection variance for
`dnnKernel`: $\zeta_{s,\omega}^1(x) = \int q_s(u)^2 \sigma_\varepsilon^2(u)\,\varphi(du) +
\int b_s(u)^2\,\varphi(du)$ for $s \ge 1$. -/
theorem hoeffdingProjVar_one_dnnKernel_eq (hM : IsNprModel φ f μ σSq P_XY)
    (x : EuclideanSpace ℝ (Fin k)) {s : ℕ} (hs : 1 ≤ s) :
    hoeffdingProjVar P_XY (Measure.dirac ()) s (dnnKernel x) 1 =
      (∫ u, dnnSelectorProfile φ s x u ^ 2 * σSq u ∂φ) +
        ∫ u, dnnFirstProjBias φ μ s x u ^ 2 ∂φ := by
  have := hM.prob_φ; have := hM.prob_P_XY
  have hm_k : Measurable (Function.uncurry (dnnKernel (s := s) x)) :=
    (measurable_dnnKernel x).comp measurable_fst
  have hk2 := memLp_hoeffdingKernel P_XY (Measure.dirac ()) hm_k (memLp_dnnKernel hM x s) 1
  have hk0 := integral_hoeffdingKernel_eq_zero P_XY (Measure.dirac ())
    ((memLp_dnnKernel hM x s).integrable one_le_two) 1
  have hmp1 : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1)
      (EuclideanSpace ℝ (Fin k) × ℝ)).symm P_XY
      (Measure.pi fun _ : Fin 1 ↦ P_XY) := (measurePreserving_funUnique P_XY (Fin 1)).symm
  have hvar_eq : hoeffdingProjVar P_XY (Measure.dirac ()) s (dnnKernel x) 1 =
      ∫ z : EuclideanSpace ℝ (Fin k) × ℝ,
        hoeffdingKernel P_XY (Measure.dirac ()) s (dnnKernel x) 1 (fun _ ↦ z) ^ 2 ∂P_XY := by
    rw [hoeffdingProjVar_def,
      variance_of_integral_eq_zero hk2.aestronglyMeasurable.aemeasurable hk0,
      ← hmp1.hasLaw.integral_comp hk2.integrable_sq.aestronglyMeasurable]
    rfl
  let q := dnnSelectorProfile φ s x
  let b := dnnFirstProjBias φ μ s x
  have hq_meas := measurable_dnnSelectorProfile φ s x
  have hb_meas := measurable_dnnFirstProjBias φ hM.measurable_mu s x
  have hq_bdd : ∃ C, ∀ u, |q u ^ 2| ≤ C := ⟨1, fun u ↦ by
    have hbd := dnnSelectorProfile_nonneg_le_one φ s x u
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ hbd.1 hbd.2⟩
  have hT1_int : Integrable (fun z : EuclideanSpace ℝ (Fin k) × ℝ ↦
      q z.1 ^ 2 * (z.2 - μ z.1) ^ 2) P_XY := by
    refine hM.integrable_err_sq.bdd_mul (c := (1 : ℝ))
      ((hq_meas.pow_const 2).comp measurable_fst).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ ?_)
    have hbd := dnnSelectorProfile_nonneg_le_one φ s x z.1
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ hbd.1 hbd.2
  have hqb_lp : MemLp (fun u ↦ 2 * (q u * b u)) 2 φ := by
    have hq_top : MemLp q ∞ φ := memLp_top_of_bound hq_meas.aestronglyMeasurable 1
      (Eventually.of_forall fun u ↦ by
        have hbd := dnnSelectorProfile_nonneg_le_one φ s x u
        rw [Real.norm_of_nonneg hbd.1]; exact hbd.2)
    exact (hq_top.mul (memLp_dnnFirstProjBias hM x s)).const_mul 2
  have hT2_int : Integrable (fun z : EuclideanSpace ℝ (Fin k) × ℝ ↦
      (2 * (q z.1 * b z.1)) * (z.2 - μ z.1)) P_XY :=
    (hqb_lp.comp_measurePreserving hM.measurePreserving_fst).integrable_mul hM.memLp_err
  have hT3_int : Integrable (fun z : EuclideanSpace ℝ (Fin k) × ℝ ↦ b z.1 ^ 2) P_XY :=
    ((memLp_dnnFirstProjBias hM x s).comp_measurePreserving
      hM.measurePreserving_fst).integrable_sq
  have hcross : ∫ z : EuclideanSpace ℝ (Fin k) × ℝ,
      (2 * (q z.1 * b z.1)) * (z.2 - μ z.1) ∂P_XY = 0 :=
    hM.integral_mul_err_eq_zero_of_integrable ((hq_meas.mul hb_meas).const_mul 2) hT2_int
  have hT1_eq : ∫ z : EuclideanSpace ℝ (Fin k) × ℝ, q z.1 ^ 2 * (z.2 - μ z.1) ^ 2 ∂P_XY =
      ∫ u, q u ^ 2 * σSq u ∂φ :=
    hM.integral_mul_err_sq_eq (hq_meas.pow_const 2) hq_bdd
  have hT3_eq : ∫ z : EuclideanSpace ℝ (Fin k) × ℝ, b z.1 ^ 2 ∂P_XY = ∫ u, b u ^ 2 ∂φ :=
    hM.measurePreserving_fst.hasLaw.integral_comp (hb_meas.pow_const 2).aestronglyMeasurable
  rw [hvar_eq]
  have hexp : (fun z : EuclideanSpace ℝ (Fin k) × ℝ ↦
      hoeffdingKernel P_XY (Measure.dirac ()) s (dnnKernel x) 1 (fun _ ↦ z) ^ 2) = fun z ↦
      q z.1 ^ 2 * (z.2 - μ z.1) ^ 2 +
        ((2 * (q z.1 * b z.1)) * (z.2 - μ z.1) + b z.1 ^ 2) := funext fun z ↦ by
    rw [hoeffdingKernel_one_dnnKernel_eq hM x hs z]; ring
  rw [hexp,
    integral_add (f := fun z : EuclideanSpace ℝ (Fin k) × ℝ ↦ q z.1 ^ 2 * (z.2 - μ z.1) ^ 2)
      (g := fun z ↦ (2 * (q z.1 * b z.1)) * (z.2 - μ z.1) + b z.1 ^ 2)
      hT1_int (hT2_int.add hT3_int),
    integral_add (f := fun z : EuclideanSpace ℝ (Fin k) × ℝ ↦
      (2 * (q z.1 * b z.1)) * (z.2 - μ z.1)) (g := fun z ↦ b z.1 ^ 2) hT2_int hT3_int,
    hT1_eq, hcross, zero_add, hT3_eq]

end FirstHoeffdingProjection

end Papers.arxiv_2509_12356
