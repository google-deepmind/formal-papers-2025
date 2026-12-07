module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lazaros Kanellopoulos, "Some continuity
   estimates for ruin probability and other ruin-related quantities", arXiv:2511.12218,
   https://arxiv.org/abs/2511.12218. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_12218.Deficit.Basic

import PaperLib.Probability.Renewal.IntegratedTail.Basic
import PaperLib.Probability.Renewal.PollaczekKhinchine.Volterra
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Cdf

/-!
# Defective Renewal Equation for the Deficit at Ruin

This module proves the Gerber–Goovaerts–Kaas / Willmot defective renewal equation for the
defective tail of the deficit at ruin (`deficitTail_eq_renewal`, eq. 16) in Section
3.2 of Lazaros Kanellopoulos, *"Some continuity estimates for ruin probability and other
ruin-related quantities"* (`arXiv:2511.12218v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2511.12218».deficitTail_eq_renewal`.

## Source correspondence

* Section 3.2, eqs. (16)–(17) (lines 348–358):
  `deficitTail_eq_renewal`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open PaperLib.MeasureTheory.Measure
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2511_12218

/-! ### Section 2: Gerber–Goovaerts–Kaas / Willmot Defective Renewal Equation -/

private def consPairSeq (p : (ℝ × ℝ) × (ℕ → ℝ × ℝ)) (n : ℕ) : ℝ × ℝ :=
  if n = 0 then p.1 else p.2 (n - 1)

private lemma measurable_consPairSeq : Measurable consPairSeq :=
  measurable_pi_iff.mpr fun n ↦ by
    dsimp only [consPairSeq]
    split_ifs
    · exact measurable_fst
    · exact (measurable_pi_apply _).comp measurable_snd

private lemma ruinStepMeasure_map_consPairSeq {lam : ℝ} (hlam : 0 < lam)
    (μX : Measure ℝ) [IsProbabilityMeasure μX] :
    (((expMeasure lam).prod μX).prod (ruinStepMeasure lam μX)).map consPairSeq =
      ruinStepMeasure lam μX := by
  let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  rw [ruinStepMeasure_def]
  refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
  classical
  let s' : Finset ℕ := s.preimage Nat.succ Nat.succ_injective.injOn
  have h_pre : consPairSeq ⁻¹' ((s : Set ℕ).pi t) =
      (if 0 ∈ s then t 0 else Set.univ) ×ˢ ((s' : Set ℕ).pi fun k ↦ t (k + 1)) := by
    ext ⟨p₀, z⟩
    simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, mem_prod, s', Finset.mem_preimage]
    refine ⟨fun h ↦ ⟨by split_ifs with h0; exacts [h 0 h0, trivial], fun k hk ↦ h (k + 1) hk⟩,
      fun ⟨h0, hs'⟩ n hn ↦ ?_⟩
    cases n with
    | zero => split_ifs at h0; exact h0
    | succ k => simpa [consPairSeq] using hs' k hn
  rw [Measure.map_apply measurable_consPairSeq (.pi s.countable_toSet fun _ _ ↦ ht _), h_pre,
    Measure.prod_prod, Measure.infinitePi_pi _ fun k _ ↦ ht (k + 1)]
  by_cases h0 : 0 ∈ s
  · have hs_eq : s = insert 0 (s'.map ⟨Nat.succ, Nat.succ_injective⟩) := by
      ext n; cases n <;> simp [s', h0]
    rw [ite_eq_left h0, hs_eq, Finset.prod_insert (by simp), Finset.prod_map]
    rfl
  · have hs_eq : s = s'.map ⟨Nat.succ, Nat.succ_injective⟩ := by
      ext n; cases n <;> simp [s', h0]
    rw [ite_eq_right h0, measure_univ, one_mul, hs_eq, Finset.prod_map]
    rfl

private def uncurriedTailSet (c y : ℝ) : Set (ℝ × (ℕ → ℝ × ℝ)) :=
  {q | q.2 ∈ stepDeficitTailSet c q.1 y}

private lemma measurableSet_uncurriedTailSet (c y : ℝ) :
    MeasurableSet (uncurriedTailSet c y) := by
  have h_eq : uncurriedTailSet c y = ⋃ n : ℕ,
      (⋂ k ∈ Finset.range n,
        {q : ℝ × (ℕ → ℝ × ℝ) | ruinStepWalk c q.2 k ≤ q.1}) ∩
        {q : ℝ × (ℕ → ℝ × ℝ) | q.1 < ruinStepWalk c q.2 n} ∩
        {q : ℝ × (ℕ → ℝ × ℝ) | y < ruinStepWalk c q.2 n - q.1} := by
    ext ⟨u, z⟩
    simp [uncurriedTailSet, mem_stepDeficitTailSet_iff, and_assoc]
  rw [h_eq]
  refine MeasurableSet.iUnion fun n ↦ ?_
  have hm : ∀ k, Measurable fun q : ℝ × (ℕ → ℝ × ℝ) ↦ ruinStepWalk c q.2 k :=
    fun k ↦ (measurable_ruinStepWalk_fun c k).comp measurable_snd
  exact ((Finset.measurableSet_biInter _ fun k _ ↦
    measurableSet_le (hm k) measurable_fst).inter
    (measurableSet_lt measurable_fst (hm n))).inter
    (measurableSet_lt measurable_const ((hm n).sub measurable_fst))

/-- Measurability of `stepDeficitTail lam μX c y` as a function of initial reserve `u`. -/
theorem measurable_stepDeficitTail {lam : ℝ} (hlam : 0 < lam)
    (μX : Measure ℝ) [IsProbabilityMeasure μX] (c y : ℝ) :
    Measurable (stepDeficitTail lam μX c y) := by
  let _ : IsProbabilityMeasure (ruinStepMeasure lam μX) :=
    isProbabilityMeasure_ruinStepMeasure hlam μX
  rw [stepDeficitTail_def]
  exact (measurable_measure_prodMk_left (ν := ruinStepMeasure lam μX)
    (measurableSet_uncurriedTailSet c y)).ennreal_toReal

/-- Unit-interval bounds `0 ≤ stepDeficitTail lam μX c y u ≤ 1`. -/
theorem stepDeficitTail_bounds {lam : ℝ} (hlam : 0 < lam)
    (μX : Measure ℝ) [IsProbabilityMeasure μX] (c y u : ℝ) :
    0 ≤ stepDeficitTail lam μX c y u ∧ stepDeficitTail lam μX c y u ≤ 1 := by
  let _ : IsProbabilityMeasure (ruinStepMeasure lam μX) :=
    isProbabilityMeasure_ruinStepMeasure hlam μX
  rw [stepDeficitTail_apply]
  exact ⟨measureReal_nonneg, measureReal_le_one⟩

private lemma stepDeficitTail_le_one_sub_surv {lam : ℝ} (hlam : 0 < lam)
    (μX : Measure ℝ) [IsProbabilityMeasure μX] (c y u : ℝ) :
    stepDeficitTail lam μX c y u ≤ 1 - ruinStepSurv lam μX c u := by
  let _ : IsProbabilityMeasure (ruinStepMeasure lam μX) :=
    isProbabilityMeasure_ruinStepMeasure hlam μX
  rw [stepDeficitTail_apply, ruinStepSurv_apply, ← probReal_compl_eq_one_sub
    (measurableSet_ruinStepSurvSet c u), ← union_stepDeficitCdfSet_stepDeficitTailSet c u y]
  exact measureReal_mono Set.subset_union_right

private lemma stepDeficitTail_one_step {lam c u y : ℝ} {μX : Measure ℝ} [IsProbabilityMeasure μX]
    (hlam : 0 < lam) (hc : 0 < c) (hu : 0 ≤ u) (hy : 0 ≤ y) :
    stepDeficitTail lam μX c y u =
      (lam / c) * Real.exp ((lam / c) * u) *
        ∫ v in Set.Ioi u, Real.exp (-(lam / c) * v) *
          (μX.real (Set.Ioi (v + y)) +
            ∫ x in Set.Iic v, stepDeficitTail lam μX c y (v - x) ∂μX) := by
  let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  let _ : IsProbabilityMeasure (ruinStepMeasure lam μX) :=
    isProbabilityMeasure_ruinStepMeasure hlam μX
  let μ_step := (expMeasure lam).prod μX
  have h_cons_map := ruinStepMeasure_map_consPairSeq hlam μX
  have h_pre : consPairSeq ⁻¹' stepDeficitTailSet c u y =
      {q : (ℝ × ℝ) × (ℕ → ℝ × ℝ) |
        (u + c * q.1.1 + y < q.1.2) ∨
          (q.1.2 ≤ u + c * q.1.1 ∧
            q.2 ∈ stepDeficitTailSet c (u + c * q.1.1 - q.1.2) y)} := by
    ext ⟨⟨t₁, x₁⟩, z'⟩
    simp only [mem_preimage, mem_stepDeficitTailSet_iff]
    constructor
    · rintro ⟨n, hmin, hgt, hlt⟩
      cases n with
      | zero => exfalso; simp [ruinStepWalk_apply] at hgt; linarith
      | succ m =>
          by_cases hm0 : m = 0
          · subst hm0
            simp [ruinStepWalk_apply, consPairSeq] at hlt
            exact Or.inl (by linarith)
          · have h1 := hmin 1 (by omega)
            simp [ruinStepWalk_apply, consPairSeq] at h1
            refine Or.inr ⟨by linarith, m, fun k hk ↦ ?_, ?_, ?_⟩
            · have hk1 := hmin (k + 1) (Nat.succ_lt_succ hk)
              simp only [ruinStepWalk_apply, Finset.sum_range_succ', consPairSeq,
                Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
                Nat.add_sub_cancel] at hk1 ⊢; linarith
            · simp only [ruinStepWalk_apply, Finset.sum_range_succ', consPairSeq,
                Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
                Nat.add_sub_cancel] at hgt ⊢; linarith
            · simp only [ruinStepWalk_apply, Finset.sum_range_succ', consPairSeq,
                Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
                Nat.add_sub_cancel] at hlt ⊢; linarith
    · rintro (h_first | ⟨h_surv1, m, hmin_m, hgt_m, hlt_m⟩)
      · refine ⟨1, fun k hk ↦ ?_, ?_, ?_⟩
        · have hk0 : k = 0 := by omega
          subst hk0; simp [hu]
        · simp [ruinStepWalk_apply, consPairSeq]; linarith
        · simp [ruinStepWalk_apply, consPairSeq]; linarith
      · refine ⟨m + 1, fun k hk ↦ ?_, ?_, ?_⟩
        · cases k with
          | zero => simp [hu]
          | succ j =>
              have hj := hmin_m j (Nat.lt_of_succ_lt_succ hk)
              simp only [ruinStepWalk_apply, Finset.sum_range_succ', consPairSeq,
                Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
                Nat.add_sub_cancel] at hj ⊢; linarith
        · simp only [ruinStepWalk_apply, Finset.sum_range_succ', consPairSeq,
            Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.add_sub_cancel] at hgt_m ⊢; linarith
        · simp only [ruinStepWalk_apply, Finset.sum_range_succ', consPairSeq,
            Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.add_sub_cancel] at hlt_m ⊢; linarith
  set ψ_y := stepDeficitTail lam μX c y
  have hψ_meas : Measurable ψ_y := measurable_stepDeficitTail hlam μX c y
  have hψ_b := stepDeficitTail_bounds hlam μX c y
  let H : ℝ × ℝ → ℝ := fun p ↦
    if u + c * p.1 + y < p.2 then 1
    else if p.2 ≤ u + c * p.1 then ψ_y (u + c * p.1 - p.2) else 0
  have hH_meas : Measurable H :=
    Measurable.ite (measurableSet_lt (by fun_prop) measurable_snd) measurable_const
      (Measurable.ite (measurableSet_le measurable_snd (by fun_prop))
        (hψ_meas.comp (by fun_prop)) measurable_const)
  have hH_nn : ∀ p, 0 ≤ H p := fun p ↦ by
    dsimp only [H]; split_ifs <;> [exact zero_le_one; exact (hψ_b _).1; exact le_rfl]
  have hH_le : ∀ p, H p ≤ 1 := fun p ↦ by
    dsimp only [H]; split_ifs <;> [exact le_rfl; exact (hψ_b _).2; exact zero_le_one]
  have hH_int : Integrable H μ_step :=
    (integrable_const (1 : ℝ)).mono' hH_meas.aestronglyMeasurable
      (ae_of_all _ fun p ↦ by rw [Real.norm_of_nonneg (hH_nn p)]; exact hH_le p)
  let g : ℝ → ℝ := fun v ↦
    μX.real (Set.Ioi (v + y)) + ∫ x in Set.Iic v, ψ_y (v - x) ∂μX
  have h_inner : ∀ t : ℝ, ∫ x, H (t, x) ∂μX = g (u + c * t) := fun t ↦ by
    set v := u + c * t
    have h_split : ∀ x : ℝ, H (t, x) =
        (Set.Ioi (v + y)).indicator (fun _ ↦ (1 : ℝ)) x +
          (Set.Iic v).indicator (fun z ↦ ψ_y (v - z)) x := fun x ↦ by
      dsimp only [H]
      change (if v + y < x then 1 else if x ≤ v then ψ_y (v - x) else 0) = _
      by_cases h1 : v + y < x
      · rw [ite_eq_left h1, Set.indicator_of_mem h1,
          Set.indicator_of_notMem (show x ∉ Set.Iic v from not_le.mpr (by linarith)), add_zero]
      · rw [ite_eq_right h1, Set.indicator_of_notMem h1, zero_add]
        by_cases h2 : x ≤ v
        · rw [ite_eq_left h2, Set.indicator_of_mem h2]
        · rw [ite_eq_right h2, Set.indicator_of_notMem h2]
    have hi1 : Integrable ((Set.Ioi (v + y)).indicator (fun _ ↦ (1 : ℝ))) μX :=
      (integrable_const (1 : ℝ)).indicator measurableSet_Ioi
    have hi2 : Integrable ((Set.Iic v).indicator (fun z ↦ ψ_y (v - z))) μX :=
      ((integrable_const (1 : ℝ)).mono'
        ((hψ_meas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable)
        (ae_of_all _ fun z ↦ by
          change ‖ψ_y (v - z)‖ ≤ 1
          rw [Real.norm_of_nonneg (hψ_b _).1]; exact (hψ_b _).2)).indicator
        measurableSet_Iic
    simp_rw [h_split]
    rw [integral_add hi1 hi2, integral_indicator measurableSet_Ioi, setIntegral_const,
      smul_eq_mul, mul_one, integral_indicator measurableSet_Iic]
  have h_step_eq : ψ_y u = ∫ t, g (u + c * t) ∂expMeasure lam := by
    have h_mset : MeasurableSet (consPairSeq ⁻¹' stepDeficitTailSet c u y) :=
      (measurableSet_stepDeficitTailSet c u y).preimage measurable_consPairSeq
    rw [show ψ_y u = (ruinStepMeasure lam μX).real (stepDeficitTailSet c u y) from
        stepDeficitTail_apply lam μX c y u,
      ← h_cons_map, measureReal_def,
      Measure.map_apply measurable_consPairSeq (measurableSet_stepDeficitTailSet c u y),
      Measure.prod_apply h_mset]
    have h_slice : ∀ p : ℝ × ℝ,
        ruinStepMeasure lam μX (Prod.mk p ⁻¹' (consPairSeq ⁻¹' stepDeficitTailSet c u y)) =
          ENNReal.ofReal (H p) := fun p ↦ by
      by_cases h1 : u + c * p.1 + y < p.2
      · rw [show Prod.mk p ⁻¹' (consPairSeq ⁻¹' stepDeficitTailSet c u y) = Set.univ by
            ext z; simp [h_pre, h1],
          measure_univ, show H p = 1 by dsimp [H]; rw [ite_eq_left h1], ENNReal.ofReal_one]
      · by_cases h2 : p.2 ≤ u + c * p.1
        · rw [show Prod.mk p ⁻¹' (consPairSeq ⁻¹' stepDeficitTailSet c u y) =
              stepDeficitTailSet c (u + c * p.1 - p.2) y by ext z; simp [h_pre, h1, h2],
            show H p = ψ_y (u + c * p.1 - p.2) by
              dsimp [H]; rw [ite_eq_right h1, ite_eq_left h2],
            show ψ_y (u + c * p.1 - p.2) =
              (ruinStepMeasure lam μX).real (stepDeficitTailSet c (u + c * p.1 - p.2) y) from rfl,
            measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
        · rw [show Prod.mk p ⁻¹' (consPairSeq ⁻¹' stepDeficitTailSet c u y) = ∅ by
              ext z; simp [h_pre, h1, h2],
            measure_empty, show H p = 0 by dsimp [H]; rw [ite_eq_right h1, ite_eq_right h2],
            ENNReal.ofReal_zero]
    simp_rw [h_slice]
    rw [← ofReal_integral_eq_lintegral_ofReal hH_int (ae_of_all _ hH_nn),
      ENNReal.toReal_ofReal (integral_nonneg hH_nn), integral_prod _ hH_int]
    exact integral_congr_ae (ae_of_all _ h_inner)
  rw [h_step_eq, TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hlam]
  simp_rw [smul_eq_mul]
  let F1 : ℝ → ℝ := fun w ↦ lam * Real.exp (-(lam / c * w)) * g (u + w)
  have h_congr : EqOn (fun t ↦ lam * Real.exp (-(lam * t)) * g (u + c * t))
      (fun t ↦ F1 (c * t)) (Set.Ioi 0) := fun t _ ↦ by
    dsimp only [F1]; rw [show -(lam * t) = -(lam / c * (c * t)) by field_simp [hc.ne']]
  rw [setIntegral_congr_fun measurableSet_Ioi h_congr, integral_comp_mul_left_Ioi F1 0 hc,
    mul_zero, smul_eq_mul]
  have h_pull : EqOn F1 (fun w ↦ lam * Real.exp ((lam / c) * u) *
      (Real.exp (-(lam / c) * (w + u)) * g (w + u))) (Set.Ioi 0) := fun w _ ↦ by
    dsimp only [F1]
    have hexp : Real.exp (-(lam / c * w)) =
        Real.exp ((lam / c) * u) * Real.exp (-(lam / c) * (w + u)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [add_comm u w, hexp]; ring
  have h_shift_Ioi : (∫ w in Set.Ioi (0 : ℝ), Real.exp (-(lam / c) * (w + u)) * g (w + u)) =
      ∫ v in Set.Ioi u, Real.exp (-(lam / c) * v) * g v := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
      ← integral_add_right_eq_self
        (fun v : ℝ ↦ (Set.Ioi u).indicator (fun x ↦ Real.exp (-(lam / c) * x) * g x) v) u]
    congr 1; ext w; simp [Set.indicator]
  rw [setIntegral_congr_fun measurableSet_Ioi h_pull, integral_const_mul, h_shift_Ioi]
  ring

private lemma stepDeficitTail_sub_zero_eq {lam c u y : ℝ} {μX : Measure ℝ}
    [IsProbabilityMeasure μX] (hlam : 0 < lam) (hc : 0 < c) (hu : 0 ≤ u) (hy : 0 ≤ y) :
    stepDeficitTail lam μX c y u - stepDeficitTail lam μX c y 0 =
      (lam / c) * ((∫ v in Set.Ioc 0 u, stepDeficitTail lam μX c y v) -
        ∫ v in Set.Ioc 0 u,
          (μX.real (Set.Ioi (v + y)) +
            ∫ x in Set.Iic v, stepDeficitTail lam μX c y (v - x) ∂μX)) := by
  set ψ_y := stepDeficitTail lam μX c y
  set α := lam / c
  have hαpos : 0 < α := div_pos hlam hc
  have hψ_meas : Measurable ψ_y := measurable_stepDeficitTail hlam μX c y
  have hψ_b := stepDeficitTail_bounds hlam μX c y
  let g : ℝ → ℝ := fun v ↦ μX.real (Set.Ioi (v + y)) + ∫ x in Set.Iic v, ψ_y (v - x) ∂μX
  let K_sub : ℝ × ℝ → ℝ := fun p ↦ if p.2 ≤ p.1 then ψ_y (p.1 - p.2) else 0
  have hK_sub_m : Measurable K_sub :=
    Measurable.ite (measurableSet_le measurable_snd measurable_fst)
      (hψ_meas.comp (measurable_fst.sub measurable_snd)) measurable_const
  have hg_meas : Measurable g := by
    have hm1 : Measurable fun v : ℝ ↦ μX.real (Set.Ioi (v + y)) :=
      (Antitone.measurable (f := fun v : ℝ ↦ μX (Set.Ioi (v + y))) fun a b hab ↦ measure_mono
        (Set.Ioi_subset_Ioi (by linarith))).ennreal_toReal
    have hm2 : Measurable fun v : ℝ ↦ ∫ x in Set.Iic v, ψ_y (v - x) ∂μX := by
      have heq : (fun v : ℝ ↦ ∫ x in Set.Iic v, ψ_y (v - x) ∂μX) =
          fun v ↦ ∫ x, K_sub (v, x) ∂μX := by
        ext v
        have h_ind_k : (fun x ↦ K_sub (v, x)) = (Set.Iic v).indicator (fun x ↦ ψ_y (v - x)) := by
          ext x; by_cases hx : x ≤ v <;> simp [K_sub, hx]
        rw [h_ind_k, integral_indicator measurableSet_Iic]
      rw [heq]; exact hK_sub_m.stronglyMeasurable.integral_prod_right'.measurable
    exact hm1.add hm2
  have hg_b : ∀ v, 0 ≤ g v ∧ g v ≤ 2 := fun v ↦ by
    have hi : IntegrableOn (fun x ↦ ψ_y (v - x)) (Set.Iic v) μX :=
      ((integrable_const (1 : ℝ)).mono'
        ((hψ_meas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable)
        (ae_of_all _ fun z ↦ by
          change ‖ψ_y (v - z)‖ ≤ 1
          rw [Real.norm_of_nonneg (hψ_b _).1]; exact (hψ_b _).2)).integrableOn
    refine ⟨add_nonneg measureReal_nonneg (integral_nonneg fun _ ↦ (hψ_b _).1), ?_⟩
    have hle2 : ∫ x in Set.Iic v, ψ_y (v - x) ∂μX ≤ 1 :=
      (setIntegral_mono_on hi (integrable_const (1 : ℝ)).integrableOn measurableSet_Iic
        fun _ _ ↦ (hψ_b _).2).trans (by simp [measureReal_le_one])
    linarith [show μX.real (Set.Ioi (v + y)) ≤ 1 from measureReal_le_one]
  let _ : Fact (volume (Set.Ioc (0 : ℝ) u) < ⊤) := ⟨measure_Ioc_lt_top⟩
  let ν_u : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) u)
  let ν_pos : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let K₁ : ℝ → ℝ → ℝ := fun v w ↦
    if v ∈ Set.Ioc 0 u ∧ v < w then α * Real.exp (α * v) * (Real.exp (-α * w) * g w) else 0
  have hK₁_meas : Measurable (Function.uncurry K₁) :=
    Measurable.ite ((measurableSet_Ioc.preimage measurable_fst).inter
        (measurableSet_lt measurable_fst measurable_snd))
      ((((measurable_fst.const_mul α).exp.const_mul α).mul
        (((measurable_snd.const_mul (-α)).exp).mul (hg_meas.comp measurable_snd))))
      measurable_const
  have hK₁_int : Integrable (Function.uncurry K₁) (ν_u.prod ν_pos) :=
    (Integrable.mul_prod (integrable_const (α * Real.exp (α * u)))
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hαpos) 0).mul_const 2)).mono'
      hK₁_meas.aestronglyMeasurable
      (ae_of_all _ fun p ↦ by
        dsimp only [Function.uncurry, K₁]; split_ifs with hvw
        · rw [Real.norm_of_nonneg (mul_nonneg (by positivity)
            (mul_nonneg (by positivity) (hg_b p.2).1))]
          exact mul_le_mul (by gcongr; exact hvw.1.2)
            (mul_le_mul_of_nonneg_left (hg_b p.2).2 (by positivity))
            (mul_nonneg (by positivity) (hg_b p.2).1) (by positivity)
        · rw [norm_zero]; positivity)
  have h_swap1 := integral_integral_swap hK₁_int
  have h_lhs1 : (∫ v, ∫ w, K₁ v w ∂ν_pos ∂ν_u) = ∫ v in Set.Ioc 0 u, ψ_y v :=
    setIntegral_congr_fun measurableSet_Ioc fun v hv ↦ by
      rw [setIntegral_congr_fun measurableSet_Ioi (g := (Set.Ioi v).indicator fun w ↦
            α * Real.exp (α * v) * (Real.exp (-α * w) * g w))
            (fun w _ ↦ by simp [K₁, hv.1, hv.2, indicator]),
        setIntegral_indicator measurableSet_Ioi,
        Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi hv.1.le), integral_const_mul]
      exact (stepDeficitTail_one_step hlam hc hv.1.le hy).symm
  have h_eg_int : IntegrableOn (fun w ↦ Real.exp (-α * w) * g w) (Set.Ioi 0) :=
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hαpos) 0).mul_const 2).mono'
      (((by fun_prop : Measurable fun w ↦ Real.exp (-α * w)).mul hg_meas).aestronglyMeasurable)
      (ae_of_all _ fun w ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hg_b w).1)]
        exact mul_le_mul_of_nonneg_left (hg_b w).2 (by positivity))
  have h_g_int_u : IntegrableOn g (Set.Ioc 0 u) :=
    (integrableOn_const (C := (2 : ℝ)) measure_Ioc_lt_top.ne).mono' hg_meas.aestronglyMeasurable
      (ae_of_all _ fun w ↦ by rw [Real.norm_of_nonneg (hg_b w).1]; exact (hg_b w).2)
  have h_exp : ∀ {b : ℝ}, 0 ≤ b →
      (∫ v in Set.Ioc (0 : ℝ) b, α * Real.exp (α * v)) = Real.exp (α * b) - 1 := fun hb ↦ by
    rw [← intervalIntegral.integral_of_le hb, intervalIntegral.integral_const_mul,
      TauCeti.integral_exp_mul hαpos.ne', mul_zero, Real.exp_zero, mul_div_cancel₀ _ hαpos.ne']
  have h_rhs1 : α * (∫ w, ∫ v, K₁ v w ∂ν_u ∂ν_pos) =
      α * (∫ w in Set.Ioc 0 u, g w) + ψ_y u - ψ_y 0 := by
    have h_split := Set.Ioc_union_Ioi_eq_Ioi hu
    have h_w_int : IntegrableOn (fun w ↦ ∫ v, K₁ v w ∂ν_u) (Set.Ioi 0) :=
      hK₁_int.integral_prod_right
    rw [show (∫ w, ∫ v, K₁ v w ∂ν_u ∂ν_pos) =
          ∫ w in Set.Ioc 0 u ∪ Set.Ioi u, ∫ v, K₁ v w ∂ν_u by rw [h_split],
      setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (h_w_int.mono_set Set.Ioc_subset_Ioi_self) (h_w_int.mono_set (Set.Ioi_subset_Ioi hu))]
    have h_part1 : (∫ w in Set.Ioc 0 u, ∫ v, K₁ v w ∂ν_u) =
        (∫ w in Set.Ioc 0 u, g w) - ∫ w in Set.Ioc 0 u, Real.exp (-α * w) * g w := by
      rw [← integral_sub h_g_int_u (h_eg_int.mono_set Set.Ioc_subset_Ioi_self)]
      refine setIntegral_congr_fun measurableSet_Ioc fun w hw ↦ ?_
      rw [setIntegral_congr_fun measurableSet_Ioc (g := (Set.Ioo 0 w).indicator fun v ↦
            (α * Real.exp (α * v)) * (Real.exp (-α * w) * g w))
            (fun v hv ↦ by simp [K₁, hv.1, hv.2, indicator]),
        setIntegral_indicator measurableSet_Ioo,
        Set.inter_eq_right.mpr (Set.Ioo_subset_Ioc_self.trans (Set.Ioc_subset_Ioc_right hw.2)),
        ← integral_Ioc_eq_integral_Ioo, integral_mul_const, h_exp hw.1.le]
      linear_combination g w * (by rw [← Real.exp_add]; simp :
        Real.exp (α * w) * Real.exp (-α * w) = 1)
    have h_part2 : (∫ w in Set.Ioi u, ∫ v, K₁ v w ∂ν_u) =
        (Real.exp (α * u) - 1) * ∫ w in Set.Ioi u, Real.exp (-α * w) * g w := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun w hw ↦ by
        rw [setIntegral_congr_fun measurableSet_Ioc (g := fun v ↦
              (α * Real.exp (α * v)) * (Real.exp (-α * w) * g w))
              (fun v hv ↦ ite_eq_left ⟨hv, hv.2.trans_lt hw⟩),
          integral_mul_const, h_exp hu]
    have h_tot_eg := (setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (h_eg_int.mono_set Set.Ioc_subset_Ioi_self)
      (h_eg_int.mono_set (Set.Ioi_subset_Ioi hu))).symm.trans (by rw [h_split])
    have hψ0 : ψ_y 0 = α * ∫ w in Set.Ioi 0, Real.exp (-α * w) * g w := by
      simpa only [mul_zero, Real.exp_zero, mul_one] using
        stepDeficitTail_one_step (μX := μX) hlam hc le_rfl hy
    rw [h_part1, h_part2]
    nlinarith [h_tot_eg, stepDeficitTail_one_step (μX := μX) hlam hc hu hy, hψ0]
  rw [h_lhs1] at h_swap1
  linarith [h_rhs1, congrArg (α * ·) h_swap1]

/-- Defective renewal equation for the canonical step-measure deficit tail. -/
theorem stepDeficitTail_eq_renewal {lam c u y : ℝ} {μX : Measure ℝ}
    [IsProbabilityMeasure μX] (h_supp : μX (Set.Iic 0) = 0)
    (h_int : Integrable (fun x : ℝ ↦ |x|) μX)
    (hlam : 0 < lam) (hc : 0 < c) (h_net : claimLoadRatio lam μX c < 1)
    (hu : 0 ≤ u) (hy : 0 ≤ y) :
    stepDeficitTail lam μX c y u =
      (lam / c) * ((∫ t in Set.Ioc 0 u,
          stepDeficitTail lam μX c y (u - t) * μX.real (Set.Ioi t)) +
        ∫ t in Set.Ioi (u + y), μX.real (Set.Ioi t)) := by
  set ψ_y := stepDeficitTail lam μX c y
  set α := lam / c
  have h_ae_pos : ∀ᵐ x ∂μX, 0 < x := by rw [ae_iff]; simpa [Set.Iic_def] using h_supp
  have hψ_meas : Measurable ψ_y := measurable_stepDeficitTail hlam μX c y
  have hψ_b := stepDeficitTail_bounds hlam μX c y
  let K_sub : ℝ × ℝ → ℝ := fun p ↦ if p.2 ≤ p.1 then ψ_y (p.1 - p.2) else 0
  have hK_sub_m : Measurable K_sub :=
    Measurable.ite (measurableSet_le measurable_snd measurable_fst)
      (hψ_meas.comp (measurable_fst.sub measurable_snd)) measurable_const
  have h_sub_int_all : ∀ w : ℝ,
      IntegrableOn (fun v ↦ ∫ x in Set.Iic v, ψ_y (v - x) ∂μX) (Set.Ioc 0 w) := fun w ↦ by
    have h_eq_fn : (fun v ↦ ∫ x in Set.Iic v, ψ_y (v - x) ∂μX) =
        fun v ↦ ∫ x, K_sub (v, x) ∂μX := by
      ext v
      have h_ind_k : (fun x ↦ K_sub (v, x)) = (Set.Iic v).indicator (fun x ↦ ψ_y (v - x)) := by
        ext x; by_cases hx : x ≤ v <;> simp [K_sub, hx]
      rw [h_ind_k, integral_indicator measurableSet_Iic]
    rw [h_eq_fn]
    exact (integrableOn_const (C := (1 : ℝ)) measure_Ioc_lt_top.ne).mono'
      hK_sub_m.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      (ae_of_all _ fun v ↦ by
        have hi : Integrable (fun x ↦ K_sub (v, x)) μX :=
          (integrable_const (1 : ℝ)).mono'
            ((hK_sub_m.comp
              (Measurable.prodMk measurable_const measurable_id)).aestronglyMeasurable)
            (ae_of_all _ fun z ↦ by
              change ‖K_sub (v, z)‖ ≤ 1
              dsimp only [K_sub]
              by_cases hzv : z ≤ v
              · rw [ite_eq_left hzv, Real.norm_of_nonneg (hψ_b (v - z)).1]; exact (hψ_b (v - z)).2
              · rw [ite_eq_right hzv, norm_zero]; exact zero_le_one)
        have hnn : 0 ≤ ∫ x, K_sub (v, x) ∂μX :=
          integral_nonneg fun _ ↦ by dsimp [K_sub]; split_ifs <;> [exact (hψ_b _).1; exact le_rfl]
        rw [Real.norm_of_nonneg hnn]
        exact (integral_mono hi (integrable_const 1) fun _ ↦ by
          dsimp [K_sub]; split_ifs <;> [exact (hψ_b _).2; exact zero_le_one]).trans (by simp))
  have h_conv_diff : ∀ w : ℝ, 0 ≤ w →
      (∫ v in Set.Ioc 0 w, ψ_y v) -
        (∫ v in Set.Ioc 0 w, ∫ x in Set.Iic v, ψ_y (v - x) ∂μX) =
      ∫ t in Set.Ioc 0 w, ψ_y (w - t) * μX.real (Set.Ioi t) := fun w hw ↦ by
    let _ : Fact (volume (Set.Ioc (0 : ℝ) w) < ⊤) := ⟨measure_Ioc_lt_top⟩
    let ν_w : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) w)
    let K₂ : ℝ → ℝ → ℝ := fun v x ↦ ψ_y v - if x ≤ v then ψ_y (v - x) else 0
    have hK₂_m : Measurable (Function.uncurry K₂) :=
      (hψ_meas.comp measurable_fst).sub
        (Measurable.ite (measurableSet_le measurable_snd measurable_fst)
          (hψ_meas.comp (measurable_fst.sub measurable_snd)) measurable_const)
    have hK₂_int : Integrable (Function.uncurry K₂) (ν_w.prod μX) :=
      (integrable_const (2 : ℝ)).mono' hK₂_m.aestronglyMeasurable
        (ae_of_all _ fun p ↦ by
          dsimp only [Function.uncurry, K₂]; rw [Real.norm_eq_abs]
          split_ifs <;>
            exact abs_le.mpr ⟨by linarith [(hψ_b p.1).1, (hψ_b (p.1 - p.2)).2],
              by linarith [(hψ_b p.1).2, (hψ_b (p.1 - p.2)).1]⟩)
    have h_swap2 := integral_integral_swap hK₂_int
    have hψ_int_w : IntegrableOn ψ_y (Set.Ioc 0 w) :=
      (integrableOn_const (C := (1 : ℝ)) measure_Ioc_lt_top.ne).mono' hψ_meas.aestronglyMeasurable
        (ae_of_all _ fun v ↦ by rw [Real.norm_of_nonneg (hψ_b v).1]; exact (hψ_b v).2)
    have h_lhs2 : (∫ v, ∫ x, K₂ v x ∂μX ∂ν_w) =
        (∫ v in Set.Ioc 0 w, ψ_y v) - ∫ v in Set.Ioc 0 w, ∫ x in Set.Iic v, ψ_y (v - x) ∂μX := by
      have h_inner_x : ∀ v : ℝ, ∫ x, K₂ v x ∂μX = ψ_y v - ∫ x in Set.Iic v, ψ_y (v - x) ∂μX :=
        fun v ↦ by
          have hi2 : Integrable (fun x ↦ if x ≤ v then ψ_y (v - x) else 0) μX :=
            (integrable_const (1 : ℝ)).mono'
              ((Measurable.ite measurableSet_Iic
                (hψ_meas.comp (measurable_const.sub measurable_id))
                measurable_const).aestronglyMeasurable)
              (ae_of_all _ fun z ↦ by
                change ‖if z ≤ v then ψ_y (v - z) else 0‖ ≤ 1
                by_cases hzv : z ≤ v
                · rw [ite_eq_left hzv, Real.norm_of_nonneg (hψ_b (v - z)).1]
                  exact (hψ_b (v - z)).2
                · rw [ite_eq_right hzv, norm_zero]; exact zero_le_one)
          have h_ind_eq : (fun x ↦ if x ≤ v then ψ_y (v - x) else 0) =
              (Set.Iic v).indicator (fun x ↦ ψ_y (v - x)) := by
            ext x; by_cases hx : x ≤ v <;> simp [hx]
          dsimp only [K₂]
          rw [integral_sub (integrable_const _) hi2, integral_const, probReal_univ, one_smul,
            h_ind_eq, integral_indicator measurableSet_Iic]
      simp_rw [h_inner_x]
      exact integral_sub hψ_int_w (h_sub_int_all w)
    let K₃ : ℝ → ℝ → ℝ := fun t x ↦ if t < x then ψ_y (w - t) else 0
    have hK₃_m : Measurable (Function.uncurry K₃) :=
      Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
        (hψ_meas.comp (measurable_const.sub measurable_fst)) measurable_const
    have hK₃_int : Integrable (Function.uncurry K₃) (ν_w.prod μX) :=
      (integrable_const (1 : ℝ)).mono' hK₃_m.aestronglyMeasurable
        (ae_of_all _ fun p ↦ by
          dsimp only [Function.uncurry, K₃]
          split_ifs <;> [(rw [Real.norm_of_nonneg (hψ_b _).1]; exact (hψ_b _).2); simp])
    have h_x_eq : (fun x ↦ ∫ v, K₂ v x ∂ν_w) =ᵐ[μX] fun x ↦ ∫ t, K₃ t x ∂ν_w := by
      filter_upwards [h_ae_pos] with x hx
      have hψ_ivl : ∀ a b : ℝ, IntervalIntegrable ψ_y volume a b := fun a b ↦ by
        rw [intervalIntegrable_iff]
        exact (integrableOn_const (C := (1 : ℝ)) measure_Ioc_lt_top.ne).mono'
          hψ_meas.aestronglyMeasurable
          (ae_of_all _ fun z ↦ by rw [Real.norm_of_nonneg (hψ_b z).1]; exact (hψ_b z).2)
      rcases le_or_gt x w with hxw | hxw
      · have h_part_a : ∫ v, K₂ v x ∂ν_w =
            (∫ v in (0 : ℝ)..w, ψ_y v) - ∫ v in x..w, ψ_y (v - x) := by
          have hi_ind : IntegrableOn (fun v ↦ if x ≤ v then ψ_y (v - x) else 0) (Set.Ioc 0 w) :=
            (integrableOn_const (C := (1 : ℝ)) measure_Ioc_lt_top.ne).mono'
              ((Measurable.ite measurableSet_Ici
                (hψ_meas.comp (measurable_id.sub measurable_const))
                measurable_const).aestronglyMeasurable)
              (ae_of_all _ fun v ↦ by
                change ‖if x ≤ v then ψ_y (v - x) else 0‖ ≤ 1
                by_cases hxv : x ≤ v
                · rw [ite_eq_left hxv, Real.norm_of_nonneg (hψ_b (v - x)).1]
                  exact (hψ_b (v - x)).2
                · rw [ite_eq_right hxv, norm_zero]; exact zero_le_one)
          change (∫ v in Set.Ioc 0 w, (ψ_y v - if x ≤ v then ψ_y (v - x) else 0)) = _
          rw [integral_sub hψ_int_w hi_ind, ← intervalIntegral.integral_of_le hw]
          congr 1
          rw [← Set.Ioc_union_Ioc_eq_Ioc hx.le hxw,
            setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
              (hi_ind.mono_set (Set.Ioc_subset_Ioc_right hxw))
              (hi_ind.mono_set (Set.Ioc_subset_Ioc_left hx.le)),
            integral_Ioc_eq_integral_Ioo,
            (setIntegral_congr_fun measurableSet_Ioo (g := fun _ ↦ (0 : ℝ))
              fun _ hv ↦ ite_eq_right (not_le.mpr hv.2)).trans (integral_zero _ _),
            zero_add,
            setIntegral_congr_fun measurableSet_Ioc (g := fun v ↦ ψ_y (v - x))
              (fun _ hv ↦ ite_eq_left hv.1.le),
            ← intervalIntegral.integral_of_le hxw]
        have h_part_b : ∫ t, K₃ t x ∂ν_w = ∫ t in (0 : ℝ)..x, ψ_y (w - t) := by
          have hi_k3 : IntegrableOn (fun t ↦ K₃ t x) (Set.Ioc 0 w) :=
            (integrableOn_const (C := (1 : ℝ)) measure_Ioc_lt_top.ne).mono'
              ((hK₃_m.comp
                (Measurable.prodMk measurable_id measurable_const)).aestronglyMeasurable)
              (ae_of_all _ fun t ↦ by
                change ‖K₃ t x‖ ≤ 1
                dsimp only [K₃]
                by_cases htx : t < x
                · rw [ite_eq_left htx, Real.norm_of_nonneg (hψ_b (w - t)).1]
                  exact (hψ_b (w - t)).2
                · rw [ite_eq_right htx, norm_zero]; exact zero_le_one)
          change (∫ t in Set.Ioc 0 w, K₃ t x) = _
          rw [← Set.Ioc_union_Ioc_eq_Ioc hx.le hxw,
            setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
              (hi_k3.mono_set (Set.Ioc_subset_Ioc_right hxw))
              (hi_k3.mono_set (Set.Ioc_subset_Ioc_left hx.le)),
            (setIntegral_congr_fun measurableSet_Ioc (g := fun _ ↦ (0 : ℝ))
              fun _ ht ↦ ite_eq_right (not_lt.mpr ht.1.le)).trans (integral_zero _ _),
            add_zero, integral_Ioc_eq_integral_Ioo,
            setIntegral_congr_fun measurableSet_Ioo (g := fun t ↦ ψ_y (w - t))
              (fun _ ht ↦ ite_eq_left ht.2),
            ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx.le]
        rw [h_part_a, h_part_b, intervalIntegral.integral_comp_sub_right ψ_y x,
          intervalIntegral.integral_comp_sub_left ψ_y w, sub_self, sub_zero]
        linarith [intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (a := 0) (b := w - x) (c := w) (hψ_ivl 0 (w - x)) (hψ_ivl (w - x) w)]
      · have h_part_a : ∫ v, K₂ v x ∂ν_w = ∫ v in (0 : ℝ)..w, ψ_y v := by
          change (∫ v in Set.Ioc 0 w, K₂ v x) = _
          rw [setIntegral_congr_fun measurableSet_Ioc (g := ψ_y) fun _ hv ↦ by
                dsimp [K₂]; rw [ite_eq_right (not_le.mpr (hv.2.trans_lt hxw)), sub_zero],
            ← intervalIntegral.integral_of_le hw]
        have h_part_b : ∫ t, K₃ t x ∂ν_w = ∫ t in (0 : ℝ)..w, ψ_y (w - t) := by
          change (∫ t in Set.Ioc 0 w, K₃ t x) = _
          rw [setIntegral_congr_fun measurableSet_Ioc (g := fun t ↦ ψ_y (w - t)) fun _ ht ↦
                ite_eq_left (ht.2.trans_lt hxw),
            ← intervalIntegral.integral_of_le hw]
        rw [h_part_a, h_part_b, intervalIntegral.integral_comp_sub_left ψ_y w, sub_self, sub_zero]
    have h_rhs3 : (∫ t, ∫ x, K₃ t x ∂μX ∂ν_w) =
        ∫ t in Set.Ioc 0 w, ψ_y (w - t) * μX.real (Set.Ioi t) :=
      setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by
        have heq_ind : (fun x ↦ K₃ t x) = (Set.Ioi t).indicator (fun _ ↦ ψ_y (w - t)) := by
          ext x; by_cases hx : t < x <;> simp [K₃, hx]
        rw [heq_ind, integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, mul_comm]
    rw [← h_lhs2, h_swap2, integral_congr_ae h_x_eq, ← integral_integral_swap hK₃_int, h_rhs3]
  have h_tail_int : ∀ a : ℝ, IntegrableOn (fun s ↦ μX.real (Set.Ioi s)) (Set.Ioi a) :=
    fun a ↦ integrableOn_Ioi_measureReal_Ioi h_int a
  have h_shift_tail : ∀ w : ℝ, 0 ≤ w →
      ∫ v in Set.Ioc 0 w, μX.real (Set.Ioi (v + y)) =
        (∫ t in Set.Ioi y, μX.real (Set.Ioi t)) -
          ∫ t in Set.Ioi (w + y), μX.real (Set.Ioi t) := fun w hw ↦ by
    have h_wy : y ≤ w + y := by linarith
    have h_split := setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      ((h_tail_int y).mono_set Set.Ioc_subset_Ioi_self)
      ((h_tail_int y).mono_set (Set.Ioi_subset_Ioi h_wy))
    rw [Set.Ioc_union_Ioi_eq_Ioi h_wy] at h_split
    have h_ivl : ∫ v in Set.Ioc 0 w, μX.real (Set.Ioi (v + y)) =
        ∫ t in Set.Ioc y (w + y), μX.real (Set.Ioi t) := by
      rw [← intervalIntegral.integral_of_le hw,
        intervalIntegral.integral_comp_add_right (fun t ↦ μX.real (Set.Ioi t)) y, zero_add,
        intervalIntegral.integral_of_le h_wy]
    linarith
  set C₀ := ψ_y 0 - α * ∫ t in Set.Ioi y, μX.real (Set.Ioi t)
  have h_diff_eq : ∀ w : ℝ, 0 ≤ w →
      ψ_y w - C₀ =
        α * ((∫ t in Set.Ioc 0 w, ψ_y (w - t) * μX.real (Set.Ioi t)) +
          ∫ t in Set.Ioi (w + y), μX.real (Set.Ioi t)) := fun w hw ↦ by
    have h1 := stepDeficitTail_sub_zero_eq (μX := μX) hlam hc hw hy
    have h_meas_vy : Measurable fun v : ℝ ↦ μX.real (Set.Ioi (v + y)) :=
      (Antitone.measurable (f := fun v : ℝ ↦ μX (Set.Ioi (v + y))) fun a b hab ↦ measure_mono
        (Set.Ioi_subset_Ioi (by linarith))).ennreal_toReal
    have hi_a : IntegrableOn (fun v ↦ μX.real (Set.Ioi (v + y))) (Set.Ioc 0 w) :=
      (integrableOn_const (C := (1 : ℝ)) measure_Ioc_lt_top.ne).mono'
        h_meas_vy.aestronglyMeasurable
        (ae_of_all _ fun _ ↦ by
          rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
    rw [integral_add hi_a (h_sub_int_all w), h_shift_tail w hw] at h1
    linarith [h1, congrArg (α * ·) (h_conv_diff w hw)]
  have h_surv_lim : Tendsto (fun m : ℕ ↦ ruinStepSurv lam μX c (m : ℝ)) atTop (𝓝 1) := by
    let Q := ruinStepMeasure lam μX
    let _ : IsProbabilityMeasure Q := isProbabilityMeasure_ruinStepMeasure hlam μX
    have h_ae_mem : (⋃ m : ℕ, ruinStepSurvSet c (m : ℝ)) ∈ ae Q := by
      filter_upwards [ae_tendsto_ruinStepWalk_atBot h_int hlam hc h_net] with z hz
      obtain ⟨N₀, hN₀⟩ := tendsto_atTop_atBot.mp hz 0
      let B_fin := ((Finset.range (N₀ + 1)).image (ruinStepWalk c z)).max' (by simp)
      refine Set.mem_iUnion.mpr ⟨⌈max B_fin 0⌉₊, mem_ruinStepSurvSet_iff.mpr fun n ↦ ?_⟩
      rcases le_or_gt n N₀ with hn | hn
      · exact (Finset.le_max' _ _ (Finset.mem_image.mpr
          ⟨n, Finset.mem_range.mpr (by omega), rfl⟩)).trans
          ((le_max_left _ 0).trans (Nat.le_ceil _))
      · exact (hN₀ n hn.le).trans (Nat.cast_nonneg _)
    rw [show (1 : ℝ) = Q.real (⋃ m : ℕ, ruinStepSurvSet c (m : ℝ)) by
        rw [measureReal_congr (ae_eq_univ.mpr (mem_ae_iff.mp h_ae_mem)), probReal_univ]]
    exact ((ENNReal.tendsto_toReal (measure_ne_top Q _)).comp
      (tendsto_measure_iUnion_atTop (μ := Q) fun _ _ hab _ hz ↦ mem_ruinStepSurvSet_iff.mpr
        fun n ↦ (mem_ruinStepSurvSet_iff.mp hz n).trans (Nat.cast_le.mpr hab))).congr
      fun m ↦ by simp [Q, measureReal_def]
  have h_meas_tail : Measurable fun s : ℝ ↦ μX.real (Set.Ioi s) :=
    (Antitone.measurable (f := fun s : ℝ ↦ μX (Set.Ioi s)) fun a b hab ↦
      measure_mono (Set.Ioi_subset_Ioi hab)).ennreal_toReal
  have hC₀_eq_zero : C₀ = 0 := by
    have h_psi_real_lim : Tendsto ψ_y atTop (𝓝 0) := by
      refine squeeze_zero' (eventually_ge_atTop 0 |>.mono fun v _ ↦ (hψ_b v).1)
        (eventually_ge_atTop 0 |>.mono fun v _ ↦ stepDeficitTail_le_one_sub_surv hlam μX c y v) ?_
      have h_mono_one_sub : Antitone (fun v : ℝ ↦ 1 - ruinStepSurv lam μX c v) :=
        fun a b hab ↦ sub_le_sub_left (monotone_ruinStepSurv lam μX hlam c hab) 1
      refine tendsto_order.mpr ⟨fun l hl ↦ Eventually.of_forall fun v ↦
        hl.trans_le (sub_nonneg.mpr (ruinStepSurv_bounds hlam μX c v).2), fun b hb ↦ ?_⟩
      obtain ⟨m, hm⟩ :=
        (((tendsto_const_nhds.sub h_surv_lim :
          Tendsto (fun m : ℕ ↦ 1 - ruinStepSurv lam μX c (m : ℝ)) atTop (𝓝 (1 - 1)))).eventually
          (gt_mem_nhds (by simpa using hb))).exists
      filter_upwards [eventually_ge_atTop (m : ℝ)] with v hv
      exact (h_mono_one_sub hv).trans_lt hm
    have h_tail_tendsto : Tendsto (fun w : ℝ ↦ ∫ t in Set.Ioi (w + y), μX.real (Set.Ioi t))
        atTop (𝓝 0) := by
      let F_tail : ℝ → ℝ → ℝ := fun w t ↦
        (Set.Ioi (w + y)).indicator (fun s ↦ μX.real (Set.Ioi s)) t
      have h_ind : ∀ w ≥ (0 : ℝ), ∫ t in Set.Ioi (w + y), μX.real (Set.Ioi t) =
          ∫ t in Set.Ioi (0 : ℝ), F_tail w t := fun w hw ↦ by
        dsimp only [F_tail]
        rw [setIntegral_indicator measurableSet_Ioi,
          Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi (by linarith))]
      refine Tendsto.congr' (eventually_ge_atTop (0 : ℝ) |>.mono fun w hw ↦ (h_ind w hw).symm) ?_
      simpa only [integral_zero] using
        tendsto_integral_filter_of_dominated_convergence (F := F_tail)
          (f := fun _ ↦ (0 : ℝ)) (bound := fun s ↦ μX.real (Set.Ioi s))
          (Eventually.of_forall fun w ↦
            (h_meas_tail.indicator measurableSet_Ioi).aestronglyMeasurable)
          (Eventually.of_forall fun w ↦ ae_of_all _ fun t ↦ by
            dsimp only [F_tail]
            by_cases ht : t ∈ Set.Ioi (w + y)
            · rw [Set.indicator_of_mem ht, Real.norm_of_nonneg measureReal_nonneg]
            · rw [Set.indicator_of_notMem ht, norm_zero]; exact measureReal_nonneg)
          (h_tail_int 0) (ae_of_all _ fun t ↦ tendsto_const_nhds.congr' <| by
            filter_upwards [eventually_gt_atTop t] with w hw
            dsimp only [F_tail]
            rw [Set.indicator_of_notMem (not_lt.mpr (by linarith))])
    have h_conv_tendsto : Tendsto
        (fun w : ℝ ↦ ∫ t in Set.Ioc 0 w, ψ_y (w - t) * μX.real (Set.Ioi t)) atTop (𝓝 0) := by
      let F_conv : ℝ → ℝ → ℝ := fun w t ↦
        (Set.Ioc 0 w).indicator (fun s ↦ ψ_y (w - s) * μX.real (Set.Ioi s)) t
      have h_eq_ind : ∀ w ≥ (0 : ℝ),
          ∫ t in Set.Ioc 0 w, ψ_y (w - t) * μX.real (Set.Ioi t) =
            ∫ t in Set.Ioi (0 : ℝ), F_conv w t := fun w _ ↦ by
        dsimp only [F_conv]
        rw [setIntegral_indicator measurableSet_Ioc,
          Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self]
      have h_pt_conv : ∀ t : ℝ, Tendsto (fun w : ℝ ↦ F_conv w t) atTop (𝓝 0) := fun t ↦ by
        by_cases ht0 : 0 < t
        · have h_sub_top : Tendsto (fun w : ℝ ↦ w - t) atTop atTop :=
            tendsto_atTop_add_const_right atTop (-t) tendsto_id
          have h_prod : Tendsto (fun w : ℝ ↦ ψ_y (w - t) * μX.real (Set.Ioi t)) atTop (𝓝 0) := by
            simpa using (h_psi_real_lim.comp h_sub_top).mul_const (μX.real (Set.Ioi t))
          exact h_prod.congr' (by
            filter_upwards [eventually_ge_atTop t] with w hw
            dsimp only [F_conv]
            rw [Set.indicator_of_mem (show t ∈ Set.Ioc 0 w from ⟨ht0, hw⟩)])
        · exact (tendsto_const_nhds (x := (0 : ℝ))).congr' (Eventually.of_forall fun w ↦ by
            dsimp only [F_conv]
            rw [Set.indicator_of_notMem (show t ∉ Set.Ioc 0 w from fun h ↦ ht0 h.1)])
      refine Tendsto.congr'
        (eventually_ge_atTop (0 : ℝ) |>.mono fun w hw ↦ (h_eq_ind w hw).symm) ?_
      simpa only [integral_zero] using
        tendsto_integral_filter_of_dominated_convergence (F := F_conv)
          (f := fun _ ↦ (0 : ℝ)) (bound := fun s ↦ μX.real (Set.Ioi s))
          (Eventually.of_forall fun w ↦
            (((hψ_meas.comp (measurable_const.sub measurable_id)).mul h_meas_tail).indicator
              measurableSet_Ioc).aestronglyMeasurable)
          (Eventually.of_forall fun w ↦ ae_of_all _ fun t ↦ by
            dsimp only [F_conv]
            by_cases ht : t ∈ Set.Ioc 0 w
            · rw [Set.indicator_of_mem ht,
                Real.norm_of_nonneg (mul_nonneg (hψ_b (w - t)).1 measureReal_nonneg)]
              exact mul_le_of_le_one_left measureReal_nonneg (hψ_b (w - t)).2
            · rw [Set.indicator_of_notMem ht, norm_zero]; exact measureReal_nonneg)
          (h_tail_int 0) (ae_of_all _ h_pt_conv)
    have h_lhs_tendsto : Tendsto (fun w : ℝ ↦ ψ_y w - C₀) atTop (𝓝 (-C₀)) := by
      simpa using h_psi_real_lim.sub_const C₀
    have h_rhs_tendsto : Tendsto (fun w : ℝ ↦
        α * ((∫ t in Set.Ioc 0 w, ψ_y (w - t) * μX.real (Set.Ioi t)) +
          ∫ t in Set.Ioi (w + y), μX.real (Set.Ioi t))) atTop (𝓝 0) := by
      simpa using (h_conv_tendsto.add h_tail_tendsto).const_mul α
    have h_lim_eq := tendsto_nhds_unique h_lhs_tendsto
      (h_rhs_tendsto.congr' (eventually_ge_atTop 0 |>.mono fun w hw ↦ (h_diff_eq w hw).symm))
    exact neg_eq_zero.mp h_lim_eq
  have h_u := h_diff_eq u hu
  rw [hC₀_eq_zero, sub_zero] at h_u
  exact h_u

/-- **Defective renewal integral equation for the deficit at ruin**: in the classical
Cramér–Lundberg risk model with Poisson arrival rate `0 < lam`, premium rate `0 < c`, positive
integrable claim law `μX` (`μX (Set.Iic 0) = 0`, `Integrable (fun x ↦ |x|) μX`), and net-profit
condition `claimLoadRatio lam μX c < 1`, for all `0 ≤ u` and `0 ≤ y`,
`\overline{G}(u, y) = \frac{\lambda}{c} \left( \int_0^u \overline{G}(u - t, y) \overline{F}(t)\,dt
+ \int_{u + y}^\infty \overline{F}(t)\,dt \right)`. -/
theorem deficitTail_eq_renewal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℝ → Ω → ℕ} {T_arr : ℕ → Ω → ℝ} {X : ℕ → Ω → ℝ}
    {lam c u y : ℝ} {μX : Measure ℝ}
    (hlam : 0 < lam) (hT_meas : ∀ k, Measurable (T_arr k)) (h0 : ∀ ω, T_arr 0 ω = 0)
    (hΔ_indep : iIndepFun (fun k ω ↦ T_arr (k + 1) ω - T_arr k ω) P)
    (hΔ_law : ∀ k, HasLaw (fun ω ↦ T_arr (k + 1) ω - T_arr k ω) (expMeasure lam) P)
    (hN : ∀ t ω, N t ω = sSup {k : ℕ | T_arr k ω ≤ t})
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X P)
    (hX_law : ∀ i, HasLaw (X i) μX P)
    (h_indep : IndepFun (fun ω k ↦ T_arr (k + 1) ω - T_arr k ω) (fun ω i ↦ X i ω) P)
    (h_supp : μX (Set.Iic 0) = 0) (h_int : Integrable (fun x : ℝ ↦ |x|) μX)
    (hc : 0 < c) (h_net : claimLoadRatio lam μX c < 1) (hu : 0 ≤ u) (hy : 0 ≤ y) :
    deficitTail P u y c N X =
      (lam / c) * ((∫ t in Set.Ioc 0 u, deficitTail P (u - t) y c N X * μX.real (Set.Ioi t)) +
        ∫ t in Set.Ioi (u + y), μX.real (Set.Ioi t)) := by
  let _ : IsProbabilityMeasure μX := (hX_law 0).isProbabilityMeasure_iff.mp inferInstance
  have h_bridge : ∀ s : ℝ, deficitTail P s y c N X = stepDeficitTail lam μX c y s := fun s ↦
    deficitTail_eq_stepDeficitTail s y c hlam hT_meas h0 hΔ_indep hΔ_law hN
      hX_meas hX_indep hX_law h_indep hc.le
  simp_rw [h_bridge]
  exact stepDeficitTail_eq_renewal h_supp h_int hlam hc h_net hu hy


end Papers.arxiv_2511_12218
