module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoonbok Lee, Łukasz Pańkowski,
   "Universality of the zeta function in short intervals", arXiv:2502.15364 (v1),
   https://arxiv.org/abs/2502.15364, DOI: https://doi.org/10.1007/s11139-025-01144-0. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_15364.ShortIntervalDirichletL2
public import Papers.arxiv_2502_15364.TorusEulerL2
public import Papers.arxiv_2502_15364.CurveErgodic
public import Papers.arxiv_2502_15364.VoroninDenseness

import Papers.arxiv_2502_15364.DiscLogarithm
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Topology.MetricSpace.Equicontinuity

/-!
# Section 3 Phase-Aligned Prime-Logarithm Approximation Bridge

This module establishes the shared Section 3 prime Euler-product approximation on closed discs
$\overline{B}(s_0, r) \subseteq \mathcal{U}$ from Yoonbok Lee and Łukasz Pańkowski,
*Universality of the zeta function in short intervals* (`arXiv:2502.15364v1`, *The Ramanujan
Journal*, 2025), under standard Lean axioms.

Combining Karatsuba–Voronin denseness (`VoroninDenseness`), closed-cylinder uniform curve
ergodicity (`CurveErgodic`), orthogonal torus $L^2$ orthogonality (`TorusEulerL2`), the
short-interval Montgomery–Vaughan prime-tail $L^2$ bound (`ShortIntervalDirichletL2`), Markov's
inequality, and the Bergman $L^2$ disc bound (`Defs`), we show that for any continuous
interior-analytic target $g$ on $\overline{B}(s_0, r)$, any short-interval window $H(T) \to \infty$,
and any $\eta > 0$, there exist $\delta \in (0, 1]$, a finite set $M$ of primes, phases $\theta$,
and a threshold $y^* \ge 2$ such that for all large $T$ and all cutoffs $y^* \le Y \le H(T)$,
$-\sum_{p \le Y} \log(1 - p^{-(s + i\tau)})$ approximates $g(s)$ within $3\eta$ on a subset of
$[T, T + H(T)]$ of Lebesgue measure at least $\frac{1}{2} \delta^{|M|} H(T)$.

## Main declarations

* `Papers.arxiv_2502_15364.exists_phaseAlignSet_log_approx_subset`
-/

public section

open Complex Real Filter Set Finset MeasureTheory Metric
open scoped Topology

namespace Papers.arxiv_2502_15364

/-! ### 1. Closed Phase Cylinders and Measurability Helpers -/

private def closedPhaseTorusSet {n : ℕ} (δ : ℝ) (S : Set (Fin n)) (θ : Fin n → ℝ) :
    Set (Fin n → ℝ) :=
  {ϑ ∈ unitCube n | ∀ i ∈ S, Real.distInt (θ i - ϑ i) ≤ δ / 2}

private lemma mem_closedPhaseTorusSet {n : ℕ} {δ : ℝ} {S : Set (Fin n)} {θ ϑ : Fin n → ℝ} :
    ϑ ∈ closedPhaseTorusSet δ S θ ↔
      ϑ ∈ unitCube n ∧ ∀ i ∈ S, Real.distInt (θ i - ϑ i) ≤ δ / 2 := by
  rfl

private lemma closedPhaseTorusSet_subset_unitCube {n : ℕ} (δ : ℝ) (S : Set (Fin n))
    (θ : Fin n → ℝ) :
    closedPhaseTorusSet δ S θ ⊆ unitCube n := fun _ h ↦ h.1

private lemma phaseTorusSet_subset_closedPhaseTorusSet {n : ℕ} (δ : ℝ) (S : Set (Fin n))
    (θ : Fin n → ℝ) :
    phaseTorusSet δ S θ ⊆ closedPhaseTorusSet δ S θ := fun _ h ↦
  ⟨(mem_phaseTorusSet.mp h).1, fun i hi ↦ ((mem_phaseTorusSet.mp h).2 i hi).le⟩

private lemma isClosed_closedPhaseTorusSet {n : ℕ} (δ : ℝ) (S : Set (Fin n))
    (θ : Fin n → ℝ) :
    IsClosed (closedPhaseTorusSet δ S θ) := by
  have heq : closedPhaseTorusSet δ S θ =
      unitCube n ∩ ⋂ i ∈ S, {ϑ : Fin n → ℝ | Real.distInt (θ i - ϑ i) ≤ δ / 2} := by
    ext ϑ; simp [mem_closedPhaseTorusSet]
  rw [heq]
  refine (by rw [unitCube_def]; exact isClosed_set_pi fun _ _ ↦ isClosed_Icc :
    IsClosed (unitCube n)).inter (isClosed_biInter fun i _ ↦ ?_)
  exact isClosed_le (Real.continuous_distInt.comp (continuous_const.sub (continuous_apply i)))
    continuous_const

private lemma volume_closedPhaseTorusSet_sdiff_phaseTorusSet {n : ℕ} (δ : ℝ)
    (S : Set (Fin n)) (θ : Fin n → ℝ) :
    volume (closedPhaseTorusSet δ S θ \ phaseTorusSet δ S θ) = 0 := by
  have hsub : closedPhaseTorusSet δ S θ \ phaseTorusSet δ S θ ⊆
      ⋃ (i : Fin n) (m : ℤ),
        (Set.pi Set.univ (fun k : Fin n ↦
            if k = i then ({θ i - (m : ℝ) - δ / 2} : Set ℝ) else Set.univ) ∪
          Set.pi Set.univ (fun k : Fin n ↦
            if k = i then ({θ i - (m : ℝ) + δ / 2} : Set ℝ) else Set.univ)) := by
    rintro ϑ ⟨h1, h2⟩
    rw [mem_closedPhaseTorusSet] at h1
    rw [mem_phaseTorusSet, not_and] at h2
    have hnot : ¬ ∀ i ∈ S, Real.distInt (θ i - ϑ i) < δ / 2 := fun h ↦ h2 h1.1 h
    push Not at hnot
    obtain ⟨i, hiS, hi_ge⟩ := hnot
    have heq_r : Real.distInt (θ i - ϑ i) = δ / 2 := le_antisymm (h1.2 i hiS) hi_ge
    obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq (θ i - ϑ i)
    rw [heq_r] at hm
    have hmul : (ϑ i - (θ i - (m : ℝ) - δ / 2)) * (ϑ i - (θ i - (m : ℝ) + δ / 2)) = 0 := by
      have hsq : ((θ i - ϑ i) - (m : ℝ)) ^ 2 = (δ / 2) ^ 2 := by rw [← sq_abs, ← hm]
      calc (ϑ i - (θ i - (m : ℝ) - δ / 2)) * (ϑ i - (θ i - (m : ℝ) + δ / 2))
          = ((θ i - ϑ i) - (m : ℝ)) ^ 2 - (δ / 2) ^ 2 := by ring
        _ = 0 := by rw [hsq, sub_self]
    refine Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨m, ?_⟩⟩
    rcases mul_eq_zero.mp hmul with hL | hR
    · refine Or.inl fun k _ ↦ ?_
      dsimp only; split_ifs with hki
      · subst hki; exact sub_eq_zero.mp hL
      · trivial
    · refine Or.inr fun k _ ↦ ?_
      dsimp only; split_ifs with hki
      · subst hki; exact sub_eq_zero.mp hR
      · trivial
  refine measure_mono_null hsub (measure_iUnion_null fun i ↦ measure_iUnion_null fun _ ↦
    measure_union_null ?_ ?_)
  · rw [MeasureTheory.volume_pi_pi]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  · rw [MeasureTheory.volume_pi_pi]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

private lemma isJordanMeasurable_closedPhaseTorusSet {n : ℕ} (δ : ℝ) (S : Set (Fin n))
    (θ : Fin n → ℝ) :
    IsJordanMeasurable (closedPhaseTorusSet δ S θ) := by
  rw [isJordanMeasurable_def]
  have hcube : Bornology.IsBounded (unitCube n) := by
    rw [unitCube_def]; exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).isBounded
  refine ⟨hcube.subset (closedPhaseTorusSet_subset_unitCube δ S θ), ?_⟩
  have hfr : frontier (closedPhaseTorusSet δ S θ) ⊆
      (closedPhaseTorusSet δ S θ \ phaseTorusSet δ S θ) ∪ frontier (phaseTorusSet δ S θ) := by
    rintro ϑ ⟨h1, h2⟩
    rw [(isClosed_closedPhaseTorusSet δ S θ).closure_eq] at h1
    by_cases hp : ϑ ∈ phaseTorusSet δ S θ
    · refine Or.inr ⟨subset_closure hp, fun hint ↦ h2 ?_⟩
      exact interior_mono (phaseTorusSet_subset_closedPhaseTorusSet δ S θ) hint
    · exact Or.inl ⟨h1, hp⟩
  exact measure_mono_null hfr
    (measure_union_null (volume_closedPhaseTorusSet_sdiff_phaseTorusSet δ S θ)
      ((isJordanMeasurable_def _).mp (isJordanMeasurable_phaseTorusSet δ S θ)).2)

private lemma measurableSet_phaseAlignSet (δ : ℝ) (M : Finset ℕ) (θ : ℕ → ℝ) (T H : ℝ) :
    MeasurableSet (phaseAlignSet δ M θ T H) := by
  have heq : phaseAlignSet δ M θ T H =
      Icc T (T + H) ∩ ⋂ p ∈ M,
        {τ : ℝ | Real.distInt (θ p - τ * Real.log p / (2 * Real.pi)) < δ / 2} := by
    ext τ; simp [phaseAlignSet_def]
  rw [heq]
  refine measurableSet_Icc.inter (MeasurableSet.biInter M.countable_toSet fun p _ ↦ ?_)
  exact (isOpen_lt (Real.continuous_distInt.comp (continuous_const.sub
    ((continuous_id.mul continuous_const).div_const _))) continuous_const).measurableSet

private lemma measurable_evalOnSubtype {n : ℕ} {D : Set (Fin n → ℝ)}
    (hD : IsClosed D) (F : C(D, ℂ)) :
    Measurable (evalOnSubtype F) := by
  classical
  refine measurable_of_isOpen fun U hU ↦ ?_
  obtain ⟨V, hV_open, hV_eq⟩ := isOpen_induced_iff.mp (F.continuous.isOpen_preimage U hU)
  have hpre : (evalOnSubtype F) ⁻¹' U = (D ∩ V) ∪ (if (0 : ℂ) ∈ U then Dᶜ else ∅) := by
    ext x; simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff]
    by_cases hx : x ∈ D
    · simp only [evalOnSubtype_of_mem _ hx, hx, true_and]
      have hxV : x ∈ V ↔ (⟨x, hx⟩ : D) ∈ (F : D → ℂ) ⁻¹' U := by rw [← hV_eq]; rfl
      rw [hxV, Set.mem_preimage]; split_ifs <;> simp [hx]
    · simp only [evalOnSubtype_of_notMem _ hx, hx, false_and, false_or]
      split_ifs with h0 <;> simp [hx, h0]
  rw [hpre]
  refine (hD.measurableSet.inter hV_open.measurableSet).union ?_
  split_ifs
  · exact hD.isOpen_compl.measurableSet
  · exact MeasurableSet.empty

private lemma measurable_fractVec {n : ℕ} : Measurable (fractVec (n := n)) := by
  rw [funext fractVec_def]
  exact Measurable.of_eval fun i ↦ measurable_fract.comp (measurable_pi_apply i)

/-! ### 2. Phase Alignment, Complex-Logarithm Lipschitz, and Continuity Estimates -/

private lemma natCast_cpow_neg_shift {p : ℕ} (hp : Nat.Prime p) (s : ℂ) (τ : ℝ) :
    (p : ℂ) ^ (-(s + (τ : ℂ) * I)) =
      CircleMethod.stdExp (-(τ * Real.log p / (2 * Real.pi))) / (p : ℂ) ^ s := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hlogp : Complex.log (p : ℂ) = (Real.log p : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log hp_pos.le]
  rw [show -(s + (τ : ℂ) * I) = -s + (-((τ : ℂ) * I)) by ring, Complex.cpow_add _ _ hp_ne,
    Complex.cpow_neg, ← div_eq_inv_mul, Complex.cpow_def_of_ne_zero hp_ne, hlogp,
    CircleMethod.stdExp_def]
  congr 2; push_cast; field_simp [Real.pi_ne_zero]

private lemma norm_neg_clog_one_sub_sub_le {ρ : ℝ} (hρ : ρ < 1) {w₁ w₂ : ℂ}
    (hw₁ : ‖w₁‖ ≤ ρ) (hw₂ : ‖w₂‖ ≤ ρ) :
    ‖-Complex.log (1 - w₁) - (-Complex.log (1 - w₂))‖ ≤ (1 - ρ)⁻¹ * ‖w₁ - w₂‖ := by
  let γ : ℝ → ℂ := fun t ↦ w₁ + (t : ℂ) * (w₂ - w₁)
  have hγ_norm : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ ≤ ρ := fun t ⟨ht0, ht1⟩ ↦ by
    have heq : γ t = ((1 - t : ℝ) : ℂ) * w₁ + (t : ℂ) * w₂ := by
      dsimp only [γ]; push_cast; ring
    rw [heq]
    calc ‖((1 - t : ℝ) : ℂ) * w₁ + (t : ℂ) * w₂‖
        ≤ ‖((1 - t : ℝ) : ℂ) * w₁‖ + ‖(t : ℂ) * w₂‖ := norm_add_le _ _
      _ = (1 - t) * ‖w₁‖ + t * ‖w₂‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (sub_nonneg.mpr ht1), Real.norm_of_nonneg ht0]
      _ ≤ (1 - t) * ρ + t * ρ := by nlinarith
      _ = ρ := by ring
  have h1γ_re : ∀ t ∈ Icc (0 : ℝ) 1, 1 - ρ ≤ (1 - γ t).re := fun t ht ↦ by
    have habs : |(γ t).re| ≤ ‖γ t‖ := Complex.abs_re_le_norm (γ t)
    rw [sub_re, one_re]; linarith [(abs_le.mp (habs.trans (hγ_norm t ht))).2]
  have h1γ_slit : ∀ t ∈ Icc (0 : ℝ) 1, 1 - γ t ∈ Complex.slitPlane := fun t ht ↦
    Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith [h1γ_re t ht]))
  have h1γ_norm : ∀ t ∈ Icc (0 : ℝ) 1, 1 - ρ ≤ ‖1 - γ t‖ := fun t ht ↦
    (h1γ_re t ht).trans (le_trans (le_abs_self _) (Complex.abs_re_le_norm _))
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ -Complex.log (1 - γ x)) ((w₂ - w₁) / (1 - γ t)) t := by
    intro t ht
    have h1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) (1 : ℂ) t := by
      simpa [Complex.real_smul] using (hasDerivAt_id t).smul_const (1 : ℂ)
    have hlin : HasDerivAt (fun x : ℝ ↦ 1 - γ x) (-(w₂ - w₁)) t := by
      simpa [γ] using ((h1.mul_const (w₂ - w₁)).const_add w₁).const_sub (1 : ℂ)
    refine (hlin.clog_real (h1γ_slit t ht)).neg.congr_deriv ?_
    ring
  have hcont : ContinuousOn (fun t : ℝ ↦ (w₂ - w₁) / (1 - γ t)) (Icc (0 : ℝ) 1) := by
    refine ContinuousOn.div continuousOn_const ?_ fun t ht ↦
      Complex.slitPlane_ne_zero (h1γ_slit t ht)
    dsimp only [γ]; fun_prop
  have hcont_u : ContinuousOn (fun t : ℝ ↦ (w₂ - w₁) / (1 - γ t)) (Set.uIcc 0 1) := by
    simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hcont
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ hderiv t (by simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using ht))
    hcont_u.intervalIntegrable
  have h0 : γ 0 = w₁ := by simp [γ]
  have h1 : γ 1 = w₂ := by simp [γ]
  rw [h0, h1] at hint
  rw [show -Complex.log (1 - w₁) - (-Complex.log (1 - w₂)) =
      -((-Complex.log (1 - w₂)) - (-Complex.log (1 - w₁))) by ring, norm_neg, ← hint]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := (1 - ρ)⁻¹ * ‖w₁ - w₂‖) fun t ht ↦ ?_).trans_eq ?_
  · rw [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
    have htI : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
    rw [norm_div, norm_sub_rev]
    calc ‖w₁ - w₂‖ / ‖1 - γ t‖ ≤ ‖w₁ - w₂‖ / (1 - ρ) :=
          div_le_div_of_nonneg_left (norm_nonneg _) (by linarith) (h1γ_norm t htI)
      _ = (1 - ρ)⁻¹ * ‖w₁ - w₂‖ := by ring
  · rw [sub_zero, abs_one, mul_one]

private lemma norm_eulerLog_sub_phase_le {p : ℕ} (hp : Nat.Prime p) {σ₁ : ℝ} (hσ₁ : 1 / 2 < σ₁)
    {s : ℂ} (hs : σ₁ ≤ s.re) (θ τ : ℝ) :
    ‖-Complex.log (1 - CircleMethod.stdExp (-θ) / (p : ℂ) ^ s) -
        (-Complex.log (1 - (p : ℂ) ^ (-(s + (τ : ℂ) * I))))‖ ≤
      (1 - (2 : ℝ) ^ (-σ₁))⁻¹ *
        (2 * Real.pi * Real.distInt (θ - τ * Real.log p / (2 * Real.pi))) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hs_pos : 0 < s.re := by linarith
  set ρ : ℝ := (2 : ℝ) ^ (-σ₁)
  have hρ_lt1 : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hw_le : ∀ α : ℝ, ‖CircleMethod.stdExp α / (p : ℂ) ^ s‖ ≤ ρ := fun α ↦ by
    rw [norm_div, CircleMethod.norm_stdExp, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos hp_pos, one_div, ← Real.rpow_neg hp_pos.le]
    exact (Real.rpow_le_rpow_of_nonpos zero_lt_two hp_ge2 (by linarith)).trans
      (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith))
  rw [natCast_cpow_neg_shift hp s τ]
  refine (norm_neg_clog_one_sub_sub_le hρ_lt1 (hw_le _) (hw_le _)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (by linarith))
  rw [← sub_div, norm_div, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos]
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) ^ s.re := Real.one_le_rpow (by linarith) hs_pos.le
  calc ‖CircleMethod.stdExp (-θ) - CircleMethod.stdExp (-(τ * Real.log p / (2 * Real.pi)))‖ /
        (p : ℝ) ^ s.re
      ≤ ‖CircleMethod.stdExp (-θ) - CircleMethod.stdExp (-(τ * Real.log p / (2 * Real.pi)))‖ :=
        div_le_self (norm_nonneg _) hp_ge1
    _ ≤ 2 * Real.pi * Real.distInt ((-θ) - (-(τ * Real.log p / (2 * Real.pi)))) :=
        CircleMethod.norm_stdExp_sub_stdExp_le_two_pi_mul_distInt _ _
    _ = 2 * Real.pi * Real.distInt (θ - τ * Real.log p / (2 * Real.pi)) := by
        rw [show (-θ) - (-(τ * Real.log p / (2 * Real.pi))) =
          -(θ - τ * Real.log p / (2 * Real.pi)) by ring, Real.distInt_neg]

private lemma continuousOn_eulerLog_sum_sq_prod {s₀ : ℂ} {R σ₁' : ℝ}
    (hσ₁' : 0 < σ₁') (hs_re : ∀ s ∈ closedBall s₀ R, σ₁' ≤ s.re)
    (A : Finset ℕ) (hA : ∀ p ∈ A, Nat.Prime p) (S : Set ℝ) :
    ContinuousOn (fun q : ℂ × ℝ ↦
        ‖∑ p ∈ A, -Complex.log (1 - (p : ℂ) ^ (-(q.1 + (q.2 : ℂ) * I)))‖ ^ 2)
      (closedBall s₀ R ×ˢ S) := by
  refine (continuous_pow 2).comp_continuousOn (ContinuousOn.norm (continuousOn_finsetSum A
    fun p hp ↦ ?_))
  have hp_pr := hA p hp
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pr.ne_zero
  have hcp : Continuous (fun q : ℂ × ℝ ↦ (p : ℂ) ^ (-(q.1 + (q.2 : ℂ) * I))) :=
    Continuous.const_cpow (by fun_prop) (Or.inl hp_ne)
  refine ContinuousOn.neg (ContinuousOn.clog (continuousOn_const.sub hcp.continuousOn) ?_)
  rintro ⟨s, τ⟩ ⟨hs, _⟩
  refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
  have hnorm := norm_stdExp_div_natCast_cpow_lt_one hp_pr.two_le (s := s)
    (τ * Real.log p / (2 * Real.pi)) (by linarith [hs_re s hs])
  rw [← natCast_cpow_neg_shift hp_pr s τ] at hnorm
  have habs := Complex.abs_re_le_norm ((p : ℂ) ^ (-(s + (τ : ℂ) * I)))
  rw [sub_re, one_re]; linarith [abs_le.mp habs]

private noncomputable def torusEulerSqTerm {n : ℕ} (pVec : Fin n → ℕ)
    (S_M : Finset (Fin n)) (s : ℂ) (x : Fin n → ℝ) : ℂ :=
  ((‖∑ i ∈ S_M, -Complex.log (1 - CircleMethod.stdExp (-x i) / (pVec i : ℂ) ^ s)‖ ^ 2 : ℝ) : ℂ)

private lemma continuousOn_torus_eulerLog_sq {s₀ : ℂ} {R σ₁' : ℝ}
    (hσ₁' : 0 < σ₁') (hs_re : ∀ s ∈ closedBall s₀ R, σ₁' ≤ s.re)
    {n : ℕ} (pVec : Fin n → ℕ) (hp_pr : ∀ i : Fin n, Nat.Prime (pVec i))
    (S_M : Finset (Fin n)) (D_cl : Set (Fin n → ℝ)) :
    ContinuousOn (fun q : ℂ × (Fin n → ℝ) ↦ torusEulerSqTerm pVec S_M q.1 q.2)
      (closedBall s₀ R ×ˢ D_cl) := by
  dsimp only [torusEulerSqTerm]
  refine Complex.continuous_ofReal.comp_continuousOn ((continuous_pow 2).comp_continuousOn
    (ContinuousOn.norm (continuousOn_finsetSum S_M fun i _ ↦ ?_)))
  have hp_ne : (pVec i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hp_pr i).ne_zero
  have hnum : Continuous (fun q : ℂ × (Fin n → ℝ) ↦ CircleMethod.stdExp (-q.2 i)) :=
    CircleMethod.continuous_stdExp.comp (continuous_neg.comp
      ((continuous_apply i).comp continuous_snd))
  have hden : Continuous (fun q : ℂ × (Fin n → ℝ) ↦ (pVec i : ℂ) ^ q.1) :=
    Continuous.const_cpow continuous_fst (Or.inl hp_ne)
  have hcp : ContinuousOn (fun q : ℂ × (Fin n → ℝ) ↦
      CircleMethod.stdExp (-q.2 i) / (pVec i : ℂ) ^ q.1) (closedBall s₀ R ×ˢ D_cl) :=
    hnum.continuousOn.div hden.continuousOn fun q _ ↦ Complex.cpow_ne_zero_iff.mpr (Or.inl hp_ne)
  refine ContinuousOn.neg (ContinuousOn.clog (continuousOn_const.sub hcp) ?_)
  rintro ⟨s, x⟩ ⟨hs, _⟩
  refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
  have hnorm := norm_stdExp_div_natCast_cpow_lt_one (hp_pr i).two_le (s := s) (x i)
    (by linarith [hs_re s hs])
  have habs := Complex.abs_re_le_norm (CircleMethod.stdExp (-x i) / (pVec i : ℂ) ^ s)
  rw [sub_re, one_re]; linarith [abs_le.mp habs]

/-! ### 3. Joint Ergodic + Short-Interval Tail L² Bound on `phaseAlignSet` -/

private noncomputable def torusEulerMap {s₀ : ℂ} {R σ₁' : ℝ}
    (hσ₁' : 0 < σ₁') (hs_re : ∀ s ∈ closedBall s₀ R, σ₁' ≤ s.re)
    {n : ℕ} (pVec : Fin n → ℕ) (hp_pr : ∀ i : Fin n, Nat.Prime (pVec i))
    (S_M : Finset (Fin n)) (D_cl : Set (Fin n → ℝ)) (s : closedBall s₀ R) : C(D_cl, ℂ) where
  toFun x := torusEulerSqTerm pVec S_M s.1 x.1
  continuous_toFun := by
    dsimp only [torusEulerSqTerm]
    refine Complex.continuous_ofReal.comp ((continuous_pow 2).comp (Continuous.norm
      (continuous_finsetSum S_M fun i _ ↦ ?_)))
    have hnum : Continuous (fun x : D_cl ↦ CircleMethod.stdExp (-x.1 i)) :=
      CircleMethod.continuous_stdExp.comp
        (continuous_neg.comp ((continuous_apply i).comp continuous_subtype_val))
    refine Continuous.neg ((continuous_const.sub (hnum.div_const _)).clog fun x ↦ ?_)
    refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
    have hnorm := norm_stdExp_div_natCast_cpow_lt_one (hp_pr i).two_le (s := s.1) (x.1 i)
      (by linarith [hs_re s.1 s.2])
    have habs := Complex.abs_re_le_norm (CircleMethod.stdExp (-x.1 i) / (pVec i : ℂ) ^ s.1)
    change 0 < (1 - CircleMethod.stdExp (-x.1 i) / (pVec i : ℂ) ^ s.1).re
    rw [sub_re, one_re]; linarith [abs_le.mp habs]

private lemma integral_phaseAlignSet_pointwise_le {s₀ : ℂ} {R σ₁' : ℝ}
    (hσ₁' : 1 / 2 < σ₁') (hs_re_ge : ∀ s ∈ closedBall s₀ R, σ₁' ≤ s.re)
    {n : ℕ} (pVec : Fin n → ℕ) (hp_pr : ∀ i : Fin n, Nat.Prime (pVec i))
    (hinj : Function.Injective pVec) (S_M : Finset (Fin n))
    {δ y : ℝ} {M : Finset ℕ} (θ : ℕ → ℝ) {H : ℝ → ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hy : 0 < y)
    (hTM_card : (Finset.univ \ S_M).card = M.card)
    (hp_gt : ∀ i ∈ S_M, y < (pVec i : ℝ))
    (hTM_in : ∀ i ∈ Finset.univ \ S_M, pVec i ∈ M)
    (hH : Tendsto H atTop atTop) :
    let c_tor := (Real.pi ^ 2 / 6) * (2 * σ₁' / (2 * σ₁' - 1))
    ∀ᶠ T in atTop, ∀ s ∈ closedBall s₀ R,
      (∫ τ in phaseAlignSet δ M θ T (H T),
        ‖∑ i ∈ S_M, -Complex.log (1 - (pVec i : ℂ) ^ (-(s + (τ : ℂ) * I)))‖ ^ 2) ≤
        (c_tor + 1) * δ ^ M.card * y ^ (1 - 2 * σ₁') * H T := by
  dsimp only
  set T_M : Finset (Fin n) := Finset.univ \ S_M
  set c_tor : ℝ := (Real.pi ^ 2 / 6) * (2 * σ₁' / (2 * σ₁' - 1))
  set α : Fin n → ℝ := fun i ↦ Real.log (pVec i) / (2 * Real.pi)
  set θVec : Fin n → ℝ := fun i ↦ θ (pVec i)
  have hα : LinearIndependent ℚ α := linearIndependent_prime_log_div_two_pi hp_pr hinj
  have hγ_ud : IsUnifDistModOneShort (fun τ i ↦ τ * α i) H := isUnifDistModOneShort_linear hα hH
  have hγ_meas : Measurable (fun τ i ↦ τ * α i) :=
    Measurable.of_eval fun i ↦ measurable_id.mul measurable_const
  set D_cl : Set (Fin n → ℝ) := closedPhaseTorusSet δ (T_M : Set (Fin n)) θVec
  have hD_sub : D_cl ⊆ unitCube n := closedPhaseTorusSet_subset_unitCube δ _ θVec
  have hD_closed : IsClosed D_cl := isClosed_closedPhaseTorusSet δ _ θVec
  have hD_jord : IsJordanMeasurable D_cl := isJordanMeasurable_closedPhaseTorusSet δ _ θVec
  have hD_comp : IsCompact D_cl := by
    have hcube_comp : IsCompact (unitCube n) := by
      rw [unitCube_def]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc
    exact hcube_comp.of_isClosed_subset hD_closed hD_sub
  have hgTerm_cont := continuousOn_torus_eulerLog_sq (by linarith) hs_re_ge pVec hp_pr S_M D_cl
  have hK_prod_comp : IsCompact (closedBall s₀ R ×ˢ D_cl) :=
    (isCompact_closedBall s₀ R).prod hD_comp
  obtain ⟨M_g, hM_g⟩ := hK_prod_comp.exists_bound_of_continuousOn hgTerm_cont
  let F_s : closedBall s₀ R → C(D_cl, ℂ) :=
    torusEulerMap (by linarith) hs_re_ge pVec hp_pr S_M D_cl
  let Ω : Set C(D_cl, ℂ) := Set.range F_s
  have hΩ_bdd : ∃ M : ℝ, ∀ F ∈ Ω, ∀ x : D_cl, ‖F x‖ ≤ M := by
    refine ⟨max M_g 1, ?_⟩
    rintro F ⟨s, rfl⟩ x
    change ‖torusEulerSqTerm pVec S_M s.1 x.1‖ ≤ max M_g 1
    exact (hM_g (s.1, x.1) ⟨s.2, x.2⟩).trans (le_max_left _ _)
  have hΩ_eq : Equicontinuous (fun (F : Ω) (x : D_cl) ↦ (F : C(D_cl, ℂ)) x) := by
    intro x
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    obtain ⟨η, hη_pos, hη_uc⟩ := Metric.uniformContinuousOn_iff.mp
      (hK_prod_comp.uniformContinuousOn_of_continuous hgTerm_cont) ε hε
    refine ⟨η, hη_pos, fun y hy ⟨F, s, hF_eq⟩ ↦ ?_⟩
    subst hF_eq
    change dist (torusEulerSqTerm pVec S_M s.1 x.1) (torusEulerSqTerm pVec S_M s.1 y.1) < ε
    exact hη_uc (s.1, x.1) ⟨s.2, x.2⟩ (s.1, y.1) ⟨s.2, y.2⟩ (by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_comm]; exact hy)
  have hErg := tendstoUniformlyOn_shortInterval_curve_integral hγ_meas hγ_ud
    hD_sub hD_closed hD_jord hΩ_bdd hΩ_eq
  set ε_erg : ℝ := δ ^ M.card * y ^ (1 - 2 * σ₁')
  have hε_erg_pos : 0 < ε_erg := mul_pos (pow_pos hδ0 _) (Real.rpow_pos_of_pos hy _)
  have hErg_ev := (Metric.tendstoUniformlyOn_iff.mp hErg) ε_erg hε_erg_pos
  have hH_pos : ∀ᶠ T in atTop, 1 ≤ H T := hH.eventually_ge_atTop 1
  filter_upwards [hH_pos, hErg_ev] with T hHT hT_erg s hs
  have hHT_pos : 0 < H T := by linarith
  have hfx_mem : ∀ τ, τ ∈ phaseAlignSet δ M θ T (H T) → fractVec (fun i ↦ τ * α i) ∈ D_cl := by
    intro τ hτ
    refine ⟨fractVec_mem_unitCube _, fun i hi ↦ ?_⟩
    have hmul : τ * α i = τ * Real.log (pVec i) / (2 * Real.pi) := by dsimp only [α]; ring
    rw [fractVec_apply, Int.fract, hmul,
      show θVec i - (τ * Real.log (pVec i) / (2 * Real.pi) -
          (⌊τ * Real.log (pVec i) / (2 * Real.pi)⌋ : ℝ)) =
        (θ (pVec i) - τ * Real.log (pVec i) / (2 * Real.pi)) +
          (⌊τ * Real.log (pVec i) / (2 * Real.pi)⌋ : ℝ) by dsimp only [θVec]; ring,
      Real.distInt_add_intCast]
    exact ((mem_phaseAlignSet.mp hτ).2 (pVec i) (hTM_in i hi)).le
  have hC_sub_S : phaseAlignSet δ M θ T (H T) ⊆
      {τ ∈ Icc T (T + H T) | MemModOne (fun i ↦ τ * α i) D_cl} := fun τ hτ ↦ by
    refine ⟨(mem_phaseAlignSet.mp hτ).1, (memModOne_def _ _).mpr ⟨fun i ↦ ⌊τ * α i⌋, ?_⟩⟩
    have hfx : (fun i ↦ τ * α i - (⌊τ * α i⌋ : ℝ)) = fractVec (fun i ↦ τ * α i) := by
      ext i; rw [fractVec_apply, Int.fract]
    rw [hfx]
    exact hfx_mem τ hτ
  have hC_meas := measurableSet_phaseAlignSet δ M θ T (H T)
  have hErg_s := hT_erg (F_s ⟨s, hs⟩) ⟨⟨s, hs⟩, rfl⟩
  rw [dist_comm, dist_eq_norm] at hErg_s
  have hre_le : (((H T)⁻¹ • ∫ τ in {τ ∈ Icc T (T + H T) | MemModOne (fun i ↦ τ * α i) D_cl},
      evalOnSubtype (F_s ⟨s, hs⟩) (fractVec (fun i ↦ τ * α i))) -
      ∫ x in D_cl, evalOnSubtype (F_s ⟨s, hs⟩) x).re < ε_erg :=
    (Complex.re_le_norm _).trans_lt hErg_s
  have hfin_S : volume {τ ∈ Icc T (T + H T) | MemModOne (fun i ↦ τ * α i) D_cl} < ⊤ :=
    lt_of_le_of_lt (measure_mono fun _ h ↦ h.1) measure_Icc_lt_top
  have hmeas_ev : Measurable (fun τ : ℝ ↦
      evalOnSubtype (F_s ⟨s, hs⟩) (fractVec (fun i ↦ τ * α i))) :=
    (measurable_evalOnSubtype hD_closed _).comp (measurable_fractVec.comp hγ_meas)
  have hint_S_C : IntegrableOn (fun τ : ℝ ↦
      evalOnSubtype (F_s ⟨s, hs⟩) (fractVec (fun i ↦ τ * α i)))
      {τ ∈ Icc T (T + H T) | MemModOne (fun i ↦ τ * α i) D_cl} :=
    IntegrableOn.of_bound hfin_S hmeas_ev.aestronglyMeasurable (max M_g 1)
      (Eventually.of_forall fun τ ↦ by
        by_cases hx : fractVec (fun i ↦ τ * α i) ∈ D_cl
        · rw [evalOnSubtype_of_mem _ hx]
          change ‖torusEulerSqTerm pVec S_M s (fractVec (fun i ↦ τ * α i))‖ ≤ max M_g 1
          exact (hM_g (s, fractVec (fun i ↦ τ * α i)) ⟨hs, hx⟩).trans (le_max_left _ _)
        · rw [evalOnSubtype_of_notMem _ hx, norm_zero]; positivity)
  have hre_lhs : ((H T)⁻¹ • ∫ τ in {τ ∈ Icc T (T + H T) | MemModOne (fun i ↦ τ * α i) D_cl},
      evalOnSubtype (F_s ⟨s, hs⟩) (fractVec (fun i ↦ τ * α i))).re =
      (H T)⁻¹ * ∫ τ in {τ ∈ Icc T (T + H T) | MemModOne (fun i ↦ τ * α i) D_cl},
        (evalOnSubtype (F_s ⟨s, hs⟩) (fractVec (fun i ↦ τ * α i))).re := by
    have hcomp := (Complex.reCLM.integral_comp_comm hint_S_C).symm
    rw [Complex.real_smul, Complex.re_ofReal_mul]
    exact congrArg ((H T)⁻¹ * ·) hcomp
  have hre_rhs : (∫ x in D_cl, evalOnSubtype (F_s ⟨s, hs⟩) x).re ≤
      c_tor * δ ^ M.card * y ^ (1 - 2 * σ₁') := by
    have hae : (phaseTorusSet δ (T_M : Set (Fin n)) θVec : Set (Fin n → ℝ)) =ᵐ[volume] D_cl := by
      rw [MeasureTheory.ae_eq_set]
      refine ⟨measure_mono_null (fun x hx ↦ ?_) measure_empty,
        volume_closedPhaseTorusSet_sdiff_phaseTorusSet δ _ θVec⟩
      exact absurd (phaseTorusSet_subset_closedPhaseTorusSet δ _ θVec hx.1) hx.2
    have hint_D : ∫ x in D_cl, evalOnSubtype (F_s ⟨s, hs⟩) x =
        ∫ x in phaseTorusSet δ (T_M : Set (Fin n)) θVec,
          ((‖∑ i ∈ S_M, -Complex.log (1 - CircleMethod.stdExp (-x i) / (pVec i : ℂ) ^ s)‖ ^
            2 : ℝ) : ℂ) := by
      rw [← setIntegral_congr_set hae]
      refine setIntegral_congr_fun ?_ fun x hx ↦ ?_
      · have hsub : phaseTorusSet δ (T_M : Set (Fin n)) θVec =
            unitCube n ∩ ⋂ i ∈ T_M, {x : Fin n → ℝ | Real.distInt (θVec i - x i) < δ / 2} := by
          ext x; simp [mem_phaseTorusSet]
        rw [hsub]
        refine (by rw [unitCube_def]; exact isClosed_set_pi fun _ _ ↦ isClosed_Icc :
          IsClosed (unitCube n)).measurableSet.inter
          (MeasurableSet.biInter T_M.countable_toSet fun i _ ↦ ?_)
        exact (isOpen_lt (Real.continuous_distInt.comp (continuous_const.sub
          (continuous_apply i))) continuous_const).measurableSet
      · rw [evalOnSubtype_of_mem _ (phaseTorusSet_subset_closedPhaseTorusSet δ _ θVec hx)]
        rfl
    rw [hint_D, integral_complex_ofReal, Complex.ofReal_re]
    have htor := integral_phaseTorusSet_norm_sum_eulerLog_sq_le hδ0 hδ1 hp_pr hinj S_M θVec hy
      hσ₁' (hs_re_ge s hs) hp_gt
    simpa only [show (Finset.univ \ S_M : Finset (Fin n)) = T_M by rfl, hTM_card, c_tor]
      using htor
  have hre_mono : (∫ τ in phaseAlignSet δ M θ T (H T),
      ‖∑ i ∈ S_M, -Complex.log (1 - (pVec i : ℂ) ^ (-(s + (τ : ℂ) * I)))‖ ^ 2) ≤
      ∫ τ in {τ ∈ Icc T (T + H T) | MemModOne (fun i ↦ τ * α i) D_cl},
        (evalOnSubtype (F_s ⟨s, hs⟩) (fractVec (fun i ↦ τ * α i))).re := by
    have hint_S := Complex.reCLM.integrable_comp hint_S_C
    have hnonneg : ∀ τ : ℝ, 0 ≤ (evalOnSubtype (F_s ⟨s, hs⟩)
        (fractVec (fun i ↦ τ * α i))).re := fun τ ↦ by
      by_cases hx : fractVec (fun i ↦ τ * α i) ∈ D_cl
      · rw [evalOnSubtype_of_mem _ hx]
        change 0 ≤ (torusEulerSqTerm pVec S_M s (fractVec (fun i ↦ τ * α i))).re
        dsimp only [torusEulerSqTerm]; rw [Complex.ofReal_re]; exact sq_nonneg _
      · rw [evalOnSubtype_of_notMem _ hx, Complex.zero_re]
    refine (le_of_eq ?_).trans
      (setIntegral_mono_set hint_S (Eventually.of_forall hnonneg) (Eventually.of_forall hC_sub_S))
    refine setIntegral_congr_fun hC_meas fun τ hτ ↦ ?_
    rw [evalOnSubtype_of_mem _ (hfx_mem τ hτ)]
    change _ = (torusEulerSqTerm pVec S_M s (fractVec (fun i ↦ τ * α i))).re
    dsimp only [torusEulerSqTerm]
    rw [Complex.ofReal_re]
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 2; rw [fractVec_apply, Int.fract]
    have hper : CircleMethod.stdExp (-(τ * α i - (⌊τ * α i⌋ : ℝ))) =
        CircleMethod.stdExp (-(τ * α i)) := by
      rw [show -(τ * α i - (⌊τ * α i⌋ : ℝ)) = -(τ * α i) + (⌊τ * α i⌋ : ℤ) by ring,
        CircleMethod.stdExp_add_intCast]
    have hmul_a : τ * α i = τ * Real.log (pVec i) / (2 * Real.pi) := by dsimp only [α]; ring
    rw [hper, hmul_a, natCast_cpow_neg_shift (hp_pr i) s τ]
  rw [Complex.sub_re, hre_lhs] at hre_le
  have hdiv_le : (H T)⁻¹ * ∫ τ in phaseAlignSet δ M θ T (H T),
      ‖∑ i ∈ S_M, -Complex.log (1 - (pVec i : ℂ) ^ (-(s + (τ : ℂ) * I)))‖ ^ 2 ≤
      (c_tor + 1) * δ ^ M.card * y ^ (1 - 2 * σ₁') := by
    have h1 := mul_le_mul_of_nonneg_left hre_mono (inv_nonneg.mpr hHT_pos.le)
    dsimp only [ε_erg] at hre_le
    linarith
  have hmul := mul_le_mul_of_nonneg_right hdiv_le hHT_pos.le
  rwa [mul_comm (H T)⁻¹, mul_assoc, inv_mul_cancel₀ hHT_pos.ne', mul_one] at hmul

private lemma integral_phaseAlignSet_main_aux {s₀ : ℂ} {R σ₁' : ℝ}
    (hσ₁' : 1 / 2 < σ₁') (hs_re_ge : ∀ s ∈ closedBall s₀ R, σ₁' ≤ s.re)
    {n : ℕ} (pVec : Fin n → ℕ) (hp_pr : ∀ i : Fin n, Nat.Prime (pVec i))
    (hinj : Function.Injective pVec) (S_M : Finset (Fin n))
    {δ y : ℝ} {M : Finset ℕ} (θ : ℕ → ℝ) {H : ℝ → ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hy : 0 < y)
    (hTM_card : (Finset.univ \ S_M).card = M.card)
    (hp_gt : ∀ i ∈ S_M, y < (pVec i : ℝ))
    (hTM_in : ∀ i ∈ Finset.univ \ S_M, pVec i ∈ M)
    (hH : Tendsto H atTop atTop) :
    let c_tor := (Real.pi ^ 2 / 6) * (2 * σ₁' / (2 * σ₁' - 1))
    let c₃ := volume.real (closedBall s₀ R) * (c_tor + 1) + 1
    ∀ᶠ T in atTop,
      (∫ τ in phaseAlignSet δ M θ T (H T),
        ∫ s in closedBall s₀ R,
          ‖∑ i ∈ S_M, -Complex.log (1 - (pVec i : ℂ) ^ (-(s + (τ : ℂ) * I)))‖ ^ 2) ≤
        c₃ * δ ^ M.card * y ^ (1 - 2 * σ₁') * H T := by
  dsimp only
  set c_tor : ℝ := (Real.pi ^ 2 / 6) * (2 * σ₁' / (2 * σ₁' - 1))
  set c₃ : ℝ := volume.real (closedBall s₀ R) * (c_tor + 1) + 1
  have hpt_ev := integral_phaseAlignSet_pointwise_le hσ₁' hs_re_ge pVec hp_pr hinj S_M θ hδ0 hδ1
    hy hTM_card hp_gt hTM_in hH
  have hH_pos : ∀ᶠ T in atTop, 1 ≤ H T := hH.eventually_ge_atTop 1
  filter_upwards [hH_pos, hpt_ev] with T hHT hs_bound
  have hC_sub_Icc : phaseAlignSet δ M θ T (H T) ⊆ Icc T (T + H T) :=
    fun _ h ↦ (mem_phaseAlignSet.mp h).1
  let F_main : ℂ → ℝ → ℝ := fun s τ ↦
    ‖∑ i ∈ S_M, -Complex.log (1 - (pVec i : ℂ) ^ (-(s + (τ : ℂ) * I)))‖ ^ 2
  have hF_main_cont : ContinuousOn (fun q : ℂ × ℝ ↦ F_main q.1 q.2)
      (closedBall s₀ R ×ˢ Icc T (T + H T)) := by
    refine (continuous_pow 2).comp_continuousOn (ContinuousOn.norm
      (continuousOn_finsetSum S_M fun i _ ↦ ?_))
    have hp_ne : (pVec i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hp_pr i).ne_zero
    have hcp : Continuous (fun q : ℂ × ℝ ↦ (pVec i : ℂ) ^ (-(q.1 + (q.2 : ℂ) * I))) :=
      Continuous.const_cpow (by fun_prop) (Or.inl hp_ne)
    refine ContinuousOn.neg (ContinuousOn.clog (continuousOn_const.sub hcp.continuousOn) ?_)
    rintro ⟨s, τ⟩ ⟨hs, _⟩
    refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
    have hnorm := norm_stdExp_div_natCast_cpow_lt_one (hp_pr i).two_le (s := s)
      (τ * Real.log (pVec i) / (2 * Real.pi)) (by linarith [hs_re_ge s hs])
    rw [← natCast_cpow_neg_shift (hp_pr i) s τ] at hnorm
    have habs := Complex.abs_re_le_norm ((pVec i : ℂ) ^ (-(s + (τ : ℂ) * I)))
    rw [sub_re, one_re]; linarith [abs_le.mp habs]
  have hF_main_prod_int : Integrable (fun q : ℝ × ℂ ↦ F_main q.2 q.1)
      ((volume.restrict (phaseAlignSet δ M θ T (H T))).prod
        (volume.restrict (closedBall s₀ R))) := by
    rw [Measure.prod_restrict]
    exact (hF_main_cont.comp (continuous_snd.prodMk continuous_fst).continuousOn
      fun q hq ↦ ⟨(Set.mem_prod.mp hq).2, (Set.mem_prod.mp hq).1⟩).integrableOn_compact
      (isCompact_Icc.prod (isCompact_closedBall s₀ R)) |>.mono_set
      (Set.prod_mono hC_sub_Icc Subset.rfl)
  have : IsFiniteMeasure (volume.restrict (closedBall s₀ R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  have : IsFiniteMeasure (volume.restrict (phaseAlignSet δ M θ T (H T))) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact lt_of_le_of_lt (measure_mono hC_sub_Icc) measure_Icc_lt_top⟩
  rw [MeasureTheory.integral_integral_swap hF_main_prod_int]
  have hstep := setIntegral_mono_on hF_main_prod_int.integral_prod_right
    (integrableOn_const (hs := measure_closedBall_lt_top.ne)) measurableSet_closedBall hs_bound
  rw [setIntegral_const, smul_eq_mul] at hstep
  calc ∫ s in closedBall s₀ R, ∫ τ in phaseAlignSet δ M θ T (H T), F_main s τ
      ≤ volume.real (closedBall s₀ R) * ((c_tor + 1) * δ ^ M.card * y ^ (1 - 2 * σ₁') * H T) :=
        hstep
    _ = (volume.real (closedBall s₀ R) * (c_tor + 1)) * (δ ^ M.card * y ^ (1 - 2 * σ₁') * H T) :=
        by ring
    _ ≤ c₃ * (δ ^ M.card * y ^ (1 - 2 * σ₁') * H T) :=
        mul_le_mul_of_nonneg_right (by dsimp only [c₃]; linarith) (by positivity)
    _ = c₃ * δ ^ M.card * y ^ (1 - 2 * σ₁') * H T := by ring

private lemma integral_phaseAlignSet_main_le
    {s₀ : ℂ} {r : ℝ} (hr : 0 ≤ r) (hD : closedBall s₀ r ⊆ critStrip) :
    let R := enlargedDiscRadius s₀ r
    let σ₁' := s₀.re - R
    let c_tor := (Real.pi ^ 2 / 6) * (2 * σ₁' / (2 * σ₁' - 1))
    let c₃ := volume.real (closedBall s₀ R) * (c_tor + 1) + 1
    ∀ {δ y yStar : ℝ} {M : Finset ℕ} (θ : ℕ → ℝ) {H : ℝ → ℝ},
      0 < δ → δ ≤ 1 → 0 < y → 2 ≤ yStar →
      (∀ p ∈ M, Nat.Prime p ∧ (p : ℝ) ≤ yStar) →
      (∀ p : ℕ, Nat.Prime p → (p : ℝ) ≤ y → p ∈ M) →
      Tendsto H atTop atTop →
      ∀ᶠ T in atTop,
        (∫ τ in phaseAlignSet δ M θ T (H T),
          ∫ s in closedBall s₀ R,
            ‖∑ p ∈ ((Finset.Icc 1 ⌊yStar⌋₊).filter Nat.Prime) \ M,
              -Complex.log (1 - (p : ℂ) ^ (-(s + (τ : ℂ) * I)))‖ ^ 2) ≤
          c₃ * δ ^ M.card * y ^ (1 - 2 * σ₁') * H T := by
  dsimp only
  set R : ℝ := enlargedDiscRadius s₀ r
  set σ₁' : ℝ := s₀.re - R
  have hR_pos : 0 < R := enlargedDiscRadius_pos hr hD
  have hDR : closedBall s₀ R ⊆ critStrip := closedBall_enlargedDiscRadius_subset_critStrip hr hD
  have hσ₁' : 1 / 2 < σ₁' := ((closedBall_subset_critStrip_iff hR_pos.le).mp hDR).1
  have hs_re_ge : ∀ s ∈ closedBall s₀ R, σ₁' ≤ s.re :=
    fun _ hs ↦ (mem_closedBall_re_bounds hs).1
  intro δ y yStar M θ H hδ0 hδ1 hy hyStar hM_sub hM_gt hH
  classical
  set P : Finset ℕ := (Finset.Icc 1 ⌊yStar⌋₊).filter Nat.Prime
  have hM_sub_P : M ⊆ P := fun p hp ↦
    Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨(hM_sub p hp).1.one_lt.le, Nat.le_floor (hM_sub p hp).2⟩,
        (hM_sub p hp).1⟩
  let e : Fin P.card ≃ {p : ℕ // p ∈ P} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe P)).symm
  let pVec : Fin P.card → ℕ := fun i ↦ (e i).1
  have hp_pr : ∀ i : Fin P.card, Nat.Prime (pVec i) := fun i ↦ (Finset.mem_filter.mp (e i).2).2
  have hinj : Function.Injective pVec := fun i j hij ↦ e.injective (Subtype.ext hij)
  let S_M : Finset (Fin P.card) := Finset.univ.filter fun i ↦ pVec i ∉ M
  have hTM_in : ∀ i ∈ Finset.univ \ S_M, pVec i ∈ M := fun i hi ↦ by
    rw [Finset.mem_sdiff, Finset.mem_filter] at hi
    exact not_not.mp fun hni ↦ hi.2 ⟨Finset.mem_univ i, hni⟩
  have hTM_card : (Finset.univ \ S_M).card = M.card := by
    refine Finset.card_bij (fun i _ ↦ pVec i) hTM_in (fun _ _ _ _ h ↦ hinj h) fun p hp ↦ ?_
    refine ⟨e.symm ⟨p, hM_sub_P hp⟩, ?_, by simp [pVec]⟩
    rw [Finset.mem_sdiff, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, fun h ↦ h.2 (by simpa [pVec] using hp)⟩
  have hp_gt : ∀ i ∈ S_M, y < (pVec i : ℝ) := fun i hi ↦ by
    by_contra hle; push Not at hle
    exact (Finset.mem_filter.mp hi).2 (hM_gt (pVec i) (hp_pr i) hle)
  have heq_sum : ∀ (s : ℂ) (τ : ℝ),
      (∑ i ∈ S_M, -Complex.log (1 - (pVec i : ℂ) ^ (-(s + (τ : ℂ) * I)))) =
        ∑ p ∈ P \ M, -Complex.log (1 - (p : ℂ) ^ (-(s + (τ : ℂ) * I))) := fun s τ ↦ by
    refine Finset.sum_bij (fun i _ ↦ pVec i)
      (fun i hi ↦ Finset.mem_sdiff.mpr ⟨(e i).2, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ _ _ h ↦ hinj h)
      (fun p hp ↦ by
        obtain ⟨hpP, hpM⟩ := Finset.mem_sdiff.mp hp
        refine ⟨e.symm ⟨p, hpP⟩, ?_, by simp [pVec]⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [pVec] using hpM⟩)
      fun _ _ ↦ rfl
  have haux := integral_phaseAlignSet_main_aux hσ₁' hs_re_ge pVec hp_pr hinj S_M θ hδ0 hδ1 hy
    hTM_card hp_gt hTM_in hH
  refine haux.mono fun T hT ↦ ?_
  simpa only [heq_sum] using hT

private lemma exists_setIntegral_phaseAlignSet_sdiff_le
    {s₀ : ℂ} {r : ℝ} (hr : 0 ≤ r) (hD : closedBall s₀ r ⊆ critStrip) :
    let R := enlargedDiscRadius s₀ r
    let σ₁' := s₀.re - R
    ∃ c₅ : ℝ, 0 < c₅ ∧
      ∀ {δ y yStar : ℝ} {M : Finset ℕ} {θ : ℕ → ℝ} {H : ℝ → ℝ},
        0 < δ → δ ≤ 1 → 0 < y → 2 ≤ yStar →
        y * δ ^ ((M.card : ℝ) * (1 - 2 * σ₁')⁻¹) ≤ yStar →
        (∀ p ∈ M, Nat.Prime p ∧ (p : ℝ) ≤ yStar) →
        (∀ p : ℕ, Nat.Prime p → (p : ℝ) ≤ y → p ∈ M) →
        Tendsto H atTop atTop →
        ∀ᶠ T in atTop, ∀ {Y : ℝ}, yStar ≤ Y → Y ≤ H T →
          (∫ τ in phaseAlignSet δ M θ T (H T),
            ∫ s in closedBall s₀ R,
              ‖∑ p ∈ (Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime \ M,
                -Complex.log (1 - (p : ℂ) ^ (-(s + (τ : ℂ) * I)))‖ ^ 2) ≤
            c₅ * δ ^ M.card * y ^ (1 - 2 * σ₁') * H T := by
  dsimp only
  set R : ℝ := enlargedDiscRadius s₀ r
  set σ₁' : ℝ := s₀.re - R
  have hR_pos : 0 < R := enlargedDiscRadius_pos hr hD
  have hDR : closedBall s₀ R ⊆ critStrip := closedBall_enlargedDiscRadius_subset_critStrip hr hD
  have hσ₁' : 1 / 2 < σ₁' := ((closedBall_subset_critStrip_iff hR_pos.le).mp hDR).1
  obtain ⟨c₄, hc₄_pos, htail_L2⟩ :=
    exists_setIntegral_phaseAlignSet_closedBall_prime_eulerLog_tail_sq_le hr hD
  set c_tor : ℝ := (Real.pi ^ 2 / 6) * (2 * σ₁' / (2 * σ₁' - 1))
  set c₃ : ℝ := volume.real (closedBall s₀ R) * (c_tor + 1) + 1
  have hc₃_pos : 0 < c₃ := by
    have h1 : 0 < 2 * σ₁' - 1 := by linarith
    dsimp only [c₃, c_tor]; positivity
  refine ⟨2 * c₃ + 2 * c₄, by positivity,
    fun {δ y yStar M θ H} hδ0 hδ1 hy hyStar hyStar_ge hM_sub hM_gt hH ↦ ?_⟩
  have hmain_ev := integral_phaseAlignSet_main_le hr hD θ hδ0 hδ1 hy hyStar hM_sub hM_gt hH
  have hH_pos : ∀ᶠ T in atTop, 1 ≤ H T := hH.eventually_ge_atTop 1
  filter_upwards [hH_pos, hmain_ev] with T hHT hT_main
  intro Y hyStar_Y hYH
  have htail_bd := htail_L2 (T := T) (Y := Y) (θ := θ) hδ0 hδ1 hy hyStar hyStar_ge hHT hYH
  set P : Finset ℕ := (Finset.Icc 1 ⌊yStar⌋₊).filter Nat.Prime
  have hdisj : Disjoint (P \ M) ((Finset.Icc (⌊yStar⌋₊ + 1) ⌊Y⌋₊).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have hle := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp1).1).1).2
    have hgt := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp2).1).1
    omega
  have hunion : (Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime \ M =
      (P \ M) ∪ (Finset.Icc (⌊yStar⌋₊ + 1) ⌊Y⌋₊).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, P]
    constructor
    · rintro ⟨⟨⟨h1, hY⟩, hpr⟩, hpM⟩
      by_cases hle : p ≤ ⌊yStar⌋₊
      · exact Or.inl ⟨⟨⟨h1, hle⟩, hpr⟩, hpM⟩
      · exact Or.inr ⟨⟨by omega, hY⟩, hpr⟩
    · rintro (⟨⟨⟨h1, hle⟩, hpr⟩, hpM⟩ | ⟨⟨hgt, hY⟩, hpr⟩)
      · exact ⟨⟨⟨h1, hle.trans (Nat.floor_mono hyStar_Y)⟩, hpr⟩, hpM⟩
      · refine ⟨⟨⟨by omega, hY⟩, hpr⟩, fun hpM ↦ ?_⟩
        have hle := Nat.le_floor (hM_sub p hpM).2
        omega
  let F_main : ℂ → ℝ → ℝ := fun s τ ↦
    ‖∑ p ∈ P \ M, -Complex.log (1 - (p : ℂ) ^ (-(s + (τ : ℂ) * I)))‖ ^ 2
  let F_tail : ℂ → ℝ → ℝ := fun s τ ↦
    ‖∑ p ∈ (Finset.Icc (⌊yStar⌋₊ + 1) ⌊Y⌋₊).filter Nat.Prime,
      -Complex.log (1 - (p : ℂ) ^ (-(s + (τ : ℂ) * I)))‖ ^ 2
  let F_tot : ℂ → ℝ → ℝ := fun s τ ↦
    ‖∑ p ∈ (Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime \ M,
      -Complex.log (1 - (p : ℂ) ^ (-(s + (τ : ℂ) * I)))‖ ^ 2
  have hF_pt : ∀ s τ, F_tot s τ ≤ 2 * F_main s τ + 2 * F_tail s τ := fun s τ ↦ by
    dsimp only [F_tot, F_main, F_tail]
    rw [hunion, Finset.sum_union hdisj]
    set z₁ := ∑ p ∈ P \ M, -Complex.log (1 - (p : ℂ) ^ (-(s + (τ : ℂ) * I)))
    set z₂ := ∑ p ∈ (Finset.Icc (⌊yStar⌋₊ + 1) ⌊Y⌋₊).filter Nat.Prime,
      -Complex.log (1 - (p : ℂ) ^ (-(s + (τ : ℂ) * I)))
    have htri := norm_add_le z₁ z₂
    nlinarith [norm_nonneg z₁, norm_nonneg z₂, norm_nonneg (z₁ + z₂), sq_nonneg (‖z₁‖ - ‖z₂‖)]
  have hs_re_ge : ∀ s ∈ closedBall s₀ R, σ₁' ≤ s.re :=
    fun _ hs ↦ (mem_closedBall_re_bounds hs).1
  have hF_main_cont : ContinuousOn (fun q : ℂ × ℝ ↦ F_main q.1 q.2)
      (closedBall s₀ R ×ˢ Icc T (T + H T)) :=
    continuousOn_eulerLog_sum_sq_prod (by linarith) hs_re_ge (P \ M)
      (fun _ hp ↦ (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2) _
  have hF_tail_cont : ContinuousOn (fun q : ℂ × ℝ ↦ F_tail q.1 q.2)
      (closedBall s₀ R ×ˢ Icc T (T + H T)) :=
    continuousOn_eulerLog_sum_sq_prod (by linarith) hs_re_ge _
      (fun _ hp ↦ (Finset.mem_filter.mp hp).2) _
  have hF_tot_cont : ContinuousOn (fun q : ℂ × ℝ ↦ F_tot q.1 q.2)
      (closedBall s₀ R ×ˢ Icc T (T + H T)) :=
    continuousOn_eulerLog_sum_sq_prod (by linarith) hs_re_ge _
      (fun _ hp ↦ (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2) _
  have hC_meas := measurableSet_phaseAlignSet δ M θ T (H T)
  have hC_sub_Icc : phaseAlignSet δ M θ T (H T) ⊆ Icc T (T + H T) :=
    fun _ h ↦ (mem_phaseAlignSet.mp h).1
  have hint_prod : ∀ {f : ℂ → ℝ → ℝ},
      ContinuousOn (fun q : ℂ × ℝ ↦ f q.1 q.2) (closedBall s₀ R ×ˢ Icc T (T + H T)) →
      IntegrableOn (fun τ : ℝ ↦ ∫ s in closedBall s₀ R, f s τ) (phaseAlignSet δ M θ T (H T)) := by
    intro f hf
    have hprod : Integrable (fun q : ℝ × ℂ ↦ f q.2 q.1)
        ((volume.restrict (phaseAlignSet δ M θ T (H T))).prod
          (volume.restrict (closedBall s₀ R))) := by
      rw [Measure.prod_restrict]
      exact (hf.comp (continuous_snd.prodMk continuous_fst).continuousOn
        fun q hq ↦ ⟨(Set.mem_prod.mp hq).2, (Set.mem_prod.mp hq).1⟩).integrableOn_compact
        (isCompact_Icc.prod (isCompact_closedBall s₀ R)) |>.mono_set
        (Set.prod_mono hC_sub_Icc Subset.rfl)
    exact hprod.integral_prod_left
  have hinner_s : ∀ τ ∈ phaseAlignSet δ M θ T (H T),
      (∫ s in closedBall s₀ R, F_tot s τ) ≤
      2 * (∫ s in closedBall s₀ R, F_main s τ) + 2 * (∫ s in closedBall s₀ R, F_tail s τ) :=
    fun τ hτ ↦ by
      have hmap : Continuous (fun s : ℂ ↦ (s, τ)) := by fun_prop
      have hi1 : IntegrableOn (fun s ↦ F_tot s τ) (closedBall s₀ R) :=
        (hF_tot_cont.comp hmap.continuousOn
          fun s hs ↦ ⟨hs, hC_sub_Icc hτ⟩).integrableOn_compact (isCompact_closedBall s₀ R)
      have hi2 : IntegrableOn (fun s ↦ F_main s τ) (closedBall s₀ R) :=
        (hF_main_cont.comp hmap.continuousOn
          fun s hs ↦ ⟨hs, hC_sub_Icc hτ⟩).integrableOn_compact (isCompact_closedBall s₀ R)
      have hi3 : IntegrableOn (fun s ↦ F_tail s τ) (closedBall s₀ R) :=
        (hF_tail_cont.comp hmap.continuousOn
          fun s hs ↦ ⟨hs, hC_sub_Icc hτ⟩).integrableOn_compact (isCompact_closedBall s₀ R)
      calc (∫ s in closedBall s₀ R, F_tot s τ)
          ≤ ∫ s in closedBall s₀ R, (2 * F_main s τ + 2 * F_tail s τ) :=
            setIntegral_mono_on hi1 ((hi2.const_mul 2).add (hi3.const_mul 2))
              measurableSet_closedBall fun s _ ↦ hF_pt s τ
        _ = 2 * (∫ s in closedBall s₀ R, F_main s τ) +
              2 * (∫ s in closedBall s₀ R, F_tail s τ) := by
            rw [integral_add (hi2.const_mul 2) (hi3.const_mul 2),
              integral_const_mul, integral_const_mul]
  have hm_tot := hint_prod hF_tot_cont
  have hm_main := hint_prod hF_main_cont
  have hm_tail := hint_prod hF_tail_cont
  calc (∫ τ in phaseAlignSet δ M θ T (H T), ∫ s in closedBall s₀ R, F_tot s τ)
      ≤ ∫ τ in phaseAlignSet δ M θ T (H T),
          (2 * (∫ s in closedBall s₀ R, F_main s τ) +
            2 * (∫ s in closedBall s₀ R, F_tail s τ)) :=
        setIntegral_mono_on hm_tot ((hm_main.const_mul 2).add (hm_tail.const_mul 2)) hC_meas
          fun τ hτ ↦ hinner_s τ hτ
    _ = 2 * (∫ τ in phaseAlignSet δ M θ T (H T), ∫ s in closedBall s₀ R, F_main s τ) +
          2 * (∫ τ in phaseAlignSet δ M θ T (H T), ∫ s in closedBall s₀ R, F_tail s τ) := by
        rw [integral_add (hm_main.const_mul 2) (hm_tail.const_mul 2),
          integral_const_mul, integral_const_mul]
    _ ≤ 2 * (c₃ * δ ^ M.card * y ^ (1 - 2 * σ₁') * H T) +
          2 * (c₄ * δ ^ M.card * y ^ (1 - 2 * σ₁') * H T) :=
        add_le_add (mul_le_mul_of_nonneg_left hT_main zero_le_two)
          (mul_le_mul_of_nonneg_left htail_bd zero_le_two)
    _ = (2 * c₃ + 2 * c₄) * δ ^ M.card * y ^ (1 - 2 * σ₁') * H T := by ring

/-! ### 4. Shared Section 3 Prime-Logarithm Approximation Bridge -/

/-- Prime-logarithm approximation bridge in short intervals: for any closed disc
$\overline{B}(s_0, r) \subseteq \mathcal{U}$ ($r \ge 0$), any target continuous interior-analytic
function $g$ on $\overline{B}(s_0, r)$, any short-interval window $H(T) \to \infty$, and any
tolerance $\eta > 0$, there exist $\delta \in (0, 1]$, a finite set $M$ of primes,
and a threshold $y^* \ge 2$ such that for all sufficiently large $T$ and all cutoffs
$y^* \le Y \le H(T)$, the set of $\tau \in [T, T + H(T)]$ where
$-\sum_{p \le Y} \log(1 - p^{-(s + i\tau)})$ stays within $3\eta$ of $g(s)$ uniformly on
$\overline{B}(s_0, r)$ has Lebesgue measure at least $\frac{1}{2} \delta^{|M|} H(T)$. -/
theorem exists_phaseAlignSet_log_approx_subset
    {s₀ : ℂ} {r : ℝ} (hr : 0 ≤ r) (hD : closedBall s₀ r ⊆ critStrip)
    {g : ℂ → ℂ} (hg_cont : ContinuousOn g (closedBall s₀ r))
    (hg_diff : DifferentiableOn ℂ g (ball s₀ r))
    {H : ℝ → ℝ} (hH : Tendsto H atTop atTop) {η : ℝ} (hη : 0 < η) :
    ∃ (δ : ℝ) (M : Finset ℕ) (yStar : ℝ),
      0 < δ ∧ δ ≤ 1 ∧ 2 ≤ yStar ∧ (∀ p ∈ M, Nat.Prime p ∧ p ≤ ⌊yStar⌋₊) ∧
      ∀ᶠ T in atTop, ∀ {Y : ℝ}, yStar ≤ Y → Y ≤ H T →
        (1 / 2 : ℝ) * δ ^ M.card * H T ≤
          volume.real {τ ∈ Icc T (T + H T) |
            ∀ s ∈ closedBall s₀ r,
              ‖(∑ p ∈ (Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime,
                  -Complex.log (1 - (p : ℂ) ^ (-(s + (τ : ℂ) * I)))) - g s‖ < 3 * η} := by
  set R : ℝ := enlargedDiscRadius s₀ r
  set σ₁' : ℝ := s₀.re - R
  have hR_pos : 0 < R := enlargedDiscRadius_pos hr hD
  have hrR : r < R := lt_enlargedDiscRadius hr hD
  have hDR : closedBall s₀ R ⊆ critStrip := closedBall_enlargedDiscRadius_subset_critStrip hr hD
  have hσ₁' : 1 / 2 < σ₁' := ((closedBall_subset_critStrip_iff hR_pos.le).mp hDR).1
  have hσ₁ : 1 / 2 < s₀.re - r := ((closedBall_subset_critStrip_iff hr).mp hD).1
  obtain ⟨c₅, hc₅_pos, hc₅_bd⟩ := exists_setIntegral_phaseAlignSet_sdiff_le hr hD
  have h_tend_zero : Tendsto (fun u : ℝ ↦ u ^ (1 / 2 - σ₁')) atTop (𝓝 0) := by
    simpa [sub_eq_add_neg] using tendsto_rpow_neg_atTop (by linarith : 0 < -(1 / 2 - σ₁'))
  have hR_sub_pos : 0 < R - r := sub_pos.mpr hrR
  set cap : ℝ := min ((4 * c₅)⁻¹) (Real.pi * (R - r) ^ 2 * η ^ 2 / 2)
  have hcap_pos : 0 < cap := lt_min (by positivity) (by positivity)
  obtain ⟨y₀, hy₀⟩ := ((tendsto_order.mp h_tend_zero).2 cap hcap_pos).exists_forall_of_atTop
  set y : ℝ := max y₀ 2
  have hy_ge2 : 2 ≤ y := le_max_right _ _
  have hy_pos : 0 < y := by linarith
  have hy_pow_lt : y ^ (1 / 2 - σ₁') < cap := hy₀ y (le_max_left _ _)
  have hc₅_y_lt : c₅ * y ^ (1 / 2 - σ₁') < 1 / 4 := by
    have h1 : y ^ (1 / 2 - σ₁') < (4 * c₅)⁻¹ := hy_pow_lt.trans_le (min_le_left _ _)
    calc c₅ * y ^ (1 / 2 - σ₁') < c₅ * (4 * c₅)⁻¹ := mul_lt_mul_of_pos_left h1 hc₅_pos
      _ = 1 / 4 := by field_simp [hc₅_pos.ne']
  have hberg_y_le : (Real.pi * (R - r) ^ 2)⁻¹ * y ^ (1 / 2 - σ₁') < η ^ 2 := by
    have h1 : y ^ (1 / 2 - σ₁') < Real.pi * (R - r) ^ 2 * η ^ 2 / 2 :=
      hy_pow_lt.trans_le (min_le_right _ _)
    have hden_pos : 0 < Real.pi * (R - r) ^ 2 := by positivity
    calc (Real.pi * (R - r) ^ 2)⁻¹ * y ^ (1 / 2 - σ₁')
        < (Real.pi * (R - r) ^ 2)⁻¹ * (Real.pi * (R - r) ^ 2 * η ^ 2 / 2) :=
          mul_lt_mul_of_pos_left h1 (inv_pos.mpr hden_pos)
      _ = η ^ 2 / 2 := by field_simp [hden_pos.ne']
      _ < η ^ 2 := half_lt_self (pow_pos hη 2)
  obtain ⟨M, θ, hM_pr, hM_ge_y, hg_approx⟩ :=
    exists_prime_eulerLog_approx_on_closedBall hr hD hg_cont hg_diff y hη
  set σ₁ : ℝ := s₀.re - r
  have h2σ₁_lt1 : (2 : ℝ) ^ (-σ₁) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  set C_lip : ℝ := (1 - (2 : ℝ) ^ (-σ₁))⁻¹ * Real.pi
  have hC_lip_pos : 0 < C_lip := mul_pos (inv_pos.mpr (by linarith)) Real.pi_pos
  set δ : ℝ := min 1 (η / (C_lip * ((M.card : ℝ) + 1)))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hη (by positivity))
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  set yStar : ℝ := max (y * δ ^ ((M.card : ℝ) * (1 - 2 * σ₁')⁻¹)) (max ((M.sup id : ℕ) : ℝ) 2)
  have hyStar_ge2 : 2 ≤ yStar := (le_max_right _ _).trans (le_max_right _ _)
  have hyStar_ge_pow : y * δ ^ ((M.card : ℝ) * (1 - 2 * σ₁')⁻¹) ≤ yStar := le_max_left _ _
  have hM_sub_yStar : ∀ p ∈ M, Nat.Prime p ∧ (p : ℝ) ≤ yStar := fun p hp ↦
    ⟨hM_pr p hp, (Nat.cast_le.mpr (Finset.le_sup (f := id) hp)).trans
      ((le_max_left _ _).trans (le_max_right _ _))⟩
  have hM_sub_fl : ∀ p ∈ M, Nat.Prime p ∧ p ≤ ⌊yStar⌋₊ := fun p hp ↦
    ⟨(hM_sub_yStar p hp).1, Nat.le_floor (hM_sub_yStar p hp).2⟩
  refine ⟨δ, M, yStar, hδ_pos, hδ_le1, hyStar_ge2, hM_sub_fl, ?_⟩
  have hM_gt_y : ∀ p : ℕ, Nat.Prime p → (p : ℝ) ≤ y → p ∈ M := fun p hp hpy ↦ hM_ge_y p hp hpy
  have hc₅_ev := hc₅_bd (θ := θ) hδ_pos hδ_le1 hy_pos hyStar_ge2 hyStar_ge_pow hM_sub_yStar
    hM_gt_y hH
  have hdens_ev := (tendsto_order.mp (tendsto_shortInterval_phaseAlignSet hδ_pos hδ_le1
    hM_pr θ hH)).1 ((3 / 4 : ℝ) * δ ^ M.card)
    (by linarith [pow_pos hδ_pos M.card])
  have hH_pos : ∀ᶠ T in atTop, 0 < H T := hH.eventually_gt_atTop 0
  filter_upwards [hH_pos, hdens_ev, hc₅_ev] with T hHT hT_dens hT_int
  intro Y hyStar_Y hYH
  have hC_vol : (3 / 4 : ℝ) * δ ^ M.card * H T < volume.real (phaseAlignSet δ M θ T (H T)) := by
    calc (3 / 4 : ℝ) * δ ^ M.card * H T
        < ((H T)⁻¹ * volume.real (phaseAlignSet δ M θ T (H T))) * H T :=
          mul_lt_mul_of_pos_right hT_dens hHT
      _ = volume.real (phaseAlignSet δ M θ T (H T)) := by field_simp [hHT.ne']
  have hC_meas := measurableSet_phaseAlignSet δ M θ T (H T)
  have hC_sub_Icc : phaseAlignSet δ M θ T (H T) ⊆ Icc T (T + H T) :=
    fun _ h ↦ (mem_phaseAlignSet.mp h).1
  have hS_Y_eq : ∀ p ∈ M, p ∈ (Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime := fun p hp ↦
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(hM_pr p hp).one_lt.le,
      (hM_sub_fl p hp).2.trans (Nat.floor_mono hyStar_Y)⟩, hM_pr p hp⟩
  let S_Y : Finset ℕ := (Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime
  let F_tot : ℂ → ℝ → ℝ := fun s τ ↦
    ‖∑ p ∈ S_Y \ M, -Complex.log (1 - (p : ℂ) ^ (-(s + (τ : ℂ) * I)))‖ ^ 2
  let J : ℝ → ℝ := fun τ ↦ ∫ s in closedBall s₀ R, F_tot s τ
  have hs_re_ge : ∀ s ∈ closedBall s₀ R, σ₁' ≤ s.re :=
    fun _ hs ↦ (mem_closedBall_re_bounds hs).1
  have hF_tot_cont : ContinuousOn (fun q : ℂ × ℝ ↦ F_tot q.1 q.2)
      (closedBall s₀ R ×ˢ Icc T (T + H T)) :=
    continuousOn_eulerLog_sum_sq_prod (by linarith) hs_re_ge (S_Y \ M)
      (fun _ hp ↦ (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2) _
  have hJ_int : IntegrableOn J (phaseAlignSet δ M θ T (H T)) := by
    have hprod : Integrable (fun q : ℝ × ℂ ↦ F_tot q.2 q.1)
        ((volume.restrict (phaseAlignSet δ M θ T (H T))).prod
          (volume.restrict (closedBall s₀ R))) := by
      rw [Measure.prod_restrict]
      exact (hF_tot_cont.comp (continuous_snd.prodMk continuous_fst).continuousOn
        fun q hq ↦ ⟨(Set.mem_prod.mp hq).2, (Set.mem_prod.mp hq).1⟩).integrableOn_compact
        (isCompact_Icc.prod (isCompact_closedBall s₀ R)) |>.mono_set
        (Set.prod_mono hC_sub_Icc Subset.rfl)
    exact hprod.integral_prod_left
  let Bad : Set ℝ := {τ ∈ phaseAlignSet δ M θ T (H T) | y ^ (1 / 2 - σ₁') < J τ}
  let Good : Set ℝ := {τ ∈ phaseAlignSet δ M θ T (H T) | J τ ≤ y ^ (1 / 2 - σ₁')}
  have hC_eq_union : phaseAlignSet δ M θ T (H T) = Bad ∪ Good := by
    ext τ; simp only [Bad, Good, Set.mem_union, Set.mem_sep_iff]
    constructor
    · intro hτ; rcases lt_or_ge (y ^ (1 / 2 - σ₁')) (J τ) with hlt | hle
      · exact Or.inl ⟨hτ, hlt⟩
      · exact Or.inr ⟨hτ, hle⟩
    · rintro (h | h) <;> exact h.1
  have hJ_nn : ∀ τ, 0 ≤ J τ := fun _ ↦
    setIntegral_nonneg measurableSet_closedBall fun _ _ ↦ sq_nonneg _
  have hBad_sub : Bad ⊆ phaseAlignSet δ M θ T (H T) := fun _ h ↦ h.1
  have hBad_fin : volume Bad < ⊤ :=
    lt_of_le_of_lt (measure_mono (hBad_sub.trans hC_sub_Icc)) measure_Icc_lt_top
  have hJ_cont : ContinuousOn J (Icc T (T + H T)) := by
    rw [Metric.continuousOn_iff]
    intro τ hτ ε hε
    set V_D : ℝ := volume.real (closedBall s₀ R)
    obtain ⟨ρ, hρ, huc⟩ := Metric.uniformContinuousOn_iff.mp
      (((isCompact_closedBall s₀ R).prod isCompact_Icc).uniformContinuousOn_of_continuous
        hF_tot_cont) (ε / (V_D + 1)) (by positivity)
    refine ⟨ρ, hρ, fun τ' hτ' hdist ↦ ?_⟩
    have hi1 : IntegrableOn (fun s ↦ F_tot s τ) (closedBall s₀ R) :=
      (hF_tot_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun s hs ↦ ⟨hs, hτ⟩).integrableOn_compact (isCompact_closedBall s₀ R)
    have hi2 : IntegrableOn (fun s ↦ F_tot s τ') (closedBall s₀ R) :=
      (hF_tot_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun s hs ↦ ⟨hs, hτ'⟩).integrableOn_compact (isCompact_closedBall s₀ R)
    rw [Real.dist_eq, show J τ' - J τ = ∫ s in closedBall s₀ R, (F_tot s τ' - F_tot s τ) from
      (integral_sub hi2 hi1).symm]
    calc ‖∫ s in closedBall s₀ R, (F_tot s τ' - F_tot s τ)‖
        ≤ (ε / (V_D + 1)) * V_D :=
          norm_setIntegral_le_of_norm_le_const measure_closedBall_lt_top fun s hs ↦
            (huc (s, τ') ⟨hs, hτ'⟩ (s, τ) ⟨hs, hτ⟩ (by
              rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]; exact hdist)).le
      _ < ε := by
          have hVD : 0 ≤ V_D := measureReal_nonneg
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
          nlinarith
  have hBad_measSet : MeasurableSet Bad := by
    obtain ⟨U, hU_open, hU_eq⟩ := isOpen_induced_iff.mp
      (isOpen_Ioi.preimage (continuousOn_iff_continuous_domRestrict.mp hJ_cont))
    have hBad_eq : Bad = phaseAlignSet δ M θ T (H T) ∩ (Icc T (T + H T) ∩ U) := by
      ext τ; simp only [Bad, Set.mem_sep_iff, Set.mem_inter_iff]
      constructor
      · rintro ⟨hτ, hJ⟩
        have hτI : τ ∈ Icc T (T + H T) := (mem_phaseAlignSet.mp hτ).1
        have hmem : (⟨τ, hτI⟩ : Icc T (T + H T)) ∈ Subtype.val ⁻¹' U := by
          rw [hU_eq]; exact hJ
        exact ⟨hτ, hτI, hmem⟩
      · rintro ⟨hτ, hτI, hτU⟩
        have hJ : y ^ (1 / 2 - σ₁') < J τ := by
          have : (⟨τ, hτI⟩ : Icc T (T + H T)) ∈ Subtype.val ⁻¹' U := hτU
          rwa [hU_eq] at this
        exact ⟨hτ, hJ⟩
    rw [hBad_eq]
    exact hC_meas.inter (measurableSet_Icc.inter hU_open.measurableSet)
  have hBad_meas : volume.real Bad ≤ c₅ * y ^ (1 / 2 - σ₁') * δ ^ M.card * H T := by
    have hthresh_pos : 0 < y ^ (1 / 2 - σ₁') := Real.rpow_pos_of_pos hy_pos _
    have hmarkov : y ^ (1 / 2 - σ₁') * volume.real Bad ≤ ∫ τ in Bad, J τ := by
      calc y ^ (1 / 2 - σ₁') * volume.real Bad
          = ∫ _τ in Bad, y ^ (1 / 2 - σ₁') := by rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ τ in Bad, J τ :=
            setIntegral_mono_on (integrableOn_const (hs := hBad_fin.ne))
              (hJ_int.mono_set hBad_sub) hBad_measSet fun τ hτ ↦ hτ.2.le
    have hmono_C : ∫ τ in Bad, J τ ≤ ∫ τ in phaseAlignSet δ M θ T (H T), J τ :=
      setIntegral_mono_set hJ_int (Eventually.of_forall hJ_nn) (Eventually.of_forall hBad_sub)
    have htot := hmarkov.trans (hmono_C.trans (hT_int hyStar_Y hYH))
    have hdiv : volume.real Bad ≤
        (c₅ * δ ^ M.card * y ^ (1 - 2 * σ₁') * H T) / y ^ (1 / 2 - σ₁') :=
      (le_div_iff₀ hthresh_pos).mpr (by linarith)
    have hpow_div : y ^ (1 - 2 * σ₁') / y ^ (1 / 2 - σ₁') = y ^ (1 / 2 - σ₁') := by
      rw [← Real.rpow_sub hy_pos]; congr 1; ring
    refine hdiv.trans_eq ?_
    rw [show (c₅ * δ ^ M.card * y ^ (1 - 2 * σ₁') * H T) / y ^ (1 / 2 - σ₁') =
      c₅ * (y ^ (1 - 2 * σ₁') / y ^ (1 / 2 - σ₁')) * δ ^ M.card * H T by ring, hpow_div]
  have hGood_meas : (1 / 2 : ℝ) * δ ^ M.card * H T ≤ volume.real Good := by
    have hsub_union : volume.real (phaseAlignSet δ M θ T (H T)) ≤
        volume.real Bad + volume.real Good := by
      rw [hC_eq_union]; exact measureReal_union_le Bad Good
    have hBad_lt : volume.real Bad < (1 / 4 : ℝ) * δ ^ M.card * H T := by
      calc volume.real Bad ≤ (c₅ * y ^ (1 / 2 - σ₁')) * (δ ^ M.card * H T) := by linarith
        _ < (1 / 4 : ℝ) * (δ ^ M.card * H T) :=
            mul_lt_mul_of_pos_right hc₅_y_lt (mul_pos (pow_pos hδ_pos _) hHT)
        _ = (1 / 4 : ℝ) * δ ^ M.card * H T := by ring
    linarith
  have hGood_sub_target : Good ⊆ {τ ∈ Icc T (T + H T) |
      ∀ s ∈ closedBall s₀ r,
        ‖(∑ p ∈ S_Y, -Complex.log (1 - (p : ℂ) ^ (-(s + (τ : ℂ) * I)))) - g s‖ < 3 * η} := by
    rintro τ ⟨hτC, hτJ⟩
    refine ⟨hC_sub_Icc hτC, fun s hs ↦ ?_⟩
    have hs_re : σ₁ ≤ s.re := (mem_closedBall_re_bounds hs).1
    have h1 : ‖(∑ p ∈ M, -Complex.log (1 - CircleMethod.stdExp (-θ p) / (p : ℂ) ^ s)) - g s‖ <
        η := by
      have hlog_eq : (∑ p ∈ M, Complex.log ((1 - CircleMethod.stdExp (-θ p) / (p : ℂ) ^ s)⁻¹)) =
          ∑ p ∈ M, -Complex.log (1 - CircleMethod.stdExp (-θ p) / (p : ℂ) ^ s) :=
        Finset.sum_congr rfl fun p hp ↦
          clog_inv_one_sub_stdExp_div_cpow (hM_pr p hp).two_le (θ p) (by linarith)
      have hg' := hg_approx s hs
      rw [hlog_eq, norm_sub_rev] at hg'
      exact hg'
    have h2 : ‖(∑ p ∈ M, -Complex.log (1 - (p : ℂ) ^ (-(s + (τ : ℂ) * I)))) -
        (∑ p ∈ M, -Complex.log (1 - CircleMethod.stdExp (-θ p) / (p : ℂ) ^ s))‖ < η := by
      rw [norm_sub_rev, ← Finset.sum_sub_distrib]
      calc ‖∑ p ∈ M, (-Complex.log (1 - CircleMethod.stdExp (-θ p) / (p : ℂ) ^ s) -
              (-Complex.log (1 - (p : ℂ) ^ (-(s + (τ : ℂ) * I)))))‖
          ≤ ∑ p ∈ M, ‖-Complex.log (1 - CircleMethod.stdExp (-θ p) / (p : ℂ) ^ s) -
              (-Complex.log (1 - (p : ℂ) ^ (-(s + (τ : ℂ) * I))))‖ := norm_sum_le _ _
        _ ≤ ∑ _p ∈ M, C_lip * δ := Finset.sum_le_sum fun p hp ↦ by
              refine (norm_eulerLog_sub_phase_le (hM_pr p hp) hσ₁ hs_re (θ p) τ).trans ?_
              have hdist_le : 2 * Real.distInt (θ p - τ * Real.log p / (2 * Real.pi)) ≤ δ :=
                (mul_lt_mul_of_pos_left ((mem_phaseAlignSet.mp hτC).2 p hp) zero_lt_two).le.trans_eq
                  (by ring)
              calc (1 - (2 : ℝ) ^ (-σ₁))⁻¹ *
                    (2 * Real.pi * Real.distInt (θ p - τ * Real.log p / (2 * Real.pi)))
                  = ((1 - (2 : ℝ) ^ (-σ₁))⁻¹ * Real.pi) *
                      (2 * Real.distInt (θ p - τ * Real.log p / (2 * Real.pi))) := by ring
                _ ≤ C_lip * δ := mul_le_mul_of_nonneg_left hdist_le hC_lip_pos.le
        _ = (M.card : ℝ) * (C_lip * δ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ < ((M.card : ℝ) + 1) * (C_lip * δ) :=
            mul_lt_mul_of_pos_right (by linarith) (mul_pos hC_lip_pos hδ_pos)
        _ ≤ η := by
            have hδ_bound : δ ≤ η / (C_lip * ((M.card : ℝ) + 1)) := min_le_right _ _
            have hden_pos : 0 < C_lip * ((M.card : ℝ) + 1) :=
              mul_pos hC_lip_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one)
            calc ((M.card : ℝ) + 1) * (C_lip * δ)
                = (C_lip * ((M.card : ℝ) + 1)) * δ := by ring
              _ ≤ (C_lip * ((M.card : ℝ) + 1)) * (η / (C_lip * ((M.card : ℝ) + 1))) :=
                  mul_le_mul_of_nonneg_left hδ_bound hden_pos.le
              _ = η := mul_div_cancel₀ η hden_pos.ne'
    have h3 : ‖∑ p ∈ S_Y \ M, -Complex.log (1 - (p : ℂ) ^ (-(s + (τ : ℂ) * I)))‖ < η := by
      let tailFn : ℂ → ℂ := fun z ↦
        ∑ p ∈ S_Y \ M, -Complex.log (1 - (p : ℂ) ^ (-(z + (τ : ℂ) * I)))
      have htail_diff : DifferentiableOn ℂ tailFn (ball s₀ R) := fun z hz ↦ by
        refine (DifferentiableOn.fun_sum fun p hp ↦ ?_) z hz
        have hp_pr := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
        have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pr.ne_zero
        have hcp : DifferentiableOn ℂ (fun w : ℂ ↦ (p : ℂ) ^ (-(w + (τ : ℂ) * I)))
            (ball s₀ R) := fun w _ ↦
          (DifferentiableAt.const_cpow (differentiableAt_id.add_const _).neg
            (Or.inl hp_ne)).differentiableWithinAt
        refine ((differentiableOn_const (1 : ℂ)).sub hcp).clog (fun w hw ↦ ?_) |>.neg
        refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
        have hnorm := norm_stdExp_div_natCast_cpow_lt_one hp_pr.two_le (s := w)
          (τ * Real.log p / (2 * Real.pi)) (by linarith [hs_re_ge w (ball_subset_closedBall hw)])
        rw [← natCast_cpow_neg_shift hp_pr w τ] at hnorm
        have habs := Complex.abs_re_le_norm ((p : ℂ) ^ (-(w + (τ : ℂ) * I)))
        change 0 < (1 - (p : ℂ) ^ (-(w + (τ : ℂ) * I))).re
        rw [sub_re, one_re]; linarith [abs_le.mp habs]
      have htail_cont : ContinuousOn tailFn (closedBall s₀ R) := by
        refine continuousOn_finsetSum (S_Y \ M) fun p hp ↦ ?_
        have hp_pr := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
        have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pr.ne_zero
        have hcp : Continuous (fun w : ℂ ↦ (p : ℂ) ^ (-(w + (τ : ℂ) * I))) :=
          Continuous.const_cpow (by fun_prop) (Or.inl hp_ne)
        refine ContinuousOn.neg (ContinuousOn.clog (continuousOn_const.sub hcp.continuousOn) ?_)
        intro w hw
        refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
        have hnorm := norm_stdExp_div_natCast_cpow_lt_one hp_pr.two_le (s := w)
          (τ * Real.log p / (2 * Real.pi)) (by linarith [hs_re_ge w hw])
        rw [← natCast_cpow_neg_shift hp_pr w τ] at hnorm
        have habs := Complex.abs_re_le_norm ((p : ℂ) ^ (-(w + (τ : ℂ) * I)))
        rw [sub_re, one_re]; linarith [abs_le.mp habs]
      have hberg := pi_mul_sub_sq_mul_norm_sq_le_setIntegral_closedBall hrR
        htail_diff htail_cont hs
      have hden_pos : 0 < Real.pi * (R - r) ^ 2 := by positivity
      have hsq_lt : ‖tailFn s‖ ^ 2 < η ^ 2 := by
        have h1 : Real.pi * (R - r) ^ 2 * ‖tailFn s‖ ^ 2 ≤ y ^ (1 / 2 - σ₁') :=
          hberg.trans hτJ
        have h2 : ‖tailFn s‖ ^ 2 ≤ (Real.pi * (R - r) ^ 2)⁻¹ * y ^ (1 / 2 - σ₁') := by
          rw [inv_mul_eq_div, le_div_iff₀ hden_pos]; linarith
        exact h2.trans_lt hberg_y_le
      nlinarith [norm_nonneg (tailFn s)]
    have hsplit_sum : (∑ p ∈ S_Y, -Complex.log (1 - (p : ℂ) ^ (-(s + (τ : ℂ) * I)))) =
        (∑ p ∈ M, -Complex.log (1 - (p : ℂ) ^ (-(s + (τ : ℂ) * I)))) +
          ∑ p ∈ S_Y \ M, -Complex.log (1 - (p : ℂ) ^ (-(s + (τ : ℂ) * I))) := by
      rw [← Finset.sum_sdiff hS_Y_eq, add_comm]
    rw [hsplit_sum, show ((∑ p ∈ M, -Complex.log (1 - (p : ℂ) ^ (-(s + (τ : ℂ) * I)))) +
        ∑ p ∈ S_Y \ M, -Complex.log (1 - (p : ℂ) ^ (-(s + (τ : ℂ) * I)))) - g s =
        (∑ p ∈ S_Y \ M, -Complex.log (1 - (p : ℂ) ^ (-(s + (τ : ℂ) * I)))) +
          ((∑ p ∈ M, -Complex.log (1 - (p : ℂ) ^ (-(s + (τ : ℂ) * I)))) -
            ∑ p ∈ M, -Complex.log (1 - CircleMethod.stdExp (-θ p) / (p : ℂ) ^ s)) +
          ((∑ p ∈ M, -Complex.log (1 - CircleMethod.stdExp (-θ p) / (p : ℂ) ^ s)) - g s)
        by ring]
    calc ‖(∑ p ∈ S_Y \ M, -Complex.log (1 - (p : ℂ) ^ (-(s + (τ : ℂ) * I)))) +
          ((∑ p ∈ M, -Complex.log (1 - (p : ℂ) ^ (-(s + (τ : ℂ) * I)))) -
            ∑ p ∈ M, -Complex.log (1 - CircleMethod.stdExp (-θ p) / (p : ℂ) ^ s)) +
          ((∑ p ∈ M, -Complex.log (1 - CircleMethod.stdExp (-θ p) / (p : ℂ) ^ s)) - g s)‖
        ≤ ‖∑ p ∈ S_Y \ M, -Complex.log (1 - (p : ℂ) ^ (-(s + (τ : ℂ) * I)))‖ +
            ‖(∑ p ∈ M, -Complex.log (1 - (p : ℂ) ^ (-(s + (τ : ℂ) * I)))) -
              ∑ p ∈ M, -Complex.log (1 - CircleMethod.stdExp (-θ p) / (p : ℂ) ^ s)‖ +
            ‖(∑ p ∈ M, -Complex.log (1 - CircleMethod.stdExp (-θ p) / (p : ℂ) ^ s)) - g s‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ < η + η + η := add_lt_add (add_lt_add h3 h2) h1
      _ = 3 * η := by ring
  have hfin_tgt : volume {τ ∈ Icc T (T + H T) |
      ∀ s ∈ closedBall s₀ r,
        ‖(∑ p ∈ S_Y, -Complex.log (1 - (p : ℂ) ^ (-(s + (τ : ℂ) * I)))) - g s‖ < 3 * η} ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono (Set.sep_subset (Icc T (T + H T)) _)) measure_Icc_lt_top).ne
  exact hGood_meas.trans (measureReal_mono hGood_sub_target hfin_tgt)

end Papers.arxiv_2502_15364
