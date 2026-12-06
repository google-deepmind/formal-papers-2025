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

public import Papers.arxiv_2502_15364.Defs

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Group.AddCircle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.NumberTheory.ZetaValues

/-!
# Orthogonal $L^2$ Torus Integral of Twisted Euler Prime Logarithms

This module formalizes the exact $L^2$ integral identity and tail upper bound over the phase
torus cylinder $C(\delta, M)$ for sums of twisted Euler prime logarithms from Section 3 of
Yoonbok Lee and Łukasz Pańkowski (`arXiv:2502.15364v1`, *Universality of the zeta function in
short intervals*):

* **Exact $L^2$ orthogonality on $C(\delta, \mathrm{univ} \setminus S)$**:
  `Papers.«arxiv-2502.15364».integral_phaseTorusSet_norm_sum_eulerLog_sq`.
* **Prime-tail upper bound**:
  `Papers.«arxiv-2502.15364».integral_phaseTorusSet_norm_sum_eulerLog_sq_le`.

## Main declarations

* `Papers.«arxiv-2502.15364».integral_phaseTorusSet_norm_sum_eulerLog_sq`
* `Papers.«arxiv-2502.15364».integral_phaseTorusSet_norm_sum_eulerLog_sq_le`

## Source correspondence

* `main.tex`, Section 3 (lines 242–246):
  `integral_phaseTorusSet_norm_sum_eulerLog_sq` and
  `integral_phaseTorusSet_norm_sum_eulerLog_sq_le`.
-/

public section

open Complex Real Filter Set Finset MeasureTheory Metric
open scoped Topology

namespace Papers.arxiv_2502_15364

/-! ### Orthogonal $L^2$ Torus Integral of Twisted Euler Prime Logarithms -/

private noncomputable def eulerTerm (p : ℕ) (s : ℂ) (t : ℝ) : ℂ :=
  -Complex.log (1 - CircleMethod.stdExp (-t) / (p : ℂ) ^ s)

private noncomputable def eulerCoeff (p : ℕ) (s : ℂ) (k : ℕ) : ℂ :=
  1 / (((k + 1 : ℕ) : ℂ) * (p : ℂ) ^ (((k + 1 : ℕ) : ℂ) * s))

private noncomputable def eulerMode (k : ℕ) (t : ℝ) : ℂ :=
  CircleMethod.stdExp (-(((k + 1 : ℕ) : ℝ) * t))

private lemma continuousOn_eulerTerm {p : ℕ} (hp : 2 ≤ p) {s : ℂ} (hs : 0 < s.re) :
    ContinuousOn (eulerTerm p s) (Icc (0 : ℝ) 1) := by
  intro t _
  have hw : ‖CircleMethod.stdExp (-t) / (p : ℂ) ^ s‖ < 1 :=
    norm_stdExp_div_natCast_cpow_lt_one hp t hs
  have hslit : 1 - CircleMethod.stdExp (-t) / (p : ℂ) ^ s ∈ Complex.slitPlane := by
    refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
    have habs := Complex.abs_re_le_norm (CircleMethod.stdExp (-t) / (p : ℂ) ^ s)
    rw [sub_re, one_re]; linarith [abs_le.mp habs]
  have hcont_in : Continuous (fun u : ℝ ↦ 1 - CircleMethod.stdExp (-u) / (p : ℂ) ^ s) := by
    fun_prop
  have hclog : ContinuousAt
      (fun u : ℝ ↦ Complex.log (1 - CircleMethod.stdExp (-u) / (p : ℂ) ^ s)) t :=
    (_root_.analyticAt_clog hslit).continuousAt.comp
      (f := fun u : ℝ ↦ 1 - CircleMethod.stdExp (-u) / (p : ℂ) ^ s) hcont_in.continuousAt
  exact hclog.neg.continuousWithinAt

private lemma hasSum_eulerTerm {p : ℕ} (hp : 2 ≤ p) {s : ℂ} (hs : 0 < s.re) (t : ℝ) :
    HasSum (fun k : ℕ ↦ eulerCoeff p s k * eulerMode k t) (eulerTerm p s t) := by
  refine (hasSum_prime_eulerLog hp t hs).congr_fun fun k ↦ ?_
  dsimp only [eulerCoeff, eulerMode]; ring

private lemma norm_eulerCoeff {p : ℕ} (hp : 2 ≤ p) {s : ℂ} (k : ℕ) :
    ‖eulerCoeff p s k‖ = 1 / (((k + 1 : ℝ)) * ((p : ℝ) ^ (((k + 1 : ℝ)) * s.re))) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  dsimp only [eulerCoeff]
  rw [norm_div, norm_one, norm_mul, Complex.norm_natCast, ← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos hp_pos]
  push_cast; simp

private lemma summable_norm_eulerCoeff {p : ℕ} (hp : 2 ≤ p) {s : ℂ} (hs : 0 < s.re) :
    Summable (fun k : ℕ ↦ ‖eulerCoeff p s k‖) := by
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
  have hr_pos : 0 < (p : ℝ) ^ (-s.re) := Real.rpow_pos_of_pos (by positivity) _
  have hr_lt1 : (p : ℝ) ^ (-s.re) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp_gt1 (by linarith)
  have hgeom : Summable (fun k : ℕ ↦ ((p : ℝ) ^ (-s.re)) ^ (k + 1)) :=
    (summable_geometric_of_lt_one hr_pos.le hr_lt1).comp_injective (add_left_injective 1)
  refine hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  rw [norm_eulerCoeff hp k]
  have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hp_pow : 0 < (p : ℝ) ^ (((k + 1 : ℝ)) * s.re) := Real.rpow_pos_of_pos (by positivity) _
  calc 1 / (((k + 1 : ℝ)) * ((p : ℝ) ^ (((k + 1 : ℝ)) * s.re)))
      ≤ 1 / (1 * ((p : ℝ) ^ (((k + 1 : ℝ)) * s.re))) := by gcongr
    _ = ((p : ℝ) ^ (-s.re)) ^ (k + 1) := by
        rw [one_mul, ← Real.rpow_natCast ((p : ℝ) ^ (-s.re)) (k + 1),
          ← Real.rpow_mul (by positivity), one_div, ← Real.rpow_neg (by positivity)]
        congr 1; push_cast; ring

private lemma starRingEnd_stdExp (x : ℝ) :
    starRingEnd ℂ (CircleMethod.stdExp x) = CircleMethod.stdExp (-x) := by
  rw [CircleMethod.stdExp_def, CircleMethod.stdExp_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring

private lemma setIntegral_Icc_stdExp_mul (m : ℤ) :
    ∫ t in Icc (0 : ℝ) 1, CircleMethod.stdExp ((m : ℝ) * t) = if m = 0 then 1 else 0 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  split_ifs with hm
  · subst hm; simp
  · set z : ℂ := 2 * Real.pi * Complex.I * (m : ℂ)
    have hz : z ≠ 0 := by
      dsimp only [z]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
        (Int.cast_ne_zero.mpr hm)
    have heq : (fun t : ℝ ↦ CircleMethod.stdExp ((m : ℝ) * t)) =
        fun t : ℝ ↦ Complex.exp (z * t) := by
      ext t; rw [CircleMethod.stdExp_def]; dsimp only [z]; push_cast; ring_nf
    rw [heq, integral_exp_mul_complex hz, ofReal_one, ofReal_zero, mul_one, mul_zero,
      Complex.exp_zero]
    have hexp1 : Complex.exp z = 1 := by
      dsimp only [z]
      rw [show 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) by
        ring, Complex.exp_int_mul_two_pi_mul_I]
    rw [hexp1, sub_self, zero_div]

private lemma setIntegral_Icc_eulerTerm_eq_zero {p : ℕ} (hp : 2 ≤ p) {s : ℂ} (hs : 0 < s.re) :
    ∫ t in Icc (0 : ℝ) 1, eulerTerm p s t = 0 := by
  simp_rw [fun t ↦ (hasSum_eulerTerm hp hs t).tsum_eq.symm]
  have hint_term : ∀ k : ℕ, IntegrableOn (fun t : ℝ ↦ eulerCoeff p s k * eulerMode k t)
      (Icc (0 : ℝ) 1) volume := fun k ↦ by
    refine Continuous.integrableOn_Icc ?_; dsimp only [eulerMode]; fun_prop
  have hnorm_sum : Summable
      (fun k : ℕ ↦ ∫ t in Icc (0 : ℝ) 1, ‖eulerCoeff p s k * eulerMode k t‖) := by
    have hnorm_eq : ∀ k : ℕ,
        (∫ t in Icc (0 : ℝ) 1, ‖eulerCoeff p s k * eulerMode k t‖) =
          ‖eulerCoeff p s k‖ := fun k ↦ by
      have heq : ∀ t : ℝ, ‖eulerCoeff p s k * eulerMode k t‖ = ‖eulerCoeff p s k‖ := fun t ↦ by
        dsimp only [eulerMode]; rw [norm_mul, CircleMethod.norm_stdExp, mul_one]
      simp_rw [heq, setIntegral_const, Real.volume_real_Icc_of_le zero_le_one, sub_zero,
        smul_eq_mul, one_mul]
    simp_rw [hnorm_eq]; exact summable_norm_eulerCoeff hp hs
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hint_term hnorm_sum]
  have hzero : ∀ k : ℕ, ∫ t in Icc (0 : ℝ) 1, eulerCoeff p s k * eulerMode k t = 0 := fun k ↦ by
    rw [integral_const_mul]
    have heq : (fun t : ℝ ↦ eulerMode k t) =
        fun t : ℝ ↦ CircleMethod.stdExp (((-(k + 1 : ℤ) : ℤ) : ℝ) * t) := by
      ext t; dsimp only [eulerMode]; congr 1; push_cast; ring
    rw [heq, setIntegral_Icc_stdExp_mul (-(k + 1 : ℤ)),
      ite_eq_right_iff.mpr (fun h ↦ by omega), mul_zero]
  simp_rw [hzero, tsum_zero]

private lemma setIntegral_Icc_norm_eulerTerm_sq {p : ℕ} (hp : 2 ≤ p) {s : ℂ} (hs : 0 < s.re) :
    ∫ t in Icc (0 : ℝ) 1, (‖eulerTerm p s t‖ ^ 2 : ℂ) =
      ∑' k : ℕ, (‖eulerCoeff p s k‖ ^ 2 : ℂ) := by
  have hsum_k : ∀ t : ℝ, Summable (fun k : ℕ ↦ ‖eulerCoeff p s k * eulerMode k t‖) := fun t ↦
    (summable_norm_eulerCoeff hp hs).congr fun k ↦ by
      dsimp only [eulerMode]; rw [norm_mul, CircleMethod.norm_stdExp, mul_one]
  have hnorm_sum := summable_norm_eulerCoeff hp hs
  have hnorm_km : ∀ (km : ℕ × ℕ) (t : ℝ),
      ‖(eulerCoeff p s km.1 * eulerMode km.1 t) *
        starRingEnd ℂ (eulerCoeff p s km.2 * eulerMode km.2 t)‖ =
      ‖eulerCoeff p s km.1‖ * ‖eulerCoeff p s km.2‖ := fun km t ↦ by
    dsimp only [eulerMode]
    rw [norm_mul, RingHomIsometric.norm_map, norm_mul, norm_mul, CircleMethod.norm_stdExp,
      CircleMethod.norm_stdExp, mul_one, mul_one]
  have hprod_norm_sum :
      Summable (fun km : ℕ × ℕ ↦ ‖eulerCoeff p s km.1‖ * ‖eulerCoeff p s km.2‖) :=
    hnorm_sum.mul_of_nonneg hnorm_sum (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  have hsq_eq : ∀ t : ℝ, (‖eulerTerm p s t‖ ^ 2 : ℂ) =
      ∑' km : ℕ × ℕ, (eulerCoeff p s km.1 * eulerMode km.1 t) *
        starRingEnd ℂ (eulerCoeff p s km.2 * eulerMode km.2 t) := fun t ↦ by
    have hconj_sum :=
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasSum (hasSum_eulerTerm hp hs t)
    change HasSum (fun b ↦ starRingEnd ℂ (eulerCoeff p s b * eulerMode b t))
      (starRingEnd ℂ (eulerTerm p s t)) at hconj_sum
    have hconj_norm : Summable (fun k : ℕ ↦ ‖starRingEnd ℂ (eulerCoeff p s k * eulerMode k t)‖) :=
      (hsum_k t).congr fun k ↦ by rw [RingHomIsometric.norm_map]
    rw [show (‖eulerTerm p s t‖ ^ 2 : ℂ) = eulerTerm p s t * starRingEnd ℂ (eulerTerm p s t) by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow],
      ← hconj_sum.tsum_eq, (hasSum_eulerTerm hp hs t).tsum_eq.symm]
    exact tsum_mul_tsum_of_summable_norm (hsum_k t) hconj_norm
  simp_rw [hsq_eq]
  have hint_km : ∀ km : ℕ × ℕ, IntegrableOn (fun t : ℝ ↦
      (eulerCoeff p s km.1 * eulerMode km.1 t) *
        starRingEnd ℂ (eulerCoeff p s km.2 * eulerMode km.2 t)) (Icc (0 : ℝ) 1) volume :=
    fun km ↦ (by
      have hcont : Continuous fun t : ℝ ↦
          (eulerCoeff p s km.1 * eulerMode km.1 t) *
            starRingEnd ℂ (eulerCoeff p s km.2 * eulerMode km.2 t) := by
        dsimp only [eulerMode]; fun_prop
      exact hcont.integrableOn_Icc)
  have hnorm_km_sum : Summable (fun km : ℕ × ℕ ↦ ∫ t in Icc (0 : ℝ) 1,
      ‖(eulerCoeff p s km.1 * eulerMode km.1 t) *
        starRingEnd ℂ (eulerCoeff p s km.2 * eulerMode km.2 t)‖) := by
    simp_rw [hnorm_km, setIntegral_const, Real.volume_real_Icc_of_le zero_le_one, sub_zero,
      smul_eq_mul, one_mul]
    exact hprod_norm_sum
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hint_km hnorm_km_sum]
  have horth : ∀ km : ℕ × ℕ,
      (∫ t in Icc (0 : ℝ) 1, (eulerCoeff p s km.1 * eulerMode km.1 t) *
        starRingEnd ℂ (eulerCoeff p s km.2 * eulerMode km.2 t)) =
      if km.1 = km.2 then (‖eulerCoeff p s km.1‖ ^ 2 : ℂ) else 0 := fun ⟨k, m⟩ ↦ by
    have hpt : ∀ t : ℝ,
        (eulerCoeff p s k * eulerMode k t) *
          starRingEnd ℂ (eulerCoeff p s m * eulerMode m t) =
        (eulerCoeff p s k * starRingEnd ℂ (eulerCoeff p s m)) *
          CircleMethod.stdExp ((((m : ℤ) - (k : ℤ) : ℤ) : ℝ) * t) := fun t ↦ by
      dsimp only [eulerMode]; rw [map_mul, starRingEnd_stdExp]
      have hprod : CircleMethod.stdExp (-(((k + 1 : ℕ) : ℝ) * t)) *
          CircleMethod.stdExp (-(-(((m + 1 : ℕ) : ℝ) * t))) =
          CircleMethod.stdExp ((((m : ℤ) - (k : ℤ) : ℤ) : ℝ) * t) := by
        rw [← CircleMethod.stdExp_add]; congr 1; push_cast; ring
      linear_combination (eulerCoeff p s k * starRingEnd ℂ (eulerCoeff p s m)) * hprod
    simp_rw [hpt, integral_const_mul, setIntegral_Icc_stdExp_mul ((m : ℤ) - (k : ℤ))]
    by_cases hkm : k = m
    · subst hkm; simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    · simp [hkm, (show (m : ℤ) - (k : ℤ) ≠ 0 by omega)]
  simp_rw [horth]
  have hdiag_sum : Summable (fun km : ℕ × ℕ ↦
      if km.1 = km.2 then (‖eulerCoeff p s km.1‖ ^ 2 : ℂ) else 0) :=
    hprod_norm_sum.of_norm_bounded fun km ↦ by
      split_ifs with hkm
      · rw [hkm]; simp [sq, Complex.norm_real]
      · simp [mul_nonneg (norm_nonneg _) (norm_nonneg _)]
  rw [hdiag_sum.tsum_prod' fun k ↦
    (hasSum_single k fun m hm ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hm).summable]
  simp only [tsum_ite_eq']

private lemma volume_real_Icc_distInt_lt {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (α : ℝ) :
    volume.real {t ∈ Icc (0 : ℝ) 1 | Real.distInt (α - t) < δ / 2} = δ := by
  let q : ℝ → UnitAddCircle := (↑)
  have hdist : ∀ t : ℝ, Real.distInt (α - t) = dist (q t) (q α) := fun t ↦ by
    dsimp only [q]
    rw [dist_eq_norm, ← AddCircle.coe_sub, UnitAddCircle.norm_eq, ← Real.distInt_def,
      Real.distInt_sub_comm]
  have heq : {t ∈ Icc (0 : ℝ) 1 | Real.distInt (α - t) < δ / 2} =
      Icc (0 : ℝ) 1 ∩ q ⁻¹' Metric.ball (q α) (δ / 2) := by
    ext t
    simp only [Set.mem_sep_iff, Set.mem_inter_iff, Set.mem_preimage, Metric.mem_ball, hdist]
  have hIoc : Ioc (0 : ℝ) 1 = Ioc (0 : ℝ) (0 + 1) := by rw [zero_add]
  rw [Measure.real, heq, measure_congr (Ioc_ae_eq_Icc.symm.inter .rfl), Set.inter_comm,
    ← Measure.restrict_apply' measurableSet_Ioc, hIoc,
    (UnitAddCircle.measurePreserving_mk 0).measure_preimage measurableSet_ball.nullMeasurableSet,
    ← measure_congr AddCircle.closedBall_ae_eq_ball, AddCircle.volume_closedBall,
    show 2 * (δ / 2) = δ by ring, min_eq_right hδ1, ENNReal.toReal_ofReal hδ0.le]

private lemma indicator_univ_pi_prod {n : ℕ} (U : Fin n → Set ℝ) (f : Fin n → ℝ → ℂ)
    (ϑ : Fin n → ℝ) :
    (Set.pi Set.univ U).indicator (fun x ↦ ∏ r : Fin n, f r (x r)) ϑ =
      ∏ r : Fin n, (U r).indicator (f r) (ϑ r) := by
  by_cases hϑ : ϑ ∈ Set.pi Set.univ U
  · rw [Set.indicator_of_mem hϑ]
    exact Finset.prod_congr rfl fun r _ ↦ (Set.indicator_of_mem (hϑ r (Set.mem_univ r)) _).symm
  · rw [Set.indicator_of_notMem hϑ]
    obtain ⟨r₀, -, hr₀⟩ : ∃ r ∈ Set.univ, ϑ r ∉ U r := by simpa [Set.mem_pi] using hϑ
    exact (Finset.prod_eq_zero (Finset.mem_univ r₀) (Set.indicator_of_notMem hr₀ _)).symm

private lemma integral_prod_pi_indicator {n : ℕ} (U : Fin n → Set ℝ)
    (hU : ∀ r : Fin n, MeasurableSet (U r)) (f : Fin n → ℝ → ℂ) :
    ∫ ϑ : Fin n → ℝ, (Set.pi Set.univ U).indicator (fun x ↦ ∏ r : Fin n, f r (x r)) ϑ =
      ∏ r : Fin n, ∫ t in U r, f r t := by
  simp_rw [indicator_univ_pi_prod, MeasureTheory.integral_fin_nat_prod_volume_eq_prod,
    MeasureTheory.integral_indicator (hU _)]

/-- Exact $L^2$ torus integral of a finite sum of twisted Euler prime logarithms over the
cylinder $C(\delta, M) = \mathrm{phaseTorusSet}(\delta, \mathrm{univ} \setminus S, \theta)$:
for $\delta \in (0, 1]$, primes $p : \mathrm{Fin}\, n \to \mathbb{N}$, $S \subseteq
\mathrm{Fin}\, n$, and $\mathrm{Re}(s) > \frac{1}{2}$,
$\int_{C(\delta, \mathrm{univ} \setminus S)} \left\|\sum_{i \in S} -\log(1 - e(-\vartheta_i)
p_i^{-s})\right\|^2 \,\mathrm{d}\vartheta = \delta^{n - |S|} \sum_{i \in S} \sum_{k=0}^\infty
\frac{1}{(k+1)^2 p_i^{2(k+1)\mathrm{Re}(s)}}$. -/
theorem integral_phaseTorusSet_norm_sum_eulerLog_sq {n : ℕ} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {p : Fin n → ℕ} (hp : ∀ i, Nat.Prime (p i))
    (S : Finset (Fin n)) (θ : Fin n → ℝ) {s : ℂ} (hs : 1 / 2 < s.re) :
    ∫ ϑ in phaseTorusSet δ ((Finset.univ \ S : Finset (Fin n)) : Set (Fin n)) θ,
        ‖∑ i ∈ S, -Complex.log (1 - CircleMethod.stdExp (-ϑ i) / (p i : ℂ) ^ s)‖ ^ 2 =
      δ ^ (Finset.univ \ S).card *
        ∑ i ∈ S, ∑' k : ℕ, 1 / (((k + 1 : ℝ) ^ 2) * ((p i : ℝ) ^ (2 * (k + 1) * s.re))) := by
  classical
  have hs_pos : 0 < s.re := by linarith
  let U : Fin n → Set ℝ := fun i ↦
    if i ∈ S then Icc (0 : ℝ) 1 else {t ∈ Icc (0 : ℝ) 1 | Real.distInt (θ i - t) < δ / 2}
  have hU_meas : ∀ i : Fin n, MeasurableSet (U i) := fun i ↦ by
    dsimp only [U]; split_ifs
    · exact measurableSet_Icc
    · exact measurableSet_Icc.inter (isOpen_lt
        (Real.continuous_distInt.comp (continuous_const.sub continuous_id)) continuous_const
        |>.measurableSet)
  have hU_vol : ∀ i : Fin n, volume.real (U i) = if i ∈ S then 1 else δ := fun i ↦ by
    dsimp only [U]; split_ifs
    · simp [Real.volume_real_Icc_of_le zero_le_one]
    · exact volume_real_Icc_distInt_lt hδ0 hδ1 (θ i)
  have hC_eq :
      phaseTorusSet δ ((Finset.univ \ S : Finset (Fin n)) : Set (Fin n)) θ =
        Set.pi Set.univ U := by
    ext ϑ; rw [mem_phaseTorusSet, mem_unitCube, Set.mem_univ_pi]
    constructor
    · rintro ⟨hcube, hS⟩ i; dsimp only [U]; split_ifs with hi
      · exact hcube i
      · exact ⟨hcube i, hS i (by simp [hi])⟩
    · intro h; refine ⟨fun i ↦ ?_, fun i hi ↦ ?_⟩
      · have hi' := h i; dsimp only [U] at hi'; split_ifs at hi' with his
        · exact hi'
        · exact hi'.1
      · have hi_not : i ∉ S := by simpa using hi
        have hi' := h i; dsimp only [U] at hi'
        simp only [hi_not, ↓reduceIte] at hi'; exact hi'.2
  rw [hC_eq, ← MeasureTheory.integral_indicator (MeasurableSet.univ_pi hU_meas)]
  have h1d_int : ∀ r : Fin n, Integrable ((U r).indicator (1 : ℝ → ℂ)) := fun r ↦ by
    refine (integrable_indicator_iff (hU_meas r)).mpr ?_
    have hU_sub : U r ⊆ Icc (0 : ℝ) 1 := by
      dsimp only [U]; split_ifs with hr
      · exact Subset.rfl
      · exact fun _ h ↦ h.1
    exact integrableOn_const (hs := (lt_of_le_of_lt (measure_mono hU_sub) measure_Icc_lt_top).ne)
  have h1d_int_term : ∀ (i : Fin n) (hi : i ∈ S),
      Integrable ((U i).indicator (eulerTerm (p i) s)) := fun i hi ↦ by
    have hUi : U i = Icc (0 : ℝ) 1 := by simp [U, hi]
    rw [hUi, integrable_indicator_iff measurableSet_Icc]
    exact (continuousOn_eulerTerm (hp i).two_le hs_pos).integrableOn_Icc
  have h1d_int_sq : ∀ (i : Fin n) (hi : i ∈ S),
      Integrable ((U i).indicator (fun t ↦ (‖eulerTerm (p i) s t‖ ^ 2 : ℂ))) := fun i hi ↦ by
    have hUi : U i = Icc (0 : ℝ) 1 := by simp [U, hi]
    rw [hUi, integrable_indicator_iff measurableSet_Icc]
    exact ((Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_eulerTerm (hp i).two_le hs_pos).norm).pow 2).integrableOn_Icc
  let fPair : Fin n → Fin n → Fin n → ℝ → ℂ := fun i j r t ↦
    if i = j then (if r = i then (‖eulerTerm (p i) s t‖ ^ 2 : ℂ) else 1)
    else (if r = i then eulerTerm (p i) s t else 1) *
      (if r = j then starRingEnd ℂ (eulerTerm (p j) s t) else 1)
  have hfPair_prod : ∀ (i j : Fin n) (x : Fin n → ℝ),
      ∏ r : Fin n, fPair i j r (x r) =
        eulerTerm (p i) s (x i) * starRingEnd ℂ (eulerTerm (p j) s (x j)) := by
    intro i j x; dsimp only [fPair]; split_ifs with hij
    · subst hij; simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    · rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_ite_eq']; simp
  have hfPair_int : ∀ i ∈ S, ∀ j ∈ S, ∀ r : Fin n,
      Integrable ((U r).indicator (fPair i j r)) := by
    intro i hi j hj r; dsimp only [fPair]
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte]
      by_cases hrj : r = j
      · simp only [hrj, ↓reduceIte]; exact h1d_int_sq j hj
      · simp only [hrj, ↓reduceIte]; exact h1d_int r
    · simp only [hij, ↓reduceIte]
      by_cases hri : r = i
      · simp only [hri, hij, ↓reduceIte, mul_one]; exact h1d_int_term i hi
      · by_cases hrj : r = j
        · simp only [hrj, Ne.symm hij, ↓reduceIte, one_mul]
          have hconj :
              (U j).indicator (fun x ↦ starRingEnd ℂ (eulerTerm (p j) s x)) =
              fun t ↦ (Complex.conjCLE : ℂ →L[ℝ] ℂ) ((U j).indicator (eulerTerm (p j) s) t) := by
            ext t; by_cases ht : t ∈ U j <;> simp [ht]
          rw [hconj]
          exact Complex.conjCLE.toContinuousLinearMap.integrable_comp (h1d_int_term j hj)
        · simp only [hri, hrj, ↓reduceIte, mul_one]; exact h1d_int r
  have hprod_int_c : ∀ i ∈ S, ∀ j ∈ S, Integrable (fun ϑ : Fin n → ℝ ↦
      (Set.pi Set.univ U).indicator
        (fun x ↦ eulerTerm (p i) s (x i) * starRingEnd ℂ (eulerTerm (p j) s (x j))) ϑ) := by
    intro i hi j hj; simp_rw [← hfPair_prod i j, indicator_univ_pi_prod]
    exact Integrable.fin_nat_prod fun r ↦ hfPair_int i hi j hj r
  have hprod_int : ∀ i ∈ S, ∀ j ∈ S, Integrable (fun ϑ : Fin n → ℝ ↦
      ((Set.pi Set.univ U).indicator
        (fun x ↦ eulerTerm (p i) s (x i) * starRingEnd ℂ (eulerTerm (p j) s (x j))) ϑ).re) :=
    fun i hi j hj ↦ Complex.reCLM.integrable_comp (hprod_int_c i hi j hj)
  have hterm_eval : ∀ i ∈ S, ∀ j ∈ S,
      (∫ ϑ : Fin n → ℝ,
        ((Set.pi Set.univ U).indicator
          (fun x ↦ eulerTerm (p i) s (x i) * starRingEnd ℂ (eulerTerm (p j) s (x j))) ϑ).re) =
      if i = j then
        δ ^ (Finset.univ \ S).card *
          ∑' k : ℕ, 1 / (((k + 1 : ℝ) ^ 2) * ((p i : ℝ) ^ (2 * (k + 1) * s.re)))
      else 0 := by
    intro i hi j hj
    change (∫ ϑ : Fin n → ℝ, Complex.reCLM ((Set.pi Set.univ U).indicator
      (fun x ↦ eulerTerm (p i) s (x i) * starRingEnd ℂ (eulerTerm (p j) s (x j))) ϑ)) = _
    rw [Complex.reCLM.integral_comp_comm (hprod_int_c i hi j hj)]
    simp_rw [← hfPair_prod i j, integral_prod_pi_indicator U hU_meas (fPair i j)]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]
      have hfac : ∀ r : Fin n, (∫ t in U r, fPair i i r t) =
          if r = i then
            ((∑' k : ℕ, 1 / (((k + 1 : ℝ) ^ 2) * ((p i : ℝ) ^ (2 * (k + 1) * s.re))) : ℝ) : ℂ)
          else ((volume.real (U r) : ℝ) : ℂ) := fun r ↦ by
        dsimp only [fPair]; simp only [↓reduceIte]
        by_cases hri : r = i
        · subst hri; simp only [↓reduceIte, show U r = Icc (0 : ℝ) 1 by simp [U, hi],
            setIntegral_Icc_norm_eulerTerm_sq (hp r).two_le hs_pos]
          have hnorm_sq : ∀ k : ℕ, (‖eulerCoeff (p r) s k‖ ^ 2 : ℂ) =
              ((1 / (((k + 1 : ℝ) ^ 2) * ((p r : ℝ) ^ (2 * (k + 1) * s.re))) : ℝ) : ℂ) :=
            fun k ↦ by
              rw [norm_eulerCoeff (hp r).two_le k, ← Complex.ofReal_pow]; congr 1
              have hp_pow : ((p r : ℝ) ^ (((k + 1 : ℝ)) * s.re)) ^ 2 =
                  (p r : ℝ) ^ (2 * (k + 1) * s.re) := by
                rw [← Real.rpow_two, ← Real.rpow_mul (Nat.cast_nonneg _)]
                congr 1; ring
              rw [div_pow, one_pow, mul_pow, hp_pow]
          simp_rw [hnorm_sq, ← Complex.ofReal_tsum]
        · simp only [hri, ↓reduceIte, setIntegral_const, Complex.real_smul, mul_one]
      simp_rw [hfac]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        Finset.prod_congr rfl fun r hr ↦
          ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.mem_erase.mp hr).1)]
      have hprod_other : (∏ r ∈ Finset.univ.erase i, ((volume.real (U r) : ℝ) : ℂ)) =
          ((δ ^ (Finset.univ \ S).card : ℝ) : ℂ) := by
        rw [← Complex.ofReal_prod]; congr 1; simp_rw [hU_vol]
        have hsplit_er : Finset.univ.erase i =
            ((Finset.univ.erase i).filter (· ∈ S)) ∪ (Finset.univ \ S) := by
          ext r; simp only [Finset.mem_erase, ne_eq, Finset.mem_univ, and_true, Finset.mem_union,
            Finset.mem_filter, Finset.mem_sdiff, true_and]
          by_cases hrS : r ∈ S
          · simp [hrS]
          · simp [hrS, (show r ≠ i from fun h ↦ hrS (h ▸ hi))]
        have hprod_sdiff :
            (∏ r ∈ Finset.univ \ S, if r ∈ S then (1 : ℝ) else δ) = δ ^ (Finset.univ \ S).card := by
          rw [Finset.prod_congr rfl fun _ hr ↦
                ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.mem_sdiff.mp hr).2),
            Finset.prod_const]
        rw [hsplit_er, Finset.prod_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦
              (Finset.mem_sdiff.mp h2).2 (Finset.mem_filter.mp h1).2),
          Finset.prod_eq_one fun _ hr ↦
            ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_filter.mp hr).2 h),
          one_mul, hprod_sdiff]
      rw [hprod_other, ← Complex.ofReal_mul, Complex.reCLM_apply, Complex.ofReal_re]; ring
    · simp only [hij, ↓reduceIte]
      have hzero_i : (∫ t in U i, fPair i j i t) = 0 := by
        dsimp only [fPair]
        simp only [hij, ↓reduceIte, mul_one, show U i = Icc (0 : ℝ) 1 by simp [U, hi],
          setIntegral_Icc_eulerTerm_eq_zero (hp i).two_le hs_pos]
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hzero_i, map_zero]
  have hpt_expand : ∀ ϑ : Fin n → ℝ,
      (Set.pi Set.univ U).indicator (fun x ↦ ‖∑ i ∈ S, eulerTerm (p i) s (x i)‖ ^ 2) ϑ =
      ∑ i ∈ S, ∑ j ∈ S,
        ((Set.pi Set.univ U).indicator
          (fun x ↦ eulerTerm (p i) s (x i) * starRingEnd ℂ (eulerTerm (p j) s (x j))) ϑ).re := by
    intro ϑ; by_cases hϑ : ϑ ∈ Set.pi Set.univ U
    · simp only [Set.indicator_of_mem hϑ]
      have hre := congrArg Complex.re
        (show ((‖∑ i ∈ S, eulerTerm (p i) s (ϑ i)‖ ^ 2 : ℝ) : ℂ) =
            (∑ i ∈ S, eulerTerm (p i) s (ϑ i)) *
              starRingEnd ℂ (∑ j ∈ S, eulerTerm (p j) s (ϑ j)) by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq])
      rw [Complex.ofReal_re] at hre
      rw [hre, Finset.sum_mul, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_sum, Finset.mul_sum, Complex.re_sum]
    · simp [Set.indicator_of_notMem hϑ]
  change ∫ ϑ : Fin n → ℝ,
    (Set.pi Set.univ U).indicator (fun x ↦ ‖∑ i ∈ S, eulerTerm (p i) s (x i)‖ ^ 2) ϑ = _
  simp_rw [hpt_expand]
  rw [integral_finsetSum S fun i hi ↦ integrable_finsetSum S fun j hj ↦ hprod_int i hi j hj]
  have hinner : ∀ i ∈ S,
      (∫ ϑ : Fin n → ℝ, ∑ j ∈ S,
        ((Set.pi Set.univ U).indicator
          (fun x ↦ eulerTerm (p i) s (x i) * starRingEnd ℂ (eulerTerm (p j) s (x j))) ϑ).re) =
      δ ^ (Finset.univ \ S).card *
        ∑' k : ℕ, 1 / (((k + 1 : ℝ) ^ 2) * ((p i : ℝ) ^ (2 * (k + 1) * s.re))) := fun i hi ↦ by
    rw [integral_finsetSum S fun j hj ↦ hprod_int i hi j hj,
      Finset.sum_congr rfl fun j hj ↦ hterm_eval i hi j hj]
    simp [hi]
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]

private lemma tsum_one_div_nat_add_one_sq :
    ∑' k : ℕ, 1 / ((k + 1 : ℝ) ^ 2) = Real.pi ^ 2 / 6 := by
  have hz := hasSum_zeta_two; rw [← hasSum_nat_add_iff' 1] at hz
  simpa [Nat.cast_add, Nat.cast_one] using hz.tsum_eq

private lemma integral_rpow_neg_two_mul_le {a b σ : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hσ : 1 / 2 < σ) :
    ∫ u in a..b, u ^ (-2 * σ) ≤ a ^ (1 - 2 * σ) / (2 * σ - 1) := by
  have h1m2σ_ne : 1 - 2 * σ ≠ 0 := by linarith
  have h2σm1_pos : 0 < 2 * σ - 1 := by linarith
  have hcont : ContinuousOn (fun u : ℝ ↦ u ^ (-2 * σ)) (Set.uIcc a b) :=
    ContinuousOn.rpow_const continuousOn_id fun u hu ↦ Or.inl
      (by rw [Set.uIcc_of_le hab] at hu; linarith [hu.1])
  have hderiv : ∀ u ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ ↦ x ^ (1 - 2 * σ) / (1 - 2 * σ)) (u ^ (-2 * σ)) u := fun u hu ↦ by
    rw [Set.uIcc_of_le hab] at hu
    have hd := (Real.hasDerivAt_rpow_const (Or.inl (ha.trans_le hu.1).ne')
      (p := 1 - 2 * σ)).div_const (1 - 2 * σ)
    rwa [show 1 - 2 * σ - 1 = -2 * σ by ring, mul_div_cancel_left₀ _ h1m2σ_ne] at hd
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  calc b ^ (1 - 2 * σ) / (1 - 2 * σ) - a ^ (1 - 2 * σ) / (1 - 2 * σ)
      = a ^ (1 - 2 * σ) / (2 * σ - 1) - b ^ (1 - 2 * σ) / (2 * σ - 1) := by
        rw [show 1 - 2 * σ = -(2 * σ - 1) by ring, div_neg, div_neg]; ring
    _ ≤ a ^ (1 - 2 * σ) / (2 * σ - 1) :=
        sub_le_self _ (div_nonneg (Real.rpow_nonneg (ha.trans_le hab).le _) h2σm1_pos.le)

private lemma sum_Icc_one_div_rpow_le {K M : ℕ} (hK : 1 ≤ K) {y σ : ℝ}
    (hy : 0 < y) (hyK : y < (K : ℝ)) (hσ : 1 / 2 < σ) :
    ∑ m ∈ Finset.Icc K M, 1 / (m : ℝ) ^ (2 * σ) ≤
      (2 * σ / (2 * σ - 1)) * y ^ (1 - 2 * σ) := by
  have h2σ_pos : 0 < 2 * σ := by linarith
  have h2σm1_pos : 0 < 2 * σ - 1 := by linarith
  have h1m2σ_neg : 1 - 2 * σ < 0 := by linarith
  by_cases hKM : M < K
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    exact mul_nonneg (div_nonneg (by positivity) h2σm1_pos.le) (Real.rpow_nonneg hy.le _)
  push Not at hKM
  rw [show Finset.Icc K M = insert K (Finset.Icc (K + 1) M) by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp)]
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have htermK : 1 / (K : ℝ) ^ (2 * σ) ≤ y ^ (1 - 2 * σ) := by
    have h1 : 1 / (K : ℝ) ^ (2 * σ) ≤ 1 / y ^ (2 * σ) := by gcongr
    have h2 : 1 / y ^ (2 * σ) = y ^ (-2 * σ) := by
      rw [one_div, ← Real.rpow_neg hy.le, show -(2 * σ) = -2 * σ by ring]
    rcases le_or_gt 1 y with hy1 | hy1
    · exact h1.trans (h2 ▸ Real.rpow_le_rpow_of_exponent_le hy1 (by linarith))
    · have hle : 1 / (K : ℝ) ^ (2 * σ) ≤ 1 :=
        div_le_one_of_le₀ (Real.one_le_rpow (by exact_mod_cast hK) h2σ_pos.le) (by positivity)
      exact hle.trans
        (by simpa using Real.one_le_rpow_of_pos_of_le_one_of_nonpos hy hy1.le h1m2σ_neg.le)
  have htail : ∑ m ∈ Finset.Icc (K + 1) M, 1 / (m : ℝ) ^ (2 * σ) ≤
      y ^ (1 - 2 * σ) / (2 * σ - 1) := by
    by_cases hK1M : M < K + 1
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
      exact div_nonneg (Real.rpow_nonneg hy.le _) h2σm1_pos.le
    push Not at hK1M
    set L : ℕ := M - K
    have hsum_range : ∑ m ∈ Finset.Icc (K + 1) M, 1 / (m : ℝ) ^ (2 * σ) =
        ∑ j ∈ Finset.range L, 1 / (((K + j : ℕ) + 1 : ℝ)) ^ (2 * σ) := by
      rw [show M = K + L by omega]; symm
      refine Finset.sum_bij (fun (j : ℕ) (_ : j ∈ Finset.range L) ↦ K + j + 1)
        (fun j hj ↦ by rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega)
        (fun _ _ _ _ h ↦ by omega)
        (fun m hm ↦ by
          rw [Finset.mem_Icc] at hm
          exact ⟨m - K - 1, Finset.mem_range.mpr (by omega), by omega⟩)
        (fun _ _ ↦ by push_cast; ring)
    have hstep_le : ∀ j : ℕ, 1 / (((K + j : ℕ) + 1 : ℝ)) ^ (2 * σ) ≤
        ∫ u in ((K + j : ℕ) : ℝ)..(((K + j : ℕ) + 1 : ℕ) : ℝ), u ^ (-2 * σ) := fun j ↦ by
      set a : ℝ := ((K + j : ℕ) : ℝ)
      set b : ℝ := (((K + j : ℕ) + 1 : ℕ) : ℝ)
      have ha_pos : 0 < a := by dsimp only [a]; positivity
      have hb_pos : 0 < b := by dsimp only [b]; positivity
      have hab : a ≤ b := by dsimp only [a, b]; push_cast; linarith
      have hcont : ContinuousOn (fun u : ℝ ↦ u ^ (-2 * σ)) (Set.uIcc a b) :=
        ContinuousOn.rpow_const continuousOn_id fun u hu ↦ Or.inl
          ((ha_pos.trans_le (Set.uIcc_of_le hab ▸ hu).1).ne')
      rw [show (1 / (((K + j : ℕ) + 1 : ℝ)) ^ (2 * σ)) = ∫ _u in a..b, (1 / b ^ (2 * σ)) by
            rw [intervalIntegral.integral_const, smul_eq_mul,
              show b - a = 1 by dsimp only [a, b]; push_cast; ring, one_mul]
            dsimp only [b]; push_cast; ring]
      refine intervalIntegral.integral_mono_on hab intervalIntegrable_const hcont.intervalIntegrable
        fun u hu ↦ ?_
      have hu_pos : 0 < u := ha_pos.trans_le hu.1
      rw [one_div, ← Real.rpow_neg hb_pos.le, show -(2 * σ) = -2 * σ by ring]
      exact Real.rpow_le_rpow_of_nonpos hu_pos hu.2 (by linarith)
    have hsum_int : ∑ j ∈ Finset.range L,
        (∫ u in ((K + j : ℕ) : ℝ)..(((K + j : ℕ) + 1 : ℕ) : ℝ), u ^ (-2 * σ)) =
        ∫ u in (K : ℝ)..((K + L : ℕ) : ℝ), u ^ (-2 * σ) := by
      simpa [Nat.add_assoc] using intervalIntegral.sum_integral_adjacent_intervals
        (f := fun u : ℝ ↦ u ^ (-2 * σ)) (a := fun j : ℕ ↦ ((K + j : ℕ) : ℝ)) (n := L)
        fun j _ ↦ by
          have ha_pos : (0 : ℝ) < ((K + j : ℕ) : ℝ) := by positivity
          have hab : ((K + j : ℕ) : ℝ) ≤ ((K + (j + 1) : ℕ) : ℝ) := by push_cast; linarith
          exact (ContinuousOn.rpow_const continuousOn_id fun u hu ↦ Or.inl
            ((ha_pos.trans_le (Set.uIcc_of_le hab ▸ hu).1).ne')).intervalIntegrable
    have hKy_rpow : (K : ℝ) ^ (1 - 2 * σ) ≤ y ^ (1 - 2 * σ) := by
      rw [show 1 - 2 * σ = -(2 * σ - 1) by ring, Real.rpow_neg hK_pos.le, Real.rpow_neg hy.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hy _) (Real.rpow_le_rpow hy.le hyK.le h2σm1_pos.le)
    rw [hsum_range]
    calc ∑ j ∈ Finset.range L, 1 / (((K + j : ℕ) + 1 : ℝ)) ^ (2 * σ)
        ≤ ∫ u in (K : ℝ)..((K + L : ℕ) : ℝ), u ^ (-2 * σ) :=
          (Finset.sum_le_sum fun j _ ↦ hstep_le j).trans_eq hsum_int
      _ ≤ (K : ℝ) ^ (1 - 2 * σ) / (2 * σ - 1) :=
          integral_rpow_neg_two_mul_le hK_pos (by push_cast; linarith) hσ
      _ ≤ y ^ (1 - 2 * σ) / (2 * σ - 1) :=
          div_le_div_of_nonneg_right hKy_rpow h2σm1_pos.le
  calc 1 / (K : ℝ) ^ (2 * σ) + ∑ m ∈ Finset.Icc (K + 1) M, 1 / (m : ℝ) ^ (2 * σ)
      ≤ y ^ (1 - 2 * σ) + y ^ (1 - 2 * σ) / (2 * σ - 1) := add_le_add htermK htail
    _ = (2 * σ / (2 * σ - 1)) * y ^ (1 - 2 * σ) := by
        have hne : 2 * σ - 1 ≠ 0 := h2σm1_pos.ne'; field_simp [hne]; ring

/-- Upper bound for the $L^2$ torus integral of twisted Euler prime logarithms over
$C(\delta, \mathrm{univ} \setminus S)$: when $y > 0$, $\frac{1}{2} < \sigma \le \mathrm{Re}(s)$,
and $p_i > y$ for all $i \in S$,
$\int_{C(\delta, \mathrm{univ} \setminus S)} \left\|\sum_{i \in S} -\log(1 - e(-\vartheta_i)
p_i^{-s})\right\|^2 \,\mathrm{d}\vartheta \le
\frac{\pi^2}{6} \frac{2\sigma}{2\sigma - 1} \delta^{n - |S|} y^{1 - 2\sigma}$. -/
theorem integral_phaseTorusSet_norm_sum_eulerLog_sq_le {n : ℕ} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {p : Fin n → ℕ}
    (hp : ∀ i, Nat.Prime (p i)) (hinj : Function.Injective p)
    (S : Finset (Fin n)) (θ : Fin n → ℝ) {y σ : ℝ} (hy : 0 < y)
    (hσ : 1 / 2 < σ) {s : ℂ} (hs : σ ≤ s.re) (hp_gt : ∀ i ∈ S, y < (p i : ℝ)) :
    ∫ ϑ in phaseTorusSet δ ((Finset.univ \ S : Finset (Fin n)) : Set (Fin n)) θ,
        ‖∑ i ∈ S, -Complex.log (1 - CircleMethod.stdExp (-ϑ i) / (p i : ℂ) ^ s)‖ ^ 2 ≤
      ((Real.pi ^ 2 / 6) * (2 * σ / (2 * σ - 1))) *
        δ ^ (Finset.univ \ S).card * y ^ (1 - 2 * σ) := by
  rw [integral_phaseTorusSet_norm_sum_eulerLog_sq hδ0 hδ1 hp S θ (hσ.trans_le hs)]
  have h2σ_pos : 0 < 2 * σ := by linarith
  have h2σm1_pos : 0 < 2 * σ - 1 := by linarith
  have hinner_le : ∀ i ∈ S,
      (∑' k : ℕ, 1 / (((k + 1 : ℝ) ^ 2) * ((p i : ℝ) ^ (2 * (k + 1) * s.re)))) ≤
      (Real.pi ^ 2 / 6) * (1 / (p i : ℝ) ^ (2 * σ)) := fun i _ ↦ by
    have hp1 : (1 : ℝ) ≤ (p i : ℝ) := by exact_mod_cast (hp i).one_lt.le
    have hsum_k : Summable (fun k : ℕ ↦ 1 / ((k + 1 : ℝ) ^ 2)) := by
      have hz := hasSum_zeta_two; rw [← hasSum_nat_add_iff' 1] at hz
      simpa [Nat.cast_add, Nat.cast_one] using hz.summable
    have hterm_le : ∀ k : ℕ,
        1 / (((k + 1 : ℝ) ^ 2) * ((p i : ℝ) ^ (2 * (k + 1) * s.re))) ≤
        (1 / (p i : ℝ) ^ (2 * σ)) * (1 / ((k + 1 : ℝ) ^ 2)) := fun k ↦ by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hpow_le : (p i : ℝ) ^ (2 * σ) ≤ (p i : ℝ) ^ (2 * ((k : ℝ) + 1) * s.re) :=
        Real.rpow_le_rpow_of_exponent_le hp1 (by nlinarith)
      calc 1 / (((k + 1 : ℝ) ^ 2) * ((p i : ℝ) ^ (2 * (k + 1) * s.re)))
          ≤ 1 / (((k + 1 : ℝ) ^ 2) * ((p i : ℝ) ^ (2 * σ))) := by gcongr
        _ = (1 / (p i : ℝ) ^ (2 * σ)) * (1 / ((k + 1 : ℝ) ^ 2)) := by
            rw [mul_comm (((k + 1 : ℝ) ^ 2)), one_div_mul_one_div]
    calc ∑' k : ℕ, 1 / (((k + 1 : ℝ) ^ 2) * ((p i : ℝ) ^ (2 * (k + 1) * s.re)))
        ≤ (1 / (p i : ℝ) ^ (2 * σ)) * ∑' k : ℕ, 1 / ((k + 1 : ℝ) ^ 2) :=
          (Summable.tsum_le_tsum hterm_le
            (Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm_le (hsum_k.mul_left _))
            (hsum_k.mul_left _)).trans_eq tsum_mul_left
      _ = (Real.pi ^ 2 / 6) * (1 / (p i : ℝ) ^ (2 * σ)) := by
          rw [tsum_one_div_nat_add_one_sq, mul_comm]
  set K : ℕ := ⌊y⌋₊ + 1
  have hS_img_sub : S.image p ⊆ Finset.Icc K (S.sup p) := by
    intro m hm; obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.mp hm
    rw [Finset.mem_Icc]
    have hfl_lt : ⌊y⌋₊ < p i := (Nat.floor_lt hy.le).mpr (by exact_mod_cast hp_gt i hiS)
    exact ⟨by omega, Finset.le_sup hiS⟩
  have hK_lt : y < (K : ℝ) := by dsimp only [K]; push_cast; exact Nat.lt_floor_add_one y
  have hsum_p : ∑ i ∈ S, 1 / (p i : ℝ) ^ (2 * σ) ≤
      (2 * σ / (2 * σ - 1)) * y ^ (1 - 2 * σ) :=
    calc ∑ i ∈ S, 1 / (p i : ℝ) ^ (2 * σ)
        = ∑ m ∈ S.image p, 1 / (m : ℝ) ^ (2 * σ) :=
          (Finset.sum_image (f := fun m : ℕ ↦ 1 / (m : ℝ) ^ (2 * σ))
            fun _ _ _ _ h ↦ hinj h).symm
      _ ≤ ∑ m ∈ Finset.Icc K (S.sup p), 1 / (m : ℝ) ^ (2 * σ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hS_img_sub fun _ _ _ ↦ by positivity
      _ ≤ (2 * σ / (2 * σ - 1)) * y ^ (1 - 2 * σ) :=
          sum_Icc_one_div_rpow_le (K := K) (M := S.sup p)
            (Nat.succ_le_succ (Nat.zero_le _)) hy hK_lt hσ
  calc δ ^ (Finset.univ \ S).card *
        ∑ i ∈ S, ∑' k : ℕ, 1 / (((k + 1 : ℝ) ^ 2) * ((p i : ℝ) ^ (2 * (k + 1) * s.re)))
      ≤ δ ^ (Finset.univ \ S).card * ((Real.pi ^ 2 / 6) * ∑ i ∈ S, 1 / (p i : ℝ) ^ (2 * σ)) :=
        mul_le_mul_of_nonneg_left
          ((Finset.sum_le_sum hinner_le).trans_eq (Finset.mul_sum _ _ _).symm)
          (pow_nonneg hδ0.le _)
    _ ≤ ((Real.pi ^ 2 / 6) * (2 * σ / (2 * σ - 1))) *
          δ ^ (Finset.univ \ S).card * y ^ (1 - 2 * σ) :=
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hsum_p (by positivity)) (pow_nonneg hδ0.le _)).trans_eq
          (by ring)

end Papers.arxiv_2502_15364
