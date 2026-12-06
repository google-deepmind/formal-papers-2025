module

/-
  Source paper attribution (adapted work):
  Adapted (AI-generated Lean 4 formalization) from: Benjamin Marsh, "The Algorithmic Geometry of
  Decompression Schedules",
  arXiv:2510.17551 (v1), https://arxiv.org/abs/2510.17551.
  Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
  (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
  https://creativecommons.org/licenses/by/4.0/legalcode).
  Modifications: mathematical statements and proofs translated and formalized in Lean 4;
  no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_17551.WorkedQuadrature

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stage Decomposition and Exponential Certificates for the Worked Schedule

Stage-by-stage affine flow and risk decomposition of `workedZeroStops` across its seven max-rate
transits (including the `22.627` m air-to-`EAN50` switch on arc `0` and the `6.627` m
`EAN50`-to-oxygen switch on arc `4`) and six constant-depth holds, together with the cached
order-8 rational exponential Taylor enclosures supporting `WorkedPrefixCerts.lean` and
`WorkedInstanceFrontier.lean`, under standard Lean axioms.

## Main declarations

* `wf_zStop_eq`, `wf_arcTop_eq`, `wf_arcBot_eq`, `wf_transitDur_eq`, `wf_holdInspired_eq`:
  exact stage parameters of `workedZeroStops`.
* `wf_holdFlow_eq_affFlow`, `wf_holdZero_eq`, `wf_holdFlow_step`, `wf_hold_step0`,
    `wf_hold_step1`,
  `wf_holdRisk_eq`, `wf_hold3_mk`, `wf_add_err`: hold-stage reduction and error combinators.
* `wf_transit0_decomp`, `wf_transit_ean50_decomp`, `wf_transit4_decomp`, `wf_transit_ox_decomp`,
  `wfExit2`, `wfExit4`, `wfRiskPref`, `wfRiskMid`, `wfRiskTail`, `wf_dwellRisk_expand`:
  transit-arc and full-schedule decompositions on `workedZeroStops`.
* `wf_ey_0` .. `wf_ey_66`: certified rational enclosures for `exp(-k_i s)` and
  `(1 - exp(-k_i s)) / k_i`.

## Source correspondence

* `main.tex`: Section 8, lines 1711–1828 (`sec:worked-example`).

## Formalization notes

None in this module.
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2510_17551

section StageDecomp

private lemma wf_tissueCoord_val (k p0 : ℝ) (q : ℝ → ℝ) (t : ℝ) :
    tissueCoord k p0 q t =
      Real.exp (-k * t) * p0 + k * ∫ s in (0 : ℝ)..t, Real.exp (-k * (t - s)) * q s := rfl

private lemma wf_a_val (i : Fin 3) :
    workedZeroModel.a i = (![95 / 100, 8 / 10, 65 / 100] : Fin 3 → ℝ) i := rfl

private lemma wf_b_val (i : Fin 3) :
    workedZeroModel.b i = (![6 / 10, 55 / 100, 5 / 10] : Fin 3 → ℝ) i := rfl

private lemma wf_phi_val (i : Fin 3) (s : ℝ) :
    workedZeroModel.phi i s = (![1, 2, 4] : Fin 3 → ℝ) i * s ^ 2 := rfl

private lemma wf_zDotMax_val : workedZeroModel.zDotMax = 9 := rfl

private lemma wf_zStart_val : workedZeroModel.zStart = 30 := rfl

private lemma wf_psi_val (P : EuclideanSpace ℝ (Fin 3)) : workedZeroModel.psi P = 0 := by
  change (if (0 : ℝ) = 0 then (fun _ => (0 : ℝ)) else _) P = 0; simp

private lemma wf_ceiling_val (i : Fin 3) (z : ℝ) :
    workedZeroModel.ceiling i z =
      workedZeroModel.a i + workedZeroModel.b i * (1 + 1 / 10 * z) := rfl

private lemma wf_normOversat_val (i : Fin 3) (z p : ℝ) :
    workedZeroModel.normOversat i z p =
      max 0 ((p - workedZeroModel.ceiling i z) / workedZeroModel.ceiling i z) := rfl

private lemma wf_runningPenalty_val (z : ℝ) (P : EuclideanSpace ℝ (Fin 3)) :
    workedZeroModel.runningPenalty z P =
      ∑ i : Fin 3, workedZeroModel.phi i (workedZeroModel.normOversat i z (P i)) := rfl

private lemma wf_inspiredInert_val (g : WorkedGas) (z : ℝ) :
    workedZeroModel.inspiredInert g z =
      (workedZeroModel.fN2 g + workedZeroModel.fHe g) * (1 + 1 / 10 * z - 627 / 10000) := rfl

private lemma wf_fInert_air :
    workedZeroModel.fN2 .air + workedZeroModel.fHe .air = 79 / 100 := by
  change (79 / 100 : ℝ) + 0 = 79 / 100; norm_num

private lemma wf_fInert_ean50 :
    workedZeroModel.fN2 .ean50 + workedZeroModel.fHe .ean50 = 1 / 2 := by
  change (50 / 100 : ℝ) + 0 = 1 / 2; norm_num

private lemma wf_fInert_oxygen :
    workedZeroModel.fN2 .oxygen + workedZeroModel.fHe .oxygen = 0 := by
  change (0 : ℝ) + 0 = 0; norm_num

private lemma wf_tissueCoord_aff {k p0 q0 β s : ℝ} (hk : 0 < k) (hs : 0 ≤ s) {q : ℝ → ℝ}
    (hq_eq : ∀ u ∈ Set.Ioo 0 s, q u = q0 + β * u) :
    tissueCoord k p0 q s = wfAffFlow k p0 q0 β s := by
  rw [wf_tissueCoord_val, wfAffFlow_def]
  have he_c : Continuous fun u => Real.exp (-k * (s - u)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
  have hcongr : ∫ u in (0 : ℝ)..s, Real.exp (-k * (s - u)) * q u =
      ∫ u in (0 : ℝ)..s, Real.exp (-k * (s - u)) * (q0 + β * u) := by
    refine intervalIntegral.integral_congr_ae ?_
    have h0 : ∀ᵐ u : ℝ, u ≠ 0 := by simp [ae_iff, measure_singleton]
    have hs' : ∀ᵐ u : ℝ, u ≠ s := by simp [ae_iff, measure_singleton]
    filter_upwards [h0, hs'] with u _ hus hm
    rw [Set.uIoc_of_le hs] at hm
    rw [hq_eq u ⟨hm.1, lt_of_le_of_ne hm.2 hus⟩]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun u => Real.exp (-k * (s - u)) * ((q0 + β * u) / k - β / k ^ 2))
    (f' := fun u => Real.exp (-k * (s - u)) * (q0 + β * u)) (a := 0) (b := s)
    (fun u _ => by
      have hd1 : HasDerivAt (fun x => Real.exp (-k * (s - x)))
          (k * Real.exp (-k * (s - u))) u := by
        have hl : HasDerivAt (fun x => -k * (s - x)) k u := by
          simpa only [Pi.sub_apply, id_eq] using
            (((hasDerivAt_const u s).sub (hasDerivAt_id' u)).const_mul (-k)).congr_deriv (by ring)
        simpa [mul_comm] using hl.exp
      have hd2 : HasDerivAt (fun x => (q0 + β * x) / k - β / k ^ 2) (β / k) u := by
        exact ((((hasDerivAt_id' u).const_mul β).const_add q0).div_const k
          |>.sub_const (β / k ^ 2)).congr_deriv (by ring)
      exact (hd1.mul hd2).congr_deriv (by field_simp [hk.ne']; ring))
    ((he_c.mul (continuous_const.add (continuous_const.mul continuous_id))).intervalIntegrable 0
        s)
  rw [hcongr, hftc]; simp only [sub_self, mul_zero, Real.exp_zero, one_mul, add_zero, sub_zero]
  field_simp [hk.ne']; ring

private lemma wf_tissueCoord_split {k p0 a u : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u) {q : ℝ → ℝ}
    (hq_int : IntervalIntegrable q volume 0 (a + u)) :
    tissueCoord k p0 q (a + u) =
      tissueCoord k (tissueCoord k p0 q a) (fun v => q (a + v)) u := by
  have he_c : Continuous fun x => Real.exp (k * x) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hint_prod : IntervalIntegrable (fun x => Real.exp (k * x) * q x) volume 0 (a + u) :=
    hq_int.continuousOn_mul he_c.continuousOn
  have hsub1 : Set.uIcc 0 a ⊆ Set.uIcc 0 (a + u) := by
    rw [Set.uIcc_of_le ha, Set.uIcc_of_le (add_nonneg ha hu)]
    exact Set.Icc_subset_Icc_right (le_add_of_nonneg_right hu)
  have hsub2 : Set.uIcc a (a + u) ⊆ Set.uIcc 0 (a + u) := by
    rw [Set.uIcc_of_le (le_add_of_nonneg_right hu), Set.uIcc_of_le (add_nonneg ha hu)]
    exact Set.Icc_subset_Icc_left ha
  rw [tissueCoord_eq_exp_mul, tissueCoord_eq_exp_mul, tissueCoord_eq_exp_mul,
    ← intervalIntegral.integral_add_adjacent_intervals (hint_prod.mono_set hsub1)
      (hint_prod.mono_set hsub2)]
  have hshift : ∫ x in a..(a + u), Real.exp (k * x) * q x =
      Real.exp (k * a) * ∫ v in (0 : ℝ)..u, Real.exp (k * v) * q (a + v) := by
    have hcomp := (intervalIntegral.integral_comp_add_right
      (fun x => Real.exp (k * x) * q x) a (a := 0) (b := u)).symm
    rw [zero_add, add_comm u a] at hcomp
    rw [hcomp, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun v _ => ?_
    rw [show v + a = a + v by ring, mul_add k a v, Real.exp_add]; ring
  rw [hshift, show -k * (a + u) = -k * u + -k * a by ring, Real.exp_add]
  have hcancel : Real.exp (-k * a) * Real.exp (k * a) = 1 := by
    rw [← Real.exp_add]; simp
  linear_combination (k * ∫ v in (0 : ℝ)..u, Real.exp (k * v) * q (a + v)) *
    Real.exp (-k * u) * hcancel

private lemma wf_runningPenalty_eq (z : ℝ) (P : EuclideanSpace ℝ (Fin 3)) :
    workedZeroModel.runningPenalty z P = ∑ i : Fin 3, (wfCQ i : ℝ) *
      (max 0 ((P i - ((wfAQ i : ℝ) + (wfBQ i : ℝ) * (1 + z / 10))) /
        ((wfAQ i : ℝ) + (wfBQ i : ℝ) * (1 + z / 10)))) ^ 2 := by
  rw [wf_runningPenalty_val]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hz : (1 : ℝ) + 1 / 10 * z = 1 + z / 10 := by ring
  rw [wf_phi_val, wf_normOversat_val, wf_ceiling_val, hz, wf_a_val, wf_b_val]
  fin_cases i <;> norm_num [wfCQ_def, wfAQ_def, wfBQ_def]

/-- Exact stop depths `(18, 15, 12, 9, 6, 3)` of `workedZeroStops`. -/
theorem wf_zStop_eq (j : Fin 6) :
    workedZeroStops.zStop j = ((![18, 15, 12, 9, 6, 3] : Fin 6 → ℚ) j : ℝ) := by
  rw [workedZeroStops_def, workedFixedStops_zStop, workedStopDepths_def]
  fin_cases j <;> norm_num

/-- Exact arc top depths `(30, 18, 15, 12, 9, 6, 3)` of `workedZeroStops`. -/
theorem wf_arcTop_eq (r : Fin 7) :
    workedZeroStops.arcTop r = ((![30, 18, 15, 12, 9, 6, 3] : Fin 7 → ℚ) r : ℝ) := by
  rw [FixedStopSequence.arcTop_def, wf_zStart_val, stageTop_def]
  fin_cases r <;>
    (dsimp
     try rw [wf_zStop_eq]
     norm_num)

/-- Exact arc bottom depths `(18, 15, 12, 9, 6, 3, 0)` of `workedZeroStops`. -/
theorem wf_arcBot_eq (r : Fin 7) :
    workedZeroStops.arcBot r = ((![18, 15, 12, 9, 6, 3, 0] : Fin 7 → ℚ) r : ℝ) := by
  rw [FixedStopSequence.arcBot_def, stageBot_def]
  fin_cases r <;>
    (dsimp
     try rw [wf_zStop_eq]
     norm_num)

/-- Exact transit durations `(4/3, 1/3, 1/3, 1/3, 1/3, 1/3, 1/3)` of `workedZeroStops`. -/
theorem wf_transitDur_eq (r : Fin 7) :
    workedZeroStops.transitDur r =
      ((![4 / 3, 1 / 3, 1 / 3, 1 / 3, 1 / 3, 1 / 3, 1 / 3] : Fin 7 → ℚ) r : ℝ) := by
  rw [FixedStopSequence.transitDur_def, wf_arcTop_eq, wf_arcBot_eq, wf_zDotMax_val]
  fin_cases r <;> norm_num

/-- Exact constant inspired inert pressure at stop `j` of `workedZeroStops`. -/
theorem wf_holdInspired_eq (j : Fin 6) :
    workedZeroStops.holdInspired j =
      ((if j.1 < 4 then (1 / 2 : ℚ) * (1 + (![18, 15, 12, 9, 6, 3] : Fin 6 → ℚ) j / 10 -
        627 / 10000) else 0 : ℚ) : ℝ) := by
  rw [FixedStopSequence.holdInspired_def, wf_inspiredInert_val, wf_zStop_eq,
    workedZeroStops_def, workedFixedStops_gStop]
  fin_cases j <;> (dsimp; norm_num)

/-- Relation between `holdFlow` and `wfAffFlow` with `β = 0`. -/
theorem wf_holdFlow_eq_affFlow (j : Fin 6) (s : ℝ) (P : EuclideanSpace ℝ (Fin 3)) (i : Fin 3)
    (qs : ℚ) (hqs : workedZeroStops.holdInspired j = (qs : ℝ)) :
    workedZeroStops.holdFlow j s P i = wfAffFlow (wfK i) (P i) (qs : ℝ) 0 s := by
  rw [FixedStopSequence.holdFlow_apply, hqs, wfAffFlow_def, wfK_def]; ring

/-- Zero-duration hold identity on `workedZeroStops`. -/
theorem wf_holdZero_eq (j : Fin 6) (P : EuclideanSpace ℝ (Fin 3)) :
    workedZeroStops.holdFlow j 0 P = P ∧ workedZeroStops.holdRisk j 0 P = 0 := by
  refine ⟨by apply PiLp.ext; intro i; rw [FixedStopSequence.holdFlow_apply]; simp,
    by rw [FixedStopSequence.holdRisk_def, intervalIntegral.integral_same]⟩

/-- Unit-step semigroup update for `holdFlow`. -/
theorem wf_holdFlow_step (j : Fin 6) (n : ℝ) (P : EuclideanSpace ℝ (Fin 3)) (i : Fin 3)
    (qs : ℚ) (hqs : workedZeroStops.holdInspired j = (qs : ℝ)) :
    workedZeroStops.holdFlow j (n + 1) P i =
      wfAffFlow (wfK i) (workedZeroStops.holdFlow j n P i) (qs : ℝ) 0 1 := by
  rw [FixedStopSequence.holdFlow_apply, FixedStopSequence.holdFlow_apply, hqs,
    wfAffFlow_def, wfK_def,
    show -workedZeroModel.rateConst i * (n + 1) =
      -workedZeroModel.rateConst i * n + -workedZeroModel.rateConst i * 1 by ring, Real.exp_add]
  ring

/-- Initial hold-step enclosure at `k = 0`. -/
theorem wf_hold_step0 (j : Fin 6) (P : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) {pm pe : ℚ}
    (hP : |P i - (pm : ℝ)| ≤ (pe : ℝ)) :
    |workedZeroStops.holdFlow j ((0 : ℚ) : ℝ) P i - (pm : ℝ)| ≤ (pe : ℝ) := by
  rw [Rat.cast_zero, (wf_holdZero_eq j P).1]; exact hP

/-- Unit-step hold enclosure propagation from `k` to `k1 = k + 1`. -/
theorem wf_hold_step1 (j : Fin 6) (k k1 : ℚ) (P : EuclideanSpace ℝ (Fin 3)) (i : Fin 3)
    {qs p_cur e_cur e0 de0 y0 dy0 pn en : ℚ}
    (hqs : workedZeroStops.holdInspired j = (qs : ℝ))
    (hs : |workedZeroStops.holdFlow j (k : ℝ) P i - (p_cur : ℝ)| ≤ (e_cur : ℝ))
    (hey : wfEY i 1 e0 de0 y0 dy0)
    (h : k1 = k + 1 ∧ |(qs + 0 * 1 + (p_cur - qs) * e0 - 0 * y0) - pn| + e_cur +
      |p_cur - qs| * de0 + |0| * dy0 ≤ en) :
    |workedZeroStops.holdFlow j (k1 : ℝ) P i - (pn : ℝ)| ≤ (en : ℝ) := by
  rw [h.1, Rat.cast_add, Rat.cast_one, wf_holdFlow_step j (k : ℝ) P i qs hqs, ← Rat.cast_one,
    ← Rat.cast_zero]
  exact wf_step_mk i hs hey h.2

private lemma wfAbsEval_q_nonneg (p : List ℚ) {h : ℚ} (hh : 0 ≤ h) : 0 ≤ wfAbsEval p h := by
  induction p with
  | nil => simp
  | cons a as ih =>
    simp only [wfAbsEval_cons]
    exact add_nonneg (abs_nonneg a) (mul_nonneg hh ih)

/-- Pre-factored rational polynomial quadrature certificate combinator avoiding
    `let`-duplication. -/
theorem wf_quadCert_mk (i : Fin 3) (p_m p_e q0 β M0 μ a b e0 de0 y0 dy0 c_exp c_one : ℚ)
    (D_round S_poly Q_poly P_prim : List ℚ) (I_mid I_err dD_ub dS_ub : ℚ)
    (h1 : 0 ≤ a ∧ a ≤ b ∧ 0 ≤ μ ∧ 0 < M0 - μ * b ∧
      (wfK0 i + wfDk i) * ((b - a) / 2) ≤ 1 / 2 ∧ 0 ≤ p_e ∧ 0 ≤ de0 ∧ 0 ≤ dy0)
    (hQ : wfScale (wfCQ i) (wfMul S_poly S_poly) = Q_poly)
    (hP : wfPrimAux 1 Q_poly = P_prim)
    (hdD : |β| * dy0 +
      2 * (p_e + |p_m - q0| * de0 + |(p_m - q0) * e0 - c_exp|) +
      |c_exp| * wfErrExp (wfK0 i) (wfDk i) ((b - a) / 2) 7 +
      2 * ((b - a) / 2) * (|β| * de0 + |-β * e0 - c_one|) +
      |c_one| * wfErrOneSub (wfK0 i) (wfDk i) ((b - a) / 2) 7 +
      wfAbsEval (wfSub
        (wfAdd (wfAdd [q0 - M0 + (β + μ) * ((a + b) / 2) - β * y0, β + μ]
          (wfScale c_exp (wfExpTaylor (-wfK0 i) 7)))
          (wfScale c_one (wfOneSubExpDiv (wfK0 i) 7))) D_round) ((b - a) / 2) ≤ dD_ub)
    (hdS : (dD_ub + wfAbsEval (wfSub D_round (wfMul [M0 - μ * ((a + b) / 2), -μ] S_poly))
      ((b - a) / 2)) / (M0 - μ * b) ≤ dS_ub)
    (hI : |((b - a) / 2) * wfEvalQ P_prim ((b - a) / 2) -
        (-((b - a) / 2)) * wfEvalQ P_prim (-((b - a) / 2)) - I_mid| +
      2 * ((b - a) / 2) * wfCQ i * dS_ub *
        (2 * wfAbsEval S_poly ((b - a) / 2) + dS_ub) ≤ I_err) :
    wfQuadCert i p_m p_e q0 β M0 μ a b e0 de0 y0 dy0 c_exp c_one D_round S_poly I_mid I_err := by
  rw [wfQuadCert_def]
  refine ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, ?_⟩
  dsimp only
  have hhw : 0 ≤ (b - a) / 2 := by linarith [h1.2.1]
  have hm_pos : 0 < M0 - μ * b := h1.2.2.2.1
  have hk0_nn : 0 ≤ wfK0 i := by fin_cases i <;> norm_num [wfK0_def]
  have hdk_nn : 0 ≤ wfDk i := by fin_cases i <;> norm_num [wfDk_def]
  have hc_nn : 0 ≤ wfCQ i := by fin_cases i <;> norm_num [wfCQ_def]
  have he_nn : 0 ≤ wfErrExp (wfK0 i) (wfDk i) ((b - a) / 2) 7 := by
    rw [wfErrExp_def]; positivity
  have hy_nn : 0 ≤ wfErrOneSub (wfK0 i) (wfDk i) ((b - a) / 2) 7 := by
    rw [wfErrOneSub_def]; positivity
  set D_poly := wfAdd (wfAdd [q0 - M0 + (β + μ) * ((a + b) / 2) - β * y0, β + μ]
    (wfScale c_exp (wfExpTaylor (-wfK0 i) 7))) (wfScale c_one (wfOneSubExpDiv (wfK0 i) 7))
  set dD := |β| * dy0 + 2 * (p_e + |p_m - q0| * de0 + |(p_m - q0) * e0 - c_exp|) +
    |c_exp| * wfErrExp (wfK0 i) (wfDk i) ((b - a) / 2) 7 +
    2 * ((b - a) / 2) * (|β| * de0 + |-β * e0 - c_one|) +
    |c_one| * wfErrOneSub (wfK0 i) (wfDk i) ((b - a) / 2) 7 +
    wfAbsEval (wfSub D_poly D_round) ((b - a) / 2)
  set resS := wfAbsEval (wfSub D_round (wfMul [M0 - μ * ((a + b) / 2), -μ] S_poly)) ((b - a) / 2)
  set dS := (dD + resS) / (M0 - μ * b)
  have habsD : 0 ≤ wfAbsEval (wfSub D_poly D_round) ((b - a) / 2) := wfAbsEval_q_nonneg _ hhw
  have habsR : 0 ≤ resS := wfAbsEval_q_nonneg _ hhw
  have habsS : 0 ≤ wfAbsEval S_poly ((b - a) / 2) := wfAbsEval_q_nonneg _ hhw
  have hpe : 0 ≤ p_e := h1.2.2.2.2.2.1
  have hde0 : 0 ≤ de0 := h1.2.2.2.2.2.2.1
  have hdy0 : 0 ≤ dy0 := h1.2.2.2.2.2.2.2
  have hdD_nn : 0 ≤ dD := by dsimp only [dD]; positivity
  have hdS_nn : 0 ≤ dS := div_nonneg (add_nonneg hdD_nn habsR) hm_pos.le
  have hdS_le : dS ≤ dS_ub :=
    (div_le_div_of_nonneg_right (by linarith [hdD] : dD + resS ≤ dD_ub + resS) hm_pos.le).trans
        hdS
  have hprod : dS * (2 * wfAbsEval S_poly ((b - a) / 2) + dS) ≤
      dS_ub * (2 * wfAbsEval S_poly ((b - a) / 2) + dS_ub) :=
    mul_le_mul hdS_le (by linarith) (by linarith) (hdS_nn.trans hdS_le)
  have hterm : 2 * ((b - a) / 2) * wfCQ i * dS * (2 * wfAbsEval S_poly ((b - a) / 2) + dS) ≤
      2 * ((b - a) / 2) * wfCQ i * dS_ub * (2 * wfAbsEval S_poly ((b - a) / 2) + dS_ub) := by
    rw [mul_assoc (2 * ((b - a) / 2) * wfCQ i), mul_assoc (2 * ((b - a) / 2) * wfCQ i)]
    exact mul_le_mul_of_nonneg_left hprod (by positivity)
  rw [hQ, wfIntSymm_def, hP]
  linarith

/-- Fast strictly-active transit-piece certificate wrapper. -/
theorem wf_trans_allpos_fast {p : ℝ} {p_m p_e q0 β M0 μ L t0 e0 de0 y0 dy0 : ℚ} (i : Fin 3)
    (hp : |p - (p_m : ℝ)| ≤ (p_e : ℝ)) (hey : wfEY i t0 e0 de0 y0 dy0)
    (c_exp c_one : ℚ) (D_round S_poly Q_poly P_prim : List ℚ) (dD_ub dS_ub : ℚ)
    {I_mid I_err : ℚ}
    (ht0 : (0 + L) / 2 = t0)
    (hm : M0 ≤ p_m - p_e ∧ wfMonoCert i p_m p_e q0 β μ L)
    (h1 : 0 ≤ (0 : ℚ) ∧ (0 : ℚ) ≤ L ∧ 0 ≤ μ ∧ 0 < M0 - μ * L ∧
      (wfK0 i + wfDk i) * ((L - 0) / 2) ≤ 1 / 2 ∧ 0 ≤ p_e ∧ 0 ≤ de0 ∧ 0 ≤ dy0)
    (hQ : wfScale (wfCQ i) (wfMul S_poly S_poly) = Q_poly)
    (hP : wfPrimAux 1 Q_poly = P_prim)
    (hdD : |β| * dy0 +
      2 * (p_e + |p_m - q0| * de0 + |(p_m - q0) * e0 - c_exp|) +
      |c_exp| * wfErrExp (wfK0 i) (wfDk i) ((L - 0) / 2) 7 +
      2 * ((L - 0) / 2) * (|β| * de0 + |-β * e0 - c_one|) +
      |c_one| * wfErrOneSub (wfK0 i) (wfDk i) ((L - 0) / 2) 7 +
      wfAbsEval (wfSub
        (wfAdd (wfAdd [q0 - M0 + (β + μ) * ((0 + L) / 2) - β * y0, β + μ]
          (wfScale c_exp (wfExpTaylor (-wfK0 i) 7)))
          (wfScale c_one (wfOneSubExpDiv (wfK0 i) 7))) D_round) ((L - 0) / 2) ≤ dD_ub)
    (hdSI : (dD_ub + wfAbsEval (wfSub D_round (wfMul [M0 - μ * ((0 + L) / 2), -μ] S_poly))
      ((L - 0) / 2)) / (M0 - μ * L) ≤ dS_ub ∧
      |((L - 0) / 2) * wfEvalQ P_prim ((L - 0) / 2) -
        (-((L - 0) / 2)) * wfEvalQ P_prim (-((L - 0) / 2)) - I_mid| +
      2 * ((L - 0) / 2) * wfCQ i * dS_ub *
        (2 * wfAbsEval S_poly ((L - 0) / 2) + dS_ub) ≤ I_err) :
    |wfPieceRisk (wfCQ i : ℝ) (wfK i) p (q0 : ℝ) (β : ℝ) (M0 : ℝ) (μ : ℝ) (L : ℝ) -
      (I_mid : ℝ)| ≤ (I_err : ℝ) :=
  wf_trans_allpos i hp (ht0.symm ▸ hey) c_exp c_one D_round S_poly
    ⟨hm.1, hm.2, wf_quadCert_mk i p_m p_e q0 β M0 μ 0 L e0 de0 y0 dy0 c_exp c_one
      D_round S_poly Q_poly P_prim I_mid I_err dD_ub dS_ub h1 hQ hP hdD hdSI.1 hdSI.2⟩

/-- Fast crossing transit-piece certificate wrapper. -/
theorem wf_trans_cross_fast {p : ℝ}
    {p_m p_e q0 β M0 μ L r_lo vlo elo r_hi vhi ehi t0 e0 de0 y0 dy0 : ℚ}
    (i : Fin 3) (hp : |p - (p_m : ℝ)| ≤ (p_e : ℝ))
    (hlo : |wfAffFlow (wfK i) p (q0 : ℝ) (β : ℝ) (r_lo : ℝ) - (vlo : ℝ)| ≤ (elo : ℝ))
    (hhi : |wfAffFlow (wfK i) p (q0 : ℝ) (β : ℝ) (r_hi : ℝ) - (vhi : ℝ)| ≤ (ehi : ℝ))
    (hey : wfEY i t0 e0 de0 y0 dy0)
    (c_exp c_one : ℚ) (D_round S_poly Q_poly P_prim : List ℚ)
    (I_err_act dD_ub dS_ub : ℚ) {I_mid I_err : ℚ}
    (ht0 : (r_hi + L) / 2 = t0)
    (hm : 0 ≤ r_lo ∧ r_lo ≤ r_hi ∧ r_hi ≤ L ∧
      vlo + elo ≤ M0 - μ * r_lo ∧ M0 - μ * r_hi ≤ vhi - ehi ∧
      wfMonoCert i p_m p_e q0 β μ L ∧
      I_err_act + wfCQ i * (r_hi - r_lo) *
        (((vhi + ehi) - (M0 - μ * r_hi)) / (M0 - μ * r_hi)) ^ 2 ≤ I_err)
    (h1 : 0 ≤ r_hi ∧ r_hi ≤ L ∧ 0 ≤ μ ∧ 0 < M0 - μ * L ∧
      (wfK0 i + wfDk i) * ((L - r_hi) / 2) ≤ 1 / 2 ∧ 0 ≤ p_e ∧ 0 ≤ de0 ∧ 0 ≤ dy0)
    (hQ : wfScale (wfCQ i) (wfMul S_poly S_poly) = Q_poly)
    (hP : wfPrimAux 1 Q_poly = P_prim)
    (hdD : |β| * dy0 +
      2 * (p_e + |p_m - q0| * de0 + |(p_m - q0) * e0 - c_exp|) +
      |c_exp| * wfErrExp (wfK0 i) (wfDk i) ((L - r_hi) / 2) 7 +
      2 * ((L - r_hi) / 2) * (|β| * de0 + |-β * e0 - c_one|) +
      |c_one| * wfErrOneSub (wfK0 i) (wfDk i) ((L - r_hi) / 2) 7 +
      wfAbsEval (wfSub
        (wfAdd (wfAdd [q0 - M0 + (β + μ) * ((r_hi + L) / 2) - β * y0, β + μ]
          (wfScale c_exp (wfExpTaylor (-wfK0 i) 7)))
          (wfScale c_one (wfOneSubExpDiv (wfK0 i) 7))) D_round) ((L - r_hi) / 2) ≤ dD_ub)
    (hdSI : (dD_ub + wfAbsEval (wfSub D_round (wfMul [M0 - μ * ((r_hi + L) / 2), -μ] S_poly))
      ((L - r_hi) / 2)) / (M0 - μ * L) ≤ dS_ub ∧
      |((L - r_hi) / 2) * wfEvalQ P_prim ((L - r_hi) / 2) -
        (-((L - r_hi) / 2)) * wfEvalQ P_prim (-((L - r_hi) / 2)) - I_mid| +
      2 * ((L - r_hi) / 2) * wfCQ i * dS_ub *
        (2 * wfAbsEval S_poly ((L - r_hi) / 2) + dS_ub) ≤ I_err_act) :
    |wfPieceRisk (wfCQ i : ℝ) (wfK i) p (q0 : ℝ) (β : ℝ) (M0 : ℝ) (μ : ℝ) (L : ℝ) -
      (I_mid : ℝ)| ≤ (I_err : ℝ) :=
  wf_trans_cross i hp hlo hhi (ht0.symm ▸ hey) c_exp c_one D_round S_poly I_err_act
    ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2,
      wf_quadCert_mk i p_m p_e q0 β M0 μ r_hi L e0 de0 y0 dy0 c_exp c_one
        D_round S_poly Q_poly P_prim I_mid I_err_act dD_ub dS_ub h1 hQ hP hdD hdSI.1 hdSI.2⟩

/-- Fast strictly-active hold-piece certificate wrapper. -/
theorem wf_hold_allpos_fast {p : ℝ} {p_m p_e q0 M0 L p_end e_end t0 e0 de0 y0 dy0 : ℚ} (i : Fin 3)
    (hp : |p - (p_m : ℝ)| ≤ (p_e : ℝ))
    (hend : |wfAffFlow (wfK i) p (q0 : ℝ) 0 (L : ℝ) - (p_end : ℝ)| ≤ (e_end : ℝ))
    (hey : wfEY i t0 e0 de0 y0 dy0)
    (c_exp : ℚ) (D_round S_poly Q_poly P_prim : List ℚ) (dD_ub dS_ub : ℚ) {I_mid I_err : ℚ}
    (ht0 : (0 + L) / 2 = t0)
    (hm : q0 ≤ p_m - p_e ∧ M0 ≤ p_end - e_end)
    (h1 : 0 ≤ (0 : ℚ) ∧ (0 : ℚ) ≤ L ∧ 0 ≤ (0 : ℚ) ∧ 0 < M0 - 0 * L ∧
      (wfK0 i + wfDk i) * ((L - 0) / 2) ≤ 1 / 2 ∧ 0 ≤ p_e ∧ 0 ≤ de0 ∧ 0 ≤ dy0)
    (hQ : wfScale (wfCQ i) (wfMul S_poly S_poly) = Q_poly)
    (hP : wfPrimAux 1 Q_poly = P_prim)
    (hdD : |(0 : ℚ)| * dy0 +
      2 * (p_e + |p_m - q0| * de0 + |(p_m - q0) * e0 - c_exp|) +
      |c_exp| * wfErrExp (wfK0 i) (wfDk i) ((L - 0) / 2) 7 +
      2 * ((L - 0) / 2) * (|(0 : ℚ)| * de0 + |-(0 : ℚ) * e0 - 0|) +
      |(0 : ℚ)| * wfErrOneSub (wfK0 i) (wfDk i) ((L - 0) / 2) 7 +
      wfAbsEval (wfSub
        (wfAdd (wfAdd [q0 - M0 + (0 + 0) * ((0 + L) / 2) - 0 * y0, 0 + 0]
          (wfScale c_exp (wfExpTaylor (-wfK0 i) 7)))
          (wfScale 0 (wfOneSubExpDiv (wfK0 i) 7))) D_round) ((L - 0) / 2) ≤ dD_ub)
    (hdSI : (dD_ub + wfAbsEval (wfSub D_round (wfMul [M0 - 0 * ((0 + L) / 2), -(0 : ℚ)] S_poly))
      ((L - 0) / 2)) / (M0 - 0 * L) ≤ dS_ub ∧
      |((L - 0) / 2) * wfEvalQ P_prim ((L - 0) / 2) -
        (-((L - 0) / 2)) * wfEvalQ P_prim (-((L - 0) / 2)) - I_mid| +
      2 * ((L - 0) / 2) * wfCQ i * dS_ub *
        (2 * wfAbsEval S_poly ((L - 0) / 2) + dS_ub) ≤ I_err) :
    |wfPieceRisk (wfCQ i : ℝ) (wfK i) p (q0 : ℝ) 0 (M0 : ℝ) 0 (L : ℝ) -
      (I_mid : ℝ)| ≤ (I_err : ℝ) :=
  wf_hold_allpos i hp hend (ht0.symm ▸ hey) c_exp D_round S_poly
    ⟨hm.1, hm.2, wf_quadCert_mk i p_m p_e q0 0 M0 0 0 L e0 de0 y0 dy0 c_exp 0
      D_round S_poly Q_poly P_prim I_mid I_err dD_ub dS_ub h1 hQ hP hdD hdSI.1 hdSI.2⟩

/-- Fast crossing hold-piece certificate wrapper. -/
theorem wf_hold_cross_fast {p : ℝ}
    {p_m p_e q0 M0 L r_lo vlo elo r_hi vhi ehi t0 e0 de0 y0 dy0 : ℚ}
    (i : Fin 3) (hp : |p - (p_m : ℝ)| ≤ (p_e : ℝ))
    (hlo : |wfAffFlow (wfK i) p (q0 : ℝ) 0 (r_lo : ℝ) - (vlo : ℝ)| ≤ (elo : ℝ))
    (hhi : |wfAffFlow (wfK i) p (q0 : ℝ) 0 (r_hi : ℝ) - (vhi : ℝ)| ≤ (ehi : ℝ))
    (hey : wfEY i t0 e0 de0 y0 dy0)
    (c_exp : ℚ) (D_round S_poly Q_poly P_prim : List ℚ)
    (I_err_act dD_ub dS_ub : ℚ) {I_mid I_err : ℚ}
    (ht0 : (0 + r_lo) / 2 = t0)
    (hm : q0 ≤ p_m - p_e ∧ 0 ≤ r_lo ∧ r_lo ≤ r_hi ∧ r_hi ≤ L ∧
      M0 ≤ vlo - elo ∧ vhi + ehi ≤ M0 ∧
      I_err_act + wfCQ i * (r_hi - r_lo) * (((vlo + elo) - M0) / M0) ^ 2 ≤ I_err)
    (h1 : 0 ≤ (0 : ℚ) ∧ (0 : ℚ) ≤ r_lo ∧ 0 ≤ (0 : ℚ) ∧ 0 < M0 - 0 * r_lo ∧
      (wfK0 i + wfDk i) * ((r_lo - 0) / 2) ≤ 1 / 2 ∧ 0 ≤ p_e ∧ 0 ≤ de0 ∧ 0 ≤ dy0)
    (hQ : wfScale (wfCQ i) (wfMul S_poly S_poly) = Q_poly)
    (hP : wfPrimAux 1 Q_poly = P_prim)
    (hdD : |(0 : ℚ)| * dy0 +
      2 * (p_e + |p_m - q0| * de0 + |(p_m - q0) * e0 - c_exp|) +
      |c_exp| * wfErrExp (wfK0 i) (wfDk i) ((r_lo - 0) / 2) 7 +
      2 * ((r_lo - 0) / 2) * (|(0 : ℚ)| * de0 + |-(0 : ℚ) * e0 - 0|) +
      |(0 : ℚ)| * wfErrOneSub (wfK0 i) (wfDk i) ((r_lo - 0) / 2) 7 +
      wfAbsEval (wfSub
        (wfAdd (wfAdd [q0 - M0 + (0 + 0) * ((0 + r_lo) / 2) - 0 * y0, 0 + 0]
          (wfScale c_exp (wfExpTaylor (-wfK0 i) 7)))
          (wfScale 0 (wfOneSubExpDiv (wfK0 i) 7))) D_round) ((r_lo - 0) / 2) ≤ dD_ub)
    (hdSI : (dD_ub + wfAbsEval (wfSub D_round (wfMul [M0 - 0 * ((0 + r_lo) / 2),
        -(0 : ℚ)] S_poly))
      ((r_lo - 0) / 2)) / (M0 - 0 * r_lo) ≤ dS_ub ∧
      |((r_lo - 0) / 2) * wfEvalQ P_prim ((r_lo - 0) / 2) -
        (-((r_lo - 0) / 2)) * wfEvalQ P_prim (-((r_lo - 0) / 2)) - I_mid| +
      2 * ((r_lo - 0) / 2) * wfCQ i * dS_ub *
        (2 * wfAbsEval S_poly ((r_lo - 0) / 2) + dS_ub) ≤ I_err_act) :
    |wfPieceRisk (wfCQ i : ℝ) (wfK i) p (q0 : ℝ) 0 (M0 : ℝ) 0 (L : ℝ) -
      (I_mid : ℝ)| ≤ (I_err : ℝ) :=
  wf_hold_cross i hp hlo hhi (ht0.symm ▸ hey) c_exp D_round S_poly I_err_act
    ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2,
      wf_quadCert_mk i p_m p_e q0 0 M0 0 0 r_lo e0 de0 y0 dy0 c_exp 0
        D_round S_poly Q_poly P_prim I_mid I_err_act dD_ub dS_ub h1 hQ hP hdD hdSI.1 hdSI.2⟩

/-- Reduction of `holdRisk` to the sum of 3 `wfPieceRisk` terms. -/
theorem wf_holdRisk_eq (j : Fin 6) (d : ℝ) (P : EuclideanSpace ℝ (Fin 3))
    (qs zj : ℚ) (hqs : workedZeroStops.holdInspired j = (qs : ℝ))
    (hzj : workedZeroStops.zStop j = (zj : ℝ)) :
    workedZeroStops.holdRisk j d P = ∑ i : Fin 3,
      wfPieceRisk (wfCQ i : ℝ) (wfK i) (P i) (qs : ℝ) 0
        ((wfAQ i : ℝ) + (wfBQ i : ℝ) * (1 + (zj : ℝ) / 10)) 0 d := by
  rw [FixedStopSequence.holdRisk_def, hzj]
  have hc_term : ∀ i : Fin 3, Continuous fun s => (wfCQ i : ℝ) *
      (max 0 ((wfAffFlow (wfK i) (P i) (qs : ℝ) 0 s -
        ((wfAQ i : ℝ) + (wfBQ i : ℝ) * (1 + (zj : ℝ) / 10))) /
        ((wfAQ i : ℝ) + (wfBQ i : ℝ) * (1 + (zj : ℝ) / 10)))) ^ 2 := fun i => by
    have hAf : Continuous fun s => wfAffFlow (wfK i) (P i) (qs : ℝ) 0 s := by
      simp_rw [wfAffFlow_def]; fun_prop
    exact continuous_const.mul
      (((continuous_const.max ((hAf.sub continuous_const).div_const _))).pow 2)
  have hcongr : ∀ s, workedZeroModel.runningPenalty (zj : ℝ) (workedZeroStops.holdFlow j s P) =
      ∑ i : Fin 3, (wfCQ i : ℝ) * (max 0 ((wfAffFlow (wfK i) (P i) (qs : ℝ) 0 s -
        ((wfAQ i : ℝ) + (wfBQ i : ℝ) * (1 + (zj : ℝ) / 10))) /
        ((wfAQ i : ℝ) + (wfBQ i : ℝ) * (1 + (zj : ℝ) / 10)))) ^ 2 := fun s => by
    rw [wf_runningPenalty_eq]
    exact Finset.sum_congr rfl fun i _ => by rw [wf_holdFlow_eq_affFlow j s P i qs hqs]
  simp_rw [hcongr]
  rw [intervalIntegral.integral_finsetSum fun i _ => (hc_term i).intervalIntegrable 0 d]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [wfPieceRisk_def]; simp only [zero_mul, sub_zero]

/-- Combine 3-compartment hold flow and hold-risk bounds at stop `j` of duration `d`. -/
theorem wf_hold3_mk {P : EuclideanSpace ℝ (Fin 3)} (j : Fin 6) {d qs zj : ℚ}
    {pn0 en0 pn1 en1 pn2 en2 M0_0 M0_1 M0_2 r0 e0 r1 e1 r2 e2 rTot eTot : ℚ}
    (hqs : workedZeroStops.holdInspired j = (qs : ℝ))
    (hzj : workedZeroStops.zStop j = (zj : ℝ))
    (hs0 : |workedZeroStops.holdFlow j (d : ℝ) P 0 - (pn0 : ℝ)| ≤ (en0 : ℝ))
    (hs1 : |workedZeroStops.holdFlow j (d : ℝ) P 1 - (pn1 : ℝ)| ≤ (en1 : ℝ))
    (hs2 : |workedZeroStops.holdFlow j (d : ℝ) P 2 - (pn2 : ℝ)| ≤ (en2 : ℝ))
    (hr0 : |wfPieceRisk (wfCQ 0 : ℝ) (wfK 0) (P 0) (qs : ℝ) 0 (M0_0 : ℝ) 0 (d : ℝ) -
      (r0 : ℝ)| ≤ (e0 : ℝ))
    (hr1 : |wfPieceRisk (wfCQ 1 : ℝ) (wfK 1) (P 1) (qs : ℝ) 0 (M0_1 : ℝ) 0 (d : ℝ) -
      (r1 : ℝ)| ≤ (e1 : ℝ))
    (hr2 : |wfPieceRisk (wfCQ 2 : ℝ) (wfK 2) (P 2) (qs : ℝ) 0 (M0_2 : ℝ) 0 (d : ℝ) -
      (r2 : ℝ)| ≤ (e2 : ℝ))
    (h : M0_0 = 95 / 100 + 6 / 10 * (1 + zj / 10) ∧
      M0_1 = 8 / 10 + 55 / 100 * (1 + zj / 10) ∧
      M0_2 = 65 / 100 + 5 / 10 * (1 + zj / 10) ∧
      |(r0 + r1 + r2) - rTot| + e0 + e1 + e2 ≤ eTot) :
    wfBox (workedZeroStops.holdFlow j (d : ℝ) P) ![pn0, pn1, pn2] ![en0, en1, en2] ∧
    |workedZeroStops.holdRisk j (d : ℝ) P - (rTot : ℝ)| ≤ (eTot : ℝ) := by
  refine ⟨fun i => by fin_cases i <;> [exact hs0; exact hs1; exact hs2], ?_⟩
  have hm0 : (wfAQ 0 : ℝ) + (wfBQ 0 : ℝ) * (1 + (zj : ℝ) / 10) = (M0_0 : ℝ) := by
    rw [h.1]; norm_num [wfAQ_def, wfBQ_def]
  have hm1 : (wfAQ 1 : ℝ) + (wfBQ 1 : ℝ) * (1 + (zj : ℝ) / 10) = (M0_1 : ℝ) := by
    rw [h.2.1]; norm_num [wfAQ_def, wfBQ_def]
  have hm2 : (wfAQ 2 : ℝ) + (wfBQ 2 : ℝ) * (1 + (zj : ℝ) / 10) = (M0_2 : ℝ) := by
    rw [h.2.2.1]; norm_num [wfAQ_def, wfBQ_def]
  rw [wf_holdRisk_eq j (d : ℝ) P qs zj hqs hzj, Fin.sum_univ_three, hm0, hm1, hm2]
  exact wf_sum3_err hr0 hr1 hr2 h.2.2.2

/-- Binary rational enclosure addition helper. -/
theorem wf_add_err {a b : ℝ} {ma ea mb eb mc ec : ℚ}
    (ha : |a - (ma : ℝ)| ≤ (ea : ℝ)) (hb : |b - (mb : ℝ)| ≤ (eb : ℝ))
    (h : |(ma + mb) - mc| + ea + eb ≤ ec) :
    |(a + b) - (mc : ℝ)| ≤ (ec : ℝ) := by
  have hr := Rat.cast_le (K := ℝ).mpr h; push_cast at hr
  have hm_bd : |(ma : ℝ) + mb - mc| ≤ |(ma : ℝ) + mb - mc| := le_rfl
  rw [abs_le]
  exact ⟨by linarith [(abs_le.mp ha).1, (abs_le.mp hb).1, (abs_le.mp hm_bd).1],
    by linarith [(abs_le.mp ha).2, (abs_le.mp hb).2, (abs_le.mp hm_bd).2]⟩

private lemma wf_pieceRisk_cont (i : Fin 3) (p0 q0 β zTop L : ℝ)
    (hzBot : 0 ≤ zTop - 9 * L) :
    ContinuousOn (fun s => (wfCQ i : ℝ) *
      (max 0 ((wfAffFlow (wfK i) p0 q0 β s -
        (((wfAQ i : ℝ) + (wfBQ i : ℝ) * (1 + zTop / 10)) - 9 / 10 * (wfBQ i : ℝ) * s)) /
        (((wfAQ i : ℝ) + (wfBQ i : ℝ) * (1 + zTop / 10)) - 9 / 10 * (wfBQ i : ℝ) * s))) ^ 2)
      (Set.Icc 0 L) := by
  have hAf : Continuous fun s => wfAffFlow (wfK i) p0 q0 β s := by
    simp_rw [wfAffFlow_def]; fun_prop
  have hMc : Continuous fun s =>
      ((wfAQ i : ℝ) + (wfBQ i : ℝ) * (1 + zTop / 10)) -
        9 / 10 * (wfBQ i : ℝ) * s := by fun_prop
  refine continuousOn_const.mul ((continuous_const.max continuous_id).comp_continuousOn
    ((hAf.continuousOn.sub hMc.continuousOn).div hMc.continuousOn fun s hs => ?_) |>.pow 2)
  have hpos : 0 < ((wfAQ i : ℝ) + (wfBQ i : ℝ) * (1 + zTop / 10)) -
      9 / 10 * (wfBQ i : ℝ) * s := by
    have hs2 := hs.2; fin_cases i <;> (norm_num [wfAQ_def, wfBQ_def]; nlinarith)
  exact hpos.ne'

private lemma wf_transit_single (r : Fin 7) (P : EuclideanSpace ℝ (Fin 3)) (zTop fI : ℚ)
    (htop : workedZeroStops.arcTop r = (zTop : ℝ))
    (hdur : workedZeroStops.transitDur r = 1 / 3) (hzBot : (3 : ℚ) ≤ zTop)
    (hgas : ∀ s ∈ Set.Ioo (0 : ℝ) (1 / 3),
      (workedZeroModel.fN2 (workedZeroStops.gTrans r (workedZeroStops.transitDepth r s)) +
        workedZeroModel.fHe (workedZeroStops.gTrans r (workedZeroStops.transitDepth r s))) =
        (fI : ℝ)) :
    let qs : ℚ := fI * (1 + zTop / 10 - 627 / 10000)
    let β : ℚ := fI * (-9 / 10)
    workedZeroStops.transitExit r P =
      (WithLp.toLp 2 fun i => wfAffFlow (wfK i) (P i) (qs : ℝ) (β : ℝ) ((1 / 3 : ℚ) : ℝ)) ∧
    workedZeroStops.transitRisk r P = ∑ i : Fin 3,
      wfPieceRisk (wfCQ i : ℝ) (wfK i) (P i) (qs : ℝ) (β : ℝ)
        ((wfAQ i : ℝ) + (wfBQ i : ℝ) * (1 + (zTop : ℝ) / 10))
        (9 / 10 * (wfBQ i : ℝ)) ((1 / 3 : ℚ) : ℝ) := by
  intro qs β
  have hin : ∀ u ∈ Set.Ioo (0 : ℝ) (1 / 3),
      workedZeroStops.transitInput r u = (qs : ℝ) + (β : ℝ) * u := fun u hu => by
    rw [FixedStopSequence.transitInput_def, wf_inspiredInert_val, hgas u hu,
      FixedStopSequence.transitDepth_def, htop, wf_zDotMax_val]
    dsimp only [qs, β]; push_cast; ring
  have hfl : ∀ s ∈ Set.Icc (0 : ℝ) (1 / 3), ∀ i : Fin 3,
      workedZeroStops.transitFlow r s P i = wfAffFlow (wfK i) (P i) (qs : ℝ) (β : ℝ) s :=
    fun s hs i => by
      rw [FixedStopSequence.transitFlow_apply]
      exact wf_tissueCoord_aff (workedZeroModel.rateConst_pos i) hs.1
        fun u hu => hin u ⟨hu.1, hu.2.trans_le hs.2⟩
  have hc_one_third : ((1 / 3 : ℚ) : ℝ) = 1 / 3 := by norm_num
  refine ⟨by apply PiLp.ext; intro i
             rw [FixedStopSequence.transitExit_def, hdur, hc_one_third]
             exact hfl (1 / 3) ⟨by norm_num, le_rfl⟩ i, ?_⟩
  rw [FixedStopSequence.transitRisk_def, hdur]
  have hcongr : ∫ s in (0 : ℝ)..(1 / 3),
      workedZeroModel.runningPenalty (workedZeroStops.transitDepth r s)
        (workedZeroStops.transitFlow r s P) =
      ∫ s in (0 : ℝ)..(1 / 3), ∑ i : Fin 3, (wfCQ i : ℝ) *
        (max 0 ((wfAffFlow (wfK i) (P i) (qs : ℝ) (β : ℝ) s -
          (((wfAQ i : ℝ) + (wfBQ i : ℝ) * (1 + (zTop : ℝ) / 10)) -
            9 / 10 * (wfBQ i : ℝ) * s)) /
          (((wfAQ i : ℝ) + (wfBQ i : ℝ) * (1 + (zTop : ℝ) / 10)) -
            9 / 10 * (wfBQ i : ℝ) * s))) ^ 2 := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 3)] at hs
    rw [wf_runningPenalty_eq, FixedStopSequence.transitDepth_def, htop, wf_zDotMax_val]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hfl s hs i]
    have hd : (1 : ℝ) + ((zTop : ℝ) - 9 * s) / 10 =
        (1 + (zTop : ℝ) / 10) - 9 / 10 * s := by ring
    rw [hd, mul_sub, ← add_sub_assoc]
    congr 4 <;> ring
  have hz3 : (0 : ℝ) ≤ (zTop : ℝ) - 9 * (1 / 3) := by
    have h1 := Rat.cast_le (K := ℝ).mpr hzBot; push_cast at h1; linarith
  rw [hcongr, intervalIntegral.integral_finsetSum fun i _ =>
    (Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 3) ▸
      wf_pieceRisk_cont i (P i) (qs : ℝ) (β : ℝ) (zTop : ℝ) (1 / 3) hz3).intervalIntegrable]
  simp_rw [hc_one_third, wfPieceRisk_def]

private lemma wf_transit_switch (r : Fin 7) (P : EuclideanSpace ℝ (Fin 3))
    (zTop zSw dur sSw fIa fIb : ℚ)
    (htop : workedZeroStops.arcTop r = (zTop : ℝ))
    (hdur : workedZeroStops.transitDur r = (dur : ℝ))
    (hsw_eq : zTop - 9 * sSw = zSw)
    (hsSw : 0 ≤ sSw) (hsRem : sSw ≤ dur) (hzBot : 9 * dur ≤ zTop)
    (hgas1 : ∀ s ∈ Set.Ioo (0 : ℝ) (sSw : ℝ),
      (workedZeroModel.fN2 (workedZeroStops.gTrans r (workedZeroStops.transitDepth r s)) +
        workedZeroModel.fHe (workedZeroStops.gTrans r (workedZeroStops.transitDepth r s))) =
        (fIa : ℝ))
    (hgas2 : ∀ u ∈ Set.Ioo (0 : ℝ) ((dur - sSw : ℚ) : ℝ),
      (workedZeroModel.fN2 (workedZeroStops.gTrans r
          (workedZeroStops.transitDepth r ((sSw : ℝ) + u))) +
        workedZeroModel.fHe (workedZeroStops.gTrans r
          (workedZeroStops.transitDepth r ((sSw : ℝ) + u)))) = (fIb : ℝ)) :
    let qsa : ℚ := fIa * (1 + zTop / 10 - 627 / 10000)
    let βa : ℚ := fIa * (-9 / 10)
    let qsb : ℚ := fIb * (1 + zSw / 10 - 627 / 10000)
    let βb : ℚ := fIb * (-9 / 10)
    let Psw : EuclideanSpace ℝ (Fin 3) :=
      WithLp.toLp 2 fun i => wfAffFlow (wfK i) (P i) (qsa : ℝ) (βa : ℝ) (sSw : ℝ)
    workedZeroStops.transitExit r P =
      (WithLp.toLp 2 fun i =>
        wfAffFlow (wfK i) (Psw i) (qsb : ℝ) (βb : ℝ) ((dur - sSw : ℚ) : ℝ)) ∧
    workedZeroStops.transitRisk r P =
      (∑ i : Fin 3, wfPieceRisk (wfCQ i : ℝ) (wfK i) (P i) (qsa : ℝ) (βa : ℝ)
        ((wfAQ i : ℝ) + (wfBQ i : ℝ) * (1 + (zTop : ℝ) / 10))
        (9 / 10 * (wfBQ i : ℝ)) (sSw : ℝ)) +
      (∑ i : Fin 3, wfPieceRisk (wfCQ i : ℝ) (wfK i) (Psw i) (qsb : ℝ) (βb : ℝ)
        ((wfAQ i : ℝ) + (wfBQ i : ℝ) * (1 + (zSw : ℝ) / 10))
        (9 / 10 * (wfBQ i : ℝ)) ((dur - sSw : ℚ) : ℝ)) := by
  intro qsa βa qsb βb Psw
  have hsSw_r : (0 : ℝ) ≤ sSw := Rat.cast_nonneg.mpr hsSw
  have hrem_r : (0 : ℝ) ≤ ((dur - sSw : ℚ) : ℝ) :=
    Rat.cast_nonneg.mpr (sub_nonneg.mpr hsRem)
  have hdur_r : (sSw : ℝ) + ((dur - sSw : ℚ) : ℝ) = (dur : ℝ) := by push_cast; ring
  have hzsw_r : (zTop : ℝ) - 9 * (sSw : ℝ) = (zSw : ℝ) := by
    have h1 := congrArg (Rat.cast (K := ℝ)) hsw_eq; push_cast at h1; exact h1
  have hin1 : ∀ s ∈ Set.Ioo (0 : ℝ) (sSw : ℝ),
      workedZeroStops.transitInput r s = (qsa : ℝ) + (βa : ℝ) * s := fun s hs => by
    rw [FixedStopSequence.transitInput_def, wf_inspiredInert_val, hgas1 s hs,
      FixedStopSequence.transitDepth_def, htop, wf_zDotMax_val]
    dsimp only [qsa, βa]; push_cast; ring
  have hin2 : ∀ u ∈ Set.Ioo (0 : ℝ) ((dur - sSw : ℚ) : ℝ),
      workedZeroStops.transitInput r ((sSw : ℝ) + u) = (qsb : ℝ) + (βb : ℝ) * u := fun u hu => by
    rw [FixedStopSequence.transitInput_def, wf_inspiredInert_val, hgas2 u hu,
      FixedStopSequence.transitDepth_def, htop, wf_zDotMax_val,
      show (zTop : ℝ) - 9 * ((sSw : ℝ) + u) = (zSw : ℝ) - 9 * u by linarith [hzsw_r]]
    dsimp only [qsb, βb]; push_cast; ring
  have hint_all := hdur ▸ workedZeroStops.transitInput_intervalIntegrable r
  have hfl1 : ∀ s ∈ Set.Icc (0 : ℝ) (sSw : ℝ), ∀ i : Fin 3,
      workedZeroStops.transitFlow r s P i = wfAffFlow (wfK i) (P i) (qsa : ℝ) (βa : ℝ) s :=
    fun s hs i => by
      rw [FixedStopSequence.transitFlow_apply]
      exact wf_tissueCoord_aff (workedZeroModel.rateConst_pos i) hs.1
        fun u hu => hin1 u ⟨hu.1, hu.2.trans_le hs.2⟩
  have hPsw_eq : workedZeroStops.transitFlow r (sSw : ℝ) P = Psw := by
    apply PiLp.ext; intro i; exact hfl1 (sSw : ℝ) ⟨hsSw_r, le_rfl⟩ i
  have hfl2 : ∀ u ∈ Set.Icc (0 : ℝ) ((dur - sSw : ℚ) : ℝ), ∀ i : Fin 3,
      workedZeroStops.transitFlow r ((sSw : ℝ) + u) P i =
        wfAffFlow (wfK i) (Psw i) (qsb : ℝ) (βb : ℝ) u := fun u hu i => by
    rw [FixedStopSequence.transitFlow_apply]
    have hsub : Set.uIcc 0 ((sSw : ℝ) + u) ⊆ Set.uIcc 0 (dur : ℝ) := by
      rw [Set.uIcc_of_le (add_nonneg hsSw_r hu.1), Set.uIcc_of_le (by linarith)]
      exact Set.Icc_subset_Icc_right (by linarith [hu.2])
    rw [wf_tissueCoord_split hsSw_r hu.1 (hint_all.mono_set hsub)]
    have hsw_i : tissueCoord (workedZeroModel.rateConst i) (P i)
        (workedZeroStops.transitInput r) (sSw : ℝ) = Psw i := by
      rw [← FixedStopSequence.transitFlow_apply, hPsw_eq]
    rw [hsw_i]
    exact wf_tissueCoord_aff (workedZeroModel.rateConst_pos i) hu.1
      fun v hv => hin2 v ⟨hv.1, hv.2.trans_le hu.2⟩
  refine ⟨by apply PiLp.ext; intro i
             rw [FixedStopSequence.transitExit_def, hdur, ← hdur_r]
             exact hfl2 _ ⟨hrem_r, le_rfl⟩ i, ?_⟩
  have htr_int := hdur ▸ workedZeroStops.transitIntegrand_intervalIntegrable r P
  have hsub_a : Set.uIcc 0 (sSw : ℝ) ⊆ Set.uIcc 0 (dur : ℝ) := by
    rw [Set.uIcc_of_le hsSw_r, Set.uIcc_of_le (by linarith)]
    exact Set.Icc_subset_Icc_right (by linarith)
  have hsub_b : Set.uIcc (sSw : ℝ) (dur : ℝ) ⊆ Set.uIcc 0 (dur : ℝ) := by
    rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
    exact Set.Icc_subset_Icc_left hsSw_r
  rw [FixedStopSequence.transitRisk_def, hdur,
    ← intervalIntegral.integral_add_adjacent_intervals (htr_int.mono_set hsub_a)
      (htr_int.mono_set hsub_b)]
  have hz_bot1 : (0 : ℝ) ≤ (zTop : ℝ) - 9 * (sSw : ℝ) := by
    have h1 := Rat.cast_le (K := ℝ).mpr hzBot; push_cast at h1; linarith
  have hz_bot2 : (0 : ℝ) ≤ (zSw : ℝ) - 9 * ((dur - sSw : ℚ) : ℝ) := by
    have h1 := Rat.cast_le (K := ℝ).mpr hzBot; push_cast at h1 ⊢; linarith [hzsw_r]
  congr 1
  · have hc1 : ∫ s in (0 : ℝ)..(sSw : ℝ),
        workedZeroModel.runningPenalty (workedZeroStops.transitDepth r s)
          (workedZeroStops.transitFlow r s P) =
        ∫ s in (0 : ℝ)..(sSw : ℝ), ∑ i : Fin 3, (wfCQ i : ℝ) *
          (max 0 ((wfAffFlow (wfK i) (P i) (qsa : ℝ) (βa : ℝ) s -
            (((wfAQ i : ℝ) + (wfBQ i : ℝ) * (1 + (zTop : ℝ) / 10)) -
              9 / 10 * (wfBQ i : ℝ) * s)) /
            (((wfAQ i : ℝ) + (wfBQ i : ℝ) * (1 + (zTop : ℝ) / 10)) -
              9 / 10 * (wfBQ i : ℝ) * s))) ^ 2 := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le hsSw_r] at hs
      rw [wf_runningPenalty_eq, FixedStopSequence.transitDepth_def, htop, wf_zDotMax_val]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hfl1 s hs i]
      have hd : (1 : ℝ) + ((zTop : ℝ) - 9 * s) / 10 =
          (1 + (zTop : ℝ) / 10) - 9 / 10 * s := by ring
      rw [hd, mul_sub, ← add_sub_assoc]; congr 4 <;> ring
    rw [hc1, intervalIntegral.integral_finsetSum fun i _ =>
      (Set.uIcc_of_le hsSw_r ▸ wf_pieceRisk_cont i (P i) (qsa : ℝ) (βa : ℝ) (zTop : ℝ)
        (sSw : ℝ) hz_bot1).intervalIntegrable]
    simp_rw [wfPieceRisk_def]
  · have hsh := (intervalIntegral.integral_comp_add_right
      (fun x => workedZeroModel.runningPenalty (workedZeroStops.transitDepth r x)
        (workedZeroStops.transitFlow r x P)) (sSw : ℝ) (a := 0) (b := ((dur - sSw : ℚ) : ℝ))).symm
    rw [zero_add, show ((dur - sSw : ℚ) : ℝ) + (sSw : ℝ) = (dur : ℝ) by linarith] at hsh
    rw [hsh]
    have hc2 : ∫ u in (0 : ℝ)..((dur - sSw : ℚ) : ℝ),
        workedZeroModel.runningPenalty (workedZeroStops.transitDepth r (u + (sSw : ℝ)))
          (workedZeroStops.transitFlow r (u + (sSw : ℝ)) P) =
        ∫ u in (0 : ℝ)..((dur - sSw : ℚ) : ℝ), ∑ i : Fin 3, (wfCQ i : ℝ) *
          (max 0 ((wfAffFlow (wfK i) (Psw i) (qsb : ℝ) (βb : ℝ) u -
            (((wfAQ i : ℝ) + (wfBQ i : ℝ) * (1 + (zSw : ℝ) / 10)) -
              9 / 10 * (wfBQ i : ℝ) * u)) /
            (((wfAQ i : ℝ) + (wfBQ i : ℝ) * (1 + (zSw : ℝ) / 10)) -
              9 / 10 * (wfBQ i : ℝ) * u))) ^ 2 := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le hrem_r] at hu
      rw [add_comm u (sSw : ℝ), wf_runningPenalty_eq, FixedStopSequence.transitDepth_def,
        htop, wf_zDotMax_val]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hfl2 u hu i]
      have hd : (1 : ℝ) + ((zTop : ℝ) - 9 * ((sSw : ℝ) + u)) / 10 =
          (1 + (zSw : ℝ) / 10) - 9 / 10 * u := by linarith [hzsw_r]
      rw [hd, mul_sub, ← add_sub_assoc]; congr 4 <;> ring
    rw [hc2, intervalIntegral.integral_finsetSum fun i _ =>
      (Set.uIcc_of_le hrem_r ▸ wf_pieceRisk_cont i (Psw i) (qsb : ℝ) (βb : ℝ) (zSw : ℝ)
        ((dur - sSw : ℚ) : ℝ) hz_bot2).intervalIntegrable]
    simp_rw [wfPieceRisk_def]

/-- Concrete two-piece decomposition of transit arc `0` (`30 → 22.627` on air, `22.627 → 18`
on `EAN50`). -/
theorem wf_transit0_decomp (P : EuclideanSpace ℝ (Fin 3)) :
    let qsa : ℚ := (79 / 100) * (1 + 30 / 10 - 627 / 10000)
    let βa : ℚ := (79 / 100) * (-9 / 10)
    let qsb : ℚ := (1 / 2) * (1 + (22627 / 1000) / 10 - 627 / 10000)
    let βb : ℚ := (1 / 2) * (-9 / 10)
    let Psw : EuclideanSpace ℝ (Fin 3) :=
      WithLp.toLp 2 fun i => wfAffFlow (wfK i) (P i) (qsa : ℝ) (βa : ℝ) ((7373 / 9000 : ℚ) : ℝ)
    workedZeroStops.transitExit 0 P =
      (WithLp.toLp 2 fun i =>
        wfAffFlow (wfK i) (Psw i) (qsb : ℝ) (βb : ℝ) ((4627 / 9000 : ℚ) : ℝ)) ∧
    workedZeroStops.transitRisk 0 P =
      (∑ i : Fin 3, wfPieceRisk (wfCQ i : ℝ) (wfK i) (P i) (qsa : ℝ) (βa : ℝ)
        ((wfAQ i : ℝ) + (wfBQ i : ℝ) * (1 + ((30 : ℚ) : ℝ) / 10))
        (9 / 10 * (wfBQ i : ℝ)) ((7373 / 9000 : ℚ) : ℝ)) +
      (∑ i : Fin 3, wfPieceRisk (wfCQ i : ℝ) (wfK i) (Psw i) (qsb : ℝ) (βb : ℝ)
        ((wfAQ i : ℝ) + (wfBQ i : ℝ) * (1 + ((22627 / 1000 : ℚ) : ℝ) / 10))
        (9 / 10 * (wfBQ i : ℝ)) ((4627 / 9000 : ℚ) : ℝ)) := by
  have h := wf_transit_switch 0 P 30 (22627 / 1000) (4 / 3) (7373 / 9000) (79 / 100) (1 / 2)
    (by rw [wf_arcTop_eq]; norm_num) (by rw [wf_transitDur_eq]; norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun s hs => by
      rw [workedZeroStops_def, workedFixedStops_gTrans, workedEnvGas_def, ← workedZeroStops_def]
      have hd : workedZeroStops.transitDepth 0 s = 30 - 9 * s := by
        rw [FixedStopSequence.transitDepth_def, wf_arcTop_eq, wf_zDotMax_val]; norm_num
      have h1 : (22627 / 1000 : ℝ) < 30 - 9 * s := by norm_num at hs; linarith [hs.2]
      rw [hd, ite_eq_left_iff.mpr (fun hn => absurd h1 hn), wf_fInert_air]
      norm_num)
    (fun u hu => by
      rw [workedZeroStops_def, workedFixedStops_gTrans, workedEnvGas_def, ← workedZeroStops_def]
      have hd : workedZeroStops.transitDepth 0 ((7373 / 9000 : ℚ) + u) =
          22627 / 1000 - 9 * u := by
        rw [FixedStopSequence.transitDepth_def, wf_arcTop_eq, wf_zDotMax_val]; push_cast; ring
      have hn1 : ¬ ((22627 / 1000 : ℝ) < 22627 / 1000 - 9 * u) := by
        norm_num at hu; linarith [hu.1]
      have h2 : (6627 / 1000 : ℝ) < 22627 / 1000 - 9 * u := by
        norm_num at hu; linarith [hu.2]
      rw [hd, ite_eq_right_iff.mpr (fun hp => absurd hp hn1),
        ite_eq_left_iff.mpr (fun hn => absurd h2 hn), wf_fInert_ean50]
      norm_num)
  have hrem : (4 / 3 - 7373 / 9000 : ℚ) = 4627 / 9000 := by norm_num
  simpa only [hrem] using h

/-- Concrete single-gas decomposition of `EAN50` transit arcs `r ∈ {1, 2, 3}`. -/
theorem wf_transit_ean50_decomp (r : Fin 7) (P : EuclideanSpace ℝ (Fin 3)) (zTop : ℚ)
    (htop : workedZeroStops.arcTop r = (zTop : ℝ))
    (hdur : workedZeroStops.transitDur r = 1 / 3)
    (hz_lo : (12 : ℚ) ≤ zTop) (hz_hi : zTop ≤ 18) :
    let qs : ℚ := (1 / 2) * (1 + zTop / 10 - 627 / 10000)
    let β : ℚ := (1 / 2) * (-9 / 10)
    workedZeroStops.transitExit r P =
      (WithLp.toLp 2 fun i => wfAffFlow (wfK i) (P i) (qs : ℝ) (β : ℝ) ((1 / 3 : ℚ) : ℝ)) ∧
    workedZeroStops.transitRisk r P = ∑ i : Fin 3,
      wfPieceRisk (wfCQ i : ℝ) (wfK i) (P i) (qs : ℝ) (β : ℝ)
        ((wfAQ i : ℝ) + (wfBQ i : ℝ) * (1 + (zTop : ℝ) / 10))
        (9 / 10 * (wfBQ i : ℝ)) ((1 / 3 : ℚ) : ℝ) := by
  exact wf_transit_single r P zTop (1 / 2) htop hdur (by linarith) fun s hs => by
    rw [workedZeroStops_def, workedFixedStops_gTrans, workedEnvGas_def, ← workedZeroStops_def]
    have hd : workedZeroStops.transitDepth r s = (zTop : ℝ) - 9 * s := by
      rw [FixedStopSequence.transitDepth_def, htop, wf_zDotMax_val]
    have hz1 := Rat.cast_le (K := ℝ).mpr hz_lo
    have hz2 := Rat.cast_le (K := ℝ).mpr hz_hi
    push_cast at hz1 hz2
    have hn1 : ¬ ((22627 / 1000 : ℝ) < (zTop : ℝ) - 9 * s) := by linarith [hs.1]
    have h2 : (6627 / 1000 : ℝ) < (zTop : ℝ) - 9 * s := by linarith [hs.2]
    rw [hd, ite_eq_right_iff.mpr (fun hp => absurd hp hn1),
      ite_eq_left_iff.mpr (fun hn => absurd h2 hn), wf_fInert_ean50]
    norm_num

/-- Concrete two-piece decomposition of transit arc `4` (`9 → 6.627` on `EAN50`, `6.627 → 6`
on oxygen). -/
theorem wf_transit4_decomp (P : EuclideanSpace ℝ (Fin 3)) :
    let qsa : ℚ := (1 / 2) * (1 + 9 / 10 - 627 / 10000)
    let βa : ℚ := (1 / 2) * (-9 / 10)
    let Psw : EuclideanSpace ℝ (Fin 3) :=
      WithLp.toLp 2 fun i => wfAffFlow (wfK i) (P i) (qsa : ℝ) (βa : ℝ) ((791 / 3000 : ℚ) : ℝ)
    workedZeroStops.transitExit 4 P =
      (WithLp.toLp 2 fun i =>
        wfAffFlow (wfK i) (Psw i) ((0 : ℚ) : ℝ) ((0 : ℚ) : ℝ) ((209 / 3000 : ℚ) : ℝ)) ∧
    workedZeroStops.transitRisk 4 P =
      (∑ i : Fin 3, wfPieceRisk (wfCQ i : ℝ) (wfK i) (P i) (qsa : ℝ) (βa : ℝ)
        ((wfAQ i : ℝ) + (wfBQ i : ℝ) * (1 + ((9 : ℚ) : ℝ) / 10))
        (9 / 10 * (wfBQ i : ℝ)) ((791 / 3000 : ℚ) : ℝ)) +
      (∑ i : Fin 3, wfPieceRisk (wfCQ i : ℝ) (wfK i) (Psw i) ((0 : ℚ) : ℝ) ((0 : ℚ) : ℝ)
        ((wfAQ i : ℝ) + (wfBQ i : ℝ) * (1 + ((6627 / 1000 : ℚ) : ℝ) / 10))
        (9 / 10 * (wfBQ i : ℝ)) ((209 / 3000 : ℚ) : ℝ)) := by
  have h := wf_transit_switch 4 P 9 (6627 / 1000) (1 / 3) (791 / 3000) (1 / 2) 0
    (by rw [wf_arcTop_eq]; norm_num) (by rw [wf_transitDur_eq]; norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun s hs => by
      rw [workedZeroStops_def, workedFixedStops_gTrans, workedEnvGas_def, ← workedZeroStops_def]
      have hd : workedZeroStops.transitDepth 4 s = 9 - 9 * s := by
        rw [FixedStopSequence.transitDepth_def, wf_arcTop_eq, wf_zDotMax_val]; norm_num
      have hn1 : ¬ ((22627 / 1000 : ℝ) < 9 - 9 * s) := by norm_num at hs; linarith [hs.1]
      have h2 : (6627 / 1000 : ℝ) < 9 - 9 * s := by norm_num at hs; linarith [hs.2]
      rw [hd, ite_eq_right_iff.mpr (fun hp => absurd hp hn1),
        ite_eq_left_iff.mpr (fun hn => absurd h2 hn), wf_fInert_ean50]
      norm_num)
    (fun u hu => by
      rw [workedZeroStops_def, workedFixedStops_gTrans, workedEnvGas_def, ← workedZeroStops_def]
      have hd : workedZeroStops.transitDepth 4 ((791 / 3000 : ℚ) + u) =
          6627 / 1000 - 9 * u := by
        rw [FixedStopSequence.transitDepth_def, wf_arcTop_eq, wf_zDotMax_val]; push_cast; ring
      have hn1 : ¬ ((22627 / 1000 : ℝ) < 6627 / 1000 - 9 * u) := by
        norm_num at hu; linarith [hu.1]
      have hn2 : ¬ ((6627 / 1000 : ℝ) < 6627 / 1000 - 9 * u) := by
        norm_num at hu; linarith [hu.1]
      rw [hd, ite_eq_right_iff.mpr (fun hp => absurd hp hn1),
        ite_eq_right_iff.mpr (fun hp => absurd hp hn2), wf_fInert_oxygen]
      norm_num)
  have hrem : (1 / 3 - 791 / 3000 : ℚ) = 209 / 3000 := by norm_num
  have hq0 : (0 : ℚ) * (1 + (6627 / 1000 : ℚ) / 10 - 627 / 10000) = 0 := by norm_num
  have hb0 : (0 : ℚ) * (-9 / 10) = 0 := by norm_num
  simpa only [hrem, hq0, hb0] using h

/-- Concrete single-gas decomposition of pure-oxygen transit arcs `r ∈ {5, 6}`. -/
theorem wf_transit_ox_decomp (r : Fin 7) (P : EuclideanSpace ℝ (Fin 3)) (zTop : ℚ)
    (htop : workedZeroStops.arcTop r = (zTop : ℝ))
    (hdur : workedZeroStops.transitDur r = 1 / 3)
    (hz_lo : (3 : ℚ) ≤ zTop) (hz_hi : zTop ≤ 6) :
    workedZeroStops.transitExit r P =
      (WithLp.toLp 2 fun i =>
        wfAffFlow (wfK i) (P i) ((0 : ℚ) : ℝ) ((0 : ℚ) : ℝ) ((1 / 3 : ℚ) : ℝ)) ∧
    workedZeroStops.transitRisk r P = ∑ i : Fin 3,
      wfPieceRisk (wfCQ i : ℝ) (wfK i) (P i) ((0 : ℚ) : ℝ) ((0 : ℚ) : ℝ)
        ((wfAQ i : ℝ) + (wfBQ i : ℝ) * (1 + (zTop : ℝ) / 10))
        (9 / 10 * (wfBQ i : ℝ)) ((1 / 3 : ℚ) : ℝ) := by
  have h := wf_transit_single r P zTop 0 htop hdur hz_lo fun s hs => by
    rw [workedZeroStops_def, workedFixedStops_gTrans, workedEnvGas_def, ← workedZeroStops_def]
    have hd : workedZeroStops.transitDepth r s = (zTop : ℝ) - 9 * s := by
      rw [FixedStopSequence.transitDepth_def, htop, wf_zDotMax_val]
    have hz2 := Rat.cast_le (K := ℝ).mpr hz_hi; push_cast at hz2
    have hn1 : ¬ ((22627 / 1000 : ℝ) < (zTop : ℝ) - 9 * s) := by linarith [hs.1]
    have hn2 : ¬ ((6627 / 1000 : ℝ) < (zTop : ℝ) - 9 * s) := by linarith [hs.1]
    rw [hd, ite_eq_right_iff.mpr (fun hp => absurd hp hn1),
      ite_eq_right_iff.mpr (fun hp => absurd hp hn2), wf_fInert_oxygen]
    norm_num
  have hq0 : (0 : ℚ) * (1 + zTop / 10 - 627 / 10000) = 0 := by norm_num
  have hb0 : (0 : ℚ) * (-9 / 10) = 0 := by norm_num
  simpa only [hq0, hb0] using h

/-- State entering hold `2` after transits `0..2` and holds `(d0, d1)` on `workedZeroStops`. -/
noncomputable def wfExit2 (d0 d1 : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  workedZeroStops.transitExit 2
    (workedZeroStops.holdFlow 1 d1
      (workedZeroStops.transitExit 1
        (workedZeroStops.holdFlow 0 d0
          (workedZeroStops.transitExit 0 workedZeroModel.pInit))))

/-- Definitional formula for `wfExit2`. -/
theorem wfExit2_def (d0 d1 : ℝ) :
    wfExit2 d0 d1 =
      workedZeroStops.transitExit 2
        (workedZeroStops.holdFlow 1 d1
          (workedZeroStops.transitExit 1
            (workedZeroStops.holdFlow 0 d0
              (workedZeroStops.transitExit 0 workedZeroModel.pInit)))) := by rfl

/-- State entering hold `4` from `x2` after holds `(d2, d3)` and transits `3..4`. -/
noncomputable def wfExit4 (x2 : EuclideanSpace ℝ (Fin 3)) (d2 d3 : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  workedZeroStops.transitExit 4
    (workedZeroStops.holdFlow 3 d3
      (workedZeroStops.transitExit 3
        (workedZeroStops.holdFlow 2 d2 x2)))

/-- Definitional formula for `wfExit4`. -/
theorem wfExit4_def (x2 : EuclideanSpace ℝ (Fin 3)) (d2 d3 : ℝ) :
    wfExit4 x2 d2 d3 =
      workedZeroStops.transitExit 4
        (workedZeroStops.holdFlow 3 d3
          (workedZeroStops.transitExit 3
            (workedZeroStops.holdFlow 2 d2 x2))) := by rfl

/-- Prefix stage risk across transits `0..2` and holds `(d0, d1)` on `workedZeroStops`. -/
noncomputable def wfRiskPref (d0 d1 : ℝ) : ℝ :=
  let x0 := workedZeroStops.transitExit 0 workedZeroModel.pInit
  let y0 := workedZeroStops.holdFlow 0 d0 x0
  let x1 := workedZeroStops.transitExit 1 y0
  let y1 := workedZeroStops.holdFlow 1 d1 x1
  workedZeroStops.transitRisk 0 workedZeroModel.pInit +
    workedZeroStops.holdRisk 0 d0 x0 +
    workedZeroStops.transitRisk 1 y0 +
    workedZeroStops.holdRisk 1 d1 x1 +
    workedZeroStops.transitRisk 2 y1

/-- Definitional formula for `wfRiskPref`. -/
theorem wfRiskPref_def (d0 d1 : ℝ) :
    wfRiskPref d0 d1 =
      workedZeroStops.transitRisk 0 workedZeroModel.pInit +
        workedZeroStops.holdRisk 0 d0 (workedZeroStops.transitExit 0 workedZeroModel.pInit) +
        workedZeroStops.transitRisk 1
          (workedZeroStops.holdFlow 0 d0 (workedZeroStops.transitExit 0 workedZeroModel.pInit)) +
        workedZeroStops.holdRisk 1 d1
          (workedZeroStops.transitExit 1
            (workedZeroStops.holdFlow 0 d0 (workedZeroStops.transitExit 0
              workedZeroModel.pInit))) +
        workedZeroStops.transitRisk 2
          (workedZeroStops.holdFlow 1 d1
            (workedZeroStops.transitExit 1
              (workedZeroStops.holdFlow 0 d0
                (workedZeroStops.transitExit 0 workedZeroModel.pInit)))) := by rfl

/-- Mid-schedule stage risk from `x2` across holds `(d2, d3)` and transits `3..4`. -/
noncomputable def wfRiskMid (x2 : EuclideanSpace ℝ (Fin 3)) (d2 d3 : ℝ) : ℝ :=
  let y2 := workedZeroStops.holdFlow 2 d2 x2
  let x3 := workedZeroStops.transitExit 3 y2
  let y3 := workedZeroStops.holdFlow 3 d3 x3
  workedZeroStops.holdRisk 2 d2 x2 +
    workedZeroStops.transitRisk 3 y2 +
    workedZeroStops.holdRisk 3 d3 x3 +
    workedZeroStops.transitRisk 4 y3

/-- Definitional formula for `wfRiskMid`. -/
theorem wfRiskMid_def (x2 : EuclideanSpace ℝ (Fin 3)) (d2 d3 : ℝ) :
    wfRiskMid x2 d2 d3 =
      workedZeroStops.holdRisk 2 d2 x2 +
        workedZeroStops.transitRisk 3 (workedZeroStops.holdFlow 2 d2 x2) +
        workedZeroStops.holdRisk 3 d3
          (workedZeroStops.transitExit 3 (workedZeroStops.holdFlow 2 d2 x2)) +
        workedZeroStops.transitRisk 4
          (workedZeroStops.holdFlow 3 d3
            (workedZeroStops.transitExit 3 (workedZeroStops.holdFlow 2 d2 x2))) := by rfl

/-- Tail stage risk from `x4` across holds `(d4, d5)` and transits `5..6`. -/
noncomputable def wfRiskTail (x4 : EuclideanSpace ℝ (Fin 3)) (d4 d5 : ℝ) : ℝ :=
  let y4 := workedZeroStops.holdFlow 4 d4 x4
  let x5 := workedZeroStops.transitExit 5 y4
  let y5 := workedZeroStops.holdFlow 5 d5 x5
  workedZeroStops.holdRisk 4 d4 x4 +
    workedZeroStops.transitRisk 5 y4 +
    workedZeroStops.holdRisk 5 d5 x5 +
    workedZeroStops.transitRisk 6 y5

/-- Definitional formula for `wfRiskTail`. -/
theorem wfRiskTail_def (x4 : EuclideanSpace ℝ (Fin 3)) (d4 d5 : ℝ) :
    wfRiskTail x4 d4 d5 =
      workedZeroStops.holdRisk 4 d4 x4 +
        workedZeroStops.transitRisk 5 (workedZeroStops.holdFlow 4 d4 x4) +
        workedZeroStops.holdRisk 5 d5
          (workedZeroStops.transitExit 5 (workedZeroStops.holdFlow 4 d4 x4)) +
        workedZeroStops.transitRisk 6
          (workedZeroStops.holdFlow 5 d5
            (workedZeroStops.transitExit 5 (workedZeroStops.holdFlow 4 d4 x4))) := by rfl

/-- Block-3 stage sum expansion of `dwellRisk workedZeroStops τ`. -/
theorem wf_dwellRisk_expand (τ : EuclideanSpace ℝ (Fin 6)) :
    dwellRisk workedZeroStops τ =
      wfRiskPref (τ 0) (τ 1) +
      wfRiskMid (wfExit2 (τ 0) (τ 1)) (τ 2) (τ 3) +
      wfRiskTail (wfExit4 (wfExit2 (τ 0) (τ 1)) (τ 2) (τ 3)) (τ 4) (τ 5) := by
  have hs : ∀ (r : ℕ) (hr : r < 6) (r1 : ℕ), r1 = r + 1 →
      ∀ (r' : Fin 7) (j : Fin 6), r' = ⟨r, by omega⟩ → j = ⟨r, hr⟩ →
      ∀ P, transitSuffixRisk workedZeroStops τ r P =
        workedZeroStops.transitRisk r' P +
        workedZeroStops.holdRisk j (τ j) (workedZeroStops.transitExit r' P) +
        transitSuffixRisk workedZeroStops τ r1
          (workedZeroStops.holdFlow j (τ j) (workedZeroStops.transitExit r' P)) := by
    rintro r hr _ rfl _ _ rfl rfl P
    simpa using transitSuffixRisk_lt workedZeroStops τ hr P
  have h6 : ∀ P, transitSuffixRisk workedZeroStops τ 6 P = workedZeroStops.transitRisk 6 P :=
    fun P => by
      rw [transitSuffixRisk_eq]
      change workedZeroStops.transitRisk 6 P +
        workedZeroModel.psi (clampNonneg (workedZeroStops.transitExit 6 P)) = _
      rw [wf_psi_val, add_zero]
  rw [dwellRisk_def,
    hs 0 (by decide) 1 rfl 0 0 rfl rfl,
    hs 1 (by decide) 2 rfl 1 1 rfl rfl,
    hs 2 (by decide) 3 rfl 2 2 rfl rfl,
    hs 3 (by decide) 4 rfl 3 3 rfl rfl,
    hs 4 (by decide) 5 rfl 4 4 rfl rfl,
    hs 5 (by decide) 6 rfl 5 5 rfl rfl,
    h6, wfRiskPref_def, wfRiskMid_def, wfRiskTail_def, wfExit4_def, wfExit2_def]
  ring

end StageDecomp

/-! ## Cached Order-8 Rational Exponential Enclosures -/

/-- Certified rational Taylor enclosure `0` for `wfEY`. -/
theorem wf_ey_0 : wfEY (0 : Fin 3) (1) (174110112659 / 200000000000) (13 / 1250000000000)
    (933780301893 / 1000000000000) (39 / 10000000000000) :=
  wf_ey_mk (0 : Fin 3) _ _ _ _ _ (by simp; norm_num [Nat.factorial])
/-- Certified rational Taylor enclosure `1` for `wfEY`. -/
theorem wf_ey_1 : wfEY (1 : Fin 3) (1) (965936328923 / 1000000000000) (31 / 5000000000000)
    (982869786691 / 1000000000000) (1 / 312500000000) :=
  wf_ey_mk (1 : Fin 3) _ _ _ _ _ (by simp; norm_num [Nat.factorial])
/-- Certified rational Taylor enclosure `2` for `wfEY`. -/
theorem wf_ey_2 : wfEY (2 : Fin 3) (1) (49568654373 / 50000000000) (21 / 2000000000000)
    (995680314863 / 1000000000000) (7 / 1250000000000) :=
  wf_ey_mk (2 : Fin 3) _ _ _ _ _ (by simp; norm_num [Nat.factorial])
/-- Certified rational Taylor enclosure `3` for `wfEY`. -/
theorem wf_ey_3 : wfEY (0 : Fin 3) (7373 / 9000) (44632160683 / 50000000000) (31 / 5000000000000)
    (96801939537 / 125000000000) (3 / 1250000000000) :=
  wf_ey_mk (0 : Fin 3) _ _ _ _ _ (by simp; norm_num [Nat.factorial])
/-- Certified rational Taylor enclosure `4` for `wfEY`. -/
theorem wf_ey_4 : wfEY (1 : Fin 3) (7373 / 9000) (60750449299 / 62500000000) (13 / 2500000000000)
    (201925449599 / 250000000000) (13 / 5000000000000) :=
  wf_ey_mk (1 : Fin 3) _ _ _ _ _ (by simp; norm_num [Nat.factorial])
/-- Certified rational Taylor enclosure `5` for `wfEY`. -/
theorem wf_ey_5 : wfEY (2 : Fin 3) (7373 / 9000) (992927111773 / 1000000000000) (21 /
    2500000000000) (816321661301 / 1000000000000) (9 / 2500000000000) :=
  wf_ey_mk (2 : Fin 3) _ _ _ _ _ (by simp; norm_num [Nat.factorial])
/-- Certified rational Taylor enclosure `6` for `wfEY`. -/
theorem wf_ey_6 : wfEY (0 : Fin 3) (4627 / 9000) (186241912429 / 200000000000) (33 /
    10000000000000) (496218117777 / 1000000000000) (13 / 10000000000000) :=
  wf_ey_mk (0 : Fin 3) _ _ _ _ _ (by simp; norm_num [Nat.factorial])
/-- Certified rational Taylor enclosure `7` for `wfEY`. -/
theorem wf_ey_7 : wfEY (1 : Fin 3) (4627 / 9000) (491170031933 / 500000000000) (7 /
    2000000000000) (509558045637 / 1000000000000) (3 / 2500000000000) :=
  wf_ey_mk (1 : Fin 3) _ _ _ _ _ (by simp; norm_num [Nat.factorial])
/-- Certified rational Taylor enclosure `8` for `wfEY`. -/
theorem wf_ey_8 : wfEY (2 : Fin 3) (4627 / 9000) (995555472933 / 1000000000000) (7 /
    1250000000000) (256483886273 / 500000000000) (17 / 10000000000000) :=
  wf_ey_mk (2 : Fin 3) _ _ _ _ _ (by simp; norm_num [Nat.factorial])
/-- Certified rational Taylor enclosure `9` for `wfEY`. -/
theorem wf_ey_9 : wfEY (0 : Fin 3) (1 / 3) (954841603911 / 1000000000000) (11 / 5000000000000)
    (65149794093 / 200000000000) (7 / 10000000000000) :=
  wf_ey_mk (0 : Fin 3) _ _ _ _ _ (by simp; norm_num [Nat.factorial])
/-- Certified rational Taylor enclosure `10` for `wfEY`. -/
theorem wf_ey_10 : wfEY (1 : Fin 3) (1 / 3) (965345723 / 976562500) (3 / 1250000000000)
    (82853829383 / 250000000000) (9 / 10000000000000) :=
  wf_ey_mk (1 : Fin 3) _ _ _ _ _ (by simp; norm_num [Nat.factorial])
/-- Certified rational Taylor enclosure `11` for `wfEY`. -/
theorem wf_ey_11 : wfEY (2 : Fin 3) (1 / 3) (498558026667 / 500000000000) (39 / 10000000000000)
    (33285244419 / 100000000000) (1 / 1250000000000) :=
  wf_ey_mk (2 : Fin 3) _ _ _ _ _ (by simp; norm_num [Nat.factorial])
/-- Certified rational Taylor enclosure `12` for `wfEY`. -/
theorem wf_ey_12 : wfEY (0 : Fin 3) (791 / 3000) (96410799627 / 100000000000) (1 / 500000000000)
    (5178121579 / 20000000000) (1 / 2000000000000) :=
  wf_ey_mk (0 : Fin 3) _ _ _ _ _ (by simp; norm_num [Nat.factorial])
/-- Certified rational Taylor enclosure `13` for `wfEY`. -/
theorem wf_ey_13 : wfEY (1 : Fin 3) (791 / 3000) (495451817109 / 500000000000) (17 /
    10000000000000) (262465636061 / 1000000000000) (1 / 2000000000000) :=
  wf_ey_mk (1 : Fin 3) _ _ _ _ _ (by simp; norm_num [Nat.factorial])
/-- Certified rational Taylor enclosure `14` for `wfEY`. -/
theorem wf_ey_14 : wfEY (2 : Fin 3) (791 / 3000) (199543621979 / 200000000000) (3 /
    1000000000000) (263365722947 / 1000000000000) (1 / 1250000000000) :=
  wf_ey_mk (2 : Fin 3) _ _ _ _ _ (by simp; norm_num [Nat.factorial])
/-- Certified rational Taylor enclosure `15` for `wfEY`. -/
theorem wf_ey_15 : wfEY (0 : Fin 3) (209 / 3000) (990388636549 / 1000000000000) (11 /
    10000000000000) (69331331939 / 1000000000000) (1 / 2500000000000) :=
  wf_ey_mk (0 : Fin 3) _ _ _ _ _ (by simp; norm_num [Nat.factorial])
/-- Certified rational Taylor enclosure `16` for `wfEY`. -/
theorem wf_ey_16 : wfEY (1 : Fin 3) (209 / 3000) (997588449791 / 1000000000000) (1 /
    1000000000000) (69582630531 / 1000000000000) (1 / 5000000000000) :=
  wf_ey_mk (1 : Fin 3) _ _ _ _ _ (by simp; norm_num [Nat.factorial])
/-- Certified rational Taylor enclosure `17` for `wfEY`. -/
theorem wf_ey_17 : wfEY (2 : Fin 3) (209 / 3000) (999396566469 / 1000000000000) (3 /
    2500000000000) (69645644951 / 1000000000000) (1 / 2000000000000) :=
  wf_ey_mk (2 : Fin 3) _ _ _ _ _ (by simp; norm_num [Nat.factorial])
/-- Certified rational Taylor enclosure `18` for `wfEY`. -/
theorem wf_ey_18 : wfEY (0 : Fin 3) (150479 / 250000) (919943268361 / 1000000000000) (41 /
    10000000000000) (144371812159 / 250000000000) (1 / 625000000000) :=
  wf_ey_mk (0 : Fin 3) _ _ _ _ _ (by simp; norm_num [Nat.factorial])
/-- Certified rational Taylor enclosure `19` for `wfEY`. -/
theorem wf_ey_19 : wfEY (0 : Fin 3) (601919 / 1000000) (919942885767 / 1000000000000) (1 /
    250000000000) (288745004233 / 500000000000) (17 / 10000000000000) :=
  wf_ey_mk (0 : Fin 3) _ _ _ _ _ (by simp; norm_num [Nat.factorial])
/-- Certified rational Taylor enclosure `20` for `wfEY`. -/
theorem wf_ey_20 : wfEY (0 : Fin 3) (12790271 / 18000000) (113273781577 / 125000000000) (51 /
    10000000000000) (676694286701 / 1000000000000) (1 / 500000000000) :=
  wf_ey_mk (0 : Fin 3) _ _ _ _ _ (by simp; norm_num [Nat.factorial])
/-- Certified rational Taylor enclosure `21` for `wfEY`. -/
theorem wf_ey_21 : wfEY (0 : Fin 3) (4627 / 18000) (482496000539 / 500000000000) (19 /
    10000000000000) (252529332183 / 1000000000000) (1 / 2500000000000) :=
  wf_ey_mk (0 : Fin 3) _ _ _ _ _ (by simp; norm_num [Nat.factorial])
/-- Certified rational Taylor enclosure `22` for `wfEY`. -/
theorem wf_ey_22 : wfEY (0 : Fin 3) (716693 / 500000) (204947003229 / 250000000000) (769 /
    10000000000000) (324988674989 / 250000000000) (171 / 10000000000000) :=
  wf_ey_mk (0 : Fin 3) _ _ _ _ _ (by simp; norm_num [Nat.factorial])
/-- Certified rational Taylor enclosure `23` for `wfEY`. -/
theorem wf_ey_23 : wfEY (0 : Fin 3) (1433389 / 1000000) (102473458997 / 125000000000) (767 /
    10000000000000) (1299957159319 / 1000000000000) (87 / 5000000000000) :=
  wf_ey_mk (0 : Fin 3) _ _ _ _ _ (by simp; norm_num [Nat.factorial])
/-- Certified rational Taylor enclosure `24` for `wfEY`. -/
theorem wf_ey_24 : wfEY (0 : Fin 3) (716693 / 1000000) (452710727997 / 500000000000) (1 /
    200000000000) (341119991033 / 500000000000) (1 / 500000000000) :=
  wf_ey_mk (0 : Fin 3) _ _ _ _ _ (by simp; norm_num [Nat.factorial])
/-- Certified rational Taylor enclosure `25` for `wfEY`. -/
theorem wf_ey_25 : wfEY (0 : Fin 3) (15953 / 62500) (482616919733 / 500000000000) (1 /
    500000000000) (250784836971 / 1000000000000) (7 / 10000000000000) :=
  wf_ey_mk (0 : Fin 3) _ _ _ _ _ (by simp; norm_num [Nat.factorial])
/-- Certified rational Taylor enclosure `26` for `wfEY`. -/
theorem wf_ey_26 : wfEY (0 : Fin 3) (255251 / 1000000) (241308359509 / 250000000000) (1 /
    500000000000) (3918558323 / 15625000000) (7 / 10000000000000) :=
  wf_ey_mk (0 : Fin 3) _ _ _ _ _ (by simp; norm_num [Nat.factorial])
/-- Certified rational Taylor enclosure `27` for `wfEY`. -/
theorem wf_ey_27 : wfEY (0 : Fin 3) (1765753 / 6000000) (480011730097 / 500000000000) (21 /
    10000000000000) (288369778653 / 1000000000000) (1 / 2500000000000) :=
  wf_ey_mk (0 : Fin 3) _ _ _ _ _ (by simp; norm_num [Nat.factorial])
/-- Certified rational Taylor enclosure `28` for `wfEY`. -/
theorem wf_ey_28 : wfEY (0 : Fin 3) (10367 / 62500) (977267622403 / 1000000000000) (1 /
    625000000000) (8198972107 / 50000000000) (1 / 2000000000000) :=
  wf_ey_mk (0 : Fin 3) _ _ _ _ _ (by simp; norm_num [Nat.factorial])
/-- Certified rational Taylor enclosure `29` for `wfEY`. -/
theorem wf_ey_29 : wfEY (0 : Fin 3) (1327 / 8000) (30539600499 / 31250000000) (1 / 625000000000)
    (81991186971 / 500000000000) (3 / 10000000000000) :=
  wf_ey_mk (0 : Fin 3) _ _ _ _ _ (by simp; norm_num [Nat.factorial])
/-- Certified rational Taylor enclosure `30` for `wfEY`. -/
theorem wf_ey_30 : wfEY (0 : Fin 3) (10367 / 125000) (988568471277 / 1000000000000) (9 /
    10000000000000) (16492209799 / 200000000000) (3 / 10000000000000) :=
  wf_ey_mk (0 : Fin 3) _ _ _ _ _ (by simp; norm_num [Nat.factorial])
/-- Certified rational Taylor enclosure `31` for `wfEY`. -/
theorem wf_ey_31 : wfEY (1 : Fin 3) (303373 / 1000000) (494770486517 / 500000000000) (11 /
    5000000000000) (150891863359 / 500000000000) (1 / 2500000000000) :=
  wf_ey_mk (1 : Fin 3) _ _ _ _ _ (by simp; norm_num [Nat.factorial])
/-- Certified rational Taylor enclosure `32` for `wfEY`. -/
theorem wf_ey_32 : wfEY (1 : Fin 3) (18961 / 62500) (989540870149 / 1000000000000) (21 /
    10000000000000) (301786695341 / 1000000000000) (7 / 10000000000000) :=
  wf_ey_mk (1 : Fin 3) _ _ _ _ _ (by simp; norm_num [Nat.factorial])
/-- Certified rational Taylor enclosure `33` for `wfEY`. -/
theorem wf_ey_33 : wfEY (1 : Fin 3) (119383 / 375000) (494513655993 / 500000000000) (11 /
    5000000000000) (316604851647 / 1000000000000) (7 / 10000000000000) :=
  wf_ey_mk (1 : Fin 3) _ _ _ _ _ (by simp; norm_num [Nat.factorial])
/-- Certified rational Taylor enclosure `34` for `wfEY`. -/
theorem wf_ey_34 : wfEY (1 : Fin 3) (84251 / 200000) (985506471417 / 1000000000000) (31 /
    10000000000000) (209097418111 / 500000000000) (1 / 1250000000000) :=
  wf_ey_mk (1 : Fin 3) _ _ _ _ _ (by simp; norm_num [Nat.factorial])
/-- Certified rational Taylor enclosure `35` for `wfEY`. -/
theorem wf_ey_35 : wfEY (1 : Fin 3) (210629 / 500000) (985506368951 / 1000000000000) (31 /
    10000000000000) (418197792741 / 1000000000000) (9 / 10000000000000) :=
  wf_ey_mk (1 : Fin 3) _ _ _ _ _ (by simp; norm_num [Nat.factorial])
/-- Certified rational Taylor enclosure `36` for `wfEY`. -/
theorem wf_ey_36 : wfEY (1 : Fin 3) (84251 / 400000) (992726785887 / 1000000000000) (19 /
    10000000000000) (41972119729 / 200000000000) (1 / 2500000000000) :=
  wf_ey_mk (1 : Fin 3) _ _ _ _ _ (by simp; norm_num [Nat.factorial])
/-- Certified rational Taylor enclosure `37` for `wfEY`. -/
theorem wf_ey_37 : wfEY (1 : Fin 3) (236413 / 1000000) (495920012303 / 500000000000) (9 /
    5000000000000) (14715445043 / 62500000000) (1 / 2500000000000) :=
  wf_ey_mk (1 : Fin 3) _ _ _ _ _ (by simp; norm_num [Nat.factorial])
/-- Certified rational Taylor enclosure `38` for `wfEY`. -/
theorem wf_ey_38 : wfEY (1 : Fin 3) (3694 / 15625) (495919960741 / 500000000000) (1 /
    625000000000) (14715631013 / 62500000000) (3 / 10000000000000) :=
  wf_ey_mk (1 : Fin 3) _ _ _ _ _ (by simp; norm_num [Nat.factorial])
/-- Certified rational Taylor enclosure `39` for `wfEY`. -/
theorem wf_ey_39 : wfEY (1 : Fin 3) (26707 / 93750) (990175574497 / 1000000000000) (1 /
    500000000000) (70868249761 / 250000000000) (7 / 10000000000000) :=
  wf_ey_mk (1 : Fin 3) _ _ _ _ _ (by simp; norm_num [Nat.factorial])
/-- Certified rational Taylor enclosure `40` for `wfEY`. -/
theorem wf_ey_40 : wfEY (1 : Fin 3) (681079 / 500000) (119236025753 / 125000000000) (21 /
    2500000000000) (1330505129833 / 1000000000000) (3 / 500000000000) :=
  wf_ey_mk (1 : Fin 3) _ _ _ _ _ (by simp; norm_num [Nat.factorial])
/-- Certified rational Taylor enclosure `41` for `wfEY`. -/
theorem wf_ey_41 : wfEY (1 : Fin 3) (1362161 / 1000000) (476944053423 / 500000000000) (87 /
    10000000000000) (665253995749 / 500000000000) (59 / 10000000000000) :=
  wf_ey_mk (1 : Fin 3) _ _ _ _ _ (by simp; norm_num [Nat.factorial])
/-- Certified rational Taylor enclosure `42` for `wfEY`. -/
theorem wf_ey_42 : wfEY (1 : Fin 3) (681079 / 1000000) (195334401069 / 200000000000) (9 /
    2000000000000) (336551822011 / 500000000000) (9 / 5000000000000) :=
  wf_ey_mk (1 : Fin 3) _ _ _ _ _ (by simp; norm_num [Nat.factorial])
/-- Certified rational Taylor enclosure `43` for `wfEY`. -/
theorem wf_ey_43 : wfEY (1 : Fin 3) (8743 / 200000) (998486100653 / 1000000000000) (9 /
    10000000000000) (4368190159 / 100000000000) (3 / 5000000000000) :=
  wf_ey_mk (1 : Fin 3) _ _ _ _ _ (by simp; norm_num [Nat.factorial])
/-- Certified rational Taylor enclosure `44` for `wfEY`. -/
theorem wf_ey_44 : wfEY (1 : Fin 3) (21859 / 500000) (998485996839 / 1000000000000) (3 /
    5000000000000) (5460612131 / 125000000000) (1 / 2000000000000) :=
  wf_ey_mk (1 : Fin 3) _ _ _ _ _ (by simp; norm_num [Nat.factorial])
/-- Certified rational Taylor enclosure `45` for `wfEY`. -/
theorem wf_ey_45 : wfEY (1 : Fin 3) (461077 / 3000000) (198937518129 / 200000000000) (3 /
    2500000000000) (7664186631 / 50000000000) (7 / 10000000000000) :=
  wf_ey_mk (1 : Fin 3) _ _ _ _ _ (by simp; norm_num [Nat.factorial])
/-- Certified rational Taylor enclosure `46` for `wfEY`. -/
theorem wf_ey_46 : wfEY (1 : Fin 3) (209 / 6000) (998793497071 / 1000000000000) (1 /
    2500000000000) (17406157923 / 500000000000) (1 / 5000000000000) :=
  wf_ey_mk (1 : Fin 3) _ _ _ _ _ (by simp; norm_num [Nat.factorial])
/-- Certified rational Taylor enclosure `47` for `wfEY`. -/
theorem wf_ey_47 : wfEY (1 : Fin 3) (43371 / 250000) (994005541617 / 1000000000000) (3 /
    2000000000000) (172963507637 / 1000000000000) (1 / 2500000000000) :=
  wf_ey_mk (1 : Fin 3) _ _ _ _ _ (by simp; norm_num [Nat.factorial])
/-- Certified rational Taylor enclosure `48` for `wfEY`. -/
theorem wf_ey_48 : wfEY (1 : Fin 3) (173487 / 1000000) (248501359567 / 250000000000) (13 /
    10000000000000) (172966489653 / 1000000000000) (3 / 5000000000000) :=
  wf_ey_mk (1 : Fin 3) _ _ _ _ _ (by simp; norm_num [Nat.factorial])
/-- Certified rational Taylor enclosure `49` for `wfEY`. -/
theorem wf_ey_49 : wfEY (1 : Fin 3) (1520461 / 6000000) (991255926607 / 1000000000000) (1 /
    500000000000) (315375783 / 1250000000) (1 / 2500000000000) :=
  wf_ey_mk (1 : Fin 3) _ _ _ _ _ (by simp; norm_num [Nat.factorial])
/-- Certified rational Taylor enclosure `50` for `wfEY`. -/
theorem wf_ey_50 : wfEY (1 : Fin 3) (1105411 / 500000) (185248119827 / 200000000000) (17 /
    1250000000000) (2128246436819 / 1000000000000) (3 / 200000000000) :=
  wf_ey_mk (1 : Fin 3) _ _ _ _ _ (by simp; norm_num [Nat.factorial])
/-- Certified rational Taylor enclosure `51` for `wfEY`. -/
theorem wf_ey_51 : wfEY (1 : Fin 3) (88433 / 40000) (57890031427 / 62500000000) (69 /
    5000000000000) (106412460777 / 50000000000) (153 / 10000000000000) :=
  wf_ey_mk (1 : Fin 3) _ _ _ _ _ (by simp; norm_num [Nat.factorial])
/-- Certified rational Taylor enclosure `52` for `wfEY`. -/
theorem wf_ey_52 : wfEY (1 : Fin 3) (1105411 / 1000000) (192482788751 / 200000000000) (9 /
    1250000000000) (21690086779 / 20000000000) (39 / 10000000000000) :=
  wf_ey_mk (1 : Fin 3) _ _ _ _ _ (by simp; norm_num [Nat.factorial])
/-- Certified rational Taylor enclosure `53` for `wfEY`. -/
theorem wf_ey_53 : wfEY (1 : Fin 3) (3371 / 62500) (499066233349 / 500000000000) (3 /
    5000000000000) (53885620671 / 1000000000000) (1 / 2500000000000) :=
  wf_ey_mk (1 : Fin 3) _ _ _ _ _ (by simp; norm_num [Nat.factorial])
/-- Certified rational Taylor enclosure `54` for `wfEY`. -/
theorem wf_ey_54 : wfEY (1 : Fin 3) (53939 / 1000000) (24953309073 / 25000000000) (1 /
    2000000000000) (53888615069 / 1000000000000) (3 / 5000000000000) :=
  wf_ey_mk (1 : Fin 3) _ _ _ _ _ (by simp; norm_num [Nat.factorial])
/-- Certified rational Taylor enclosure `55` for `wfEY`. -/
theorem wf_ey_55 : wfEY (1 : Fin 3) (952817 / 6000000) (124313928841 / 125000000000) (7 /
    5000000000000) (158366633407 / 1000000000000) (7 / 10000000000000) :=
  wf_ey_mk (1 : Fin 3) _ _ _ _ _ (by simp; norm_num [Nat.factorial])
/-- Certified rational Taylor enclosure `56` for `wfEY`. -/
theorem wf_ey_56 : wfEY (1 : Fin 3) (1 / 2) (61426287409 / 62500000000) (17 / 5000000000000)
    (123923186421 / 250000000000) (1 / 1000000000000) :=
  wf_ey_mk (1 : Fin 3) _ _ _ _ _ (by simp; norm_num [Nat.factorial])
/-- Certified rational Taylor enclosure `57` for `wfEY`. -/
theorem wf_ey_57 : wfEY (1 : Fin 3) (1 / 6) (994240423817 / 1000000000000) (7 / 5000000000000)
    (166186239921 / 1000000000000) (3 / 10000000000000) :=
  wf_ey_mk (1 : Fin 3) _ _ _ _ _ (by simp; norm_num [Nat.factorial])
/-- Certified rational Taylor enclosure `58` for `wfEY`. -/
theorem wf_ey_58 : wfEY (2 : Fin 3) (250181 / 1000000) (498917347239 / 500000000000) (27 /
    10000000000000) (49982008599 / 200000000000) (3 / 5000000000000) :=
  wf_ey_mk (2 : Fin 3) _ _ _ _ _ (by simp; norm_num [Nat.factorial])
/-- Certified rational Taylor enclosure `59` for `wfEY`. -/
theorem wf_ey_59 : wfEY (2 : Fin 3) (31273 / 125000) (997834668541 / 1000000000000) (3 /
    1000000000000) (249913036499 / 1000000000000) (3 / 5000000000000) :=
  wf_ey_mk (2 : Fin 3) _ _ _ _ _ (by simp; norm_num [Nat.factorial])
/-- Certified rational Taylor enclosure `60` for `wfEY`. -/
theorem wf_ey_60 : wfEY (2 : Fin 3) (218819 / 750000) (997475296223 / 1000000000000) (1 /
    312500000000) (291390209391 / 1000000000000) (1 / 1250000000000) :=
  wf_ey_mk (2 : Fin 3) _ _ _ _ _ (by simp; norm_num [Nat.factorial])
/-- Certified rational Taylor enclosure `61` for `wfEY`. -/
theorem wf_ey_61 : wfEY (2 : Fin 3) (223811 / 1000000) (499031352219 / 500000000000) (13 /
    5000000000000) (44718827181 / 200000000000) (1 / 1250000000000) :=
  wf_ey_mk (2 : Fin 3) _ _ _ _ _ (by simp; norm_num [Nat.factorial])
/-- Certified rational Taylor enclosure `62` for `wfEY`. -/
theorem wf_ey_62 : wfEY (2 : Fin 3) (111907 / 500000) (31189458703 / 31250000000) (29 /
    10000000000000) (223597130093 / 1000000000000) (7 / 10000000000000) :=
  wf_ey_mk (2 : Fin 3) _ _ _ _ _ (by simp; norm_num [Nat.factorial])
/-- Certified rational Taylor enclosure `63` for `wfEY`. -/
theorem wf_ey_63 : wfEY (2 : Fin 3) (835721 / 3000000) (997589253631 / 1000000000000) (17 /
    5000000000000) (278237746361 / 1000000000000) (9 / 10000000000000) :=
  wf_ey_mk (2 : Fin 3) _ _ _ _ _ (by simp; norm_num [Nat.factorial])
/-- Certified rational Taylor enclosure `64` for `wfEY`. -/
theorem wf_ey_64 : wfEY (2 : Fin 3) (135329 / 500000) (124707209333 / 125000000000) (33 /
    10000000000000) (270340891563 / 1000000000000) (1 / 1250000000000) :=
  wf_ey_mk (2 : Fin 3) _ _ _ _ _ (by simp; norm_num [Nat.factorial])
/-- Certified rational Taylor enclosure `65` for `wfEY`. -/
theorem wf_ey_65 : wfEY (2 : Fin 3) (270661 / 1000000) (249414412183 / 250000000000) (1 /
    312500000000) (33792985567 / 125000000000) (1 / 1250000000000) :=
  wf_ey_mk (2 : Fin 3) _ _ _ _ _ (by simp; norm_num [Nat.factorial])
/-- Certified rational Taylor enclosure `66` for `wfEY`. -/
theorem wf_ey_66 : wfEY (2 : Fin 3) (1811983 / 6000000) (997386814271 / 1000000000000) (17 /
    5000000000000) (75400601811 / 250000000000) (9 / 10000000000000) :=
  wf_ey_mk (2 : Fin 3) _ _ _ _ _ (by simp; norm_num [Nat.factorial])

end Papers.arxiv_2510_17551
end
