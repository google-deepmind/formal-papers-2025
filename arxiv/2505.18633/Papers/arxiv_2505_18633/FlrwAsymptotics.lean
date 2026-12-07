module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Makoto Nakamura, Takuma Yoshizumi,
   "Nonexistence of global weak solutions of Klein-Gordon equations with gauge variant
   semilinear terms in Friedmann-Lemaître-Robertson-Walker spacetimes", arXiv:2505.18633 (v1),
   https://arxiv.org/abs/2505.18633v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_18633.Defs
import Papers.arxiv_2505_18633.FlrwScale
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# FLRW Threshold Finiteness and Test-Integral Asymptotics

This module establishes the curved-mass sign bounds, finiteness of the initial-data threshold $S$,
and decay of the test-function integrals $\mathrm{II}'_R$ and $\mathrm{III}'_R$ in the Minkowski,
expanding, and contracting FLRW regimes, together with the algebraic reductions `(A1)–(A6)` and
`(B1)–(B6)` characterizing the critical exponent $p_0$.

## Main declarations

* `Papers.arxiv_2505_18633.FlrwAsymptoticConditions`: bundled curved-mass sign, threshold
  boundedness, and test-integral decay conditions required for nonexistence of global weak
  solutions.
* `Papers.arxiv_2505_18633.flrw_case1_satisfies`: verification of `FlrwAsymptoticConditions`
  and $S = 0$ in Minkowski spacetime ($H = 0$).
* `Papers.arxiv_2505_18633.flrw_case2_satisfies`: verification of `FlrwAsymptoticConditions` in
  the expanding regime ($H > 0$, $\sigma > -1$).
* `Papers.arxiv_2505_18633.cor3_case3_exponent_equiv`: exact algebraic equivalences `(A1)–(A6)`
  and `(B1)–(B6)` reducing the contracting-regime decay exponents to $1 < p < p_0$ with
  $\sigma < -1 - 2/n$.
* `Papers.arxiv_2505_18633.flrw_case3_satisfies`: verification of `FlrwAsymptoticConditions` in
  the contracting regime ($H < 0$, $\sigma < -1 - 2/n$, $1 < p < p_0$).

## Source correspondence

* `arXiv:2505.18633v1`, Section 1 (`(1.22)`), and Section 3 (`(1.21)`, `(A1)–(A6)`,
  `(B1)–(B6)`).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2505_18633

open Filter MeasureTheory Set
open scoped Topology

/-! ### Private algebraic helpers -/

private lemma affine_rpow_le_poly {c t e : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) :
    (1 + c * t) ^ e ≤ (1 + c) ^ Nat.ceil e * (1 + t) ^ Nat.ceil e := by
  calc (1 + c * t) ^ e
      ≤ (1 + c * t) ^ Nat.ceil e := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by nlinarith) (Nat.le_ceil e)
    _ ≤ ((1 + c) * (1 + t)) ^ Nat.ceil e := pow_le_pow_left₀ (by nlinarith) (by nlinarith) _
    _ = (1 + c) ^ Nat.ceil e * (1 + t) ^ Nat.ceil e := mul_pow _ _ _

private lemma affine_rpow_le_rpow_mul {c R e : ℝ} (hc : 0 ≤ c) (hR : 1 ≤ R) (he : 0 ≤ e) :
    (1 + c * R) ^ e ≤ (1 + c) ^ e * R ^ e := by
  rw [← Real.mul_rpow (by linarith) (zero_le_one.trans hR)]
  exact Real.rpow_le_rpow (by positivity) (by nlinarith) he

/-! ### Asymptotics and threshold finiteness for FLRW regimes -/

/-- Bundle of the curved-mass sign conditions, threshold boundedness ($S < \infty$), and
test-function decay limits required for nonexistence of global weak solutions. -/
@[expose] def FlrwAsymptoticConditions (n : ℕ) (lam p c r₀ θ N : ℝ)
    (a MsqReal : ℝ → ℝ) : Prop :=
  (∀ t ≥ 0, MsqReal t ≤ 0) ∧
  (∀ t ≥ 0, 0 ≤ N ^ 2 + MsqReal t) ∧
  BddAbove (Set.range fun t : Ioi (0 : ℝ) ↦
    Real.exp (-c * N * t.1) *
      ((N ^ 2 + MsqReal t.1) / ((1 - θ) * nlkgCoeffB n lam p c r₀ a t.1)) ^
        (1 / (p - 1))) ∧
  Filter.Tendsto (fun R ↦ R ^ (-2 : ℝ) * testDecayTerm1 n c r₀ a R ^ (1 / (p / (p - 1))))
    Filter.atTop (nhds 0) ∧
  Filter.Tendsto
    (fun R ↦ R ^ (-2 : ℝ) * testDecayTerm2 n c r₀ (p / (p - 1)) a R ^ (1 / (p / (p - 1))))
    Filter.atTop (nhds 0)

private lemma tendsto_rpow_decay_of_eventually_le {F : ℝ → ℝ} (C : ℝ) {α q : ℝ}
    (hq : 0 < q) (hC : 0 ≤ C) (hα : -2 + α * q < 0)
    (hF : ∀ᶠ R in Filter.atTop, 0 ≤ F R ∧ F R ≤ C * R ^ α) :
    Filter.Tendsto (fun R ↦ R ^ (-2 : ℝ) * F R ^ q) Filter.atTop (nhds 0) := by
  have hlim : Filter.Tendsto (fun R : ℝ ↦ C ^ q * R ^ (-2 + α * q)) Filter.atTop (nhds 0) := by
    have hneg : 0 < -(-2 + α * q) := by linarith
    simpa [mul_zero] using (tendsto_rpow_neg_atTop hneg).const_mul (C ^ q)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ), hF] with R hR ⟨hF0, _⟩
    exact mul_nonneg (Real.rpow_nonneg hR.le _) (Real.rpow_nonneg hF0 _)
  · filter_upwards [eventually_gt_atTop (0 : ℝ), hF] with R hR ⟨_, hFC⟩
    have h1 : F R ^ q ≤ (C * R ^ α) ^ q := Real.rpow_le_rpow (by positivity) hFC hq.le
    rw [Real.mul_rpow hC (Real.rpow_nonneg hR.le _), ← Real.rpow_mul hR.le] at h1
    calc R ^ (-2 : ℝ) * F R ^ q
        ≤ R ^ (-2 : ℝ) * (C ^ q * R ^ (α * q)) :=
          mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hR.le _)
      _ = C ^ q * (R ^ (-2 : ℝ) * R ^ (α * q)) := by ring
      _ = C ^ q * R ^ (-2 + α * q) := by rw [← Real.rpow_add hR]

private lemma tendsto_rpow_log_decay_of_eventually_le {n : ℕ} {F : ℝ → ℝ} (C : ℝ) {α q : ℝ}
    (hq : 0 < q) (hC : 0 ≤ C) (hα : -2 + α * q < 0)
    (hF : ∀ᶠ R in Filter.atTop, 0 ≤ F R ∧ F R ≤ C * R ^ α * Real.log R ^ n) :
    Filter.Tendsto (fun R ↦ R ^ (-2 : ℝ) * F R ^ q) Filter.atTop (nhds 0) := by
  by_cases hn0 : n = 0
  · subst hn0; refine tendsto_rpow_decay_of_eventually_le C hq hC hα ?_
    filter_upwards [hF] with R hR; simpa using hR
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    set ε : ℝ := (2 - α * q) / (2 * (n : ℝ) * q)
    have hε : 0 < ε := div_pos (by linarith) (by positivity)
    have hα' : -2 + (α + (n : ℝ) * ε) * q < 0 := by
      have : (n : ℝ) * ε * q = (2 - α * q) / 2 := by dsimp [ε]; field_simp [hn_pos.ne', hq.ne']
      linarith
    refine tendsto_rpow_decay_of_eventually_le (C * (ε⁻¹) ^ n) hq
      (mul_nonneg hC (pow_nonneg (inv_nonneg.mpr hε.le) n)) hα' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ), hF] with R hR1 ⟨hF0, hFC⟩
    refine ⟨hF0, ?_⟩
    have hlog_le : Real.log R ≤ ε⁻¹ * R ^ ε := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hR1) ε)
      rw [Real.log_rpow (zero_lt_one.trans hR1)] at h1
      have h2 : ε * Real.log R ≤ R ^ ε := by linarith
      calc Real.log R = ε⁻¹ * (ε * Real.log R) := by field_simp [hε.ne']
        _ ≤ ε⁻¹ * R ^ ε := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hε.le)
    have hpow : Real.log R ^ n ≤ (ε⁻¹ * R ^ ε) ^ n :=
      pow_le_pow_left₀ (Real.log_nonneg hR1.le) hlog_le n
    rw [mul_pow, ← Real.rpow_natCast (R ^ ε), ← Real.rpow_mul (zero_lt_one.trans hR1).le,
      mul_comm ε (n : ℝ)] at hpow
    calc F R ≤ C * R ^ α * Real.log R ^ n := hFC
      _ ≤ C * R ^ α * ((ε⁻¹) ^ n * R ^ ((n : ℝ) * ε)) :=
        mul_le_mul_of_nonneg_left hpow
          (mul_nonneg hC (Real.rpow_nonneg (zero_lt_one.trans hR1).le _))
      _ = C * (ε⁻¹) ^ n * (R ^ α * R ^ ((n : ℝ) * ε)) := by ring
      _ = C * (ε⁻¹) ^ n * R ^ (α + (n : ℝ) * ε) := by
        rw [← Real.rpow_add (zero_lt_one.trans hR1)]

private lemma testDecayTerm1_nonneg {n : ℕ} {c r₀ R : ℝ} {a : ℝ → ℝ}
    (hR : 0 < R) (ha_pos : ∀ t ≥ 0, 0 < a t) (hr_pos : ∀ t ≥ 0, 0 < charRadius c a r₀ t) :
    0 ≤ testDecayTerm1 n c r₀ a R := by
  rw [testDecayTerm1_def]
  refine mul_nonneg (unitBallVol_pos n).le
    (intervalIntegral.integral_nonneg (by linarith) fun t ht ↦ ?_)
  have ht0 : 0 ≤ t := le_trans (by positivity) ht.1
  exact mul_nonneg (pow_nonneg (le_min hR.le (hr_pos t ht0).le) n)
    (Real.rpow_nonneg (ha_pos t ht0).le _)

private lemma testDecayTerm1_le_of_bounds {n : ℕ} {c r₀ R M_r M_a : ℝ} {a : ℝ → ℝ}
    (hR : 0 < R) (hMr : 0 ≤ M_r) (_hMa : 0 ≤ M_a)
    (ha_cont : ContinuousOn a (Icc (R / 2) R)) (ha_pos : ∀ t ≥ 0, 0 < a t)
    (hr_cont : ContinuousOn (charRadius c a r₀) (Icc (R / 2) R))
    (hr_pos : ∀ t ≥ 0, 0 < charRadius c a r₀ t)
    (hr_le : ∀ t ∈ Icc (R / 2) R, min R (charRadius c a r₀ t) ≤ M_r)
    (ha_le : ∀ t ∈ Icc (R / 2) R, a t ^ ((n : ℝ) / 2) ≤ M_a) :
    testDecayTerm1 n c r₀ a R ≤ unitBallVol n * (R / 2) * M_r ^ n * M_a := by
  have ht0 : ∀ t ∈ Icc (R / 2) R, 0 ≤ t := fun _ ht ↦ le_trans (by positivity) ht.1
  rw [testDecayTerm1_def]
  have hint : IntervalIntegrable
      (fun t ↦ (min R (charRadius c a r₀ t)) ^ n * a t ^ ((n : ℝ) / 2)) volume (R / 2) R := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    exact (((continuousOn_const.inf hr_cont).pow n).mul
      (ha_cont.rpow_const fun t ht ↦ Or.inl (ha_pos t (ht0 t ht)).ne')).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hmono := intervalIntegral.integral_mono_on (by linarith) hint intervalIntegrable_const
    fun t ht ↦ mul_le_mul
      (pow_le_pow_left₀ (le_min hR.le (hr_pos t (ht0 t ht)).le) (hr_le t ht) n)
      (ha_le t ht) (Real.rpow_nonneg (ha_pos t (ht0 t ht)).le _) (pow_nonneg hMr n)
  rw [intervalIntegral.integral_const, smul_eq_mul, show R - R / 2 = R / 2 by ring] at hmono
  exact (mul_le_mul_of_nonneg_left hmono (unitBallVol_pos n).le).trans_eq (by ring)

private lemma annulus_volumeReal_eq {n : ℕ} {R r : ℝ} (hR : 0 < R) (hr : 0 < r) :
    volume.real {x : Space n | R / 2 < ‖x‖ ∧ ‖x‖ < min R r} =
      unitBallVol n * max 0 ((min R r) ^ n - (R / 2) ^ n) := by
  by_cases hn0 : n = 0
  · subst hn0
    have hemp : {x : Space 0 | R / 2 < ‖x‖ ∧ ‖x‖ < min R r} = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx ↦ by
        have hx0 : ‖x‖ = 0 := by rw [Subsingleton.elim x 0, norm_zero]
        linarith [hx.1]
    rw [hemp, measureReal_empty, pow_zero, pow_zero, sub_self, max_self, mul_zero]
  · have hm0 : 0 < min R r := lt_min hR hr
    by_cases hle : min R r ≤ R / 2
    · have hemp : {x : Space n | R / 2 < ‖x‖ ∧ ‖x‖ < min R r} = ∅ :=
        Set.eq_empty_of_forall_notMem fun x hx ↦ by linarith [hx.1, hx.2]
      rw [hemp, measureReal_empty, max_eq_left (sub_nonpos.mpr (pow_le_pow_left₀ hm0.le hle n)),
        mul_zero]
    · push Not at hle
      have hset : {x : Space n | R / 2 < ‖x‖ ∧ ‖x‖ < min R r} =
          Metric.ball (0 : Space n) (min R r) \ Metric.closedBall (0 : Space n) (R / 2) := by
        ext x
        simp only [Set.mem_sdiff, Metric.mem_ball, Metric.mem_closedBall, dist_zero_right, not_le]
        exact ⟨fun hx ↦ ⟨hx.2, hx.1⟩, fun hx ↦ ⟨hx.2, hx.1⟩⟩
      have hsub : Metric.closedBall (0 : Space n) (R / 2) ⊆ Metric.ball (0 : Space n) (min R r) :=
        Metric.closedBall_subset_ball hle
      have hvol_ball : ∀ ρ : ℝ, 0 < ρ → volume.real (Metric.ball (0 : Space n) ρ) =
          unitBallVol n * ρ ^ n := fun ρ hρ ↦ by
        rw [unitBallVol_def, measureReal_def, measureReal_def,
          Measure.addHaar_ball_of_pos volume (0 : Space n) hρ, ENNReal.toReal_mul,
          finrank_euclideanSpace_fin, ENNReal.toReal_ofReal (pow_nonneg hρ.le n), mul_comm]
      have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
      have hnt : Nontrivial (Space n) :=
        ⟨⟨0, WithLp.toLp 2 fun _ ↦ (1 : ℝ), fun h ↦ by
          have := congr_fun (congrArg WithLp.ofLp h) ⟨0, hn_pos⟩; simp at this⟩⟩
      have hvol_cball : volume.real (Metric.closedBall (0 : Space n) (R / 2)) =
          unitBallVol n * (R / 2) ^ n := by
        rw [measureReal_def, Measure.addHaar_closedBall_eq_addHaar_ball, ← measureReal_def,
          hvol_ball (R / 2) (by linarith)]
      have hfin : volume (Metric.ball (0 : Space n) (min R r)) ≠ ⊤ :=
        measure_ball_lt_top.ne
      rw [hset, measureReal_sdiff (μ := volume) hsub measurableSet_closedBall hfin,
        hvol_ball (min R r) hm0, hvol_cball,
        max_eq_right (sub_nonneg.mpr (pow_le_pow_left₀ (by linarith) hle.le n))]
      ring

private lemma annulus_volumeReal_le {n : ℕ} {R r : ℝ} (hR : 0 < R) (hr : 0 < r) :
    volume.real {x : Space n | R / 2 < ‖x‖ ∧ ‖x‖ < min R r} ≤ unitBallVol n * R ^ n := by
  rw [annulus_volumeReal_eq hR hr]
  refine mul_le_mul_of_nonneg_left (max_le (pow_nonneg hR.le n) ?_) (unitBallVol_pos n).le
  have h1 : (min R r) ^ n ≤ R ^ n := pow_le_pow_left₀ (lt_min hR hr).le (min_le_left R r) n
  have h2 : 0 ≤ (R / 2) ^ n := pow_nonneg (by linarith) n
  linarith

private lemma annulus_volumeReal_eq_zero_of_le {n : ℕ} {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hle : r ≤ R / 2) :
    volume.real {x : Space n | R / 2 < ‖x‖ ∧ ‖x‖ < min R r} = 0 := by
  rw [annulus_volumeReal_eq hR hr]
  rw [max_eq_left (sub_nonpos.mpr (pow_le_pow_left₀ (lt_min hR hr).le
    ((min_le_right R r).trans hle) n)), mul_zero]

private lemma testDecayTerm2_le_of_split {n : ℕ} {c r₀ p' R tR M_a : ℝ} {a : ℝ → ℝ}
    (hR : 0 < R) (htR0 : 0 ≤ tR) (htR_le : tR ≤ R)
    (ha_cont : ContinuousOn a (Icc 0 R)) (ha_pos : ∀ t ≥ 0, 0 < a t)
    (hr_cont : ContinuousOn (charRadius c a r₀) (Icc 0 R))
    (hr_pos : ∀ t ≥ 0, 0 < charRadius c a r₀ t)
    (hr_mono : MonotoneOn (charRadius c a r₀) (Ici 0))
    (hr_tR : charRadius c a r₀ tR ≤ R / 2)
    (hint_a : IntervalIntegrable (fun t ↦ a t ^ ((n : ℝ) / 2 - 2 * p')) volume tR R)
    (ha_int : ∫ t in tR..R, a t ^ ((n : ℝ) / 2 - 2 * p') ≤ M_a) :
    0 ≤ testDecayTerm2 n c r₀ p' a R ∧
      testDecayTerm2 n c r₀ p' a R ≤ unitBallVol n * R ^ n * M_a := by
  rw [testDecayTerm2_def]
  have hcont_g : ContinuousOn
      (fun t ↦ (unitBallVol n * max 0 ((min R (charRadius c a r₀ t)) ^ n - (R / 2) ^ n)) *
        a t ^ ((n : ℝ) / 2 - 2 * p')) (Icc 0 R) :=
    (continuousOn_const.mul (continuousOn_const.sup
      (((continuousOn_const.inf hr_cont).pow n).sub continuousOn_const))).mul
      (ha_cont.rpow_const fun t ht ↦ Or.inl (ha_pos t ht.1).ne')
  have hint_g : ∀ u v : ℝ, u ≤ v → Icc u v ⊆ Icc 0 R →
      IntervalIntegrable
        (fun t ↦ volume.real {x : Space n | R / 2 < ‖x‖ ∧ ‖x‖ < min R (charRadius c a r₀ t)} *
          a t ^ ((n : ℝ) / 2 - 2 * p')) volume u v := fun u v huv hsub ↦ by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le huv]
    refine ((hcont_g.mono hsub).integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun
      (fun t ht ↦ ?_) measurableSet_Ioc
    rw [annulus_volumeReal_eq hR (hr_pos t (hsub (Ioc_subset_Icc_self ht)).1)]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hint_g 0 tR htR0 (Icc_subset_Icc_right htR_le))
    (hint_g tR R htR_le (Icc_subset_Icc_left htR0))
  have hzero_left : ∫ t in (0 : ℝ)..tR,
      volume.real {x : Space n | R / 2 < ‖x‖ ∧ ‖x‖ < min R (charRadius c a r₀ t)} *
        a t ^ ((n : ℝ) / 2 - 2 * p') = 0 := by
    have hcongr : EqOn
        (fun t ↦ volume.real {x : Space n | R / 2 < ‖x‖ ∧ ‖x‖ < min R (charRadius c a r₀ t)} *
          a t ^ ((n : ℝ) / 2 - 2 * p')) (fun _ ↦ 0) (uIcc 0 tR) := by
      intro t ht; rw [uIcc_of_le htR0] at ht
      have hrt : charRadius c a r₀ t ≤ R / 2 := (hr_mono ht.1 htR0 ht.2).trans hr_tR
      dsimp only; rw [annulus_volumeReal_eq_zero_of_le hR (hr_pos t ht.1) hrt, zero_mul]
    rw [intervalIntegral.integral_congr hcongr]; simp
  have hmono := intervalIntegral.integral_mono_on htR_le
    (hint_g tR R htR_le (Icc_subset_Icc_left htR0))
    (hint_a.const_mul (unitBallVol n * R ^ n)) fun t ht ↦
    mul_le_mul_of_nonneg_right (annulus_volumeReal_le hR (hr_pos t (le_trans htR0 ht.1)))
      (Real.rpow_nonneg (ha_pos t (le_trans htR0 ht.1)).le _)
  rw [intervalIntegral.integral_const_mul] at hmono
  refine ⟨intervalIntegral.integral_nonneg hR.le fun t ht ↦
    mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (ha_pos t ht.1).le _), ?_⟩
  calc ∫ t in (0 : ℝ)..R,
        volume.real {x : Space n | R / 2 < ‖x‖ ∧ ‖x‖ < min R (charRadius c a r₀ t)} *
          a t ^ ((n : ℝ) / 2 - 2 * p')
      = ∫ t in tR..R,
          volume.real {x : Space n | R / 2 < ‖x‖ ∧ ‖x‖ < min R (charRadius c a r₀ t)} *
            a t ^ ((n : ℝ) / 2 - 2 * p') := by rw [← hsplit, hzero_left, zero_add]
    _ ≤ unitBallVol n * R ^ n * ∫ t in tR..R, a t ^ ((n : ℝ) / 2 - 2 * p') := hmono
    _ ≤ unitBallVol n * R ^ n * M_a :=
      mul_le_mul_of_nonneg_left ha_int (mul_nonneg (unitBallVol_pos n).le (pow_nonneg hR.le n))

private lemma bddAbove_threshold_of_exp_poly {c N : ℝ} (C : ℝ) {k : ℕ}
    (hc : 0 < c) (hN : 0 < N)
    {f : Ioi (0 : ℝ) → ℝ}
    (hf : ∀ t : Ioi (0 : ℝ), 0 ≤ f t ∧ f t ≤ C * Real.exp (-c * N * t.1) * (1 + t.1) ^ k) :
    BddAbove (Set.range f) := by
  have hα : 0 < c * N := mul_pos hc hN
  have htend : Filter.Tendsto (fun t : ℝ ↦ C * Real.exp (-(c * N) * t) * (1 + t) ^ k)
      Filter.atTop (nhds 0) := by
    have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k : ℝ) (c * N) hα
    have h2 : Filter.Tendsto (fun t : ℝ ↦ 1 + t) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_left Filter.atTop 1 Filter.tendsto_id
    have h3 : Filter.Tendsto
        (fun t : ℝ ↦ C * Real.exp (c * N) * ((1 + t) ^ (k : ℝ) * Real.exp (-(c * N) * (1 + t))))
        Filter.atTop (nhds 0) := by
      simpa [mul_zero] using (h1.comp h2).const_mul (C * Real.exp (c * N))
    refine h3.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t _
    rw [Real.rpow_natCast, show -(c * N) * (1 + t) = -(c * N) + -(c * N) * t by ring,
      Real.exp_add]
    have hexp2 : Real.exp (c * N) * Real.exp (-(c * N)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc C * Real.exp (c * N) * ((1 + t) ^ k * (Real.exp (-(c * N)) * Real.exp (-(c * N) * t)))
        = C * (Real.exp (c * N) * Real.exp (-(c * N))) * Real.exp (-(c * N) * t) * (1 + t) ^ k := by
          ring
      _ = C * Real.exp (-(c * N) * t) * (1 + t) ^ k := by rw [hexp2, mul_one]
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp (htend.eventually_le_const zero_lt_one)
  have hcont : ContinuousOn (fun t : ℝ ↦ C * Real.exp (-(c * N) * t) * (1 + t) ^ k)
      (Icc 0 (max T 0)) := by fun_prop
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hcont
  refine ⟨max M 1, ?_⟩
  rintro _ ⟨t, rfl⟩
  refine (hf t).2.trans ?_
  rw [show -c * N * t.1 = -(c * N) * t.1 by ring]
  by_cases htT : T ≤ t.1
  · exact (hT t.1 htT).trans (le_max_right M 1)
  · push Not at htT
    exact (hM ⟨t.1, ⟨t.2.le, le_max_of_le_left htT.le⟩, rfl⟩).trans (le_max_left M 1)

private lemma bddAbove_threshold_of_poly_ar {n : ℕ} {lam p c r₀ θ N C_ar : ℝ} {k : ℕ}
    {a Msq : ℝ → ℝ}
    (hlam : 0 < lam) (hp : 1 < p) (hc : 0 < c) (hθ : θ < 1) (hN : 0 < N) (_hCar : 0 ≤ C_ar)
    (ha_pos : ∀ t ≥ 0, 0 < a t) (hr_pos : ∀ t ≥ 0, 0 < charRadius c a r₀ t)
    (hM_bounds : ∀ t ≥ 0, 0 ≤ N ^ 2 + Msq t ∧ N ^ 2 + Msq t ≤ N ^ 2)
    (har_poly : ∀ t ≥ 0, (a t * charRadius c a r₀ t ^ 2) ^ ((n : ℝ) / 2) ≤ C_ar * (1 + t) ^ k) :
    BddAbove (Set.range fun t : Ioi (0 : ℝ) ↦
      Real.exp (-c * N * t.1) *
        ((N ^ 2 + Msq t.1) / ((1 - θ) * nlkgCoeffB n lam p c r₀ a t.1)) ^ (1 / (p - 1))) := by
  have hp1 : p - 1 ≠ 0 := by linarith
  have h1θ : 0 < 1 - θ := by linarith
  have hω : 0 < unitBallVol n := unitBallVol_pos n
  set C₀ : ℝ := (N ^ 2 / ((1 - θ) * lam)) ^ (1 / (p - 1)) * unitBallVol n * C_ar
  refine bddAbove_threshold_of_exp_poly C₀ (k := k) hc hN fun t ↦ ?_
  have ht0 : 0 ≤ t.1 := t.2.le
  have har : 0 < a t.1 * charRadius c a r₀ t.1 ^ 2 :=
    mul_pos (ha_pos t.1 ht0) (sq_pos_of_pos (hr_pos t.1 ht0))
  obtain ⟨hnum0, hnumN⟩ := hM_bounds t.1 ht0
  have hb_pos : 0 < nlkgCoeffB n lam p c r₀ a t.1 :=
    nlkgCoeffB_pos hlam (ha_pos t.1 ht0) (hr_pos t.1 ht0)
  refine ⟨mul_nonneg (Real.exp_nonneg _)
    (Real.rpow_nonneg (div_nonneg hnum0 (by positivity)) _), ?_⟩
  rw [nlkgCoeffB_def]
  have hdiv : (N ^ 2 + Msq t.1) /
      ((1 - θ) * (lam / (unitBallVol n ^ (p - 1) * (a t.1 * charRadius c a r₀ t.1 ^ 2) ^
        ((n : ℝ) * (p - 1) / 2)))) =
      ((N ^ 2 + Msq t.1) / ((1 - θ) * lam)) *
        (unitBallVol n ^ (p - 1) * (a t.1 * charRadius c a r₀ t.1 ^ 2) ^
          ((n : ℝ) * (p - 1) / 2)) := by
    field_simp [h1θ.ne', hlam.ne', (Real.rpow_pos_of_pos hω _).ne',
      (Real.rpow_pos_of_pos har _).ne']
  rw [hdiv, Real.mul_rpow (div_nonneg hnum0 (by positivity)) (by positivity),
    Real.mul_rpow (Real.rpow_nonneg hω.le _) (Real.rpow_nonneg har.le _),
    ← Real.rpow_mul hω.le, ← Real.rpow_mul har.le,
    show (p - 1) * (1 / (p - 1)) = 1 by field_simp [hp1],
    show (n : ℝ) * (p - 1) / 2 * (1 / (p - 1)) = (n : ℝ) / 2 by field_simp [hp1],
    Real.rpow_one]
  have hpow_le : ((N ^ 2 + Msq t.1) / ((1 - θ) * lam)) ^ (1 / (p - 1)) ≤
      (N ^ 2 / ((1 - θ) * lam)) ^ (1 / (p - 1)) :=
    Real.rpow_le_rpow (div_nonneg hnum0 (by positivity))
      (div_le_div_of_nonneg_right hnumN (by positivity)) (by positivity)
  have h1 : Real.exp (-c * N * t.1) *
      (((N ^ 2 + Msq t.1) / ((1 - θ) * lam)) ^ (1 / (p - 1)) *
        (unitBallVol n * (a t.1 * charRadius c a r₀ t.1 ^ 2) ^ ((n : ℝ) / 2))) ≤
      Real.exp (-c * N * t.1) *
        ((N ^ 2 / ((1 - θ) * lam)) ^ (1 / (p - 1)) *
          (unitBallVol n * (C_ar * (1 + t.1) ^ k))) := by
    gcongr; exact har_poly t.1 ht0
  exact h1.trans_eq (by dsimp [C₀]; ring)

private lemma poly_ar_of_poly_a_and_r (n : ℕ) {c r₀ C_a C_r : ℝ} {k_a k_r : ℕ} {a : ℝ → ℝ}
    (hCa : 0 ≤ C_a) (ha_pos : ∀ t ≥ 0, 0 < a t)
    (hr_pos : ∀ t ≥ 0, 0 < charRadius c a r₀ t)
    (ha_poly : ∀ t ≥ 0, a t ≤ C_a * (1 + t) ^ k_a)
    (hr_poly : ∀ t ≥ 0, charRadius c a r₀ t ≤ C_r * (1 + t) ^ k_r) :
    ∀ t ≥ 0, (a t * charRadius c a r₀ t ^ 2) ^ ((n : ℝ) / 2) ≤
      (C_a * C_r ^ 2) ^ ((n : ℝ) / 2) * (1 + t) ^ ((k_a + 2 * k_r) * n) := by
  intro t ht
  have h1t : 1 ≤ 1 + t := by linarith
  have har_le : a t * charRadius c a r₀ t ^ 2 ≤ (C_a * C_r ^ 2) * (1 + t) ^ (k_a + 2 * k_r) := by
    have hr2 : charRadius c a r₀ t ^ 2 ≤ (C_r * (1 + t) ^ k_r) ^ 2 :=
      pow_le_pow_left₀ (hr_pos t ht).le (hr_poly t ht) 2
    calc a t * charRadius c a r₀ t ^ 2
        ≤ (C_a * (1 + t) ^ k_a) * (C_r * (1 + t) ^ k_r) ^ 2 :=
          mul_le_mul (ha_poly t ht) hr2 (sq_nonneg _) (mul_nonneg hCa (pow_nonneg (by linarith) _))
      _ = (C_a * C_r ^ 2) * ((1 + t) ^ k_a * (1 + t) ^ (2 * k_r)) := by
          rw [mul_pow, ← pow_mul]; ring
      _ = (C_a * C_r ^ 2) * (1 + t) ^ (k_a + 2 * k_r) := by rw [← pow_add]
  have h1 : (a t * charRadius c a r₀ t ^ 2) ^ ((n : ℝ) / 2) ≤
      ((C_a * C_r ^ 2) * (1 + t) ^ (k_a + 2 * k_r)) ^ ((n : ℝ) / 2) :=
    Real.rpow_le_rpow (mul_nonneg (ha_pos t ht).le (sq_nonneg _)) har_le (by positivity)
  rw [Real.mul_rpow (mul_nonneg hCa (sq_nonneg _)) (pow_nonneg (by linarith) _),
    ← Real.rpow_natCast (1 + t), ← Real.rpow_mul (by linarith)] at h1
  have hexp : ((k_a + 2 * k_r : ℕ) : ℝ) * ((n : ℝ) / 2) ≤ ((k_a + 2 * k_r) * n : ℕ) := by
    rw [Nat.cast_mul]; nlinarith [show (0 : ℝ) ≤ ((k_a + 2 * k_r : ℕ) : ℝ) * (n : ℝ) by positivity]
  have h2 : (1 + t) ^ (((k_a + 2 * k_r : ℕ) : ℝ) * ((n : ℝ) / 2)) ≤
      (1 + t) ^ ((k_a + 2 * k_r) * n) := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le h1t hexp
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg (mul_nonneg hCa (sq_nonneg _)) _))

private lemma tendsto_testDecayTerm1_of_mono_rpow {n : ℕ} {c r₀ p C_r C_a e_r e_a : ℝ}
    {a : ℝ → ℝ}
    (hp : 1 < p) (hCr : 0 ≤ C_r) (hCa : 0 ≤ C_a)
    (ha_cont : ContinuousOn a (Ici 0)) (ha_pos : ∀ t ≥ 0, 0 < a t)
    (ha_mono : MonotoneOn a (Ici 0))
    (hr_cont : ContinuousOn (charRadius c a r₀) (Ici 0))
    (hr_pos : ∀ t ≥ 0, 0 < charRadius c a r₀ t)
    (hr_mono : MonotoneOn (charRadius c a r₀) (Ici 0))
    (hr_R : ∀ R ≥ 1, charRadius c a r₀ R ≤ C_r * R ^ e_r)
    (ha_R : ∀ R ≥ 1, a R ^ ((n : ℝ) / 2) ≤ C_a * R ^ e_a)
    (hexp : -2 + (1 + e_r * (n : ℝ) + e_a) * (1 / (p / (p - 1))) < 0) :
    Filter.Tendsto (fun R ↦ R ^ (-2 : ℝ) * testDecayTerm1 n c r₀ a R ^ (1 / (p / (p - 1))))
      Filter.atTop (nhds 0) := by
  have hq : 0 < 1 / (p / (p - 1)) :=
    one_div_pos.mpr (div_pos (zero_lt_one.trans hp) (by linarith))
  have hω := (unitBallVol_pos n).le
  refine tendsto_rpow_decay_of_eventually_le
    (unitBallVol n * (1 / 2) * C_r ^ n * C_a) hq (by positivity) hexp ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR1
  have hR0 : 0 < R := zero_lt_one.trans_le hR1
  have ht0 : ∀ t ∈ Icc (R / 2) R, 0 ≤ t := fun _ ht ↦ le_trans (by positivity) ht.1
  refine ⟨testDecayTerm1_nonneg hR0 ha_pos hr_pos, ?_⟩
  have hle := testDecayTerm1_le_of_bounds (M_r := C_r * R ^ e_r) (M_a := C_a * R ^ e_a)
    hR0 (by positivity) (by positivity) (ha_cont.mono ht0) ha_pos (hr_cont.mono ht0) hr_pos
    (fun t ht ↦ (min_le_right R _).trans ((hr_mono (ht0 t ht) hR0.le ht.2).trans (hr_R R hR1)))
    (fun t ht ↦ (Real.rpow_le_rpow (ha_pos t (ht0 t ht)).le
      (ha_mono (ht0 t ht) hR0.le ht.2) (by positivity)).trans (ha_R R hR1))
  refine hle.trans_eq ?_
  calc unitBallVol n * (R / 2) * (C_r * R ^ e_r) ^ n * (C_a * R ^ e_a)
      = unitBallVol n * (1 / 2) * C_r ^ n * C_a *
          (R ^ (1 : ℝ) * R ^ (e_r * (n : ℝ)) * R ^ e_a) := by
        rw [mul_pow, ← Real.rpow_natCast (R ^ e_r), ← Real.rpow_mul hR0.le, Real.rpow_one]; ring
    _ = unitBallVol n * (1 / 2) * C_r ^ n * C_a * R ^ (1 + e_r * (n : ℝ) + e_a) := by
        rw [← Real.rpow_add hR0, ← Real.rpow_add hR0, add_assoc]

private lemma flrw_const_mass_bdd (n : ℕ) {lam p c r₀ θ m₀ : ℝ}
    {a Msq : ℝ → ℝ} (hp : 1 < p) (hM_eq : ∀ t, Msq t = -(m₀ ^ 2)) :
    (∀ t ≥ 0, Msq t ≤ 0) ∧ (∀ t ≥ 0, 0 ≤ |m₀| ^ 2 + Msq t) ∧
    BddAbove (Set.range fun t : Ioi (0 : ℝ) ↦
      Real.exp (-c * |m₀| * t.1) *
        ((|m₀| ^ 2 + Msq t.1) / ((1 - θ) * nlkgCoeffB n lam p c r₀ a t.1)) ^ (1 / (p - 1))) ∧
    initialDataThreshold n lam p c r₀ θ |m₀| a Msq = 0 := by
  have hp1 : p - 1 ≠ 0 := by linarith
  have hrange : (Set.range fun t : Ioi (0 : ℝ) ↦
      Real.exp (-c * |m₀| * t.1) *
        ((|m₀| ^ 2 + Msq t.1) / ((1 - θ) * nlkgCoeffB n lam p c r₀ a t.1)) ^ (1 / (p - 1))) =
      {0} := by
    ext x; simp only [Set.mem_range, Set.mem_singleton_iff]
    refine ⟨?_, fun h ↦ ⟨⟨1, zero_lt_one⟩, by
      rw [hM_eq, sq_abs, add_neg_cancel, zero_div, Real.zero_rpow (one_div_ne_zero hp1),
        mul_zero, h]⟩⟩
    rintro ⟨t, rfl⟩
    rw [hM_eq, sq_abs, add_neg_cancel, zero_div, Real.zero_rpow (one_div_ne_zero hp1), mul_zero]
  exact ⟨fun t _ ↦ by rw [hM_eq]; nlinarith [sq_nonneg m₀],
    fun t _ ↦ by rw [hM_eq, sq_abs]; ring_nf; exact le_rfl,
    by rw [hrange]; exact bddAbove_singleton,
    by rw [initialDataThreshold_def, hrange, csSup_singleton]⟩

private lemma flrw_case4_mass_bdd {n : ℕ} {lam p c r₀ θ σ H m₀ N C_ar : ℝ} {k : ℕ}
    {a : ℝ → ℝ} (hn : 1 ≤ n) (hlam : 0 < lam) (hp : 1 < p) (hc : 0 < c) (hθ : θ < 1)
    (hσH : 0 < (1 + σ) * H) (hσ_neg : σ < 0)
    (hN : N = Real.sqrt (m₀ ^ 2 - σ * ((n : ℝ) * H / (2 * c)) ^ 2))
    (hCar : 0 ≤ C_ar) (ha_pos : ∀ t ≥ 0, 0 < a t) (hr_pos : ∀ t ≥ 0, 0 < charRadius c a r₀ t)
    (har_poly : ∀ t ≥ 0, (a t * charRadius c a r₀ t ^ 2) ^ ((n : ℝ) / 2) ≤ C_ar * (1 + t) ^ k) :
    (∀ t ≥ 0, flrwCurvedMassSq n c (-(m₀ ^ 2)) σ H t ≤ 0) ∧
    (∀ t ≥ 0, 0 ≤ N ^ 2 + flrwCurvedMassSq n c (-(m₀ ^ 2)) σ H t) ∧
    BddAbove (Set.range fun t : Ioi (0 : ℝ) ↦
      Real.exp (-c * N * t.1) *
        ((N ^ 2 + flrwCurvedMassSq n c (-(m₀ ^ 2)) σ H t.1) /
          ((1 - θ) * nlkgCoeffB n lam p c r₀ a t.1)) ^ (1 / (p - 1))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hH : H ≠ 0 := by rintro rfl; simp at hσH
  have hdiff_pos : 0 < m₀ ^ 2 - σ * ((n : ℝ) * H / (2 * c)) ^ 2 := by
    have : σ * ((n : ℝ) * H / (2 * c)) ^ 2 < 0 :=
      mul_neg_of_neg_of_pos hσ_neg (sq_pos_of_ne_zero (by positivity))
    nlinarith [sq_nonneg m₀]
  have hN_pos : 0 < N := hN ▸ Real.sqrt_pos.mpr hdiff_pos
  have hN_sq : N ^ 2 = m₀ ^ 2 - σ * ((n : ℝ) * H / (2 * c)) ^ 2 := by
    rw [hN, Real.sq_sqrt hdiff_pos.le]
  have h4 := (flrwCurvedMassSq_cases (mSq := -(m₀ ^ 2)) hn hc.ne').2.2.2.1 ⟨hσH, hσ_neg⟩
  refine ⟨fun t ht ↦ by have := (h4 t ht).2; nlinarith [sq_nonneg m₀],
    fun t ht ↦ by have := (h4 t ht).1; linarith [hN_sq],
    bddAbove_threshold_of_poly_ar hlam hp hc hθ hN_pos hCar ha_pos hr_pos
      (fun t ht ↦ ⟨by have := (h4 t ht).1; linarith [hN_sq],
        by have := (h4 t ht).2; nlinarith [sq_nonneg m₀]⟩) har_poly⟩

private lemma tendsto_testDecayTerm2_of_sublinear (n : ℕ) {c r₀ p : ℝ} {a : ℝ → ℝ}
    (hp : 1 < p) (hr_pos : ∀ t ≥ 0, 0 < charRadius c a r₀ t)
    (hr_mono : MonotoneOn (charRadius c a r₀) (Ici 0))
    (hr_tend : Filter.Tendsto (fun R ↦ charRadius c a r₀ R / R) Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun R ↦ R ^ (-2 : ℝ) * testDecayTerm2 n c r₀ (p / (p - 1)) a R ^ (1 / (p / (p - 1))))
      Filter.atTop (nhds 0) := by
  have hq : 0 < 1 / (p / (p - 1)) :=
    one_div_pos.mpr (div_pos (zero_lt_one.trans hp) (by linarith))
  have hev0 : ∀ᶠ R in Filter.atTop,
      R ^ (-2 : ℝ) * testDecayTerm2 n c r₀ (p / (p - 1)) a R ^ (1 / (p / (p - 1))) = 0 := by
    have hlt_half : ∀ᶠ R in Filter.atTop, charRadius c a r₀ R / R < 1 / 2 :=
      (tendsto_order.mp hr_tend).2 (1 / 2) (by norm_num)
    filter_upwards [eventually_gt_atTop (0 : ℝ), hlt_half] with R hR hlt
    have hrR : charRadius c a r₀ R ≤ R / 2 := by have := (div_lt_iff₀ hR).mp hlt; linarith
    have ht0 : testDecayTerm2 n c r₀ (p / (p - 1)) a R = 0 := by
      rw [testDecayTerm2_def]
      have hcongr : EqOn
          (fun t ↦ volume.real {x : Space n | R / 2 < ‖x‖ ∧ ‖x‖ < min R (charRadius c a r₀ t)} *
            a t ^ ((n : ℝ) / 2 - 2 * (p / (p - 1)))) (fun _ ↦ 0) (uIcc 0 R) := by
        intro t ht; rw [uIcc_of_le hR.le] at ht
        have hrt : charRadius c a r₀ t ≤ R / 2 := (hr_mono ht.1 hR.le ht.2).trans hrR
        dsimp only; rw [annulus_volumeReal_eq_zero_of_le hR (hr_pos t ht.1) hrt, zero_mul]
      rw [intervalIntegral.integral_congr hcongr]; simp
    rw [ht0, Real.zero_rpow hq.ne', mul_zero]
  exact tendsto_const_nhds.congr' (hev0.mono fun _ h ↦ h.symm)

/-- Verification of the curved-mass bounds, vanishing threshold ($S = 0$), and test-integral
decay conditions in Minkowski spacetime ($H = 0$). -/
theorem flrw_case1_satisfies {n : ℕ} {lam p c r₀ θ a₀ σ H m₀ N : ℝ}
    (hn : 1 ≤ n) (_hlam : 0 < lam) (hp : 1 < p) (hc : 0 < c) (hr₀ : 0 < r₀)
    (_hθ : θ < 1) (ha₀ : 0 < a₀) (hH : H = 0) (hN : N = |m₀|)
    (hp_sub : n = 1 ∨ p < 1 + 2 / ((n : ℝ) - 1)) :
    FlrwAsymptoticConditions n lam p c r₀ θ N
      (flrwScale n a₀ σ H) (flrwCurvedMassSq n c (-(m₀ ^ 2)) σ H) ∧
    initialDataThreshold n lam p c r₀ θ N
      (flrwScale n a₀ σ H) (flrwCurvedMassSq n c (-(m₀ ^ 2)) σ H) = 0 := by
  set a := flrwScale n a₀ σ H
  set Msq := flrwCurvedMassSq n c (-(m₀ ^ 2)) σ H
  have hM_eq : ∀ t, Msq t = -(m₀ ^ 2) := (flrwCurvedMassSq_cases hn hc.ne').1 (Or.inl hH)
  have ha_eq : ∀ t, a t = a₀ := fun t ↦ by dsimp [a]; rw [flrwScale_def, hH]; split_ifs <;> simp
  have hp1 : p - 1 ≠ 0 := by linarith
  have hq : 0 < 1 / (p / (p - 1)) :=
    one_div_pos.mpr (div_pos (zero_lt_one.trans hp) (by linarith))
  have hexp_lt : -2 + ((n : ℝ) + 1) * (1 / (p / (p - 1))) < 0 := by
    rw [show 1 / (p / (p - 1)) = (p - 1) / p by field_simp [hp.ne', hp1]]
    by_cases hn1 : n = 1
    · subst hn1; simp only [Nat.cast_one]
      have : ((1 : ℝ) + 1) * ((p - 1) / p) < 2 := by
        rw [div_eq_mul_inv, ← mul_assoc, mul_inv_lt_iff₀ (zero_lt_one.trans hp)]; linarith
      linarith
    · have hplt : p < 1 + 2 / ((n : ℝ) - 1) := hp_sub.resolve_left hn1
      have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
        have : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
        linarith
      have h1 : p < ((n : ℝ) + 1) / ((n : ℝ) - 1) := by
        convert hplt using 1; field_simp [hn1_pos.ne']; ring
      have hplt' : ((n : ℝ) - 1) * p < (n : ℝ) + 1 := by linarith [(lt_div_iff₀ hn1_pos).mp h1]
      have h2 : ((n : ℝ) + 1) * ((p - 1) / p) < 2 := by
        rw [div_eq_mul_inv, ← mul_assoc, mul_inv_lt_iff₀ (zero_lt_one.trans hp)]; nlinarith
      linarith
  have ha_cont : ContinuousOn a (Ici 0) := (flrwScale_contDiff hn (by simp [hH])).continuousOn
  have ha_pos : ∀ t ≥ 0, 0 < a t := fun t _ ↦ by rw [ha_eq]; exact ha₀
  have hr_cont : ContinuousOn (charRadius c a r₀) (Ici 0) := by
    rw [show charRadius c a r₀ = fun t ↦ r₀ + c * t / a₀ from
      funext fun t ↦ charRadius_flrwScale_zero ha₀ hH]
    fun_prop
  have hr_pos : ∀ t ≥ 0, 0 < charRadius c a r₀ t := fun t ht ↦
    charRadius_pos hc.le ha_cont ha_pos hr₀ ht
  have hr_mono : MonotoneOn (charRadius c a r₀) (Ici 0) :=
    charRadius_mono hc.le ha_cont ha_pos r₀
  have hconst := flrw_const_mass_bdd n (lam := lam) (c := c) (r₀ := r₀) (θ := θ) (a := a) hp hM_eq
  rw [← hN] at hconst
  have hω := (unitBallVol_pos n).le
  refine ⟨⟨hconst.1, hconst.2.1, hconst.2.2.1, ?_, ?_⟩, hconst.2.2.2⟩
  · refine tendsto_rpow_decay_of_eventually_le
      (unitBallVol n * (1 / 2) * a₀ ^ ((n : ℝ) / 2)) hq (by positivity) hexp_lt ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have ht0 : ∀ t ∈ Icc (R / 2) R, 0 ≤ t := fun _ ht ↦ le_trans (by positivity) ht.1
    refine ⟨testDecayTerm1_nonneg hR ha_pos hr_pos, ?_⟩
    have hle := testDecayTerm1_le_of_bounds (M_r := R) (M_a := a₀ ^ ((n : ℝ) / 2)) hR hR.le
      (Real.rpow_nonneg ha₀.le _) (ha_cont.mono ht0) ha_pos (hr_cont.mono ht0) hr_pos
      (fun _ _ ↦ min_le_left R _) (fun t _ ↦ by rw [ha_eq])
    refine hle.trans_eq ?_
    calc unitBallVol n * (R / 2) * R ^ n * a₀ ^ ((n : ℝ) / 2)
        = unitBallVol n * (1 / 2) * a₀ ^ ((n : ℝ) / 2) * (R ^ (n : ℝ) * R ^ (1 : ℝ)) := by
          rw [Real.rpow_natCast, Real.rpow_one]; ring
      _ = unitBallVol n * (1 / 2) * a₀ ^ ((n : ℝ) / 2) * R ^ ((n : ℝ) + 1) := by
          rw [← Real.rpow_add hR]
  · set p' := p / (p - 1)
    refine tendsto_rpow_decay_of_eventually_le
      (unitBallVol n * a₀ ^ ((n : ℝ) / 2 - 2 * p')) hq (by positivity) hexp_lt ?_
    filter_upwards [eventually_ge_atTop (2 * r₀)] with R hR_ge
    have hR : 0 < R := by linarith
    have hint_a : IntervalIntegrable (fun t ↦ a t ^ ((n : ℝ) / 2 - 2 * p')) volume 0 R := by
      rw [show (fun t ↦ a t ^ ((n : ℝ) / 2 - 2 * p')) = fun _ ↦ a₀ ^ ((n : ℝ) / 2 - 2 * p') from
        funext fun t ↦ by rw [ha_eq]]
      exact intervalIntegrable_const
    have ha_int : ∫ t in (0 : ℝ)..R, a t ^ ((n : ℝ) / 2 - 2 * p') ≤
        R * a₀ ^ ((n : ℝ) / 2 - 2 * p') := by
      rw [show (fun t ↦ a t ^ ((n : ℝ) / 2 - 2 * p')) = fun _ ↦ a₀ ^ ((n : ℝ) / 2 - 2 * p') from
        funext fun t ↦ by rw [ha_eq], intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    have hsplit := testDecayTerm2_le_of_split hR le_rfl hR.le (ha_cont.mono fun _ ht ↦ ht.1) ha_pos
      (hr_cont.mono fun _ ht ↦ ht.1) hr_pos hr_mono
      (by rw [charRadius_zero]; linarith) hint_a ha_int
    refine ⟨hsplit.1, hsplit.2.trans_eq ?_⟩
    calc unitBallVol n * R ^ n * (R * a₀ ^ ((n : ℝ) / 2 - 2 * p'))
        = unitBallVol n * a₀ ^ ((n : ℝ) / 2 - 2 * p') * (R ^ (n : ℝ) * R ^ (1 : ℝ)) := by
          rw [Real.rpow_natCast, Real.rpow_one]; ring
      _ = unitBallVol n * a₀ ^ ((n : ℝ) / 2 - 2 * p') * R ^ ((n : ℝ) + 1) := by
          rw [← Real.rpow_add hR]

private lemma cor3_case2_exponent_lt {n : ℕ} {p σ : ℝ}
    (hn : 1 ≤ n) (hp : 1 < p) (hσ : -1 < σ)
    (hp_upper :
      (n = 1 ∧ 0 ≤ σ) ∨
      (n = 2 ∧ σ = -1 + 2 / (n : ℝ)) ∨
      (2 ≤ n ∧ -1 + 2 / (n : ℝ) < σ ∧
        p < (((n : ℝ) + 1) * (1 + σ) - 1) / (((n : ℝ) - 1) * (1 + σ) - 1)) ∨
      (3 ≤ n ∧ σ = -1 + 2 / (n : ℝ) ∧ p < ((n : ℝ) + 2) / ((n : ℝ) - 2)) ∨
      (n = 1 ∧ -1 < σ ∧ σ < 0 ∧ p < -(2 + σ) / σ) ∨
      (2 ≤ n ∧ -1 < σ ∧ σ < -1 + 2 / (n : ℝ) ∧ p < -(2 + σ) / σ)) :
    (σ < -1 + 2 / (n : ℝ) → -2 + (1 + 1 / (1 + σ)) * (1 / (p / (p - 1))) < 0) ∧
    (σ = -1 + 2 / (n : ℝ) → -2 + (1 + 1 / (1 + σ)) * (1 / (p / (p - 1))) < 0) ∧
    (-1 + 2 / (n : ℝ) < σ → -2 + (1 + (n : ℝ) - 1 / (1 + σ)) * (1 / (p / (p - 1))) < 0) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h1σ : 0 < 1 + σ := by linarith
  have hp1 : p - 1 ≠ 0 := by linarith
  rw [show 1 / (p / (p - 1)) = (p - 1) / p by field_simp [hp.ne', hp1]]
  refine ⟨fun hlt ↦ ?_, fun heq ↦ ?_, fun hgt ↦ ?_⟩
  · have h_id : (1 + 1 / (1 + σ)) * ((p - 1) / p) =
        ((2 + σ) * (p - 1)) / ((1 + σ) * p) := by field_simp [h1σ.ne', hp.ne']; ring
    have h1 : ((2 + σ) * (p - 1)) / ((1 + σ) * p) < 2 := by
      rw [div_lt_iff₀ (mul_pos h1σ (zero_lt_one.trans hp))]
      rcases lt_or_ge σ 0 with hσ_neg | hσ_nonneg
      · have hp_lt : p < -(2 + σ) / σ := by
          rcases hp_upper with ⟨rfl, _⟩ | ⟨rfl, heq'⟩ | ⟨_, hgt', _⟩ | ⟨_, heq', _⟩ |
            ⟨_, _, _, hp'⟩ | ⟨_, _, _, hp'⟩
          · linarith
          · norm_num at heq'; linarith
          · linarith
          · linarith
          · exact hp'
          · exact hp'
        have : p < (2 + σ) / (-σ) := by convert hp_lt using 1; field_simp [hσ_neg.ne]
        have hp_mul : (-σ) * p < 2 + σ := by linarith [(lt_div_iff₀ (by linarith : 0 < -σ)).mp this]
        nlinarith
      · nlinarith
    linarith [h_id ▸ h1]
  · rw [heq, show 1 + (-1 + 2 / (n : ℝ)) = 2 / (n : ℝ) by ring]
    have h_id : (1 + 1 / (2 / (n : ℝ))) * ((p - 1) / p) =
        ((n : ℝ) + 2) * (p - 1) / (2 * p) := by field_simp [hn_pos.ne', hp.ne']; ring
    have h1 : ((n : ℝ) + 2) * (p - 1) / (2 * p) < 2 := by
      rw [div_lt_iff₀ (by positivity)]
      rcases hp_upper with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, hgt', _⟩ | ⟨hn3, _, hp'⟩ |
        ⟨rfl, _, _, _⟩ | ⟨_, _, hlt', _⟩
      · norm_num at heq ⊢; linarith
      · norm_num; linarith
      · linarith
      · have hn3' : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn3
        have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by linarith
        have hp_mul : ((n : ℝ) - 2) * p < (n : ℝ) + 2 := by
          have := (lt_div_iff₀ hn2_pos).mp hp'; linarith
        nlinarith
      · norm_num at heq; linarith
      · linarith
    linarith [h_id ▸ h1]
  · have h_id : (1 + (n : ℝ) - 1 / (1 + σ)) * ((p - 1) / p) =
        (((n : ℝ) + 1) * (1 + σ) - 1) * (p - 1) / ((1 + σ) * p) := by
      field_simp [h1σ.ne', hp.ne']; ring
    have h1 : (((n : ℝ) + 1) * (1 + σ) - 1) * (p - 1) / ((1 + σ) * p) < 2 := by
      rw [div_lt_iff₀ (mul_pos h1σ (zero_lt_one.trans hp))]
      rcases hp_upper with ⟨rfl, _⟩ | ⟨rfl, heq'⟩ | ⟨hn2, _, hp'⟩ | ⟨_, heq', _⟩ |
        ⟨rfl, _, _, _⟩ | ⟨_, _, hlt', _⟩
      · norm_num at hgt ⊢; nlinarith
      · norm_num at heq'; linarith
      · have hden_pos : 0 < ((n : ℝ) - 1) * (1 + σ) - 1 := by
          have hn2_ge : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn2
          have h1σ_gt : 2 / (n : ℝ) < 1 + σ := by linarith
          have hmul : ((n : ℝ) - 1) * (2 / (n : ℝ)) < ((n : ℝ) - 1) * (1 + σ) :=
            mul_lt_mul_of_pos_left h1σ_gt (by linarith)
          have h2n : ((n : ℝ) - 1) * (2 / (n : ℝ)) = 2 - 2 / (n : ℝ) := by field_simp [hn_pos.ne']
          have : 2 / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hn2_ge
          linarith
        have hp_mul : (((n : ℝ) - 1) * (1 + σ) - 1) * p < ((n : ℝ) + 1) * (1 + σ) - 1 := by
          have := (lt_div_iff₀ hden_pos).mp hp'; linarith
        nlinarith
      · linarith
      · norm_num at hgt; linarith
      · linarith
    linarith [h_id ▸ h1]

/-- Verification of the curved-mass bounds, threshold boundedness ($S < \infty$), and
test-integral decay conditions in the expanding regime $H > 0$, $\sigma > -1$. -/
theorem flrw_case2_satisfies {n : ℕ} {lam p c r₀ θ a₀ σ H m₀ N : ℝ}
    (hn : 1 ≤ n) (hlam : 0 < lam) (hp : 1 < p) (hc : 0 < c) (hr₀ : 0 < r₀)
    (hθ : θ < 1) (ha₀ : 0 < a₀) (hH : 0 < H) (hσ : -1 < σ)
    (hN : (0 < σ ∧ Real.sqrt σ * (n : ℝ) * H / (2 * c) ≤ |m₀| ∧ N = |m₀|) ∨
          (σ = 0 ∧ N = |m₀|) ∨
          (-1 < σ ∧ σ < 0 ∧ N = Real.sqrt (m₀ ^ 2 - σ * ((n : ℝ) * H / (2 * c)) ^ 2)))
    (hp_upper :
      (n = 1 ∧ 0 ≤ σ) ∨
      (n = 2 ∧ σ = -1 + 2 / (n : ℝ)) ∨
      (2 ≤ n ∧ -1 + 2 / (n : ℝ) < σ ∧
        p < (((n : ℝ) + 1) * (1 + σ) - 1) / (((n : ℝ) - 1) * (1 + σ) - 1)) ∨
      (3 ≤ n ∧ σ = -1 + 2 / (n : ℝ) ∧ p < ((n : ℝ) + 2) / ((n : ℝ) - 2)) ∨
      (n = 1 ∧ -1 < σ ∧ σ < 0 ∧ p < -(2 + σ) / σ) ∨
      (2 ≤ n ∧ -1 < σ ∧ σ < -1 + 2 / (n : ℝ) ∧ p < -(2 + σ) / σ)) :
    FlrwAsymptoticConditions n lam p c r₀ θ N
      (flrwScale n a₀ σ H) (flrwCurvedMassSq n c (-(m₀ ^ 2)) σ H) := by
  set a := flrwScale n a₀ σ H
  set Msq := flrwCurvedMassSq n c (-(m₀ ^ 2)) σ H
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h1σ : 0 < 1 + σ := by linarith
  have hσ1 : σ ≠ -1 := by linarith
  have hσH : 0 < (1 + σ) * H := mul_pos h1σ hH
  set α : ℝ := (n : ℝ) * (1 + σ)
  have hα : 0 < α := mul_pos hn_pos h1σ
  have ha_cont : ContinuousOn a (Ici 0) := (flrwScale_contDiff hn hσH.le).continuousOn
  have ha_pos : ∀ t ≥ 0, 0 < a t := fun t ht ↦ flrwScale_pos hn ha₀ hσH.le ht
  have hr_mono : MonotoneOn (charRadius c a r₀) (Ici 0) :=
    charRadius_mono hc.le ha_cont ha_pos r₀
  have hr_pos : ∀ t ≥ 0, 0 < charRadius c a r₀ t := fun t ht ↦
    charRadius_pos hc.le ha_cont ha_pos hr₀ ht
  have ha_mono : MonotoneOn a (Ici 0) := by
    intro t₁ ht₁ t₂ ht₂ hle
    dsimp [a]; rw [flrwScale_eq_rpow hσ1, flrwScale_eq_rpow hσ1]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (flrwBase_pos_of_nonneg hn hσH.le ht₁).le ?_ (by positivity)) ha₀.le
    have : 0 ≤ α * H := mul_nonneg hα.le hH.le
    nlinarith
  have ha_poly : ∀ t ≥ 0,
      a t ≤ a₀ * (1 + α * H / 2) ^ Nat.ceil (2 / α) * (1 + t) ^ Nat.ceil (2 / α) := by
    intro t ht; dsimp [a]; rw [flrwScale_eq_rpow hσ1]
    have h1 := affine_rpow_le_poly (e := 2 / α) (by positivity : 0 ≤ α * H / 2) ht
    have h1' : (1 + α * H * t / 2) ^ (2 / α) ≤
        (1 + α * H / 2) ^ Nat.ceil (2 / α) * (1 + t) ^ Nat.ceil (2 / α) := by
      convert h1 using 2; ring
    exact (mul_le_mul_of_nonneg_left h1' ha₀.le).trans_eq (by ring)
  set Ca_R := (a₀ * (1 + α * H / 2) ^ (2 / α)) ^ ((n : ℝ) / 2)
  have hCa_R : 0 ≤ Ca_R := by positivity
  have ha_rpow_R : ∀ R ≥ 1, a R ^ ((n : ℝ) / 2) ≤ Ca_R * R ^ (1 / (1 + σ)) := by
    intro R hR1; have hR0 : 0 < R := zero_lt_one.trans_le hR1
    dsimp [a, Ca_R]; rw [flrwScale_eq_rpow hσ1]
    have hsub := affine_rpow_le_rpow_mul (by positivity : 0 ≤ α * H / 2) hR1
      (by positivity : 0 ≤ 2 / α)
    have hsub' : (1 + α * H * R / 2) ^ (2 / α) ≤
        (1 + α * H / 2) ^ (2 / α) * R ^ (2 / α) := by convert hsub using 2; ring
    have h1 : (a₀ * (1 + α * H * R / 2) ^ (2 / α)) ^ ((n : ℝ) / 2) ≤
        (a₀ * (1 + α * H / 2) ^ (2 / α)) ^ ((n : ℝ) / 2) * (R ^ (2 / α)) ^ ((n : ℝ) / 2) := by
      calc (a₀ * (1 + α * H * R / 2) ^ (2 / α)) ^ ((n : ℝ) / 2)
          ≤ (a₀ * ((1 + α * H / 2) ^ (2 / α) * R ^ (2 / α))) ^ ((n : ℝ) / 2) :=
            Real.rpow_le_rpow (by positivity)
              (mul_le_mul_of_nonneg_left hsub' ha₀.le) (by positivity)
        _ = (a₀ * (1 + α * H / 2) ^ (2 / α)) ^ ((n : ℝ) / 2) * (R ^ (2 / α)) ^ ((n : ℝ) / 2) := by
            rw [← mul_assoc, Real.mul_rpow (by positivity) (by positivity)]
    have hexp : (2 / α) * ((n : ℝ) / 2) = 1 / (1 + σ) := by
      dsimp [α]; field_simp [hn_pos.ne', h1σ.ne']
    rw [← Real.rpow_mul hR0.le, hexp] at h1; exact h1
  have hr_cont : ContinuousOn (charRadius c a r₀) (Ici 0) := by
    rcases lt_trichotomy σ (-1 + 2 / (n : ℝ)) with hlt | heq | hgt
    · refine ContinuousOn.congr ?_ (fun t ht ↦
        charRadius_flrwScale_power_subcrit hn ha₀ hH hσ hlt ht)
      exact continuousOn_const.add (continuousOn_const.mul (continuousOn_const.sub
        ((ha_cont.div_const a₀).rpow_const fun t ht ↦ Or.inl (div_pos (ha_pos t ht) ha₀).ne')))
    · refine ContinuousOn.congr ?_ (fun t ht ↦ charRadius_flrwScale_crit hn ha₀ hH heq ht)
      refine continuousOn_const.add (continuousOn_const.mul (Real.continuousOn_log.comp
        (by fun_prop) fun t ht ↦ ne_of_gt ?_))
      have : 0 ≤ H * t := mul_nonneg hH.le ht; linarith
    · refine ContinuousOn.congr ?_ (fun t ht ↦
        charRadius_flrwScale_power hn ha₀ hH.ne' hσ1 hgt.ne' ht
          (flrwBase_pos_of_nonneg hn hσH.le ht))
      exact continuousOn_const.add (continuousOn_const.mul (ContinuousOn.sub
        ((ha_cont.div_const a₀).rpow_const fun t ht ↦ Or.inl (div_pos (ha_pos t ht) ha₀).ne')
        continuousOn_const))
  have hsubcrit_bound : σ < -1 + 2 / (n : ℝ) →
      ∃ R_max : ℝ, 0 ≤ R_max ∧ ∀ t ≥ 0, charRadius c a r₀ t ≤ R_max := by
    intro hlt
    have hα2 : 0 < 2 - α := by
      have : α < (n : ℝ) * (2 / (n : ℝ)) := mul_lt_mul_of_pos_left (by linarith) hn_pos
      have : (n : ℝ) * (2 / (n : ℝ)) = 2 := by field_simp [hn_pos.ne']
      dsimp [α]; linarith
    set R_max : ℝ := r₀ + 2 * c / (a₀ * H * (2 - α))
    refine ⟨R_max, by positivity, fun t ht ↦ ?_⟩
    rw [charRadius_flrwScale_power_subcrit hn ha₀ hH hσ hlt ht]
    have hB1 : 1 ≤ 1 + α * H * t / 2 := le_add_of_nonneg_right (by positivity)
    have ha_div1 : 1 ≤ a t / a₀ := (one_le_div ha₀).mpr (by
      dsimp [a]; rw [flrwScale_eq_rpow hσ1]
      exact le_mul_of_one_le_right ha₀.le (Real.one_le_rpow hB1 (by positivity)))
    have hexp_neg : (n : ℝ) * (1 + σ) / 2 - 1 ≤ 0 := by dsimp [α] at hα2; linarith
    have hpow_pos : 0 ≤ (a t / a₀) ^ ((n : ℝ) * (1 + σ) / 2 - 1) :=
      Real.rpow_nonneg (by linarith) _
    have hC : 0 ≤ 2 * c / (a₀ * H * (2 - α)) := by positivity
    dsimp [R_max, a, α]; nlinarith
  set Cr_R : ℝ := r₀ + 2 * c / (a₀ * H * (α - 2)) * (1 + α * H / 2) ^ (1 - 2 / α)
  have hsupcrit_rpow : -1 + 2 / (n : ℝ) < σ →
      0 < α - 2 ∧ 0 ≤ Cr_R ∧
      ∀ R ≥ 1, charRadius c a r₀ R ≤ Cr_R * R ^ (1 - 2 / α) := by
    intro hgt
    have hα2 : 0 < α - 2 := by
      have : (n : ℝ) * (2 / (n : ℝ)) < α := mul_lt_mul_of_pos_left (by linarith) hn_pos
      have : (n : ℝ) * (2 / (n : ℝ)) = 2 := by field_simp [hn_pos.ne']
      dsimp [α]; linarith
    have hCr0 : 0 ≤ Cr_R := by dsimp [Cr_R]; positivity
    have hexp0 : 0 ≤ 1 - 2 / α := by rw [sub_nonneg, div_le_one hα]; linarith
    refine ⟨hα2, hCr0, fun R hR1 ↦ ?_⟩
    have hR0 : 0 < R := zero_lt_one.trans_le hR1
    rw [charRadius_flrwScale_power hn ha₀ hH.ne' hσ1 hgt.ne' hR0.le
      (flrwBase_pos_of_nonneg hn hσH.le hR0.le)]
    have ha_div : (a R / a₀) ^ ((n : ℝ) * (1 + σ) / 2 - 1) =
        (1 + α * H * R / 2) ^ (1 - 2 / α) := by
      dsimp [a]; rw [flrwScale_eq_rpow hσ1, mul_div_cancel_left₀ _ ha₀.ne',
        ← Real.rpow_mul (flrwBase_pos_of_nonneg hn hσH.le hR0.le).le]
      have hexp : 2 / ((n : ℝ) * (1 + σ)) * ((n : ℝ) * (1 + σ) / 2 - 1) = 1 - 2 / α := by
        dsimp [α]; field_simp [hn_pos.ne', h1σ.ne']
      rw [hexp]
    have hsub := affine_rpow_le_rpow_mul (by positivity : 0 ≤ α * H / 2) hR1 hexp0
    have hpow : (1 + α * H * R / 2) ^ (1 - 2 / α) ≤
        (1 + α * H / 2) ^ (1 - 2 / α) * R ^ (1 - 2 / α) := by convert hsub using 2; ring
    have hr0_le : r₀ ≤ r₀ * R ^ (1 - 2 / α) :=
      le_mul_of_one_le_right hr₀.le (Real.one_le_rpow hR1 hexp0)
    have hC : 0 ≤ 2 * c / (a₀ * H * (α - 2)) := by positivity
    rw [ha_div]
    calc r₀ + 2 * c / (a₀ * H * ((n : ℝ) * (1 + σ) - 2)) *
          ((1 + α * H * R / 2) ^ (1 - 2 / α) - 1)
        ≤ r₀ + 2 * c / (a₀ * H * (α - 2)) * (1 + α * H * R / 2) ^ (1 - 2 / α) := by
          dsimp [α]; nlinarith
      _ ≤ r₀ * R ^ (1 - 2 / α) +
            2 * c / (a₀ * H * (α - 2)) * ((1 + α * H / 2) ^ (1 - 2 / α) * R ^ (1 - 2 / α)) :=
          add_le_add hr0_le (mul_le_mul_of_nonneg_left hpow hC)
      _ = Cr_R * R ^ (1 - 2 / α) := by dsimp [Cr_R]; ring
  have hr_poly_and_tendsto :
      (∃ C_r : ℝ, 0 ≤ C_r ∧ ∃ k_r : ℕ, ∀ t ≥ 0, charRadius c a r₀ t ≤ C_r * (1 + t) ^ k_r) ∧
      Filter.Tendsto (fun R ↦ charRadius c a r₀ R / R) Filter.atTop (nhds 0) := by
    rcases lt_trichotomy σ (-1 + 2 / (n : ℝ)) with hlt | heq | hgt
    · obtain ⟨R_max, hRmax0, hR_max⟩ := hsubcrit_bound hlt
      refine ⟨⟨R_max, hRmax0, 0, fun t ht ↦ by simpa using hR_max t ht⟩, ?_⟩
      have hlim : Filter.Tendsto (fun R : ℝ ↦ R_max * R ^ (-1 : ℝ)) Filter.atTop (nhds 0) := by
        simpa [mul_zero] using (tendsto_rpow_neg_atTop zero_lt_one).const_mul R_max
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
        exact div_nonneg (hr_pos R hR.le).le hR.le
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
        rw [Real.rpow_neg_one, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (hR_max R hR.le) (inv_nonneg.mpr hR.le)
    · set C_log : ℝ := r₀ + c / (a₀ * H) * (1 + H)
      refine ⟨⟨r₀ + c / a₀, by positivity, 1, fun t ht ↦ ?_⟩, ?_⟩
      · rw [charRadius_flrwScale_crit hn ha₀ hH heq ht, pow_one]
        have hlog : Real.log (1 + H * t) ≤ H * t := by
          have := Real.log_le_sub_one_of_pos (show 0 < 1 + H * t by positivity); linarith
        have hmul : c / (a₀ * H) * Real.log (1 + H * t) ≤ c / a₀ * t :=
          (mul_le_mul_of_nonneg_left hlog (by positivity)).trans_eq
            (by field_simp [ha₀.ne', hH.ne'])
        nlinarith [show 0 ≤ c / a₀ by positivity]
      · have hlim : Filter.Tendsto (fun R : ℝ ↦ (r₀ + 2 * C_log) * R ^ (-1 / 2 : ℝ))
            Filter.atTop (nhds 0) := by
          rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring]
          simpa [mul_zero] using
            (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
        · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
          exact div_nonneg (hr_pos R hR.le).le hR.le
        · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR1
          have hR0 : 0 < R := zero_lt_one.trans_le hR1
          rw [charRadius_flrwScale_crit hn ha₀ hH heq hR0.le]
          have hlog : Real.log (1 + H * R) ≤ 2 * (1 + H) * R ^ (1 / 2 : ℝ) := by
            have h1 := Real.log_le_sub_one_of_pos
              (Real.rpow_pos_of_pos (show 0 < 1 + H * R by positivity) (1 / 2 : ℝ))
            rw [Real.log_rpow (by positivity)] at h1
            have h2 := affine_rpow_le_rpow_mul hH.le hR1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
            have h3 : (1 + H) ^ (1 / 2 : ℝ) ≤ 1 + H :=
              (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)).trans_eq
                (Real.rpow_one _)
            nlinarith [Real.rpow_nonneg hR0.le (1 / 2 : ℝ)]
          have hRhalf : 1 ≤ R ^ (1 / 2 : ℝ) := Real.one_le_rpow hR1 (by norm_num)
          have hmul : c / (a₀ * H) * Real.log (1 + H * R) ≤
              2 * (c / (a₀ * H) * (1 + H)) * R ^ (1 / 2 : ℝ) :=
            (mul_le_mul_of_nonneg_left hlog (by positivity)).trans_eq (by ring)
          have hr0_le : r₀ ≤ r₀ * R ^ (1 / 2 : ℝ) := le_mul_of_one_le_right hr₀.le hRhalf
          have h1 : r₀ + c / (a₀ * H) * Real.log (1 + H * R) ≤
              (r₀ + 2 * C_log) * R ^ (1 / 2 : ℝ) := by
            dsimp [C_log]; nlinarith [show 0 ≤ r₀ * R ^ (1 / 2 : ℝ) by positivity]
          calc (r₀ + c / (a₀ * H) * Real.log (1 + H * R)) / R
              ≤ ((r₀ + 2 * C_log) * R ^ (1 / 2 : ℝ)) / R := div_le_div_of_nonneg_right h1 hR0.le
            _ = (r₀ + 2 * C_log) * (R ^ (1 / 2 : ℝ) * R ^ (-1 : ℝ)) := by
                rw [Real.rpow_neg_one, div_eq_mul_inv]; ring
            _ = (r₀ + 2 * C_log) * R ^ (-1 / 2 : ℝ) := by rw [← Real.rpow_add hR0]; norm_num
    · obtain ⟨_, hCr0, hr_scale⟩ := hsupcrit_rpow hgt
      have hexp0 : 0 ≤ 1 - 2 / α := by rw [sub_nonneg, div_le_one hα]; linarith
      have hexp1 : 1 - 2 / α ≤ 1 := by
        have : 0 ≤ 2 / α := by positivity
        linarith
      refine ⟨⟨Cr_R, hCr0, 1, fun t ht ↦ ?_⟩, ?_⟩
      · rw [pow_one]
        calc charRadius c a r₀ t
            ≤ charRadius c a r₀ (1 + t) :=
              hr_mono ht (Set.mem_Ici.mpr (by linarith)) (by linarith)
          _ ≤ Cr_R * (1 + t) ^ (1 - 2 / α) := hr_scale (1 + t) (by linarith)
          _ ≤ Cr_R * (1 + t) := mul_le_mul_of_nonneg_left
                ((Real.rpow_le_rpow_of_exponent_le (by linarith) hexp1).trans_eq (Real.rpow_one _))
                hCr0
      · have hlim : Filter.Tendsto (fun R : ℝ ↦ Cr_R * R ^ (-(2 / α))) Filter.atTop (nhds 0) := by
          simpa [mul_zero] using (tendsto_rpow_neg_atTop (by positivity : 0 < 2 / α)).const_mul Cr_R
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
        · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
          exact div_nonneg (hr_pos R hR.le).le hR.le
        · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR1
          have hR0 : 0 < R := zero_lt_one.trans_le hR1
          calc charRadius c a r₀ R / R
              ≤ Cr_R * R ^ (1 - 2 / α) / R :=
                div_le_div_of_nonneg_right (hr_scale R hR1) hR0.le
            _ = Cr_R * (R ^ (1 - 2 / α) * R ^ (-1 : ℝ)) := by
                rw [Real.rpow_neg_one, div_eq_mul_inv]; ring
            _ = Cr_R * R ^ (-(2 / α)) := by rw [← Real.rpow_add hR0]; ring_nf
  obtain ⟨⟨C_r, _, k_r, hr_poly⟩, hr_tend⟩ := hr_poly_and_tendsto
  have hM_bdd : (∀ t ≥ 0, Msq t ≤ 0) ∧ (∀ t ≥ 0, 0 ≤ N ^ 2 + Msq t) ∧
      BddAbove (Set.range fun t : Ioi (0 : ℝ) ↦
        Real.exp (-c * N * t.1) *
          ((N ^ 2 + Msq t.1) / ((1 - θ) * nlkgCoeffB n lam p c r₀ a t.1)) ^ (1 / (p - 1))) := by
    have har_poly := poly_ar_of_poly_a_and_r n (by positivity) ha_pos hr_pos ha_poly hr_poly
    rcases hN with ⟨hσpos, hm_ge, rfl⟩ | ⟨rfl, rfl⟩ | ⟨_, hσneg, hN_eq⟩
    · have hN_pos : 0 < |m₀| := lt_of_lt_of_le (by positivity) hm_ge
      have hsq : σ * ((n : ℝ) * H / (2 * c)) ^ 2 ≤ m₀ ^ 2 := by
        have h1 : (Real.sqrt σ * (n : ℝ) * H / (2 * c)) ^ 2 ≤ |m₀| ^ 2 :=
          pow_le_pow_left₀ (by positivity) hm_ge 2
        rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hσpos.le, sq_abs] at h1
        convert h1 using 1; ring
      have h3 := (flrwCurvedMassSq_cases (mSq := -(m₀ ^ 2)) hn hc.ne').2.2.1 ⟨hH, hσpos⟩
      refine ⟨fun t ht ↦ by linarith [(h3 t ht).2],
        fun t ht ↦ by rw [sq_abs]; linarith [(h3 t ht).1],
        bddAbove_threshold_of_poly_ar hlam hp hc hθ hN_pos (by positivity) ha_pos hr_pos
          (fun t ht ↦ by rw [sq_abs]; exact ⟨by linarith [(h3 t ht).1], by linarith [(h3 t ht).2]⟩)
          har_poly⟩
    · have hconst := flrw_const_mass_bdd n (lam := lam) (c := c) (r₀ := r₀) (θ := θ) (a := a) hp
        ((flrwCurvedMassSq_cases (mSq := -(m₀ ^ 2)) (H := H) hn hc.ne').1 (Or.inr rfl))
      exact ⟨hconst.1, hconst.2.1, hconst.2.2.1⟩
    · exact flrw_case4_mass_bdd hn hlam hp hc hθ hσH hσneg hN_eq (by positivity) ha_pos hr_pos
        har_poly
  have hq : 0 < 1 / (p / (p - 1)) :=
    one_div_pos.mpr (div_pos (zero_lt_one.trans hp) (by linarith))
  have hexps := cor3_case2_exponent_lt hn hp hσ hp_upper
  have ht2 := tendsto_testDecayTerm2_of_sublinear n hp hr_pos hr_mono hr_tend
  have ht1 : Filter.Tendsto
      (fun R ↦ R ^ (-2 : ℝ) * testDecayTerm1 n c r₀ a R ^ (1 / (p / (p - 1))))
      Filter.atTop (nhds 0) := by
    rcases lt_trichotomy σ (-1 + 2 / (n : ℝ)) with hlt | heq | hgt
    · obtain ⟨R_max, hRmax0, hR_max⟩ := hsubcrit_bound hlt
      exact tendsto_testDecayTerm1_of_mono_rpow (e_r := 0) (e_a := 1 / (1 + σ)) hp
        hRmax0 hCa_R ha_cont ha_pos ha_mono hr_cont hr_pos hr_mono
        (fun R _ ↦ by simpa using hR_max R (by linarith)) ha_rpow_R (by simpa using hexps.1 hlt)
    · set C_log : ℝ := r₀ + c / (a₀ * H) * (1 + H)
      have hC_log : 0 ≤ C_log := by positivity
      have hω := (unitBallVol_pos n).le
      refine tendsto_rpow_log_decay_of_eventually_le (n := n)
        (unitBallVol n * (1 / 2) * C_log ^ n * Ca_R) hq (by positivity) (hexps.2.1 heq) ?_
      filter_upwards [eventually_ge_atTop (Real.exp 1)] with R hRe
      have hR1 : 1 ≤ R := le_trans (Real.one_le_exp zero_le_one) hRe
      have hR0 : 0 < R := zero_lt_one.trans_le hR1
      have ht0 : ∀ t ∈ Icc (R / 2) R, 0 ≤ t := fun _ ht ↦ le_trans (by positivity) ht.1
      have hlogR1 : 1 ≤ Real.log R := by
        rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hRe
      have hrR_le : charRadius c a r₀ R ≤ C_log * Real.log R := by
        rw [charRadius_flrwScale_crit hn ha₀ hH heq hR0.le]
        have hlog_le : Real.log (1 + H * R) ≤ (1 + H) * Real.log R := by
          have h1 : Real.log (1 + H * R) ≤ Real.log ((1 + H) * R) :=
            Real.log_le_log (by positivity) (by nlinarith)
          rw [Real.log_mul (by positivity) hR0.ne'] at h1
          have h2 : Real.log (1 + H) ≤ H := by
            have := Real.log_le_sub_one_of_pos (show 0 < 1 + H by positivity); linarith
          nlinarith
        have hr0_le : r₀ ≤ r₀ * Real.log R := le_mul_of_one_le_right hr₀.le hlogR1
        have hC : 0 ≤ c / (a₀ * H) := by positivity
        calc r₀ + c / (a₀ * H) * Real.log (1 + H * R)
            ≤ r₀ * Real.log R + c / (a₀ * H) * ((1 + H) * Real.log R) :=
              add_le_add hr0_le (mul_le_mul_of_nonneg_left hlog_le hC)
          _ = C_log * Real.log R := by dsimp [C_log]; ring
      refine ⟨testDecayTerm1_nonneg hR0 ha_pos hr_pos, ?_⟩
      have hle := testDecayTerm1_le_of_bounds (M_r := C_log * Real.log R)
        (M_a := Ca_R * R ^ (1 / (1 + σ))) hR0 (by positivity) (by positivity)
        (ha_cont.mono ht0) ha_pos (hr_cont.mono ht0) hr_pos
        (fun t ht ↦ (min_le_right R _).trans ((hr_mono (ht0 t ht) hR0.le ht.2).trans hrR_le))
        (fun t ht ↦ (Real.rpow_le_rpow (ha_pos t (ht0 t ht)).le
          (ha_mono (ht0 t ht) hR0.le ht.2) (by positivity)).trans (ha_rpow_R R hR1))
      refine hle.trans_eq ?_
      rw [mul_pow]
      have : R ^ (1 : ℝ) * R ^ (1 / (1 + σ)) = R ^ (1 + 1 / (1 + σ)) := by rw [← Real.rpow_add hR0]
      calc unitBallVol n * (R / 2) * (C_log ^ n * Real.log R ^ n) *
            (Ca_R * R ^ (1 / (1 + σ)))
          = unitBallVol n * (1 / 2) * C_log ^ n * Ca_R *
              (R ^ (1 : ℝ) * R ^ (1 / (1 + σ))) * Real.log R ^ n := by rw [Real.rpow_one]; ring
        _ = unitBallVol n * (1 / 2) * C_log ^ n * Ca_R *
              R ^ (1 + 1 / (1 + σ)) * Real.log R ^ n := by
            rw [this]
    · obtain ⟨_, hCr0, hr_scale⟩ := hsupcrit_rpow hgt
      have hexp_sum : 1 + (1 - 2 / α) * (n : ℝ) + 1 / (1 + σ) = 1 + (n : ℝ) - 1 / (1 + σ) := by
        dsimp [α]; field_simp [hn_pos.ne', h1σ.ne']; ring
      exact tendsto_testDecayTerm1_of_mono_rpow (e_r := 1 - 2 / α) (e_a := 1 / (1 + σ)) hp
        hCr0 hCa_R ha_cont ha_pos ha_mono hr_cont hr_pos hr_mono hr_scale ha_rpow_R
        (by rw [hexp_sum]; exact hexps.2.2 hgt)
  exact ⟨hM_bdd.1, hM_bdd.2.1, hM_bdd.2.2, ht1, ht2⟩

/-- Exact algebraic equivalences `(A1)–(A6)` and `(B1)–(B6)` reducing the decay-exponent
conditions in the contracting regime $\sigma < -1$ to $1 < p < p_0$ with $\sigma < -1 - 2/n$. -/
theorem cor3_case3_exponent_equiv {n : ℕ} {p σ : ℝ}
    (hn : 1 ≤ n) (hp : 1 < p) (hσ : σ < -1) :
    let p' := p / (p - 1)
    let γ := (1 - 4 * p' / (n : ℝ)) / (1 + σ)
    let A1 := γ > -1
    let A2 := -2 + ((n : ℝ) + γ + 1) / p' < 0
    let A3 := γ < -1
    let A4 := -2 + ((n : ℝ) + (n : ℝ) * (1 + σ) * (γ + 1) / ((n : ℝ) * (1 + σ) - 2)) / p' < 0
    let A5 := γ = -1
    let A6 := -2 + (n : ℝ) / p' < 0
    let B1 := p' < (n : ℝ) * (((n : ℝ) + 1) * (1 + σ) + 1) / (2 * (2 + (n : ℝ) * (1 + σ)))
    let B2 := 2 + (n : ℝ) * (1 + σ) > 0
    let B3 := ((n : ℝ) + 1) * (1 + σ) + 1 > 0
    let B4 := 2 + (n : ℝ) * (1 + σ) = 0
    let B5 := p' > (n : ℝ) * (((n : ℝ) + 1) * (1 + σ) + 1) / (2 * (2 + (n : ℝ) * (1 + σ)))
    let B6 := 2 + (n : ℝ) * (1 + σ) < 0
    ((A1 ↔ p' > (n : ℝ) * (2 + σ) / 4) ∧
      (A3 ↔ p' < (n : ℝ) * (2 + σ) / 4) ∧
      (A5 ↔ p' = (n : ℝ) * (2 + σ) / 4)) ∧
    (¬ (A3 ∧ A4) ∧ ¬ (A5 ∧ A6)) ∧
    ((A1 ∧ A2) ↔ ((A1 ∧ B1 ∧ B2) ∨ (A1 ∧ B3 ∧ B4) ∨ (A1 ∧ B5 ∧ B6))) ∧
    (¬ (A1 ∧ B1 ∧ B2) ∧ ¬ (B3 ∧ B4) ∧ ((B5 ∧ B6) → A1)) ∧
    (((A1 ∧ A2) ∨ (A3 ∧ A4) ∨ (A5 ∧ A6)) ↔
      (σ < -1 - 2 / (n : ℝ) ∧ p < cor3CriticalExp n σ)) := by
  intro p' γ A1 A2 A3 A4 A5 A6 B1 B2 B3 B4 B5 B6
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h1σ_neg : 1 + σ < 0 := by linarith
  have hp1_pos : 0 < p - 1 := by linarith
  have hp'_gt1 : 1 < p' := by dsimp [p']; rw [one_lt_div hp1_pos]; linarith
  have hp'_pos : 0 < p' := zero_lt_one.trans hp'_gt1
  have hA1 : A1 ↔ p' > (n : ℝ) * (2 + σ) / 4 := by
    dsimp [A1, γ]; rw [gt_iff_lt, lt_div_iff_of_neg h1σ_neg]
    constructor <;> intro h
    · have : 2 + σ < 4 * p' / (n : ℝ) := by linarith
      linarith [(lt_div_iff₀ hn_pos).mp this]
    · have : 2 + σ < 4 * p' / (n : ℝ) := (lt_div_iff₀ hn_pos).mpr (by linarith)
      linarith
  have hA3 : A3 ↔ p' < (n : ℝ) * (2 + σ) / 4 := by
    dsimp [A3, γ]; rw [div_lt_iff_of_neg h1σ_neg]
    constructor <;> intro h
    · have : 4 * p' / (n : ℝ) < 2 + σ := by linarith
      linarith [(div_lt_iff₀ hn_pos).mp this]
    · have : 4 * p' / (n : ℝ) < 2 + σ := (div_lt_iff₀ hn_pos).mpr (by linarith)
      linarith
  have hA5 : A5 ↔ p' = (n : ℝ) * (2 + σ) / 4 := by
    dsimp [A5, γ]; rw [div_eq_iff h1σ_neg.ne]
    constructor <;> intro h
    · have : 4 * p' / (n : ℝ) = 2 + σ := by linarith
      linarith [(div_eq_iff hn_pos.ne').mp this]
    · have : 4 * p' / (n : ℝ) = 2 + σ := (div_eq_iff hn_pos.ne').mpr (by linarith)
      linarith
  have hA34 : ¬ (A3 ∧ A4) := by
    rintro ⟨ha3, ha4⟩
    have hp'_lt := hA3.mp ha3
    have hα2_neg : (n : ℝ) * (1 + σ) - 2 < 0 := by nlinarith
    dsimp [A4] at ha4
    have h1 : (n : ℝ) + (n : ℝ) * (1 + σ) * (γ + 1) / ((n : ℝ) * (1 + σ) - 2) < 2 * p' := by
      linarith [(div_lt_iff₀ hp'_pos).mp (show ((n : ℝ) +
        (n : ℝ) * (1 + σ) * (γ + 1) / ((n : ℝ) * (1 + σ) - 2)) / p' < 2 by linarith)]
    have hγ1 : (n : ℝ) * (1 + σ) * (γ + 1) = (n : ℝ) * (2 + σ) - 4 * p' := by
      dsimp [γ]; field_simp [h1σ_neg.ne, hn_pos.ne']; ring
    have h2 : (n : ℝ) * (1 + σ) * (γ + 1) > (2 * p' - (n : ℝ)) * ((n : ℝ) * (1 + σ) - 2) := by
      have : (n : ℝ) * (1 + σ) * (γ + 1) / ((n : ℝ) * (1 + σ) - 2) < 2 * p' - (n : ℝ) := by
        linarith
      linarith [(div_lt_iff_of_neg hα2_neg).mp this]
    rw [hγ1] at h2
    have h3 : ((n : ℝ) + 1) * (1 + σ) - 1 < 2 * p' * (1 + σ) := by nlinarith
    have h4 : ((n : ℝ) + 1) * (1 + σ) - 1 > (n : ℝ) * (2 + σ) / 2 * (1 + σ) := by
      nlinarith [show 2 * p' < (n : ℝ) * (2 + σ) / 2 by linarith]
    nlinarith [show 2 - (n : ℝ) * σ > 0 by nlinarith]
  have hA56 : ¬ (A5 ∧ A6) := by
    rintro ⟨ha5, ha6⟩
    have hp'_eq := hA5.mp ha5
    dsimp [A6] at ha6
    have : (n : ℝ) < 2 * p' := by
      linarith [(div_lt_iff₀ hp'_pos).mp (show (n : ℝ) / p' < 2 by linarith)]
    rw [hp'_eq] at this; nlinarith
  have hA2_iff : A2 ↔
      ((n : ℝ) + 1) * (1 + σ) + 1 > 2 * p' * (2 + (n : ℝ) * (1 + σ)) / (n : ℝ) := by
    dsimp [A2, γ]
    have h_id : -2 + ((n : ℝ) + (1 - 4 * p' / (n : ℝ)) / (1 + σ) + 1) / p' =
        (2 * p' * (2 + (n : ℝ) * (1 + σ)) / (n : ℝ) - (((n : ℝ) + 1) * (1 + σ) + 1)) /
          ((-(1 + σ)) * p') := by
      field_simp [h1σ_neg.ne, hp'_pos.ne', hn_pos.ne']; ring
    rw [h_id, div_lt_iff₀ (mul_pos (by linarith) hp'_pos), zero_mul]
    constructor <;> intro h <;> linarith
  have hA12_B : (A1 ∧ A2) ↔ ((A1 ∧ B1 ∧ B2) ∨ (A1 ∧ B3 ∧ B4) ∨ (A1 ∧ B5 ∧ B6)) := by
    rcases lt_trichotomy (2 + (n : ℝ) * (1 + σ)) 0 with hb6 | hb4 | hb2
    · constructor
      · rintro ⟨ha1, ha2⟩; refine Or.inr (Or.inr ⟨ha1, ?_, hb6⟩)
        dsimp [B5]
        rw [gt_iff_lt, div_lt_iff_of_neg (by linarith : 2 * (2 + (n : ℝ) * (1 + σ)) < 0)]
        have := (div_lt_iff₀ hn_pos).mp (hA2_iff.mp ha2); nlinarith
      · rintro (⟨_, _, hb2⟩ | ⟨_, _, hb4⟩ | ⟨ha1, hb5, _⟩)
        · linarith
        · linarith
        · refine ⟨ha1, hA2_iff.mpr ?_⟩; dsimp [B5] at hb5
          have h1 := (div_lt_iff_of_neg (by linarith : 2 * (2 + (n : ℝ) * (1 + σ)) < 0)).mp hb5
          rw [gt_iff_lt, div_lt_iff₀ hn_pos]; nlinarith
    · constructor
      · rintro ⟨ha1, ha2⟩; refine Or.inr (Or.inl ⟨ha1, ?_, hb4⟩)
        have h2 := hA2_iff.mp ha2; rw [hb4, mul_zero, zero_div] at h2; exact h2
      · rintro (⟨_, _, hb2⟩ | ⟨ha1, hb3, _⟩ | ⟨_, _, hb6⟩)
        · linarith
        · refine ⟨ha1, hA2_iff.mpr ?_⟩; rw [hb4, mul_zero, zero_div]; exact hb3
        · linarith
    · constructor
      · rintro ⟨ha1, ha2⟩; refine Or.inl ⟨ha1, ?_, hb2⟩
        dsimp [B1]; rw [lt_div_iff₀ (by linarith : 0 < 2 * (2 + (n : ℝ) * (1 + σ)))]
        have := (div_lt_iff₀ hn_pos).mp (hA2_iff.mp ha2); nlinarith
      · rintro (⟨ha1, hb1, _⟩ | ⟨_, _, hb4⟩ | ⟨_, _, hb6⟩)
        · refine ⟨ha1, hA2_iff.mpr ?_⟩; dsimp [B1] at hb1
          have h1 := (lt_div_iff₀ (by linarith : 0 < 2 * (2 + (n : ℝ) * (1 + σ)))).mp hb1
          rw [gt_iff_lt, div_lt_iff₀ hn_pos]; nlinarith
        · linarith
        · linarith
  have hnot_B12 : ¬ (A1 ∧ B1 ∧ B2) := by
    rintro ⟨ha1, hb1, hb2⟩
    have hp'_gt := hA1.mp ha1; dsimp [B1, B2] at hb1 hb2
    have h1 := (lt_div_iff₀ (by linarith : 0 < 2 * (2 + (n : ℝ) * (1 + σ)))).mp hb1
    have h2 : (n : ℝ) * (2 + σ) / 4 * (2 * (2 + (n : ℝ) * (1 + σ))) <
        (n : ℝ) * (((n : ℝ) + 1) * (1 + σ) + 1) := by nlinarith
    have h3 : (2 + σ) * (2 + (n : ℝ) * (1 + σ)) < 2 * (((n : ℝ) + 1) * (1 + σ) + 1) := by
      nlinarith
    have h4 : 0 < (n : ℝ) * σ * (1 + σ) :=
      mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hn_pos (by linarith)) h1σ_neg
    nlinarith
  have hnot_B34 : ¬ (B3 ∧ B4) := by rintro ⟨hb3, hb4⟩; dsimp [B3, B4] at hb3 hb4; nlinarith
  have hB56_A1 : (B5 ∧ B6) → A1 := by
    rintro ⟨hb5, hb6⟩; rw [hA1]; dsimp [B5, B6] at hb5 hb6
    have h1 := (div_lt_iff_of_neg (by linarith : 2 * (2 + (n : ℝ) * (1 + σ)) < 0)).mp hb5
    have h2 : (2 + σ) * (2 + (n : ℝ) * (1 + σ)) > 2 * (((n : ℝ) + 1) * (1 + σ) + 1) := by
      nlinarith
    have h3 : (n : ℝ) * (2 + σ) / 4 * (2 * (2 + (n : ℝ) * (1 + σ))) >
        (n : ℝ) * (((n : ℝ) + 1) * (1 + σ) + 1) := by nlinarith
    nlinarith
  have hB6_iff : B6 ↔ σ < -1 - 2 / (n : ℝ) := by
    dsimp [B6]; constructor <;> intro h
    · have : 2 / (n : ℝ) < -(1 + σ) := (div_lt_iff₀ hn_pos).mpr (by linarith); linarith
    · have : 2 < -(1 + σ) * (n : ℝ) := (div_lt_iff₀ hn_pos).mp (by linarith); linarith
  have hB5_iff_p0 : B6 → (B5 ↔ p < cor3CriticalExp n σ) := by
    intro hb6; dsimp [B5, B6] at hb6 ⊢; rw [cor3CriticalExp_def]
    set N₀ : ℝ := (n : ℝ) * (((n : ℝ) + 1) * (σ + 1) + 1)
    set K : ℝ := 2 + (n : ℝ) * (1 + σ)
    have hD_neg : (n : ℝ) * ((n : ℝ) - 1) * (σ + 1) + (n : ℝ) - 4 < 0 := by
      have : (n : ℝ) * (1 + σ) < -2 := by linarith
      nlinarith [show (1 : ℝ) ≤ n from Nat.one_le_cast.mpr hn]
    rw [gt_iff_lt, div_lt_iff_of_neg (by linarith : 2 * K < 0), lt_div_iff_of_neg hD_neg]
    dsimp [p']; rw [div_mul_eq_mul_div, div_lt_iff₀ hp1_pos]
    rw [show (n : ℝ) * ((n : ℝ) - 1) * (σ + 1) + (n : ℝ) - 4 = N₀ - 2 * K by
      dsimp [N₀, K]; ring]
    constructor <;> intro h <;> nlinarith
  refine ⟨⟨hA1, hA3, hA5⟩, ⟨hA34, hA56⟩, hA12_B, ⟨hnot_B12, hnot_B34, hB56_A1⟩, ?_⟩
  constructor
  · rintro (ha12 | ha34 | ha56)
    · rcases hA12_B.mp ha12 with h1 | h2 | ⟨_, hb5, hb6⟩
      · exact absurd h1 hnot_B12
      · exact absurd ⟨h2.2.1, h2.2.2⟩ hnot_B34
      · exact ⟨hB6_iff.mp hb6, (hB5_iff_p0 hb6).mp hb5⟩
    · exact absurd ha34 hA34
    · exact absurd ha56 hA56
  · rintro ⟨hσ_lt, hp_lt⟩
    have hb6 : B6 := hB6_iff.mpr hσ_lt
    have hb5 : B5 := (hB5_iff_p0 hb6).mpr hp_lt
    exact Or.inl (hA12_B.mpr (Or.inr (Or.inr ⟨hB56_A1 ⟨hb5, hb6⟩, hb5, hb6⟩)))

/-- Verification of the curved-mass bounds, threshold boundedness ($S < \infty$), and
test-integral decay conditions in the contracting regime $H < 0$, $\sigma < -1 - 2/n$,
$1 < p < p_0$. -/
theorem flrw_case3_satisfies {n : ℕ} {lam p c r₀ θ a₀ σ H m₀ N : ℝ}
    (hn : 1 ≤ n) (hlam : 0 < lam) (hp : 1 < p) (hc : 0 < c) (hr₀ : 0 < r₀)
    (hθ : θ < 1) (ha₀ : 0 < a₀) (hH : H < 0) (hσ : σ < -1 - 2 / (n : ℝ))
    (hN : N = Real.sqrt (m₀ ^ 2 - σ * ((n : ℝ) * H / (2 * c)) ^ 2))
    (hp_lt : p < cor3CriticalExp n σ) :
    FlrwAsymptoticConditions n lam p c r₀ θ N
      (flrwScale n a₀ σ H) (flrwCurvedMassSq n c (-(m₀ ^ 2)) σ H) := by
  set a := flrwScale n a₀ σ H
  set Msq := flrwCurvedMassSq n c (-(m₀ ^ 2)) σ H
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h2n_pos : (0 : ℝ) < 2 / (n : ℝ) := by positivity
  have hσ_lt1 : σ < -1 := by linarith
  have h1σ : 1 + σ < 0 := by linarith
  have hσ1 : σ ≠ -1 := hσ_lt1.ne
  have hσH : 0 < (1 + σ) * H := mul_pos_of_neg_of_neg h1σ hH
  set α : ℝ := (n : ℝ) * (1 + σ)
  have hα_lt2 : α < -2 := by
    have : (n : ℝ) * (1 + σ) < (n : ℝ) * (-(2 / (n : ℝ))) :=
      mul_lt_mul_of_pos_left (by linarith) hn_pos
    have : (n : ℝ) * (-(2 / (n : ℝ))) = -2 := by field_simp [hn_pos.ne']
    dsimp [α]; linarith
  have hα : α < 0 := by linarith
  have hα_ne : α ≠ 0 := hα.ne
  have hαH : 0 < α * H := mul_pos_of_neg_of_neg hα hH
  have ha_cont : ContinuousOn a (Ici 0) := (flrwScale_contDiff hn hσH.le).continuousOn
  have ha_pos : ∀ t ≥ 0, 0 < a t := fun t ht ↦ flrwScale_pos hn ha₀ hσH.le ht
  have ha_le_a0 : ∀ t ≥ 0, a t ≤ a₀ := fun t ht ↦ by
    dsimp [a]; rw [flrwScale_eq_rpow hσ1]
    exact mul_le_of_le_one_right ha₀.le (Real.rpow_le_one_of_one_le_of_nonpos
      (le_add_of_nonneg_right (by positivity)) (div_nonpos_of_nonneg_of_nonpos zero_le_two hα.le))
  have hr_pos : ∀ t ≥ 0, 0 < charRadius c a r₀ t := fun t ht ↦
    charRadius_pos hc.le ha_cont ha_pos hr₀ ht
  have hr_mono : MonotoneOn (charRadius c a r₀) (Ici 0) :=
    charRadius_mono hc.le ha_cont ha_pos r₀
  set β : ℝ := 1 - 2 / α
  have hβ_gt1 : 1 < β := by
    have : 2 / α < 0 := div_neg_of_pos_of_neg two_pos hα; dsimp [β]; linarith
  set C_r : ℝ := 2 * c / (a₀ * H * (α - 2))
  have hCr_pos : 0 < C_r := div_pos (by positivity)
    (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg ha₀ hH) (by linarith))
  have hr_eq : ∀ t ≥ 0, charRadius c a r₀ t = r₀ + C_r * ((1 + α * H * t / 2) ^ β - 1) := by
    intro t ht
    rw [charRadius_flrwScale_power hn ha₀ hH.ne hσ1 (by linarith) ht
      (flrwBase_pos_of_nonneg hn hσH.le ht)]
    dsimp [a, C_r, β]; rw [flrwScale_eq_rpow hσ1, mul_div_cancel_left₀ _ ha₀.ne',
      ← Real.rpow_mul (flrwBase_pos_of_nonneg hn hσH.le ht).le]
    have hexp : 2 / α * (α / 2 - 1) = 1 - 2 / α := by field_simp [hα_ne]
    dsimp [α] at hexp ⊢; rw [hexp]
  have hr_cont : ContinuousOn (charRadius c a r₀) (Ici 0) :=
    (continuousOn_const.add (continuousOn_const.mul (ContinuousOn.sub
      ((by fun_prop : ContinuousOn (fun t : ℝ ↦ 1 + α * H * t / 2) (Ici 0)).rpow_const
        fun t ht ↦ Or.inl (flrwBase_pos_of_nonneg hn hσH.le ht).ne')
      continuousOn_const))).congr (fun t ht ↦ hr_eq t ht)
  have hr_poly : ∀ t ≥ 0,
      charRadius c a r₀ t ≤ (r₀ + C_r * (1 + α * H / 2) ^ Nat.ceil β) * (1 + t) ^ Nat.ceil β := by
    intro t ht; rw [hr_eq t ht]
    have hsub := affine_rpow_le_poly (e := β) (by positivity : 0 ≤ α * H / 2) ht
    have hpow : (1 + α * H * t / 2) ^ β ≤ (1 + α * H / 2) ^ Nat.ceil β * (1 + t) ^ Nat.ceil β := by
      convert hsub using 2; ring
    have hr0_le : r₀ ≤ r₀ * (1 + t) ^ Nat.ceil β :=
      le_mul_of_one_le_right hr₀.le (one_le_pow₀ (by linarith))
    nlinarith
  have har_poly := poly_ar_of_poly_a_and_r n ha₀.le ha_pos hr_pos
    (fun t ht ↦ (ha_le_a0 t ht).trans_eq (by rw [pow_zero, mul_one])) hr_poly
  have hM_bdd := flrw_case4_mass_bdd hn hlam hp hc hθ hσH (by linarith : σ < 0) hN
    (by positivity) ha_pos hr_pos har_poly
  set p' := p / (p - 1)
  have hp'_pos : 0 < p' := div_pos (zero_lt_one.trans hp) (by linarith)
  set γ := (1 - 4 * p' / (n : ℝ)) / (1 + σ)
  have hA12 : -1 < γ ∧ -2 + ((n : ℝ) + γ + 1) / p' < 0 := by
    have hred := (cor3_case3_exponent_equiv hn hp hσ_lt1).2.2.2.2.mpr ⟨hσ, hp_lt⟩
    rcases hred with ha12 | ha34 | ha56
    · exact ha12
    · exact absurd ha34 (cor3_case3_exponent_equiv hn hp hσ_lt1).2.1.1
    · exact absurd ha56 (cor3_case3_exponent_equiv hn hp hσ_lt1).2.1.2
  have hγ1 : 0 < γ + 1 := by linarith [hA12.1]
  have hexp_lt : -2 + ((n : ℝ) + γ + 1) * (1 / p') < 0 := by simpa [div_eq_mul_inv] using hA12.2
  have hq : 0 < 1 / p' := one_div_pos.mpr hp'_pos
  set B : ℝ → ℝ := fun t ↦ 1 + α * H * t / 2
  have ha_gamma : ∀ t ≥ 0, a t ^ ((n : ℝ) / 2 - 2 * p') =
      a₀ ^ ((n : ℝ) / 2 - 2 * p') * B t ^ γ := fun t ht ↦ by
    dsimp [a, B]
    rw [flrwScale_eq_rpow hσ1,
      Real.mul_rpow ha₀.le (Real.rpow_nonneg (flrwBase_pos_of_nonneg hn hσH.le ht).le _),
      ← Real.rpow_mul (flrwBase_pos_of_nonneg hn hσH.le ht).le]
    congr 2; dsimp [γ, α]; field_simp [hn_pos.ne', h1σ.ne']; ring
  have hβ_inv : 0 < 1 / β ∧ 1 / β < 1 :=
    ⟨one_div_pos.mpr (zero_lt_one.trans hβ_gt1), (div_lt_one (zero_lt_one.trans hβ_gt1)).mpr hβ_gt1⟩
  set C_tR := 2 / (α * H) * (1 / C_r) ^ (1 / β)
  have htR_ev : ∀ᶠ R in Filter.atTop,
      ∃ tR : ℝ, 0 < tR ∧ tR ≤ R / 2 ∧ charRadius c a r₀ tR = R / 2 := by
    have hlim : Filter.Tendsto (fun R : ℝ ↦ C_tR * R ^ (1 / β - 1)) Filter.atTop (nhds 0) := by
      rw [show 1 / β - 1 = -(1 - 1 / β) by ring]
      simpa [mul_zero] using
        (tendsto_rpow_neg_atTop (by linarith [hβ_inv.2] : 0 < 1 - 1 / β)).const_mul _
    filter_upwards [eventually_gt_atTop (max (2 * r₀ + 2 * C_r) 1),
      (tendsto_order.mp hlim).2 (1 / 2) (by norm_num)] with R hR hlt
    have hR1 : 1 < R := lt_of_le_of_lt (le_max_right _ _) hR
    have hR0 : 0 < R := zero_lt_one.trans hR1
    have hRr : 2 * r₀ + 2 * C_r < R := lt_of_le_of_lt (le_max_left _ _) hR
    set Y : ℝ := 1 + (R / 2 - r₀) / C_r
    have hY1 : 1 < Y := by dsimp [Y]; linarith [div_pos (by linarith : 0 < R / 2 - r₀) hCr_pos]
    have hY_le : Y ≤ R / C_r := by
      dsimp [Y]; rw [le_div_iff₀ hCr_pos,
        show (1 + (R / 2 - r₀) / C_r) * C_r = C_r + R / 2 - r₀ by
          field_simp [hCr_pos.ne']; ring]
      linarith
    set BR : ℝ := Y ^ (1 / β)
    have hBR1 : 1 < BR := Real.one_lt_rpow hY1 hβ_inv.1
    set tR : ℝ := 2 * (BR - 1) / (α * H)
    have htR_pos : 0 < tR := div_pos (by linarith) hαH
    refine ⟨tR, htR_pos, ?_, ?_⟩
    · have hBR_le : BR ≤ (1 / C_r) ^ (1 / β) * R ^ (1 / β) :=
        (Real.rpow_le_rpow (zero_lt_one.trans hY1).le hY_le hβ_inv.1.le).trans_eq
          (by rw [show R / C_r = 1 / C_r * R by ring,
            Real.mul_rpow (by positivity) hR0.le])
      have hR_pow : R ^ (1 / β - 1) * R = R ^ (1 / β) := by
        calc R ^ (1 / β - 1) * R = R ^ (1 / β - 1) * R ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = R ^ (1 / β) := by rw [← Real.rpow_add hR0, sub_add_cancel]
      have htR_bound : tR ≤ (C_tR * R ^ (1 / β - 1)) * R := by
        have h1 : tR ≤ 2 / (α * H) * ((1 / C_r) ^ (1 / β) * R ^ (1 / β)) := by
          calc tR = 2 / (α * H) * (BR - 1) := by dsimp [tR]; ring
            _ ≤ 2 / (α * H) * BR :=
              mul_le_mul_of_nonneg_left (by linarith) (div_nonneg zero_le_two hαH.le)
            _ ≤ 2 / (α * H) * ((1 / C_r) ^ (1 / β) * R ^ (1 / β)) :=
              mul_le_mul_of_nonneg_left hBR_le (div_nonneg zero_le_two hαH.le)
        exact h1.trans_eq (by dsimp [C_tR]; rw [← hR_pow]; ring)
      calc tR ≤ (C_tR * R ^ (1 / β - 1)) * R := htR_bound
        _ ≤ (1 / 2) * R := mul_le_mul_of_nonneg_right hlt.le hR0.le
        _ = R / 2 := by ring
    · rw [hr_eq tR htR_pos.le]; change r₀ + C_r * (B tR ^ β - 1) = R / 2
      have hBtR : B tR = BR := by dsimp [B, tR]; field_simp [hα_ne, hH.ne]; ring
      rw [hBtR, ← Real.rpow_mul (zero_lt_one.trans hY1).le, one_div_mul_cancel (by linarith),
        Real.rpow_one]
      dsimp [Y]; field_simp [hCr_pos.ne']; ring
  set C_F : ℝ := 2 / (α * H * (γ + 1)) * (1 + α * H / 2) ^ (γ + 1)
  have hCF : 0 ≤ C_F := by positivity
  have hint_tR_R : ∀ R ≥ 1, ∀ tR ∈ Icc 0 R,
      ∫ t in tR..R, a t ^ ((n : ℝ) / 2 - 2 * p') ≤
        a₀ ^ ((n : ℝ) / 2 - 2 * p') * C_F * R ^ (γ + 1) := by
    intro R hR1 tR htR; have hR0 : 0 < R := zero_lt_one.trans_le hR1
    have heq : EqOn (fun t ↦ a t ^ ((n : ℝ) / 2 - 2 * p'))
        (fun t ↦ a₀ ^ ((n : ℝ) / 2 - 2 * p') * B t ^ γ) (uIcc tR R) := by
      intro t ht; rw [uIcc_of_le htR.2] at ht; exact ha_gamma t (le_trans htR.1 ht.1)
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const_mul]
    set F : ℝ → ℝ := fun s ↦ 2 / (α * H * (γ + 1)) * B s ^ (γ + 1)
    have hB_uIcc : ∀ s ∈ uIcc tR R, 0 < B s := by
      intro s hs; rw [uIcc_of_le htR.2] at hs
      exact flrwBase_pos_of_nonneg hn hσH.le (le_trans htR.1 hs.1)
    have hF_deriv : ∀ s ∈ uIcc tR R, HasDerivAt F (B s ^ γ) s := fun s hs ↦ by
      have hBs : HasDerivAt B (α * H / 2) s := by
        simpa [B] using (((hasDerivAt_id s).const_mul (α * H)).div_const 2).const_add 1
      convert (hBs.rpow_const (p := γ + 1) (Or.inl (hB_uIcc s hs).ne')).const_mul
        (2 / (α * H * (γ + 1))) using 1
      rw [show γ + 1 - 1 = γ by ring]; field_simp [hα_ne, hH.ne, hγ1.ne']
    have hint_B : IntervalIntegrable (fun s ↦ B s ^ γ) volume tR R := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le htR.2]
      exact ((by dsimp [B]; fun_prop : ContinuousOn B (Icc tR R)).rpow_const fun s hs ↦
        Or.inl (hB_uIcc s (by rwa [uIcc_of_le htR.2])).ne').integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint_B]
    have hFtR : 0 ≤ F tR := mul_nonneg (by positivity)
      (Real.rpow_nonneg (hB_uIcc tR left_mem_uIcc).le _)
    have hFR_le : F R ≤ C_F * R ^ (γ + 1) := by
      dsimp [F, C_F]
      have hsub := affine_rpow_le_rpow_mul (by positivity : 0 ≤ α * H / 2) hR1 hγ1.le
      have h1 : B R ^ (γ + 1) ≤ (1 + α * H / 2) ^ (γ + 1) * R ^ (γ + 1) := by
        dsimp [B]; convert hsub using 2; ring
      exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_left (by linarith : F R - F tR ≤ C_F * R ^ (γ + 1))
      (Real.rpow_nonneg ha₀.le _)).trans_eq (by ring)
  have hω := (unitBallVol_pos n).le
  have hint_a : ∀ u v : ℝ, u ≤ v → 0 ≤ u →
      IntervalIntegrable (fun t ↦ a t ^ ((n : ℝ) / 2 - 2 * p')) volume u v := fun u v huv hu ↦ by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le huv]
    have hsub : Icc u v ⊆ Ici 0 := fun _ ht ↦ le_trans hu ht.1
    have hcont_pow : ContinuousOn (fun t ↦ a t ^ ((n : ℝ) / 2 - 2 * p')) (Icc u v) :=
      (ha_cont.mono hsub).rpow_const fun t ht ↦ Or.inl (ha_pos t (hsub ht)).ne'
    exact hcont_pow.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have ht2 : Filter.Tendsto
      (fun R ↦ R ^ (-2 : ℝ) * testDecayTerm2 n c r₀ p' a R ^ (1 / p'))
      Filter.atTop (nhds 0) := by
    refine tendsto_rpow_decay_of_eventually_le
      (unitBallVol n * (a₀ ^ ((n : ℝ) / 2 - 2 * p') * C_F)) hq (by positivity) hexp_lt ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ), htR_ev] with R hR1 ⟨tR, htR0, htR_half, hr_tR⟩
    have hR0 : 0 < R := zero_lt_one.trans_le hR1
    have htR_leR : tR ≤ R := by linarith
    have hsplit := testDecayTerm2_le_of_split hR0 htR0.le htR_leR
      (ha_cont.mono fun _ ht ↦ ht.1) ha_pos (hr_cont.mono fun _ ht ↦ ht.1) hr_pos hr_mono
      hr_tR.le (hint_a tR R htR_leR htR0.le) (hint_tR_R R hR1 tR ⟨htR0.le, htR_leR⟩)
    refine ⟨hsplit.1, hsplit.2.trans_eq ?_⟩
    calc unitBallVol n * R ^ n * (a₀ ^ ((n : ℝ) / 2 - 2 * p') * C_F * R ^ (γ + 1))
        = unitBallVol n * (a₀ ^ ((n : ℝ) / 2 - 2 * p') * C_F) *
            (R ^ (n : ℝ) * R ^ (γ + 1)) := by
          rw [Real.rpow_natCast]; ring
      _ = unitBallVol n * (a₀ ^ ((n : ℝ) / 2 - 2 * p') * C_F) * R ^ ((n : ℝ) + γ + 1) := by
          rw [← Real.rpow_add hR0, show (n : ℝ) + (γ + 1) = (n : ℝ) + γ + 1 by ring]
  have ht1 : Filter.Tendsto
      (fun R ↦ R ^ (-2 : ℝ) * testDecayTerm1 n c r₀ a R ^ (1 / p'))
      Filter.atTop (nhds 0) := by
    refine tendsto_rpow_decay_of_eventually_le
      (unitBallVol n * a₀ ^ (2 * p') * (a₀ ^ ((n : ℝ) / 2 - 2 * p') * C_F))
      hq (by positivity) hexp_lt ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ), htR_ev] with R hR1 ⟨tR, htR0, htR_half, _⟩
    have hR0 : 0 < R := zero_lt_one.trans_le hR1
    have htR_leR : tR ≤ R := by linarith
    have ht0 : ∀ t ∈ Icc (R / 2) R, 0 ≤ t := fun _ ht ↦ le_trans (by positivity) ht.1
    refine ⟨testDecayTerm1_nonneg hR0 ha_pos hr_pos, ?_⟩
    rw [testDecayTerm1_def]
    have hint_lhs : IntervalIntegrable
        (fun t ↦ (min R (charRadius c a r₀ t)) ^ n * a t ^ ((n : ℝ) / 2)) volume (R / 2) R := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
      exact (((continuousOn_const.inf (hr_cont.mono ht0)).pow n).mul
        ((ha_cont.mono ht0).rpow_const fun t ht ↦
          Or.inl (ha_pos t (ht0 t ht)).ne')).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hmono := intervalIntegral.integral_mono_on (by linarith) hint_lhs
      ((hint_a (R / 2) R (by linarith) (by positivity)).const_mul (R ^ n * a₀ ^ (2 * p')))
      fun t ht ↦ by
      have ha_split : a t ^ ((n : ℝ) / 2) =
          a t ^ (2 * p') * a t ^ ((n : ℝ) / 2 - 2 * p') := by
        rw [← Real.rpow_add (ha_pos t (ht0 t ht))]; congr 1; ring
      rw [ha_split]
      calc (min R (charRadius c a r₀ t)) ^ n * (a t ^ (2 * p') * a t ^ ((n : ℝ) / 2 - 2 * p'))
          ≤ R ^ n * (a₀ ^ (2 * p') * a t ^ ((n : ℝ) / 2 - 2 * p')) :=
            mul_le_mul (pow_le_pow_left₀ (le_min hR0.le (hr_pos t (ht0 t ht)).le)
              (min_le_left R _) n)
              (mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow (ha_pos t (ht0 t ht)).le (ha_le_a0 t (ht0 t ht)) (by positivity))
                (Real.rpow_nonneg (ha_pos t (ht0 t ht)).le _))
              (mul_nonneg (Real.rpow_nonneg (ha_pos t (ht0 t ht)).le _)
                (Real.rpow_nonneg (ha_pos t (ht0 t ht)).le _))
              (pow_nonneg hR0.le n)
        _ = R ^ n * a₀ ^ (2 * p') * a t ^ ((n : ℝ) / 2 - 2 * p') := by ring
    rw [intervalIntegral.integral_const_mul] at hmono
    have hsplit_a := intervalIntegral.integral_add_adjacent_intervals
      (hint_a tR (R / 2) htR_half htR0.le) (hint_a (R / 2) R (by linarith) (by positivity))
    have hleft_nn : 0 ≤ ∫ t in tR..(R / 2), a t ^ ((n : ℝ) / 2 - 2 * p') :=
      intervalIntegral.integral_nonneg htR_half fun t ht ↦
        Real.rpow_nonneg (ha_pos t (le_trans htR0.le ht.1)).le _
    have hint_le : ∫ t in (R / 2)..R, a t ^ ((n : ℝ) / 2 - 2 * p') ≤
        ∫ t in tR..R, a t ^ ((n : ℝ) / 2 - 2 * p') := by linarith
    calc unitBallVol n * ∫ t in (R / 2)..R,
          (min R (charRadius c a r₀ t)) ^ n * a t ^ ((n : ℝ) / 2)
        ≤ unitBallVol n *
            (R ^ n * a₀ ^ (2 * p') * ∫ t in (R / 2)..R, a t ^ ((n : ℝ) / 2 - 2 * p')) :=
          mul_le_mul_of_nonneg_left hmono hω
      _ ≤ unitBallVol n * (R ^ n * a₀ ^ (2 * p') *
            (a₀ ^ ((n : ℝ) / 2 - 2 * p') * C_F * R ^ (γ + 1))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hint_le.trans (hint_tR_R R hR1 tR ⟨htR0.le, htR_leR⟩))
              (by positivity)) hω
      _ = unitBallVol n * a₀ ^ (2 * p') * (a₀ ^ ((n : ℝ) / 2 - 2 * p') * C_F) *
            (R ^ (n : ℝ) * R ^ (γ + 1)) := by
          rw [Real.rpow_natCast]; ring
      _ = unitBallVol n * a₀ ^ (2 * p') * (a₀ ^ ((n : ℝ) / 2 - 2 * p') * C_F) *
            R ^ ((n : ℝ) + γ + 1) := by
          rw [← Real.rpow_add hR0, show (n : ℝ) + (γ + 1) = (n : ℝ) + γ + 1 by ring]
  exact ⟨hM_bdd.1, hM_bdd.2.1, hM_bdd.2.2, ht1, ht2⟩

end Papers.arxiv_2505_18633
