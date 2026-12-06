module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Marsh, "The Algorithmic Geometry
   of Decompression Schedules", arXiv:2510.17551, https://arxiv.org/abs/2510.17551. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2510_17551.SaturationEndpointCheck

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Certified 16-Corner Quadrature Audit for the Saturation Endpoint Benchmark

Certified rational polynomial quadrature enclosures for all 16 parameter corners (8 distinct
`(β, H_2, H_3)` rows in `tab:saturation-endpoint-corners`) and the worst-case component breakdown
`(R_1^{wc}, R_2^{wc}, R_3^{wc}) = (0, 0.005720183, 0.160800538)` (`ex:saturation-endpoint-check`,
`main.tex:2085–2120`) of Benjamin Marsh, *The Algorithmic Geometry of Decompression Schedules*
(`arXiv:2510.17551`), under standard Lean axioms.

## Main declarations

* `satCheck_wc_breakdown`: certified 9-digit enclosures (`< 5 / 10 ^ 10`) for
  `(R_1^{wc}, R_2^{wc}, R_3^{wc})` and total `R^{wc} = 0.166520721`.
* `satCheck_corners_enclosures`: certified 9-digit enclosures (`< 5 / 10 ^ 10`) across all 16
  parameter corners `(β, H_1, H_2, H_3)` matching every row of `tab:saturation-endpoint-corners`.

## Source correspondence

* `main.tex`: Section 10.1, lines 2085–2120 (`ex:saturation-endpoint-check`,
  `tab:saturation-endpoint-corners`).

## Formalization notes

None in this module.
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2510_17551

private lemma satCQ0 : satCQ 0 = 1 := rfl
private lemma satAQ1 : satAQ 1 = 8 / 10 := rfl
private lemma satBQ1 : satBQ 1 = 55 / 100 := rfl
private lemma satCQ1 : satCQ 1 = 2 := rfl
private lemma satAQ2 : satAQ 2 = 65 / 100 := rfl
private lemma satBQ2 : satBQ 2 = 5 / 10 := rfl
private lemma satCQ2 : satCQ 2 = 4 := rfl

private lemma qeA0 (ys : List ℚ) : qAdd [] ys = ys := rfl
private lemma qeA1 (x : ℚ) (xs : List ℚ) : qAdd (x :: xs) [] = x :: xs := rfl
private lemma qeA2 (x : ℚ) (xs : List ℚ) (y : ℚ) (ys : List ℚ) :
    qAdd (x :: xs) (y :: ys) = (x + y) :: qAdd xs ys := rfl
private lemma qeS0 (c : ℚ) : qScale c [] = [] := rfl
private lemma qeS1 (c x : ℚ) (xs : List ℚ) : qScale c (x :: xs) = (c * x) :: qScale c xs := rfl
private lemma qeSub (xs ys : List ℚ) : qSub xs ys = qAdd xs (qScale (-1) ys) := rfl
private lemma qeM0 (ys : List ℚ) : qMul [] ys = [] := rfl
private lemma qeM1 (x : ℚ) (xs ys : List ℚ) :
    qMul (x :: xs) ys = qAdd (qScale x ys) (0 :: qMul xs ys) := rfl
private lemma qeE0 (x : ℚ) : qEvalQ [] x = 0 := rfl
private lemma qeE1 (a : ℚ) (as : List ℚ) (x : ℚ) : qEvalQ (a :: as) x = a + x * qEvalQ as x := rfl
private lemma qeAb0 (h : ℚ) : qAbsEval [] h = 0 := rfl
private lemma qeAb1 (a : ℚ) (as : List ℚ) (h : ℚ) :
    qAbsEval (a :: as) h = |a| + h * qAbsEval as h := rfl
private lemma qeP0 (n : ℕ) : qPrimAux n [] = [] := rfl
private lemma qeP1 (n : ℕ) (a : ℚ) (as : List ℚ) :
    qPrimAux n (a :: as) = (a / (n : ℚ)) :: qPrimAux (n + 1) as := rfl
private lemma qeInt (p : List ℚ) (h : ℚ) :
    qIntSymm p h = h * qEvalQ (qPrimAux 1 p) h - (-h) * qEvalQ (qPrimAux 1 p) (-h) := rfl
private lemma qeF0 (f : ℕ → ℚ) (k : ℕ) : qFrom f k 0 = [] := rfl
private lemma qeF1 (f : ℕ → ℚ) (k n : ℕ) :
    qFrom f k (n + 1) = f k :: qFrom f (k + 1) n := rfl
private lemma qeExp (c : ℚ) (n : ℕ) :
    qExpTaylor c n = qFrom (fun m => c ^ m / (Nat.factorial m : ℚ)) 0 n := rfl
private lemma qeOne (c : ℚ) (n : ℕ) :
    qOneSubExpDiv c n =
      qFrom (fun m => if m = 0 then 0 else (-1) ^ (m - 1) * c ^ (m - 1) / (Nat.factorial m : ℚ))
        0 (n + 1) := rfl
private lemma qeErE (k0 dk h : ℚ) (n : ℕ) :
    errExp k0 dk h n =
      (k0 * h) ^ n * ((n.succ : ℚ) / ((Nat.factorial n : ℚ) * n)) + 2 * dk * h := rfl
private lemma qeErO (k0 dk h : ℚ) (n : ℕ) :
    errOneSub k0 dk h n =
      k0 ^ n * h ^ (n + 1) * (((n + 2 : ℕ) : ℚ) / ((Nat.factorial (n + 1) : ℚ) * (n + 1))) +
        dk * h ^ 2 := rfl

private lemma log2_near_14 :
    |Real.log 2 - ((138629436111989 / 200000000000000 : ℚ) : ℝ)| ≤ ((1 / 10 ^ 14 : ℚ) : ℝ) := by
  let xLo : ℝ := 138629436111987 / 200000000000000
  let xHi : ℝ := 138629436111991 / 200000000000000
  let sLo : ℝ := ∑ m ∈ Finset.range 17, xLo ^ m / (m.factorial : ℝ)
  let eLo : ℝ := |xLo| ^ 17 * (((17 : ℕ).succ : ℝ) / ((Nat.factorial 17 : ℝ) * (17 : ℕ)))
  let sHi : ℝ := ∑ m ∈ Finset.range 17, xHi ^ m / (m.factorial : ℝ)
  let eHi : ℝ := |xHi| ^ 17 * (((17 : ℕ).succ : ℝ) / ((Nat.factorial 17 : ℝ) * (17 : ℕ)))
  have hbLo : |Real.exp xLo - sLo| ≤ eLo :=
    Real.exp_bound (x := xLo) (n := 17) (by norm_num [xLo]) (by norm_num)
  have hbHi : |Real.exp xHi - sHi| ≤ eHi :=
    Real.exp_bound (x := xHi) (n := 17) (by norm_num [xHi]) (by norm_num)
  have hsumLo : sLo + eLo < 2 := by
    dsimp only [sLo, eLo, xLo]; norm_num [Finset.sum_range_succ, Nat.factorial]
  have hsumHi : 2 < sHi - eHi := by
    dsimp only [sHi, eHi, xHi]; norm_num [Finset.sum_range_succ, Nat.factorial]
  have heLo : Real.exp xLo < Real.exp (Real.log 2) := by
    rw [Real.exp_log zero_lt_two]; linarith [(abs_le.mp hbLo).2]
  have heHi : Real.exp (Real.log 2) < Real.exp xHi := by
    rw [Real.exp_log zero_lt_two]; linarith [(abs_le.mp hbHi).1]
  have hlLo : xLo < Real.log 2 := Real.exp_lt_exp.mp heLo
  have hlHi : Real.log 2 < xHi := Real.exp_lt_exp.mp heHi
  push_cast; rw [abs_le]; constructor <;> dsimp only [xLo, xHi] at hlLo hlHi <;> linarith

private lemma k_diff_le_14 {H k0 dk : ℚ} (hH : 0 < H)
    (h1 : |((138629436111989 / 200000000000000 : ℚ) / H - k0 : ℚ)| +
      (1 / 10 ^ 14 : ℚ) / H ≤ dk) :
    |Real.log 2 / (H : ℝ) - (k0 : ℝ)| ≤ (dk : ℝ) := by
  have hlog := abs_le.mp log2_near_14
  have hHp : (0 : ℝ) < H := Rat.cast_pos.mpr hH
  have hq : |((138629436111989 / 200000000000000 : ℝ) / (H : ℝ) - (k0 : ℝ))| +
      (1 / 10 ^ 14 : ℝ) / (H : ℝ) ≤ (dk : ℝ) := by
    have h2 := Rat.cast_le (K := ℝ).mpr h1; push_cast at h2; exact h2
  have hd : |Real.log 2 / (H : ℝ) - (138629436111989 / 200000000000000 : ℝ) / (H : ℝ)| ≤
      (1 / 10 ^ 14 : ℝ) / (H : ℝ) := by
    rw [← sub_div, abs_div, abs_of_pos hHp]
    push_cast at hlog
    exact div_le_div_of_nonneg_right (abs_le.mpr hlog) hHp.le
  exact (abs_sub_le _ ((138629436111989 / 200000000000000 : ℝ) / (H : ℝ)) _).trans (by linarith)

private lemma satPClosed_stage2_eq {β k t : ℝ} (hts : satTs ≤ t) :
    satPClosed β k t =
      β * (8 / 10 + 9 / 20 * ((1 - Real.exp (-k * satTs)) / k)) *
        Real.exp (-k * (t - satTs)) := by
  rw [satPClosed_def]; split_ifs with h
  · obtain rfl : t = satTs := le_antisymm h hts
    rw [sub_self, mul_zero, Real.exp_zero, mul_one, satTs_def]; ring
  · rw [satTs_def]; ring

private lemma satExcess_mono {i : Fin 3} (hi : i = 1 ∨ i = 2) {β k : ℝ}
    (hβ0 : 98 / 100 ≤ β) (hβ1 : β ≤ 1) (hk0 : 0 < k) (hk1 : k ≤ 1 / 20) :
    MonotoneOn (fun t => satPClosed β k t - satM i t) (Set.Icc 0 satT) := by
  have hts0 : (0 : ℝ) ≤ satTs := by rw [satTs_def]; norm_num
  have hts_le_T : satTs ≤ satT := by rw [satTs_def, satT_def]; norm_num
  have hb_ge : (1 / 2 : ℝ) ≤ satB i := by
    rcases hi with rfl | rfl <;> norm_num [satB_def]
  have hm_deriv : ∀ t : ℝ, HasDerivAt (satM i) (-9 / 10 * satB i) t := fun t => by
    have h1 := (((hasDerivAt_id' t).const_mul (-9 / 10)).const_add
      (32627 / 10000)).const_mul (satB i) |>.const_add (satA i)
    have heq : (fun x : ℝ => satA i + satB i * (32627 / 10000 + -9 / 10 * x)) = satM i := by
      ext x; rw [satM_def]; ring
    rw [heq] at h1
    exact h1.congr_deriv (by ring)
  let f1 : ℝ → ℝ := fun t =>
    β * (16 / 10 - 9 / 20 * t + (9 / 20) / k * (1 - Real.exp (-k * t))) - satM i t
  have hf1_mono : MonotoneOn f1 (Set.Icc 0 satTs) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 satTs)
      (f' := fun t => β * (-9 / 20 + 9 / 20 * Real.exp (-k * t)) - (-9 / 10 * satB i))
      (fun t _ => ?_) (fun t _ => ?_) (fun t ht => ?_)
    · have hMeq : satM i = fun x => satA i + satB i * (32627 / 10000 - 9 / 10 * x) :=
        funext (satM_def i)
      dsimp only [f1]; rw [hMeq]
      exact ((continuous_const.mul ((continuous_const.sub (continuous_const.mul continuous_id)).add
        (continuous_const.mul (continuous_const.sub (Real.continuous_exp.comp
          (continuous_const.mul continuous_id)))))).sub
        (continuous_const.add (continuous_const.mul (continuous_const.sub
          (continuous_const.mul continuous_id))))).continuousWithinAt
    · have hexp : HasDerivAt (fun x => Real.exp (-k * x)) (-k * Real.exp (-k * t)) t := by
        simpa [mul_comm] using ((hasDerivAt_id' t).const_mul (-k)).exp
      have hd1 : HasDerivAt (fun x => 16 / 10 - 9 / 20 * x +
          (9 / 20) / k * (1 - Real.exp (-k * x))) (-9 / 20 + 9 / 20 * Real.exp (-k * t)) t := by
        have hlin := (hasDerivAt_const t (16 / 10 : ℝ)).sub
          ((hasDerivAt_id' t).const_mul (9 / 20))
        have hdiv := ((hasDerivAt_const t (1 : ℝ)).sub hexp).const_mul ((9 / 20) / k)
        convert hlin.add hdiv using 1; field_simp [hk0.ne']; ring
      exact ((hd1.const_mul β).sub (hm_deriv t)).hasDerivWithinAt
    · rw [interior_Icc] at ht
      have hkt : k * t ≤ 4 / 45 := by
        have ht_le : t ≤ 16 / 9 := ht.2.le.trans (by rw [satTs_def])
        nlinarith [ht.1]
      have hexp_ge : 41 / 45 ≤ Real.exp (-k * t) := by
        linarith [Real.add_one_le_exp (-k * t)]
      have hexp_le1 : Real.exp (-k * t) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
      have hnonpos : -9 / 20 + 9 / 20 * Real.exp (-k * t) ≤ 0 := by linarith
      have h1 : -1 / 25 ≤ β * (-9 / 20 + 9 / 20 * Real.exp (-k * t)) := by nlinarith
      linarith
  let C : ℝ := β * (8 / 10 + 9 / 20 * ((1 - Real.exp (-k * satTs)) / k))
  let f2 : ℝ → ℝ := fun t => C * Real.exp (-k * (t - satTs)) - satM i t
  have hC_nn : 0 ≤ C := by
    have he1 : Real.exp (-k * satTs) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    exact mul_nonneg (by linarith) (add_nonneg (by norm_num) (mul_nonneg (by norm_num)
      (div_nonneg (sub_nonneg.mpr he1) hk0.le)))
  have hC_le : C ≤ 16 / 10 := by
    have h1 : 1 - Real.exp (-k * satTs) ≤ k * satTs := by
      linarith [Real.add_one_le_exp (-k * satTs)]
    have h2 : (1 - Real.exp (-k * satTs)) / k ≤ 16 / 9 := by
      rw [div_le_iff₀ hk0]; rw [satTs_def] at h1 ⊢; linarith
    have h2_nn : 0 ≤ (1 - Real.exp (-k * satTs)) / k :=
      div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))) hk0.le
    calc C ≤ 1 * (8 / 10 + 9 / 20 * (16 / 9)) :=
          mul_le_mul hβ1 (by linarith) (by linarith) zero_le_one
      _ = 16 / 10 := by norm_num
  have hf2_mono : MonotoneOn f2 (Set.Icc satTs satT) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc satTs satT)
      (f' := fun t => C * (-k * Real.exp (-k * (t - satTs))) - (-9 / 10 * satB i))
      (fun t _ => ?_) (fun t _ => ?_) (fun t ht => ?_)
    · have hMeq : satM i = fun x => satA i + satB i * (32627 / 10000 - 9 / 10 * x) :=
        funext (satM_def i)
      dsimp only [f2]; rw [hMeq]
      exact ((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const)))).sub
        (continuous_const.add (continuous_const.mul (continuous_const.sub
          (continuous_const.mul continuous_id))))).continuousWithinAt
    · have hexp : HasDerivAt (fun x => Real.exp (-k * (x - satTs)))
          (-k * Real.exp (-k * (t - satTs))) t := by
        have hlin : HasDerivAt (fun x => -k * (x - satTs)) (-k) t := by
          convert ((hasDerivAt_id' t).sub_const satTs).const_mul (-k) using 1; ring
        simpa [mul_comm] using hlin.exp
      exact ((hexp.const_mul C).sub (hm_deriv t)).hasDerivWithinAt
    · rw [interior_Icc] at ht
      have he1 : Real.exp (-k * (t - satTs)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
      have he0 : 0 ≤ Real.exp (-k * (t - satTs)) := (Real.exp_pos _).le
      have hke : k * Real.exp (-k * (t - satTs)) ≤ 1 / 20 := by nlinarith
      have hke0 : 0 ≤ k * Real.exp (-k * (t - satTs)) := mul_nonneg hk0.le he0
      have h1 : -2 / 25 ≤ C * (-k * Real.exp (-k * (t - satTs))) := by nlinarith
      linarith
  have heq1 : ∀ t ≤ satTs, satPClosed β k t - satM i t = f1 t := fun t ht => by
    rw [satPClosed_def, ite_eq_left_iff.mpr (fun h => absurd ht h)]
  have heq2 : ∀ t, satTs ≤ t → satPClosed β k t - satM i t = f2 t := fun t ht => by
    rw [satPClosed_stage2_eq ht]
  intro x hx y hy hxy
  dsimp only
  rcases le_or_gt x satTs with hxs | hxs <;> rcases le_or_gt y satTs with hys | hys
  · rw [heq1 x hxs, heq1 y hys]; exact hf1_mono ⟨hx.1, hxs⟩ ⟨hy.1, hys⟩ hxy
  · calc satPClosed β k x - satM i x = f1 x := heq1 x hxs
      _ ≤ f1 satTs := hf1_mono ⟨hx.1, hxs⟩ ⟨hts0, le_rfl⟩ hxs
      _ = f2 satTs := by rw [← heq1 satTs le_rfl, ← heq2 satTs le_rfl]
      _ ≤ f2 y := hf2_mono ⟨le_rfl, hts_le_T⟩ ⟨hys.le, hy.2⟩ hys.le
      _ = satPClosed β k y - satM i y := (heq2 y hys.le).symm
  · exact absurd (by linarith : satTs < satTs) (lt_irrefl _)
  · rw [heq2 x hxs.le, heq2 y hys.le]
    exact hf2_mono ⟨hxs.le, hx.2⟩ ⟨hys.le, hy.2⟩ hxy

private lemma satQuad_of_approx (i : Fin 3) {βQ H a b t0 hw : ℚ}
    {P_poly D_round S_poly : List ℚ} {errP dD_ub dS_ub I_mid I_err : ℚ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 22627 / 9000)
    (ht0 : t0 = (a + b) / 2) (hhw : hw = (b - a) / 2) (hk : 0 < Real.log 2 / (H : ℝ))
    (hP_approx : ∀ u : ℝ, |u| ≤ (hw : ℝ) →
      |satPClosed (βQ : ℝ) (Real.log 2 / (H : ℝ)) ((t0 : ℝ) + u) -
        (βQ : ℝ) * qEval P_poly u| ≤ (errP : ℝ))
    (hD_pos : ∀ t ∈ Set.Icc (a : ℝ) (b : ℝ),
      0 ≤ satPClosed (βQ : ℝ) (Real.log 2 / (H : ℝ)) t - satM i t)
    (hm_pos : 0 < satAQ i + satBQ i * (32627 / 10000 - 9 / 10 * b))
    (hdD : errP + qAbsEval (qSub (qSub (qScale βQ P_poly)
      [satAQ i + satBQ i * (32627 / 10000 - 9 / 10 * t0), -9 / 10 * satBQ i])
      D_round) hw ≤ dD_ub)
    (hdS : (dD_ub + qAbsEval (qSub D_round (qMul
      [satAQ i + satBQ i * (32627 / 10000 - 9 / 10 * t0), -9 / 10 * satBQ i]
      S_poly)) hw) / (satAQ i + satBQ i * (32627 / 10000 - 9 / 10 * b)) ≤ dS_ub)
    (hI : |qIntSymm (qScale (satCQ i) (qMul S_poly S_poly)) hw - I_mid| +
      2 * hw * satCQ i * dS_ub * (2 * qAbsEval S_poly hw + dS_ub) ≤ I_err) :
    |(∫ t in (a : ℝ)..(b : ℝ), satPhi i (max 0 ((satPClosed (βQ : ℝ)
      (Real.log 2 / (H : ℝ)) t - satM i t) / satM i t))) - (I_mid : ℝ)| ≤ (I_err : ℝ) := by
  let k := Real.log 2 / (H : ℝ)
  let M_poly : List ℚ := [satAQ i + satBQ i * (32627 / 10000 - 9 / 10 * t0), -9 / 10 * satBQ i]
  let M_min : ℚ := satAQ i + satBQ i * (32627 / 10000 - 9 / 10 * b)
  let Q_poly : List ℚ := qScale (satCQ i) (qMul S_poly S_poly)
  have hab_r : (a : ℝ) ≤ (b : ℝ) := Rat.cast_le.mpr hab
  have ha_r : (0 : ℝ) ≤ (a : ℝ) := Rat.cast_nonneg.mpr ha
  have hb_r : (b : ℝ) ≤ satT := by
    rw [satT_def]; exact (Rat.cast_le (K := ℝ).mpr hb).trans_eq (by push_cast; rfl)
  have hm_min_pos : 0 < (M_min : ℝ) := Rat.cast_pos.mpr hm_pos
  have hc_nn : (0 : ℝ) ≤ satCQ i := by
    fin_cases i
    · dsimp; rw [satCQ0]; norm_num
    · dsimp; rw [satCQ1]; norm_num
    · dsimp; rw [satCQ2]; norm_num
  have hM_min_eq : (M_min : ℝ) = satM i (b : ℝ) := by
    rw [satM_def, ← satA_cast, ← satB_cast]; dsimp only [M_min]; push_cast; ring
  have hpt : ∀ t ∈ Set.Icc (a : ℝ) (b : ℝ),
      |satPhi i (max 0 ((satPClosed (βQ : ℝ) k t - satM i t) / satM i t)) -
        qEval Q_poly (t - (t0 : ℝ))| ≤
      (satCQ i : ℝ) * (dS_ub : ℝ) * (2 * (qAbsEval S_poly hw : ℝ) + (dS_ub : ℝ)) := by
    intro t ht
    let u : ℝ := t - (t0 : ℝ)
    have ht_eq : t = (t0 : ℝ) + u := by dsimp only [u]; ring
    have hu_abs : |u| ≤ (hw : ℝ) := by
      dsimp only [u]; rw [ht0, hhw]; push_cast; rw [abs_le]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hMs_ge : (M_min : ℝ) ≤ satM i t := by rw [hM_min_eq]; exact satM_antitone i ht.2
    have hMs_pos : 0 < satM i t := hm_min_pos.trans_le hMs_ge
    rw [max_eq_right (div_nonneg (hD_pos t ht) hMs_pos.le)]
    have hM_eq : M_poly =
        [satAQ i + satBQ i * (32627 / 10000 - 9 / 10 * t0), -9 / 10 * satBQ i] := rfl
    have hD_diff : |satPClosed (βQ : ℝ) k t - satM i t - qEval D_round u| ≤ (dD_ub : ℝ) := by
      have h1 := hP_approx u hu_abs
      have h2 : satM i t = qEval M_poly u := by rw [ht_eq]; exact satM_shift_eq i t0 u
      have h3 := qEval_abs_le (qSub (qSub (qScale βQ P_poly) M_poly) D_round) hu_abs
      rw [qEval_sub, qEval_sub, qEval_scale] at h3
      have hdDr := Rat.cast_le (K := ℝ).mpr hdD; push_cast at hdDr
      rw [← hM_eq] at hdDr
      have hsub : satPClosed (βQ : ℝ) k t - satM i t - qEval D_round u =
          (satPClosed (βQ : ℝ) k ((t0 : ℝ) + u) - (βQ : ℝ) * qEval P_poly u) +
          (((βQ : ℝ) * qEval P_poly u - qEval M_poly u) - qEval D_round u) := by
        rw [← ht_eq, ← h2]; ring
      rw [hsub]; exact (abs_add_le _ _).trans (by linarith)
    have hS_diff : |(satPClosed (βQ : ℝ) k t - satM i t) / satM i t - qEval S_poly u| ≤
        (dS_ub : ℝ) := by
      rw [div_sub' hMs_pos.ne', abs_div, abs_of_pos hMs_pos]
      have h2 : satM i t = qEval M_poly u := by rw [ht_eq]; exact satM_shift_eq i t0 u
      have hnum : |satPClosed (βQ : ℝ) k t - satM i t - satM i t * qEval S_poly u| ≤
          (dD_ub : ℝ) + (qAbsEval (qSub D_round (qMul M_poly S_poly)) hw : ℝ) := by
        have hr := qEval_abs_le (qSub D_round (qMul M_poly S_poly)) hu_abs
        rw [qEval_sub, qEval_mul, ← h2] at hr
        exact (abs_sub_le _ (qEval D_round u) _).trans (add_le_add hD_diff hr)
      have hdSr := Rat.cast_le (K := ℝ).mpr hdS; push_cast at hdSr
      have hM_min_cast : (M_min : ℝ) =
          (satAQ i : ℝ) + (satBQ i : ℝ) * (32627 / 10000 - 9 / 10 * (b : ℝ)) := by
        dsimp only [M_min]; push_cast; rfl
      rw [← hM_min_cast, ← hM_eq] at hdSr
      calc _ ≤ ((dD_ub : ℝ) + (qAbsEval (qSub D_round (qMul M_poly S_poly)) hw : ℝ)) /
              (M_min : ℝ) :=
            div_le_div₀ ((abs_nonneg _).trans hnum) hnum hm_min_pos hMs_ge
        _ ≤ (dS_ub : ℝ) := hdSr
    have hdS_nn : (0 : ℝ) ≤ (dS_ub : ℝ) := (abs_nonneg _).trans hS_diff
    set St := (satPClosed (βQ : ℝ) k t - satM i t) / satM i t
    set Sq := qEval S_poly u
    have hQ_val : qEval Q_poly u = (satCQ i : ℝ) * Sq ^ 2 := by
      simp only [Q_poly, qEval_scale, qEval_mul]; dsimp only [Sq]; ring
    rw [satPhi_def, ← satC_cast, hQ_val, ← mul_sub, abs_mul, abs_of_nonneg hc_nn,
      show St ^ 2 - Sq ^ 2 = (St - Sq) * (2 * Sq + (St - Sq)) by ring, abs_mul]
    have hSq_abs : |Sq| ≤ (qAbsEval S_poly hw : ℝ) := qEval_abs_le S_poly hu_abs
    have hsum_abs : |2 * Sq + (St - Sq)| ≤ 2 * (qAbsEval S_poly hw : ℝ) + (dS_ub : ℝ) :=
      (abs_add_le _ _).trans (by rw [abs_mul, abs_of_pos zero_lt_two]; linarith)
    calc (satCQ i : ℝ) * (|St - Sq| * |2 * Sq + (St - Sq)|)
        ≤ (satCQ i : ℝ) * ((dS_ub : ℝ) * (2 * (qAbsEval S_poly hw : ℝ) + (dS_ub : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hS_diff hsum_abs (abs_nonneg _) hdS_nn) hc_nn
      _ = _ := by ring
  have hcont_f : ContinuousOn (fun t => satPhi i (max 0
      ((satPClosed (βQ : ℝ) k t - satM i t) / satM i t))) (Set.Icc (a : ℝ) (b : ℝ)) := by
    have hP := (satPClosed_continuousOn (β := (βQ : ℝ)) hk).mono
      (Set.Icc_subset_Icc ha_r hb_r)
    have hMeq : satM i = fun t => satA i + satB i * (32627 / 10000 - 9 / 10 * t) :=
      funext (satM_def i)
    have hM : ContinuousOn (satM i) (Set.Icc (a : ℝ) (b : ℝ)) := by
      rw [hMeq]
      exact continuousOn_const.add (continuousOn_const.mul
        (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)))
    have hS : ContinuousOn (fun t => max 0 ((satPClosed (βQ : ℝ) k t - satM i t) / satM i t))
        (Set.Icc (a : ℝ) (b : ℝ)) :=
      (continuous_const.max continuous_id).comp_continuousOn
        ((hP.sub hM).div hM fun t ht => (satM_pos i (ht.2.trans hb_r)).ne')
    simp_rw [satPhi_def]
    exact (continuous_const.mul (continuous_pow 2)).continuousOn.comp hS fun _ _ => Set.mem_univ _
  have hint_f : IntervalIntegrable (fun t => satPhi i (max 0
      ((satPClosed (βQ : ℝ) k t - satM i t) / satM i t))) volume (a : ℝ) (b : ℝ) :=
    (Set.uIcc_of_le hab_r ▸ hcont_f).intervalIntegrable
  have hint_Q : IntervalIntegrable (fun t => qEval Q_poly (t - (t0 : ℝ))) volume
      (a : ℝ) (b : ℝ) :=
    ((qEval_continuous Q_poly).comp (continuous_id.sub continuous_const)).intervalIntegrable _ _
  have hsymm : ∫ t in (a : ℝ)..(b : ℝ), qEval Q_poly (t - (t0 : ℝ)) =
      (qIntSymm Q_poly hw : ℝ) := by
    have ha_eq : (a : ℝ) = (t0 : ℝ) - (hw : ℝ) := by rw [ht0, hhw]; push_cast; ring
    have hb_eq : (b : ℝ) = (t0 : ℝ) + (hw : ℝ) := by rw [ht0, hhw]; push_cast; ring
    rw [ha_eq, hb_eq]; exact integral_qEval_symm Q_poly (t0 : ℝ) hw
  have hint_diff : |(∫ t in (a : ℝ)..(b : ℝ), satPhi i (max 0
        ((satPClosed (βQ : ℝ) k t - satM i t) / satM i t))) - (qIntSymm Q_poly hw : ℝ)| ≤
      2 * (hw : ℝ) * (satCQ i : ℝ) * (dS_ub : ℝ) *
        (2 * (qAbsEval S_poly hw : ℝ) + (dS_ub : ℝ)) := by
    rw [← hsymm, ← intervalIntegral.integral_sub hint_f hint_Q, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := (satCQ i : ℝ) * (dS_ub : ℝ) * (2 * (qAbsEval S_poly hw : ℝ) + (dS_ub : ℝ)))
      fun t ht => ?_).trans_eq ?_
    · rw [Set.uIoc_of_le hab_r] at ht; rw [Real.norm_eq_abs]
      exact hpt t ⟨ht.1.le, ht.2⟩
    · have hba : (b : ℝ) - (a : ℝ) = 2 * (hw : ℝ) := by rw [hhw]; push_cast; ring
      rw [abs_of_nonneg (sub_nonneg.mpr hab_r), hba]; ring
  have hIr := Rat.cast_le (K := ℝ).mpr hI; push_cast at hIr
  exact (abs_sub_le _ (qIntSymm Q_poly hw : ℝ) _).trans (by linarith)

private lemma satQuad_stage1 (i : Fin 3) {βQ H k0 dk a b : ℚ}
    (D_round S_poly : List ℚ) {dD_ub dS_ub I_mid I_err : ℚ}
    (hβ0 : 0 ≤ βQ) (hH : 0 < H) (hk0 : 0 < k0)
    (hk_dk : |Real.log 2 / (H : ℝ) - (k0 : ℝ)| ≤ (dk : ℝ))
    (hk_hi : Real.log 2 / (H : ℝ) * (16 / 9 : ℝ) ≤ 1 / 2)
    (hk0_hi : (k0 : ℝ) * (16 / 9 : ℝ) ≤ 1 / 2)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 16 / 9)
    (hD_pos : ∀ t ∈ Set.Icc (a : ℝ) (b : ℝ),
      0 ≤ satPClosed (βQ : ℝ) (Real.log 2 / (H : ℝ)) t - satM i t)
    (hm_pos : 0 < satAQ i + satBQ i * (32627 / 10000 - 9 / 10 * b))
    (hdD : let t0 := (a + b) / 2; let hw := (b - a) / 2
      let y0 := qEvalQ (qOneSubExpDiv k0 12) t0; let e0 := qEvalQ (qExpTaylor (-k0) 12) t0
      let P0 := qAdd [16 / 10 - 9 / 20 * t0 + 9 / 20 * y0, -9 / 20]
        (qScale (9 / 20 * e0) (qOneSubExpDiv k0 10))
      let errP := βQ * (9 / 20 * (errOneSub k0 dk t0 12 +
        errExp k0 dk t0 12 * (qAbsEval (qOneSubExpDiv k0 10) hw + errOneSub k0 dk hw 10) +
        |e0| * errOneSub k0 dk hw 10))
      errP + qAbsEval (qSub (qSub (qScale βQ P0)
        [satAQ i + satBQ i * (32627 / 10000 - 9 / 10 * t0), -9 / 10 * satBQ i])
        D_round) hw ≤ dD_ub)
    (hdS : let t0 := (a + b) / 2; let hw := (b - a) / 2
      (dD_ub + qAbsEval (qSub D_round (qMul
        [satAQ i + satBQ i * (32627 / 10000 - 9 / 10 * t0), -9 / 10 * satBQ i]
        S_poly)) hw) / (satAQ i + satBQ i * (32627 / 10000 - 9 / 10 * b)) ≤ dS_ub)
    (hI : let hw := (b - a) / 2
      |qIntSymm (qScale (satCQ i) (qMul S_poly S_poly)) hw - I_mid| +
        2 * hw * satCQ i * dS_ub * (2 * qAbsEval S_poly hw + dS_ub) ≤ I_err) :
    |(∫ t in (a : ℝ)..(b : ℝ), satPhi i (max 0 ((satPClosed (βQ : ℝ)
      (Real.log 2 / (H : ℝ)) t - satM i t) / satM i t))) - (I_mid : ℝ)| ≤ (I_err : ℝ) := by
  let t0 := (a + b) / 2
  let hw := (b - a) / 2
  have hk_pos : 0 < Real.log 2 / (H : ℝ) :=
    div_pos (Real.log_pos one_lt_two) (Rat.cast_pos.mpr hH)
  let y0 := qEvalQ (qOneSubExpDiv k0 12) t0
  let e0 := qEvalQ (qExpTaylor (-k0) 12) t0
  let P0 := qAdd [16 / 10 - 9 / 20 * t0 + 9 / 20 * y0, -9 / 20]
    (qScale (9 / 20 * e0) (qOneSubExpDiv k0 10))
  let errP := βQ * (9 / 20 * (errOneSub k0 dk t0 12 +
    errExp k0 dk t0 12 * (qAbsEval (qOneSubExpDiv k0 10) hw + errOneSub k0 dk hw 10) +
    |e0| * errOneSub k0 dk hw 10))
  have hP := fun u hu => satPClosed_stage1_approx (β := (βQ : ℝ)) (k := Real.log 2 / (H : ℝ))
    (u := u) (k0 := k0) (dk := dk) (t0 := t0) (h := hw) (n0 := 12) (nU := 10)
    (Rat.cast_nonneg.mpr hβ0) hk_pos hk0 hk_dk hk_hi hk0_hi (by dsimp only [hw]; linarith)
    (by dsimp only [t0, hw]; linarith) (by dsimp only [t0, hw]; linarith) hu
    (by norm_num) (by norm_num)
  refine satQuad_of_approx i (P_poly := P0) (errP := errP) ha hab (hb.trans (by norm_num))
    rfl rfl hk_pos (fun u hu => by
      have h := hP u hu
      rw [show (t0 : ℝ) = ((a : ℝ) + (b : ℝ)) / 2 by dsimp only [t0]; push_cast; rfl] at h
      dsimp only [y0, e0, P0, errP] at h ⊢
      push_cast at h ⊢; exact h) hD_pos hm_pos hdD hdS hI

private lemma satQuad_stage2 (i : Fin 3) {βQ H k0 dk a b c0 dc : ℚ}
    (D_round S_poly : List ℚ) {dD_ub dS_ub I_mid I_err : ℚ}
    (hβ0 : 0 ≤ βQ) (hH : 0 < H) (hk0 : 0 < k0)
    (hk_dk : |Real.log 2 / (H : ℝ) - (k0 : ℝ)| ≤ (dk : ℝ))
    (hk_hi : Real.log 2 / (H : ℝ) * (16 / 9 : ℝ) ≤ 1 / 2)
    (hk0_hi : (k0 : ℝ) * (16 / 9 : ℝ) ≤ 1 / 2)
    (ha : 16 / 9 ≤ a) (hab : a ≤ b) (hb : b ≤ 22627 / 9000)
    (hc0 : |((8 / 10 + 9 / 20 * qEvalQ (qOneSubExpDiv k0 12) (16 / 9)) *
      qEvalQ (qExpTaylor (-k0) 12) ((a + b) / 2 - 16 / 9) - c0 : ℚ)| ≤ dc)
    (hD_pos : ∀ t ∈ Set.Icc (a : ℝ) (b : ℝ),
      0 ≤ satPClosed (βQ : ℝ) (Real.log 2 / (H : ℝ)) t - satM i t)
    (hm_pos : 0 < satAQ i + satBQ i * (32627 / 10000 - 9 / 10 * b))
    (hdD : let t0 := (a + b) / 2; let hw := (b - a) / 2
      let errP := βQ * (2 * (9 / 20 * errOneSub k0 dk (16 / 9) 12 +
        |8 / 10 + 9 / 20 * qEvalQ (qOneSubExpDiv k0 12) (16 / 9)| *
          errExp k0 dk (t0 - 16 / 9) 12 + dc) + |c0| * errExp k0 dk hw 10)
      errP + qAbsEval (qSub (qSub (qScale (βQ * c0) (qExpTaylor (-k0) 10))
        [satAQ i + satBQ i * (32627 / 10000 - 9 / 10 * t0), -9 / 10 * satBQ i])
        D_round) hw ≤ dD_ub)
    (hdS : let t0 := (a + b) / 2; let hw := (b - a) / 2
      (dD_ub + qAbsEval (qSub D_round (qMul
        [satAQ i + satBQ i * (32627 / 10000 - 9 / 10 * t0), -9 / 10 * satBQ i]
        S_poly)) hw) / (satAQ i + satBQ i * (32627 / 10000 - 9 / 10 * b)) ≤ dS_ub)
    (hI : let hw := (b - a) / 2
      |qIntSymm (qScale (satCQ i) (qMul S_poly S_poly)) hw - I_mid| +
        2 * hw * satCQ i * dS_ub * (2 * qAbsEval S_poly hw + dS_ub) ≤ I_err) :
    |(∫ t in (a : ℝ)..(b : ℝ), satPhi i (max 0 ((satPClosed (βQ : ℝ)
      (Real.log 2 / (H : ℝ)) t - satM i t) / satM i t))) - (I_mid : ℝ)| ≤ (I_err : ℝ) := by
  let t0 := (a + b) / 2
  let hw := (b - a) / 2
  have hk_pos : 0 < Real.log 2 / (H : ℝ) :=
    div_pos (Real.log_pos one_lt_two) (Rat.cast_pos.mpr hH)
  have hhw_le : hw ≤ 16 / 9 := by dsimp only [hw]; linarith
  have hk_hw : Real.log 2 / (H : ℝ) * (hw : ℝ) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (Rat.cast_le (K := ℝ).mpr hhw_le) hk_pos.le).trans
      (by push_cast; exact hk_hi)
  have hk0_hw : (k0 : ℝ) * (hw : ℝ) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (Rat.cast_le (K := ℝ).mpr hhw_le)
      (Rat.cast_nonneg.mpr hk0.le)).trans (by push_cast; exact hk0_hi)
  let P0 := qScale c0 (qExpTaylor (-k0) 10)
  let errP := βQ * (2 * (9 / 20 * errOneSub k0 dk (16 / 9) 12 +
    |8 / 10 + 9 / 20 * qEvalQ (qOneSubExpDiv k0 12) (16 / 9)| *
      errExp k0 dk (t0 - 16 / 9) 12 + dc) + |c0| * errExp k0 dk hw 10)
  have hP := fun u hu => satPClosed_stage2_approx (β := (βQ : ℝ)) (k := Real.log 2 / (H : ℝ))
    (u := u) (k0 := k0) (dk := dk) (t0 := t0) (h := hw) (c0 := c0) (δc := dc) (nTs := 12)
    (nU := 10) (Rat.cast_nonneg.mpr hβ0) hk_pos hk0 hk_dk hk_hi hk0_hi
    (by dsimp only [hw]; linarith) (by dsimp only [t0, hw]; linarith)
    (by dsimp only [t0]; linarith) hu hk_hw hk0_hw (by norm_num) (by norm_num) hc0
  refine satQuad_of_approx i (P_poly := P0) (errP := errP) (ha.trans' (by norm_num))
    hab hb rfl rfl hk_pos
    (fun u hu => by
      have h := hP u hu
      rw [mul_assoc, ← qEval_scale] at h
      rw [show (t0 : ℝ) = ((a : ℝ) + (b : ℝ)) / 2 by dsimp only [t0]; push_cast; rfl] at h
      dsimp only [P0, errP] at h ⊢
      push_cast at h ⊢; exact h) hD_pos hm_pos ?_ hdS hI
  have hqs : qScale βQ P0 = qScale (βQ * c0) (qExpTaylor (-k0) 10) := by
    dsimp only [P0]; clear hP; induction qExpTaylor (-k0) 10 with
    | nil => simp only [qeS0]
    | cons x xs ih => simp only [qeS1, mul_assoc, ih]
  rw [hqs]; exact hdD

private lemma satCompRisk_split_mono {i : Fin 3} (hi : i = 1 ∨ i = 2) {βQ H a0 a1 : ℚ}
    (hβ : 98 / 100 ≤ βQ ∧ βQ ≤ 1) (hk_pos : 0 < Real.log 2 / (H : ℝ))
    (hk_hi : Real.log 2 / (H : ℝ) ≤ 1 / 20) (ha0 : 0 ≤ a0) (ha01 : a0 ≤ a1)
    (ha1 : a1 ≤ 22627 / 9000)
    (hD0 : satPClosed (βQ : ℝ) (Real.log 2 / (H : ℝ)) (a0 : ℝ) - satM i (a0 : ℝ) ≤ 0)
    (hD1 : 0 ≤ satPClosed (βQ : ℝ) (Real.log 2 / (H : ℝ)) (a1 : ℝ) - satM i (a1 : ℝ))
    {D1_ub : ℚ}
    (hD1_ub : satPClosed (βQ : ℝ) (Real.log 2 / (H : ℝ)) (a1 : ℝ) - satM i (a1 : ℝ) ≤ (D1_ub : ℝ))
    (hD1_ub_nn : 0 ≤ D1_ub)
    (hM1_pos : 0 < satAQ i + satBQ i * (32627 / 10000 - 9 / 10 * a1)) :
    (∀ t ∈ Set.Icc (a1 : ℝ) satT,
      0 ≤ satPClosed (βQ : ℝ) (Real.log 2 / (H : ℝ)) t - satM i t) ∧
    |satCompRisk i (βQ : ℝ) (Real.log 2 / (H : ℝ)) -
      ∫ t in (a1 : ℝ)..satT, satPhi i (max 0 ((satPClosed (βQ : ℝ)
        (Real.log 2 / (H : ℝ)) t - satM i t) / satM i t))| ≤
      ((a1 - a0) * satCQ i *
        (D1_ub / (satAQ i + satBQ i * (32627 / 10000 - 9 / 10 * a1))) ^ 2 : ℚ) := by
  let k := Real.log 2 / (H : ℝ)
  have hβr0 : (98 / 100 : ℝ) ≤ (βQ : ℝ) := by simpa using Rat.cast_le (K := ℝ).mpr hβ.1
  have hβr1 : (βQ : ℝ) ≤ 1 := by simpa using Rat.cast_le (K := ℝ).mpr hβ.2
  have hmono := satExcess_mono hi hβr0 hβr1 hk_pos hk_hi
  have ha0_r : (0 : ℝ) ≤ a0 := Rat.cast_nonneg.mpr ha0
  have ha01_r : (a0 : ℝ) ≤ a1 := Rat.cast_le.mpr ha01
  have ha1_r : (a1 : ℝ) ≤ satT := by
    rw [satT_def]; simpa using Rat.cast_le (K := ℝ).mpr ha1
  have hD_pos : ∀ t ∈ Set.Icc (a1 : ℝ) satT, 0 ≤ satPClosed (βQ : ℝ) k t - satM i t :=
    fun t ht => hD1.trans (hmono ⟨ha0_r.trans ha01_r, ha1_r⟩
      ⟨(ha0_r.trans ha01_r).trans ht.1, ht.2⟩ ht.1)
  refine ⟨hD_pos, ?_⟩
  let f : ℝ → ℝ := fun t => satPhi i (max 0 ((satPClosed (βQ : ℝ) k t - satM i t) / satM i t))
  have hf_cont : ContinuousOn f (Set.Icc 0 satT) := by
    have hP := satPClosed_continuousOn (β := (βQ : ℝ)) hk_pos
    have hMeq : satM i = fun t => satA i + satB i * (32627 / 10000 - 9 / 10 * t) :=
      funext (satM_def i)
    have hM : ContinuousOn (satM i) (Set.Icc 0 satT) := by
      rw [hMeq]
      exact continuousOn_const.add (continuousOn_const.mul
        (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)))
    have hS : ContinuousOn (fun t => max 0 ((satPClosed (βQ : ℝ) k t - satM i t) / satM i t))
        (Set.Icc 0 satT) :=
      (continuous_const.max continuous_id).comp_continuousOn
        ((hP.sub hM).div hM fun t ht => (satM_pos i ht.2).ne')
    simp_rw [f, satPhi_def]
    exact (continuous_const.mul (continuous_pow 2)).continuousOn.comp hS fun _ _ => Set.mem_univ _
  have hint : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → y ≤ satT → IntervalIntegrable f volume x y :=
    fun hx hxy hy =>
      (Set.uIcc_of_le hxy ▸ hf_cont.mono (Set.Icc_subset_Icc hx hy)).intervalIntegrable
  have hsplit : satCompRisk i (βQ : ℝ) k =
      (∫ t in (0 : ℝ)..(a0 : ℝ), f t) + (∫ t in (a0 : ℝ)..(a1 : ℝ), f t) +
        ∫ t in (a1 : ℝ)..satT, f t := by
    rw [satCompRisk_def]
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (hint le_rfl (ha0_r.trans ha01_r) ha1_r) (hint (ha0_r.trans ha01_r) ha1_r le_rfl),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hint le_rfl ha0_r (ha01_r.trans ha1_r)) (hint ha0_r ha01_r ha1_r)]
  have h1_zero : ∫ t in (0 : ℝ)..(a0 : ℝ), f t = 0 := by
    refine (intervalIntegral.integral_congr fun t ht => ?_).trans intervalIntegral.integral_zero
    rw [Set.uIcc_of_le ha0_r] at ht
    have hle := (hmono ⟨ht.1, ht.2.trans (ha01_r.trans ha1_r)⟩
      ⟨ha0_r, ha01_r.trans ha1_r⟩ ht.2).trans hD0
    dsimp only [f]
    rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg hle (satM_pos i (ht.2.trans
      (ha01_r.trans ha1_r))).le), satPhi_def, zero_pow two_ne_zero, mul_zero]
  have hc_nn : (0 : ℝ) ≤ satCQ i := by
    fin_cases i
    · dsimp; rw [satCQ0]; norm_num
    · dsimp; rw [satCQ1]; norm_num
    · dsimp; rw [satCQ2]; norm_num
  have h2_nn : 0 ≤ ∫ t in (a0 : ℝ)..(a1 : ℝ), f t :=
    intervalIntegral.integral_nonneg ha01_r fun t _ => by
      dsimp only [f]; rw [satPhi_def, ← satC_cast]; exact mul_nonneg hc_nn (sq_nonneg _)
  let M1 : ℚ := satAQ i + satBQ i * (32627 / 10000 - 9 / 10 * a1)
  have hM1_eq : (M1 : ℝ) = satM i (a1 : ℝ) := by
    rw [satM_def, ← satA_cast, ← satB_cast]; dsimp only [M1]; push_cast; ring
  have hM1_r : 0 < (M1 : ℝ) := Rat.cast_pos.mpr hM1_pos
  have h2_le : ∫ t in (a0 : ℝ)..(a1 : ℝ), f t ≤
      (((a1 - a0) * satCQ i * (D1_ub / M1) ^ 2 : ℚ) : ℝ) := by
    refine (intervalIntegral.integral_mono_on ha01_r (hint ha0_r ha01_r ha1_r)
      intervalIntegrable_const (g := fun _ => (satCQ i : ℝ) * ((D1_ub : ℝ) / (M1 : ℝ)) ^ 2)
      fun t ht => ?_).trans_eq ?_
    · have hMs_ge : (M1 : ℝ) ≤ satM i t := by rw [hM1_eq]; exact satM_antitone i ht.2
      have hDs_le : satPClosed (βQ : ℝ) k t - satM i t ≤ (D1_ub : ℝ) :=
        (hmono ⟨ha0_r.trans ht.1, ht.2.trans ha1_r⟩ ⟨ha0_r.trans ha01_r, ha1_r⟩ ht.2).trans hD1_ub
      have hdiv_le : max 0 ((satPClosed (βQ : ℝ) k t - satM i t) / satM i t) ≤
          (D1_ub : ℝ) / (M1 : ℝ) :=
        max_le (div_nonneg (Rat.cast_nonneg.mpr hD1_ub_nn) hM1_r.le)
          ((div_le_div_of_nonneg_right hDs_le (hM1_r.le.trans hMs_ge)).trans
            (div_le_div_of_nonneg_left (Rat.cast_nonneg.mpr hD1_ub_nn) hM1_r hMs_ge))
      dsimp only [f]; rw [satPhi_def, ← satC_cast]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_left _ _) hdiv_le 2) hc_nn
    · rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
  rw [hsplit, h1_zero, zero_add, add_sub_cancel_right, abs_of_nonneg h2_nn]
  exact h2_le

private def satComp1Ok (βQ H k0 dk a0 a1 c0 dc : ℚ) (D_round S_poly : List ℚ)
    (D1_ub dD_ub dS_ub I_mid I_err_q I_err : ℚ) : Prop :=
  (98 / 100 ≤ βQ ∧ βQ ≤ 1) ∧ 0 < H ∧ 0 < k0 ∧
  |((138629436111989 / 200000000000000 : ℚ) / H - k0 : ℚ)| + (1 / 10 ^ 14 : ℚ) / H ≤ dk ∧
  k0 + dk ≤ 1 / 20 ∧
  (16 / 9 ≤ a0 ∧ a0 ≤ a1 ∧ a1 ≤ 22627 / 9000) ∧
  (let y_ts := qEvalQ (qOneSubExpDiv k0 12) (16 / 9)
    let e_0 := qEvalQ (qExpTaylor (-k0) 12) (a0 - 16 / 9)
    let err_0 := βQ * (2 * (9 / 20 * errOneSub k0 dk (16 / 9) 12 +
      |8 / 10 + 9 / 20 * y_ts| * errExp k0 dk (a0 - 16 / 9) 12))
    βQ * (8 / 10 + 9 / 20 * y_ts) * e_0 + err_0 ≤
      satAQ 1 + satBQ 1 * (32627 / 10000 - 9 / 10 * a0)) ∧
  (let y_ts := qEvalQ (qOneSubExpDiv k0 12) (16 / 9)
    let e_1 := qEvalQ (qExpTaylor (-k0) 12) (a1 - 16 / 9)
    let err_1 := βQ * (2 * (9 / 20 * errOneSub k0 dk (16 / 9) 12 +
      |8 / 10 + 9 / 20 * y_ts| * errExp k0 dk (a1 - 16 / 9) 12))
    let M1 := satAQ 1 + satBQ 1 * (32627 / 10000 - 9 / 10 * a1)
    M1 ≤ βQ * (8 / 10 + 9 / 20 * y_ts) * e_1 - err_1 ∧
    βQ * (8 / 10 + 9 / 20 * y_ts) * e_1 + err_1 - M1 ≤ D1_ub ∧
    0 ≤ D1_ub ∧ 0 < M1 ∧
    I_err_q + (a1 - a0) * satCQ 1 * (D1_ub / M1) ^ 2 ≤ I_err) ∧
  |((8 / 10 + 9 / 20 * qEvalQ (qOneSubExpDiv k0 12) (16 / 9)) *
    qEvalQ (qExpTaylor (-k0) 12) ((a1 + 22627 / 9000) / 2 - 16 / 9) - c0 : ℚ)| ≤ dc ∧
  0 < satAQ 1 + satBQ 1 * (32627 / 10000 - 9 / 10 * (22627 / 9000)) ∧
  (let t0 := (a1 + 22627 / 9000) / 2; let hw := (22627 / 9000 - a1) / 2
    let errP := βQ * (2 * (9 / 20 * errOneSub k0 dk (16 / 9) 12 +
      |8 / 10 + 9 / 20 * qEvalQ (qOneSubExpDiv k0 12) (16 / 9)| *
        errExp k0 dk (t0 - 16 / 9) 12 + dc) + |c0| * errExp k0 dk hw 10)
    errP + qAbsEval (qSub (qSub (qScale (βQ * c0) (qExpTaylor (-k0) 10))
      [satAQ 1 + satBQ 1 * (32627 / 10000 - 9 / 10 * t0), -9 / 10 * satBQ 1])
      D_round) hw ≤ dD_ub) ∧
  (let t0 := (a1 + 22627 / 9000) / 2; let hw := (22627 / 9000 - a1) / 2
    (dD_ub + qAbsEval (qSub D_round (qMul
      [satAQ 1 + satBQ 1 * (32627 / 10000 - 9 / 10 * t0), -9 / 10 * satBQ 1]
      S_poly)) hw) / (satAQ 1 + satBQ 1 * (32627 / 10000 - 9 / 10 * (22627 / 9000))) ≤ dS_ub) ∧
  (let hw := (22627 / 9000 - a1) / 2;
    |qIntSymm (qScale (satCQ 1) (qMul S_poly S_poly)) hw - I_mid| +
      2 * hw * satCQ 1 * dS_ub * (2 * qAbsEval S_poly hw + dS_ub) ≤ I_err_q)

private lemma satComp1_cert {βQ H k0 dk a0 a1 c0 dc : ℚ}
    (D_round S_poly : List ℚ) {D1_ub dD_ub dS_ub I_mid I_err_q I_err : ℚ}
    (hOk : satComp1Ok βQ H k0 dk a0 a1 c0 dc D_round S_poly D1_ub dD_ub dS_ub I_mid I_err_q I_err) :
    |satCompRisk 1 (βQ : ℝ) (Real.log 2 / (H : ℝ)) - (I_mid : ℝ)| ≤ (I_err : ℝ) := by
  rcases hOk with ⟨hβ, hH, hk0, hk_dk, hk_ub, ha, hD0, hD1, hc0, hm_pos, hdD, hdS, hI⟩
  have hk_pos : 0 < Real.log 2 / (H : ℝ) :=
    div_pos (Real.log_pos one_lt_two) (Rat.cast_pos.mpr hH)
  have hk_dk' : |Real.log 2 / (H : ℝ) - (k0 : ℝ)| ≤ (dk : ℝ) := k_diff_le_14 hH hk_dk
  have hkub_r : (k0 : ℝ) + (dk : ℝ) ≤ 1 / 20 := by
    have h := Rat.cast_le (K := ℝ).mpr hk_ub; push_cast at h; exact h
  have hk_hi20 : Real.log 2 / (H : ℝ) ≤ 1 / 20 := by linarith [(abs_le.mp hk_dk').2]
  have hk_hi : Real.log 2 / (H : ℝ) * (16 / 9 : ℝ) ≤ 1 / 2 := by nlinarith
  have hk0_hi : (k0 : ℝ) * (16 / 9 : ℝ) ≤ 1 / 2 := by
    have : (0 : ℝ) ≤ (dk : ℝ) := (abs_nonneg _).trans hk_dk'; nlinarith
  have hβ0 : (0 : ℚ) ≤ βQ := by linarith [hβ.1]
  have hpt_bd : ∀ (t_q : ℚ), 16 / 9 ≤ t_q → t_q ≤ 22627 / 9000 →
      |satPClosed (βQ : ℝ) (Real.log 2 / (H : ℝ)) (t_q : ℝ) -
        (βQ : ℝ) * ((8 / 10 + 9 / 20 * (qEvalQ (qOneSubExpDiv k0 12) (16 / 9) : ℝ)) *
          (qEvalQ (qExpTaylor (-k0) 12) (t_q - 16 / 9) : ℝ))| ≤
      (βQ : ℝ) * (2 * (9 / 20 * (errOneSub k0 dk (16 / 9) 12 : ℝ) +
        |(8 / 10 + 9 / 20 * qEvalQ (qOneSubExpDiv k0 12) (16 / 9) : ℝ)| *
          (errExp k0 dk (t_q - 16 / 9) 12 : ℝ))) := by
    intro t_q hlo hhi
    have hbd := satPClosed_stage2_approx (β := (βQ : ℝ)) (k := Real.log 2 / (H : ℝ)) (u := 0)
      (k0 := k0) (dk := dk) (t0 := t_q) (h := 0)
      (c0 := (8 / 10 + 9 / 20 * qEvalQ (qOneSubExpDiv k0 12) (16 / 9)) *
        qEvalQ (qExpTaylor (-k0) 12) (t_q - 16 / 9)) (δc := 0) (nTs := 12) (nU := 1)
      (Rat.cast_nonneg.mpr hβ0) hk_pos hk0 hk_dk' hk_hi hk0_hi le_rfl (by linarith)
      (by linarith) (by simp) (by simp) (by simp) (by norm_num) (by norm_num) (by simp)
    have hq1 : qEval (qExpTaylor (-k0) 1) 0 = 1 := by
      have hz : (0 : ℝ) = ((0 : ℚ) : ℝ) := Rat.cast_zero.symm
      rw [hz, ← coe_qEvalQ]
      simp only [qeExp, qeF0, qeF1, qeE1, qeE0, Nat.factorial]; norm_num
    have he0 : (errExp k0 dk 0 1 : ℝ) = 0 := by rw [qeErE]; norm_num
    simp only [add_zero, Rat.cast_zero, hq1, mul_one, he0, mul_zero] at hbd
    push_cast at hbd ⊢; exact hbd
  have hD0_r : satPClosed (βQ : ℝ) (Real.log 2 / (H : ℝ)) (a0 : ℝ) - satM 1 (a0 : ℝ) ≤ 0 := by
    have hb0 := (abs_le.mp (hpt_bd a0 ha.1 (ha.2.1.trans ha.2.2))).2
    have hM0 : satM 1 (a0 : ℝ) =
        ((satAQ 1 + satBQ 1 * (32627 / 10000 - 9 / 10 * a0) : ℚ) : ℝ) := by
      rw [satM_def, ← satA_cast, ← satB_cast]; push_cast; ring
    push_cast at hM0
    have hr := Rat.cast_le (K := ℝ).mpr hD0; push_cast at hr; rw [mul_assoc] at hr; linarith
  have hD1_pt := abs_le.mp (hpt_bd a1 (ha.1.trans ha.2.1) ha.2.2)
  have hM1_eq : satM 1 (a1 : ℝ) =
      ((satAQ 1 + satBQ 1 * (32627 / 10000 - 9 / 10 * a1) : ℚ) : ℝ) := by
    rw [satM_def, ← satA_cast, ← satB_cast]; push_cast; ring
  push_cast at hM1_eq
  have hD1_lb : 0 ≤ satPClosed (βQ : ℝ) (Real.log 2 / (H : ℝ)) (a1 : ℝ) - satM 1 (a1 : ℝ) := by
    have hr := Rat.cast_le (K := ℝ).mpr hD1.1; push_cast at hr; rw [mul_assoc] at hr; linarith
  have hD1_ub : satPClosed (βQ : ℝ) (Real.log 2 / (H : ℝ)) (a1 : ℝ) - satM 1 (a1 : ℝ) ≤
      (D1_ub : ℝ) := by
    have hr := Rat.cast_le (K := ℝ).mpr hD1.2.1; push_cast at hr; rw [mul_assoc] at hr; linarith
  obtain ⟨hD_pos, hsplit⟩ := satCompRisk_split_mono (Or.inl rfl) hβ hk_pos hk_hi20
    (ha.1.trans' (by norm_num)) ha.2.1 ha.2.2 hD0_r hD1_lb hD1_ub hD1.2.2.1 hD1.2.2.2.1
  have hq := satQuad_stage2 1 D_round S_poly hβ0 hH hk0 hk_dk' hk_hi hk0_hi
    (ha.1.trans ha.2.1) ha.2.2 le_rfl hc0 (fun t ht => hD_pos t ⟨ht.1,
      by rw [satT_def]; simpa using ht.2⟩) hm_pos hdD hdS hI
  rw [satT_def] at hsplit; push_cast at hq hsplit
  have htot := Rat.cast_le (K := ℝ).mpr hD1.2.2.2.2; push_cast at htot
  exact (abs_sub_le _ _ _).trans (by linarith)

private def satComp2Ok (βQ H k0 dk a0 a1 c0 dc : ℚ) (D_r1 S_p1 D_r2 S_p2 : List ℚ)
    (D1_ub dD1 dS1 Imid1 Ierr1 dD2 dS2 Imid2 Ierr2 I_mid I_err : ℚ) : Prop :=
  (98 / 100 ≤ βQ ∧ βQ ≤ 1) ∧ 0 < H ∧ 0 < k0 ∧
  |((138629436111989 / 200000000000000 : ℚ) / H - k0 : ℚ)| + (1 / 10 ^ 14 : ℚ) / H ≤ dk ∧
  k0 + dk ≤ 1 / 20 ∧
  (0 ≤ a0 ∧ a0 ≤ a1 ∧ a1 ≤ 16 / 9) ∧
  (let y0 := qEvalQ (qOneSubExpDiv k0 12) a0
    let err0 := βQ * (9 / 20 * errOneSub k0 dk a0 12)
    βQ * (16 / 10 - 9 / 20 * a0 + 9 / 20 * y0) + err0 ≤
      satAQ 2 + satBQ 2 * (32627 / 10000 - 9 / 10 * a0)) ∧
  (let y1 := qEvalQ (qOneSubExpDiv k0 12) a1
    let err1 := βQ * (9 / 20 * errOneSub k0 dk a1 12)
    let M1 := satAQ 2 + satBQ 2 * (32627 / 10000 - 9 / 10 * a1)
    M1 ≤ βQ * (16 / 10 - 9 / 20 * a1 + 9 / 20 * y1) - err1 ∧
    βQ * (16 / 10 - 9 / 20 * a1 + 9 / 20 * y1) + err1 - M1 ≤ D1_ub ∧
    0 ≤ D1_ub ∧ 0 < M1 ∧
    |(Imid1 + Imid2) - I_mid| + Ierr1 + Ierr2 +
      (a1 - a0) * satCQ 2 * (D1_ub / M1) ^ 2 ≤ I_err) ∧
  0 < satAQ 2 + satBQ 2 * (32627 / 10000 - 9 / 10 * (16 / 9)) ∧
  (let t0 := (a1 + 16 / 9) / 2; let hw := (16 / 9 - a1) / 2
    let y0 := qEvalQ (qOneSubExpDiv k0 12) t0; let e0 := qEvalQ (qExpTaylor (-k0) 12) t0
    let P0 := qAdd [16 / 10 - 9 / 20 * t0 + 9 / 20 * y0, -9 / 20]
      (qScale (9 / 20 * e0) (qOneSubExpDiv k0 10))
    let errP := βQ * (9 / 20 * (errOneSub k0 dk t0 12 +
      errExp k0 dk t0 12 * (qAbsEval (qOneSubExpDiv k0 10) hw + errOneSub k0 dk hw 10) +
      |e0| * errOneSub k0 dk hw 10))
    errP + qAbsEval (qSub (qSub (qScale βQ P0)
      [satAQ 2 + satBQ 2 * (32627 / 10000 - 9 / 10 * t0), -9 / 10 * satBQ 2])
      D_r1) hw ≤ dD1) ∧
  (let t0 := (a1 + 16 / 9) / 2; let hw := (16 / 9 - a1) / 2
    (dD1 + qAbsEval (qSub D_r1 (qMul
      [satAQ 2 + satBQ 2 * (32627 / 10000 - 9 / 10 * t0), -9 / 10 * satBQ 2]
      S_p1)) hw) / (satAQ 2 + satBQ 2 * (32627 / 10000 - 9 / 10 * (16 / 9))) ≤ dS1) ∧
  (let hw := (16 / 9 - a1) / 2;
    |qIntSymm (qScale (satCQ 2) (qMul S_p1 S_p1)) hw - Imid1| +
      2 * hw * satCQ 2 * dS1 * (2 * qAbsEval S_p1 hw + dS1) ≤ Ierr1) ∧
  |((8 / 10 + 9 / 20 * qEvalQ (qOneSubExpDiv k0 12) (16 / 9)) *
    qEvalQ (qExpTaylor (-k0) 12) ((16 / 9 + 22627 / 9000) / 2 - 16 / 9) - c0 : ℚ)| ≤ dc ∧
  0 < satAQ 2 + satBQ 2 * (32627 / 10000 - 9 / 10 * (22627 / 9000)) ∧
  (let t0 := (16 / 9 + 22627 / 9000) / 2; let hw := (22627 / 9000 - 16 / 9) / 2
    let errP := βQ * (2 * (9 / 20 * errOneSub k0 dk (16 / 9) 12 +
      |8 / 10 + 9 / 20 * qEvalQ (qOneSubExpDiv k0 12) (16 / 9)| *
        errExp k0 dk (t0 - 16 / 9) 12 + dc) + |c0| * errExp k0 dk hw 10)
    errP + qAbsEval (qSub (qSub (qScale (βQ * c0) (qExpTaylor (-k0) 10))
      [satAQ 2 + satBQ 2 * (32627 / 10000 - 9 / 10 * t0), -9 / 10 * satBQ 2])
      D_r2) hw ≤ dD2) ∧
  (let t0 := (16 / 9 + 22627 / 9000) / 2; let hw := (22627 / 9000 - 16 / 9) / 2
    (dD2 + qAbsEval (qSub D_r2 (qMul
      [satAQ 2 + satBQ 2 * (32627 / 10000 - 9 / 10 * t0), -9 / 10 * satBQ 2]
      S_p2)) hw) / (satAQ 2 + satBQ 2 * (32627 / 10000 - 9 / 10 * (22627 / 9000))) ≤ dS2) ∧
  (let hw := (22627 / 9000 - 16 / 9) / 2;
    |qIntSymm (qScale (satCQ 2) (qMul S_p2 S_p2)) hw - Imid2| +
      2 * hw * satCQ 2 * dS2 * (2 * qAbsEval S_p2 hw + dS2) ≤ Ierr2)

private lemma satComp2_cert {βQ H k0 dk a0 a1 c0 dc : ℚ}
    (D_r1 S_p1 D_r2 S_p2 : List ℚ)
    {D1_ub dD1 dS1 Imid1 Ierr1 dD2 dS2 Imid2 Ierr2 I_mid I_err : ℚ}
    (hOk : satComp2Ok βQ H k0 dk a0 a1 c0 dc D_r1 S_p1 D_r2 S_p2 D1_ub dD1 dS1 Imid1 Ierr1
      dD2 dS2 Imid2 Ierr2 I_mid I_err) :
    |satCompRisk 2 (βQ : ℝ) (Real.log 2 / (H : ℝ)) - (I_mid : ℝ)| ≤ (I_err : ℝ) := by
  rcases hOk with ⟨hβ, hH, hk0, hk_dk, hk_ub, ha, hD0, hD1, hm1, hdD1, hdS1, hI1, hc0, hm2,
    hdD2, hdS2, hI2⟩
  have hk_pos : 0 < Real.log 2 / (H : ℝ) :=
    div_pos (Real.log_pos one_lt_two) (Rat.cast_pos.mpr hH)
  have hk_dk' : |Real.log 2 / (H : ℝ) - (k0 : ℝ)| ≤ (dk : ℝ) := k_diff_le_14 hH hk_dk
  have hkub_r : (k0 : ℝ) + (dk : ℝ) ≤ 1 / 20 := by
    have h := Rat.cast_le (K := ℝ).mpr hk_ub; push_cast at h; exact h
  have hk_hi20 : Real.log 2 / (H : ℝ) ≤ 1 / 20 := by linarith [(abs_le.mp hk_dk').2]
  have hk_hi : Real.log 2 / (H : ℝ) * (16 / 9 : ℝ) ≤ 1 / 2 := by nlinarith
  have hk0_hi : (k0 : ℝ) * (16 / 9 : ℝ) ≤ 1 / 2 := by
    have : (0 : ℝ) ≤ (dk : ℝ) := (abs_nonneg _).trans hk_dk'; nlinarith
  have hβ0 : (0 : ℚ) ≤ βQ := by linarith [hβ.1]
  have hpt_bd : ∀ (t_q : ℚ), 0 ≤ t_q → t_q ≤ 16 / 9 →
      |satPClosed (βQ : ℝ) (Real.log 2 / (H : ℝ)) (t_q : ℝ) -
        (βQ : ℝ) * (16 / 10 - 9 / 20 * (t_q : ℝ) +
          9 / 20 * (qEvalQ (qOneSubExpDiv k0 12) t_q : ℝ))| ≤
      (βQ : ℝ) * (9 / 20 * (errOneSub k0 dk t_q 12 : ℝ)) := by
    intro t_q hlo hhi
    have hbd := satPClosed_stage1_approx (β := (βQ : ℝ)) (k := Real.log 2 / (H : ℝ)) (u := 0)
      (k0 := k0) (dk := dk) (t0 := t_q) (h := 0) (n0 := 12) (nU := 1)
      (Rat.cast_nonneg.mpr hβ0) hk_pos hk0 hk_dk' hk_hi hk0_hi le_rfl (by linarith)
      (by linarith) (by simp) (by norm_num) (by norm_num)
    have hz : (0 : ℝ) = ((0 : ℚ) : ℝ) := Rat.cast_zero.symm
    have hq1 : qEval (qOneSubExpDiv k0 1) 0 = 0 := by
      rw [hz, ← coe_qEvalQ]; simp only [qeOne, qeF0, qeF1, qeE1, qeE0]; norm_num
    have ha1 : qAbsEval (qOneSubExpDiv k0 1) 0 = 0 := by
      simp only [qeOne, qeF0, qeF1, qeAb1, qeAb0]; norm_num
    have he1 : (errOneSub k0 dk 0 1 : ℝ) = 0 := by rw [qeErO]; norm_num
    have hq0 : qEval [16 / 10 - 9 / 20 * t_q + 9 / 20 * qEvalQ (qOneSubExpDiv k0 12) t_q,
        -9 / 20] 0 =
        ((16 / 10 - 9 / 20 * t_q + 9 / 20 * qEvalQ (qOneSubExpDiv k0 12) t_q : ℚ) : ℝ) := by
      rw [hz, ← coe_qEvalQ]; simp only [qeE1, qeE0]; push_cast; ring
    simp only [add_zero, Rat.cast_zero, qEval_add, qEval_scale, hq0, hq1, mul_zero,
      ha1, he1] at hbd
    push_cast at hbd ⊢; exact hbd
  have hD0_r : satPClosed (βQ : ℝ) (Real.log 2 / (H : ℝ)) (a0 : ℝ) - satM 2 (a0 : ℝ) ≤ 0 := by
    have hb0 := (abs_le.mp (hpt_bd a0 ha.1 (ha.2.1.trans ha.2.2))).2
    have hM0 : satM 2 (a0 : ℝ) =
        ((satAQ 2 + satBQ 2 * (32627 / 10000 - 9 / 10 * a0) : ℚ) : ℝ) := by
      rw [satM_def, ← satA_cast, ← satB_cast]; push_cast; ring
    push_cast at hM0
    have hr := Rat.cast_le (K := ℝ).mpr hD0; push_cast at hr; linarith
  have hD1_pt := abs_le.mp (hpt_bd a1 (ha.1.trans ha.2.1) ha.2.2)
  have hM1_eq : satM 2 (a1 : ℝ) =
      ((satAQ 2 + satBQ 2 * (32627 / 10000 - 9 / 10 * a1) : ℚ) : ℝ) := by
    rw [satM_def, ← satA_cast, ← satB_cast]; push_cast; ring
  push_cast at hM1_eq
  have hD1_lb : 0 ≤ satPClosed (βQ : ℝ) (Real.log 2 / (H : ℝ)) (a1 : ℝ) - satM 2 (a1 : ℝ) := by
    have hr := Rat.cast_le (K := ℝ).mpr hD1.1; push_cast at hr; linarith
  have hD1_ub : satPClosed (βQ : ℝ) (Real.log 2 / (H : ℝ)) (a1 : ℝ) - satM 2 (a1 : ℝ) ≤
      (D1_ub : ℝ) := by
    have hr := Rat.cast_le (K := ℝ).mpr hD1.2.1; push_cast at hr; linarith
  obtain ⟨hD_pos, hsplit⟩ := satCompRisk_split_mono (Or.inr rfl) hβ hk_pos hk_hi20
    ha.1 ha.2.1 (ha.2.2.trans (by norm_num)) hD0_r hD1_lb hD1_ub hD1.2.2.1 hD1.2.2.2.1
  have hq1 := satQuad_stage1 2 D_r1 S_p1 hβ0 hH hk0 hk_dk' hk_hi hk0_hi
    (ha.1.trans ha.2.1) ha.2.2 le_rfl
    (fun t ht => hD_pos t ⟨ht.1, ht.2.trans (by rw [satT_def]; norm_num)⟩)
    hm1 hdD1 hdS1 hI1
  have hq2 := satQuad_stage2 2 D_r2 S_p2 hβ0 hH hk0 hk_dk' hk_hi hk0_hi
    le_rfl (by norm_num) le_rfl hc0
    (fun t ht =>
      have h16 : (16 / 9 : ℝ) ≤ t := by simpa using ht.1
      have hT : t ≤ satT := by rw [satT_def]; simpa using ht.2
      hD_pos t ⟨(by simpa using Rat.cast_le (K := ℝ).mpr ha.2.2 : (a1 : ℝ) ≤ 16 / 9).trans h16, hT⟩)
    hm2 hdD2 hdS2 hI2
  have hint_adj : (∫ t in (a1 : ℝ)..satT, satPhi 2 (max 0 ((satPClosed (βQ : ℝ)
        (Real.log 2 / (H : ℝ)) t - satM 2 t) / satM 2 t))) =
      (∫ t in (a1 : ℝ)..((16 / 9 : ℚ) : ℝ), satPhi 2 (max 0 ((satPClosed (βQ : ℝ)
        (Real.log 2 / (H : ℝ)) t - satM 2 t) / satM 2 t))) +
      (∫ t in ((16 / 9 : ℚ) : ℝ)..satT, satPhi 2 (max 0 ((satPClosed (βQ : ℝ)
        (Real.log 2 / (H : ℝ)) t - satM 2 t) / satM 2 t))) := by
    have hcont : ContinuousOn (fun t => satPhi 2 (max 0 ((satPClosed (βQ : ℝ)
        (Real.log 2 / (H : ℝ)) t - satM 2 t) / satM 2 t))) (Set.Icc 0 satT) := by
      have hP := satPClosed_continuousOn (β := (βQ : ℝ)) hk_pos
      have hMeq : satM 2 = fun t => satA 2 + satB 2 * (32627 / 10000 - 9 / 10 * t) :=
        funext (satM_def 2)
      have hM : ContinuousOn (satM 2) (Set.Icc 0 satT) := by
        rw [hMeq]
        exact continuousOn_const.add (continuousOn_const.mul
          (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)))
      have hS : ContinuousOn (fun t => max 0 ((satPClosed (βQ : ℝ)
          (Real.log 2 / (H : ℝ)) t - satM 2 t) / satM 2 t)) (Set.Icc 0 satT) :=
        (continuous_const.max continuous_id).comp_continuousOn
          ((hP.sub hM).div hM fun t ht => (satM_pos 2 ht.2).ne')
      simp_rw [satPhi_def]
      exact (continuous_const.mul (continuous_pow 2)).continuousOn.comp hS fun _ _ => Set.mem_univ _
    have ha1_r : (0 : ℝ) ≤ a1 := Rat.cast_nonneg.mpr (ha.1.trans ha.2.1)
    have h16_r : (a1 : ℝ) ≤ ((16 / 9 : ℚ) : ℝ) := Rat.cast_le.mpr ha.2.2
    have hT_r : ((16 / 9 : ℚ) : ℝ) ≤ satT := by rw [satT_def]; norm_num
    symm; refine intervalIntegral.integral_add_adjacent_intervals
      ((Set.uIcc_of_le h16_r ▸ hcont.mono (Set.Icc_subset_Icc ha1_r hT_r)).intervalIntegrable)
      ((Set.uIcc_of_le hT_r ▸ hcont.mono (Set.Icc_subset_Icc
        (ha1_r.trans h16_r) le_rfl)).intervalIntegrable)
  rw [satT_def] at hint_adj hsplit
  push_cast at hq1 hq2 hint_adj hsplit
  have htot := Rat.cast_le (K := ℝ).mpr hD1.2.2.2.2; push_cast at htot
  have h12 : |(∫ t in (a1 : ℝ)..(22627 / 9000 : ℝ), satPhi 2 (max 0 ((satPClosed (βQ : ℝ)
        (Real.log 2 / (H : ℝ)) t - satM 2 t) / satM 2 t))) - ((Imid1 : ℝ) + Imid2)| ≤
      (Ierr1 : ℝ) + Ierr2 := by
    rw [hint_adj, show (∫ t in (a1 : ℝ)..(16 / 9 : ℝ), _) +
        (∫ t in (16 / 9 : ℝ)..(22627 / 9000 : ℝ), _) - ((Imid1 : ℝ) + Imid2) =
        ((∫ t in (a1 : ℝ)..(16 / 9 : ℝ), _) - (Imid1 : ℝ)) +
        ((∫ t in (16 / 9 : ℝ)..(22627 / 9000 : ℝ), _) - (Imid2 : ℝ)) by ring]
    exact (abs_add_le _ _).trans (add_le_add hq1 hq2)
  have htri := abs_sub_le (satCompRisk 2 (βQ : ℝ) (Real.log 2 / (H : ℝ)))
    (∫ t in (a1 : ℝ)..(22627 / 9000 : ℝ), satPhi 2 (max 0 ((satPClosed (βQ : ℝ)
      (Real.log 2 / (H : ℝ)) t - satM 2 t) / satM 2 t))) ((Imid1 : ℝ) + Imid2)
  have htri2 := abs_sub_le (satCompRisk 2 (βQ : ℝ) (Real.log 2 / (H : ℝ)))
    ((Imid1 : ℝ) + Imid2) (I_mid : ℝ)
  linarith

private lemma sat_comp1_98_slow :
    |satCompRisk 1 (49 / 50 : ℝ) (Real.log 2 / (24 : ℝ)) -
      (13820860799 / 4000000000000 : ℝ)| ≤ (3 / 500000000000000 : ℝ) := by
  simpa using satComp1_cert (βQ := 49 / 50) (H := 24)
    (k0 := 2888113252333 / 100000000000000) (dk := 1 / 500000000000000)
    (a0 := 10734207941 / 5000000000) (a1 := 21468415883 / 10000000000)
    (c0 := 155479173850013 / 100000000000000) (dc := 1 / 1000000000000000)
      [4139834841719 / 50000000000000, 5637424208489 / 12500000000000,
        6354724733 / 10000000000000, -611772157 / 100000000000000, 276073 / 6250000000000,
        -5103 / 20000000000000, 123 / 100000000000000, -1 / 100000000000000, 0, 0]
      [718272801787 / 12500000000000, 16636747988181 / 50000000000000,
        11474728889087 / 100000000000000, 3941551914777 / 100000000000000,
        169258249089 / 12500000000000, 232584846209 / 50000000000000,
        31960458687 / 20000000000000, 10979551501 / 20000000000000, 377186549 / 2000000000000,
        6478848099 / 100000000000000, 2225714189 / 100000000000000, 764611791 / 100000000000000,
        131335639 / 50000000000000, 11279613 / 12500000000000, 15499789 / 50000000000000]
    (D1_ub := 1 / 25000000000) (dD_ub := 1 / 50000000000000)
    (dS_ub := 1 / 50000000000000) (I_mid := 13820860799 / 4000000000000)
    (I_err_q := 1 / 200000000000000) (I_err := 3 / 500000000000000) (by
    simp only [satComp1Ok, qeInt, qeS0, qeS1, qeM0, qeM1, qeA0, qeA1, qeA2, qeSub, qeP0, qeP1,
      qeE0, qeE1, qeAb0, qeAb1, qeExp, qeOne, qeF0, qeF1, qeErE, qeErO, satAQ1, satBQ1, satCQ1,
      Nat.factorial]
    norm_num)

private lemma sat_comp1_98_fast :
    |satCompRisk 1 (49 / 50 : ℝ) (Real.log 2 / (50 / 3 : ℝ)) -
      (234601343191 / 100000000000000 : ℝ)| ≤ (9 / 1000000000000000 : ℝ) := by
  simpa using satComp1_cert (βQ := 49 / 50) (H := 50 / 3)
    (k0 := 25993019271 / 625000000000) (dk := 1 / 250000000000000)
    (a0 := 2182797541 / 1000000000) (a1 := 21827975411 / 10000000000)
    (c0 := 38357280702699 / 25000000000000) (dc := 1 / 250000000000000)
      [1432105899361 / 20000000000000, 8649336184629 / 20000000000000,
        65017057309 / 50000000000000, -901327799 / 50000000000000, 3748517 / 20000000000000,
        -19487 / 12500000000000, 1081 / 100000000000000, -3 / 50000000000000, 0, 0]
      [2500184690599 / 50000000000000, 31928673393921 / 100000000000000,
        1112760212039 / 10000000000000, 3845223447269 / 100000000000000,
        1329192880351 / 100000000000000, 459462479043 / 100000000000000,
        79411281761 / 50000000000000, 2196010139 / 4000000000000, 18977390649 / 100000000000000,
        131198431 / 2000000000000, 90702819 / 4000000000000, 391915957 / 50000000000000,
        33868433 / 12500000000000, 93658509 / 100000000000000, 32374971 / 100000000000000]
    (D1_ub := 3 / 1000000000000) (dD_ub := 37 / 1000000000000000)
    (dS_ub := 33 / 1000000000000000) (I_mid := 234601343191 / 100000000000000)
    (I_err_q := 1 / 125000000000000) (I_err := 9 / 1000000000000000) (by
    simp only [satComp1Ok, qeInt, qeS0, qeS1, qeM0, qeM1, qeA0, qeA1, qeA2, qeSub, qeP0, qeP1,
      qeE0, qeE1, qeAb0, qeAb1, qeExp, qeOne, qeF0, qeF1, qeErE, qeErO, satAQ1, satBQ1, satCQ1,
      Nat.factorial]
    norm_num)

private lemma sat_comp1_100_slow :
    |satCompRisk 1 (1 : ℝ) (Real.log 2 / (24 : ℝ)) -
      (286009132967 / 50000000000000 : ℝ)| ≤ (1 / 125000000000000 : ℝ) := by
  simpa using satComp1_cert (βQ := 1) (H := 24)
    (k0 := 2888113252333 / 100000000000000) (dk := 1 / 500000000000000)
    (a0 := 10386715981 / 5000000000) (a1 := 20773431963 / 10000000000)
    (c0 := 1945441130923 / 1250000000000) (dc := 1 / 200000000000000)
      [1965056916453 / 20000000000000, 22502538275259 / 50000000000000,
        64909239913 / 100000000000000, -15622103 / 2500000000000, 28199 / 625000000000,
        -26061 / 100000000000000, 1 / 800000000000, -1 / 100000000000000, 0, 0]
      [6738415873579 / 100000000000000, 33153137956723 / 100000000000000,
        5649719450921 / 50000000000000, 1917768721733 / 50000000000000,
        260420474541 / 20000000000000, 442041439123 / 100000000000000,
        150065498697 / 100000000000000, 50944666931 / 100000000000000,
        8647420997 / 50000000000000, 2935651341 / 50000000000000, 996603357 / 50000000000000,
        338329773 / 50000000000000, 28714291 / 12500000000000, 974801 / 1250000000000,
        1323713 / 5000000000000]
    (D1_ub := 7 / 250000000000) (dD_ub := 3 / 125000000000000)
    (dS_ub := 23 / 1000000000000000) (I_mid := 286009132967 / 50000000000000)
    (I_err_q := 7 / 1000000000000000) (I_err := 1 / 125000000000000) (by
    simp only [satComp1Ok, qeInt, qeS0, qeS1, qeM0, qeM1, qeA0, qeA1, qeA2, qeSub, qeP0, qeP1,
      qeE0, qeE1, qeAb0, qeAb1, qeExp, qeOne, qeF0, qeF1, qeErE, qeErO, satAQ1, satBQ1, satCQ1,
      Nat.factorial]
    norm_num)

private lemma sat_comp1_100_fast :
    |satCompRisk 1 (1 : ℝ) (Real.log 2 / (50 / 3 : ℝ)) -
      (207328085171 / 50000000000000 : ℝ)| ≤ (1 / 100000000000000 : ℝ) := by
  simpa using satComp1_cert (βQ := 1) (H := 50 / 3)
    (k0 := 25993019271 / 625000000000) (dk := 1 / 250000000000000)
    (a0 := 5277627141 / 2500000000) (a1 := 4222101713 / 2000000000)
    (c0 := 153658199218427 / 100000000000000) (dc := 1 / 250000000000000)
      [4341228958401 / 50000000000000, 43109535146509 / 100000000000000,
        13288598087 / 10000000000000, -92109543 / 5000000000000, 19153641 / 100000000000000,
        -39829 / 25000000000000, 69 / 6250000000000, -7 / 100000000000000, 0, 0]
      [2994451981707 / 50000000000000, 31780518723157 / 100000000000000,
        10942687794799 / 100000000000000, 1867480800219 / 50000000000000,
        637632589169 / 50000000000000, 108855470973 / 25000000000000,
        148668895703 / 100000000000000, 50760977461 / 100000000000000,
        8665823543 / 50000000000000, 5917655761 / 100000000000000, 505125819 / 25000000000000,
        86234179 / 12500000000000, 58886981 / 25000000000000, 80424643 / 100000000000000,
        27459903 / 100000000000000]
    (D1_ub := 41 / 1000000000000) (dD_ub := 9 / 250000000000000)
    (dS_ub := 29 / 1000000000000000) (I_mid := 207328085171 / 50000000000000)
    (I_err_q := 9 / 1000000000000000) (I_err := 1 / 100000000000000) (by
    simp only [satComp1Ok, qeInt, qeS0, qeS1, qeM0, qeM1, qeA0, qeA1, qeA2, qeSub, qeP0, qeP1,
      qeE0, qeE1, qeAb0, qeAb1, qeExp, qeOne, qeF0, qeF1, qeErE, qeErO, satAQ1, satBQ1, satCQ1,
      Nat.factorial]
    norm_num)

private lemma sat_comp2_98_slow :
    |satCompRisk 2 (49 / 50 : ℝ) (Real.log 2 / (96 : ℝ)) -
      (3240606337583 / 25000000000000 : ℝ)| ≤ (33 / 200000000000000 : ℝ) := by
  simpa using satComp2_cert (βQ := 49 / 50) (H := 96)
    (k0 := 722028313083 / 100000000000000) (dk := 3 / 1000000000000000)
    (a0 := 7970895831 / 5000000000) (a1 := 15941791663 / 10000000000)
    (c0 := 31813069342217 / 20000000000000) (dc := 1 / 500000000000000)
      [510413960817 / 12500000000000, 44466414354103 / 100000000000000,
        -39320230829 / 25000000000000, 378537599 / 100000000000000, -683287 / 100000000000000,
        987 / 100000000000000, -1 / 100000000000000, 0, 0, 0, 0]
      [1340848424581 / 50000000000000, 1874728571521 / 6250000000000,
        219037203461 / 2500000000000, 323697428261 / 12500000000000,
        765312215169 / 100000000000000, 45235386557 / 20000000000000,
        16710828523 / 25000000000000, 19754572599 / 100000000000000,
        5838177593 / 100000000000000, 431347191 / 25000000000000, 12747841 / 2500000000000,
        30139517 / 20000000000000, 44536487 / 100000000000000]
      [24316539776863 / 100000000000000, 43874473097233 / 100000000000000,
        812662291 / 20000000000000, -488971 / 5000000000000, 17653 / 100000000000000,
        -1 / 4000000000000, 0, 0, 0, 0]
      [9241089089959 / 50000000000000, 19834477845287 / 50000000000000,
        21713682631 / 160000000000, 2320848028787 / 50000000000000,
        1587598186149 / 100000000000000, 10860116423 / 2000000000000,
        92862074417 / 50000000000000, 31761592709 / 50000000000000, 10863409823 / 50000000000000,
        1486243767 / 20000000000000, 2541697969 / 100000000000000, 434668169 / 50000000000000,
        18583681 / 6250000000000, 81359 / 80000000000, 34783999 / 100000000000000]
    (D1_ub := 33 / 1000000000000) (dD1 := 7 / 1000000000000000)
    (dS1 := 3 / 500000000000000) (Imid1 := 14473825003 / 20000000000000)
    (Ierr1 := 3 / 500000000000000) (dD2 := 29 / 1000000000000000)
    (dS2 := 37 / 500000000000000) (Imid2 := 12890056225317 / 100000000000000)
    (Ierr2 := 79 / 500000000000000) (I_mid := 3240606337583 / 25000000000000)
    (I_err := 33 / 200000000000000) (by
    simp only [satComp2Ok, qeInt, qeS0, qeS1, qeM0, qeM1, qeA0, qeA1, qeA2, qeSub, qeP0, qeP1,
      qeE0, qeE1, qeAb0, qeAb1, qeExp, qeOne, qeF0, qeF1, qeErE, qeErO, satAQ2, satBQ2, satCQ2,
      Nat.factorial]
    norm_num)

private lemma sat_comp2_98_fast :
    |satCompRisk 2 (49 / 50 : ℝ) (Real.log 2 / (200 / 3 : ℝ)) -
      (12558033958391 / 100000000000000 : ℝ)| ≤ (13 / 100000000000000 : ℝ) := by
  simpa using satComp2_cert (βQ := 49 / 50) (H := 200 / 3)
    (k0 := 25993019271 / 2500000000000) (dk := 1 / 1000000000000000)
    (a0 := 15981627703 / 10000000000) (a1 := 1997703463 / 1250000000)
    (c0 := 158656690780981 / 100000000000000) (dc := 1 / 1000000000000000)
      [3974253836907 / 100000000000000, 11058197301321 / 25000000000000,
        -14079375311 / 6250000000000, 97590793 / 12500000000000, -2029343 / 100000000000000,
        211 / 5000000000000, -7 / 100000000000000, 0, 0, 0, 0]
      [2611610909989 / 100000000000000, 14919538349793 / 50000000000000,
        216891711161 / 2500000000000, 513198252387 / 20000000000000,
        189696712419 / 25000000000000, 224380538927 / 100000000000000,
        66351473599 / 100000000000000, 19620765999 / 100000000000000,
        5802048357 / 100000000000000, 1715721249 / 100000000000000, 317097 / 62500000000,
        15002979 / 10000000000000, 8873049 / 20000000000000]
      [23916056965361 / 100000000000000, 4338340516299 / 10000000000000,
        168080723 / 2000000000000, -2912617 / 10000000000000, 18927 / 25000000000000,
        -157 / 100000000000000, 0, 0, 0, 0]
      [18177784760949 / 100000000000000, 7838319996263 / 20000000000000,
        13411081025133 / 100000000000000, 1146741660201 / 25000000000000,
        784439570589 / 50000000000000, 107320670131 / 20000000000000,
        183534313409 / 100000000000000, 62774196541 / 100000000000000,
        21470643163 / 100000000000000, 1468719771 / 20000000000000, 2511729329 / 100000000000000,
        859086171 / 100000000000000, 146916517 / 50000000000000, 100499641 / 100000000000000,
        8593467 / 25000000000000]
    (D1_ub := 17 / 1000000000000) (dD1 := 3 / 500000000000000)
    (dS1 := 1 / 200000000000000) (Imid1 := 13419529231 / 20000000000000)
    (Ierr1 := 3 / 1000000000000000) (dD2 := 7 / 500000000000000)
    (dS2 := 61 / 1000000000000000) (Imid2 := 3122734078059 / 25000000000000)
    (Ierr2 := 63 / 500000000000000) (I_mid := 12558033958391 / 100000000000000)
    (I_err := 13 / 100000000000000) (by
    simp only [satComp2Ok, qeInt, qeS0, qeS1, qeM0, qeM1, qeA0, qeA1, qeA2, qeSub, qeP0, qeP1,
      qeE0, qeE1, qeAb0, qeAb1, qeExp, qeOne, qeF0, qeF1, qeErE, qeErO, satAQ2, satBQ2, satCQ2,
      Nat.factorial]
    norm_num)

private lemma sat_comp2_100_slow :
    |satCompRisk 2 (1 : ℝ) (Real.log 2 / (96 : ℝ)) -
      (8040026900103 / 50000000000000 : ℝ)| ≤ (163 / 1000000000000000 : ℝ) := by
  simpa using satComp2_cert (βQ := 1) (H := 96)
    (k0 := 722028313083 / 100000000000000) (dk := 3 / 1000000000000000)
    (a0 := 7612241483 / 5000000000) (a1 := 15224482967 / 10000000000)
    (c0 := 31813069342217 / 20000000000000) (dc := 1 / 500000000000000)
      [141987253461 / 2500000000000, 44467038482043 / 100000000000000,
        -32106460783 / 20000000000000, 77272579 / 20000000000000, -174353 / 25000000000000,
        1007 / 100000000000000, -1 / 100000000000000, 0, 0, 0, 0]
      [1845429340239 / 50000000000000, 3747071652479 / 12500000000000,
        86619009311 / 1000000000000, 1266650629597 / 50000000000000,
        740827600301 / 100000000000000, 216644534001 / 100000000000000,
        63354623871 / 100000000000000, 3705432389 / 20000000000000, 135450149 / 2500000000000,
        198052383 / 12500000000000, 231670451 / 50000000000000, 135497481 / 100000000000000,
        19812159 / 50000000000000]
      [5499569342217 / 20000000000000, 21925751580221 / 50000000000000,
        2073118089 / 50000000000000, -9979 / 100000000000, 18013 / 100000000000000,
        -13 / 50000000000000, 0, 0, 0, 0]
      [20900181816243 / 100000000000000, 5059815776859 / 12500000000000,
        2769602376403 / 20000000000000, 947284909709 / 20000000000000,
        1619998149131 / 100000000000000, 277043786301 / 50000000000000,
        94757218793 / 50000000000000, 32409788479 / 50000000000000,
        22170224129 / 100000000000000, 3791438181 / 50000000000000, 648392339 / 25000000000000,
        110884737 / 12500000000000, 303407037 / 100000000000000, 20754847 / 20000000000000,
        8873469 / 25000000000000]
    (D1_ub := 27 / 1000000000000) (dD1 := 3 / 500000000000000)
    (dS1 := 3 / 500000000000000) (Imid1 := 192661669877 / 100000000000000)
    (Ierr1 := 1 / 500000000000000) (dD2 := 1 / 40000000000000)
    (dS2 := 71 / 1000000000000000) (Imid2 := 15887392130329 / 100000000000000)
    (Ierr2 := 1 / 6250000000000) (I_mid := 8040026900103 / 50000000000000)
    (I_err := 163 / 1000000000000000) (by
    simp only [satComp2Ok, qeInt, qeS0, qeS1, qeM0, qeM1, qeA0, qeA1, qeA2, qeSub, qeP0, qeP1,
      qeE0, qeE1, qeAb0, qeAb1, qeExp, qeOne, qeF0, qeF1, qeErE, qeErO, satAQ2, satBQ2, satCQ2,
      Nat.factorial]
    norm_num)

private lemma sat_comp2_100_fast :
    |satCompRisk 2 (1 : ℝ) (Real.log 2 / (200 / 3 : ℝ)) -
      (3123234496929 / 20000000000000 : ℝ)| ≤ (69 / 500000000000000 : ℝ) := by
  simpa using satComp2_cert (βQ := 1) (H := 200 / 3)
    (k0 := 25993019271 / 2500000000000) (dk := 1 / 1000000000000000)
    (a0 := 15261556541 / 10000000000) (a1 := 7630778271 / 5000000000)
    (c0 := 158656690780981 / 100000000000000) (dc := 1 / 1000000000000000)
      [87011383169 / 1562500000000, 8846737405133 / 20000000000000,
        -229953415857 / 100000000000000, 796957809 / 100000000000000, -1035767 / 50000000000000,
        1077 / 25000000000000, -7 / 100000000000000, 0, 0, 0, 0]
      [1810421109447 / 50000000000000, 29820617950367 / 100000000000000,
        8575829002707 / 100000000000000, 2509758066491 / 100000000000000,
        734339906751 / 100000000000000, 53715943977 / 25000000000000,
        12573589197 / 20000000000000, 18394811391 / 100000000000000,
        5382219521 / 100000000000000, 787403751 / 50000000000000, 230389959 / 50000000000000,
        67410821 / 50000000000000, 39448063 / 100000000000000]
      [27089190780981 / 100000000000000, 43350413431623 / 100000000000000,
        2143886773 / 25000000000000, -29720581 / 100000000000000, 77253 / 100000000000000,
        -161 / 100000000000000, 0, 0, 0, 0]
      [10294788143341 / 50000000000000, 39991428552363 / 100000000000000,
        6842388278129 / 50000000000000, 4680578204903 / 100000000000000,
        320179416567 / 20000000000000, 136888609861 / 25000000000000,
        93639955821 / 50000000000000, 64055302593 / 100000000000000,
        10954409777 / 50000000000000, 7493468219 / 100000000000000, 2562989111 / 100000000000000,
        438309271 / 50000000000000, 149914813 / 50000000000000, 51275327 / 50000000000000,
        280603 / 800000000000]
    (D1_ub := 19 / 500000000000) (dD1 := 1 / 500000000000000)
    (dS1 := 7 / 1000000000000000) (Imid1 := 91296282837 / 50000000000000)
    (Ierr1 := 1 / 500000000000000) (dD2 := 1 / 100000000000000)
    (dS2 := 59 / 1000000000000000) (Imid2 := 15433579918971 / 100000000000000)
    (Ierr2 := 27 / 200000000000000) (I_mid := 3123234496929 / 20000000000000)
    (I_err := 69 / 500000000000000) (by
    simp only [satComp2Ok, qeInt, qeS0, qeS1, qeM0, qeM1, qeA0, qeA1, qeA2, qeSub, qeP0, qeP1,
      qeE0, qeE1, qeAb0, qeAb1, qeExp, qeOne, qeF0, qeF1, qeErE, qeErO, satAQ2, satBQ2, satCQ2,
      Nat.factorial]
    norm_num)

/-- Certified 9-digit worst-case component risk breakdown (`ex:saturation-endpoint-check`,
`main.tex:2085–2097`): `(R_1^{wc}, R_2^{wc}, R_3^{wc}) = (0, 0.005720183, 0.160800538)` and
`R^{wc} = 0.166520721`. -/
theorem satCheck_wc_breakdown :
    satCompRisk 0 1 (satKLow 0) = 0 ∧
    |satCompRisk 1 1 (satKLow 1) - 5720183 / 10 ^ 9| < 5 / 10 ^ 10 ∧
    |satCompRisk 2 1 (satKLow 2) - 160800538 / 10 ^ 9| < 5 / 10 ^ 10 ∧
    |satRisk 1 (fun i => 6 / 5 * satHNom i) - 166520721 / 10 ^ 9| < 5 / 10 ^ 10 := by
  have hN0 : satHNom 0 = 5 := by rw [satHNom_def]; rfl
  have hN1 : satHNom 1 = 20 := by rw [satHNom_def]; rfl
  have hN2 : satHNom 2 = 80 := by rw [satHNom_def]; rfl
  have h0 : satCompRisk 0 1 (satKLow 0) = 0 := by
    rw [satKLow_def]
    exact satRisk_comp0_eq_zero 1 ⟨by norm_num, le_rfl⟩ (6 / 5 * satHNom 0)
      ⟨by rw [hN0]; norm_num, le_rfl⟩
  have h1 : |satCompRisk 1 1 (satKLow 1) - 5720183 / 10 ^ 9| < 5 / 10 ^ 10 := by
    have hb := abs_le.mp sat_comp1_100_slow
    rw [satKLow_def, hN1]; norm_num at hb ⊢
    rw [abs_lt]; constructor <;> linarith
  have h2 : |satCompRisk 2 1 (satKLow 2) - 160800538 / 10 ^ 9| < 5 / 10 ^ 10 := by
    have hb := abs_le.mp sat_comp2_100_slow
    rw [satKLow_def, hN2]; norm_num at hb ⊢
    rw [abs_lt]; constructor <;> linarith
  refine ⟨h0, h1, h2, ?_⟩
  have htot : satRisk 1 (fun i => 6 / 5 * satHNom i) =
      satCompRisk 0 1 (satKLow 0) + satCompRisk 1 1 (satKLow 1) +
        satCompRisk 2 1 (satKLow 2) := by
    rw [satRisk_def, Fin.sum_univ_three, satKLow_def, satKLow_def, satKLow_def]
  rw [htot, h0, zero_add]
  have hb1 := abs_le.mp sat_comp1_100_slow; have hb2 := abs_le.mp sat_comp2_100_slow
  simp only [satKLow_def, hN1, hN2]; norm_num at hb1 hb2 ⊢
  rw [abs_lt]; constructor <;> linarith

/-- Certified 9-digit enclosures (`< 5 / 10 ^ 10`) for all 16 parameter corners
(`β ∈ {0.98, 1}`, `H_i ∈ {h_i / 1.2, 1.2 h_i}`) collapsing to the 8 distinct rows of
`tab:saturation-endpoint-corners` (`main.tex:2102–2120`). -/
theorem satCheck_corners_enclosures
    {H₁ : ℝ} (hH₁ : H₁ = satHNom 0 / (6 / 5) ∨ H₁ = 6 / 5 * satHNom 0) :
    |satRisk (98 / 100) ![H₁, 6 / 5 * satHNom 1, 6 / 5 * satHNom 2] -
        133079469 / 10 ^ 9| < 5 / 10 ^ 10 ∧
    |satRisk (98 / 100) ![H₁, 6 / 5 * satHNom 1, satHNom 2 / (6 / 5)] -
        129035555 / 10 ^ 9| < 5 / 10 ^ 10 ∧
    |satRisk (98 / 100) ![H₁, satHNom 1 / (6 / 5), 6 / 5 * satHNom 2] -
        131970267 / 10 ^ 9| < 5 / 10 ^ 10 ∧
    |satRisk (98 / 100) ![H₁, satHNom 1 / (6 / 5), satHNom 2 / (6 / 5)] -
        127926353 / 10 ^ 9| < 5 / 10 ^ 10 ∧
    |satRisk 1 ![H₁, 6 / 5 * satHNom 1, 6 / 5 * satHNom 2] -
        166520721 / 10 ^ 9| < 5 / 10 ^ 10 ∧
    |satRisk 1 ![H₁, 6 / 5 * satHNom 1, satHNom 2 / (6 / 5)] -
        161881908 / 10 ^ 9| < 5 / 10 ^ 10 ∧
    |satRisk 1 ![H₁, satHNom 1 / (6 / 5), 6 / 5 * satHNom 2] -
        164947100 / 10 ^ 9| < 5 / 10 ^ 10 ∧
    |satRisk 1 ![H₁, satHNom 1 / (6 / 5), satHNom 2 / (6 / 5)] -
        160308287 / 10 ^ 9| < 5 / 10 ^ 10 := by
  have hN0 : satHNom 0 = 5 := by rw [satHNom_def]; rfl
  have hN1 : satHNom 1 = 20 := by rw [satHNom_def]; rfl
  have hN2 : satHNom 2 = 80 := by rw [satHNom_def]; rfl
  have h0_mem : H₁ ∈ Set.Icc (satHNom 0 / (6 / 5)) (6 / 5 * satHNom 0) := by
    rcases hH₁ with rfl | rfl
    · exact ⟨le_rfl, by rw [hN0]; norm_num⟩
    · exact ⟨by rw [hN0]; norm_num, le_rfl⟩
  have hc0_98 : satCompRisk 0 (98 / 100) (Real.log 2 / H₁) = 0 :=
    satRisk_comp0_eq_zero (98 / 100) ⟨le_rfl, by norm_num⟩ H₁ h0_mem
  have hc0_100 : satCompRisk 0 1 (Real.log 2 / H₁) = 0 :=
    satRisk_comp0_eq_zero 1 ⟨by norm_num, le_rfl⟩ H₁ h0_mem
  have h1_98_s := abs_le.mp sat_comp1_98_slow
  have h1_98_f := abs_le.mp sat_comp1_98_fast
  have h1_100_s := abs_le.mp sat_comp1_100_slow
  have h1_100_f := abs_le.mp sat_comp1_100_fast
  have h2_98_s := abs_le.mp sat_comp2_98_slow
  have h2_98_f := abs_le.mp sat_comp2_98_fast
  have h2_100_s := abs_le.mp sat_comp2_100_slow
  have h2_100_f := abs_le.mp sat_comp2_100_fast
  simp only [satRisk_def, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  rw [hc0_98, hc0_100, hN1, hN2]; norm_num at *
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [abs_lt]; constructor <;> linarith)

end Papers.arxiv_2510_17551
end
