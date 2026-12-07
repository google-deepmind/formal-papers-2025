module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuqia Wu, Pengcheng Wu, Yaohua Hu, Shaohua
   Pan, Xiaoqi Yang, "A Globalized Semismooth Newton Method for Prox-regular Optimization
   Problems", arXiv:2509.05765, https://arxiv.org/abs/2509.05765v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_05765.Defs

import PaperLib.Optimization.VariationalAnalysis.ClarkeInverse
import PaperLib.Optimization.VariationalAnalysis.ForwardBackwardEnvelope
import PaperLib.Optimization.VariationalAnalysis.LojasiewiczExponent
import PaperLib.Optimization.VariationalAnalysis.ProxRegularity
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_2509_05765.Preliminaries

/-!
# Endpoint Counterexample for Theorem 4.1

This module constructs a genuine one-dimensional `PGSSN` counterexample showing that the closed
right endpoint `θ = 1 / (2 - ϱ)` of Theorem 4.1 (`Final_version.tex:653-655`) of Yuqia Wu,
Pengcheng Wu, Yaohua Hu, Shaohua Pan, and Xiaoqi Yang, *A Globalized Semismooth Newton Method for
Prox-regular Optimization Problems* (`arXiv:2509.05765v1`), fails without eventual positive
semidefiniteness of the generalized Hessians `H_k`, under standard Lean axioms.

## Main declarations

- `counterexample_thm_gconvergence_endpoint`: exhibits a `C¹` composite objective `f + g` on `ℝ¹`
  (`f(u) = (1 / 2) ‖u‖²`, `F(u) = (1 / 12) |u₀|³ + B(u₀)`, `ϱ = 1 / 2`, `θ = 2 / 3`) and a full
  `PGSSN` run satisfying `IsCompositeRegular`, `IsProxRegularObjective`, `IsPGSSNRun` (with
  `m k = 0` and `l k = 0` for all `k`), `Bornology.IsBounded (Set.range x)`,
  `IsClusterProxModulusBounded`, and global `HasSubdiffLojasiewiczAt (compositeObj f g) z (2 / 3)`
  for every `z : EuclideanSpace ℝ (Fin 1)`, yet neither `‖x (k + 1) - x k‖` nor
  `‖y (k + 1) - y k‖` is summable.

## Source clarifications

- Theorem 4.1 (`Final_version.tex:654, 701`) states `θ ∈ [1 / 2, 1 / (2 - ϱ)]`, whereas the scalar
  desingularizing function `\widetilde{\phi}` at `Final_version.tex:701` has zero denominator
  `1 - θ (2 - ϱ) = 0` at `θ = 1 / (2 - ϱ)`. Together
  with `summable_increments_and_tendsto_endpoint_of_eventually_psd` in `GlobalConvergence.lean`,
  `counterexample_thm_gconvergence_endpoint` shows that the closed endpoint genuinely requires
  an additional curvature condition such as eventual positive semidefiniteness of `H_k`.
-/

public section

namespace Papers.arxiv_2509_05765

open Filter Set VariationalAnalysis
open scoped Topology ENNReal NNReal RealInnerProductSpace

section EndpointCounterexample

/-! ### Unit `C¹` Quartic Bump -/

private noncomputable def epUnitBump (t : ℝ) : ℝ :=
  if |t| ≤ 1 then (1 - t ^ 2) ^ 2 / 4 else 0

private noncomputable def epUnitBumpDeriv (t : ℝ) : ℝ :=
  if |t| ≤ 1 then -t * (1 - t ^ 2) else 0

private lemma epUnitBump_bounds (t : ℝ) : 0 ≤ epUnitBump t ∧ epUnitBump t ≤ 1 / 4 := by
  unfold epUnitBump
  split_ifs with h
  · have hsq : t ^ 2 ≤ 1 := by
      have : |t| ^ 2 ≤ 1 ^ 2 := by nlinarith [abs_nonneg t]
      rw [sq_abs] at this; linarith
    exact ⟨by positivity, by nlinarith [sq_nonneg t]⟩
  · norm_num

private lemma epUnitBump_eq_zero_of_one_le {t : ℝ} (ht : 1 ≤ |t|) :
    epUnitBump t = 0 ∧ epUnitBumpDeriv t = 0 := by
  unfold epUnitBump epUnitBumpDeriv
  split_ifs with h
  · have hsq : t ^ 2 = 1 := by rw [← sq_abs, le_antisymm h ht]; norm_num
    rw [hsq]; norm_num
  · exact ⟨rfl, rfl⟩

private lemma abs_epUnitBumpDeriv_le (t : ℝ) : |epUnitBumpDeriv t| ≤ 1 := by
  unfold epUnitBumpDeriv
  split_ifs with h
  · have hsq : t ^ 2 ≤ 1 := by
      have : |t| ^ 2 ≤ 1 ^ 2 := by nlinarith [abs_nonneg t]
      rw [sq_abs] at this; linarith
    rw [abs_mul, abs_neg, abs_of_nonneg (by linarith : 0 ≤ 1 - t ^ 2)]
    nlinarith [abs_nonneg t, sq_nonneg t]
  · simp

private lemma epUnitBumpDeriv_eq_clamp (t : ℝ) :
    epUnitBumpDeriv t = -max (-1) (min 1 t) * (1 - (max (-1) (min 1 t)) ^ 2) := by
  unfold epUnitBumpDeriv
  split_ifs with h
  · rcases abs_le.1 h with ⟨h1, h2⟩; rw [min_eq_right h2, max_eq_right h1]
  · rcases lt_or_gt_of_ne (show t ≠ 0 by rintro rfl; simp at h) with hneg | hpos
    · have ht : t < -1 := by rw [abs_of_neg hneg] at h; linarith
      rw [min_eq_right (by linarith : t ≤ 1), max_eq_left ht.le]; ring
    · have ht : 1 < t := by rw [abs_of_pos hpos] at h; linarith
      rw [min_eq_left ht.le, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]; ring

private lemma continuous_epUnitBumpDeriv : Continuous epUnitBumpDeriv := by
  rw [show epUnitBumpDeriv =
      fun t : ℝ ↦ -max (-1) (min 1 t) * (1 - (max (-1) (min 1 t)) ^ 2) from
    funext epUnitBumpDeriv_eq_clamp]
  have hc : Continuous (fun t : ℝ ↦ max (-1 : ℝ) (min 1 t)) :=
    continuous_const.max (continuous_const.min continuous_id)
  exact hc.neg.mul (continuous_const.sub (hc.pow 2))

private lemma epUnitBumpDeriv_sub_ge {x y : ℝ} (hxy : x ≤ y) :
    -(y - x) ≤ epUnitBumpDeriv y - epUnitBumpDeriv x := by
  rw [epUnitBumpDeriv_eq_clamp x, epUnitBumpDeriv_eq_clamp y]
  set u := max (-1 : ℝ) (min 1 x); set v := max (-1 : ℝ) (min 1 y)
  have huv : u ≤ v := max_le_max_left (-1) (min_le_min_left 1 hxy)
  have hvu_le : v - u ≤ y - x := by
    have h1 : min 1 y - min 1 x ≤ y - x := by
      rcases le_total 1 x with hx | hx
      · rw [min_eq_left hx, min_eq_left (hx.trans hxy)]; linarith
      · rcases le_total 1 y with hy | hy
        · rw [min_eq_right hx, min_eq_left hy]; linarith
        · rw [min_eq_right hx, min_eq_right hy]
    rcases le_total (-1) (min 1 x) with hx | hx
    · rw [show u = min 1 x from max_eq_right hx,
        show v = min 1 y from max_eq_right (hx.trans (min_le_min_left 1 hxy))]; exact h1
    · rcases le_total (-1) (min 1 y) with hy | hy
      · rw [show u = -1 from max_eq_left hx, show v = min 1 y from max_eq_right hy]
        have hx' : x ≤ -1 := by
          rcases le_total 1 x with h | h
          · rw [min_eq_left h] at hx; linarith
          · rwa [min_eq_right h] at hx
        linarith [min_le_right (1 : ℝ) y]
      · rw [show u = -1 from max_eq_left hx, show v = -1 from max_eq_left hy]; linarith
  have hquad : 0 ≤ u ^ 2 + u * v + v ^ 2 := by nlinarith [sq_nonneg (u + v / 2), sq_nonneg v]
  rw [show (-v * (1 - v ^ 2)) - (-u * (1 - u ^ 2)) = (v - u) * (u ^ 2 + u * v + v ^ 2 - 1) by ring]
  nlinarith

private lemma hasDerivAt_epUnitBump (t : ℝ) : HasDerivAt epUnitBump (epUnitBumpDeriv t) t := by
  have hd_poly : ∀ s : ℝ,
      HasDerivAt (fun u : ℝ ↦ (1 - u ^ 2) ^ 2 / 4) (-s * (1 - s ^ 2)) s := fun s ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ 1 - u ^ 2) (0 - 2 * s ^ 1) s :=
      (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_pow 2 s)
    exact ((h1.pow 2).div_const 4).congr_deriv (by ring)
  have heq_Icc : ∀ u : ℝ, -1 ≤ u → u ≤ 1 → epUnitBump u = (1 - u ^ 2) ^ 2 / 4 := fun u h1 h2 ↦ by
    unfold epUnitBump; exact ite_eq_left_iff.mpr fun h ↦ absurd (abs_le.2 ⟨h1, h2⟩) h
  have combine : ∀ {d : ℝ}, HasDerivWithinAt epUnitBump d (Iic t) t →
      HasDerivWithinAt epUnitBump d (Ici t) t → HasDerivAt epUnitBump d t := fun hL hR ↦ by
    have hu := hL.union hR; rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hu
  rcases lt_trichotomy t (-1) with ht1 | rfl | ht1
  · rw [(epUnitBump_eq_zero_of_one_le (by rw [abs_of_neg (by linarith)]; linarith)).2]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq <|
      Filter.eventually_of_mem (Iio_mem_nhds ht1) fun u hu ↦
        (epUnitBump_eq_zero_of_one_le
          (by rw [abs_of_neg (by linarith [mem_Iio.1 hu])]; linarith [mem_Iio.1 hu])).1
  · rw [(epUnitBump_eq_zero_of_one_le (by norm_num)).2]
    refine combine
      ((hasDerivAt_const (-1 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq
        (Filter.eventually_of_mem self_mem_nhdsWithin fun u hu ↦
          (epUnitBump_eq_zero_of_one_le
            (by rw [abs_of_neg (by linarith [mem_Iic.1 hu])]; linarith [mem_Iic.1 hu])).1)
        (epUnitBump_eq_zero_of_one_le (by norm_num)).1) ?_
    have hR := (hd_poly (-1)).hasDerivWithinAt (s := Ici (-1 : ℝ))
    rw [show -(-1 : ℝ) * (1 - (-1 : ℝ) ^ 2) = 0 by norm_num] at hR
    exact hR.congr_of_eventuallyEq
      (Filter.eventually_of_mem
        (inter_mem_nhdsWithin _ (Iio_mem_nhds (by norm_num : (-1 : ℝ) < 1)))
        fun u hu ↦ heq_Icc u hu.1 hu.2.le)
      (heq_Icc (-1) le_rfl (by norm_num))
  · rcases lt_trichotomy t 1 with ht2 | rfl | ht2
    · rw [show epUnitBumpDeriv t = -t * (1 - t ^ 2) by
        unfold epUnitBumpDeriv; exact ite_eq_left_iff.mpr fun h ↦ absurd (abs_le.2 ⟨ht1.le,
          ht2.le⟩) h]
      exact (hd_poly t).congr_of_eventuallyEq <|
        Filter.eventually_of_mem (Ioo_mem_nhds ht1 ht2) fun u hu ↦ heq_Icc u hu.1.le hu.2.le
    · rw [(epUnitBump_eq_zero_of_one_le (by norm_num)).2]
      refine combine ?_
        ((hasDerivAt_const (1 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq
          (Filter.eventually_of_mem self_mem_nhdsWithin fun u hu ↦
            (epUnitBump_eq_zero_of_one_le
              (by rw [abs_of_nonneg (by linarith [mem_Ici.1 hu])]; exact mem_Ici.1 hu)).1)
          (epUnitBump_eq_zero_of_one_le (by norm_num)).1)
      have hL := (hd_poly 1).hasDerivWithinAt (s := Iic (1 : ℝ))
      rw [show -(1 : ℝ) * (1 - (1 : ℝ) ^ 2) = 0 by norm_num] at hL
      exact hL.congr_of_eventuallyEq
        (Filter.eventually_of_mem
          (inter_mem_nhdsWithin _ (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 1)))
          fun u hu ↦ heq_Icc u hu.2.le hu.1)
        (heq_Icc 1 (by norm_num) le_rfl)
    · rw [(epUnitBump_eq_zero_of_one_le (by rw [abs_of_nonneg (by linarith)]; linarith)).2]
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq <|
        Filter.eventually_of_mem (Ioi_mem_nhds ht2) fun u hu ↦
          (epUnitBump_eq_zero_of_one_le
            (by rw [abs_of_nonneg (by linarith [mem_Ioi.1 hu])]; linarith [mem_Ioi.1 hu])).1

/-! ### Bump Train and Global Regularity -/

private noncomputable def epCenter (k : ℕ) : ℝ := 1 / ((k : ℝ) + 10)
private noncomputable def epRadius (k : ℕ) : ℝ := (epCenter k) ^ 2 / 32

private lemma epCenter_pos (k : ℕ) : 0 < epCenter k := by unfold epCenter; positivity
private lemma epRadius_pos (k : ℕ) : 0 < epRadius k := by
  unfold epRadius; positivity [epCenter_pos k]

private lemma epCenter_le (k : ℕ) : epCenter k ≤ 1 / 10 := by
  unfold epCenter; rw [one_div, one_div]
  exact inv_anti₀ (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])

private lemma epCenter_antitone {i j : ℕ} (hij : i ≤ j) : epCenter j ≤ epCenter i := by
  unfold epCenter; rw [one_div, one_div]; exact inv_anti₀ (by positivity) (by gcongr)

private lemma epCenter_strictAnti {i j : ℕ} (hij : i < j) : epCenter j < epCenter i := by
  unfold epCenter; rw [one_div, one_div]
  exact inv_strictAnti₀ (by positivity) (by exact_mod_cast (by omega : i + 10 < j + 10))

private lemma epRadius_le_half_center (k : ℕ) : epRadius k ≤ epCenter k / 2 := by
  unfold epRadius; nlinarith [epCenter_pos k, epCenter_le k]

private lemma epCenter_sub_succ (k : ℕ) :
    epCenter k - epCenter (k + 1) = epCenter k * epCenter (k + 1) := by
  unfold epCenter; push_cast
  have h1 : ((k : ℝ) + 10) ≠ 0 := by positivity
  have h2 : ((k : ℝ) + 1 + 10) ≠ 0 := by positivity
  field_simp [h1, h2]; ring

private lemma epCenter_succ_ge (k : ℕ) : (10 / 11 : ℝ) * epCenter k ≤ epCenter (k + 1) := by
  unfold epCenter; push_cast
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma epBump_disjoint {i j : ℕ} (hij : i < j) :
    epCenter j + epRadius j < epCenter i - epRadius i := by
  have hgap : epCenter (i + 1) + epRadius (i + 1) < epCenter i - epRadius i := by
    have h1 := epCenter_sub_succ i
    have h2 := epCenter_succ_ge i
    have h3 : epCenter (i + 1) ≤ epCenter i := epCenter_antitone (Nat.le_succ i)
    unfold epRadius; nlinarith [epCenter_pos i]
  have hle : epCenter j ≤ epCenter (i + 1) := epCenter_antitone (by omega)
  have h1 : epCenter j + epRadius j ≤ epCenter (i + 1) + epRadius (i + 1) := by
    unfold epRadius; nlinarith [epCenter_pos j]
  exact h1.trans_lt hgap

private noncomputable def epBumpTerm (k : ℕ) (s : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (epRadius k) ^ 2 * epUnitBump ((s - epCenter k) / epRadius k)

private noncomputable def epBumpTermDeriv (k : ℕ) (s : ℝ) : ℝ :=
  (1 / 2 : ℝ) * epRadius k * epUnitBumpDeriv ((s - epCenter k) / epRadius k)

private lemma epBumpTerm_nonneg (k : ℕ) (s : ℝ) : 0 ≤ epBumpTerm k s :=
  mul_nonneg (by positivity) (epUnitBump_bounds _).1

private lemma epBumpTerm_eq_zero_of_ge (k : ℕ) {s : ℝ} (hs : epRadius k ≤ |s - epCenter k|) :
    epBumpTerm k s = 0 ∧ epBumpTermDeriv k s = 0 := by
  have harg : 1 ≤ |(s - epCenter k) / epRadius k| := by
    rw [abs_div, abs_of_pos (epRadius_pos k), one_le_div (epRadius_pos k)]; exact hs
  unfold epBumpTerm epBumpTermDeriv
  rw [(epUnitBump_eq_zero_of_one_le harg).1, (epUnitBump_eq_zero_of_one_le harg).2]
  simp

private lemma hasDerivAt_epBumpTerm (k : ℕ) (s : ℝ) :
    HasDerivAt (epBumpTerm k) (epBumpTermDeriv k s) s := by
  unfold epBumpTerm epBumpTermDeriv
  have hr := epRadius_pos k
  have hlin : HasDerivAt (fun u : ℝ ↦ (u - epCenter k) / epRadius k) (1 / epRadius k) s := by
    simpa using ((hasDerivAt_id s).sub_const (epCenter k)).div_const (epRadius k)
  exact (((hasDerivAt_epUnitBump ((s - epCenter k) / epRadius k)).comp s hlin).const_mul
    ((1 / 2 : ℝ) * (epRadius k) ^ 2)).congr_deriv (by field_simp [hr.ne'])

private lemma continuous_epBumpTermDeriv (k : ℕ) : Continuous (epBumpTermDeriv k) :=
  continuous_const.mul
    (continuous_epUnitBumpDeriv.comp ((continuous_id.sub continuous_const).div_const _))

private lemma epBumpTermDeriv_sub_ge (k : ℕ) {x y : ℝ} (hxy : x ≤ y) :
    -(1 / 2 : ℝ) * (y - x) ≤ epBumpTermDeriv k y - epBumpTermDeriv k x := by
  unfold epBumpTermDeriv
  have hr := epRadius_pos k
  have hsub := epUnitBumpDeriv_sub_ge
    (div_le_div_of_nonneg_right (sub_le_sub_right hxy (epCenter k)) hr.le)
  have hmul := mul_le_mul_of_nonneg_left hsub (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) * epRadius k)
  have hl : (1 / 2 : ℝ) * epRadius k *
      -((y - epCenter k) / epRadius k - (x - epCenter k) / epRadius k) =
      -(1 / 2 : ℝ) * (y - x) := by field_simp [hr.ne']; ring
  linarith

private noncomputable def epBumpSum (t : ℝ) : ℝ := ∑' k : ℕ, epBumpTerm k |t|
private noncomputable def epBumpSumDeriv (t : ℝ) : ℝ :=
  if t = 0 then 0
  else if 0 < t then ∑' k : ℕ, epBumpTermDeriv k t
  else -(∑' k : ℕ, epBumpTermDeriv k (-t))

private lemma epBumpSum_neg (t : ℝ) : epBumpSum (-t) = epBumpSum t := by simp [epBumpSum]

private lemma epBumpSumDeriv_neg (t : ℝ) : epBumpSumDeriv (-t) = -epBumpSumDeriv t := by
  rcases lt_trichotomy t 0 with hneg | rfl | hpos
  · unfold epBumpSumDeriv
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (neg_pos.2 hneg).ne',
      ite_eq_left_iff.mpr fun h ↦ absurd (neg_pos.2 hneg) h,
      ite_eq_right_iff.mpr fun h ↦ absurd h hneg.ne,
      ite_eq_right_iff.mpr fun h ↦ absurd h hneg.not_gt, neg_neg]
  · simp [epBumpSumDeriv]
  · unfold epBumpSumDeriv
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (neg_lt_zero.2 hpos).ne,
      ite_eq_right_iff.mpr fun h ↦ absurd h (neg_lt_zero.2 hpos).not_gt,
      ite_eq_right_iff.mpr fun h ↦ absurd h hpos.ne',
      ite_eq_left_iff.mpr fun h ↦ absurd hpos h, neg_neg]

private lemma exists_bump_cutoff {a : ℝ} (ha : 0 < a) :
    ∃ K : ℕ, ∀ k ≥ K, epCenter k + epRadius k < a := by
  obtain ⟨K, hK⟩ := exists_nat_gt (2 / a)
  refine ⟨K, fun k hk ↦ ?_⟩
  have hk_real : (2 : ℝ) / a < (k : ℝ) + 10 := by
    have : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.2 hk; linarith
  have hc_lt : epCenter k < a / 2 := by
    unfold epCenter; rw [div_lt_div_iff₀ (by positivity) two_pos]
    linarith [(div_lt_iff₀ ha).1 hk_real]
  linarith [epRadius_le_half_center k]

private lemma epBumpTerm_eq_zero_of_cutoff {a : ℝ} {K : ℕ}
    (hK : ∀ k ≥ K, epCenter k + epRadius k < a) {s : ℝ} (hs : a ≤ s) {k : ℕ} (hk : K ≤ k) :
    epBumpTerm k s = 0 ∧ epBumpTermDeriv k s = 0 :=
  epBumpTerm_eq_zero_of_ge k (by
    have := hK k hk; rw [abs_of_pos (by linarith [epRadius_pos k])]; linarith)

private lemma epBumpSum_eq_finset_sum {a : ℝ} {K : ℕ}
    (hK : ∀ k ≥ K, epCenter k + epRadius k < a) {t : ℝ} (ht : a ≤ |t|) :
    epBumpSum t = ∑ k ∈ Finset.range K, epBumpTerm k |t| :=
  tsum_eq_sum fun k hk ↦
    (epBumpTerm_eq_zero_of_cutoff hK ht (by simpa [Finset.mem_range] using hk)).1

private lemma epBumpSumDeriv_eq_finset_sum_pos {a : ℝ} {K : ℕ}
    (hK : ∀ k ≥ K, epCenter k + epRadius k < a) {t : ℝ} (ha : 0 < a) (ht : a ≤ t) :
    epBumpSumDeriv t = ∑ k ∈ Finset.range K, epBumpTermDeriv k t := by
  have ht0 : 0 < t := ha.trans_le ht
  unfold epBumpSumDeriv
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht0.ne', ite_eq_left_iff.mpr fun h ↦ absurd ht0 h]
  exact tsum_eq_sum fun k hk ↦
    (epBumpTerm_eq_zero_of_cutoff hK ht (by simpa [Finset.mem_range] using hk)).2

private lemma epBumpSum_zero : epBumpSum 0 = 0 := by
  unfold epBumpSum
  have hz : ∀ k : ℕ, epBumpTerm k |0| = 0 := fun k ↦ (epBumpTerm_eq_zero_of_ge k <| by
    rw [abs_zero, zero_sub, abs_neg, abs_of_pos (epCenter_pos k)]
    linarith [epRadius_le_half_center k, epCenter_pos k]).1
  simp only [hz, tsum_zero]

private lemma epBumpSum_nonneg (t : ℝ) : 0 ≤ epBumpSum t := by
  by_cases ht : t = 0
  · rw [ht, epBumpSum_zero]
  · obtain ⟨K, hK⟩ := exists_bump_cutoff (abs_pos.2 ht)
    rw [epBumpSum_eq_finset_sum hK le_rfl]
    exact Finset.sum_nonneg fun k _ ↦ epBumpTerm_nonneg k |t|

private lemma epBump_unique_active {s : ℝ} {i j : ℕ}
    (hi : |s - epCenter i| < epRadius i) (hj : |s - epCenter j| < epRadius j) : i = j := by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exfalso; linarith [epBump_disjoint hlt, (abs_lt.1 hi).1, (abs_lt.1 hj).2]
  · rfl
  · exfalso; linarith [epBump_disjoint hgt, (abs_lt.1 hj).1, (abs_lt.1 hi).2]

private lemma epBumpSum_eq_single {t : ℝ} {k : ℕ} (ht : |(|t|) - epCenter k| < epRadius k) :
    epBumpSum t = epBumpTerm k |t| := by
  unfold epBumpSum
  refine tsum_eq_single k fun j hj ↦ (epBumpTerm_eq_zero_of_ge j ?_).1
  by_contra hlt; push Not at hlt; exact hj (epBump_unique_active hlt ht)

private lemma epBumpSumDeriv_eq_single_pos {t : ℝ} {k : ℕ} (ht0 : 0 < t)
    (ht : |t - epCenter k| < epRadius k) : epBumpSumDeriv t = epBumpTermDeriv k t := by
  unfold epBumpSumDeriv
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht0.ne', ite_eq_left_iff.mpr fun h ↦ absurd ht0 h]
  refine tsum_eq_single k fun j hj ↦ (epBumpTerm_eq_zero_of_ge j ?_).2
  by_contra hlt; push Not at hlt; exact hj (epBump_unique_active hlt ht)

private lemma epBumpSumDeriv_eq_single_neg {t : ℝ} {k : ℕ} (ht0 : t < 0)
    (ht : |-t - epCenter k| < epRadius k) : epBumpSumDeriv t = -epBumpTermDeriv k (-t) := by
  have h := epBumpSumDeriv_eq_single_pos (neg_pos.2 ht0) ht
  rw [epBumpSumDeriv_neg] at h; linarith

private lemma epBumpSum_eq_zero_outside {t : ℝ}
    (h : ∀ k : ℕ, epRadius k ≤ |(|t|) - epCenter k|) :
    epBumpSum t = 0 ∧ epBumpSumDeriv t = 0 := by
  refine ⟨by unfold epBumpSum; simp only [fun k ↦ (epBumpTerm_eq_zero_of_ge k (h k)).1, tsum_zero],
    ?_⟩
  unfold epBumpSumDeriv
  split_ifs with h0 hpos
  · rfl
  · have hz : ∀ k : ℕ, epBumpTermDeriv k t = 0 := fun k ↦
      (epBumpTerm_eq_zero_of_ge k (by simpa [abs_of_pos hpos] using h k)).2
    simp only [hz, tsum_zero]
  · have hneg : t < 0 := lt_of_le_of_ne (le_of_not_gt hpos) h0
    have hz : ∀ k : ℕ, epBumpTermDeriv k (-t) = 0 := fun k ↦
      (epBumpTerm_eq_zero_of_ge k (by simpa [abs_of_neg hneg] using h k)).2
    simp only [hz, tsum_zero, neg_zero]

private lemma epBumpSum_le_quartic (t : ℝ) : epBumpSum t ≤ t ^ 4 / 512 := by
  by_cases hact : ∃ k : ℕ, |(|t|) - epCenter k| < epRadius k
  · obtain ⟨k, hk⟩ := hact
    rw [epBumpSum_eq_single hk]
    have hck : epCenter k ≤ 2 * |t| := by linarith [(abs_lt.1 hk).1, epRadius_le_half_center k]
    have hck4 : (epCenter k) ^ 4 ≤ 16 * t ^ 4 := by
      have h1 := pow_le_pow_left₀ (epCenter_pos k).le hck 4
      have h2 : (2 * |t|) ^ 4 = 16 * (|t| ^ 2) ^ 2 := by ring
      rw [h2, sq_abs] at h1; linarith
    unfold epBumpTerm
    have hr_sq : (epRadius k) ^ 2 = (epCenter k) ^ 4 / 1024 := by unfold epRadius; ring
    have h1 : (1 / 2 : ℝ) * (epRadius k) ^ 2 * epUnitBump ((|t| - epCenter k) / epRadius k) ≤
        (1 / 8 : ℝ) * (epRadius k) ^ 2 := by
      nlinarith [(epUnitBump_bounds ((|t| - epCenter k) / epRadius k)).2, sq_nonneg (epRadius k)]
    rw [hr_sq] at h1 ⊢; linarith
  · push Not at hact; rw [(epBumpSum_eq_zero_outside hact).1]; positivity

private lemma abs_epBumpSumDeriv_le_sq (t : ℝ) : |epBumpSumDeriv t| ≤ t ^ 2 / 16 := by
  by_cases hact : ∃ k : ℕ, |(|t|) - epCenter k| < epRadius k
  · obtain ⟨k, hk⟩ := hact
    have ht_ne : t ≠ 0 := by
      rintro rfl; rw [abs_zero, zero_sub, abs_neg, abs_of_pos (epCenter_pos k)] at hk
      linarith [epRadius_le_half_center k, epCenter_pos k]
    have hck2 : (epCenter k) ^ 2 ≤ 4 * t ^ 2 := by
      have h1 := pow_le_pow_left₀ (epCenter_pos k).le
        (by linarith [(abs_lt.1 hk).1, epRadius_le_half_center k] : epCenter k ≤ 2 * |t|) 2
      rw [mul_pow, sq_abs] at h1; linarith
    have hbd_term : |epBumpTermDeriv k (|t|)| ≤ (epCenter k) ^ 2 / 64 := by
      have hc0 := epCenter_pos k
      unfold epBumpTermDeriv epRadius
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (1 / 2 : ℝ) * ((epCenter k) ^ 2 / 32))]
      nlinarith [abs_epUnitBumpDeriv_le ((|t| - epCenter k) / ((epCenter k) ^ 2 / 32)),
        sq_nonneg (epCenter k)]
    rcases lt_or_gt_of_ne ht_ne with hneg | hpos
    · rw [epBumpSumDeriv_eq_single_neg hneg (by simpa [abs_of_neg hneg] using hk), abs_neg]
      rw [abs_of_neg hneg] at hbd_term; linarith
    · rw [epBumpSumDeriv_eq_single_pos hpos (by simpa [abs_of_pos hpos] using hk)]
      rw [abs_of_pos hpos] at hbd_term; linarith
  · push Not at hact; rw [(epBumpSum_eq_zero_outside hact).2, abs_zero]; positivity

private lemma hasDerivAt_epBumpSum_pos {t : ℝ} (hpos : 0 < t) :
    HasDerivAt epBumpSum (epBumpSumDeriv t) t := by
  have ha : 0 < t / 2 := half_pos hpos
  obtain ⟨K, hK⟩ := exists_bump_cutoff ha
  have hev : epBumpSum =ᶠ[𝓝 t] fun s : ℝ ↦ ∑ k ∈ Finset.range K, epBumpTerm k s := by
    refine Filter.eventually_of_mem (Ioi_mem_nhds (by linarith : t / 2 < t)) fun s hs ↦ ?_
    have hs_pos : 0 < s := lt_trans ha hs
    rw [epBumpSum_eq_finset_sum hK (by rw [abs_of_pos hs_pos]; linarith [mem_Ioi.1 hs]),
      abs_of_pos hs_pos]
  have hsum : HasDerivAt (fun s : ℝ ↦ ∑ k ∈ Finset.range K, epBumpTerm k s)
      (∑ k ∈ Finset.range K, epBumpTermDeriv k t) t :=
    HasDerivAt.fun_sum fun k _ ↦ hasDerivAt_epBumpTerm k t
  rw [← epBumpSumDeriv_eq_finset_sum_pos hK ha (by linarith)] at hsum
  exact hsum.congr_of_eventuallyEq hev

private lemma hasDerivAt_epBumpSum (t : ℝ) : HasDerivAt epBumpSum (epBumpSumDeriv t) t := by
  rcases lt_trichotomy t 0 with hneg | rfl | hpos
  · have h := (hasDerivAt_epBumpSum_pos (neg_pos.2 hneg)).comp t (hasDerivAt_neg t)
    rw [epBumpSumDeriv_neg, show -epBumpSumDeriv t * -1 = epBumpSumDeriv t by ring] at h
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ (epBumpSum_neg s).symm)
  · rw [show epBumpSumDeriv 0 = 0 by simp [epBumpSumDeriv], hasDerivAt_iff_isLittleO,
      Asymptotics.isLittleO_iff]
    intro c hc
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℝ) (lt_min zero_lt_one hc))
      fun s hs ↦ ?_
    have hs_abs : |s| < min 1 c := by simpa [Metric.mem_ball, Real.dist_eq] using hs
    have hs1 : |s| ≤ 1 := (hs_abs.trans_le (min_le_left _ _)).le
    have hsc : |s| ≤ c := (hs_abs.trans_le (min_le_right _ _)).le
    have hsq1 : s ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg s]
    have hs4 : s ^ 4 ≤ |s| ^ 2 := by rw [sq_abs]; nlinarith [sq_nonneg s]
    simp only [epBumpSum_zero, sub_zero, smul_zero, Real.norm_eq_abs,
      abs_of_nonneg (epBumpSum_nonneg s)]
    nlinarith [epBumpSum_le_quartic s, sq_nonneg |s|, abs_nonneg s]
  · exact hasDerivAt_epBumpSum_pos hpos

private lemma continuous_range_sum {f : ℕ → ℝ → ℝ} (hf : ∀ k, Continuous (f k)) (K : ℕ) :
    Continuous (fun s : ℝ ↦ ∑ k ∈ Finset.range K, f k s) := by
  induction K with
  | zero => simp [continuous_const]
  | succ n ih =>
    have heq : (fun s : ℝ ↦ ∑ k ∈ Finset.range (n + 1), f k s) =
        fun s : ℝ ↦ (∑ k ∈ Finset.range n, f k s) + f n s :=
      funext fun s ↦ Finset.sum_range_succ (fun k ↦ f k s) n
    rw [heq]; exact Continuous.add ih (hf n)

private lemma continuousAt_epBumpSumDeriv_pos {t : ℝ} (hpos : 0 < t) :
    ContinuousAt epBumpSumDeriv t := by
  have ha : 0 < t / 2 := half_pos hpos
  obtain ⟨K, hK⟩ := exists_bump_cutoff ha
  have hev : epBumpSumDeriv =ᶠ[𝓝 t] fun s : ℝ ↦ ∑ k ∈ Finset.range K, epBumpTermDeriv k s :=
    Filter.eventually_of_mem (Ioi_mem_nhds (by linarith : t / 2 < t)) fun s hs ↦
      epBumpSumDeriv_eq_finset_sum_pos hK ha (by linarith [mem_Ioi.1 hs])
  exact (continuous_range_sum continuous_epBumpTermDeriv K).continuousAt.congr hev.symm

private lemma continuous_epBumpSumDeriv : Continuous epBumpSumDeriv := by
  rw [continuous_iff_continuousAt]
  intro t
  rcases lt_trichotomy t 0 with hneg | rfl | hpos
  · have h := ((continuousAt_epBumpSumDeriv_pos (neg_pos.2 hneg)).comp
      continuous_neg.continuousAt).neg
    exact h.congr (Eventually.of_forall fun s ↦ by
      dsimp only [Function.comp_apply, Pi.neg_apply]; rw [epBumpSumDeriv_neg, neg_neg])
  · rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℝ) (lt_min zero_lt_one hε))
      fun s hs ↦ ?_
    have hs_abs : |s| < min 1 ε := by simpa [Metric.mem_ball, Real.dist_eq] using hs
    have hs1 : |s| < 1 := hs_abs.trans_le (min_le_left _ _)
    have hsε : |s| < ε := hs_abs.trans_le (min_le_right _ _)
    have hsq : s ^ 2 ≤ |s| := by rw [← sq_abs]; nlinarith [abs_nonneg s]
    rw [Real.dist_eq, show epBumpSumDeriv 0 = 0 by simp [epBumpSumDeriv], sub_zero]
    linarith [abs_epBumpSumDeriv_le_sq s]
  · exact continuousAt_epBumpSumDeriv_pos hpos

private lemma epBumpSumDeriv_ge_of_left_bound {m y : ℝ} (hy0 : 0 ≤ y) (hmy : m ≤ y)
    (hleft : ∀ j : ℕ, |y - epCenter j| < epRadius j → m ≤ epCenter j - epRadius j) :
    -(1 / 2 : ℝ) * (y - m) ≤ epBumpSumDeriv y := by
  by_cases hy_act : ∃ j : ℕ, |y - epCenter j| < epRadius j
  · obtain ⟨j, hyj⟩ := hy_act
    have hy_pos : 0 < y := by linarith [(abs_lt.1 hyj).1, epRadius_le_half_center j, epCenter_pos j]
    rw [epBumpSumDeriv_eq_single_pos hy_pos hyj]
    have h0 : epBumpTermDeriv j (epCenter j - epRadius j) = 0 :=
      (epBumpTerm_eq_zero_of_ge j (by simp [abs_of_pos (epRadius_pos j)])).2
    have hl_le : epCenter j - epRadius j ≤ y := by linarith [(abs_lt.1 hyj).1]
    linarith [epBumpTermDeriv_sub_ge j hl_le, hleft j hyj]
  · push Not at hy_act
    rw [(epBumpSum_eq_zero_outside (by simpa [abs_of_nonneg hy0] using hy_act)).2]; linarith

private lemma epBumpSumDeriv_sub_ge_nonneg {x y : ℝ} (hx0 : 0 ≤ x) (hxy : x ≤ y) :
    -(1 / 2 : ℝ) * (y - x) ≤ epBumpSumDeriv y - epBumpSumDeriv x := by
  have hy0 : 0 ≤ y := hx0.trans hxy
  by_cases hsame : ∃ k : ℕ, |x - epCenter k| < epRadius k ∧ |y - epCenter k| < epRadius k
  · obtain ⟨k, hxk, hyk⟩ := hsame
    have hx_pos : 0 < x := by linarith [(abs_lt.1 hxk).1, epRadius_le_half_center k, epCenter_pos k]
    rw [epBumpSumDeriv_eq_single_pos hx_pos hxk,
      epBumpSumDeriv_eq_single_pos (hx_pos.trans_le hxy) hyk]
    exact epBumpTermDeriv_sub_ge k hxy
  · push Not at hsame
    by_cases hx_act : ∃ k : ℕ, |x - epCenter k| < epRadius k
    · obtain ⟨k, hxk⟩ := hx_act
      have hy_out : epRadius k ≤ |y - epCenter k| := hsame k hxk
      have hm_le_y : epCenter k + epRadius k ≤ y := by
        by_contra hlt; push Not at hlt
        exact absurd (abs_lt.2 ⟨by linarith [(abs_lt.1 hxk).1], by linarith⟩) (not_lt.2 hy_out)
      have hx_le_m : x ≤ epCenter k + epRadius k := by linarith [(abs_lt.1 hxk).2]
      have h1 : -(1 / 2 : ℝ) * (epCenter k + epRadius k - x) ≤ -epBumpSumDeriv x := by
        have hx_pos : 0 < x := by
          linarith [(abs_lt.1 hxk).1, epRadius_le_half_center k, epCenter_pos k]
        rw [epBumpSumDeriv_eq_single_pos hx_pos hxk]
        have h0 : epBumpTermDeriv k (epCenter k + epRadius k) = 0 :=
          (epBumpTerm_eq_zero_of_ge k (by simp [abs_of_pos (epRadius_pos k)])).2
        linarith [epBumpTermDeriv_sub_ge k hx_le_m]
      have h2 := epBumpSumDeriv_ge_of_left_bound hy0 hm_le_y fun j hyj ↦ by
        rcases lt_trichotomy j k with hlt | rfl | hgt
        · exact (epBump_disjoint hlt).le
        · exfalso; linarith
        · exfalso; linarith [epBump_disjoint hgt, (abs_lt.1 hyj).2, epRadius_pos k]
      linarith
    · push Not at hx_act
      have hx0_d : epBumpSumDeriv x = 0 :=
        (epBumpSum_eq_zero_outside (by simpa [abs_of_nonneg hx0] using hx_act)).2
      rw [hx0_d, sub_zero]
      refine epBumpSumDeriv_ge_of_left_bound hy0 hxy fun j hyj ↦ ?_
      by_contra hlt; push Not at hlt
      exact absurd (abs_lt.2 ⟨by linarith, by linarith [(abs_lt.1 hyj).2]⟩) (not_lt.2 (hx_act j))

private lemma epBumpSumDeriv_sub_ge {x y : ℝ} (hxy : x ≤ y) :
    -(1 / 2 : ℝ) * (y - x) ≤ epBumpSumDeriv y - epBumpSumDeriv x := by
  by_cases hx0 : 0 ≤ x
  · exact epBumpSumDeriv_sub_ge_nonneg hx0 hxy
  · by_cases hy0 : 0 ≤ y
    · have h1 := epBumpSumDeriv_sub_ge_nonneg le_rfl (by linarith : (0 : ℝ) ≤ -x)
      have h2 := epBumpSumDeriv_sub_ge_nonneg le_rfl hy0
      rw [epBumpSumDeriv_neg, show epBumpSumDeriv 0 = 0 by simp [epBumpSumDeriv]] at h1
      rw [show epBumpSumDeriv 0 = 0 by simp [epBumpSumDeriv]] at h2
      linarith
    · have h1 := epBumpSumDeriv_sub_ge_nonneg (by linarith : (0 : ℝ) ≤ -y) (by linarith : -y ≤ -x)
      rw [epBumpSumDeriv_neg, epBumpSumDeriv_neg] at h1; linarith

/-! ### Composite Objective `epF`, Convexity Shift, and Standing Regularity -/

private noncomputable def epF (t : ℝ) : ℝ := (1 / 12 : ℝ) * |t| ^ 3 + epBumpSum t
private noncomputable def epFDeriv (t : ℝ) : ℝ := (1 / 4 : ℝ) * t * |t| + epBumpSumDeriv t

private lemma hasDerivAt_baseCube (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (1 / 12 : ℝ) * |s| ^ 3) ((1 / 4 : ℝ) * t * |t|) t := by
  rcases lt_trichotomy t 0 with hneg | rfl | hpos
  · have hev : (fun s : ℝ ↦ (1 / 12 : ℝ) * |s| ^ 3) =ᶠ[𝓝 t] fun s ↦ (1 / 12 : ℝ) * (-s) ^ 3 :=
      Filter.eventually_of_mem (Iio_mem_nhds hneg) fun s hs ↦ by dsimp only; rw [abs_of_neg hs]
    exact (((hasDerivAt_neg t).pow 3).const_mul (1 / 12 : ℝ)).congr_deriv
      (by rw [abs_of_neg hneg]; ring) |>.congr_of_eventuallyEq hev
  · simp only [mul_zero, zero_mul]
    rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℝ) (lt_min zero_lt_one hc))
      fun s hs ↦ ?_
    have habs : |s| < min 1 c := by simpa [Metric.mem_ball, Real.dist_eq] using hs
    have hs1 : |s| ≤ 1 := (habs.trans_le (min_le_left _ _)).le
    have hsc : |s| ≤ c := (habs.trans_le (min_le_right _ _)).le
    simp only [abs_zero, zero_pow (by norm_num : 3 ≠ 0), mul_zero, sub_zero, smul_zero,
      Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 12 : ℝ) * |s| ^ 3)]
    nlinarith [abs_nonneg s, sq_nonneg |s|]
  · have hev : (fun s : ℝ ↦ (1 / 12 : ℝ) * |s| ^ 3) =ᶠ[𝓝 t] fun s ↦ (1 / 12 : ℝ) * s ^ 3 :=
      Filter.eventually_of_mem (Ioi_mem_nhds hpos) fun s hs ↦ by dsimp only; rw [abs_of_pos hs]
    exact ((hasDerivAt_pow 3 t).const_mul (1 / 12 : ℝ)).congr_deriv
      (by rw [abs_of_pos hpos]; ring) |>.congr_of_eventuallyEq hev

private lemma hasDerivAt_epF (t : ℝ) : HasDerivAt epF (epFDeriv t) t :=
  (hasDerivAt_baseCube t).add (hasDerivAt_epBumpSum t)

private lemma continuous_epFDeriv : Continuous epFDeriv :=
  ((continuous_const.mul continuous_id).mul continuous_abs).add continuous_epBumpSumDeriv

private lemma contDiff_one_epF : ContDiff ℝ 1 epF :=
  contDiff_one_iff_deriv.2 ⟨fun t ↦ (hasDerivAt_epF t).differentiableAt,
    by simpa [show deriv epF = epFDeriv from funext fun t ↦ (hasDerivAt_epF t).deriv] using
      continuous_epFDeriv⟩

private lemma epF_nonneg (t : ℝ) : 0 ≤ epF t := add_nonneg (by positivity) (epBumpSum_nonneg t)
private lemma epF_zero : epF 0 = 0 := by simp [epF, epBumpSum_zero]

private lemma epF_sub_half_sq_ge (t : ℝ) : (-8 / 3 : ℝ) ≤ epF t - (1 / 2 : ℝ) * t ^ 2 := by
  have hfac : (1 / 12 : ℝ) * |t| ^ 3 - (1 / 2 : ℝ) * |t| ^ 2 + 8 / 3 =
      (1 / 12 : ℝ) * (|t| - 4) ^ 2 * (|t| + 2) := by ring
  have hnn : 0 ≤ (1 / 12 : ℝ) * (|t| - 4) ^ 2 * (|t| + 2) := by positivity [abs_nonneg t]
  unfold epF; rw [← sq_abs t]; linarith [epBumpSum_nonneg t]

private lemma epShift_monotone : Monotone (fun t : ℝ ↦ epFDeriv t + (1 / 2 : ℝ) * t) := by
  intro x y hxy
  have h1 : (1 / 4 : ℝ) * x * |x| ≤ (1 / 4 : ℝ) * y * |y| := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx, abs_of_nonneg (hx.trans hxy)]; nlinarith
    · rcases le_total 0 y with hy | hy
      · rw [abs_of_nonpos hx, abs_of_nonneg hy]; nlinarith
      · rw [abs_of_nonpos hx, abs_of_nonpos hy]; nlinarith
  unfold epFDeriv; linarith [epBumpSumDeriv_sub_ge hxy]

private lemma epShift_subgrad (z z' : ℝ) :
    (epF z + (1 / 4 : ℝ) * z ^ 2) + (epFDeriv z + (1 / 2 : ℝ) * z) * (z' - z) ≤
      epF z' + (1 / 4 : ℝ) * z' ^ 2 := by
  let h : ℝ → ℝ := fun t ↦ epF t + (1 / 4 : ℝ) * t ^ 2
  have hh : ∀ t : ℝ, HasDerivAt h (epFDeriv t + (1 / 2 : ℝ) * t) t := fun t ↦
    (hasDerivAt_epF t).add (((hasDerivAt_pow 2 t).const_mul (1 / 4 : ℝ)).congr_deriv (by ring))
  rcases lt_trichotomy z z' with hlt | rfl | hgt
  · obtain ⟨c, hc, heq⟩ := exists_hasDerivAt_eq_slope h (fun t ↦ epFDeriv t + (1 / 2 : ℝ) * t)
      hlt (fun t _ ↦ (hh t).continuousAt.continuousWithinAt) (fun t _ ↦ hh t)
    have hm : epFDeriv z + (1 / 2 : ℝ) * z ≤ (h z' - h z) / (z' - z) := by
      have h1 := epShift_monotone hc.1.le; dsimp only at h1; rwa [heq] at h1
    have hmul := mul_le_mul_of_nonneg_right hm (sub_pos.2 hlt).le
    rw [div_mul_cancel₀ _ (sub_pos.2 hlt).ne'] at hmul; dsimp only [h] at hmul; linarith
  · simp
  · obtain ⟨c, hc, heq⟩ := exists_hasDerivAt_eq_slope h (fun t ↦ epFDeriv t + (1 / 2 : ℝ) * t)
      hgt (fun t _ ↦ (hh t).continuousAt.continuousWithinAt) (fun t _ ↦ hh t)
    have hm : (h z - h z') / (z - z') ≤ epFDeriv z + (1 / 2 : ℝ) * z := by
      have h1 := epShift_monotone hc.2.le; dsimp only at h1; rwa [heq] at h1
    have hmul := mul_le_mul_of_nonneg_right hm (sub_pos.2 hgt).le
    rw [div_mul_cancel₀ _ (sub_pos.2 hgt).ne'] at hmul; dsimp only [h] at hmul; linarith

private lemma epShift_convexOn : ConvexOn ℝ Set.univ (fun t : ℝ ↦ epF t + (1 / 4 : ℝ) * t ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  set m : ℝ := a * x + b * y
  have hcomb := add_le_add (mul_le_mul_of_nonneg_left (epShift_subgrad m x) ha)
    (mul_le_mul_of_nonneg_left (epShift_subgrad m y) hb)
  have hax : a * (x - m) + b * (y - m) = 0 := by
    dsimp only [m]
    calc a * (x - (a * x + b * y)) + b * (y - (a * x + b * y))
        = (1 - (a + b)) * (a * x + b * y) := by ring
      _ = 0 := by rw [hab]; ring
  have hlhs : a * ((epF m + (1 / 4 : ℝ) * m ^ 2) + (epFDeriv m + (1 / 2 : ℝ) * m) * (x - m)) +
      b * ((epF m + (1 / 4 : ℝ) * m ^ 2) + (epFDeriv m + (1 / 2 : ℝ) * m) * (y - m)) =
      epF m + (1 / 4 : ℝ) * m ^ 2 := by
    calc _ = (a + b) * (epF m + (1 / 4 : ℝ) * m ^ 2) +
            (epFDeriv m + (1 / 2 : ℝ) * m) * (a * (x - m) + b * (y - m)) := by ring
      _ = epF m + (1 / 4 : ℝ) * m ^ 2 := by rw [hab, hax]; ring
  simp only [smul_eq_mul]; linarith

private noncomputable def epFin1Iso : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ :=
  { toFun := fun x ↦ x 0
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    invFun := EuclideanSpace.single 0
    left_inv := fun x ↦ by ext i; fin_cases i; simp
    right_inv := fun t ↦ by simp
    norm_map' := fun x ↦ by
      dsimp
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
      rfl }

private lemma epSingle_zero (a : ℝ) : (EuclideanSpace.single (0 : Fin 1) a) 0 = a := by simp
private noncomputable def epf (u : EuclideanSpace ℝ (Fin 1)) : ℝ := (1 / 2 : ℝ) * ‖u‖ ^ 2
private noncomputable def epg (u : EuclideanSpace ℝ (Fin 1)) : EReal :=
  ((epF (u 0) - (1 / 2 : ℝ) * (u 0) ^ 2 : ℝ) : EReal)

private lemma ep_norm_eq (u : EuclideanSpace ℝ (Fin 1)) : ‖u‖ = |u 0| := by
  have h := (epFin1Iso.norm_map u).symm; rwa [Real.norm_eq_abs] at h

private lemma ep_norm_sq (u : EuclideanSpace ℝ (Fin 1)) : ‖u‖ ^ 2 = (u 0) ^ 2 := by
  rw [ep_norm_eq, sq_abs]

private lemma ep_inner_eq (u v : EuclideanSpace ℝ (Fin 1)) : ⟪u, v⟫ = u 0 * v 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial, mul_comm]

private lemma ep_compositeObj_eq (u : EuclideanSpace ℝ (Fin 1)) :
    compositeObj epf epg u = (epF (u 0) : EReal) := by
  rw [compositeObj_apply]; dsimp only [epf, epg]
  rw [ep_norm_sq u, ← EReal.coe_add]; congr 1; ring

private lemma epf_grad (u : EuclideanSpace ℝ (Fin 1)) : gradient epf u = u := by
  have h0 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2 + 0)
      (innerSL ℝ u) u :=
    (hasGradientAt_iff_hasFDerivAt.1 (TauCeti.hasGradientAt_mul_norm_sq_add 1 0 u)).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ by simp)
  exact (hasGradientAt_iff_hasFDerivAt.2
    (h0.congr_of_eventuallyEq (Eventually.of_forall fun v ↦ (add_zero _).symm))).gradient

private lemma epf_hess (u : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ (gradient epf) u = ContinuousLinearMap.id ℝ _ := by
  rw [show gradient epf = fun v ↦ v from funext epf_grad]; exact (hasFDerivAt_id u).fderiv

private lemma ep_isCompositeRegular : IsCompositeRegular Set.univ epf epg 1 0 := by
  let L₁ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := epFin1Iso.toContinuousLinearEquiv
  have hg_cont : Continuous (fun u : EuclideanSpace ℝ (Fin 1) ↦
      epF (u 0) - (1 / 2 : ℝ) * (u 0) ^ 2) :=
    (contDiff_one_epF.continuous.comp L₁.continuous).sub
      ((L₁.continuous.pow 2).const_mul (1 / 2 : ℝ))
  rw [isCompositeRegular_iff]
  refine ⟨isOpen_univ, convex_univ, subset_univ _, zero_lt_one, le_rfl,
    fun u _ ↦ (contDiffAt_const.mul ((contDiffAt_id (𝕜 := ℝ)).norm_sq ℝ)).contDiffWithinAt,
    fun u _ v _ ↦ by rw [epf_grad, epf_grad, one_mul],
    fun u _ v _ ↦ by rw [epf_hess, epf_hess, sub_self, norm_zero, zero_mul],
    ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩,
    (continuous_coe_real_ereal.comp hg_cont).lowerSemicontinuous,
    0, fun u ↦ by rw [ep_compositeObj_eq]; exact EReal.coe_le_coe_iff.2 (epF_nonneg (u 0))⟩

private lemma ep_highOrderProxThreshold : highOrderProxThreshold epg 2 = ⊤ :=
  highOrderProxThreshold_eq_top_of_bddBelow (c := (-8 / 3 : ℝ)) two_pos fun u ↦
    EReal.coe_le_coe_iff.2 (epF_sub_half_sq_ge (u 0))

private lemma ep_isProxRegularObjective : IsProxRegularObjective epg 1 := by
  let L₁ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := epFin1Iso.toContinuousLinearEquiv
  rw [isProxRegularObjective_iff]
  refine ⟨fun x _ ↦ ?_, by rw [ep_highOrderProxThreshold]; exact le_top⟩
  let hE : EuclideanSpace ℝ (Fin 1) → ℝ := fun u ↦ epF (u 0) + (1 / 4 : ℝ) * (u 0) ^ 2
  have hh_prox : IsProxRegularAt (fun u ↦ (hE u : EReal)) x :=
    isProxRegularAt_of_convexOn_continuousOn
      ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ by
        simpa [hE] using epShift_convexOn.2 trivial trivial ha hb hab⟩
      ((contDiff_one_epF.continuous.comp L₁.continuous).add
        ((L₁.continuous.pow 2).const_mul (1 / 4 : ℝ))).continuousOn
  let q : EuclideanSpace ℝ (Fin 1) → ℝ := fun u ↦ (-3 / 4 : ℝ) * ‖u‖ ^ 2
  have hq_lip : TauCeti.HasLipschitzGrad (3 / 2 : ℝ) q (fun u ↦ (-3 / 2 : ℝ) • u) := by
    refine ⟨by norm_num, fun u ↦ ?_, fun u v ↦ ?_⟩
    · have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦
          (-3 / 2 : ℝ) / 2 * ‖y‖ ^ 2 + 0) (innerSL ℝ ((-3 / 2 : ℝ) • u)) u :=
        hasGradientAt_iff_hasFDerivAt.1 (TauCeti.hasGradientAt_mul_norm_sq_add (-3 / 2) 0 u)
      exact h0.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by dsimp only [q]; ring)
    · rw [← smul_sub, norm_smul, Real.norm_of_nonpos (by norm_num)]; norm_num
  have hg_eq : epg = fun u ↦ (hE u : EReal) + (q u : EReal) := by
    funext u; dsimp only [epg, hE, q]; rw [ep_norm_sq u, ← EReal.coe_add]; congr 1; ring
  rw [hg_eq]; exact hh_prox.add_of_hasLipschitzGrad hq_lip

private lemma ep_contDiff_g :
    ContDiff ℝ 1 (fun u : EuclideanSpace ℝ (Fin 1) ↦ epF (u 0) - (1 / 2 : ℝ) * (u 0) ^ 2) := by
  let L₁ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := epFin1Iso.toContinuousLinearEquiv
  exact (contDiff_one_epF.comp L₁.contDiff).sub (contDiff_const.mul (L₁.contDiff.pow 2))

private lemma ep_hasFDerivAt_g (z : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 1) ↦ epF (u 0) - (1 / 2 : ℝ) * (u 0) ^ 2)
      (innerSL ℝ ((epFDeriv (z 0) - z 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) z := by
  let L₁ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := epFin1Iso.toContinuousLinearEquiv
  have hd : HasDerivAt (fun t : ℝ ↦ epF t - (1 / 2 : ℝ) * t ^ 2) (epFDeriv (z 0) - z 0) (z 0) :=
    (hasDerivAt_epF (z 0)).sub
      (((hasDerivAt_pow 2 (z 0)).const_mul (1 / 2 : ℝ)).congr_deriv (by ring))
  refine (hd.hasFDerivAt.comp z L₁.hasFDerivAt).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, ep_inner_eq, PiLp.smul_apply,
    epSingle_zero, smul_eq_mul, mul_one, L₁, epFin1Iso]
  change v 0 * (epFDeriv (z 0) - z 0) = (epFDeriv (z 0) - z 0) * v 0; ring

private lemma ep_hasProxModulusLtAt (xStar : EuclideanSpace ℝ (Fin 1)) :
    HasProxModulusLtAt epf epg 3 xStar := by
  rw [hasProxModulusLtAt_iff]
  refine ⟨1, zero_lt_one, 3 / 2, by norm_num, fun z _ z' _ _ v hv ↦ ?_⟩
  have hv_mem := mem_innerLimitingSubdiff_iff.1 hv.1
  change innerSL ℝ v ∈
    limitingSubdiff (fun u ↦ ((epF (u 0) - (1 / 2 : ℝ) * (u 0) ^ 2 : ℝ) : EReal)) z at hv_mem
  rw [limitingSubdiff_coe_eq_singleton_of_contDiffAt ep_contDiff_g.contDiffAt,
    Set.mem_singleton_iff,
    (ep_hasFDerivAt_g z).fderiv] at hv_mem
  have hv0 : v 0 = epFDeriv (z 0) - z 0 := by
    have h1 := DFunLike.congr_fun hv_mem (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
    simpa [innerSL_apply_apply, ep_inner_eq, epSingle_zero] using h1
  dsimp only [epg]
  rw [EReal.toReal_coe, EReal.coe_le_coe_iff, ep_inner_eq, ep_norm_sq, PiLp.sub_apply, hv0]
  linarith [epShift_subgrad (z 0) (z' 0)]

/-! ### Global Proximal Operators and Generalized Hessian -/

private lemma ep_mem_highOrderProxOp_half_of_eq (u z₀ : EuclideanSpace ℝ (Fin 1))
    (heq : epFDeriv (z₀ 0) + z₀ 0 = 2 * u 0) : z₀ ∈ highOrderProxOp epg 2 (1 / 2) u := by
  have hbot : highOrderProxObj epg 2 (1 / 2) u z₀ ≠ ⊥ := by
    rw [highOrderProxObj_apply]; dsimp only [epg]
    exact EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _, EReal.coe_ne_bot _⟩
  have htop : highOrderProxObj epg 2 (1 / 2) u z₀ ≠ ⊤ := by
    rw [highOrderProxObj_apply]; dsimp only [epg]
    exact EReal.add_ne_top (EReal.coe_ne_top _) (EReal.coe_ne_top _)
  refine mem_highOrderProxOp_of_isMinOn hbot htop (isMinOn_univ_iff.2 fun z ↦ ?_)
  simp only [highOrderProxObj_apply, epg, Real.rpow_two, ep_norm_sq, PiLp.sub_apply,
    ← EReal.coe_add, EReal.coe_le_coe_iff]
  have hid : ((epF (z 0) - (1 / 2 : ℝ) * (z 0) ^ 2) + (u 0 - z 0) ^ 2 / (2 * (1 / 2 : ℝ))) -
      ((epF (z₀ 0) - (1 / 2 : ℝ) * (z₀ 0) ^ 2) + (u 0 - z₀ 0) ^ 2 / (2 * (1 / 2 : ℝ))) =
      ((epF (z 0) + (1 / 4 : ℝ) * (z 0) ^ 2) -
        ((epF (z₀ 0) + (1 / 4 : ℝ) * (z₀ 0) ^ 2) +
          (epFDeriv (z₀ 0) + (1 / 2 : ℝ) * z₀ 0) * (z 0 - z₀ 0))) +
      (1 / 4 : ℝ) * (z 0 - z₀ 0) ^ 2 + (epFDeriv (z₀ 0) + z₀ 0 - 2 * u 0) * (z 0 - z₀ 0) := by
    ring
  rw [heq, sub_self, zero_mul, add_zero] at hid
  linarith [epShift_subgrad (z₀ 0) (z 0), sq_nonneg (z 0 - z₀ 0)]

private noncomputable def epPhi (t : ℝ) : ℝ := (1 / 3 : ℝ) * epFDeriv t + (2 / 3 : ℝ) * t

private lemma epPhi_strictMono_bound {x y : ℝ} (hxy : x ≤ y) :
    (1 / 2 : ℝ) * (y - x) ≤ epPhi y - epPhi x := by
  unfold epPhi; linarith [epShift_monotone hxy]

private lemma ep_proxOp_third_eq_singleton (u z₀ : EuclideanSpace ℝ (Fin 1))
    (heq : epPhi (z₀ 0) = u 0) : highOrderProxOp epg 2 (1 / 3) u = {z₀} := by
  have hmin : ∀ z : EuclideanSpace ℝ (Fin 1),
      ((epF (z₀ 0) - (1 / 2 : ℝ) * (z₀ 0) ^ 2) + (u 0 - z₀ 0) ^ 2 / (2 * (1 / 3 : ℝ))) +
        (3 / 4 : ℝ) * (z 0 - z₀ 0) ^ 2 ≤
      (epF (z 0) - (1 / 2 : ℝ) * (z 0) ^ 2) + (u 0 - z 0) ^ 2 / (2 * (1 / 3 : ℝ)) := fun z ↦ by
    have hid : ((epF (z 0) - (1 / 2 : ℝ) * (z 0) ^ 2) + (u 0 - z 0) ^ 2 / (2 * (1 / 3 : ℝ))) -
        ((epF (z₀ 0) - (1 / 2 : ℝ) * (z₀ 0) ^ 2) + (u 0 - z₀ 0) ^ 2 / (2 * (1 / 3 : ℝ))) =
        ((epF (z 0) + (1 / 4 : ℝ) * (z 0) ^ 2) -
          ((epF (z₀ 0) + (1 / 4 : ℝ) * (z₀ 0) ^ 2) +
            (epFDeriv (z₀ 0) + (1 / 2 : ℝ) * z₀ 0) * (z 0 - z₀ 0))) +
        (3 / 4 : ℝ) * (z 0 - z₀ 0) ^ 2 + 3 * (epPhi (z₀ 0) - u 0) * (z 0 - z₀ 0) := by
      unfold epPhi; ring
    rw [heq, sub_self, mul_zero, zero_mul, add_zero] at hid
    linarith [epShift_subgrad (z₀ 0) (z 0)]
  have hbot : highOrderProxObj epg 2 (1 / 3) u z₀ ≠ ⊥ := by
    rw [highOrderProxObj_apply]; dsimp only [epg]
    exact EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _, EReal.coe_ne_bot _⟩
  have htop : highOrderProxObj epg 2 (1 / 3) u z₀ ≠ ⊤ := by
    rw [highOrderProxObj_apply]; dsimp only [epg]
    exact EReal.add_ne_top (EReal.coe_ne_top _) (EReal.coe_ne_top _)
  have hz₀_mem : z₀ ∈ highOrderProxOp epg 2 (1 / 3) u :=
    mem_highOrderProxOp_of_isMinOn hbot htop (isMinOn_univ_iff.2 fun z ↦ by
      simp only [highOrderProxObj_apply, epg, Real.rpow_two, ep_norm_sq, PiLp.sub_apply,
        ← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith [hmin z, sq_nonneg (z 0 - z₀ 0)])
  ext z; rw [Set.mem_singleton_iff]
  refine ⟨fun hz ↦ ?_, fun hz ↦ hz ▸ hz₀_mem⟩
  have hle := isMinOn_univ_iff.1 (isMinOn_highOrderProxObj_of_mem_highOrderProxOp hz) z₀
  simp only [highOrderProxObj_apply, epg, Real.rpow_two, ep_norm_sq, PiLp.sub_apply,
    ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
  have h0 : z 0 = z₀ 0 := sub_eq_zero.1
    (sq_eq_zero_iff.1 (le_antisymm (by linarith [hmin z]) (sq_nonneg _)))
  ext i; fin_cases i; exact h0

private lemma ep_proxOp_third_single_and_lipschitz :
    (∀ u : EuclideanSpace ℝ (Fin 1),
      highOrderProxOp epg 2 (1 / 3) u = {proxSelection epg (1 / 3) u} ∧
      epPhi (proxSelection epg (1 / 3) u 0) = u 0) ∧
    LipschitzWith 2 (proxSelection epg (1 / 3)) := by
  have hsurj : Function.Surjective epPhi := fun y ↦ by
    have hcont : Continuous epPhi :=
      (continuous_epFDeriv.const_mul (1 / 3 : ℝ)).add (continuous_id.const_mul (2 / 3 : ℝ))
    have h0 : epPhi 0 = 0 := by simp [epPhi, epFDeriv, epBumpSumDeriv]
    let M : ℝ := 2 * |y| + 1
    have hM : 0 < M := by positivity
    have hlo : epPhi (-M) ≤ y := by
      have h := epPhi_strictMono_bound (show -M ≤ 0 by linarith)
      rw [h0, zero_sub] at h; linarith [neg_abs_le y]
    have hhi : y ≤ epPhi M := by
      have h := epPhi_strictMono_bound (show (0 : ℝ) ≤ M by linarith)
      rw [h0, sub_zero] at h; linarith [le_abs_self y]
    obtain ⟨z, _, hz⟩ := intermediate_value_Icc (by linarith : -M ≤ M) hcont.continuousOn ⟨hlo, hhi⟩
    exact ⟨z, hz⟩
  have hsing : ∀ u : EuclideanSpace ℝ (Fin 1),
      highOrderProxOp epg 2 (1 / 3) u = {proxSelection epg (1 / 3) u} ∧
      epPhi (proxSelection epg (1 / 3) u 0) = u 0 := fun u ↦ by
    obtain ⟨t, ht⟩ := hsurj (u 0)
    let z₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 t
    have hEq := ep_proxOp_third_eq_singleton u z₀ (by simpa [z₀] using ht)
    have hsel := proxSelection_eq_of_eq_singleton hEq
    exact ⟨hsel.symm ▸ hEq, by rw [hsel, epSingle_zero, ht]⟩
  refine ⟨hsing, LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm, ep_norm_eq, ep_norm_eq, PiLp.sub_apply, PiLp.sub_apply]
  set t₁ := proxSelection epg (1 / 3) u₁ 0; set t₂ := proxSelection epg (1 / 3) u₂ 0
  have h1 : epPhi t₁ = u₁ 0 := (hsing u₁).2; have h2 : epPhi t₂ = u₂ 0 := (hsing u₂).2
  rcases le_total t₁ t₂ with hle | hle
  · have hb := epPhi_strictMono_bound hle; rw [h1, h2] at hb
    rw [abs_sub_comm t₁ t₂, abs_of_nonneg (sub_nonneg.2 hle)]
    have : u₂ 0 - u₁ 0 ≤ |u₁ 0 - u₂ 0| := by rw [abs_sub_comm]; exact le_abs_self _
    push_cast; linarith
  · have hb := epPhi_strictMono_bound hle; rw [h1, h2] at hb
    rw [abs_of_nonneg (sub_nonneg.2 hle)]
    have : u₁ 0 - u₂ 0 ≤ |u₁ 0 - u₂ 0| := le_abs_self _
    push_cast; linarith

private lemma ep_pgMap_third_locallySingleValuedLipschitz (x : EuclideanSpace ℝ (Fin 1)) :
    IsLocallySingleValuedLipschitzAt (pgMap epf epg (1 / 3)) x := by
  have hprox_loc : IsLocallySingleValuedLipschitzAt (highOrderProxOp epg 2 (1 / 3))
      (x - (1 / 3 : ℝ) • gradient epf x) :=
    isLocallySingleValuedLipschitzAt_iff.2
      ⟨Set.univ, Filter.univ_mem, 2, proxSelection epg (1 / 3),
        fun z _ ↦ (ep_proxOp_third_single_and_lipschitz.1 z).1,
        ep_proxOp_third_single_and_lipschitz.2.lipschitzOnWith⟩
  exact (isLocallySingleValuedLipschitzAt_pgMap_iff_proxOp ep_isCompositeRegular (mem_univ x)
    (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (1 / 3 : ℝ) * 1 < 1)).2 hprox_loc

private lemma ep_fbe_toReal_eq {γ : ℝ} (hγ0 : 0 < γ)
    {u z : EuclideanSpace ℝ (Fin 1)} (hz : z ∈ pgMap epf epg γ u) :
    (forwardBackwardEnvelope epf epg γ u).toReal =
      epF (z 0) + ((1 - γ) / (2 * γ)) * (u 0 - z 0) ^ 2 := by
  have hz_prox : z ∈ highOrderProxOp epg 2 γ (u - γ • gradient epf u) := mem_pgMap_iff.1 hz
  rw [forwardBackwardEnvelope_eq_add_highOrderMoreauEnv epf epg hγ0.ne' u,
    ← EReal.coe_toReal (highOrderMoreauEnv_ne_top_of_mem_highOrderProxOp hz_prox)
      (highOrderMoreauEnv_ne_bot_of_mem_highOrderProxOp hz_prox),
    ← EReal.coe_add, EReal.toReal_coe, toReal_highOrderMoreauEnv_eq_of_mem_highOrderProxOp hz_prox]
  dsimp only [epf, epg]
  rw [EReal.toReal_coe, epf_grad, Real.rpow_two, ep_norm_sq, ep_norm_sq,
    PiLp.sub_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [hγ0.ne']; ring

/-! ### Explicit Iterates, Bump Separation, and Generalized Hessian at `x_k` -/

private noncomputable def epSign (k : ℕ) : ℝ := (-1 : ℝ) ^ k
private lemma epSign_sq (k : ℕ) : (epSign k) ^ 2 = 1 := by
  unfold epSign; rw [← pow_mul, mul_comm, pow_mul]; norm_num
private lemma abs_epSign (k : ℕ) : |epSign k| = 1 := by unfold epSign; simp
private lemma epSign_succ (k : ℕ) : epSign (k + 1) = -epSign k := by
  unfold epSign; rw [pow_succ]; ring

private noncomputable def epXMag (k : ℕ) : ℝ := epCenter k + (epCenter k) ^ 2 / 8
private noncomputable def epYMag (k : ℕ) : ℝ := epXMag k + (epXMag k) ^ 2 / 4
private noncomputable def epQ (k : ℕ) : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 (epSign k * epCenter k)
private noncomputable def epX (k : ℕ) : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 (epSign k * epXMag k)
private noncomputable def epY (k : ℕ) : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 (epSign k * epYMag k)
private noncomputable def epD (k : ℕ) : EuclideanSpace ℝ (Fin 1) := epY (k + 1) - epX k
private noncomputable def epR (k : ℕ) : ℝ := epSign k * ((3 / 8 : ℝ) * (epCenter k) ^ 2)
private noncomputable def epZeta (k : ℕ) : ℝ :=
  (epXMag k + epYMag (k + 1)) / Real.sqrt ((3 / 8 : ℝ) * (epCenter k) ^ 2)
private noncomputable def epH (k : ℕ) :
    EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (2 * (epCenter k - 1) / (3 + epCenter k)) • ContinuousLinearMap.id ℝ _

private lemma epXMag_pos (k : ℕ) : 0 < epXMag k := by unfold epXMag; positivity [epCenter_pos k]
private lemma epYMag_pos (k : ℕ) : 0 < epYMag k := by unfold epYMag; positivity [epXMag_pos k]

private lemma epYMag_le (k : ℕ) : epYMag k ≤ epCenter k + (7 / 16 : ℝ) * (epCenter k) ^ 2 := by
  unfold epYMag epXMag
  have hc0 := epCenter_pos k; have hc1 := epCenter_le k
  have hx_le : epCenter k + (epCenter k) ^ 2 / 8 ≤ (11 / 10 : ℝ) * epCenter k := by nlinarith
  have hx_sq : (epCenter k + (epCenter k) ^ 2 / 8) ^ 2 ≤ (5 / 4 : ℝ) * (epCenter k) ^ 2 := by
    nlinarith
  linarith

private lemma ep_outside_bumps_of_between {a : ℝ} (k : ℕ)
    (hlo : epCenter k + epRadius k < a)
    (hhi : ∀ j : ℕ, j < k → a < epCenter j - epRadius j) :
    ∀ j : ℕ, epRadius j ≤ |a - epCenter j| := fun j ↦ by
  rcases lt_trichotomy j k with hlt | rfl | hgt
  · rw [abs_of_neg (by linarith [hhi j hlt, epRadius_pos j])]; linarith [hhi j hlt]
  · rw [abs_of_pos (by linarith [epRadius_pos j])]; linarith
  · have hgap := epBump_disjoint hgt
    rw [abs_of_pos (by linarith [epRadius_pos j, epRadius_pos k])]; linarith [epRadius_pos k]

private lemma epYMag_lt_prev (k : ℕ) {j : ℕ} (hjk : j < k) :
    epYMag k < epCenter j - epRadius j := by
  have hk1 : 1 ≤ k := by omega
  have hprev : epYMag k < epCenter (k - 1) - epRadius (k - 1) := by
    have hsucc : k - 1 + 1 = k := by omega
    have hdiff := epCenter_sub_succ (k - 1); have hge := epCenter_succ_ge (k - 1)
    rw [hsucc] at hdiff hge
    have hc_k := epCenter_pos k
    have hc_prev : epCenter (k - 1) ≤ 2 * epCenter k := by linarith
    have hc_gt : epCenter k < epCenter (k - 1) := epCenter_strictAnti (by omega)
    have hgap : (epCenter k) ^ 2 < epCenter (k - 1) - epCenter k := by nlinarith
    have hr_prev : epRadius (k - 1) ≤ (1 / 8 : ℝ) * (epCenter k) ^ 2 := by
      unfold epRadius; nlinarith
    nlinarith [epYMag_le k]
  rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hjk) with rfl | hlt
  · exact hprev
  · linarith [epBump_disjoint hlt, epRadius_pos (k - 1)]

private lemma ep_bumps_zero_at_x_and_y (k : ℕ) :
    epBumpSum (epX k 0) = 0 ∧ epBumpSumDeriv (epX k 0) = 0 ∧
    epBumpSum (epY k 0) = 0 ∧ epBumpSumDeriv (epY k 0) = 0 := by
  have hx_abs : |epX k 0| = epXMag k := by
    rw [epX, epSingle_zero, abs_mul, abs_epSign, one_mul, abs_of_pos (epXMag_pos k)]
  have hy_abs : |epY k 0| = epYMag k := by
    rw [epY, epSingle_zero, abs_mul, abs_epSign, one_mul, abs_of_pos (epYMag_pos k)]
  have hx_lo : epCenter k + epRadius k < epXMag k := by
    unfold epXMag epRadius; nlinarith [sq_pos_of_pos (epCenter_pos k)]
  have hy_lo : epCenter k + epRadius k < epYMag k := by
    unfold epYMag; linarith [sq_nonneg (epXMag k)]
  have hx_out : ∀ j : ℕ, epRadius j ≤ |(|epX k 0|) - epCenter j| := by
    rw [hx_abs]
    exact ep_outside_bumps_of_between k hx_lo fun j hj ↦
      (by unfold epYMag; linarith [sq_pos_of_pos (epXMag_pos k)] : epXMag k < epYMag k).trans
        (epYMag_lt_prev k hj)
  have hy_out : ∀ j : ℕ, epRadius j ≤ |(|epY k 0|) - epCenter j| := by
    rw [hy_abs]; exact ep_outside_bumps_of_between k hy_lo fun j hj ↦ epYMag_lt_prev k hj
  exact ⟨(epBumpSum_eq_zero_outside hx_out).1, (epBumpSum_eq_zero_outside hx_out).2,
    (epBumpSum_eq_zero_outside hy_out).1, (epBumpSum_eq_zero_outside hy_out).2⟩

private lemma epFDeriv_at_x (k : ℕ) :
    epFDeriv (epX k 0) = epSign k * ((1 / 4 : ℝ) * (epXMag k) ^ 2) := by
  unfold epFDeriv
  rw [(ep_bumps_zero_at_x_and_y k).2.1, add_zero, epX, epSingle_zero, abs_mul, abs_epSign,
    one_mul, abs_of_pos (epXMag_pos k)]; ring

private lemma epFDeriv_at_q (k : ℕ) :
    epFDeriv (epQ k 0) = epSign k * ((1 / 4 : ℝ) * (epCenter k) ^ 2) := by
  have hq0 : epQ k 0 = epSign k * epCenter k := epSingle_zero _
  have hbd : epBumpSumDeriv (epQ k 0) = 0 := by
    rcases eq_or_eq_neg_of_sq_eq_sq (epSign k) 1 (by rw [epSign_sq, one_pow]) with hs | hs
    · have hq_eq : epQ k 0 = epCenter k := by rw [hq0, hs, one_mul]
      have hact : |epQ k 0 - epCenter k| < epRadius k := by
        rw [hq_eq, sub_self, abs_zero]; exact epRadius_pos k
      rw [epBumpSumDeriv_eq_single_pos (hq_eq ▸ epCenter_pos k) hact]
      unfold epBumpTermDeriv; rw [hq_eq, sub_self, zero_div]; simp [epUnitBumpDeriv]
    · have hq_neg : -epQ k 0 = epCenter k := by rw [hq0, hs]; ring
      have hact : |-epQ k 0 - epCenter k| < epRadius k := by
        rw [hq_neg, sub_self, abs_zero]; exact epRadius_pos k
      rw [epBumpSumDeriv_eq_single_neg (by linarith [epCenter_pos k]) hact]
      unfold epBumpTermDeriv; rw [hq_neg, sub_self, zero_div]; simp [epUnitBumpDeriv]
  unfold epFDeriv
  rw [hbd, add_zero, hq0, abs_mul, abs_epSign, one_mul, abs_of_pos (epCenter_pos k)]; ring

private lemma ep_pgSelection_third_at_x (k : ℕ) :
    pgMap epf epg (1 / 3) (epX k) = {epQ k} ∧
    pgSelection epf epg (1 / 3) (epX k) = epQ k ∧
    pgResidual epf epg (1 / 3) (epX k) = EuclideanSpace.single 0 (epR k) := by
  have hphi : epPhi (epQ k 0) = (epX k - (1 / 3 : ℝ) • gradient epf (epX k)) 0 := by
    unfold epPhi
    rw [epFDeriv_at_q k, epf_grad, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      epQ, epX, epSingle_zero, epSingle_zero]
    unfold epXMag; ring
  have hmap : pgMap epf epg (1 / 3) (epX k) = {epQ k} := by
    rw [pgMap_def]; exact ep_proxOp_third_eq_singleton _ _ hphi
  have hsel : pgSelection epf epg (1 / 3) (epX k) = epQ k := pgSelection_eq_of_eq_singleton hmap
  have hres : pgResidual epf epg (1 / 3) (epX k) = EuclideanSpace.single 0 (epR k) := by
    rw [pgResidual_def, hsel]
    ext i; fin_cases i
    change ((1 / 3 : ℝ)⁻¹ • (epX k - epQ k)) 0 = (EuclideanSpace.single 0 (epR k)) 0
    rw [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, epX, epQ, epSingle_zero, epSingle_zero,
      epSingle_zero]
    unfold epXMag epR; ring
  exact ⟨hmap, hsel, hres⟩

private lemma epPhi_hasStrictDerivAt_at_q (k : ℕ) :
    HasStrictDerivAt epPhi (1 / 2 + (1 / 6 : ℝ) * epCenter k) (epQ k 0) := by
  let s : ℝ := epSign k; let c : ℝ := epCenter k; let δ : ℝ := epRadius k
  let qPoly : ℝ → ℝ := fun t ↦
    (1 / 3 : ℝ) * (s * ((1 / 4 : ℝ) * t ^ 2) -
      (1 / 2 : ℝ) * (t - s * c) * (1 - ((t - s * c) / δ) ^ 2)) + (2 / 3 : ℝ) * t
  have hPhi_local : epPhi =ᶠ[𝓝 (epQ k 0)] qPoly := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds (epQ k 0) (epRadius_pos k)) fun t ht ↦ ?_
    have hdist : |t - s * c| < δ := by
      simpa [Metric.mem_ball, Real.dist_eq, epQ, epSingle_zero, s, c, δ] using ht
    have hδ_lt_c : δ < c := by
      dsimp only [δ, c]; linarith [epRadius_le_half_center k, epCenter_pos k]
    have hδ0 : δ ≠ 0 := (epRadius_pos k).ne'
    rcases eq_or_eq_neg_of_sq_eq_sq s 1 (by rw [epSign_sq, one_pow]) with hs | hs
    · have ht_pos : 0 < t := by rw [hs, one_mul] at hdist; linarith [(abs_lt.1 hdist).1]
      have htc : |t - c| < δ := by simpa [hs] using hdist
      have hbd : epBumpSumDeriv t = -(1 / 2 : ℝ) * (t - c) * (1 - ((t - c) / δ) ^ 2) := by
        rw [epBumpSumDeriv_eq_single_pos ht_pos htc]; unfold epBumpTermDeriv epUnitBumpDeriv
        have h1 : |(t - c) / δ| ≤ 1 := by
          rw [abs_div, abs_of_pos (epRadius_pos k), div_le_one (epRadius_pos k)]; exact htc.le
        rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h]
        change (1 / 2 : ℝ) * δ * (-((t - c) / δ) * (1 - ((t - c) / δ) ^ 2)) = _
        field_simp [hδ0]
      unfold epPhi epFDeriv; dsimp only [qPoly]; rw [hbd, abs_of_pos ht_pos, hs]; ring
    · have ht_neg : t < 0 := by rw [hs] at hdist; linarith [(abs_lt.1 hdist).2]
      have htc : |-t - c| < δ := by
        have : -t - c = -(t - s * c) := by rw [hs]; ring
        rw [this, abs_neg]; exact hdist
      have hbd : epBumpSumDeriv t = -(1 / 2 : ℝ) * (t + c) * (1 - ((t + c) / δ) ^ 2) := by
        rw [epBumpSumDeriv_eq_single_neg ht_neg htc]; unfold epBumpTermDeriv epUnitBumpDeriv
        have h1 : |(-t - c) / δ| ≤ 1 := by
          rw [abs_div, abs_of_pos (epRadius_pos k), div_le_one (epRadius_pos k)]; exact htc.le
        rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h]
        change -((1 / 2 : ℝ) * δ * (-((-t - c) / δ) * (1 - ((-t - c) / δ) ^ 2))) = _
        field_simp [hδ0]; ring
      unfold epPhi epFDeriv; dsimp only [qPoly]; rw [hbd, abs_of_neg ht_neg, hs]; ring
  have hq0 : epQ k 0 = s * c := epSingle_zero _
  have hsub : HasStrictDerivAt (fun t : ℝ ↦ t - s * c) 1 (s * c) :=
    (hasStrictDerivAt_id (s * c)).sub_const (s * c)
  have hd1 : HasStrictDerivAt (fun t : ℝ ↦ s * ((1 / 4 : ℝ) * t ^ 2))
      (s * ((1 / 4 : ℝ) * (2 * (s * c)))) (s * c) :=
    (((hasStrictDerivAt_pow 2 (s * c)).const_mul (1 / 4 : ℝ)).const_mul s).congr_deriv (by ring)
  have hd_v : HasStrictDerivAt (fun t : ℝ ↦ 1 - ((t - s * c) / δ) ^ 2) 0 (s * c) :=
    ((hasStrictDerivAt_const (s * c) (1 : ℝ)).sub ((hsub.div_const δ).pow 2)).congr_deriv (by ring)
  have hd2 : HasStrictDerivAt
      (fun t : ℝ ↦ (1 / 2 : ℝ) * (t - s * c) * (1 - ((t - s * c) / δ) ^ 2)) (1 / 2 : ℝ) (s * c) :=
    ((hsub.const_mul (1 / 2 : ℝ)).mul hd_v).congr_deriv (by ring)
  have hd_q : HasStrictDerivAt qPoly (1 / 2 + (1 / 6 : ℝ) * c) (s * c) := by
    refine (((hd1.sub hd2).const_mul (1 / 3 : ℝ)).add
      ((hasStrictDerivAt_id (s * c)).const_mul (2 / 3 : ℝ))).congr_deriv ?_
    have hsq : s * s = 1 := by simpa [sq] using epSign_sq k
    dsimp only [s, c]
    calc (1 / 3 : ℝ) * (epSign k * ((1 / 4 : ℝ) * (2 * (epSign k * epCenter k))) - 1 / 2) +
          (2 / 3 : ℝ) * 1
        = (1 / 6 : ℝ) * (epSign k * epSign k) * epCenter k + 1 / 2 := by ring
      _ = 1 / 2 + (1 / 6 : ℝ) * epCenter k := by rw [hsq]; ring
  rw [← hq0] at hd_q
  exact hd_q.congr_of_eventuallyEq hPhi_local.symm

private lemma ep_H_mem_fbeGenHessian (k : ℕ) :
    epH k ∈ fbeGenHessian epf epg (1 / 3) (epX k) := by
  let c : ℝ := epCenter k; let α : ℝ := 1 / 2 + (1 / 6 : ℝ) * c
  have hα : 0 < α := by dsimp only [α, c]; positivity [epCenter_pos k]
  let ΦE : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun z ↦ EuclideanSpace.single 0 (epPhi (z 0))
  have hleft : ∀ z : EuclideanSpace ℝ (Fin 1), proxSelection epg (1 / 3) (ΦE z) = z := fun z ↦
    proxSelection_eq_of_eq_singleton (ep_proxOp_third_eq_singleton (ΦE z) z (epSingle_zero _))
  have hΦ_at : ΦE (epQ k) = epX k - (1 / 3 : ℝ) • gradient epf (epX k) := by
    ext i; fin_cases i
    change (ΦE (epQ k)) 0 = (epX k - (1 / 3 : ℝ) • gradient epf (epX k)) 0
    dsimp only [ΦE]; rw [epSingle_zero]; unfold epPhi
    rw [epFDeriv_at_q k, epf_grad, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      epQ, epX, epSingle_zero, epSingle_zero]; unfold epXMag; ring
  let L₁ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := epFin1Iso.toContinuousLinearEquiv
  let e : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    { toFun := fun v ↦ α • v
      map_add' := fun u v ↦ smul_add α u v
      map_smul' := fun r v ↦ smul_comm α r v
      invFun := fun v ↦ α⁻¹ • v
      left_inv := fun v ↦ by simp [hα.ne']
      right_inv := fun v ↦ by simp [hα.ne']
      continuous_toFun := continuous_id.const_smul α
      continuous_invFun := continuous_id.const_smul α⁻¹ }
  have hΦE_strict : HasStrictFDerivAt ΦE (e : _ →L[ℝ] _) (epQ k) := by
    have hcomp1 :=
      (epPhi_hasStrictDerivAt_at_q k).hasStrictFDerivAt.comp (epQ k) L₁.hasStrictFDerivAt
    have hcomp2 :=
      epFin1Iso.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasStrictFDerivAt.comp
        (epQ k) hcomp1
    refine hcomp2.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    ext i; fin_cases i
    change (EuclideanSpace.single (0 : Fin 1) (v 0 * α)) 0 = (α • v) 0
    rw [epSingle_zero, PiLp.smul_apply, smul_eq_mul, mul_comm]
  have hinv_eq : proxSelection epg (1 / 3) =ᶠ[𝓝 (ΦE (epQ k))]
      hΦE_strict.localInverse ΦE e (epQ k) :=
    hΦE_strict.eventually_right_inverse.mono fun u hu ↦ by
      have := congrArg (proxSelection epg (1 / 3)) hu.symm; rwa [hleft] at this
  have hprox_strict : HasStrictFDerivAt (proxSelection epg (1 / 3)) (e.symm : _ →L[ℝ] _)
      (epX k - (1 / 3 : ℝ) • gradient epf (epX k)) :=
    hΦ_at ▸ hΦE_strict.to_localInverse.congr_of_eventuallyEq hinv_eq.symm
  rw [mem_fbeGenHessian_iff]
  refine ⟨(e.symm : _ →L[ℝ] _), ?_, ?_⟩
  · rw [hprox_strict.clarkeJacobian_eq_singleton]; exact Set.mem_singleton _
  · have hQ : hessianShift epf (1 / 3) (epX k) = (2 / 3 : ℝ) • ContinuousLinearMap.id ℝ _ := by
      ext v i
      simp only [hessianShift_apply, epf_hess, ContinuousLinearMap.id_apply, smul_apply,
        PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have he_symm : (e.symm : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) =
        α⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by ext v i; rfl
    rw [hQ, he_symm]
    ext v i
    simp only [epH, smul_apply, ContinuousLinearMap.comp_apply, sub_apply,
      ContinuousLinearMap.id_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    have hc3 : 3 + epCenter k ≠ 0 := by positivity [epCenter_pos k]
    rw [show α = (3 + c) / 6 by dsimp only [α]; ring]
    dsimp only [c]; field_simp [hc3]; ring

/-! ### Step-by-Step Algebraic Bounds for `IsPGSSNRun` -/

private lemma epZeta_mem_Icc (k : ℕ) : epZeta k ∈ Set.Icc (2 : ℝ) 4 := by
  have hc0 := epCenter_pos k; have hc1 := epCenter_le k
  have hsq_eq : Real.sqrt ((3 / 8 : ℝ) * (epCenter k) ^ 2) =
      Real.sqrt (3 / 8 : ℝ) * epCenter k := by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hc0.le]
  have hden_pos : 0 < Real.sqrt (3 / 8 : ℝ) * epCenter k :=
    mul_pos (Real.sqrt_pos.2 (by norm_num)) hc0
  have hsqrt_lt : Real.sqrt (3 / 8 : ℝ) < 3 / 4 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsqrt_gt : (3 / 5 : ℝ) < Real.sqrt (3 / 8 : ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hlo : 2 * (Real.sqrt (3 / 8 : ℝ) * epCenter k) ≤ epXMag k + epYMag (k + 1) := by
    have h1 : epCenter k ≤ epXMag k := by unfold epXMag; linarith [sq_nonneg (epCenter k)]
    have h2 : epCenter (k + 1) ≤ epYMag (k + 1) := by
      unfold epYMag epXMag; nlinarith [epCenter_pos (k + 1)]
    nlinarith [epCenter_succ_ge k]
  have hhi : epXMag k + epYMag (k + 1) ≤ 4 * (Real.sqrt (3 / 8 : ℝ) * epCenter k) := by
    have h1 : epXMag k ≤ (81 / 80 : ℝ) * epCenter k := by unfold epXMag; nlinarith
    have h2 : epYMag (k + 1) ≤ epCenter k := by
      linarith [epYMag_lt_prev (k + 1) (Nat.lt_succ_self k), epRadius_pos k]
    nlinarith
  unfold epZeta; rw [hsq_eq]
  exact ⟨(le_div_iff₀ hden_pos).2 hlo, (div_le_iff₀ hden_pos).2 hhi⟩

private lemma ep_subproblem_concavity (k : ℕ) :
    2 * (epCenter k - 1) / (3 + epCenter k) + ((3 / 8 : ℝ) * (epCenter k) ^ 2) ^ (1 / 4 : ℝ) <
      0 := by
  have hc0 := epCenter_pos k; have hc1 := epCenter_le k
  have hH : 2 * (epCenter k - 1) / (3 + epCenter k) ≤ -(1 / 2 : ℝ) := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hr_rpow : ((3 / 8 : ℝ) * (epCenter k) ^ 2) ^ (1 / 4 : ℝ) < 1 / 2 := by
    have h1 := Real.rpow_lt_rpow (by positivity)
      (by nlinarith : (3 / 8 : ℝ) * (epCenter k) ^ 2 < (1 / 2 : ℝ) ^ 4)
      (by norm_num : (0 : ℝ) < 1 / 4)
    rwa [← Real.rpow_natCast (1 / 2 : ℝ) 4, ← Real.rpow_mul (by norm_num),
      show (4 : ℕ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
  linarith

private lemma ep_lineSearch_margin (k : ℕ) :
    (1 / 12 : ℝ) * (epYMag (k + 1)) ^ 3 ≤
      (1 / 12 : ℝ) * (epCenter k) ^ 3 - (1 / 128 : ℝ) * (epCenter k) ^ 4 := by
  have hc0 := epCenter_pos k; have hdiff := epCenter_sub_succ k
  have hge := epCenter_succ_ge k
  have hle : epCenter (k + 1) ≤ epCenter k := epCenter_antitone (Nat.le_succ k)
  have hy_le := epYMag_le (k + 1); have hy_pos := epYMag_pos (k + 1)
  have hgap : (1 / 3 : ℝ) * (epCenter k) ^ 2 ≤ epCenter k - epYMag (k + 1) := by nlinarith
  have hcub : (epCenter k) ^ 3 - (epYMag (k + 1)) ^ 3 =
      (epCenter k - epYMag (k + 1)) *
        ((epCenter k) ^ 2 + epCenter k * epYMag (k + 1) + (epYMag (k + 1)) ^ 2) := by ring
  have hfac : (epCenter k) ^ 2 ≤
      (epCenter k) ^ 2 + epCenter k * epYMag (k + 1) + (epYMag (k + 1)) ^ 2 := by nlinarith
  have h3 : (1 / 3 : ℝ) * (epCenter k) ^ 4 ≤ (epCenter k) ^ 3 - (epYMag (k + 1)) ^ 3 := by
    rw [hcub]
    have hmul := mul_le_mul hgap hfac (sq_nonneg _) (by linarith [sq_nonneg (epCenter k)])
    linarith
  nlinarith [pow_nonneg hc0.le 4]

private lemma ep_isPGSSNRun :
    IsPGSSNRun Set.univ epf epg (1 / 2) 1 1 1 3 (1 / 4) (1 / 2) 2 4 (1 / 2) 2
      epX epY epD (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 3) (fun _ ↦ 1) epZeta epH
      (fun _ ↦ 0) (fun _ ↦ 0) := by
  rw [isPGSSNRun_iff]
  refine ⟨by rw [isPGSSNConstants_iff]; norm_num, fun k ↦ ?_⟩
  rw [isPGSSNStep_def]
  have hx_pg : epX k ∈ pgMap epf epg (1 / 2) (epY k) := by
    rw [mem_pgMap_iff]
    refine ep_mem_highOrderProxOp_half_of_eq _ _ ?_
    rw [epFDeriv_at_x k, epf_grad, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, epX, epY,
      epSingle_zero, epSingle_zero]; unfold epYMag; ring
  have hstep1_desc : (compositeObj epf epg (epX k)).toReal ≤
      (forwardBackwardEnvelope epf epg (1 / 2) (epY k)).toReal -
        (1 / 2 : ℝ) * ‖epX k - epY k‖ ^ 2 := by
    rw [ep_fbe_toReal_eq (by norm_num) hx_pg, ep_norm_sq, PiLp.sub_apply, ep_compositeObj_eq,
      EReal.toReal_coe]
    norm_num; ring_nf; exact le_rfl
  obtain ⟨_, _, hres_k⟩ := ep_pgSelection_third_at_x k
  have hr_norm : ‖pgResidual epf epg (1 / 3) (epX k)‖ = (3 / 8 : ℝ) * (epCenter k) ^ 2 := by
    rw [hres_k, ep_norm_eq, epSingle_zero]; unfold epR
    rw [abs_mul, abs_epSign, one_mul, abs_of_pos (by positivity [epCenter_pos k])]
  have hrad_eq : epZeta k * ‖pgResidual epf epg (1 / 3) (epX k)‖ ^ (1 / 2 : ℝ) =
      epXMag k + epYMag (k + 1) := by
    rw [hr_norm, ← Real.sqrt_eq_rpow]; unfold epZeta
    exact div_mul_cancel₀ _ (Real.sqrt_pos.2 (by positivity [epCenter_pos k])).ne'
  have hd_coord : epD k 0 = -epSign k * (epXMag k + epYMag (k + 1)) := by
    rw [epD, PiLp.sub_apply, epY, epX, epSingle_zero, epSingle_zero, epSign_succ]; ring
  have hd_norm : ‖epD k‖ = epXMag k + epYMag (k + 1) := by
    rw [ep_norm_eq, hd_coord, abs_mul, abs_neg, abs_epSign, one_mul,
      abs_of_pos (add_pos (epXMag_pos k) (epYMag_pos (k + 1)))]
  refine ⟨mem_univ _, ⟨by norm_num, by norm_num⟩, hx_pg, hstep1_desc, by norm_num,
    ⟨by simpa using ep_pgMap_third_locallySingleValuedLipschitz (epX k), fun j _ ↦ Nat.zero_le j⟩,
    ep_H_mem_fbeGenHessian k, ⟨by norm_num, by norm_num⟩, epZeta_mem_Icc k, ?_, ?_, ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right, hd_norm, hrad_eq]
  · refine isMinOn_iff.2 fun d' hd' ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right, hrad_eq, ep_norm_eq] at hd'
    rw [ssnSubproblemObj_def, ssnSubproblemObj_def]
    have hcoeff : ∀ v : EuclideanSpace ℝ (Fin 1),
        (1 / 2 : ℝ) * ⟪v, (epH k + (‖pgResidual epf epg (1 / 3) (epX k)‖ ^ (1 / 4 : ℝ) * 1) •
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) v⟫ +
          ⟪hessianShift epf (1 / 3) (epX k) (pgResidual epf epg (1 / 3) (epX k)), v⟫ =
        (1 / 2 : ℝ) * (2 * (epCenter k - 1) / (3 + epCenter k) +
            ((3 / 8 : ℝ) * (epCenter k) ^ 2) ^ (1 / 4 : ℝ)) * (v 0) ^ 2 +
          (2 / 3 : ℝ) * epR k * v 0 := fun v ↦ by
      rw [hr_norm, hres_k, ep_inner_eq, ep_inner_eq]
      simp only [epH, hessianShift_apply, epf_hess, add_apply, smul_apply,
        ContinuousLinearMap.id_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
        epSingle_zero, smul_eq_mul]
      ring
    rw [hcoeff (epD k), hcoeff d']
    have ha_neg := ep_subproblem_concavity k
    set R := epXMag k + epYMag (k + 1)
    have hR_pos : 0 < R := add_pos (epXMag_pos k) (epYMag_pos (k + 1))
    have hd_sq : (epD k 0) ^ 2 = R ^ 2 := by rw [hd_coord, mul_pow, neg_sq, epSign_sq, one_mul]
    have hd'_sq : (d' 0) ^ 2 ≤ R ^ 2 := sq_le_sq.2 (by rwa [abs_of_pos hR_pos])
    have hquad_le : (1 / 2 : ℝ) * (2 * (epCenter k - 1) / (3 + epCenter k) +
        ((3 / 8 : ℝ) * (epCenter k) ^ 2) ^ (1 / 4 : ℝ)) * (epD k 0) ^ 2 ≤
        (1 / 2 : ℝ) * (2 * (epCenter k - 1) / (3 + epCenter k) +
          ((3 / 8 : ℝ) * (epCenter k) ^ 2) ^ (1 / 4 : ℝ)) * (d' 0) ^ 2 := by rw [hd_sq]; nlinarith
    have hlin_le : (2 / 3 : ℝ) * epR k * epD k 0 ≤ (2 / 3 : ℝ) * epR k * d' 0 := by
      have hL : epR k * epD k 0 = -((3 / 8 : ℝ) * (epCenter k) ^ 2 * R) := by
        rw [hd_coord]; unfold epR
        have hsq : epSign k * epSign k = 1 := by simpa [sq] using epSign_sq k
        calc epSign k * ((3 / 8 : ℝ) * (epCenter k) ^ 2) * (-epSign k * R)
            = -((epSign k * epSign k) * ((3 / 8 : ℝ) * (epCenter k) ^ 2 * R)) := by ring
          _ = -((3 / 8 : ℝ) * (epCenter k) ^ 2 * R) := by rw [hsq, one_mul]
      have hR_bd : -((3 / 8 : ℝ) * (epCenter k) ^ 2 * R) ≤ epR k * d' 0 := by
        have habs : |epR k * d' 0| ≤ (3 / 8 : ℝ) * (epCenter k) ^ 2 * R := by
          rw [abs_mul, show |epR k| = (3 / 8 : ℝ) * (epCenter k) ^ 2 by
            unfold epR; rw [abs_mul, abs_epSign, one_mul,
              abs_of_pos (by positivity [epCenter_pos k])]]
          exact mul_le_mul_of_nonneg_left hd' (by positivity)
        exact (abs_le.1 habs).1
      linarith
    linarith
  · refine ⟨isSSNLineSearchAccepted_iff.2 ⟨mem_univ _, ?_⟩, fun j _ ↦ Nat.zero_le j⟩
    rw [ssnTrialPoint_zero, show epX k + epD k = epY (k + 1) by simp [epD]]
    have hle_y : (forwardBackwardEnvelope epf epg (1 / 3) (epY (k + 1))).toReal ≤
        (compositeObj epf epg (epY (k + 1))).toReal :=
      toReal_forwardBackwardEnvelope_le_compositeObj epf
        (isCompositeRegular_iff.1 ep_isCompositeRegular).2.2.2.2.2.2.2.2.1
        (by norm_num : (0 : ℝ) < 1 / 3)
        (by rw [ep_highOrderProxThreshold]; exact ENNReal.ofReal_lt_top)
        (mem_effDom_iff.2 (EReal.coe_ne_top _))
    have hcomp_y :
        (compositeObj epf epg (epY (k + 1))).toReal = (1 / 12 : ℝ) * (epYMag (k + 1)) ^ 3 := by
      rw [ep_compositeObj_eq, EReal.toReal_coe]; unfold epF
      rw [(ep_bumps_zero_at_x_and_y (k + 1)).2.2.1, add_zero, epY, epSingle_zero, abs_mul,
        abs_epSign, one_mul, abs_of_pos (epYMag_pos (k + 1))]
    have hq_mem : epQ k ∈ pgMap epf epg (1 / 3) (epX k) := by
      rw [(ep_pgSelection_third_at_x k).1]; exact Set.mem_singleton _
    have hfbe_x : (1 / 12 : ℝ) * (epCenter k) ^ 3 ≤
        (forwardBackwardEnvelope epf epg (1 / 3) (epX k)).toReal := by
      rw [ep_fbe_toReal_eq (by norm_num) hq_mem]; unfold epF
      rw [epQ, epSingle_zero, abs_mul, abs_epSign, one_mul, abs_of_pos (epCenter_pos k)]
      nlinarith [epBumpSum_nonneg (epSign k * epCenter k),
        sq_nonneg (epX k 0 - epSign k * epCenter k)]
    rw [hr_norm,
      show ((1 / 3 : ℝ) - (1 / 3 : ℝ) ^ 2 * 1) / 4 * ((3 / 8 : ℝ) * (epCenter k) ^ 2) ^ 2 =
        (1 / 128 : ℝ) * (epCenter k) ^ 4 by ring]
    linarith [ep_lineSearch_margin k]
  · simp [ssnTrialPoint_zero, epD]

/-! ### Global KL Property at `θ = 2 / 3` and Non-Summability of Increments -/

private lemma ep_hasSubdiffLojasiewiczAt_all (z : EuclideanSpace ℝ (Fin 1)) :
    HasSubdiffLojasiewiczAt (compositeObj epf epg) z (1 / (2 - (1 / 2 : ℝ))) := by
  rw [show (1 / (2 - (1 / 2 : ℝ))) = (2 / 3 : ℝ) by norm_num]
  have hcomp_eq : compositeObj epf epg = fun u : EuclideanSpace ℝ (Fin 1) ↦ (epF (u 0) : EReal) :=
    funext ep_compositeObj_eq
  let L₁ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := epFin1Iso.toContinuousLinearEquiv
  have hF_c1 : ContDiff ℝ 1 (fun u : EuclideanSpace ℝ (Fin 1) ↦ epF (u 0)) :=
    contDiff_one_epF.comp L₁.contDiff
  have hfd_F : ∀ u : EuclideanSpace ℝ (Fin 1),
      HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 1) ↦ epF (w 0)) (epFDeriv (u 0) • L₁) u := by
    intro u
    have hcomp : HasFDerivAt (epF ∘ L₁)
        ((ContinuousLinearMap.toSpanSingleton ℝ (epFDeriv (u 0))).comp L₁) u :=
      (hasDerivAt_epF (u 0)).hasFDerivAt.comp u L₁.hasFDerivAt
    refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    change L₁ v * epFDeriv (u 0) = epFDeriv (u 0) * L₁ v; ring
  have hFDeriv_lb : ∀ t : ℝ, (3 / 16 : ℝ) * t ^ 2 ≤ |epFDeriv t| := fun t ↦ by
    have hb := abs_epBumpSumDeriv_le_sq t
    have h1 : |((1 / 4 : ℝ) * t * |t|)| = (1 / 4 : ℝ) * t ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), abs_abs, mul_assoc,
        ← sq, sq_abs]
    have htri := abs_sub_abs_le_abs_sub ((1 / 4 : ℝ) * t * |t|) (-epBumpSumDeriv t)
    rw [sub_neg_eq_add, abs_neg, h1] at htri; unfold epFDeriv; linarith
  rw [hcomp_eq]
  by_cases hz0 : z = 0
  · subst hz0
    rw [hasSubdiffLojasiewiczAt_iff_exists_rpow_le_norm]
    refine ⟨⟨by norm_num, by norm_num⟩, EReal.coe_ne_bot _, EReal.coe_ne_top _,
      Metric.ball 0 1, Metric.ball_mem_nhds 0 zero_lt_one, 1, zero_lt_one, 1 / 2, by norm_num,
      fun y hy _ _ _ ξ hξ ↦ ?_⟩
    rw [limitingSubdiff_coe_eq_singleton_of_contDiffAt hF_c1.contDiffAt, Set.mem_singleton_iff,
      (hfd_F y).fderiv] at hξ
    have hξ_norm : ‖ξ‖ = |epFDeriv (y 0)| := by
      have hL1_norm : ‖L₁‖ = 1 :=
        le_antisymm
          (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
            rw [one_mul]; exact (epFin1Iso.norm_map v).le)
          (by
            have h1 := L₁.le_opNorm (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
            have hne : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 := by
              rw [ep_norm_eq, epSingle_zero]; norm_num
            have hval : ‖L₁ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))‖ = 1 := by
              change ‖(EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0‖ = 1
              rw [epSingle_zero]; norm_num
            rw [hne, hval, mul_one] at h1; exact h1)
      rw [hξ, norm_smul, Real.norm_eq_abs, hL1_norm, mul_one]
    have hy1 : |y 0| < 1 := by simpa [Metric.mem_ball, dist_zero_right, ep_norm_eq] using hy
    have hFy_ub : epF (y 0) ≤ (1 / 10 : ℝ) * |y 0| ^ 3 := by
      unfold epF
      have h4 : (y 0) ^ 4 ≤ |y 0| ^ 3 := by
        have hsq : (y 0) ^ 4 = |y 0| ^ 4 := by
          rw [show (y 0) ^ 4 = ((y 0) ^ 2) ^ 2 by ring, ← sq_abs (y 0)]; ring
        have h3 : 0 ≤ |y 0| ^ 3 := by positivity
        rw [hsq, show |y 0| ^ 4 = |y 0| * |y 0| ^ 3 by ring]; nlinarith
      linarith [epBumpSum_le_quartic (y 0), pow_nonneg (abs_nonneg (y 0)) 3]
    have hFy_nn : 0 ≤ epF (y 0) := epF_nonneg (y 0)
    have hcub : (epF (y 0)) ^ 2 ≤ (2 * |epFDeriv (y 0)|) ^ 3 := by
      have h1 := pow_le_pow_left₀ hFy_nn hFy_ub 2
      have h2 := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 2 * ((3 / 16 : ℝ) * (y 0) ^ 2))
        (by linarith [hFDeriv_lb (y 0)] : 2 * ((3 / 16 : ℝ) * (y 0) ^ 2) ≤ 2 * |epFDeriv (y 0)|) 3
      have h3 : ((1 / 10 : ℝ) * |y 0| ^ 3) ^ 2 = (1 / 100 : ℝ) * (y 0) ^ 6 := by
        rw [mul_pow, show (|y 0| ^ 3) ^ 2 = (|y 0| ^ 2) ^ 3 by ring, sq_abs]; ring
      have h4 : (2 * ((3 / 16 : ℝ) * (y 0) ^ 2)) ^ 3 = (27 / 512 : ℝ) * (y 0) ^ 6 := by ring
      rw [h3] at h1; rw [h4] at h2; nlinarith [pow_nonneg (sq_nonneg (y 0)) 3]
    have hrpow : (epF (y 0)) ^ (2 / 3 : ℝ) ≤ 2 * |epFDeriv (y 0)| := by
      have h1 := Real.rpow_le_rpow (sq_nonneg _) hcub (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rwa [← Real.rpow_natCast (epF (y 0)) 2, ← Real.rpow_mul hFy_nn,
        show (2 : ℕ) * (1 / 3 : ℝ) = 2 / 3 by norm_num,
        ← Real.rpow_natCast (2 * |epFDeriv (y 0)|) 3, ← Real.rpow_mul (by positivity),
        show (3 : ℕ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
    simp only [EReal.toReal_coe, PiLp.zero_apply, epF_zero, sub_zero, hξ_norm]; linarith
  · refine hasSubdiffLojasiewiczAt_of_zero_notMem_limitingSubdiff
      (EReal.coe_ne_bot _) (EReal.coe_ne_top _) ?_ ⟨by norm_num, by norm_num⟩
    rw [limitingSubdiff_coe_eq_singleton_of_contDiffAt hF_c1.contDiffAt, Set.mem_singleton_iff,
      (hfd_F z).fderiv]
    intro h0
    have hz0_ne : z 0 ≠ 0 := fun h ↦ hz0 (by ext i; fin_cases i; exact h)
    have hval := DFunLike.congr_fun h0 (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
    have hL1 : L₁ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) = 1 := epSingle_zero 1
    simp only [zero_apply, smul_apply, smul_eq_mul, hL1, mul_one] at hval
    have hpos : 0 < (3 / 16 : ℝ) * (z 0) ^ 2 := by positivity [sq_pos_of_ne_zero hz0_ne]
    have hlb := hFDeriv_lb (z 0); rw [hval.symm, abs_zero] at hlb; linarith

private lemma ep_not_summable_center : ¬ Summable epCenter := by
  intro hsum
  have h1 : Summable (fun k : ℕ ↦ ((k + 10 : ℕ) : ℝ)⁻¹) :=
    hsum.congr fun k ↦ by unfold epCenter; push_cast; rw [one_div]
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff 10).1 h1)

/-- Genuine `ℝ¹` `PGSSN` counterexample showing that Theorem 4.1
fails at the right endpoint `θ = 1 / (2 - ϱ)` without eventual positive semidefiniteness of
`H_k`: with `f(u) = (1 / 2) ‖u‖²`, `F(u) = (1 / 12) |u₀|³ + B(u₀)`, and `ϱ = 1 / 2` (`θ = 2 / 3`),
all standing regularity, prox-regularity, cluster-modulus, boundedness, and global KL assumptions
hold (with `m k = 0` and `l k = 0` for all `k`), yet neither `‖x (k + 1) - x k‖` nor
`‖y (k + 1) - y k‖` is summable. -/
theorem counterexample_thm_gconvergence_endpoint :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ) (g : EuclideanSpace ℝ (Fin 1) → EReal)
      (x y d : ℕ → EuclideanSpace ℝ (Fin 1)) (γ γTilde σ ς : ℕ → ℝ)
      (H : ℕ → EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) (m l : ℕ → ℕ),
      IsCompositeRegular Set.univ f g 1 0 ∧
      IsProxRegularObjective g 1 ∧
      IsPGSSNRun Set.univ f g (1 / 2) 1 1 1 3 (1 / 4) (1 / 2) 2 4 (1 / 2) 2
        x y d γ γTilde σ ς H m l ∧
      Bornology.IsBounded (Set.range x) ∧
      IsClusterProxModulusBounded f g 3 x ∧
      (∀ z : EuclideanSpace ℝ (Fin 1),
        HasSubdiffLojasiewiczAt (compositeObj f g) z (1 / (2 - (1 / 2 : ℝ)))) ∧
      (∀ xStar ∈ seqClusterSet x,
        HasSubdiffLojasiewiczAt (compositeObj f g) xStar (1 / (2 - (1 / 2 : ℝ)))) ∧
      (∀ k : ℕ, m k = 0 ∧ l k = 0) ∧
      ¬ Summable (fun k ↦ ‖x (k + 1) - x k‖) ∧
      ¬ Summable (fun k ↦ ‖y (k + 1) - y k‖) := by
  refine ⟨epf, epg, epX, epY, epD, fun _ ↦ 1 / 2, fun _ ↦ 1 / 3, fun _ ↦ 1, epZeta, epH,
    fun _ ↦ 0, fun _ ↦ 0, ep_isCompositeRegular, ep_isProxRegularObjective, ep_isPGSSNRun,
    ?_, isClusterProxModulusBounded_iff.2 fun xStar _ ↦ ep_hasProxModulusLtAt xStar,
    ep_hasSubdiffLojasiewiczAt_all, fun xStar _ ↦ ep_hasSubdiffLojasiewiczAt_all xStar,
    fun _ ↦ ⟨rfl, rfl⟩, ?_, ?_⟩
  · refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨1, ?_⟩
    rintro _ ⟨k, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, ep_norm_eq, epX, epSingle_zero, abs_mul,
      abs_epSign, one_mul, abs_of_pos (epXMag_pos k)]
    unfold epXMag; nlinarith [epCenter_le k, epCenter_pos k]
  · intro hsum
    refine ep_not_summable_center (Summable.of_nonneg_of_le (fun k ↦ (epCenter_pos k).le)
      (fun k ↦ ?_) hsum)
    rw [ep_norm_eq, PiLp.sub_apply, epX, epX, epSingle_zero, epSingle_zero, epSign_succ,
      show -epSign k * epXMag (k + 1) - epSign k * epXMag k =
        -epSign k * (epXMag (k + 1) + epXMag k) by ring,
      abs_mul, abs_neg, abs_epSign, one_mul,
      abs_of_pos (add_pos (epXMag_pos (k + 1)) (epXMag_pos k))]
    unfold epXMag; nlinarith [epCenter_pos k, epCenter_pos (k + 1)]
  · intro hsum
    refine ep_not_summable_center (Summable.of_nonneg_of_le (fun k ↦ (epCenter_pos k).le)
      (fun k ↦ ?_) hsum)
    rw [ep_norm_eq, PiLp.sub_apply, epY, epY, epSingle_zero, epSingle_zero, epSign_succ,
      show -epSign k * epYMag (k + 1) - epSign k * epYMag k =
        -epSign k * (epYMag (k + 1) + epYMag k) by ring,
      abs_mul, abs_neg, abs_epSign, one_mul,
      abs_of_pos (add_pos (epYMag_pos (k + 1)) (epYMag_pos k))]
    unfold epYMag epXMag; nlinarith [epCenter_pos k, epCenter_pos (k + 1)]

end EndpointCounterexample

end Papers.arxiv_2509_05765
