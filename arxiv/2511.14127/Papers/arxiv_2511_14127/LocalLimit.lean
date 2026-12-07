module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel M. Kane, Anthony Ostuni, Kewen Wu,
   "Symmetric Distributions from Shallow Circuits", arXiv:2511.14127,
   https://arxiv.org/abs/2511.14127. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_14127.Prelim

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.Product
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Int.GCD
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2511_14127.Defs

/-!
# Local Limit Density Comparison (Section 3.3)

This module proves Lemma 3.6 (`lem:comp_llt`, `[kane2024locally2, Thm. A.1]`) and its boundary
witnesses unconditionally under standard Lean axioms.

## Main results

- `comp_llt_general`: Lemma 3.6 (`lem:comp_llt`) for `t ≥ 2` and arbitrary integer step `Δ`.
- `comp_llt_even`: the even-`Δ` refinement of Lemma 3.6 (`lem:comp_llt`) for `t ≥ 3`.
- `comp_llt_t1_false`, `comp_llt_t2_even_false`: witnesses for `## Formalization Notes` showing
  that the literal boundary cases `t = 1` and `t = 2` (even `Δ`) are vacuous.
-/

open scoped BigOperators NNReal ENNReal
open Cslib Cslib.BitString Cslib.Probability.PMF

namespace Papers.arxiv_2511_14127

public section

/-! ### Auxiliary Fourier and trigonometric bounds for Lemma 3.6 (`lem:comp_llt`) -/

/-- Maximum probability mass placed on a residue class modulo `s` (`p_{s, i}` in Lemma 3.6). -/
@[expose] noncomputable def maxModProb {t : ℕ} (q : PMF (Fin (t + 1))) (s : ℕ) : ℝ :=
  if h : 1 ≤ s then
    Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩
      (fun r : Fin s => (q.toOuterMeasure {u : Fin (t + 1) | u.1 % s = r.1}).toReal)
  else 1

private theorem maxModProb_nonneg {t : ℕ} (q : PMF (Fin (t + 1))) (s : ℕ) :
    0 ≤ maxModProb q s := by
  unfold maxModProb
  split_ifs with h
  · exact le_trans ENNReal.toReal_nonneg
      (Finset.le_sup' (fun r : Fin s =>
        (q.toOuterMeasure {u : Fin (t + 1) | u.1 % s = r.1}).toReal) (Finset.mem_univ ⟨0, h⟩))
  · norm_num

private theorem abs_sin_eq_abs_sin_abs (x : ℝ) : |Real.sin x| = |Real.sin (|x|)| := by
  rcases le_or_gt 0 x with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h, Real.sin_neg, abs_neg]

private theorem intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    ∫ θ in a..b, ∑ i ∈ s, f i θ = ∑ i ∈ s, ∫ θ in a..b, f i θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    have hsum : IntervalIntegrable (fun θ => ∑ j ∈ s, f j θ) MeasureTheory.volume a b := by
      convert IntervalIntegrable.sum s (fun j hj => hf j (Finset.mem_insert_of_mem hj)) using 1
      ext θ; simp
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s)) hsum,
      ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]

private lemma fin_pmf_sum_toReal_eq_one {t : ℕ} (q : PMF (Fin (t + 1))) :
    ∑ u : Fin (t + 1), (q u).toReal = 1 := by
  have h2 := congrArg ENNReal.toReal (by simpa [tsum_fintype] using _root_.PMF.tsum_coe q)
  rwa [ENNReal.toReal_sum (fun _ _ => _root_.PMF.apply_ne_top _ _), ENNReal.toReal_one] at h2

theorem maxModProb_le_iff {t s : ℕ} (hs : 1 ≤ s) (q : PMF (Fin (t + 1))) (c : ℝ) :
    maxModProb q s ≤ c ↔
      ∀ r : Fin s, (q.toOuterMeasure {u : Fin (t + 1) | u.1 % s = r.1}).toReal ≤ c := by
  simp only [maxModProb, hs, ↓reduceDIte]
  exact ⟨fun h r => le_trans (Finset.le_sup' (f := fun r : Fin s =>
    (q.toOuterMeasure {u : Fin (t + 1) | u.1 % s = r.1}).toReal) (Finset.mem_univ r)) h,
    fun h => Finset.sup'_le _ _ fun r _ => h r⟩

theorem maxModProb_lt_iff {t s : ℕ} (hs : 1 ≤ s) (q : PMF (Fin (t + 1))) (c : ℝ) :
    maxModProb q s < c ↔
      ∀ r : Fin s, (q.toOuterMeasure {u : Fin (t + 1) | u.1 % s = r.1}).toReal < c := by
  simp only [maxModProb, hs, ↓reduceDIte]
  exact ⟨fun h r => lt_of_le_of_lt (Finset.le_sup' (f := fun r : Fin s =>
    (q.toOuterMeasure {u : Fin (t + 1) | u.1 % s = r.1}).toReal) (Finset.mem_univ r)) h,
    fun h => (Finset.sup'_lt_iff _).mpr fun r _ => h r⟩

theorem le_maxModProb {t s : ℕ} (hs : 1 ≤ s) (q : PMF (Fin (t + 1))) (r : Fin s) :
    (q.toOuterMeasure {u : Fin (t + 1) | u.1 % s = r.1}).toReal ≤ maxModProb q s :=
  (maxModProb_le_iff hs q (maxModProb q s)).mp le_rfl r

theorem maxModProb_le_one {t : ℕ} (q : PMF (Fin (t + 1))) (s : ℕ) : maxModProb q s ≤ 1 := by
  by_cases hs : 1 ≤ s
  · refine (maxModProb_le_iff hs q 1).mpr fun r => ?_
    rw [toOuterMeasure_apply_toReal, ← fin_pmf_sum_toReal_eq_one q]
    exact Finset.sum_le_sum fun u _ => by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
  · simp [maxModProb, hs]

/-- Probability that two independent draws from `q` differ modulo `s` is at least
`1 - maxModProb q s`. -/
private theorem sum_mod_ne_ge_one_sub_maxModProb {t s : ℕ} (hs : 1 ≤ s)
    (q : PMF (Fin (t + 1))) :
    1 - maxModProb q s ≤
      ∑ u : Fin (t + 1), ∑ v : Fin (t + 1),
        if u.1 % s ≠ v.1 % s then (q u).toReal * (q v).toReal else 0 := by
  classical
  have hsum1 : ∑ u : Fin (t + 1), (q u).toReal = 1 := fin_pmf_sum_toReal_eq_one q
  let pr : Fin s → ℝ := fun r => (q.toOuterMeasure {u : Fin (t + 1) | u.1 % s = r.1}).toReal
  have hpr_eq : ∀ r : Fin s, pr r =
      ∑ u ∈ Finset.univ.filter (fun u : Fin (t + 1) => u.1 % s = r.1), (q u).toReal := by
    intro r
    rw [Finset.sum_filter]
    change (q.toOuterMeasure {u : Fin (t + 1) | u.1 % s = r.1}).toReal = _
    rw [toOuterMeasure_apply_toReal]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    split_ifs with h1 h2 h3
    · rfl
    · exact absurd h1 h2
    · exact absurd h3 h1
    · rfl
  have hpr_sum : ∑ r : Fin s, pr r = 1 := by
    simp_rw [hpr_eq]
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Fin (t + 1))))
      (t := (Finset.univ : Finset (Fin s)))
      (g := fun u : Fin (t + 1) => (⟨u.1 % s, Nat.mod_lt u.1 hs⟩ : Fin s))
      (fun _ _ => Finset.mem_univ _) (fun u => (q u).toReal)
    rw [← hsum1, ← hfib]
    refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr ?_ (fun _ _ => rfl))
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
  have hpr_le : ∀ r : Fin s, pr r ≤ maxModProb q s := fun r => le_maxModProb hs q r
  have hcoll : (∑ u : Fin (t + 1), ∑ v : Fin (t + 1),
        if u.1 % s = v.1 % s then (q u).toReal * (q v).toReal else 0) =
      ∑ r : Fin s, pr r ^ 2 := by
    have h1 : ∀ u : Fin (t + 1),
        (∑ v : Fin (t + 1), if u.1 % s = v.1 % s then (q u).toReal * (q v).toReal else 0) =
        (q u).toReal * pr ⟨u.1 % s, Nat.mod_lt u.1 hs⟩ := by
      intro u
      rw [hpr_eq, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      by_cases h : u.1 % s = v.1 % s
      · simp [h]
      · simp [h, Ne.symm h]
    simp_rw [h1]
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun u : Fin (t + 1) => (⟨u.1 % s, Nat.mod_lt u.1 hs⟩ : Fin s))
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    have hconst : ∀ u ∈ Finset.univ.filter (fun u : Fin (t + 1) =>
        (⟨u.1 % s, Nat.mod_lt u.1 hs⟩ : Fin s) = r),
        (q u).toReal * pr ⟨u.1 % s, Nat.mod_lt u.1 hs⟩ = (q u).toReal * pr r := fun u hu => by
      rw [(Finset.mem_filter.mp hu).2]
    rw [Finset.sum_congr rfl hconst, ← Finset.sum_mul, sq, hpr_eq]
    congr 1
  have hcoll_le : ∑ r : Fin s, pr r ^ 2 ≤ maxModProb q s := by
    calc
      ∑ r : Fin s, pr r ^ 2
          ≤ ∑ r : Fin s, maxModProb q s * pr r := by
            refine Finset.sum_le_sum (fun r _ => ?_)
            rw [sq]
            exact mul_le_mul_of_nonneg_right (hpr_le r) ENNReal.toReal_nonneg
      _ = maxModProb q s * ∑ r : Fin s, pr r := by rw [← Finset.mul_sum]
      _ = maxModProb q s := by rw [hpr_sum, mul_one]
  have htot : (∑ u : Fin (t + 1), ∑ v : Fin (t + 1),
        if u.1 % s = v.1 % s then (q u).toReal * (q v).toReal else 0) +
      (∑ u : Fin (t + 1), ∑ v : Fin (t + 1),
        if u.1 % s ≠ v.1 % s then (q u).toReal * (q v).toReal else 0) = 1 := by
    rw [← Finset.sum_add_distrib]
    have hinner : ∀ u : Fin (t + 1),
        (∑ v : Fin (t + 1), if u.1 % s = v.1 % s then (q u).toReal * (q v).toReal else 0) +
        (∑ v : Fin (t + 1), if u.1 % s ≠ v.1 % s then (q u).toReal * (q v).toReal else 0) =
        (q u).toReal := by
      intro u
      rw [← Finset.sum_add_distrib]
      have hpt : ∀ v : Fin (t + 1),
          (if u.1 % s = v.1 % s then (q u).toReal * (q v).toReal else 0) +
          (if u.1 % s ≠ v.1 % s then (q u).toReal * (q v).toReal else 0) =
          (q u).toReal * (q v).toReal := fun v => by by_cases h : u.1 % s = v.1 % s <;> simp [h]
      simp_rw [hpt, ← Finset.mul_sum, hsum1, mul_one]
    simp_rw [hinner, hsum1]
  linarith

/-- Characteristic function of a distribution `q` on `Fin (t + 1)`. -/
private noncomputable def charFun {t : ℕ} (q : PMF (Fin (t + 1))) (θ : ℝ) : ℂ :=
  ∑ u : Fin (t + 1), ((q u).toReal : ℂ) * Complex.exp (((u.1 : ℝ) * θ : ℝ) * Complex.I)

/-- Pairwise-difference exponential upper bound on `‖charFun q θ‖`:
`‖E[e^{i θ X}]‖ ≤ exp (-E[sin^2(θ (X - X') / 2)])`. -/
private theorem norm_charFun_le_exp {t : ℕ} (q : PMF (Fin (t + 1))) (θ : ℝ) :
    ‖charFun q θ‖ ≤ Real.exp (-(∑ u : Fin (t + 1), ∑ v : Fin (t + 1),
      (q u).toReal * (q v).toReal *
        Real.sin ((((u.1 : ℤ) - (v.1 : ℤ) : ℤ) : ℝ) * θ / 2) ^ 2)) := by
  have hsum1 : ∑ u : Fin (t + 1), (q u).toReal = 1 := fin_pmf_sum_toReal_eq_one q
  have hre : (charFun q θ).re = ∑ u : Fin (t + 1), (q u).toReal * Real.cos ((u.1 : ℝ) * θ) := by
    simp only [charFun, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]
  have him : (charFun q θ).im = ∑ u : Fin (t + 1), (q u).toReal * Real.sin ((u.1 : ℝ) * θ) := by
    simp only [charFun, Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_im, zero_mul, add_zero]
  have hsq : ‖charFun q θ‖ ^ 2 =
      1 - 2 * ∑ u : Fin (t + 1), ∑ v : Fin (t + 1),
        (q u).toReal * (q v).toReal *
          Real.sin ((((u.1 : ℤ) - (v.1 : ℤ) : ℤ) : ℝ) * θ / 2) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him, ← sq, ← sq]
    have hmul : (∑ u : Fin (t + 1), (q u).toReal * Real.cos ((u.1 : ℝ) * θ)) ^ 2 +
        (∑ u : Fin (t + 1), (q u).toReal * Real.sin ((u.1 : ℝ) * θ)) ^ 2 =
        ∑ u : Fin (t + 1), ∑ v : Fin (t + 1),
          (q u).toReal * (q v).toReal *
            Real.cos ((((u.1 : ℤ) - (v.1 : ℤ) : ℤ) : ℝ) * θ) := by
      simp_rw [sq, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => ?_))
      have harg : (((u.1 : ℤ) - (v.1 : ℤ) : ℤ) : ℝ) * θ = (u.1 : ℝ) * θ - (v.1 : ℝ) * θ := by
        push_cast; ring
      rw [harg, Real.cos_sub]
      ring
    rw [hmul]
    have hcos : ∀ u v : Fin (t + 1),
        Real.cos ((((u.1 : ℤ) - (v.1 : ℤ) : ℤ) : ℝ) * θ) =
        1 - 2 * Real.sin ((((u.1 : ℤ) - (v.1 : ℤ) : ℤ) : ℝ) * θ / 2) ^ 2 := by
      intro u v
      have h2 := Real.cos_two_mul' ((((u.1 : ℤ) - (v.1 : ℤ) : ℤ) : ℝ) * θ / 2)
      have hcs := Real.sin_sq_add_cos_sq ((((u.1 : ℤ) - (v.1 : ℤ) : ℤ) : ℝ) * θ / 2)
      have harg : 2 * ((((u.1 : ℤ) - (v.1 : ℤ) : ℤ) : ℝ) * θ / 2) =
          (((u.1 : ℤ) - (v.1 : ℤ) : ℤ) : ℝ) * θ := by ring
      rw [harg] at h2
      linarith
    simp_rw [hcos, mul_sub, mul_one, Finset.sum_sub_distrib]
    have hones : ∑ u : Fin (t + 1), ∑ v : Fin (t + 1), (q u).toReal * (q v).toReal = 1 := by
      simp_rw [← Finset.mul_sum, hsum1, mul_one, hsum1]
    have hfact : ∑ u : Fin (t + 1), ∑ v : Fin (t + 1),
        (q u).toReal * (q v).toReal *
          (2 * Real.sin ((((u.1 : ℤ) - (v.1 : ℤ) : ℤ) : ℝ) * θ / 2) ^ 2) =
        2 * ∑ u : Fin (t + 1), ∑ v : Fin (t + 1),
          (q u).toReal * (q v).toReal *
            Real.sin ((((u.1 : ℤ) - (v.1 : ℤ) : ℤ) : ℝ) * θ / 2) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun v _ => by ring)
    rw [hones, hfact]
  set S : ℝ := ∑ u : Fin (t + 1), ∑ v : Fin (t + 1),
    (q u).toReal * (q v).toReal *
      Real.sin ((((u.1 : ℤ) - (v.1 : ℤ) : ℤ) : ℝ) * θ / 2) ^ 2
  have hsq_le : ‖charFun q θ‖ ^ 2 ≤ (Real.exp (-S)) ^ 2 := by
    rw [hsq, ← Real.exp_nat_mul]
    have h1 := Real.add_one_le_exp (-2 * S)
    have h2 : (2 : ℕ) * (-S) = -2 * S := by push_cast; ring
    rw [h2]; linarith
  exact le_of_sq_le_sq hsq_le (Real.exp_nonneg _)

/-- Elementary bound `|sin (π x)| ≥ 2 * dist(x, ℤ)`: if `|x - m| ≥ c` for all `m : ℤ`, then
`2 * c ≤ |sin (π * x)|`. -/
private theorem abs_sin_pi_mul_ge {x c : ℝ} (_hc : 0 ≤ c) (h : ∀ m : ℤ, c ≤ |x - (m : ℝ)|) :
    2 * c ≤ |Real.sin (Real.pi * x)| := by
  let m : ℤ := round x
  have hdist : |x - (m : ℝ)| ≤ 1 / 2 := abs_sub_round x
  have hge : c ≤ |x - (m : ℝ)| := h m
  have hsin_eq : |Real.sin (Real.pi * x)| = Real.sin (Real.pi * |x - (m : ℝ)|) := by
    have harg : Real.pi * x = Real.pi * (x - (m : ℝ)) + (m : ℤ) * Real.pi := by ring
    rw [harg, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
    rcases le_or_gt 0 (x - (m : ℝ)) with h0 | h0
    · rw [abs_of_nonneg h0, abs_of_nonneg]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le h0) (by
        have : x - (m : ℝ) ≤ 1 / 2 := by linarith [abs_of_nonneg h0]
        nlinarith [Real.pi_pos])
    · rw [abs_of_neg h0, abs_sin_eq_abs_sin_abs, abs_mul, abs_of_pos Real.pi_pos, abs_of_neg h0,
        abs_of_nonneg]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le (by linarith)) (by
        have : -(x - (m : ℝ)) ≤ 1 / 2 := by linarith [abs_of_neg h0]
        nlinarith [Real.pi_pos])
  rw [hsin_eq]
  have hpi_dist : Real.pi * |x - (m : ℝ)| ≤ Real.pi / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hdist Real.pi_pos.le
    linarith
  have hlin := Real.mul_le_sin (mul_nonneg Real.pi_pos.le (abs_nonneg _)) hpi_dist
  have hrew : 2 / Real.pi * (Real.pi * |x - (m : ℝ)|) = 2 * |x - (m : ℝ)| := by
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp
  linarith

/-- Minimal-denominator separation lemma: if `1/(2t) < α ≤ 1/2` (for `t ≥ 2`), there exists
`s ∈ {2..t}` such that every `k : ℤ` with `|k| ≤ t` and `¬(s : ℤ) ∣ k` satisfies
`1 / t^4 ≤ sin^2 (π * k * α)`. If additionally `α < 1/2 - 1/(4t)` and `t ≥ 3`, then `s ∈ {3..t}`. -/
private theorem exists_mod_sin_sq_ge {t : ℕ} (ht : 2 ≤ t) {α : ℝ}
    (hα_lo : 1 / (2 * (t : ℝ)) < α) (hα_hi : α ≤ 1 / 2) :
    ∃ s : ℕ, 2 ≤ s ∧ s ≤ t ∧
      (3 ≤ t → α < 1 / 2 - 1 / (4 * (t : ℝ)) → 3 ≤ s) ∧
      ∀ k : ℤ, k.natAbs ≤ t → ¬((s : ℤ) ∣ k) →
        1 / ((t : ℝ) ^ 4) ≤ Real.sin (Real.pi * (k : ℝ) * α) ^ 2 := by
  classical
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  let η : ℝ := 1 / (2 * (t : ℝ) ^ 2)
  have hη_pos : 0 < η := by positivity
  have hη_le : η ≤ 1 / (2 * (t : ℝ)) := by
    simp only [η]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (show 1 ≤ t by omega)
    nlinarith
  have h_of_dist : ∀ (k : ℤ), (∀ m : ℤ, η ≤ |(k : ℝ) * α - (m : ℝ)|) →
      1 / ((t : ℝ) ^ 4) ≤ Real.sin (Real.pi * (k : ℝ) * α) ^ 2 := by
    intro k hk
    have hsin := abs_sin_pi_mul_ge hη_pos.le hk
    have h2η : 2 * η = 1 / (t : ℝ) ^ 2 := by simp only [η]; field_simp
    rw [h2η] at hsin
    have hsq := pow_le_pow_left₀ (by positivity) hsin 2
    rw [sq_abs, one_div_pow, ← pow_mul] at hsq
    simpa [mul_assoc] using hsq
  by_cases hex : ∃ q : ℕ, 1 ≤ q ∧ q ≤ t ∧ ∃ a : ℤ, |(q : ℝ) * α - (a : ℝ)| < η
  · let s : ℕ := Nat.find hex
    have hs_spec : 1 ≤ s ∧ s ≤ t ∧ ∃ a : ℤ, |(s : ℝ) * α - (a : ℝ)| < η := Nat.find_spec hex
    obtain ⟨hs1, hst, a, ha⟩ := hs_spec
    have hs_min : ∀ q < s, ¬(1 ≤ q ∧ q ≤ t ∧ ∃ b : ℤ, |(q : ℝ) * α - (b : ℝ)| < η) :=
      fun q hq => Nat.find_min hex hq
    -- Rule out `s = 1` using `1/(2t) < α ≤ 1/2`.
    have hs_ne1 : s ≠ 1 := by
      intro hsEq
      rw [hsEq] at ha
      simp only [Nat.cast_one, one_mul] at ha
      rcases le_or_gt a 0 with ha0 | ha1
      · have har : (a : ℝ) ≤ 0 := by exact_mod_cast ha0
        rw [abs_of_nonneg (by linarith)] at ha
        linarith
      · have har : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
        rw [abs_of_nonpos (by linarith)] at ha
        have : η ≤ 1 / 2 := le_trans hη_le (by
          refine one_div_le_one_div_of_le (by norm_num) ?_
          have ht2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
          linarith)
        linarith
    have hs2 : 2 ≤ s := by omega
    -- Also rule out `s = 2` when `α < 1/2 - 1/(4t)`.
    have hs3 : 3 ≤ t → α < 1 / 2 - 1 / (4 * (t : ℝ)) → 3 ≤ s := by
      intro _ hα_lt
      by_contra hlt
      have hsEq : s = 2 := by omega
      rw [hsEq] at ha
      simp only [Nat.cast_ofNat] at ha
      have hη_le' : η ≤ 1 / (2 * (t : ℝ)) := hη_le
      rcases le_or_gt a 0 with ha0 | ha1
      · have har : (a : ℝ) ≤ 0 := by exact_mod_cast ha0
        rw [abs_of_nonneg (by linarith)] at ha
        linarith
      · have har : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
        have h4t : (0 : ℝ) < 1 / (4 * (t : ℝ)) := by positivity
        have h24 : 2 * (1 / (4 * (t : ℝ))) = 1 / (2 * (t : ℝ)) := by ring
        rw [abs_of_nonpos (by linarith)] at ha
        linarith
    -- Coprimality `gcd(a.natAbs, s) = 1` by minimality of `s`.
    have hcop : Nat.Coprime a.natAbs s := by
      unfold Nat.Coprime
      by_contra hne1
      set g : ℕ := Nat.gcd a.natAbs s
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
      have hg_gt1 : 1 < g := by omega
      have hgdvd_s : g ∣ s := Nat.gcd_dvd_right _ _
      have hgdvd_a : (g : ℤ) ∣ a := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
      obtain ⟨s', hs'⟩ := hgdvd_s
      obtain ⟨a', ha'⟩ := hgdvd_a
      have hs'_pos : 1 ≤ s' := by
        by_contra h0; have : s' = 0 := by omega
        rw [this, mul_zero] at hs'; omega
      have hs'_lt : s' < s := by nlinarith
      refine hs_min s' hs'_lt ⟨hs'_pos, by omega, a', ?_⟩
      have hgr : (0 : ℝ) < (g : ℝ) := by positivity
      have hgr1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_pos
      have hmul_eq : |(s : ℝ) * α - (a : ℝ)| = (g : ℝ) * |(s' : ℝ) * α - (a' : ℝ)| := by
        have hsr : (s : ℝ) = (g : ℝ) * (s' : ℝ) := by exact_mod_cast hs'
        have har : (a : ℝ) = (g : ℝ) * (a' : ℝ) := by exact_mod_cast ha'
        rw [hsr, har, mul_assoc, ← mul_sub, abs_mul, abs_of_pos hgr]
      rw [hmul_eq] at ha
      nlinarith [abs_nonneg ((s' : ℝ) * α - (a' : ℝ))]
    refine ⟨s, hs2, hst, hs3, fun k hk hndvd => h_of_dist k (fun m => ?_)⟩
    -- Since `gcd(|a|, s) = 1` and `¬ s ∣ k`, we have `¬ s ∣ k * a`, hence `|k * a - m * s| ≥ 1`.
    have hka_ndvd : ¬((s : ℤ) ∣ k * a) := by
      intro hdvd
      have hdvd_nat : s ∣ (k * a).natAbs := Int.natCast_dvd.mp hdvd
      rw [Int.natAbs_mul] at hdvd_nat
      have hcop' : Nat.Coprime s a.natAbs := hcop.symm
      have hdvd_k : s ∣ k.natAbs := (hcop'.dvd_mul_right.mp hdvd_nat)
      exact hndvd (Int.natCast_dvd.mpr hdvd_k)
    have hne : k * a ≠ m * (s : ℤ) := fun hEq => hka_ndvd ⟨m, by linarith⟩
    have hdiff_ge1 : (1 : ℝ) ≤ |(k : ℝ) * (a : ℝ) - (m : ℝ) * (s : ℝ)| := by
      have hint : (1 : ℤ) ≤ |k * a - m * (s : ℤ)| := by
        have hne0 : k * a - m * (s : ℤ) ≠ 0 := sub_ne_zero.mpr hne
        exact Int.one_le_abs hne0
      exact_mod_cast hint
    have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
    have hka_dist : 1 / (s : ℝ) ≤ |(k : ℝ) * ((a : ℝ) / (s : ℝ)) - (m : ℝ)| := by
      have hrew : (k : ℝ) * ((a : ℝ) / (s : ℝ)) - (m : ℝ) =
          ((k : ℝ) * (a : ℝ) - (m : ℝ) * (s : ℝ)) / (s : ℝ) := by field_simp
      rw [hrew, abs_div, abs_of_pos hs_pos]
      exact div_le_div_of_nonneg_right hdiff_ge1 hs_pos.le
    have htri : |(k : ℝ) * ((a : ℝ) / (s : ℝ)) - (m : ℝ)| ≤
        |(k : ℝ) * α - (m : ℝ)| + |(k : ℝ)| * |α - (a : ℝ) / (s : ℝ)| := by
      have h1 := abs_sub_le ((k : ℝ) * ((a : ℝ) / (s : ℝ)) - (m : ℝ))
        ((k : ℝ) * α - (m : ℝ)) 0
      have hsub : ((k : ℝ) * ((a : ℝ) / (s : ℝ)) - (m : ℝ)) - ((k : ℝ) * α - (m : ℝ)) =
          (k : ℝ) * ((a : ℝ) / (s : ℝ) - α) := by ring
      rw [sub_zero, sub_zero, hsub, abs_mul, abs_sub_comm ((a : ℝ) / (s : ℝ)) α] at h1
      linarith
    have hα_err : |α - (a : ℝ) / (s : ℝ)| < η / (s : ℝ) := by
      have hrew : α - (a : ℝ) / (s : ℝ) = ((s : ℝ) * α - (a : ℝ)) / (s : ℝ) := by field_simp
      rw [hrew, abs_div, abs_of_pos hs_pos]
      exact div_lt_div_of_pos_right ha hs_pos
    have hkr : |(k : ℝ)| ≤ (t : ℝ) := by
      have : |(k : ℝ)| = (k.natAbs : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [this]; exact_mod_cast hk
    have hsr : (s : ℝ) ≤ (t : ℝ) := by exact_mod_cast hst
    have h1s : 1 / (t : ℝ) ≤ 1 / (s : ℝ) := one_div_le_one_div_of_le hs_pos hsr
    have herr_ub : |(k : ℝ)| * |α - (a : ℝ) / (s : ℝ)| ≤ 1 / (2 * (t : ℝ)) := by
      have hs1r : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
      calc
        |(k : ℝ)| * |α - (a : ℝ) / (s : ℝ)|
            ≤ (t : ℝ) * (η / (s : ℝ)) := mul_le_mul hkr hα_err.le (abs_nonneg _) ht_pos.le
        _ ≤ (t : ℝ) * (η / 1) :=
              mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_left hη_pos.le zero_lt_one hs1r) ht_pos.le
        _ = 1 / (2 * (t : ℝ)) := by simp only [η, div_one]; field_simp
    have hhalf : 1 / (t : ℝ) - 1 / (2 * (t : ℝ)) = 1 / (2 * (t : ℝ)) := by ring
    linarith
  · -- No `q ∈ {1..t}` is within `η` of an integer; choose `s = min t 3` (which is `2` if `t = 2`
    -- and `3` if `t ≥ 3`)!
    push Not at hex
    refine ⟨min t 3, by omega, Nat.min_le_left _ _, fun h3 _ => by omega, fun k hk hndvd => ?_⟩
    have hk_ne0 : k ≠ 0 := fun h0 => hndvd (h0 ▸ dvd_zero _)
    have hq1 : 1 ≤ k.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hk_ne0)
    refine h_of_dist k (fun m => ?_)
    rcases le_or_gt 0 k with hk0 | hk0
    · have hk_eq : (k : ℝ) = (k.natAbs : ℝ) := by
        rw [← abs_of_nonneg (by exact_mod_cast hk0 : (0 : ℝ) ≤ (k : ℝ)), ← Int.cast_abs,
          Int.abs_eq_natAbs, Int.cast_natCast]
      rw [hk_eq]
      exact hex k.natAbs hq1 hk m
    · have hk_eq : (k : ℝ) = -(k.natAbs : ℝ) := by
        have h1 : -(k : ℝ) = (k.natAbs : ℝ) := by
          rw [← abs_of_neg (by exact_mod_cast hk0 : (k : ℝ) < 0), ← Int.cast_abs,
            Int.abs_eq_natAbs, Int.cast_natCast]
        linarith
      rw [hk_eq]
      have h1 := hex k.natAbs hq1 hk (-m)
      have hrew : -((k.natAbs : ℝ) * α - ((-m : ℤ) : ℝ)) = -(k.natAbs : ℝ) * α - (m : ℝ) := by
        push_cast; ring
      rw [← hrew, abs_neg]
      exact h1

/-- Elementary FTC bound: for `c > 0` and `0 ≤ b`,
`∫ θ in 0..b, θ * exp (-c * θ^2) ≤ 1 / (2 * c)`. -/
private theorem integral_mul_exp_neg_sq_le {c b : ℝ} (hc : 0 < c) (_hb : 0 ≤ b) :
    ∫ θ in (0 : ℝ)..b, θ * Real.exp (-c * θ ^ 2) ≤ 1 / (2 * c) := by
  let F : ℝ → ℝ := fun θ => -Real.exp (-c * θ ^ 2) / (2 * c)
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) b, HasDerivAt F (θ * Real.exp (-c * θ ^ 2)) θ := by
    intro θ _
    have h1 : HasDerivAt (fun x : ℝ => -c * x ^ 2) (-c * (2 * θ)) θ := by
      simpa using ((hasDerivAt_id θ).pow 2).const_mul (-c)
    have h2 : HasDerivAt F (-(Real.exp (-c * θ ^ 2) * (-c * (2 * θ))) / (2 * c)) θ :=
      h1.exp.neg.div_const (2 * c)
    convert h2 using 1
    field_simp
  have hcont : Continuous (fun θ : ℝ => θ * Real.exp (-c * θ ^ 2)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 b)]
  simp only [F, sq, mul_zero, Real.exp_zero]
  have hpos : 0 ≤ Real.exp (-c * (b * b)) / (2 * c) := by positivity
  linarith [show -Real.exp (-c * (b * b)) / (2 * c) - -1 / (2 * c) =
    1 / (2 * c) - Real.exp (-c * (b * b)) / (2 * c) by ring]

/-- Symmetric version on `[-b, 0]`: `∫ θ in (-b)..0, (-θ) * exp (-c * θ^2) ≤ 1 / (2 * c)`. -/
private theorem integral_neg_mul_exp_neg_sq_le {c b : ℝ} (hc : 0 < c) (_hb : 0 ≤ b) :
    ∫ θ in (-b)..(0 : ℝ), (-θ) * Real.exp (-c * θ ^ 2) ≤ 1 / (2 * c) := by
  let F : ℝ → ℝ := fun θ => Real.exp (-c * θ ^ 2) / (2 * c)
  have hderiv : ∀ θ ∈ Set.uIcc (-b) (0 : ℝ), HasDerivAt F ((-θ) * Real.exp (-c * θ ^ 2)) θ := by
    intro θ _
    have h1 : HasDerivAt (fun x : ℝ => -c * x ^ 2) (-c * (2 * θ)) θ := by
      simpa using ((hasDerivAt_id θ).pow 2).const_mul (-c)
    have h2 : HasDerivAt F ((Real.exp (-c * θ ^ 2) * (-c * (2 * θ))) / (2 * c)) θ :=
      h1.exp.div_const (2 * c)
    convert h2 using 1
    field_simp
  have hcont : Continuous (fun θ : ℝ => (-θ) * Real.exp (-c * θ ^ 2)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable (-b) 0)]
  simp only [F, sq, mul_zero, Real.exp_zero]
  have hpos : 0 ≤ Real.exp (-c * (-b * -b)) / (2 * c) := by positivity
  linarith

/-- Shifted version near `+π`: for `c > 0` and `0 ≤ b`,
`∫ θ in (π - b)..π, (π - θ) * exp (-c * (π - θ)^2) ≤ 1 / (2 * c)`. -/
private theorem integral_pi_sub_mul_exp_le {c b : ℝ} (hc : 0 < c) (_hb : 0 ≤ b) :
    ∫ θ in (Real.pi - b)..Real.pi, (Real.pi - θ) * Real.exp (-c * (Real.pi - θ) ^ 2) ≤
      1 / (2 * c) := by
  let F : ℝ → ℝ := fun θ => Real.exp (-c * (Real.pi - θ) ^ 2) / (2 * c)
  have hderiv : ∀ θ ∈ Set.uIcc (Real.pi - b) Real.pi,
      HasDerivAt F ((Real.pi - θ) * Real.exp (-c * (Real.pi - θ) ^ 2)) θ := by
    intro θ _
    have h0 : HasDerivAt (fun x : ℝ => Real.pi - x) (-1) θ := by
      have h := (hasDerivAt_const θ Real.pi).sub (hasDerivAt_id θ)
      rwa [zero_sub] at h
    have h1 : HasDerivAt (fun x : ℝ => -c * (Real.pi - x) ^ 2)
        (-c * (2 * (Real.pi - θ) * (-1))) θ := by
      simpa [mul_assoc] using (h0.pow 2).const_mul (-c)
    have h2 : HasDerivAt F
        ((Real.exp (-c * (Real.pi - θ) ^ 2) * (-c * (2 * (Real.pi - θ) * (-1)))) / (2 * c)) θ :=
      h1.exp.div_const (2 * c)
    convert h2 using 1
    field_simp
  have hcont : Continuous (fun θ : ℝ => (Real.pi - θ) * Real.exp (-c * (Real.pi - θ) ^ 2)) := by
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable (Real.pi - b) Real.pi)]
  simp only [F, sub_self, sq, mul_zero, Real.exp_zero]
  have hpos : 0 ≤ Real.exp (-c * ((Real.pi - (Real.pi - b)) * (Real.pi - (Real.pi - b)))) /
      (2 * c) := by positivity
  linarith

/-- Shifted version near `-π`: for `c > 0` and `0 ≤ b`,
`∫ θ in (-π)..(-π + b), (π + θ) * exp (-c * (π + θ)^2) ≤ 1 / (2 * c)`. -/
private theorem integral_pi_add_mul_exp_le {c b : ℝ} (hc : 0 < c) (_hb : 0 ≤ b) :
    ∫ θ in (-Real.pi)..(-Real.pi + b), (Real.pi + θ) * Real.exp (-c * (Real.pi + θ) ^ 2) ≤
      1 / (2 * c) := by
  let F : ℝ → ℝ := fun θ => -Real.exp (-c * (Real.pi + θ) ^ 2) / (2 * c)
  have hderiv : ∀ θ ∈ Set.uIcc (-Real.pi) (-Real.pi + b),
      HasDerivAt F ((Real.pi + θ) * Real.exp (-c * (Real.pi + θ) ^ 2)) θ := by
    intro θ _
    have h0 : HasDerivAt (fun x : ℝ => Real.pi + x) 1 θ := by
      have h := (hasDerivAt_const θ Real.pi).add (hasDerivAt_id θ)
      rwa [zero_add] at h
    have h1 : HasDerivAt (fun x : ℝ => -c * (Real.pi + x) ^ 2)
        (-c * (2 * (Real.pi + θ) * 1)) θ := by
      simpa [mul_assoc] using (h0.pow 2).const_mul (-c)
    have h2 : HasDerivAt F
        (-(Real.exp (-c * (Real.pi + θ) ^ 2) * (-c * (2 * (Real.pi + θ) * 1))) / (2 * c)) θ :=
      h1.exp.neg.div_const (2 * c)
    convert h2 using 1
    field_simp
  have hcont : Continuous (fun θ : ℝ => (Real.pi + θ) * Real.exp (-c * (Real.pi + θ) ^ 2)) := by
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable (-Real.pi) (-Real.pi + b))]
  simp only [F, add_neg_cancel, sq, mul_zero, Real.exp_zero]
  have hpos : 0 ≤ Real.exp (-c * ((Real.pi + (-Real.pi + b)) * (Real.pi + (-Real.pi + b)))) /
      (2 * c) := by positivity
  linarith [show -Real.exp (-c * ((Real.pi + (-Real.pi + b)) * (Real.pi + (-Real.pi + b)))) /
      (2 * c) - -1 / (2 * c) =
    1 / (2 * c) - Real.exp (-c * ((Real.pi + (-Real.pi + b)) * (Real.pi + (-Real.pi + b)))) /
      (2 * c) by ring]

/-- Discrete Fourier orthogonality: `(1 / (2π)) ∫_{-π}^π cos(k θ) dθ = 1_{k = 0}` for `k : ℤ`. -/
private theorem integral_cos_int_mul_eq (k : ℤ) :
    (∫ θ in (-Real.pi)..Real.pi, Real.cos ((k : ℝ) * θ)) / (2 * Real.pi) =
      if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp only [Int.cast_zero, zero_mul, Real.cos_zero, ↓reduceIte,
      intervalIntegral.integral_const, smul_eq_mul, mul_one]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have : Real.pi - -Real.pi = 2 * Real.pi := by ring
    rw [this, div_self (by positivity)]
  · simp only [hk, ↓reduceIte]
    have hkr : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    let F : ℝ → ℝ := fun θ => Real.sin ((k : ℝ) * θ) / (k : ℝ)
    have hderiv : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt F (Real.cos ((k : ℝ) * θ)) θ := by
      intro θ _
      have h1 : HasDerivAt (fun x : ℝ => (k : ℝ) * x) (k : ℝ) θ := by
        simpa using (hasDerivAt_id θ).const_mul (k : ℝ)
      have h2 : HasDerivAt F ((Real.cos ((k : ℝ) * θ) * (k : ℝ)) / (k : ℝ)) θ :=
        h1.sin.div_const (k : ℝ)
      convert h2 using 1
      field_simp
    have hcont : Continuous (fun θ : ℝ => Real.cos ((k : ℝ) * θ)) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont.intervalIntegrable (-Real.pi) Real.pi)]
    simp only [F, mul_neg, Real.sin_neg, Real.sin_int_mul_pi, neg_zero, zero_div, sub_self]

/-- Fourier inversion representation for the probability difference `Pr[S = x] - Pr[S = x + Δ]`. -/
private theorem prob_sub_eq_fourier_integral {n t : ℕ} (p : Fin n → PMF (Fin (t + 1)))
    (x Δ : ℤ) :
    ((pi p).toOuterMeasure {ω | (∑ i : Fin n, (ω i).1 : ℤ) = x}).toReal -
      ((pi p).toOuterMeasure {ω | (∑ i : Fin n, (ω i).1 : ℤ) = x + Δ}).toReal =
    (∫ θ in (-Real.pi)..Real.pi,
      ((∏ i : Fin n, charFun (p i) θ) *
        Complex.exp ((-(x : ℝ) * θ : ℝ) * Complex.I) *
        (1 - Complex.exp ((-(Δ : ℝ) * θ : ℝ) * Complex.I))).re) / (2 * Real.pi) := by
  have hprod : ∀ θ : ℝ,
      ((∏ i : Fin n, charFun (p i) θ) *
        Complex.exp ((-(x : ℝ) * θ : ℝ) * Complex.I) *
        (1 - Complex.exp ((-(Δ : ℝ) * θ : ℝ) * Complex.I))).re =
      ∑ ω : Fin n → Fin (t + 1), ((pi p) ω).toReal *
        (Real.cos ((((∑ i : Fin n, ((ω i).1 : ℤ)) - x : ℤ) : ℝ) * θ) -
         Real.cos ((((∑ i : Fin n, ((ω i).1 : ℤ)) - (x + Δ) : ℤ) : ℝ) * θ)) := by
    intro θ
    have hchar : ∏ i : Fin n, charFun (p i) θ =
        ∑ ω : Fin n → Fin (t + 1), (((pi p) ω).toReal : ℂ) *
          Complex.exp (((((∑ i : Fin n, ((ω i).1 : ℤ)) : ℤ) : ℝ) * θ : ℝ) * Complex.I) := by
      simp only [charFun]
      rw [Fintype.prod_sum (fun i u =>
        ((p i u).toReal : ℂ) * Complex.exp (((u.1 : ℝ) * θ : ℝ) * Complex.I))]
      refine Finset.sum_congr rfl (fun ω _ => ?_)
      rw [Finset.prod_mul_distrib, pi_apply, ENNReal.toReal_prod, Complex.ofReal_prod,
        ← Complex.exp_sum]
      congr 2
      push_cast
      rw [Finset.sum_mul, Finset.sum_mul]
    rw [hchar, Finset.sum_mul, Finset.sum_mul, Complex.re_sum]
    refine Finset.sum_congr rfl (fun ω _ => ?_)
    have hexp1 :
        Complex.exp (((((∑ i : Fin n, ((ω i).1 : ℤ)) : ℤ) : ℝ) * θ : ℝ) * Complex.I) *
          Complex.exp ((-(x : ℝ) * θ : ℝ) * Complex.I) =
        Complex.exp (((((∑ i : Fin n, ((ω i).1 : ℤ)) - x : ℤ) : ℝ) * θ : ℝ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hexp2 :
        Complex.exp (((((∑ i : Fin n, ((ω i).1 : ℤ)) - x : ℤ) : ℝ) * θ : ℝ) * Complex.I) *
          Complex.exp ((-(Δ : ℝ) * θ : ℝ) * Complex.I) =
        Complex.exp
          (((((∑ i : Fin n, ((ω i).1 : ℤ)) - (x + Δ) : ℤ) : ℝ) * θ : ℝ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hmul :
        (((pi p) ω).toReal : ℂ) *
          Complex.exp (((((∑ i : Fin n, ((ω i).1 : ℤ)) : ℤ) : ℝ) * θ : ℝ) * Complex.I) *
          Complex.exp ((-(x : ℝ) * θ : ℝ) * Complex.I) *
          (1 - Complex.exp ((-(Δ : ℝ) * θ : ℝ) * Complex.I)) =
        (((pi p) ω).toReal : ℂ) *
          (Complex.exp (((((∑ i : Fin n, ((ω i).1 : ℤ)) - x : ℤ) : ℝ) * θ : ℝ) * Complex.I) -
           Complex.exp
             (((((∑ i : Fin n, ((ω i).1 : ℤ)) - (x + Δ) : ℤ) : ℝ) * θ : ℝ) * Complex.I)) := by
      calc
        _ = (((pi p) ω).toReal : ℂ) *
              ((Complex.exp (((((∑ i : Fin n, ((ω i).1 : ℤ)) : ℤ) : ℝ) * θ : ℝ) * Complex.I) *
                Complex.exp ((-(x : ℝ) * θ : ℝ) * Complex.I)) *
              (1 - Complex.exp ((-(Δ : ℝ) * θ : ℝ) * Complex.I))) := by ring
        _ = (((pi p) ω).toReal : ℂ) *
              (Complex.exp (((((∑ i : Fin n, ((ω i).1 : ℤ)) - x : ℤ) : ℝ) * θ : ℝ) * Complex.I) *
                1 -
               Complex.exp (((((∑ i : Fin n, ((ω i).1 : ℤ)) - x : ℤ) : ℝ) * θ : ℝ) * Complex.I) *
                Complex.exp ((-(Δ : ℝ) * θ : ℝ) * Complex.I)) := by rw [hexp1, mul_sub]
        _ = _ := by rw [mul_one, hexp2]
    rw [hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re]
  simp_rw [hprod]
  rw [intervalIntegral_finset_sum Finset.univ _
    (fun ω _ => (by fun_prop : Continuous _).intervalIntegrable _ _), Finset.sum_div]
  rw [toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub
      ((by fun_prop : Continuous _).intervalIntegrable (-Real.pi) Real.pi)
      ((by fun_prop : Continuous _).intervalIntegrable (-Real.pi) Real.pi),
    mul_div_assoc, sub_div, integral_cos_int_mul_eq, integral_cos_int_mul_eq]
  simp only [Set.mem_ofPred_eq, sub_eq_zero]
  split_ifs <;> ring

/-- Norm of `1 - exp (-i Δ θ)` equals `2 * |sin (Δ θ / 2)|`. -/
private theorem norm_one_sub_exp_neg_mul_I (u : ℝ) :
    ‖1 - Complex.exp ((-u : ℝ) * Complex.I)‖ = 2 * |Real.sin (u / 2)| := by
  have hsq : ‖1 - Complex.exp ((-u : ℝ) * Complex.I)‖ ^ 2 = (2 * |Real.sin (u / 2)|) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re, Complex.sub_im,
      Complex.one_im, Complex.exp_ofReal_mul_I_im, zero_sub, Real.cos_neg, Real.sin_neg]
    have hcs := Real.sin_sq_add_cos_sq u
    have h2 := Real.cos_two_mul' (u / 2)
    have hcs2 := Real.sin_sq_add_cos_sq (u / 2)
    have h2u : 2 * (u / 2) = u := by ring
    rw [h2u] at h2
    rw [mul_pow, sq_abs]
    nlinarith
  have h0 : 0 ≤ ‖1 - Complex.exp ((-u : ℝ) * Complex.I)‖ := norm_nonneg _
  have h1 : 0 ≤ 2 * |Real.sin (u / 2)| := by positivity
  nlinarith

/-- Near-`0` bound on `sin^2(k θ / 2)` for `1 ≤ |k| ≤ t` and `|θ| ≤ π / t`. -/
private theorem sin_sq_near_zero_ge {t : ℕ} (ht : 1 ≤ t) {θ : ℝ} (hθ : |θ| ≤ Real.pi / (t : ℝ))
    {k : ℤ} (hk1 : 1 ≤ k.natAbs) (hkt : k.natAbs ≤ t) :
    θ ^ 2 / Real.pi ^ 2 ≤ Real.sin ((k : ℝ) * θ / 2) ^ 2 := by
  have habs_k : (1 : ℝ) ≤ |(k : ℝ)| ∧ |(k : ℝ)| ≤ (t : ℝ) := by
    have hcast : |(k : ℝ)| = (k.natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [hcast]
    exact ⟨by exact_mod_cast hk1, by exact_mod_cast hkt⟩
  have harg_le : |(k : ℝ) * θ / 2| ≤ Real.pi / 2 := by
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
    have hprod : |(k : ℝ)| * |θ| ≤ Real.pi := by
      calc
        |(k : ℝ)| * |θ| ≤ (t : ℝ) * (Real.pi / (t : ℝ)) :=
          mul_le_mul habs_k.2 hθ (abs_nonneg _) ht_pos.le
        _ = Real.pi := by field_simp
    linarith
  have harg_ge : |θ| / 2 ≤ |(k : ℝ) * θ / 2| := by
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have : |θ| ≤ |(k : ℝ)| * |θ| := le_mul_of_one_le_left (abs_nonneg _) habs_k.1
    linarith
  have hsin : |θ| / Real.pi ≤ |Real.sin ((k : ℝ) * θ / 2)| := by
    have h1 := Real.mul_le_sin (abs_nonneg ((k : ℝ) * θ / 2)) harg_le
    have hsin_nn : 0 ≤ Real.sin |(k : ℝ) * θ / 2| :=
      Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos])
    rw [abs_sin_eq_abs_sin_abs, abs_of_nonneg hsin_nn]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hlin : |θ| / Real.pi ≤ 2 / Real.pi * |(k : ℝ) * θ / 2| := by
      have : |θ| / Real.pi = 2 / Real.pi * (|θ| / 2) := by field_simp
      rw [this]
      exact mul_le_mul_of_nonneg_left harg_ge (by positivity)
    exact le_trans hlin h1
  have hsq := pow_le_pow_left₀ (by positivity) hsin 2
  rw [div_pow, sq_abs, sq_abs] at hsq
  exact hsq

/-- Near-`±π` bound on `sin^2(k θ / 2)` for `1 ≤ |k| ≤ t` and `π - π/(2t) ≤ |θ| ≤ π`. -/
private theorem sin_sq_near_pi_ge {t : ℕ} (ht : 1 ≤ t) {θ : ℝ}
    (hθ_lo : Real.pi - Real.pi / (2 * (t : ℝ)) ≤ |θ|) (hθ_hi : |θ| ≤ Real.pi)
    {k : ℤ} (hk1 : 1 ≤ k.natAbs) (hkt : k.natAbs ≤ t) :
    (Real.pi - |θ|) ^ 2 / Real.pi ^ 2 ≤ Real.sin ((k : ℝ) * θ / 2) ^ 2 := by
  let ψ : ℝ := Real.pi - |θ|
  have hψ0 : 0 ≤ ψ := by simp only [ψ]; linarith
  have hψ_le : ψ ≤ Real.pi / (2 * (t : ℝ)) := by simp only [ψ]; linarith
  have hsin_abs : |Real.sin ((k : ℝ) * θ / 2)| = |Real.sin ((k.natAbs : ℝ) * |θ| / 2)| := by
    have hk_eq : |(k : ℝ) * θ / 2| = (k.natAbs : ℝ) * |θ| / 2 := by
      rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have : |(k : ℝ)| = (k.natAbs : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [this]
    have hnn : 0 ≤ (k.natAbs : ℝ) * |θ| / 2 := by positivity
    rw [abs_sin_eq_abs_sin_abs, abs_sin_eq_abs_sin_abs ((k.natAbs : ℝ) * |θ| / 2),
      hk_eq, abs_of_nonneg hnn]
  have hlow : ψ / Real.pi ≤ |Real.sin ((k : ℝ) * θ / 2)| := by
    rw [hsin_abs]
    have hθ_eq : |θ| = Real.pi - ψ := by simp only [ψ]; ring
    rw [hθ_eq]
    rcases Nat.even_or_odd k.natAbs with ⟨r, hr⟩ | ⟨r, hr⟩
    · -- Even `k.natAbs = 2 r` with `1 ≤ r ≤ t / 2`.
      have hr1 : 1 ≤ r := by omega
      have harg : (k.natAbs : ℝ) * (Real.pi - ψ) / 2 = (r : ℝ) * Real.pi - (r : ℝ) * ψ := by
        rw [hr]; push_cast; ring
      rw [harg, sub_eq_add_neg, add_comm, ← Int.cast_natCast r, Real.sin_add_int_mul_pi,
        abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul, Real.sin_neg, abs_neg]
      push_cast
      have hrψ_le : (r : ℝ) * ψ ≤ Real.pi / 4 := by
        have h2r : 2 * (r : ℝ) ≤ (t : ℝ) := by exact_mod_cast (show 2 * r ≤ t by omega)
        have h1 := mul_le_mul h2r hψ_le hψ0 (by positivity)
        have hrew : (t : ℝ) * (Real.pi / (2 * (t : ℝ))) = Real.pi / 2 := by
          have htne : (t : ℝ) ≠ 0 := by positivity
          field_simp
        linarith
      have hsin_nn : 0 ≤ Real.sin ((r : ℝ) * ψ) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
      rw [abs_of_nonneg hsin_nn]
      have hlin := Real.mul_le_sin (x := (r : ℝ) * ψ) (by positivity) (by linarith [Real.pi_pos])
      have hr1r : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
      have : ψ / Real.pi ≤ 2 / Real.pi * ((r : ℝ) * ψ) := by
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (by nlinarith) Real.pi_pos.le
      exact le_trans this hlin
    · -- Odd `k.natAbs = 2 r + 1`: `|sin((r + 1/2)π - kψ/2)| = |cos(kψ/2)| ≥ 1/2 ≥ ψ / π`.
      have harg : (k.natAbs : ℝ) * (Real.pi - ψ) / 2 =
          (Real.pi / 2 - (k.natAbs : ℝ) * ψ / 2) + (r : ℤ) * Real.pi := by
        push_cast; rw [hr]; push_cast; ring
      rw [harg, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
      have hkψ_le : (k.natAbs : ℝ) * ψ / 2 ≤ Real.pi / 4 := by
        have hkt' : (k.natAbs : ℝ) ≤ (t : ℝ) := by exact_mod_cast hkt
        have h1 := mul_le_mul hkt' hψ_le hψ0 (by positivity)
        have hrew : (t : ℝ) * (Real.pi / (2 * (t : ℝ))) = Real.pi / 2 := by
          have htne : (t : ℝ) ≠ 0 := by positivity
          field_simp
        linarith
      have hmid_lo : Real.pi / 4 ≤ Real.pi / 2 - (k.natAbs : ℝ) * ψ / 2 := by linarith
      have hmid_hi : Real.pi / 2 - (k.natAbs : ℝ) * ψ / 2 ≤ Real.pi / 2 := by
        linarith [show 0 ≤ (k.natAbs : ℝ) * ψ / 2 by positivity]
      have hsin_nn : 0 ≤ Real.sin (Real.pi / 2 - (k.natAbs : ℝ) * ψ / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      rw [abs_of_nonneg hsin_nn]
      have hlin := Real.mul_le_sin (by linarith [Real.pi_pos]) hmid_hi
      have hhalf : 1 / 2 ≤ 2 / Real.pi * (Real.pi / 2 - (k.natAbs : ℝ) * ψ / 2) := by
        have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
        have : 2 / Real.pi * (Real.pi / 4) = 1 / 2 := by field_simp; ring
        rw [← this]
        exact mul_le_mul_of_nonneg_left hmid_lo (by positivity)
      have hψpi : ψ / Real.pi ≤ 1 / 2 := by
        rw [div_le_iff₀ Real.pi_pos]
        have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
        have : Real.pi / (2 * (t : ℝ)) ≤ Real.pi / 2 :=
          div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)
        linarith
      exact le_trans hψpi (le_trans hhalf hlin)
  have hsq := pow_le_pow_left₀ (by positivity) hlow 2
  rw [div_pow, sq_abs] at hsq
  exact hsq

/-- Product characteristic-function bound from any pointwise lower bound on `sin^2((u-v)θ/2)` for
non-congruent pairs mod `s`. -/
private theorem norm_prod_charFun_le_exp {n t s : ℕ} (hs : 1 ≤ s)
    (p : Fin n → PMF (Fin (t + 1))) (θ c : ℝ) (hc : 0 ≤ c)
    (hsin : ∀ u v : Fin (t + 1), u.1 % s ≠ v.1 % s →
      c ≤ Real.sin ((((u.1 : ℤ) - (v.1 : ℤ) : ℤ) : ℝ) * θ / 2) ^ 2) :
    ‖∏ i : Fin n, charFun (p i) θ‖ ≤
      Real.exp (-c * ∑ i : Fin n, (1 - maxModProb (p i) s)) := by
  rw [norm_prod]
  have hi : ∀ i : Fin n, ‖charFun (p i) θ‖ ≤ Real.exp (-c * (1 - maxModProb (p i) s)) := by
    intro i
    refine le_trans (norm_charFun_le_exp (p i) θ) (Real.exp_le_exp.mpr ?_)
    have h1 := sum_mod_ne_ge_one_sub_maxModProb hs (p i)
    have h2 : c * (1 - maxModProb (p i) s) ≤
        ∑ u : Fin (t + 1), ∑ v : Fin (t + 1),
          (p i u).toReal * (p i v).toReal *
            Real.sin ((((u.1 : ℤ) - (v.1 : ℤ) : ℤ) : ℝ) * θ / 2) ^ 2 := by
      calc
        c * (1 - maxModProb (p i) s)
            ≤ c * ∑ u : Fin (t + 1), ∑ v : Fin (t + 1),
                if u.1 % s ≠ v.1 % s then (p i u).toReal * (p i v).toReal else 0 :=
              mul_le_mul_of_nonneg_left h1 hc
        _ = ∑ u : Fin (t + 1), ∑ v : Fin (t + 1),
              c * (if u.1 % s ≠ v.1 % s then (p i u).toReal * (p i v).toReal else 0) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun u _ => Finset.mul_sum _ _ _)
        _ ≤ ∑ u : Fin (t + 1), ∑ v : Fin (t + 1),
              (p i u).toReal * (p i v).toReal *
                Real.sin ((((u.1 : ℤ) - (v.1 : ℤ) : ℤ) : ℝ) * θ / 2) ^ 2 := by
              refine Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun v _ => ?_))
              split_ifs with hne
              · have hmul := mul_le_mul_of_nonneg_left (hsin u v hne)
                  (mul_nonneg (ENNReal.toReal_nonneg (a := p i u))
                    (ENNReal.toReal_nonneg (a := p i v)))
                linarith
              · rw [mul_zero]
                exact mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
                  (sq_nonneg _)
    linarith
  calc
    ∏ i : Fin n, ‖charFun (p i) θ‖
        ≤ ∏ i : Fin n, Real.exp (-c * (1 - maxModProb (p i) s)) := by
          gcongr with i _
          exact hi i
    _ = Real.exp (∑ i : Fin n, -c * (1 - maxModProb (p i) s)) := (Real.exp_sum _ _).symm
    _ = Real.exp (-c * ∑ i : Fin n, (1 - maxModProb (p i) s)) := by rw [← Finset.mul_sum]

private theorem exp_neg_div_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.exp (-(a / b)) ≤ b / a := by
  rw [Real.exp_neg, ← one_div, le_div_iff₀ ha, one_div_mul_eq_div, div_le_iff₀ (Real.exp_pos _)]
  have h1 := Real.add_one_le_exp (a / b)
  have h2 := mul_le_mul_of_nonneg_right (show a / b ≤ Real.exp (a / b) by linarith) hb.le
  rw [div_mul_cancel₀ _ hb.ne'] at h2
  linarith

private theorem norm_prod_charFun_sep_le {n t s : ℕ} (hs : 1 ≤ s)
    (p : Fin n → PMF (Fin (t + 1))) {L θ : ℝ}
    (hvar : L * (n : ℝ) ≤ ∑ i : Fin n, (1 - maxModProb (p i) s))
    (hsep : ∀ k : ℤ, k.natAbs ≤ t → ¬((s : ℤ) ∣ k) →
      1 / ((t : ℝ) ^ 4) ≤ Real.sin (Real.pi * (k : ℝ) * (|θ| / (2 * Real.pi))) ^ 2) :
    ‖∏ i : Fin n, charFun (p i) θ‖ ≤ Real.exp (-(L * (n : ℝ) / (t : ℝ) ^ 4)) := by
  have h1 := norm_prod_charFun_le_exp (s := s) hs p θ (1 / (t : ℝ) ^ 4) (by positivity)
    (fun u v hne => by
      have hndvd : ¬((s : ℤ) ∣ ((u.1 : ℤ) - (v.1 : ℤ))) := by
        intro hdvd; apply hne
        have hmod : ((u.1 : ℤ) : ℤ) % (s : ℤ) = ((v.1 : ℤ) : ℤ) % (s : ℤ) :=
          (Int.modEq_iff_dvd.mpr hdvd).symm
        exact_mod_cast hmod
      have hsin_eq : Real.sin ((((u.1 : ℤ) - (v.1 : ℤ) : ℤ) : ℝ) * θ / 2) ^ 2 =
          Real.sin (Real.pi * (((u.1 : ℤ) - (v.1 : ℤ) : ℤ) : ℝ) *
            (|θ| / (2 * Real.pi))) ^ 2 := by
        have harg : |((((u.1 : ℤ) - (v.1 : ℤ) : ℤ) : ℝ) * θ / 2)| =
            |(Real.pi * (((u.1 : ℤ) - (v.1 : ℤ) : ℤ) : ℝ) * (|θ| / (2 * Real.pi)))| := by
          simp only [abs_div, abs_mul, abs_abs, abs_of_pos Real.pi_pos,
            abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
          field_simp
        rw [← sq_abs (Real.sin _), ← sq_abs (Real.sin _)]
        congr 1
        rw [abs_sin_eq_abs_sin_abs ((((u.1 : ℤ) - (v.1 : ℤ) : ℤ) : ℝ) * θ / 2), harg,
          ← abs_sin_eq_abs_sin_abs]
      rw [hsin_eq]
      exact hsep ((u.1 : ℤ) - (v.1 : ℤ)) (by have := u.isLt; have := v.isLt; omega) hndvd)
  refine le_trans h1 (Real.exp_le_exp.mpr ?_)
  have : 1 / (t : ℝ) ^ 4 * (L * (n : ℝ)) ≤
      1 / (t : ℝ) ^ 4 * ∑ i : Fin n, (1 - maxModProb (p i) s) :=
    mul_le_mul_of_nonneg_left hvar (by positivity)
  have hrew : -(L * (n : ℝ) / (t : ℝ) ^ 4) = -(1 / (t : ℝ) ^ 4 * (L * (n : ℝ))) := by ring
  linarith

private theorem norm_prod_charFun_near_zero_le {n t s : ℕ} (ht : 1 ≤ t) (hs : 1 ≤ s)
    (p : Fin n → PMF (Fin (t + 1))) {L θ : ℝ} (hθ : |θ| ≤ Real.pi / (t : ℝ))
    (hvar : L * (n : ℝ) ≤ ∑ i : Fin n, (1 - maxModProb (p i) s)) :
    ‖∏ i : Fin n, charFun (p i) θ‖ ≤ Real.exp (-(L * (n : ℝ) / Real.pi ^ 2) * θ ^ 2) := by
  have h1 := norm_prod_charFun_le_exp (s := s) hs p θ (θ ^ 2 / Real.pi ^ 2) (by positivity)
    (fun u v hne => by
      have hk0 : ((u.1 : ℤ) - (v.1 : ℤ)) ≠ 0 := fun h0 => hne (congrArg (· % s) (by omega))
      exact sin_sq_near_zero_ge ht hθ (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hk0))
        (by have := u.isLt; have := v.isLt; omega))
  refine le_trans h1 (Real.exp_le_exp.mpr ?_)
  have hrew : -(L * (n : ℝ) / Real.pi ^ 2) * θ ^ 2 = -(θ ^ 2 / Real.pi ^ 2) * (L * (n : ℝ)) := by
    ring
  rw [hrew]
  linarith [mul_le_mul_of_nonneg_left hvar (by positivity : 0 ≤ θ ^ 2 / Real.pi ^ 2)]

private theorem integral_abs_near_zero_pair {g : ℝ → ℝ} {b c0 M : ℝ}
    (hb : 0 ≤ b) (hc0 : 0 < c0) (hM : 0 ≤ M)
    (hnear : ∀ θ : ℝ, |θ| ≤ b → |g θ| ≤ M * |θ| * Real.exp (-c0 * θ ^ 2)) :
    |∫ θ in (0 : ℝ)..b, g θ| ≤ M / (2 * c0) ∧ |∫ θ in (-b)..(0 : ℝ), g θ| ≤ M / (2 * c0) := by
  constructor
  · have h1 := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume) hb
      (Filter.Eventually.of_forall (fun θ hθ => by
        rw [Real.norm_eq_abs]
        have h := hnear θ (by rw [abs_of_pos hθ.1]; exact hθ.2)
        simpa [abs_of_pos hθ.1, mul_assoc] using h))
      ((by fun_prop : Continuous
        (fun θ : ℝ => M * (θ * Real.exp (-c0 * θ ^ 2)))).intervalIntegrable 0 b)
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul] at h1
    refine le_trans h1 ?_
    have := mul_le_mul_of_nonneg_left (integral_mul_exp_neg_sq_le hc0 hb) hM
    linarith [show M * (1 / (2 * c0)) = M / (2 * c0) by ring]
  · have h1 := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume)
      (by linarith : -b ≤ (0 : ℝ))
      (Filter.Eventually.of_forall (fun θ hθ => by
        rw [Real.norm_eq_abs]
        have h := hnear θ (by rw [abs_of_nonpos hθ.2]; linarith [hθ.1])
        simpa [abs_of_nonpos hθ.2, mul_assoc] using h))
      ((by fun_prop : Continuous
        (fun θ : ℝ => M * ((-θ) * Real.exp (-c0 * θ ^ 2)))).intervalIntegrable (-b) 0)
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul] at h1
    refine le_trans h1 ?_
    have := mul_le_mul_of_nonneg_left (integral_neg_mul_exp_neg_sq_le hc0 hb) hM
    linarith [show M * (1 / (2 * c0)) = M / (2 * c0) by ring]

/-- Lemma 3.6 (`lem:comp_llt`, `[kane2024locally2, Thm. A.1]`, general `Δ` case for `t ≥ 2`):
if `∑_i (1 - p_{s, i}) ≥ L * n` for all `s ∈ {2..t}`, then for all `x, Δ : ℤ`,
`|Pr[∑ X_i = x] - Pr[∑ X_i = x + Δ]| ≤ ((π / 2 + 2 * t^4) / L) * (|Δ| / n)`. -/
theorem comp_llt_general {n t : ℕ} (hn : 1 ≤ n) (ht : 2 ≤ t)
    (p : Fin n → PMF (Fin (t + 1))) {L : ℝ} (hL : 0 < L)
    (hvar : ∀ s : ℕ, 2 ≤ s → s ≤ t →
      L * (n : ℝ) ≤ ∑ i : Fin n, (1 - maxModProb (p i) s))
    (x Δ : ℤ) :
    |((pi p).toOuterMeasure {ω | (∑ i : Fin n, (ω i).1 : ℤ) = x}).toReal -
      ((pi p).toOuterMeasure {ω | (∑ i : Fin n, (ω i).1 : ℤ) = x + Δ}).toReal| ≤
      ((Real.pi / 2 + 2 * (t : ℝ) ^ 4) / L) * (|(Δ : ℝ)| / (n : ℝ)) := by
  by_cases hΔ : Δ = 0
  · subst hΔ; simp
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  have hΔ_ge1 : (1 : ℝ) ≤ |(Δ : ℝ)| := by exact_mod_cast Int.one_le_abs hΔ
  rw [prob_sub_eq_fourier_integral p x Δ, abs_div,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  let g : ℝ → ℝ := fun θ =>
    ((∏ i : Fin n, charFun (p i) θ) *
      Complex.exp ((-(x : ℝ) * θ : ℝ) * Complex.I) *
      (1 - Complex.exp ((-(Δ : ℝ) * θ : ℝ) * Complex.I))).re
  have hg_cont : Continuous g := by
    simp only [g, charFun]; fun_prop
  have hg_bound : ∀ θ : ℝ, |g θ| ≤
      ‖∏ i : Fin n, charFun (p i) θ‖ * (2 * |Real.sin ((Δ : ℝ) * θ / 2)|) := by
    intro θ
    calc
      |g θ| ≤ ‖(∏ i : Fin n, charFun (p i) θ) *
          Complex.exp ((-(x : ℝ) * θ : ℝ) * Complex.I) *
          (1 - Complex.exp ((-(Δ : ℝ) * θ : ℝ) * Complex.I))‖ := Complex.abs_re_le_norm _
      _ = ‖∏ i : Fin n, charFun (p i) θ‖ * 1 * (2 * |Real.sin ((Δ : ℝ) * θ / 2)|) := by
            rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, neg_mul,
              norm_one_sub_exp_neg_mul_I]
      _ = _ := by rw [mul_one]
  let b : ℝ := Real.pi / (t : ℝ)
  have hb_pos : 0 < b := by positivity
  have hb_le : b ≤ Real.pi := by
    simp only [b]; exact div_le_self Real.pi_pos.le (by exact_mod_cast (show 1 ≤ t by omega))
  -- Split `∫_{-π}^π g` into `[-π, -b]`, `[-b, 0]`, `[0, b]`, `[b, π]`.
  have hsplit : ∫ θ in (-Real.pi)..Real.pi, g θ =
      (∫ θ in (-Real.pi)..(-b), g θ) + (∫ θ in (-b)..(0 : ℝ), g θ) +
      (∫ θ in (0 : ℝ)..b, g θ) + (∫ θ in b..Real.pi, g θ) := by
    have h1 := (intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) (-Real.pi) (-b))
      (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) (-b) 0)).symm
    have h2 := (intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) (-Real.pi) 0)
      (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 b)).symm
    have h3 := (intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) (-Real.pi) b)
      (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) b Real.pi)).symm
    linarith
  let c0 : ℝ := L * (n : ℝ) / Real.pi ^ 2
  have hc0_pos : 0 < c0 := by positivity
  -- Near-zero pointwise bound on `[-b, b]`.
  have hnear : ∀ θ : ℝ, |θ| ≤ b → |g θ| ≤ |(Δ : ℝ)| * |θ| * Real.exp (-c0 * θ ^ 2) := by
    intro θ hθ
    have hφ : ‖∏ i : Fin n, charFun (p i) θ‖ ≤ Real.exp (-c0 * θ ^ 2) :=
      norm_prod_charFun_near_zero_le (by omega) (by norm_num) p hθ (hvar 2 le_rfl ht)
    have hsin : 2 * |Real.sin ((Δ : ℝ) * θ / 2)| ≤ |(Δ : ℝ)| * |θ| := by
      have h1 := Real.abs_sin_le_abs (x := (Δ : ℝ) * θ / 2)
      rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
      linarith
    calc
      |g θ| ≤ ‖∏ i : Fin n, charFun (p i) θ‖ * (2 * |Real.sin ((Δ : ℝ) * θ / 2)|) := hg_bound θ
      _ ≤ Real.exp (-c0 * θ ^ 2) * (|(Δ : ℝ)| * |θ|) :=
            mul_le_mul hφ hsin (by positivity) (Real.exp_nonneg _)
      _ = |(Δ : ℝ)| * |θ| * Real.exp (-c0 * θ ^ 2) := by ring
  -- Away-from-zero pointwise bound on `b < |θ| ≤ π`.
  have hfar : ∀ θ : ℝ, b < |θ| → |θ| ≤ Real.pi →
      |g θ| ≤ 2 * Real.exp (-(L * (n : ℝ) / (t : ℝ) ^ 4)) := by
    intro θ hθ_lo hθ_hi
    let α : ℝ := |θ| / (2 * Real.pi)
    have hα_lo : 1 / (2 * (t : ℝ)) < α := by
      simp only [α, b] at hθ_lo ⊢
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have : (Real.pi / (t : ℝ)) * (2 * (t : ℝ)) = 2 * Real.pi := by field_simp
      nlinarith [Real.pi_pos]
    have hα_hi : α ≤ 1 / 2 := by
      simp only [α]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    obtain ⟨s, hs2, hst, _, hsep⟩ := exists_mod_sin_sq_ge ht hα_lo hα_hi
    have hφ : ‖∏ i : Fin n, charFun (p i) θ‖ ≤ Real.exp (-(L * (n : ℝ) / (t : ℝ) ^ 4)) :=
      norm_prod_charFun_sep_le (by omega) p (hvar s hs2 hst) hsep
    have hsin2 : 2 * |Real.sin ((Δ : ℝ) * θ / 2)| ≤ 2 := by
      have := Real.abs_sin_le_one ((Δ : ℝ) * θ / 2); linarith
    calc
      |g θ| ≤ ‖∏ i : Fin n, charFun (p i) θ‖ * (2 * |Real.sin ((Δ : ℝ) * θ / 2)|) := hg_bound θ
      _ ≤ Real.exp (-(L * (n : ℝ) / (t : ℝ) ^ 4)) * 2 :=
            mul_le_mul hφ hsin2 (by positivity) (Real.exp_nonneg _)
      _ = 2 * Real.exp (-(L * (n : ℝ) / (t : ℝ) ^ 4)) := by ring
  -- Bound each of the 4 integrals.
  obtain ⟨hI3, hI2⟩ := integral_abs_near_zero_pair hb_pos.le hc0_pos (abs_nonneg _) hnear
  have hI4 : |∫ θ in b..Real.pi, g θ| ≤ 2 * Real.pi * Real.exp (-(L * (n : ℝ) / (t : ℝ) ^ 4)) := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := b) (b := Real.pi)
      (C := 2 * Real.exp (-(L * (n : ℝ) / (t : ℝ) ^ 4))) (fun θ hθ => by
        rw [Set.uIoc_of_le hb_le] at hθ
        rw [Real.norm_eq_abs]
        exact hfar θ (by rw [abs_of_pos (lt_trans hb_pos hθ.1)]; exact hθ.1)
          (by rw [abs_of_pos (lt_trans hb_pos hθ.1)]; exact hθ.2))
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hb_le)] at h1
    refine le_trans h1 ?_
    nlinarith [Real.exp_nonneg (-(L * (n : ℝ) / (t : ℝ) ^ 4))]
  have hI1 : |∫ θ in (-Real.pi)..(-b), g θ| ≤
      2 * Real.pi * Real.exp (-(L * (n : ℝ) / (t : ℝ) ^ 4)) := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := -Real.pi) (b := -b)
      (C := 2 * Real.exp (-(L * (n : ℝ) / (t : ℝ) ^ 4))) (fun θ hθ => by
        rw [Set.uIoc_of_le (by linarith)] at hθ
        rw [Real.norm_eq_abs]
        have hneg : θ < 0 := lt_of_le_of_lt hθ.2 (by linarith)
        by_cases hEq : θ = -b
        · subst hEq
          have hφ : ‖∏ i : Fin n, charFun (p i) (-b)‖ ≤ Real.exp (-c0 * (-b) ^ 2) :=
            norm_prod_charFun_near_zero_le (by omega) (by norm_num) p
              (by rw [abs_neg, abs_of_pos hb_pos]) (hvar 2 le_rfl ht)
          have hsin2 : 2 * |Real.sin ((Δ : ℝ) * (-b) / 2)| ≤ 2 := by
            have := Real.abs_sin_le_one ((Δ : ℝ) * (-b) / 2); linarith
          have h2 : |g (-b)| ≤ 2 * Real.exp (-c0 * (-b) ^ 2) := by
            calc
              |g (-b)| ≤ ‖∏ i : Fin n, charFun (p i) (-b)‖ *
                  (2 * |Real.sin ((Δ : ℝ) * (-b) / 2)|) := hg_bound (-b)
              _ ≤ Real.exp (-c0 * (-b) ^ 2) * 2 :=
                    mul_le_mul hφ hsin2 (by positivity) (Real.exp_nonneg _)
              _ = 2 * Real.exp (-c0 * (-b) ^ 2) := by ring
          refine le_trans h2 (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
          have hrew : -c0 * (-b) ^ 2 = -(L * (n : ℝ) / (t : ℝ) ^ 2) := by
            simp only [c0, b]; have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'; field_simp
          rw [hrew]
          have ht4 : (t : ℝ) ^ 2 ≤ (t : ℝ) ^ 4 := by
            have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (show 1 ≤ t by omega)
            exact pow_le_pow_right₀ ht1 (by norm_num)
          have := div_le_div_of_nonneg_left (by positivity : 0 ≤ L * (n : ℝ)) (by positivity) ht4
          linarith
        · exact hfar θ
            (by
              rw [abs_of_neg hneg]
              exact lt_of_le_of_ne (by linarith [hθ.2]) (fun h' => hEq (by linarith)))
            (by rw [abs_of_neg hneg]; linarith [hθ.1]))
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (by linarith : -Real.pi ≤ -b))] at h1
    refine le_trans h1 ?_
    nlinarith [Real.exp_nonneg (-(L * (n : ℝ) / (t : ℝ) ^ 4))]
  have hexp_inv : Real.exp (-(L * (n : ℝ) / (t : ℝ) ^ 4)) ≤ (t : ℝ) ^ 4 / (L * (n : ℝ)) :=
    exp_neg_div_le (by positivity) (by positivity)
  have htot : |∫ θ in (-Real.pi)..Real.pi, g θ| ≤
      |(Δ : ℝ)| / c0 + 4 * Real.pi * ((t : ℝ) ^ 4 / (L * (n : ℝ))) := by
    rw [hsplit]
    have htri := abs_add_le
      ((∫ θ in (-Real.pi)..(-b), g θ) + (∫ θ in (-b)..(0 : ℝ), g θ) + (∫ θ in (0 : ℝ)..b, g θ))
      (∫ θ in b..Real.pi, g θ)
    have htri2 := abs_add_le
      ((∫ θ in (-Real.pi)..(-b), g θ) + (∫ θ in (-b)..(0 : ℝ), g θ))
      (∫ θ in (0 : ℝ)..b, g θ)
    have htri3 := abs_add_le (∫ θ in (-Real.pi)..(-b), g θ) (∫ θ in (-b)..(0 : ℝ), g θ)
    have hhalf : |(Δ : ℝ)| / (2 * c0) + |(Δ : ℝ)| / (2 * c0) = |(Δ : ℝ)| / c0 := by ring
    nlinarith [Real.pi_pos]
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)]
  refine le_trans htot ?_
  have h1 : |(Δ : ℝ)| / c0 = Real.pi ^ 2 * |(Δ : ℝ)| / (L * (n : ℝ)) := by
    simp only [c0]; field_simp
  have h2 : 4 * Real.pi * ((t : ℝ) ^ 4 / (L * (n : ℝ))) ≤
      4 * Real.pi * ((t : ℝ) ^ 4 * |(Δ : ℝ)| / (L * (n : ℝ))) := by
    have : (t : ℝ) ^ 4 ≤ (t : ℝ) ^ 4 * |(Δ : ℝ)| := le_mul_of_one_le_right (by positivity) hΔ_ge1
    gcongr
  have h3 : ((Real.pi / 2 + 2 * (t : ℝ) ^ 4) / L) * (|(Δ : ℝ)| / (n : ℝ)) * (2 * Real.pi) =
      Real.pi ^ 2 * |(Δ : ℝ)| / (L * (n : ℝ)) +
      4 * Real.pi * ((t : ℝ) ^ 4 * |(Δ : ℝ)| / (L * (n : ℝ))) := by field_simp; ring
  linarith

/-- Lemma 3.6 (`lem:comp_llt`, `[kane2024locally2, Thm. A.1]`, even-`Δ` case for `t ≥ 3`):
if `∑_i (1 - p_{s, i}) ≥ L * n` for all `s ∈ {3..t}`, then for all `x : ℤ` and even `Δ : ℤ`,
`|Pr[∑ X_i = x] - Pr[∑ X_i = x + Δ]| ≤ ((π + 2 * t^4) / L) * (|Δ| / n)`. -/
theorem comp_llt_even {n t : ℕ} (hn : 1 ≤ n) (ht : 3 ≤ t)
    (p : Fin n → PMF (Fin (t + 1))) {L : ℝ} (hL : 0 < L)
    (hvar : ∀ s : ℕ, 3 ≤ s → s ≤ t →
      L * (n : ℝ) ≤ ∑ i : Fin n, (1 - maxModProb (p i) s))
    (x Δ : ℤ) (hΔeven : Even Δ) :
    |((pi p).toOuterMeasure {ω | (∑ i : Fin n, (ω i).1 : ℤ) = x}).toReal -
      ((pi p).toOuterMeasure {ω | (∑ i : Fin n, (ω i).1 : ℤ) = x + Δ}).toReal| ≤
      ((Real.pi + 2 * (t : ℝ) ^ 4) / L) * (|(Δ : ℝ)| / (n : ℝ)) := by
  by_cases hΔ : Δ = 0
  · subst hΔ; simp
  rcases hΔeven with ⟨m, rfl⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  have hΔ_ge1 : (1 : ℝ) ≤ |((m + m : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hΔ
  rw [prob_sub_eq_fourier_integral p x (m + m), abs_div,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  let g : ℝ → ℝ := fun θ =>
    ((∏ i : Fin n, charFun (p i) θ) *
      Complex.exp ((-(x : ℝ) * θ : ℝ) * Complex.I) *
      (1 - Complex.exp ((-((m + m : ℤ) : ℝ) * θ : ℝ) * Complex.I))).re
  have hg_cont : Continuous g := by simp only [g, charFun]; fun_prop
  have hg_bound : ∀ θ : ℝ, |g θ| ≤
      ‖∏ i : Fin n, charFun (p i) θ‖ * (2 * |Real.sin (((m + m : ℤ) : ℝ) * θ / 2)|) := by
    intro θ
    calc
      |g θ| ≤ ‖(∏ i : Fin n, charFun (p i) θ) *
          Complex.exp ((-(x : ℝ) * θ : ℝ) * Complex.I) *
          (1 - Complex.exp ((-((m + m : ℤ) : ℝ) * θ : ℝ) * Complex.I))‖ := Complex.abs_re_le_norm _
      _ = ‖∏ i : Fin n, charFun (p i) θ‖ * 1 * (2 * |Real.sin (((m + m : ℤ) : ℝ) * θ / 2)|) := by
            rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, neg_mul,
              norm_one_sub_exp_neg_mul_I]
      _ = _ := by rw [mul_one]
  let b : ℝ := Real.pi / (t : ℝ)
  let b2 : ℝ := Real.pi / (2 * (t : ℝ))
  have hb_pos : 0 < b := by positivity
  have hb2_pos : 0 < b2 := by positivity
  have hmid_lt : b < Real.pi - b2 := by
    simp only [b, b2]
    have ht3 : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    have : Real.pi / (t : ℝ) + Real.pi / (2 * (t : ℝ)) = 3 * Real.pi / (2 * (t : ℝ)) := by
      field_simp; ring
    have hle : 3 * Real.pi / (2 * (t : ℝ)) ≤ Real.pi / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [Real.pi_pos]
    linarith [Real.pi_pos]
  let c0 : ℝ := L * (n : ℝ) / Real.pi ^ 2
  have hc0_pos : 0 < c0 := by positivity
  -- Near-zero pointwise bound (`|θ| ≤ b`), using `s = 3`.
  have hnear0 : ∀ θ : ℝ, |θ| ≤ b → |g θ| ≤ |((m + m : ℤ) : ℝ)| * |θ| * Real.exp (-c0 * θ ^ 2) := by
    intro θ hθ
    have hφ : ‖∏ i : Fin n, charFun (p i) θ‖ ≤ Real.exp (-c0 * θ ^ 2) :=
      norm_prod_charFun_near_zero_le (by omega) (by norm_num) p hθ (hvar 3 le_rfl ht)
    have hsin : 2 * |Real.sin (((m + m : ℤ) : ℝ) * θ / 2)| ≤ |((m + m : ℤ) : ℝ)| * |θ| := by
      have h1 := Real.abs_sin_le_abs (x := ((m + m : ℤ) : ℝ) * θ / 2)
      rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
      linarith
    calc
      |g θ| ≤ ‖∏ i : Fin n, charFun (p i) θ‖ * (2 * |Real.sin (((m + m : ℤ) : ℝ) * θ / 2)|) :=
        hg_bound θ
      _ ≤ Real.exp (-c0 * θ ^ 2) * (|((m + m : ℤ) : ℝ)| * |θ|) :=
            mul_le_mul hφ hsin (by positivity) (Real.exp_nonneg _)
      _ = |((m + m : ℤ) : ℝ)| * |θ| * Real.exp (-c0 * θ ^ 2) := by ring
  -- Near-`±π` pointwise bound (`π - b2 ≤ |θ| ≤ π`), using `s = 3` and `Δ = 2m` even.
  have hnearPi : ∀ θ : ℝ, Real.pi - b2 ≤ |θ| → |θ| ≤ Real.pi →
      |g θ| ≤ |((m + m : ℤ) : ℝ)| * (Real.pi - |θ|) * Real.exp (-c0 * (Real.pi - |θ|) ^ 2) := by
    intro θ hθ_lo hθ_hi
    have hφ : ‖∏ i : Fin n, charFun (p i) θ‖ ≤ Real.exp (-c0 * (Real.pi - |θ|) ^ 2) := by
      have h1 := norm_prod_charFun_le_exp (s := 3) (by norm_num) p θ
        ((Real.pi - |θ|) ^ 2 / Real.pi ^ 2) (by positivity) (fun u v hne => by
          have hk0 : ((u.1 : ℤ) - (v.1 : ℤ)) ≠ 0 := fun h0 =>
            hne (congrArg (· % 3) (by omega))
          exact sin_sq_near_pi_ge (by omega) hθ_lo hθ_hi
            (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hk0)) (by omega))
      refine le_trans h1 (Real.exp_le_exp.mpr ?_)
      have hvar3 := hvar 3 le_rfl ht
      have hrew : -c0 * (Real.pi - |θ|) ^ 2 =
          -((Real.pi - |θ|) ^ 2 / Real.pi ^ 2) * (L * (n : ℝ)) := by simp only [c0]; ring
      rw [hrew]
      linarith [mul_le_mul_of_nonneg_left hvar3
        (by positivity : 0 ≤ (Real.pi - |θ|) ^ 2 / Real.pi ^ 2)]
    have hsin : 2 * |Real.sin (((m + m : ℤ) : ℝ) * θ / 2)| ≤
        |((m + m : ℤ) : ℝ)| * (Real.pi - |θ|) := by
      have harg : ((m + m : ℤ) : ℝ) * θ / 2 = (m : ℝ) * θ := by push_cast; ring
      rw [harg]
      have hsin_eq : |Real.sin ((m : ℝ) * θ)| = |Real.sin ((m : ℝ) * (Real.pi - |θ|))| := by
        have h1 : |Real.sin ((m : ℝ) * θ)| = |Real.sin ((m : ℝ) * |θ|)| := by
          rcases le_or_gt 0 θ with h0 | h0
          · rw [abs_of_nonneg h0]
          · rw [abs_of_neg h0, mul_neg, Real.sin_neg, abs_neg]
        rw [h1]
        have h2 : (m : ℝ) * |θ| = -((m : ℝ) * (Real.pi - |θ|)) + (m : ℤ) * Real.pi := by ring
        rw [h2, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul,
          Real.sin_neg, abs_neg]
      rw [hsin_eq]
      have hle := Real.abs_sin_le_abs (x := (m : ℝ) * (Real.pi - |θ|))
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hθ_hi)] at hle
      have hm2 : |((m + m : ℤ) : ℝ)| = 2 * |(m : ℝ)| := by
        push_cast; rw [← two_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [hm2]
      linarith
    calc
      |g θ| ≤ ‖∏ i : Fin n, charFun (p i) θ‖ * (2 * |Real.sin (((m + m : ℤ) : ℝ) * θ / 2)|) :=
        hg_bound θ
      _ ≤ Real.exp (-c0 * (Real.pi - |θ|) ^ 2) * (|((m + m : ℤ) : ℝ)| * (Real.pi - |θ|)) :=
            mul_le_mul hφ hsin (by positivity) (Real.exp_nonneg _)
      _ = |((m + m : ℤ) : ℝ)| * (Real.pi - |θ|) * Real.exp (-c0 * (Real.pi - |θ|) ^ 2) := by ring
  -- Middle region pointwise bound (`b < |θ| < π - b2`), using `s ∈ {3..t}`.
  have hmid : ∀ θ : ℝ, b < |θ| → |θ| < Real.pi - b2 →
      |g θ| ≤ 2 * Real.exp (-(L * (n : ℝ) / (t : ℝ) ^ 4)) := by
    intro θ hθ_lo hθ_hi
    let α : ℝ := |θ| / (2 * Real.pi)
    have hα_lo : 1 / (2 * (t : ℝ)) < α := by
      simp only [α, b] at hθ_lo ⊢
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have : (Real.pi / (t : ℝ)) * (2 * (t : ℝ)) = 2 * Real.pi := by field_simp
      nlinarith [Real.pi_pos]
    have hα_lt : α < 1 / 2 - 1 / (4 * (t : ℝ)) := by
      simp only [α, b2] at hθ_hi ⊢
      rw [div_lt_iff₀ (by positivity)]
      have hrew : (1 / 2 - 1 / (4 * (t : ℝ))) * (2 * Real.pi) =
          Real.pi - Real.pi / (2 * (t : ℝ)) := by field_simp; ring
      linarith
    have hα_hi : α ≤ 1 / 2 := by linarith [show 0 < 1 / (4 * (t : ℝ)) by positivity]
    obtain ⟨s, _, hst, hs3_fn, hsep⟩ := exists_mod_sin_sq_ge (by omega) hα_lo hα_hi
    have hs3 : 3 ≤ s := hs3_fn ht hα_lt
    have hφ : ‖∏ i : Fin n, charFun (p i) θ‖ ≤ Real.exp (-(L * (n : ℝ) / (t : ℝ) ^ 4)) :=
      norm_prod_charFun_sep_le (by omega) p (hvar s hs3 hst) hsep
    have hsin2 : 2 * |Real.sin (((m + m : ℤ) : ℝ) * θ / 2)| ≤ 2 := by
      have := Real.abs_sin_le_one (((m + m : ℤ) : ℝ) * θ / 2); linarith
    calc
      |g θ| ≤ ‖∏ i : Fin n, charFun (p i) θ‖ * (2 * |Real.sin (((m + m : ℤ) : ℝ) * θ / 2)|) :=
        hg_bound θ
      _ ≤ Real.exp (-(L * (n : ℝ) / (t : ℝ) ^ 4)) * 2 :=
            mul_le_mul hφ hsin2 (by positivity) (Real.exp_nonneg _)
      _ = 2 * Real.exp (-(L * (n : ℝ) / (t : ℝ) ^ 4)) := by ring
  -- Also handle the two isolated endpoints `±(π - b2)` and `±b` via continuity!
  have hmid_closed : ∀ θ : ℝ, b ≤ |θ| → |θ| ≤ Real.pi - b2 →
      |g θ| ≤ 2 * Real.exp (-(L * (n : ℝ) / (t : ℝ) ^ 4)) := by
    intro θ hlo hhi
    -- Closure of `(b, π - b2)` via continuity of `|g|`.
    by_cases h1 : b < |θ| ∧ |θ| < Real.pi - b2
    · exact hmid θ h1.1 h1.2
    · -- Approximate `θ` from inside `(b, π - b2)` (or `(-(π - b2), -b)`).
      have hlim : Filter.Tendsto (fun k : ℕ =>
          if 0 ≤ θ then
            if θ = b then b + (Real.pi - b2 - b) / ((k : ℝ) + 2)
            else Real.pi - b2 - (Real.pi - b2 - b) / ((k : ℝ) + 2)
          else
            if θ = -b then -b - (Real.pi - b2 - b) / ((k : ℝ) + 2)
            else -(Real.pi - b2) + (Real.pi - b2 - b) / ((k : ℝ) + 2))
          Filter.atTop (nhds θ) := by
        have hzero : Filter.Tendsto (fun k : ℕ => (Real.pi - b2 - b) / ((k : ℝ) + 2))
            Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop
            (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
        by_cases hpos : 0 ≤ θ
        · rw [abs_of_nonneg hpos] at hlo hhi h1
          have hcase : θ = b ∨ θ = Real.pi - b2 := by
            by_contra hc; push Not at hc
            exact h1 ⟨lt_of_le_of_ne hlo hc.1.symm, lt_of_le_of_ne hhi hc.2⟩
          rcases hcase with rfl | rfl
          · simpa [hpos] using hzero.const_add b
          · have hne : Real.pi - b2 ≠ b := hmid_lt.ne'
            simpa [hpos, hne] using hzero.const_sub (Real.pi - b2)
        · push Not at hpos
          rw [abs_of_neg hpos] at hlo hhi h1
          have hcase : θ = -b ∨ θ = -(Real.pi - b2) := by
            by_contra hc; push Not at hc
            exact h1 ⟨lt_of_le_of_ne hlo (by intro h'; exact hc.1 (by linarith)),
              lt_of_le_of_ne hhi (by intro h'; exact hc.2 (by linarith))⟩
          rcases hcase with rfl | rfl
          · have hnot0 : ¬(0 ≤ -b) := by linarith
            simpa [hnot0] using hzero.const_sub (-b)
          · have hnot0 : ¬(0 ≤ -(Real.pi - b2)) := by linarith
            have hne : -(Real.pi - b2) ≠ -b := by linarith
            have hlim' := hzero.const_add (-(Real.pi - b2))
            rw [add_zero] at hlim'
            convert hlim' using 1
            ext k; simp only [hnot0, hne, ↓reduceIte]
      refine le_of_tendsto (hg_cont.abs.continuousAt.tendsto.comp hlim)
        (Filter.Eventually.of_forall (fun k => ?_))
      have hd_pos : 0 < (Real.pi - b2 - b) / ((k : ℝ) + 2) := div_pos (by linarith) (by positivity)
      have hd_lt : (Real.pi - b2 - b) / ((k : ℝ) + 2) < Real.pi - b2 - b := by
        rw [div_lt_iff₀ (by positivity)]
        have : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        nlinarith
      by_cases hpos : 0 ≤ θ
      · simp only [hpos, ↓reduceIte]
        split_ifs
        · exact hmid _ (by rw [abs_of_pos (by linarith)]; linarith)
            (by rw [abs_of_pos (by linarith)]; linarith)
        · exact hmid _ (by rw [abs_of_pos (by linarith)]; linarith)
            (by rw [abs_of_pos (by linarith)]; linarith)
      · simp only [hpos, ↓reduceIte]
        split_ifs
        · exact hmid _ (by rw [abs_of_neg (by linarith)]; linarith)
            (by rw [abs_of_neg (by linarith)]; linarith)
        · exact hmid _ (by rw [abs_of_neg (by linarith)]; linarith)
            (by rw [abs_of_neg (by linarith)]; linarith)
  -- Split `∫_{-π}^π g` into 6 intervals: `[-π, -π+b2]`, `[-π+b2, -b]`, `[-b, 0]`, `[0, b]`,
  -- `[b, π-b2]`, `[π-b2, π]`.
  have hsplit : ∫ θ in (-Real.pi)..Real.pi, g θ =
      (∫ θ in (-Real.pi)..(-Real.pi + b2), g θ) +
      (∫ θ in (-Real.pi + b2)..(-b), g θ) +
      (∫ θ in (-b)..(0 : ℝ), g θ) +
      (∫ θ in (0 : ℝ)..b, g θ) +
      (∫ θ in b..(Real.pi - b2), g θ) +
      (∫ θ in (Real.pi - b2)..Real.pi, g θ) := by
    have h1 := (intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) (-Real.pi) (-Real.pi + b2))
      (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) (-Real.pi + b2) (-b))).symm
    have h2 := (intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) (-Real.pi) (-b))
      (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) (-b) 0)).symm
    have h3 := (intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) (-Real.pi) 0)
      (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 b)).symm
    have h4 := (intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) (-Real.pi) b)
      (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) b (Real.pi - b2))).symm
    have h5 := (intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) (-Real.pi) (Real.pi - b2))
      (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) (Real.pi - b2) Real.pi)).symm
    linarith
  obtain ⟨hI4, hI3⟩ := integral_abs_near_zero_pair hb_pos.le hc0_pos (abs_nonneg _) hnear0
  have hI6 : |∫ θ in (Real.pi - b2)..Real.pi, g θ| ≤ |((m + m : ℤ) : ℝ)| / (2 * c0) := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume)
      (by linarith) (Filter.Eventually.of_forall (fun θ hθ => by
        rw [Real.norm_eq_abs]
        have hpos : 0 < θ := lt_trans (lt_trans hb_pos hmid_lt) hθ.1
        have h := hnearPi θ (by rw [abs_of_pos hpos]; exact hθ.1.le)
          (by rw [abs_of_pos hpos]; exact hθ.2)
        simpa [abs_of_pos hpos, mul_assoc] using h))
      ((by fun_prop : Continuous (fun θ : ℝ => |((m + m : ℤ) : ℝ)| *
        ((Real.pi - θ) * Real.exp (-c0 * (Real.pi - θ) ^ 2)))).intervalIntegrable
        (Real.pi - b2) Real.pi)
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul] at h1
    refine le_trans h1 ?_
    have := mul_le_mul_of_nonneg_left (integral_pi_sub_mul_exp_le hc0_pos hb2_pos.le)
      (abs_nonneg ((m + m : ℤ) : ℝ))
    linarith [show |((m + m : ℤ) : ℝ)| * (1 / (2 * c0)) = |((m + m : ℤ) : ℝ)| / (2 * c0) by ring]
  have hI1 : |∫ θ in (-Real.pi)..(-Real.pi + b2), g θ| ≤ |((m + m : ℤ) : ℝ)| / (2 * c0) := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume)
      (by linarith) (Filter.Eventually.of_forall (fun θ hθ => by
        rw [Real.norm_eq_abs]
        have hneg : θ < 0 := lt_of_le_of_lt hθ.2 (by linarith)
        have h := hnearPi θ (by rw [abs_of_neg hneg]; linarith [hθ.2])
          (by rw [abs_of_neg hneg]; linarith [hθ.1])
        have hsub : Real.pi - |θ| = Real.pi + θ := by rw [abs_of_neg hneg]; ring
        simpa [hsub, mul_assoc] using h))
      ((by fun_prop : Continuous (fun θ : ℝ => |((m + m : ℤ) : ℝ)| *
        ((Real.pi + θ) * Real.exp (-c0 * (Real.pi + θ) ^ 2)))).intervalIntegrable
        (-Real.pi) (-Real.pi + b2))
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul] at h1
    refine le_trans h1 ?_
    have := mul_le_mul_of_nonneg_left (integral_pi_add_mul_exp_le hc0_pos hb2_pos.le)
      (abs_nonneg ((m + m : ℤ) : ℝ))
    linarith [show |((m + m : ℤ) : ℝ)| * (1 / (2 * c0)) = |((m + m : ℤ) : ℝ)| / (2 * c0) by ring]
  have hI5 : |∫ θ in b..(Real.pi - b2), g θ| ≤
      2 * Real.pi * Real.exp (-(L * (n : ℝ) / (t : ℝ) ^ 4)) := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := b) (b := Real.pi - b2)
      (C := 2 * Real.exp (-(L * (n : ℝ) / (t : ℝ) ^ 4))) (fun θ hθ => by
        rw [Set.uIoc_of_le hmid_lt.le] at hθ
        rw [Real.norm_eq_abs]
        exact hmid_closed θ (by rw [abs_of_pos (lt_trans hb_pos hθ.1)]; exact hθ.1.le)
          (by rw [abs_of_pos (lt_trans hb_pos hθ.1)]; exact hθ.2))
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hmid_lt.le)] at h1
    refine le_trans h1 ?_
    nlinarith [Real.exp_nonneg (-(L * (n : ℝ) / (t : ℝ) ^ 4))]
  have hI2 : |∫ θ in (-Real.pi + b2)..(-b), g θ| ≤
      2 * Real.pi * Real.exp (-(L * (n : ℝ) / (t : ℝ) ^ 4)) := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := -Real.pi + b2) (b := -b)
      (C := 2 * Real.exp (-(L * (n : ℝ) / (t : ℝ) ^ 4))) (fun θ hθ => by
        rw [Set.uIoc_of_le (by linarith)] at hθ
        rw [Real.norm_eq_abs]
        have hneg : θ < 0 := lt_of_le_of_lt hθ.2 (by linarith)
        exact hmid_closed θ (by rw [abs_of_neg hneg]; linarith [hθ.2])
          (by rw [abs_of_neg hneg]; linarith [hθ.1]))
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (by linarith : -Real.pi + b2 ≤ -b))] at h1
    refine le_trans h1 ?_
    nlinarith [Real.exp_nonneg (-(L * (n : ℝ) / (t : ℝ) ^ 4))]
  have hexp_inv : Real.exp (-(L * (n : ℝ) / (t : ℝ) ^ 4)) ≤ (t : ℝ) ^ 4 / (L * (n : ℝ)) :=
    exp_neg_div_le (by positivity) (by positivity)
  have htot : |∫ θ in (-Real.pi)..Real.pi, g θ| ≤
      2 * |((m + m : ℤ) : ℝ)| / c0 + 4 * Real.pi * ((t : ℝ) ^ 4 / (L * (n : ℝ))) := by
    rw [hsplit]
    have hsum6 : ∀ a1 a2 a3 a4 a5 a6 : ℝ,
        |a1 + a2 + a3 + a4 + a5 + a6| ≤ |a1| + |a2| + |a3| + |a4| + |a5| + |a6| := by
      intro a1 a2 a3 a4 a5 a6
      linarith [abs_add_le (a1 + a2 + a3 + a4 + a5) a6, abs_add_le (a1 + a2 + a3 + a4) a5,
        abs_add_le (a1 + a2 + a3) a4, abs_add_le (a1 + a2) a3, abs_add_le a1 a2]
    have h4half : |((m + m : ℤ) : ℝ)| / (2 * c0) + |((m + m : ℤ) : ℝ)| / (2 * c0) +
        |((m + m : ℤ) : ℝ)| / (2 * c0) + |((m + m : ℤ) : ℝ)| / (2 * c0) =
        2 * |((m + m : ℤ) : ℝ)| / c0 := by ring
    refine le_trans (hsum6 _ _ _ _ _ _) ?_
    nlinarith [Real.pi_pos]
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)]
  refine le_trans htot ?_
  have h1 : 2 * |((m + m : ℤ) : ℝ)| / c0 =
      2 * Real.pi ^ 2 * |((m + m : ℤ) : ℝ)| / (L * (n : ℝ)) := by
    simp only [c0]; field_simp
  have h2 : 4 * Real.pi * ((t : ℝ) ^ 4 / (L * (n : ℝ))) ≤
      4 * Real.pi * ((t : ℝ) ^ 4 * |((m + m : ℤ) : ℝ)| / (L * (n : ℝ))) := by
    have : (t : ℝ) ^ 4 ≤ (t : ℝ) ^ 4 * |((m + m : ℤ) : ℝ)| :=
      le_mul_of_one_le_right (by positivity) hΔ_ge1
    gcongr
  have h3 : ((Real.pi + 2 * (t : ℝ) ^ 4) / L) * (|((m + m : ℤ) : ℝ)| / (n : ℝ)) * (2 * Real.pi) =
      2 * Real.pi ^ 2 * |((m + m : ℤ) : ℝ)| / (L * (n : ℝ)) +
      4 * Real.pi * ((t : ℝ) ^ 4 * |((m + m : ℤ) : ℝ)| / (L * (n : ℝ))) := by field_simp; ring
  linarith

/-! ### Witnesses for `## Formalization Notes` (boundary cases of Lemma 3.6) -/

private theorem pure_zero_sum_prob {n t : ℕ} (k : ℤ) :
    ((pi (fun _ : Fin n => _root_.PMF.pure (⟨0, Nat.succ_pos t⟩ : Fin (t + 1)))).toOuterMeasure
      {ω | (∑ i : Fin n, (ω i).1 : ℤ) = k}).toReal = if (0 : ℤ) = k then 1 else 0 := by
  let z : Fin n → Fin (t + 1) := fun _ => ⟨0, Nat.succ_pos t⟩
  rw [toOuterMeasure_apply_toReal, Finset.sum_eq_single z]
  · have hpi : (pi (fun _ : Fin n => _root_.PMF.pure (⟨0, Nat.succ_pos t⟩ : Fin (t + 1)))) z =
        1 := by
      rw [pi_apply]
      exact Finset.prod_eq_one (fun i _ => _root_.PMF.pure_apply_self _)
    have hsum : (∑ i : Fin n, ((z i).1 : ℤ)) = 0 := by simp [z]
    simp only [Set.mem_ofPred_eq, hsum, hpi, ENNReal.toReal_one]
  · intro ω _ hne
    have hex : ∃ i, ω i ≠ ⟨0, Nat.succ_pos t⟩ := by
      by_contra h; push Not at h; exact hne (funext h)
    obtain ⟨i, hi⟩ := hex
    have hzero : (pi (fun _ : Fin n => _root_.PMF.pure (⟨0, Nat.succ_pos t⟩ : Fin (t + 1)))) ω =
        0 := by
      rw [pi_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (_root_.PMF.pure_apply_of_ne _ _ hi)
    rw [hzero, ENNReal.toReal_zero, ite_self]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Witness for `## Formalization Notes`: at literal `t = 1`, the quantification `s ∈ {2..t}` in
Lemma 3.6 (`lem:comp_llt`) is empty, so constant random variables `X_i ≡ 0` vacuously satisfy the
variability hypothesis for any `L > 0` while `Pr[∑ X_i = 0] - Pr[∑ X_i = 1] = 1` for all `n`. -/
theorem comp_llt_t1_false (C L : ℝ) :
    ∃ (n : ℕ) (p : Fin n → PMF (Fin 2)),
      1 ≤ n ∧
      (∀ s : ℕ, 2 ≤ s → s ≤ 1 → L * (n : ℝ) ≤ ∑ i : Fin n, (1 - maxModProb (p i) s)) ∧
      C * (|(1 : ℤ)| / (n : ℝ)) <
        ((pi p).toOuterMeasure {ω | (∑ i : Fin n, (ω i).1 : ℤ) = 0}).toReal -
        ((pi p).toOuterMeasure {ω | (∑ i : Fin n, (ω i).1 : ℤ) = 0 + 1}).toReal := by
  let n : ℕ := Nat.ceil C + 1
  refine ⟨n, fun _ => _root_.PMF.pure ⟨0, by norm_num⟩, by omega, fun s h2 h1 => by omega, ?_⟩
  rw [pure_zero_sum_prob (t := 1) 0, pure_zero_sum_prob (t := 1) (0 + 1)]
  norm_num
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hCn : C < (n : ℝ) := by
    have := Nat.le_ceil C
    simp only [n]; push_cast; linarith
  have hrew : C * (n : ℝ)⁻¹ = C / (n : ℝ) := by rw [div_eq_mul_inv]
  rw [hrew]
  exact (div_lt_one hn_pos).mpr hCn

/-- Witness for `## Formalization Notes`: at literal `t = 2`, the even-`Δ` quantification
`s ∈ {3..t}` in Lemma 3.6 (`lem:comp_llt`) is empty, so constant random variables `X_i ≡ 0`
vacuously satisfy the hypothesis while `Pr[∑ X_i = 0] - Pr[∑ X_i = 2] = 1` for all `n`. -/
theorem comp_llt_t2_even_false (C L : ℝ) :
    ∃ (n : ℕ) (p : Fin n → PMF (Fin 3)),
      1 ≤ n ∧
      (∀ s : ℕ, 3 ≤ s → s ≤ 2 → L * (n : ℝ) ≤ ∑ i : Fin n, (1 - maxModProb (p i) s)) ∧
      C * (|(2 : ℤ)| / (n : ℝ)) <
        ((pi p).toOuterMeasure {ω | (∑ i : Fin n, (ω i).1 : ℤ) = 0}).toReal -
        ((pi p).toOuterMeasure {ω | (∑ i : Fin n, (ω i).1 : ℤ) = 0 + 2}).toReal := by
  let n : ℕ := 2 * Nat.ceil C + 1
  refine ⟨n, fun _ => _root_.PMF.pure ⟨0, by norm_num⟩, by omega, fun s h3 h2 => by omega, ?_⟩
  rw [pure_zero_sum_prob (t := 2) 0, pure_zero_sum_prob (t := 2) (0 + 2)]
  norm_num
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h2Cn : 2 * C < (n : ℝ) := by
    have := Nat.le_ceil C
    simp only [n]; push_cast; linarith
  have hrew : C * (2 / (n : ℝ)) = 2 * C / (n : ℝ) := by ring
  rw [hrew]
  exact (div_lt_one hn_pos).mpr h2Cn

end

end Papers.arxiv_2511_14127
