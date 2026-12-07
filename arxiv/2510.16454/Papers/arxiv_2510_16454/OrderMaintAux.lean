module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Kucherov, Yakov Nekrich, "Online
   computation of normalized substring complexity", arXiv:2510.16454,
   https://arxiv.org/abs/2510.16454. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.Nat.Log

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Auxiliary Machinery for Worst-Case Order Maintenance (`OrderMaintAux`)

This module supplies two self-contained building blocks used by `OrderMaintenance.lean`:

1. **Splitting Pebble Game (`pebblePot`)**: an elementary `Real.exp` potential analysis showing that
   if at each round at most `H + 1` elements are added across macro-buckets and any largest
   macro-bucket of size `≥ 32 * H` is split into two pieces `(a, b)` with `a ≤ M / 2 + 2 * H` and
   `b ≤ M / 2`, then over `r ≤ 2 ^ H` rounds (`H ≥ 4`) every macro-bucket stays bounded by
   `< 8 * H * (H + 6) ≤ 20 * H ^ 2` elements.
2. **Ordered Max-AVL Tree (`MaxAvl`)**: a height-balanced AVL set of `(size, id)` pairs supporting
   worst-case `O(log m)` `findMax`, `insert`, and `erase` with explicit atomic-step counts.

## Main definitions

* `Papers.«arxiv-2510.16454».pebbleAlpha`, `pebblePot`: exponential potential for the macro-bucket
  splitting game.
* `Papers.«arxiv-2510.16454».MaxAvl`: height-balanced AVL tree over `(ℕ × ℕ)` keyed by
  lexicographic `(size, id)`.

## Main results

* `Papers.«arxiv-2510.16454».pebble_round_no_split`, `pebble_round_split`, `pebble_size_bound`:
  one-round potential invariance and pointwise `O(H ^ 2)` macro-bucket size bound.
* `Papers.«arxiv-2510.16454».MaxAvl.findMax_spec`, `insert_spec`, `erase_spec`,
  `ShapeValid.height_le_two_mul_log`: exact correctness and `O(log m)` step bounds for `MaxAvl`.

## References

* P. F. Dietz and D. D. Sleator, *Two algorithms for maintaining order in a list*,
  Proc. 19th STOC (1987), pp. 365–372.
* G. Kucherov and Y. Nekrich, *Online computation of normalized substring complexity*,
  arXiv:2510.16454 (2025).
-/

namespace Papers.arxiv_2510_16454

public section

/-! ### Part 1: Splitting Pebble Game (`Real.exp` Potential) -/

/-- Potential scale `α = 1 / (8 * H)` for the height-`H` macro-bucket splitting game. -/
@[expose] noncomputable def pebbleAlpha (H : ℕ) : ℝ :=
  1 / (8 * (H : ℝ))

/-- Exponential potential `Φ(xs) = ∑_{s ∈ xs} exp(s / (8 * H))`. -/
@[expose] noncomputable def pebblePot (H : ℕ) (xs : List ℕ) : ℝ :=
  (xs.map fun (s : ℕ) => Real.exp (pebbleAlpha H * (s : ℝ))).sum

lemma pebblePot_eq_sum (H : ℕ) (xs : List ℕ) :
    pebblePot H xs = (xs.map fun (s : ℕ) => Real.exp (pebbleAlpha H * (s : ℝ))).sum := rfl

lemma pebbleAlpha_pos {H : ℕ} (hH : 0 < H) : 0 < pebbleAlpha H := by
  unfold pebbleAlpha; positivity

lemma pebblePot_nonneg (H : ℕ) (xs : List ℕ) : 0 ≤ pebblePot H xs := by
  unfold pebblePot
  apply List.sum_nonneg
  intro y hy
  rcases List.mem_map.mp hy with ⟨_, _, rfl⟩
  exact le_of_lt (Real.exp_pos _)

lemma exp_le_pebblePot_of_mem {H : ℕ} {xs : List ℕ} {s : ℕ} (hs : s ∈ xs) :
    Real.exp (pebbleAlpha H * (s : ℝ)) ≤ pebblePot H xs := by
  unfold pebblePot
  exact List.single_le_sum (fun y hy => by
    rcases List.mem_map.mp hy with ⟨_, _, rfl⟩
    exact le_of_lt (Real.exp_pos _)) _ (List.mem_map.mpr ⟨s, hs, rfl⟩)

private lemma exp_le_inv_one_sub {u : ℝ} (hu : u < 1) : Real.exp u ≤ 1 / (1 - u) := by
  have hpos : 0 < 1 - u := by linarith
  have h1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
  rw [Real.exp_neg] at h1
  have hexp : 0 < Real.exp u := Real.exp_pos u
  rw [le_div_iff₀ hpos]
  have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt hexp)
  rw [mul_inv_cancel₀ (ne_of_gt hexp)] at hmul
  linarith

private lemma exp_sub_one_le_four_thirds {u : ℝ} (h0 : 0 ≤ u) (hu : u ≤ 1 / 4) :
    Real.exp u - 1 ≤ (4 / 3 : ℝ) * u := by
  have h1 : Real.exp u ≤ 1 / (1 - u) := exp_le_inv_one_sub (by linarith)
  have hden : (3 / 4 : ℝ) ≤ 1 - u := by linarith
  have hpos : 0 < 1 - u := by linarith
  have h2 : 1 / (1 - u) - 1 = u / (1 - u) := by field_simp; ring
  have h3 : u / (1 - u) ≤ (4 / 3 : ℝ) * u := by
    rw [div_le_iff₀ hpos]
    nlinarith
  linarith

private lemma exp_quarter_le : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by
  have := exp_le_inv_one_sub (u := (1 / 4 : ℝ)) (by norm_num)
  linarith

private lemma exp_half_le : Real.exp (1 / 2 : ℝ) ≤ 2 := by
  have := exp_le_inv_one_sub (u := (1 / 2 : ℝ)) (by norm_num)
  linarith

private lemma exp_four_le : Real.exp (4 : ℝ) ≤ 256 := by
  have h1 : Real.exp (4 : ℝ) = (Real.exp (1 / 2 : ℝ)) ^ 8 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h1]
  have h2 := exp_half_le
  have h0 : 0 ≤ Real.exp (1 / 2 : ℝ) := le_of_lt (Real.exp_pos _)
  have hpow : (Real.exp (1 / 2 : ℝ)) ^ 8 ≤ (2 : ℝ) ^ 8 :=
    pow_le_pow_left₀ h0 h2 8
  norm_num at hpow
  exact hpow

private lemma exp_half_ge : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
  linarith [Real.add_one_le_exp (1 / 2 : ℝ)]

private lemma exp_two_ge : (81 / 16 : ℝ) ≤ Real.exp (2 : ℝ) := by
  have h1 : Real.exp (2 : ℝ) = (Real.exp (1 / 2 : ℝ)) ^ 4 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h1]
  have hpow : (3 / 2 : ℝ) ^ 4 ≤ (Real.exp (1 / 2 : ℝ)) ^ 4 :=
    pow_le_pow_left₀ (by norm_num) exp_half_ge 4
  norm_num at hpow
  exact hpow

private lemma exp_neg_two_le : Real.exp (-2 : ℝ) ≤ 16 / 81 := by
  rw [Real.exp_neg]
  have hpos : (0 : ℝ) < 81 / 16 := by norm_num
  have hinv := inv_anti₀ hpos exp_two_ge
  norm_num at hinv
  exact hinv

private lemma exp_one_ge_two : (2 : ℝ) ≤ Real.exp 1 := by
  linarith [Real.add_one_le_exp (1 : ℝ)]

private lemma two_pow_le_exp (H : ℕ) : (2 : ℝ) ^ H ≤ Real.exp (H : ℝ) := by
  have h1 : Real.exp (H : ℝ) = (Real.exp 1) ^ H := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [h1]
  exact pow_le_pow_left₀ (by norm_num) exp_one_ge_two H

private lemma eighty_eight_mul_two_pow_lt_exp (H : ℕ) :
    (88 : ℝ) * (2 : ℝ) ^ H < Real.exp ((H : ℝ) + 6) := by
  rw [Real.exp_add]
  have h6 : (88 : ℝ) < Real.exp 6 := by
    have h1 : Real.exp (6 : ℝ) = (Real.exp 2) ^ 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h1]
    have hpow : (81 / 16 : ℝ) ^ 3 ≤ (Real.exp 2) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) exp_two_ge 3
    norm_num at hpow
    linarith
  have h2 := two_pow_le_exp H
  have hpos : (0 : ℝ) < (2 : ℝ) ^ H := by positivity
  nlinarith

/-- Adding nonnegative increments `Δ` with `Δ.sum ≤ H + 1` (`H ≥ 4`) to a list `xs` bounded by `M`
increases `pebblePot H` by at most `(1 / 3) * exp(α * M)`. -/
theorem pebblePot_add_le {H M : ℕ} (hH : 4 ≤ H) :
    ∀ {xs Δ : List ℕ},
    xs.length = Δ.length →
    Δ.sum ≤ H + 1 →
    (∀ x ∈ xs, x ≤ M) →
    pebblePot H (List.zipWith (· + ·) xs Δ) ≤
      pebblePot H xs + (4 / 3 : ℝ) * pebbleAlpha H * (Δ.sum : ℝ) *
        Real.exp (pebbleAlpha H * (M : ℝ))
  | [], [], _, _, _ => by simp [pebblePot]
  | x :: xs, d :: ds, hlen, hsum, hle => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp only [List.sum_cons] at hsum
    have hα : 0 < pebbleAlpha H := pebbleAlpha_pos (by omega)
    have hα_d : pebbleAlpha H * (d : ℝ) ≤ 1 / 4 := by
      unfold pebbleAlpha
      have hH_pos : (0 : ℝ) < 8 * (H : ℝ) := by positivity
      have hd_le : (d : ℝ) ≤ 2 * (H : ℝ) := by
        have : d ≤ 2 * H := by omega
        exact_mod_cast this
      rw [one_div_mul_eq_div, div_le_iff₀ hH_pos]
      linarith
    have hx_le : x ≤ M := hle x List.mem_cons_self
    have hexp_x : Real.exp (pebbleAlpha H * (x : ℝ)) ≤ Real.exp (pebbleAlpha H * (M : ℝ)) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hx_le) (le_of_lt hα)
    have hdiff : Real.exp (pebbleAlpha H * ((x + d : ℕ) : ℝ)) -
        Real.exp (pebbleAlpha H * (x : ℝ)) ≤
        (4 / 3 : ℝ) * pebbleAlpha H * (d : ℝ) * Real.exp (pebbleAlpha H * (M : ℝ)) := by
      have hsplit : Real.exp (pebbleAlpha H * ((x + d : ℕ) : ℝ)) =
          Real.exp (pebbleAlpha H * (x : ℝ)) * Real.exp (pebbleAlpha H * (d : ℝ)) := by
        rw [Nat.cast_add, mul_add, Real.exp_add]
      rw [hsplit]
      have hsub := exp_sub_one_le_four_thirds (u := pebbleAlpha H * (d : ℝ)) (by positivity) hα_d
      have hpos_x : 0 ≤ Real.exp (pebbleAlpha H * (x : ℝ)) := le_of_lt (Real.exp_pos _)
      have hnonneg_d : 0 ≤ (4 / 3 : ℝ) * (pebbleAlpha H * (d : ℝ)) := by positivity
      nlinarith
    have ih := pebblePot_add_le hH hlen (by omega)
      (fun y hy => hle y (List.mem_cons_of_mem _ hy))
    simp only [pebblePot, List.zipWith_cons_cons, List.map_cons, List.sum_cons,
      Nat.cast_add] at ih ⊢
    rw [Nat.cast_add] at hdiff
    linarith

/-- Splitting a bucket of size `s' ≥ 32 * H` into `(a, b)` with `a ≤ s' / 2 + 2 * H` and
`b ≤ s' / 2` satisfies `exp(α a) + exp(α b) ≤ (112 / 243) * exp(α s')`. -/
theorem pebblePot_split_le {H s' a b : ℕ} (hH : 4 ≤ H) (hs' : 32 * H ≤ s')
    (ha : a ≤ s' / 2 + 2 * H) (hb : b ≤ s' / 2) :
    Real.exp (pebbleAlpha H * (a : ℝ)) + Real.exp (pebbleAlpha H * (b : ℝ)) ≤
      (112 / 243 : ℝ) * Real.exp (pebbleAlpha H * (s' : ℝ)) := by
  have hα : 0 < pebbleAlpha H := pebbleAlpha_pos (by omega)
  have hH_pos : (0 : ℝ) < (H : ℝ) := by positivity
  have hhalf_le : ((s' / 2 : ℕ) : ℝ) ≤ (s' : ℝ) / 2 := by
    have : 2 * (s' / 2) ≤ s' := Nat.mul_div_le s' 2
    have h2 : (2 : ℝ) * ((s' / 2 : ℕ) : ℝ) ≤ (s' : ℝ) := by exact_mod_cast this
    linarith
  have ha_real : pebbleAlpha H * (a : ℝ) ≤ pebbleAlpha H * ((s' : ℝ) / 2) + 1 / 4 := by
    have ha' : (a : ℝ) ≤ (s' : ℝ) / 2 + 2 * (H : ℝ) := by
      have : (a : ℝ) ≤ ((s' / 2 : ℕ) : ℝ) + 2 * (H : ℝ) := by exact_mod_cast ha
      linarith
    have hmul : pebbleAlpha H * (2 * (H : ℝ)) = 1 / 4 := by
      unfold pebbleAlpha; field_simp; ring
    have h1 := mul_le_mul_of_nonneg_left ha' (le_of_lt hα)
    rw [mul_add, hmul] at h1
    exact h1
  have hb_real : pebbleAlpha H * (b : ℝ) ≤ pebbleAlpha H * ((s' : ℝ) / 2) := by
    have hb' : (b : ℝ) ≤ (s' : ℝ) / 2 := by
      have : (b : ℝ) ≤ ((s' / 2 : ℕ) : ℝ) := by exact_mod_cast hb
      linarith
    exact mul_le_mul_of_nonneg_left hb' (le_of_lt hα)
  have hexp_a : Real.exp (pebbleAlpha H * (a : ℝ)) ≤
      (4 / 3 : ℝ) * Real.exp (pebbleAlpha H * ((s' : ℝ) / 2)) := by
    have h1 := Real.exp_le_exp.mpr ha_real
    rw [Real.exp_add] at h1
    have hq := exp_quarter_le
    have hp : 0 ≤ Real.exp (pebbleAlpha H * ((s' : ℝ) / 2)) := le_of_lt (Real.exp_pos _)
    nlinarith
  have hexp_b : Real.exp (pebbleAlpha H * (b : ℝ)) ≤
      Real.exp (pebbleAlpha H * ((s' : ℝ) / 2)) :=
    Real.exp_le_exp.mpr hb_real
  have hge2 : (2 : ℝ) ≤ pebbleAlpha H * ((s' : ℝ) / 2) := by
    unfold pebbleAlpha
    have hs'_real : (32 : ℝ) * (H : ℝ) ≤ (s' : ℝ) := by exact_mod_cast hs'
    have h8 : (0 : ℝ) < 8 * (H : ℝ) := by positivity
    rw [one_div_mul_eq_div, le_div_iff₀ h8]
    linarith
  have hdecay : Real.exp (pebbleAlpha H * ((s' : ℝ) / 2)) ≤
      (16 / 81 : ℝ) * Real.exp (pebbleAlpha H * (s' : ℝ)) := by
    have hmul : Real.exp (pebbleAlpha H * ((s' : ℝ) / 2)) =
        Real.exp (-(pebbleAlpha H * ((s' : ℝ) / 2))) * Real.exp (pebbleAlpha H * (s' : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hmul]
    have hneg : Real.exp (-(pebbleAlpha H * ((s' : ℝ) / 2))) ≤ 16 / 81 :=
      le_trans (Real.exp_le_exp.mpr (by linarith)) exp_neg_two_le
    exact mul_le_mul_of_nonneg_right hneg (le_of_lt (Real.exp_pos _))
  nlinarith

/-- One round of the Splitting Pebble Game when the post-addition maximum is `< 32 * H`
(no split needed): potential increases by at most `86`. -/
theorem pebble_round_no_split {H r : ℕ} {xs Δ : List ℕ} (hH : 4 ≤ H)
    (hpot : pebblePot H xs ≤ 2 + 86 * (r : ℝ))
    (hlen : xs.length = Δ.length) (hsum : Δ.sum ≤ H + 1)
    (hmax : ∀ x ∈ xs, x ≤ 32 * H) :
    pebblePot H (List.zipWith (· + ·) xs Δ) ≤ 2 + 86 * ((r + 1 : ℕ) : ℝ) := by
  have hadd := pebblePot_add_le hH hlen hsum hmax
  have hα_sum : (4 / 3 : ℝ) * pebbleAlpha H * (Δ.sum : ℝ) ≤ 1 / 3 := by
    unfold pebbleAlpha
    have h8 : (0 : ℝ) < 8 * (H : ℝ) := by positivity
    have hd : (Δ.sum : ℝ) ≤ 2 * (H : ℝ) := by
      have : Δ.sum ≤ 2 * H := by omega
      exact_mod_cast this
    have h1 : (4 / 3 : ℝ) * (1 / (8 * (H : ℝ))) * (Δ.sum : ℝ) =
        (4 * (Δ.sum : ℝ)) / (24 * (H : ℝ)) := by ring
    rw [h1, div_le_iff₀ (by positivity)]
    linarith
  have h4 : pebbleAlpha H * ((32 * H : ℕ) : ℝ) = 4 := by
    unfold pebbleAlpha; push_cast; field_simp; norm_num
  rw [h4] at hadd
  have hexp4 := exp_four_le
  have hpos4 : 0 ≤ Real.exp (4 : ℝ) := le_of_lt (Real.exp_pos _)
  push_cast
  nlinarith

/-- One round of the Splitting Pebble Game when the post-addition maximum `M' ≥ 32 * H` is split
into `(a, b)` with `a ≤ M' / 2 + 2 * H` and `b ≤ M' / 2`: potential strictly decreases
(`≤ pebblePot H xs ≤ 2 + 86 * (r + 1)`). -/
theorem pebble_round_split {H r M' a b : ℕ} {xs Δ zs : List ℕ} (hH : 4 ≤ H)
    (hpot : pebblePot H xs ≤ 2 + 86 * (r : ℝ))
    (hlen : xs.length = Δ.length) (hsum : Δ.sum ≤ H + 1)
    (hmax_pre : ∀ x ∈ xs, x ≤ M')
    (hM' : 32 * H ≤ M') (ha : a ≤ M' / 2 + 2 * H) (hb : b ≤ M' / 2)
    (hsplit_eq : pebblePot H zs + Real.exp (pebbleAlpha H * (M' : ℝ)) =
      pebblePot H (List.zipWith (· + ·) xs Δ) +
        Real.exp (pebbleAlpha H * (a : ℝ)) + Real.exp (pebbleAlpha H * (b : ℝ))) :
    pebblePot H zs ≤ 2 + 86 * ((r + 1 : ℕ) : ℝ) := by
  have hadd := pebblePot_add_le hH hlen hsum hmax_pre
  have hα_sum : (4 / 3 : ℝ) * pebbleAlpha H * (Δ.sum : ℝ) ≤ 1 / 3 := by
    unfold pebbleAlpha
    have hd : (Δ.sum : ℝ) ≤ 2 * (H : ℝ) := by
      have : Δ.sum ≤ 2 * H := by omega
      exact_mod_cast this
    have h1 : (4 / 3 : ℝ) * (1 / (8 * (H : ℝ))) * (Δ.sum : ℝ) =
        (4 * (Δ.sum : ℝ)) / (24 * (H : ℝ)) := by ring
    rw [h1, div_le_iff₀ (by positivity)]
    linarith
  have hsp := pebblePot_split_le hH hM' ha hb
  have hposM : 0 ≤ Real.exp (pebbleAlpha H * (M' : ℝ)) := le_of_lt (Real.exp_pos _)
  push_cast
  nlinarith

/-- Pointwise macro-bucket size bound: if `H ≥ 4`, `r ≤ 2 ^ H`, and
`pebblePot H xs ≤ 2 + 86 * r`, then EVERY `s ∈ xs` satisfies `s < 8 * H * (H + 6) ≤ 20 * H ^ 2`. -/
theorem pebble_size_bound {H r s : ℕ} {xs : List ℕ} (hH : 4 ≤ H) (hr : r ≤ 2 ^ H)
    (hpot : pebblePot H xs ≤ 2 + 86 * (r : ℝ)) (hs : s ∈ xs) :
    s < 8 * H * (H + 6) ∧ s ≤ 20 * H ^ 2 := by
  have h1 : Real.exp (pebbleAlpha H * (s : ℝ)) ≤ 2 + 86 * (r : ℝ) :=
    le_trans (exp_le_pebblePot_of_mem hs) hpot
  have hr_real : (r : ℝ) ≤ (2 : ℝ) ^ H := by exact_mod_cast hr
  have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ H := one_le_pow₀ (by norm_num)
  have hlt : Real.exp (pebbleAlpha H * (s : ℝ)) < Real.exp ((H : ℝ) + 6) := by
    have h2 : 2 + 86 * (r : ℝ) ≤ 88 * (2 : ℝ) ^ H := by linarith
    exact lt_of_le_of_lt (le_trans h1 h2) (eighty_eight_mul_two_pow_lt_exp H)
  have harg : pebbleAlpha H * (s : ℝ) < (H : ℝ) + 6 := Real.exp_lt_exp.mp hlt
  have hs_real : (s : ℝ) < (8 * (H : ℝ)) * ((H : ℝ) + 6) := by
    unfold pebbleAlpha at harg
    have h8 : (0 : ℝ) < 8 * (H : ℝ) := by positivity
    rw [one_div_mul_eq_div, div_lt_iff₀ h8] at harg
    linarith
  have hs_nat : s < 8 * H * (H + 6) := by
    exact_mod_cast hs_real
  refine ⟨hs_nat, ?_⟩
  have hsq : 8 * H * (H + 6) = 8 * H ^ 2 + 48 * H := by ring
  have h48 : 48 * H ≤ 12 * H ^ 2 := by nlinarith
  omega

/-- Initial singleton `[1]` satisfies `pebblePot H [1] ≤ 2` for `H ≥ 4`. -/
lemma pebblePot_singleton_one {H : ℕ} (hH : 4 ≤ H) : pebblePot H [1] ≤ 2 := by
  simp only [pebblePot, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Nat.cast_one, mul_one]
  have hle : pebbleAlpha H ≤ 1 / 4 := by
    unfold pebbleAlpha
    rw [div_le_iff₀ (by positivity)]
    have : (4 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
    linarith
  exact le_trans (Real.exp_le_exp.mpr hle) (le_trans exp_quarter_le (by norm_num))

/-! ### Part 2: Ordered Max-AVL Tree (`MaxAvl`) on `(size, id) : ℕ × ℕ` -/

/-- Strict lexicographic order on `(size, id)` entries. -/
@[expose] def entryLt (a b : ℕ × ℕ) : Bool :=
  a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)

lemma entryLt_iff (a b : ℕ × ℕ) :
    entryLt a b = true ↔ a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2) := by
  simp [entryLt]

lemma entryLt_irrefl (a : ℕ × ℕ) : entryLt a a = false := by
  simp [entryLt]

lemma entryLt_trans {a b c : ℕ × ℕ} (hab : entryLt a b = true) (hbc : entryLt b c = true) :
    entryLt a c = true := by
  rw [entryLt_iff] at hab hbc ⊢; omega

lemma entryLt_asymm {a b : ℕ × ℕ} (hab : entryLt a b = true) : entryLt b a = false := by
  cases h : entryLt b a
  · rfl
  · rw [entryLt_iff] at hab h; omega

lemma entryLt_trichotomy (a b : ℕ × ℕ) :
    entryLt a b = true ∨ a = b ∨ entryLt b a = true := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  simp only [entryLt_iff, Prod.mk.injEq]; omega

/-- Height-balanced AVL set of `(size, id)` pairs supporting `O(log m)` worst-case `findMax`,
`insert`, and `erase` with explicit atomic-step counters. -/
inductive MaxAvl where
  | nil : MaxAvl
  | node (key : ℕ × ℕ) (h : ℕ) (l r : MaxAvl) : MaxAvl

namespace MaxAvl

/-- Cached height (`0` for `nil`). -/
@[expose] def height : MaxAvl → ℕ
  | .nil => 0
  | .node _ h _ _ => h

/-- Number of entries stored in `t`. -/
@[expose] def size : MaxAvl → ℕ
  | .nil => 0
  | .node _ _ l r => l.size + 1 + r.size

/-- In-order list of entries. -/
@[expose] def toList : MaxAvl → List (ℕ × ℕ)
  | .nil => []
  | .node k _ l r => l.toList ++ [k] ++ r.toList

lemma toList_nil : MaxAvl.nil.toList = [] := rfl

lemma toList_node (k : ℕ × ℕ) (h : ℕ) (l r : MaxAvl) :
    (MaxAvl.node k h l r).toList = l.toList ++ [k] ++ r.toList := rfl

lemma length_toList : ∀ t : MaxAvl, t.toList.length = t.size
  | .nil => rfl
  | .node _ _ l r => by
    simp only [toList, size, List.length_append, List.length_singleton, length_toList l,
      length_toList r]

/-- Smart constructor caching height `1 + max l.height r.height`. -/
@[expose] def mkNode (k : ℕ × ℕ) (l r : MaxAvl) : MaxAvl :=
  .node k (1 + max l.height r.height) l r

/-- AVL shape invariant: accurate cached heights and balance factor `|h(l) - h(r)| ≤ 1`. -/
@[expose] def ShapeValid : MaxAvl → Prop
  | .nil => True
  | .node _ h l r =>
    l.ShapeValid ∧ r.ShapeValid ∧ h = 1 + max l.height r.height ∧
    l.height ≤ r.height + 1 ∧ r.height ≤ l.height + 1

/-- Full AVL validity: `ShapeValid` plus strictly `entryLt`-sorted in-order list. -/
@[expose] def Valid (t : MaxAvl) : Prop :=
  t.ShapeValid ∧ t.toList.Pairwise (fun a b => entryLt a b = true)

lemma height_nil : height .nil = 0 := rfl
lemma height_node (k : ℕ × ℕ) (h : ℕ) (l r : MaxAvl) : height (.node k h l r) = h := rfl
lemma height_mkNode (k : ℕ × ℕ) (l r : MaxAvl) :
    (mkNode k l r).height = 1 + max l.height r.height := rfl

lemma height_eq_zero_iff {t : MaxAvl} (h : t.ShapeValid) : t.height = 0 ↔ t = .nil := by
  cases t with
  | nil => simp [height_nil]
  | node _ _ l r => rcases h with ⟨_, _, hh, _, _⟩; simp [height_node]; omega

lemma ShapeValid.fib_le_size_succ : ∀ {t : MaxAvl}, t.ShapeValid →
    Nat.fib (t.height + 2) ≤ t.size + 1
  | .nil, _ => by simp [height_nil, size, Nat.fib]
  | .node _ h l r, ⟨hl, hr, hh, h1, h2⟩ => by
    have ihl := hl.fib_le_size_succ
    have ihr := hr.fib_le_size_succ
    simp only [height_node, size] at hh h1 h2 ⊢
    rcases le_total l.height r.height with hlr | hrl
    · have hh' : h + 2 = r.height + 3 := by omega
      have hfib_l : Nat.fib (r.height + 1) ≤ Nat.fib (l.height + 2) :=
        Nat.fib_mono (by omega)
      have hstep : Nat.fib (r.height + 3) = Nat.fib (r.height + 1) + Nat.fib (r.height + 2) :=
        Nat.fib_add_two
      rw [hh']
      omega
    · have hh' : h + 2 = l.height + 3 := by omega
      have hfib_r : Nat.fib (l.height + 1) ≤ Nat.fib (r.height + 2) :=
        Nat.fib_mono (by omega)
      have hstep : Nat.fib (l.height + 3) = Nat.fib (l.height + 1) + Nat.fib (l.height + 2) :=
        Nat.fib_add_two
      rw [hh']
      omega

private lemma two_pow_le_fib : ∀ k : ℕ, 2 ^ k ≤ Nat.fib (2 * k + 2)
  | 0 => by simp [Nat.fib]
  | 1 => by simp [Nat.fib]
  | k + 2 => by
    have ih1 : 2 ^ (k + 1) ≤ Nat.fib (2 * k + 4) := by
      simpa [show 2 * (k + 1) + 2 = 2 * k + 4 by ring] using two_pow_le_fib (k + 1)
    have h1 : Nat.fib (2 * (k + 2) + 2) =
        Nat.fib (2 * k + 4) + Nat.fib (2 * k + 5) := by
      rw [show 2 * (k + 2) + 2 = (2 * k + 4) + 2 by ring]; exact Nat.fib_add_two
    have h2 : Nat.fib (2 * k + 4) ≤ Nat.fib (2 * k + 5) := Nat.fib_mono (by omega)
    have h3 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
    omega

/-- Logarithmic AVL height bound: `t.height ≤ 2 * Nat.log 2 (t.size + 1) + 1`. -/
theorem ShapeValid.height_le_two_mul_log {t : MaxAvl} (h : t.ShapeValid) :
    t.height ≤ 2 * Nat.log 2 (t.size + 1) + 1 := by
  have hfib := h.fib_le_size_succ
  set k := t.height / 2
  have h2k : 2 ^ k ≤ t.size + 1 := by
    calc 2 ^ k ≤ Nat.fib (2 * k + 2) := two_pow_le_fib k
      _ ≤ Nat.fib (t.height + 2) := Nat.fib_mono (by omega)
      _ ≤ t.size + 1 := hfib
  have hlog : k ≤ Nat.log 2 (t.size + 1) := Nat.le_log_of_pow_le (by omega) h2k
  omega

/-- Rebalance a node whose children differ in height by at most 2. -/
@[expose] def balance (k : ℕ × ℕ) (l r : MaxAvl) : MaxAvl :=
  if l.height > r.height + 1 then
    match l with
    | .nil => mkNode k l r
    | .node lk _ ll lr =>
      if ll.height ≥ lr.height then
        mkNode lk ll (mkNode k lr r)
      else
        match lr with
        | .nil => mkNode lk ll (mkNode k .nil r)
        | .node lrk _ lrl lrr =>
          mkNode lrk (mkNode lk ll lrl) (mkNode k lrr r)
  else if r.height > l.height + 1 then
    match r with
    | .nil => mkNode k l r
    | .node rk _ rl rr =>
      if rr.height ≥ rl.height then
        mkNode rk (mkNode k l rl) rr
      else
        match rl with
        | .nil => mkNode rk (mkNode k l .nil) rr
        | .node rlk _ rll rlr =>
          mkNode rlk (mkNode k l rll) (mkNode rk rlr rr)
  else
    mkNode k l r

lemma toList_balance (k : ℕ × ℕ) (l r : MaxAvl) :
    (balance k l r).toList = l.toList ++ [k] ++ r.toList := by
  unfold balance
  split_ifs
  · cases l with
    | nil => rfl
    | node lk _ ll lr =>
      dsimp only; split_ifs
      · simp [mkNode, toList, List.append_assoc]
      · cases lr with
        | nil => simp [mkNode, toList, List.append_assoc]
        | node lrk _ lrl lrr => simp [mkNode, toList, List.append_assoc]
  · cases r with
    | nil => rfl
    | node rk _ rl rr =>
      dsimp only; split_ifs
      · simp [mkNode, toList, List.append_assoc]
      · cases rl with
        | nil => simp [mkNode, toList, List.append_assoc]
        | node rlk _ rll rlr => simp [mkNode, toList, List.append_assoc]
  · rfl

lemma shapeValid_balance (k : ℕ × ℕ) {l r : MaxAvl}
    (hl : l.ShapeValid) (hr : r.ShapeValid)
    (hlr : l.height ≤ r.height + 2) (hrl : r.height ≤ l.height + 2) :
    (balance k l r).ShapeValid ∧
    max l.height r.height ≤ (balance k l r).height ∧
    (balance k l r).height ≤ 1 + max l.height r.height ∧
    (l.height ≤ r.height + 1 → r.height ≤ l.height + 1 →
      (balance k l r).height = 1 + max l.height r.height) := by
  unfold balance
  split_ifs with hL hR
  · cases l with
    | nil => simp [height_nil] at hL
    | node lk lh ll lr =>
      rcases hl with ⟨hll, hlr', hlh, h1, h2⟩
      simp only [height_node] at hL hlr hrl ⊢
      split_ifs with hge
      · refine ⟨⟨hll, ⟨hlr', hr, rfl, by omega, by omega⟩, rfl,
            by rw [height_mkNode]; omega, by rw [height_mkNode]; omega⟩,
          by rw [height_mkNode, height_mkNode]; omega,
          by rw [height_mkNode, height_mkNode]; omega, fun h1' _ => by omega⟩
      · cases lr with
        | nil => simp [height_nil] at hge
        | node lrk lrh lrl lrr =>
          rcases hlr' with ⟨hlrl, hlrr, hlrh, h3, h4⟩
          simp only [height_node] at hge hlh h1 h2
          refine ⟨⟨⟨hll, hlrl, rfl, by omega, by omega⟩,
              ⟨hlrr, hr, rfl, by omega, by omega⟩, rfl,
              by rw [height_mkNode, height_mkNode]; omega,
              by rw [height_mkNode, height_mkNode]; omega⟩,
            by rw [height_mkNode, height_mkNode, height_mkNode]; omega,
            by rw [height_mkNode, height_mkNode, height_mkNode]; omega, fun h1' _ => by omega⟩
  · cases r with
    | nil => simp [height_nil] at hR
    | node rk rh rl rr =>
      rcases hr with ⟨hrl', hrr, hrh, h1, h2⟩
      simp only [height_node] at hR hlr hrl ⊢
      split_ifs with hge
      · refine ⟨⟨⟨hl, hrl', rfl, by omega, by omega⟩, hrr, rfl,
            by rw [height_mkNode]; omega, by rw [height_mkNode]; omega⟩,
          by rw [height_mkNode, height_mkNode]; omega,
          by rw [height_mkNode, height_mkNode]; omega, fun _ h2' => by omega⟩
      · cases rl with
        | nil => simp [height_nil] at hge
        | node rlk rlh rll rlr =>
          rcases hrl' with ⟨hrll, hrlr, hrlh, h3, h4⟩
          simp only [height_node] at hge hrh h1 h2
          refine ⟨⟨⟨hl, hrll, rfl, by omega, by omega⟩,
              ⟨hrlr, hrr, rfl, by omega, by omega⟩, rfl,
              by rw [height_mkNode, height_mkNode]; omega,
              by rw [height_mkNode, height_mkNode]; omega⟩,
            by rw [height_mkNode, height_mkNode, height_mkNode]; omega,
            by rw [height_mkNode, height_mkNode, height_mkNode]; omega, fun _ h2' => by omega⟩
  · exact ⟨⟨hl, hr, rfl, by omega, by omega⟩,
      by rw [height_mkNode]; omega, by rw [height_mkNode],
      fun _ _ => by rw [height_mkNode]⟩

/-- Find the maximum `(size, id)` entry in `t`, returning `(entry?, steps)`. -/
@[expose] def findMax : MaxAvl → Option (ℕ × ℕ) × ℕ
  | .nil => (none, 1)
  | .node k _ _ .nil => (some k, 1)
  | .node _ _ _ r =>
    let (res, st) := findMax r
    (res, st + 1)

theorem findMax_spec : ∀ {t : MaxAvl}, t.Valid →
    let (res, st) := t.findMax
    st ≤ t.height + 1 ∧
    match res with
    | none => t.toList = []
    | some m => m ∈ t.toList ∧ ∀ e ∈ t.toList, e = m ∨ entryLt e m = true
  | .nil, _ => ⟨by simp [height_nil], rfl⟩
  | .node k _ l .nil, ⟨hsh, hpw⟩ => by
    simp only [findMax, toList, List.append_nil]
    refine ⟨by rcases hsh with ⟨_, _, hh, _, _⟩; simp only [height_node]; omega,
      by simp, fun e he => ?_⟩
    simp only [List.mem_append, List.mem_singleton] at he
    rcases he with hl | rfl
    · simp only [toList, List.append_nil, List.pairwise_append] at hpw
      exact Or.inr (hpw.2.2 e hl k List.mem_cons_self)
    · exact Or.inl rfl
  | .node k h l (.node rk rh rl rr), ⟨hsh, hpw⟩ => by
    set r := MaxAvl.node rk rh rl rr
    rcases hsh with ⟨hl_sh, hr_sh, hh, _, _⟩
    have hpw_r : r.toList.Pairwise (fun a b => entryLt a b = true) := by
      change (l.toList ++ [k] ++ r.toList).Pairwise _ at hpw
      rw [List.pairwise_append] at hpw
      exact hpw.2.1
    have ih := findMax_spec ⟨hr_sh, hpw_r⟩
    rcases hf : r.findMax with ⟨res, st⟩
    rw [hf] at ih
    dsimp only at ih
    change r.findMax.2 + 1 ≤ (MaxAvl.node k h l r).height + 1 ∧
      match r.findMax.1 with
      | none => (MaxAvl.node k h l r).toList = []
      | some m => m ∈ (MaxAvl.node k h l r).toList ∧
          ∀ e ∈ (MaxAvl.node k h l r).toList, e = m ∨ entryLt e m = true
    rw [hf]
    dsimp only
    refine ⟨by simp only [height_node] at hh ⊢; omega, ?_⟩
    cases res with
    | none =>
      exfalso
      have hne : r.toList ≠ [] := by simp [r, toList]
      exact hne ih.2
    | some m =>
      obtain ⟨hm_r, hm_max⟩ := ih.2
      change m ∈ l.toList ++ [k] ++ r.toList ∧ ∀ e ∈ l.toList ++ [k] ++ r.toList, _
      change (l.toList ++ [k] ++ r.toList).Pairwise _ at hpw
      rw [List.pairwise_append] at hpw
      refine ⟨List.mem_append_right _ hm_r, fun e he => ?_⟩
      simp only [List.mem_append, List.mem_singleton] at he
      rcases he with (hel | rfl) | her
      · exact Or.inr (hpw.2.2 e (List.mem_append_left _ hel) m hm_r)
      · exact Or.inr (hpw.2.2 e (List.mem_append_right _ List.mem_cons_self) m hm_r)
      · exact hm_max e her

/-- Insert `e` into `t` (no-op if already present), returning `(updatedTree, steps)`. -/
@[expose] def insert (e : ℕ × ℕ) : MaxAvl → MaxAvl × ℕ
  | .nil => (.node e 1 .nil .nil, 1)
  | .node k h l r =>
    if entryLt e k then
      let (l', st) := insert e l
      (balance k l' r, st + 2)
    else if entryLt k e then
      let (r', st) := insert e r
      (balance k l r', st + 2)
    else
      (.node k h l r, 1)

theorem insert_spec (e : ℕ × ℕ) : ∀ {t : MaxAvl}, t.Valid →
    let (t', st) := t.insert e
    t'.Valid ∧
    t.height ≤ t'.height ∧
    t'.height ≤ t.height + 1 ∧
    (∀ x, x ∈ t'.toList ↔ x = e ∨ x ∈ t.toList) ∧
    st ≤ 2 * t.height + 2
  | .nil, _ => by
    refine ⟨⟨⟨trivial, trivial, rfl, by simp [height_nil], by simp [height_nil]⟩,
      by simp [toList]⟩, by simp [height_nil, height_node], by simp [height_nil, height_node],
      fun x => by simp [toList], by simp [height_nil]⟩
  | .node k h l r, ⟨⟨hl_sh, hr_sh, hh, h1, h2⟩, hpw⟩ => by
    have hpw_split : l.toList.Pairwise (fun a b => entryLt a b = true) ∧
        r.toList.Pairwise (fun a b => entryLt a b = true) ∧
        (∀ a ∈ l.toList, entryLt a k = true) ∧
        (∀ b ∈ r.toList, entryLt k b = true) := by
      simp only [toList, List.pairwise_append, List.pairwise_singleton, List.mem_append,
        List.mem_singleton, true_and] at hpw
      exact ⟨hpw.1.1, hpw.2.1, fun a ha => hpw.1.2 a ha k rfl,
        fun b hb => hpw.2.2 k (Or.inr rfl) b hb⟩
    rcases hpw_split with ⟨hpw_l, hpw_r, hall_l, hall_r⟩
    dsimp only [insert]
    by_cases hek : entryLt e k = true
    · simp only [hek, ↓reduceIte]
      have ih := insert_spec e ⟨hl_sh, hpw_l⟩
      rcases hi : l.insert e with ⟨l', st⟩
      rw [hi] at ih; dsimp only at ih ⊢
      rcases ih with ⟨⟨hl'_sh, hpw_l'⟩, hl_lo, hl_hi, hl_mem, hst⟩
      obtain ⟨hb_sh, hb_lo, hb_hi, hb_eq⟩ := shapeValid_balance k hl'_sh hr_sh (by omega) (by omega)
      have hpw' : (balance k l' r).toList.Pairwise (fun a b => entryLt a b = true) := by
        rw [toList_balance, List.pairwise_append, List.pairwise_append]
        refine ⟨⟨hpw_l', List.pairwise_singleton _ _, fun a ha b hb => ?_⟩, hpw_r,
          fun a ha b hb => ?_⟩
        · simp only [List.mem_singleton] at hb; subst hb
          rcases (hl_mem a).mp ha with rfl | ha0
          · exact hek
          · exact hall_l a ha0
        · simp only [List.mem_append, List.mem_singleton] at ha
          rcases ha with hal | rfl
          · rcases (hl_mem a).mp hal with rfl | ha0
            · exact entryLt_trans hek (hall_r b hb)
            · exact entryLt_trans (hall_l a ha0) (hall_r b hb)
          · exact hall_r b hb
      have hbal_lo : h ≤ (balance k l' r).height := by
        by_cases hbal : l'.height ≤ r.height + 1 ∧ r.height ≤ l'.height + 1
        · have := hb_eq hbal.1 hbal.2; omega
        · omega
      refine ⟨⟨hb_sh, hpw'⟩, by simp only [height_node]; exact hbal_lo,
        by simp only [height_node]; omega, fun x => ?_, by simp only [height_node]; omega⟩
      rw [toList_balance, toList]
      simp only [List.mem_append, List.mem_singleton, hl_mem]; tauto
    · have hek_f : entryLt e k = false := Bool.eq_false_iff.mpr hek
      simp only [hek_f, Bool.false_eq_true, ↓reduceIte]
      by_cases hke : entryLt k e = true
      · simp only [hke, ↓reduceIte]
        have ih := insert_spec e ⟨hr_sh, hpw_r⟩
        rcases hi : r.insert e with ⟨r', st⟩
        rw [hi] at ih; dsimp only at ih ⊢
        rcases ih with ⟨⟨hr'_sh, hpw_r'⟩, hr_lo, hr_hi, hr_mem, hst⟩
        obtain ⟨hb_sh, hb_lo, hb_hi, hb_eq⟩ :=
          shapeValid_balance k hl_sh hr'_sh (by omega) (by omega)
        have hpw' : (balance k l r').toList.Pairwise (fun a b => entryLt a b = true) := by
          rw [toList_balance, List.pairwise_append, List.pairwise_append]
          refine ⟨⟨hpw_l, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩, hpw_r',
            fun a ha b hb => ?_⟩
          · simp only [List.mem_singleton] at hb; subst hb; exact hall_l a ha
          · simp only [List.mem_append, List.mem_singleton] at ha
            rcases (hr_mem b).mp hb with rfl | hb0
            · rcases ha with hal | rfl
              · exact entryLt_trans (hall_l a hal) hke
              · exact hke
            · rcases ha with hal | rfl
              · exact entryLt_trans (hall_l a hal) (hall_r b hb0)
              · exact hall_r b hb0
        have hbal_lo : h ≤ (balance k l r').height := by
          by_cases hbal : l.height ≤ r'.height + 1 ∧ r'.height ≤ l.height + 1
          · have := hb_eq hbal.1 hbal.2; omega
          · omega
        refine ⟨⟨hb_sh, hpw'⟩, by simp only [height_node]; exact hbal_lo,
          by simp only [height_node]; omega, fun x => ?_, by simp only [height_node]; omega⟩
        rw [toList_balance, toList]
        simp only [List.mem_append, List.mem_singleton, hr_mem]; tauto
      · have hke_f : entryLt k e = false := Bool.eq_false_iff.mpr hke
        simp only [hke_f, Bool.false_eq_true, ↓reduceIte]
        have heq : e = k := by
          rcases entryLt_trichotomy e k with h' | h' | h'
          · exact absurd h' hek
          · exact h'
          · exact absurd h' hke
        subst heq
        refine ⟨⟨⟨hl_sh, hr_sh, hh, h1, h2⟩, hpw⟩, le_rfl, by omega, fun x => ?_, by omega⟩
        simp only [toList, List.mem_append, List.mem_singleton]; tauto

/-- Pop the maximum element from a nonempty `MaxAvl`, returning `(maxKey, rest, steps)`. -/
@[expose] def popMax : MaxAvl → Option ((ℕ × ℕ) × MaxAvl) × ℕ
  | .nil => (none, 1)
  | .node k _ l .nil => (some (k, l), 1)
  | .node k _ l r =>
    let (res, st) := popMax r
    match res with
    | none => (some (k, l), st + 1)
    | some (m, r') => (some (m, balance k l r'), st + 2)

lemma popMax_spec : ∀ {t : MaxAvl}, t.Valid → t ≠ .nil →
    ∃ m t' st,
      t.popMax = (some (m, t'), st) ∧
      t'.Valid ∧
      t'.height ≤ t.height ∧
      t.height ≤ t'.height + 1 ∧
      t.toList = t'.toList ++ [m] ∧
      st ≤ 2 * t.height + 2
  | .nil, _, hne => absurd rfl hne
  | .node k h l .nil, ⟨⟨hl_sh, _, hh, h1, h2⟩, hpw⟩, _ => by
    have hpw_l : l.toList.Pairwise (fun a b => entryLt a b = true) := by
      simp only [toList, List.append_nil, List.pairwise_append] at hpw; exact hpw.1
    refine ⟨k, l, 1, rfl, ⟨hl_sh, hpw_l⟩, by simp [height_node, height_nil] at hh ⊢; omega,
      by simp [height_node, height_nil] at hh h1 h2 ⊢; omega, by simp [toList],
      by simp [height_node]⟩
  | .node k h l (.node rk rh rl rr), ⟨⟨hl_sh, hr_sh, hh, h1, h2⟩, hpw⟩, _ => by
    set r := MaxAvl.node rk rh rl rr
    have hpw_split : l.toList.Pairwise (fun a b => entryLt a b = true) ∧
        r.toList.Pairwise (fun a b => entryLt a b = true) ∧
        (∀ a ∈ l.toList, entryLt a k = true) ∧
        (∀ b ∈ r.toList, entryLt k b = true) := by
      change (l.toList ++ [k] ++ r.toList).Pairwise _ at hpw
      simp only [List.pairwise_append, List.pairwise_singleton, List.mem_append,
        List.mem_singleton, true_and] at hpw
      exact ⟨hpw.1.1, hpw.2.1, fun a ha => hpw.1.2 a ha k rfl,
        fun b hb => hpw.2.2 k (Or.inr rfl) b hb⟩
    rcases hpw_split with ⟨hpw_l, hpw_r, hall_l, hall_r⟩
    obtain ⟨m, r', st, hpm, ⟨hr'_sh, hpw_r'⟩, hr'_hi, hr'_lo, hlist_r, hst⟩ :=
      popMax_spec ⟨hr_sh, hpw_r⟩ (by simp [r])
    obtain ⟨hb_sh, hb_lo, hb_hi, hb_eq⟩ :=
      shapeValid_balance k hl_sh hr'_sh (by omega) (by omega)
    have hlist_eq : (MaxAvl.node k h l r).toList = (balance k l r').toList ++ [m] := by
      rw [toList_balance, toList, hlist_r]; simp [List.append_assoc]
    have hpw' : (balance k l r').toList.Pairwise (fun a b => entryLt a b = true) := by
      change (MaxAvl.node k h l r).toList.Pairwise _ at hpw
      rw [hlist_eq, List.pairwise_append] at hpw; exact hpw.1
    have hbal_lo : h ≤ (balance k l r').height + 1 := by
      by_cases hbal : l.height ≤ r'.height + 1 ∧ r'.height ≤ l.height + 1
      · have := hb_eq hbal.1 hbal.2; omega
      · omega
    have hpm_top : (MaxAvl.node k h l r).popMax = (some (m, balance k l r'), st + 2) := by
      change (match r.popMax.1 with
        | none => (some (k, l), r.popMax.2 + 1)
        | some (m0, r0) => (some (m0, balance k l r0), r.popMax.2 + 2)) = _
      rw [hpm]
    refine ⟨m, balance k l r', st + 2, hpm_top,
      ⟨hb_sh, hpw'⟩, by simp only [height_node]; omega,
      by simp only [height_node]; exact hbal_lo,
      hlist_eq, by simp only [height_node]; omega⟩

/-- Erase `e` from `t` (no-op if absent), returning `(updatedTree, steps)`. -/
@[expose] def erase (e : ℕ × ℕ) : MaxAvl → MaxAvl × ℕ
  | .nil => (.nil, 1)
  | .node k _ l r =>
    if entryLt e k then
      let (l', st) := erase e l
      (balance k l' r, st + 2)
    else if entryLt k e then
      let (r', st) := erase e r
      (balance k l r', st + 2)
    else
      match l with
      | .nil => (r, 1)
      | .node _ _ _ _ =>
        let (res, st) := popMax l
        match res with
        | none => (r, st + 1)
        | some (m, l') => (balance m l' r, st + 2)

theorem erase_spec (e : ℕ × ℕ) : ∀ {t : MaxAvl}, t.Valid →
    let (t', st) := t.erase e
    t'.Valid ∧
    t'.height ≤ t.height ∧
    t.height ≤ t'.height + 1 ∧
    (∀ x, x ∈ t'.toList ↔ x ≠ e ∧ x ∈ t.toList) ∧
    st ≤ 2 * t.height + 4
  | .nil, _ =>
    ⟨⟨trivial, List.Pairwise.nil⟩, le_rfl, by omega, fun _ => by simp [toList],
      by simp [height_nil]⟩
  | .node k h l r, ⟨⟨hl_sh, hr_sh, hh, h1, h2⟩, hpw⟩ => by
    have hpw_split : l.toList.Pairwise (fun a b => entryLt a b = true) ∧
        r.toList.Pairwise (fun a b => entryLt a b = true) ∧
        (∀ a ∈ l.toList, entryLt a k = true) ∧
        (∀ b ∈ r.toList, entryLt k b = true) := by
      simp only [toList, List.pairwise_append, List.pairwise_singleton, List.mem_append,
        List.mem_singleton, true_and] at hpw
      exact ⟨hpw.1.1, hpw.2.1, fun a ha => hpw.1.2 a ha k rfl,
        fun b hb => hpw.2.2 k (Or.inr rfl) b hb⟩
    rcases hpw_split with ⟨hpw_l, hpw_r, hall_l, hall_r⟩
    dsimp only [erase]
    by_cases hek : entryLt e k = true
    · simp only [hek, ↓reduceIte]
      have ih := erase_spec e ⟨hl_sh, hpw_l⟩
      rcases he : l.erase e with ⟨l', st⟩
      rw [he] at ih; dsimp only at ih ⊢
      rcases ih with ⟨⟨hl'_sh, hpw_l'⟩, hl'_hi, hl'_lo, hl_mem, hst⟩
      obtain ⟨hb_sh, hb_lo, hb_hi, hb_eq⟩ := shapeValid_balance k hl'_sh hr_sh (by omega) (by omega)
      have hpw' : (balance k l' r).toList.Pairwise (fun a b => entryLt a b = true) := by
        rw [toList_balance, List.pairwise_append, List.pairwise_append]
        refine ⟨⟨hpw_l', List.pairwise_singleton _ _, fun a ha b hb => ?_⟩, hpw_r,
          fun a ha b hb => ?_⟩
        · simp only [List.mem_singleton] at hb; subst hb
          exact hall_l a ((hl_mem a).mp ha).2
        · simp only [List.mem_append, List.mem_singleton] at ha
          rcases ha with hal | rfl
          · exact entryLt_trans (hall_l a ((hl_mem a).mp hal).2) (hall_r b hb)
          · exact hall_r b hb
      have hne_k : k ≠ e := fun h' => by rw [h', entryLt_irrefl] at hek; cases hek
      have hnot_r : e ∉ r.toList := fun hm => by
        have := entryLt_trans hek (hall_r e hm); rw [entryLt_irrefl] at this; cases this
      have hbal_lo : h ≤ (balance k l' r).height + 1 := by
        by_cases hbal : l'.height ≤ r.height + 1 ∧ r.height ≤ l'.height + 1
        · have := hb_eq hbal.1 hbal.2; omega
        · omega
      refine ⟨⟨hb_sh, hpw'⟩, by simp only [height_node]; omega,
        by simp only [height_node]; exact hbal_lo, fun x => ?_, by simp only [height_node]; omega⟩
      rw [toList_balance, toList]
      simp only [List.mem_append, List.mem_singleton, hl_mem]
      constructor
      · rintro ((⟨hne, hlx⟩ | rfl) | hrx)
        · exact ⟨hne, Or.inl (Or.inl hlx)⟩
        · exact ⟨hne_k, Or.inl (Or.inr rfl)⟩
        · exact ⟨fun h' => hnot_r (h' ▸ hrx), Or.inr hrx⟩
      · rintro ⟨hne, (hlx | rfl) | hrx⟩
        · exact Or.inl (Or.inl ⟨hne, hlx⟩)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr hrx
    · have hek_f : entryLt e k = false := Bool.eq_false_iff.mpr hek
      simp only [hek_f, Bool.false_eq_true, ↓reduceIte]
      by_cases hke : entryLt k e = true
      · simp only [hke, ↓reduceIte]
        have ih := erase_spec e ⟨hr_sh, hpw_r⟩
        rcases he : r.erase e with ⟨r', st⟩
        rw [he] at ih; dsimp only at ih ⊢
        rcases ih with ⟨⟨hr'_sh, hpw_r'⟩, hr'_hi, hr'_lo, hr_mem, hst⟩
        obtain ⟨hb_sh, hb_lo, hb_hi, hb_eq⟩ :=
          shapeValid_balance k hl_sh hr'_sh (by omega) (by omega)
        have hpw' : (balance k l r').toList.Pairwise (fun a b => entryLt a b = true) := by
          rw [toList_balance, List.pairwise_append, List.pairwise_append]
          refine ⟨⟨hpw_l, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩, hpw_r',
            fun a ha b hb => ?_⟩
          · simp only [List.mem_singleton] at hb; subst hb; exact hall_l a ha
          · simp only [List.mem_append, List.mem_singleton] at ha
            have hb0 := ((hr_mem b).mp hb).2
            rcases ha with hal | rfl
            · exact entryLt_trans (hall_l a hal) (hall_r b hb0)
            · exact hall_r b hb0
        have hne_k : k ≠ e := fun h' => by rw [h', entryLt_irrefl] at hke; cases hke
        have hnot_l : e ∉ l.toList := fun hm => by
          have := entryLt_trans (hall_l e hm) hke; rw [entryLt_irrefl] at this; cases this
        have hbal_lo : h ≤ (balance k l r').height + 1 := by
          by_cases hbal : l.height ≤ r'.height + 1 ∧ r'.height ≤ l.height + 1
          · have := hb_eq hbal.1 hbal.2; omega
          · omega
        refine ⟨⟨hb_sh, hpw'⟩, by simp only [height_node]; omega,
          by simp only [height_node]; exact hbal_lo, fun x => ?_, by simp only [height_node]; omega⟩
        rw [toList_balance, toList]
        simp only [List.mem_append, List.mem_singleton, hr_mem]
        constructor
        · rintro ((hlx | rfl) | ⟨hne, hrx⟩)
          · exact ⟨fun h' => hnot_l (h' ▸ hlx), Or.inl (Or.inl hlx)⟩
          · exact ⟨hne_k, Or.inl (Or.inr rfl)⟩
          · exact ⟨hne, Or.inr hrx⟩
        · rintro ⟨hne, (hlx | rfl) | hrx⟩
          · exact Or.inl (Or.inl hlx)
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr ⟨hne, hrx⟩
      · have hke_f : entryLt k e = false := Bool.eq_false_iff.mpr hke
        simp only [hke_f, Bool.false_eq_true, ↓reduceIte]
        have heq : e = k := by
          rcases entryLt_trichotomy e k with h' | h' | h'
          · exact absurd h' hek
          · exact h'
          · exact absurd h' hke
        subst heq
        have hnot_l : e ∉ l.toList := fun hm => by
          have := hall_l e hm; rw [entryLt_irrefl] at this; cases this
        have hnot_r : e ∉ r.toList := fun hm => by
          have := hall_r e hm; rw [entryLt_irrefl] at this; cases this
        cases l with
        | nil =>
          refine ⟨⟨hr_sh, hpw_r⟩, by simp [height_node, height_nil] at hh ⊢; omega,
            by simp [height_node, height_nil] at hh h1 h2 ⊢; omega, fun x => ?_,
            by simp [height_node]⟩
          simp only [toList, List.nil_append, List.singleton_append, List.mem_cons]
          exact ⟨fun hrx => ⟨fun h' => hnot_r (h' ▸ hrx), Or.inr hrx⟩,
            fun ⟨hne, hx⟩ => hx.resolve_left hne⟩
        | node lk lh ll lr =>
          obtain ⟨m, l', st, hpm, ⟨hl'_sh, hpw_l'⟩, hl'_hi, hl'_lo, hlist_l, hst⟩ :=
            popMax_spec ⟨hl_sh, hpw_l⟩ (by intro hc; cases hc)
          dsimp only; rw [hpm]; dsimp only
          obtain ⟨hb_sh, hb_lo, hb_hi, hb_eq⟩ :=
            shapeValid_balance m hl'_sh hr_sh (by omega) (by omega)
          have hpw' : (balance m l' r).toList.Pairwise (fun a b => entryLt a b = true) := by
            rw [toList_balance, List.pairwise_append, List.pairwise_append]
            have hm_in_l : m ∈ (MaxAvl.node lk lh ll lr).toList := by rw [hlist_l]; simp
            have hm_lt_e : entryLt m e = true := hall_l m hm_in_l
            have hall_l'_m : ∀ a ∈ l'.toList, entryLt a m = true := by
              rw [hlist_l, List.pairwise_append] at hpw_l
              exact fun a ha => hpw_l.2.2 a ha m List.mem_cons_self
            refine ⟨⟨hpw_l', List.pairwise_singleton _ _, fun a ha b hb => ?_⟩, hpw_r,
              fun a ha b hb => ?_⟩
            · simp only [List.mem_singleton] at hb; subst hb; exact hall_l'_m a ha
            · simp only [List.mem_append, List.mem_singleton] at ha
              rcases ha with hal' | rfl
              · exact entryLt_trans (hall_l'_m a hal') (entryLt_trans hm_lt_e (hall_r b hb))
              · exact entryLt_trans hm_lt_e (hall_r b hb)
          simp only [height_node] at hh h1 h2 hl'_hi hl'_lo hst
          have hbal_lo : h ≤ (balance m l' r).height + 1 := by
            by_cases hbal : l'.height ≤ r.height + 1 ∧ r.height ≤ l'.height + 1
            · have := hb_eq hbal.1 hbal.2; omega
            · omega
          refine ⟨⟨hb_sh, hpw'⟩, by simp only [height_node]; omega,
            by simp only [height_node]; exact hbal_lo, fun x => ?_,
            by simp only [height_node]; omega⟩
          rw [toList_balance, toList, hlist_l]
          simp only [List.mem_append, List.mem_singleton]
          constructor
          · rintro ((hx | rfl) | hrx)
            · exact ⟨fun h' => hnot_l (by rw [hlist_l]; simp [h' ▸ hx]),
                Or.inl (Or.inl (Or.inl hx))⟩
            · exact ⟨fun h' => hnot_l (by rw [hlist_l]; simp [h']), Or.inl (Or.inl (Or.inr rfl))⟩
            · exact ⟨fun h' => hnot_r (h' ▸ hrx), Or.inr hrx⟩
          · rintro ⟨hne, ((hx | rfl) | rfl) | hrx⟩
            · exact Or.inl (Or.inl hx)
            · exact Or.inl (Or.inr rfl)
            · exact absurd rfl hne
            · exact Or.inr hrx

end MaxAvl

end

end Papers.arxiv_2510_16454
