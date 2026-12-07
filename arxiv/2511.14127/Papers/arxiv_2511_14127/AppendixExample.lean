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

public import Papers.arxiv_2511_14127.Defs

import CslibFrontier.Foundations.BooleanAnalysis.Fourier
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Example Towards the Exact Characterization (Example 1.3 & Appendix A)

This module formalizes Example 1.3 (`ex:conj`) and both claims of Appendix A (`clm:conj_exp` and
the 3-local exact sampling claim): the symmetric distribution
`P = U_{1/4}^n + 2^{-(n+1)} D_even - 2^{-(n+1)} D_odd`
is not a mixture of `D_even`, `D_odd`, and dyadic product distributions `U_{a/2^d}^n` (`a ≠ 2^(d-1)`
when `d ≥ 1`, for `n ≥ max 3 (2^d + 1)`), yet can be sampled exactly by a 3-local function via the
bitwise AND of `D_even` and `U^n`.

## Main definitions

- `conjExampleDist`: the signed-perturbation distribution `P` of Example 1.3.
- `conjExampleSampler`: an explicit 3-local map sampling `conjExampleDist` exactly from `2n`
  uniform random bits.

## Main results

- `conjExampleDist_ne_mainMixture`: Claim A.1 (`clm:conj_exp`).
- `isLocal_conjExampleSampler`, `outputDist_conjExampleSampler`: the 3-local exact sampling claim
  of Appendix A.
-/

open scoped BigOperators NNReal ENNReal Matrix
open Cslib Cslib.BitString Cslib.Probability.PMF

namespace Papers.arxiv_2511_14127

public section

/-- The bitwise-AND distribution of `D_even` and `U^n` on `BitString n`. -/
noncomputable def conjExampleDist (n : ℕ) : PMF (BitString n) :=
  (evenUniform n).bind fun x =>
    (uniformOfFintype (BitString n)).map fun y i => x i && y i

/-- An explicit 3-local sampler for `conjExampleDist n` using `2 * n` input bits:
the first `n` bits generate `D_even` via the telescoping XOR `x_i ⊕ x_{i+1}`, and the second
`n` bits provide an independent uniform mask `y_i`. -/
def conjExampleSampler (n : ℕ) : BitString (2 * n) → BitString n :=
  fun z i =>
    let x : BitString n := fun j => z ⟨j.1, by omega⟩
    let y : BitString n := fun j => z ⟨n + j.1, by omega⟩
    let next : Fin n :=
      ⟨(i.1 + 1) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (by have := i.isLt; omega))⟩
    (xor (x i) (x next)) && y i

theorem isLocal_conjExampleSampler (n : ℕ) : IsLocal 3 (conjExampleSampler n) := by
  intro i
  let j₁ : Fin (2 * n) := ⟨i.1, by have := i.isLt; omega⟩
  let j₂ : Fin (2 * n) := ⟨(i.1 + 1) % n, by
    have hpos : 0 < n := Nat.pos_of_ne_zero (by have := i.isLt; omega)
    exact lt_trans (Nat.mod_lt _ hpos) (by omega)⟩
  let j₃ : Fin (2 * n) := ⟨n + i.1, by have := i.isLt; omega⟩
  have hsub : depInputs (conjExampleSampler n) i ⊆ {j₁, j₂, j₃} := by
    intro j hj
    rw [mem_depInputs_iff] at hj
    obtain ⟨z, hz⟩ := hj
    by_contra hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    obtain ⟨h1, h2, h3⟩ := hnot
    apply hz
    have h1' : (⟨i.1, by have := i.isLt; omega⟩ : Fin (2 * n)) ≠ j := Ne.symm h1
    have h2' : (⟨(i.1 + 1) % n, by
        have hpos : 0 < n := Nat.pos_of_ne_zero (by have := i.isLt; omega)
        exact lt_trans (Nat.mod_lt _ hpos) (by omega)⟩ : Fin (2 * n)) ≠ j := Ne.symm h2
    have h3' : (⟨n + i.1, by have := i.isLt; omega⟩ : Fin (2 * n)) ≠ j := Ne.symm h3
    simp only [conjExampleSampler]
    rw [Function.update_of_ne h1', Function.update_of_ne h2', Function.update_of_ne h3']
  calc
    (depInputs (conjExampleSampler n) i).card ≤ ({j₁, j₂, j₃} : Finset (Fin (2 * n))).card :=
      Finset.card_le_card hsub
    _ ≤ 3 := by
      exact le_trans (Finset.card_insert_le _ _)
        (Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _) (by simp)) 1)

theorem conjExampleDist_apply_toReal {n : ℕ} (hn : 1 ≤ n) (z : BitString n) :
    (conjExampleDist n z).toReal =
      ((3 : ℝ) ^ (n - weight z) + (-1 : ℝ) ^ (weight z)) / (4 : ℝ) ^ n := by
  classical
  have hpow4 : ((4 : ℝ) ^ n) ≠ 0 := by positivity
  have hevCard : ((evenStrings n).card : ℝ) = (2 : ℝ) ^ (n - 1) := by
    exact_mod_cast card_evenStrings hn
  have hevCard_ne : ((evenStrings n).card : ℝ) ≠ 0 := by rw [hevCard]; positivity
  -- Compute `(conjExampleDist n z).toReal` by summing over `x ∈ evenStrings n` dominating `z`.
  have hbind : (conjExampleDist n z).toReal =
      ∑ x : BitString n, (evenUniform n x).toReal *
        (((uniformOfFintype (BitString n)).map fun y i => x i && y i) z).toReal := by
    simp only [conjExampleDist, PMF.bind_apply, tsum_fintype]
    rw [ENNReal.toReal_sum (fun x _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      (PMF.apply_ne_top _ _))]
    congr 1; ext x; exact ENNReal.toReal_mul
  rw [hbind]
  -- Evaluate the inner map probability for each `x : BitString n`.
  have hinner : ∀ x : BitString n,
      (((uniformOfFintype (BitString n)).map fun y i => x i && y i) z).toReal =
      if ∀ i, z i = true → x i = true then (1 / (2 : ℝ) ^ (weight x)) else 0 := by
    intro x
    rw [PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum (fun y _ => by split_ifs <;> simp)]
    have hterm : ∑ y : BitString n,
        (@ite ℝ≥0∞ (z = fun i => x i && y i) (Classical.propDecidable _)
          (uniformOfFintype (BitString n) y) 0).toReal =
        ∑ y : BitString n, if z = (fun i => x i && y i) then (1 / (2 : ℝ) ^ n) else 0 := by
      refine Finset.sum_congr rfl (fun y _ => ?_)
      by_cases h : z = fun i => x i && y i
      · simp only [h, ↓reduceIte, uniformOfFintype_apply, Cslib.BitString.card, ENNReal.toReal_inv,
          Nat.cast_pow, Nat.cast_ofNat, ENNReal.toReal_pow, ENNReal.toReal_ofNat, one_div]
      · simp [h]
    rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    by_cases hdom : ∀ i, z i = true → x i = true
    · rw [ite_eq_left_iff.mpr (fun hc => absurd hdom hc)]
      have hcard : (Finset.univ.filter (fun y : BitString n => z = fun i => x i && y i)).card =
          2 ^ (n - weight x) := by
        let S : Finset (Fin n) := Finset.univ.filter (fun i => x i = false)
        have hScard : S.card = n - weight x := by
          simpa [S, Fintype.card_fin] using card_filter_eq_false_eq_card_sub_weight x
        have hbij : (Finset.univ.filter (fun y : BitString n => z = fun i => x i && y i)).card =
            Fintype.card (S → Bool) := by
          refine Finset.card_bij (fun y _ i => y i.1) ?_ ?_ ?_
          · intro y _ ; exact Finset.mem_univ _
          · intro y₁ hy₁ y₂ hy₂ heq
            have h1 := (Finset.mem_filter.mp hy₁).2
            have h2 := (Finset.mem_filter.mp hy₂).2
            ext i
            by_cases hxi : x i = true
            · have e1 := congrFun h1 i
              have e2 := congrFun h2 i
              simp only [hxi, Bool.true_and] at e1 e2
              rw [← e1, e2]
            · have hxf : x i = false := by cases hx : x i <;> simp_all
              exact congrFun heq ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxf⟩⟩
          · intro g _
            let y : BitString n := fun i =>
              if hi : i ∈ S then g ⟨i, hi⟩ else z i
            refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · ext i
              by_cases hi : i ∈ S
              · have hxf : x i = false := (Finset.mem_filter.mp hi).2
                have hzf : z i = false := by
                  cases hz : z i
                  · rfl
                  · have := hdom i hz; simp_all
                simp [hxf, hzf]
              · have hxt : x i = true := by
                  have : ¬x i = false := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
                  cases hx : x i <;> simp_all
                simp [y, hi, hxt]
            · ext ⟨i, hi⟩
              simp [y, hi]
        rw [hbij, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hScard]
      rw [hcard]
      have hle : weight x ≤ n := weight_le_length x
      have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ (weight x) * (2 : ℝ) ^ (n - weight x) := by
        rw [← pow_add, Nat.add_sub_of_le hle]
      push_cast
      rw [hpow]
      field_simp
    · rw [ite_eq_right_iff.mpr (fun hc => absurd hc hdom)]
      have hempty : Finset.univ.filter (fun y : BitString n => z = fun i => x i && y i) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro y _ heq
        apply hdom
        intro i hzi
        have h1 := congrFun heq i
        rw [hzi] at h1
        cases hx : x i
        · simp [hx] at h1
        · rfl
      simp [hempty]
  simp_rw [hinner]
  -- Rewrite the sum over `x` in terms of `T = {i | x i = true ∧ z i = false} ⊆ {i | z i = false}`.
  let Z0 : Finset (Fin n) := Finset.univ.filter (fun i => z i = false)
  have hZ0card : Z0.card = n - weight z := by
    simpa [Z0, Fintype.card_fin] using card_filter_eq_false_eq_card_sub_weight z
  have hsum_eq :
      ∑ x : BitString n, (evenUniform n x).toReal *
        (if ∀ i, z i = true → x i = true then (1 / (2 : ℝ) ^ (weight x)) else 0) =
      ∑ T ∈ Z0.powerset,
        (if Even (weight z + T.card) then (1 / (2 : ℝ) ^ (n - 1)) * (1 / (2 : ℝ) ^ (weight z +
          T.card))
         else 0) := by
    let φ : Finset (Fin n) → BitString n := fun T i => decide (z i = true ∨ i ∈ T)
    have hφ_weight : ∀ T ∈ Z0.powerset, weight (φ T) = weight z + T.card := by
      intro T hT
      have hdisj : Disjoint (Finset.univ.filter (fun i => z i = true)) T := by
        rw [Finset.disjoint_left]
        intro i hzi hiT
        have hzf : z i = false := (Finset.mem_filter.mp (Finset.mem_powerset.mp hT hiT)).2
        have hzt : z i = true := (Finset.mem_filter.mp hzi).2
        simp_all
      have hfilt : Finset.univ.filter (fun i => φ T i = true) =
          Finset.univ.filter (fun i => z i = true) ∪ T := by
        ext i; simp [φ]
      rw [weight_eq_card_subtype, Fintype.card_subtype, hfilt, Finset.card_union_of_disjoint hdisj,
        weight_eq_card_subtype, Fintype.card_subtype]
    have hsum1 :
        ∑ x : BitString n, (evenUniform n x).toReal *
          (if ∀ i, z i = true → x i = true then (1 / (2 : ℝ) ^ (weight x)) else 0) =
        ∑ x ∈ Finset.univ.filter (fun x : BitString n => ∀ i, z i = true → x i = true),
          if Even (weight x) then (1 / (2 : ℝ) ^ (n - 1)) * (1 / (2 : ℝ) ^ (weight x)) else 0 := by
      rw [Finset.sum_filter]
      congr 1; ext x
      by_cases hdom : ∀ i, z i = true → x i = true
      · rw [ite_eq_left_iff.mpr (fun hc => absurd hdom hc),
          ite_eq_left_iff.mpr (fun hc => absurd hdom hc)]
        have hmem : x ∈ evenStrings n ↔ Even (weight x) := mem_evenStrings_iff x
        by_cases hev : Even (weight x)
        · rw [ite_eq_left_iff.mpr (fun hc => absurd hev hc), evenUniform_apply]
          split_ifs with h1
          · rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, hevCard]
            simp only [one_div]
          · exact absurd (hmem.mpr hev) h1
        · rw [ite_eq_right_iff.mpr (fun hc => absurd hc hev), evenUniform_apply]
          split_ifs with h1
          · exact absurd (hmem.mp h1) hev
          · rw [ENNReal.toReal_zero, zero_mul]
      · rw [ite_eq_right_iff.mpr (fun hc => absurd hc hdom),
          ite_eq_right_iff.mpr (fun hc => absurd hc hdom), mul_zero]
    rw [hsum1]
    symm
    refine Finset.sum_bij (fun T _ => φ T) ?_ ?_ ?_ ?_
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro i hzi
      simp [φ, hzi]
    · intro T₁ hT₁ T₂ hT₂ heq
      ext i
      constructor
      · intro hi₁
        have hzf : z i = false := (Finset.mem_filter.mp (Finset.mem_powerset.mp hT₁ hi₁)).2
        have h1 := congrFun heq i
        simpa [φ, hzf, hi₁] using h1.symm
      · intro hi₂
        have hzf : z i = false := (Finset.mem_filter.mp (Finset.mem_powerset.mp hT₂ hi₂)).2
        have h1 := congrFun heq i
        simpa [φ, hzf, hi₂] using h1
    · intro x hx
      have hdom := (Finset.mem_filter.mp hx).2
      let T : Finset (Fin n) := Finset.univ.filter (fun i => x i = true ∧ z i = false)
      refine ⟨T, ?_, ?_⟩
      · rw [Finset.mem_powerset]
        intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.2⟩
      · ext i
        cases hzi : z i
        · cases hxi : x i <;> simp [φ, T, hzi, hxi]
        · simp [φ, hzi, hdom i hzi]
    · intro T hT
      rw [hφ_weight T hT]
  rw [hsum_eq]
  -- Use `if Even k then 1 else 0 = (1 + (-1)^k) / 2` and the binomial theorem on `Z0.powerset`.
  have hite : ∀ T ∈ Z0.powerset,
      (if Even (weight z + T.card) then
        (1 / (2 : ℝ) ^ (n - 1)) * (1 / (2 : ℝ) ^ (weight z + T.card)) else 0) =
      (1 / (2 : ℝ) ^ (n + weight z)) *
        ((1 / 2 : ℝ) ^ T.card + (-1 : ℝ) ^ (weight z) * (-(1 / 2 : ℝ)) ^ T.card) := by
    intro T _
    have hpow_n : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, mul_comm]
    have hsign : (if Even (weight z + T.card) then (1 : ℝ) else 0) =
        (1 + (-1 : ℝ) ^ (weight z + T.card)) / 2 := by
      by_cases h : Even (weight z + T.card)
      · simp [h, h.neg_one_pow]
      · have hodd : Odd (weight z + T.card) := Nat.not_even_iff_odd.mp h
        simp [h, hodd.neg_one_pow]
    have h1 : (if Even (weight z + T.card) then
        (1 / (2 : ℝ) ^ (n - 1)) * (1 / (2 : ℝ) ^ (weight z + T.card)) else 0) =
        (if Even (weight z + T.card) then (1 : ℝ) else 0) *
          ((1 / (2 : ℝ) ^ (n - 1)) * (1 / (2 : ℝ) ^ (weight z + T.card))) := by
      split_ifs <;> ring
    have hneg_pow : (-(1 / 2 : ℝ)) ^ T.card = (-1 : ℝ) ^ T.card / (2 : ℝ) ^ T.card := by
      rw [show -(1 / 2 : ℝ) = (-1 : ℝ) / 2 by ring, div_pow]
    rw [h1, hsign, pow_add, pow_add, pow_add, hneg_pow, one_div_pow, hpow_n]
    ring
  rw [Finset.sum_congr rfl hite, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hpowsum : ∀ (r : ℝ), ∑ T ∈ Z0.powerset, r ^ T.card = (1 + r) ^ Z0.card := by
    intro r
    have h := Finset.prod_add (s := Z0) (f := fun _ : Fin n => r) (g := fun _ => (1 : ℝ))
    simpa [Finset.prod_const, add_comm] using h.symm
  rw [hpowsum (1 / 2), hpowsum (-(1 / 2)), hZ0card]
  have h1 : (1 + (1 / 2 : ℝ)) = 3 / 2 := by norm_num
  have h2 : (1 + (-(1 / 2 : ℝ))) = 1 / 2 := by norm_num
  rw [h1, h2, div_pow, div_pow, one_pow]
  have hpow_split : (2 : ℝ) ^ (n + weight z) * (2 : ℝ) ^ (n - weight z) = (4 : ℝ) ^ n := by
    rw [← pow_add, show n + weight z + (n - weight z) = 2 * n by
      have := weight_le_length z; omega, pow_mul]
    norm_num
  have h2a : (2 : ℝ) ^ (n + weight z) ≠ 0 := by positivity
  have h2b : (2 : ℝ) ^ (n - weight z) ≠ 0 := by positivity
  calc
    1 / (2 : ℝ) ^ (n + weight z) *
        ((3 : ℝ) ^ (n - weight z) / (2 : ℝ) ^ (n - weight z) +
          (-1 : ℝ) ^ weight z * (1 / (2 : ℝ) ^ (n - weight z)))
        = ((3 : ℝ) ^ (n - weight z) + (-1 : ℝ) ^ weight z) /
            ((2 : ℝ) ^ (n + weight z) * (2 : ℝ) ^ (n - weight z)) := by
          field_simp
    _ = ((3 : ℝ) ^ (n - weight z) + (-1 : ℝ) ^ weight z) / (4 : ℝ) ^ n := by
          rw [hpow_split]

/-- Explicit decomposition `P(x) = U_{1/4}^n(x) + 2^{-(n+1)} D_even(x) - 2^{-(n+1)} D_odd(x)`. -/
theorem conjExampleDist_eq_signed_decomp {n : ℕ} (hn : 1 ≤ n) (x : BitString n) :
    (conjExampleDist n x).toReal =
      (biasedProduct n (1 / 4) (by norm_num) (by norm_num) x).toReal +
        (1 / (2 : ℝ) ^ (n + 1)) * (evenUniform n x).toReal -
        (1 / (2 : ℝ) ^ (n + 1)) * (oddUniform n hn x).toReal := by
  rw [conjExampleDist_apply_toReal hn x, biasedProduct_apply]
  have hbp :
      ((ENNReal.ofReal (1 / 4 : ℝ)) ^ weight x *
        (ENNReal.ofReal (1 - 1 / 4 : ℝ)) ^ (n - weight x)).toReal =
      (3 : ℝ) ^ (n - weight x) / (4 : ℝ) ^ n := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
    have h34 : (1 - 1 / 4 : ℝ) = 3 / 4 := by norm_num
    rw [h34, div_pow, div_pow, one_pow]
    have h4 : (4 : ℝ) ^ weight x * (4 : ℝ) ^ (n - weight x) = (4 : ℝ) ^ n := by
      rw [← pow_add, Nat.add_sub_of_le (weight_le_length x)]
    have h4a : (4 : ℝ) ^ weight x ≠ 0 := by positivity
    have h4b : (4 : ℝ) ^ (n - weight x) ≠ 0 := by positivity
    rw [← h4]
    field_simp [h4a, h4b]
  rw [hbp]
  have hevCard : ((evenStrings n).card : ℝ) = (2 : ℝ) ^ (n - 1) := by
    exact_mod_cast card_evenStrings hn
  have hoddCard : ((oddStrings n).card : ℝ) = (2 : ℝ) ^ (n - 1) := by
    exact_mod_cast card_oddStrings hn
  have hpow4 : (2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (n - 1) = (4 : ℝ) ^ n := by
    rw [← pow_add, show n + 1 + (n - 1) = 2 * n by omega, pow_mul]
    norm_num
  by_cases hev : Even (weight x)
  · have hnodd : ¬Odd (weight x) := Nat.not_odd_iff_even.mpr hev
    have hmem_e : x ∈ evenStrings n := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hev⟩
    have hnot_o : x ∉ oddStrings n := fun h => hnodd (Finset.mem_filter.mp h).2
    simp only [evenUniform_apply, oddUniform_apply, hmem_e, hnot_o, ↓reduceIte,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_zero, hevCard, mul_zero,
      sub_zero, hev.neg_one_pow]
    rw [← hpow4]
    have h2a : (2 : ℝ) ^ (n + 1) ≠ 0 := by positivity
    have h2b : (2 : ℝ) ^ (n - 1) ≠ 0 := by positivity
    field_simp [h2a, h2b]
  · have hodd : Odd (weight x) := Nat.not_even_iff_odd.mp hev
    have hnot_e : x ∉ evenStrings n := fun h => hev (Finset.mem_filter.mp h).2
    have hmem_o : x ∈ oddStrings n := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hodd⟩
    simp only [evenUniform_apply, oddUniform_apply, hnot_e, hmem_o, ↓reduceIte,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_zero, hoddCard, mul_zero,
      add_zero, hodd.neg_one_pow]
    rw [← hpow4]
    have h2a : (2 : ℝ) ^ (n + 1) ≠ 0 := by positivity
    have h2b : (2 : ℝ) ^ (n - 1) ≠ 0 := by positivity
    field_simp [h2a, h2b]; ring

theorem isSymmetric_conjExampleDist {n : ℕ} (hn : 1 ≤ n) : IsSymmetric (conjExampleDist n) := by
  rw [isSymmetric_iff_apply_eq_of_weight_eq]
  intro x y hxy
  have h1 := conjExampleDist_apply_toReal hn x
  have h2 := conjExampleDist_apply_toReal hn y
  rw [hxy] at h1
  exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
    (h1.trans h2.symm)

/-- Recursive prefix XOR of a bitstring `u : BitString n`. -/
private def prefixXor {n : ℕ} (u : BitString n) : ℕ → Bool
  | 0 => false
  | k + 1 => if hk : k < n then xor (u ⟨k, hk⟩) (prefixXor u k) else prefixXor u k

/-- The explicit 3-local sampler `conjExampleSampler n` produces `conjExampleDist n` exactly
(for all `n ≥ 1`). -/
theorem outputDist_conjExampleSampler {n : ℕ} (hn : 1 ≤ n) :
    outputDist (conjExampleSampler n) = conjExampleDist n := by
  -- First show that the telescoping XOR map `x ↦ (x_i ⊕ x_{i+1})` maps `U^n` to `D_even`.
  let tele : BitString n → BitString n := fun x i =>
    xor (x i) (x ⟨(i.1 + 1) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (by omega))⟩)
  have htele_even : ∀ x : BitString n, Even (weight (tele x)) := by
    intro x
    have hmod : (∑ i : Fin n, (tele x i).toNat) % 2 = 0 := by
      have hxor : ∀ a b : Bool, (xor a b).toNat % 2 = (a.toNat + b.toNat) % 2 := by
        intro a b; cases a <;> cases b <;> decide
      have h1 : (∑ i : Fin n, (tele x i).toNat) % 2 =
          (∑ i : Fin n, ((x i).toNat +
            (x ⟨(i.1 + 1) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (by omega))⟩).toNat)) % 2 := by
        rw [Finset.sum_nat_mod, Finset.sum_nat_mod (f := fun i : Fin n =>
          (x i).toNat +
            (x ⟨(i.1 + 1) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (by omega))⟩).toNat)]
        congr 1
        refine Finset.sum_congr rfl (fun i _ => hxor _ _)
      rw [h1, Finset.sum_add_distrib]
      let shift : Fin n ≃ Fin n :=
        { toFun := fun i => ⟨(i.1 + 1) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (by omega))⟩
          invFun := fun i => ⟨(i.1 + n - 1) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (by omega))⟩
          left_inv := fun ⟨k, hk⟩ => by
            ext; dsimp
            by_cases hkn : k + 1 < n
            · rw [Nat.mod_eq_of_lt hkn, show k + 1 + n - 1 = k + n by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt hk]
            · have hk1 : k + 1 = n := by omega
              rw [hk1, Nat.mod_self, show 0 + n - 1 = n - 1 by omega, Nat.mod_eq_of_lt (by omega)]
              omega
          right_inv := fun ⟨k, hk⟩ => by
            ext; dsimp
            by_cases hk0 : k = 0
            · subst hk0
              have hlt : n - 1 < n := by omega
              rw [show 0 + n - 1 = n - 1 by omega, Nat.mod_eq_of_lt hlt,
                show n - 1 + 1 = n by omega, Nat.mod_self]
            · have hlt : k - 1 < n := by omega
              rw [show k + n - 1 = (k - 1) + n by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt hlt, show k - 1 + 1 = k by omega, Nat.mod_eq_of_lt hk] }
      have hsum_eq : ∑ i : Fin n, (x (shift i)).toNat = ∑ i : Fin n, (x i).toNat :=
        Fintype.sum_equiv shift _ _ (fun _ => rfl)
      rw [show (∑ i : Fin n,
          (x ⟨(i.1 + 1) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (by omega))⟩).toNat) =
          ∑ i : Fin n, (x (shift i)).toNat from rfl, hsum_eq, ← two_mul]
      omega
    rw [weight_eq_sum_toNat]
    exact Nat.even_iff.mpr hmod
  have htele_dist : (uniformOfFintype (BitString n)).map tele = evenUniform n := by
    ext u
    rw [PMF.map_apply, tsum_fintype, evenUniform_apply]
    by_cases hu : u ∈ evenStrings n
    · simp only [hu, ↓reduceIte]
      have hev : Even (weight u) := (Finset.mem_filter.mp hu).2
      -- Exactly 2 preimages `x` satisfy `tele x = u`, determined by `x 0 ∈ {false, true}`.
      have hcard_pre : (Finset.univ.filter (fun x : BitString n => u = tele x)).card = 2 := by
        let build : Bool → BitString n := fun b j => xor b (prefixXor u j.1)
        have hbuild_zero : ∀ b, build b ⟨0, hn⟩ = b := by
          intro b; simp [build, prefixXor]
        have hbuild_step : ∀ b (k : ℕ) (hk : k + 1 < n),
            xor (build b ⟨k, by omega⟩) (build b ⟨k + 1, hk⟩) = u ⟨k, by omega⟩ := by
          intro b k hk
          have h1 : prefixXor u (k + 1) = xor (u ⟨k, by omega⟩) (prefixXor u k) := by
            simp [prefixXor, show k < n by omega]
          simp only [build, h1]
          cases b <;> cases u ⟨k, by omega⟩ <;> cases prefixXor u k <;> rfl
        have htotal_xor : prefixXor u n = false := by
          have hpar : ∀ (m : ℕ) (hm : m ≤ n),
              (prefixXor u m).toNat =
              (∑ j ∈ Finset.range m, if hj : j < n then (u ⟨j, hj⟩).toNat else 0) % 2 := by
            intro m
            induction m with
            | zero => intro _; simp [prefixXor]
            | succ m ih =>
              intro hm
              have hm_lt : m < n := by omega
              simp only [prefixXor, hm_lt, ↓reduceDIte, Finset.sum_range_succ]
              have hprev := ih (by omega)
              have hxor : ∀ a b : Bool, (xor a b).toNat = (a.toNat + b.toNat) % 2 := by
                intro a b; cases a <;> cases b <;> decide
              rw [hxor, hprev]
              omega
          have hsum_u : (∑ j ∈ Finset.range n, if hj : j < n then (u ⟨j, hj⟩).toNat else 0) =
              weight u := by
            rw [weight_eq_sum_toNat]
            refine Finset.sum_bij (fun j hj => ⟨j, Finset.mem_range.mp hj⟩) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro j₁ _ j₂ _ h; exact congrArg Fin.val h
            · intro i _; exact ⟨i.1, Finset.mem_range.mpr i.isLt, rfl⟩
            · intro j hj; simp [Finset.mem_range.mp hj]
          have h0 := hpar n le_rfl
          rw [hsum_u, Nat.even_iff.mp hev] at h0
          cases hb : prefixXor u n <;> simp_all
        have hbuild_tele : ∀ b : Bool, tele (build b) = u := by
          intro b
          ext ⟨k, hk⟩
          by_cases hkn : k + 1 < n
          · simp only [tele, Nat.mod_eq_of_lt hkn]
            exact hbuild_step b k hkn
          · have hk1 : k + 1 = n := by omega
            simp only [tele, hk1, Nat.mod_self]
            rw [hbuild_zero]
            have hlast : prefixXor u (k + 1) = xor (u ⟨k, hk⟩) (prefixXor u k) := by
              simp [prefixXor, hk]
            rw [hk1] at hlast
            rw [hlast] at htotal_xor
            simp only [build]
            cases b <;> cases hu' : u ⟨k, hk⟩ <;> cases hp : prefixXor u k <;>
              simp [hu', hp] at htotal_xor ⊢
        have huniq : ∀ x : BitString n, u = tele x → x = build (x ⟨0, hn⟩) := by
          intro x hx
          ext ⟨k, hk⟩
          induction k with
          | zero => simp [hbuild_zero]
          | succ k ih =>
            have hstep_x : xor (x ⟨k, by omega⟩) (x ⟨k + 1, hk⟩) = u ⟨k, by omega⟩ := by
              have := congrFun hx.symm ⟨k, by omega⟩
              simpa [tele, Nat.mod_eq_of_lt hk] using this
            have hstep_b := hbuild_step (x ⟨0, hn⟩) k hk
            rw [ih (by omega)] at hstep_x
            have heq := hstep_x.trans hstep_b.symm
            cases hb : build (x ⟨0, hn⟩) ⟨k, by omega⟩
            · simpa [hb] using heq
            · simpa [hb] using heq
        have hset : Finset.univ.filter (fun x : BitString n => u = tele x) =
            {build false, build true} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · intro hx
            cases h0 : x ⟨0, hn⟩
            · left; exact h0 ▸ huniq x hx
            · right; exact h0 ▸ huniq x hx
          · rintro (rfl | rfl)
            · exact (hbuild_tele false).symm
            · exact (hbuild_tele true).symm
        rw [hset, Finset.card_pair]
        intro hne
        have := congrFun hne ⟨0, hn⟩
        simp [hbuild_zero] at this
      have hsum : (∑ x : BitString n,
          @ite ℝ≥0∞ (u = tele x) (Classical.propDecidable _)
            (uniformOfFintype (BitString n) x) 0) =
          (2 : ℝ≥0∞) * ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ := by
        have hdec : (∑ x : BitString n,
              @ite ℝ≥0∞ (u = tele x) (Classical.propDecidable _)
                (uniformOfFintype (BitString n) x) 0) =
            ∑ x : BitString n, if u = tele x then uniformOfFintype (BitString n) x else 0 :=
          Finset.sum_congr rfl (fun x _ => by split_ifs <;> rfl)
        rw [hdec, ← Finset.sum_filter]
        have hconst : ∀ x ∈ Finset.univ.filter (fun x : BitString n => u = tele x),
            uniformOfFintype (BitString n) x = ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ := by
          intro x _
          rw [uniformOfFintype_apply, Cslib.BitString.card]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcard_pre, nsmul_eq_mul]
        norm_cast
      rw [hsum, card_evenStrings hn]
      have hpow : (2 ^ n : ℕ) = 2 * 2 ^ (n - 1) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, mul_comm]
      rw [hpow]
      push_cast
      rw [ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by simp)), ← mul_assoc,
        ENNReal.mul_inv_cancel (by norm_num) (by simp), one_mul]
    · simp only [hu, ↓reduceIte]
      refine Finset.sum_eq_zero (fun x _ => ?_)
      have hne : u ≠ tele x := by
        intro heq
        apply hu
        rw [heq]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, htele_even x⟩
      simp [hne]
  -- Split `BitString (2 * n)` into `(BitString n) × (BitString n)`.
  let e : BitString n × BitString n ≃ BitString (2 * n) :=
    { toFun := fun p k => if hk : k.1 < n then p.1 ⟨k.1, hk⟩ else p.2 ⟨k.1 - n, by omega⟩
      invFun := fun z => (fun j => z ⟨j.1, by omega⟩, fun j => z ⟨n + j.1, by omega⟩)
      left_inv := fun ⟨x, y⟩ => by
        ext j
        · simp [j.isLt]
        · have hnot : ¬n + j.1 < n := by omega
          simp [hnot]
      right_inv := fun z => by
        ext ⟨k, hk⟩
        by_cases hkn : k < n
        · simp [hkn]
        · have hk' : n + (k - n) = k := by omega
          simp [hkn, hk'] }
  have hcomp : ∀ p : BitString n × BitString n,
      conjExampleSampler n (e p) = fun i => tele p.1 i && p.2 i := by
    intro ⟨x, y⟩
    ext i
    have hnot : ¬n + i.1 < n := by omega
    have hlt1 : i.1 < n := i.isLt
    have hlt2 : (i.1 + 1) % n < n := Nat.mod_lt _ (Nat.pos_of_ne_zero (by omega))
    simp [conjExampleSampler, tele, e, hlt1, hlt2, hnot]
  rw [outputDist_eq_map_equiv e, conjExampleDist, ← htele_dist, PMF.bind_map]
  simp only [Function.comp_def, hcomp]
  exact (uniformOfFintype_bind_map
    (fun (x y : BitString n) (i : Fin n) => tele x i && y i)).symm

/-- Parity character expectation under `biasedProduct n γ` equals `(1 - 2γ)^|S|`. -/
private theorem sum_biasedProduct_mul_chi {n : ℕ} {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1)
    (S : Finset (Fin n)) :
    ∑ x : BitString n, (biasedProduct n γ h0 h1 x).toReal * chi ℝ S x =
      (1 - 2 * γ) ^ S.card := by
  classical
  have hpi : ∀ x : BitString n, (biasedProduct n γ h0 h1 x).toReal * chi ℝ S x =
      ∏ i : Fin n, (biasedBit γ h0 h1 (x i)).toReal * (if i ∈ S then signVal (x i) else 1) := by
    intro x
    rw [biasedProduct_apply_prod, ENNReal.toReal_prod, chi_eq_prod_signVal, Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
    refine Finset.prod_congr (by ext i; simp) (fun i _ => rfl)
  simp_rw [hpi]
  rw [← Fintype.prod_sum (fun i b =>
    (biasedBit γ h0 h1 b).toReal * if i ∈ S then signVal b else 1)]
  have hcoord : ∀ i : Fin n,
      (∑ b : Bool, (biasedBit γ h0 h1 b).toReal * (if i ∈ S then signVal b else 1)) =
      if i ∈ S then (1 - 2 * γ) else 1 := by
    intro i
    simp only [Fintype.sum_bool, biasedBit_apply_toReal, ↓reduceIte, Bool.false_eq_true, signVal]
    by_cases hi : i ∈ S
    · simp [hi]; ring
    · simp [hi]
  simp_rw [hcoord]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  congr 2
  ext i; simp

/-- Parity character expectation under `D_even` vanishes for `0 < S.card < n`. -/
private theorem sum_evenUniform_mul_chi_of_pos_of_lt {n : ℕ} {S : Finset (Fin n)}
    (hS0 : 0 < S.card) (hSn : S.card < n) :
    ∑ x : BitString n, (evenUniform n x).toReal * chi ℝ S x = 0 := by
  obtain ⟨i, hiS⟩ := Finset.card_pos.mp hS0
  have hne : S ≠ Finset.univ := fun h => by rw [h, Finset.card_univ, Fintype.card_fin] at hSn; omega
  obtain ⟨j, hjS⟩ : ∃ j : Fin n, j ∉ S := by
    by_contra hall
    push Not at hall
    exact hne (Finset.eq_univ_iff_forall.mpr hall)
  have hij : i ≠ j := fun h => hjS (h ▸ hiS)
  -- Flipping both `i` and `j` preserves parity of weight (hence `evenUniform`) and negates `chi S`.
  let flip : BitString n ≃ BitString n :=
    { toFun := fun x => Function.update (Function.update x i (!x i)) j (!x j)
      invFun := fun x => Function.update (Function.update x i (!x i)) j (!x j)
      left_inv := fun x => by
        ext k
        by_cases hkj : k = j
        · subst hkj; simp
        · by_cases hki : k = i
          · subst hki; simp [Function.update_of_ne hij]
          · simp [Function.update_of_ne hkj, Function.update_of_ne hki]
      right_inv := fun x => by
        ext k
        by_cases hkj : k = j
        · subst hkj; simp
        · by_cases hki : k = i
          · subst hki; simp [Function.update_of_ne hij]
          · simp [Function.update_of_ne hkj, Function.update_of_ne hki] }
  have hpar : ∀ x : BitString n, Even (weight (flip x)) ↔ Even (weight x) := by
    intro x
    have hflip_one : ∀ (y : BitString n) (k : Fin n),
        Even (weight (Function.update y k (!y k))) ↔ ¬Even (weight y) := by
      intro y k
      cases hyk : y k
      · have hw : weight (Function.update y k true) = weight y + 1 := weight_update_true hyk
        simp [hw, Nat.even_add_one]
      · have hw : weight (Function.update y k false) + 1 = weight y := weight_update_false hyk
        simp only [Bool.not_true]
        rw [← hw, Nat.even_add_one, not_not]
    have hxj : (Function.update x i (!x i)) j = x j := Function.update_of_ne hij.symm _ _
    have h1 := hflip_one (Function.update x i (!x i)) j
    rw [hxj] at h1
    have h2 := hflip_one x i
    simpa [flip] using h1.trans (not_congr h2) |>.trans not_not
  have hchi : ∀ x : BitString n, chi ℝ S (flip x) = -chi ℝ S x := by
    intro x
    rw [chi_eq_prod_signVal, chi_eq_prod_signVal,
      ← Finset.mul_prod_erase _ _ hiS, ← Finset.mul_prod_erase _ _ hiS]
    have hi_val : signVal (flip x i) = -signVal (x i) := by
      simp only [flip, Equiv.coe_fn_mk, Function.update_of_ne hij, Function.update_self]
      cases x i <;> simp [signVal]
    have hrest : ∏ k ∈ S.erase i, signVal (flip x k) = ∏ k ∈ S.erase i, signVal (x k) := by
      refine Finset.prod_congr rfl (fun k hk => ?_)
      have hki : k ≠ i := (Finset.mem_erase.mp hk).1
      have hkj : k ≠ j := fun h => hjS (h ▸ (Finset.mem_erase.mp hk).2)
      simp [flip, Function.update_of_ne hkj, Function.update_of_ne hki]
    rw [hi_val, hrest, neg_mul]
  have hprob : ∀ x : BitString n, evenUniform n (flip x) = evenUniform n x := by
    intro x
    simp [evenUniform_apply, mem_evenStrings_iff, hpar x]
  have hneg :
      (∑ x : BitString n, (evenUniform n x).toReal * chi ℝ S x) =
      -(∑ x : BitString n, (evenUniform n x).toReal * chi ℝ S x) := by
    calc
      ∑ x : BitString n, (evenUniform n x).toReal * chi ℝ S x
          = ∑ x : BitString n, (evenUniform n (flip x)).toReal * chi ℝ S (flip x) :=
              (Fintype.sum_equiv flip _ _ (fun _ => rfl)).symm
      _ = ∑ x : BitString n, -((evenUniform n x).toReal * chi ℝ S x) := by
              congr 1; ext x; rw [hprob, hchi, mul_neg]
      _ = -(∑ x : BitString n, (evenUniform n x).toReal * chi ℝ S x) := by
              rw [Finset.sum_neg_distrib]
  linarith

/-- Parity character expectation under `D_odd` vanishes for `0 < S.card < n`. -/
private theorem sum_oddUniform_mul_chi_of_pos_of_lt {n : ℕ} (hn : 1 ≤ n) {S : Finset (Fin n)}
    (hS0 : 0 < S.card) (hSn : S.card < n) :
    ∑ x : BitString n, (oddUniform n hn x).toReal * chi ℝ S x = 0 := by
  -- Use `evenUniform + oddUniform = 2 * uniform` and `sum_evenUniform_mul_chi_of_pos_of_lt`.
  have hunif : ∑ x : BitString n, chi ℝ S x = 0 := by
    have hSne : S ≠ ∅ := Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp hS0)
    rw [sum_chi]; simp [hSne]
  have hev := sum_evenUniform_mul_chi_of_pos_of_lt hS0 hSn
  have hevCard : ((evenStrings n).card : ℝ) = (2 : ℝ) ^ (n - 1) := by
    exact_mod_cast card_evenStrings hn
  have hoddCard : ((oddStrings n).card : ℝ) = (2 : ℝ) ^ (n - 1) := by
    exact_mod_cast card_oddStrings hn
  have hadd :
      (∑ x : BitString n, (evenUniform n x).toReal * chi ℝ S x) +
      (∑ x : BitString n, (oddUniform n hn x).toReal * chi ℝ S x) =
      (1 / (2 : ℝ) ^ (n - 1)) * ∑ x : BitString n, chi ℝ S x := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    congr 1; ext x
    by_cases h : Even (weight x)
    · have ho : ¬Odd (weight x) := Nat.not_odd_iff_even.mpr h
      have hmem_e : x ∈ evenStrings n := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      have hnot_o : x ∉ oddStrings n := fun hc => ho (Finset.mem_filter.mp hc).2
      simp [evenUniform_apply, oddUniform_apply, hmem_e, hnot_o, hevCard, one_div]
    · have ho : Odd (weight x) := Nat.not_even_iff_odd.mp h
      have hnot_e : x ∉ evenStrings n := fun hc => h (Finset.mem_filter.mp hc).2
      have hmem_o : x ∈ oddStrings n := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho⟩
      simp [evenUniform_apply, oddUniform_apply, hnot_e, hmem_o, hoddCard, one_div]
  rw [hev, hunif, zero_add, mul_zero] at hadd
  exact hadd

private theorem sum_evenUniform_mul_chi_univ (n : ℕ) :
    ∑ x : BitString n, (evenUniform n x).toReal * chi ℝ Finset.univ x = 1 := by
  have hchi : ∀ x : BitString n, chi ℝ Finset.univ x = (-1 : ℝ) ^ weight x := by
    intro x
    rw [chi_eq_prod_signVal, weight_eq_card_subtype, Fintype.card_subtype]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n => x i = true)]
    have h1 : ∏ i ∈ Finset.univ.filter (fun i : Fin n => x i = true), signVal (x i) =
        (-1 : ℝ) ^ (Finset.univ.filter (fun i : Fin n => x i = true)).card := by
      rw [← Finset.prod_const]
      refine Finset.prod_congr rfl (fun i hi => ?_)
      simp [(Finset.mem_filter.mp hi).2, signVal]
    have h2 : ∏ i ∈ Finset.univ.filter (fun i : Fin n => ¬x i = true), signVal (x i) = 1 := by
      refine Finset.prod_eq_one (fun i hi => ?_)
      have hxf : x i = false := by have := (Finset.mem_filter.mp hi).2; cases hx : x i <;> simp_all
      simp [hxf, signVal]
    rw [h1, h2, mul_one]
  have hsum : ∑ x : BitString n, (evenUniform n x).toReal * chi ℝ Finset.univ x =
      ∑ x : BitString n, (evenUniform n x).toReal := by
    refine Finset.sum_congr rfl (fun x _ => ?_)
    by_cases h : Even (weight x)
    · rw [hchi, h.neg_one_pow, mul_one]
    · simp [evenUniform_apply, mem_evenStrings_iff, h]
  rw [hsum]
  have h1 := PMF.tsum_coe (evenUniform n)
  rw [tsum_fintype] at h1
  have h2 := congrArg ENNReal.toReal h1
  rw [ENNReal.toReal_sum (fun x _ => PMF.apply_ne_top _ _), ENNReal.toReal_one] at h2
  exact h2

private theorem sum_oddUniform_mul_chi_univ {n : ℕ} (hn : 1 ≤ n) :
    ∑ x : BitString n, (oddUniform n hn x).toReal * chi ℝ Finset.univ x = -1 := by
  have hchi : ∀ x : BitString n, chi ℝ Finset.univ x = (-1 : ℝ) ^ weight x := by
    intro x
    rw [chi_eq_prod_signVal, weight_eq_card_subtype, Fintype.card_subtype]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n => x i = true)]
    have h1 : ∏ i ∈ Finset.univ.filter (fun i : Fin n => x i = true), signVal (x i) =
        (-1 : ℝ) ^ (Finset.univ.filter (fun i : Fin n => x i = true)).card := by
      rw [← Finset.prod_const]
      refine Finset.prod_congr rfl (fun i hi => ?_)
      simp [(Finset.mem_filter.mp hi).2, signVal]
    have h2 : ∏ i ∈ Finset.univ.filter (fun i : Fin n => ¬x i = true), signVal (x i) = 1 := by
      refine Finset.prod_eq_one (fun i hi => ?_)
      have hxf : x i = false := by have := (Finset.mem_filter.mp hi).2; cases hx : x i <;> simp_all
      simp [hxf, signVal]
    rw [h1, h2, mul_one]
  have hsum : ∑ x : BitString n, (oddUniform n hn x).toReal * chi ℝ Finset.univ x =
      -(∑ x : BitString n, (oddUniform n hn x).toReal) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    by_cases h : Odd (weight x)
    · rw [hchi, h.neg_one_pow, mul_neg_one]
    · simp [oddUniform_apply, mem_oddStrings_iff, h]
  rw [hsum]
  have h1 := PMF.tsum_coe (oddUniform n hn)
  rw [tsum_fintype] at h1
  have h2 := congrArg ENNReal.toReal h1
  rw [ENNReal.toReal_sum (fun x _ => PMF.apply_ne_top _ _), ENNReal.toReal_one] at h2
  rw [h2]

/-- Claim A.1 (`clm:conj_exp`): for `n ≥ max 3 (2^d + 1)`, the distribution `conjExampleDist n`
cannot be written as a convex combination of `D_even`, `D_odd`, and dyadic product distributions
`U_{a/2^d}^n` (`a ∈ {0, ..., 2^d}`, `a ≠ 2^{d-1}` when `d ≥ 1`). -/
theorem conjExampleDist_ne_mainMixture {d n : ℕ} (hn : max 3 (2 ^ d + 1) ≤ n)
    (c : Fin (2 ^ d + 1) → ℝ) (ce co : ℝ)
    (hc_nonneg : ∀ a, 0 ≤ c a) (hce : 0 ≤ ce) (hco : 0 ≤ co)
    (hmid : 1 ≤ d → ∀ h : 2 ^ (d - 1) < 2 ^ d + 1, c ⟨2 ^ (d - 1), h⟩ = 0)
    (hsum1 : (∑ a : Fin (2 ^ d + 1), c a) + ce + co = 1) :
    ∃ x : BitString n, (conjExampleDist n x).toReal ≠
      (∑ a : Fin (2 ^ d + 1), c a *
        (biasedProduct n ((a : ℝ) / (2 : ℝ) ^ d) (by positivity)
          (by
            have ha : (a : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast Nat.lt_succ_iff.mp a.isLt
            exact (div_le_one (by positivity)).mpr ha) x).toReal) +
        ce * (evenUniform n x).toReal + co * (oddUniform n (by omega) x).toReal := by
  have hn1 : 1 ≤ n := by omega
  by_contra hEq
  push Not at hEq
  -- Compare expectations of `chi S` for every subset `S ⊆ Fin n`.
  have hexp_eq : ∀ S : Finset (Fin n),
      ∑ x : BitString n, (conjExampleDist n x).toReal * chi ℝ S x =
      (∑ a : Fin (2 ^ d + 1), c a * (1 - 2 * ((a : ℝ) / (2 : ℝ) ^ d)) ^ S.card) +
        ce * (∑ x : BitString n, (evenUniform n x).toReal * chi ℝ S x) +
        co * (∑ x : BitString n, (oddUniform n hn1 x).toReal * chi ℝ S x) := by
    intro S
    have h1 : ∀ x : BitString n, (conjExampleDist n x).toReal * chi ℝ S x =
        (∑ a : Fin (2 ^ d + 1), c a *
          ((biasedProduct n ((a : ℝ) / (2 : ℝ) ^ d) (by positivity)
            (by
              have ha : (a : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast Nat.lt_succ_iff.mp a.isLt
              exact (div_le_one (by positivity)).mpr ha) x).toReal * chi ℝ S x)) +
        ce * ((evenUniform n x).toReal * chi ℝ S x) +
        co * ((oddUniform n hn1 x).toReal * chi ℝ S x) := by
      intro x
      rw [hEq x, add_mul, add_mul, Finset.sum_mul, mul_assoc, mul_assoc]
      congr 2
      congr 1; ext a; ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 2
    congr 1; ext a
    rw [← Finset.mul_sum, sum_biasedProduct_mul_chi]
  have hP_exp : ∀ S : Finset (Fin n),
      ∑ x : BitString n, (conjExampleDist n x).toReal * chi ℝ S x =
      (1 / 2 : ℝ) ^ S.card +
        (1 / (2 : ℝ) ^ (n + 1)) * (∑ x : BitString n, (evenUniform n x).toReal * chi ℝ S x) -
        (1 / (2 : ℝ) ^ (n + 1)) * (∑ x : BitString n, (oddUniform n hn1 x).toReal * chi ℝ S x) := by
    intro S
    have h1 : ∀ x : BitString n, (conjExampleDist n x).toReal * chi ℝ S x =
        (biasedProduct n (1 / 4) (by norm_num) (by norm_num) x).toReal * chi ℝ S x +
        (1 / (2 : ℝ) ^ (n + 1)) * ((evenUniform n x).toReal * chi ℝ S x) -
        (1 / (2 : ℝ) ^ (n + 1)) * ((oddUniform n hn1 x).toReal * chi ℝ S x) := by
      intro x
      rw [conjExampleDist_eq_signed_decomp hn1 x]
      ring
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [sum_biasedProduct_mul_chi]
    norm_num
  -- For `d = 0` or `d = 1`, check directly via `|S| = 1` and `|S| = 2`.
  have exists_finset_card : ∀ k : ℕ, k ≤ n → ∃ S : Finset (Fin n), S.card = k := by
    intro k hk
    refine ⟨Finset.univ.filter (fun i : Fin n => i.1 < k), ?_⟩
    have hbij : (Finset.univ.filter (fun i : Fin n => i.1 < k)).card = Fintype.card (Fin k) := by
      refine Finset.card_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i₁ _ i₂ _ h; exact Fin.ext (congrArg (Fin.val (n := k)) h)
      · intro j _; exact ⟨⟨j.1, lt_of_lt_of_le j.isLt hk⟩, by simp, rfl⟩
    simpa using hbij
  have hmoment : ∀ k : ℕ, 1 ≤ k → k < n →
      ∑ a : Fin (2 ^ d + 1), c a * (1 - 2 * ((a : ℝ) / (2 : ℝ) ^ d)) ^ k = (1 / 2 : ℝ) ^ k := by
    intro k hk1 hkn
    obtain ⟨S, hS⟩ := exists_finset_card k (le_of_lt hkn)
    have h1 := hexp_eq S
    have h2 := hP_exp S
    rw [hS] at h1 h2
    have hev0 := sum_evenUniform_mul_chi_of_pos_of_lt (S := S) (by omega) (by omega)
    have hodd0 := sum_oddUniform_mul_chi_of_pos_of_lt hn1 (S := S) (by omega) (by omega)
    rw [hev0, hodd0] at h1 h2
    linarith
  by_cases hd0 : d = 0
  · subst hd0
    have hm1 := hmoment 1 (by omega) (by omega)
    have hm2 := hmoment 2 (by omega) (by omega)
    have hc1 : 0 ≤ c 1 := hc_nonneg 1
    change ∑ a : Fin 2, c a * (1 - 2 * ((a : ℝ) / (2 : ℝ) ^ 0)) ^ 1 = (1 / 2 : ℝ) ^ 1 at hm1
    change ∑ a : Fin 2, c a * (1 - 2 * ((a : ℝ) / (2 : ℝ) ^ 0)) ^ 2 = (1 / 2 : ℝ) ^ 2 at hm2
    simp only [Fin.sum_univ_two] at hm1 hm2
    norm_num at hm1 hm2
    linarith
  · by_cases hd1 : d = 1
    · subst hd1
      have hm1 := hmoment 1 (by omega) (by omega)
      have hm2 := hmoment 2 (by omega) (by omega)
      have hmid_val : c 1 = 0 := hmid le_rfl (by norm_num : 2 ^ (1 - 1) < 2 ^ 1 + 1)
      change ∑ a : Fin 3, c a * (1 - 2 * ((a : ℝ) / (2 : ℝ) ^ 1)) ^ 1 = (1 / 2 : ℝ) ^ 1 at hm1
      change ∑ a : Fin 3, c a * (1 - 2 * ((a : ℝ) / (2 : ℝ) ^ 1)) ^ 2 = (1 / 2 : ℝ) ^ 2 at hm2
      simp only [Fin.sum_univ_three, hmid_val] at hm1 hm2
      norm_num at hm1 hm2
      have hc2 : 0 ≤ c 2 := hc_nonneg 2
      linarith
    · -- General case `d ≥ 2`: `(2^d + 1) × (2^d + 1)` Vandermonde system on `b_a = 1 - 2 a / 2^d`.
      have hd2 : 2 ≤ d := by omega
      let b : Fin (2 ^ d + 1) → ℝ := fun a => 1 - 2 * ((a : ℝ) / (2 : ℝ) ^ d)
      let midIdx : Fin (2 ^ d + 1) := ⟨2 ^ (d - 1), by
        have : 2 ^ (d - 1) < 2 ^ d := Nat.pow_lt_pow_right (by omega) (by omega)
        omega⟩
      let qtrIdx : Fin (2 ^ d + 1) := ⟨2 ^ (d - 2), by
        have : 2 ^ (d - 2) < 2 ^ d := Nat.pow_lt_pow_right (by omega) (by omega)
        omega⟩
      have hb_mid : b midIdx = 0 := by
        simp only [b, midIdx, Nat.cast_pow, Nat.cast_ofNat]
        have hpow : (2 : ℝ) ^ d = 2 * (2 : ℝ) ^ (d - 1) := by
          conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ, mul_comm]
        rw [hpow]
        field_simp
        ring
      have hb_qtr : b qtrIdx = 1 / 2 := by
        simp only [b, qtrIdx, Nat.cast_pow, Nat.cast_ofNat]
        have hpow : (2 : ℝ) ^ d = 4 * (2 : ℝ) ^ (d - 2) := by
          conv_lhs => rw [show d = (d - 2) + 2 by omega, pow_add, mul_comm]
          norm_num
        rw [hpow]
        field_simp
        ring
      have hb_inj : Function.Injective b := by
        intro a₁ a₂ h
        have h2d : (2 : ℝ) ^ d ≠ 0 := by positivity
        simp only [b] at h
        have hval : (a₁ : ℝ) = (a₂ : ℝ) := by
          have : (a₁ : ℝ) / (2 : ℝ) ^ d = (a₂ : ℝ) / (2 : ℝ) ^ d := by linarith
          exact (div_left_inj₀ h2d).mp this
        exact Fin.ext (Nat.cast_injective hval)
      -- Define `w : Fin (2^d + 1) → ℝ` agreeing with `c` except `w midIdx = ce + co`.
      let w : Fin (2 ^ d + 1) → ℝ := Function.update c midIdx (ce + co)
      let e_qtr : Fin (2 ^ d + 1) → ℝ := fun a => if a = qtrIdx then 1 else 0
      -- Both `w` and `e_qtr` satisfy `(Matrix.vandermonde b)ᵀ *ᵥ v = fun k => (1/2)^k`.
      have hvec : (Matrix.vandermonde b)ᵀ.mulVec (w - e_qtr) = 0 := by
        ext k
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply,
          Pi.sub_apply, Pi.zero_apply, mul_sub, Finset.sum_sub_distrib]
        have heq_e : ∑ a : Fin (2 ^ d + 1), b a ^ (k : ℕ) * e_qtr a = (1 / 2 : ℝ) ^ (k : ℕ) := by
          rw [Finset.sum_eq_single qtrIdx]
          · simp [e_qtr, hb_qtr]
          · intro a _ ha; simp [e_qtr, ha]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [heq_e]
        have heq_w : ∑ a : Fin (2 ^ d + 1), b a ^ (k : ℕ) * w a = (1 / 2 : ℝ) ^ (k : ℕ) := by
          by_cases hk0 : (k : ℕ) = 0
          · simp only [hk0, pow_zero, one_mul]
            have hsum_w : ∑ a : Fin (2 ^ d + 1), w a =
                (∑ a : Fin (2 ^ d + 1), c a) - c midIdx + (ce + co) := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ midIdx),
                ← Finset.add_sum_erase _ c (Finset.mem_univ midIdx)]
              have hrest : ∑ a ∈ Finset.univ.erase midIdx, w a =
                  ∑ a ∈ Finset.univ.erase midIdx, c a := by
                refine Finset.sum_congr rfl (fun a ha => ?_)
                simp [w, Function.update_of_ne (Finset.mem_erase.mp ha).1]
              rw [hrest]
              simp only [w, Function.update_self]
              ring
            rw [hsum_w, hmid (by omega) midIdx.isLt]
            linarith
          · have hk1 : 1 ≤ (k : ℕ) := by omega
            have hkn : (k : ℕ) < n := by
              have : (k : ℕ) < 2 ^ d + 1 := k.isLt
              omega
            have hterm : ∀ a : Fin (2 ^ d + 1), b a ^ (k : ℕ) * w a = c a * b a ^ (k : ℕ) := by
              intro a
              by_cases ha : a = midIdx
              · subst ha
                rw [hb_mid, zero_pow hk0, zero_mul, mul_zero]
              · simp [w, Function.update_of_ne ha, mul_comm]
            simp_rw [hterm]
            exact hmoment k.1 hk1 hkn
        rw [heq_w, sub_self]
      have hdet : (Matrix.vandermonde b)ᵀ.det ≠ 0 := by
        rw [Matrix.det_transpose]
        exact Matrix.det_vandermonde_ne_zero_iff.mpr hb_inj
      have hzero : w - e_qtr = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hvec
      have hw_eq : w = e_qtr := sub_eq_zero.mp hzero
      have hmid_ne_qtr : midIdx ≠ qtrIdx := by
        intro h
        have h1 : 2 ^ (d - 1) = 2 ^ (d - 2) := congrArg Fin.val h
        have h2 : 2 ^ (d - 2) < 2 ^ (d - 1) := Nat.pow_lt_pow_right (by omega) (by omega)
        omega
      have hceco0 : ce + co = 0 := by
        have := congrFun hw_eq midIdx
        simpa [w, e_qtr, hmid_ne_qtr] using this
      have hce0 : ce = 0 := by linarith
      have hco0 : co = 0 := by linarith
      have hc_eq : ∀ a : Fin (2 ^ d + 1), c a = if a = qtrIdx then 1 else 0 := by
        intro a
        by_cases ha : a = midIdx
        · subst ha
          rw [ite_eq_right_iff.mpr (fun hc => absurd hc hmid_ne_qtr)]
          exact hmid (by omega) midIdx.isLt
        · have := congrFun hw_eq a
          simpa [w, Function.update_of_ne ha, e_qtr] using this
      -- Now evaluate `chi Finset.univ` to get the contradiction `1/2^n = 1/2^(n-1)`.
      have h1 := hexp_eq Finset.univ
      have h2 := hP_exp Finset.univ
      rw [hce0, hco0, zero_mul, zero_mul, add_zero, add_zero] at h1
      rw [sum_evenUniform_mul_chi_univ, sum_oddUniform_mul_chi_univ hn1] at h2
      have hsum_univ : ∑ a : Fin (2 ^ d + 1),
          c a * (1 - 2 * ((a : ℝ) / (2 : ℝ) ^ d)) ^ (Finset.univ : Finset (Fin n)).card =
          (1 / 2 : ℝ) ^ n := by
        rw [Finset.sum_eq_single qtrIdx]
        · rw [hc_eq qtrIdx, ite_eq_left_iff.mpr (fun hc => absurd rfl hc), one_mul,
            Finset.card_univ, Fintype.card_fin]
          exact congrArg (· ^ n) hb_qtr
        · intro a _ ha
          rw [hc_eq a, ite_eq_right_iff.mpr (fun hc => absurd hc ha), zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum_univ] at h1
      rw [Finset.card_univ, Fintype.card_fin] at h2
      have hpos : (0 : ℝ) < 1 / (2 : ℝ) ^ (n + 1) := by positivity
      linarith

/-- Sharpness witness for Claim A.1 (`clm:conj_exp`): at `n = 2, d = 1`, `conjExampleDist 2`
*does* equal the convex combination `(1 / 2) * U_0^2 + (1 / 4) * D_even + (1 / 4) * D_odd` with
zero weight on `U_{1/2}^2`, showing that `n ≥ 3` is necessary. -/
theorem conjExampleDist_two_eq_mainMixture :
    let c : Fin (2 ^ 1 + 1) → ℝ := fun a => if (a : ℕ) = 0 then 1 / 2 else 0
    (∀ a, 0 ≤ c a) ∧ (0 : ℝ) ≤ 1 / 4 ∧ (0 : ℝ) ≤ 1 / 4 ∧
    c ⟨2 ^ (1 - 1), by norm_num⟩ = 0 ∧
    (∑ a : Fin (2 ^ 1 + 1), c a) + 1 / 4 + 1 / 4 = 1 ∧
    ∀ x : BitString 2, (conjExampleDist 2 x).toReal =
      (∑ a : Fin (2 ^ 1 + 1), c a *
        (biasedProduct 2 ((a : ℝ) / (2 : ℝ) ^ 1) (by positivity)
          (by
            have ha : (a : ℝ) ≤ (2 : ℝ) ^ 1 := by exact_mod_cast Nat.lt_succ_iff.mp a.isLt
            exact (div_le_one (by positivity)).mpr ha) x).toReal) +
        (1 / 4 : ℝ) * (evenUniform 2 x).toReal +
          (1 / 4 : ℝ) * (oddUniform 2 (by norm_num) x).toReal := by
  intro c
  refine ⟨fun a => by simp only [c]; split_ifs <;> norm_num, by norm_num, by norm_num,
    by simp [c], ?_, ?_⟩
  · have hsum : ∑ a : Fin (2 ^ 1 + 1), c a = 1 / 2 := by
      rw [Finset.sum_eq_single (0 : Fin (2 ^ 1 + 1))]
      · simp [c]
      · intro a _ ha
        have hne : (a : ℕ) ≠ 0 := fun h => ha (Fin.ext h)
        simp only [c, hne, ↓reduceIte]
      · intro h; exact absurd (Finset.mem_univ _) h
    linarith
  · intro x
    rw [conjExampleDist_apply_toReal (by norm_num) x]
    have hsum : ∑ a : Fin (2 ^ 1 + 1), c a *
        (biasedProduct 2 ((a : ℝ) / (2 : ℝ) ^ 1) (by positivity)
          (by
            have ha : (a : ℝ) ≤ (2 : ℝ) ^ 1 := by exact_mod_cast Nat.lt_succ_iff.mp a.isLt
            exact (div_le_one (by positivity)).mpr ha) x).toReal =
        (1 / 2 : ℝ) * (biasedProduct 2 0 (by norm_num) (by norm_num) x).toReal := by
      rw [Finset.sum_eq_single (0 : Fin (2 ^ 1 + 1))]
      · simp only [c, Fin.val_zero, ↓reduceIte, Nat.cast_zero, zero_div]
      · intro a _ ha
        have hne : (a : ℕ) ≠ 0 := fun h => ha (Fin.ext h)
        simp only [c, hne, ↓reduceIte, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum, biasedProduct_apply, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
    have hevCard : ((evenStrings 2).card : ℝ) = 2 := by
      have h := card_evenStrings (n := 2) (by norm_num)
      exact_mod_cast h
    have hoddCard : ((oddStrings 2).card : ℝ) = 2 := by
      have h := card_oddStrings (n := 2) (by norm_num)
      exact_mod_cast h
    have hev : (evenUniform 2 x).toReal = if Even (weight x) then 1 / 2 else 0 := by
      by_cases h : Even (weight x)
      · have hmem : x ∈ evenStrings 2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        simp only [evenUniform_apply, hmem, ↓reduceIte,
          ENNReal.toReal_inv, ENNReal.toReal_natCast, hevCard, h]
        norm_num
      · have hmem : x ∉ evenStrings 2 := fun hm => h (Finset.mem_filter.mp hm).2
        simp only [evenUniform_apply, hmem, ↓reduceIte, ENNReal.toReal_zero, h]
    have hodd : (oddUniform 2 (by norm_num) x).toReal = if Odd (weight x) then 1 / 2 else 0 := by
      by_cases h : Odd (weight x)
      · have hmem : x ∈ oddStrings 2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        simp only [oddUniform_apply, hmem, ↓reduceIte,
          ENNReal.toReal_inv, ENNReal.toReal_natCast, hoddCard, h]
        norm_num
      · have hmem : x ∉ oddStrings 2 := fun hm => h (Finset.mem_filter.mp hm).2
        simp only [oddUniform_apply, hmem, ↓reduceIte, ENNReal.toReal_zero, h]
    rw [hev, hodd]
    have hwx : weight x ≤ 2 := weight_le_length x
    have hcases : weight x = 0 ∨ weight x = 1 ∨ weight x = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · rw [h0]
      simp only [Even.zero, Nat.not_odd_zero, ↓reduceIte]
      norm_num
    · rw [h1]
      simp only [Nat.not_even_one, odd_one, ↓reduceIte]
      norm_num
    · rw [h2]
      simp only [show Even (2 : ℕ) from ⟨1, rfl⟩, show ¬Odd (2 : ℕ) by decide, ↓reduceIte]
      norm_num

end

end Papers.arxiv_2511_14127

