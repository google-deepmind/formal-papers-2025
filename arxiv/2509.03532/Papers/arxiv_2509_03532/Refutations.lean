/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabir Ahammed, Molla Basir Ahamed, Rajesh
   Hossain, "The Bohr inequality for vector-valued holomorphic functions with lacunary series in
   complex Banach spaces", arXiv:2509.03532, https://arxiv.org/abs/2509.03532. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_03532.Defs
public import Papers.arxiv_2509_03532.Lemmas

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Formal Refutations for `arxiv-2509.03532`

Formalizes standard-Lean-axioms disproofs of the five irreparably false claims in Sabir Ahammed,
Molla Basir Ahamed, and Rajesh Hossain, *The Bohr inequality for vector-valued holomorphic
functions with lacunary series in complex Banach spaces* (`arXiv:2509.03532`), retaining every
standing and local hypothesis of the paper:

* `Papers.arxiv_2509_03532.lemma_3_1_printed_false`: refutation of the literal printed Lemma 3.1
  (`Lem-2.1`, denominator `1 - ‖z‖ ^ 2`) for all `n ≥ 1` and `1 ≤ t ≤ ∞`.
* `Papers.arxiv_2509_03532.lemma_3_1_false_of_two_le`: refutation of the intended Lemma 3.1
  (`Lem-2.1`, denominator `1 - ‖z‖`) for all `n ≥ 2` and `1 ≤ t ≤ ∞`.
* `Papers.arxiv_2509_03532.theorem_2_2_false_of_two_le`: refutation of Theorem 2.2 (`Thm-1.2`)
  for all `n ≥ 2` and `1 ≤ t ≤ ∞`.
* `Papers.arxiv_2509_03532.corollary_2_2_false_of_two_le`: refutation of Corollary 2.2 for all
  `n ≥ 2` and `1 ≤ t ≤ ∞`.
* `Papers.arxiv_2509_03532.theorem_2_3_false_of_two_le`: refutation of Theorem 2.3 (`Thm-2.1`)
  for all `n ≥ 2` and `1 ≤ t ≤ ∞`.
* `Papers.arxiv_2509_03532.theorem_2_4_false_of_two_le`: refutation of Theorem 2.4 (`Thm-1.4`)
  for all `n ≥ 2` and `1 ≤ t ≤ ∞`.
-/

public section

open Filter Metric Set Topology
open scoped ENNReal

namespace Papers.arxiv_2509_03532

section ScalarHelpers

private theorem taylorCoeffAtZero_sq (s : ℕ) :
    Complex.taylorCoeffAtZero (fun ζ : ℂ ↦ ζ ^ 2) s = if s = 2 then 1 else 0 := by
  rw [Complex.taylorCoeffAtZero_def, iteratedDeriv_pow 2 s]
  by_cases hs : s = 2
  · subst hs
    simp [Nat.factorial_two]
  · by_cases hlt : s < 2
    · simp [hs, zero_pow (Nat.sub_ne_zero_of_lt hlt)]
    · have hgt : 2 < s := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hs)
      simp [hs, Nat.descFactorial_eq_zero_iff_lt.mpr hgt]

private theorem taylorCoeffAtZero_comp_sq_two {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) :
    Complex.taylorCoeffAtZero (fun ζ : ℂ ↦ f (ζ ^ 2)) 2 = Complex.taylorCoeffAtZero f 1 := by
  have heq : deriv (fun ζ : ℂ ↦ f (ζ ^ 2)) =ᶠ[𝓝 0] fun ζ ↦ deriv f (ζ ^ 2) * (2 * ζ) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with ζ hζ
    have hζ2 : ζ ^ 2 ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_pow]
      exact pow_lt_one₀ (norm_nonneg ζ) (mem_ball_zero_iff.mp hζ) two_ne_zero
    have hf_at : HasDerivAt f (deriv f (ζ ^ 2)) (ζ ^ 2) :=
      (hf.differentiableAt (isOpen_ball.mem_nhds hζ2)).hasDerivAt
    have hsq : HasDerivAt (fun w : ℂ ↦ w ^ 2) (2 * ζ) ζ := by
      simpa using (hasDerivAt_pow 2 ζ)
    exact (HasDerivAt.comp (h₂ := f) (h := fun w : ℂ ↦ w ^ 2) ζ hf_at hsq).deriv
  have hderiv_diff : DifferentiableAt ℂ (fun ζ : ℂ ↦ deriv f (ζ ^ 2)) 0 := by
    have h1 : DifferentiableAt ℂ (deriv f) (0 ^ 2) := by
      rw [zero_pow two_ne_zero]
      exact (hf.deriv isOpen_ball).differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
    exact DifferentiableAt.comp (f := fun ζ : ℂ ↦ ζ ^ 2) (g := deriv f) 0 h1
      (differentiableAt_id.pow 2)
  have hlin : HasDerivAt (fun ζ : ℂ ↦ (2 : ℂ) * ζ) 2 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_mul (2 : ℂ)
  have hprod : HasDerivAt (fun ζ : ℂ ↦ deriv f (ζ ^ 2) * (2 * ζ))
      (deriv (fun ζ ↦ deriv f (ζ ^ 2)) 0 * (2 * 0) + deriv f (0 ^ 2) * 2) 0 :=
    hderiv_diff.hasDerivAt.mul hlin
  have h2 : deriv (deriv (fun ζ : ℂ ↦ f (ζ ^ 2))) 0 = deriv f 0 * 2 := by
    rw [heq.deriv_eq, hprod.deriv]
    simp
  rw [Complex.taylorCoeffAtZero_def, iteratedDeriv_succ, iteratedDeriv_one, h2,
    Complex.taylorCoeffAtZero_one]
  norm_num [Nat.factorial_two]
  ring

private theorem isBoundedByOneOnDisc_const {c : ℂ} (hc : ‖c‖ ≤ 1) :
    Complex.IsBoundedByOneOnDisc (fun _ : ℂ ↦ c) := by
  rw [Complex.isBoundedByOneOnDisc_iff]
  exact ⟨differentiableOn_const c, fun _ _ ↦ by simpa [mem_closedBall_zero_iff] using hc⟩

end ScalarHelpers

section PolynomialWitness

private def polyWitness (n : ℕ) (hn : 2 ≤ n) (t : ℝ≥0∞) :
    PiLp t (fun _ : Fin n ↦ ℂ) → (Fin n → ℂ) :=
  oneDimLift n (by omega) t (fun j ζ ↦
    if j.val = 0 then ζ else if j.val = 1 then ζ ^ 2 else 0)

private theorem isBoundedHolomorphic_polyWitness (n : ℕ) (hn : 2 ≤ n) (t : ℝ≥0∞) [Fact (1 ≤ t)] :
    IsBoundedHolomorphic (polyWitness n hn t) := by
  refine isBoundedHolomorphic_oneDimLift n (by omega) t fun j ↦ ?_
  split_ifs
  · exact Complex.isUnitDiscSelfMap_id.isBoundedByOneOnDisc
  · exact (Complex.isUnitDiscSelfMap_id.comp_pow (n := 2) (by omega)).isBoundedByOneOnDisc
  · exact Complex.isUnitDiscSelfMap_zero.isBoundedByOneOnDisc

private theorem polyWitness_zero (n : ℕ) (hn : 2 ≤ n) (t : ℝ≥0∞) :
    polyWitness n hn t 0 = 0 := by
  ext j
  simp only [polyWitness, oneDimLift_apply, Pi.zero_apply]
  split_ifs <;> simp

private theorem isBalancedConstantTerm_polyWitness (n : ℕ) (hn : 2 ≤ n) (t : ℝ≥0∞) :
    IsBalancedConstantTerm (polyWitness n hn t) := by
  rw [isBalancedConstantTerm_iff]
  intro j
  simp [polyWitness_zero]

private theorem norm_taylorHomogPoly_polyWitness (n : ℕ) (hn : 2 ≤ n) (t : ℝ≥0∞) [Fact (1 ≤ t)]
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (s : ℕ) :
    ‖Complex.taylorHomogPoly (polyWitness n hn t) s
      (coordSingle n (by omega) t (r : ℂ))‖ =
      if s = 1 then r else if s = 2 then r ^ 2 else 0 := by
  set z := coordSingle n (by omega) t (r : ℂ)
  have hz : z ∈ ball 0 1 := by
    rw [mem_ball_zero_iff, norm_coordSingle, Complex.norm_real, Real.norm_of_nonneg hr0]
    exact hr1
  have hdiff : ∀ j : Fin n, DifferentiableOn ℂ
      (fun ζ : ℂ ↦ if j.val = 0 then ζ else if j.val = 1 then ζ ^ 2 else 0) (ball 0 1) := by
    intro j
    split_ifs
    · exact differentiableOn_id
    · exact differentiableOn_id.pow 2
    · exact differentiableOn_const 0
  have hcoord : ∀ j : Fin n, Complex.taylorHomogPoly (polyWitness n hn t) s z j =
      (if j.val = 0 then (if s = 1 then (1 : ℂ) else 0)
       else if j.val = 1 then (if s = 2 then (1 : ℂ) else 0)
       else 0) * (r : ℂ) ^ s := by
    intro j
    rw [polyWitness, taylorHomogPoly_oneDimLift n (by omega) t hdiff z hz s j,
      coordSingle_apply_zero]
    by_cases hj0 : j.val = 0
    · simp [hj0, Complex.taylorCoeffAtZero_fun_id]
    · by_cases hj1 : j.val = 1
      · simp [hj1, taylorCoeffAtZero_sq]
      · simp [hj0, hj1, Complex.taylorCoeffAtZero_const]
  by_cases hs1 : s = 1
  · subst hs1
    simp only [↓reduceIte]
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg hr0]
      intro j
      rw [hcoord j]
      by_cases hj0 : j.val = 0
      · simp [hj0, Real.norm_of_nonneg hr0]
      · by_cases hj1 : j.val = 1
        · simp [hj1, hr0]
        · simp [hj0, hj1, hr0]
    · have hle := norm_le_pi_norm (Complex.taylorHomogPoly (polyWitness n hn t) 1 z)
        ⟨0, by omega⟩
      rw [hcoord ⟨0, by omega⟩] at hle
      simpa [Real.norm_of_nonneg hr0] using hle
  · by_cases hs2 : s = 2
    · subst hs2
      simp only [hs1, ↓reduceIte]
      apply le_antisymm
      · rw [pi_norm_le_iff_of_nonneg (sq_nonneg r)]
        intro j
        rw [hcoord j]
        by_cases hj0 : j.val = 0
        · simp [hj0, sq_nonneg r]
        · by_cases hj1 : j.val = 1
          · simp [hj1, Real.norm_of_nonneg hr0]
          · simp [hj0, hj1, sq_nonneg r]
      · have hle := norm_le_pi_norm (Complex.taylorHomogPoly (polyWitness n hn t) 2 z)
          ⟨1, hn⟩
        rw [hcoord ⟨1, hn⟩] at hle
        simpa [Real.norm_of_nonneg hr0] using hle
    · simp only [hs1, hs2, ↓reduceIte]
      have hzero : Complex.taylorHomogPoly (polyWitness n hn t) s z = 0 := by
        ext j
        rw [hcoord j]
        by_cases hj0 : j.val = 0
        · simp [hj0, hs1]
        · by_cases hj1 : j.val = 1
          · simp [hj1, hs2]
          · simp [hj0, hj1]
      rw [hzero, norm_zero]

private theorem bohrFunctionalN1_polyWitness (n : ℕ) (hn : 2 ≤ n) (t : ℝ≥0∞) [Fact (1 ≤ t)]
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    bohrFunctionalN1 (polyWitness n hn t) (coordSingle n (by omega) t (r : ℂ)) =
      (r + r ^ 2) + (1 + r / (1 - r)) * (r ^ 2 + r ^ 4) := by
  set z := coordSingle n (by omega) t (r : ℂ)
  rw [bohrFunctionalN1_def, polyWitness_zero, norm_zero, norm_coordSingle, Complex.norm_real,
    Real.norm_of_nonneg hr0]
  have hsum1 : (∑' s : ℕ, ‖Complex.taylorHomogPoly (polyWitness n hn t) (s + 1) z‖) =
      r + r ^ 2 := by
    rw [tsum_eq_sum (s := Finset.range 2)]
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      rw [norm_taylorHomogPoly_polyWitness n hn t hr0 hr1 1,
        norm_taylorHomogPoly_polyWitness n hn t hr0 hr1 2]
      simp
    · intro s hs
      rw [Finset.mem_range, not_lt] at hs
      rw [norm_taylorHomogPoly_polyWitness n hn t hr0 hr1 (s + 1)]
      have h1 : s + 1 ≠ 1 := by omega
      have h2 : s + 1 ≠ 2 := by omega
      simp only [h1, h2, ↓reduceIte]
  have hsum2 : (∑' s : ℕ, ‖Complex.taylorHomogPoly (polyWitness n hn t) (s + 1) z‖ ^ 2) =
      r ^ 2 + r ^ 4 := by
    rw [tsum_eq_sum (s := Finset.range 2)]
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      rw [norm_taylorHomogPoly_polyWitness n hn t hr0 hr1 1,
        norm_taylorHomogPoly_polyWitness n hn t hr0 hr1 2]
      norm_num
      ring
    · intro s hs
      rw [Finset.mem_range, not_lt] at hs
      rw [norm_taylorHomogPoly_polyWitness n hn t hr0 hr1 (s + 1)]
      have h1 : s + 1 ≠ 1 := by omega
      have h2 : s + 1 ≠ 2 := by omega
      simp only [h1, h2, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  rw [hsum1, hsum2]
  ring

end PolynomialWitness

section MobiusWitness

private noncomputable def mobiusWitness (n : ℕ) (hn : 2 ≤ n) (t : ℝ≥0∞) :
    PiLp t (fun _ : Fin n ↦ ℂ) → (Fin n → ℂ) :=
  oneDimLift n (by omega) t (fun j ζ ↦
    if j.val = 0 then Complex.bohrExtremal (7 / 10) ζ
    else if j.val = 1 then Complex.bohrExtremal (7 / 10) (ζ ^ 2)
    else ((7 / 10 : ℝ) : ℂ))

private theorem isBoundedHolomorphic_mobiusWitness (n : ℕ) (hn : 2 ≤ n) (t : ℝ≥0∞)
    [Fact (1 ≤ t)] :
    IsBoundedHolomorphic (mobiusWitness n hn t) := by
  have hb : |(7 / 10 : ℝ)| < 1 := by norm_num
  refine isBoundedHolomorphic_oneDimLift n (by omega) t fun j ↦ ?_
  split_ifs
  · exact (Complex.isUnitDiscSelfMap_bohrExtremal hb).isBoundedByOneOnDisc
  · exact ((Complex.isUnitDiscSelfMap_bohrExtremal hb).comp_pow (n := 2)
      (by omega)).isBoundedByOneOnDisc
  · exact isBoundedByOneOnDisc_const (by norm_num)

private theorem mobiusWitness_zero (n : ℕ) (hn : 2 ≤ n) (t : ℝ≥0∞) :
    mobiusWitness n hn t 0 = fun _ ↦ ((7 / 10 : ℝ) : ℂ) := by
  ext j
  simp only [mobiusWitness, oneDimLift_apply, PiLp.zero_apply]
  split_ifs
  · exact Complex.bohrExtremal_apply_zero (7 / 10)
  · rw [zero_pow two_ne_zero, Complex.bohrExtremal_apply_zero]
  · rfl

private theorem norm_mobiusWitness_zero (n : ℕ) (hn : 2 ≤ n) (t : ℝ≥0∞) :
    ‖mobiusWitness n hn t 0‖ = 7 / 10 := by
  rw [mobiusWitness_zero]
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    intro _
    norm_num
  · have hle := norm_le_pi_norm (fun _ : Fin n ↦ ((7 / 10 : ℝ) : ℂ)) ⟨0, by omega⟩
    simpa using hle

private theorem isBalancedConstantTerm_mobiusWitness (n : ℕ) (hn : 2 ≤ n) (t : ℝ≥0∞) :
    IsBalancedConstantTerm (mobiusWitness n hn t) := by
  rw [isBalancedConstantTerm_iff]
  intro j
  rw [norm_mobiusWitness_zero, mobiusWitness_zero]
  norm_num

private theorem mobiusWitness_diff_coords (n : ℕ) (j : Fin n) :
    DifferentiableOn ℂ (fun ζ : ℂ ↦
      if j.val = 0 then Complex.bohrExtremal (7 / 10) ζ
      else if j.val = 1 then Complex.bohrExtremal (7 / 10) (ζ ^ 2)
      else ((7 / 10 : ℝ) : ℂ)) (ball 0 1) := by
  have hb : |(7 / 10 : ℝ)| < 1 := by norm_num
  split_ifs
  · exact (Complex.isUnitDiscSelfMap_bohrExtremal hb).differentiableOn
  · exact ((Complex.isUnitDiscSelfMap_bohrExtremal hb).comp_pow (n := 2)
      (by omega)).differentiableOn
  · exact differentiableOn_const _

private theorem mobiusWitness_taylor_lower_bounds (n : ℕ) (hn : 2 ≤ n) (t : ℝ≥0∞)
    [Fact (1 ≤ t)] :
    let f := mobiusWitness n hn t
    let z := coordSingle n (by omega) t ((1 / 3 : ℝ) : ℂ)
    (17 / 100 : ℝ) ≤ ‖Complex.taylorHomogPoly f 1 z‖ ∧
      (17 / 300 : ℝ) ≤ ‖Complex.taylorHomogPoly f 2 z‖ ∧
      (833 / 90000 : ℝ) ≤ ‖Complex.taylorHomogPoly f 3 z‖ := by
  intro f z
  have hz : z ∈ ball 0 1 := by
    rw [mem_ball_zero_iff, norm_coordSingle]
    norm_num
  have hb_ico : (7 / 10 : ℝ) ∈ Ico 0 1 := by norm_num
  have hb_abs : |(7 / 10 : ℝ)| < 1 := by norm_num
  have h1 : (17 / 100 : ℝ) ≤ ‖Complex.taylorHomogPoly f 1 z‖ := by
    have hcoord : Complex.taylorHomogPoly f 1 z ⟨0, by omega⟩ =
        Complex.taylorCoeffAtZero (Complex.bohrExtremal (7 / 10)) 1 * ((1 / 3 : ℝ) : ℂ) ^ 1 := by
      rw [show f = mobiusWitness n hn t from rfl, mobiusWitness,
        taylorHomogPoly_oneDimLift n (by omega) t (mobiusWitness_diff_coords n) z hz 1
          ⟨0, by omega⟩, coordSingle_apply_zero]
      simp only [↓reduceIte]
    calc (17 / 100 : ℝ)
        = (1 - (7 / 10 : ℝ) ^ 2) * (7 / 10 : ℝ) ^ 0 * ‖((1 / 3 : ℝ) : ℂ)‖ := by norm_num
      _ = ‖Complex.taylorCoeffAtZero (Complex.bohrExtremal (7 / 10)) 1‖ *
            ‖((1 / 3 : ℝ) : ℂ)‖ := by
          rw [Complex.norm_taylorCoeffAtZero_bohrExtremal_succ hb_ico 0]
      _ = ‖Complex.taylorHomogPoly f 1 z ⟨0, by omega⟩‖ := by
          rw [hcoord, norm_mul, pow_one]
      _ ≤ ‖Complex.taylorHomogPoly f 1 z‖ :=
          norm_le_pi_norm (Complex.taylorHomogPoly f 1 z) ⟨0, by omega⟩
  have h2 : (17 / 300 : ℝ) ≤ ‖Complex.taylorHomogPoly f 2 z‖ := by
    have hcoord : Complex.taylorHomogPoly f 2 z ⟨1, hn⟩ =
        Complex.taylorCoeffAtZero (fun ζ ↦ Complex.bohrExtremal (7 / 10) (ζ ^ 2)) 2 *
          ((1 / 3 : ℝ) : ℂ) ^ 2 := by
      rw [show f = mobiusWitness n hn t from rfl, mobiusWitness,
        taylorHomogPoly_oneDimLift n (by omega) t (mobiusWitness_diff_coords n) z hz 2 ⟨1, hn⟩,
        coordSingle_apply_zero]
      simp only [Nat.one_ne_zero, ↓reduceIte]
    calc (17 / 300 : ℝ)
        = (1 - (7 / 10 : ℝ) ^ 2) * (7 / 10 : ℝ) ^ 0 * ‖((1 / 3 : ℝ) : ℂ)‖ ^ 2 := by norm_num
      _ = ‖Complex.taylorCoeffAtZero (Complex.bohrExtremal (7 / 10)) 1‖ *
            ‖((1 / 3 : ℝ) : ℂ)‖ ^ 2 := by
          rw [Complex.norm_taylorCoeffAtZero_bohrExtremal_succ hb_ico 0]
      _ = ‖Complex.taylorHomogPoly f 2 z ⟨1, hn⟩‖ := by
          rw [hcoord, taylorCoeffAtZero_comp_sq_two
            (Complex.isUnitDiscSelfMap_bohrExtremal hb_abs).differentiableOn, norm_mul, norm_pow]
      _ ≤ ‖Complex.taylorHomogPoly f 2 z‖ :=
          norm_le_pi_norm (Complex.taylorHomogPoly f 2 z) ⟨1, hn⟩
  have h3 : (833 / 90000 : ℝ) ≤ ‖Complex.taylorHomogPoly f 3 z‖ := by
    have hcoord : Complex.taylorHomogPoly f 3 z ⟨0, by omega⟩ =
        Complex.taylorCoeffAtZero (Complex.bohrExtremal (7 / 10)) 3 * ((1 / 3 : ℝ) : ℂ) ^ 3 := by
      rw [show f = mobiusWitness n hn t from rfl, mobiusWitness,
        taylorHomogPoly_oneDimLift n (by omega) t (mobiusWitness_diff_coords n) z hz 3
          ⟨0, by omega⟩, coordSingle_apply_zero]
      simp only [↓reduceIte]
    calc (833 / 90000 : ℝ)
        = (1 - (7 / 10 : ℝ) ^ 2) * (7 / 10 : ℝ) ^ 2 * ‖((1 / 3 : ℝ) : ℂ)‖ ^ 3 := by norm_num
      _ = ‖Complex.taylorCoeffAtZero (Complex.bohrExtremal (7 / 10)) 3‖ *
            ‖((1 / 3 : ℝ) : ℂ)‖ ^ 3 := by
          rw [Complex.norm_taylorCoeffAtZero_bohrExtremal_succ hb_ico 2]
      _ = ‖Complex.taylorHomogPoly f 3 z ⟨0, by omega⟩‖ := by
          rw [hcoord, norm_mul, norm_pow]
      _ ≤ ‖Complex.taylorHomogPoly f 3 z‖ :=
          norm_le_pi_norm (Complex.taylorHomogPoly f 3 z) ⟨0, by omega⟩
  exact ⟨h1, h2, h3⟩

end MobiusWitness

section PublicRefutations

/-- **Refutation of literal printed Lemma 3.1** (`Lem-2.1`, lines 656–662, printed denominator
`1 - ‖z‖ ^ 2`): for every dimension `n ≥ 1` and every `1 ≤ t ≤ ∞`, there exist `f ∈ ℋ(B_{ℓ_t^n},
D̄^n)` with `IsBalancedConstantTerm f`, `N ≥ 1`, and `z ∈ B_{ℓ_t^n}` violating the printed bound. -/
theorem lemma_3_1_printed_false {t : ℝ≥0∞} [Fact (1 ≤ t)] {n : ℕ} (hn : 1 ≤ n) :
    ∃ (f : PiLp t (fun _ : Fin n ↦ ℂ) → (Fin n → ℂ)) (N : ℕ)
      (z : PiLp t (fun _ : Fin n ↦ ℂ)),
      1 ≤ N ∧ IsBoundedHolomorphic f ∧ IsBalancedConstantTerm f ∧ z ∈ ball 0 1 ∧
      (1 - ‖f 0‖ ^ 2) * ‖z‖ ^ N / (1 - ‖z‖ ^ 2) < bohrFunctionalMN f N z := by
  let f := oneDimLift n hn t (fun _ ↦ (id : ℂ → ℂ))
  let z := coordSingle n hn t ((1 / 2 : ℝ) : ℂ)
  have hz : z ∈ ball 0 1 := by
    rw [mem_ball_zero_iff, norm_coordSingle]
    norm_num
  have hf : IsBoundedHolomorphic f :=
    isBoundedHolomorphic_oneDimLift n hn t fun _ ↦
      Complex.isUnitDiscSelfMap_id.isBoundedByOneOnDisc
  have hf0 : f 0 = 0 := by
    ext j
    simp [f, oneDimLift_apply]
  have hbal : IsBalancedConstantTerm f := by
    rw [isBalancedConstantTerm_iff]
    intro j
    simp [hf0]
  have hterm : ∀ s : ℕ, ‖Complex.taylorHomogPoly f (s + 1) z‖ =
      if s = 0 then (1 / 2 : ℝ) else 0 := by
    intro s
    have hcoord : ∀ j : Fin n, Complex.taylorHomogPoly f (s + 1) z j =
        (if s + 1 = 1 then (1 : ℂ) else 0) * ((1 / 2 : ℝ) : ℂ) ^ (s + 1) := fun j ↦ by
      rw [show f = oneDimLift n hn t (fun _ ↦ (id : ℂ → ℂ)) from rfl,
        taylorHomogPoly_oneDimLift n hn t (fun _ ↦ differentiableOn_id) z hz (s + 1) j,
        coordSingle_apply_zero, Complex.taylorCoeffAtZero_id]
    by_cases hs : s = 0
    · subst hs
      simp only [↓reduceIte]
      apply le_antisymm
      · rw [pi_norm_le_iff_of_nonneg (by norm_num)]
        intro j
        rw [hcoord j]
        norm_num
      · calc (1 / 2 : ℝ)
            = ‖((1 : ℂ) * ((1 / 2 : ℝ) : ℂ) ^ 1)‖ := by norm_num
          _ = ‖Complex.taylorHomogPoly f (0 + 1) z ⟨0, hn⟩‖ := by
              rw [hcoord ⟨0, hn⟩]
              simp
          _ ≤ ‖Complex.taylorHomogPoly f (0 + 1) z‖ :=
              norm_le_pi_norm (Complex.taylorHomogPoly f (0 + 1) z) ⟨0, hn⟩
    · simp only [hs, ↓reduceIte]
      have hzero : Complex.taylorHomogPoly f (s + 1) z = 0 := by
        ext j
        rw [hcoord j]
        simp [hs]
      rw [hzero, norm_zero]
  have hsum1 : (∑' s : ℕ, ‖Complex.taylorHomogPoly f (s + 1) z‖) = 1 / 2 := by
    simp_rw [hterm]
    rw [tsum_eq_single 0 (fun s hs ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hs)]
    simp
  have hsum2 : (∑' s : ℕ, ‖Complex.taylorHomogPoly f (s + 1) z‖ ^ 2) = 1 / 4 := by
    simp_rw [hterm]
    rw [tsum_eq_single 0 (fun s hs ↦ by simp [hs])]
    norm_num
  refine ⟨f, 1, z, le_rfl, hf, hbal, hz, ?_⟩
  rw [bohrFunctionalMN_one, bohrFunctionalN1_def, hf0, norm_zero, norm_coordSingle, hsum1, hsum2]
  norm_num

/-- **Refutation of intended Lemma 3.1** (`Lem-2.1`, lines 656–662, corrected denominator
`1 - ‖z‖`): for every dimension `n ≥ 2` and every `1 ≤ t ≤ ∞`, there exist `f ∈ ℋ(B_{ℓ_t^n},
D̄^n)` with `IsBalancedConstantTerm f`, `N ≥ 1`, and `z ∈ B_{ℓ_t^n}` violating the bound. -/
theorem lemma_3_1_false_of_two_le {t : ℝ≥0∞} [Fact (1 ≤ t)] {n : ℕ} (hn : 2 ≤ n) :
    ∃ (f : PiLp t (fun _ : Fin n ↦ ℂ) → (Fin n → ℂ)) (N : ℕ)
      (z : PiLp t (fun _ : Fin n ↦ ℂ)),
      1 ≤ N ∧ IsBoundedHolomorphic f ∧ IsBalancedConstantTerm f ∧ z ∈ ball 0 1 ∧
      (1 - ‖f 0‖ ^ 2) * ‖z‖ ^ N / (1 - ‖z‖) < bohrFunctionalMN f N z := by
  let f := polyWitness n hn t
  let z := coordSingle n (by omega) t ((1 / 2 : ℝ) : ℂ)
  have hz : z ∈ ball 0 1 := by
    rw [mem_ball_zero_iff, norm_coordSingle]
    norm_num
  refine ⟨f, 1, z, le_rfl, isBoundedHolomorphic_polyWitness n hn t,
    isBalancedConstantTerm_polyWitness n hn t, hz, ?_⟩
  dsimp only [f, z]
  rw [bohrFunctionalMN_one, bohrFunctionalN1_polyWitness n hn t (by norm_num) (by norm_num),
    polyWitness_zero, norm_zero, norm_coordSingle]
  norm_num

/-- **Refutation of Theorem 2.2** (`Thm-1.2`, lines 560–570): for every dimension `n ≥ 2` and
every `1 ≤ t ≤ ∞`, the claimed Bohr–Rogosinski inequality fails with `p = 2`, `m₁ = 2`, and the
exact smallest root `R₂ = (√13 - 1) / 6 ∈ (0, 1)`. -/
theorem theorem_2_2_false_of_two_le {t : ℝ≥0∞} [Fact (1 ≤ t)] {n : ℕ} (hn : 2 ≤ n) :
    ∃ (p : ℝ) (m₁ : ℕ) (R₂ : ℝ)
      (f : PiLp t (fun _ : Fin n ↦ ℂ) → (Fin n → ℂ))
      (v₁ : PiLp t (fun _ : Fin n ↦ ℂ) → PiLp t (fun _ : Fin n ↦ ℂ))
      (z : PiLp t (fun _ : Fin n ↦ ℂ)),
      p ∈ Set.Ioc (0 : ℝ) 2 ∧ 1 ≤ m₁ ∧
      R₂ ∈ Set.Ioo (0 : ℝ) 1 ∧ thm22Eq p m₁ R₂ = 0 ∧
      (∀ r ∈ Set.Ioo (0 : ℝ) 1, thm22Eq p m₁ r = 0 → R₂ ≤ r) ∧
      IsBoundedHolomorphic f ∧ IsBalancedConstantTerm f ∧
      Complex.IsBanachSchwarzMap v₁ ∧ Complex.HasZeroOrderAt v₁ m₁ ∧
      z ∈ ball 0 1 ∧ ‖z‖ ≤ R₂ ∧
      1 < ‖f 0‖ ^ p + bohrFunctionalN1 f z + ‖f (v₁ z) - f 0‖ := by
  let R₂ : ℝ := (Real.sqrt 13 - 1) / 6
  let f := polyWitness n hn t
  let v₁ := coordPowSchwarz n (by omega) t 2 1
  let z := coordSingle n (by omega) t ((2 / 5 : ℝ) : ℂ)
  have hsq13 : (Real.sqrt 13) ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have hsqrt_gt : (17 / 5 : ℝ) < Real.sqrt 13 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hsqrt_lt : Real.sqrt 13 < 4 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hR₂_mem : R₂ ∈ Ioo (0 : ℝ) 1 := by
    constructor <;> dsimp only [R₂] <;> linarith
  have hR₂_eq : thm22Eq 2 2 R₂ = 0 := by
    rw [thm22Eq_def]
    have h1 : 1 - R₂ ≠ 0 := by linarith [hR₂_mem.2]
    have h2 : 1 - R₂ ^ 2 ≠ 0 := by nlinarith [hR₂_mem.1, hR₂_mem.2]
    field_simp [h1, h2]
    dsimp only [R₂]
    nlinarith [hsq13]
  have hR₂_min : ∀ r ∈ Ioo (0 : ℝ) 1, thm22Eq 2 2 r = 0 → R₂ ≤ r := by
    intro r hr hreq
    rw [thm22Eq_def] at hreq
    have h1 : 1 - r ≠ 0 := by linarith [hr.2]
    have h2 : 1 - r ^ 2 ≠ 0 := by nlinarith [hr.1, hr.2]
    have hpoly : 3 * r ^ 2 + r - 1 = 0 := by
      have hmul := congrArg (fun x ↦ x * (1 - r ^ 2)) hreq
      have hsimp : (r / (1 - r) + r ^ 2 / (1 - r ^ 2) - 2 / 2) * (1 - r ^ 2) =
          3 * r ^ 2 + r - 1 := by
        field_simp [h1, h2]
        ring
      linarith
    have hsq_eq : (6 * r + 1) ^ 2 = (Real.sqrt 13) ^ 2 := by
      rw [hsq13]
      nlinarith
    have hpos1 : 0 ≤ 6 * r + 1 := by linarith [hr.1]
    have hpos2 : 0 ≤ Real.sqrt 13 := Real.sqrt_nonneg 13
    have hlin : 6 * r + 1 = Real.sqrt 13 := by nlinarith
    dsimp only [R₂]
    linarith
  have hz : z ∈ ball 0 1 := by
    rw [mem_ball_zero_iff, norm_coordSingle]
    norm_num
  have hz_le : ‖z‖ ≤ R₂ := by
    rw [norm_coordSingle]
    norm_num
    dsimp only [R₂]
    linarith
  have hf0 : f 0 = 0 := polyWitness_zero n hn t
  have hdiff_ge : (4 / 25 : ℝ) ≤ ‖f (v₁ z)‖ := by
    have hle := norm_le_pi_norm (f (v₁ z)) ⟨0, by omega⟩
    have heval : f (v₁ z) ⟨0, by omega⟩ = ((4 / 25 : ℝ) : ℂ) := by
      simp only [f, v₁, z, polyWitness, oneDimLift_apply, coordPowSchwarz_def,
        coordSingle_apply_zero, ↓reduceIte]
      norm_num
    rw [heval] at hle
    norm_num at hle
    exact hle
  refine ⟨2, 2, R₂, f, v₁, z, by norm_num, by omega, hR₂_mem, hR₂_eq, hR₂_min,
    isBoundedHolomorphic_polyWitness n hn t, isBalancedConstantTerm_polyWitness n hn t,
    isBanachSchwarzMap_coordPowSchwarz n (by omega) t (by omega) norm_one,
    hasZeroOrderAt_coordPowSchwarz n (by omega) t (by omega) norm_one, hz, hz_le, ?_⟩
  rw [bohrFunctionalN1_polyWitness n hn t (by norm_num) (by norm_num), hf0, norm_zero, sub_zero]
  norm_num
  linarith

/-- **Refutation of Corollary 2.2** (lines 610–615): for every dimension `n ≥ 2` and every
`1 ≤ t ≤ ∞`, there exist `f ∈ ℋ(B_{ℓ_t^n}, D̄^n)` with `IsBalancedConstantTerm f` and
`z ∈ B_{ℓ_t^n}` with `‖z‖ ≤ 1 / 3` satisfying `1 < ‖f 0‖ + 𝒩_f^1(z) + (8 / 9) S_z`. -/
theorem corollary_2_2_false_of_two_le {t : ℝ≥0∞} [Fact (1 ≤ t)] {n : ℕ} (hn : 2 ≤ n) :
    ∃ (f : PiLp t (fun _ : Fin n ↦ ℂ) → (Fin n → ℂ))
      (z : PiLp t (fun _ : Fin n ↦ ℂ)),
      IsBoundedHolomorphic f ∧ IsBalancedConstantTerm f ∧
      z ∈ ball 0 1 ∧ ‖z‖ ≤ 1 / 3 ∧
      1 < ‖f 0‖ + bohrFunctionalN1 f z + (8 / 9 : ℝ) * areaFunctionalS f z := by
  let f := mobiusWitness n hn t
  let z := coordSingle n (by omega) t ((1 / 3 : ℝ) : ℂ)
  have hf : IsBoundedHolomorphic f := isBoundedHolomorphic_mobiusWitness n hn t
  have hbal : IsBalancedConstantTerm f := isBalancedConstantTerm_mobiusWitness n hn t
  have hz : z ∈ ball 0 1 := by
    rw [mem_ball_zero_iff, norm_coordSingle]
    norm_num
  have hz_norm : ‖z‖ = 1 / 3 := by
    rw [norm_coordSingle]
    norm_num
  obtain ⟨hc1, hc2, hc3⟩ := mobiusWitness_taylor_lower_bounds n hn t
  set c₁ : ℝ := ‖Complex.taylorHomogPoly f 1 z‖
  set c₂ : ℝ := ‖Complex.taylorHomogPoly f 2 z‖
  set c₃ : ℝ := ‖Complex.taylorHomogPoly f 3 z‖
  have hsum1_ge : c₁ + c₂ + c₃ ≤ ∑' s : ℕ, ‖Complex.taylorHomogPoly f (s + 1) z‖ := by
    have hsumm := (summable_nat_add_iff 1).mpr (summable_norm_taylorHomogPoly hf hbal hz)
    have hle := hsumm.sum_le_tsum (Finset.range 3) (fun _ _ ↦ norm_nonneg _)
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, c₁, c₂, c₃] using hle
  have hsum2_ge : c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2 ≤
      ∑' s : ℕ, ‖Complex.taylorHomogPoly f (s + 1) z‖ ^ 2 := by
    have hsumm := summable_norm_taylorHomogPoly_sq hf hbal hz
    have hle := hsumm.sum_le_tsum (Finset.range 3) (fun _ _ ↦ sq_nonneg _)
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, c₁, c₂, c₃] using hle
  have harea_ge : c₁ ^ 2 + 2 * c₂ ^ 2 + 3 * c₃ ^ 2 ≤ areaFunctionalS f z := by
    rw [areaFunctionalS_def]
    have hsumm := summable_mul_norm_taylorHomogPoly_sq hf hbal hz
    calc c₁ ^ 2 + 2 * c₂ ^ 2 + 3 * c₃ ^ 2
        = ∑ s ∈ Finset.range 3,
            ((s + 1 : ℕ) : ℝ) * ‖Complex.taylorHomogPoly f (s + 1) z‖ ^ 2 := by
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, c₁, c₂, c₃]
          push_cast
          ring
      _ ≤ ∑' s : ℕ, ((s + 1 : ℕ) : ℝ) * ‖Complex.taylorHomogPoly f (s + 1) z‖ ^ 2 :=
          hsumm.sum_le_tsum (Finset.range 3) (fun _ _ ↦ by positivity)
  have hc1_sq : (17 / 100 : ℝ) ^ 2 ≤ c₁ ^ 2 := by nlinarith
  have hc2_sq : (17 / 300 : ℝ) ^ 2 ≤ c₂ ^ 2 := by nlinarith
  have hc3_sq : (833 / 90000 : ℝ) ^ 2 ≤ c₃ ^ 2 := by nlinarith
  refine ⟨f, z, hf, hbal, hz, by rw [hz_norm], ?_⟩
  rw [bohrFunctionalN1_def, norm_mobiusWitness_zero, hz_norm]
  have hcoeff : (1 / (1 + 7 / 10) + (1 / 3) / (1 - 1 / 3) : ℝ) = 37 / 34 := by norm_num
  rw [hcoeff]
  nlinarith

private theorem thm23CoeffC_one : thm23CoeffC 1 = 4 := by
  rw [thm23CoeffC_def]
  have hmem : (4 : ℝ) ∈ (fun u : ℝ ↦ u * (1 + u) ^ 2 * (1 - u ^ 2) ^ (2 * 1 - 2)) '' Icc 0 1 :=
    ⟨1, ⟨zero_le_one, le_rfl⟩, by norm_num⟩
  have hub : ∀ y ∈ (fun u : ℝ ↦ u * (1 + u) ^ 2 * (1 - u ^ 2) ^ (2 * 1 - 2)) '' Icc 0 1,
      y ≤ (4 : ℝ) := by
    rintro y ⟨u, ⟨hu0, hu1⟩, rfl⟩
    dsimp only
    have hpow : (1 - u ^ 2) ^ (2 * 1 - 2) = 1 := by simp
    rw [hpow, mul_one]
    nlinarith
  exact le_antisymm (csSup_le ⟨4, hmem⟩ hub) (le_csSup ⟨4, hub⟩ hmem)

/-- **Refutation of Theorem 2.3** (`Thm-2.1`, lines 581–597): for every dimension `n ≥ 2` and
every `1 ≤ t ≤ ∞`, the claimed weighted area–Bohr inequality fails with `p = 1`, `N = 1`, and
`d = (8 / 9)`. -/
theorem theorem_2_3_false_of_two_le {t : ℝ≥0∞} [Fact (1 ≤ t)] {n : ℕ} (hn : 2 ≤ n) :
    ∃ (p : ℝ) (N : ℕ) (d : Fin N → ℝ)
      (f : PiLp t (fun _ : Fin n ↦ ℂ) → (Fin n → ℂ))
      (z : PiLp t (fun _ : Fin n ↦ ℂ)),
      p ∈ Set.Ioc (0 : ℝ) 1 ∧ 1 ≤ N ∧ SatisfiesThm23CoeffCond p N d ∧
      IsBoundedHolomorphic f ∧ IsBalancedConstantTerm f ∧
      z ∈ ball 0 1 ∧ ‖z‖ ≤ p / (2 + p) ∧
      1 < ‖f 0‖ ^ p + bohrFunctionalN1 f z + weightPolyW N d (areaFunctionalS f z) := by
  obtain ⟨f, z, hf, hbal, hz, hz_le, hgt⟩ := corollary_2_2_false_of_two_le (t := t) hn
  refine ⟨1, 1, fun _ ↦ 8 / 9, f, z, by norm_num, le_rfl, ?_, hf, hbal, hz, ?_, ?_⟩
  · rw [satisfiesThm23CoeffCond_def]
    refine ⟨fun _ ↦ by norm_num, ?_⟩
    rw [Fin.sum_univ_one]
    simp only [Fin.val_zero, zero_add, thm23CoeffC_one, thm23M_def]
    norm_num
  · simpa [show (1 : ℝ) / (2 + 1) = 1 / 3 by norm_num] using hz_le
  · rw [Real.rpow_one, weightPolyW_def, Fin.sum_univ_one]
    simpa using hgt

/-- **Refutation of Theorem 2.4** (`Thm-1.4`, lines 618–628): for every dimension `n ≥ 2` and
every `1 ≤ t ≤ ∞`, the claimed Bohr–Rogosinski inequality fails with `p = 2`, `m₁ = 3`, `N = 1`,
and the unique root `R ∈ (0, 1)` of `thm24Eq 2 3 1`. -/
theorem theorem_2_4_false_of_two_le {t : ℝ≥0∞} [Fact (1 ≤ t)] {n : ℕ} (hn : 2 ≤ n) :
    ∃ (p : ℝ) (m₁ N : ℕ) (R : ℝ)
      (f : PiLp t (fun _ : Fin n ↦ ℂ) → (Fin n → ℂ))
      (v₁ : PiLp t (fun _ : Fin n ↦ ℂ) → PiLp t (fun _ : Fin n ↦ ℂ))
      (z : PiLp t (fun _ : Fin n ↦ ℂ)),
      p ∈ Set.Ioc (0 : ℝ) 2 ∧ 1 ≤ m₁ ∧ 1 ≤ N ∧
      R ∈ Set.Ioo (0 : ℝ) 1 ∧ thm24Eq p m₁ N R = 0 ∧
      (∀ r ∈ Set.Ioo (0 : ℝ) 1, thm24Eq p m₁ N r = 0 → r = R) ∧
      IsBoundedHolomorphic f ∧ IsBalancedConstantTerm f ∧
      Complex.IsBanachSchwarzMap v₁ ∧ Complex.HasZeroOrderAt v₁ m₁ ∧
      z ∈ ball 0 1 ∧ ‖z‖ ≤ R ∧
      1 < ‖f (v₁ z)‖ ^ p + bohrFunctionalMN f N z := by
  have hcont : ContinuousOn (fun r : ℝ ↦ thm24Eq 2 3 1 r) (Icc (9 / 20) (1 / 2)) := by
    simp_rw [thm24Eq_def]
    refine ContinuousOn.sub ?_ ?_
    · refine continuousOn_const.mul ((continuousOn_const.sub (continuousOn_id.pow 3)).div
        (continuousOn_const.add (continuousOn_id.pow 3)) fun r hr ↦ ?_)
      have hr0 : 0 ≤ r := by linarith [hr.1]
      positivity
    · refine (continuousOn_const.mul (continuousOn_id.pow 1)).div
        (continuousOn_const.sub continuousOn_id) fun r hr ↦ ?_
      linarith [hr.2]
  have hpos : 0 < thm24Eq 2 3 1 (9 / 20) := by
    rw [thm24Eq_def]
    norm_num
  have hneg : thm24Eq 2 3 1 (1 / 2) < 0 := by
    rw [thm24Eq_def]
    norm_num
  have h0_mem : (0 : ℝ) ∈ Icc (thm24Eq 2 3 1 (1 / 2)) (thm24Eq 2 3 1 (9 / 20)) :=
    ⟨hneg.le, hpos.le⟩
  obtain ⟨R, hR_icc, hR_eq⟩ := intermediate_value_Icc' (by norm_num : (9 / 20 : ℝ) ≤ 1 / 2)
    hcont h0_mem
  have hR_mem : R ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hR_icc.1], by linarith [hR_icc.2]⟩
  have hanti : ∀ {a b : ℝ}, a ∈ Ioo (0 : ℝ) 1 → b ∈ Ioo (0 : ℝ) 1 → a < b →
      thm24Eq 2 3 1 b < thm24Eq 2 3 1 a := by
    intro a b ha hb hab
    rw [thm24Eq_def, thm24Eq_def, pow_one, pow_one, mul_div_assoc, mul_div_assoc]
    have ha0 : 0 < a := ha.1
    have hb0 : 0 < b := hb.1
    have ha3 : 0 < 1 + a ^ 3 := by positivity
    have hb3 : 0 < 1 + b ^ 3 := by positivity
    have h1 : (1 - b ^ 3) / (1 + b ^ 3) < (1 - a ^ 3) / (1 + a ^ 3) := by
      rw [div_lt_div_iff₀ hb3 ha3]
      have hpow : a ^ 3 < b ^ 3 := pow_lt_pow_left₀ hab ha0.le (by decide)
      nlinarith
    have h2 : a / (1 - a) < b / (1 - b) := by
      rw [div_lt_div_iff₀ (by linarith [ha.2]) (by linarith [hb.2])]
      nlinarith
    linarith
  have hR_uniq : ∀ r ∈ Ioo (0 : ℝ) 1, thm24Eq 2 3 1 r = 0 → r = R := by
    intro r hr hreq
    rcases lt_trichotomy r R with hlt | heq | hgt
    · linarith [hanti hr hR_mem hlt]
    · exact heq
    · linarith [hanti hR_mem hr hgt]
  let f := polyWitness n hn t
  let v₁ := coordPowSchwarz n (by omega) t 3 1
  let z := coordSingle n (by omega) t ((9 / 20 : ℝ) : ℂ)
  have hz : z ∈ ball 0 1 := by
    rw [mem_ball_zero_iff, norm_coordSingle]
    norm_num
  have hz_le : ‖z‖ ≤ R := by
    rw [norm_coordSingle]
    norm_num
    exact hR_icc.1
  refine ⟨2, 3, 1, R, f, v₁, z, by norm_num, by omega, le_rfl, hR_mem, hR_eq, hR_uniq,
    isBoundedHolomorphic_polyWitness n hn t, isBalancedConstantTerm_polyWitness n hn t,
    isBanachSchwarzMap_coordPowSchwarz n (by omega) t (by omega) norm_one,
    hasZeroOrderAt_coordPowSchwarz n (by omega) t (by omega) norm_one, hz, hz_le, ?_⟩
  rw [bohrFunctionalMN_one, bohrFunctionalN1_polyWitness n hn t (by norm_num) (by norm_num)]
  have hnn : 0 ≤ ‖f (v₁ z)‖ ^ (2 : ℝ) := Real.rpow_nonneg (norm_nonneg _) 2
  have hval : (9 / 20 + (9 / 20 : ℝ) ^ 2) +
      (1 + (9 / 20) / (1 - 9 / 20)) * ((9 / 20) ^ 2 + (9 / 20) ^ 4) = 96381 / 88000 := by
    norm_num
  linarith

end PublicRefutations

end Papers.arxiv_2509_03532
