module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avantika Agarwal, Srijita Kundu,
   "Non-Standard Oracles for Bounded-Error Complexity Classes", arXiv:2504.19470,
   https://arxiv.org/abs/2504.19470. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Trace.Basic
public import Papers.arxiv_2504_19470.FoldedRSListRecovery
public import TauCeti.InformationTheory.Coding.EuclideanDual

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Tactic.PolyTime
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-!
# Explicit Folded Reed–Solomon Code Family and Binary Trace Duality (Section 5)

This module constructs the explicit, polynomial-time-computable folded Reed–Solomon code family
over `𝔽_{2^t}` and its exact binary Euclidean dual used in **Lemma 5.2** (`[LLPY24]` Lemma 6.1)
and **Theorem 5.3** of Agarwal and Kundu, *Non-Standard Oracles for Bounded-Error Complexity
Classes* (`arXiv:2504.19470`).

## Main definitions

* `Papers.arxiv_2504_19470.LLPY.llpyT`, `llpyQ`, `llpyM`, `llpyK`: explicit Section 5 parameters
  with `t = 2 * size(n + 2) + 4`, `q = 2 ^ t = Θ(n²)`, `m = n / t + 12`, `K = ⌈4 m n / 5⌉`.
* `Papers.arxiv_2504_19470.LLPY.llpyIrredBits`, `llpyGenBits`: polynomial-time deterministic
  search for the lexicographically first monic irreducible degree-`t` polynomial over `𝔽_2` and a
  primitive element of order `q - 1` in `llpyField n := AdjoinRoot (llpyIrredPoly n)`.
* `Papers.arxiv_2504_19470.LLPY.primalBitCode`, `dualBitCode`: `𝔽_2`-linear binary codes obtained
  via the power basis `b` and trace-dual basis `b*` of `llpyField n / 𝔽_2`.

## Main results

* `Papers.arxiv_2504_19470.LLPY.irreducible_llpyIrredPoly`, `orderOf_llpyGen`: correctness of
  the explicit field and primitive generator.
* `Papers.arxiv_2504_19470.LLPY.dualBitCode_eq_euclideanDual`: exact bitwise Euclidean duality
  `dualBitCode n = Submodule.euclideanDual (primalBitCode n)`.
* `Papers.arxiv_2504_19470.LLPY.computableInPolyTime_llpyIrredBits`,
  `computableInPolyTime_llpyGenBits`, `computableInPolyTime_gf2TraceBit`: polynomial-time
  constructibility certificates for Section 5 circuits.
-/

public section

namespace Papers.arxiv_2504_19470

namespace LLPY

open Polynomial Finset Turing.MultiTapeTM
open scoped BigOperators

/-! ### 1. Section 5 Parameter Schedule -/

/-- Extension degree `t(n) = 2 * size(n + 2) + 4 ≥ 8`, so `q(n) = 2^t(n) ∈ [16(n+3)², 64(n+2)²]`. -/
@[expose] def llpyT (n : ℕ) : ℕ := 2 * (n + 2).size + 4
theorem llpyT_eq (n : ℕ) : llpyT n = 2 * (n + 2).size + 4 := rfl

/-- Field size `q(n) = 2 ^ t(n)`. -/
@[expose] def llpyQ (n : ℕ) : ℕ := 2 ^ llpyT n
theorem llpyQ_eq (n : ℕ) : llpyQ n = 2 ^ llpyT n := rfl

/-- Folding parameter `m(n) = n / t(n) + 12 ≥ 12`, satisfying `m(n) * t(n) ≥ n` and
`m(n) * n < q(n) - 1`. -/
@[expose] def llpyM (n : ℕ) : ℕ := n / llpyT n + 12
theorem llpyM_eq (n : ℕ) : llpyM n = n / llpyT n + 12 := rfl

/-- Primal FRS dimension `K(n) = ⌈4 m(n) n / 5⌉`, ensuring dual rate `K_⊥ / (m n) ≤ 1 / 5`. -/
@[expose] def llpyK (n : ℕ) : ℕ := (4 * (llpyM n * n) + 4) / 5
theorem llpyK_eq (n : ℕ) : llpyK n = (4 * (llpyM n * n) + 4) / 5 := rfl

/-- Dual FRS dimension `K_⊥(n) = m(n) * n - K(n)`. -/
@[expose] def llpyDualK (n : ℕ) : ℕ := llpyM n * n - llpyK n

/-- Bits per folded block `L(n) = m(n) * t(n)`. -/
@[expose] def llpyBlockBits (n : ℕ) : ℕ := llpyM n * llpyT n
theorem llpyBlockBits_eq (n : ℕ) : llpyBlockBits n = llpyM n * llpyT n := rfl

/-- Total codeword bit-length `n * m(n) * t(n)`. -/
@[expose] def llpyWordBits (n : ℕ) : ℕ := n * llpyBlockBits n
theorem llpyWordBits_eq (n : ℕ) : llpyWordBits n = n * llpyBlockBits n := rfl

theorem two_le_size_add_two (n : ℕ) : 2 ≤ (n + 2).size := by
  by_contra h
  have hle : (n + 2).size ≤ 1 := by omega
  have hlt : n + 2 < 2 ^ 1 := Nat.size_le.mp hle
  omega

theorem eight_le_llpyT (n : ℕ) : 8 ≤ llpyT n := by
  have := two_le_size_add_two n
  unfold llpyT; omega

theorem llpyQ_bounds (n : ℕ) : 16 * (n + 3) ^ 2 ≤ llpyQ n ∧ llpyQ n ≤ 64 * (n + 2) ^ 2 := by
  have hlt : n + 2 < 2 ^ (n + 2).size := Nat.lt_size_self (n + 2)
  have hge : 2 ^ ((n + 2).size - 1) ≤ n + 2 := by
    have hne : n + 2 ≠ 0 := by omega
    have := Nat.size_pos.mpr (by omega : 0 < n + 2)
    have hnot : ¬ (n + 2).size ≤ (n + 2).size - 1 := by omega
    rw [Nat.size_le] at hnot
    omega
  have h2sz : 2 ^ (n + 2).size ≤ 2 * (n + 2) := by
    have hpos : 1 ≤ (n + 2).size := by have := two_le_size_add_two n; omega
    calc 2 ^ (n + 2).size = 2 * 2 ^ ((n + 2).size - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hpos]
      _ ≤ 2 * (n + 2) := Nat.mul_le_mul_left 2 hge
  have hq : llpyQ n = 16 * (2 ^ (n + 2).size) ^ 2 := by
    unfold llpyQ llpyT
    rw [pow_add, pow_mul, show (2 : ℕ) ^ 4 = 16 by norm_num, mul_comm _ 16,
      show (2 ^ 2) ^ (n + 2).size = (2 ^ (n + 2).size) ^ 2 by rw [← pow_mul, ← pow_mul, mul_comm]]
  rw [hq]
  constructor
  · have h1 : n + 3 ≤ 2 ^ (n + 2).size := by omega
    exact Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left h1 2)
  · calc 16 * (2 ^ (n + 2).size) ^ 2
        ≤ 16 * (2 * (n + 2)) ^ 2 := Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left h2sz 2)
      _ = 64 * (n + 2) ^ 2 := by ring

theorem llpyM_ge (n : ℕ) : 12 ≤ llpyM n := Nat.le_add_left 12 _

theorem llpyM_mul_n_lt_llpyQ_sub_one (n : ℕ) : llpyM n * n < llpyQ n - 1 := by
  have hq := (llpyQ_bounds n).1
  have hdiv : n / llpyT n ≤ n := Nat.div_le_self n _
  have hm : llpyM n ≤ n + 12 := by unfold llpyM; omega
  have h1 : llpyM n * n ≤ (n + 12) * n := Nat.mul_le_mul_right n hm
  have h2 : llpyM n * n + 1 < llpyQ n := by nlinarith
  omega

theorem le_llpyBlockBits (n : ℕ) : n ≤ llpyBlockBits n := by
  unfold llpyBlockBits llpyM
  have ht : 0 < llpyT n := by have := eight_le_llpyT n; omega
  have hmod := Nat.div_add_mod n (llpyT n)
  have hlt := Nat.mod_lt n ht
  rw [Nat.add_mul]
  nlinarith

theorem llpyK_bounds {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ llpyK n ∧ llpyK n < llpyM n * n ∧
    5 * llpyDualK n ≤ llpyM n * n ∧ 1 ≤ llpyDualK n := by
  have hm : 12 ≤ llpyM n := llpyM_ge n
  set N := llpyM n * n
  have hN : 12 ≤ N := by dsimp only [N]; nlinarith
  have hK_eq : llpyK n = (4 * N + 4) / 5 := rfl
  have hDK_eq : llpyDualK n = N - llpyK n := rfl
  rw [hDK_eq, hK_eq]
  omega

theorem llpy_dual_list_radius_gt {n : ℕ} (hn : 1 ≤ n) :
    (13 : ℝ) / 25 <
      (2 : ℝ) / (2 + 1) *
        (1 - (llpyM n : ℝ) / (llpyM n - 2 + 1) *
          ((llpyDualK n : ℝ) / ((llpyM n : ℝ) * n))) := by
  have hm12 : (12 : ℝ) ≤ llpyM n := by exact_mod_cast llpyM_ge n
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hdk : (5 : ℝ) * llpyDualK n ≤ (llpyM n : ℝ) * n := by
    exact_mod_cast (llpyK_bounds hn).2.2.1
  have hmn_pos : (0 : ℝ) < (llpyM n : ℝ) * n := by positivity
  have hm1_pos : (0 : ℝ) < (llpyM n : ℝ) - 1 := by linarith
  have hrate : (llpyDualK n : ℝ) / ((llpyM n : ℝ) * n) ≤ 1 / 5 := by
    rw [div_le_div_iff₀ hmn_pos (by norm_num : (0 : ℝ) < 5)]; linarith
  have hfrac : (llpyM n : ℝ) / ((llpyM n : ℝ) - 1) ≤ 12 / 11 := by
    rw [div_le_div_iff₀ hm1_pos (by norm_num : (0 : ℝ) < 11)]; linarith
  have hprod : (llpyM n : ℝ) / ((llpyM n : ℝ) - 2 + 1) *
      ((llpyDualK n : ℝ) / ((llpyM n : ℝ) * n)) ≤ (12 / 11) * (1 / 5) := by
    have heq : (llpyM n : ℝ) - 2 + 1 = (llpyM n : ℝ) - 1 := by ring
    rw [heq]
    exact mul_le_mul hfrac hrate (div_nonneg (Nat.cast_nonneg _) hmn_pos.le) (by norm_num)
  linarith

theorem computableInPolyTime_llpyT : ComputableInPolyTime llpyT encUnary encUnary := by
  have hsz : ComputableInPolyTime (fun n => (n + 2).size) encUnary encUnary :=
    ComputableInPolyTime.binary_size.comp
      (ComputableInPolyTime.unary_to_binary.comp (by fun_prop))
  unfold llpyT
  fun_prop

theorem computableInPolyTime_llpyQ : ComputableInPolyTime llpyQ encUnary encUnary := by
  have hbin : ComputableInPolyTime llpyQ encUnary encNat :=
    ComputableInPolyTime.binary_two_pow.comp computableInPolyTime_llpyT
  have hcap : ComputableInPolyTime (fun n => min (64 * (n + 2) ^ 2) (llpyQ n))
      encUnary encUnary :=
    ComputableInPolyTime.binary_min_unary' (by fun_prop) hbin
  exact hcap.of_enc_eq fun n => by rw [Nat.min_eq_right (llpyQ_bounds n).2]

theorem computableInPolyTime_llpyM : ComputableInPolyTime llpyM encUnary encUnary := by
  have ht := computableInPolyTime_llpyT
  unfold llpyM
  fun_prop

theorem computableInPolyTime_llpyK : ComputableInPolyTime llpyK encUnary encUnary := by
  have hm := computableInPolyTime_llpyM
  unfold llpyK
  fun_prop

theorem computableInPolyTime_llpyDualK : ComputableInPolyTime llpyDualK encUnary encUnary := by
  have hm := computableInPolyTime_llpyM
  have hk := computableInPolyTime_llpyK
  unfold llpyDualK
  fun_prop

theorem computableInPolyTime_llpyBlockBits :
    ComputableInPolyTime llpyBlockBits encUnary encUnary := by
  have hm := computableInPolyTime_llpyM
  have ht := computableInPolyTime_llpyT
  unfold llpyBlockBits
  fun_prop

theorem computableInPolyTime_llpyWordBits :
    ComputableInPolyTime llpyWordBits encUnary encUnary := by
  have hb := computableInPolyTime_llpyBlockBits
  unfold llpyWordBits
  fun_prop

/-! ### 2. Computable Bit-List Polynomial Arithmetic over `𝔽_2` -/

/-- Convert a Boolean bit to `ZMod 2`. -/
@[expose] def bitToZ2 (b : Bool) : ZMod 2 := if b then 1 else 0
theorem bitToZ2_eq (b : Bool) : bitToZ2 b = if b then 1 else 0 := rfl

/-- Convert an element of `ZMod 2` to `Bool`. -/
@[expose] def z2ToBit (x : ZMod 2) : Bool := decide (x ≠ 0)
theorem z2ToBit_eq (x : ZMod 2) : z2ToBit x = decide (x ≠ 0) := rfl

@[simp] theorem z2ToBit_bitToZ2 (b : Bool) : z2ToBit (bitToZ2 b) = b := by
  cases b <;> decide

@[simp] theorem bitToZ2_z2ToBit (x : ZMod 2) : bitToZ2 (z2ToBit x) = x := by
  have h01 : x = 0 ∨ x = 1 := by
    fin_cases x
    · left; rfl
    · right; rfl
  rcases h01 with rfl | rfl
  · rw [z2ToBit, bitToZ2, decide_eq_false (not_not.mpr rfl)]; rfl
  · rw [z2ToBit, bitToZ2, decide_eq_true one_ne_zero]; rfl

theorem bitToZ2_xor (a b : Bool) : bitToZ2 (xor a b) = bitToZ2 a + bitToZ2 b := by
  cases a <;> cases b <;> decide

theorem bitToZ2_and (a b : Bool) : bitToZ2 (a && b) = bitToZ2 a * bitToZ2 b := by
  cases a <;> cases b <;> decide

/-- Polynomial `∑_{j < l.length} bitToZ2 l[j] * X ^ j ∈ (ZMod 2)[X]`. -/
noncomputable def polyOfBits (l : List Bool) : (ZMod 2)[X] :=
  ∑ j : Fin l.length, Polynomial.C (bitToZ2 l[j]) * Polynomial.X ^ (j : ℕ)

/-- Monic polynomial `X ^ l.length + polyOfBits l ∈ (ZMod 2)[X]` of exact degree `l.length`. -/
noncomputable def monicPolyOfBits (l : List Bool) : (ZMod 2)[X] :=
  Polynomial.X ^ l.length + polyOfBits l

theorem coeff_polyOfBits (l : List Bool) (j : ℕ) :
    (polyOfBits l).coeff j = bitToZ2 (l.getD j false) := by
  unfold polyOfBits
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  by_cases hj : j < l.length
  · rw [Finset.sum_eq_single (⟨j, hj⟩ : Fin l.length)]
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    · intro i _ hi
      have hne : j ≠ (i : ℕ) := fun h => hi (Fin.ext h.symm)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_zero]
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : l.length ≤ j), bitToZ2]
    · intro i _
      have hne : j ≠ (i : ℕ) := by omega
      simp [hne]

theorem natDegree_polyOfBits_lt {l : List Bool} (hl : 0 < l.length) :
    (polyOfBits l).natDegree < l.length := by
  by_cases h0 : polyOfBits l = 0
  · rw [h0, Polynomial.natDegree_zero]; exact hl
  · rw [Polynomial.natDegree_lt_iff_degree_lt h0, Polynomial.degree_lt_iff_coeff_zero]
    intro j hj
    rw [coeff_polyOfBits, List.getD_eq_getElem?_getD, List.getElem?_eq_none hj]
    rfl

theorem degree_polyOfBits_lt (l : List Bool) : (polyOfBits l).degree < l.length := by
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro j hj
  rw [coeff_polyOfBits, List.getD_eq_getElem?_getD, List.getElem?_eq_none hj]
  rfl

theorem monic_monicPolyOfBits (l : List Bool) : (monicPolyOfBits l).Monic := by
  unfold monicPolyOfBits
  exact (Polynomial.monic_X_pow l.length).add_of_left
    ((degree_polyOfBits_lt l).trans_eq (Polynomial.degree_X_pow l.length).symm)

theorem natDegree_monicPolyOfBits (l : List Bool) : (monicPolyOfBits l).natDegree = l.length := by
  unfold monicPolyOfBits
  have hlt : (polyOfBits l).degree < (Polynomial.X ^ l.length : (ZMod 2)[X]).degree := by
    rw [Polynomial.degree_X_pow]; exact degree_polyOfBits_lt l
  rw [Polynomial.natDegree_add_eq_left_of_degree_lt hlt, Polynomial.natDegree_X_pow]

theorem polyOfBits_nil : polyOfBits [] = 0 := by simp [polyOfBits]

theorem polyOfBits_cons (b : Bool) (l : List Bool) :
    polyOfBits (b :: l) = Polynomial.C (bitToZ2 b) + Polynomial.X * polyOfBits l := by
  ext j
  rw [coeff_polyOfBits, Polynomial.coeff_add, Polynomial.coeff_C]
  cases j with
  | zero => simp [List.getD_eq_getElem?_getD]
  | succ k =>
    rw [Polynomial.coeff_X_mul, coeff_polyOfBits]
    simp [List.getD_eq_getElem?_getD]

/-- Bitwise XOR of equal-length bit lists (`𝔽_2`-vector addition). -/
@[expose] def gf2Add (a b : List Bool) : List Bool :=
  (List.range a.length).map fun j => xor (a.getD j false) (b.getD j false)

theorem length_gf2Add (a b : List Bool) : (gf2Add a b).length = a.length := by
  simp [gf2Add]

theorem polyOfBits_gf2Add {a b : List Bool} (h : a.length = b.length) :
    polyOfBits (gf2Add a b) = polyOfBits a + polyOfBits b := by
  ext j
  rw [coeff_polyOfBits, Polynomial.coeff_add, coeff_polyOfBits, coeff_polyOfBits]
  by_cases hj : j < a.length
  · have hjb : j < b.length := h ▸ hj
    rw [List.getD_eq_getElem?_getD, gf2Add, List.getElem?_map, List.getElem?_range hj,
      Option.map_some, Option.getD_some, bitToZ2_xor]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [length_gf2Add]; omega),
      List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : a.length ≤ j),
      List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : b.length ≤ j)]
    simp [bitToZ2]

/-- One Horner/LFSR reduction step: computes `(X * R + bit) mod (X^d + r)` in constant width `d`. -/
@[expose] def gf2ModStep (r rem : List Bool) (bit : Bool) : List Bool :=
  let d := r.length
  let top := rem.getD (d - 1) false
  let shifted := bit :: rem.take (d - 1)
  if top then gf2Add shifted r else shifted

theorem gf2ModStep_eq (r rem : List Bool) (bit : Bool) :
    gf2ModStep r rem bit =
      (let d := r.length
      let shifted := bit :: rem.take (d - 1)
      if rem.getD (d - 1) false then gf2Add shifted r else shifted) := rfl

theorem length_gf2ModStep {r rem : List Bool} (hd : 0 < r.length) (hrem : rem.length = r.length)
    (bit : Bool) : (gf2ModStep r rem bit).length = r.length := by
  unfold gf2ModStep
  dsimp only
  have hsh : (bit :: rem.take (r.length - 1)).length = r.length := by
    simp [hrem]; omega
  split_ifs
  · rw [length_gf2Add, hsh]
  · exact hsh

theorem polyOfBits_gf2ModStep_dvd {r rem : List Bool} (hd : 0 < r.length)
    (hrem : rem.length = r.length) (bit : Bool) :
    monicPolyOfBits r ∣
      polyOfBits (gf2ModStep r rem bit) -
        (Polynomial.X * polyOfBits rem + Polynomial.C (bitToZ2 bit)) := by
  have hsh_len : (bit :: rem.take (r.length - 1)).length = r.length := by simp [hrem]; omega
  have hrem_split : polyOfBits rem =
      polyOfBits (rem.take (r.length - 1)) +
        Polynomial.C (bitToZ2 (rem.getD (r.length - 1) false)) *
          Polynomial.X ^ (r.length - 1) := by
    ext j
    rw [coeff_polyOfBits, Polynomial.coeff_add, coeff_polyOfBits, Polynomial.coeff_C_mul_X_pow]
    by_cases hlt : j < r.length - 1
    · have hne : j ≠ r.length - 1 := by omega
      simp [hne, List.getD_eq_getElem?_getD, hlt]
    · by_cases heq : j = r.length - 1
      · subst heq
        simp [List.getD_eq_getElem?_getD, bitToZ2]
      · simp [heq, List.getD_eq_getElem?_getD, show ¬(j < r.length - 1) by omega,
          List.getElem?_eq_none (by omega : rem.length ≤ j), bitToZ2]
  have hx_mul : Polynomial.X * polyOfBits rem + Polynomial.C (bitToZ2 bit) =
      polyOfBits (bit :: rem.take (r.length - 1)) +
        Polynomial.C (bitToZ2 (rem.getD (r.length - 1) false)) *
          Polynomial.X ^ r.length := by
    rw [hrem_split, polyOfBits_cons, mul_add]
    have hxpow : Polynomial.X * (Polynomial.C (bitToZ2 (rem.getD (r.length - 1) false)) *
        Polynomial.X ^ (r.length - 1)) =
        Polynomial.C (bitToZ2 (rem.getD (r.length - 1) false)) * Polynomial.X ^ r.length := by
      rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel hd]
    rw [hxpow]; ring
  unfold gf2ModStep; dsimp only
  cases htop : rem.getD (r.length - 1) false
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hx_mul, htop]
    simp [bitToZ2]
  · simp only [↓reduceIte]
    rw [polyOfBits_gf2Add hsh_len, hx_mul, htop]
    simp only [bitToZ2, ↓reduceIte, map_one, one_mul]
    have hdiff : (polyOfBits (bit :: rem.take (r.length - 1)) + polyOfBits r) -
        (polyOfBits (bit :: rem.take (r.length - 1)) + Polynomial.X ^ r.length) =
        -monicPolyOfBits r := by
      unfold monicPolyOfBits
      have hchar : (polyOfBits r : (ZMod 2)[X]) + polyOfBits r = 0 := by
        ext j; simp [CharTwo.add_self_eq_zero]
      have hneg : -(polyOfBits r) = polyOfBits r :=
        neg_eq_iff_add_eq_zero.mpr hchar
      rw [neg_add, hneg]; ring
    rw [hdiff]
    exact ⟨-1, by ring⟩

/-- Polynomial remainder of `polyOfBits a` modulo `monicPolyOfBits r` (length `r.length`). -/
@[expose] def gf2Mod (r a : List Bool) : List Bool :=
  a.reverse.foldl (gf2ModStep r) (List.replicate r.length false)

theorem gf2Mod_eq (r a : List Bool) :
    gf2Mod r a = a.reverse.foldl (gf2ModStep r) (List.replicate r.length false) := rfl

theorem length_gf2Mod {r : List Bool} (hd : 0 < r.length) (a : List Bool) :
    (gf2Mod r a).length = r.length := by
  unfold gf2Mod
  suffices ∀ (l init : List Bool), init.length = r.length →
      (l.foldl (gf2ModStep r) init).length = r.length from
    this a.reverse (List.replicate r.length false) List.length_replicate
  intro l
  induction l with
  | nil => intro init h; exact h
  | cons b l ih =>
    intro init h
    exact ih (gf2ModStep r init b) (length_gf2ModStep hd h b)

theorem polyOfBits_gf2Mod_dvd {r : List Bool} (hd : 0 < r.length) (a : List Bool) :
    monicPolyOfBits r ∣ polyOfBits (gf2Mod r a) - polyOfBits a := by
  unfold gf2Mod
  have hmain : ∀ (l init : List Bool), init.length = r.length →
      monicPolyOfBits r ∣
        polyOfBits (l.foldl (gf2ModStep r) init) -
          (Polynomial.X ^ l.length * polyOfBits init + polyOfBits l.reverse) := by
    intro l
    induction l with
    | nil =>
      intro init _
      simp [polyOfBits_nil]
    | cons b l ih =>
      intro init hinit
      simp only [List.foldl_cons, List.length_cons, List.reverse_cons]
      have h1 := ih (gf2ModStep r init b) (length_gf2ModStep hd hinit b)
      have hstep := dvd_mul_of_dvd_right (polyOfBits_gf2ModStep_dvd hd hinit b)
        (Polynomial.X ^ l.length)
      have h2 := dvd_add h1 hstep
      have hrev : polyOfBits (l.reverse ++ [b]) =
          polyOfBits l.reverse + Polynomial.C (bitToZ2 b) * Polynomial.X ^ l.length := by
        ext j
        rw [coeff_polyOfBits, Polynomial.coeff_add, coeff_polyOfBits, Polynomial.coeff_C_mul_X_pow]
        by_cases hj : j < l.length
        · have hne : j ≠ l.length := by omega
          have hjr : j < l.reverse.length := by simp [hj]
          simp [hne, List.getD_eq_getElem?_getD, List.getElem?_append_left hjr]
        · by_cases heq : j = l.length
          · subst heq
            simp [List.getD_eq_getElem?_getD, bitToZ2]
          · simp [heq, List.getD_eq_getElem?_getD,
              List.getElem?_eq_none (by simp; omega : (l.reverse ++ [b]).length ≤ j),
              List.getElem?_eq_none (by simp; omega : l.reverse.length ≤ j), bitToZ2]
      rw [hrev]
      convert h2 using 1
      ring
  have h0 := hmain a.reverse (List.replicate r.length false) List.length_replicate
  have hrep0 : polyOfBits (List.replicate r.length false) = 0 := by
    ext j; rw [coeff_polyOfBits, Polynomial.coeff_zero]
    by_cases hj : j < r.length
    · simp [List.getD_eq_getElem?_getD, hj, bitToZ2]
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [List.length_replicate]; omega)]
      rfl
  simpa [hrep0, List.reverse_reverse] using h0

theorem gf2Mod_eq_replicate_false_iff_dvd {r : List Bool} (hd : 0 < r.length) (a : List Bool) :
    gf2Mod r a = List.replicate r.length false ↔ monicPolyOfBits r ∣ polyOfBits a := by
  have hlen := length_gf2Mod hd a
  have hmod := polyOfBits_gf2Mod_dvd hd a
  constructor
  · intro heq
    have hz : polyOfBits (gf2Mod r a) = 0 := by
      rw [heq]; ext j; rw [coeff_polyOfBits, Polynomial.coeff_zero]
      by_cases hj : j < r.length
      · simp [List.getD_eq_getElem?_getD, hj, bitToZ2]
      · rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by rw [List.length_replicate]; omega)]
        rfl
    rw [hz, zero_sub] at hmod
    exact dvd_neg.mp hmod
  · intro hdvd
    have hrem0 : monicPolyOfBits r ∣ polyOfBits (gf2Mod r a) := by
      have := dvd_add hmod hdvd
      simpa [sub_add_cancel] using this
    have hp0 : polyOfBits (gf2Mod r a) = 0 := by
      by_contra hne
      have h1 := Polynomial.natDegree_le_of_dvd hrem0 hne
      have h2 := natDegree_polyOfBits_lt (by omega : 0 < (gf2Mod r a).length)
      rw [natDegree_monicPolyOfBits] at h1
      rw [hlen] at h2
      omega
    refine List.ext_getElem (by simp [hlen]) fun j hj1 _ => ?_
    have hc := congrArg (fun p : (ZMod 2)[X] => p.coeff j) hp0
    rw [coeff_polyOfBits, Polynomial.coeff_zero, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hj1] at hc
    simp only [List.getElem_replicate]
    cases hbit : (gf2Mod r a)[j]
    · rfl
    · simp [hbit, bitToZ2] at hc

/-- Raw Cauchy convolution of bit-list polynomials over `𝔽_2`. -/
@[expose] def gf2MulRaw (a b : List Bool) : List Bool :=
  (List.range (a.length + b.length)).map fun k =>
    (List.range (k + 1)).foldl
      (fun acc j => xor acc (a.getD j false && b.getD (k - j) false)) false

theorem polyOfBits_gf2MulRaw (a b : List Bool) :
    polyOfBits (gf2MulRaw a b) = polyOfBits a * polyOfBits b := by
  have hfold : ∀ (m : ℕ) (f : ℕ → Bool),
      bitToZ2 ((List.range m).foldl (fun acc j => xor acc (f j)) false) =
        ∑ j ∈ Finset.range m, bitToZ2 (f j) := by
    intro m f
    induction m with
    | zero => simp [bitToZ2]
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        bitToZ2_xor, ih, Finset.sum_range_succ]
  ext k
  rw [coeff_polyOfBits, Polynomial.coeff_mul]
  by_cases hk : k < a.length + b.length
  · rw [List.getD_eq_getElem?_getD, gf2MulRaw, List.getElem?_map, List.getElem?_range hk,
      Option.map_some, Option.getD_some, hfold, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => (polyOfBits a).coeff i * (polyOfBits b).coeff j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [bitToZ2_and, coeff_polyOfBits, coeff_polyOfBits]
  · rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by simp [gf2MulRaw]; omega)]
    simp only [Option.getD_none, bitToZ2, Bool.false_eq_true, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.mem_antidiagonal] at hx
    rw [coeff_polyOfBits, coeff_polyOfBits]
    by_cases h1 : x.1 < a.length
    · have h2 : b.length ≤ x.2 := by omega
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h2, bitToZ2]
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : a.length ≤ x.1), bitToZ2]

/-- Multiplication in `𝔽_2[X] / (monicPolyOfBits p)`. -/
@[expose] def gf2FieldMul (p a b : List Bool) : List Bool :=
  gf2Mod p (gf2MulRaw a b)
theorem gf2FieldMul_eq (p a b : List Bool) : gf2FieldMul p a b = gf2Mod p (gf2MulRaw a b) := rfl

/-- Multiplicative identity `1` as a length-`t` bit list `[true, false, …, false]`. -/
@[expose] def gf2One (t : ℕ) : List Bool :=
  true :: List.replicate (t - 1) false
theorem gf2One_eq (t : ℕ) : gf2One t = true :: List.replicate (t - 1) false := rfl

/-- Zero element `0` as a length-`t` bit list. -/
@[expose] def gf2Zero (t : ℕ) : List Bool :=
  List.replicate t false
theorem gf2Zero_eq (t : ℕ) : gf2Zero t = List.replicate t false := rfl

/-- Monomial `X ^ j` as a length-`t` bit list. -/
@[expose] def gf2Monomial (t j : ℕ) : List Bool :=
  (List.range t).map fun i => decide (i = j)

/-- Binary exponentiation `a ^ e` in `𝔽_2[X] / (monicPolyOfBits p)`. -/
@[expose] def gf2FieldPow (p a : List Bool) (e : ℕ) : List Bool :=
  e.bits.reverse.foldl
    (fun acc bit =>
      let sq := gf2FieldMul p acc acc
      if bit then gf2FieldMul p sq a else sq)
    (gf2One p.length)

theorem gf2FieldPow_eq (p a : List Bool) (e : ℕ) :
    gf2FieldPow p a e =
      e.bits.reverse.foldl
        (fun acc bit =>
          let sq := gf2FieldMul p acc acc
          if bit then gf2FieldMul p sq a else sq)
        (gf2One p.length) := rfl

/-- Bit-list decoding of natural `idx` to fixed width `d` (LSB-first). -/
@[expose] def bitsOfNat (d idx : ℕ) : List Bool :=
  (List.range d).map fun j => idx.testBit j

theorem length_bitsOfNat (d idx : ℕ) : (bitsOfNat d idx).length = d := by
  simp [bitsOfNat]

theorem exists_bitsOfNat_eq (l : List Bool) :
    ∃ idx < 2 ^ l.length, bitsOfNat l.length idx = l := by
  let idx := ofBits l
  have hlt : idx < 2 ^ l.length := ofBits_lt_two_pow l
  refine ⟨idx, hlt, ?_⟩
  refine List.ext_getElem (by simp [bitsOfNat]) fun j hj1 hj2 => ?_
  simp only [bitsOfNat, List.getElem_map, List.getElem_range]
  have htb : ∀ (xs : List Bool) (k : ℕ) (hk : k < xs.length), (ofBits xs).testBit k = xs[k] := by
    intro xs
    induction xs with
    | nil => intro k hk; simp at hk
    | cons b xs ih =>
      intro k hk
      cases k with
      | zero =>
        simp only [ofBits, List.foldr_cons, List.getElem_cons_zero]
        cases b <;> simp [Nat.bit]
      | succ k =>
        simp only [ofBits, List.foldr_cons, List.getElem_cons_succ]
        rw [Nat.testBit_bit_succ]
        exact ih k (by simpa using hk)
  exact htb l j hj2

/-- Deterministic irreducibility test for `monicPolyOfBits p` (`p.length = t ≥ 2`). -/
@[expose] def gf2IsIrred (p : List Bool) : Bool :=
  let t := p.length
  let pFull := p ++ [true]
  decide (1 ≤ t) &&
    (List.range (t / 2)).all fun d0 =>
      let d := d0 + 1
      (List.range (2 ^ d)).all fun idx =>
        !(gf2Mod (bitsOfNat d idx) pFull == List.replicate d false)

theorem gf2IsIrred_eq (p : List Bool) :
    gf2IsIrred p =
      (let t := p.length
      let pFull := p ++ [true]
      decide (1 ≤ t) &&
        (List.range (t / 2)).all fun d0 =>
          let d := d0 + 1
          (List.range (2 ^ d)).all fun idx =>
            !(gf2Mod (bitsOfNat d idx) pFull == List.replicate d false)) := rfl

theorem gf2IsIrred_eq_true_iff {p : List Bool} (ht : 2 ≤ p.length) :
    gf2IsIrred p = true ↔ Irreducible (monicPolyOfBits p) := by
  have hp_monic := monic_monicPolyOfBits p
  have hp_deg := natDegree_monicPolyOfBits p
  have hp_ne1 : monicPolyOfBits p ≠ 1 := by
    intro h1; have :=
      congrArg Polynomial.natDegree h1; rw [hp_deg, Polynomial.natDegree_one] at this
    omega
  have hpFull : polyOfBits (p ++ [true]) = monicPolyOfBits p := by
    ext j
    rw [coeff_polyOfBits, monicPolyOfBits, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      coeff_polyOfBits]
    by_cases hj : j < p.length
    · have hne : j ≠ p.length := by omega
      simp [hne, List.getD_eq_getElem?_getD, List.getElem?_append_left hj]
    · by_cases heq : j = p.length
      · subst heq
        simp [List.getD_eq_getElem?_getD, bitToZ2]
      · simp [heq, List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by simp; omega : (p ++ [true]).length ≤ j),
          List.getElem?_eq_none (by omega : p.length ≤ j), bitToZ2]
  rw [hp_monic.irreducible_iff_lt_natDegree_lt hp_ne1, hp_deg]
  simp only [gf2IsIrred, show 1 ≤ p.length by omega, decide_true, Bool.true_and,
    List.all_eq_true, List.mem_range, Bool.not_eq_true', beq_eq_false_iff_ne]
  constructor
  · intro hall q hq_monic hq_deg hdvd
    rw [Finset.mem_Ioc] at hq_deg
    let d := q.natDegree
    let r : List Bool := (List.range d).map fun j => z2ToBit (q.coeff j)
    have hr_len : r.length = d := by simp [r]
    have hq_eq : monicPolyOfBits r = q := by
      ext j
      rw [monicPolyOfBits, Polynomial.coeff_add, Polynomial.coeff_X_pow, coeff_polyOfBits, hr_len]
      by_cases hj : j < d
      · have hne : j ≠ d := by omega
        simp [hne, r, List.getD_eq_getElem?_getD, hj]
      · by_cases heq : j = d
        · subst heq
          have hlc : q.coeff d = 1 := hq_monic.leadingCoeff
          simp [r, List.getD_eq_getElem?_getD, bitToZ2, hlc]
        · have hgt : q.natDegree < j := by omega
          rw [ite_eq_right heq, zero_add, Polynomial.coeff_eq_zero_of_natDegree_lt hgt,
            List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hr_len]; omega)]
          rfl
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := exists_bitsOfNat_eq r
    rw [hr_len] at hidx_lt hidx_eq
    have hne := hall (d - 1) (by omega) idx (by rwa [Nat.sub_add_cancel hq_deg.1])
    have hsub : d - 1 + 1 = d := Nat.sub_add_cancel hq_deg.1
    rw [hsub, hidx_eq] at hne
    have hzero := (gf2Mod_eq_replicate_false_iff_dvd (by omega : 0 < r.length) (p ++ [true])).mpr
      (by rwa [hpFull, hq_eq])
    rw [hr_len] at hzero
    exact hne hzero
  · intro hall d0 hd0 idx hidx
    let d := d0 + 1
    let r := bitsOfNat d idx
    have hr_len : r.length = d := length_bitsOfNat d idx
    intro heq
    have hdvd := (gf2Mod_eq_replicate_false_iff_dvd (by omega : 0 < r.length) (p ++ [true])).mp
      (by simpa [hr_len] using heq)
    rw [hpFull] at hdvd
    exact hall (monicPolyOfBits r) (monic_monicPolyOfBits r)
      (by rw [natDegree_monicPolyOfBits, hr_len, Finset.mem_Ioc]; omega) hdvd

/-- Existence of a monic irreducible polynomial of any positive degree `t` over `ZMod 2`. -/
theorem exists_irred_bits (t : ℕ) (ht : 2 ≤ t) :
    ∃ idx < 2 ^ t, gf2IsIrred (bitsOfNat t idx) = true := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let E := GaloisField 2 t
  have hfin : Module.finrank (ZMod 2) E = t := GaloisField.finrank 2 (by omega)
  obtain ⟨α, hα⟩ := Field.exists_primitive_element_of_finite_top (F := ZMod 2) (E := E)
  let q := minpoly (ZMod 2) α
  have hq_irred : Irreducible q := minpoly.irreducible (Algebra.IsIntegral.isIntegral α)
  have hq_monic : q.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral α)
  have hq_deg : q.natDegree = t := by
    have h1 := IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := ZMod 2) α)
    rw [hα, IntermediateField.finrank_top', hfin] at h1
    exact h1.symm
  let r : List Bool := (List.range t).map fun j => z2ToBit (q.coeff j)
  have hr_len : r.length = t := by simp [r]
  have hr_eq : monicPolyOfBits r = q := by
    ext j
    rw [monicPolyOfBits, Polynomial.coeff_add, Polynomial.coeff_X_pow, coeff_polyOfBits, hr_len]
    by_cases hj : j < t
    · have hne : j ≠ t := by omega
      simp [hne, r, List.getD_eq_getElem?_getD, hj]
    · by_cases heq : j = t
      · rw [heq, ite_eq_left rfl, List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by rw [hr_len])]
        have hlc : q.coeff t = 1 := by rw [← hq_deg]; exact hq_monic.leadingCoeff
        simp [hlc, bitToZ2]
      · rw [ite_eq_right heq, zero_add,
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < j),
          List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hr_len]; omega)]
        rfl
  obtain ⟨idx, hidx_lt, hidx_eq⟩ := exists_bitsOfNat_eq r
  rw [hr_len] at hidx_lt hidx_eq
  refine ⟨idx, hidx_lt, ?_⟩
  rw [hidx_eq, gf2IsIrred_eq_true_iff (by omega), hr_eq]
  exact hq_irred

/-- Lexicographically first monic irreducible polynomial of degree `llpyT n` over `𝔽_2`. -/
@[expose] def llpyIrredBits (n : ℕ) : List Bool :=
  let t := llpyT n
  let q := llpyQ n
  match (List.range q).find? (fun idx => gf2IsIrred (bitsOfNat t idx)) with
  | some idx => bitsOfNat t idx
  | none => gf2Zero t

theorem llpyIrredBits_eq (n : ℕ) :
    llpyIrredBits n =
      match (List.range (llpyQ n)).find? (fun idx => gf2IsIrred (bitsOfNat (llpyT n) idx)) with
      | some idx => bitsOfNat (llpyT n) idx
      | none => gf2Zero (llpyT n) := rfl

/-- The explicit irreducible degree-`llpyT n` polynomial over `ZMod 2`. -/
noncomputable def llpyIrredPoly (n : ℕ) : (ZMod 2)[X] :=
  monicPolyOfBits (llpyIrredBits n)

theorem length_llpyIrredBits (n : ℕ) : (llpyIrredBits n).length = llpyT n := by
  unfold llpyIrredBits; dsimp only
  cases (List.range (llpyQ n)).find? (fun idx => gf2IsIrred (bitsOfNat (llpyT n) idx)) with
  | none => simp [gf2Zero]
  | some idx => exact length_bitsOfNat _ _

theorem irreducible_llpyIrredPoly (n : ℕ) : Irreducible (llpyIrredPoly n) := by
  have ht := eight_le_llpyT n
  obtain ⟨idx, hidx_lt, hidx_irred⟩ := exists_irred_bits (llpyT n) (by omega)
  have hsome : ∃ i, (List.range (llpyQ n)).find? (fun k => gf2IsIrred (bitsOfNat (llpyT n) k)) =
      some i := by
    cases h : (List.range (llpyQ n)).find? (fun k => gf2IsIrred (bitsOfNat (llpyT n) k)) with
    | some i => exact ⟨i, rfl⟩
    | none =>
      have hnone := List.find?_eq_none.mp h idx (List.mem_range.mpr hidx_lt)
      exact absurd hidx_irred hnone
  obtain ⟨i, hi⟩ := hsome
  have hirr := List.find?_some hi
  unfold llpyIrredPoly llpyIrredBits
  dsimp only
  rw [hi]
  exact (gf2IsIrred_eq_true_iff (by rw [length_bitsOfNat]; omega)).mp hirr

theorem monic_llpyIrredPoly (n : ℕ) : (llpyIrredPoly n).Monic :=
  monic_monicPolyOfBits _

theorem natDegree_llpyIrredPoly (n : ℕ) : (llpyIrredPoly n).natDegree = llpyT n := by
  rw [llpyIrredPoly, natDegree_monicPolyOfBits, length_llpyIrredBits]

/-! ### 3. The Explicit Field `llpyField n` and Primitive Root `llpyGen n` -/

/-- Explicit finite field `𝔽_{2^{t(n)}} = (ZMod 2)[X] / (llpyIrredPoly n)`. -/
abbrev llpyField (n : ℕ) : Type := AdjoinRoot (llpyIrredPoly n)

/-- Irreducibility fact for `llpyIrredPoly n`, scoped to `LLPY`. -/
scoped instance instFactIrredLlpyIrredPoly (n : ℕ) : Fact (Irreducible (llpyIrredPoly n)) :=
  ⟨irreducible_llpyIrredPoly n⟩

/-- Power basis `1, α, …, α^{t-1}` of `llpyField n` over `ZMod 2`. -/
noncomputable def llpyPowerBasis (n : ℕ) : Module.Basis (Fin (llpyT n)) (ZMod 2) (llpyField n) :=
  (AdjoinRoot.powerBasis' (monic_llpyIrredPoly n)).basis.reindex
    (finCongr (natDegree_llpyIrredPoly n))

/-- Finite-field `Fintype` instance on `llpyField n`, scoped to `LLPY`. -/
noncomputable scoped instance instFintypeLlpyField (n : ℕ) : Fintype (llpyField n) :=
  Fintype.ofEquiv (Fin (llpyT n) → ZMod 2)
    ((llpyPowerBasis n).equivFun.symm.toEquiv)

theorem card_llpyField (n : ℕ) : Fintype.card (llpyField n) = llpyQ n := by
  rw [Fintype.card_congr (llpyPowerBasis n).equivFun.toEquiv]
  simp [llpyQ]

/-- Map a bit list into `llpyField n` via `AdjoinRoot.mk`. -/
noncomputable def fieldOfBits (n : ℕ) (a : List Bool) : llpyField n :=
  AdjoinRoot.mk (llpyIrredPoly n) (polyOfBits a)

/-- Canonical length-`llpyT n` power-basis bit representation of an element of `llpyField n`. -/
noncomputable def bitsOfField (n : ℕ) (x : llpyField n) : List Bool :=
  (List.range (llpyT n)).map fun j =>
    if h : j < llpyT n then z2ToBit ((llpyPowerBasis n).repr x ⟨j, h⟩) else false

theorem length_bitsOfField (n : ℕ) (x : llpyField n) : (bitsOfField n x).length = llpyT n := by
  simp [bitsOfField]

theorem bitsOfField_getElem (n : ℕ) (x : llpyField n) {j : ℕ} (hj : j < llpyT n) :
    (bitsOfField n x)[j]'(by rw [length_bitsOfField]; exact hj) =
      z2ToBit ((llpyPowerBasis n).repr x ⟨j, hj⟩) := by
  simp only [bitsOfField, List.getElem_map, List.getElem_range, dite_eq_left hj]

theorem llpyPowerBasis_apply (n : ℕ) (i : Fin (llpyT n)) :
    llpyPowerBasis n i = (AdjoinRoot.root (llpyIrredPoly n)) ^ (i : ℕ) := by
  simp [llpyPowerBasis, AdjoinRoot.powerBasis'_gen, finCongr]

theorem fieldOfBits_gf2Monomial (n : ℕ) (a : Fin (llpyT n)) :
    fieldOfBits n (gf2Monomial (llpyT n) a.1) = llpyPowerBasis n a := by
  have hp : polyOfBits (gf2Monomial (llpyT n) a.1) = Polynomial.X ^ (a : ℕ) := by
    ext j; rw [coeff_polyOfBits, Polynomial.coeff_X_pow]
    by_cases hj : j < llpyT n
    · simp [gf2Monomial, List.getD_eq_getElem?_getD, hj, bitToZ2]
    · have hne : j ≠ (a : ℕ) := by omega
      simp [gf2Monomial, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_none (by simp; omega : (List.range (llpyT n)).length ≤ j), hne, bitToZ2]
  rw [fieldOfBits, hp, map_pow, AdjoinRoot.mk_X, llpyPowerBasis_apply]

private theorem fieldOfBits_eq_sum_powerBasis (n : ℕ) {a : List Bool} (ha : a.length = llpyT n) :
    fieldOfBits n a = ∑ i : Fin (llpyT n), bitToZ2 (a.getD i.1 false) • llpyPowerBasis n i := by
  rw [fieldOfBits, polyOfBits]
  simp only [map_sum, map_mul, map_pow, AdjoinRoot.mk_X]
  refine Finset.sum_equiv (finCongr ha) (by simp) fun i _ => ?_
  simp only [finCongr_apply, Fin.val_cast, llpyPowerBasis_apply, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem i.2, Option.getD_some, Algebra.smul_def, AdjoinRoot.algebraMap_eq]
  rfl

theorem fieldOfBits_bitsOfField (n : ℕ) (x : llpyField n) :
    fieldOfBits n (bitsOfField n x) = x := by
  rw [fieldOfBits_eq_sum_powerBasis n (length_bitsOfField n x)]
  refine (Finset.sum_congr rfl fun j _ => ?_).trans ((llpyPowerBasis n).sum_repr x)
  simp only [bitsOfField, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range j.2, Option.map_some, Option.getD_some, dite_eq_left j.2, bitToZ2_z2ToBit]

theorem bitsOfField_fieldOfBits (n : ℕ) {a : List Bool} (ha : a.length = llpyT n) :
    bitsOfField n (fieldOfBits n a) = a := by
  have hcoeff : ∀ j : Fin (llpyT n),
      (llpyPowerBasis n).repr (fieldOfBits n a) j = bitToZ2 (a.getD j.1 false) := fun j => by
    rw [fieldOfBits_eq_sum_powerBasis n ha, map_sum]
    have happ : (∑ i : Fin (llpyT n),
        (llpyPowerBasis n).repr (bitToZ2 (a.getD i.1 false) • llpyPowerBasis n i)) j =
      ∑ i : Fin (llpyT n),
        ((llpyPowerBasis n).repr (bitToZ2 (a.getD i.1 false) • llpyPowerBasis n i)) j :=
      map_sum (Finsupp.applyAddHom j) _ _
    rw [happ]
    simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply,
      smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [hij]
    · intro hj; exact absurd (Finset.mem_univ _) hj
  refine List.ext_getElem (by rw [length_bitsOfField, ha]) fun j hj1 hj2 => ?_
  have hjt : j < llpyT n := ha ▸ hj2
  simp only [bitsOfField, List.getElem_map, List.getElem_range, dite_eq_left hjt]
  rw [hcoeff ⟨j, hjt⟩, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj2,
    Option.getD_some, z2ToBit_bitToZ2]

theorem fieldOfBits_gf2Zero (n : ℕ) : fieldOfBits n (gf2Zero (llpyT n)) = 0 := by
  have hz : polyOfBits (gf2Zero (llpyT n)) = 0 := by
    ext j; rw [coeff_polyOfBits, Polynomial.coeff_zero]
    by_cases hj : j < llpyT n
    · simp [gf2Zero, List.getD_eq_getElem?_getD, hj, bitToZ2]
    · rw [gf2Zero, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by rw [List.length_replicate]; omega)]
      rfl
  simp [fieldOfBits, hz]

theorem fieldOfBits_gf2One (n : ℕ) : fieldOfBits n (gf2One (llpyT n)) = 1 := by
  have ht := eight_le_llpyT n
  have h1 : polyOfBits (gf2One (llpyT n)) = 1 := by
    ext j; rw [coeff_polyOfBits, Polynomial.coeff_one]
    cases j with
    | zero => simp [gf2One, List.getD_eq_getElem?_getD, bitToZ2]
    | succ k =>
      simp only [gf2One, List.getD_eq_getElem?_getD, List.getElem?_cons_succ, Nat.succ_ne_zero,
        ↓reduceIte]
      by_cases hk : k < llpyT n - 1
      · simp [hk, bitToZ2]
      · rw [List.getElem?_eq_none (by rw [List.length_replicate]; omega)]
        rfl
  simp [fieldOfBits, h1]

theorem fieldOfBits_gf2Add (n : ℕ) {a b : List Bool} (ha : a.length = llpyT n)
    (hb : b.length = llpyT n) :
    fieldOfBits n (gf2Add a b) = fieldOfBits n a + fieldOfBits n b := by
  simp [fieldOfBits, polyOfBits_gf2Add (ha.trans hb.symm)]

theorem fieldOfBits_gf2Mod (n : ℕ) (a : List Bool) :
    fieldOfBits n (gf2Mod (llpyIrredBits n) a) = fieldOfBits n a := by
  have ht : 0 < (llpyIrredBits n).length := by
    rw [length_llpyIrredBits]; have := eight_le_llpyT n; omega
  have hdvd : llpyIrredPoly n ∣ polyOfBits (gf2Mod (llpyIrredBits n) a) - polyOfBits a :=
    polyOfBits_gf2Mod_dvd ht a
  have hsub : AdjoinRoot.mk (llpyIrredPoly n)
      (polyOfBits (gf2Mod (llpyIrredBits n) a) - polyOfBits a) = 0 :=
    AdjoinRoot.mk_eq_zero.mpr hdvd
  rw [map_sub, sub_eq_zero] at hsub
  exact hsub

theorem fieldOfBits_gf2FieldMul (n : ℕ) (a b : List Bool) :
    fieldOfBits n (gf2FieldMul (llpyIrredBits n) a b) = fieldOfBits n a * fieldOfBits n b := by
  rw [gf2FieldMul, fieldOfBits_gf2Mod, fieldOfBits, polyOfBits_gf2MulRaw, map_mul]
  rfl

theorem fieldOfBits_gf2FieldPow (n : ℕ) (a : List Bool) (e : ℕ) :
    fieldOfBits n (gf2FieldPow (llpyIrredBits n) a e) = (fieldOfBits n a) ^ e := by
  have hfold : ∀ (l : List Bool) (init : List Bool),
      fieldOfBits n (l.foldl (fun acc bit =>
        let sq := gf2FieldMul (llpyIrredBits n) acc acc
        if bit then gf2FieldMul (llpyIrredBits n) sq a else sq) init) =
      (fieldOfBits n init) ^ (2 ^ l.length) * (fieldOfBits n a) ^ ofBits l.reverse := by
    intro l
    induction l with
    | nil => intro init; simp [ofBits]
    | cons b l ih =>
      intro init
      simp only [List.foldl_cons, List.length_cons, List.reverse_cons]
      rw [ih]
      have hof : ofBits (l.reverse ++ [b]) = ofBits l.reverse + b.toNat * 2 ^ l.length := by
        rw [ofBits_append, List.length_reverse]
        cases b <;> simp [ofBits, Nat.bit]
      rw [hof, pow_add]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, fieldOfBits_gf2FieldMul, Bool.toNat_false,
          zero_mul]
        rw [add_zero, ← sq, ← pow_mul, pow_one, mul_comm 2 (2 ^ l.length)]
      · simp only [↓reduceIte, fieldOfBits_gf2FieldMul, Bool.toNat_true, one_mul]
        rw [mul_pow, ← sq, ← pow_mul, pow_succ', mul_comm 2 (2 ^ l.length)]
        ring
  unfold gf2FieldPow
  rw [hfold, length_llpyIrredBits, fieldOfBits_gf2One, one_pow, one_mul, List.reverse_reverse,
    ofBits_bits]

/-- Test whether `a` (length `t`) has multiplicative order `q - 1` in `llpyField n`. -/
@[expose] def gf2IsPrimitive (p a : List Bool) (q : ℕ) : Bool :=
  let t := p.length
  let z := gf2Zero t
  let one := gf2One t
  !(a == z) &&
    ((List.range (q - 2)).foldl
      (fun (st : Bool × List Bool) _ =>
        let ok := st.1 && !(st.2 == one)
        (ok, gf2FieldMul p st.2 a))
      (true, a)).1

/-- Lexicographically first primitive element of `llpyField n` (length `llpyT n`). -/
@[expose] def llpyGenBits (n : ℕ) : List Bool :=
  let t := llpyT n
  let q := llpyQ n
  let p := llpyIrredBits n
  match (List.range q).find? (fun idx => gf2IsPrimitive p (bitsOfNat t idx) q) with
  | some idx => bitsOfNat t idx
  | none => gf2One t

theorem llpyGenBits_eq (n : ℕ) :
    llpyGenBits n =
      match (List.range (llpyQ n)).find?
        (fun idx => gf2IsPrimitive (llpyIrredBits n) (bitsOfNat (llpyT n) idx) (llpyQ n)) with
      | some idx => bitsOfNat (llpyT n) idx
      | none => gf2One (llpyT n) := rfl

/-- The explicit primitive element `γ_n ∈ llpyField n` of order `llpyQ n - 1`. -/
noncomputable def llpyGen (n : ℕ) : llpyField n :=
  fieldOfBits n (llpyGenBits n)

theorem llpyGen_eq (n : ℕ) : llpyGen n = fieldOfBits n (llpyGenBits n) := by rfl

theorem length_llpyGenBits (n : ℕ) : (llpyGenBits n).length = llpyT n := by
  have ht := eight_le_llpyT n
  unfold llpyGenBits; dsimp only
  cases (List.range (llpyQ n)).find? _ with
  | none => simp [gf2One]; omega
  | some idx => exact length_bitsOfNat _ _

theorem gf2IsPrimitive_iff (n : ℕ) {a : List Bool} (ha : a.length = llpyT n) :
    gf2IsPrimitive (llpyIrredBits n) a (llpyQ n) = true ↔
      orderOf (fieldOfBits n a) = llpyQ n - 1 := by
  have ht := eight_le_llpyT n
  have hq_ge : 16 ≤ llpyQ n := by
    have h1 := (llpyQ_bounds n).1
    have h2 : 1 ≤ (n + 3) ^ 2 := Nat.one_le_pow 2 (n + 3) (by omega)
    nlinarith
  have hp_len := length_llpyIrredBits n
  have hstep_fold : ∀ (m : ℕ) (ok : Bool) (cur : List Bool),
      cur.length = llpyT n →
      ((List.range m).foldl (fun (st : Bool × List Bool) _ =>
        (st.1 && !(st.2 == gf2One (llpyT n)), gf2FieldMul (llpyIrredBits n) st.2 a))
        (ok, cur)).1 =
      (ok && (List.range m).all fun k =>
        decide (fieldOfBits n cur * (fieldOfBits n a) ^ k ≠ 1)) := by
    intro m
    induction m with
    | zero => intro ok cur _; simp
    | succ m ih =>
      intro ok cur hcur
      rw [List.range_succ_eq_map, List.foldl_cons, List.all_cons]
      have hcur_eq : (cur == gf2One (llpyT n)) = decide (fieldOfBits n cur = 1) := by
        rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
        constructor
        · intro h; rw [h, fieldOfBits_gf2One]
        · intro h
          have h1 := bitsOfField_fieldOfBits n hcur
          have h2 := bitsOfField_fieldOfBits n (a := gf2One (llpyT n)) (by simp [gf2One]; omega)
          rw [h, ← fieldOfBits_gf2One n] at h1
          exact h1.symm.trans h2
      have hmul_len : (gf2FieldMul (llpyIrredBits n) cur a).length = llpyT n := by
        rw [gf2FieldMul, length_gf2Mod (by omega), hp_len]
      dsimp only
      rw [List.foldl_map, ih _ _ hmul_len, fieldOfBits_gf2FieldMul, List.all_map]
      have hnot : (!(decide (fieldOfBits n cur = 1))) = decide (fieldOfBits n cur ≠ 1) := by
        by_cases h : fieldOfBits n cur = 1 <;> simp [h]
      simp only [hcur_eq, hnot, pow_zero, mul_one, Bool.and_assoc, Function.comp_def]
      apply congrArg (fun b => ok && (decide (fieldOfBits n cur ≠ 1) && b))
      apply congrArg (List.all (List.range m))
      funext k
      rw [pow_succ', mul_assoc]
  have ha0_eq : (a == gf2Zero (llpyT n)) = decide (fieldOfBits n a = 0) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    constructor
    · intro h; rw [h, fieldOfBits_gf2Zero]
    · intro h
      have h1 := bitsOfField_fieldOfBits n ha
      have h2 := bitsOfField_fieldOfBits n (a := gf2Zero (llpyT n)) (by simp [gf2Zero])
      rw [h, ← fieldOfBits_gf2Zero n] at h1
      exact h1.symm.trans h2
  have hprim : gf2IsPrimitive (llpyIrredBits n) a (llpyQ n) = true ↔
      fieldOfBits n a ≠ 0 ∧ ∀ k < llpyQ n - 2, (fieldOfBits n a) ^ (k + 1) ≠ 1 := by
    unfold gf2IsPrimitive
    dsimp only
    rw [hp_len, hstep_fold _ true a ha]
    simp only [ha0_eq, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      List.all_eq_true, List.mem_range, decide_eq_true_eq]
    refine and_congr_right fun _ => forall₂_congr fun k _ => ?_
    rw [pow_succ']
  rw [hprim]
  set x := fieldOfBits n a
  constructor
  · rintro ⟨hx0, hpow⟩
    let u : (llpyField n)ˣ := Units.mk0 x hx0
    have hux : (u : llpyField n) = x := rfl
    have hu_card : Fintype.card (llpyField n)ˣ = llpyQ n - 1 := by
      rw [Fintype.card_units, card_llpyField]
    have hdvd : orderOf x ∣ llpyQ n - 1 := by
      rw [← hu_card, ← hux, orderOf_units]
      exact orderOf_dvd_card
    have hpos : 0 < orderOf x := by
      have : 0 < orderOf u := orderOf_pos u
      rwa [← hux, orderOf_units]
    have hle : orderOf x ≤ llpyQ n - 1 := Nat.le_of_dvd (by omega) hdvd
    by_contra hne
    have hlt : orderOf x < llpyQ n - 1 := by omega
    exact hpow (orderOf x -
      1) (by omega) (by rw [Nat.sub_add_cancel hpos]; exact pow_orderOf_eq_one x)
  · intro hord
    have hx0 : x ≠ 0 := by intro h0; rw [h0, orderOf_zero] at hord; omega
    refine ⟨hx0, fun k hk h1 => ?_⟩
    have hdvd := orderOf_dvd_of_pow_eq_one h1
    have hle := Nat.le_of_dvd (Nat.succ_pos k) hdvd
    omega

theorem orderOf_llpyGen (n : ℕ) : orderOf (llpyGen n) = llpyQ n - 1 := by
  have hex : ∃ idx < llpyQ n, gf2IsPrimitive (llpyIrredBits n) (bitsOfNat (llpyT n) idx) (llpyQ n) =
    true := by
    obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := (llpyField n)ˣ)
    have hu_ord : orderOf (u : llpyField n) = llpyQ n - 1 := by
      rw [orderOf_units, orderOf_eq_card_of_forall_mem_zpowers hu, Nat.card_eq_fintype_card,
        Fintype.card_units, card_llpyField]
    let r := bitsOfField n (u : llpyField n)
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := exists_bitsOfNat_eq r
    rw [length_bitsOfField] at hidx_lt hidx_eq
    refine ⟨idx, hidx_lt, ?_⟩
    rw [hidx_eq, gf2IsPrimitive_iff n (length_bitsOfField n _), fieldOfBits_bitsOfField]
    exact hu_ord
  obtain ⟨idx, hidx_lt, hidx_p⟩ := hex
  have hsome : ∃ i, (List.range (llpyQ n)).find?
      (fun k => gf2IsPrimitive (llpyIrredBits n) (bitsOfNat (llpyT n) k) (llpyQ n)) = some i := by
    cases h : (List.range (llpyQ n)).find?
        (fun k => gf2IsPrimitive (llpyIrredBits n) (bitsOfNat (llpyT n) k) (llpyQ n)) with
    | some i => exact ⟨i, rfl⟩
    | none => exact absurd hidx_p (List.find?_eq_none.mp h idx (List.mem_range.mpr hidx_lt))
  obtain ⟨i, hi⟩ := hsome
  have hpi := List.find?_some hi
  unfold llpyGen llpyGenBits
  dsimp only
  rw [hi]
  exact (gf2IsPrimitive_iff n (length_bitsOfNat _ _)).mp hpi

theorem injective_llpyGen_pow (n : ℕ) :
    Function.Injective fun t : Fin (llpyM n * n) => (llpyGen n) ^ (t : ℕ) := by
  have hγ0 : llpyGen n ≠ 0 := by
    intro h0
    have hord := orderOf_llpyGen n
    rw [h0, orderOf_zero] at hord
    have hq := (llpyQ_bounds n).1
    have hsq : 1 ≤ (n + 3) ^ 2 := Nat.one_le_pow 2 (n + 3) (by omega)
    omega
  refine InformationTheory.injective_pow_fin_of_le_orderOf hγ0 ?_
  rw [orderOf_llpyGen]
  exact (llpyM_mul_n_lt_llpyQ_sub_one n).le

/-! ### 4. Trace-Dual Basis and Exact Binary Euclidean Duality -/

/-- Trace-dual basis `b*` of `llpyField n` over `ZMod 2` dual to `llpyPowerBasis n`. -/
noncomputable def llpyDualBasis (n : ℕ) : Module.Basis (Fin (llpyT n)) (ZMod 2) (llpyField n) :=
  (Algebra.traceForm (ZMod 2) (llpyField n)).dualBasis
    (traceForm_nondegenerate (ZMod 2) (llpyField n)) (llpyPowerBasis n)

theorem llpyDualBasis_repr_apply (n : ℕ) (y : llpyField n) (r : Fin (llpyT n)) :
    (llpyDualBasis n).repr y r = Algebra.trace (ZMod 2) (llpyField n) (y * llpyPowerBasis n r) := by
  exact LinearMap.BilinForm.dualBasis_repr_apply
    (traceForm_nondegenerate (ZMod 2) (llpyField n)) (llpyPowerBasis n) y r

theorem sum_power_mul_dual_eq_trace (n : ℕ) (x y : llpyField n) :
    ∑ a : Fin (llpyT n), (llpyPowerBasis n).repr x a * (llpyDualBasis n).repr y a =
      Algebra.trace (ZMod 2) (llpyField n) (x * y) := by
  have hx := ((llpyPowerBasis n).sum_repr x).symm
  conv_rhs => rw [hx, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [smul_mul_assoc, map_smul, smul_eq_mul, mul_comm (llpyPowerBasis n a) y]
  congr 1
  exact LinearMap.BilinForm.dualBasis_repr_apply
    (traceForm_nondegenerate (ZMod 2) (llpyField n)) (llpyPowerBasis n) y a

/-- Flattening index `Fin n × Fin (llpyM n) × Fin (llpyT n) ≃ Fin (llpyWordBits n)`. -/
def wordBitEquiv (n : ℕ) :
    Fin n × Fin (llpyM n) × Fin (llpyT n) ≃ Fin (llpyWordBits n) where
  toFun p := ⟨((p.1 : ℕ) * llpyM n + (p.2.1 : ℕ)) * llpyT n + (p.2.2 : ℕ), by
    have h1 : (p.1 : ℕ) * llpyM n + (p.2.1 : ℕ) < n * llpyM n := by
      have hi : (p.1 : ℕ) + 1 ≤ n := p.1.2
      nlinarith [p.2.1.2]
    have ht := p.2.2.2
    unfold llpyWordBits llpyBlockBits
    nlinarith⟩
  invFun k :=
    have ht : 0 < llpyT n := by have := eight_le_llpyT n; omega
    have hm : 0 < llpyM n := by have := llpyM_ge n; omega
    let q := (k : ℕ) / llpyT n
    have hq : q < n * llpyM n := by
      have hk : (k : ℕ) < n * (llpyM n * llpyT n) := k.2
      exact Nat.div_lt_of_lt_mul (by nlinarith : (k : ℕ) < llpyT n * (n * llpyM n))
    (⟨q / llpyM n, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩,
      ⟨q % llpyM n, Nat.mod_lt q hm⟩,
      ⟨(k : ℕ) % llpyT n, Nat.mod_lt (k : ℕ) ht⟩)
  left_inv p := by
    rcases p with ⟨i, j, a⟩
    have ht : 0 < llpyT n := by have := eight_le_llpyT n; omega
    have hm : 0 < llpyM n := by have := llpyM_ge n; omega
    have hq : (((i : ℕ) * llpyM n + (j : ℕ)) * llpyT n + (a : ℕ)) / llpyT n =
        (i : ℕ) * llpyM n + (j : ℕ) := by
      rw [add_comm, Nat.add_mul_div_right _ _ ht, Nat.div_eq_of_lt a.2, zero_add]
    ext
    · dsimp only; rw [hq, add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt j.2, zero_add]
    · dsimp only; rw [hq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.2]
    · dsimp only; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt a.2]
  right_inv k := by
    have ht : 0 < llpyT n := by have := eight_le_llpyT n; omega
    have hm : 0 < llpyM n := by have := llpyM_ge n; omega
    ext; dsimp only
    rw [mul_comm ((k : ℕ) / llpyT n / llpyM n), Nat.div_add_mod,
      mul_comm ((k : ℕ) / llpyT n), Nat.div_add_mod]

theorem wordBitEquiv_val (n : ℕ) (i : Fin n) (j : Fin (llpyM n)) (a : Fin (llpyT n)) :
    (wordBitEquiv n (i, j, a) : ℕ) = ((i : ℕ) * llpyM n + (j : ℕ)) * llpyT n + (a : ℕ) := by rfl

/-- `ZMod 2`-linear isomorphism expanding `Fin n → Fin (llpyM n) → llpyField n` in basis `B`. -/
noncomputable def bitExpand (n : ℕ) (B : Module.Basis (Fin (llpyT n)) (ZMod 2) (llpyField n)) :
    (Fin n → Fin (llpyM n) → llpyField n) ≃ₗ[ZMod 2] (Fin (llpyWordBits n) → ZMod 2) where
  toFun x k :=
    let p := (wordBitEquiv n).symm k
    B.repr (x p.1 p.2.1) p.2.2
  invFun v i j := ∑ a : Fin (llpyT n), v (wordBitEquiv n (i, j, a)) • B a
  left_inv x := by
    ext i j
    simp only [Equiv.symm_apply_apply]
    exact B.sum_repr (x i j)
  right_inv v := by
    ext k
    obtain ⟨⟨i, j, a⟩, rfl⟩ := (wordBitEquiv n).surjective k
    simp only [Equiv.symm_apply_apply, map_sum]
    have happ : (∑ b : Fin (llpyT n), B.repr (v (wordBitEquiv n (i, j, b)) • B b)) a =
        ∑ b : Fin (llpyT n), (B.repr (v (wordBitEquiv n (i, j, b)) • B b)) a :=
      map_sum (Finsupp.applyAddHom a) _ _
    rw [happ]
    simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply,
      smul_eq_mul]
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba; simp [hba]
    · intro ha; exact absurd (Finset.mem_univ _) ha
  map_add' x y := by ext k; simp
  map_smul' c x := by ext k; simp

theorem bitExpand_apply (n : ℕ) (B : Module.Basis (Fin (llpyT n)) (ZMod 2) (llpyField n))
    (x : Fin n → Fin (llpyM n) → llpyField n) (i : Fin n) (j : Fin (llpyM n))
    (a : Fin (llpyT n)) :
    bitExpand n B x (wordBitEquiv n (i, j, a)) = B.repr (x i j) a := by
  simp only [bitExpand, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    Equiv.symm_apply_apply]

/-- The primal Section 5 binary linear code `C_n ≤ (Fin (llpyWordBits n) → ZMod 2)` obtained from
`frsCode (llpyGen n) (llpyM n) n (llpyK n)` in the power basis `llpyPowerBasis n`. -/
noncomputable def primalBitCode (n : ℕ) : Submodule (ZMod 2) (Fin (llpyWordBits n) → ZMod 2) :=
  ((InformationTheory.frsCode (llpyGen n) (llpyM n) n (llpyK n)).restrictScalars (ZMod 2)).map
    (bitExpand n (llpyPowerBasis n)).toLinearMap

theorem mem_primalBitCode {n : ℕ} {v : Fin (llpyWordBits n) → ZMod 2} :
    v ∈ primalBitCode n ↔
      ∃ x ∈ InformationTheory.frsCode (llpyGen n) (llpyM n) n (llpyK n),
        bitExpand n (llpyPowerBasis n) x = v := by
  exact Submodule.mem_map

/-- The dual Section 5 binary linear code `C_n^⊥ ≤ (Fin (llpyWordBits n) → ZMod 2)` obtained from
`frsDualCode (llpyGen n) (llpyM n) n (llpyK n)` in the trace-dual basis `llpyDualBasis n`. -/
noncomputable def dualBitCode (n : ℕ) : Submodule (ZMod 2) (Fin (llpyWordBits n) → ZMod 2) :=
  ((FoldedRS.frsDualCode (llpyGen n) (llpyM n) n (llpyK n)).restrictScalars (ZMod 2)).map
    (bitExpand n (llpyDualBasis n)).toLinearMap

theorem mem_dualBitCode {n : ℕ} {v : Fin (llpyWordBits n) → ZMod 2} :
    v ∈ dualBitCode n ↔
      ∃ y ∈ FoldedRS.frsDualCode (llpyGen n) (llpyM n) n (llpyK n),
        bitExpand n (llpyDualBasis n) y = v := by
  exact Submodule.mem_map

theorem dotProduct_bitExpand_power_dual (n : ℕ) (x y : Fin n → Fin (llpyM n) → llpyField n) :
    bitExpand n (llpyPowerBasis n) x ⬝ᵥ bitExpand n (llpyDualBasis n) y =
      Algebra.trace (ZMod 2) (llpyField n) (FoldedRS.frsInner x y) := by
  rw [FoldedRS.frsInner_eq]
  unfold dotProduct bitExpand
  simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← Equiv.sum_comp (wordBitEquiv n), Fintype.sum_prod_type, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Equiv.symm_apply_apply]
  exact sum_power_mul_dual_eq_trace n (x i j) (y i j)

theorem finrank_primalBitCode {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank (ZMod 2) (primalBitCode n) = llpyK n * llpyT n := by
  have hK := (llpyK_bounds hn).2.1.le
  have hinj := injective_llpyGen_pow n
  have hF_dim : Module.finrank (ZMod 2) (llpyField n) = llpyT n := by
    rw [Module.finrank_eq_card_basis (llpyPowerBasis n), Fintype.card_fin]
  have hmap : Module.finrank (ZMod 2) (primalBitCode n) =
      Module.finrank (ZMod 2)
        ((InformationTheory.frsCode (llpyGen n) (llpyM n) n (llpyK n)).restrictScalars (ZMod 2)) :=
    (Submodule.equivMapOfInjective (bitExpand n (llpyPowerBasis n)).toLinearMap
      (bitExpand n (llpyPowerBasis n)).injective _).symm.finrank_eq
  rw [hmap]
  have hmul := Module.finrank_mul_finrank (ZMod 2) (llpyField n)
    (InformationTheory.frsCode (llpyGen n) (llpyM n) n (llpyK n))
  rw [hF_dim, InformationTheory.finrank_frsCode hinj hK, mul_comm] at hmul
  exact hmul.symm

theorem finrank_dualBitCode {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank (ZMod 2) (dualBitCode n) = llpyDualK n * llpyT n := by
  have hK := (llpyK_bounds hn).2.1.le
  have hinj := injective_llpyGen_pow n
  have hF_dim : Module.finrank (ZMod 2) (llpyField n) = llpyT n := by
    rw [Module.finrank_eq_card_basis (llpyPowerBasis n), Fintype.card_fin]
  have hmap : Module.finrank (ZMod 2) (dualBitCode n) =
      Module.finrank (ZMod 2)
        ((FoldedRS.frsDualCode (llpyGen n) (llpyM n) n (llpyK n)).restrictScalars (ZMod 2)) :=
    (Submodule.equivMapOfInjective (bitExpand n (llpyDualBasis n)).toLinearMap
      (bitExpand n (llpyDualBasis n)).injective _).symm.finrank_eq
  rw [hmap]
  have hmul := Module.finrank_mul_finrank (ZMod 2) (llpyField n)
    (FoldedRS.frsDualCode (llpyGen n) (llpyM n) n (llpyK n))
  rw [hF_dim, FoldedRS.finrank_frsDualCode hinj hK, mul_comm] at hmul
  exact hmul.symm

/-- **Exact binary Euclidean duality**: `dualBitCode n` equals the Euclidean dual of
`primalBitCode n`. -/
theorem dualBitCode_eq_euclideanDual {n : ℕ} (hn : 1 ≤ n) :
    dualBitCode n = Submodule.euclideanDual (primalBitCode n) := by
  have hle : dualBitCode n ≤ Submodule.euclideanDual (primalBitCode n) := by
    rintro v ⟨y, hy, rfl⟩
    rw [Submodule.mem_euclideanDual]
    rintro u ⟨x, hx, rfl⟩
    change bitExpand n (llpyPowerBasis n) x ⬝ᵥ bitExpand n (llpyDualBasis n) y = 0
    rw [dotProduct_bitExpand_power_dual, (FoldedRS.mem_frsDualCode.mp hy) x hx, map_zero]
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  have hdim_dual := Submodule.finrank_add_finrank_euclideanDual (primalBitCode n)
  rw [Fintype.card_fin, finrank_primalBitCode hn] at hdim_dual
  rw [finrank_dualBitCode hn]
  have hK := (llpyK_bounds hn).2.1.le
  have hcomm : llpyWordBits n = llpyM n * n * llpyT n := by
    unfold llpyWordBits llpyBlockBits; ring
  have hsub : llpyDualK n * llpyT n + llpyK n * llpyT n = llpyWordBits n := by
    rw [hcomm, ← add_mul, show llpyDualK n + llpyK n = llpyM n * n from Nat.sub_add_cancel hK]
  omega

/-! ### 5. Computable Trace and Polynomial-Time Certificates -/

/-- Computable trace `Tr_{𝔽_{2^t}/𝔽_2}(z)` for power-basis bit-list `z` of length `p.length`. -/
@[expose] def gf2TraceBit (p z : List Bool) : Bool :=
  let t := p.length
  (List.range t).foldl
    (fun acc r => xor acc ((gf2FieldMul p z (gf2Monomial t r)).getD r false)) false

/-- Convert power-basis bits of `y` to trace-dual-basis bits `(bDual.repr y)_a = Tr(y * α^a)`. -/
@[expose] def gf2PowerToDualBits (p y : List Bool) : List Bool :=
  let t := p.length
  (List.range t).map fun a => gf2TraceBit p (gf2FieldMul p y (gf2Monomial t a))

theorem gf2PowerToDualBits_eq (p y : List Bool) :
    gf2PowerToDualBits p y =
      (List.range p.length).map fun a => gf2TraceBit p (gf2FieldMul p y (gf2Monomial p.length a)) :=
  rfl

theorem bitToZ2_gf2TraceBit (n : ℕ) (z : List Bool) :
    bitToZ2 (gf2TraceBit (llpyIrredBits n) z) =
      Algebra.trace (ZMod 2) (llpyField n) (fieldOfBits n z) := by
  rw [Algebra.trace_eq_matrix_trace (llpyPowerBasis n), Matrix.trace]
  unfold gf2TraceBit
  rw [length_llpyIrredBits]
  have hfold : ∀ (m : ℕ) (f : ℕ → Bool),
      bitToZ2 ((List.range m).foldl (fun acc r => xor acc (f r)) false) =
        ∑ r ∈ Finset.range m, bitToZ2 (f r) := by
    intro m f
    induction m with
    | zero => simp [bitToZ2]
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        bitToZ2_xor, ih, Finset.sum_range_succ]
  rw [hfold, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.diag_apply, Algebra.leftMulMatrix_apply]
  have hmon : fieldOfBits n (gf2Monomial (llpyT n) r.1) = llpyPowerBasis n r := by
    have hp : polyOfBits (gf2Monomial (llpyT n) r.1) = Polynomial.X ^ (r : ℕ) := by
      ext j; rw [coeff_polyOfBits, Polynomial.coeff_X_pow]
      by_cases hj : j < llpyT n
      · simp [gf2Monomial, List.getD_eq_getElem?_getD, hj, bitToZ2]
      · have hne : j ≠ (r : ℕ) := by omega
        rw [List.getD_eq_getElem?_getD, gf2Monomial, List.getElem?_map,
          List.getElem?_eq_none (by rw [List.length_range]; omega)]
        simp [hne, bitToZ2]
    rw [fieldOfBits, hp, map_pow, AdjoinRoot.mk_X, llpyPowerBasis_apply]
  have hmul_len : (gf2FieldMul (llpyIrredBits n) z (gf2Monomial (llpyT n) r.1)).length =
    llpyT n := by
    rw [gf2FieldMul, length_gf2Mod (by rw [length_llpyIrredBits]; have := eight_le_llpyT n; omega),
      length_llpyIrredBits]
  have hbits := bitsOfField_fieldOfBits n hmul_len
  rw [fieldOfBits_gf2FieldMul, hmon] at hbits
  have hget := congrArg (fun l => l.getD r.1 false) hbits
  simp only [bitsOfField, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range r.2, Option.map_some, Option.getD_some, dite_eq_left r.2,
    Fin.eta] at hget
  rw [List.getD_eq_getElem?_getD, ← hget, bitToZ2_z2ToBit, LinearMap.toMatrix_apply]
  rfl

theorem gf2PowerToDualBits_spec (n : ℕ) (y : List Bool) (a : Fin (llpyT n)) :
    bitToZ2 ((gf2PowerToDualBits (llpyIrredBits n) y).getD a.1 false) =
      (llpyDualBasis n).repr (fieldOfBits n y) a := by
  simp only [gf2PowerToDualBits, length_llpyIrredBits, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_range a.2, Option.map_some, Option.getD_some]
  rw [bitToZ2_gf2TraceBit, fieldOfBits_gf2FieldMul]
  have hmon : fieldOfBits n (gf2Monomial (llpyT n) a.1) = llpyPowerBasis n a := by
    have hp : polyOfBits (gf2Monomial (llpyT n) a.1) = Polynomial.X ^ (a : ℕ) := by
      ext j; rw [coeff_polyOfBits, Polynomial.coeff_X_pow]
      by_cases hj : j < llpyT n
      · simp [gf2Monomial, List.getD_eq_getElem?_getD, hj, bitToZ2]
      · have hne : j ≠ (a : ℕ) := by omega
        rw [List.getD_eq_getElem?_getD, gf2Monomial, List.getElem?_map,
          List.getElem?_eq_none (by rw [List.length_range]; omega)]
        simp [hne, bitToZ2]
    rw [fieldOfBits, hp, map_pow, AdjoinRoot.mk_X, llpyPowerBasis_apply]
  rw [hmon]
  exact (LinearMap.BilinForm.dualBasis_repr_apply
    (traceForm_nondegenerate (ZMod 2) (llpyField n)) (llpyPowerBasis n)
    (fieldOfBits n y) a).symm

/-- Field inversion in `𝔽_{2^t}` via Fermat's little theorem `a ↦ a ^ (2 ^ t - 2)`. -/
@[expose] def gf2FieldInv (p a : List Bool) : List Bool :=
  gf2FieldPow p a (2 ^ p.length - 2)

theorem fieldOfBits_gf2FieldInv (n : ℕ) (a : List Bool) :
    fieldOfBits n (gf2FieldInv (llpyIrredBits n) a) = (fieldOfBits n a)⁻¹ := by
  rw [gf2FieldInv, fieldOfBits_gf2FieldPow, length_llpyIrredBits]
  have hq : 2 ^ llpyT n = Fintype.card (llpyField n) := (card_llpyField n).symm
  have hq_ge : 16 ≤ 2 ^ llpyT n := by
    change 16 ≤ llpyQ n
    have h1 := (llpyQ_bounds n).1
    have h2 : 1 ≤ (n + 3) ^ 2 := Nat.one_le_pow 2 (n + 3) (by omega)
    nlinarith
  set x := fieldOfBits n a
  by_cases hx : x = 0
  · rw [hx, zero_pow (by omega), inv_zero]
  · have hcard : x ^ (2 ^ llpyT n - 1) = 1 := by
      rw [hq]; exact FiniteField.pow_card_sub_one_eq_one x hx
    have hmul : x * x ^ (2 ^ llpyT n - 2) = 1 := by
      rw [← pow_succ', show 2 ^ llpyT n - 2 + 1 = 2 ^ llpyT n - 1 by omega, hcard]
    exact eq_inv_of_mul_eq_one_right hmul

end LLPY

end Papers.arxiv_2504_19470
