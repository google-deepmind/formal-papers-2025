module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parker Kuklinski, Benjamin Rempfer, Kevin
   Obenland, Justin Elenewski, "A simpler Gaussian state-preparation", arXiv:2508.03987,
   https://arxiv.org/abs/2508.03987. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Gaussian and Polynomial-Phase State Preparation

Core binary-encoding definitions, single- and multi-qubit quantum rotation gates, state-preparation
framework, and target quantum states from Parker Kuklinski, Benjamin Rempfer, Kevin Obenland, and
Justin Elenewski, *"A simpler Gaussian state-preparation"* (`arXiv:2508.03987`).

## Main definitions

* `Papers.arxiv_2508_03987.natOfBits` and `Papers.arxiv_2508_03987.bitsOfNat`:
  bijection between bit strings `Fin n → Bool` and `{0, ..., 2^n - 1}` (Equation 5).
* `Papers.arxiv_2508_03987.ryGate`, `Papers.arxiv_2508_03987.aGateReal`,
  `Papers.arxiv_2508_03987.aGate`, `Papers.arxiv_2508_03987.bGate`,
  `Papers.arxiv_2508_03987.zGate`: single-qubit rotation gates (Equations 2–4).
* `Papers.arxiv_2508_03987.cbGate`, `Papers.arxiv_2508_03987.doublyControlled`,
  `Papers.arxiv_2508_03987.openCnot`, `Papers.arxiv_2508_03987.multiControlledPhase`:
  controlled and multi-controlled quantum gates (Equation 12 and Section 3).
* `Papers.arxiv_2508_03987.IsStatePreparation`: state-preparation circuit specification with
  clean ancilla, persistent ancilla, subnormalization factor, and orthogonal garbage state
  (Equation 1).
* `Papers.arxiv_2508_03987.polyPhaseState`, `Papers.arxiv_2508_03987.expState`,
  `Papers.arxiv_2508_03987.halfGaussianState`, `Papers.arxiv_2508_03987.gaussianState`:
  normalized target quantum states (Equations 8, 10, 13).

## Source correspondence (`arXiv:2508.03987`, `main.tex`)

* Section 2.1 (`main.tex:69-82`, Equation 1): `IsStatePreparation` and
  `isStatePreparation_of_postselect`.
* Section 2.2 (`main.tex:85-114`, Equations 2–4): `ryGate`, `aGateReal`, `aGate`, `bGate`, `zGate`.
* Section 3.1 (`main.tex:130-150`, Equations 5–7): `natOfBits`, `natOfBits_sq`, `rpow_natOfBits`,
  `pow_natOfBits_sq`, `natOfBits_pow_eq_sum`.
* Section 3.2–3.4 (`main.tex:153-239`, Equations 8, 10, 12, 13): target states and `cbGate`.
-/

public section

namespace Papers.arxiv_2508_03987

open Cslib.Quantum Finset

/-! ### Binary Representation and Polynomial Expansions (Section 3.1, Equations 5–7) -/

/-- The natural-number value `0` or `1` of a Boolean bit. -/
def bitNat (b : Bool) : ℕ :=
  if b then 1 else 0

@[simp]
theorem bitNat_false : bitNat false = 0 := by rfl

@[simp]
theorem bitNat_true : bitNat true = 1 := by rfl

@[simp]
theorem bitNat_sq (b : Bool) : bitNat b ^ 2 = bitNat b := by
  cases b <;> rfl

@[simp]
theorem bitNat_mul_self (b : Bool) : bitNat b * bitNat b = bitNat b := by
  cases b <;> rfl

theorem bitNat_pow {b : Bool} {k : ℕ} (hk : 1 ≤ k) : bitNat b ^ k = bitNat b := by
  cases b
  · simp [bitNat, zero_pow (by omega : k ≠ 0)]
  · simp [bitNat]

theorem bitNat_le_one (b : Bool) : bitNat b ≤ 1 := by
  cases b <;> decide

/-- The integer value `x_{n-1} ... x_0 = ∑_{j=0}^{n-1} 2^j x_j` represented by an `n`-bit string
`x : Fin n → Bool` (Equation 5, `main.tex:136`). -/
def natOfBits {n : ℕ} (x : Fin n → Bool) : ℕ :=
  ∑ j : Fin n, 2 ^ (j : ℕ) * bitNat (x j)

/-- The `n`-bit binary representation of a natural number `m` (`j`-th bit is `(m / 2^j) % 2 = 1`).
-/
def bitsOfNat (n m : ℕ) : Fin n → Bool :=
  fun j ↦ m.testBit j.1

theorem natOfBits_zero (x : Fin 0 → Bool) : natOfBits x = 0 := by
  simp [natOfBits]

theorem natOfBits_all_false (n : ℕ) : natOfBits (fun _ : Fin n ↦ false) = 0 := by
  simp [natOfBits]

theorem natOfBits_all_true (n : ℕ) : natOfBits (fun _ : Fin n ↦ true) = 2 ^ n - 1 := by
  induction n with
  | zero => simp [natOfBits]
  | succ n ih =>
    rw [natOfBits, Fin.sum_univ_castSucc]
    have hprev : ∑ i : Fin n, 2 ^ (i.castSucc : ℕ) * bitNat true = 2 ^ n - 1 := by
      simpa [natOfBits] using ih
    rw [hprev]
    have hpow : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    simp only [Fin.val_last, bitNat_true, mul_one, pow_succ]
    omega

theorem natOfBits_succ {n : ℕ} (x : Fin (n + 1) → Bool) :
    natOfBits x = natOfBits (Fin.init x) + 2 ^ n * bitNat (x (Fin.last n)) := by
  rw [natOfBits, Fin.sum_univ_castSucc]
  rfl

theorem natOfBits_lt {n : ℕ} (x : Fin n → Bool) : natOfBits x < 2 ^ n := by
  induction n with
  | zero => simp [natOfBits]
  | succ n ih =>
    rw [natOfBits_succ]
    have h1 := ih (Fin.init x)
    have h2 := bitNat_le_one (x (Fin.last n))
    have : 2 ^ n * bitNat (x (Fin.last n)) ≤ 2 ^ n := by
      simpa using Nat.mul_le_mul_left (2 ^ n) h2
    rw [pow_succ]
    omega

theorem natOfBits_not {n : ℕ} (x : Fin n → Bool) :
    natOfBits (fun j ↦ !x j) + natOfBits x = 2 ^ n - 1 := by
  have hsum : natOfBits (fun j ↦ !x j) + natOfBits x =
      ∑ j : Fin n, 2 ^ (j : ℕ) * bitNat true := by
    rw [natOfBits, natOfBits, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    cases x j <;> simp [bitNat]
  rw [hsum]
  exact natOfBits_all_true n

theorem natOfBits_not_eq {n : ℕ} (x : Fin n → Bool) :
    natOfBits (fun j ↦ !x j) = 2 ^ n - 1 - natOfBits x := by
  have h := natOfBits_not x
  omega

theorem bitsOfNat_natOfBits {n : ℕ} (x : Fin n → Bool) :
    bitsOfNat n (natOfBits x) = x := by
  induction n with
  | zero => ext i; exact Fin.elim0 i
  | succ n ih =>
    rw [natOfBits_succ]
    ext j
    refine Fin.lastCases ?_ ?_ j
    · simp only [bitsOfNat, Fin.val_last]
      have hlt : natOfBits (Fin.init x) < 2 ^ n := natOfBits_lt (Fin.init x)
      cases hx : x (Fin.last n)
      · simp only [bitNat_false, mul_zero, add_zero]
        exact Nat.testBit_lt_two_pow hlt
      · simp only [bitNat_true, mul_one]
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hdiv : (natOfBits (Fin.init x) + 2 ^ n) / 2 ^ n = 1 := by
          rw [Nat.add_div_right _ (Nat.two_pow_pos n), Nat.div_eq_of_lt hlt, zero_add]
        simp [hdiv]
    · intro i
      simp only [bitsOfNat, Fin.val_castSucc]
      have htest : (natOfBits (Fin.init x) + 2 ^ n * bitNat (x (Fin.last n))).testBit i.1 =
          (natOfBits (Fin.init x)).testBit i.1 := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
        have h2n : 2 ^ n = 2 ^ i.1 * 2 ^ (n - i.1) := by
          rw [← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt i.2)]
        have hmod : (natOfBits (Fin.init x) + 2 ^ n * bitNat (x (Fin.last n))) / 2 ^ i.1 =
            natOfBits (Fin.init x) / 2 ^ i.1 + 2 ^ (n - i.1) * bitNat (x (Fin.last n)) := by
          rw [h2n, mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i.1)]
        rw [hmod]
        have heven : 2 ∣ 2 ^ (n - i.1) := by
          obtain ⟨k, hk⟩ : ∃ k, n - i.1 = k + 1 := ⟨n - i.1 - 1, by omega⟩
          rw [hk, pow_succ]
          exact dvd_mul_left 2 _
        obtain ⟨t, ht⟩ := heven
        rw [ht, mul_assoc, Nat.add_mul_mod_self_left]
      rw [htest]
      have hih := congrFun (ih (Fin.init x)) i
      simpa [bitsOfNat, Fin.init] using hih

theorem natOfBits_bitsOfNat {n m : ℕ} (hm : m < 2 ^ n) :
    natOfBits (bitsOfNat n m) = m := by
  induction n generalizing m with
  | zero => simp [natOfBits]; omega
  | succ n ih =>
    rw [natOfBits_succ]
    have hq_lt : m % 2 ^ n < 2 ^ n := Nat.mod_lt m (Nat.two_pow_pos n)
    have hinit : Fin.init (bitsOfNat (n + 1) m) = bitsOfNat n (m % 2 ^ n) := by
      ext i
      simp only [Fin.init, bitsOfNat, Fin.val_castSucc]
      rw [Nat.testBit_mod_two_pow, decide_eq_true i.2, Bool.true_and]
    rw [hinit, ih hq_lt]
    have hdiv_lt : m / 2 ^ n < 2 := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos n), ← pow_succ']
      exact hm
    have hlast : bitsOfNat (n + 1) m (Fin.last n) = decide (m / 2 ^ n = 1) := by
      simp only [bitsOfNat, Fin.val_last, Nat.testBit_eq_decide_div_mod_eq]
      have hmod : m / 2 ^ n % 2 = m / 2 ^ n := Nat.mod_eq_of_lt hdiv_lt
      rw [hmod]
    rw [hlast]
    have hdiv_mod := Nat.mod_add_div m (2 ^ n)
    interval_cases h : m / 2 ^ n
    · have h01 : decide (0 = 1) = false := by decide
      rw [h01, bitNat_false, mul_zero, add_zero]
      simpa using hdiv_mod
    · have h11 : decide (1 = 1) = true := by decide
      rw [h11, bitNat_true, mul_one]
      simpa using hdiv_mod

/-- Equivalence between `n`-bit strings `Fin n → Bool` and `Fin (2 ^ n)` via `natOfBits`. -/
def bitsFinEquiv (n : ℕ) : (Fin n → Bool) ≃ Fin (2 ^ n) where
  toFun x := ⟨natOfBits x, natOfBits_lt x⟩
  invFun m := bitsOfNat n m.1
  left_inv x := bitsOfNat_natOfBits x
  right_inv m := Fin.ext (natOfBits_bitsOfNat m.2)

theorem natOfBits_injective {n : ℕ} : Function.Injective (@natOfBits n) := by
  intro x y h
  have h' : bitsFinEquiv n x = bitsFinEquiv n y := Fin.ext h
  exact (bitsFinEquiv n).injective h'

/-- Exponential of a binary number decomposes as a product of single-bit exponentials
(Equation 6, `main.tex:141`). -/
theorem pow_natOfBits {R : Type*} [CommMonoid R] {n : ℕ} (a : R) (x : Fin n → Bool) :
    a ^ natOfBits x = ∏ j : Fin n, a ^ (2 ^ (j : ℕ) * bitNat (x j)) := by
  rw [natOfBits, Finset.prod_pow_eq_pow_sum]

/-- Real-power exponential of a binary number (Equation 6, `main.tex:141`). -/
theorem rpow_natOfBits {n : ℕ} {α : ℝ} (x : Fin n → Bool) :
    α ^ (natOfBits x : ℝ) = ∏ j : Fin n, α ^ ((2 ^ (j : ℕ) * bitNat (x j) : ℕ) : ℝ) := by
  rw [Real.rpow_natCast, pow_natOfBits]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Real.rpow_natCast]

/-- The set of strictly ordered pairs `(j, k)` with `j < k` in `Fin n`. -/
def strictPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  univ.filter fun p ↦ p.1 < p.2

theorem card_strictPairs (n : ℕ) : (strictPairs n).card = n * (n - 1) / 2 := by
  induction n with
  | zero => simp [strictPairs]
  | succ n ih =>
    have hsplit : (strictPairs (n + 1)).card = (strictPairs n).card + n := by
      have hfilt : strictPairs (n + 1) =
          (strictPairs n).map ⟨fun p ↦ (p.1.castSucc, p.2.castSucc), by
            intro a b h
            simp only [Prod.mk.injEq, Fin.castSucc_inj] at h
            exact Prod.ext h.1 h.2⟩ ∪
          (univ : Finset (Fin n)).map ⟨fun j ↦ (j.castSucc, Fin.last n), by
            intro a b h
            simp only [Prod.mk.injEq, Fin.castSucc_inj] at h
            exact h.1⟩ := by
        ext ⟨i, k⟩
        simp only [strictPairs, mem_filter, mem_univ, true_and, mem_union, mem_map]
        refine Fin.lastCases ?_ ?_ k
        · constructor
          · intro hi
            right
            exact ⟨i.castPred (ne_of_lt hi),
              Prod.ext (Fin.castSucc_castPred i (ne_of_lt hi)) rfl⟩
          · rintro (⟨⟨a, b⟩, _, h⟩ | ⟨a, h⟩)
            · exact absurd (congrArg Prod.snd h) (Fin.castSucc_ne_last b)
            · have hi : a.castSucc = i := congrArg Prod.fst h
              rw [← hi]
              exact Fin.castSucc_lt_last a
        · intro k'
          constructor
          · intro hik
            left
            have hi_lt : i < Fin.last n := lt_trans hik (Fin.castSucc_lt_last k')
            refine ⟨(i.castPred (ne_of_lt hi_lt), k'), ?_, ?_⟩
            · exact Fin.castSucc_lt_castSucc_iff.mp (by simpa [Fin.castSucc_castPred] using hik)
            · exact Prod.ext (Fin.castSucc_castPred i (ne_of_lt hi_lt)) rfl
          · rintro (⟨⟨a, b⟩, hab, h⟩ | ⟨a, h⟩)
            · have hi : a.castSucc = i := congrArg Prod.fst h
              have hk : b.castSucc = k'.castSucc := congrArg Prod.snd h
              rw [Fin.castSucc_inj] at hk
              rw [← hi, ← hk]
              exact Fin.castSucc_lt_castSucc_iff.mpr hab
            · exact absurd (congrArg Prod.snd h).symm (Fin.castSucc_ne_last k')
      rw [hfilt, Finset.card_union_of_disjoint]
      · simp
      · rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [mem_map] at hp1 hp2
        rcases hp1 with ⟨⟨_, b⟩, _, rfl⟩
        rcases hp2 with ⟨_, _, h⟩
        exact Fin.castSucc_ne_last b (congrArg Prod.snd h).symm
    rw [hsplit, ih]
    cases n with
    | zero => simp
    | succ m =>
      have heven : 2 ∣ (m + 1) * m := by
        rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨(2 * k + 1) * k, by ring⟩
        · exact ⟨(k + 1) * (2 * k + 1), by ring⟩
      obtain ⟨q, hq⟩ := heven
      have hq2 : (m + 2) * (m + 1) = 2 * (q + (m + 1)) := by
        calc (m + 2) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
          _ = 2 * q + 2 * (m + 1) := by rw [hq]
          _ = 2 * (q + (m + 1)) := by ring
      simp only [Nat.add_sub_cancel]
      rw [hq, hq2]
      omega

/-- Binary square expansion (Equation 7, `main.tex:148`):
`(∑_j 2^j x_j)^2 = ∑_j 4^j x_j + ∑_{j < k} 2^{j+k+1} x_j x_k`. -/
theorem natOfBits_sq {n : ℕ} (x : Fin n → Bool) :
    natOfBits x ^ 2 =
      (∑ j : Fin n, 4 ^ (j : ℕ) * bitNat (x j)) +
        ∑ p ∈ strictPairs n, 2 ^ ((p.1 : ℕ) + (p.2 : ℕ) +
          1) * (bitNat (x p.1) * bitNat (x p.2)) := by
  rw [sq, natOfBits, Finset.sum_mul_sum]
  have hprod : (∑ j : Fin n, ∑ k : Fin n,
      (2 ^ (j : ℕ) * bitNat (x j)) * (2 ^ (k : ℕ) * bitNat (x k))) =
      ∑ p : Fin n × Fin n,
        (2 ^ (p.1 : ℕ) * bitNat (x p.1)) * (2 ^ (p.2 : ℕ) * bitNat (x p.2)) := by
    rw [Fintype.sum_prod_type]
  rw [hprod]
  let f : Fin n × Fin n → ℕ := fun p ↦
    (2 ^ (p.1 : ℕ) * bitNat (x p.1)) * (2 ^ (p.2 : ℕ) * bitNat (x p.2))
  have hpart : (univ : Finset (Fin n × Fin n)) =
      (univ.filter fun p : Fin n × Fin n ↦ p.1 = p.2) ∪
      (strictPairs n ∪ (univ.filter fun p : Fin n × Fin n ↦ p.2 < p.1)) := by
    ext ⟨i, k⟩
    simp only [mem_univ, mem_union, mem_filter, strictPairs, true_and, true_iff]
    rcases lt_trichotomy i k with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  have hdisj1 : Disjoint (univ.filter fun p : Fin n × Fin n ↦ p.1 = p.2)
      (strictPairs n ∪ (univ.filter fun p : Fin n × Fin n ↦ p.2 < p.1)) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [mem_filter, mem_univ, true_and, mem_union, strictPairs] at hp1 hp2
    rcases hp2 with hlt | hgt
    · exact (ne_of_lt hlt) hp1
    · exact (ne_of_gt hgt) hp1
  have hdisj2 : Disjoint (strictPairs n)
      (univ.filter fun p : Fin n × Fin n ↦ p.2 < p.1) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [strictPairs, mem_filter, mem_univ, true_and] at hp1 hp2
    exact lt_asymm hp1 hp2
  rw [hpart, Finset.sum_union hdisj1, Finset.sum_union hdisj2]
  have hdiag : ∑ p ∈ univ.filter (fun p : Fin n × Fin n ↦ p.1 = p.2), f p =
      ∑ j : Fin n, 4 ^ (j : ℕ) * bitNat (x j) := by
    refine Finset.sum_nbij (fun p ↦ p.1) (fun _ _ ↦ mem_univ _) ?_ ?_ ?_
    · intro a ha b hb hab
      simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at ha hb
      exact Prod.ext hab (ha.symm.trans (hab.trans hb))
    · intro j _
      exact ⟨(j, j), by simp, rfl⟩
    · intro p hp
      simp only [mem_filter, mem_univ, true_and] at hp
      dsimp only [f]
      rw [← hp]
      have h4 : 2 ^ (p.1 : ℕ) * 2 ^ (p.1 : ℕ) = 4 ^ (p.1 : ℕ) := by
        rw [← mul_pow]; norm_num
      calc (2 ^ (p.1 : ℕ) * bitNat (x p.1)) * (2 ^ (p.1 : ℕ) * bitNat (x p.1))
          = (2 ^ (p.1 : ℕ) * 2 ^ (p.1 : ℕ)) * (bitNat (x p.1) * bitNat (x p.1)) := by ring
        _ = 4 ^ (p.1 : ℕ) * bitNat (x p.1) := by rw [h4, bitNat_mul_self]
  have hswap : ∑ p ∈ univ.filter (fun p : Fin n × Fin n ↦ p.2 < p.1), f p =
      ∑ p ∈ strictPairs n, f p := by
    refine Finset.sum_nbij Prod.swap ?_ ?_ ?_ ?_
    · intro p hp
      simp only [strictPairs, mem_filter, mem_univ, true_and] at hp ⊢
      exact hp
    · intro a _ b _ h
      exact Prod.swap_injective h
    · intro p hp
      exact ⟨p.swap, by simpa [strictPairs] using hp, Prod.swap_swap p⟩
    · intro p _
      dsimp only [f, Prod.swap]
      ring
  rw [hdiag, hswap, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  dsimp only [f]
  have h2pow : 2 ^ (p.1 : ℕ) * 2 ^ (p.2 : ℕ) * 2 = 2 ^ ((p.1 : ℕ) + (p.2 : ℕ) + 1) := by
    rw [pow_add, pow_add, pow_one]
  calc (2 ^ (p.1 : ℕ) * bitNat (x p.1)) * (2 ^ (p.2 : ℕ) * bitNat (x p.2)) +
      (2 ^ (p.1 : ℕ) * bitNat (x p.1)) * (2 ^ (p.2 : ℕ) * bitNat (x p.2))
      = (2 ^ (p.1 : ℕ) * 2 ^ (p.2 : ℕ) * 2) * (bitNat (x p.1) * bitNat (x p.2)) := by ring
    _ = 2 ^ ((p.1 : ℕ) + (p.2 : ℕ) + 1) * (bitNat (x p.1) * bitNat (x p.2)) := by rw [h2pow]

/-- Exponential of a squared binary number (Section 3.1, following Equation 7). -/
theorem pow_natOfBits_sq {R : Type*} [CommMonoid R] {n : ℕ} (a : R) (x : Fin n → Bool) :
    a ^ (natOfBits x ^ 2) =
      (∏ j : Fin n, a ^ (4 ^ (j : ℕ) * bitNat (x j))) *
        ∏ p ∈ strictPairs n,
          a ^ (2 ^ ((p.1 : ℕ) + (p.2 : ℕ) + 1) * (bitNat (x p.1) * bitNat (x p.2))) := by
  rw [natOfBits_sq, pow_add, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]

/-- Multilinear coefficient of subset `S ⊆ Fin n` in the binary expansion of `x^d` (Section 3.1,
`main.tex:150`). -/
def polyBinaryCoeff (n d : ℕ) (S : Finset (Fin n)) : ℕ :=
  ∑ f ∈ (univ : Finset (Fin d → Fin n)).filter (fun f ↦ univ.image f = S),
    ∏ r : Fin d, 2 ^ (f r : ℕ)

/-- Indicator of a subset `S` of bits all being `true` (i.e. `∏_{j ∈ S} x_j`). -/
def subsetBitProd {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) : ℕ :=
  if ∀ j ∈ S, x j = true then 1 else 0

theorem subsetBitProd_eq_prod {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) :
    subsetBitProd S x = ∏ j ∈ S, bitNat (x j) := by
  unfold subsetBitProd
  split_ifs with h
  · symm
    exact Finset.prod_eq_one fun j hj ↦ by simp [h j hj]
  · push Not at h
    obtain ⟨j, hj, hxj⟩ := h
    symm
    exact Finset.prod_eq_zero hj (by simp [Bool.eq_false_iff.mpr hxj])

/-- All nonempty subsets of `Fin n` of cardinality at most `d`. -/
def boundedNonemptySubsets (n d : ℕ) : Finset (Finset (Fin n)) :=
  (univ : Finset (Fin n)).powerset.filter fun S ↦ S.Nonempty ∧ S.card ≤ d

/-- General degree-`d` binary monomial expansion (Section 3.1, `main.tex:150`): for `d ≥ 1`,
`(∑_j 2^j x_j)^d = ∑_{∅ ≠ S ⊆ Fin n, |S| ≤ d} c_{d, S} ∏_{j ∈ S} x_j`. -/
theorem natOfBits_pow_eq_sum {n d : ℕ} (hd : 1 ≤ d) (x : Fin n → Bool) :
    natOfBits x ^ d =
      ∑ S ∈ boundedNonemptySubsets n d, polyBinaryCoeff n d S * subsetBitProd S x := by
  have h1 : natOfBits x ^ d =
      ∑ f : Fin d → Fin n, ∏ r : Fin d, (2 ^ (f r : ℕ) * bitNat (x (f r))) := by
    rw [natOfBits, Fintype.sum_pow]
  rw [h1]
  have hterm : ∀ f : Fin d → Fin n,
      (∏ r : Fin d, (2 ^ (f r : ℕ) * bitNat (x (f r)))) =
        (∏ r : Fin d, 2 ^ (f r : ℕ)) * subsetBitProd (univ.image f) x := by
    intro f
    rw [Finset.prod_mul_distrib]
    congr 1
    unfold subsetBitProd
    split_ifs with h
    · exact Finset.prod_eq_one fun r _ ↦ by
        simp [h (f r) (Finset.mem_image_of_mem f (mem_univ r))]
    · push Not at h
      obtain ⟨j, hj, hxj⟩ := h
      rw [Finset.mem_image] at hj
      obtain ⟨r, _, rfl⟩ := hj
      exact Finset.prod_eq_zero (mem_univ r) (by simp [Bool.eq_false_iff.mpr hxj])
  simp_rw [hterm]
  have hmap : ∀ f : Fin d → Fin n, univ.image f ∈ boundedNonemptySubsets n d := by
    intro f
    simp only [boundedNonemptySubsets, mem_filter, mem_powerset, subset_univ, true_and]
    refine ⟨?_, ?_⟩
    · have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
      exact (univ_nonempty : (univ : Finset (Fin d)).Nonempty).image f
    · exact (Finset.card_image_le).trans (by simp)
  rw [← Finset.sum_fiberwise_of_maps_to (fun f _ ↦ hmap f)]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [polyBinaryCoeff, Finset.sum_mul]
  refine Finset.sum_congr rfl fun f hf ↦ ?_
  simp only [mem_filter, mem_univ, true_and] at hf
  rw [hf]

/-- The number of nonempty subsets of `Fin n` of size at most `d` equals `∑_{r=1}^{min d n} C(n, r)`
(justifying the `O(n^d)` gate count in Section 3.1, `main.tex:150`). -/
theorem card_boundedNonemptySubsets (n d : ℕ) :
    (boundedNonemptySubsets n d).card = ∑ r ∈ Finset.Icc 1 d, Nat.choose n r := by
  have hpart : boundedNonemptySubsets n d =
      (Finset.Icc 1 d).biUnion (fun r ↦ (univ : Finset (Fin n)).powersetCard r) := by
    ext S
    simp only [boundedNonemptySubsets, mem_filter, mem_powerset, subset_univ, true_and,
      mem_biUnion, mem_Icc, mem_powersetCard]
    constructor
    · rintro ⟨hne, hle⟩
      exact ⟨S.card, ⟨Nat.pos_of_ne_zero (Finset.card_ne_zero.mpr hne), hle⟩, rfl⟩
    · rintro ⟨r, ⟨h1, hd⟩, rfl⟩
      exact ⟨Finset.card_ne_zero.mp (by omega), hd⟩
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp
  · intro r₁ _ r₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro S h1 h2
    simp only [mem_powersetCard] at h1 h2
    exact hne (h1.2.symm.trans h2.2)

/-- Two-dimensional correlated quadratic form binary expansion (`main.tex:328`, Figure 12):
`x^2 + x y + y^2` decomposed into single-bit terms and intra/cross-register pair terms. -/
theorem natOfBits_twoDim_correlated {m : ℕ} (x y : Fin m → Bool) :
    natOfBits x ^ 2 + natOfBits x * natOfBits y + natOfBits y ^ 2 =
      (∑ j : Fin m, 4 ^ (j : ℕ) * bitNat (x j)) +
      (∑ p ∈ strictPairs m, 2 ^ ((p.1 : ℕ) + (p.2 : ℕ) + 1) * (bitNat (x p.1) * bitNat (x p.2))) +
      (∑ j : Fin m, 4 ^ (j : ℕ) * bitNat (y j)) +
      (∑ p ∈ strictPairs m, 2 ^ ((p.1 : ℕ) + (p.2 : ℕ) + 1) * (bitNat (y p.1) * bitNat (y p.2))) +
      (∑ j : Fin m, ∑ k : Fin m, 2 ^ ((j : ℕ) + (k : ℕ)) * (bitNat (x j) * bitNat (y k))) := by
  have hxy : natOfBits x * natOfBits y =
      ∑ j : Fin m, ∑ k : Fin m, 2 ^ ((j : ℕ) + (k : ℕ)) * (bitNat (x j) * bitNat (y k)) := by
    rw [natOfBits, natOfBits, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_add]
    ring
  rw [natOfBits_sq x, natOfBits_sq y, hxy]
  ring

/-! ### Single-Qubit and Multi-Qubit Quantum Gates (Section 2.2, Equations 2–4, 12) -/

/-- The `2 × 2` real `Y`-rotation matrix
`R_y(θ) = [[cos(θ/2), -sin(θ/2)], [sin(θ/2), cos(θ/2)]]` over `ℂ`. -/
noncomputable def ryMatrix (θ : ℝ) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
  Matrix.of fun y x ↦
    if y 0 = x 0 then (Real.cos (θ / 2) : ℂ)
    else if y 0 then (Real.sin (θ / 2) : ℂ)
    else -(Real.sin (θ / 2) : ℂ)

theorem ryMatrix_mem_unitaryGroup (θ : ℝ) :
    ryMatrix θ ∈ Matrix.unitaryGroup (Fin 1 → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext y x
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hsum : ∀ f : (Fin 1 → Bool) → ℂ,
      (∑ z : Fin 1 → Bool, f z) = f (fun _ ↦ true) + f (fun _ ↦ false) := by
    intro f
    let e : Bool ≃ (Fin 1 → Bool) := (Equiv.funUnique (Fin 1) Bool).symm
    rw [← Fintype.sum_equiv e (fun b ↦ f (fun _ ↦ b)) f (fun _ ↦ rfl), Fintype.sum_bool]
  rw [hsum]
  have hyx : (y = x) ↔ (y 0 = x 0) :=
    ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by fin_cases i; exact h⟩
  rw [if_congr hyx rfl rfl]
  simp only [ryMatrix, Matrix.star_apply, Matrix.of_apply]
  have hcs : (Real.cos (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ) +
      (Real.sin (θ / 2) : ℂ) * (Real.sin (θ / 2) : ℂ) = 1 := by
    have hr : Real.cos (θ / 2) * Real.cos (θ / 2) +
        Real.sin (θ / 2) * Real.sin (θ / 2) = 1 := by
      simpa [sq] using Real.cos_sq_add_sin_sq (θ / 2)
    exact_mod_cast hr
  cases hy : y 0 <;> cases hx : x 0 <;>
    simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, star_neg, Complex.star_def,
      Complex.conj_ofReal]
  · calc (-(Real.sin (θ / 2) : ℂ)) * (-(Real.sin (θ / 2) : ℂ)) +
          (Real.cos (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ)
        = (Real.cos (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ) +
          (Real.sin (θ / 2) : ℂ) * (Real.sin (θ / 2) : ℂ) := by ring
      _ = 1 := hcs
  · ring
  · ring
  · exact hcs

/-- The single-qubit `Y`-rotation gate `R_y(θ) : Gate 1`. -/
noncomputable def ryGate (θ : ℝ) : Gate 1 :=
  ⟨ryMatrix θ, ryMatrix_mem_unitaryGroup θ⟩

theorem ryGate_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (ryGate θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then (Real.cos (θ / 2) : ℂ)
      else if y 0 then (Real.sin (θ / 2) : ℂ)
      else -(Real.sin (θ / 2) : ℂ) := by rfl

/-- Generalized ratio-encoding `Y`-rotation gate `A(r)` for a real ratio `r : ℝ`, with matrix
`(1 / √(1 + r²)) [[1, -r], [r, 1]]`. When `r = α^(2^m)`, this is Equation 2 (`main.tex:95`). -/
noncomputable def aGateOfRatio (r : ℝ) : Gate 1 :=
  ryGate (2 * Real.arctan r)

/-- Generalized `A(s)` rotation gate for real exponent `s : ℝ` (`r = α^(2^s)`), as used in
`A(log₂(2^m + 2^n))` in Section 3.4 (`main.tex:103, 223`). -/
noncomputable def aGateReal (α s : ℝ) : Gate 1 :=
  aGateOfRatio (α ^ ((2 : ℝ) ^ s))

/-- The `A_m` rotation gate inducing ratio `α^(2^m)` between `|1⟩` and `|0⟩` (Equation 2,
`main.tex:95`). -/
noncomputable def aGate (α : ℝ) (m : ℕ) : Gate 1 :=
  aGateOfRatio (α ^ (2 ^ m))

/-- The `B_m` rotation gate encoding `α^(2^m)` in the `(0, 0)` entry (Equation 3,
`main.tex:99`): `B_m = R_y(2 arccos(α^(2^m)))`. -/
noncomputable def bGate (α : ℝ) (m : ℕ) : Gate 1 :=
  ryGate (2 * Real.arccos (α ^ (2 ^ m)))

/-- Generalized `B`-rotation gate encoding real factor `c : ℝ` (`|c| ≤ 1`) in the `(0, 0)` entry:
`R_y(2 arccos c)`. -/
noncomputable def bGateOfCos (c : ℝ) : Gate 1 :=
  ryGate (2 * Real.arccos c)

/-- Single-qubit phase rotation matrix `R_z(θ) = diag(1, e^{i θ})` (Equation 4, `main.tex:106`). -/
noncomputable def phaseGateMatrix (θ : ℝ) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
  Matrix.of fun y x ↦
    if y 0 = x 0 then (if y 0 then Complex.exp (Complex.I * (θ : ℂ)) else 1) else 0

theorem phaseGateMatrix_mem_unitaryGroup (θ : ℝ) :
    phaseGateMatrix θ ∈ Matrix.unitaryGroup (Fin 1 → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext y x
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hsum : ∀ f : (Fin 1 → Bool) → ℂ,
      (∑ z : Fin 1 → Bool, f z) = f (fun _ ↦ true) + f (fun _ ↦ false) := by
    intro f
    let e : Bool ≃ (Fin 1 → Bool) := (Equiv.funUnique (Fin 1) Bool).symm
    rw [← Fintype.sum_equiv e (fun b ↦ f (fun _ ↦ b)) f (fun _ ↦ rfl), Fintype.sum_bool]
  rw [hsum]
  have hyx : (y = x) ↔ (y 0 = x 0) :=
    ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by fin_cases i; exact h⟩
  rw [if_congr hyx rfl rfl]
  simp only [phaseGateMatrix, Matrix.star_apply, Matrix.of_apply]
  have hexp : Complex.exp (Complex.I * (θ : ℂ)) *
      starRingEnd ℂ (Complex.exp (Complex.I * (θ : ℂ))) = 1 := by
    rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
    simp
  cases hy : y 0 <;> cases hx : x 0
  · simp
  · simp
  · simp
  · simp [hexp]

/-- Single-qubit phase rotation gate `R_z(θ) = diag(1, e^{i θ}) : Gate 1`. -/
noncomputable def phaseGate (θ : ℝ) : Gate 1 :=
  ⟨phaseGateMatrix θ, phaseGateMatrix_mem_unitaryGroup θ⟩

theorem phaseGate_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (phaseGate θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then (if y 0 then Complex.exp (Complex.I * (θ : ℂ)) else 1) else 0 := by rfl

/-- The `Z_m = R_z(α · 2^m)` phase rotation gate (Equation 4, `main.tex:106`). -/
noncomputable def zGate (α : ℝ) (m : ℕ) : Gate 1 :=
  phaseGate (α * (2 ^ m : ℕ))

/-- Open-controlled NOT gate `|a, b⟩ ↦ |a, b ⊕ ¬a⟩` (flips target `b` when control `a = 0`),
used for Gaussian symmetrization (Section 3.4, `main.tex:221`). -/
noncomputable def openCnot : Gate 2 :=
  Gate.ofInvolutive (fun x ↦ Function.update x 1 (x 1 ^^ !x 0)) fun x ↦ by
    funext i
    fin_cases i <;> simp [Function.update]

/-- Target-first controlled gate `|t, c⟩ ↦ (if c then V |t⟩ else |t⟩) ⊗ |c⟩`, matching the matrix
convention of Equation 12 (`main.tex:207`) where wire `0` is the target (top qubit) and wire `1`
is the control (bottom qubit). -/
noncomputable def targetFirstControlled (V : Gate 1) : Gate 2 :=
  ⟨Matrix.of fun y x ↦
      if y 1 = x 1 then
        if x 1 then (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ y 0) (fun _ ↦ x 0)
        else if y 0 = x 0 then 1 else 0
      else 0, by
    let swap : Equiv.Perm (Fin 2 → Bool) :=
      { toFun := fun z i ↦ if i = 0 then z 1 else z 0
        invFun := fun z i ↦ if i = 0 then z 1 else z 0
        left_inv := fun z ↦ by ext i; fin_cases i <;> rfl
        right_inv := fun z ↦ by ext i; fin_cases i <;> rfl }
    have hsub : (Matrix.of fun y x : Fin 2 → Bool ↦
        if y 1 = x 1 then
          if x 1 then (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ y 0) (fun _ ↦ x 0)
          else if y 0 = x 0 then 1 else 0
        else 0) =
        (Gate.controlled V : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ).submatrix swap swap := by
      ext y x
      simp [Gate.controlled_apply, swap]
    rw [hsub]
    exact Matrix.submatrix_equiv_mem_unitary.mpr (Gate.controlled V).2⟩

theorem targetFirstControlled_apply (V : Gate 1) (y x : Fin 2 → Bool) :
    (targetFirstControlled V : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y x =
      if y 1 = x 1 then
        if x 1 then (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ y 0) (fun _ ↦ x 0)
        else if y 0 = x 0 then 1 else 0
      else 0 := by rfl

/-- The controlled `B_m` rotation gate `CB_m` with target on wire `0` and control on wire `1`
(Equation 12, `main.tex:207`). -/
noncomputable def cbGate (α : ℝ) (m : ℕ) : Gate 2 :=
  targetFirstControlled (bGate α m)

/-- Doubly-controlled single-qubit gate `CCV : Gate 3` with controls on wires `0, 1` and target on
wire `2`: applies `V` to wire `2` iff wires `0` and `1` are both `true`. -/
noncomputable def doublyControlled (V : Gate 1) : Gate 3 :=
  ⟨Matrix.of fun y x ↦
      if y 0 = x 0 ∧ y 1 = x 1 then
        if x 0 && x 1 then
          (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ y 2) (fun _ ↦ x 2)
        else if y 2 = x 2 then 1 else 0
      else 0, by
    let vMat : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ := V
    rw [Matrix.mem_unitaryGroup_iff]
    have hV : vMat * star vMat = 1 := Matrix.mem_unitaryGroup_iff.mp V.2
    have hunit (a c : Bool) :
        vMat (fun _ ↦ a) (fun _ ↦ true) * star (vMat (fun _ ↦ c) (fun _ ↦ true)) +
          vMat (fun _ ↦ a) (fun _ ↦ false) * star (vMat (fun _ ↦ c) (fun _ ↦ false)) =
          if a = c then 1 else 0 := by
      have h1 := congrFun (congrFun hV (fun _ ↦ a)) (fun _ ↦ c)
      rw [Matrix.mul_apply, Matrix.one_apply] at h1
      simp only [Matrix.star_apply] at h1
      have heq1 : ((fun _ : Fin 1 ↦ a) = fun _ ↦ c) ↔ a = c :=
        ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun _ ↦ h⟩
      let eqv1 : Bool ≃ (Fin 1 → Bool) := (Equiv.funUnique (Fin 1) Bool).symm
      have hsum1 : (∑ z : Fin 1 → Bool,
          vMat (fun _ ↦ a) z * star (vMat (fun _ ↦ c) z)) =
          vMat (fun _ ↦ a) (fun _ ↦ true) * star (vMat (fun _ ↦ c) (fun _ ↦ true)) +
            vMat (fun _ ↦ a) (fun _ ↦ false) * star (vMat (fun _ ↦ c) (fun _ ↦ false)) := by
        rw [← Fintype.sum_equiv eqv1
          (fun b ↦ vMat (fun _ ↦ a) (fun _ ↦ b) * star (vMat (fun _ ↦ c) (fun _ ↦ b))) _
          (fun _ ↦ rfl), Fintype.sum_bool]
      rw [← hsum1]
      exact h1.trans (if_congr heq1 rfl rfl)
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    let eqv3 : (Fin 3 → Bool) ≃ (Bool × Bool) × Bool :=
      { toFun := fun z ↦ ((z 0, z 1), z 2)
        invFun := fun p i ↦ match i with
          | ⟨0, _⟩ => p.1.1
          | ⟨1, _⟩ => p.1.2
          | ⟨2, _⟩ => p.2
        left_inv := fun z ↦ by ext i; fin_cases i <;> rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
    have hsum : (∑ z : Fin 3 → Bool,
        (Matrix.of fun y x : Fin 3 → Bool ↦
          if y 0 = x 0 ∧ y 1 = x 1 then
            if x 0 && x 1 then vMat (fun _ ↦ y 2) (fun _ ↦ x 2)
            else if y 2 = x 2 then 1 else 0
          else 0) y z *
        star ((Matrix.of fun y x : Fin 3 → Bool ↦
          if y 0 = x 0 ∧ y 1 = x 1 then
            if x 0 && x 1 then vMat (fun _ ↦ y 2) (fun _ ↦ x 2)
            else if y 2 = x 2 then 1 else 0
          else 0) x z)) =
        ∑ p : Bool × Bool, ∑ b₂ : Bool,
          (if y 0 = p.1 ∧ y 1 = p.2 then
            if p.1 && p.2 then vMat (fun _ ↦ y 2) (fun _ ↦ b₂)
            else if y 2 = b₂ then 1 else 0
          else 0) *
          star (if x 0 = p.1 ∧ x 1 = p.2 then
            if p.1 && p.2 then vMat (fun _ ↦ x 2) (fun _ ↦ b₂)
            else if x 2 = b₂ then 1 else 0
          else 0) := by
      refine (Fintype.sum_equiv eqv3 _ (fun q ↦
        (if y 0 = q.1.1 ∧ y 1 = q.1.2 then
          if q.1.1 && q.1.2 then vMat (fun _ ↦ y 2) (fun _ ↦ q.2)
          else if y 2 = q.2 then 1 else 0
        else 0) *
        star (if x 0 = q.1.1 ∧ x 1 = q.1.2 then
          if q.1.1 && q.1.2 then vMat (fun _ ↦ x 2) (fun _ ↦ q.2)
          else if x 2 = q.2 then 1 else 0
        else 0)) (fun _ ↦ rfl)).trans (Fintype.sum_prod_type _)
    simp only [Matrix.star_apply]
    change (∑ z : Fin 3 → Bool, _) = _
    rw [hsum]
    have hyx : (y = x) ↔ (y 0 = x 0 ∧ y 1 = x 1 ∧ y 2 = x 2) :=
      ⟨fun h ↦ by subst h; simp,
       fun ⟨h0, h1, h2⟩ ↦ funext fun i ↦ by fin_cases i <;> assumption⟩
    rw [if_congr hyx rfl rfl]
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    cases hy0 : y 0 <;> cases hy1 : y 1 <;> cases hx0 : x 0 <;> cases hx1 : x 1
    all_goals try (simp; done)
    · simp; cases y 2 <;> cases x 2 <;> simp
    · simp; cases y 2 <;> cases x 2 <;> simp
    · simp; cases y 2 <;> cases x 2 <;> simp
    · simp
      simpa [Complex.star_def] using hunit (y 2) (x 2)⟩

theorem doublyControlled_apply (V : Gate 1) (y x : Fin 3 → Bool) :
    (doublyControlled V : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) y x =
      if y 0 = x 0 ∧ y 1 = x 1 then
        if x 0 && x 1 then
          (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ y 2) (fun _ ↦ x 2)
        else if y 2 = x 2 then 1 else 0
      else 0 := by rfl

/-- Multi-controlled diagonal phase gate on `k` qubits (`diag` multiplying `|1...1⟩` by `e^{i θ}`
and leaving all other computational basis states fixed). -/
noncomputable def multiControlledPhase (k : ℕ) (θ : ℝ) : Gate k :=
  ⟨Matrix.of fun y x ↦
      if y = x then (if ∀ i : Fin k, x i = true then Complex.exp (Complex.I * (θ : ℂ)) else 1)
      else 0, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.of_apply]
    have hexp : Complex.exp (Complex.I * (θ : ℂ)) *
        starRingEnd ℂ (Complex.exp (Complex.I * (θ : ℂ))) = 1 := by
      rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
      simp
    rw [Finset.sum_eq_single y]
    · by_cases hyx : y = x
      · subst hyx
        by_cases hall : ∀ i : Fin k, y i = true
        · simp [hall, hexp]
        · simp [hall]
      · simp [hyx, Ne.symm hyx]
    · intro z _ hzy
      simp [Ne.symm hzy]
    · intro h
      exact absurd (mem_univ y) h⟩

theorem multiControlledPhase_apply (k : ℕ) (θ : ℝ) (y x : Fin k → Bool) :
    (multiControlledPhase k θ : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) y x =
      if y = x then (if ∀ i : Fin k, x i = true then Complex.exp (Complex.I * (θ : ℂ)) else 1)
      else 0 := by rfl

/-- Multi-controlled single-qubit gate `C^k V : Gate (k + 1)` with `k` controls on wires
`0, ..., k - 1` and target on wire `k`. Used for general degree-`d` stretched-exponential circuits
(Section 3.1, `main.tex:150`). -/
noncomputable def multiControlled (k : ℕ) (V : Gate 1) : Gate (k + 1) :=
  ⟨Matrix.of fun y x ↦
      if Fin.init y = Fin.init x then
        if ∀ i : Fin k, x i.castSucc = true then
          (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
            (fun _ ↦ y (Fin.last k)) (fun _ ↦ x (Fin.last k))
        else if y (Fin.last k) = x (Fin.last k) then 1 else 0
      else 0, by
    let vMat : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ := V
    rw [Matrix.mem_unitaryGroup_iff]
    have hV : vMat * star vMat = 1 := Matrix.mem_unitaryGroup_iff.mp V.2
    have hunit (a c : Bool) :
        vMat (fun _ ↦ a) (fun _ ↦ true) * star (vMat (fun _ ↦ c) (fun _ ↦ true)) +
          vMat (fun _ ↦ a) (fun _ ↦ false) * star (vMat (fun _ ↦ c) (fun _ ↦ false)) =
          if a = c then 1 else 0 := by
      have h1 := congrFun (congrFun hV (fun _ ↦ a)) (fun _ ↦ c)
      rw [Matrix.mul_apply, Matrix.one_apply] at h1
      simp only [Matrix.star_apply] at h1
      have heq1 : ((fun _ : Fin 1 ↦ a) = fun _ ↦ c) ↔ a = c :=
        ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun _ ↦ h⟩
      let eqv1 : Bool ≃ (Fin 1 → Bool) := (Equiv.funUnique (Fin 1) Bool).symm
      have hsum1 : (∑ z : Fin 1 → Bool,
          vMat (fun _ ↦ a) z * star (vMat (fun _ ↦ c) z)) =
          vMat (fun _ ↦ a) (fun _ ↦ true) * star (vMat (fun _ ↦ c) (fun _ ↦ true)) +
            vMat (fun _ ↦ a) (fun _ ↦ false) * star (vMat (fun _ ↦ c) (fun _ ↦ false)) := by
        rw [← Fintype.sum_equiv eqv1
          (fun b ↦ vMat (fun _ ↦ a) (fun _ ↦ b) * star (vMat (fun _ ↦ c) (fun _ ↦ b))) _
          (fun _ ↦ rfl), Fintype.sum_bool]
      rw [← hsum1]
      exact h1.trans (if_congr heq1 rfl rfl)
    let split : (Fin (k + 1) → Bool) ≃ (Fin k → Bool) × Bool :=
      { toFun := fun z ↦ (Fin.init z, z (Fin.last k))
        invFun := fun p ↦ Fin.snoc p.1 p.2
        left_inv := fun z ↦ Fin.snoc_init_self z
        right_inv := fun ⟨u, b⟩ ↦ by simp }
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.of_apply]
    have hsum : (∑ z : Fin (k + 1) → Bool,
        (if Fin.init y = Fin.init z then
          if ∀ i : Fin k, z i.castSucc = true then
            vMat (fun _ ↦ y (Fin.last k)) (fun _ ↦ z (Fin.last k))
          else if y (Fin.last k) = z (Fin.last k) then 1 else 0
        else 0) *
        star (if Fin.init x = Fin.init z then
          if ∀ i : Fin k, z i.castSucc = true then
            vMat (fun _ ↦ x (Fin.last k)) (fun _ ↦ z (Fin.last k))
          else if x (Fin.last k) = z (Fin.last k) then 1 else 0
        else 0)) =
        ∑ u : Fin k → Bool, ∑ b : Bool,
          (if Fin.init y = u then
            if ∀ i : Fin k, u i = true then vMat (fun _ ↦ y (Fin.last k)) (fun _ ↦ b)
            else if y (Fin.last k) = b then 1 else 0
          else 0) *
          star (if Fin.init x = u then
            if ∀ i : Fin k, u i = true then vMat (fun _ ↦ x (Fin.last k)) (fun _ ↦ b)
            else if x (Fin.last k) = b then 1 else 0
          else 0) := by
      refine (Fintype.sum_equiv split _ (fun p ↦
        (if Fin.init y = p.1 then
          if ∀ i : Fin k, p.1 i = true then vMat (fun _ ↦ y (Fin.last k)) (fun _ ↦ p.2)
          else if y (Fin.last k) = p.2 then 1 else 0
        else 0) *
        star (if Fin.init x = p.1 then
          if ∀ i : Fin k, p.1 i = true then vMat (fun _ ↦ x (Fin.last k)) (fun _ ↦ p.2)
          else if x (Fin.last k) = p.2 then 1 else 0
        else 0)) (fun z ↦ rfl)).trans (Fintype.sum_prod_type _)
    rw [hsum]
    rw [Finset.sum_eq_single (Fin.init y)]
    · by_cases hinit : Fin.init y = Fin.init x
      · have hyx : (y = x) ↔ y (Fin.last k) = x (Fin.last k) := by
          constructor
          · intro h; rw [h]
          · intro hlast
            rw [← Fin.snoc_init_self y, ← Fin.snoc_init_self x, hinit, hlast]
        rw [if_congr hyx rfl rfl, hinit]
        simp only [↓reduceIte, Fintype.sum_bool]
        by_cases hall : ∀ i : Fin k, Fin.init x i = true
        · simp only [hall, implies_true, ↓reduceIte]
          exact hunit (y (Fin.last k)) (x (Fin.last k))
        · simp only [hall, ↓reduceIte]
          cases y (Fin.last k) <;> cases x (Fin.last k) <;> simp
      · have hne : y ≠ x := fun h ↦ hinit (congrArg Fin.init h)
        simp [hne, Ne.symm hinit]
    · intro u _ hu
      simp [Ne.symm hu]
    · intro h
      exact absurd (mem_univ _) h⟩

theorem multiControlled_apply (k : ℕ) (V : Gate 1) (y x : Fin (k + 1) → Bool) :
    (multiControlled k V : Matrix (Fin (k + 1) → Bool) (Fin (k + 1) → Bool) ℂ) y x =
      if Fin.init y = Fin.init x then
        if ∀ i : Fin k, x i.castSucc = true then
          (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
            (fun _ ↦ y (Fin.last k)) (fun _ ↦ x (Fin.last k))
        else if y (Fin.last k) = x (Fin.last k) then 1 else 0
      else 0 := by rfl

/-! ### State-Preparation Specification (Section 2.1, Equation 1) -/

/-- Extract the persistent ancilla bits (first `a_p` wires) from a register of `a_p + n + a_c`
qubits. -/
def persBits {a_c a_p n : ℕ} (y : Fin (a_p + n + a_c) → Bool) : Fin a_p → Bool :=
  fun i ↦ y (Fin.castAdd a_c (Fin.castAdd n i))

/-- Extract the data register bits (middle `n` wires) from `a_p + n + a_c` qubits. -/
def dataBits {a_c a_p n : ℕ} (y : Fin (a_p + n + a_c) → Bool) : Fin n → Bool :=
  fun i ↦ y (Fin.castAdd a_c (Fin.natAdd a_p i))

/-- Extract the clean ancilla bits (last `a_c` wires) from `a_p + n + a_c` qubits. -/
def cleanBits {a_c a_p n : ℕ} (y : Fin (a_p + n + a_c) → Bool) : Fin a_c → Bool :=
  fun i ↦ y (Fin.natAdd (a_p + n) i)

/-- Extract the combined `(a_p + n)`-qubit persistent-ancilla + data register bits. -/
def persDataBits {a_c a_p n : ℕ} (y : Fin (a_p + n + a_c) → Bool) : Fin (a_p + n) → Bool :=
  fun i ↦ y (Fin.castAdd a_c i)

/-- Combine clean, persistent, and data bit strings into a single `(a_p + n + a_c)`-bit string
(ordered as persistent ancilla, data, then clean ancilla, so `a_c = 0` yields `Fin (a_p + n)`
definitionally). -/
def joinRegister {a_c a_p n : ℕ} (c : Fin a_c → Bool) (p : Fin a_p → Bool)
    (d : Fin n → Bool) : Fin (a_p + n + a_c) → Bool :=
  Fin.append (Fin.append p d) c

/-- Combine persistent ancilla and data bit strings into an `(a_p + n)`-bit string. -/
def joinPersData {a_p n : ℕ} (p : Fin a_p → Bool) (d : Fin n → Bool) : Fin (a_p + n) → Bool :=
  Fin.append p d

/-- Equivalence splitting `Fin (a_p + n + a_c) → Bool` into clean, persistent, and data
registers. -/
def registerEquiv (a_c a_p n : ℕ) :
    (Fin (a_p + n + a_c) → Bool) ≃ (Fin a_c → Bool) × (Fin a_p → Bool) × (Fin n → Bool) where
  toFun y := (cleanBits y, persBits y, dataBits y)
  invFun t := joinRegister t.1 t.2.1 t.2.2
  left_inv y := by
    ext i
    dsimp only [joinRegister]
    by_cases h1 : i.1 < a_p + n
    · have hi : i = Fin.castAdd a_c ⟨i.1, h1⟩ := Fin.ext rfl
      rw [hi, Fin.append_left]
      by_cases h2 : i.1 < a_p
      · have hi2 : (⟨i.1, h1⟩ : Fin (a_p + n)) = Fin.castAdd n ⟨i.1, h2⟩ := Fin.ext rfl
        rw [hi2, Fin.append_left]; rfl
      · have hi2 : (⟨i.1, h1⟩ : Fin (a_p + n)) = Fin.natAdd a_p ⟨i.1 - a_p, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hi2, Fin.append_right]; rfl
    · have hi : i = Fin.natAdd (a_p + n) ⟨i.1 - (a_p + n), by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hi, Fin.append_right]; rfl
  right_inv t := by
    rcases t with ⟨c, p, d⟩
    ext i
    · simp [cleanBits, joinRegister]
    · simp [persBits, joinRegister]
    · simp [dataBits, joinRegister]

@[simp]
theorem registerEquiv_apply {a_c a_p n : ℕ} (y : Fin (a_p + n + a_c) → Bool) :
    registerEquiv a_c a_p n y = (cleanBits y, persBits y, dataBits y) := by rfl

@[simp]
theorem registerEquiv_symm_apply {a_c a_p n : ℕ}
    (t : (Fin a_c → Bool) × (Fin a_p → Bool) × (Fin n → Bool)) :
    (registerEquiv a_c a_p n).symm t = joinRegister t.1 t.2.1 t.2.2 := by rfl

/-- Equivalence splitting `Fin (a_p + n) → Bool` into persistent ancilla and data registers. -/
def persDataEquiv (a_p n : ℕ) :
    (Fin (a_p + n) → Bool) ≃ (Fin a_p → Bool) × (Fin n → Bool) where
  toFun y := (fun i ↦ y (Fin.castAdd n i), fun i ↦ y (Fin.natAdd a_p i))
  invFun t := joinPersData t.1 t.2
  left_inv y := by
    ext i
    dsimp only [joinPersData]
    by_cases h : i.1 < a_p
    · have hi : i = Fin.castAdd n ⟨i.1, h⟩ := Fin.ext rfl
      rw [hi, Fin.append_left]
    · have hi : i = Fin.natAdd a_p ⟨i.1 - a_p, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hi, Fin.append_right]
  right_inv t := by
    rcases t with ⟨p, d⟩
    ext i
    · simp [joinPersData]
    · simp [joinPersData]

@[simp]
theorem cleanBits_joinRegister {a_c a_p n : ℕ} (c : Fin a_c → Bool) (p : Fin a_p → Bool)
    (d : Fin n → Bool) : cleanBits (joinRegister c p d) = c := by
  ext i; simp [cleanBits, joinRegister]

@[simp]
theorem persBits_joinRegister {a_c a_p n : ℕ} (c : Fin a_c → Bool) (p : Fin a_p → Bool)
    (d : Fin n → Bool) : persBits (joinRegister c p d) = p := by
  ext i; simp [persBits, joinRegister]

@[simp]
theorem dataBits_joinRegister {a_c a_p n : ℕ} (c : Fin a_c → Bool) (p : Fin a_p → Bool)
    (d : Fin n → Bool) : dataBits (joinRegister c p d) = d := by
  ext i; simp [dataBits, joinRegister]

@[simp]
theorem persDataBits_joinRegister {a_c a_p n : ℕ} (c : Fin a_c → Bool) (p : Fin a_p → Bool)
    (d : Fin n → Bool) : persDataBits (joinRegister c p d) = joinPersData p d := by
  ext i; simp [persDataBits, joinRegister, joinPersData]

/-- A circuit `C` on `a_p + n + a_c` qubits is a **state-preparation circuit** for normalized
`n`-qubit state `ψ` with subnormalization factor `γ`, using `a_c` clean ancillas and `a_p`
persistent ancillas (Equation 1, `main.tex:75`), when
`C |0⟩^{⊗(a_p + n + a_c)} = (γ |0⟩^{⊗a_p} |ψ⟩ + √(1 - |γ|²) |g⟩) ⊗ |0⟩^{⊗a_c}`
for an `(a_p + n)`-qubit garbage state `|g⟩` supported strictly on persistent ancilla `≠ 0^{a_p}`
(and normalized whenever `‖γ‖ < 1`). -/
def IsStatePreparation {a_c a_p n : ℕ} (C : Circuit (a_p + n + a_c))
    (γ : ℂ) (ψ : Qubits n) : Prop :=
  ‖ψ‖ = 1 ∧ ‖γ‖ ≤ 1 ∧
    ∃ g : Qubits (a_p + n),
      (∀ z : Fin (a_p + n) → Bool, (∀ i : Fin a_p, z (Fin.castAdd n i) = false) → g.ofLp z = 0) ∧
      (‖γ‖ < 1 → ‖g‖ = 1) ∧
      ∀ y : Fin (a_p + n + a_c) → Bool,
        (C.run (fun _ ↦ false)).ofLp y =
          if cleanBits y = fun _ ↦ false then
            (if persBits y = fun _ ↦ false then γ * ψ.ofLp (dataBits y) else 0) +
              (Real.sqrt (1 - ‖γ‖ ^ 2) : ℂ) * g.ofLp (persDataBits y)
          else 0

/-- Public destructor for `IsStatePreparation`. -/
theorem IsStatePreparation.destruct {a_c a_p n : ℕ} {C : Circuit (a_p + n + a_c)}
    {γ : ℂ} {ψ : Qubits n} (h : IsStatePreparation C γ ψ) :
    ‖ψ‖ = 1 ∧ ‖γ‖ ≤ 1 ∧
      ∃ g : Qubits (a_p + n),
        (∀ z : Fin (a_p + n) → Bool, (∀ i : Fin a_p, z (Fin.castAdd n i) = false) → g.ofLp z = 0) ∧
        (‖γ‖ < 1 → ‖g‖ = 1) ∧
        ∀ y : Fin (a_p + n + a_c) → Bool,
          (C.run (fun _ ↦ false)).ofLp y =
            if cleanBits y = fun _ ↦ false then
              (if persBits y = fun _ ↦ false then γ * ψ.ofLp (dataBits y) else 0) +
                (Real.sqrt (1 - ‖γ‖ ^ 2) : ℂ) * g.ofLp (persDataBits y)
            else 0 := by
  exact h

/-- Helper constructor for `IsStatePreparation`: if `C |0⟩` leaves all clean ancillas in `|0⟩` and
has amplitude `γ · ψ(d)` whenever all clean and persistent ancillas are `|0⟩` (with `‖ψ‖ = 1`),
then `‖γ‖ ≤ 1` and there exists a canonical orthogonal garbage state `g` satisfying Equation 1. -/
theorem isStatePreparation_of_postselect {a_c a_p n : ℕ} {C : Circuit (a_p + n + a_c)}
    {γ : ℂ} {ψ : Qubits n} (hψ : ‖ψ‖ = 1)
    (hclean : ∀ y, cleanBits y ≠ (fun _ ↦ false) → (C.run (fun _ ↦ false)).ofLp y = 0)
    (hpost : ∀ d : Fin n → Bool,
      (C.run (fun _ ↦ false)).ofLp (joinRegister (fun _ ↦ false) (fun _ ↦ false) d) =
        γ * ψ.ofLp d) :
    IsStatePreparation C γ ψ := by
  let out := C.run (fun _ ↦ false)
  have hout_norm : ‖out‖ ^ 2 = 1 := by
    rw [Circuit.norm_run]; norm_num
  have hnorm_sq : ∑ y : Fin (a_p + n + a_c) → Bool, ‖out.ofLp y‖ ^ 2 = 1 := by
    simpa [EuclideanSpace.norm_sq_eq] using hout_norm
  have hsplit_sum :
      (∑ y : Fin (a_p + n + a_c) → Bool, ‖out.ofLp y‖ ^ 2) =
      ∑ p : Fin a_p → Bool, ∑ d : Fin n → Bool,
        ‖out.ofLp (joinRegister (fun _ ↦ false) p d)‖ ^ 2 := by
    rw [Fintype.sum_equiv (registerEquiv a_c a_p n)
      (fun y ↦ ‖out.ofLp y‖ ^ 2)
      (fun t ↦ ‖out.ofLp (joinRegister t.1 t.2.1 t.2.2)‖ ^ 2)
      (fun y ↦ by
        conv_lhs => rw [← (registerEquiv a_c a_p n).symm_apply_apply y]
        rfl)]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (fun _ : Fin a_c ↦ false)]
    · rw [Fintype.sum_prod_type]
    · intro c _ hc
      refine Finset.sum_eq_zero fun pd _ ↦ ?_
      have h0 : out.ofLp (joinRegister c pd.1 pd.2) = 0 :=
        hclean _ (by simpa using hc)
      simp [h0]
    · intro h; exact absurd (mem_univ _) h
  rw [hsplit_sum] at hnorm_sq
  have hzero_branch :
      ∑ d : Fin n → Bool, ‖out.ofLp (joinRegister (fun _ ↦ false) (fun _ ↦ false) d)‖ ^ 2 =
        ‖γ‖ ^ 2 := by
    have hψ_sq : ∑ d : Fin n → Bool, ‖ψ.ofLp d‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, hψ, one_pow]
    calc ∑ d, ‖out.ofLp (joinRegister (fun _ ↦ false) (fun _ ↦ false) d)‖ ^ 2
        = ∑ d, ‖γ * ψ.ofLp d‖ ^ 2 := Finset.sum_congr rfl fun d _ ↦ by rw [hpost d]
      _ = ∑ d, ‖γ‖ ^ 2 * ‖ψ.ofLp d‖ ^ 2 := Finset.sum_congr rfl fun d _ ↦ by
          rw [norm_mul, mul_pow]
      _ = ‖γ‖ ^ 2 * ∑ d, ‖ψ.ofLp d‖ ^ 2 := by rw [← Finset.mul_sum]
      _ = ‖γ‖ ^ 2 := by rw [hψ_sq, mul_one]
  let r : Qubits (a_p + n) := WithLp.toLp 2 fun z ↦
    if (persDataEquiv a_p n z).1 = fun _ ↦ false then 0
    else out.ofLp (joinRegister (fun _ ↦ false) (persDataEquiv a_p n z).1 (persDataEquiv a_p n z).2)
  have hr_norm_sq : ‖r‖ ^ 2 = 1 - ‖γ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hreq : (∑ z : Fin (a_p + n) → Bool, ‖r.ofLp z‖ ^ 2) =
        ∑ p : Fin a_p → Bool, ∑ d : Fin n → Bool,
          if p = fun _ ↦ false then 0
          else ‖out.ofLp (joinRegister (fun _ ↦ false) p d)‖ ^ 2 := by
      rw [Fintype.sum_equiv (persDataEquiv a_p n)
        (fun z ↦ ‖r.ofLp z‖ ^ 2)
        (fun t ↦ if t.1 = fun _ ↦ false then 0
          else ‖out.ofLp (joinRegister (fun _ ↦ false) t.1 t.2)‖ ^ 2)
        (fun z ↦ by
          dsimp only [r]
          split_ifs <;> simp)]
      rw [Fintype.sum_prod_type]
    rw [hreq]
    have hsum_split := Finset.add_sum_erase (univ : Finset (Fin a_p → Bool))
      (fun p ↦ ∑ d : Fin n → Bool, ‖out.ofLp (joinRegister (fun _ ↦ false) p d)‖ ^ 2)
      (mem_univ (fun _ ↦ false))
    have hrest :
        (∑ p : Fin a_p → Bool, ∑ d : Fin n → Bool,
          if p = fun _ ↦ false then 0
          else ‖out.ofLp (joinRegister (fun _ ↦ false) p d)‖ ^ 2) =
        ∑ p ∈ univ.erase (fun _ ↦ false),
          ∑ d : Fin n → Bool, ‖out.ofLp (joinRegister (fun _ ↦ false) p d)‖ ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (mem_univ (fun _ ↦ false))]
      simp only [↓reduceIte, Finset.sum_const_zero, zero_add]
      refine Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun d _ ↦ ?_
      simp [Finset.ne_of_mem_erase hp]
    rw [hrest]
    linarith
  have hγ_sq_le : ‖γ‖ ^ 2 ≤ 1 := by
    have : 0 ≤ ‖r‖ ^ 2 := sq_nonneg _
    linarith
  have hγ_le : ‖γ‖ ≤ 1 := by
    nlinarith [norm_nonneg γ]
  refine ⟨hψ, hγ_le, ?_⟩
  by_cases hlt : ‖γ‖ < 1
  · have hs_pos : 0 < Real.sqrt (1 - ‖γ‖ ^ 2) :=
      Real.sqrt_pos.mpr (by nlinarith [norm_nonneg γ])
    let s : ℝ := Real.sqrt (1 - ‖γ‖ ^ 2)
    let g : Qubits (a_p + n) := ((s⁻¹ : ℝ) : ℂ) • r
    refine ⟨g, ?_, ?_, ?_⟩
    · intro z hz
      have hfst : (persDataEquiv a_p n z).1 = fun _ ↦ false := funext hz
      simp [g, r, hfst]
    · intro _
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le)]
      have hr_norm : ‖r‖ = s := by
        rw [← Real.sqrt_sq (norm_nonneg r), hr_norm_sq]
      rw [hr_norm, inv_mul_cancel₀ hs_pos.ne']
    · intro y
      by_cases hc : cleanBits y = fun _ ↦ false
      · simp only [hc, ↓reduceIte]
        have hy_eq : y = joinRegister (fun _ ↦ false) (persBits y) (dataBits y) := by
          have := (registerEquiv a_c a_p n).symm_apply_apply y
          simpa [registerEquiv, hc] using this.symm
        by_cases hp : persBits y = fun _ ↦ false
        · have hz0 : (persDataEquiv a_p n (persDataBits y)).1 = fun _ ↦ false := by
            conv_lhs => rw [hy_eq]
            rw [persDataBits_joinRegister]
            simpa [persDataEquiv, joinPersData] using hp
          simp only [hp, ↓reduceIte, g, r, hz0, PiLp.smul_apply, smul_eq_mul, mul_zero, add_zero]
          conv_lhs => rw [hy_eq, hp]
          exact hpost (dataBits y)
        · have hpd : persDataBits y = joinPersData (persBits y) (dataBits y) := by
            conv_lhs => rw [hy_eq]
            exact persDataBits_joinRegister _ _ _
          have hfst : (persDataEquiv a_p n (persDataBits y)).1 = persBits y := by
            rw [hpd]; exact congrArg Prod.fst ((persDataEquiv a_p n).right_inv (persBits y,
              dataBits y))
          have hsnd : (persDataEquiv a_p n (persDataBits y)).2 = dataBits y := by
            rw [hpd]; exact congrArg Prod.snd ((persDataEquiv a_p n).right_inv (persBits y,
              dataBits y))
          simp only [hp, ↓reduceIte, zero_add, g, r, hfst, hsnd, PiLp.smul_apply, smul_eq_mul]
          have hcancel : (s : ℂ) * ((s⁻¹ : ℝ) : ℂ) = 1 := by
            exact_mod_cast mul_inv_cancel₀ hs_pos.ne'
          calc out.ofLp y
              = out.ofLp (joinRegister (fun _ ↦ false) (persBits y) (dataBits y)) := by rw [← hy_eq]
            _ = ((s : ℂ) * ((s⁻¹ : ℝ) : ℂ)) *
                  out.ofLp (joinRegister (fun _ ↦ false) (persBits y) (dataBits y)) := by
                rw [hcancel, one_mul]
            _ = (s : ℂ) * (((s⁻¹ : ℝ) : ℂ) *
                  out.ofLp (joinRegister (fun _ ↦ false) (persBits y) (dataBits y))) := by ring
      · simp only [hc, ↓reduceIte]
        exact hclean y hc
  · have hγ_eq : ‖γ‖ = 1 := le_antisymm hγ_le (not_lt.mp hlt)
    have hr_zero : r = 0 := by
      have : ‖r‖ ^ 2 = 0 := by rw [hr_norm_sq, hγ_eq]; norm_num
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)
    refine ⟨0, fun _ _ ↦ rfl, fun h ↦ absurd h hlt, ?_⟩
    intro y
    by_cases hc : cleanBits y = fun _ ↦ false
    · simp only [hc, ↓reduceIte, hγ_eq, one_pow, sub_self, Real.sqrt_zero, Complex.ofReal_zero,
        zero_mul, add_zero]
      have hy_eq : y = joinRegister (fun _ ↦ false) (persBits y) (dataBits y) := by
        have := (registerEquiv a_c a_p n).symm_apply_apply y
        simpa [registerEquiv, hc] using this.symm
      by_cases hp : persBits y = fun _ ↦ false
      · simp only [hp, ↓reduceIte]
        conv_lhs => rw [hy_eq, hp]
        exact hpost (dataBits y)
      · simp only [hp, ↓reduceIte]
        have hr_at := congrFun (congrArg WithLp.ofLp hr_zero)
          (joinPersData (persBits y) (dataBits y))
        have hfst : (persDataEquiv a_p n (joinPersData (persBits y) (dataBits y))).1 = persBits y :=
          congrArg Prod.fst ((persDataEquiv a_p n).right_inv (persBits y, dataBits y))
        have hsnd : (persDataEquiv a_p n (joinPersData (persBits y) (dataBits y))).2 = dataBits y :=
          congrArg Prod.snd ((persDataEquiv a_p n).right_inv (persBits y, dataBits y))
        simp only [r, hfst, hsnd, hp, ↓reduceIte, PiLp.zero_apply] at hr_at
        conv_lhs => rw [hy_eq]
        exact hr_at
    · simp only [hc, ↓reduceIte]
      exact hclean y hc

/-- Reindex a circuit along an equality of qubit counts `m = n`. -/
noncomputable def castCircuit {m n : ℕ} (h : m = n) (C : Circuit m) : Circuit n :=
  h ▸ C

theorem castCircuit_run {m n : ℕ} (h : m = n) (C : Circuit m) (y : Fin n → Bool) :
    ((castCircuit h C).run (fun _ ↦ false)).ofLp y =
      (C.run (fun _ ↦ false)).ofLp (fun i ↦ y (Fin.cast h i)) := by
  subst h
  rfl

theorem castCircuit_length {m n : ℕ} (h : m = n) (C : Circuit m) :
    (castCircuit h C).length = C.length := by
  subst h
  rfl

/-- Any zero-ancilla circuit `C : Circuit n` satisfying `C.run (fun _ ↦ false) = ψ` is a
state-preparation circuit with `a_c = 0`, `a_p = 0`, and subnormalization `γ = 1`. -/
theorem isStatePreparation_of_run_eq {n : ℕ} {C : Circuit n} {ψ : Qubits n}
    (hrun : C.run (fun _ ↦ false) = ψ) :
    IsStatePreparation (a_c := 0) (a_p := 0) (castCircuit (Nat.zero_add n).symm C) 1 ψ := by
  have hψ : ‖ψ‖ = 1 := by rw [← hrun]; exact Circuit.norm_run C _
  refine isStatePreparation_of_postselect hψ (fun y hc ↦ absurd (Subsingleton.elim _ _) hc) ?_
  intro d
  rw [castCircuit_run, hrun, one_mul]
  refine congrArg ψ.ofLp (funext fun i ↦ ?_)
  have hi : Fin.cast (Nat.zero_add n).symm i = Fin.castAdd 0 (Fin.natAdd 0 i) :=
    Fin.ext (by simp)
  rw [hi, joinRegister, Fin.append_left, Fin.append_right]

/-! ### Target Quantum States (Equations 8, 10, 13) -/

/-- The normalized complex degree-`d` monomial phase state
`|\psi⟩ = 2^{-n/2} ∑_{x=0}^{2^n - 1} e^{i α x^d} |x⟩` (Equation 8, `main.tex:159`). -/
noncomputable def polyPhaseState (n : ℕ) (α : ℝ) (d : ℕ) : Qubits n :=
  WithLp.toLp 2 fun x ↦
    (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((α * ((natOfBits x : ℝ) ^ d) : ℝ) : ℂ))

theorem norm_polyPhaseState (n : ℕ) (α : ℝ) (d : ℕ) : ‖polyPhaseState n α d‖ = 1 := by
  have hsq : ‖polyPhaseState n α d‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hpos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
    have hinv : (Real.sqrt (2 ^ n : ℝ))⁻¹ ^ 2 = (2 ^ n : ℝ)⁻¹ := by
      rw [inv_pow, Real.sq_sqrt hpos.le]
    have hterm : ∀ x : Fin n → Bool,
        ‖(polyPhaseState n α d).ofLp x‖ ^ 2 = (2 ^ n : ℝ)⁻¹ := by
      intro x
      simp only [polyPhaseState, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
        Complex.norm_exp_I_mul_ofReal, mul_one, hinv]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_inv_cancel₀ hpos.ne']
  nlinarith [norm_nonneg (polyPhaseState n α d)]

/-- Normalization constant `Z_exp(n, α) = ∑_{x=0}^{2^n-1} α^{2x}` for the exponential state. -/
noncomputable def expStateNormSq (n : ℕ) (α : ℝ) : ℝ :=
  ∑ x : Fin n → Bool, (α ^ natOfBits x) ^ 2

theorem expStateNormSq_eq_prod (n : ℕ) (α : ℝ) :
    expStateNormSq n α = ∏ j : Fin n, (1 + α ^ (2 ^ ((j : ℕ) + 1))) := by
  induction n with
  | zero =>
    simp [expStateNormSq, natOfBits]
  | succ n ih =>
    unfold expStateNormSq
    let split : (Fin (n + 1) → Bool) ≃ (Fin n → Bool) × Bool :=
      { toFun := fun x ↦ (Fin.init x, x (Fin.last n))
        invFun := fun p ↦ Fin.snoc p.1 p.2
        left_inv := Fin.snoc_init_self
        right_inv := fun ⟨u, b⟩ ↦ by simp }
    rw [Fintype.sum_equiv split (fun x ↦ (α ^ natOfBits x) ^ 2)
      (fun p ↦ (α ^ (natOfBits p.1 + 2 ^ n * bitNat p.2)) ^ 2)
      (fun x ↦ by rw [natOfBits_succ]; rfl)]
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, bitNat_true, bitNat_false, mul_one, mul_zero, add_zero]
    have hpull : ∀ u : Fin n → Bool,
        (α ^ (natOfBits u + 2 ^ n)) ^ 2 + (α ^ natOfBits u) ^ 2 =
          (α ^ natOfBits u) ^ 2 * (1 + α ^ (2 ^ (n + 1))) := by
      intro u
      have h2 : (α ^ (2 ^ n)) ^ 2 = α ^ (2 ^ (n + 1)) := by
        rw [← pow_mul, ← pow_succ]
      rw [pow_add, mul_pow, h2]
      ring
    simp_rw [hpull, ← Finset.sum_mul]
    change expStateNormSq n α * (1 + α ^ (2 ^ (n + 1))) = _
    rw [ih, Fin.prod_univ_castSucc]
    rfl

theorem expStateNormSq_pos (n : ℕ) (α : ℝ) : 0 < expStateNormSq n α := by
  rw [expStateNormSq_eq_prod]
  refine Finset.prod_pos fun j _ ↦ ?_
  have hpow : 0 ≤ α ^ (2 ^ ((j : ℕ) + 1)) := by
    rw [pow_succ, pow_mul]
    exact sq_nonneg _
  linarith

/-- The normalized real exponential state `|\psi⟩ ∝ ∑_{x=0}^{2^n - 1} α^x |x⟩`
(Equation 10, `main.tex:187`). -/
noncomputable def expState (n : ℕ) (α : ℝ) : Qubits n :=
  WithLp.toLp 2 fun x ↦
    (((Real.sqrt (expStateNormSq n α))⁻¹ * α ^ natOfBits x : ℝ) : ℂ)

theorem norm_expState (n : ℕ) (α : ℝ) : ‖expState n α‖ = 1 := by
  have hpos := expStateNormSq_pos n α
  have hsq : ‖expState n α‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [expState, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, inv_pow,
      Real.sq_sqrt hpos.le, ← Finset.mul_sum]
    change (expStateNormSq n α)⁻¹ * expStateNormSq n α = 1
    exact inv_mul_cancel₀ hpos.ne'
  nlinarith [norm_nonneg (expState n α)]

/-- Unnormalized half-Gaussian state `∑_{x=0}^{2^m - 1} α^{x²} |x⟩`. -/
noncomputable def halfGaussianUnnorm (m : ℕ) (α : ℝ) : Qubits m :=
  WithLp.toLp 2 fun x ↦ ((α ^ (natOfBits x ^ 2) : ℝ) : ℂ)

theorem halfGaussianUnnorm_norm_sq_pos (m : ℕ) (α : ℝ) :
    0 < ‖halfGaussianUnnorm m α‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨fun _ ↦ false, mem_univ _, ?_⟩
  simp [halfGaussianUnnorm, natOfBits_all_false]

/-- Normalized half-Gaussian state `|\psi⟩ ∝ ∑_{x=0}^{2^m - 1} α^{x²} |x⟩`
(Section 3.4, Figure 6, `main.tex:212`). -/
noncomputable def halfGaussianState (m : ℕ) (α : ℝ) : Qubits m :=
  ((‖halfGaussianUnnorm m α‖⁻¹ : ℝ) : ℂ) • halfGaussianUnnorm m α

theorem norm_halfGaussianState (m : ℕ) (α : ℝ) : ‖halfGaussianState m α‖ = 1 := by
  have hpos : 0 < ‖halfGaussianUnnorm m α‖ := by
    nlinarith [halfGaussianUnnorm_norm_sq_pos m α, norm_nonneg (halfGaussianUnnorm m α)]
  rw [halfGaussianState, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
    inv_mul_cancel₀ hpos.ne']

/-- Unnormalized full symmetric `n`-qubit Gaussian state
`∑_{x=0}^{2^n - 1} α^{(x - (2^n - 1)/2)²} |x⟩` (Equation 13, `main.tex:219`). -/
noncomputable def gaussianUnnorm (n : ℕ) (α : ℝ) : Qubits n :=
  WithLp.toLp 2 fun x ↦
    ((α ^ (((natOfBits x : ℝ) - ((2 ^ n : ℝ) - 1) / 2) ^ 2) : ℝ) : ℂ)

theorem gaussianUnnorm_norm_sq_pos {n : ℕ} {α : ℝ} (hα : 0 < α) :
    0 < ‖gaussianUnnorm n α‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨fun _ ↦ false, mem_univ _, ?_⟩
  simp only [gaussianUnnorm, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  exact pow_pos (Real.rpow_pos_of_pos hα _) 2

/-- Normalized full symmetric `n`-qubit Gaussian state
`|\psi⟩ ∝ ∑_{x=0}^{2^n - 1} α^{(x - (2^n - 1)/2)²} |x⟩` (Equation 13, `main.tex:219`). -/
noncomputable def gaussianState (n : ℕ) (α : ℝ) : Qubits n :=
  ((‖gaussianUnnorm n α‖⁻¹ : ℝ) : ℂ) • gaussianUnnorm n α

theorem norm_gaussianState {n : ℕ} {α : ℝ} (hα : 0 < α) : ‖gaussianState n α‖ = 1 := by
  have hpos : 0 < ‖gaussianUnnorm n α‖ := by
    nlinarith [gaussianUnnorm_norm_sq_pos (n := n) hα, norm_nonneg (gaussianUnnorm n α)]
  rw [gaussianState, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
    inv_mul_cancel₀ hpos.ne']

/-- Semantic sum formula for `natOfBits` (Equation 5, `main.tex:136`). -/
theorem natOfBits_eq_sum {n : ℕ} (x : Fin n → Bool) :
    natOfBits x = ∑ j : Fin n, 2 ^ (j : ℕ) * bitNat (x j) := by rfl

/-- Membership characterization for `strictPairs n`. -/
theorem mem_strictPairs {n : ℕ} {p : Fin n × Fin n} :
    p ∈ strictPairs n ↔ p.1 < p.2 := by
  simp [strictPairs]

/-- Evaluation of `subsetBitProd` as a `0`/`1` indicator. -/
theorem subsetBitProd_apply {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) :
    subsetBitProd S x = if ∀ j ∈ S, x j = true then 1 else 0 := by rfl

/-- `aGateOfRatio r` is `R_y(2 arctan r)`. -/
theorem aGateOfRatio_eq_ry (r : ℝ) : aGateOfRatio r = ryGate (2 * Real.arctan r) := by rfl

/-- `aGate α m` specializes `aGateOfRatio` to `r = α^(2^m)`. -/
theorem aGate_eq_ofRatio (α : ℝ) (m : ℕ) : aGate α m = aGateOfRatio (α ^ (2 ^ m)) := by rfl

/-- `aGateReal α s` specializes `aGateOfRatio` to `r = α^(2^s)`. -/
theorem aGateReal_eq_ofRatio (α s : ℝ) :
    aGateReal α s = aGateOfRatio (α ^ ((2 : ℝ) ^ s)) := by rfl

/-- `bGateOfCos c` is `R_y(2 arccos c)`. -/
theorem bGateOfCos_eq_ry (c : ℝ) : bGateOfCos c = ryGate (2 * Real.arccos c) := by rfl

/-- `bGate α m` specializes `bGateOfCos` to `c = α^(2^m)`. -/
theorem bGate_eq_ofCos (α : ℝ) (m : ℕ) : bGate α m = bGateOfCos (α ^ (2 ^ m)) := by rfl

/-- `zGate α m` is `phaseGate (α * 2^m)`. -/
theorem zGate_eq_phase (α : ℝ) (m : ℕ) : zGate α m = phaseGate (α * (2 ^ m : ℕ)) := by rfl

/-- `cbGate α m` is the target-first controlled `bGate α m`. -/
theorem cbGate_eq_controlled (α : ℝ) (m : ℕ) :
    cbGate α m = targetFirstControlled (bGate α m) := by rfl

/-- `openCnot` as an involutive classical reversible gate. -/
theorem openCnot_eq_ofInvolutive :
    openCnot = Gate.ofInvolutive (fun x : Fin 2 → Bool ↦ Function.update x 1 (x 1 ^^ !x 0))
      (fun x ↦ by funext i; fin_cases i <;> simp [Function.update]) := by rfl

/-- Left projection of `joinPersData`. -/
@[simp]
theorem joinPersData_castAdd {a_p n : ℕ} (p : Fin a_p → Bool) (d : Fin n → Bool) (i : Fin a_p) :
    joinPersData p d (Fin.castAdd n i) = p i := by
  simp [joinPersData]

/-- Right projection of `joinPersData`. -/
@[simp]
theorem joinPersData_natAdd {a_p n : ℕ} (p : Fin a_p → Bool) (d : Fin n → Bool) (i : Fin n) :
    joinPersData p d (Fin.natAdd a_p i) = d i := by
  simp [joinPersData]

/-- `joinRegister` with `a_c = 0` equals `Fin.append p d` (definitionally on `Fin (a + n)`). -/
theorem joinRegister_zero_clean {a n : ℕ} (p : Fin a → Bool) (d : Fin n → Bool) :
    joinRegister (fun _ : Fin 0 ↦ false) p d = Fin.append p d := by
  ext i
  have hi : i = Fin.castAdd 0 i := Fin.ext rfl
  conv_lhs => rw [joinRegister, hi, Fin.append_left]

/-- Entry formula for `polyPhaseState`. -/
theorem polyPhaseState_apply (n : ℕ) (α : ℝ) (d : ℕ) (x : Fin n → Bool) :
    (polyPhaseState n α d).ofLp x =
      (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((α * ((natOfBits x : ℝ) ^ d) : ℝ) : ℂ)) := by rfl

/-- Entry formula for `expState`. -/
theorem expState_apply (n : ℕ) (α : ℝ) (x : Fin n → Bool) :
    (expState n α).ofLp x =
      (((Real.sqrt (expStateNormSq n α))⁻¹ * α ^ natOfBits x : ℝ) : ℂ) := by rfl

/-- Entry formula for `halfGaussianUnnorm`. -/
theorem halfGaussianUnnorm_apply (m : ℕ) (α : ℝ) (x : Fin m → Bool) :
    (halfGaussianUnnorm m α).ofLp x = ((α ^ (natOfBits x ^ 2) : ℝ) : ℂ) := by rfl

/-- Entry formula for `halfGaussianState`. -/
theorem halfGaussianState_apply (m : ℕ) (α : ℝ) (x : Fin m → Bool) :
    (halfGaussianState m α).ofLp x =
      ((‖halfGaussianUnnorm m α‖⁻¹ : ℝ) : ℂ) * ((α ^ (natOfBits x ^ 2) : ℝ) : ℂ) := by rfl

/-- Entry formula for `gaussianUnnorm`. -/
theorem gaussianUnnorm_apply (n : ℕ) (α : ℝ) (x : Fin n → Bool) :
    (gaussianUnnorm n α).ofLp x =
      ((α ^ (((natOfBits x : ℝ) - ((2 ^ n : ℝ) - 1) / 2) ^ 2) : ℝ) : ℂ) := by rfl

/-- Entry formula for `gaussianState`. -/
theorem gaussianState_apply (n : ℕ) (α : ℝ) (x : Fin n → Bool) :
    (gaussianState n α).ofLp x =
      ((‖gaussianUnnorm n α‖⁻¹ : ℝ) : ℂ) *
        ((α ^ (((natOfBits x : ℝ) - ((2 ^ n : ℝ) - 1) / 2) ^ 2) : ℝ) : ℂ) := by rfl

attribute [nolint defsWithUnderscore] bitNat natOfBits bitsOfNat bitsFinEquiv strictPairs
  polyBinaryCoeff subsetBitProd boundedNonemptySubsets ryMatrix ryGate aGateOfRatio aGateReal
  aGate bGate bGateOfCos phaseGateMatrix phaseGate zGate openCnot targetFirstControlled cbGate
  doublyControlled multiControlledPhase multiControlled persBits dataBits cleanBits persDataBits
  joinRegister joinPersData registerEquiv persDataEquiv IsStatePreparation castCircuit
  polyPhaseState expStateNormSq expState halfGaussianUnnorm halfGaussianState gaussianUnnorm
  gaussianState

end Papers.arxiv_2508_03987
