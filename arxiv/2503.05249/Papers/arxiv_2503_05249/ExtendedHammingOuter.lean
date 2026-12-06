module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: En-Jui Chang, "Quantum dual extended
   Hamming code immune to collective coherent errors", arXiv:2503.05249 (v1),
   https://arxiv.org/abs/2503.05249v1, DOI: https://doi.org/10.1103/qzd2-b2mx. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_05249.StabilizerGenerators
public import PaperLib.InformationTheory.Coding.BinaryHamming

import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# Outer Combined Extended Hamming Stabilizer Code

Formalization of the outer stabilizer code construction in Section II.B of `arXiv:2503.05249v1`:
1. Counterexample showing the literal Eq. (4b) product covers all qubits `0 ≤ q < 2^r`.
2. Repaired outer `X`- and `Z`-masks `outerXMask` and `outerZMask` (`2 * j * 2^{r-i} + k`,
   equivalently `(q / 2^{r-i}) % 2 = 0`) and bit-reversal identity `outerZMask_eq_rev`.
3. Affine isomorphism with `(TauCeti.extendedBinaryHammingCode r)⊥` via `finPowTwoEquivBitVec`
   and `outerXMaskBitVec`, yielding `ZMod 2`-independence, `outerXMask_parity_even`, and
   `outerXMask_not_singleton` (`2 ≤ r`).
4. Outer `[[2^r, 2^r - (r + 1), 2]]` stabilizer code `outerCode r hr` with exact stabilizer
   order, codespace dimension, and distance `2` (`2 ≤ r`).

## Source correspondence

- `arxiv.tex`, Section II.B (`Classical extended Hamming code`,
  lines 268-290, Eqs. (4a)-(6)) (formalized for `arXiv:2503.05249v1`).

## Formalization Notes

- In `arXiv:2503.05249v1`, Eqs. (4b) and (5b) (lines 273, 280) sum `j ∈ {0, ..., 2^i - 1}` and
  `k ∈ {0, ..., 2^{r-i} - 1}` at `j * 2^{r-i} + k`, which hits all `2^r` qubits for `i ≤ r`
  (`literalOuterXMask_eq_true`) and forces `g_1^X = g_2^X` for `r ≥ 2`
  (`literalOuterXMask_degenerate`). Restricting `j < 2^{i-1}` at `2 * j * 2^{r-i} + k` restores
  the extended Hamming parity checks and matches the `r = 2` generators in Eqs. (8b)-(8c).
-/

public section

namespace Papers.arxiv_2503_05249

open Finset QuantumInformation TauCeti

private lemma two_pow_eq_two_mul_pred {r : ℕ} (hr : 1 ≤ r) : 2 ^ r = 2 * 2 ^ (r - 1) := by
  rw [← pow_succ', Nat.sub_add_cancel hr]

private lemma single_one_dotProduct {r : ℕ} (j : Fin r) (x : Fin r → ZMod 2) :
    dotProduct (Pi.single j (1 : ZMod 2)) x = x j := by
  rw [dotProduct, Fintype.sum_eq_single j] <;> simp +contextual

private lemma outerQ0_lt (r : ℕ) : 2 ^ (r - 1) - 1 < 2 ^ r :=
  lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos (r - 1)) Nat.zero_lt_one)
    (Nat.pow_le_pow_right (by decide) (Nat.sub_le r 1))

private lemma outerQ1_lt {r : ℕ} (hr : 1 ≤ r) : 2 ^ (r - 1) < 2 ^ r :=
  Nat.pow_lt_pow_right (by decide) (Nat.sub_lt hr Nat.zero_lt_one)

/-! ### 1. Literal Eq. (4b) Counterexample -/

section LiteralOuterMask

/-- Literal qubit mask of Eq. (4b) in `arXiv:2503.05249v1`. -/
@[nolint defsWithUnderscore]
def literalOuterXMask (r i : ℕ) (q : Fin (2 ^ r)) : Bool :=
  decide (∃ j < 2 ^ i, ∃ k < 2 ^ (r - i), q.1 = j * 2 ^ (r - i) + k)

/-- Definitional expansion of `literalOuterXMask`. -/
theorem literalOuterXMask_def (r i : ℕ) (q : Fin (2 ^ r)) :
    literalOuterXMask r i q =
      decide (∃ j < 2 ^ i, ∃ k < 2 ^ (r - i), q.1 = j * 2 ^ (r - i) + k) := by rfl

/-- For every `i ≤ r`, the literal Eq. (4b) mask is `true` on every qubit `q : Fin (2 ^ r)`. -/
theorem literalOuterXMask_eq_true {r i : ℕ} (hir : i ≤ r) (q : Fin (2 ^ r)) :
    literalOuterXMask r i q = true := by
  rw [literalOuterXMask_def, decide_eq_true_eq]
  set m := 2 ^ (r - i)
  have hm : 0 < m := Nat.two_pow_pos (r - i)
  have hq : q.1 < 2 ^ i * m := by rw [← pow_add, Nat.add_sub_cancel' hir]; exact q.2
  exact ⟨q.1 / m, (Nat.div_lt_iff_lt_mul hm).mpr hq, q.1 % m, Nat.mod_lt q.1 hm,
    (Nat.div_add_mod' q.1 m).symm⟩

/-- For `r ≥ 2`, the literal Eq. (4b) masks for `i = 1` and `i = 2` are identical everywhere. -/
theorem literalOuterXMask_degenerate {r : ℕ} (hr : 2 ≤ r) :
    literalOuterXMask r 1 = literalOuterXMask r 2 :=
  funext fun q ↦ by rw [literalOuterXMask_eq_true (by omega), literalOuterXMask_eq_true (by omega)]

/-- For `r ≥ 2`, the `ZMod 2` indicator family of `literalOuterXMask r` is linearly dependent. -/
theorem literalOuterXMask_not_linearIndependent {r : ℕ} (hr : 2 ≤ r) :
    ∃ f : Fin (r + 1) → ZMod 2, f ≠ 0 ∧
      (∑ i : Fin (r + 1), f i •
        fun q : Fin (2 ^ r) ↦ if literalOuterXMask r i.1 q then (1 : ZMod 2) else 0) = 0 := by
  let i₁ : Fin (r + 1) := ⟨1, by omega⟩; let i₂ : Fin (r + 1) := ⟨2, by omega⟩
  have hne : i₁ ≠ i₂ := by simp [i₁, i₂, Fin.ext_iff]
  refine ⟨Pi.single i₁ 1 + Pi.single i₂ 1,
    fun hf0 ↦ by simpa [hne] using congrFun hf0 i₁, funext fun q ↦ ?_⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Pi.add_apply, add_mul,
    Finset.sum_add_distrib]
  rw [Finset.sum_eq_single i₁ (fun i _ hi ↦ by simp [hi]) (by simp),
    Finset.sum_eq_single i₂ (fun i _ hi ↦ by simp [hi]) (by simp)]
  simp only [Pi.single_eq_same, one_mul, show i₁.1 = 1 from rfl, show i₂.1 = 2 from rfl,
    congrFun (literalOuterXMask_degenerate hr) q]
  generalize (if literalOuterXMask r 2 q then (1 : ZMod 2) else 0) = b; revert b; decide

end LiteralOuterMask

/-! ### 2. Repaired Outer Parity-Check Masks -/

section OuterMasks

/-- Repaired outer `X`-mask for generator `i : Fin (r + 1)` on `2 ^ r` qubits. -/
@[nolint defsWithUnderscore]
def outerXMask (r : ℕ) (i : Fin (r + 1)) (q : Fin (2 ^ r)) : Bool :=
  if i.1 = 0 then decide (2 ^ (r - 1) ≤ q.1) else decide ((q.1 / 2 ^ (r - i.1)) % 2 = 0)

/-- Definitional expansion of `outerXMask`. -/
theorem outerXMask_def (r : ℕ) (i : Fin (r + 1)) (q : Fin (2 ^ r)) :
    outerXMask r i q = if i.1 = 0 then decide (2 ^ (r - 1) ≤ q.1) else
      decide ((q.1 / 2 ^ (r - i.1)) % 2 = 0) := by rfl

/-- Evaluation of `outerXMask` at `i = 0`. -/
@[simp]
theorem outerXMask_zero (r : ℕ) (q : Fin (2 ^ r)) :
    outerXMask r 0 q = decide (2 ^ (r - 1) ≤ q.1) := by simp [outerXMask_def]

/-- Evaluation of `outerXMask` at `i.succ` for `i : Fin r`. -/
@[simp]
theorem outerXMask_succ {r : ℕ} (i : Fin r) (q : Fin (2 ^ r)) :
    outerXMask r i.succ q = decide ((q.1 / 2 ^ (r - (i.1 + 1))) % 2 = 0) := by simp [outerXMask_def]

/-- Support equivalence for `outerXMask r 0`. -/
theorem outerXMask_zero_iff (r : ℕ) (q : Fin (2 ^ r)) :
    outerXMask r 0 q = true ↔ 2 ^ (r - 1) ≤ q.1 := by simp

/-- Double-loop characterization of `outerXMask r i.succ` (`2 * j * 2 ^ (r - (i + 1)) + k`). -/
theorem outerXMask_succ_iff_doubleLoop {r : ℕ} (i : Fin r) (q : Fin (2 ^ r)) :
    outerXMask r i.succ q = true ↔
      ∃ j < 2 ^ i.1, ∃ k < 2 ^ (r - (i.1 + 1)), q.1 = 2 * j * 2 ^ (r - (i.1 + 1)) + k := by
  rw [outerXMask_succ, decide_eq_true_eq]
  set d := 2 ^ (r - (i.1 + 1)); have hd : 0 < d := Nat.two_pow_pos (r - (i.1 + 1))
  constructor
  · intro hdiv
    have hexp : 2 ^ r = (2 * 2 ^ i.1) * d := by
      rw [← pow_succ', ← pow_add, Nat.add_sub_cancel' (Nat.succ_le_of_lt i.2)]
    have hqd_lt : q.1 / d < 2 * 2 ^ i.1 := (Nat.div_lt_iff_lt_mul hd).mpr (hexp ▸ q.2)
    refine ⟨(q.1 / d) / 2, by omega, q.1 % d, Nat.mod_lt q.1 hd, ?_⟩
    rw [show 2 * ((q.1 / d) / 2) = q.1 / d by omega]; exact (Nat.div_add_mod' q.1 d).symm
  · rintro ⟨j, hj, k, hk, hq⟩
    rw [hq, show 2 * j * d + k = k + d * (2 * j) by ring,
      Nat.add_mul_div_left k (2 * j) hd, Nat.div_eq_of_lt hk, zero_add]; omega

/-- For `1 ≤ r`, `outerXMask r 0 q` equals bit `r - 1` of `q`. -/
theorem outerXMask_testBit_zero {r : ℕ} (hr : 1 ≤ r) (q : Fin (2 ^ r)) :
    outerXMask r 0 q = Nat.testBit q.1 (r - 1) := by
  rw [outerXMask_zero]; by_cases h : 2 ^ (r - 1) ≤ q.1
  · simp [h, Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt h
      (by rw [Nat.sub_add_cancel hr]; exact q.2)]
  · simp [h, Nat.testBit_lt_two_pow (lt_of_not_ge h)]

/-- For `i : Fin r`, `outerXMask r i.succ q` is the negation of bit `r - 1 - i` of `q`. -/
theorem outerXMask_testBit_succ {r : ℕ} (i : Fin r) (q : Fin (2 ^ r)) :
    outerXMask r i.succ q = !(Nat.testBit q.1 (r - 1 - i.1)) := by
  rw [outerXMask_succ, show r - (i.1 + 1) = r - 1 - i.1 by omega, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (q.1 / 2 ^ (r - 1 - i.1)) with h | h <;> simp [h]

/-- Repaired outer `Z`-mask: complement of `outerXMask` on `Fin (2 ^ r)`. -/
@[nolint defsWithUnderscore]
def outerZMask (r : ℕ) (i : Fin (r + 1)) (q : Fin (2 ^ r)) : Bool := !(outerXMask r i q)

/-- Definitional expansion of `outerZMask`. -/
theorem outerZMask_def (r : ℕ) (i : Fin (r + 1)) (q : Fin (2 ^ r)) :
    outerZMask r i q = !(outerXMask r i q) := by rfl

/-- Evaluation of `outerZMask`. -/
@[simp]
theorem outerZMask_apply (r : ℕ) (i : Fin (r + 1)) (q : Fin (2 ^ r)) :
    outerZMask r i q = !(outerXMask r i q) := by rfl

private lemma testBit_two_pow_sub_one_sub {r k q : ℕ} (hk : k < r) (hq : q < 2 ^ r) :
    Nat.testBit (2 ^ r - 1 - q) k = !(Nat.testBit q k) := by
  induction r generalizing k q with
  | zero => omega
  | succ r ih =>
    have hpow := pow_succ' 2 r; have hpos := Nat.two_pow_pos r; have hq2 : q / 2 < 2 ^ r := by omega
    rw [show 2 ^ (r + 1) - 1 - q = 2 * (2 ^ r - 1 - q / 2) + (1 - q % 2) by omega]
    cases k with
    | zero =>
      have hmod : (2 * (2 ^ r - 1 - q / 2) + (1 - q % 2)) % 2 = 1 - q % 2 := by omega
      rcases Nat.mod_two_eq_zero_or_one q with hq0 | hq1 <;> simp [Nat.testBit_zero, *]
    | succ k' =>
      have hdiv : (2 * (2 ^ r - 1 - q / 2) + (1 - q % 2)) / 2 = 2 ^ r - 1 - q / 2 := by omega
      simp only [Nat.testBit_succ, hdiv]; exact ih (by omega) hq2

/-- Bit-reversal identity matching Eqs. (5a)-(5b): `outerZMask r i q` equals
`outerXMask r i (2 ^ r - 1 - q)`. -/
theorem outerZMask_eq_rev {r : ℕ} (hr : 1 ≤ r) (i : Fin (r + 1)) (q : Fin (2 ^ r)) :
    outerZMask r i q = outerXMask r i ⟨2 ^ r - 1 - q.1, (Nat.sub_le (2 ^ r - 1) q.1).trans_lt
      (Nat.sub_lt (Nat.two_pow_pos r) (Nat.succ_pos 0))⟩ := by
  rw [outerZMask_apply]; refine Fin.cases ?_ (fun m ↦ ?_) i
  · rw [outerXMask_testBit_zero hr, outerXMask_testBit_zero hr,
      testBit_two_pow_sub_one_sub (by omega) q.2]
  · rw [outerXMask_testBit_succ m, outerXMask_testBit_succ m,
      testBit_two_pow_sub_one_sub (by omega) q.2]

/-- For `1 ≤ r`, `outerXMask r 1` differs from the literal Eq. (4b) mask. -/
theorem outerXMask_one_ne_literal {r : ℕ} (hr : 1 ≤ r) :
    outerXMask r ⟨1, by omega⟩ ≠ literalOuterXMask r 1 := by
  intro heq
  let qlast : Fin (2 ^ r) := ⟨2 ^ r - 1, Nat.sub_lt (Nat.two_pow_pos r) Nat.zero_lt_one⟩
  have h1 := congrFun heq qlast
  rw [literalOuterXMask_eq_true hr, show (⟨1, by omega⟩ : Fin (r + 1)) = Fin.succ ⟨0, hr⟩ from rfl,
    outerXMask_testBit_succ] at h1
  have hpow := two_pow_eq_two_mul_pred hr
  have htb : qlast.1.testBit (r - 1) = true := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt
    (by dsimp [qlast]; have := Nat.two_pow_pos (r - 1); omega)
    (by rw [Nat.sub_add_cancel hr]; exact qlast.2)
  rw [show (⟨0, hr⟩ : Fin r).1 = 0 from rfl, Nat.sub_zero, htb] at h1; simp at h1

end OuterMasks

/-! ### 3. Isomorphism with `TauCeti.extendedBinaryHammingCode` -/

section ExtendedHammingBridge

private lemma bitVecToNat_lt (r : ℕ) (x : Fin r → ZMod 2) :
    (∑ b : Fin r, if x b = 1 then 2 ^ b.1 else 0) < 2 ^ r := by
  have hsum : (∑ b : Fin r, 2 ^ b.1) + 1 = 2 ^ r := by
    clear x
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Fin.sum_univ_castSucc, Fin.val_last]
      simp_rw [Fin.val_castSucc]
      rw [add_right_comm, ih, pow_succ, mul_two]
  have hle : (∑ b : Fin r, if x b = 1 then 2 ^ b.1 else 0) ≤ ∑ b : Fin r, 2 ^ b.1 :=
    Finset.sum_le_sum fun b _ ↦ by split_ifs <;> [exact le_rfl; exact Nat.zero_le _]
  omega

private lemma testBit_sum_two_pow (r q : ℕ) (hq : q < 2 ^ r) :
    (∑ b : Fin r, if Nat.testBit q b.1 then 2 ^ b.1 else 0) = q := by
  induction r generalizing q with
  | zero => simp [show q = 0 by simpa using hq]
  | succ r ih =>
    rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, pow_zero, Fin.val_succ]
    have h0 : (if Nat.testBit q 0 then 1 else 0) = q % 2 := by
      rw [Nat.testBit_zero]; rcases Nat.mod_two_eq_zero_or_one q with h | h <;> simp [h]
    have hpow := pow_succ' 2 r
    have hrest : (∑ b : Fin r, if Nat.testBit q (b.1 + 1) then 2 ^ (b.1 + 1) else 0) =
        2 * ∑ b : Fin r, if Nat.testBit (q / 2) b.1 then 2 ^ b.1 else 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ ↦ by rw [Nat.testBit_succ, pow_succ']; split_ifs <;> ring
    rw [h0, hrest, ih (q / 2) (by omega)]; exact Nat.mod_add_div q 2

private lemma testBit_bitVecToNat (r : ℕ) (x : Fin r → ZMod 2) (b : Fin r) :
    Nat.testBit (∑ j : Fin r, if x j = 1 then 2 ^ j.1 else 0) b.1 = decide (x b = 1) := by
  induction r with
  | zero => exact Fin.elim0 b
  | succ r ih =>
    rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, pow_zero, Fin.val_succ]
    set s' := ∑ j : Fin r, if x j.succ = 1 then 2 ^ j.1 else 0
    rw [show (∑ j : Fin r, if x j.succ = 1 then 2 ^ (j.1 + 1) else 0) = 2 * s' by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ']; split_ifs <;> ring]
    refine Fin.cases ?_ (fun b' ↦ ?_) b
    · simp only [Fin.val_zero, Nat.testBit_zero]
      rcases (by generalize x 0 = v; revert v; decide : x 0 = 0 ∨ x 0 = 1) with h0 | h1 <;>
        simp [Nat.add_mul_mod_self_left, *]
    · simp only [Fin.val_succ, Nat.testBit_succ, show ((if x 0 = 1 then 1 else 0) + 2 * s') / 2 =
        s' by rw [Nat.add_mul_div_left _ _ (by decide : 0 < 2)]; split_ifs <;> simp]
      exact ih (fun j ↦ x j.succ) b'

/-- Canonical binary equivalence `Fin (2 ^ r) ≃ (Fin r → ZMod 2)`. -/
@[nolint defsWithUnderscore]
def finPowTwoEquivBitVec (r : ℕ) : Fin (2 ^ r) ≃ (Fin r → ZMod 2) where
  toFun q b := if Nat.testBit q.1 b.1 then 1 else 0
  invFun x := ⟨∑ b : Fin r, if x b = 1 then 2 ^ b.1 else 0, bitVecToNat_lt r x⟩
  left_inv q := Fin.ext (by
    dsimp; simp_rw [show ∀ b : Fin r, (if (if Nat.testBit q.1 b.1 then (1 : ZMod 2) else 0) = 1
        then 2 ^ b.1 else 0) = if Nat.testBit q.1 b.1 then 2 ^ b.1 else 0 from
      fun b ↦ by cases Nat.testBit q.1 b.1 <;> simp]
    exact testBit_sum_two_pow r q.1 q.2)
  right_inv x := funext fun b ↦ by
    dsimp; rw [testBit_bitVecToNat]
    rcases (by generalize x b = v; revert v; decide : x b = 0 ∨ x b = 1) with h0 | h1 <;> simp [*]

/-- Evaluation of `finPowTwoEquivBitVec r`. -/
@[simp]
theorem finPowTwoEquivBitVec_apply (r : ℕ) (q : Fin (2 ^ r)) (b : Fin r) :
    finPowTwoEquivBitVec r q b = if Nat.testBit q.1 b.1 then 1 else 0 := by rfl

/-- Evaluation of `(finPowTwoEquivBitVec r).symm` as a natural number. -/
@[simp]
theorem finPowTwoEquivBitVec_symm_val (r : ℕ) (x : Fin r → ZMod 2) :
    ((finPowTwoEquivBitVec r).symm x).1 = ∑ b : Fin r, if x b = 1 then 2 ^ b.1 else 0 := by rfl

/-- The outer `X`-mask `outerXMask r i` viewed as a binary codeword on `Fin r → ZMod 2`. -/
@[nolint defsWithUnderscore]
def outerXMaskBitVec (r : ℕ) (i : Fin (r + 1)) : (Fin r → ZMod 2) → ZMod 2 :=
  fun x ↦ if outerXMask r i ((finPowTwoEquivBitVec r).symm x) then 1 else 0

/-- Definitional expansion of `outerXMaskBitVec`. -/
theorem outerXMaskBitVec_def (r : ℕ) (i : Fin (r + 1)) (x : Fin r → ZMod 2) :
    outerXMaskBitVec r i x =
      if outerXMask r i ((finPowTwoEquivBitVec r).symm x) then 1 else 0 := by rfl

/-- Exact linear-functional formula `outerXMaskBitVec r 0 x = x ⟨r - 1, _⟩` for `1 ≤ r`. -/
theorem outerXMaskBitVec_zero {r : ℕ} (hr : 1 ≤ r) (x : Fin r → ZMod 2) :
    outerXMaskBitVec r 0 x = x ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩ := by
  rw [outerXMaskBitVec_def, outerXMask_testBit_zero hr]
  simpa [finPowTwoEquivBitVec_apply] using
    congrFun ((finPowTwoEquivBitVec r).apply_symm_apply x) ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩

/-- Exact affine-linear formula `outerXMaskBitVec r i.succ x = 1 + x ⟨r - 1 - i, _⟩`. -/
theorem outerXMaskBitVec_succ {r : ℕ} (i : Fin r) (x : Fin r → ZMod 2) :
    outerXMaskBitVec r i.succ x = 1 + x ⟨r - 1 - i.1, by omega⟩ := by
  rw [outerXMaskBitVec_def, outerXMask_testBit_succ i]
  have hbit := congrFun ((finPowTwoEquivBitVec r).apply_symm_apply x) ⟨r - 1 - i.1, by omega⟩
  rw [finPowTwoEquivBitVec_apply] at hbit; rw [← hbit]
  cases Nat.testBit ((finPowTwoEquivBitVec r).symm x).1 (r - 1 - i.1) <;> decide

/-- For `1 ≤ r`, `outerXMaskBitVec r` has only the trivial vanishing `ZMod 2`-combination. -/
theorem linearIndependent_outerXMaskBitVec_fun {r : ℕ} (hr : 1 ≤ r)
    (f : Fin (r + 1) → ZMod 2)
    (hf : (∑ i : Fin (r + 1), f i • outerXMaskBitVec r i) = 0) : f = 0 := by
  have heval : ∀ x : Fin r → ZMod 2, f 0 * x ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩ +
      ∑ m : Fin r, f m.succ * (1 + x ⟨r - 1 - m.1, by omega⟩) = 0 := fun x ↦ by
    have hx := congrFun hf x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx
    rw [Fin.sum_univ_succ, outerXMaskBitVec_zero hr] at hx; simpa [outerXMaskBitVec_succ] using hx
  have hzero : ∑ m : Fin r, f m.succ = 0 := by simpa using heval 0
  have hdiff : ∀ x : Fin r → ZMod 2, f 0 * x ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩ +
      ∑ m : Fin r, f m.succ * x ⟨r - 1 - m.1, by omega⟩ = 0 := fun x ↦ by
    have hs := congrArg₂ (· - ·) (heval x) hzero
    rw [sub_zero, add_sub_assoc, ← Finset.sum_sub_distrib] at hs
    simpa [show ∀ m : Fin r, f m.succ * (1 + x ⟨r - 1 - m.1, by omega⟩) - f m.succ =
      f m.succ * x ⟨r - 1 - m.1, by omega⟩ from fun m ↦ by ring] using hs
  have hm_nz : ∀ m : Fin r, m.1 ≠ 0 → f m.succ = 0 := fun m hm ↦ by
    let b : Fin r := ⟨r - 1 - m.1, by omega⟩
    have hs := hdiff (Pi.single b 1)
    rw [Pi.single_eq_of_ne (by simp [b, Fin.ext_iff]; omega), mul_zero, zero_add,
      Finset.sum_eq_single m] at hs
    · simpa [show (⟨r - 1 - m.1, by omega⟩ : Fin r) = b from rfl] using hs
    · intro k _ hkm
      have hne : (⟨r - 1 - k.1, by omega⟩ : Fin r) ≠ b := fun h ↦
        hkm (Fin.ext (by have := congrArg Fin.val h; dsimp [b] at this; omega))
      simp [Pi.single_eq_of_ne hne]
    · intro hmem; exact absurd (Finset.mem_univ m) hmem
  have hm_all : ∀ m : Fin r, f m.succ = 0 := fun m ↦ by
    by_cases hm : m.1 = 0
    · have hm0 : f (Fin.succ ⟨0, hr⟩) = 0 := by
        rw [← hzero]; symm
        exact Finset.sum_eq_single ⟨0, hr⟩ (fun k _ hk ↦ hm_nz k (fun h0 ↦ hk (Fin.ext h0)))
          (fun h ↦ absurd (Finset.mem_univ _) h)
      exact (congrArg (fun k ↦ f k.succ) (Fin.ext hm)).trans hm0
    · exact hm_nz m hm
  have hf0 : f 0 = 0 := by
    simpa [hm_all] using hdiff (Pi.single ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩ 1)
  exact funext (Fin.cases hf0 hm_all)

/-- For `1 ≤ r`, `outerXMaskBitVec r` is `ZMod 2`-linearly independent. -/
theorem linearIndependent_outerXMaskBitVec {r : ℕ} (hr : 1 ≤ r) :
    LinearIndependent (ZMod 2) (outerXMaskBitVec r) :=
  Fintype.linearIndependent_iff.mpr fun f hf ↦ by
    simpa using congrFun (linearIndependent_outerXMaskBitVec_fun hr f hf)

/-- For `1 ≤ r`, the `ZMod 2`-span of `outerXMaskBitVec r` equals the Euclidean dual of
`TauCeti.extendedBinaryHammingCode r`. -/
theorem span_outerXMaskBitVec_eq_euclideanDual {r : ℕ} (hr : 1 ≤ r) :
    Submodule.span (ZMod 2) (Set.range (outerXMaskBitVec r)) =
      Submodule.euclideanDual (TauCeti.extendedBinaryHammingCode r) := by
  let S := Submodule.span (ZMod 2) (Set.range (outerXMaskBitVec r))
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, TauCeti.mem_euclideanDual_extendedBinaryHammingCode_iff]
    refine Fin.cases ?_ (fun m ↦ ?_) i
    · exact ⟨Pi.single ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩ 1, 0, funext fun x ↦ by
        rw [outerXMaskBitVec_zero hr, single_one_dotProduct, add_zero]⟩
    · exact ⟨Pi.single ⟨r - 1 - m.1, by omega⟩ 1, 1, funext fun x ↦ by
        rw [outerXMaskBitVec_succ m, single_one_dotProduct, add_comm]⟩
  · intro u hu
    obtain ⟨a, c, rfl⟩ := TauCeti.mem_euclideanDual_extendedBinaryHammingCode_iff.mp hu
    let ones : (Fin r → ZMod 2) → ZMod 2 := fun _ ↦ 1
    have hones_mem : ones ∈ S := by
      have hones_eq : ones = outerXMaskBitVec r 0 + outerXMaskBitVec r (Fin.succ ⟨0, hr⟩) := by
        ext x; rw [Pi.add_apply, outerXMaskBitVec_zero hr, outerXMaskBitVec_succ ⟨0, hr⟩,
          congrArg x (Fin.ext (Nat.sub_zero _))]
        dsimp only [ones]; generalize x ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩ = v; revert v
        decide
      rw [hones_eq]; exact S.add_mem (Submodule.subset_span ⟨0, rfl⟩)
        (Submodule.subset_span ⟨Fin.succ ⟨0, hr⟩, rfl⟩)
    have hcoord_mem : ∀ j : Fin r, (fun x : Fin r → ZMod 2 ↦ x j) ∈ S := fun j ↦ by
      let m : Fin r := ⟨r - 1 - j.1, by omega⟩
      have hm_eq : ∀ h, (⟨r - 1 - m.1, h⟩ : Fin r) = j := fun _ ↦ Fin.ext (by dsimp [m]; omega)
      rw [show (fun x : Fin r → ZMod 2 ↦ x j) = outerXMaskBitVec r m.succ + ones by
        ext x; rw [Pi.add_apply, outerXMaskBitVec_succ m, hm_eq]; dsimp only [ones]
        generalize x j = v; revert v; decide]
      exact S.add_mem (Submodule.subset_span ⟨m.succ, rfl⟩) hones_mem
    rw [show (fun x : Fin r → ZMod 2 ↦ dotProduct a x + c) =
        (∑ j : Fin r, a j • fun x : Fin r → ZMod 2 ↦ x j) + c • ones by
      ext x; simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dotProduct,
        ones, mul_one]]
    exact S.add_mem (S.sum_mem fun j _ ↦ S.smul_mem (a j) (hcoord_mem j))
      (S.smul_mem c hones_mem)

private lemma hammingNorm_affine_eq_two_pow_sub_one {r : ℕ} {a : Fin r → ZMod 2} (ha : a ≠ 0)
    (c : ZMod 2) : hammingNorm (fun x : Fin r → ZMod 2 ↦ dotProduct a x + c) = 2 ^ (r - 1) := by
  classical
  obtain ⟨j, hj⟩ := Function.ne_iff.mp ha
  have haj : a j = 1 :=
    (by decide : ∀ v : ZMod 2, v = 0 ∨ v = 1) (a j) |>.resolve_left (by simpa using hj)
  let T : (Fin r → ZMod 2) → (Fin r → ZMod 2) := fun x ↦ Function.update x j (x j + 1)
  have hTT : ∀ x, T (T x) = x := fun x ↦ funext fun k ↦ by
    by_cases hk : k = j
    · subst hk; simp only [T, Function.update_self]; generalize x k = v; revert v; decide
    · simp [T, hk]
  have hTdot : ∀ x, dotProduct a (T x) + c = dotProduct a x + c + 1 := fun x ↦ by
    rw [dotProduct, dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
    have hrest : (∑ k ∈ Finset.univ.erase j, a k * T x k) =
        ∑ k ∈ Finset.univ.erase j, a k * x k :=
      Finset.sum_congr rfl fun k hk ↦ by simp [T, (Finset.mem_erase.mp hk).1]
    rw [hrest]; simp only [T, Function.update_self, haj, one_mul]; ring
  have hcard : (Finset.univ.filter fun x : Fin r → ZMod 2 ↦ dotProduct a x + c ≠ 0).card =
      (Finset.univ.filter fun x : Fin r → ZMod 2 ↦ ¬(dotProduct a x + c ≠ 0)).card :=
    Finset.card_bij (fun x _ ↦ T x)
      (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have h1 := (Finset.mem_filter.mp hx).2; rw [hTdot x]
        generalize dotProduct a x + c = v at h1 ⊢; revert v h1; decide⟩)
      (fun x₁ _ x₂ _ h ↦ by simpa [hTT] using congrArg T h)
      (fun y hy ↦ ⟨T y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have h0 := (Finset.mem_filter.mp hy).2; rw [hTdot y]
        generalize dotProduct a y + c = v at h0 ⊢; revert v h0; decide⟩, hTT y⟩)
  have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin r → ZMod 2)))
    (fun x ↦ dotProduct a x + c ≠ 0)
  rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin] at htot
  have hpow := two_pow_eq_two_mul_pred (Nat.pos_of_ne_zero (n := r) fun hr0 ↦ by
    subst hr0; exact ha (Subsingleton.elim a 0))
  rw [hammingNorm]; omega

/-- Every codeword in `Submodule.euclideanDual (TauCeti.extendedBinaryHammingCode r)` has
Hamming weight `0`, `2 ^ r`, or (when `1 ≤ r`) `2 ^ (r - 1)`. -/
theorem hammingNorm_mem_euclideanDual_extendedBinaryHammingCode {r : ℕ}
    {u : (Fin r → ZMod 2) → ZMod 2}
    (hu : u ∈ Submodule.euclideanDual (TauCeti.extendedBinaryHammingCode r)) :
    hammingNorm u = 0 ∨ hammingNorm u = 2 ^ r ∨ (1 ≤ r ∧ hammingNorm u = 2 ^ (r - 1)) := by
  obtain ⟨a, c, rfl⟩ := TauCeti.mem_euclideanDual_extendedBinaryHammingCode_iff.mp hu
  by_cases ha : a = 0
  · subst ha
    have hc : c = 0 ∨ c = 1 := by generalize c = v; revert v; decide
    rcases hc with rfl | rfl
    · left; simp [hammingNorm]
    · right; left
      rw [show (fun x : Fin r → ZMod 2 ↦ dotProduct (0 : Fin r → ZMod 2) x + 1) =
        Function.const (Fin r → ZMod 2) (1 : ZMod 2) by ext x; simp, TauCeti.hammingNorm_const]
      simp [ZMod.card]
  · right; right
    exact ⟨Nat.pos_of_ne_zero (n := r) fun hr0 ↦ by subst hr0; exact ha (Subsingleton.elim a 0),
      hammingNorm_affine_eq_two_pow_sub_one ha c⟩

/-- Every outer `X`-mask codeword `outerXMaskBitVec r i` has Hamming weight `2 ^ (r - 1)`. -/
theorem outerXMaskBitVec_hammingNorm {r : ℕ} (hr : 1 ≤ r) (i : Fin (r + 1)) :
    hammingNorm (outerXMaskBitVec r i) = 2 ^ (r - 1) := by
  refine Fin.cases ?_ (fun m ↦ ?_) i
  · rw [show outerXMaskBitVec r 0 = fun x : Fin r → ZMod 2 ↦
        dotProduct (Pi.single ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩ 1) x + 0 from funext fun x ↦ by
      rw [outerXMaskBitVec_zero hr, single_one_dotProduct, add_zero]]
    exact hammingNorm_affine_eq_two_pow_sub_one
      (fun h0 ↦ by simpa using congrFun h0 ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩) 0
  · rw [show outerXMaskBitVec r m.succ = fun x : Fin r → ZMod 2 ↦
        dotProduct (Pi.single ⟨r - 1 - m.1, by omega⟩ 1) x + 1 from funext fun x ↦ by
      rw [outerXMaskBitVec_succ m, single_one_dotProduct, add_comm]]
    exact hammingNorm_affine_eq_two_pow_sub_one
      (fun h0 ↦ by simpa using congrFun h0 ⟨r - 1 - m.1, by omega⟩) 1

/-- For `1 ≤ r`, any two combined outer generators have vanishing symplectic inner product. -/
theorem outerXMask_parity_even {r : ℕ} (hr : 1 ≤ r) (i j : Fin (r + 1)) :
    symplecticInner (outerXMask r i) (outerZMask r i) (outerXMask r j) (outerZMask r j) = 0 := by
  rw [symplecticInner_def]
  have hterm : ∀ q : Fin (2 ^ r),
      ((if outerXMask r i q && outerZMask r j q then (1 : ZMod 2) else 0) +
        (if outerZMask r i q && outerXMask r j q then 1 else 0)) =
      (if outerXMask r i q then (1 : ZMod 2) else 0) +
        (if outerXMask r j q then 1 else 0) := fun q ↦ by
    simp only [outerZMask_apply]; generalize outerXMask r i q = a; generalize outerXMask r j q = b
    revert a b; decide
  simp_rw [hterm, Finset.sum_add_distrib]
  have hsum : ∀ k : Fin (r + 1), (∑ q : Fin (2 ^ r), if outerXMask r k q then (1 : ZMod 2) else 0)
      = ((2 ^ (r - 1) : ℕ) : ZMod 2) := fun k ↦ by
    rw [← (finPowTwoEquivBitVec r).symm.sum_comp
      (fun q ↦ if outerXMask r k q then (1 : ZMod 2) else 0)]
    change (∑ x : Fin r → ZMod 2, outerXMaskBitVec r k x) = ((2 ^ (r - 1) : ℕ) : ZMod 2)
    rw [TauCeti.sum_eq_cast_hammingNorm, outerXMaskBitVec_hammingNorm hr k]
  rw [hsum i, hsum j]; generalize (((2 ^ (r - 1) : ℕ) : ZMod 2)) = t; revert t; decide

/-- For `2 ≤ r`, no `ZMod 2`-linear combination of `outerXMask r` equals `Pi.single q₀ 1`. -/
theorem outerXMask_not_singleton {r : ℕ} (hr : 2 ≤ r) (f : Fin (r + 1) → ZMod 2)
    (q₀ : Fin (2 ^ r)) :
    (∑ i : Fin (r + 1), f i • fun q ↦ if outerXMask r i q then (1 : ZMod 2) else 0) ≠
      Pi.single q₀ 1 := by
  intro heq
  let u : (Fin r → ZMod 2) → ZMod 2 := ∑ i : Fin (r + 1), f i • outerXMaskBitVec r i
  have hu_mem : u ∈ Submodule.euclideanDual (TauCeti.extendedBinaryHammingCode r) := by
    rw [← span_outerXMaskBitVec_eq_euclideanDual (by omega)]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (f i) (Submodule.subset_span ⟨i, rfl⟩)
  have hu_single : u = Pi.single (finPowTwoEquivBitVec r q₀) 1 := by
    ext x; have hx := congrFun heq ((finPowTwoEquivBitVec r).symm x)
    simp only [u, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, outerXMaskBitVec_def] at hx ⊢
    rw [hx]; simp only [Pi.single_apply, (finPowTwoEquivBitVec r).symm_apply_eq]
  have hnorm : hammingNorm u = 1 := by
    classical
    have hfilt : (Finset.univ.filter fun x : Fin r → ZMod 2 ↦
        (Pi.single (finPowTwoEquivBitVec r q₀) (1 : ZMod 2) :
          (Fin r → ZMod 2) → ZMod 2) x ≠ 0) = {finPowTwoEquivBitVec r q₀} :=
      Finset.ext fun x ↦ by by_cases hx : x = finPowTwoEquivBitVec r q₀ <;> simp [hx]
    rw [hu_single, hammingNorm, hfilt, Finset.card_singleton]
  have hcases := hammingNorm_mem_euclideanDual_extendedBinaryHammingCode hu_mem
  have hpow1 : 4 ≤ 2 ^ r :=
    Nat.le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hr)
  have hpow2 : 2 ≤ 2 ^ (r - 1) :=
    Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
  omega

end ExtendedHammingBridge

/-! ### 4. Outer Combined Stabilizer Code -/

section OuterStabilizerCode

/-- Generator `g_i = g_i^X ⊗ g_i^Z` (`i : Fin (r + 1)`) of the outer `[[2^r, 2^r-(r+1), 2]]`
stabilizer code in `pauliQubitGroup (2 ^ r)`. -/
@[nolint defsWithUnderscore]
noncomputable def outerGen (r : ℕ) (i : Fin (r + 1)) : pauliQubitGroup (2 ^ r) :=
  ⟨pauliNUnitary 0 (outerXMask r i) (outerZMask r i),
    pauliNUnitary_mem_pauliQubitGroup 0 (outerXMask r i) (outerZMask r i)⟩

/-- Definitional expansion of `outerGen`. -/
theorem outerGen_def (r : ℕ) (i : Fin (r + 1)) :
    outerGen r i = ⟨pauliNUnitary 0 (outerXMask r i) (outerZMask r i),
      pauliNUnitary_mem_pauliQubitGroup 0 (outerXMask r i) (outerZMask r i)⟩ := by rfl

/-- Every outer generator `outerGen r i` is an involution (`g_i^2 = 1`). -/
theorem outerGen_mul_self (r : ℕ) (i : Fin (r + 1)) : outerGen r i * outerGen r i = 1 :=
  Subtype.ext (by rw [Subgroup.coe_mul, outerGen_def,
    (pauliNUnitary_mul_self_eq_one_iff 0 _ _).mpr (Or.inl rfl)]; rfl)

/-- For `1 ≤ r`, all outer generators `outerGen r i` pairwise commute. -/
theorem outerGen_commute {r : ℕ} (hr : 1 ≤ r) (i j : Fin (r + 1)) :
    Commute (outerGen r i) (outerGen r j) :=
  Subtype.ext ((commute_pauliNUnitary_iff 0 0 _ _ _ _).mpr (outerXMask_parity_even hr i j)).eq

/-- Symplectic vector evaluation of `outerGen r i`. -/
@[simp]
theorem pauliSympVec_outerGen (r : ℕ) (i : Fin (r + 1)) :
    pauliSympVec (outerGen r i) =
      (fun q ↦ if outerXMask r i q then (1 : ZMod 2) else 0,
       fun q ↦ if outerZMask r i q then (1 : ZMod 2) else 0) := by
  rw [outerGen_def, pauliSympVec_pauliNUnitary]

/-- For `1 ≤ r`, `pauliSympVec (outerGen r i)` are `ZMod 2`-linearly independent. -/
theorem outerGen_linearIndependent {r : ℕ} (hr : 1 ≤ r) (f : Fin (r + 1) → ZMod 2)
    (hf : (∑ i : Fin (r + 1), f i • pauliSympVec (outerGen r i)) = 0) : f = 0 := by
  have h1 : (∑ i : Fin (r + 1), f i • outerXMaskBitVec r i) = 0 := by
    ext x; have hx := congrFun (congrArg Prod.fst hf) ((finPowTwoEquivBitVec r).symm x)
    simp only [Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply, pauliSympVec_outerGen] at hx ⊢
    simpa [outerXMaskBitVec_def] using hx
  exact linearIndependent_outerXMaskBitVec_fun hr f h1

/-- Outer combined stabilizer code of Eq. (6) on `2 ^ r` physical qubits (`1 ≤ r`). -/
@[nolint defsWithUnderscore]
noncomputable def outerCode (r : ℕ) (hr : 1 ≤ r) : PauliStabilizerCode (2 ^ r) :=
  PauliStabilizerCode.ofGenerators (outerGen r) (outerGen_mul_self r)
    (outerGen_commute hr) (outerGen_linearIndependent hr)

/-- Definitional expansion of `outerCode`. -/
theorem outerCode_def (r : ℕ) (hr : 1 ≤ r) :
    outerCode r hr = PauliStabilizerCode.ofGenerators (outerGen r) (outerGen_mul_self r)
      (outerGen_commute hr) (outerGen_linearIndependent hr) := by rfl

/-- Exact stabilizer order `|(outerCode r hr).stabilizer| = 2 ^ (r + 1)`. -/
theorem outerCode_stabilizer_card (r : ℕ) (hr : 1 ≤ r) :
    Nat.card (outerCode r hr).stabilizer = 2 ^ (r + 1) :=
  (natCard_and_finrank_ofGenerators (outerGen r) (outerGen_mul_self r)
    (outerGen_commute hr) (outerGen_linearIndependent hr)).1

/-- Exact codespace dimension `dim_ℂ (outerCode r hr).codespace = 2 ^ (2 ^ r - (r + 1))`. -/
theorem outerCode_finrank (r : ℕ) (hr : 1 ≤ r) :
    Module.finrank ℂ (outerCode r hr).codespace = 2 ^ (2 ^ r - (r + 1)) :=
  (natCard_and_finrank_ofGenerators (outerGen r) (outerGen_mul_self r)
    (outerGen_commute hr) (outerGen_linearIndependent hr)).2 (Nat.lt_two_pow_self (n := r))

private lemma commute_of_mem_phaseStabilizer {n : ℕ} {C : PauliStabilizerCode n}
    {g E : pauliQubitGroup n} (hg : g ∈ C.phaseStabilizer) (hE : E ∈ C.normalizer) :
    g * E = E * g := by
  obtain ⟨k₀, s, hs, rfl⟩ := (PauliStabilizerCode.mem_phaseStabilizer_iff C g).mp hg
  obtain ⟨k, x, z, hEu⟩ := mem_pauliQubitGroup_iff.mp E.2
  have hkE : (⟨pauliNUnitary k₀ (fun _ ↦ false) (fun _ ↦ false),
        pauliNUnitary_mem_pauliQubitGroup k₀ _ _⟩ : pauliQubitGroup n) * E =
      E * ⟨pauliNUnitary k₀ (fun _ ↦ false) (fun _ ↦ false),
        pauliNUnitary_mem_pauliQubitGroup k₀ _ _⟩ := Subtype.ext (by
    rw [Subgroup.coe_mul, Subgroup.coe_mul, hEu]
    exact ((commute_pauliNUnitary_iff k₀ k _ _ x z).mpr (symplecticInner_zero_left x z)).eq)
  rw [mul_assoc, (PauliStabilizerCode.mem_normalizer_iff C E).mp hE s hs, ← mul_assoc, hkE,
    mul_assoc]

/-- Every element of `(outerCode r hr).normalizer \ (outerCode r hr).phaseStabilizer` has
Pauli weight at least `2`. -/
theorem outerCode_dist_lower_bound {r : ℕ} (hr : 1 ≤ r) (E : pauliQubitGroup (2 ^ r))
    (hN : E ∈ (outerCode r hr).normalizer) (hS : E ∉ (outerCode r hr).phaseStabilizer) :
    2 ≤ pauliElementWeight E := by
  obtain ⟨k, x, z, hE⟩ := mem_pauliQubitGroup_iff.mp E.2
  have hE' : E = ⟨pauliNUnitary k x z, pauliNUnitary_mem_pauliQubitGroup k x z⟩ := Subtype.ext hE
  rw [hE', pauliElementWeight_pauliNUnitary]; by_contra hlt
  have hw01 : pauliWeight x z = 0 ∨ pauliWeight x z = 1 := by omega
  rcases hw01 with hw0 | hw1
  · obtain ⟨hx, hz⟩ := (pauliWeight_eq_zero_iff x z).mp hw0
    apply hS; rw [outerCode_def, mem_phaseStabilizer_ofGenerators_iff]
    exact ⟨0, by rw [hE', pauliSympVec_pauliNUnitary, hx, hz]; ext q <;> simp⟩
  · obtain ⟨q, hother, hq⟩ := (pauliWeight_eq_one_iff x z).mp hw1
    have hsingle : ∀ i : Fin (r + 1), (if outerXMask r i q && z q then (1 : ZMod 2) else 0) +
        (if outerZMask r i q && x q then 1 else 0) = 0 := fun i ↦ by
      have hphase : outerGen r i ∈ (outerCode r hr).phaseStabilizer := by
        rw [outerCode_def, mem_phaseStabilizer_ofGenerators_iff]
        exact ⟨Pi.single i 1, by
          rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp)]; simp⟩
      have hval := congrArg Subtype.val (commute_of_mem_phaseStabilizer hphase hN)
      rw [Subgroup.coe_mul, Subgroup.coe_mul, outerGen_def, hE'] at hval
      have hsymp := (commute_pauliNUnitary_iff 0 k _ _ x z).mp hval
      rw [symplecticInner_def, Finset.sum_eq_single q] at hsymp
      · exact hsymp
      · intro q' _ hq'; obtain ⟨hx', hz'⟩ := hother q' hq'; simp [hx', hz']
      · intro hmem'; exact absurd (Finset.mem_univ q) hmem'
    have h0 := hsingle 0; have h1 := hsingle ⟨1, by omega⟩
    have h01 : outerXMask r 0 q ≠ outerXMask r ⟨1, by omega⟩ q := by
      have hi1 : (⟨1, by omega⟩ : Fin (r + 1)) = Fin.succ ⟨0, hr⟩ := rfl
      rw [outerXMask_testBit_zero hr, hi1, outerXMask_testBit_succ]; simp
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    simp only [outerZMask_apply] at h0 h1
    cases hx : x q <;> cases hz : z q <;>
      cases hb0 : outerXMask r 0 q <;> cases hb1 : outerXMask r ⟨1, by omega⟩ q <;> simp_all

/-- Weight-`2` logical witness `X_{2^{r-1}-1} Z_{2^{r-1}}` (line 288 of `arXiv:2503.05249v1`). -/
@[nolint defsWithUnderscore]
noncomputable def outerWitnessErr (r : ℕ) (hr : 1 ≤ r) : pauliQubitGroup (2 ^ r) :=
  ⟨pauliNUnitary 0
    (Function.update (fun _ ↦ false) ⟨2 ^ (r - 1) - 1, outerQ0_lt r⟩ true)
    (Function.update (fun _ ↦ false) ⟨2 ^ (r - 1), outerQ1_lt hr⟩ true),
    pauliNUnitary_mem_pauliQubitGroup 0 _ _⟩

/-- Definitional expansion of `outerWitnessErr`. -/
theorem outerWitnessErr_def (r : ℕ) (hr : 1 ≤ r) :
    outerWitnessErr r hr = ⟨pauliNUnitary 0
      (Function.update (fun _ ↦ false) ⟨2 ^ (r - 1) - 1, Nat.lt_of_lt_of_le
        (Nat.sub_lt (Nat.two_pow_pos (r - 1)) Nat.zero_lt_one)
        (Nat.pow_le_pow_right (Nat.le_succ 1) (Nat.sub_le r 1))⟩ true)
      (Function.update (fun _ ↦ false) ⟨2 ^ (r - 1), Nat.pow_lt_pow_right
        (Nat.lt_succ_self 1) (Nat.sub_lt hr Nat.zero_lt_one)⟩ true),
      pauliNUnitary_mem_pauliQubitGroup 0 _ _⟩ := by rfl

/-- `outerWitnessErr r hr` has Pauli weight `2`. -/
theorem outerWitnessErr_weight (r : ℕ) (hr : 1 ≤ r) :
    pauliElementWeight (outerWitnessErr r hr) = 2 := by
  rw [outerWitnessErr_def, pauliElementWeight_pauliNUnitary, pauliWeight_def]
  let q₀ : Fin (2 ^ r) := ⟨2 ^ (r - 1) - 1, outerQ0_lt r⟩
  let q₁ : Fin (2 ^ r) := ⟨2 ^ (r - 1), outerQ1_lt hr⟩
  have hne : q₀ ≠ q₁ := by
    simp only [q₀, q₁, Fin.ext_iff, ne_eq]; have := Nat.two_pow_pos (r - 1); omega
  have hfilt : (Finset.univ.filter fun q : Fin (2 ^ r) ↦
      Function.update (fun _ ↦ false) q₀ true q ||
        Function.update (fun _ ↦ false) q₁ true q) = {q₀, q₁} := by
    ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    by_cases h0 : q = q₀
    · simp [h0]
    · by_cases h1 : q = q₁ <;> simp [h0, h1]
  rw [hfilt, Finset.card_pair hne]

/-- `outerWitnessErr r hr` commutes with every stabilizer of `outerCode r hr`. -/
theorem outerWitnessErr_mem_normalizer (r : ℕ) (hr : 1 ≤ r) :
    outerWitnessErr r hr ∈ (outerCode r hr).normalizer := by
  rw [PauliStabilizerCode.mem_normalizer_iff]; intro g hg
  have hphase : g ∈ (outerCode r hr).phaseStabilizer :=
    (PauliStabilizerCode.mem_phaseStabilizer_iff _ g).mpr ⟨0, g, hg, by
      rw [show (⟨pauliNUnitary (0 : ZMod 4) (fun _ ↦ false) (fun _ ↦ false),
        pauliNUnitary_mem_pauliQubitGroup 0 _ _⟩ : pauliQubitGroup (2 ^ r)) = 1 from
        Subtype.ext pauliNUnitary_zero_false_false, one_mul]⟩
  rw [outerCode_def, mem_phaseStabilizer_ofGenerators_iff] at hphase
  obtain ⟨f, hf⟩ := hphase; obtain ⟨k, x, z, hg_eq⟩ := mem_pauliQubitGroup_iff.mp g.2
  have hg' : g = ⟨pauliNUnitary k x z, pauliNUnitary_mem_pauliQubitGroup k x z⟩ := Subtype.ext hg_eq
  have hx_eq : ∀ q, (if x q then (1 : ZMod 2) else 0) =
      ∑ i : Fin (r + 1), f i * (if outerXMask r i q then 1 else 0) := fun q ↦ by
    simpa [hg', Prod.fst_sum, Prod.smul_fst, pauliSympVec_outerGen]
      using congrFun (congrArg Prod.fst hf) q
  have hz_eq : ∀ q, (if z q then (1 : ZMod 2) else 0) =
      ∑ i : Fin (r + 1), f i * (if outerZMask r i q then 1 else 0) := fun q ↦ by
    simpa [hg', Prod.snd_sum, Prod.smul_snd, pauliSympVec_outerGen]
      using congrFun (congrArg Prod.snd hf) q
  let q₀ : Fin (2 ^ r) := ⟨2 ^ (r - 1) - 1, outerQ0_lt r⟩
  let q₁ : Fin (2 ^ r) := ⟨2 ^ (r - 1), outerQ1_lt hr⟩
  let xw := Function.update (fun _ : Fin (2 ^ r) ↦ false) q₀ true
  let zw := Function.update (fun _ : Fin (2 ^ r) ↦ false) q₁ true
  have hne : q₀ ≠ q₁ := by
    simp only [q₀, q₁, Fin.ext_iff, ne_eq]; have := Nat.two_pow_pos (r - 1); omega
  have hsymp_gen : ∀ i : Fin (r + 1),
      symplecticInner (outerXMask r i) (outerZMask r i) xw zw = 0 := fun i ↦ by
    rw [symplecticInner_def, ← Finset.sum_subset (Finset.subset_univ {q₀, q₁}) fun q _ hq ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq; simp [xw, zw, hq.1, hq.2],
      Finset.sum_pair hne]
    simp only [xw, zw, Function.update_self, Function.update_of_ne hne,
      Function.update_of_ne hne.symm, Bool.and_true, Bool.and_false]
    rw [show outerZMask r i q₀ = outerXMask r i q₁ by
      rw [outerZMask_eq_rev hr]; congr 1; ext
      have hpow := two_pow_eq_two_mul_pred hr; have := Nat.two_pow_pos (r - 1)
      dsimp [q₀, q₁]; omega]
    generalize outerXMask r i q₁ = b; revert b; decide
  have hmul_b : ∀ a b : Bool, (if a && b then (1 : ZMod 2) else 0) =
      (if a then 1 else 0) * (if b then 1 else 0) := by decide
  have hsymp : symplecticInner x z xw zw = 0 := by
    rw [symplecticInner_def]
    simp_rw [hmul_b, hx_eq, hz_eq, Finset.sum_mul, ← Finset.sum_add_distrib]
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    trans f i * symplecticInner (outerXMask r i) (outerZMask r i) xw zw
    · rw [symplecticInner_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ ↦ by simp_rw [hmul_b]; ring
    · rw [hsymp_gen i, mul_zero]
  exact Subtype.ext (by
    rw [Subgroup.coe_mul, Subgroup.coe_mul, hg_eq, outerWitnessErr_def]
    exact ((commute_pauliNUnitary_iff k 0 x z xw zw).mpr hsymp).eq)

/-- For `2 ≤ r`, `outerWitnessErr r (by omega)` does not lie in `phaseStabilizer`. -/
theorem outerWitnessErr_notMem_phaseStabilizer {r : ℕ} (hr : 2 ≤ r) :
    outerWitnessErr r (by omega) ∉ (outerCode r (by omega)).phaseStabilizer := by
  rw [outerCode_def, mem_phaseStabilizer_ofGenerators_iff]; rintro ⟨f, hf⟩
  have hx := congrArg Prod.fst hf
  rw [outerWitnessErr_def, pauliSympVec_pauliNUnitary] at hx; dsimp only at hx
  let q₀ : Fin (2 ^ r) := ⟨2 ^ (r - 1) - 1, outerQ0_lt r⟩
  have hsing : (fun q : Fin (2 ^ r) ↦ if Function.update (fun _ ↦ false) q₀ true q then
      (1 : ZMod 2) else 0) = Pi.single q₀ 1 := by ext q; by_cases hq : q = q₀ <;> simp [hq]
  have hsum : (∑ i : Fin (r + 1), f i • pauliSympVec (outerGen r i)).1 =
      ∑ i : Fin (r + 1), f i • fun q ↦ if outerXMask r i q then (1 : ZMod 2) else 0 := by
    ext q; simp only [Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      pauliSympVec_outerGen]
  rw [hsing, hsum] at hx; exact outerXMask_not_singleton hr f q₀ hx.symm

/-- For `2 ≤ r`, `(outerCode r (by omega)).codeDistanceENat = 2` and `.codeDistance = 2`. -/
theorem outerCode_dist_eq_two {r : ℕ} (hr : 2 ≤ r) :
    (outerCode r (by omega)).codeDistanceENat = 2 ∧
      (outerCode r (by omega)).codeDistance = 2 := by
  have hen : (outerCode r (by omega)).codeDistanceENat = 2 := by
    rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, PauliStabilizerCode.codeDistanceENat_eq_iff]
    exact ⟨fun E hN hS ↦ outerCode_dist_lower_bound (by omega) E hN hS,
      ⟨outerWitnessErr r (by omega), outerWitnessErr_mem_normalizer r (by omega),
        outerWitnessErr_notMem_phaseStabilizer hr, outerWitnessErr_weight r (by omega)⟩⟩
  exact ⟨hen, PauliStabilizerCode.codeDistance_eq_of_codeDistanceENat_eq _ hen⟩

end OuterStabilizerCode

end Papers.arxiv_2503_05249
