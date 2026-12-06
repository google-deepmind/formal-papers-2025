module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruhan Habib, "Simple Quantum Algorithm for
   Approximate $k$-Mismatch Problem", arXiv:2510.02399 (v1), https://arxiv.org/abs/2510.02399.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Quantum.Fourier
public import Papers.arxiv_2510_02399.CircuitPrimitives
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Gate-Level Quantum Fourier Transform Circuit on `p` Qubits

This module constructs an explicit `O(p^2)`-gate quantum circuit `qftCircuit p : Circuit p`
over `ElementaryGateSet` (Hadamard, controlled-phase, and SWAP gates) realizing the exact
quantum Fourier transform `Cslib.Quantum.qft (2 ^ p)` on `p` qubits under the binary encoding
`Cslib.BitString.equivFin p`, together with its inverse
`invQftCircuit p = circuitInv (qftCircuit p)`.

## Main definitions

- `Papers.arxiv_2510_02399.qftCircuit`: explicit `p`-qubit QFT circuit of size `≤ p^2 + p`.
- `Papers.arxiv_2510_02399.invQftCircuit`: explicit `p`-qubit inverse QFT circuit of size
  `≤ p^2 + p`.

## Main results

- `Papers.arxiv_2510_02399.eval_qftCircuit_ket_apply`: exact amplitude formula matching
  `Cslib.Quantum.qft (2 ^ p)`.
- `Papers.arxiv_2510_02399.eval_invQftCircuit_ket_apply`: exact inverse QFT amplitude formula
  `exp(-2πi · y · x / 2^p) / √(2^p)`.
- `Papers.arxiv_2510_02399.length_qftCircuit_le`, `isOver_qftCircuit`: gate count `≤ p^2 + p`
  over `ElementaryGateSet`.
-/

public section

namespace Papers.arxiv_2510_02399

open Cslib Cslib.Quantum Finset

/-! ### Bit-reversal permutation and SWAP circuit -/

/-- Reverse bit order of a `p`-bit string: `(revBits y) i = y (Fin.rev i)`. -/
@[expose] def revBits {p : ℕ} (y : Fin p → Bool) : Fin p → Bool :=
  fun i ↦ y (Fin.rev i)

/-- `revBits` is an involution. -/
@[simp] theorem revBits_revBits {p : ℕ} (y : Fin p → Bool) : revBits (revBits y) = y := by
  ext i
  simp [revBits]

private theorem revBits_eq_cons {p : ℕ} (y : Fin (p + 1) → Bool) :
    revBits y = Fin.cons (y (Fin.last p)) (revBits (Fin.init y)) := by
  ext i
  refine Fin.cases ?_ ?_ i
  · simp [revBits]
  · intro j
    simp [revBits, Fin.rev_succ, Fin.init]

/-- SWAP layer reversing the order of `p` qubits using `p / 2` elementary SWAP gates. -/
noncomputable def bitRevCircuit (p : ℕ) : Circuit p :=
  (List.finRange (p / 2)).map fun i ↦
    placeSwap (a := ⟨i.val, by omega⟩) (b := Fin.rev ⟨i.val, by omega⟩) (by
      intro h
      have hval := congrArg Fin.val h
      simp only [Fin.val_rev] at hval
      omega)

/-- Length of `bitRevCircuit p` is `p / 2`. -/
@[simp] theorem length_bitRevCircuit (p : ℕ) : (bitRevCircuit p).length = p / 2 := by
  simp [bitRevCircuit]

/-- Every gate in `bitRevCircuit p` belongs to `ElementaryGateSet`. -/
theorem isOver_bitRevCircuit (p : ℕ) : (bitRevCircuit p).IsOver ElementaryGateSet := by
  intro g hg
  simp only [bitRevCircuit, List.mem_map] at hg
  obtain ⟨_, _, rfl⟩ := hg
  exact IsElementaryGate.swap

private theorem eval_bitRevPrefix_ket (p : ℕ) (k : ℕ) (hk : k ≤ p / 2) (x : Fin p → Bool) :
    Circuit.eval
        ((List.finRange k).map fun i ↦
          placeSwap (a := ⟨i.val, by omega⟩) (b := Fin.rev ⟨i.val, by omega⟩) (by
            intro h
            have hval := congrArg Fin.val h
            simp only [Fin.val_rev] at hval
            omega))
        (ket x) =
      ket (fun j : Fin p ↦ if j.val < k ∨ p - k ≤ j.val then x (Fin.rev j) else x j) := by
  induction k with
  | zero =>
    simp only [List.finRange_zero, List.map_nil, Circuit.eval_nil]
    congr 1; ext j
    simp
  | succ k ih =>
    have hsplit :
        ((List.finRange (k + 1)).map fun i : Fin (k + 1) ↦
          placeSwap (a := (⟨i.val, by have := i.isLt; omega⟩ : Fin p))
            (b := Fin.rev (⟨i.val, by have := i.isLt; omega⟩ : Fin p)) (by
              intro h; have hval := congrArg Fin.val h; simp only [Fin.val_rev] at hval
              have := i.isLt; omega)) =
        ((List.finRange k).map fun i : Fin k ↦
          placeSwap (a := (⟨i.val, by have := i.isLt; omega⟩ : Fin p))
            (b := Fin.rev (⟨i.val, by have := i.isLt; omega⟩ : Fin p)) (by
              intro h; have hval := congrArg Fin.val h; simp only [Fin.val_rev] at hval
              have := i.isLt; omega)) ++
        [placeSwap (a := (⟨k, by omega⟩ : Fin p)) (b := Fin.rev (⟨k, by omega⟩ : Fin p)) (by
            intro h; have hval := congrArg Fin.val h; simp only [Fin.val_rev] at hval; omega)] := by
      simp only [List.finRange_succ_last, List.map_append, List.map_map, List.map_singleton]
      rfl
    rw [hsplit, Circuit.eval_append, ih (by omega), Circuit.eval_cons, Circuit.eval_nil,
      eval_placeSwap_ket]
    congr 1; ext j
    have ha : ¬(k < k ∨ p - k ≤ k) := by omega
    have hb : ¬((Fin.rev (⟨k, by omega⟩ : Fin p)).val < k ∨
        p - k ≤ (Fin.rev (⟨k, by omega⟩ : Fin p)).val) := by
      simp only [Fin.val_rev]; omega
    by_cases hjb : j = Fin.rev ⟨k, by omega⟩
    · subst hjb
      rw [Function.update_self]
      simp only [ha, ↓reduceIte]
      have hcond : (Fin.rev (⟨k, by omega⟩ : Fin p)).val < k + 1 ∨
          p - (k + 1) ≤ (Fin.rev (⟨k, by omega⟩ : Fin p)).val := by
        simp only [Fin.val_rev]; omega
      simp only [hcond, ↓reduceIte, Fin.rev_rev]
    · rw [Function.update_of_ne hjb]
      by_cases hja : j = ⟨k, by omega⟩
      · subst hja
        rw [Function.update_self]
        simp only [hb, ↓reduceIte]
        have hcond : k < k + 1 ∨ p - (k + 1) ≤ k := Or.inl (Nat.lt_succ_self k)
        simp only [hcond, ↓reduceIte]
      · rw [Function.update_of_ne hja]
        have hne1 : j.val ≠ k := fun h ↦ hja (Fin.ext h)
        have hne2 : j.val ≠ p - (k + 1) := fun h ↦ hjb (Fin.ext (by simp [Fin.val_rev]; omega))
        have hiff : (j.val < k ∨ p - k ≤ j.val) ↔ (j.val < k + 1 ∨ p - (k + 1) ≤ j.val) := by
          omega
        exact if_congr hiff rfl rfl

/-- `bitRevCircuit p` permutes basis state `|x⟩` to `|revBits x⟩`. -/
theorem eval_bitRevCircuit_ket (p : ℕ) (x : Fin p → Bool) :
    Circuit.eval (bitRevCircuit p) (ket x) = ket (revBits x) := by
  rw [bitRevCircuit, eval_bitRevPrefix_ket p (p / 2) le_rfl x]
  congr 1; ext j
  by_cases h : j.val < p / 2 ∨ p - p / 2 ≤ j.val
  · simp only [h, ↓reduceIte, revBits]
  · have hmid : Fin.rev j = j := by
      ext; simp only [Fin.val_rev]; omega
    simp only [h, ↓reduceIte, revBits, hmid]

/-! ### Core QFT circuit before bit-reversal -/

/-- Phase rotation layer from control qubits `0, ..., p - 1` onto target MSB qubit `p`. -/
private noncomputable def qftPhaseLayer (p : ℕ) : Circuit (p + 1) :=
  (List.finRange p).map fun a ↦
    placeCtrlPhase (2 * Real.pi / (2 ^ (p + 1 - a.val) : ℝ)) (Fin.castSucc_ne_last a)

private theorem length_qftPhaseLayer (p : ℕ) : (qftPhaseLayer p).length = p := by
  simp [qftPhaseLayer]

private theorem isOver_qftPhaseLayer (p : ℕ) : (qftPhaseLayer p).IsOver ElementaryGateSet := by
  intro g hg
  simp only [qftPhaseLayer, List.mem_map] at hg
  obtain ⟨_, _, rfl⟩ := hg
  exact IsElementaryGate.ctrlPhase _

private theorem eval_qftPhasePrefix_ket (p k : ℕ) (hk : k ≤ p) (x : Fin (p + 1) → Bool) :
    Circuit.eval
        ((List.finRange k).map fun a ↦
          placeCtrlPhase (2 * Real.pi / (2 ^ (p + 1 - a.val) : ℝ))
            (a := ⟨a.val, by omega⟩) (b := Fin.last p)
            (fun h ↦ by have := congrArg Fin.val h; simp at this; omega))
        (ket x) =
      Complex.exp
        (2 * Real.pi * Complex.I * ((x (Fin.last p)).toNat : ℂ) *
          (∑ a : Fin k, ((x ⟨a.val, by omega⟩).toNat : ℂ) * (2 : ℂ) ^ a.val) /
          ((2 ^ (p + 1) : ℕ) : ℂ)) • ket x := by
  induction k with
  | zero =>
    simp [List.finRange_zero]
  | succ k ih =>
    have hsplit :
        ((List.finRange (k + 1)).map fun a ↦
          placeCtrlPhase (2 * Real.pi / (2 ^ (p + 1 - a.val) : ℝ))
            (a := ⟨a.val, by omega⟩) (b := Fin.last p)
            (fun h ↦ by have := congrArg Fin.val h; simp at this; omega)) =
        ((List.finRange k).map fun a ↦
          placeCtrlPhase (2 * Real.pi / (2 ^ (p + 1 - a.val) : ℝ))
            (a := ⟨a.val, by omega⟩) (b := Fin.last p)
            (fun h ↦ by have := congrArg Fin.val h; simp at this; omega)) ++
        [placeCtrlPhase (2 * Real.pi / (2 ^ (p + 1 - k) : ℝ))
            (a := ⟨k, by omega⟩) (b := Fin.last p)
            (fun h ↦ by have := congrArg Fin.val h; simp at this; omega)] := by
      simp only [List.finRange_succ_last, List.map_append, List.map_map, List.map_singleton]
      rfl
    rw [hsplit, Circuit.eval_append, ih (by omega), map_smul, Circuit.eval_cons, Circuit.eval_nil,
      eval_placeCtrlPhase_ket, smul_smul]
    congr 1
    rw [Fin.sum_univ_castSucc]
    have hpow : ((2 ^ (p + 1) : ℕ) : ℂ) = (2 : ℂ) ^ (p + 1 - k) * (2 : ℂ) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
      push_cast; rfl
    have hterm :
        (if x ⟨k, by omega⟩ && x (Fin.last p) then
            Complex.exp (Complex.I * ↑(2 * Real.pi / (2 ^ (p + 1 - k) : ℝ)))
          else 1) =
        Complex.exp
          (2 * Real.pi * Complex.I * ((x (Fin.last p)).toNat : ℂ) *
            (((x ⟨k, by omega⟩).toNat : ℂ) * (2 : ℂ) ^ k) /
            ((2 ^ (p + 1) : ℕ) : ℂ)) := by
      cases hx1 : x ⟨k, by omega⟩ <;> cases hx2 : x (Fin.last p)
      · simp
      · simp
      · simp
      · simp only [Bool.and_self, ↓reduceIte, Bool.toNat_true, Nat.cast_one, mul_one, one_mul]
        congr 1
        rw [hpow]
        have h2k : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
        have h2p : (2 : ℂ) ^ (p + 1 - k) ≠ 0 := pow_ne_zero (p + 1 - k) (by norm_num)
        push_cast
        field_simp
    rw [hterm, ← Complex.exp_add]
    congr 1
    have h2pos : ((2 ^ (p + 1) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ (by decide))
    simp only [Fin.val_castSucc, Fin.val_last]
    field_simp

private theorem eval_qftPhaseLayer_ket (p : ℕ) (x : Fin (p + 1) → Bool) :
    Circuit.eval (qftPhaseLayer p) (ket x) =
      Complex.exp
        (2 * Real.pi * Complex.I * ((x (Fin.last p)).toNat : ℂ) *
          ((BitString.equivFin p (Fin.init x) : ℕ) : ℂ) /
          ((2 ^ (p + 1) : ℕ) : ℂ)) • ket x := by
  have h := eval_qftPhasePrefix_ket p p le_rfl x
  have heq :
      ((List.finRange p).map fun a ↦
        placeCtrlPhase (2 * Real.pi / (2 ^ (p + 1 - a.val) : ℝ))
          (a := ⟨a.val, by omega⟩) (b := Fin.last p)
          (fun h ↦ by have := congrArg Fin.val h; simp at this; omega)) =
      qftPhaseLayer p := rfl
  rw [heq] at h
  rw [h]
  congr 1
  rw [BitString.val_equivFin_eq_sum]
  push_cast
  rfl

/-- Recursive core of the QFT circuit (produces bit-reversed output). -/
noncomputable def qftCore : (p : ℕ) → Circuit p
  | 0 => []
  | p + 1 => [placeH (Fin.last p)] ++ qftPhaseLayer p ++ (qftCore p).mapWires Fin.castSuccEmb

private theorem length_qftCore (p : ℕ) : (qftCore p).length = p * (p + 1) / 2 := by
  induction p with
  | zero => simp [qftCore]
  | succ p ih =>
    simp only [qftCore, List.length_append, List.length_singleton, length_qftPhaseLayer,
      length_mapWires, ih]
    have hmul : (p + 1) * (p + 1 + 1) = p * (p + 1) + 2 * (p + 1) := by ring
    rw [hmul, Nat.add_mul_div_left _ _ (by decide)]
    omega

private theorem isOver_qftCore (p : ℕ) : (qftCore p).IsOver ElementaryGateSet := by
  induction p with
  | zero => intro _ hg; simp [qftCore] at hg
  | succ p ih =>
    rw [qftCore, isOver_append, isOver_append]
    refine ⟨⟨?_, isOver_qftPhaseLayer p⟩, isOver_mapWires ih⟩
    intro g hg; simp only [List.mem_singleton] at hg; rw [hg]
    exact IsElementaryGate.hadamard

private theorem eval_qftCore_ket_apply (p : ℕ) (x y : Fin p → Bool) :
    (Circuit.eval (qftCore p) (ket x)).ofLp y =
      Complex.exp
        (2 * Real.pi * Complex.I * ((BitString.equivFin p (revBits y) : ℕ) : ℂ) *
          ((BitString.equivFin p x : ℕ) : ℂ) / ((2 ^ p : ℕ) : ℂ)) /
        (Real.sqrt (2 ^ p) : ℝ) := by
  induction p with
  | zero =>
    have hyx : y = x := Subsingleton.elim y x
    simp [qftCore, hyx]
  | succ p ih =>
    rw [qftCore, Circuit.eval_append, Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil,
      eval_placeH_ket, map_smul, map_add, map_smul, eval_qftPhaseLayer_ket, map_smul,
      eval_qftPhaseLayer_ket, map_add, map_smul, map_smul, map_smul]
    simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    rw [eval_mapWires_ket, eval_mapWires_ket, embedKet_apply, embedKet_apply]
    have hcomp (b : Bool) : Function.update x (Fin.last p) b ∘ Fin.castSuccEmb = Fin.init x := by
      ext i
      simp [Fin.init]
    have hagree (b : Bool) :
        AgreeOff Fin.castSuccEmb y (Function.update x (Fin.last p) b) ↔ y (Fin.last p) = b := by
      constructor
      · intro h
        have := h (Fin.last p) fun i hi ↦ Fin.castSucc_ne_last i hi
        simpa using this
      · intro h j hj
        revert hj
        refine Fin.lastCases (fun _ ↦ by simpa using h) (fun i hj ↦ absurd rfl (hj i)) j
    have hyc : y ∘ Fin.castSuccEmb = Fin.init y := rfl
    simp only [hcomp, hyc, if_congr (hagree _) rfl rfl, Function.update_self,
      ih (Fin.init x) (Fin.init y)]
    have hsqrt :
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((Real.sqrt (2 ^ p) : ℝ) : ℂ)⁻¹ =
          ((Real.sqrt (2 ^ (p + 1)) : ℝ) : ℂ)⁻¹ := by
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
        ← Real.sqrt_mul (by positivity), pow_succ, mul_comm (2 ^ p : ℝ) 2, Complex.ofReal_inv]
    have hvalx : ((BitString.equivFin (p + 1) x : ℕ) : ℂ) =
        ((BitString.equivFin p (Fin.init x) : ℕ) : ℂ) +
          ((x (Fin.last p)).toNat : ℂ) * ((2 ^ p : ℕ) : ℂ) := by
      exact_mod_cast BitString.val_equivFin_succ x
    have hvaly : ((BitString.equivFin (p + 1) (revBits y) : ℕ) : ℂ) =
        ((y (Fin.last p)).toNat : ℂ) +
          2 * ((BitString.equivFin p (revBits (Fin.init y)) : ℕ) : ℂ) := by
      rw [revBits_eq_cons]
      exact_mod_cast BitString.val_equivFin_cons (y (Fin.last p)) (revBits (Fin.init y))
    have h2p0 : ((2 ^ p : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ (by decide))
    have h2p10 : ((2 ^ (p + 1) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ (by decide))
    have h2p1 : ((2 ^ (p + 1) : ℕ) : ℂ) = 2 * ((2 ^ p : ℕ) : ℂ) := by
      rw [pow_succ, mul_comm]; push_cast; rfl
    have hexp_per (k : ℕ) : Complex.exp (2 * Real.pi * Complex.I * (k : ℂ)) = 1 := by
      rw [show (2 : ℂ) * Real.pi * Complex.I * (k : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) by
        ring]
      exact Complex.exp_nat_mul_two_pi_mul_I k
    cases hyl : y (Fin.last p)
    · simp only [hyl, Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, Nat.cast_zero, mul_zero,
        zero_mul, zero_div, Complex.exp_zero, one_mul, add_zero, zero_add] at hvaly ⊢
      have hrearr :
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
              (Complex.exp (2 * Real.pi * Complex.I *
                ((BitString.equivFin p (revBits (Fin.init y)) : ℕ) : ℂ) *
                ((BitString.equivFin p (Fin.init x) : ℕ) : ℂ) / ((2 ^ p : ℕ) : ℂ)) /
                ((Real.sqrt (2 ^ p) : ℝ) : ℂ)) =
            Complex.exp (2 * Real.pi * Complex.I *
              ((BitString.equivFin p (revBits (Fin.init y)) : ℕ) : ℂ) *
              ((BitString.equivFin p (Fin.init x) : ℕ) : ℂ) / ((2 ^ p : ℕ) : ℂ)) *
              ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((Real.sqrt (2 ^ p) : ℝ) : ℂ)⁻¹) := by ring
      rw [hrearr, hsqrt, ← div_eq_mul_inv]
      congr 1
      rw [hvaly, hvalx, h2p1]
      have hdiff :
          2 * Real.pi * Complex.I *
              (2 * ((BitString.equivFin p (revBits (Fin.init y)) : ℕ) : ℂ)) *
              (((BitString.equivFin p (Fin.init x) : ℕ) : ℂ) +
                ((x (Fin.last p)).toNat : ℂ) * ((2 ^ p : ℕ) : ℂ)) /
              (2 * ((2 ^ p : ℕ) : ℂ)) =
          2 * Real.pi * Complex.I * ((BitString.equivFin p (revBits (Fin.init y)) : ℕ) : ℂ) *
              ((BitString.equivFin p (Fin.init x) : ℕ) : ℂ) / ((2 ^ p : ℕ) : ℂ) +
            2 * Real.pi * Complex.I *
              (((BitString.equivFin p (revBits (Fin.init y)) : ℕ) *
                (x (Fin.last p)).toNat : ℕ) : ℂ) := by
        push_cast; field_simp
      rw [hdiff]
      conv_rhs => rw [Complex.exp_add, hexp_per, mul_one]
    · simp only [hyl, Bool.true_eq_false, ↓reduceIte, mul_zero, zero_add, Bool.toNat_true,
        Nat.cast_one, mul_one] at hvaly ⊢
      have hsign : (if x (Fin.last p) then (-1 : ℂ) else 1) =
          Complex.exp (2 * Real.pi * Complex.I * ((x (Fin.last p)).toNat : ℂ) *
            ((2 ^ p : ℕ) : ℂ) / ((2 ^ (p + 1) : ℕ) : ℂ)) := by
        cases hx : x (Fin.last p)
        · simp
        · simp only [↓reduceIte, Bool.toNat_true, Nat.cast_one, mul_one, h2p1]
          have hpi : 2 * Real.pi * Complex.I * ((2 ^ p : ℕ) : ℂ) / (2 * ((2 ^ p : ℕ) : ℂ)) =
              Real.pi * Complex.I := by field_simp
          rw [hpi, Complex.exp_pi_mul_I]
      have hinit_upd : Fin.init (Function.update x (Fin.last p) true) = Fin.init x := by
        ext i; simp [Fin.init]
      rw [hinit_upd, hsign]
      have hrearr :
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            (Complex.exp (2 * Real.pi * Complex.I * ((x (Fin.last p)).toNat : ℂ) *
              ((2 ^ p : ℕ) : ℂ) / ((2 ^ (p + 1) : ℕ) : ℂ)) *
              (Complex.exp (2 * Real.pi * Complex.I *
                ((BitString.equivFin p (Fin.init x) : ℕ) : ℂ) / ((2 ^ (p + 1) : ℕ) : ℂ)) *
                (Complex.exp (2 * Real.pi * Complex.I *
                  ((BitString.equivFin p (revBits (Fin.init y)) : ℕ) : ℂ) *
                  ((BitString.equivFin p (Fin.init x) : ℕ) : ℂ) / ((2 ^ p : ℕ) : ℂ)) /
                  ((Real.sqrt (2 ^ p) : ℝ) : ℂ)))) =
          (Complex.exp (2 * Real.pi * Complex.I * ((x (Fin.last p)).toNat : ℂ) *
              ((2 ^ p : ℕ) : ℂ) / ((2 ^ (p + 1) : ℕ) : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * ((BitString.equivFin p (Fin.init x) : ℕ) : ℂ) /
              ((2 ^ (p + 1) : ℕ) : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I *
              ((BitString.equivFin p (revBits (Fin.init y)) : ℕ) : ℂ) *
              ((BitString.equivFin p (Fin.init x) : ℕ) : ℂ) / ((2 ^ p : ℕ) : ℂ))) *
            ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((Real.sqrt (2 ^ p) : ℝ) : ℂ)⁻¹) := by ring
      rw [hrearr, hsqrt, ← div_eq_mul_inv, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      rw [hvaly, hvalx, h2p1]
      have hdiff :
          2 * Real.pi * Complex.I *
              (1 + 2 * ((BitString.equivFin p (revBits (Fin.init y)) : ℕ) : ℂ)) *
              (((BitString.equivFin p (Fin.init x) : ℕ) : ℂ) +
                ((x (Fin.last p)).toNat : ℂ) * ((2 ^ p : ℕ) : ℂ)) /
              (2 * ((2 ^ p : ℕ) : ℂ)) =
          (2 * Real.pi * Complex.I * ((x (Fin.last p)).toNat : ℂ) * ((2 ^ p : ℕ) : ℂ) /
              (2 * ((2 ^ p : ℕ) : ℂ)) +
            2 * Real.pi * Complex.I * ((BitString.equivFin p (Fin.init x) : ℕ) : ℂ) /
              (2 * ((2 ^ p : ℕ) : ℂ)) +
            2 * Real.pi * Complex.I * ((BitString.equivFin p (revBits (Fin.init y)) : ℕ) : ℂ) *
              ((BitString.equivFin p (Fin.init x) : ℕ) : ℂ) / ((2 ^ p : ℕ) : ℂ)) +
            2 * Real.pi * Complex.I *
              (((BitString.equivFin p (revBits (Fin.init y)) : ℕ) *
                (x (Fin.last p)).toNat : ℕ) : ℂ) := by
        push_cast; field_simp; ring
      rw [hdiff]
      conv_rhs => rw [Complex.exp_add, hexp_per, mul_one]

/-! ### Full QFT and inverse QFT circuits -/

/-- Explicit `p`-qubit quantum Fourier transform circuit over `ElementaryGateSet`. -/
noncomputable def qftCircuit (p : ℕ) : Circuit p :=
  qftCore p ++ bitRevCircuit p

/-- Explicit `p`-qubit inverse quantum Fourier transform circuit over `ElementaryGateSet`. -/
noncomputable def invQftCircuit (p : ℕ) : Circuit p :=
  circuitInv (qftCircuit p)

/-- Gate count bound `(qftCircuit p).length ≤ p^2 + p`. -/
theorem length_qftCircuit_le (p : ℕ) : (qftCircuit p).length ≤ p ^ 2 + p := by
  simp only [qftCircuit, List.length_append, length_qftCore, length_bitRevCircuit]
  have h1 : 2 * (p * (p + 1) / 2) ≤ p * (p + 1) := Nat.mul_div_le _ 2
  have h2 : 2 * (p / 2) ≤ p := Nat.mul_div_le _ 2
  nlinarith

/-- Gate count bound `(invQftCircuit p).length ≤ p^2 + p`. -/
theorem length_invQftCircuit_le (p : ℕ) : (invQftCircuit p).length ≤ p ^ 2 + p := by
  rw [invQftCircuit, length_circuitInv]
  exact length_qftCircuit_le p

/-- Every gate in `qftCircuit p` belongs to `ElementaryGateSet`. -/
theorem isOver_qftCircuit (p : ℕ) : (qftCircuit p).IsOver ElementaryGateSet :=
  isOver_append.mpr ⟨isOver_qftCore p, isOver_bitRevCircuit p⟩

/-- Every gate in `invQftCircuit p` belongs to `ElementaryGateSet`. -/
theorem isOver_invQftCircuit (p : ℕ) : (invQftCircuit p).IsOver ElementaryGateSet :=
  isOver_circuitInv mem_elementaryGateSet_inv (isOver_qftCircuit p)

/-- Exact amplitude formula for `qftCircuit p`: matches `Cslib.Quantum.qft (2 ^ p)`. -/
theorem eval_qftCircuit_ket_apply (p : ℕ) (x y : Fin p → Bool) :
    (Circuit.eval (qftCircuit p) (ket x)).ofLp y =
      Complex.exp
        (2 * Real.pi * Complex.I * ((BitString.equivFin p y : ℕ) : ℂ) *
          ((BitString.equivFin p x : ℕ) : ℂ) / ((2 ^ p : ℕ) : ℂ)) /
        (Real.sqrt (2 ^ p) : ℝ) := by
  rw [qftCircuit, Circuit.eval_append]
  have hsum := sum_smul_ket (Circuit.eval (qftCore p) (ket x))
  conv_lhs => rw [← hsum]
  rw [map_sum]
  simp only [map_smul, eval_bitRevCircuit_ket, WithLp.ofLp_sum, Finset.sum_apply,
    WithLp.ofLp_smul, Pi.smul_apply, ket_apply, smul_eq_mul]
  rw [sum_eq_single (revBits y)]
  · simp [eval_qftCore_ket_apply]
  · intro z _ hz
    have : y ≠ revBits z := fun h ↦ hz (by rw [h, revBits_revBits])
    simp [this]
  · intro h; exact absurd (mem_univ _) h

/-- `qftCircuit p` realizes `Cslib.Quantum.qft (2 ^ p)` on `ZMod (2 ^ p)` via
`BitString.equivFin p`. -/
theorem eval_qftCircuit_eq_qft (p : ℕ) (x y : Fin p → Bool) :
    (Circuit.eval (qftCircuit p) (ket x)).ofLp y =
      (qft (2 ^ p) : Matrix (ZMod (2 ^ p)) (ZMod (2 ^ p)) ℂ)
        ((BitString.equivFin p y : ℕ) : ZMod (2 ^ p))
        ((BitString.equivFin p x : ℕ) : ZMod (2 ^ p)) := by
  have : NeZero (2 ^ p) := ⟨pow_ne_zero p (by decide)⟩
  rw [eval_qftCircuit_ket_apply, qft_apply_eq_exp]
  simp only [ZMod.val_natCast, Nat.mod_eq_of_lt (BitString.equivFin p y).isLt,
    Nat.mod_eq_of_lt (BitString.equivFin p x).isLt]
  push_cast
  rfl

/-- Exact amplitude formula for `invQftCircuit p`:
`⟨y | QFT⁻¹ | x⟩ = exp(-2πi · y · x / 2^p) / √(2^p)`. -/
theorem eval_invQftCircuit_ket_apply (p : ℕ) (x y : Fin p → Bool) :
    (Circuit.eval (invQftCircuit p) (ket x)).ofLp y =
      Complex.exp
        (-(2 * Real.pi * Complex.I * ((BitString.equivFin p y : ℕ) : ℂ) *
          ((BitString.equivFin p x : ℕ) : ℂ) / ((2 ^ p : ℕ) : ℂ))) /
        (Real.sqrt (2 ^ p) : ℝ) := by
  have hstar : (Circuit.matrix (invQftCircuit p) : Matrix _ _ ℂ) y x =
      star ((Circuit.matrix (qftCircuit p) : Matrix _ _ ℂ) x y) := by
    rw [invQftCircuit, matrix_circuitInv]
    rfl
  rw [Circuit.eval_ket_apply, hstar, ← Circuit.eval_ket_apply, eval_qftCircuit_ket_apply]
  simp only [Complex.star_def, map_div₀, ← Complex.exp_conj, Complex.conj_ofReal]
  congr 1
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
  ring

end Papers.arxiv_2510_02399
