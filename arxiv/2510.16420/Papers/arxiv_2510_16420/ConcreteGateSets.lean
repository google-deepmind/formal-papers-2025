module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Husted Kjelstrøm, Andreas
   Pavlogiannis, Jaco van de Pol, "Exact Quantum Circuit Optimization is co-NQP-hard",
   arXiv:2510.16420v1, https://arxiv.org/abs/2510.16420. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16420.GateSets
import CslibFrontier.Computability.Circuit.Quantum.Code
import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Concrete Gate Sets (`{H, TOF}` and Clifford+T) and 24-Gate Toffoli Decomposition

This module defines the concrete finite gate sets `htofFiniteGateSet` (`{H, TOF}`) and
`cliffordTFiniteGateSet` (`{S, H, CX, T}`), proves their exact dyadic presentations over
`ℤ[1/2, e^{iπ/4}]`, and establishes the exact 24-gate Clifford+T decomposition of `Gate.toffoli`
used in `MainTheorems.lean`.
-/

public section

namespace Papers.arxiv_2510_16420

open Cslib.Complexity Cslib.Quantum Turing.MultiTapeTM
open scoped BigOperators Matrix

private def dyadicZero : (Fin 1 → Bool) → Option (Bool × Fin 4) := fun _ => none
private def dyadicOne : (Fin 1 → Bool) → Option (Bool × Fin 4) := fun _ => some (false, 0)
private def dyadicI : (Fin 1 → Bool) → Option (Bool × Fin 4) := fun _ => some (false, 2)
private def dyadicOmega : (Fin 1 → Bool) → Option (Bool × Fin 4) := fun _ => some (false, 1)
private def dyadicInvSqrt2 : (Fin 1 → Bool) → Option (Bool × Fin 4) :=
  fun r => if r 0 then some (true, 3) else some (false, 1)
private def dyadicNegInvSqrt2 : (Fin 1 → Bool) → Option (Bool × Fin 4) :=
  fun r => if r 0 then some (true, 1) else some (false, 3)

theorem sum_fin1_bool (f : (Fin 1 → Bool) → ℂ) :
    (∑ r : Fin 1 → Bool, f r) = f (fun _ => false) + f (fun _ => true) := by
  have heq : (∑ r : Fin 1 → Bool, f r) = ∑ b : Bool, f (fun _ => b) :=
    Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ _ fun r => by
      congr 1; funext i; rw [Fin.eq_zero i]; rfl
  rw [heq, Fintype.sum_bool, add_comm]

private theorem sum_dyadicZero : ∑ r : Fin 1 → Bool, dyadicTermVal (dyadicZero r) = 0 := by
  simp [dyadicZero, dyadicTermVal_none]

private theorem sum_dyadicOne : ∑ r : Fin 1 → Bool, dyadicTermVal (dyadicOne r) = 2 := by
  rw [sum_fin1_bool]; simp [dyadicOne, dyadicTermVal_some]; ring

private theorem sum_dyadicI :
    ∑ r : Fin 1 → Bool, dyadicTermVal (dyadicI r) = 2 * Complex.I := by
  rw [sum_fin1_bool]; simp [dyadicI, dyadicTermVal_some, omega8_sq]; ring

private theorem sum_dyadicOmega :
    ∑ r : Fin 1 → Bool, dyadicTermVal (dyadicOmega r) = 2 * omega8 := by
  rw [sum_fin1_bool]; simp [dyadicOmega, dyadicTermVal_some]; ring

private theorem two_mul_inv_sqrt_two :
    (2 : ℂ) * ((Real.sqrt 2)⁻¹ : ℝ) = ((Real.sqrt 2 : ℝ) : ℂ) := by
  norm_cast
  have hpos : (Real.sqrt 2 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  field_simp [hpos]
  exact (Real.sq_sqrt (by norm_num)).symm

private theorem sum_dyadicInvSqrt2 :
    ∑ r : Fin 1 → Bool, dyadicTermVal (dyadicInvSqrt2 r) = (2 : ℂ) * ((Real.sqrt 2)⁻¹ : ℝ) := by
  rw [sum_fin1_bool, two_mul_inv_sqrt_two]
  change 1 * omega8 ^ 1 + (-1 : ℂ) * omega8 ^ 3 = ((Real.sqrt 2 : ℝ) : ℂ)
  rw [pow_one, omega8_cube, omega8_eq]
  push_cast; ring

private theorem sum_dyadicNegInvSqrt2 :
    ∑ r : Fin 1 → Bool, dyadicTermVal (dyadicNegInvSqrt2 r) =
      (2 : ℂ) * (-((Real.sqrt 2)⁻¹ : ℝ)) := by
  rw [sum_fin1_bool]
  rw [show (2 : ℂ) * (-((Real.sqrt 2)⁻¹ : ℝ)) = -((2 : ℂ) * ((Real.sqrt 2)⁻¹ : ℝ)) by ring,
    two_mul_inv_sqrt_two]
  change 1 * omega8 ^ 3 + (-1 : ℂ) * omega8 ^ 1 = -((Real.sqrt 2 : ℝ) : ℂ)
  rw [pow_one, omega8_cube, omega8_eq]
  push_cast; ring

/-- The concrete finite gate set `{H, TOF}` (`true ↦ H`, `false ↦ TOF`). -/
noncomputable abbrev htofFiniteGateSet : FiniteGateSet where
  Index := Bool
  fintypeIndex := inferInstance
  decidableEqIndex := inferInstance
  encIndex := encBool
  arity := fun b => if b then 1 else 3
  gate := fun b => match b with
    | true => Gate.hadamard
    | false => Gate.toffoli

theorem htofFiniteGateSet_toSet : htofFiniteGateSet.toSet = htofGateSet := by
  ext ⟨k, G⟩
  simp only [FiniteGateSet.toSet_def, htofGateSet_def, Set.mem_range, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨b, hb⟩
    cases b
    · exact Or.inr hb.symm
    · exact Or.inl hb.symm
  · rintro (h | h)
    · exact ⟨true, h.symm⟩
    · exact ⟨false, h.symm⟩

private theorem gate_toffoli_apply (v u : Fin 3 → Bool) :
    (Gate.toffoli : Matrix _ _ ℂ) v u =
      if v = Function.update u 2 (u 2 ^^ (u 0 && u 1)) then 1 else 0 :=
  Gate.ofPerm_apply _ v u

private theorem gate_cnot_apply (v u : Fin 2 → Bool) :
    (Gate.cnot : Matrix _ _ ℂ) v u =
      if v = Function.update u 1 (u 1 ^^ u 0) then 1 else 0 :=
  Gate.ofPerm_apply _ v u

/-- `{H, TOF}` has an exact dyadic presentation over `ℤ[1/2, e^{iπ/4}]`. -/
noncomputable def htofFiniteGateSetIsExactDyadic : htofFiniteGateSet.IsExactDyadic where
  dyadicShift _ := 1
  branchBits := 1
  term := fun i => match i with
    | true => fun v u => if v 0 && u 0 then dyadicNegInvSqrt2 else dyadicInvSqrt2
    | false => fun v u =>
      if v = Function.update u 2 (u 2 ^^ (u 0 && u 1)) then dyadicOne else dyadicZero
  entry_eq := fun i v u => by
    cases i with
    | true =>
      dsimp only [htofFiniteGateSet]
      rw [pow_one, Gate.hadamard_apply]
      cases v 0 <;> cases u 0 <;> simp [sum_dyadicNegInvSqrt2, sum_dyadicInvSqrt2]
    | false =>
      dsimp only [htofFiniteGateSet]
      rw [pow_one, gate_toffoli_apply]
      split_ifs
      · rw [mul_one]; exact sum_dyadicOne.symm
      · rw [mul_zero]; exact sum_dyadicZero.symm

/-- Fixed-width 2-bit encoding of `Fin 4`. -/
@[expose] def encFin4 : Fin 4 ↪ List Bool :=
  ⟨fun i => [decide (i.1 ≥ 2), decide (i.1 % 2 = 1)], fun a b h => by
    fin_cases a <;> fin_cases b <;> first | rfl | cases h⟩

/-- The concrete Clifford+T finite gate set `{S, H, CX, T}` indexed by `Fin 4`
(`0 ↦ S`, `1 ↦ H`, `2 ↦ CX`, `3 ↦ T`). -/
noncomputable abbrev cliffordTFiniteGateSet : FiniteGateSet where
  Index := Fin 4
  fintypeIndex := inferInstance
  decidableEqIndex := inferInstance
  encIndex := encFin4
  arity := fun i => match i with
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => 1
    | ⟨2, _⟩ => 2
    | ⟨3, _⟩ => 1
  gate := fun i => match i with
    | ⟨0, _⟩ => phaseS
    | ⟨1, _⟩ => Gate.hadamard
    | ⟨2, _⟩ => Gate.cnot
    | ⟨3, _⟩ => Gate.phaseT

theorem cliffordTFiniteGateSet_toSet : cliffordTFiniteGateSet.toSet = cliffordTGateSet := by
  ext ⟨k, G⟩
  simp only [FiniteGateSet.toSet_def, cliffordTGateSet_def, Set.mem_range, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact Or.inl hi.symm
    · exact Or.inr (Or.inl hi.symm)
    · exact Or.inr (Or.inr (Or.inl hi.symm))
    · exact Or.inr (Or.inr (Or.inr hi.symm))
  · rintro (h | h | h | h)
    · exact ⟨0, h.symm⟩
    · exact ⟨1, h.symm⟩
    · exact ⟨2, h.symm⟩
    · exact ⟨3, h.symm⟩

/-- Clifford+T has an exact dyadic presentation over `ℤ[1/2, e^{iπ/4}]`. -/
noncomputable def cliffordTFiniteGateSetIsExactDyadic : cliffordTFiniteGateSet.IsExactDyadic where
  dyadicShift _ := 1
  branchBits := 1
  term := fun i => match i with
    | ⟨0, _⟩ => fun v u =>
      if v 0 = u 0 then (if u 0 then dyadicI else dyadicOne) else dyadicZero
    | ⟨1, _⟩ => fun v u =>
      if v 0 && u 0 then dyadicNegInvSqrt2 else dyadicInvSqrt2
    | ⟨2, _⟩ => fun v u =>
      if v = Function.update u 1 (u 1 ^^ u 0) then dyadicOne else dyadicZero
    | ⟨3, _⟩ => fun v u =>
      if v 0 = u 0 then (if u 0 then dyadicOmega else dyadicOne) else dyadicZero
  entry_eq := fun i v u => by
    fin_cases i
    · dsimp only [cliffordTFiniteGateSet]
      rw [pow_one, phaseS_apply]
      split_ifs
      · exact sum_dyadicI.symm
      · rw [mul_one]; exact sum_dyadicOne.symm
      · rw [mul_zero]; exact sum_dyadicZero.symm
    · dsimp only [cliffordTFiniteGateSet]
      rw [pow_one, Gate.hadamard_apply]
      cases v 0 <;> cases u 0 <;> simp [sum_dyadicNegInvSqrt2, sum_dyadicInvSqrt2]
    · dsimp only [cliffordTFiniteGateSet]
      rw [pow_one, gate_cnot_apply]
      split_ifs
      · rw [mul_one]; exact sum_dyadicOne.symm
      · rw [mul_zero]; exact sum_dyadicZero.symm
    · dsimp only [cliffordTFiniteGateSet]
      rw [pow_one, Gate.phaseT_apply]
      split_ifs
      · exact sum_dyadicOmega.symm
      · rw [mul_one]; exact sum_dyadicOne.symm
      · rw [mul_zero]; exact sum_dyadicZero.symm

/-! ### Exact 24-Gate Toffoli Decomposition over Clifford+T (`{S, H, CX, T}`) -/

/-- Single-qubit wire embedding `Fin 1 ↪ Fin n` targeting wire `j`. -/
@[expose] def emb1 {n : ℕ} (j : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ => j, fun a b _ => Subsingleton.elim a b⟩

theorem emb1_apply {n : ℕ} (j : Fin n) (i : Fin 1) : emb1 j i = j := rfl

/-- Two-qubit wire embedding `Fin 2 ↪ Fin n` targeting distinct wires `a` and `b`. -/
@[expose] def emb2 {n : ℕ} {a b : Fin n} (hab : a ≠ b) : Fin 2 ↪ Fin n :=
  ⟨![a, b], fun i j hij => by
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij hab | exact absurd hij.symm hab⟩

theorem emb2_apply_zero {n : ℕ} {a b : Fin n} (hab : a ≠ b) : emb2 hab 0 = a := rfl
theorem emb2_apply_one {n : ℕ} {a b : Fin n} (hab : a ≠ b) : emb2 hab 1 = b := rfl

theorem eval_phaseS_ket {n : ℕ} (j : Fin n) (x : Fin n → Bool) :
    (PlacedGate.mk 1 phaseS (emb1 j)).eval (ket x) =
      (if x j then omega8 ^ 2 else 1) • ket x := by
  ext y
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply, PiLp.smul_apply, ket_apply,
    smul_eq_mul]
  by_cases hyx : y = x
  · subst hyx
    simp only [↓reduceIte, mul_one, phaseS_apply, Function.comp_apply, emb1_apply, omega8_sq,
      implies_true]; rfl
  · rw [ite_eq_right hyx, mul_zero]
    split_ifs with h1
    · rw [phaseS_apply]
      simp only [Function.comp_apply, emb1_apply]
      by_cases h2 : y j = x j
      · exfalso; apply hyx; funext k
        by_cases hk : k = j
        · subst hk; exact h2
        · exact h1 k fun ⟨_, hi⟩ => hk hi.symm
      · exact ite_eq_right h2
    · rfl

theorem eval_phaseT_ket {n : ℕ} (j : Fin n) (x : Fin n → Bool) :
    (PlacedGate.mk 1 Gate.phaseT (emb1 j)).eval (ket x) =
      (if x j then omega8 else 1) • ket x := by
  ext y
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply, PiLp.smul_apply, ket_apply,
    smul_eq_mul]
  by_cases hyx : y = x
  · subst hyx
    simp only [↓reduceIte, mul_one, Gate.phaseT_apply, Function.comp_apply, emb1_apply,
      implies_true]; rfl
  · rw [ite_eq_right hyx, mul_zero]
    split_ifs with h1
    · rw [Gate.phaseT_apply]
      simp only [Function.comp_apply, emb1_apply]
      by_cases h2 : y j = x j
      · exfalso; apply hyx; funext k
        by_cases hk : k = j
        · subst hk; exact h2
        · exact h1 k fun ⟨_, hi⟩ => hk hi.symm
      · exact ite_eq_right h2
    · rfl

theorem eval_cnot_ket {n : ℕ} {a b : Fin n} (hab : a ≠ b) (x : Fin n → Bool) :
    (PlacedGate.mk 2 Gate.cnot (emb2 hab)).eval (ket x) =
      ket (Function.update x b (x b ^^ x a)) := by
  have h := PlacedGate.eval_ofPerm_ket_of_update
    (σ := (show Function.Involutive (fun z : Fin 2 → Bool => Function.update z 1 (z 1 ^^ z 0)) from
      fun z => by funext i; fin_cases i <;> simp [Function.update]).toPerm _)
    (emb2 hab) (1 : Fin 2) (fun z => z 1 ^^ z 0) (fun _ => rfl) x
  simpa [Gate.cnot, Gate.ofInvolutive, emb2_apply_zero, emb2_apply_one] using h

theorem eval_hadamard_ket {n : ℕ} (j : Fin n) (x : Fin n → Bool) :
    (PlacedGate.mk 1 Gate.hadamard (emb1 j)).eval (ket x) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (ket (Function.update x j false) +
          (if x j then (-1 : ℂ) else 1) • ket (Function.update x j true)) := by
  ext y
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply]
  by_cases hoff : ∀ k : Fin n,
      (¬ ∃ i : Fin 1, (PlacedGate.mk 1 Gate.hadamard (emb1 j)).wires i = k) → y k = x k
  · rw [ite_eq_left hoff]
    simp only [PiLp.smul_apply, PiLp.add_apply, ket_apply, smul_eq_mul, Gate.hadamard_apply,
      Function.comp_apply, emb1_apply]
    have hcase : y = Function.update x j (y j) := by
      funext k
      by_cases hk : k = j
      · subst hk; simp
      · simp [hk, hoff k fun ⟨_, hi⟩ => hk hi.symm]
    rcases Bool.dichotomy (y j) with hyj | hyj
    · have h1 : y = Function.update x j false := by rw [← hyj]; exact hcase
      have h2 : y ≠ Function.update x j true := fun h => by
        have := congrFun h j; simp [hyj] at this
      rw [ite_eq_left h1, ite_eq_right h2]; simp [hyj]
    · have h1 : y ≠ Function.update x j false := fun h => by
        have := congrFun h j; simp [hyj] at this
      have h2 : y = Function.update x j true := by rw [← hyj]; exact hcase
      rw [ite_eq_right h1, ite_eq_left h2]; simp [hyj, mul_comm]
  · rw [ite_eq_right hoff]
    simp only [PiLp.smul_apply, PiLp.add_apply, ket_apply, smul_eq_mul]
    have hne : ∀ b : Bool, y ≠ Function.update x j b := fun b h => by
      apply hoff; intro k hk
      have hkj : k ≠ j := fun h' => hk ⟨0, h'.symm⟩
      rw [h, Function.update_of_ne hkj]
    simp [hne false, hne true]

/-- Middle 22-gate `{S, CX, T}` phase circuit implementing `CCZ` on 3 qubits (`0, 1, 2`). -/
@[expose] def cliffordTCczDesc : List (PlacedGateDesc cliffordTFiniteGateSet) :=
  [⟨2, [1, 2]⟩, ⟨0, [2]⟩, ⟨0, [2]⟩, ⟨0, [2]⟩, ⟨3, [2]⟩,
   ⟨2, [0, 2]⟩, ⟨3, [2]⟩,
   ⟨2, [1, 2]⟩, ⟨0, [2]⟩, ⟨0, [2]⟩, ⟨0, [2]⟩, ⟨3, [2]⟩,
   ⟨2, [0, 2]⟩, ⟨3, [2]⟩,
   ⟨3, [1]⟩, ⟨2, [0, 1]⟩, ⟨3, [0]⟩,
   ⟨0, [1]⟩, ⟨0, [1]⟩, ⟨0, [1]⟩, ⟨3, [1]⟩, ⟨2, [0, 1]⟩]

/-- Exact 24-gate Clifford+T Toffoli decomposition `H 2; CCZ; H 2` on wires `[0, 1, 2]`. -/
@[expose] def cliffordTToffoliDesc : List (PlacedGateDesc cliffordTFiniteGateSet) :=
  [⟨1, [2]⟩] ++ cliffordTCczDesc ++ [⟨1, [2]⟩]

/-- Semantic 3-qubit `{S, CX, T}` circuit corresponding to `cliffordTCczDesc`. -/
@[expose] noncomputable def cliffordTCczCircuit : Circuit 3 :=
  let gS (j : Fin 3) : PlacedGate 3 := ⟨1, phaseS, emb1 j⟩
  let gT (j : Fin 3) : PlacedGate 3 := ⟨1, Gate.phaseT, emb1 j⟩
  let gCX {a b : Fin 3} (h : a ≠ b) : PlacedGate 3 := ⟨2, Gate.cnot, emb2 h⟩
  [gCX (a := 1) (b := 2) (by decide), gS 2, gS 2, gS 2, gT 2,
   gCX (a := 0) (b := 2) (by decide), gT 2,
   gCX (a := 1) (b := 2) (by decide), gS 2, gS 2, gS 2, gT 2,
   gCX (a := 0) (b := 2) (by decide), gT 2,
   gT 1, gCX (a := 0) (b := 1) (by decide), gT 0,
   gS 1, gS 1, gS 1, gT 1, gCX (a := 0) (b := 1) (by decide)]

private theorem update_vec3_1 (a b c d : Bool) : Function.update ![a, b, c] 1 d = ![a, d, c] := by
  funext i; fin_cases i <;> rfl

private theorem update_vec3_2 (a b c d : Bool) : Function.update ![a, b, c] 2 d = ![a, b, d] := by
  funext i; fin_cases i <;> rfl

theorem cliffordTCczCircuit_eval_ket (x : Fin 3 → Bool) :
    cliffordTCczCircuit.eval (ket x) =
      (if x 0 && x 1 && x 2 then (-1 : ℂ) else 1) • ket x := by
  have hx : x = ![x 0, x 1, x 2] := by funext i; fin_cases i <;> rfl
  rcases Bool.dichotomy (x 0) with h0 | h0 <;>
  rcases Bool.dichotomy (x 1) with h1 | h1 <;>
  rcases Bool.dichotomy (x 2) with h2 | h2
  all_goals
    rw [hx, h0, h1, h2]
    simp only [cliffordTCczCircuit, Circuit.eval_cons, Circuit.eval_nil,
      eval_cnot_ket, eval_phaseS_ket, eval_phaseT_ket, map_smul, smul_smul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Bool.xor_false, Bool.xor_true, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, Bool.true_and, Bool.false_and, ↓reduceIte,
      update_vec3_1, update_vec3_2, one_mul, mul_one]
  all_goals
    congr 1; ring_nf; rw [omega8_pow_eq_sign_mul]; norm_num

theorem cliffordTToffoli_desc_toCircuit :
    (CircuitDesc.mk 3 cliffordTToffoliDesc).toCircuit =
      [⟨1, Gate.hadamard, emb1 (2 : Fin 3)⟩] ++ cliffordTCczCircuit ++
        [⟨1, Gate.hadamard, emb1 (2 : Fin 3)⟩] := by
  have hS (k : ℕ) (hk : k < 3) :
      PlacedGateDesc.toPlacedGate? (A := cliffordTFiniteGateSet) 3 ⟨0, [k]⟩ =
        some ⟨1, phaseS, emb1 ⟨k, hk⟩⟩ := by
    classical
    have hwf : (PlacedGateDesc.mk (A := cliffordTFiniteGateSet) 0 [k]).WellFormed 3 :=
      ⟨rfl, by simp, fun w hw => by obtain rfl := List.mem_singleton.mp hw; exact hk⟩
    rw [PlacedGateDesc.toPlacedGate?_def, dite_eq_left hwf]
    congr 1; congr 1; ext q; fin_cases q; rfl
  have hH (k : ℕ) (hk : k < 3) :
      PlacedGateDesc.toPlacedGate? (A := cliffordTFiniteGateSet) 3 ⟨1, [k]⟩ =
        some ⟨1, Gate.hadamard, emb1 ⟨k, hk⟩⟩ := by
    classical
    have hwf : (PlacedGateDesc.mk (A := cliffordTFiniteGateSet) 1 [k]).WellFormed 3 :=
      ⟨rfl, by simp, fun w hw => by obtain rfl := List.mem_singleton.mp hw; exact hk⟩
    rw [PlacedGateDesc.toPlacedGate?_def, dite_eq_left hwf]
    congr 1; congr 1; ext q; fin_cases q; rfl
  have hT (k : ℕ) (hk : k < 3) :
      PlacedGateDesc.toPlacedGate? (A := cliffordTFiniteGateSet) 3 ⟨3, [k]⟩ =
        some ⟨1, Gate.phaseT, emb1 ⟨k, hk⟩⟩ := by
    classical
    have hwf : (PlacedGateDesc.mk (A := cliffordTFiniteGateSet) 3 [k]).WellFormed 3 :=
      ⟨rfl, by simp, fun w hw => by obtain rfl := List.mem_singleton.mp hw; exact hk⟩
    rw [PlacedGateDesc.toPlacedGate?_def, dite_eq_left hwf]
    congr 1; congr 1; ext q; fin_cases q; rfl
  have hCX (a b : ℕ) (ha : a < 3) (hb : b < 3) (hab : (⟨a, ha⟩ : Fin 3) ≠ ⟨b, hb⟩) :
      PlacedGateDesc.toPlacedGate? (A := cliffordTFiniteGateSet) 3 ⟨2, [a, b]⟩ =
        some ⟨2, Gate.cnot, emb2 hab⟩ := by
    classical
    have hne : a ≠ b := fun h => hab (Fin.ext h)
    have hwf : (PlacedGateDesc.mk (A := cliffordTFiniteGateSet) 2 [a, b]).WellFormed 3 :=
      ⟨rfl, by simp [hne], fun w hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl <;> [exact ha; exact hb]⟩
    rw [PlacedGateDesc.toPlacedGate?_def, dite_eq_left hwf]
    congr 1; congr 1; ext q; fin_cases q <;> rfl
  simp only [cliffordTToffoliDesc, cliffordTCczDesc, cliffordTCczCircuit, CircuitDesc.toCircuit_def,
    List.cons_append, List.nil_append, List.filterMap_cons, List.filterMap_nil,
    hS 1 (by omega), hS 2 (by omega), hH 2 (by omega),
    hT 0 (by omega), hT 1 (by omega), hT 2 (by omega),
    hCX 1 2 (by omega) (by omega) (by decide),
    hCX 0 2 (by omega) (by omega) (by decide),
    hCX 0 1 (by omega) (by omega) (by decide)]
  rfl

theorem cliffordTToffoliDesc_wellFormed : (CircuitDesc.mk 3 cliffordTToffoliDesc).WellFormed := by
  intro g hg
  simp only [cliffordTToffoliDesc, cliffordTCczDesc, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨rfl, by decide, fun w hw => by
      dsimp only
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      omega⟩

end Papers.arxiv_2510_16420
