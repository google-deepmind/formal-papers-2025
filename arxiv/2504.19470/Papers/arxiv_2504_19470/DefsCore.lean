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

public import CslibFrontier.Computability.Circuit.Quantum.PhaseCode
public import CslibFrontier.Computability.Circuit.Quantum.Verifier
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Countable
import CslibFrontier.Tactic.PolyTime

/-!
# Oracle Gate Codes and Uniform Quantum Oracle Circuit Families

This module defines classical and quantum oracles, unitary oracle gate codes, uniform quantum
oracle circuit and verifier families, and their basic algebraic and countability properties for
Agarwal and Kundu, *Non-Standard Oracles for Bounded-Error Complexity Classes* (`arXiv:2504.19470`).

## Main definitions

* `Papers.arxiv_2504_19470.ClassicalOracle`, `QuantumOracle`, `classicalPhaseOracle`:
  classical Boolean oracles, quantum unitary oracles, and the phase-oracle embedding.
* `Papers.arxiv_2504_19470.UnitaryOracleGateCode`, `UniformUnitaryOracleCircuitFamily`,
  `UniformUnitaryOracleVerifierFamily`: polynomial-time uniform quantum circuits and verifiers
  with access to `U`, `U†`, `Uᵀ`, `conj(U)`, and their controlled versions.

## Main results

* `Papers.arxiv_2504_19470.countable_uniformUnitaryOracleCircuitFamily` and
  `countable_uniformUnitaryOracleVerifierFamily`: countability of uniform oracle circuit families.
* `Papers.arxiv_2504_19470.matrix_ofOracleCodes_inv`: exact adjoint inversion of quantum oracle
  circuits.
-/

public section

namespace Papers.arxiv_2504_19470

open Cslib.Quantum Matrix Finset Turing.MultiTapeTM

/-! ### Classical and Quantum Oracles -/

/-- A classical Boolean oracle mapping arbitrary bit strings to bits. -/
abbrev ClassicalOracle := List Bool → Bool

/-- The language corresponding to a classical oracle. -/
@[expose] def setOfClassicalOracle (O : ClassicalOracle) : Set (List Bool) :=
  {x | O x = true}

/-- A quantum unitary oracle `U = {U_n}_{n ∈ ℕ}` where each `U_n` is an `n`-qubit unitary. -/
abbrev QuantumOracle := ∀ n : ℕ, Gate n

/-- The trivial identity quantum oracle `I = {I_n}_{n ∈ ℕ}`. -/
@[expose] noncomputable def idQuantumOracle : QuantumOracle := fun _ => 1

theorem idQuantumOracle_apply (n : ℕ) : idQuantumOracle n = 1 := rfl

/-- The phase-oracle embedding of a classical oracle `O` as a diagonal `±1` quantum oracle:
`O_n |x⟩ = (-1)^{O(x)} |x⟩`. -/
noncomputable def classicalPhaseOracle (O : ClassicalOracle) : QuantumOracle := fun n =>
  ⟨diagonal fun x : Fin n → Bool => if O (List.ofFn x) then (-1 : ℂ) else 1, by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose,
      diagonal_mul_diagonal, ← diagonal_one]
    congr 1 with x : 1
    by_cases h : O (List.ofFn x) = true <;> simp [h]⟩

theorem classicalPhaseOracle_apply (O : ClassicalOracle) (n : ℕ) (y x : Fin n → Bool) :
    (classicalPhaseOracle O n).1 y x =
      if y = x then (if O (List.ofFn x) then (-1 : ℂ) else 1) else 0 := by
  by_cases h : y = x
  · subst h
    simp [classicalPhaseOracle]
  · simp [classicalPhaseOracle, h]

/-- Access modes for a unitary oracle: `U`, `U†`, `Uᵀ`, and entrywise conjugate `conj(U)`. -/
inductive OracleOpKind where
  | fwd
  | dag
  | trans
  | conj
  deriving DecidableEq, Repr

namespace OracleOpKind

/-- Inverse access mode: `(U)⁻¹ = U†`, `(U†)⁻¹ = U`, `(Uᵀ)⁻¹ = conj(U)`, `(conj(U))⁻¹ = Uᵀ`. -/
@[expose] def inv : OracleOpKind → OracleOpKind
  | .fwd => .dag
  | .dag => .fwd
  | .trans => .conj
  | .conj => .trans

@[simp] theorem inv_inv (k : OracleOpKind) : k.inv.inv = k := by
  cases k <;> rfl

/-- Apply an oracle access mode to a `k`-qubit unitary gate. -/
noncomputable def apply {k : ℕ} (kind : OracleOpKind) (U : Gate k) : Gate k :=
  match kind with
  | .fwd => U
  | .dag => U⁻¹
  | .trans =>
    ⟨U.1ᵀ, by
      rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
      have hU : U.1ᴴ * U.1 = 1 := by
        simpa [star_eq_conjTranspose] using U.2.1
      have hT := congrArg Matrix.transpose hU
      have hst : (U.1ᵀ)ᴴ = (U.1ᴴ)ᵀ := by
        ext i j; simp [conjTranspose_apply]
      rw [hst]
      simpa [transpose_mul, transpose_one] using hT⟩
  | .conj =>
    ⟨U.1.map star, by
      rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
      have hst : (U.1.map star)ᴴ = U.1ᵀ := by
        ext i j; simp [conjTranspose_apply]
      rw [hst]
      have hU : U.1 * U.1ᴴ = 1 := by
        simpa [star_eq_conjTranspose] using U.2.2
      have hT := congrArg Matrix.transpose hU
      have hUconj : (U.1ᴴ)ᵀ = U.1.map star := by
        ext i j; simp [conjTranspose_apply]
      rw [transpose_mul, hUconj, transpose_one] at hT
      exact hT⟩

theorem apply_fwd {k : ℕ} (U : Gate k) : apply .fwd U = U := by
  unfold apply; rfl

theorem apply_dag {k : ℕ} (U : Gate k) : apply .dag U = U⁻¹ := by
  unfold apply; rfl

theorem apply_trans_val {k : ℕ} (U : Gate k) : (apply .trans U).1 = U.1ᵀ := by
  unfold apply; rfl

theorem apply_conj_val {k : ℕ} (U : Gate k) : (apply .conj U).1 = U.1.map star := by
  unfold apply; rfl

theorem apply_one {k : ℕ} (kind : OracleOpKind) : apply kind (1 : Gate k) = 1 := by
  cases kind with
  | fwd => exact apply_fwd 1
  | dag => rw [apply_dag, inv_one]
  | trans =>
    apply Subtype.ext
    rw [apply_trans_val]
    exact transpose_one
  | conj =>
    apply Subtype.ext
    rw [apply_conj_val]
    ext y x
    by_cases h : y = x <;> simp [h]

theorem apply_inv {k : ℕ} (kind : OracleOpKind) (U : Gate k) :
    apply kind.inv U = (apply kind U)⁻¹ := by
  cases kind with
  | fwd => rw [inv, apply_dag, apply_fwd]
  | dag => rw [inv, apply_fwd, apply_dag, _root_.inv_inv]
  | trans =>
    apply Subtype.ext
    rw [inv, apply_conj_val]
    ext i j
    change star (U.1 i j) = star ((apply .trans U).1 j i)
    rw [apply_trans_val, transpose_apply]
  | conj =>
    apply Subtype.ext
    rw [inv, apply_trans_val]
    ext i j
    change U.1 j i = star ((apply .conj U).1 j i)
    rw [apply_conj_val, map_apply, star_star]

theorem apply_classicalPhaseOracle (kind : OracleOpKind) (O : ClassicalOracle) (n : ℕ) :
    apply kind (classicalPhaseOracle O n) = classicalPhaseOracle O n := by
  apply Subtype.ext
  cases kind with
  | fwd => rw [apply_fwd]
  | dag =>
    rw [apply_dag]
    ext y x
    change star ((classicalPhaseOracle O n).1 x y) = _
    rw [classicalPhaseOracle_apply, classicalPhaseOracle_apply]
    by_cases h : y = x
    · subst h; split_ifs <;> simp
    · simp [h, Ne.symm h]
  | trans =>
    ext y x
    rw [apply_trans_val, transpose_apply, classicalPhaseOracle_apply, classicalPhaseOracle_apply]
    by_cases h : y = x
    · subst h; rfl
    · simp [h, Ne.symm h]
  | conj =>
    ext y x
    rw [apply_conj_val, map_apply, classicalPhaseOracle_apply]
    by_cases h : y = x
    · subst h; split_ifs <;> simp
    · simp [h]

end OracleOpKind

/-- Splitting a `(k + 1)`-bit string into its control bit (wire `0`) and `k` target bits. -/
private def splitCtrlEquiv (k : ℕ) : (Fin (k + 1) → Bool) ≃ Bool × (Fin k → Bool) where
  toFun x := (x 0, Fin.tail x)
  invFun p := Fin.cons p.1 p.2
  left_inv x := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  right_inv p := by
    rcases p with ⟨b, t⟩
    exact Prod.ext rfl (funext fun _ => rfl)

/-- Underlying matrix of the controlled gate `c-U`. -/
private def controlledMatrix {k : ℕ} (M : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) :
    Matrix (Fin (k + 1) → Bool) (Fin (k + 1) → Bool) ℂ :=
  fun y x =>
    if y 0 = x 0 then
      if x 0 then M (Fin.tail y) (Fin.tail x)
      else if Fin.tail y = Fin.tail x then 1 else 0
    else 0

/-- Controlled version `c-U` of a `k`-qubit unitary `U` on `k + 1` qubits, with wire `0` as control
and wires `1, …, k` as targets. -/
noncomputable def controlledGate {k : ℕ} (U : Gate k) : Gate (k + 1) :=
  ⟨controlledMatrix (U : Matrix _ _ ℂ), by
    let M : Matrix (Fin k → Bool) (Fin k → Bool) ℂ := U
    change controlledMatrix M ∈ unitaryGroup (Fin (k + 1) → Bool) ℂ
    rw [mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum := Fintype.sum_equiv (splitCtrlEquiv k)
      (fun z => controlledMatrix M y z * (star (controlledMatrix M)) z x)
      (fun p : Bool × (Fin k → Bool) =>
        (if y 0 = p.1 then
          if p.1 then M (Fin.tail y) p.2
          else if Fin.tail y = p.2 then 1 else 0
        else 0) *
        (if x 0 = p.1 then
          if p.1 then star (M (Fin.tail x) p.2)
          else if Fin.tail x = p.2 then 1 else 0
        else 0))
      (fun z => by
        simp only [splitCtrlEquiv, Equiv.coe_fn_mk, Matrix.star_apply, controlledMatrix]
        congr 1
        by_cases h : x 0 = z 0
        · simp only [h, ↓reduceIte]
          rcases Bool.eq_false_or_eq_true (z 0) with hz0 | hz0
          · simp only [hz0, ↓reduceIte]
          · simp only [hz0, Bool.false_eq_true, ↓reduceIte]
            by_cases ht : Fin.tail x = Fin.tail z <;> simp [ht]
        · simp [h])
    rw [hsum, Fintype.sum_prod_type, Fintype.sum_bool]
    have hU : M * Mᴴ = 1 := by
      simpa [star_eq_conjTranspose, M] using U.2.2
    cases hy0 : y 0 <;> cases hx0 : x 0
    · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, sum_const_zero, zero_add]
      have htail : (y = x) ↔ (Fin.tail y = Fin.tail x) := by
        constructor
        · intro h; subst h; rfl
        · intro h
          funext i
          refine Fin.cases ?_ (fun j => congrFun h j) i
          rw [hy0, hx0]
      simp [htail]
    · have hne : y ≠ x := fun h => by rw [h, hx0] at hy0; cases hy0
      simp [hne]
    · have hne : y ≠ x := fun h => by rw [h, hx0] at hy0; cases hy0
      simp [hne]
    · simp only [↓reduceIte, Bool.true_eq_false, mul_zero, sum_const_zero, add_zero]
      have htail : (y = x) ↔ (Fin.tail y = Fin.tail x) := by
        constructor
        · intro h; subst h; rfl
        · intro h
          funext i
          refine Fin.cases ?_ (fun j => congrFun h j) i
          rw [hy0, hx0]
      have hent := congrFun (congrFun hU (Fin.tail y)) (Fin.tail x)
      simp only [htail]
      simpa [Matrix.mul_apply, Matrix.one_apply, conjTranspose_apply] using hent⟩

theorem controlledGate_apply {k : ℕ} (U : Gate k) (y x : Fin (k + 1) → Bool) :
    (controlledGate U : Matrix _ _ ℂ) y x =
      if y 0 = x 0 then
        if x 0 then (U : Matrix _ _ ℂ) (Fin.tail y) (Fin.tail x)
        else if Fin.tail y = Fin.tail x then 1 else 0
      else 0 := by
  unfold controlledGate controlledMatrix; rfl

theorem controlledGate_one {k : ℕ} : controlledGate (1 : Gate k) = 1 := by
  apply Subtype.ext
  ext y x
  change (controlledGate (1 : Gate k) : Matrix _ _ ℂ) y x =
    (1 : Matrix (Fin (k + 1) → Bool) (Fin (k + 1) → Bool) ℂ) y x
  rw [controlledGate_apply, Matrix.one_apply]
  have heq : (y = x) ↔ (y 0 = x 0 ∧ Fin.tail y = Fin.tail x) := by
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨h0, ht⟩
      funext i
      exact Fin.cases h0 (fun j => congrFun ht j) i
  by_cases h0 : y 0 = x 0
  · cases hx : x 0
    · simp [heq, h0, hx]
    · simp only [heq, h0, hx, ↓reduceIte, true_and]
      exact Matrix.one_apply
  · simp [heq, h0]

theorem controlledGate_inv {k : ℕ} (U : Gate k) :
    controlledGate U⁻¹ = (controlledGate U)⁻¹ := by
  apply Subtype.ext
  ext y x
  change (controlledGate U⁻¹ : Matrix _ _ ℂ) y x =
    star ((controlledGate U : Matrix _ _ ℂ) x y)
  rw [controlledGate_apply, controlledGate_apply]
  by_cases h0 : y 0 = x 0
  · rw [ite_eq_left h0, ite_eq_left h0.symm, ← h0]
    cases hy : y 0
    · by_cases ht : Fin.tail y = Fin.tail x
      · simp [ht]
      · simp [ht, Ne.symm ht]
    · simp only [↓reduceIte]
      rfl
  · simp [h0, Ne.symm h0]

theorem controlledGate_classicalPhaseOracle (O : ClassicalOracle) (k : ℕ)
    (y x : Fin (k + 1) → Bool) :
    (controlledGate (classicalPhaseOracle O k) : Matrix _ _ ℂ) y x =
      if y = x then (if x 0 && O (List.ofFn (Fin.tail x)) then (-1 : ℂ) else 1) else 0 := by
  rw [controlledGate_apply]
  have heq : (y = x) ↔ (y 0 = x 0 ∧ Fin.tail y = Fin.tail x) := by
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨h0, ht⟩
      funext i
      exact Fin.cases h0 (fun j => congrFun ht j) i
  by_cases h0 : y 0 = x 0
  · cases hx : x 0
    · simp [heq, h0, hx]
    · simp [heq, h0, hx, classicalPhaseOracle_apply]
  · simp [heq, h0]

/-! ### Unitary Oracle Gate Codes and Uniform Circuit Families -/

/-- A gate instruction in a quantum oracle circuit: either an elementary gate with phase gates
(`PhaseGateCode`), or an (optionally controlled) call to `U`, `U†`, `Uᵀ`, or `conj(U)` on an
ordered list of distinct target qubits. -/
inductive UnitaryOracleGateCode where
  | gate (code : PhaseGateCode)
  | oracle (kind : OracleOpKind) (ctrl : Option ℕ) (targets : List ℕ)
  deriving DecidableEq

namespace UnitaryOracleGateCode

/-- Validity of a unitary oracle gate instruction on an `m`-qubit register. -/
@[expose] def WellFormed (m : ℕ) : UnitaryOracleGateCode → Prop
  | .gate c => c.WellFormed m
  | .oracle _ none targets => targets.Nodup ∧ ∀ i ∈ targets, i < m
  | .oracle _ (some c) targets => (c :: targets).Nodup ∧ ∀ i ∈ c :: targets, i < m

instance (m : ℕ) : DecidablePred (WellFormed m)
  | .gate _ => inferInstanceAs (Decidable (PhaseGateCode.WellFormed _ _))
  | .oracle _ none _ => inferInstanceAs (Decidable (_ ∧ _))
  | .oracle _ (some _) _ => inferInstanceAs (Decidable (_ ∧ _))

theorem wellFormed_gate (m : ℕ) (c : PhaseGateCode) :
    (gate c).WellFormed m ↔ c.WellFormed m := Iff.rfl

theorem wellFormed_oracle_none (m : ℕ) (kind : OracleOpKind) (targets : List ℕ) :
    (oracle kind none targets).WellFormed m ↔ targets.Nodup ∧ ∀ i ∈ targets, i < m := Iff.rfl

theorem wellFormed_oracle_some (m : ℕ) (kind : OracleOpKind) (c : ℕ) (targets : List ℕ) :
    (oracle kind (some c) targets).WellFormed m ↔
      (c :: targets).Nodup ∧ ∀ i ∈ c :: targets, i < m := Iff.rfl

/-- Build a wire embedding `Fin l.length ↪ Fin m` from a nodup list of wire indices below `m`. -/
@[expose] def wireEmb {m : ℕ} (l : List ℕ) (hnd : l.Nodup) (hlt : ∀ i ∈ l, i < m) :
    Fin l.length ↪ Fin m where
  toFun i := ⟨l[i.1], hlt _ (List.getElem_mem i.2)⟩
  inj' i j hij := Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp (congrArg Fin.val hij))

theorem wireEmb_apply {m : ℕ} (l : List ℕ) (hnd : l.Nodup) (hlt : ∀ i ∈ l, i < m)
    (i : Fin l.length) :
    wireEmb l hnd hlt i = ⟨l[i.1], hlt _ (List.getElem_mem i.2)⟩ := rfl

/-- Interpret a unitary oracle gate code as a placed gate on `m` qubits, or `none` if malformed. -/
@[expose] noncomputable def toPlacedGate? (m : ℕ) (U : QuantumOracle) :
    UnitaryOracleGateCode → Option (PlacedGate m)
  | .gate c => c.toPlacedGate? m
  | .oracle kind none targets =>
    if h : targets.Nodup ∧ ∀ i ∈ targets, i < m then
      some ⟨targets.length, kind.apply (U targets.length), wireEmb targets h.1 h.2⟩
    else none
  | .oracle kind (some c) targets =>
    if h : (c :: targets).Nodup ∧ ∀ i ∈ c :: targets, i < m then
      some ⟨targets.length + 1, controlledGate (kind.apply (U targets.length)),
        wireEmb (c :: targets) h.1 h.2⟩
    else none

theorem toPlacedGate?_gate (m : ℕ) (U : QuantumOracle) (c : PhaseGateCode) :
    (gate c).toPlacedGate? m U = c.toPlacedGate? m := rfl

theorem toPlacedGate?_oracle_none (m : ℕ) (U : QuantumOracle) (kind : OracleOpKind)
    (targets : List ℕ) :
    (oracle kind none targets).toPlacedGate? m U =
      if h : targets.Nodup ∧ ∀ i ∈ targets, i < m then
        some ⟨targets.length, kind.apply (U targets.length), wireEmb targets h.1 h.2⟩
      else none := rfl

theorem toPlacedGate?_oracle_some (m : ℕ) (U : QuantumOracle) (kind : OracleOpKind)
    (c : ℕ) (targets : List ℕ) :
    (oracle kind (some c) targets).toPlacedGate? m U =
      if h : (c :: targets).Nodup ∧ ∀ i ∈ c :: targets, i < m then
        some ⟨targets.length + 1, controlledGate (kind.apply (U targets.length)),
          wireEmb (c :: targets) h.1 h.2⟩
      else none := rfl

theorem isSome_toPlacedGate?_iff (m : ℕ) (U : QuantumOracle) (g : UnitaryOracleGateCode) :
    (g.toPlacedGate? m U).isSome ↔ g.WellFormed m := by
  cases g with
  | gate c => exact PhaseGateCode.isSome_toPlacedGate?_iff
  | oracle kind ctrl targets =>
    cases ctrl <;> simp [toPlacedGate?, WellFormed]

/-- Whether an instruction is an oracle call. -/
@[expose] def isOracle : UnitaryOracleGateCode → Bool
  | .gate _ => false
  | .oracle _ _ _ => true

theorem isOracle_gate (c : PhaseGateCode) : (gate c).isOracle = false := rfl

theorem isOracle_oracle (kind : OracleOpKind) (ctrl : Option ℕ) (targets : List ℕ) :
    (oracle kind ctrl targets).isOracle = true := rfl

/-- Target width of an oracle call (`0` for elementary gates). -/
@[expose] def queryWidth : UnitaryOracleGateCode → ℕ
  | .gate _ => 0
  | .oracle _ _ targets => targets.length

/-- Exact gate-level inverse of a unitary oracle gate code. -/
@[expose] def inv : UnitaryOracleGateCode → UnitaryOracleGateCode
  | .gate (false, g) => .gate (false, g)
  | .gate (true, fl, t, cs) => .gate (true, !fl, t, cs)
  | .oracle kind ctrl targets => .oracle kind.inv ctrl targets

theorem wellFormed_inv {m : ℕ} {g : UnitaryOracleGateCode} (hg : g.WellFormed m) :
    g.inv.WellFormed m := by
  cases g with
  | gate c =>
    rcases c with ⟨_ | _, fl, t, cs⟩ <;> exact hg
  | oracle kind ctrl targets =>
    cases ctrl <;> exact hg

private theorem gate_inv_of_gateCode {m : ℕ} {g : GateCode} {p : PlacedGate m}
    (hp : GateCode.toPlacedGate? m g = some p) : p.gate⁻¹ = p.gate := by
  have hinv {k : ℕ} (f : (Fin k → Bool) → Fin k → Bool) (hf : Function.Involutive f) :
      (Gate.ofInvolutive f hf)⁻¹ = Gate.ofInvolutive f hf := by
    apply inv_eq_of_mul_eq_one_left
    apply Subtype.ext
    ext y x
    change ((Gate.ofInvolutive f hf).1 * (Gate.ofInvolutive f hf).1) y x =
      (1 : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Gate.ofInvolutive, Gate.ofPerm_apply, Function.Involutive.coe_toPerm]
    rw [Finset.sum_eq_single (f x)]
    · simp [hf x]
    · intro b _ hb; simp [hb]
    · intro hx; exact absurd (Finset.mem_univ _) hx
  match g, hp with
  | (true, t, []), hp =>
    obtain ⟨_, ⟨rfl⟩⟩ := Option.dite_none_right_eq_some.mp hp
    exact inv_eq_of_mul_eq_one_left Gate.hadamard_mul_self
  | (true, t, _ :: _), hp => simp [GateCode.toPlacedGate?] at hp
  | (false, t, []), hp =>
    obtain ⟨_, ⟨rfl⟩⟩ := Option.dite_none_right_eq_some.mp hp
    exact hinv _ _
  | (false, t, [_]), hp =>
    obtain ⟨_, ⟨rfl⟩⟩ := Option.dite_none_right_eq_some.mp hp
    exact hinv _ _
  | (false, t, [_, _]), hp =>
    obtain ⟨_, ⟨rfl⟩⟩ := Option.dite_none_right_eq_some.mp hp
    exact hinv _ _
  | (false, t, _ :: _ :: _ :: _), hp => simp [GateCode.toPlacedGate?] at hp

private theorem matrix_ctrlPhase_not {m k : ℕ} (fl : Bool) (e : Fin k ↪ Fin m) :
    (PlacedGate.ctrlPhase (!fl) e).matrix = (PlacedGate.ctrlPhase fl e).matrix⁻¹ := by
  apply Subtype.ext
  ext y x
  change ((PlacedGate.ctrlPhase (!fl) e).matrix : Matrix _ _ ℂ) y x =
    star (((PlacedGate.ctrlPhase fl e).matrix : Matrix _ _ ℂ) x y)
  rw [PlacedGate.ctrlPhase_matrix_apply, PlacedGate.ctrlPhase_matrix_apply]
  by_cases h : y = x
  · subst h
    by_cases ha : ∀ i, y (e i) = true <;> cases fl <;> simp [ha]
  · simp [h, Ne.symm h]

/-- The matrix of `g.inv` is the inverse of the matrix of `g`. -/
theorem map_matrix_toPlacedGate?_inv {m : ℕ} (U : QuantumOracle) (g : UnitaryOracleGateCode) :
    (g.inv.toPlacedGate? m U).map PlacedGate.matrix =
      (g.toPlacedGate? m U).map (fun p => p.matrix⁻¹) := by
  cases g with
  | gate c =>
    rcases c with ⟨_ | _, fl, t, cs⟩
    · simp only [inv, toPlacedGate?, PhaseGateCode.toPlacedGate?]
      cases hp : GateCode.toPlacedGate? m (fl, t, cs) with
      | none => rfl
      | some p =>
        simp only [Option.map_some, Option.some.injEq]
        unfold PlacedGate.matrix
        rw [← map_inv, gate_inv_of_gateCode hp]
    · match cs with
      | [] =>
        simp only [inv, toPlacedGate?, PhaseGateCode.toPlacedGate?]
        split_ifs with h
        · simp only [Option.map_some, matrix_ctrlPhase_not]
        · rfl
      | [c] =>
        simp only [inv, toPlacedGate?, PhaseGateCode.toPlacedGate?]
        split_ifs with h
        · simp only [Option.map_some, matrix_ctrlPhase_not]
        · rfl
      | _ :: _ :: _ => simp [inv, toPlacedGate?, PhaseGateCode.toPlacedGate?]
  | oracle kind ctrl targets =>
    cases ctrl with
    | none =>
      simp only [inv, toPlacedGate?]
      split_ifs with h
      · simp only [Option.map_some, PlacedGate.matrix, OracleOpKind.apply_inv, map_inv]
      · rfl
    | some c =>
      simp only [inv, toPlacedGate?]
      split_ifs with h
      · simp only [Option.map_some, PlacedGate.matrix, OracleOpKind.apply_inv,
          controlledGate_inv, map_inv]
      · rfl

/-- Shift all wire indices of an oracle gate code by an offset `o`. -/
@[expose] def shift (o : ℕ) : UnitaryOracleGateCode → UnitaryOracleGateCode
  | .gate (false, fl, t, cs) => .gate (false, fl, t + o, cs.map (· + o))
  | .gate (true, fl, t, cs) => .gate (true, fl, t + o, cs.map (· + o))
  | .oracle kind ctrl targets => .oracle kind (ctrl.map (· + o)) (targets.map (· + o))

theorem shift_gate (o : ℕ) (ph fl : Bool) (t : ℕ) (cs : List ℕ) :
    (gate (ph, fl, t, cs)).shift o = gate (ph, fl, t + o, cs.map (· + o)) := by
  cases ph <;> rfl

theorem shift_oracle (o : ℕ) (kind : OracleOpKind) (ctrl : Option ℕ) (targets : List ℕ) :
    (oracle kind ctrl targets).shift o =
      oracle kind (ctrl.map (· + o)) (targets.map (· + o)) := rfl

theorem wellFormed_shift {m o N : ℕ} (hmo : m + o ≤ N) {g : UnitaryOracleGateCode}
    (hg : g.WellFormed m) : (g.shift o).WellFormed N := by
  have hnd {l : List ℕ} (hl : l.Nodup) : (l.map (· + o)).Nodup :=
    hl.map (fun _ _ h => by omega)
  cases g with
  | gate c =>
    rcases c with ⟨_ | _, fl, t, cs⟩
    · rcases fl with _ | _
      · rcases hg with ⟨hlen, hnodup, hlt⟩
        refine ⟨by simpa using hlen, ?_, ?_⟩
        · simpa [List.map_cons] using hnd hnodup
        · intro i hi
          rcases List.mem_cons.mp hi with rfl | hi
          · have := hlt t List.mem_cons_self; omega
          · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
            have := hlt j (List.mem_cons_of_mem _ hj); omega
      · exact ⟨by have := hg.1; omega, by simp [hg.2]⟩
    · rcases hg with ⟨hlen, hnodup, hlt⟩
      refine ⟨by simpa using hlen, ?_, ?_⟩
      · simpa [List.map_cons] using hnd hnodup
      · intro i hi
        rcases List.mem_cons.mp hi with rfl | hi
        · have := hlt t List.mem_cons_self; omega
        · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
          have := hlt j (List.mem_cons_of_mem _ hj); omega
  | oracle kind ctrl targets =>
    cases ctrl with
    | none =>
      refine ⟨hnd hg.1, fun i hi => ?_⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
      have := hg.2 j hj; omega
    | some c =>
      refine ⟨by simpa [List.map_cons] using hnd hg.1, fun i hi => ?_⟩
      rcases List.mem_cons.mp hi with rfl | hi
      · have := hg.2 c List.mem_cons_self; change c + o < N; omega
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
        have := hg.2 j (List.mem_cons_of_mem _ hj); change j + o < N; omega

end UnitaryOracleGateCode

/-- Interpret a list of unitary oracle gate codes as a quantum circuit on `m` qubits. -/
@[expose] noncomputable def ofOracleCodes (m : ℕ) (U : QuantumOracle)
    (gs : List UnitaryOracleGateCode) : Circuit m :=
  gs.filterMap (UnitaryOracleGateCode.toPlacedGate? m U)

theorem ofOracleCodes_nil (m : ℕ) (U : QuantumOracle) :
    ofOracleCodes m U [] = [] := rfl

theorem ofOracleCodes_cons (m : ℕ) (U : QuantumOracle) (g : UnitaryOracleGateCode)
    (gs : List UnitaryOracleGateCode) :
    ofOracleCodes m U (g :: gs) =
      match g.toPlacedGate? m U with
      | none => ofOracleCodes m U gs
      | some p => p :: ofOracleCodes m U gs := by
  cases h : g.toPlacedGate? m U <;> simp [ofOracleCodes, h]

theorem ofOracleCodes_eq_filterMap (m : ℕ) (U : QuantumOracle)
    (gs : List UnitaryOracleGateCode) :
    ofOracleCodes m U gs = gs.filterMap (UnitaryOracleGateCode.toPlacedGate? m U) := rfl

theorem ofOracleCodes_append (m : ℕ) (U : QuantumOracle)
    (gs hs : List UnitaryOracleGateCode) :
    ofOracleCodes m U (gs ++ hs) = ofOracleCodes m U gs ++ ofOracleCodes m U hs :=
  List.filterMap_append

theorem ofOracleCodes_map_gate (m : ℕ) (U : QuantumOracle) (gs : List PhaseGateCode) :
    ofOracleCodes m U (gs.map UnitaryOracleGateCode.gate) = Circuit.ofPhaseCodes m gs := by
  rw [ofOracleCodes, List.filterMap_map, Circuit.ofPhaseCodes]
  rfl

/-- Exact inverse of a unitary oracle circuit code list. -/
@[expose] def oracleCircuitInv (gs : List UnitaryOracleGateCode) : List UnitaryOracleGateCode :=
  (gs.map UnitaryOracleGateCode.inv).reverse

theorem oracleCircuitInv_eq (gs : List UnitaryOracleGateCode) :
    oracleCircuitInv gs = (gs.map UnitaryOracleGateCode.inv).reverse := rfl

theorem wellFormed_oracleCircuitInv {m : ℕ} {gs : List UnitaryOracleGateCode}
    (hgs : ∀ g ∈ gs, g.WellFormed m) :
    ∀ g ∈ oracleCircuitInv gs, g.WellFormed m := by
  intro g hg
  rw [oracleCircuitInv, List.mem_reverse, List.mem_map] at hg
  obtain ⟨g', hg', rfl⟩ := hg
  exact UnitaryOracleGateCode.wellFormed_inv (hgs g' hg')

theorem matrix_ofOracleCodes_inv (m : ℕ) (U : QuantumOracle)
    (gs : List UnitaryOracleGateCode) :
    (ofOracleCodes m U (oracleCircuitInv gs)).matrix = (ofOracleCodes m U gs).matrix⁻¹ := by
  induction gs with
  | nil => simp [oracleCircuitInv, ofOracleCodes]
  | cons g gs ih =>
    simp only [oracleCircuitInv, List.map_cons, List.reverse_cons, ofOracleCodes_append,
      Circuit.matrix_append]
    have hcons : ofOracleCodes m U (g :: gs) =
        ofOracleCodes m U [g] ++ ofOracleCodes m U gs := List.filterMap_append (l := [g])
    rw [hcons, Circuit.matrix_append, _root_.mul_inv_rev, ← ih]
    congr 1
    have hmat := UnitaryOracleGateCode.map_matrix_toPlacedGate?_inv (m := m) U g
    cases hg1 : g.inv.toPlacedGate? m U <;> cases hg2 : g.toPlacedGate? m U
    · simp only [ofOracleCodes, List.filterMap_cons, List.filterMap_nil, hg1, hg2,
        Circuit.matrix_nil, inv_one]
    · simp only [hg1, hg2, Option.map_none, Option.map_some] at hmat
      exact absurd hmat (by simp)
    · simp only [hg1, hg2, Option.map_none, Option.map_some] at hmat
      exact absurd hmat (by simp)
    · simp only [hg1, hg2, Option.map_some, Option.some.injEq] at hmat
      simp only [ofOracleCodes, List.filterMap_cons, List.filterMap_nil, hg1, hg2,
        Circuit.matrix_cons, Circuit.matrix_nil, one_mul, hmat]

/-- Number of oracle queries in a list of oracle gate codes. -/
@[expose] def oracleQueryCount (gs : List UnitaryOracleGateCode) : ℕ :=
  gs.countP UnitaryOracleGateCode.isOracle

theorem oracleQueryCount_nil : oracleQueryCount [] = 0 := rfl

theorem oracleQueryCount_cons (g : UnitaryOracleGateCode) (gs : List UnitaryOracleGateCode) :
    oracleQueryCount (g :: gs) = (if g.isOracle then 1 else 0) + oracleQueryCount gs := by
  simp [oracleQueryCount, List.countP_cons, Nat.add_comm]

theorem oracleQueryCount_eq_countP (gs : List UnitaryOracleGateCode) :
    oracleQueryCount gs = gs.countP UnitaryOracleGateCode.isOracle := rfl

/-- Maximum target width among all oracle calls in `gs`. -/
@[expose] def maxOracleQueryWidth (gs : List UnitaryOracleGateCode) : ℕ :=
  gs.foldl (fun acc g => max acc g.queryWidth) 0

private theorem queryWidth_le_foldl_max (gs : List UnitaryOracleGateCode) (acc : ℕ) :
    acc ≤ gs.foldl (fun a g => max a g.queryWidth) acc ∧
      ∀ g ∈ gs, g.queryWidth ≤ gs.foldl (fun a g => max a g.queryWidth) acc := by
  induction gs generalizing acc with
  | nil => exact ⟨le_rfl, fun _ h => by cases h⟩
  | cons g gs ih =>
    obtain ⟨h1, h2⟩ := ih (max acc g.queryWidth)
    refine ⟨(le_max_left _ _).trans h1, fun g' hg' => ?_⟩
    rcases List.mem_cons.mp hg' with rfl | hg'
    · exact (le_max_right _ _).trans h1
    · exact h2 g' hg'

theorem queryWidth_le_maxOracleQueryWidth {gs : List UnitaryOracleGateCode}
    {g : UnitaryOracleGateCode} (hg : g ∈ gs) :
    g.queryWidth ≤ maxOracleQueryWidth gs :=
  (queryWidth_le_foldl_max gs 0).2 g hg

/-- Locality: circuits agree whenever two quantum oracles agree on all queried widths. -/
theorem ofOracleCodes_congr {m : ℕ} {U V : QuantumOracle} (gs : List UnitaryOracleGateCode)
    (h : ∀ k ≤ maxOracleQueryWidth gs, U k = V k) :
    ofOracleCodes m U gs = ofOracleCodes m V gs := by
  unfold ofOracleCodes
  refine List.filterMap_congr fun g hg => ?_
  cases g with
  | gate c => rfl
  | oracle kind ctrl targets =>
    have hle : targets.length ≤ maxOracleQueryWidth gs := queryWidth_le_maxOracleQueryWidth hg
    cases ctrl <;> simp only [UnitaryOracleGateCode.toPlacedGate?, h _ hle]

/-- Acceptance probability of an oracle gate list on `m` qubits started in `|x 0^{m - |x|}⟩`. -/
@[expose] noncomputable def oracleAcceptProb (m : ℕ) (U : QuantumOracle)
    (gs : List UnitaryOracleGateCode) (x : List Bool) : ℝ :=
  measureProb (Circuit.run (ofOracleCodes m U gs) (inputState m x)) (accepting m)

theorem oracleAcceptProb_eq (m : ℕ) (U : QuantumOracle)
    (gs : List UnitaryOracleGateCode) (x : List Bool) :
    oracleAcceptProb m U gs x =
      measureProb (Circuit.run (ofOracleCodes m U gs) (inputState m x)) (accepting m) := rfl

theorem oracleAcceptProb_nonneg (m : ℕ) (U : QuantumOracle)
    (gs : List UnitaryOracleGateCode) (x : List Bool) :
    0 ≤ oracleAcceptProb m U gs x :=
  measureProb_nonneg _ _

theorem oracleAcceptProb_le_one (m : ℕ) (U : QuantumOracle)
    (gs : List UnitaryOracleGateCode) (x : List Bool) :
    oracleAcceptProb m U gs x ≤ 1 := by
  have h := measureProb_le_measureProb_univ
    (Circuit.run (ofOracleCodes m U gs) (inputState m x)) (accepting m)
  rwa [measureProb_univ, Circuit.norm_run, one_pow] at h

/-! ### Binary Encodings for Oracle Gate Codes -/

/-- Binary encoding of `OracleOpKind` as a pair of Booleans. -/
@[expose] def encOracleOpKind : OracleOpKind ↪ List Bool :=
  encOfEquiv
    { toFun := fun
        | .fwd => (false, false)
        | .dag => (false, true)
        | .trans => (true, false)
        | .conj => (true, true)
      invFun := fun
        | (false, false) => .fwd
        | (false, true) => .dag
        | (true, false) => .trans
        | (true, true) => .conj
      left_inv := fun k => by cases k <;> rfl
      right_inv := fun p => by rcases p with ⟨_ | _, _ | _⟩ <;> rfl }
    (encPair encBool encBool)

/-- Encoding of the oracle-call payload `(kind, ctrl, targets)`. -/
abbrev encOracleCallPayload :
    OracleOpKind × Option ℕ × List ℕ ↪ List Bool :=
  encPair encOracleOpKind (encPair (encOption encUnary) (encList encUnary))

/-- Binary encoding of `UnitaryOracleGateCode` with all wire indices in unary. -/
@[expose] def encUnitaryOracleGateCode : UnitaryOracleGateCode ↪ List Bool :=
  encOfEquiv
    { toFun := fun
        | .gate c => Sum.inl c
        | .oracle kind ctrl targets => Sum.inr (kind, ctrl, targets)
      invFun := fun
        | Sum.inl c => .gate c
        | Sum.inr (kind, ctrl, targets) => .oracle kind ctrl targets
      left_inv := fun g => by cases g <;> rfl
      right_inv := fun s => by cases s <;> rfl }
    (encSum encPhaseGateCode encOracleCallPayload)

theorem encUnitaryOracleGateCode_gate (c : PhaseGateCode) :
    encUnitaryOracleGateCode (.gate c) =
      encSum encPhaseGateCode encOracleCallPayload (Sum.inl c) := rfl

theorem encUnitaryOracleGateCode_oracle (kind : OracleOpKind) (ctrl : Option ℕ)
    (targets : List ℕ) :
    encUnitaryOracleGateCode (.oracle kind ctrl targets) =
      encSum encPhaseGateCode encOracleCallPayload (Sum.inr (kind, ctrl, targets)) := rfl

@[fun_prop] theorem computableInPolyTime_unitaryOracleGateCode_gate {α : Type}
    {enc : α ↪ List Bool} {g : α → PhaseGateCode}
    (hg : ComputableInPolyTime g enc encPhaseGateCode) :
    ComputableInPolyTime (fun x => UnitaryOracleGateCode.gate (g x))
      enc encUnitaryOracleGateCode :=
  ((ComputableInPolyTime.sumInl encPhaseGateCode encOracleCallPayload).comp hg).of_enc_eq
    fun _ => rfl

/-! ### Uniform Quantum Oracle Circuit and Verifier Families -/

/-- A polynomial-time uniform family of quantum circuits with unitary oracle access. -/
structure UniformUnitaryOracleCircuitFamily where
  /-- Number of qubits on inputs of length `n`. -/
  width : ℕ → ℕ
  /-- Sequence of well-formed oracle/elementary gate codes on inputs of length `n`. -/
  gates : ℕ → List UnitaryOracleGateCode
  computableInPolyTime_width : ComputableInPolyTime width encUnary encUnary
  computableInPolyTime_gates :
    ComputableInPolyTime gates encUnary (encList encUnitaryOracleGateCode)
  le_width : ∀ n, n ≤ width n
  width_pos : ∀ n, 0 < width n
  wellFormed : ∀ n, ∀ g ∈ gates n, g.WellFormed (width n)

namespace UniformUnitaryOracleCircuitFamily

/-- Acceptance probability of a uniform oracle circuit family on input `x` with oracle `U`. -/
@[expose] noncomputable def acceptProb (F : UniformUnitaryOracleCircuitFamily)
    (U : QuantumOracle) (x : List Bool) : ℝ :=
  oracleAcceptProb (F.width x.length) U (F.gates x.length) x

theorem acceptProb_eq (F : UniformUnitaryOracleCircuitFamily)
    (U : QuantumOracle) (x : List Bool) :
    F.acceptProb U x = oracleAcceptProb (F.width x.length) U (F.gates x.length) x := rfl

theorem acceptProb_nonneg (F : UniformUnitaryOracleCircuitFamily) (U : QuantumOracle)
    (x : List Bool) : 0 ≤ F.acceptProb U x :=
  oracleAcceptProb_nonneg (F.width x.length) U (F.gates x.length) x

theorem acceptProb_le_one (F : UniformUnitaryOracleCircuitFamily) (U : QuantumOracle)
    (x : List Bool) : F.acceptProb U x ≤ 1 :=
  oracleAcceptProb_le_one (F.width x.length) U (F.gates x.length) x

/-- Polynomial upper bound on total gate count (and hence oracle query count). -/
theorem exists_gateCount_polyBound (F : UniformUnitaryOracleCircuitFamily) :
    ∃ c d : ℕ, ∀ n, (F.gates n).length ≤ c * (n + 1) ^ d := by
  obtain ⟨c, d, h⟩ := F.computableInPolyTime_gates.polyBounded_length.exists_le
  refine ⟨c, d, fun n => ?_⟩
  have hlen : (F.gates n).length ≤ (encList encUnitaryOracleGateCode (F.gates n)).length :=
    length_le_length_encList encUnitaryOracleGateCode (F.gates n)
  have h2 := h n
  simp only [encUnary_apply, List.length_replicate] at h2
  exact hlen.trans h2

/-- Polynomial upper bound on register width (and hence maximum oracle query width). -/
theorem exists_width_polyBound (F : UniformUnitaryOracleCircuitFamily) :
    ∃ c d : ℕ, ∀ n, F.width n ≤ c * (n + 1) ^ d := by
  obtain ⟨c, d, h⟩ := F.computableInPolyTime_width.polyBounded_length.exists_le
  refine ⟨c, d, fun n => ?_⟩
  have h2 := h n
  simp only [encUnary_apply, List.length_replicate] at h2
  exact h2

/-- Every oracle query width in `F.gates n` is at most `F.width n`. -/
theorem maxOracleQueryWidth_le_width (F : UniformUnitaryOracleCircuitFamily) (n : ℕ) :
    maxOracleQueryWidth (F.gates n) ≤ F.width n := by
  suffices h : ∀ gs : List UnitaryOracleGateCode, ∀ acc ≤ F.width n,
      (∀ g ∈ gs, g.WellFormed (F.width n)) →
      gs.foldl (fun a g => max a g.queryWidth) acc ≤ F.width n from
    h (F.gates n) 0 (Nat.zero_le _) (F.wellFormed n)
  intro gs
  induction gs with
  | nil => intro acc hacc _; exact hacc
  | cons g gs ih =>
    intro acc hacc hwf
    apply ih _ _ (fun g' hg' => hwf g' (List.mem_cons_of_mem _ hg'))
    have hgw : g.queryWidth ≤ F.width n := by
      have hg := hwf g List.mem_cons_self
      cases g with
      | gate _ => exact Nat.zero_le _
      | oracle _ ctrl targets =>
        change targets.length ≤ F.width n
        cases ctrl with
        | none =>
          have := (UnitaryOracleGateCode.wireEmb targets hg.1 hg.2).injective
          have hcard := Fintype.card_le_of_injective _ this
          simpa using hcard
        | some c =>
          have := (UnitaryOracleGateCode.wireEmb (c :: targets) hg.1 hg.2).injective
          have hcard := Fintype.card_le_of_injective _ this
          simp only [List.length_cons, Fintype.card_fin] at hcard
          omega
    exact max_le hacc hgw

/-- Embed an oracle-free `UniformCircuitFamily` as a `UniformUnitaryOracleCircuitFamily`. -/
def ofUniformCircuitFamily (F : UniformCircuitFamily) : UniformUnitaryOracleCircuitFamily where
  width := F.width
  gates n := (F.gates n).map fun g => UnitaryOracleGateCode.gate (false, g)
  computableInPolyTime_width := F.computableInPolyTime_width
  computableInPolyTime_gates := by
    have hF := F.computableInPolyTime_gates
    have h1 : ComputableInPolyTime (fun n => (F.gates n).map fun g => ((false, g) : PhaseGateCode))
        encUnary (encList encPhaseGateCode) := by fun_prop
    have h2 : ComputableInPolyTime
        (fun gs : List PhaseGateCode => gs.map UnitaryOracleGateCode.gate)
        (encList encPhaseGateCode) (encList encUnitaryOracleGateCode) := by fun_prop
    have hcomp := h2.comp h1
    simpa only [Function.comp_def, List.map_map] using hcomp
  le_width := F.le_width
  width_pos := F.width_pos
  wellFormed n g hg := by
    obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
    exact F.wellFormed n g' hg'

theorem acceptProb_ofUniformCircuitFamily (F : UniformCircuitFamily) (U : QuantumOracle)
    (x : List Bool) : (ofUniformCircuitFamily F).acceptProb U x = F.acceptProb x := by
  simp only [acceptProb, oracleAcceptProb, ofUniformCircuitFamily, UniformCircuitFamily.acceptProb,
    Cslib.Quantum.acceptProb]
  have hmap : ((F.gates x.length).map fun g => UnitaryOracleGateCode.gate (false, g)) =
      ((F.gates x.length).map fun g => (false, g)).map UnitaryOracleGateCode.gate := by
    rw [List.map_map]; rfl
  rw [hmap, ofOracleCodes_map_gate, Circuit.ofPhaseCodes_map]

end UniformUnitaryOracleCircuitFamily

/-- There are countably many polynomial-time uniform unitary oracle circuit families. -/
theorem countable_uniformUnitaryOracleCircuitFamily :
    Countable UniformUnitaryOracleCircuitFamily := by
  have hc1 := countable_setOf_isComputable encUnary encUnary
  have hc2 := countable_setOf_isComputable encUnary (encList encUnitaryOracleGateCode)
  have : Countable {f : ℕ → ℕ // IsComputable f encUnary encUnary} :=
    Set.countable_coe_iff.mpr hc1
  have : Countable {f : ℕ → List UnitaryOracleGateCode //
      IsComputable f encUnary (encList encUnitaryOracleGateCode)} :=
    Set.countable_coe_iff.mpr hc2
  let embed : UniformUnitaryOracleCircuitFamily →
      {f : ℕ → ℕ // IsComputable f encUnary encUnary} ×
      {f : ℕ → List UnitaryOracleGateCode //
        IsComputable f encUnary (encList encUnitaryOracleGateCode)} :=
    fun F => (⟨F.width, F.computableInPolyTime_width.isComputable⟩,
      ⟨F.gates, F.computableInPolyTime_gates.isComputable⟩)
  refine Function.Injective.countable (f := embed) fun F₁ F₂ h => ?_
  cases F₁; cases F₂
  have hw := congrArg (fun p => p.1.1) h
  have hg := congrArg (fun p => p.2.1) h
  dsimp only [embed] at hw hg
  subst hw hg
  rfl

/-- A polynomial-time uniform family of quantum verifiers with unitary oracle access. -/
structure UniformUnitaryOracleVerifierFamily extends UniformUnitaryOracleCircuitFamily where
  /-- Number of witness qubits on inputs of length `n`. -/
  witnessLength : ℕ → ℕ
  computableInPolyTime_witnessLength : ComputableInPolyTime witnessLength encUnary encUnary
  add_witnessLength_le : ∀ n, n + witnessLength n ≤ width n

namespace UniformUnitaryOracleVerifierFamily

/-- The witness qubits `n, …, n + witnessLength n - 1` on inputs of length `n`. -/
@[expose] def witnessQubits (V : UniformUnitaryOracleVerifierFamily) (n : ℕ) :
    Fin (V.witnessLength n) ↪ Fin (V.width n) :=
  blockEmb n (V.add_witnessLength_le n)

theorem witnessQubits_eq (V : UniformUnitaryOracleVerifierFamily) (n : ℕ) :
    V.witnessQubits n = blockEmb n (V.add_witnessLength_le n) := rfl

theorem witnessQubits_apply (V : UniformUnitaryOracleVerifierFamily) (n : ℕ)
    (i : Fin (V.witnessLength n)) :
    V.witnessQubits n i = ⟨n + i.1, by have := V.add_witnessLength_le n; omega⟩ := by
  ext; simp [witnessQubits, blockEmb, Nat.add_comm]

/-- Acceptance probability of verifier `V` on input `x` and quantum witness `ψ` with oracle `U`. -/
@[expose] noncomputable def acceptProb (V : UniformUnitaryOracleVerifierFamily) (U : QuantumOracle)
    (x : List Bool) (ψ : Qubits (V.witnessLength x.length)) : ℝ :=
  measureProb
    (Circuit.eval (ofOracleCodes (V.width x.length) U (V.gates x.length))
      (embedState (V.witnessQubits x.length) (inputState (V.width x.length) x) ψ))
    (accepting (V.width x.length))

theorem acceptProb_eq (V : UniformUnitaryOracleVerifierFamily) (U : QuantumOracle)
    (x : List Bool) (ψ : Qubits (V.witnessLength x.length)) :
    V.acceptProb U x ψ =
      measureProb
        (Circuit.eval (ofOracleCodes (V.width x.length) U (V.gates x.length))
          (embedState (V.witnessQubits x.length) (inputState (V.width x.length) x) ψ))
        (accepting (V.width x.length)) := rfl

theorem acceptProb_nonneg (V : UniformUnitaryOracleVerifierFamily) (U : QuantumOracle)
    (x : List Bool) (ψ : Qubits (V.witnessLength x.length)) :
    0 ≤ V.acceptProb U x ψ := by
  rw [V.acceptProb_eq]
  exact measureProb_nonneg _ (accepting (V.width x.length))

theorem acceptProb_le_norm_sq (V : UniformUnitaryOracleVerifierFamily) (U : QuantumOracle)
    (x : List Bool) (ψ : Qubits (V.witnessLength x.length)) :
    V.acceptProb U x ψ ≤ ‖ψ‖ ^ 2 := by
  rw [V.acceptProb_eq]
  refine (measureProb_le_measureProb_univ _ (accepting (V.width x.length))).trans_eq ?_
  rw [measureProb_univ, LinearIsometryEquiv.norm_map, LinearIsometry.norm_map]

theorem acceptProb_le_one (V : UniformUnitaryOracleVerifierFamily) (U : QuantumOracle)
    (x : List Bool) {ψ : Qubits (V.witnessLength x.length)} (hψ : ‖ψ‖ = 1) :
    V.acceptProb U x ψ ≤ 1 := by
  simpa [hψ] using V.acceptProb_le_norm_sq U x ψ

/-- On a classical witness string `w` of length `V.witnessLength x.length`, the acceptance
probability equals running the circuit on `x ++ w`. -/
@[expose] noncomputable def classicalAcceptProb (V : UniformUnitaryOracleVerifierFamily)
    (U : QuantumOracle) (x w : List Bool) : ℝ :=
  oracleAcceptProb (V.width x.length) U (V.gates x.length) (x ++ w)

theorem classicalAcceptProb_eq (V : UniformUnitaryOracleVerifierFamily)
    (U : QuantumOracle) (x w : List Bool) :
    V.classicalAcceptProb U x w =
      oracleAcceptProb (V.width x.length) U (V.gates x.length) (x ++ w) := rfl

theorem acceptProb_ket (V : UniformUnitaryOracleVerifierFamily) (U : QuantumOracle)
    (x : List Bool) (z : Fin (V.witnessLength x.length) → Bool) :
    V.acceptProb U x (ket z) = V.classicalAcceptProb U x (List.ofFn z) := by
  rw [V.acceptProb_eq, V.classicalAcceptProb_eq, oracleAcceptProb_eq]
  rw [embedState_ket, V.witnessQubits_eq, glue_blockEmb_inputState _ _ rfl]
  rfl

theorem classicalAcceptProb_nonneg (V : UniformUnitaryOracleVerifierFamily) (U : QuantumOracle)
    (x w : List Bool) : 0 ≤ V.classicalAcceptProb U x w :=
  oracleAcceptProb_nonneg (V.width x.length) U (V.gates x.length) (x ++ w)

theorem classicalAcceptProb_le_one (V : UniformUnitaryOracleVerifierFamily) (U : QuantumOracle)
    (x w : List Bool) : V.classicalAcceptProb U x w ≤ 1 :=
  oracleAcceptProb_le_one (V.width x.length) U (V.gates x.length) (x ++ w)

/-- Locality: acceptance probability depends only on oracle widths `≤ width`. -/
theorem acceptProb_congr (V : UniformUnitaryOracleVerifierFamily) {U₁ U₂ : QuantumOracle}
    (x : List Bool) (ψ : Qubits (V.witnessLength x.length))
    (h : ∀ k ≤ V.width x.length, U₁ k = U₂ k) :
    V.acceptProb U₁ x ψ = V.acceptProb U₂ x ψ := by
  unfold acceptProb
  rw [ofOracleCodes_congr (V.gates x.length)
    (fun k hk => h k (hk.trans (V.maxOracleQueryWidth_le_width x.length)))]

theorem classicalAcceptProb_congr (V : UniformUnitaryOracleVerifierFamily) {U₁ U₂ : QuantumOracle}
    (x w : List Bool) (h : ∀ k ≤ V.width x.length, U₁ k = U₂ k) :
    V.classicalAcceptProb U₁ x w = V.classicalAcceptProb U₂ x w := by
  unfold classicalAcceptProb oracleAcceptProb
  rw [ofOracleCodes_congr (V.gates x.length)
    (fun k hk => h k (hk.trans (V.maxOracleQueryWidth_le_width x.length)))]

end UniformUnitaryOracleVerifierFamily

/-- There are countably many polynomial-time uniform unitary oracle verifier families. -/
theorem countable_uniformUnitaryOracleVerifierFamily :
    Countable UniformUnitaryOracleVerifierFamily := by
  have := countable_uniformUnitaryOracleCircuitFamily
  have hc := countable_setOf_isComputable encUnary encUnary
  have : Countable {f : ℕ → ℕ // IsComputable f encUnary encUnary} :=
    Set.countable_coe_iff.mpr hc
  let embed : UniformUnitaryOracleVerifierFamily →
      UniformUnitaryOracleCircuitFamily × {f : ℕ → ℕ // IsComputable f encUnary encUnary} :=
    fun V => (V.toUniformUnitaryOracleCircuitFamily,
      ⟨V.witnessLength, V.computableInPolyTime_witnessLength.isComputable⟩)
  refine Function.Injective.countable (f := embed) fun V₁ V₂ h => ?_
  cases V₁; cases V₂
  have h1 := congrArg Prod.fst h
  have h2 := congrArg (fun p => p.2.1) h
  dsimp only [embed] at h1 h2
  subst h1 h2
  rfl


end Papers.arxiv_2504_19470
