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

public import CslibFrontier.Computability.Circuit.Quantum.Code
public import CslibFrontier.Computability.Circuit.Quantum.Parallel
public import Papers.arxiv_2510_02399.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Elementary Quantum Circuit Primitives

Reusable gate-level quantum circuit building blocks on `Cslib.Quantum.Circuit` over
`ElementaryGateSet`, supporting circuit inversion, wire-subset lifting (`embedKet`), Hadamard/NOT/
CNOT layers, clean-ancilla multi-controlled `X`/`Z` gates, and controlled zero-state reflections.

## Main definitions

- `Papers.arxiv_2510_02399.circuitInv`: exact unitary inverse of a `Cslib.Quantum.Circuit`.
- `Papers.arxiv_2510_02399.embedKet`: lifting a sub-register quantum state into a larger
  register along a wire embedding `e : Fin m ↪ Fin n`.
- `Papers.arxiv_2510_02399.hadamardLayer`, `notLayer`, `cnotCopy`: elementary register layers.
- `Papers.arxiv_2510_02399.mcxCircuit`, `mczCircuit`: clean-ancilla multi-controlled `X`/`Z`
  circuits of size `≤ 2 * d + 1`.
- `Papers.arxiv_2510_02399.ctrlReflectZero`: controlled reflection `ctrl-(-S_0)` of size
  `≤ 4 * m + 2`.

## Main results

- `Papers.arxiv_2510_02399.isOver_append`, `Papers.arxiv_2510_02399.mapWires_append`:
  compositionality of gate-set membership and wire remapping under circuit concatenation.
- `Papers.arxiv_2510_02399.eval_mapWires_embedKet`,
  `Papers.arxiv_2510_02399.eval_mcxCircuit_ket`, `Papers.arxiv_2510_02399.eval_mczCircuit_ket`,
  `Papers.arxiv_2510_02399.eval_ctrlReflectZero_ket`:
  exact basis-state and sub-register evaluations.
-/

public section

namespace Papers.arxiv_2510_02399

open Cslib.Quantum Finset Matrix

/-! ### Inverses of elementary gates and circuits -/

private theorem ofPerm_inv_eq {k : ℕ} (σ : Equiv.Perm (Fin k → Bool)) :
    (Gate.ofPerm σ)⁻¹ = Gate.ofPerm σ⁻¹ := by
  refine inv_eq_of_mul_eq_one_right ?_
  apply Subtype.ext
  ext y x
  simp only [Submonoid.coe_mul, OneMemClass.coe_one, Matrix.mul_apply, Matrix.one_apply,
    Gate.ofPerm_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (σ⁻¹ x)]
  · simp [Equiv.apply_symm_apply]
  · intro z _ hz
    have hne : z ≠ σ.symm x := hz
    simp [hne]
  · intro h; exact absurd (mem_univ _) h

private theorem ofInvolutive_inv {k : ℕ} (f : (Fin k → Bool) → Fin k → Bool)
    (hf : Function.Involutive f) : (Gate.ofInvolutive f hf)⁻¹ = Gate.ofInvolutive f hf := by
  rw [Gate.ofInvolutive, ofPerm_inv_eq]
  congr 1

/-- The inverse of `phaseGate θ` is `phaseGate (-θ)`. -/
theorem phaseGate_inv (θ : ℝ) : (phaseGate θ)⁻¹ = phaseGate (-θ) := by
  refine inv_eq_of_mul_eq_one_right ?_
  apply Subtype.ext
  ext y x
  simp only [Submonoid.coe_mul, OneMemClass.coe_one, Matrix.mul_apply, Matrix.one_apply,
    phaseGate_apply]
  have hsum : (∑ z : Fin 1 → Bool,
      (if y 0 = z 0 then if z 0 then Complex.exp (Complex.I * θ) else 1 else 0) *
        (if z 0 = x 0 then if x 0 then Complex.exp (Complex.I * ↑(-θ)) else 1 else 0)) =
      ∑ b : Bool,
        (if y 0 = b then if b then Complex.exp (Complex.I * θ) else 1 else 0) *
          (if b = x 0 then if x 0 then Complex.exp (Complex.I * ↑(-θ)) else 1 else 0) :=
    Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ _ fun _ ↦ rfl
  rw [hsum, Fintype.sum_bool, if_congr (show (y = x) ↔ y 0 = x 0 from
    ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i, h]⟩) rfl rfl]
  cases y 0 <;> cases x 0 <;> simp [← Complex.exp_add]

/-- The inverse of `Gate.controlled V` is `Gate.controlled V⁻¹`. -/
theorem controlled_inv (V : Gate 1) : (Gate.controlled V)⁻¹ = Gate.controlled V⁻¹ := by
  refine inv_eq_of_mul_eq_one_right ?_
  apply Subtype.ext
  have hV : (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) * (V⁻¹ : Gate 1) = 1 := by
    simp
  ext y x
  simp only [Submonoid.coe_mul, OneMemClass.coe_one, Matrix.mul_apply, Matrix.one_apply,
    Gate.controlled_apply]
  let Vm : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ := V
  let Vmi : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ := (V⁻¹ : Gate 1)
  let eqv : (Fin 2 → Bool) ≃ Bool × Bool :=
    { toFun := fun z ↦ (z 0, z 1)
      invFun := fun p i ↦ if i = 0 then p.1 else p.2
      left_inv := fun z ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun p ↦ by ext <;> rfl }
  let g : Bool × Bool → ℂ := fun p ↦
    (if y 0 = p.1 then if p.1 then Vm (fun _ ↦ y 1) (fun _ ↦ p.2)
      else if y 1 = p.2 then 1 else 0 else 0) *
    (if p.1 = x 0 then if x 0 then Vmi (fun _ ↦ p.2) (fun _ ↦ x 1)
      else if p.2 = x 1 then 1 else 0 else 0)
  have hsum : (∑ z : Fin 2 → Bool, g (eqv z)) = ∑ b₀ : Bool, ∑ b₁ : Bool, g (b₀, b₁) :=
    (Fintype.sum_equiv eqv (fun z ↦ g (eqv z)) g fun _ ↦ rfl).trans (Fintype.sum_prod_type g)
  change (∑ z : Fin 2 → Bool, g (eqv z)) = if y = x then 1 else 0
  rw [hsum, if_congr (show (y = x) ↔ y 0 = x 0 ∧ y 1 = x 1 from by
    simp [funext_iff, Fin.forall_fin_two]) rfl rfl]
  have hunit (a c : Bool) :
      Vm (fun _ ↦ a) (fun _ ↦ true) * Vmi (fun _ ↦ true) (fun _ ↦ c) +
        Vm (fun _ ↦ a) (fun _ ↦ false) * Vmi (fun _ ↦ false) (fun _ ↦ c) =
        if a = c then 1 else 0 := by
    have h1 := congrFun (congrFun hV (fun _ ↦ a)) (fun _ ↦ c)
    rw [Matrix.mul_apply, Matrix.one_apply] at h1
    have heq1 : ((fun _ : Fin 1 ↦ a) = fun _ ↦ c) ↔ a = c :=
      ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun _ ↦ h⟩
    have hs : (∑ z : Fin 1 → Bool, Vm (fun _ ↦ a) z * Vmi z (fun _ ↦ c)) =
        Vm (fun _ ↦ a) (fun _ ↦ true) * Vmi (fun _ ↦ true) (fun _ ↦ c) +
          Vm (fun _ ↦ a) (fun _ ↦ false) * Vmi (fun _ ↦ false) (fun _ ↦ c) := by
      have he : (∑ z : Fin 1 → Bool, Vm (fun _ ↦ a) z * Vmi z (fun _ ↦ c)) =
          ∑ b : Bool, Vm (fun _ ↦ a) (fun _ ↦ b) * Vmi (fun _ ↦ b) (fun _ ↦ c) :=
        Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ _ fun z ↦ by
          have hz : z = fun _ ↦ z 0 := funext fun i ↦ by rw [Fin.eq_zero i]
          conv_lhs => rw [hz]
          rfl
      rw [he, Fintype.sum_bool]
    rw [← hs]
    exact h1.trans (if_congr heq1 rfl rfl)
  simp only [Fintype.sum_bool, g]
  cases y 0 <;> cases x 0 <;>
    simp only [↓reduceIte, Fin.isValue, Bool.true_eq_false, Bool.false_eq_true, mul_zero,
      add_zero, zero_add, zero_mul, false_and, true_and, Bool.false_eq_true]
  · cases y 1 <;> cases x 1 <;> simp
  · exact hunit (y 1) (x 1)

/-- Pauli-Z is self-inverse. -/
theorem pauliZ_inv : Gate.pauliZ⁻¹ = Gate.pauliZ := by
  refine inv_eq_of_mul_eq_one_right ?_
  apply Subtype.ext
  ext y x
  simp only [Submonoid.coe_mul, OneMemClass.coe_one, Matrix.mul_apply, Matrix.one_apply,
    Gate.pauliZ_apply]
  have hsum : (∑ z : Fin 1 → Bool,
      (if y 0 = z 0 then if y 0 then (-1 : ℂ) else 1 else 0) *
        (if z 0 = x 0 then if z 0 then (-1 : ℂ) else 1 else 0)) =
      ∑ b : Bool,
        (if y 0 = b then if y 0 then (-1 : ℂ) else 1 else 0) *
          (if b = x 0 then if b then (-1 : ℂ) else 1 else 0) :=
    Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ _ fun _ ↦ rfl
  rw [hsum, Fintype.sum_bool,
    if_congr (show (y = x) ↔ y 0 = x 0 from
      ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i, h]⟩) rfl rfl]
  cases y 0 <;> cases x 0 <;> simp

/-- `ElementaryGateSet` is closed under unitary inversion. -/
theorem mem_elementaryGateSet_inv {k : ℕ} {U : Gate k}
    (hU : (⟨k, U⟩ : Σ k, Gate k) ∈ ElementaryGateSet) :
    (⟨k, U⁻¹⟩ : Σ k, Gate k) ∈ ElementaryGateSet := by
  cases hU with
  | hadamard =>
    rw [inv_eq_of_mul_eq_one_right Gate.hadamard_mul_self]
    exact IsElementaryGate.hadamard
  | not =>
    have hnot : Gate.not⁻¹ = Gate.not := ofInvolutive_inv _ _
    rw [hnot]
    exact IsElementaryGate.not
  | pauliZ =>
    rw [pauliZ_inv]
    exact IsElementaryGate.pauliZ
  | phase θ =>
    rw [phaseGate_inv]
    exact IsElementaryGate.phase (-θ)
  | cnot =>
    have hcnot : Gate.cnot⁻¹ = Gate.cnot := ofInvolutive_inv _ _
    rw [hcnot]
    exact IsElementaryGate.cnot
  | ctrlZ =>
    rw [ctrlZGate_eq_controlled, controlled_inv, pauliZ_inv, ← ctrlZGate_eq_controlled]
    exact IsElementaryGate.ctrlZ
  | ctrlPhase θ =>
    rw [ctrlPhaseGate_eq_controlled, controlled_inv, phaseGate_inv,
      ← ctrlPhaseGate_eq_controlled]
    exact IsElementaryGate.ctrlPhase (-θ)
  | swap =>
    have hinv : swapGate⁻¹ = swapGate := by
      rw [swapGate_eq_ofPerm, ofPerm_inv_eq]
      congr 1
    rw [hinv]
    exact IsElementaryGate.swap
  | toffoli =>
    have htof : Gate.toffoli⁻¹ = Gate.toffoli := ofInvolutive_inv _ _
    rw [htof]
    exact IsElementaryGate.toffoli

/-- Exact inverse of a placed gate: replaces its unitary matrix by its inverse on the same wires. -/
@[expose] noncomputable def placedGateInv {n : ℕ} (g : PlacedGate n) : PlacedGate n :=
  ⟨g.arity, g.gate⁻¹, g.wires⟩

/-- The matrix of `placedGateInv g` is the inverse of `g.matrix`. -/
@[simp] theorem placedGateInv_matrix {n : ℕ} (g : PlacedGate n) :
    (placedGateInv g).matrix = g.matrix⁻¹ := by
  rw [placedGateInv, PlacedGate.matrix, PlacedGate.matrix]
  exact map_inv (place g.wires) g.gate

/-- Exact unitary inverse of a quantum circuit: reverses the gate list and inverts each gate. -/
noncomputable def circuitInv {n : ℕ} (C : Circuit n) : Circuit n :=
  (C.map placedGateInv).reverse

/-- Inverting a circuit preserves its gate count. -/
@[simp] theorem length_circuitInv {n : ℕ} (C : Circuit n) :
    (circuitInv C).length = C.length := by
  simp [circuitInv]

/-- The matrix of `circuitInv C` is `(Circuit.matrix C)⁻¹`. -/
theorem matrix_circuitInv {n : ℕ} (C : Circuit n) :
    Circuit.matrix (circuitInv C) = (Circuit.matrix C)⁻¹ := by
  induction C with
  | nil => simp [circuitInv]
  | cons g C ih =>
    simp only [circuitInv, List.map_cons, List.reverse_cons, Circuit.matrix_append,
      Circuit.matrix_cons, Circuit.matrix_nil, one_mul, placedGateInv_matrix, _root_.mul_inv_rev]
    rw [← circuitInv, ih]

/-- Evaluating `circuitInv C` is the exact linear isometric inverse of `Circuit.eval C`. -/
theorem eval_circuitInv {n : ℕ} (C : Circuit n) (ψ : Qubits n) :
    Circuit.eval (circuitInv C) ψ = (Circuit.eval C).symm ψ := by
  apply (Circuit.eval C).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  change unitaryEquiv (Circuit.matrix C) (unitaryEquiv (Circuit.matrix (circuitInv C)) ψ) = ψ
  rw [← unitaryEquiv_mul, matrix_circuitInv, mul_inv_cancel, unitaryEquiv_one]

/-- `C ++ circuitInv C` acts as the identity. -/
theorem eval_append_circuitInv {n : ℕ} (C : Circuit n) (ψ : Qubits n) :
    Circuit.eval (C ++ circuitInv C) ψ = ψ := by
  rw [Circuit.eval_append, eval_circuitInv, LinearIsometryEquiv.symm_apply_apply]

/-- `circuitInv C ++ C` acts as the identity. -/
theorem eval_circuitInv_append {n : ℕ} (C : Circuit n) (ψ : Qubits n) :
    Circuit.eval (circuitInv C ++ C) ψ = ψ := by
  rw [Circuit.eval_append, eval_circuitInv, LinearIsometryEquiv.apply_symm_apply]

/-- `circuitInv` reverses concatenation. -/
theorem circuitInv_append {n : ℕ} (C D : Circuit n) :
    circuitInv (C ++ D) = circuitInv D ++ circuitInv C := by
  simp [circuitInv]

/-- `circuitInv` of the empty circuit is empty. -/
@[simp] theorem circuitInv_nil {n : ℕ} : circuitInv ([] : Circuit n) = [] := by
  simp [circuitInv]

/-- `circuitInv` on a cons gate. -/
theorem circuitInv_cons {n : ℕ} (g : PlacedGate n) (C : Circuit n) :
    circuitInv (g :: C) = circuitInv C ++ [placedGateInv g] := by
  simp [circuitInv]

/-- `placedGateInv` preserves arity. -/
@[simp] theorem arity_placedGateInv {n : ℕ} (g : PlacedGate n) :
    (placedGateInv g).arity = g.arity := rfl

/-- `placedGateInv` inverts the gate matrix. -/
@[simp] theorem gate_placedGateInv {n : ℕ} (g : PlacedGate n) :
    (placedGateInv g).gate = g.gate⁻¹ := rfl

/-- `placedGateInv` preserves wires. -/
@[simp] theorem wires_placedGateInv {n : ℕ} (g : PlacedGate n) :
    (placedGateInv g).wires = g.wires := rfl

/-- `circuitInv` commutes with `Circuit.mapWires`. -/
theorem circuitInv_mapWires {m n : ℕ} (e : Fin m ↪ Fin n) (C : Circuit m) :
    circuitInv (C.mapWires e) = (circuitInv C).mapWires e := by
  simp only [circuitInv, Circuit.mapWires, List.map_reverse, List.map_map]
  rfl

/-- `IsOver` distributes over circuit concatenation. -/
theorem isOver_append {n : ℕ} {B : Set (Σ k, Gate k)} {C D : Circuit n} :
    (C ++ D).IsOver B ↔ C.IsOver B ∧ D.IsOver B := by
  simp [Circuit.IsOver, or_imp, forall_and]

/-- `IsOver` is preserved by `Circuit.mapWires`. -/
theorem isOver_mapWires {m n : ℕ} {B : Set (Σ k, Gate k)} {e : Fin m ↪ Fin n} {C : Circuit m}
    (h : C.IsOver B) : (C.mapWires e).IsOver B := by
  intro g hg
  simp only [Circuit.mapWires, List.mem_map] at hg
  obtain ⟨g', hg', rfl⟩ := hg
  exact h g' hg'

/-- `IsOver` is preserved by `circuitInv` whenever the gate set `B` is closed under inverses. -/
theorem isOver_circuitInv {n : ℕ} {B : Set (Σ k, Gate k)}
    (hB : ∀ {k} {U : Gate k}, (⟨k, U⟩ : Σ k, Gate k) ∈ B → (⟨k, U⁻¹⟩ : Σ k, Gate k) ∈ B)
    {C : Circuit n} (hC : C.IsOver B) : (circuitInv C).IsOver B := by
  intro g hg
  simp only [circuitInv, List.mem_reverse, List.mem_map] at hg
  obtain ⟨g', hg', rfl⟩ := hg
  exact hB (hC g' hg')

/-- `Circuit.mapWires` preserves circuit length. -/
@[simp] theorem length_mapWires {m n : ℕ} (e : Fin m ↪ Fin n) (C : Circuit m) :
    (C.mapWires e).length = C.length :=
  List.length_map _

/-- `Circuit.mapWires` distributes over concatenation. -/
theorem mapWires_append {m n : ℕ} (e : Fin m ↪ Fin n) (C D : Circuit m) :
    (C ++ D).mapWires e = C.mapWires e ++ D.mapWires e :=
  List.map_append

/-- Composing two `Circuit.mapWires` embeddings is a single `mapWires`. -/
theorem mapWires_mapWires {k m n : ℕ} (e₁ : Fin k ↪ Fin m) (e₂ : Fin m ↪ Fin n) (C : Circuit k) :
    (C.mapWires e₁).mapWires e₂ = C.mapWires (e₁.trans e₂) := by
  simp only [Circuit.mapWires, List.map_map]
  refine List.map_congr_left fun g _ ↦ ?_
  simp only [Function.comp_apply, PlacedGate.mapWires, PlacedGate.mk.injEq, heq_eq_eq, true_and]
  exact Function.Embedding.ext fun _ ↦ rfl

/-! ### Wire embeddings and elementary placed gates -/

/-- Single-wire embedding `Fin 1 ↪ Fin n`. -/
@[expose] def wire1 {n : ℕ} (a : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ ↦ a, fun i j _ ↦ Fin.eq_zero i ▸ Fin.eq_zero j ▸ rfl⟩

/-- Applying `wire1 a` always returns `a`. -/
@[simp] theorem wire1_apply {n : ℕ} (a : Fin n) (i : Fin 1) : wire1 a i = a := rfl

/-- Two-wire embedding `Fin 2 ↪ Fin n` from two distinct wires. -/
@[expose] def wire2 {n : ℕ} {a b : Fin n} (hab : a ≠ b) : Fin 2 ↪ Fin n :=
  ⟨fun i ↦ if i = 0 then a else b, by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all⟩

/-- Applying `wire2` to `0` returns the first wire. -/
@[simp] theorem wire2_apply_zero {n : ℕ} {a b : Fin n} (hab : a ≠ b) : wire2 hab 0 = a := rfl

/-- Applying `wire2` to `1` returns the second wire. -/
@[simp] theorem wire2_apply_one {n : ℕ} {a b : Fin n} (hab : a ≠ b) : wire2 hab 1 = b := rfl

/-- Three-wire embedding `Fin 3 ↪ Fin n` from three pairwise distinct wires. -/
@[expose] def wire3 {n : ℕ} {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Fin 3 ↪ Fin n :=
  ⟨fun i ↦ if i = 0 then a else if i = 1 then b else c, by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all⟩

/-- Applying `wire3` to `0` returns the first wire. -/
@[simp] theorem wire3_apply_zero {n : ℕ} {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : wire3 hab hac hbc 0 = a := rfl

/-- Applying `wire3` to `1` returns the second wire. -/
@[simp] theorem wire3_apply_one {n : ℕ} {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : wire3 hab hac hbc 1 = b := rfl

/-- Applying `wire3` to `2` returns the third wire. -/
@[simp] theorem wire3_apply_two {n : ℕ} {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : wire3 hab hac hbc 2 = c := rfl

/-- Placed Hadamard gate on wire `a`. -/
@[expose] noncomputable def placeH {n : ℕ} (a : Fin n) : PlacedGate n :=
  ⟨1, Gate.hadamard, wire1 a⟩

/-- Placed NOT gate on wire `a`. -/
@[expose] noncomputable def placeNot {n : ℕ} (a : Fin n) : PlacedGate n :=
  ⟨1, Gate.not, wire1 a⟩

/-- Placed Pauli-Z gate on wire `a`. -/
@[expose] noncomputable def placeZ {n : ℕ} (a : Fin n) : PlacedGate n :=
  ⟨1, Gate.pauliZ, wire1 a⟩

/-- Placed single-qubit phase gate `P(θ)` on wire `a`. -/
@[expose] noncomputable def placePhase {n : ℕ} (θ : ℝ) (a : Fin n) : PlacedGate n :=
  ⟨1, phaseGate θ, wire1 a⟩

/-- Placed CNOT gate with control `a` and target `b`. -/
@[expose] noncomputable def placeCnot {n : ℕ} {a b : Fin n} (hab : a ≠ b) : PlacedGate n :=
  ⟨2, Gate.cnot, wire2 hab⟩

/-- Placed controlled-Z gate on distinct wires `a, b`. -/
@[expose] noncomputable def placeCtrlZ {n : ℕ} {a b : Fin n} (hab : a ≠ b) : PlacedGate n :=
  ⟨2, ctrlZGate, wire2 hab⟩

/-- Placed controlled phase gate `CP(θ)` on distinct wires `a, b`. -/
@[expose] noncomputable def placeCtrlPhase {n : ℕ} (θ : ℝ) {a b : Fin n} (hab : a ≠ b) :
    PlacedGate n :=
  ⟨2, ctrlPhaseGate θ, wire2 hab⟩

/-- Placed SWAP gate on distinct wires `a, b`. -/
@[expose] noncomputable def placeSwap {n : ℕ} {a b : Fin n} (hab : a ≠ b) : PlacedGate n :=
  ⟨2, swapGate, wire2 hab⟩

/-- Placed Toffoli gate with controls `a, b` and target `c`. -/
@[expose] noncomputable def placeToffoli {n : ℕ} {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : PlacedGate n :=
  ⟨3, Gate.toffoli, wire3 hab hac hbc⟩

/-- Exact ket action of `placeH a`. -/
theorem eval_placeH_ket {n : ℕ} (a : Fin n) (x : Fin n → Bool) :
    (placeH a).eval (ket x) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (ket (Function.update x a false) +
          (if x a then (-1 : ℂ) else 1) • ket (Function.update x a true)) := by
  ext y
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply]
  by_cases hoff : ∀ j, (¬∃ i, (placeH a).wires i = j) → y j = x j
  · simp only [eq_true hoff, ↓reduceIte]
    simp only [placeH, Gate.hadamard_apply, PiLp.smul_apply, PiLp.add_apply,
      ket_apply, smul_eq_mul, Function.comp_apply]
    change (if (y a && x a) = true then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = _
    have hya : y = Function.update x a (y a) := by
      ext j
      by_cases hja : j = a
      · subst hja; simp
      · simp [Function.update, hja, hoff j fun ⟨_, hi⟩ ↦ hja hi.symm]
    have h0 : (y = Function.update x a false) ↔ y a = false := by
      constructor
      · intro h; rw [h]; simp
      · intro h; rw [hya, h]
    have h1 : (y = Function.update x a true) ↔ y a = true := by
      constructor
      · intro h; rw [h]; simp
      · intro h; rw [hya, h]
    rw [if_congr h0 rfl rfl, if_congr h1 rfl rfl]
    cases y a <;> cases x a <;> simp
  · simp only [eq_false hoff, ↓reduceIte]
    simp only [PiLp.smul_apply, PiLp.add_apply, ket_apply, smul_eq_mul]
    have hne (b : Bool) : y ≠ Function.update x a b := by
      intro h
      apply hoff
      intro j hj
      have hja : j ≠ a := fun h' ↦ hj ⟨(0 : Fin 1), h'.symm⟩
      simp [h, hja]
    simp [hne false, hne true]

/-- Exact ket action of `placeNot a`. -/
theorem eval_placeNot_ket {n : ℕ} (a : Fin n) (x : Fin n → Bool) :
    (placeNot a).eval (ket x) = ket (Function.update x a (!x a)) := by
  have h := PlacedGate.eval_ofPerm_ket_of_update (A := wire1 a) (i := (0 : Fin 1))
    (σ := (show Function.Involutive (fun z : Fin 1 → Bool ↦ fun _ ↦ !z 0) from
      fun z ↦ by funext i; fin_cases i; simp).toPerm _)
    (f := fun z ↦ !z 0)
    (fun z ↦ by funext i; fin_cases i; simp [Function.Involutive.toPerm]) x
  simpa [placeNot, Gate.not, Gate.ofInvolutive] using h

/-- Exact ket action of `placeZ a`. -/
theorem eval_placeZ_ket {n : ℕ} (a : Fin n) (x : Fin n → Bool) :
    (placeZ a).eval (ket x) = (if x a then (-1 : ℂ) else 1) • ket x := by
  ext y
  rw [PlacedGate.eval_ket_apply, placeZ, PlacedGate.matrix_apply, Gate.pauliZ_apply]
  dsimp only []
  simp only [PiLp.smul_apply, ket_apply, smul_eq_mul, Function.comp_apply, wire1_apply]
  by_cases hyx : y = x
  · subst hyx; simp only [↓reduceIte, mul_one, implies_true]; rfl
  · simp only [hyx, ↓reduceIte, mul_zero]
    by_cases h1 : ∀ j, (¬∃ _ : Fin 1, a = j) → y j = x j
    · by_cases h2 : y a = x a
      · exfalso; apply hyx; ext j
        by_cases hja : j = a
        · subst hja; exact h2
        · exact h1 j fun ⟨_, hi⟩ ↦ hja hi.symm
      · simp only [h2, ↓reduceIte, ite_self]
    · simp only [h1, ↓reduceIte]

/-- Exact ket action of `placePhase θ a`. -/
theorem eval_placePhase_ket {n : ℕ} (θ : ℝ) (a : Fin n) (x : Fin n → Bool) :
    (placePhase θ a).eval (ket x) = (if x a then Complex.exp (Complex.I * θ) else 1) • ket x := by
  ext y
  rw [PlacedGate.eval_ket_apply, placePhase, PlacedGate.matrix_apply, phaseGate_apply]
  dsimp only []
  simp only [PiLp.smul_apply, ket_apply, smul_eq_mul, Function.comp_apply, wire1_apply]
  by_cases hyx : y = x
  · subst hyx; simp only [↓reduceIte, mul_one, implies_true]; rfl
  · simp only [hyx, ↓reduceIte, mul_zero]
    by_cases h1 : ∀ j, (¬∃ _ : Fin 1, a = j) → y j = x j
    · by_cases h2 : y a = x a
      · exfalso; apply hyx; ext j
        by_cases hja : j = a
        · subst hja; exact h2
        · exact h1 j fun ⟨_, hi⟩ ↦ hja hi.symm
      · simp only [h2, ↓reduceIte, ite_self]
    · simp only [h1, ↓reduceIte]

/-- Exact ket action of `placeCnot hab`. -/
theorem eval_placeCnot_ket {n : ℕ} {a b : Fin n} (hab : a ≠ b) (x : Fin n → Bool) :
    (placeCnot hab).eval (ket x) = ket (Function.update x b (x b ^^ x a)) := by
  have h := PlacedGate.eval_ofPerm_ket_of_update (A := wire2 hab) (i := (1 : Fin 2))
    (σ := (show Function.Involutive (fun z : Fin 2 → Bool ↦ Function.update z 1 (z 1 ^^ z 0)) from
      fun z ↦ by funext i; fin_cases i <;> simp [Function.update]).toPerm _)
    (f := fun z ↦ z 1 ^^ z 0)
    (fun z ↦ by simp [Function.Involutive.toPerm]) x
  simpa [placeCnot, Gate.cnot, Gate.ofInvolutive] using h

/-- Exact ket action of `placeCtrlZ hab`. -/
theorem eval_placeCtrlZ_ket {n : ℕ} {a b : Fin n} (hab : a ≠ b) (x : Fin n → Bool) :
    (placeCtrlZ hab).eval (ket x) = (if x a && x b then (-1 : ℂ) else 1) • ket x := by
  ext y
  rw [PlacedGate.eval_ket_apply, placeCtrlZ, PlacedGate.matrix_apply]
  dsimp only []
  simp only [ctrlZGate_eq_controlled, Gate.controlled_apply, Gate.pauliZ_apply, PiLp.smul_apply,
    ket_apply, smul_eq_mul, Function.comp_apply, wire2_apply_zero, wire2_apply_one]
  by_cases hyx : y = x
  · subst hyx
    simp only [↓reduceIte, mul_one]
    cases y a <;> cases y b <;> simp
  · simp only [hyx, ↓reduceIte, mul_zero]
    by_cases h1 : ∀ j, (¬∃ i, wire2 hab i = j) → y j = x j
    · by_cases h2 : y a = x a
      · by_cases h3 : y b = x b
        · exfalso; apply hyx; ext j
          by_cases hja : j = a
          · subst hja; exact h2
          · by_cases hjb : j = b
            · subst hjb; exact h3
            · exact h1 j fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp_all
        · cases x a <;> simp only [h2, h3, ↓reduceIte, Bool.false_eq_true, ite_self]
      · simp only [h2, ↓reduceIte, ite_self]
    · simp only [h1, ↓reduceIte]

/-- Exact ket action of `placeCtrlPhase θ hab`. -/
theorem eval_placeCtrlPhase_ket {n : ℕ} (θ : ℝ) {a b : Fin n} (hab : a ≠ b) (x : Fin n → Bool) :
    (placeCtrlPhase θ hab).eval (ket x) =
      (if x a && x b then Complex.exp (Complex.I * θ) else 1) • ket x := by
  ext y
  rw [PlacedGate.eval_ket_apply, placeCtrlPhase, PlacedGate.matrix_apply]
  dsimp only []
  simp only [ctrlPhaseGate_eq_controlled, Gate.controlled_apply, phaseGate_apply, PiLp.smul_apply,
    ket_apply, smul_eq_mul, Function.comp_apply, wire2_apply_zero, wire2_apply_one]
  by_cases hyx : y = x
  · subst hyx
    simp only [↓reduceIte, mul_one]
    cases y a <;> cases y b <;> simp
  · simp only [hyx, ↓reduceIte, mul_zero]
    by_cases h1 : ∀ j, (¬∃ i, wire2 hab i = j) → y j = x j
    · by_cases h2 : y a = x a
      · by_cases h3 : y b = x b
        · exfalso; apply hyx; ext j
          by_cases hja : j = a
          · subst hja; exact h2
          · by_cases hjb : j = b
            · subst hjb; exact h3
            · exact h1 j fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp_all
        · cases x a <;> simp only [h2, h3, ↓reduceIte, Bool.false_eq_true, ite_self]
      · simp only [h2, ↓reduceIte, ite_self]
    · simp only [h1, ↓reduceIte]

/-- Exact ket action of `placeSwap hab`. -/
theorem eval_placeSwap_ket {n : ℕ} {a b : Fin n} (hab : a ≠ b) (x : Fin n → Bool) :
    (placeSwap hab).eval (ket x) =
      ket (Function.update (Function.update x a (x b)) b (x a)) := by
  rw [placeSwap, swapGate_eq_ofPerm, PlacedGate.eval_ofPerm_ket]
  congr 1
  ext j
  by_cases hja : j = a
  · rw [hja]
    have h0 := splitEquiv_symm_apply_wire (wire2 hab)
      (fun i ↦ (x ∘ wire2 hab) (Fin.rev i)) ((splitEquiv (wire2 hab) x).2) 0
    simpa [hab] using h0
  · by_cases hjb : j = b
    · rw [hjb]
      have h1 := splitEquiv_symm_apply_wire (wire2 hab)
        (fun i ↦ (x ∘ wire2 hab) (Fin.rev i)) ((splitEquiv (wire2 hab) x).2) 1
      simpa using h1
    · have hnot : ¬∃ i : Fin 2, wire2 hab i = j := by
        rintro ⟨i, hi⟩
        fin_cases i
        · exact hja hi.symm
        · exact hjb hi.symm
      rw [splitEquiv_symm_apply_of_not _ _ _ j hnot]
      simp [Function.update, hja, hjb]

/-- Exact ket action of `placeToffoli hab hac hbc`. -/
theorem eval_placeToffoli_ket {n : ℕ} {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (x : Fin n → Bool) :
    (placeToffoli hab hac hbc).eval (ket x) =
      ket (Function.update x c (x c ^^ (x a && x b))) := by
  have h := PlacedGate.eval_ofPerm_ket_of_update (A := wire3 hab hac hbc) (i := (2 : Fin 3))
    (σ := (show Function.Involutive
        (fun z : Fin 3 → Bool ↦ Function.update z 2 (z 2 ^^ (z 0 && z 1))) from
      fun z ↦ by funext i; fin_cases i <;> simp [Function.update]).toPerm _)
    (f := fun z ↦ z 2 ^^ (z 0 && z 1))
    (fun z ↦ by simp [Function.Involutive.toPerm]) x
  simpa [placeToffoli, Gate.toffoli, Gate.ofInvolutive] using h

/-! ### Sub-register state embedding and lifting `Circuit.mapWires` -/

/-- Lift a state `ψ : Qubits m` onto wires `e : Fin m ↪ Fin n`, fixing off-wire qubits to `x₀`. -/
@[expose] noncomputable def embedKet {m n : ℕ} (e : Fin m ↪ Fin n) (x₀ : Fin n → Bool)
    (ψ : Qubits m) : Qubits n :=
  ∑ z : Fin m → Bool, ψ.ofLp z • ket (glue e z x₀)

/-- Coordinates of `embedKet e x₀ ψ`: `ψ(y ∘ e)` when `AgreeOff e y x₀`, else `0`. -/
theorem embedKet_apply {m n : ℕ} (e : Fin m ↪ Fin n) (x₀ : Fin n → Bool) (ψ : Qubits m)
    (y : Fin n → Bool) :
    (embedKet e x₀ ψ).ofLp y = if AgreeOff e y x₀ then ψ.ofLp (y ∘ e) else 0 := by
  simp only [embedKet, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
    ket_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases h : AgreeOff e y x₀
  · simp only [h, ↓reduceIte]
    rw [sum_eq_single (y ∘ e)]
    · simp [glue_comp_of_agreeOff h]
    · intro z _ hz
      have hne : y ≠ glue e z x₀ := fun hy ↦ hz (by rw [hy, glue_comp])
      simp [hne]
    · intro hmem; exact absurd (mem_univ _) hmem
  · simp only [h, ↓reduceIte]
    refine sum_eq_zero fun z _ ↦ ?_
    have hne : y ≠ glue e z x₀ := fun hy ↦ h (hy ▸ agreeOff_glue e z x₀)
    simp [hne]

/-- `embedKet e x₀ (ket z) = ket (glue e z x₀)`. -/
@[simp] theorem embedKet_ket {m n : ℕ} (e : Fin m ↪ Fin n) (x₀ : Fin n → Bool) (z : Fin m → Bool) :
    embedKet e x₀ (ket z) = ket (glue e z x₀) := by
  ext y
  rw [embedKet_apply, ket_apply, ket_apply]
  by_cases hy : y = glue e z x₀
  · subst hy
    simp [agreeOff_glue]
  · simp only [hy, ↓reduceIte]
    split_ifs with h1 h2
    · exact absurd ((glue_comp_of_agreeOff h1).symm.trans (h2 ▸ rfl)) hy
    · rfl
    · rfl

/-- `embedKet e x₀` is linear in `ψ`. -/
theorem embedKet_add {m n : ℕ} (e : Fin m ↪ Fin n) (x₀ : Fin n → Bool) (ψ φ : Qubits m) :
    embedKet e x₀ (ψ + φ) = embedKet e x₀ ψ + embedKet e x₀ φ := by
  ext y; simp [embedKet_apply]; split_ifs <;> simp

/-- `embedKet e x₀` commutes with scalar multiplication. -/
theorem embedKet_smul {m n : ℕ} (e : Fin m ↪ Fin n) (x₀ : Fin n → Bool) (c : ℂ) (ψ : Qubits m) :
    embedKet e x₀ (c • ψ) = c • embedKet e x₀ ψ := by
  ext y; simp [embedKet_apply]

/-- Explicit computational-basis expansion of `embedKet e x₀ ψ`. -/
theorem embedKet_eq_sum {m n : ℕ} (e : Fin m ↪ Fin n) (x₀ : Fin n → Bool) (ψ : Qubits m) :
    embedKet e x₀ ψ = ∑ z : Fin m → Bool, ψ.ofLp z • ket (glue e z x₀) := rfl

/-- Evaluating `C.mapWires e` on `embedKet e x₀ ψ` evaluates `C` inside the sub-register `e`. -/
theorem eval_mapWires_embedKet {m n : ℕ} (e : Fin m ↪ Fin n) (C : Circuit m) (x₀ : Fin n → Bool)
    (ψ : Qubits m) :
    Circuit.eval (C.mapWires e) (embedKet e x₀ ψ) = embedKet e x₀ (Circuit.eval C ψ) := by
  ext y
  rw [embedKet_apply]
  simp only [Circuit.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct]
  simp only [Circuit.matrix_mapWires, embedKet_apply, ite_mul, zero_mul, mul_ite, mul_zero]
  by_cases h : AgreeOff e y x₀
  · simp only [h, ↓reduceIte]
    have hiff (z : Fin n → Bool) : AgreeOff e z x₀ ∧ AgreeOff e y z ↔ AgreeOff e z x₀ :=
      ⟨fun p ↦ p.1, fun hz ↦ ⟨hz, h.trans hz.symm⟩⟩
    have hrewrite : (∑ z : Fin n → Bool,
        if AgreeOff e z x₀ then
          if AgreeOff e y z then (Circuit.matrix C : Matrix _ _ ℂ) (y ∘ e) (z ∘ e) * ψ.ofLp (z ∘ e)
          else 0
        else 0) =
        ∑ z : Fin n → Bool,
          if AgreeOff e z x₀ then (Circuit.matrix C : Matrix _ _ ℂ) (y ∘ e) (z ∘ e) * ψ.ofLp (z ∘ e)
          else 0 := by
      refine sum_congr rfl fun z _ ↦ ?_
      rw [← ite_and, if_congr (hiff z) rfl rfl]
    rw [hrewrite, sum_agreeOff_comp e x₀ fun w ↦
      (Circuit.matrix C : Matrix _ _ ℂ) (y ∘ e) w * ψ.ofLp w]
  · simp only [h, ↓reduceIte]
    refine sum_eq_zero fun z _ ↦ ?_
    split_ifs with h1 h2
    · exact absurd (h2.trans h1) h
    · rfl
    · rfl

/-- Evaluating `C.mapWires e` on `ket x` equals `embedKet e x (C.eval (ket (x ∘ e)))`. -/
theorem eval_mapWires_ket {m n : ℕ} (e : Fin m ↪ Fin n) (C : Circuit m) (x : Fin n → Bool) :
    Circuit.eval (C.mapWires e) (ket x) = embedKet e x (Circuit.eval C (ket (x ∘ e))) := by
  have hx : ket x = embedKet e x (ket (x ∘ e)) := by
    rw [embedKet_ket, glue_comp_of_agreeOff (AgreeOff.refl e x)]
  conv_lhs => rw [hx]
  exact eval_mapWires_embedKet e C x (ket (x ∘ e))

/-! ### Elementary register layers: Hadamard, NOT, and CNOT copy -/

/-- Hadamard layer on wires `e : Fin k ↪ Fin n`. -/
noncomputable def hadamardLayer {k n : ℕ} (e : Fin k ↪ Fin n) : Circuit n :=
  (List.finRange k).map fun i ↦ placeH (e i)

/-- Length of `hadamardLayer e` is `k`. -/
@[simp] theorem length_hadamardLayer {k n : ℕ} (e : Fin k ↪ Fin n) :
    (hadamardLayer e).length = k := by
  simp [hadamardLayer]

/-- Every gate in `hadamardLayer e` is in `ElementaryGateSet`. -/
theorem isOver_hadamardLayer {k n : ℕ} (e : Fin k ↪ Fin n) :
    (hadamardLayer e).IsOver ElementaryGateSet := by
  intro g hg
  simp only [hadamardLayer, List.mem_map] at hg
  obtain ⟨i, _, rfl⟩ := hg
  exact IsElementaryGate.hadamard

/-- Exact action of `hadamardLayer e` on `|x⟩`: applies Walsh-Hadamard transform on wires `e`. -/
theorem eval_hadamardLayer_ket {k n : ℕ} (e : Fin k ↪ Fin n) (x : Fin n → Bool) :
    Circuit.eval (hadamardLayer e) (ket x) =
      (((Real.sqrt (2 ^ k))⁻¹ : ℝ) : ℂ) •
        ∑ z : Fin k → Bool,
          (∏ i : Fin k, if x (e i) && z i then (-1 : ℂ) else 1) • ket (glue e z x) := by
  induction k generalizing x with
  | zero =>
    simp only [hadamardLayer, List.finRange_zero, List.map_nil, Circuit.eval_nil, pow_zero,
      Real.sqrt_one, inv_one, Complex.ofReal_one, one_smul, univ_unique, sum_singleton]
    have h0 : ∀ f : Fin 0 → Bool, glue e f x = x := fun f ↦ by
      ext j; exact glue_of_not e f x fun i ↦ Fin.elim0 i
    rw [h0]
    simp
  | succ k ih =>
    let e0 : Fin k ↪ Fin n := (Fin.castSuccEmb).trans e
    have hsplit : hadamardLayer e = hadamardLayer e0 ++ [placeH (e (Fin.last k))] := by
      simp only [hadamardLayer, List.finRange_succ_last, List.map_append, List.map_map,
        List.map_singleton]
      rfl
    rw [hsplit, Circuit.eval_append, ih e0 x, map_smul, map_sum]
    have hlast_not (i : Fin k) : e0 i ≠ e (Fin.last k) := fun h ↦
      Fin.castSucc_ne_last i (e.injective h)
    have hstep (z0 : Fin k → Bool) :
        Circuit.eval [placeH (e (Fin.last k))] (ket (glue e0 z0 x)) =
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
            ∑ b : Bool,
              (if x (e (Fin.last k)) && b then (-1 : ℂ) else 1) •
                ket (glue e (Fin.snoc z0 b) x) := by
      rw [Circuit.eval_cons, Circuit.eval_nil, eval_placeH_ket,
        glue_of_not e0 z0 x hlast_not]
      congr 1
      rw [Fintype.sum_bool, add_comm]
      have hupd (b : Bool) :
          Function.update (glue e0 z0 x) (e (Fin.last k)) b = glue e (Fin.snoc z0 b) x := by
        ext j
        by_cases hjl : j = e (Fin.last k)
        · subst hjl
          simp [Function.update, glue_apply_emb]
        · rw [Function.update_of_ne hjl]
          by_cases hj0 : ∃ i : Fin k, e0 i = j
          · obtain ⟨i, rfl⟩ := hj0
            change glue e0 z0 x (e i.castSucc) = glue e (Fin.snoc z0 b) x (e i.castSucc)
            rw [glue_apply_emb e, Fin.snoc_castSucc]
            exact glue_apply_emb e0 z0 x i
          · rw [glue_of_not e0 z0 x (forall_not_of_not_exists hj0)]
            symm
            refine glue_of_not e _ x fun i ↦ ?_
            refine Fin.lastCases (fun hi ↦ hjl hi.symm) (fun i' hi ↦ hj0 ⟨i', hi⟩) i
      rw [hupd false, hupd true]
      cases x (e (Fin.last k)) <;> simp
    have hsqrt :
        (((Real.sqrt (2 ^ k))⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) =
          (((Real.sqrt (2 ^ (k + 1)))⁻¹ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← mul_inv, ← Real.sqrt_mul (by positivity), pow_succ]
    simp_rw [map_smul, hstep, smul_comm _ (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)]
    rw [← smul_sum, smul_smul, hsqrt]
    congr 1
    let eqv : (Fin (k + 1) → Bool) ≃ (Fin k → Bool) × Bool :=
      { toFun := fun z ↦ (Fin.init z, z (Fin.last k))
        invFun := fun p ↦ Fin.snoc p.1 p.2
        left_inv := fun z ↦ Fin.snoc_init_self z
        right_inv := fun p ↦ Prod.ext (by simp) (by simp) }
    have hsum_eqv :
        (∑ z : Fin (k + 1) → Bool,
          (∏ i : Fin (k + 1), if x (e i) && z i then (-1 : ℂ) else 1) • ket (glue e z x)) =
        ∑ p : (Fin k → Bool) × Bool,
          ((∏ i : Fin k, if x (e0 i) && p.1 i then (-1 : ℂ) else 1) *
            (if x (e (Fin.last k)) && p.2 then (-1 : ℂ) else 1)) •
              ket (glue e (Fin.snoc p.1 p.2) x) := by
      refine Fintype.sum_equiv eqv _ _ fun z ↦ ?_
      simp only [eqv, Equiv.coe_fn_mk, Fin.snoc_init_self, Fin.prod_univ_castSucc]
      rfl
    rw [hsum_eqv, Fintype.sum_prod_type]
    refine sum_congr rfl fun z0 _ ↦ ?_
    rw [smul_sum]
    refine sum_congr rfl fun b _ ↦ by rw [mul_smul]

/-- Applying `hadamardLayer e` to a basis state that is `false` on `e` prepares the uniform
superposition over `Fin k → Bool` on `e`. -/
theorem eval_hadamardLayer_ket_zero {k n : ℕ} (e : Fin k ↪ Fin n) {x : Fin n → Bool}
    (hx : ∀ i, x (e i) = false) :
    Circuit.eval (hadamardLayer e) (ket x) =
      (((Real.sqrt (2 ^ k))⁻¹ : ℝ) : ℂ) • ∑ z : Fin k → Bool, ket (glue e z x) := by
  rw [eval_hadamardLayer_ket]
  congr 1
  refine sum_congr rfl fun z _ ↦ ?_
  simp [hx]

/-- NOT layer flipping all wires in `e : Fin k ↪ Fin n`. -/
noncomputable def notLayer {k n : ℕ} (e : Fin k ↪ Fin n) : Circuit n :=
  (List.finRange k).map fun i ↦ placeNot (e i)

/-- Length of `notLayer e` is `k`. -/
@[simp] theorem length_notLayer {k n : ℕ} (e : Fin k ↪ Fin n) : (notLayer e).length = k := by
  simp [notLayer]

/-- Every gate in `notLayer e` is in `ElementaryGateSet`. -/
theorem isOver_notLayer {k n : ℕ} (e : Fin k ↪ Fin n) :
    (notLayer e).IsOver ElementaryGateSet := by
  intro g hg
  simp only [notLayer, List.mem_map] at hg
  obtain ⟨i, _, rfl⟩ := hg
  exact IsElementaryGate.not

/-- Exact ket action of `notLayer e`: flips every bit on `e` and leaves all other bits unchanged. -/
theorem eval_notLayer_ket {k n : ℕ} (e : Fin k ↪ Fin n) (x : Fin n → Bool) :
    Circuit.eval (notLayer e) (ket x) = ket (glue e (fun i ↦ !x (e i)) x) := by
  induction k generalizing x with
  | zero =>
    simp only [notLayer, List.finRange_zero, List.map_nil, Circuit.eval_nil]
    have h0 : glue e (fun i ↦ !x (e i)) x = x := by
      ext j
      exact glue_of_not e _ x fun i ↦ Fin.elim0 i
    rw [h0]
  | succ k ih =>
    let e0 : Fin k ↪ Fin n := (Fin.castSuccEmb).trans e
    have hsplit : notLayer e = notLayer e0 ++ [placeNot (e (Fin.last k))] := by
      simp only [notLayer, List.finRange_succ_last, List.map_append, List.map_map,
        List.map_singleton]
      rfl
    rw [hsplit, Circuit.eval_append, ih e0 x, Circuit.eval_cons, Circuit.eval_nil,
      eval_placeNot_ket]
    congr 1
    ext j
    have hlast_not (i : Fin k) : e0 i ≠ e (Fin.last k) := fun h ↦
      Fin.castSucc_ne_last i (e.injective h)
    by_cases hjl : j = e (Fin.last k)
    · subst hjl
      rw [Function.update_self, glue_of_not e0 _ x hlast_not, glue_apply_emb]
    · rw [Function.update_of_ne hjl]
      by_cases hj0 : ∃ i : Fin k, e0 i = j
      · obtain ⟨i, rfl⟩ := hj0
        change glue e0 (fun i ↦ !x (e0 i)) x (e0 i) =
          glue e (fun i ↦ !x (e i)) x (e i.castSucc)
        rw [glue_apply_emb e0, glue_apply_emb e]
        rfl
      · rw [glue_of_not e0 _ x (forall_not_of_not_exists hj0)]
        symm
        refine glue_of_not e _ x fun i ↦ ?_
        refine Fin.lastCases (fun hi ↦ hjl hi.symm) (fun i' hi ↦ hj0 ⟨i', hi⟩) i

/-- CNOT copy layer XORing wires `src` into disjoint wires `dst`. -/
noncomputable def cnotCopy {k n : ℕ} (src dst : Fin k ↪ Fin n)
    (hdisj : ∀ i j, src i ≠ dst j) : Circuit n :=
  (List.finRange k).map fun i ↦ placeCnot (hdisj i i)

/-- Length of `cnotCopy` is `k`. -/
@[simp] theorem length_cnotCopy {k n : ℕ} (src dst : Fin k ↪ Fin n)
    (hdisj : ∀ i j, src i ≠ dst j) : (cnotCopy src dst hdisj).length = k := by
  simp [cnotCopy]

/-- Every gate in `cnotCopy` is in `ElementaryGateSet`. -/
theorem isOver_cnotCopy {k n : ℕ} (src dst : Fin k ↪ Fin n)
    (hdisj : ∀ i j, src i ≠ dst j) : (cnotCopy src dst hdisj).IsOver ElementaryGateSet := by
  intro g hg
  simp only [cnotCopy, List.mem_map] at hg
  obtain ⟨i, _, rfl⟩ := hg
  exact IsElementaryGate.cnot

/-- Exact ket action of `cnotCopy`: XORs `x (src i)` into `dst i` for each `i`. -/
theorem eval_cnotCopy_ket {k n : ℕ} (src dst : Fin k ↪ Fin n)
    (hdisj : ∀ i j, src i ≠ dst j) (x : Fin n → Bool) :
    Circuit.eval (cnotCopy src dst hdisj) (ket x) =
      ket (glue dst (fun i ↦ x (dst i) ^^ x (src i)) x) := by
  induction k generalizing x with
  | zero =>
    simp only [cnotCopy, List.finRange_zero, List.map_nil, Circuit.eval_nil]
    have h0 : glue dst (fun i ↦ x (dst i) ^^ x (src i)) x = x := by
      ext j
      exact glue_of_not dst _ x fun i ↦ Fin.elim0 i
    rw [h0]
  | succ k ih =>
    let src0 : Fin k ↪ Fin n := (Fin.castSuccEmb).trans src
    let dst0 : Fin k ↪ Fin n := (Fin.castSuccEmb).trans dst
    have hdisj0 : ∀ i j, src0 i ≠ dst0 j := fun i j ↦ hdisj i.castSucc j.castSucc
    have hsplit : cnotCopy src dst hdisj =
        cnotCopy src0 dst0 hdisj0 ++ [placeCnot (hdisj (Fin.last k) (Fin.last k))] := by
      simp only [cnotCopy, List.finRange_succ_last, List.map_append, List.map_map,
        List.map_singleton]
      rfl
    rw [hsplit, Circuit.eval_append, ih src0 dst0 hdisj0 x, Circuit.eval_cons, Circuit.eval_nil,
      eval_placeCnot_ket]
    congr 1
    ext j
    have hdl_not (i : Fin k) : dst0 i ≠ dst (Fin.last k) := fun h ↦
      Fin.castSucc_ne_last i (dst.injective h)
    have hsl_not (i : Fin k) : dst0 i ≠ src (Fin.last k) := fun h ↦
      hdisj (Fin.last k) i.castSucc h.symm
    by_cases hjl : j = dst (Fin.last k)
    · subst hjl
      rw [Function.update_self, glue_of_not dst0 _ x hdl_not, glue_of_not dst0 _ x hsl_not,
        glue_apply_emb]
    · rw [Function.update_of_ne hjl]
      by_cases hj0 : ∃ i : Fin k, dst0 i = j
      · obtain ⟨i, rfl⟩ := hj0
        change glue dst0 (fun i ↦ x (dst0 i) ^^ x (src0 i)) x (dst0 i) =
          glue dst (fun i ↦ x (dst i) ^^ x (src i)) x (dst i.castSucc)
        rw [glue_apply_emb dst0, glue_apply_emb dst]
        rfl
      · rw [glue_of_not dst0 _ x (forall_not_of_not_exists hj0)]
        symm
        refine glue_of_not dst _ x fun i ↦ ?_
        refine Fin.lastCases (fun hi ↦ hjl hi.symm) (fun i' hi ↦ hj0 ⟨i', hi⟩) i

/-! ### Multi-controlled `X` (`mcxCircuit`) and `Z` (`mczCircuit`) -/

/-- Forward Toffoli prefix-AND ladder computing `∧_{j ≤ i} c_j` onto clean ancillas `anc i`. -/
private noncomputable def andLadder {d n : ℕ} (ctrls anc : Fin (d + 1) ↪ Fin n)
    (hca : ∀ i j, ctrls i ≠ anc j) : Circuit n :=
  placeCnot (hca 0 0) ::
    (List.finRange d).map fun i ↦
      placeToffoli
        (fun h ↦ hca i.succ i.castSucc h.symm)
        (fun h ↦ absurd (anc.injective h) (Fin.castSucc_lt_succ (i := i)).ne)
        (hca i.succ i.succ)

private theorem length_andLadder {d n : ℕ} (ctrls anc : Fin (d + 1) ↪ Fin n)
    (hca : ∀ i j, ctrls i ≠ anc j) : (andLadder ctrls anc hca).length = d + 1 := by
  simp [andLadder]

private theorem isOver_andLadder {d n : ℕ} (ctrls anc : Fin (d + 1) ↪ Fin n)
    (hca : ∀ i j, ctrls i ≠ anc j) : (andLadder ctrls anc hca).IsOver ElementaryGateSet := by
  intro g hg
  simp only [andLadder, List.mem_cons, List.mem_map] at hg
  rcases hg with rfl | ⟨i, _, rfl⟩
  · exact IsElementaryGate.cnot
  · exact IsElementaryGate.toffoli

private def prefixAnd {d : ℕ} (b : Fin d → Bool) (i : Fin d) : Bool :=
  decide (∀ j : Fin d, j ≤ i → b j = true)

private theorem prefixAnd_eq_decide {d : ℕ} (b : Fin d → Bool) (i : Fin d) :
    prefixAnd b i = decide (∀ j : Fin d, j ≤ i → b j = true) :=
  rfl

private theorem prefixAnd_zero {d : ℕ} (b : Fin (d + 1) → Bool) :
    prefixAnd b 0 = b 0 := by
  rw [prefixAnd_eq_decide]
  cases hb : b 0
  · simp [hb]
  · simp only [decide_eq_true_eq]
    intro j hj
    have hj0 : j = 0 := Fin.le_zero_iff.mp hj
    rwa [hj0]

private theorem prefixAnd_succ {d : ℕ} (b : Fin (d + 1) → Bool) (i : Fin d) :
    prefixAnd b i.succ = (prefixAnd b i.castSucc && b i.succ) := by
  rw [prefixAnd_eq_decide, prefixAnd_eq_decide]
  by_cases h : ∀ j : Fin (d + 1), j ≤ i.succ → b j = true
  · rw [decide_eq_true h]
    have h1 : ∀ j : Fin (d + 1), j ≤ i.castSucc → b j = true := fun j hj ↦
      h j (hj.trans (Fin.castSucc_lt_succ (i := i)).le)
    rw [decide_eq_true h1, h i.succ le_rfl]
    rfl
  · rw [decide_eq_false h]
    by_cases h1 : ∀ j : Fin (d + 1), j ≤ i.castSucc → b j = true
    · rw [decide_eq_true h1]
      have h2 : b i.succ = false := by
        cases hb : b i.succ
        · rfl
        · exfalso; apply h; intro j hj
          rcases hj.lt_or_eq with hlt | rfl
          · exact h1 j (Fin.le_castSucc_iff.mpr hlt)
          · exact hb
      simp [h2]
    · rw [decide_eq_false h1]; rfl

private theorem eval_andLadder_ket {d n : ℕ} (ctrls anc : Fin (d + 1) ↪ Fin n)
    (hca : ∀ i j, ctrls i ≠ anc j) {x : Fin n → Bool} (hanc : ∀ i, x (anc i) = false) :
    Circuit.eval (andLadder ctrls anc hca) (ket x) =
      ket (glue anc (prefixAnd (x ∘ ctrls)) x) := by
  induction d with
  | zero =>
    simp only [andLadder, List.finRange_zero, List.map_nil, Circuit.eval_cons, Circuit.eval_nil,
      eval_placeCnot_ket, hanc 0, Bool.false_xor]
    congr 1
    ext j
    by_cases hj : j = anc 0
    · subst hj
      rw [Function.update_self, glue_apply_emb, prefixAnd_zero]
      rfl
    · rw [Function.update_of_ne hj]
      symm
      refine glue_of_not anc _ x fun i hi ↦ hj (by rw [← hi, Fin.eq_zero i])
  | succ d ih =>
    let ctrls0 : Fin (d + 1) ↪ Fin n := (Fin.castSuccEmb).trans ctrls
    let anc0 : Fin (d + 1) ↪ Fin n := (Fin.castSuccEmb).trans anc
    have hca0 : ∀ i j, ctrls0 i ≠ anc0 j := fun i j ↦ hca i.castSucc j.castSucc
    have hsplit : andLadder ctrls anc hca =
        andLadder ctrls0 anc0 hca0 ++
          [placeToffoli
            (fun h ↦ hca (Fin.last (d + 1)) (Fin.last d).castSucc h.symm)
            (fun h ↦ absurd (anc.injective h) (Fin.castSucc_lt_succ (i := Fin.last d)).ne)
            (hca (Fin.last (d + 1)) (Fin.last (d + 1)))] := by
      simp only [andLadder, List.finRange_succ_last, List.map_append, List.map_map,
        List.map_singleton, List.cons_append]
      rfl
    rw [hsplit, Circuit.eval_append, ih ctrls0 anc0 hca0 (fun i ↦ hanc i.castSucc),
      Circuit.eval_cons, Circuit.eval_nil, eval_placeToffoli_ket]
    simp only [Fin.succ_last]
    congr 1
    ext j
    have hnot_last (i : Fin (d + 1)) : anc0 i ≠ anc (Fin.last (d + 1)) := fun h ↦
      Fin.castSucc_ne_last i (anc.injective h)
    have hnot_clast (i : Fin (d + 1)) : anc0 i ≠ ctrls (Fin.last (d + 1)) := fun h ↦
      hca (Fin.last (d + 1)) i.castSucc h.symm
    have hpref_cast (i : Fin (d + 1)) :
        prefixAnd (x ∘ ctrls0) i = prefixAnd (x ∘ ctrls) i.castSucc := by
      rw [prefixAnd_eq_decide, prefixAnd_eq_decide]
      refine decide_eq_decide.mpr ⟨fun h k hk ↦ ?_, fun h k hk ↦ h k.castSucc (by simpa using hk)⟩
      have hkl : (k : ℕ) < d + 1 := by
        have := Fin.le_def.mp hk
        simp only [Fin.val_castSucc] at this
        omega
      have hk' : k = (⟨k.val, hkl⟩ : Fin (d + 1)).castSucc := by ext; rfl
      rw [hk']
      exact h ⟨k.val, hkl⟩ (by simpa [Fin.le_def] using hk)
    by_cases hjl : j = anc (Fin.last (d + 1))
    · subst hjl
      rw [Function.update_self, glue_of_not anc0 _ x hnot_last, hanc (Fin.last (d + 1)),
        Bool.false_xor, glue_of_not anc0 _ x hnot_clast]
      change (glue anc0 (prefixAnd (x ∘ ctrls0)) x (anc0 (Fin.last d)) &&
          x (ctrls (Fin.last (d + 1)))) =
        glue anc (prefixAnd (x ∘ ctrls)) x (anc (Fin.last (d + 1)))
      rw [glue_apply_emb anc0, glue_apply_emb anc, hpref_cast]
      have hsucc := prefixAnd_succ (x ∘ ctrls) (Fin.last d)
      simpa [Fin.succ_last] using hsucc.symm
    · rw [Function.update_of_ne hjl]
      by_cases hj0 : ∃ i : Fin (d + 1), anc0 i = j
      · obtain ⟨i, rfl⟩ := hj0
        change glue anc0 (prefixAnd (x ∘ ctrls0)) x (anc0 i) =
          glue anc (prefixAnd (x ∘ ctrls)) x (anc i.castSucc)
        rw [glue_apply_emb anc0, glue_apply_emb anc, hpref_cast]
      · rw [glue_of_not anc0 _ x (forall_not_of_not_exists hj0)]
        symm
        refine glue_of_not anc _ x fun i ↦ ?_
        refine Fin.lastCases (fun hi ↦ hjl hi.symm) (fun i' hi ↦ hj0 ⟨i', hi⟩) i

/-- Clean-ancilla multi-controlled NOT circuit on `d` controls `ctrls`, target `tgt`, and `d`
clean ancillas `anc`, using at most `2 * d + 1` elementary gates. -/
noncomputable def mcxCircuit {d n : ℕ} (ctrls : Fin d ↪ Fin n) (tgt : Fin n)
    (anc : Fin d ↪ Fin n) (hct : ∀ i, ctrls i ≠ tgt) (hat : ∀ i, anc i ≠ tgt)
    (hca : ∀ i j, ctrls i ≠ anc j) : Circuit n :=
  match d with
  | 0 => [placeNot tgt]
  | k + 1 =>
    andLadder ctrls anc hca ++
      [placeCnot (hat (Fin.last k))] ++
      circuitInv (andLadder ctrls anc hca)

/-- Length of `mcxCircuit` is `2 * d + 1`. -/
theorem length_mcxCircuit {d n : ℕ} (ctrls : Fin d ↪ Fin n) (tgt : Fin n)
    (anc : Fin d ↪ Fin n) (hct : ∀ i, ctrls i ≠ tgt) (hat : ∀ i, anc i ≠ tgt)
    (hca : ∀ i j, ctrls i ≠ anc j) :
    (mcxCircuit ctrls tgt anc hct hat hca).length = 2 * d + 1 := by
  cases d with
  | zero => simp [mcxCircuit]
  | succ k =>
    simp only [mcxCircuit, List.length_append, List.length_singleton, length_circuitInv,
      length_andLadder]
    omega

/-- Every gate in `mcxCircuit` belongs to `ElementaryGateSet`. -/
theorem isOver_mcxCircuit {d n : ℕ} (ctrls : Fin d ↪ Fin n) (tgt : Fin n)
    (anc : Fin d ↪ Fin n) (hct : ∀ i, ctrls i ≠ tgt) (hat : ∀ i, anc i ≠ tgt)
    (hca : ∀ i j, ctrls i ≠ anc j) :
    (mcxCircuit ctrls tgt anc hct hat hca).IsOver ElementaryGateSet := by
  cases d with
  | zero =>
    intro g hg; simp only [mcxCircuit, List.mem_singleton] at hg; rw [hg]
    exact IsElementaryGate.not
  | succ k =>
    rw [mcxCircuit, isOver_append, isOver_append]
    refine ⟨⟨isOver_andLadder ctrls anc hca, ?_⟩,
      isOver_circuitInv mem_elementaryGateSet_inv (isOver_andLadder ctrls anc hca)⟩
    intro g hg; simp only [List.mem_singleton] at hg; rw [hg]
    exact IsElementaryGate.cnot

/-- Exact ket action of `mcxCircuit`: flips `tgt` iff all controls are `true`, leaving clean
ancillas at `false`. -/
theorem eval_mcxCircuit_ket {d n : ℕ} (ctrls : Fin d ↪ Fin n) (tgt : Fin n)
    (anc : Fin d ↪ Fin n) (hct : ∀ i, ctrls i ≠ tgt) (hat : ∀ i, anc i ≠ tgt)
    (hca : ∀ i j, ctrls i ≠ anc j) {x : Fin n → Bool} (hanc : ∀ i, x (anc i) = false) :
    Circuit.eval (mcxCircuit ctrls tgt anc hct hat hca) (ket x) =
      ket (Function.update x tgt (x tgt ^^ decide (∀ i, x (ctrls i) = true))) := by
  cases d with
  | zero =>
    simp [mcxCircuit, eval_placeNot_ket]
  | succ k =>
    simp only [mcxCircuit, Circuit.eval_append, eval_andLadder_ket ctrls anc hca hanc,
      Circuit.eval_cons, Circuit.eval_nil, eval_placeCnot_ket]
    have hgt : glue anc (prefixAnd (x ∘ ctrls)) x tgt = x tgt :=
      glue_of_not anc _ x hat
    have hgl : glue anc (prefixAnd (x ∘ ctrls)) x (anc (Fin.last k)) =
        decide (∀ i, x (ctrls i) = true) := by
      rw [glue_apply_emb, prefixAnd_eq_decide]
      exact decide_eq_decide.mpr ⟨fun h i ↦ h i (Fin.le_last i), fun h i _ ↦ h i⟩
    let x' := Function.update x tgt (x tgt ^^ decide (∀ i, x (ctrls i) = true))
    have hanc' : ∀ i, x' (anc i) = false := fun i ↦ by
      simp [x', Function.update_of_ne (hat i), hanc i]
    have hctrl' : x' ∘ ctrls = x ∘ ctrls := funext fun i ↦ by
      simp [x', Function.update_of_ne (hct i)]
    have hglue_eq :
        Function.update (glue anc (prefixAnd (x ∘ ctrls)) x) tgt
            (glue anc (prefixAnd (x ∘ ctrls)) x tgt ^^
              glue anc (prefixAnd (x ∘ ctrls)) x (anc (Fin.last k))) =
          glue anc (prefixAnd (x' ∘ ctrls)) x' := by
      rw [hgt, hgl, hctrl']
      ext j
      by_cases hjt : j = tgt
      · subst hjt
        rw [Function.update_self, glue_of_not anc _ x' hat]
        simp [x']
      · rw [Function.update_of_ne hjt]
        by_cases hja : ∃ i, anc i = j
        · obtain ⟨i, rfl⟩ := hja
          rw [glue_apply_emb, glue_apply_emb]
        · rw [glue_of_not anc _ x (forall_not_of_not_exists hja),
            glue_of_not anc _ x' (forall_not_of_not_exists hja)]
          simp [x', Function.update_of_ne hjt]
    rw [hglue_eq, ← eval_andLadder_ket ctrls anc hca hanc', eval_circuitInv,
      LinearIsometryEquiv.symm_apply_apply]

/-- Clean-ancilla multi-controlled Z circuit on `d` controls `ctrls`, target `tgt`, and `d`
clean ancillas `anc`, using `2 * d + 1` elementary gates. -/
noncomputable def mczCircuit {d n : ℕ} (ctrls : Fin d ↪ Fin n) (tgt : Fin n)
    (anc : Fin d ↪ Fin n) (hct : ∀ i, ctrls i ≠ tgt) (hat : ∀ i, anc i ≠ tgt)
    (hca : ∀ i j, ctrls i ≠ anc j) : Circuit n :=
  match d with
  | 0 => [placeZ tgt]
  | k + 1 =>
    andLadder ctrls anc hca ++
      [placeCtrlZ (hat (Fin.last k))] ++
      circuitInv (andLadder ctrls anc hca)

/-- Length of `mczCircuit` is `2 * d + 1`. -/
theorem length_mczCircuit {d n : ℕ} (ctrls : Fin d ↪ Fin n) (tgt : Fin n)
    (anc : Fin d ↪ Fin n) (hct : ∀ i, ctrls i ≠ tgt) (hat : ∀ i, anc i ≠ tgt)
    (hca : ∀ i j, ctrls i ≠ anc j) :
    (mczCircuit ctrls tgt anc hct hat hca).length = 2 * d + 1 := by
  cases d with
  | zero => simp [mczCircuit]
  | succ k =>
    simp only [mczCircuit, List.length_append, List.length_singleton, length_circuitInv,
      length_andLadder]
    omega

/-- Every gate in `mczCircuit` belongs to `ElementaryGateSet`. -/
theorem isOver_mczCircuit {d n : ℕ} (ctrls : Fin d ↪ Fin n) (tgt : Fin n)
    (anc : Fin d ↪ Fin n) (hct : ∀ i, ctrls i ≠ tgt) (hat : ∀ i, anc i ≠ tgt)
    (hca : ∀ i j, ctrls i ≠ anc j) :
    (mczCircuit ctrls tgt anc hct hat hca).IsOver ElementaryGateSet := by
  cases d with
  | zero =>
    intro g hg; simp only [mczCircuit, List.mem_singleton] at hg; rw [hg]
    exact IsElementaryGate.pauliZ
  | succ k =>
    rw [mczCircuit, isOver_append, isOver_append]
    refine ⟨⟨isOver_andLadder ctrls anc hca, ?_⟩,
      isOver_circuitInv mem_elementaryGateSet_inv (isOver_andLadder ctrls anc hca)⟩
    intro g hg; simp only [List.mem_singleton] at hg; rw [hg]
    exact IsElementaryGate.ctrlZ

/-- Exact ket action of `mczCircuit`: applies phase `-1` iff `tgt` and all controls are `true`. -/
theorem eval_mczCircuit_ket {d n : ℕ} (ctrls : Fin d ↪ Fin n) (tgt : Fin n)
    (anc : Fin d ↪ Fin n) (hct : ∀ i, ctrls i ≠ tgt) (hat : ∀ i, anc i ≠ tgt)
    (hca : ∀ i j, ctrls i ≠ anc j) {x : Fin n → Bool} (hanc : ∀ i, x (anc i) = false) :
    Circuit.eval (mczCircuit ctrls tgt anc hct hat hca) (ket x) =
      (if x tgt && decide (∀ i, x (ctrls i) = true) then (-1 : ℂ) else 1) • ket x := by
  cases d with
  | zero =>
    simp [mczCircuit, eval_placeZ_ket]
  | succ k =>
    simp only [mczCircuit, Circuit.eval_append, eval_andLadder_ket ctrls anc hca hanc,
      Circuit.eval_cons, Circuit.eval_nil, eval_placeCtrlZ_ket, map_smul]
    have hgt : glue anc (prefixAnd (x ∘ ctrls)) x tgt = x tgt :=
      glue_of_not anc _ x hat
    have hgl : glue anc (prefixAnd (x ∘ ctrls)) x (anc (Fin.last k)) =
        decide (∀ i, x (ctrls i) = true) := by
      rw [glue_apply_emb, prefixAnd_eq_decide]
      exact decide_eq_decide.mpr ⟨fun h i ↦ h i (Fin.le_last i), fun h i _ ↦ h i⟩
    rw [hgt, hgl, Bool.and_comm, ← eval_andLadder_ket ctrls anc hca hanc, eval_circuitInv,
      LinearIsometryEquiv.symm_apply_apply]

/-! ### Controlled reflection `ctrl-(-S_0)` on a register -/

/-- Controlled reflection `ctrl-(-S_0)` on wires `reg : Fin m ↪ Fin n` controlled by `ctrl`,
using `m` clean zero ancillas `anc`. Size is `4 * m + 2`. -/
noncomputable def ctrlReflectZero {m n : ℕ} (ctrl : Fin n) (reg anc : Fin m ↪ Fin n)
    (hrc : ∀ i, reg i ≠ ctrl) (hac : ∀ i, anc i ≠ ctrl)
    (hra : ∀ i j, reg i ≠ anc j) : Circuit n :=
  [placeZ ctrl] ++
    notLayer reg ++
    mczCircuit reg ctrl anc hrc hac hra ++
    notLayer reg

/-- Length of `ctrlReflectZero` is `4 * m + 2`. -/
theorem length_ctrlReflectZero {m n : ℕ} (ctrl : Fin n) (reg anc : Fin m ↪ Fin n)
    (hrc : ∀ i, reg i ≠ ctrl) (hac : ∀ i, anc i ≠ ctrl)
    (hra : ∀ i j, reg i ≠ anc j) :
    (ctrlReflectZero ctrl reg anc hrc hac hra).length = 4 * m + 2 := by
  simp only [ctrlReflectZero, List.length_append, List.length_singleton, length_notLayer,
    length_mczCircuit]
  omega

/-- Every gate in `ctrlReflectZero` belongs to `ElementaryGateSet`. -/
theorem isOver_ctrlReflectZero {m n : ℕ} (ctrl : Fin n) (reg anc : Fin m ↪ Fin n)
    (hrc : ∀ i, reg i ≠ ctrl) (hac : ∀ i, anc i ≠ ctrl)
    (hra : ∀ i j, reg i ≠ anc j) :
    (ctrlReflectZero ctrl reg anc hrc hac hra).IsOver ElementaryGateSet := by
  rw [ctrlReflectZero, isOver_append, isOver_append, isOver_append]
  refine ⟨⟨⟨?_, isOver_notLayer reg⟩, isOver_mczCircuit reg ctrl anc hrc hac hra⟩,
    isOver_notLayer reg⟩
  intro g hg; simp only [List.mem_singleton] at hg; rw [hg]
  exact IsElementaryGate.pauliZ

/-- Exact ket action of `ctrlReflectZero`: multiplies by `-1` iff `x ctrl = true` and
`∃ i, x (reg i) = true` (i.e., `ctrl-(-S_0) = ctrl-(2|0^m⟩⟨0^m| - I)`). -/
theorem eval_ctrlReflectZero_ket {m n : ℕ} (ctrl : Fin n) (reg anc : Fin m ↪ Fin n)
    (hrc : ∀ i, reg i ≠ ctrl) (hac : ∀ i, anc i ≠ ctrl)
    (hra : ∀ i j, reg i ≠ anc j) {x : Fin n → Bool} (hanc : ∀ i, x (anc i) = false) :
    Circuit.eval (ctrlReflectZero ctrl reg anc hrc hac hra) (ket x) =
      (if x ctrl = true ∧ ¬(∀ i, x (reg i) = false) then (-1 : ℂ) else 1) • ket x := by
  have hanc_flip : ∀ i, glue reg (fun i ↦ !x (reg i)) x (anc i) = false := fun i ↦ by
    rw [glue_of_not reg _ x (fun j ↦ hra j i), hanc i]
  have hctrl_flip : glue reg (fun i ↦ !x (reg i)) x ctrl = x ctrl :=
    glue_of_not reg _ x hrc
  have hdbl : glue reg (fun i ↦ !(glue reg (fun i ↦ !x (reg i)) x (reg i)))
      (glue reg (fun i ↦ !x (reg i)) x) = x := by
    ext j
    by_cases hj : ∃ i, reg i = j
    · obtain ⟨i, rfl⟩ := hj
      simp [glue_apply_emb]
    · rw [glue_of_not reg _ _ (forall_not_of_not_exists hj),
        glue_of_not reg _ _ (forall_not_of_not_exists hj)]
  simp only [ctrlReflectZero, Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil,
    eval_placeZ_ket, map_smul, eval_notLayer_ket,
    eval_mczCircuit_ket reg ctrl anc hrc hac hra hanc_flip, hctrl_flip, hdbl, smul_smul]
  congr 1
  cases hc : x ctrl
  · simp
  · by_cases hall : ∀ i, x (reg i) = false <;> simp [hall, glue_apply_emb]

end Papers.arxiv_2510_02399
