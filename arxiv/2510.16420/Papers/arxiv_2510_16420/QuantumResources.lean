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

public import CslibFrontier.Computability.Circuit.Quantum.Parallel
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quantum Circuits, Exact Equivalence, and Resource Predicates

This module formalizes the quantum-circuit definitions and resource notions from Section 2
(`sections_definitions.tex`) of Kjelstrøm, Pavlogiannis, and van de Pol, built directly on
`Cslib.Quantum` (`Qubits`, `Gate`, `PlacedGate`, `Circuit`, `Gate.hadamard`, `Gate.cnot`,
`Gate.toffoli`, `Gate.phaseT`):

* Exact circuit equivalence up to global phase (`CircuitEquiv`, `IsIdentityCircuit`).
* The $k$-controlled gate $\Lambda^k G$ (`multiControlled`).
* The Phase gate `phaseS`, the Clifford gate set (`cliffordGateSet`), `cliffordTGateSet`,
  and `htofGateSet`.
* Superposition states and superposition-generating gates/circuits (`IsSuperpositionState`,
  `GeneratesSuperposition`), together with the soundness theorem that circuits without
  superposition gates cannot generate superposition.
* Product states and entanglement-generating gates/circuits (`IsProductState`,
  `GeneratesEntanglement`), together with the soundness theorem that circuits without
  entanglement gates cannot generate entanglement.
* Affine support and non-affine measurement correlation (`IsAffineSupport`,
  `HasNonAffineCorrelation`, `GeneratesNonAffineCorrelation`), showing that non-affine
  correlation implies entanglement.
* Gate-resource count (`resourceCount`) and gate-resource depth (`resourceDepth`) for arbitrary
  gate predicates, and the four paper resource classes (non-identity, non-Clifford,
  superposition, entanglement).
-/

public section

namespace Papers.arxiv_2510_16420

open Cslib.Quantum Finset Matrix
open scoped BigOperators

variable {n k m : ℕ}

/-! ### Exact equivalence up to global phase -/

/-- Two `n`-qubit quantum circuits are equivalent up to a global phase `e^{i θ}`
(`sections_definitions.tex:29`). -/
@[expose] def CircuitEquiv (C C' : Circuit n) : Prop :=
  ∃ θ : ℝ, ∀ x : Fin n → Bool, C.run x = Complex.exp (Complex.I * θ) • C'.run x

/-- A circuit is equivalent to the identity circuit `[]` up to global phase. -/
@[expose] def IsIdentityCircuit (C : Circuit n) : Prop :=
  CircuitEquiv C []

theorem CircuitEquiv.refl (C : Circuit n) : CircuitEquiv C C :=
  ⟨0, fun x => by simp⟩

theorem CircuitEquiv.symm {C C' : Circuit n} (h : CircuitEquiv C C') : CircuitEquiv C' C := by
  obtain ⟨θ, hθ⟩ := h
  refine ⟨-θ, fun x => ?_⟩
  rw [hθ x, smul_smul, ← Complex.exp_add]
  have h0 : Complex.I * ((-θ : ℝ) : ℂ) + Complex.I * (θ : ℂ) = 0 := by push_cast; ring
  rw [h0, Complex.exp_zero, one_smul]

theorem CircuitEquiv.trans {C₁ C₂ C₃ : Circuit n}
    (h₁ : CircuitEquiv C₁ C₂) (h₂ : CircuitEquiv C₂ C₃) : CircuitEquiv C₁ C₃ := by
  obtain ⟨θ₁, hθ₁⟩ := h₁
  obtain ⟨θ₂, hθ₂⟩ := h₂
  refine ⟨θ₁ + θ₂, fun x => ?_⟩
  rw [hθ₁ x, hθ₂ x, smul_smul, ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem circuitEquiv_iff_matrix {C C' : Circuit n} :
    CircuitEquiv C C' ↔
      ∃ θ : ℝ, C.matrix.1 = Complex.exp (Complex.I * θ) • C'.matrix.1 := by
  constructor
  · rintro ⟨θ, hθ⟩
    refine ⟨θ, ?_⟩
    ext y x
    have hx := congrArg (fun v : Qubits n => v.ofLp y) (hθ x)
    simpa [Circuit.run, Circuit.eval_ket_apply] using hx
  · rintro ⟨θ, hθ⟩
    refine ⟨θ, fun x => ?_⟩
    ext y
    have hxy := congrFun (congrFun hθ y) x
    simpa [Circuit.run, Circuit.eval_ket_apply] using hxy

theorem CircuitEquiv.eval {C C' : Circuit n} (h : CircuitEquiv C C') :
    ∃ θ : ℝ, ∀ ψ : Qubits n, C.eval ψ = Complex.exp (Complex.I * θ) • C'.eval ψ := by
  obtain ⟨θ, hθ⟩ := circuitEquiv_iff_matrix.mp h
  refine ⟨θ, fun ψ => ?_⟩
  ext y
  simp only [Circuit.eval, unitaryEquiv_apply, hθ, Matrix.smul_mulVec, WithLp.ofLp_smul,
    Pi.smul_apply]

theorem CircuitEquiv.of_matrix_eq {C C' : Circuit n} (h : C.matrix = C'.matrix) :
    CircuitEquiv C C' :=
  circuitEquiv_iff_matrix.mpr ⟨0, by simp [h]⟩

theorem CircuitEquiv.append {C₁ C₂ D₁ D₂ : Circuit n}
    (h₁ : CircuitEquiv C₁ D₁) (h₂ : CircuitEquiv C₂ D₂) :
    CircuitEquiv (C₁ ++ C₂) (D₁ ++ D₂) := by
  obtain ⟨θ₁, hθ₁⟩ := circuitEquiv_iff_matrix.mp h₁
  obtain ⟨θ₂, hθ₂⟩ := circuitEquiv_iff_matrix.mp h₂
  rw [circuitEquiv_iff_matrix]
  refine ⟨θ₂ + θ₁, ?_⟩
  simp only [Circuit.matrix_append, Submonoid.coe_mul, hθ₁, hθ₂, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem CircuitEquiv.mapWires (e : Fin m ↪ Fin n) {C C' : Circuit m} (h : CircuitEquiv C C') :
    CircuitEquiv (C.mapWires e) (C'.mapWires e) := by
  obtain ⟨θ, hθ⟩ := circuitEquiv_iff_matrix.mp h
  rw [circuitEquiv_iff_matrix]
  refine ⟨θ, ?_⟩
  ext y x
  simp only [Circuit.matrix_mapWires, Matrix.smul_apply]
  split_ifs
  · exact congrFun (congrFun hθ (y ∘ e)) (x ∘ e)
  · simp

theorem isIdentityCircuit_nil : IsIdentityCircuit ([] : Circuit n) :=
  CircuitEquiv.refl []

theorem isIdentityCircuit_iff_matrix {C : Circuit n} :
    IsIdentityCircuit C ↔
      ∃ θ : ℝ, C.matrix.1 =
        Complex.exp (Complex.I * θ) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
  simpa [IsIdentityCircuit] using (circuitEquiv_iff_matrix (C := C) (C' := []))

/-! ### The `k`-controlled gate `Λ^k G` -/

/-- Splitting `Fin (k + m) → Bool` into the `k` control bits and `m` target bits. -/
@[expose] def ctrlSplitEquiv (k m : ℕ) :
    (Fin (k + m) → Bool) ≃ (Fin k → Bool) × (Fin m → Bool) where
  toFun x := (fun i => x (Fin.castAdd m i), fun j => x (Fin.natAdd k j))
  invFun p := Fin.append p.1 p.2
  left_inv x := by
    funext i
    exact Fin.addCases (fun a => by simp) (fun b => by simp) i
  right_inv p := by
    ext i <;> simp

/-- The `k`-controlled version `Λ^k G` of an `m`-qubit gate `G`, applying `G` iff all `k` control
bits are `1` (`sections_definitions.tex:30`). -/
@[expose] noncomputable def multiControlled (k : ℕ) (G : Gate m) : Gate (k + m) :=
  ⟨Matrix.of fun y x =>
      if (fun i : Fin k => y (Fin.castAdd m i)) = (fun i : Fin k => x (Fin.castAdd m i)) then
        if ∀ i : Fin k, x (Fin.castAdd m i) = true then
          G.1 (fun j => y (Fin.natAdd k j)) (fun j => x (Fin.natAdd k j))
        else if (fun j : Fin m => y (Fin.natAdd k j)) = (fun j : Fin m => x (Fin.natAdd k j))
          then 1 else 0
      else 0, by
    rw [Matrix.mem_unitaryGroup_iff]
    have hG : G.1 * star G.1 = 1 := Matrix.mem_unitaryGroup_iff.mp G.2
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    let e := ctrlSplitEquiv k m
    let yc := (e y).1
    let yt := (e y).2
    let xc := (e x).1
    let xt := (e x).2
    have hyx : (y = x) ↔ (yc = xc ∧ yt = xt) := by
      rw [← e.injective.eq_iff, Prod.ext_iff]
    rw [if_congr hyx rfl rfl]
    let F : (Fin k → Bool) × (Fin m → Bool) → ℂ := fun p =>
      (if yc = p.1 then
        if ∀ i, p.1 i = true then G.1 yt p.2
        else if yt = p.2 then 1 else 0
      else 0) *
      star (if xc = p.1 then
        if ∀ i, p.1 i = true then G.1 xt p.2
        else if xt = p.2 then 1 else 0
      else 0)
    have hsum : (∑ z : Fin (k + m) → Bool, F (e z)) =
        ∑ c : Fin k → Bool, ∑ t : Fin m → Bool, F (c, t) :=
      (Fintype.sum_equiv e (fun z => F (e z)) F (fun _ => rfl)).trans (Fintype.sum_prod_type F)
    change (∑ z : Fin (k + m) → Bool, F (e z)) = _
    rw [hsum]
    dsimp only [F]
    by_cases hcx : yc = xc
    · rw [hcx]
      rw [Finset.sum_eq_single xc (fun c _ hc => by simp [Ne.symm hc]) (by simp)]
      simp only [↓reduceIte, true_and]
      by_cases hall : ∀ i, xc i = true
      · simp only [hall]
        have hEntry := congrFun (congrFun hG yt) xt
        simpa [Matrix.mul_apply, Matrix.one_apply] using hEntry
      · simp only [hall, ↓reduceIte]
        rw [Finset.sum_eq_single yt (fun t _ ht => by simp [Ne.symm ht]) (by simp)]
        by_cases htx : yt = xt
        · simp [htx]
        · simp [htx, Ne.symm htx]
    · simp only [hcx, false_and, ↓reduceIte]
      refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun t _ => ?_
      by_cases hyc : yc = c
      · have hxc : xc ≠ c := fun h => hcx (hyc.trans h.symm)
        simp [hxc]
      · simp [hyc]⟩

@[simp] theorem multiControlled_apply (k : ℕ) (G : Gate m) (y x : Fin (k + m) → Bool) :
    (multiControlled k G).1 y x =
      if (fun i : Fin k => y (Fin.castAdd m i)) = (fun i : Fin k => x (Fin.castAdd m i)) then
        if ∀ i : Fin k, x (Fin.castAdd m i) = true then
          G.1 (fun j => y (Fin.natAdd k j)) (fun j => x (Fin.natAdd k j))
        else if (fun j : Fin m => y (Fin.natAdd k j)) = (fun j : Fin m => x (Fin.natAdd k j))
          then 1 else 0
      else 0 :=
  rfl

/-! ### Phase gate `S`, Clifford gates, and standard gate sets -/

/-- The single-qubit Phase gate `S : |a⟩ ↦ i^a |a⟩` (`sections_definitions.tex:37`). -/
@[expose] noncomputable def phaseS : Gate 1 :=
  ⟨Matrix.of fun y x => if y 0 = x 0 then (if x 0 then Complex.I else 1) else 0, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.of_apply]
    let e : (Fin 1 → Bool) ≃ Bool := Equiv.funUnique (Fin 1) Bool
    have hsum : (∑ z : Fin 1 → Bool,
        (if y 0 = z 0 then (if z 0 then Complex.I else 1) else 0) *
          star (if x 0 = z 0 then (if z 0 then Complex.I else 1) else 0)) =
        ∑ b : Bool,
          (if y 0 = b then (if b then Complex.I else 1) else 0) *
            star (if x 0 = b then (if b then Complex.I else 1) else 0) :=
      Fintype.sum_equiv e _ _ fun _ => rfl
    rw [hsum, Fintype.sum_bool, if_congr (show (y = x) ↔ y 0 = x 0 from
      ⟨fun h => congrFun h 0, fun h => funext fun i => by rw [Fin.eq_zero i, h]⟩) rfl rfl]
    cases y 0 <;> cases x 0 <;> simp⟩

@[simp] theorem phaseS_apply (y x : Fin 1 → Bool) :
    phaseS.1 y x = if y 0 = x 0 then (if x 0 then Complex.I else 1) else 0 :=
  rfl

/-- The Clifford gate set `{S, H, CX}` (`sections_definitions.tex:35`). -/
@[expose] noncomputable def cliffordGateSet : Set (Σ k, Gate k) :=
  {⟨1, phaseS⟩, ⟨1, Gate.hadamard⟩, ⟨2, Gate.cnot⟩}

/-- The Clifford+T gate set `{S, H, CX, T}`. -/
@[expose] noncomputable def cliffordTGateSet : Set (Σ k, Gate k) :=
  {⟨1, phaseS⟩, ⟨1, Gate.hadamard⟩, ⟨2, Gate.cnot⟩, ⟨1, Gate.phaseT⟩}

/-- The `H + TOF` gate set `{H, TOF}`. -/
@[expose] noncomputable def htofGateSet : Set (Σ k, Gate k) :=
  {⟨1, Gate.hadamard⟩, ⟨3, Gate.toffoli⟩}

/-- A `k`-qubit gate is an identity gate if it equals the identity up to global phase. -/
@[expose] def IsIdentityGate (G : Gate k) : Prop :=
  ∃ θ : ℝ, G.1 = Complex.exp (Complex.I * θ) • (1 : Matrix (Fin k → Bool) (Fin k → Bool) ℂ)

/-- A `k`-qubit gate is a Clifford gate if it is equivalent (up to global phase) to some circuit
over `{S, H, CX}`. -/
@[expose] def IsCliffordGate (G : Gate k) : Prop :=
  ∃ C : Circuit k, C.IsOver cliffordGateSet ∧
    ∃ θ : ℝ, G.1 = Complex.exp (Complex.I * θ) • C.matrix.1

theorem isIdentityGate_zero (G : Gate 0) : IsIdentityGate G := by
  let x0 : Fin 0 → Bool := Fin.elim0
  let z : ℂ := G.1 x0 x0
  have hunit : z * star z = 1 := by
    have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp G.2) x0) x0
    simpa [z, Matrix.mul_apply, Matrix.one_apply, Unique.eq_default] using h
  have hnorm : ‖z‖ = 1 := by
    have hns : Complex.normSq z = 1 := by
      have : ((Complex.normSq z : ℝ) : ℂ) = 1 := by
        rw [Complex.star_def, Complex.mul_conj] at hunit
        exact hunit
      exact_mod_cast this
    rw [Complex.norm_def, hns, Real.sqrt_one]
  refine ⟨Complex.arg z, ?_⟩
  ext y x
  rw [Subsingleton.elim y x0, Subsingleton.elim x x0]
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  have hpol := Complex.norm_mul_exp_arg_mul_I z
  rw [hnorm, Complex.ofReal_one, one_mul, mul_comm] at hpol
  exact hpol.symm

theorem isCliffordGate_of_isIdentityGate {G : Gate k} (h : IsIdentityGate G) :
    IsCliffordGate G := by
  obtain ⟨θ, hθ⟩ := h
  exact ⟨[], fun _ hg => by simp at hg, θ, by simpa using hθ⟩

theorem isCliffordGate_zero (G : Gate 0) : IsCliffordGate G :=
  isCliffordGate_of_isIdentityGate (isIdentityGate_zero G)

theorem isIdentityCircuit_of_forall_isIdentityGate {C : Circuit n}
    (h : ∀ g ∈ C, IsIdentityGate g.gate) : IsIdentityCircuit C := by
  induction C with
  | nil => exact isIdentityCircuit_nil
  | cons g C ih =>
    have hC := ih (fun g' hg' => h g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨θ₁, hθ₁⟩ := h g (List.mem_cons_self ..)
    obtain ⟨θ₂, hθ₂⟩ := isIdentityCircuit_iff_matrix.mp hC
    rw [isIdentityCircuit_iff_matrix]
    refine ⟨θ₂ + θ₁, ?_⟩
    have hgmat : g.matrix.1 =
        Complex.exp (Complex.I * θ₁) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
      ext y x
      rw [PlacedGate.matrix_apply, Matrix.smul_apply, Matrix.one_apply]
      by_cases hyx : y = x
      · subst hyx
        simp [hθ₁]
      · simp only [hyx, ↓reduceIte, smul_zero]
        split_ifs with hagree
        · have hne : y ∘ g.wires ≠ x ∘ g.wires := by
            intro heq
            apply hyx
            funext j
            by_cases hj : ∃ i, g.wires i = j
            · obtain ⟨i, rfl⟩ := hj
              exact congrFun heq i
            · exact hagree j hj
          simp [hθ₁, Matrix.one_apply_ne hne]
        · rfl
    simp only [Circuit.matrix_cons, Submonoid.coe_mul, hθ₂, hgmat, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, smul_smul, ← Complex.exp_add]
    congr 2
    push_cast
    ring

/-! ### Superposition states and superposition-generating gates -/

/-- A quantum state is a **superposition state** if at least two computational basis states have
nonzero amplitude (`sections_definitions.tex:63`). -/
@[expose] def IsSuperpositionState (ψ : Qubits n) : Prop :=
  2 ≤ (Finset.univ.filter fun y : Fin n → Bool => ψ.ofLp y ≠ 0).card

/-- A gate generates superposition if it maps some computational basis state to a superposition
state (`sections_definitions.tex:64`). -/
@[expose] def GateGeneratesSuperposition (G : Gate k) : Prop :=
  ∃ x : Fin k → Bool, IsSuperpositionState (unitaryEquiv G (ket x))

/-- A circuit generates superposition if it maps some computational basis state to a superposition
state (`sections_introduction.tex:42`). -/
@[expose] def CircuitGeneratesSuperposition (C : Circuit n) : Prop :=
  ∃ x : Fin n → Bool, IsSuperpositionState (C.run x)

theorem isSuperpositionState_smul {c : ℂ} (hc : c ≠ 0) {ψ : Qubits n} :
    IsSuperpositionState (c • ψ) ↔ IsSuperpositionState ψ := by
  have heq : (Finset.univ.filter fun y : Fin n → Bool => (c • ψ).ofLp y ≠ 0) =
      (Finset.univ.filter fun y : Fin n → Bool => ψ.ofLp y ≠ 0) := by
    ext y
    simp [hc]
  simp only [IsSuperpositionState, heq]

theorem CircuitEquiv.generatesSuperposition_iff {C C' : Circuit n} (h : CircuitEquiv C C') :
    CircuitGeneratesSuperposition C ↔ CircuitGeneratesSuperposition C' := by
  obtain ⟨θ, hθ⟩ := h
  refine exists_congr fun x => ?_
  rw [hθ x, isSuperpositionState_smul (Complex.exp_ne_zero _)]

theorem not_isSuperpositionState_ket (x : Fin n → Bool) : ¬ IsSuperpositionState (ket x) := by
  have hfilt : (Finset.univ.filter fun y : Fin n → Bool => (ket x).ofLp y ≠ 0) = {x} := by
    ext y
    by_cases h : y = x <;> simp [h]
  rw [IsSuperpositionState, hfilt, Finset.card_singleton]
  omega

theorem not_generatesSuperposition_of_isIdentity {C : Circuit n} (h : IsIdentityCircuit C) :
    ¬ CircuitGeneratesSuperposition C := by
  rw [h.generatesSuperposition_iff]
  rintro ⟨x, hx⟩
  exact not_isSuperpositionState_ket x (by simpa [Circuit.run] using hx)

/-- A gate that does not generate superposition maps every basis state `|x⟩` to a scalar multiple
of a single basis state `c • |y⟩` with `c ≠ 0`. -/
theorem exists_smul_ket_of_not_generatesSuperposition {G : Gate k}
    (hG : ¬ GateGeneratesSuperposition G) (x : Fin k → Bool) :
    ∃ (c : ℂ) (y : Fin k → Bool), c ≠ 0 ∧ unitaryEquiv G (ket x) = c • ket y := by
  set ψ := unitaryEquiv G (ket x)
  set S := Finset.univ.filter fun y : Fin k → Bool => ψ.ofLp y ≠ 0
  have hnorm : ‖ψ‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map, norm_ket]
  have hne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hzero : ψ = 0 := by
      ext y
      by_contra hy
      have : y ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩
      simp [hemp] at this
    rw [hzero, norm_zero] at hnorm
    norm_num at hnorm
  have hle : S.card ≤ 1 := by
    by_contra hgt
    have h2 : 2 ≤ S.card := by omega
    exact hG ⟨x, h2⟩
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (le_antisymm hle (Finset.card_pos.mpr hne))
  have hyS : y ∈ S := by rw [hy]; exact Finset.mem_singleton_self y
  refine ⟨ψ.ofLp y, y, (Finset.mem_filter.mp hyS).2, ?_⟩
  ext z
  by_cases hzy : z = y
  · subst hzy; simp
  · have hzS : z ∉ S := by rw [hy]; exact Finset.notMem_singleton.mpr hzy
    have hz0 : ψ.ofLp z = 0 := by
      simpa [S] using hzS
    simp [hzy, hz0]

theorem placedGate_exists_smul_ket_of_not_generatesSuperposition (g : PlacedGate n)
    (hg : ¬ GateGeneratesSuperposition g.gate) (x : Fin n → Bool) :
    ∃ (c : ℂ) (y : Fin n → Bool), c ≠ 0 ∧ g.eval (ket x) = c • ket y := by
  obtain ⟨c, b, hc, hb⟩ := exists_smul_ket_of_not_generatesSuperposition hg (x ∘ g.wires)
  let y : Fin n → Bool := (splitEquiv g.wires).symm (b, (splitEquiv g.wires x).2)
  refine ⟨c, y, hc, ?_⟩
  ext z
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply, WithLp.ofLp_smul, Pi.smul_apply,
    ket_apply, smul_eq_mul]
  have hcol : ∀ w : Fin g.arity → Bool,
      g.gate.1 w (x ∘ g.wires) = if w = b then c else 0 := by
    intro w
    have hw := congrArg (fun v : Qubits g.arity => v.ofLp w) hb
    simpa [unitaryEquiv_apply, mulVec, dotProduct, ket_apply] using hw
  have hkey : z = y ↔ (∀ j, (¬∃ i, g.wires i = j) → z j = x j) ∧ z ∘ g.wires = b := by
    rw [Equiv.eq_symm_apply, Prod.ext_iff, splitEquiv_apply_fst, splitEquiv_apply_snd,
      splitEquiv_apply_snd, funext_iff (f := fun j : {j // ¬∃ i, g.wires i = j} => z j)]
    simp only [Subtype.forall]
    exact and_comm
  split_ifs with hagree hzy hzy
  · rw [hcol (z ∘ g.wires), (hkey.mp hzy).2]; simp only [↓reduceIte, mul_one]
  · rw [hcol (z ∘ g.wires), mul_zero]
    have hwb : z ∘ g.wires ≠ b := fun h => hzy (hkey.mpr ⟨hagree, h⟩)
    simp [hwb]
  · exact absurd (hkey.mp hzy).1 hagree
  · simp

/-- **Superposition soundness**: a circuit containing no superposition-generating gates cannot
generate superposition (`sections_introduction.tex:66`). -/
theorem not_generatesSuperposition_of_forall_not {C : Circuit n}
    (h : ∀ g ∈ C, ¬ GateGeneratesSuperposition g.gate) : ¬ CircuitGeneratesSuperposition C := by
  have hmono : ∀ x : Fin n → Bool, ∃ (c : ℂ) (y : Fin n → Bool), c ≠ 0 ∧ C.run x = c • ket y := by
    induction C with
    | nil => intro x; exact ⟨1, x, one_ne_zero, by simp [Circuit.run]⟩
    | cons g C ih =>
      intro x
      obtain ⟨c₁, y₁, hc₁, hy₁⟩ :=
        placedGate_exists_smul_ket_of_not_generatesSuperposition g (h g (List.mem_cons_self ..)) x
      obtain ⟨c₂, y₂, hc₂, hy₂⟩ := ih (fun g' hg' => h g' (List.mem_cons_of_mem _ hg')) y₁
      refine ⟨c₁ * c₂, y₂, mul_ne_zero hc₁ hc₂, ?_⟩
      simp only [Circuit.run, Circuit.eval_cons] at hy₂ ⊢
      rw [hy₁, map_smul, hy₂, smul_smul]
  rintro ⟨x, hx⟩
  obtain ⟨c, y, hc, hxy⟩ := hmono x
  rw [hxy, isSuperpositionState_smul hc] at hx
  exact not_isSuperpositionState_ket y hx

theorem not_generatesSuperposition_zero (G : Gate 0) : ¬ GateGeneratesSuperposition G := by
  rintro ⟨x, hx⟩
  have hcard : (Finset.univ.filter fun y : Fin 0 → Bool =>
      (unitaryEquiv G (ket x)).ofLp y ≠ 0).card ≤ 1 := by
    calc (Finset.univ.filter fun y : Fin 0 → Bool =>
            (unitaryEquiv G (ket x)).ofLp y ≠ 0).card
        ≤ (Finset.univ : Finset (Fin 0 → Bool)).card := Finset.card_filter_le _ _
      _ = 1 := by simp
  have h2 : 2 ≤ (Finset.univ.filter fun y : Fin 0 → Bool =>
      (unitaryEquiv G (ket x)).ofLp y ≠ 0).card := hx
  omega

theorem not_generatesSuperposition_ofPerm (σ : Equiv.Perm (Fin k → Bool)) :
    ¬ GateGeneratesSuperposition (Gate.ofPerm σ) := by
  rintro ⟨x, hx⟩
  have hket : unitaryEquiv (Gate.ofPerm σ) (ket x) = ket (σ x) := by
    ext y
    simp [unitaryEquiv_apply, mulVec, dotProduct, Gate.ofPerm_apply, ket_apply]
  rw [hket] at hx
  exact not_isSuperpositionState_ket (σ x) hx

theorem not_generatesSuperposition_cnot : ¬ GateGeneratesSuperposition Gate.cnot :=
  not_generatesSuperposition_ofPerm _

theorem not_generatesSuperposition_toffoli : ¬ GateGeneratesSuperposition Gate.toffoli :=
  not_generatesSuperposition_ofPerm _

theorem not_generatesSuperposition_phaseT : ¬ GateGeneratesSuperposition Gate.phaseT := by
  rintro ⟨x, hx⟩
  have hket : unitaryEquiv Gate.phaseT (ket x) =
      (if x 0 then Complex.exp (Complex.I * (Real.pi / 4)) else 1) • ket x := by
    ext y
    have hxy : (y 0 = x 0) ↔ y = x :=
      ⟨fun h => funext fun i => by rw [Fin.eq_zero i]; exact h, fun h => congrFun h 0⟩
    simp only [unitaryEquiv_apply, mulVec, dotProduct, Gate.phaseT_apply, ket_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hxy]
  have hcne : (if x 0 then Complex.exp (Complex.I * (Real.pi / 4)) else 1) ≠ 0 := by
    split_ifs
    · exact Complex.exp_ne_zero _
    · exact one_ne_zero
  rw [hket, isSuperpositionState_smul hcne] at hx
  exact not_isSuperpositionState_ket x hx

theorem not_generatesSuperposition_phaseS : ¬ GateGeneratesSuperposition phaseS := by
  rintro ⟨x, hx⟩
  have hket : unitaryEquiv phaseS (ket x) =
      (if x 0 then Complex.I else 1) • ket x := by
    ext y
    have hxy : (y 0 = x 0) ↔ y = x :=
      ⟨fun h => funext fun i => by rw [Fin.eq_zero i]; exact h, fun h => congrFun h 0⟩
    simp only [unitaryEquiv_apply, mulVec, dotProduct, phaseS_apply, ket_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hxy]
  have hcne : (if x 0 then Complex.I else 1) ≠ 0 := by
    split_ifs
    · exact Complex.I_ne_zero
    · exact one_ne_zero
  rw [hket, isSuperpositionState_smul hcne] at hx
  exact not_isSuperpositionState_ket x hx

theorem CircuitGeneratesSuperposition.mapWires_castAdd {C : Circuit n} (anc : ℕ)
    (h : CircuitGeneratesSuperposition C) :
    CircuitGeneratesSuperposition
      (C.mapWires ⟨Fin.castAdd anc, Fin.castAdd_injective n anc⟩) := by
  obtain ⟨x, hx⟩ := h
  let e : Fin n ↪ Fin (n + anc) := ⟨Fin.castAdd anc, Fin.castAdd_injective n anc⟩
  refine ⟨Fin.append x (fun _ => false), ?_⟩
  have hamp : ∀ y : Fin n → Bool,
      ((C.mapWires e).run (Fin.append x (fun _ => false))).ofLp
          (Fin.append y (fun _ => false)) =
        (C.run x).ofLp y := by
    intro y
    simp only [Circuit.run, Circuit.eval_ket_apply, Circuit.matrix_mapWires]
    have hcond : AgreeOff e (Fin.append y (fun _ => false)) (Fin.append x (fun _ => false)) := by
      intro j hj
      revert hj
      refine Fin.addCases (fun i hj => False.elim (hj i rfl)) (fun k _ => by simp) j
    have he1 : Fin.append y (fun _ => false) ∘ e = y := by
      ext i; simp [e]
    have he2 : Fin.append x (fun _ => false) ∘ e = x := by
      ext i; simp [e]
    simp [hcond, he1, he2]
  let f : (Fin n → Bool) → (Fin (n + anc) → Bool) := fun y => Fin.append y (fun _ => false)
  have hf_inj : Function.Injective f := fun y₁ y₂ hy => by
    ext i
    simpa [f] using congrFun hy (Fin.castAdd anc i)
  have hsub : (Finset.univ.filter fun y : Fin n → Bool => (C.run x).ofLp y ≠ 0).image f ⊆
      Finset.univ.filter fun z : Fin (n + anc) → Bool =>
        ((C.mapWires e).run (Fin.append x (fun _ => false))).ofLp z ≠ 0 := by
    intro z hz
    rw [Finset.mem_image] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    rw [Finset.mem_filter] at hy ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [hamp y]
    exact hy.2
  refine le_trans hx ?_
  rw [← Finset.card_image_of_injective _ hf_inj]
  exact Finset.card_le_card hsub

theorem hadamard_generatesSuperposition : GateGeneratesSuperposition Gate.hadamard := by
  refine ⟨fun _ => false, ?_⟩
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))
  have h0 : (unitaryEquiv Gate.hadamard (ket (fun _ : Fin 1 => false))).ofLp
      (fun _ => false) ≠ 0 := by
    simp [unitaryEquiv_apply, mulVec, dotProduct, Gate.hadamard_apply, hsq]
  have h1 : (unitaryEquiv Gate.hadamard (ket (fun _ : Fin 1 => false))).ofLp
      (fun _ => true) ≠ 0 := by
    simp [unitaryEquiv_apply, mulVec, dotProduct, Gate.hadamard_apply, hsq]
  have hsub : ({fun _ => false, fun _ => true} : Finset (Fin 1 → Bool)) ⊆
      Finset.univ.filter fun y : Fin 1 → Bool =>
        (unitaryEquiv Gate.hadamard (ket (fun _ : Fin 1 => false))).ofLp y ≠ 0 := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases hy with rfl | rfl
    · exact h0
    · exact h1
  have hne : (fun _ : Fin 1 => false) ≠ (fun _ : Fin 1 => true) := by
    intro h; exact Bool.false_ne_true (congrFun h 0)
  have hcard : ({fun _ => false, fun _ => true} : Finset (Fin 1 → Bool)).card = 2 := by
    rw [Finset.card_pair hne]
  have hle := Finset.card_le_card hsub
  rw [hcard] at hle
  exact hle

/-! ### Product states and entanglement-generating gates -/

/-- A quantum state on `n` qubits is a **product state** (fully separable) if its amplitudes
factor as a scalar times a product of single-qubit amplitudes (`sections_definitions.tex:70`). -/
@[expose] def IsProductState (ψ : Qubits n) : Prop :=
  ∃ (c : ℂ) (f : Fin n → Bool → ℂ), ∀ x : Fin n → Bool, ψ.ofLp x = c * ∏ i : Fin n, f i (x i)

/-- A gate generates entanglement if it maps some product state to an entangled (non-product)
state (`sections_definitions.tex:71`). -/
@[expose] def GateGeneratesEntanglement (G : Gate k) : Prop :=
  ∃ ψ : Qubits k, IsProductState ψ ∧ ¬ IsProductState (unitaryEquiv G ψ)

/-- A circuit generates entanglement if it maps some product state to a non-product state. -/
@[expose] def CircuitGeneratesEntanglement (C : Circuit n) : Prop :=
  ∃ ψ : Qubits n, IsProductState ψ ∧ ¬ IsProductState (C.eval ψ)

theorem isProductState_smul {a : ℂ} (ha : a ≠ 0) {ψ : Qubits n} :
    IsProductState (a • ψ) ↔ IsProductState ψ := by
  constructor
  · rintro ⟨c, f, hf⟩
    refine ⟨a⁻¹ * c, f, fun x => ?_⟩
    have hx := hf x
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at hx
    calc ψ.ofLp x = a⁻¹ * (a * ψ.ofLp x) := by rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]
      _ = a⁻¹ * (c * ∏ i, f i (x i)) := by rw [hx]
      _ = a⁻¹ * c * ∏ i, f i (x i) := by ring
  · rintro ⟨c, f, hf⟩
    refine ⟨a * c, f, fun x => ?_⟩
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hf x, mul_assoc]

theorem isProductState_ket (x : Fin n → Bool) : IsProductState (ket x) := by
  refine ⟨1, fun i b => if b = x i then 1 else 0, fun y => ?_⟩
  rw [ket_apply, one_mul]
  by_cases hyx : y = x
  · subst hyx; simp
  · rw [ite_eq_right fun h => absurd h hyx]
    have hex : ∃ i, y i ≠ x i := by
      by_contra hall
      push Not at hall
      exact hyx (funext hall)
    obtain ⟨i, hi⟩ := hex
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])).symm

theorem CircuitEquiv.generatesEntanglement_iff {C C' : Circuit n} (h : CircuitEquiv C C') :
    CircuitGeneratesEntanglement C ↔ CircuitGeneratesEntanglement C' := by
  obtain ⟨θ, hθ⟩ := h.eval
  refine exists_congr fun ψ => and_congr_right fun _ => ?_
  rw [hθ ψ, isProductState_smul (Complex.exp_ne_zero _)]

theorem not_generatesEntanglement_of_isIdentity {C : Circuit n} (h : IsIdentityCircuit C) :
    ¬ CircuitGeneratesEntanglement C := by
  rw [h.generatesEntanglement_iff]
  rintro ⟨ψ, hψ, hnot⟩
  exact hnot (by simpa using hψ)

theorem placedGate_isProductState_eval_of_not_generatesEntanglement (g : PlacedGate n)
    (hg : ¬ GateGeneratesEntanglement g.gate) {ψ : Qubits n} (hψ : IsProductState ψ) :
    IsProductState (g.eval ψ) := by
  obtain ⟨c, f, hf⟩ := hψ
  let ψ_in : Qubits g.arity := WithLp.toLp 2 fun b => ∏ i : Fin g.arity, f (g.wires i) (b i)
  have hψ_in : IsProductState ψ_in := ⟨1, fun i => f (g.wires i), fun b => by simp [ψ_in]⟩
  have hout : IsProductState (unitaryEquiv g.gate ψ_in) := by
    by_contra hnot
    exact hg ⟨ψ_in, hψ_in, hnot⟩
  obtain ⟨c', h, hh⟩ := hout
  let f' : Fin n → Bool → ℂ := fun j b =>
    if hj : ∃ i : Fin g.arity, g.wires i = j then h hj.choose b else f j b
  have hf'_wire (i : Fin g.arity) (b : Bool) : f' (g.wires i) b = h i b := by
    have hex : ∃ i' : Fin g.arity, g.wires i' = g.wires i := ⟨i, rfl⟩
    simp only [f', hex, ↓reduceDIte, g.wires.injective hex.choose_spec]
  have hf'_not (j : Fin n) (hj : ¬∃ i : Fin g.arity, g.wires i = j) (b : Bool) :
      f' j b = f j b := by
    simp only [f', hj, ↓reduceDIte]
  have hsplit_prod (F : Fin n → ℂ) :
      ∏ j : Fin n, F j =
        (∏ i : Fin g.arity, F (g.wires i)) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin n => ¬∃ i : Fin g.arity, g.wires i = j), F j) := by
    let S : Finset (Fin n) := Finset.univ.image g.wires
    have hSc : Sᶜ = Finset.univ.filter (fun j : Fin n => ¬∃ i : Fin g.arity, g.wires i = j) := by
      ext j; simp [S]
    rw [← Finset.prod_mul_prod_compl S F, hSc,
      Finset.prod_image (fun a _ b _ hab => g.wires.injective hab)]
  refine ⟨c * c', f', fun y => ?_⟩
  rw [PlacedGate.eval, unitaryEquiv_apply, mulVec, dotProduct]
  have hsum_eq : (∑ x : Fin n → Bool, g.matrix.1 y x * ψ.ofLp x) =
      ∑ x : Fin n → Bool,
        if AgreeOff g.wires x y then
          g.gate.1 (y ∘ g.wires) (x ∘ g.wires) *
            (c * ((∏ i : Fin g.arity, f (g.wires i) (x (g.wires i))) *
              (∏ j ∈ Finset.univ.filter (fun j : Fin n => ¬∃ i : Fin g.arity, g.wires i = j),
                f j (y j))))
        else 0 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [PlacedGate.matrix_apply]
    have hcond : (∀ j, (¬∃ i, g.wires i = j) → y j = x j) ↔ AgreeOff g.wires x y := by
      constructor
      · intro h j hj; exact (h j (by simpa using hj)).symm
      · intro h j hj; exact (h j (by simpa using hj)).symm
    rw [if_congr hcond rfl rfl]
    split_ifs with hagree
    · rw [hf x, hsplit_prod (fun j => f j (x j))]
      congr 3
      refine Finset.prod_congr rfl fun j hj => ?_
      have hj' := (Finset.mem_filter.mp hj).2
      rw [hagree j (by simpa using hj')]
    · rw [zero_mul]
  rw [hsum_eq, sum_agreeOff]
  simp only [glue_comp, glue_apply_emb]
  have hpull : (∑ b : Fin g.arity → Bool,
      g.gate.1 (y ∘ g.wires) b *
        (c * ((∏ i : Fin g.arity, f (g.wires i) (b i)) *
          (∏ j ∈ Finset.univ.filter (fun j : Fin n => ¬∃ i : Fin g.arity, g.wires i = j),
            f j (y j))))) =
      c * (∏ j ∈ Finset.univ.filter (fun j : Fin n => ¬∃ i : Fin g.arity, g.wires i = j),
        f j (y j)) *
        (∑ b : Fin g.arity → Bool,
          g.gate.1 (y ∘ g.wires) b *
            ∏ i : Fin g.arity, f (g.wires i) (b i)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring
  rw [hpull]
  have hev : (∑ b : Fin g.arity → Bool,
      g.gate.1 (y ∘ g.wires) b * ∏ i : Fin g.arity, f (g.wires i) (b i)) =
      c' * ∏ i : Fin g.arity, h i (y (g.wires i)) := by
    have h1 := hh (y ∘ g.wires)
    simpa [unitaryEquiv_apply, mulVec, dotProduct, ψ_in] using h1
  rw [hev, hsplit_prod (fun j => f' j (y j))]
  have h1 : (∏ i : Fin g.arity, f' (g.wires i) (y (g.wires i))) =
      ∏ i : Fin g.arity, h i (y (g.wires i)) :=
    Finset.prod_congr rfl fun i _ => hf'_wire i (y (g.wires i))
  have h2 : (∏ j ∈ Finset.univ.filter (fun j : Fin n => ¬∃ i : Fin g.arity, g.wires i = j),
      f' j (y j)) =
      ∏ j ∈ Finset.univ.filter (fun j : Fin n => ¬∃ i : Fin g.arity, g.wires i = j), f j (y j) :=
    Finset.prod_congr rfl fun j hj => hf'_not j (Finset.mem_filter.mp hj).2 (y j)
  rw [h1, h2]
  ring

/-- **Entanglement soundness**: a circuit containing no entanglement-generating gates cannot
generate entanglement (`sections_definitions.tex:75`, `sections_introduction.tex:68`). -/
theorem not_generatesEntanglement_of_forall_not {C : Circuit n}
    (h : ∀ g ∈ C, ¬ GateGeneratesEntanglement g.gate) : ¬ CircuitGeneratesEntanglement C := by
  have hpres : ∀ ψ : Qubits n, IsProductState ψ → IsProductState (C.eval ψ) := by
    induction C with
    | nil => intro ψ hψ; simpa using hψ
    | cons g C ih =>
      intro ψ hψ
      rw [Circuit.eval_cons]
      exact ih (fun g' hg' => h g' (List.mem_cons_of_mem _ hg')) _
        (placedGate_isProductState_eval_of_not_generatesEntanglement g
          (h g (List.mem_cons_self ..)) hψ)
  rintro ⟨ψ, hψ, hnot⟩
  exact hnot (hpres ψ hψ)

theorem not_generatesEntanglement_of_arity_le_one {G : Gate k} (hk : k ≤ 1) :
    ¬ GateGeneratesEntanglement G := by
  rintro ⟨ψ, _, hnot⟩
  apply hnot
  cases k with
  | zero =>
    refine ⟨(unitaryEquiv G ψ).ofLp Fin.elim0, fun i => i.elim0, fun x => ?_⟩
    rw [Subsingleton.elim x Fin.elim0]
    simp
  | succ k' =>
    have hk0 : k' = 0 := by omega
    subst hk0
    refine ⟨1, fun _ b => (unitaryEquiv G ψ).ofLp (fun _ => b), fun x => ?_⟩
    have hx : x = fun _ => x 0 := funext fun i => by rw [Fin.eq_zero i]
    conv_lhs => rw [hx]
    simp

theorem not_generatesEntanglement_zero (G : Gate 0) : ¬ GateGeneratesEntanglement G :=
  not_generatesEntanglement_of_arity_le_one (by omega)

theorem not_generatesEntanglement_hadamard : ¬ GateGeneratesEntanglement Gate.hadamard :=
  not_generatesEntanglement_of_arity_le_one (by omega)

theorem not_generatesEntanglement_phaseT : ¬ GateGeneratesEntanglement Gate.phaseT :=
  not_generatesEntanglement_of_arity_le_one (by omega)

theorem not_generatesEntanglement_phaseS : ¬ GateGeneratesEntanglement phaseS :=
  not_generatesEntanglement_of_arity_le_one (by omega)

/-- Product-state cross-multiplication identity: for any product state `ψ`, swapping a coordinate
between two pairs of strings preserves the product of amplitudes. -/
theorem IsProductState.mul_eq_mul {ψ : Qubits n} (hψ : IsProductState ψ)
    {x₀₀ x₀₁ x₁₀ x₁₁ : Fin n → Bool}
    (hcoord : ∀ i : Fin n, (x₀₀ i = x₀₁ i ∧ x₁₀ i = x₁₁ i) ∨ (x₀₀ i = x₁₀ i ∧ x₀₁ i = x₁₁ i)) :
    ψ.ofLp x₀₀ * ψ.ofLp x₁₁ = ψ.ofLp x₀₁ * ψ.ofLp x₁₀ := by
  obtain ⟨c, f, hf⟩ := hψ
  rw [hf, hf, hf, hf]
  have hprod : (∏ i : Fin n, f i (x₀₀ i)) * (∏ i : Fin n, f i (x₁₁ i)) =
      (∏ i : Fin n, f i (x₀₁ i)) * (∏ i : Fin n, f i (x₁₀ i)) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rcases hcoord i with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, mul_comm]
  calc (c * ∏ i, f i (x₀₀ i)) * (c * ∏ i, f i (x₁₁ i))
      = c * c * ((∏ i, f i (x₀₀ i)) * (∏ i, f i (x₁₁ i))) := by ring
    _ = c * c * ((∏ i, f i (x₀₁ i)) * (∏ i, f i (x₁₀ i))) := by rw [hprod]
    _ = (c * ∏ i, f i (x₀₁ i)) * (c * ∏ i, f i (x₁₀ i)) := by ring

private theorem unitaryEquiv_ofInvolutive_apply (f : (Fin k → Bool) → (Fin k → Bool))
    (hf : ∀ x, f (f x) = x) (ψ : Qubits k) (y : Fin k → Bool) :
    (unitaryEquiv (Gate.ofInvolutive f hf) ψ).ofLp y = ψ.ofLp (f y) := by
  rw [unitaryEquiv_apply, mulVec, dotProduct]
  have hrow : ∀ x : Fin k → Bool,
      (Gate.ofInvolutive f hf).1 y x = if x = f y then 1 else 0 := by
    intro x
    simp only [Gate.ofInvolutive, Gate.ofPerm_apply]
    have hiff : (y = (Function.Involutive.toPerm f hf) x) ↔ x = f y := by
      constructor
      · intro h; change y = f x at h; rw [h, hf x]
      · intro h; change y = f x; rw [h, hf y]
    exact if_congr hiff rfl rfl
  simp only [hrow, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

theorem cnot_generatesEntanglement : GateGeneratesEntanglement Gate.cnot := by
  let ψ : Qubits 2 := WithLp.toLp 2 fun x => if x 1 = false then 1 else 0
  refine ⟨ψ, ⟨1, fun i b => if i = 0 then 1 else if b = false then 1 else 0, fun x => ?_⟩, ?_⟩
  · simp [ψ, Fin.prod_univ_two]
  · intro hprod
    have heq := hprod.mul_eq_mul (x₀₀ := ![false, false]) (x₀₁ := ![false, true])
      (x₁₀ := ![true, false]) (x₁₁ := ![true, true]) (fun i => by fin_cases i <;> simp)
    have hval (x : Fin 2 → Bool) :
        (unitaryEquiv Gate.cnot ψ).ofLp x = if (x 1 ^^ x 0) = false then 1 else 0 := by
      rw [Gate.cnot, unitaryEquiv_ofInvolutive_apply]
      simp [ψ]
    rw [hval, hval, hval, hval] at heq
    norm_num at heq

theorem toffoli_generatesEntanglement : GateGeneratesEntanglement Gate.toffoli := by
  let ψ : Qubits 3 := WithLp.toLp 2 fun x => if x 2 = false then 1 else 0
  refine ⟨ψ, ⟨1, fun i b => if i = 2 then (if b = false then 1 else 0) else 1, fun x => ?_⟩, ?_⟩
  · simp [ψ]
  · intro hprod
    have heq := hprod.mul_eq_mul (x₀₀ := ![false, false, false]) (x₀₁ := ![false, false, true])
      (x₁₀ := ![true, true, false]) (x₁₁ := ![true, true, true])
      (fun i => by fin_cases i <;> simp)
    have hval (x : Fin 3 → Bool) :
        (unitaryEquiv Gate.toffoli ψ).ofLp x = if (x 2 ^^ (x 0 && x 1)) = false then 1 else 0 := by
      rw [Gate.toffoli, unitaryEquiv_ofInvolutive_apply]
      simp [ψ]
    rw [hval, hval, hval, hval] at heq
    norm_num at heq

/-! ### Affine support and non-affine measurement correlation -/

/-- A subset of `{0,1}^n` is an **affine subspace** (affine support) if it is nonempty and closed
under 3-way bitwise XOR (`y₁ ⊕ y₂ ⊕ y₃`). -/
@[expose] def IsAffineSupport (S : Set (Fin n → Bool)) : Prop :=
  S.Nonempty ∧ ∀ y₁ ∈ S, ∀ y₂ ∈ S, ∀ y₃ ∈ S, (fun i => y₁ i ^^ y₂ i ^^ y₃ i) ∈ S

/-- A quantum state exhibits **non-affine measurement correlation** if its computational-basis
support is not an affine subspace (`sections_definitions.tex:55-58`). -/
@[expose] def HasNonAffineCorrelation (ψ : Qubits n) : Prop :=
  ¬ IsAffineSupport {y : Fin n → Bool | ψ.ofLp y ≠ 0}

/-- Every nonzero product state has affine computational-basis support. -/
theorem isAffineSupport_of_isProductState {ψ : Qubits n} (hψ : IsProductState ψ) (hne : ψ ≠ 0) :
    IsAffineSupport {y : Fin n → Bool | ψ.ofLp y ≠ 0} := by
  obtain ⟨c, f, hf⟩ := hψ
  refine ⟨?_, ?_⟩
  · by_contra hemp
    apply hne
    ext y
    by_contra hy
    exact hemp ⟨y, hy⟩
  · intro y₁ hy₁ y₂ hy₂ y₃ hy₃
    simp only [Set.mem_ofPred_eq, hf, ne_eq, mul_eq_zero, Finset.prod_eq_zero_iff,
      Finset.mem_univ, true_and, not_or, not_exists] at hy₁ hy₂ hy₃ ⊢
    refine ⟨hy₁.1, fun i => ?_⟩
    have h1 := hy₁.2 i
    have h2 := hy₂.2 i
    have h3 := hy₃.2 i
    cases hb1 : y₁ i <;> cases hb2 : y₂ i <;> cases hb3 : y₃ i <;>
      rw [hb1] at h1 <;> rw [hb2] at h2 <;> rw [hb3] at h3 <;>
      first | exact h1 | exact h2 | exact h3

/-- Single-qubit stabilizer product states `⊗_i |s_i⟩` where each `s_i ∈ {|0⟩, |1⟩, |+⟩}`
(prepared from `|0^n⟩` by a 1-qubit Clifford circuit). -/
@[expose] noncomputable def cliffordProductVec (s : Fin n → Fin 3) : Qubits n :=
  WithLp.toLp 2 fun x =>
    ∏ i : Fin n, match s i with
      | 0 => if x i = false then 1 else 0
      | 1 => if x i = true then 1 else 0
      | 2 => ((Real.sqrt 2)⁻¹ : ℝ)

theorem isProductState_cliffordProductVec (s : Fin n → Fin 3) :
    IsProductState (cliffordProductVec s) :=
  ⟨1, fun i b => match s i with
      | 0 => if b = false then 1 else 0
      | 1 => if b = true then 1 else 0
      | 2 => ((Real.sqrt 2)⁻¹ : ℝ),
    fun x => by simp [cliffordProductVec]⟩

theorem norm_cliffordProductVec (s : Fin n → Fin 3) : ‖cliffordProductVec s‖ = 1 := by
  let g : Fin n → Bool → ℝ := fun i b =>
    ‖match s i with
      | 0 => if b = false then (1 : ℂ) else 0
      | 1 => if b = true then (1 : ℂ) else 0
      | 2 => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)‖ ^ 2
  have hsq : ‖cliffordProductVec s‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ x : Fin n → Bool,
        ‖(cliffordProductVec s).ofLp x‖ ^ 2 = ∏ i : Fin n, g i (x i) := by
      intro x
      simp only [cliffordProductVec, g, norm_prod, Finset.prod_pow]
    simp_rw [hterm]
    rw [← Fintype.prod_sum g]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [Fintype.sum_bool]
    dsimp only [g]
    generalize hs : s i = si
    fin_cases si
    · norm_num
    · norm_num
    · simp only [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Real.sqrt 2)⁻¹),
        inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
  have hnn : 0 ≤ ‖cliffordProductVec s‖ := norm_nonneg _
  nlinarith

/-- A circuit **generates non-affine correlation** if it maps some single-qubit stabilizer
product state (`cliffordProductVec s`) to a state with non-affine measurement correlation
(`sections_introduction.tex:43,67`, `sections_lower_bounds.tex:92-96`). -/
@[expose] def CircuitGeneratesNonAffineCorrelation (C : Circuit n) : Prop :=
  ∃ s : Fin n → Fin 3, HasNonAffineCorrelation (C.eval (cliffordProductVec s))

theorem hasNonAffineCorrelation_smul {c : ℂ} (hc : c ≠ 0) {ψ : Qubits n} :
    HasNonAffineCorrelation (c • ψ) ↔ HasNonAffineCorrelation ψ := by
  have heq : {y : Fin n → Bool | (c • ψ).ofLp y ≠ 0} = {y : Fin n → Bool | ψ.ofLp y ≠ 0} := by
    ext y; simp [hc]
  simp only [HasNonAffineCorrelation, heq]

theorem CircuitEquiv.generatesNonAffineCorrelation_iff {C C' : Circuit n}
    (h : CircuitEquiv C C') :
    CircuitGeneratesNonAffineCorrelation C ↔ CircuitGeneratesNonAffineCorrelation C' := by
  obtain ⟨θ, hθ⟩ := h.eval
  refine exists_congr fun s => ?_
  rw [hθ (cliffordProductVec s), hasNonAffineCorrelation_smul (Complex.exp_ne_zero _)]

/-- Any circuit that generates non-affine correlation also generates entanglement
(`sections_introduction.tex:68`). -/
theorem CircuitGeneratesNonAffineCorrelation.generatesEntanglement {C : Circuit n}
    (h : CircuitGeneratesNonAffineCorrelation C) : CircuitGeneratesEntanglement C := by
  obtain ⟨s, hs⟩ := h
  refine ⟨cliffordProductVec s, isProductState_cliffordProductVec s, fun hprod => ?_⟩
  have hne : C.eval (cliffordProductVec s) ≠ 0 := by
    intro h0
    have hn : ‖C.eval (cliffordProductVec s)‖ = 1 := by
      rw [Circuit.norm_eval, norm_cliffordProductVec]
    rw [h0, norm_zero] at hn
    norm_num at hn
  exact hs (isAffineSupport_of_isProductState hprod hne)

theorem CircuitGeneratesNonAffineCorrelation.mapWires_castAdd {C : Circuit n} (anc : ℕ)
    (h : CircuitGeneratesNonAffineCorrelation C) :
    CircuitGeneratesNonAffineCorrelation
      (C.mapWires ⟨Fin.castAdd anc, Fin.castAdd_injective n anc⟩) := by
  obtain ⟨s, hs⟩ := h
  let e : Fin n ↪ Fin (n + anc) := ⟨Fin.castAdd anc, Fin.castAdd_injective n anc⟩
  let s' : Fin (n + anc) → Fin 3 := Fin.append s (fun _ => 0)
  refine ⟨s', ?_⟩
  have hprod : ∀ (a : Fin n → Bool) (b : Fin anc → Bool),
      (cliffordProductVec s').ofLp (Fin.append a b) =
        if b = fun _ => false then (cliffordProductVec s).ofLp a else 0 := by
    intro a b
    simp only [cliffordProductVec]
    rw [Fin.prod_univ_add]
    have hs1 : ∀ i : Fin n, s' (Fin.castAdd anc i) = s i := fun i => by simp [s']
    have hs2 : ∀ j : Fin anc, s' (Fin.natAdd n j) = 0 := fun j => by simp [s']
    simp only [hs1, hs2, Fin.append_left, Fin.append_right]
    by_cases hb : b = fun _ => false
    · subst hb; simp
    · rw [ite_eq_right hb]
      obtain ⟨j, hj⟩ : ∃ j : Fin anc, b j ≠ false := by
        by_contra hno; apply hb; funext j; by_contra hne; exact hno ⟨j, hne⟩
      have hzero : (∏ x : Fin anc, if b x = false then (1 : ℂ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
      rw [hzero, mul_zero]
  have heval : ∀ (y : Fin n → Bool) (z : Fin anc → Bool),
      ((C.mapWires e).eval (cliffordProductVec s')).ofLp (Fin.append y z) =
        if z = fun _ => false then (C.eval (cliffordProductVec s)).ofLp y else 0 := by
    intro y z
    simp only [Circuit.eval, unitaryEquiv_apply, Circuit.matrix_mapWires, mulVec, dotProduct]
    have hsplit : ∀ f : (Fin (n + anc) → Bool) → ℂ,
        (∑ u : Fin (n + anc) → Bool, f u) =
          ∑ a : Fin n → Bool, ∑ b : Fin anc → Bool, f (Fin.append a b) := fun f =>
      (Fintype.sum_equiv (ctrlSplitEquiv n anc) (fun u => f u)
        (fun p => f (Fin.append p.1 p.2))
        fun u => congrArg f (by
          ext j
          exact Fin.addCases (fun i => by simp [ctrlSplitEquiv])
            (fun k => by simp [ctrlSplitEquiv]) j)).trans
        (Fintype.sum_prod_type _)
    rw [hsplit]
    have hterm : ∀ (a : Fin n → Bool) (b : Fin anc → Bool),
        (if AgreeOff e (Fin.append y z) (Fin.append a b) then
          C.matrix.1 (Fin.append y z ∘ e) (Fin.append a b ∘ e)
        else 0) * (cliffordProductVec s').ofLp (Fin.append a b) =
          if b = fun _ => false then
            (if z = fun _ => false then
              C.matrix.1 y a * (cliffordProductVec s).ofLp a
            else 0)
          else 0 := by
      intro a b
      rw [hprod a b]
      by_cases hb : b = fun _ => false
      · subst hb
        simp only [↓reduceIte]
        have hcond : AgreeOff e (Fin.append y z) (Fin.append a (fun _ => false)) ↔
            z = fun _ => false := by
          constructor
          · intro h1; funext k
            have hnot : ∀ i : Fin n, e i ≠ Fin.natAdd n k := fun i hi => by
              have := congrArg Fin.val hi
              simp [e] at this
              omega
            simpa using h1 (Fin.natAdd n k) hnot
          · intro hz; subst hz; intro j hj
            revert hj
            refine Fin.addCases (fun i hj => False.elim (hj i rfl)) (fun k _ => by simp) j
        have hey : Fin.append y z ∘ e = y := by ext i; simp [e]
        have hea : Fin.append a (fun _ => false) ∘ e = a := by ext i; simp [e]
        rw [if_congr hcond rfl rfl, hey, hea]
        split_ifs <;> simp
      · simp [hb]
    simp_rw [hterm]
    by_cases hz : z = fun _ => false
    · subst hz
      simp only [↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ]
    · simp [hz]
  intro haff
  apply hs
  refine ⟨?_, ?_⟩
  · obtain ⟨w, hw⟩ := haff.1
    let y : Fin n → Bool := (ctrlSplitEquiv n anc w).1
    let z : Fin anc → Bool := (ctrlSplitEquiv n anc w).2
    have hw' : w = Fin.append y z :=
      ((ctrlSplitEquiv n anc).symm_apply_apply w).symm
    rw [hw', Set.mem_ofPred_eq, heval] at hw
    by_cases hz : z = fun _ => false
    · rw [ite_eq_left hz] at hw; exact ⟨y, hw⟩
    · simp [hz] at hw
  · intro y₁ hy₁ y₂ hy₂ y₃ hy₃
    have hmem : ∀ y : Fin n → Bool, y ∈ {y | (C.eval (cliffordProductVec s)).ofLp y ≠ 0} →
        Fin.append y (fun _ => false) ∈
          {w | ((C.mapWires e).eval (cliffordProductVec s')).ofLp w ≠ 0} := by
      intro y hy; rw [Set.mem_ofPred_eq, heval]; simpa using hy
    have hxor := haff.2 _ (hmem y₁ hy₁) _ (hmem y₂ hy₂) _ (hmem y₃ hy₃)
    have hfeq : (fun i : Fin (n + anc) =>
        Fin.append y₁ (fun _ => false) i ^^
          Fin.append y₂ (fun _ => false) i ^^
          Fin.append y₃ (fun _ => false) i) =
        Fin.append (fun i => y₁ i ^^ y₂ i ^^ y₃ i) (fun _ => false) := by
      ext j
      exact Fin.addCases (fun i => by simp) (fun k => by simp) j
    rw [hfeq, Set.mem_ofPred_eq, heval] at hxor
    simpa using hxor

theorem not_generatesNonAffineCorrelation_of_isIdentity {C : Circuit n}
    (h : IsIdentityCircuit C) : ¬ CircuitGeneratesNonAffineCorrelation C :=
  fun hna => not_generatesEntanglement_of_isIdentity h hna.generatesEntanglement

/-! ### Gate-resource count and depth -/

/-- The number of gates in `C` satisfying a resource predicate `P`. -/
@[expose] noncomputable def resourceCount (P : PlacedGate n → Prop) (C : Circuit n) : ℕ :=
  by classical exact C.countP fun g => decide (P g)

/-- Per-qubit depth update step for resource predicate `P`. -/
@[expose] noncomputable def resourceDepthStep (P : PlacedGate n → Prop)
    (d : Fin n → ℕ) (g : PlacedGate n) : Fin n → ℕ := by
  classical
  let prev : ℕ := (Finset.univ.image fun i : Fin g.arity => d (g.wires i)).sup id
  let inc : ℕ := if P g then 1 else 0
  exact fun q => if ∃ i : Fin g.arity, g.wires i = q then prev + inc else d q

/-- The `P`-depth of a circuit `C`: the maximum number of `P`-gates along any qubit-dependency
chain (`Corollary 1`, `sections_introduction.tex:77-83`). -/
@[expose] noncomputable def resourceDepth (P : PlacedGate n → Prop) (C : Circuit n) : ℕ :=
  Finset.univ.sup (C.foldl (resourceDepthStep P) (fun _ => 0))

@[simp] theorem resourceCount_nil (P : PlacedGate n → Prop) :
    resourceCount P ([] : Circuit n) = 0 :=
  rfl

@[simp] theorem resourceDepth_nil (P : PlacedGate n → Prop) :
    resourceDepth P ([] : Circuit n) = 0 := by
  simp [resourceDepth]

theorem resourceCount_eq_zero_iff (P : PlacedGate n → Prop) (C : Circuit n) :
    resourceCount P C = 0 ↔ ∀ g ∈ C, ¬ P g := by
  classical
  simp [resourceCount, List.countP_eq_zero]

private theorem foldl_resourceDepthStep_le (P : PlacedGate n → Prop)
    (d : Fin n → ℕ) (C : Circuit n) (q : Fin n) :
    d q ≤ C.foldl (resourceDepthStep P) d q := by
  induction C generalizing d with
  | nil => exact le_rfl
  | cons g C ih =>
    simp only [List.foldl_cons]
    refine le_trans ?_ (ih _)
    classical
    simp only [resourceDepthStep]
    by_cases h : ∃ i : Fin g.arity, g.wires i = q
    · simp only [h, ↓reduceIte]
      obtain ⟨i, rfl⟩ := h
      have hle : d (g.wires i) ≤
          (Finset.univ.image fun j : Fin g.arity => d (g.wires j)).sup id :=
        Finset.le_sup (f := id) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      omega
    · simp only [h, ↓reduceIte, le_rfl]

theorem resourceDepth_eq_zero_iff {P : PlacedGate n → Prop} {C : Circuit n}
    (harity : ∀ g ∈ C, P g → 0 < g.arity) :
    resourceDepth P C = 0 ↔ ∀ g ∈ C, ¬ P g := by
  constructor
  · intro h0 g hg hPg
    have hpos := harity g hg hPg
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hg
    have hstep : 1 ≤ ((l₁ ++ g :: l₂).foldl (resourceDepthStep P) (fun _ => 0))
        (g.wires ⟨0, hpos⟩) := by
      rw [List.foldl_append, List.foldl_cons]
      refine le_trans ?_ (foldl_resourceDepthStep_le P _ l₂ _)
      classical
      simp only [resourceDepthStep, hPg, ↓reduceIte]
      have hex : ∃ i : Fin g.arity, g.wires i = g.wires ⟨0, hpos⟩ := ⟨⟨0, hpos⟩, rfl⟩
      simp only [hex, ↓reduceIte]
      omega
    have hsup : ((l₁ ++ g :: l₂).foldl (resourceDepthStep P) (fun _ => 0))
        (g.wires ⟨0, hpos⟩) ≤ resourceDepth P (l₁ ++ g :: l₂) :=
      Finset.le_sup (Finset.mem_univ _)
    omega
  · intro hnone
    have hfold : C.foldl (resourceDepthStep P) (fun _ => 0) = fun _ => 0 := by
      have hgen : ∀ (d : Fin n → ℕ), (∀ q, d q = 0) →
          ∀ (L : Circuit n), (∀ g ∈ L, ¬ P g) → L.foldl (resourceDepthStep P) d = fun _ => 0 := by
        intro d hd L hL
        induction L generalizing d with
        | nil => funext q; exact hd q
        | cons g L ih =>
          rw [List.foldl_cons]
          refine ih _ (fun q => ?_) (fun g' hg' => hL g' (List.mem_cons_of_mem _ hg'))
          classical
          simp only [resourceDepthStep, hL g (List.mem_cons_self ..), ↓reduceIte, add_zero]
          split_ifs
          · exact Nat.eq_zero_of_le_zero (Finset.sup_le fun x hx => by
              obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
              simp [hd])
          · exact hd q
      exact hgen (fun _ => 0) (fun _ => rfl) C hnone
    simp [resourceDepth, hfold]

theorem isIdentityCircuit_of_resourceDepth_all_eq_zero {C : Circuit n}
    (h : resourceDepth (fun _ => True) C = 0) : IsIdentityCircuit C := by
  have hstep : ∀ (d : Fin n → ℕ) (g : PlacedGate n),
      resourceDepthStep (fun _ => True) d g = resourceDepthStep (fun g => 0 < g.arity) d g := by
    intro d g
    classical
    funext q
    simp only [resourceDepthStep]
    by_cases har : 0 < g.arity
    · simp [har]
    · have har0 : g.arity = 0 := Nat.eq_zero_of_not_pos har
      have hno : ¬ ∃ i : Fin g.arity, g.wires i = q := fun ⟨i, _⟩ => by
        have := i.isLt; omega
      simp [hno]
  have hrd : resourceDepth (fun _ => True) C = resourceDepth (fun g => 0 < g.arity) C := by
    rw [resourceDepth, resourceDepth]
    have hfold : ∀ (L : Circuit n) (d : Fin n → ℕ),
        L.foldl (resourceDepthStep (fun _ => True)) d =
          L.foldl (resourceDepthStep (fun g => 0 < g.arity)) d := by
      intro L
      induction L with
      | nil => intro _; rfl
      | cons g L ih => intro d; simp only [List.foldl_cons, hstep, ih]
    rw [hfold]
  rw [hrd, resourceDepth_eq_zero_iff (fun _ _ hpos => hpos)] at h
  refine isIdentityCircuit_of_forall_isIdentityGate fun g hg => ?_
  have har0 : g.arity = 0 := Nat.eq_zero_of_not_pos (h g hg)
  rcases g with ⟨k, G, w⟩
  dsimp only at har0
  subst har0
  exact isIdentityGate_zero G

/-- Predicate matching non-identity gates (`sections_introduction.tex:78`). -/
@[expose] def isNonIdentityGate (g : PlacedGate n) : Prop := ¬ IsIdentityGate g.gate
/-- Predicate matching non-Clifford gates (`sections_introduction.tex:79`). -/
@[expose] def isNonCliffordGate (g : PlacedGate n) : Prop := ¬ IsCliffordGate g.gate
/-- Predicate matching superposition-generating gates (`sections_introduction.tex:80`). -/
@[expose] def isSuperpositionGate (g : PlacedGate n) : Prop := GateGeneratesSuperposition g.gate
/-- Predicate matching entanglement-generating gates (`sections_introduction.tex:81`). -/
@[expose] def isEntanglementGate (g : PlacedGate n) : Prop := GateGeneratesEntanglement g.gate

theorem arity_pos_of_isNonIdentityGate {g : PlacedGate n} (h : isNonIdentityGate g) :
    0 < g.arity := by
  by_contra h0
  have ha : g.arity = 0 := by omega
  rcases g with ⟨a, G, w⟩
  dsimp only at ha
  subst ha
  exact h (isIdentityGate_zero G)

theorem arity_pos_of_isNonCliffordGate {g : PlacedGate n} (h : isNonCliffordGate g) :
    0 < g.arity := by
  by_contra h0
  have ha : g.arity = 0 := by omega
  rcases g with ⟨a, G, w⟩
  dsimp only at ha
  subst ha
  exact h (isCliffordGate_zero G)

theorem arity_pos_of_isSuperpositionGate {g : PlacedGate n} (h : isSuperpositionGate g) :
    0 < g.arity := by
  by_contra h0
  have ha : g.arity = 0 := by omega
  rcases g with ⟨a, G, w⟩
  dsimp only at ha
  subst ha
  exact not_generatesSuperposition_zero G h

theorem arity_pos_of_isEntanglementGate {g : PlacedGate n} (h : isEntanglementGate g) :
    0 < g.arity := by
  by_contra h0
  have ha : g.arity = 0 := by omega
  rcases g with ⟨a, G, w⟩
  dsimp only at ha
  subst ha
  exact not_generatesEntanglement_zero G h

theorem ctrlSplitEquiv_apply (k m : ℕ) (x : Fin (k + m) → Bool) :
    ctrlSplitEquiv k m x = (fun i => x (Fin.castAdd m i), fun j => x (Fin.natAdd k j)) :=
  rfl

theorem ctrlSplitEquiv_symm_apply (k m : ℕ) (p : (Fin k → Bool) × (Fin m → Bool)) :
    (ctrlSplitEquiv k m).symm p = Fin.append p.1 p.2 :=
  rfl

theorem cliffordGateSet_def :
    cliffordGateSet = {⟨1, phaseS⟩, ⟨1, Gate.hadamard⟩, ⟨2, Gate.cnot⟩} :=
  rfl

theorem cliffordTGateSet_def :
    cliffordTGateSet = {⟨1, phaseS⟩, ⟨1, Gate.hadamard⟩, ⟨2, Gate.cnot⟩, ⟨1, Gate.phaseT⟩} :=
  rfl

theorem htofGateSet_def :
    htofGateSet = {⟨1, Gate.hadamard⟩, ⟨3, Gate.toffoli⟩} :=
  rfl

theorem isSuperpositionState_iff (ψ : Qubits n) :
    IsSuperpositionState ψ ↔
      2 ≤ (Finset.univ.filter fun y : Fin n → Bool => ψ.ofLp y ≠ 0).card :=
  Iff.rfl

theorem cliffordProductVec_apply (s : Fin n → Fin 3) (x : Fin n → Bool) :
    (cliffordProductVec s).ofLp x =
      ∏ i : Fin n, match s i with
        | 0 => if x i = false then 1 else 0
        | 1 => if x i = true then 1 else 0
        | 2 => ((Real.sqrt 2)⁻¹ : ℝ) :=
  rfl

theorem resourceCount_def (P : PlacedGate n → Prop) (C : Circuit n) :
    resourceCount P C = by classical exact C.countP fun g => decide (P g) :=
  rfl

theorem resourceDepthStep_def (P : PlacedGate n → Prop) (d : Fin n → ℕ) (g : PlacedGate n) :
    resourceDepthStep P d g = by
      classical
      let prev : ℕ := (Finset.univ.image fun i : Fin g.arity => d (g.wires i)).sup id
      let inc : ℕ := if P g then 1 else 0
      exact fun q => if ∃ i : Fin g.arity, g.wires i = q then prev + inc else d q :=
  rfl

theorem resourceDepth_def (P : PlacedGate n → Prop) (C : Circuit n) :
    resourceDepth P C = Finset.univ.sup (C.foldl (resourceDepthStep P) (fun _ => 0)) :=
  rfl

theorem isNonCliffordGate_iff (g : PlacedGate n) :
    isNonCliffordGate g ↔ ¬ IsCliffordGate g.gate :=
  Iff.rfl

theorem isSuperpositionGate_iff (g : PlacedGate n) :
    isSuperpositionGate g ↔ GateGeneratesSuperposition g.gate :=
  Iff.rfl

theorem isEntanglementGate_iff (g : PlacedGate n) :
    isEntanglementGate g ↔ GateGeneratesEntanglement g.gate :=
  Iff.rfl

end Papers.arxiv_2510_16420
