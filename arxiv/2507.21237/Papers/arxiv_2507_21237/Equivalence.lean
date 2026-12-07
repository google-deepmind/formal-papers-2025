module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: François Arnault, Philippe Gaborit, Nicolas
   Saussay, "(2,2)-GB Codes: Classification and Comparison With Weight-4 Surface Codes",
   arXiv:2507.21237, https://arxiv.org/abs/2507.21237v1, DOI:
   https://doi.org/10.1109/tit.2026.3691161. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_21237.Foundations
public import Papers.arxiv_2507_21237.GBCodes
public import PaperLib.Combinatorics.StructuralDecomposition.WhitneyUniqueness
public import TauCeti.Combinatorics.Graph.Isomorphism
public import Mathlib.LinearAlgebra.Matrix.Permutation

import TauCeti.InformationTheory.Coding.GeneratorParityCheck
import PaperLib.Combinatorics.StructuralDecomposition.SignedMinor

/-!
# Quantum Code Equivalence, CGP Equivalence, and Whitney's Theorem

This module formalizes Section 4 (`L1086–1164`) and Whitney's 3-connected rigidity framework from
Section 5 (`L1172–1205`) of Arnault, Gaborit, and Saussay, *"(2,2)-GB Codes: Classification and
Comparison With Weight-4 Surface Codes"* (`arXiv:2507.21237v1`).

## Main declarations

- `IsGeneralQuantumEquiv`, `map_stabilizerSubspace`: general unitary quantum code equivalence on
  `QubitSpace n` (`L1098–1105`) and conjugation of stabilizer operator sets.
- `qubitPermOp`, `IsHilbertCGPEquiv`, `IsCGPEquiv`: CSS graph-preserving (CGP) equivalence on
  `QubitSpace n` (`L1113–1124`) and via coordinate relabelling of check-matrix row spaces
  (`L1127–1135`), parameter invariance (`logicalDim`, `xDist`, `zDist`, `dist`), connection to
  `TauCeti.IsPermutationEquivalent`, and exact equivalence for commuting CSS codes
  (`isHilbertCGPEquiv_cssCodespace_iff_isCGPEquiv`).
- `rem_simple_cycles_correspond`, `whitney_three_connected_iso`, `cayley_cgp_equiv_graph_iso`:
  cycle-space and simple-cycle correspondence (`L1151–1163`) and Whitney's $3$-connected graphic
  uniqueness theorem (`L1187–1190`).
-/

namespace Papers.arxiv_2507_21237

public section

open QuantumInformation Matrix Submodule Polynomial
open scoped Graph InnerProductSpace

/-! ### 1. General Quantum Code Equivalence and Stabilizer Conjugation (`L1098–1105`) -/

section GeneralQuantumEquiv

/-- Two $n$-qubit quantum codes `Q₁, Q₂` are equivalent in the general unitary sense if a unitary
isometry `U : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n` maps `Q₁` onto `Q₂` (`L1098–1100`,
). -/
def IsGeneralQuantumEquiv {n : ℕ} (Q₁ Q₂ : Submodule ℂ (QubitSpace n)) : Prop :=
  ∃ U : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n, Q₁.map U.toLinearMap = Q₂

lemma isGeneralQuantumEquiv_def {n : ℕ} (Q₁ Q₂ : Submodule ℂ (QubitSpace n)) :
    IsGeneralQuantumEquiv Q₁ Q₂ ↔
      ∃ U : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n, Q₁.map U.toLinearMap = Q₂ := Iff.rfl

@[refl] theorem IsGeneralQuantumEquiv.refl {n : ℕ} (Q : Submodule ℂ (QubitSpace n)) :
    IsGeneralQuantumEquiv Q Q :=
  ⟨LinearIsometryEquiv.refl ℂ (QubitSpace n), Submodule.map_id Q⟩

@[symm] theorem IsGeneralQuantumEquiv.symm {n : ℕ} {Q₁ Q₂ : Submodule ℂ (QubitSpace n)}
    (h : IsGeneralQuantumEquiv Q₁ Q₂) : IsGeneralQuantumEquiv Q₂ Q₁ := by
  obtain ⟨U, rfl⟩ := h
  refine ⟨U.symm, ?_⟩
  rw [← Submodule.map_comp, show U.symm.toLinearMap ∘ₗ U.toLinearMap = LinearMap.id from
    LinearMap.ext U.symm_apply_apply, Submodule.map_id]

@[trans] theorem IsGeneralQuantumEquiv.trans {n : ℕ} {Q₁ Q₂ Q₃ : Submodule ℂ (QubitSpace n)}
    (h₁₂ : IsGeneralQuantumEquiv Q₁ Q₂) (h₂₃ : IsGeneralQuantumEquiv Q₂ Q₃) :
    IsGeneralQuantumEquiv Q₁ Q₃ := by
  obtain ⟨U₁, rfl⟩ := h₁₂; obtain ⟨U₂, rfl⟩ := h₂₃
  exact ⟨U₁.trans U₂, by rw [← Submodule.map_comp]; rfl⟩

/-- Unitary quantum code equivalence preserves complex Hilbert-space dimension. -/
theorem IsGeneralQuantumEquiv.finrank_eq {n : ℕ} {Q₁ Q₂ : Submodule ℂ (QubitSpace n)}
    (h : IsGeneralQuantumEquiv Q₁ Q₂) : Module.finrank ℂ Q₁ = Module.finrank ℂ Q₂ := by
  obtain ⟨U, rfl⟩ := h; exact (LinearEquiv.finrank_map_eq U.toLinearEquiv Q₁).symm

/-- Applying a unitary `U` to the stabilizer subspace of `S` yields the stabilizer subspace of the
conjugated operator set `U S U⁻¹` (`L1103`). -/
theorem map_stabilizerSubspace {n : ℕ} (U : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n)
    (S : Set (QubitSpace n →ₗ[ℂ] QubitSpace n)) :
    (stabilizerSubspace S).map U.toLinearMap =
      stabilizerSubspace ((fun g ↦ U.toLinearMap ∘ₗ g ∘ₗ U.symm.toLinearMap) '' S) := by
  ext ψ
  simp only [Submodule.mem_map, mem_stabilizerSubspace_iff, Set.mem_image, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂, LinearMap.comp_apply]
  refine ⟨fun ⟨φ, hφ, hUφ⟩ g hg ↦ ?_, fun h ↦ ⟨U.symm ψ, fun g hg ↦ U.injective ?_,
    U.apply_symm_apply ψ⟩⟩
  · subst hUφ; change U (g (U.symm (U φ))) = U φ; rw [U.symm_apply_apply, hφ g hg]
  · simpa using h g hg

theorem IsGeneralQuantumEquiv.map_stabilizer {n : ℕ} {Q₁ : Submodule ℂ (QubitSpace n)}
    {S : Set (QubitSpace n →ₗ[ℂ] QubitSpace n)} (U : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n)
    (hQ₁ : Q₁ = stabilizerSubspace S) :
    Q₁.map U.toLinearMap =
      stabilizerSubspace ((fun g ↦ U.toLinearMap ∘ₗ g ∘ₗ U.symm.toLinearMap) '' S) :=
  hQ₁ ▸ map_stabilizerSubspace U S

end GeneralQuantumEquiv

/-! ### 2. CGP Equivalence on `QubitSpace n` and Check-Matrix Row Spaces (`L1113–1135`) -/

section CGPEquivalence

private def bitPerm {n : ℕ} (φ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n → Bool) where
  toFun x := x ∘ φ
  invFun x := x ∘ φ.symm
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

/-- The $n$-qubit permutation unitary $\mathbf{P}_\phi$ acting on computational basis states by
$|t_1 \dots t_n\rangle \mapsto |t_{\phi(1)} \dots t_{\phi(n)}\rangle$ (`L1115–1118`). -/
noncomputable def qubitPermOp {n : ℕ} (φ : Equiv.Perm (Fin n)) :
    QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (bitPerm φ)

@[simp] lemma qubitPermOp_apply {n : ℕ} (φ : Equiv.Perm (Fin n)) (ψ : QubitSpace n)
    (x : Fin n → Bool) : (qubitPermOp φ ψ).ofLp x = ψ.ofLp (x ∘ φ.symm) := by
  simp [qubitPermOp, bitPerm]

@[simp] theorem qubitPermOp_ket {n : ℕ} (φ : Equiv.Perm (Fin n)) (x : Fin n → Bool) :
    qubitPermOp φ (ket x) = ket (x ∘ φ) := by
  rw [qubitPermOp, ket_def, EuclideanSpace.piLpCongrLeft_single]; rfl

@[simp] lemma qubitPermOp_refl (n : ℕ) :
    qubitPermOp (Equiv.refl (Fin n)) = LinearIsometryEquiv.refl ℂ (QubitSpace n) := by
  ext ψ x; simp

@[simp] lemma qubitPermOp_symm {n : ℕ} (φ : Equiv.Perm (Fin n)) :
    (qubitPermOp φ).symm = qubitPermOp φ⁻¹ := by
  ext ψ x; simp [qubitPermOp, bitPerm, Equiv.Perm.inv_def]

lemma qubitPermOp_trans {n : ℕ} (φ₁ φ₂ : Equiv.Perm (Fin n)) :
    (qubitPermOp φ₁).trans (qubitPermOp φ₂) = qubitPermOp (φ₂.trans φ₁) := by
  ext ψ x; simp [Function.comp_def]

/-- Conjugating $X^{\mathbf{u}}$ by $\mathbf{P}_\phi$ permutes the Pauli-$X$ support to
$X^{\mathbf{u} \circ \phi}$ (`L1123`). -/
theorem qubitPermOp_conj_pauliXProd {n : ℕ} (φ : Equiv.Perm (Fin n)) (u : Fin n → ZMod 2) :
    (qubitPermOp φ).toLinearMap ∘ₗ pauliXProd u ∘ₗ (qubitPermOp φ).symm.toLinearMap =
      pauliXProd (u ∘ φ) := by
  refine LinearMap.ext fun ψ ↦ PiLp.ext fun x ↦ ?_
  change (qubitPermOp φ (pauliXProd u ((qubitPermOp φ).symm ψ))).ofLp x =
    (pauliXProd (u ∘ φ) ψ).ofLp x
  rw [qubitPermOp_symm, qubitPermOp_apply, pauliXProd_apply, qubitPermOp_apply, pauliXProd_apply]
  refine congrArg ψ.ofLp (funext fun i ↦ ?_)
  have hinv : (φ⁻¹).symm = φ := rfl
  simp [hinv]

/-- Conjugating $Z^{\mathbf{v}}$ by $\mathbf{P}_\phi$ permutes the Pauli-$Z$ support to
$Z^{\mathbf{v} \circ \phi}$ (`L1123`). -/
theorem qubitPermOp_conj_pauliZProd {n : ℕ} (φ : Equiv.Perm (Fin n)) (v : Fin n → ZMod 2) :
    (qubitPermOp φ).toLinearMap ∘ₗ pauliZProd v ∘ₗ (qubitPermOp φ).symm.toLinearMap =
      pauliZProd (v ∘ φ) := by
  refine LinearMap.ext fun ψ ↦ PiLp.ext fun x ↦ ?_
  change (qubitPermOp φ (pauliZProd v ((qubitPermOp φ).symm ψ))).ofLp x =
    (pauliZProd (v ∘ φ) ψ).ofLp x
  rw [qubitPermOp_symm, qubitPermOp_apply, pauliZProd_apply, qubitPermOp_apply, pauliZProd_apply]
  have hcomp : (x ∘ φ.symm) ∘ (φ⁻¹).symm = x := funext fun i ↦ by simp [Equiv.Perm.inv_def]
  have hprod : (∏ i : Fin n, if v i ≠ 0 then bitSpin ((x ∘ φ.symm) i) else 1) =
      ∏ j : Fin n, if (v ∘ φ) j ≠ 0 then bitSpin (x j) else 1 := by
    rw [← Equiv.prod_comp φ (fun i ↦ if v i ≠ 0 then bitSpin ((x ∘ φ.symm) i) else 1)]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp
  rw [hcomp, hprod]

/-- Hilbert-space CGP equivalence $\mathcal{Q}_2 = \mathbf{P}_\phi(\mathcal{Q}_1)$ induced by a
qubit permutation $\phi \in \mathfrak{S}_n$ (`L1113–1118`, ). -/
def IsHilbertCGPEquiv {n : ℕ} (Q₁ Q₂ : Submodule ℂ (QubitSpace n)) : Prop :=
  ∃ φ : Equiv.Perm (Fin n), Q₁.map (qubitPermOp φ).toLinearMap = Q₂

lemma isHilbertCGPEquiv_def {n : ℕ} (Q₁ Q₂ : Submodule ℂ (QubitSpace n)) :
    IsHilbertCGPEquiv Q₁ Q₂ ↔
      ∃ φ : Equiv.Perm (Fin n), Q₁.map (qubitPermOp φ).toLinearMap = Q₂ := Iff.rfl

theorem IsHilbertCGPEquiv.isGeneralQuantumEquiv {n : ℕ} {Q₁ Q₂ : Submodule ℂ (QubitSpace n)}
    (h : IsHilbertCGPEquiv Q₁ Q₂) : IsGeneralQuantumEquiv Q₁ Q₂ :=
  let ⟨φ, hφ⟩ := h; ⟨qubitPermOp φ, hφ⟩

@[refl] theorem IsHilbertCGPEquiv.refl {n : ℕ} (Q : Submodule ℂ (QubitSpace n)) :
    IsHilbertCGPEquiv Q Q :=
  ⟨Equiv.refl (Fin n), by rw [qubitPermOp_refl]; exact Submodule.map_id Q⟩

@[symm] theorem IsHilbertCGPEquiv.symm {n : ℕ} {Q₁ Q₂ : Submodule ℂ (QubitSpace n)}
    (h : IsHilbertCGPEquiv Q₁ Q₂) : IsHilbertCGPEquiv Q₂ Q₁ := by
  obtain ⟨φ, rfl⟩ := h; refine ⟨φ⁻¹, ?_⟩
  rw [← qubitPermOp_symm, ← Submodule.map_comp,
    show (qubitPermOp φ).symm.toLinearMap ∘ₗ (qubitPermOp φ).toLinearMap = LinearMap.id from
      LinearMap.ext (qubitPermOp φ).symm_apply_apply, Submodule.map_id]

@[trans] theorem IsHilbertCGPEquiv.trans {n : ℕ} {Q₁ Q₂ Q₃ : Submodule ℂ (QubitSpace n)}
    (h₁₂ : IsHilbertCGPEquiv Q₁ Q₂) (h₂₃ : IsHilbertCGPEquiv Q₂ Q₃) :
    IsHilbertCGPEquiv Q₁ Q₃ := by
  obtain ⟨φ₁, rfl⟩ := h₁₂; obtain ⟨φ₂, rfl⟩ := h₂₃
  exact ⟨φ₂.trans φ₁, by rw [← qubitPermOp_trans, ← Submodule.map_comp]; rfl⟩

/-- Check-matrix CSS graph-preserving (CGP) equivalence (`L1127–1134`): existence of a coordinate
bijection `e : ι₁ ≃ ι₂` simultaneously carrying the $X$-check row space of `H_X₁` onto that of
`H_X₂` and the $Z$-check row space of `H_Z₁` onto that of `H_Z₂`. -/
def IsCGPEquiv {mX₁ mZ₁ ι₁ mX₂ mZ₂ ι₂ : Type*}
    (H_X₁ : Matrix mX₁ ι₁ (ZMod 2)) (H_Z₁ : Matrix mZ₁ ι₁ (ZMod 2))
    (H_X₂ : Matrix mX₂ ι₂ (ZMod 2)) (H_Z₂ : Matrix mZ₂ ι₂ (ZMod 2)) : Prop :=
  ∃ e : ι₁ ≃ ι₂,
    (Submodule.span (ZMod 2) (Set.range H_X₁.row)).map
        (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.symm).toLinearMap =
      Submodule.span (ZMod 2) (Set.range H_X₂.row) ∧
    (Submodule.span (ZMod 2) (Set.range H_Z₁.row)).map
        (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.symm).toLinearMap =
      Submodule.span (ZMod 2) (Set.range H_Z₂.row)

lemma isCGPEquiv_def {mX₁ mZ₁ ι₁ mX₂ mZ₂ ι₂ : Type*}
    (H_X₁ : Matrix mX₁ ι₁ (ZMod 2)) (H_Z₁ : Matrix mZ₁ ι₁ (ZMod 2))
    (H_X₂ : Matrix mX₂ ι₂ (ZMod 2)) (H_Z₂ : Matrix mZ₂ ι₂ (ZMod 2)) :
    IsCGPEquiv H_X₁ H_Z₁ H_X₂ H_Z₂ ↔
      ∃ e : ι₁ ≃ ι₂,
        (Submodule.span (ZMod 2) (Set.range H_X₁.row)).map
            (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.symm).toLinearMap =
          Submodule.span (ZMod 2) (Set.range H_X₂.row) ∧
        (Submodule.span (ZMod 2) (Set.range H_Z₁.row)).map
            (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.symm).toLinearMap =
          Submodule.span (ZMod 2) (Set.range H_Z₂.row) := Iff.rfl

/-- For finite check-row index types, `IsCGPEquiv` is equivalent to simultaneous coordinate
relabelling of `Matrix.generatedBy` (`L1129–1134`). -/
theorem isCGPEquiv_iff_generatedBy {mX₁ mZ₁ ι₁ mX₂ mZ₂ ι₂ : Type*}
    [Fintype mX₁] [Fintype mZ₁] [Fintype mX₂] [Fintype mZ₂]
    (H_X₁ : Matrix mX₁ ι₁ (ZMod 2)) (H_Z₁ : Matrix mZ₁ ι₁ (ZMod 2))
    (H_X₂ : Matrix mX₂ ι₂ (ZMod 2)) (H_Z₂ : Matrix mZ₂ ι₂ (ZMod 2)) :
    IsCGPEquiv H_X₁ H_Z₁ H_X₂ H_Z₂ ↔
      ∃ e : ι₁ ≃ ι₂,
        H_X₁.generatedBy.map (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.symm).toLinearMap =
          H_X₂.generatedBy ∧
        H_Z₁.generatedBy.map (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.symm).toLinearMap =
          H_Z₂.generatedBy := by
  simp_rw [isCGPEquiv_def, Matrix.generatedBy_eq_span_rows]

theorem IsCGPEquiv.refl {mX mZ ι : Type*}
    (H_X : Matrix mX ι (ZMod 2)) (H_Z : Matrix mZ ι (ZMod 2)) : IsCGPEquiv H_X H_Z H_X H_Z :=
  ⟨Equiv.refl ι, by simp, by simp⟩

theorem IsCGPEquiv.symm {mX₁ mZ₁ ι₁ mX₂ mZ₂ ι₂ : Type*}
    {H_X₁ : Matrix mX₁ ι₁ (ZMod 2)} {H_Z₁ : Matrix mZ₁ ι₁ (ZMod 2)}
    {H_X₂ : Matrix mX₂ ι₂ (ZMod 2)} {H_Z₂ : Matrix mZ₂ ι₂ (ZMod 2)}
    (h : IsCGPEquiv H_X₁ H_Z₁ H_X₂ H_Z₂) : IsCGPEquiv H_X₂ H_Z₂ H_X₁ H_Z₁ := by
  obtain ⟨e, hX, hZ⟩ := h; refine ⟨e.symm, ?_, ?_⟩
  · have hX' := (Submodule.map_symm_eq_iff (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.symm)).2 hX
    rwa [LinearEquiv.funCongrLeft_symm] at hX'
  · have hZ' := (Submodule.map_symm_eq_iff (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.symm)).2 hZ
    rwa [LinearEquiv.funCongrLeft_symm] at hZ'

theorem IsCGPEquiv.trans {mX₁ mZ₁ ι₁ mX₂ mZ₂ ι₂ mX₃ mZ₃ ι₃ : Type*}
    {H_X₁ : Matrix mX₁ ι₁ (ZMod 2)} {H_Z₁ : Matrix mZ₁ ι₁ (ZMod 2)}
    {H_X₂ : Matrix mX₂ ι₂ (ZMod 2)} {H_Z₂ : Matrix mZ₂ ι₂ (ZMod 2)}
    {H_X₃ : Matrix mX₃ ι₃ (ZMod 2)} {H_Z₃ : Matrix mZ₃ ι₃ (ZMod 2)}
    (h₁₂ : IsCGPEquiv H_X₁ H_Z₁ H_X₂ H_Z₂) (h₂₃ : IsCGPEquiv H_X₂ H_Z₂ H_X₃ H_Z₃) :
    IsCGPEquiv H_X₁ H_Z₁ H_X₃ H_Z₃ := by
  obtain ⟨e₁, hX₁, hZ₁⟩ := h₁₂; obtain ⟨e₂, hX₂, hZ₂⟩ := h₂₃
  refine ⟨e₁.trans e₂, ?_, ?_⟩ <;>
    rw [Equiv.symm_trans, LinearEquiv.funCongrLeft_comp, LinearEquiv.coe_trans, Submodule.map_comp]
  · rw [hX₁, hX₂]
  · rw [hZ₁, hZ₂]

theorem IsCGPEquiv.isPermutationEquivalent_X {mX₁ mZ₁ ι₁ mX₂ mZ₂ ι₂ : Type*}
    [Fintype mX₁] [Fintype mX₂] {H_X₁ : Matrix mX₁ ι₁ (ZMod 2)} {H_Z₁ : Matrix mZ₁ ι₁ (ZMod 2)}
    {H_X₂ : Matrix mX₂ ι₂ (ZMod 2)} {H_Z₂ : Matrix mZ₂ ι₂ (ZMod 2)}
    (h : IsCGPEquiv H_X₁ H_Z₁ H_X₂ H_Z₂) :
    TauCeti.IsPermutationEquivalent H_X₁.generatedBy H_X₂.generatedBy := by
  obtain ⟨e, hX, _⟩ := h
  rw [TauCeti.isPermutationEquivalent_iff, Matrix.generatedBy_eq_span_rows,
    Matrix.generatedBy_eq_span_rows]
  exact ⟨e, hX⟩

theorem IsCGPEquiv.isPermutationEquivalent_Z {mX₁ mZ₁ ι₁ mX₂ mZ₂ ι₂ : Type*}
    [Fintype mZ₁] [Fintype mZ₂] {H_X₁ : Matrix mX₁ ι₁ (ZMod 2)} {H_Z₁ : Matrix mZ₁ ι₁ (ZMod 2)}
    {H_X₂ : Matrix mX₂ ι₂ (ZMod 2)} {H_Z₂ : Matrix mZ₂ ι₂ (ZMod 2)}
    (h : IsCGPEquiv H_X₁ H_Z₁ H_X₂ H_Z₂) :
    TauCeti.IsPermutationEquivalent H_Z₁.generatedBy H_Z₂.generatedBy := by
  obtain ⟨e, _, hZ⟩ := h
  rw [TauCeti.isPermutationEquivalent_iff, Matrix.generatedBy_eq_span_rows,
    Matrix.generatedBy_eq_span_rows]
  exact ⟨e, hZ⟩

private lemma checkedBy_map_of_generatedBy_map {m₁ m₂ ι₁ ι₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype ι₁] [Fintype ι₂]
    {H₁ : Matrix m₁ ι₁ (ZMod 2)} {H₂ : Matrix m₂ ι₂ (ZMod 2)} {e : ι₁ ≃ ι₂}
    (h : H₁.generatedBy.map (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.symm).toLinearMap =
      H₂.generatedBy) :
    H₁.checkedBy.map (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.symm).toLinearMap =
      H₂.checkedBy := by
  rw [← Matrix.checkedBy_submatrix_equiv]
  exact Matrix.checkedBy_eq_of_generatedBy_eq (by rwa [Matrix.generatedBy_submatrix_equiv])

/-- CGP-equivalent CSS check-matrix pairs have equal logical dimension (`L1123`). -/
theorem IsCGPEquiv.logicalDim_eq {mX₁ mZ₁ ι₁ mX₂ mZ₂ ι₂ : Type*}
    [Finite mX₁] [Finite mZ₁] [Finite mX₂] [Finite mZ₂] [Fintype ι₁] [Fintype ι₂]
    {H_X₁ : Matrix mX₁ ι₁ (ZMod 2)} {H_Z₁ : Matrix mZ₁ ι₁ (ZMod 2)}
    {H_X₂ : Matrix mX₂ ι₂ (ZMod 2)} {H_Z₂ : Matrix mZ₂ ι₂ (ZMod 2)}
    (h : IsCGPEquiv H_X₁ H_Z₁ H_X₂ H_Z₂) :
    (cssCode H_X₁ H_Z₁).logicalDim = (cssCode H_X₂ H_Z₂).logicalDim := by
  obtain ⟨e, hX, hZ⟩ := h
  have hrkX : H_X₁.rank = H_X₂.rank := by
    rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row, ← hX,
      LinearEquiv.finrank_map_eq]
  have hrkZ : H_Z₁.rank = H_Z₂.rank := by
    rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row, ← hZ,
      LinearEquiv.finrank_map_eq]
  rw [cssCode_logicalDim, cssCode_logicalDim, Fintype.card_congr e, hrkX, hrkZ]

private lemma zDistENat_eq_of_generatedBy_map {m₁ m₂ n₁ n₂ ι₁ ι₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂] [Fintype ι₁] [Fintype ι₂]
    {H₁ : Matrix m₁ ι₁ (ZMod 2)} {G₁ : Matrix n₁ ι₁ (ZMod 2)}
    {H₂ : Matrix m₂ ι₂ (ZMod 2)} {G₂ : Matrix n₂ ι₂ (ZMod 2)} {e : ι₁ ≃ ι₂}
    (hH : H₁.generatedBy.map (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.symm).toLinearMap =
      H₂.generatedBy)
    (hG : G₁.generatedBy.map (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.symm).toLinearMap =
      G₂.generatedBy) :
    (cssCode H₁ G₁).zDistENat = (cssCode H₂ G₂).zDistENat := by
  rw [QuantumCoding.CSSCode.zDistENat_def, QuantumCoding.CSSCode.zDistENat_def]
  simp only [QuantumCoding.CSSCode.zNormalizerCode_def, QuantumCoding.CSSCode.zStabilizerCode_def,
    cssCode_hX, cssCode_hZ, ← checkedBy_map_of_generatedBy_map hH, ← hG]
  congr 1; ext d
  simp only [Set.mem_image, Set.mem_sdiff, SetLike.mem_coe, Submodule.mem_map,
    LinearEquiv.coe_coe, LinearEquiv.funCongrLeft_apply]
  refine ⟨fun ⟨c, ⟨hc1, hc2⟩, hd⟩ ↦ ⟨c ∘ e.symm, ⟨⟨c, hc1, rfl⟩, fun ⟨y, hyG, hyEq⟩ ↦
      hc2 ((funext fun i ↦ by simpa using congrFun hyEq (e i) : y = c) ▸ hyG)⟩,
      hd ▸ congrArg Nat.cast (Equiv.hammingNorm_comp e.symm c)⟩, ?_⟩
  rintro ⟨_, ⟨⟨c, hc1, rfl⟩, hc2⟩, rfl⟩
  exact ⟨c, ⟨hc1, fun hcG ↦ hc2 ⟨c, hcG, rfl⟩⟩,
    congrArg Nat.cast (Equiv.hammingNorm_comp e.symm c).symm⟩

/-- CGP-equivalent CSS check-matrix pairs have equal $Z$-distance (`L1123`). -/
theorem IsCGPEquiv.zDist_eq {mX₁ mZ₁ ι₁ mX₂ mZ₂ ι₂ : Type*}
    [Finite mX₁] [Fintype mZ₁] [Finite mX₂] [Fintype mZ₂] [Fintype ι₁] [Fintype ι₂]
    {H_X₁ : Matrix mX₁ ι₁ (ZMod 2)} {H_Z₁ : Matrix mZ₁ ι₁ (ZMod 2)}
    {H_X₂ : Matrix mX₂ ι₂ (ZMod 2)} {H_Z₂ : Matrix mZ₂ ι₂ (ZMod 2)}
    (h : IsCGPEquiv H_X₁ H_Z₁ H_X₂ H_Z₂) :
    (cssCode H_X₁ H_Z₁).zDist = (cssCode H_X₂ H_Z₂).zDist := by
  let _ := Fintype.ofFinite mX₁; let _ := Fintype.ofFinite mX₂
  obtain ⟨e, hX, hZ⟩ := (isCGPEquiv_iff_generatedBy H_X₁ H_Z₁ H_X₂ H_Z₂).mp h
  rw [QuantumCoding.CSSCode.zDist_def, QuantumCoding.CSSCode.zDist_def,
    zDistENat_eq_of_generatedBy_map hX hZ]

/-- CGP-equivalent CSS check-matrix pairs have equal $X$-distance (`L1123`). -/
theorem IsCGPEquiv.xDist_eq {mX₁ mZ₁ ι₁ mX₂ mZ₂ ι₂ : Type*}
    [Fintype mX₁] [Finite mZ₁] [Fintype mX₂] [Finite mZ₂] [Fintype ι₁] [Fintype ι₂]
    {H_X₁ : Matrix mX₁ ι₁ (ZMod 2)} {H_Z₁ : Matrix mZ₁ ι₁ (ZMod 2)}
    {H_X₂ : Matrix mX₂ ι₂ (ZMod 2)} {H_Z₂ : Matrix mZ₂ ι₂ (ZMod 2)}
    (h : IsCGPEquiv H_X₁ H_Z₁ H_X₂ H_Z₂) :
    (cssCode H_X₁ H_Z₁).xDist = (cssCode H_X₂ H_Z₂).xDist := by
  let _ := Fintype.ofFinite mZ₁; let _ := Fintype.ofFinite mZ₂
  obtain ⟨e, hX, hZ⟩ := (isCGPEquiv_iff_generatedBy H_X₁ H_Z₁ H_X₂ H_Z₂).mp h
  rw [cssCode_xDist_eq_zDist_swap, cssCode_xDist_eq_zDist_swap,
    QuantumCoding.CSSCode.zDist_def, QuantumCoding.CSSCode.zDist_def,
    zDistENat_eq_of_generatedBy_map hZ hX]

/-- CGP-equivalent CSS check-matrix pairs have equal minimum distance (`L1123`). -/
theorem IsCGPEquiv.dist_eq {mX₁ mZ₁ ι₁ mX₂ mZ₂ ι₂ : Type*}
    [Fintype mX₁] [Fintype mZ₁] [Fintype mX₂] [Fintype mZ₂] [Fintype ι₁] [Fintype ι₂]
    {H_X₁ : Matrix mX₁ ι₁ (ZMod 2)} {H_Z₁ : Matrix mZ₁ ι₁ (ZMod 2)}
    {H_X₂ : Matrix mX₂ ι₂ (ZMod 2)} {H_Z₂ : Matrix mZ₂ ι₂ (ZMod 2)}
    (h : IsCGPEquiv H_X₁ H_Z₁ H_X₂ H_Z₂) :
    (cssCode H_X₁ H_Z₁).dist = (cssCode H_X₂ H_Z₂).dist := by
  rw [cssCode_dist, cssCode_dist, h.xDist_eq, h.zDist_eq]

/-- Reindexing rows of `H_X`, rows of `H_Z`, and shared physical columns via equivalences yields a
CGP-equivalent check-matrix pair. -/
theorem IsCGPEquiv.submatrix_equiv {mX mZ mX' mZ' ι ι' : Type*}
    (H_X : Matrix mX ι (ZMod 2)) (H_Z : Matrix mZ ι (ZMod 2))
    (eX : mX' ≃ mX) (eZ : mZ' ≃ mZ) (eC : ι' ≃ ι) :
    IsCGPEquiv (H_X.submatrix eX eC) (H_Z.submatrix eZ eC) H_X H_Z :=
  ⟨eC, map_span_row_submatrix H_X eX eC, map_span_row_submatrix H_Z eZ eC⟩

/-- Every two-term Generalized Bicycle code $GB(1 + X^a, 1 + X^b, n)$ is CGP-equivalent to the
cyclic Cayley CSS code $CSS(\mathbb{Z}/n\mathbb{Z}, \bar{a}, \bar{b})$ (`L493–501`). -/
theorem gbTwoTerm_isCGPEquiv_cayley (n : ℕ) [NeZero n] (a b : ℕ) :
    IsCGPEquiv (gbHX n (1 + X ^ a) (1 + X ^ b)) (gbHZ n (1 + X ^ a) (1 + X ^ b))
      (cayleyHX (ZMod n) (a : ZMod n) (b : ZMod n))
      (cayleyHZ (ZMod n) (a : ZMod n) (b : ZMod n)) := by
  rcases gbTwoTerm_eq_cayley_submatrix n a b with ⟨hX, hZ⟩; rw [hX, hZ]
  exact IsCGPEquiv.submatrix_equiv _ _ (finEquivZMod n) (finEquivZMod n)
    (Equiv.sumCongr (finEquivZMod n) (finEquivZMod n))

theorem gbOnePlusX_isCGPEquiv_cayley (n : ℕ) [NeZero n] (α : ℕ) :
    IsCGPEquiv (gbHX n (1 + X) (1 + X ^ α)) (gbHZ n (1 + X) (1 + X ^ α))
      (cayleyHX (ZMod n) (1 : ZMod n) (α : ZMod n))
      (cayleyHZ (ZMod n) (1 : ZMod n) (α : ZMod n)) := by
  rw [show (1 + X : (ZMod 2)[X]) = 1 + X ^ 1 by rw [pow_one]]
  simpa using gbTwoTerm_isCGPEquiv_cayley n 1 α

private lemma generatedBy_mul_permMatrix {m : Type*} [Fintype m] {n : ℕ}
    (M : Matrix m (Fin n) (ZMod 2)) (σ : Equiv.Perm (Fin n)) :
    (M * σ.permMatrix (ZMod 2)).generatedBy =
      M.generatedBy.map (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) σ.symm).toLinearMap := by
  ext v
  simp only [Matrix.mem_generatedBy_iff, Submodule.mem_map, LinearEquiv.coe_coe,
    LinearEquiv.funCongrLeft_apply]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨a ᵥ* M, ⟨a, rfl⟩, ha ▸ by
      rw [← Matrix.vecMul_vecMul, Matrix.vecMul_permMatrix]; rfl⟩,
    fun ⟨_, ⟨a, ha⟩, hv⟩ ↦ ⟨a, by
      rw [← hv, ← ha, ← Matrix.vecMul_vecMul, Matrix.vecMul_permMatrix]; rfl⟩⟩

/-- Matrix-form characterization of check-matrix CGP equivalence on `Fin n` (`L1129–1134`):
$\mathrm{rs}(\mathbf{H}_X') = \mathrm{rs}(\mathbf{H}_X \mathbf{Q})$ and
$\mathrm{rs}(\mathbf{H}_Z') = \mathrm{rs}(\mathbf{H}_Z \mathbf{Q})$ for an $n \times n$ permutation
matrix $\mathbf{Q}$. -/
theorem isCGPEquiv_fin_iff_exists_permMatrix {mX₁ mZ₁ mX₂ mZ₂ : Type*}
    [Fintype mX₁] [Fintype mZ₁] [Fintype mX₂] [Fintype mZ₂] {n : ℕ}
    (H_X₁ : Matrix mX₁ (Fin n) (ZMod 2)) (H_Z₁ : Matrix mZ₁ (Fin n) (ZMod 2))
    (H_X₂ : Matrix mX₂ (Fin n) (ZMod 2)) (H_Z₂ : Matrix mZ₂ (Fin n) (ZMod 2)) :
    IsCGPEquiv H_X₁ H_Z₁ H_X₂ H_Z₂ ↔
      ∃ σ : Equiv.Perm (Fin n),
        H_X₂.generatedBy = (H_X₁ * σ.permMatrix (ZMod 2)).generatedBy ∧
        H_Z₂.generatedBy = (H_Z₁ * σ.permMatrix (ZMod 2)).generatedBy := by
  rw [isCGPEquiv_iff_generatedBy]
  exact ⟨fun ⟨e, hX, hZ⟩ ↦ ⟨e, by rw [generatedBy_mul_permMatrix, hX],
      by rw [generatedBy_mul_permMatrix, hZ]⟩,
    fun ⟨σ, hX, hZ⟩ ↦ ⟨σ, by rw [← generatedBy_mul_permMatrix, hX],
      by rw [← generatedBy_mul_permMatrix, hZ]⟩⟩

private lemma mul_permMatrix_row {m : Type*} {n : ℕ} (M : Matrix m (Fin n) (ZMod 2))
    (φ : Equiv.Perm (Fin n)) (r : m) :
    (M * (φ⁻¹).permMatrix (ZMod 2)).row r = M.row r ∘ φ := by
  change M.row r ᵥ* (φ⁻¹).permMatrix (ZMod 2) = M.row r ∘ φ
  rw [Matrix.vecMul_permMatrix, Equiv.Perm.inv_def, Equiv.symm_symm]

private lemma map_qubitPermOp_cssCodespace {mX mZ : Type*} {n : ℕ}
    (H_X : Matrix mX (Fin n) (ZMod 2)) (H_Z : Matrix mZ (Fin n) (ZMod 2)) (φ : Equiv.Perm (Fin n)) :
    (cssCode H_X H_Z).cssCodespace.map (qubitPermOp φ).toLinearMap =
      (cssCode (H_X * (φ⁻¹).permMatrix (ZMod 2))
        (H_Z * (φ⁻¹).permMatrix (ZMod 2))).cssCodespace := by
  rw [cssCodespace_eq_stabilizerSubspace, cssCodespace_eq_stabilizerSubspace,
    map_stabilizerSubspace, Set.image_union]
  congr 1; congr 1
  · ext T; simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and,
      qubitPermOp_conj_pauliXProd, mul_permMatrix_row]
  · ext T; simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and,
      qubitPermOp_conj_pauliZProd, mul_permMatrix_row]

/-- Check-matrix CGP equivalence on `Fin n` implies Hilbert-space CGP equivalence of the
corresponding CSS codespaces (`L1127–1134`). -/
theorem isHilbertCGPEquiv_cssCodespace_of_isCGPEquiv {mX₁ mZ₁ mX₂ mZ₂ : Type*}
    [Finite mX₁] [Finite mZ₁] [Finite mX₂] [Finite mZ₂] {n : ℕ}
    {H_X₁ : Matrix mX₁ (Fin n) (ZMod 2)} {H_Z₁ : Matrix mZ₁ (Fin n) (ZMod 2)}
    {H_X₂ : Matrix mX₂ (Fin n) (ZMod 2)} {H_Z₂ : Matrix mZ₂ (Fin n) (ZMod 2)}
    (h : IsCGPEquiv H_X₁ H_Z₁ H_X₂ H_Z₂) :
    IsHilbertCGPEquiv (cssCode H_X₁ H_Z₁).cssCodespace (cssCode H_X₂ H_Z₂).cssCodespace := by
  let _ := Fintype.ofFinite mX₁; let _ := Fintype.ofFinite mZ₁
  let _ := Fintype.ofFinite mX₂; let _ := Fintype.ofFinite mZ₂
  obtain ⟨σ, hX, hZ⟩ := (isCGPEquiv_fin_iff_exists_permMatrix H_X₁ H_Z₁ H_X₂ H_Z₂).mp h
  refine ⟨σ⁻¹, ?_⟩; rw [map_qubitPermOp_cssCodespace, inv_inv]
  rw [cssCodespace_eq_cssCodeSpace, cssCodespace_eq_cssCodeSpace,
    QuantumCoding.CSSCode.xStabilizerCode_def, QuantumCoding.CSSCode.zStabilizerCode_def,
    QuantumCoding.CSSCode.xStabilizerCode_def, QuantumCoding.CSSCode.zStabilizerCode_def,
    cssCode_hX, cssCode_hZ, cssCode_hX, cssCode_hZ, hX, hZ]

private lemma zmodToBool_inj {n : ℕ} {a b : Fin n → ZMod 2}
    (h : (fun i ↦ decide (a i ≠ 0)) = (fun i ↦ decide (b i ≠ 0))) : a = b := by
  ext i
  have hi := congrFun h i
  rcases zmod2_cases (a i) with ha | ha <;> rcases zmod2_cases (b i) with hb | hb <;>
    simp [ha, hb] at hi ⊢

private noncomputable def cssCosetWitness {mX : Type*} [Fintype mX] {n : ℕ}
    (H_X : Matrix mX (Fin n) (ZMod 2)) (x : Fin n → ZMod 2) : QubitSpace n := by
  classical
  exact ∑ g ∈ Finset.univ.filter (fun g : Fin n → ZMod 2 ↦ g ∈ H_X.generatedBy),
    ket (fun i ↦ decide ((x + g) i ≠ 0))

private lemma cssCosetWitness_ofLp {mX : Type*} [Fintype mX] {n : ℕ}
    (H_X : Matrix mX (Fin n) (ZMod 2)) (x y : Fin n → ZMod 2) :
    (cssCosetWitness H_X x).ofLp (fun i ↦ decide (y i ≠ 0)) =
      by classical exact if y - x ∈ H_X.generatedBy then 1 else 0 := by
  classical
  rw [cssCosetWitness, WithLp.ofLp_sum, Finset.sum_apply]
  by_cases hmem : y - x ∈ H_X.generatedBy
  · rw [Finset.sum_eq_single (y - x)]
    · rw [ket_apply, add_sub_cancel, ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hmem))]
    · intro g _ hne
      rw [ket_apply]
      exact ite_eq_right_iff.mpr fun hEq ↦ False.elim <| hne <| by
        rw [zmodToBool_inj hEq, add_sub_cancel_left]
    · exact fun hnot ↦ False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩))
  · rw [Finset.sum_eq_zero]
    · exact (ite_eq_right_iff.mpr (fun h ↦ False.elim (hmem h))).symm
    · intro g hg
      rw [ket_apply]
      exact ite_eq_right_iff.mpr fun hEq ↦ False.elim <| hmem <| by
        rw [zmodToBool_inj hEq, add_sub_cancel_left]; exact (Finset.mem_filter.mp hg).2

private lemma cssCosetWitness_mem_cssCodespace {mX mZ : Type*} [Fintype mX] [Finite mZ] {n : ℕ}
    {H_X : Matrix mX (Fin n) (ZMod 2)} {H_Z : Matrix mZ (Fin n) (ZMod 2)}
    (horth : H_X * H_Zᵀ = 0) {x : Fin n → ZMod 2} (hx : x ∈ H_Z.checkedBy) :
    cssCosetWitness H_X x ∈ (cssCode H_X H_Z).cssCodespace := by
  classical
  let _ := Fintype.ofFinite mZ
  have hGK : H_X.generatedBy ≤ H_Z.checkedBy := by
    rw [Matrix.generatedBy_le_checkedBy_iff]
    simpa [Matrix.transpose_mul] using congrArg Matrix.transpose horth
  rw [QuantumCoding.CSSCode.mem_cssCodespace_iff]
  simp only [cssCode_hX, cssCode_hZ]
  refine ⟨fun j ↦ ?_, fun k ↦ ?_⟩
  · simp only [cssCosetWitness, map_sum, pauliXProd_ket_decide]
    refine Finset.sum_bij (fun g _ ↦ g + H_X.row j) ?_ ?_ ?_ ?_
    · intro g hg
      rw [Finset.mem_filter] at hg ⊢
      exact ⟨Finset.mem_univ _, H_X.generatedBy.add_mem hg.2 (Matrix.row_mem_generatedBy H_X j)⟩
    · intro g₁ _ g₂ _ hEq; exact add_right_cancel hEq
    · intro g hg
      rw [Finset.mem_filter] at hg
      refine ⟨g - H_X.row j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        H_X.generatedBy.sub_mem hg.2 (Matrix.row_mem_generatedBy H_X j)⟩, sub_add_cancel _ _⟩
    · intro g _; rw [add_assoc]
  · simp only [cssCosetWitness, map_sum, pauliZProd_ket_decide]
    refine Finset.sum_congr rfl fun g hg ↦ ?_
    have hgK : g ∈ H_Z.checkedBy := hGK (Finset.mem_filter.mp hg).2
    have hdot : H_Z.row k ⬝ᵥ (x + g) = 0 := by
      have hmul := Matrix.mem_checkedBy_iff.mp (H_Z.checkedBy.add_mem hx hgK)
      simpa [Matrix.mulVec, Matrix.row] using congrFun hmul k
    simp [hdot]

private lemma pauliXProd_cssCosetWitness {mX : Type*} [Fintype mX] {n : ℕ}
    (H_X : Matrix mX (Fin n) (ZMod 2)) (u x : Fin n → ZMod 2) :
    pauliXProd u (cssCosetWitness H_X x) = cssCosetWitness H_X (x + u) := by
  classical
  simp only [cssCosetWitness, map_sum, pauliXProd_ket_decide]
  exact Finset.sum_congr rfl fun g _ ↦ by rw [add_right_comm]

private lemma mem_generatedBy_iff_forall_cssCodespace_X {mX mZ : Type*}
    [Fintype mX] [Finite mZ] {n : ℕ}
    {H_X : Matrix mX (Fin n) (ZMod 2)} {H_Z : Matrix mZ (Fin n) (ZMod 2)}
    (horth : H_X * H_Zᵀ = 0) (u : Fin n → ZMod 2) :
    u ∈ H_X.generatedBy ↔ ∀ ψ ∈ (cssCode H_X H_Z).cssCodespace, pauliXProd u ψ = ψ := by
  classical
  let _ := Fintype.ofFinite mZ
  refine ⟨fun hu ψ hψ ↦
      (cssCode H_X H_Z).pauliXProd_eq_self_of_mem_cssCodespace hψ (by
        rwa [QuantumCoding.CSSCode.xStabilizerCode_def, cssCode_hX]), fun h ↦ ?_⟩
  have hst := h (cssCosetWitness H_X 0)
    (cssCosetWitness_mem_cssCodespace horth H_Z.checkedBy.zero_mem)
  rw [pauliXProd_cssCosetWitness, zero_add] at hst
  have heval := congrArg (fun φ : QubitSpace n ↦ φ.ofLp (fun i ↦ decide (u i ≠ 0))) hst
  rw [cssCosetWitness_ofLp, cssCosetWitness_ofLp, sub_self, sub_zero,
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h H_X.generatedBy.zero_mem))] at heval
  split_ifs at heval with hmem
  · exact hmem
  · exact absurd heval one_ne_zero

private lemma mem_generatedBy_iff_forall_cssCodespace_Z {mX mZ : Type*}
    [Finite mX] [Fintype mZ] {n : ℕ}
    {H_X : Matrix mX (Fin n) (ZMod 2)} {H_Z : Matrix mZ (Fin n) (ZMod 2)}
    (horth : H_X * H_Zᵀ = 0) (v : Fin n → ZMod 2) :
    v ∈ H_Z.generatedBy ↔ ∀ ψ ∈ (cssCode H_X H_Z).cssCodespace, pauliZProd v ψ = ψ := by
  classical
  let _ := Fintype.ofFinite mX
  refine ⟨fun hv ψ hψ ↦
      (cssCode H_X H_Z).pauliZProd_eq_self_of_mem_cssCodespace hψ (by
        rwa [QuantumCoding.CSSCode.zStabilizerCode_def, cssCode_hZ]), fun h ↦ ?_⟩
  rw [← Submodule.euclideanDual_euclideanDual (K := ZMod 2) H_Z.generatedBy,
    ← Matrix.checkedBy_eq_euclideanDual_generatedBy, Submodule.mem_euclideanDual']
  intro x hx
  have hst := h (cssCosetWitness H_X x) (cssCosetWitness_mem_cssCodespace horth hx)
  have heval := congrArg (fun φ : QubitSpace n ↦ φ.ofLp (fun i ↦ decide (x i ≠ 0))) hst
  have hlhs : (pauliZProd v (cssCosetWitness H_X x)).ofLp (fun i ↦ decide (x i ≠ 0)) =
      if v ⬝ᵥ x = 0 then (1 : ℂ) else -1 := by
    simp only [cssCosetWitness, map_sum, pauliZProd_ket_decide]
    rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single (0 : Fin n → ZMod 2)]
    · rw [PiLp.smul_apply, smul_eq_mul, ket_apply, add_zero,
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)), mul_one]
    · intro g _ hg0
      have hne : (fun i ↦ decide (x i ≠ 0)) ≠ (fun i ↦ decide ((x + g) i ≠ 0)) := fun hEq ↦
        hg0 (add_eq_left.mp (zmodToBool_inj hEq).symm)
      rw [PiLp.smul_apply, smul_eq_mul, ket_apply,
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h)), mul_zero]
    · intro hnot
      exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, H_X.generatedBy.zero_mem⟩))
  rw [hlhs, cssCosetWitness_ofLp, sub_self,
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h H_X.generatedBy.zero_mem))] at heval
  rcases zmod2_cases (v ⬝ᵥ x) with h0 | h1
  · exact h0
  · simp only [h1, one_ne_zero, ↓reduceIte] at heval; norm_num at heval

/-- Exact equivalence (`L1127–1134`): for commuting CSS check-matrix pairs on `Fin n`,
Hilbert-space CGP equivalence of `(cssCode _ _).cssCodespace` holds if and only if check-matrix
CGP equivalence `IsCGPEquiv` holds. -/
theorem isHilbertCGPEquiv_cssCodespace_iff_isCGPEquiv {mX₁ mZ₁ mX₂ mZ₂ : Type*}
    [Finite mX₁] [Finite mZ₁] [Finite mX₂] [Finite mZ₂] {n : ℕ}
    {H_X₁ : Matrix mX₁ (Fin n) (ZMod 2)} {H_Z₁ : Matrix mZ₁ (Fin n) (ZMod 2)}
    {H_X₂ : Matrix mX₂ (Fin n) (ZMod 2)} {H_Z₂ : Matrix mZ₂ (Fin n) (ZMod 2)}
    (horth₁ : H_X₁ * H_Z₁ᵀ = 0) (horth₂ : H_X₂ * H_Z₂ᵀ = 0) :
    IsHilbertCGPEquiv (cssCode H_X₁ H_Z₁).cssCodespace (cssCode H_X₂ H_Z₂).cssCodespace ↔
      IsCGPEquiv H_X₁ H_Z₁ H_X₂ H_Z₂ := by
  refine ⟨fun h ↦ ?_, isHilbertCGPEquiv_cssCodespace_of_isCGPEquiv⟩
  let _ := Fintype.ofFinite mX₁; let _ := Fintype.ofFinite mZ₁
  let _ := Fintype.ofFinite mX₂; let _ := Fintype.ofFinite mZ₂
  obtain ⟨φ, hφ⟩ := h; rw [map_qubitPermOp_cssCodespace] at hφ
  let P : Matrix (Fin n) (Fin n) (ZMod 2) := (φ⁻¹).permMatrix (ZMod 2)
  have hPPt : P * Pᵀ = 1 := by
    dsimp only [P]
    rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]
  have horth₁' : (H_X₁ * P) * (H_Z₁ * P)ᵀ = 0 := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc P, hPPt, Matrix.one_mul, horth₁]
  refine (isCGPEquiv_fin_iff_exists_permMatrix _ _ _ _).mpr ⟨φ⁻¹, ?_, ?_⟩
  · ext u; rw [mem_generatedBy_iff_forall_cssCodespace_X horth₂,
      mem_generatedBy_iff_forall_cssCodespace_X horth₁', hφ]
  · ext v; rw [mem_generatedBy_iff_forall_cssCodespace_Z horth₂,
      mem_generatedBy_iff_forall_cssCodespace_Z horth₁', hφ]

/-- Transporting two CGP-equivalent CSS check-matrix pairs onto `Fin n` via any physical qubit
indexings `e₁ : Fin n ≃ ι₁` and `e₂ : Fin n ≃ ι₂` induces Hilbert-space CGP equivalence. -/
theorem IsCGPEquiv.isHilbertCGPEquiv_submatrix {mX₁ mZ₁ ι₁ mX₂ mZ₂ ι₂ : Type*}
    [Finite mX₁] [Finite mZ₁] [Finite mX₂] [Finite mZ₂] {n : ℕ}
    {H_X₁ : Matrix mX₁ ι₁ (ZMod 2)} {H_Z₁ : Matrix mZ₁ ι₁ (ZMod 2)}
    {H_X₂ : Matrix mX₂ ι₂ (ZMod 2)} {H_Z₂ : Matrix mZ₂ ι₂ (ZMod 2)}
    (h : IsCGPEquiv H_X₁ H_Z₁ H_X₂ H_Z₂) (e₁ : Fin n ≃ ι₁) (e₂ : Fin n ≃ ι₂) :
    IsHilbertCGPEquiv
      (cssCode (H_X₁.submatrix id e₁) (H_Z₁.submatrix id e₁)).cssCodespace
      (cssCode (H_X₂.submatrix id e₂) (H_Z₂.submatrix id e₂)).cssCodespace :=
  isHilbertCGPEquiv_cssCodespace_of_isCGPEquiv
    ((IsCGPEquiv.submatrix_equiv H_X₁ H_Z₁ (Equiv.refl mX₁) (Equiv.refl mZ₁) e₁).trans
      (h.trans (IsCGPEquiv.submatrix_equiv H_X₂ H_Z₂ (Equiv.refl mX₂) (Equiv.refl mZ₂) e₂).symm))

theorem IsCGPEquiv.isGeneralQuantumEquiv_submatrix {mX₁ mZ₁ ι₁ mX₂ mZ₂ ι₂ : Type*}
    [Finite mX₁] [Finite mZ₁] [Finite mX₂] [Finite mZ₂] {n : ℕ}
    {H_X₁ : Matrix mX₁ ι₁ (ZMod 2)} {H_Z₁ : Matrix mZ₁ ι₁ (ZMod 2)}
    {H_X₂ : Matrix mX₂ ι₂ (ZMod 2)} {H_Z₂ : Matrix mZ₂ ι₂ (ZMod 2)}
    (h : IsCGPEquiv H_X₁ H_Z₁ H_X₂ H_Z₂) (e₁ : Fin n ≃ ι₁) (e₂ : Fin n ≃ ι₂) :
    IsGeneralQuantumEquiv
      (cssCode (H_X₁.submatrix id e₁) (H_Z₁.submatrix id e₁)).cssCodespace
      (cssCode (H_X₂.submatrix id e₂) (H_Z₂.submatrix id e₂)).cssCodespace :=
  (h.isHilbertCGPEquiv_submatrix e₁ e₂).isGeneralQuantumEquiv

/-- Canonical numbering `Fin (2 * N) ≃ Fin N ⊕ Fin N` of the $2N$ physical qubits of a Generalized
Bicycle code of block size $N$. -/
def gbQubitEquiv (N : ℕ) : Fin (2 * N) ≃ Fin N ⊕ Fin N :=
  (finCongr (two_mul N)).trans finSumFinEquiv.symm

end CGPEquivalence

/-! ### 3. Simple-Cycle Correspondence and Whitney's Theorem (`L1151–1190`) -/

section WhitneyAndCycles

private def cayleyGroundEquiv (G : Type*) [AddCommGroup G] (g₁ g₂ : G) :
    (cayleyMultigraph G g₁ g₂).cycleMatroid.E ≃ G ⊕ G :=
  { toFun := Subtype.val, left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ rfl
    invFun := fun y ↦ ⟨y, by rw [Graph.cycleMatroid_ground, edgeSet_cayleyMultigraph]; trivial⟩ }

private lemma mem_cayley_binaryCycleSpace_iff {G : Type*} [AddCommGroup G] [DecidableEq G]
    [Fintype G] (g₁ g₂ : G) (z : (cayleyMultigraph G g₁ g₂).cycleMatroid.E → ZMod 2) :
    z ∈ (cayleyMultigraph G g₁ g₂).cycleMatroid.binaryCycleSpace ↔
      (z ∘ (cayleyGroundEquiv G g₁ g₂).symm) ∈ (cayleyHX G g₁ g₂).checkedBy := by
  let eG := cayleyGroundEquiv G g₁ g₂
  let _ : Fintype (cayleyMultigraph G g₁ g₂).cycleMatroid.E := Fintype.ofEquiv (G ⊕ G) eG.symm
  rw [Matroid.mem_cycleMatroid_binaryCycleSpace_iff, Matrix.mem_checkedBy_iff, funext_iff]
  refine forall_congr' fun v ↦ ?_
  simp only [Matrix.mulVec, dotProduct, Function.comp_apply, Pi.zero_apply]
  rw [show ∑ e : (cayleyMultigraph G g₁ g₂).cycleMatroid.E,
        z e * Matroid.graphIncVec (cayleyMultigraph G g₁ g₂) e.1 v =
      ∑ x : G ⊕ G, cayleyHX G g₁ g₂ v x * z (eG.symm x) from by
    rw [← Equiv.sum_comp eG.symm]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    change z (eG.symm x) * Matroid.graphIncVec (cayleyMultigraph G g₁ g₂) x v =
      cayleyHX G g₁ g₂ v x * z (eG.symm x)
    rw [cayleyHX_eq_graphIncVec, mul_comm]]

/-- **Remarks 4.1** (`L1151–1163`, ):
if a bijection `e : G₁ ⊕ G₁ ≃ G₂ ⊕ G₂` maps the $X$-check row space of `(G₁, g₁, g₂)` onto that of
`(G₂, h₁, h₂)`, then `e` maps `ker(H_X₁)` onto `ker(H_X₂)` and bijects simple cycles
(`cycleMatroid.IsCircuit`) of `cayleyMultigraph G₁ g₁ g₂` with simple cycles of
`cayleyMultigraph G₂ h₁ h₂`. -/
theorem rem_simple_cycles_correspond
    {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂] [Fintype G₁] [Fintype G₂]
    [DecidableEq G₁] [DecidableEq G₂] {g₁ g₂ : G₁} {h₁ h₂ : G₂} {e : G₁ ⊕ G₁ ≃ G₂ ⊕ G₂}
    (hX : (cayleyHX G₁ g₁ g₂).generatedBy.map
        (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.symm).toLinearMap =
      (cayleyHX G₂ h₁ h₂).generatedBy) :
    (∀ v : G₁ ⊕ G₁ → ZMod 2,
      v ∈ (cayleyHX G₁ g₁ g₂).checkedBy ↔ (v ∘ e.symm) ∈ (cayleyHX G₂ h₁ h₂).checkedBy) ∧
    (∀ C : Set (G₁ ⊕ G₁),
      (cayleyMultigraph G₁ g₁ g₂).cycleMatroid.IsCircuit C ↔
        (cayleyMultigraph G₂ h₁ h₂).cycleMatroid.IsCircuit (e '' C)) := by
  have hchk := checkedBy_map_of_generatedBy_map hX
  have hker : ∀ v : G₁ ⊕ G₁ → ZMod 2,
      v ∈ (cayleyHX G₁ g₁ g₂).checkedBy ↔ (v ∘ e.symm) ∈ (cayleyHX G₂ h₁ h₂).checkedBy := by
    intro v; rw [← hchk, Submodule.mem_map]
    simp only [LinearEquiv.coe_coe, LinearEquiv.funCongrLeft_apply]
    refine ⟨fun hv ↦ ⟨v, hv, rfl⟩, fun ⟨w, hw, hwe⟩ ↦
      (funext fun x ↦ by simpa using congrFun hwe (e x) : w = v) ▸ hw⟩
  refine ⟨hker, fun C ↦ ?_⟩
  let Γ₁ := cayleyMultigraph G₁ g₁ g₂; let Γ₂ := cayleyMultigraph G₂ h₁ h₂
  let e₁ := cayleyGroundEquiv G₁ g₁ g₂; let e₂ := cayleyGroundEquiv G₂ h₁ h₂
  let eM : Γ₁.cycleMatroid.E ≃ Γ₂.cycleMatroid.E := (e₁.trans e).trans e₂.symm
  have _ : Γ₁.cycleMatroid.Finite :=
    ⟨by rw [Graph.cycleMatroid_ground, edgeSet_cayleyMultigraph]; exact Set.finite_univ⟩
  have _ : Γ₂.cycleMatroid.Finite :=
    ⟨by rw [Graph.cycleMatroid_ground, edgeSet_cayleyMultigraph]; exact Set.finite_univ⟩
  have hZ : ∀ z : Γ₁.cycleMatroid.E → ZMod 2,
      z ∈ Γ₁.cycleMatroid.binaryCycleSpace ↔
        (fun y : Γ₂.cycleMatroid.E ↦ z (eM.symm y)) ∈ Γ₂.cycleMatroid.binaryCycleSpace := by
    intro z
    rw [mem_cayley_binaryCycleSpace_iff, mem_cayley_binaryCycleSpace_iff,
      show ((fun y : Γ₂.cycleMatroid.E ↦ z (eM.symm y)) ∘ e₂.symm) = (z ∘ e₁.symm) ∘ e.symm from
        funext fun y ↦ by simp [eM]]
    exact hker (z ∘ e₁.symm)
  let isoM := Matroid.isoOfBinaryCycleSpaceEquiv (Matroid.cycleMatroid_isBinary Γ₁)
    (Matroid.cycleMatroid_isBinary Γ₂) eM hZ
  have heM : isoM.toEquiv = eM := rfl
  have heM_val : ∀ x : Γ₁.cycleMatroid.E, (eM x).1 = e x.1 := fun _ ↦ rfl
  have himg : isoM.image C = e '' C := by
    rw [Matroid.Iso.image_def, heM]; ext y
    simp only [Set.mem_image, Set.mem_preimage, Subtype.exists]
    refine ⟨fun ⟨_, _, ⟨x, hxE, hxC, hEq⟩, hEq2⟩ ↦
      ⟨x, hxC, (heM_val ⟨x, hxE⟩).symm.trans ((congrArg Subtype.val hEq).trans hEq2)⟩, ?_⟩
    rintro ⟨x, hxC, rfl⟩
    have hxE : x ∈ Γ₁.cycleMatroid.E := by
      rw [Graph.cycleMatroid_ground, edgeSet_cayleyMultigraph]; trivial
    exact ⟨(eM ⟨x, hxE⟩).1, (eM ⟨x, hxE⟩).2, ⟨x, hxE, hxC, rfl⟩, heM_val ⟨x, hxE⟩⟩
  have hCE : C ⊆ Γ₁.cycleMatroid.E := by
    rw [Graph.cycleMatroid_ground, edgeSet_cayleyMultigraph]; exact Set.subset_univ C
  rw [← himg]; exact (isoM.isCircuit_image_iff hCE).symm

private def relabelGraphEdges {α β γ : Type*} (G : Graph α β) (f : γ ≃ E(G)) : Graph α γ where
  vertexSet := V(G)
  edgeSet := Set.univ
  IsLink c x y := G.IsLink (f c).1 x y
  isLink_symm _ _ := ⟨fun _ _ h ↦ h.symm⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ hxy hvw := hxy.left_eq_or_eq hvw
  edge_mem_iff_exists_isLink c :=
    ⟨fun _ ↦ G.exists_isLink_of_mem_edgeSet (f c).2, fun _ ↦ Set.mem_univ c⟩
  left_mem_of_isLink _ _ _ h := h.left_mem

private lemma relabelGraphEdges_graphIncVec {α β γ : Type*} (G : Graph α β) (f : γ ≃ E(G))
    (c : γ) (v : α) :
    Matroid.graphIncVec (relabelGraphEdges G f) c v = Matroid.graphIncVec G (f c).1 v := by
  obtain ⟨u, w, huw⟩ := G.exists_isLink_of_mem_edgeSet (f c).2
  have huw' : (relabelGraphEdges G f).IsLink c u w := huw
  rw [Matroid.graphIncVec_of_isLink huw' v, Matroid.graphIncVec_of_isLink huw v]

private lemma relabelGraphEdges_cycleMatroid_isCircuit_iff {α β γ : Type*}
    (G : Graph α β) [Finite E(G)] (f : γ ≃ E(G)) (C : Set γ) :
    (relabelGraphEdges G f).cycleMatroid.IsCircuit C ↔
      G.cycleMatroid.IsCircuit (Subtype.val '' (f '' C)) := by
  have : Finite γ := Finite.of_equiv E(G) f.symm
  have : Finite E(relabelGraphEdges G f) := by change Finite (Set.univ : Set γ); infer_instance
  have hindep : ∀ I : Set γ,
      (relabelGraphEdges G f).cycleMatroid.Indep I ↔
        G.cycleMatroid.Indep (Subtype.val '' (f '' I)) := fun I ↦ by
    rw [Matroid.cycleMatroid_eq_vectorMatroid_zmod_two (relabelGraphEdges G f),
      Matroid.cycleMatroid_eq_vectorMatroid_zmod_two G,
      Matroid.vectorMatroid_indep_iff, Matroid.vectorMatroid_indep_iff]
    have hI1 : I ⊆ E(relabelGraphEdges G f) := Set.subset_univ I
    have hI2 : Subtype.val '' (f '' I) ⊆ E(G) := by rintro _ ⟨⟨_, he⟩, _, rfl⟩; exact he
    rw [and_iff_right hI1, and_iff_right hI2]
    let g : I ≃ ↑(Subtype.val '' (f '' I)) :=
      { toFun := fun x ↦ ⟨(f x.1).1, ⟨f x.1, ⟨x.1, x.2, rfl⟩, rfl⟩⟩
        invFun := fun y ↦ ⟨f.symm ⟨y.1, hI2 y.2⟩, by
          rcases y.2 with ⟨z, ⟨x, hxI, rfl⟩, hyz⟩
          rwa [show (⟨y.1, hI2 y.2⟩ : E(G)) = f x from Subtype.ext hyz.symm, f.symm_apply_apply]⟩
        left_inv := fun x ↦ by simp
        right_inv := fun y ↦ Subtype.ext (by simp) }
    rw [show (fun x : I ↦ Matroid.graphIncVec (relabelGraphEdges G f) x.1) =
        (fun y : ↑(Subtype.val '' (f '' I)) ↦ Matroid.graphIncVec G y.1) ∘ g from
      funext fun x ↦ funext fun v ↦ relabelGraphEdges_graphIncVec G f x.1 v]
    exact linearIndependent_equiv g
  have hdep : ∀ D : Set γ,
      (relabelGraphEdges G f).cycleMatroid.Dep D ↔
        G.cycleMatroid.Dep (Subtype.val '' (f '' D)) := fun D ↦ by
    have hD1 : D ⊆ (relabelGraphEdges G f).cycleMatroid.E := by
      rw [Graph.cycleMatroid_ground]; exact Set.subset_univ D
    have hD2 : Subtype.val '' (f '' D) ⊆ G.cycleMatroid.E := by
      rw [Graph.cycleMatroid_ground]; rintro _ ⟨⟨_, he⟩, _, rfl⟩; exact he
    rw [Matroid.dep_iff, Matroid.dep_iff, and_iff_left hD1, and_iff_left hD2, hindep]
  have himg_inj : ∀ {A B : Set γ},
      Subtype.val '' (f '' A) ⊆ Subtype.val '' (f '' B) ↔ A ⊆ B := fun {A B} ↦ by
    rw [Set.image_subset_image_iff Subtype.val_injective, Set.image_subset_image_iff f.injective]
  rw [Matroid.isCircuit_iff, Matroid.isCircuit_iff, hdep C]
  refine and_congr_right fun _ ↦ ⟨fun h K hK hKC ↦ ?_, fun h D hD hDC ↦ ?_⟩
  · have hKE : K ⊆ E(G) := by have := hK.subset_ground; rwa [Graph.cycleMatroid_ground] at this
    let D : Set γ := f.symm '' (Subtype.val ⁻¹' K)
    have hKD : Subtype.val '' (f '' D) = K := by
      dsimp only [D]
      rw [f.image_symm_image, Subtype.image_preimage_coe, Set.inter_eq_self_of_subset_right hKE]
    rw [← hKD, h ((hdep D).mpr (hKD.symm ▸ hK)) (himg_inj.mp (hKD.symm ▸ hKC))]
  · exact le_antisymm hDC (himg_inj.mp (h ((hdep D).mp hD) (himg_inj.mpr hDC)).symm.subset)

/-- **Whitney's Theorem** (`L1187–1190`, ): if `G₁` and `G₂` are finite
loopless $3$-vertex-connected multigraphs and `e : E(G₁) ≃ E(G₂)` bijects simple cycles
(`cycleMatroid.IsCircuit`) of `G₁` with simple cycles of `G₂`, then `G₁` and `G₂` are isomorphic
as multigraphs (`Nonempty (Graph.Iso G₁ G₂)`). -/
theorem whitney_three_connected_iso {α₁ β₁ α₂ β₂ : Type*}
    {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂} [Finite V(G₁)] [Finite V(G₂)] [Finite E(G₁)]
    (hG₁ : G₁.IsLooplessThreeConn) (hG₂ : G₂.IsLooplessThreeConn) (e : E(G₁) ≃ E(G₂))
    (he : ∀ C : Set E(G₁),
      G₁.cycleMatroid.IsCircuit (Subtype.val '' C) ↔
        G₂.cycleMatroid.IsCircuit (Subtype.val '' (e '' C))) :
    Nonempty (Graph.Iso G₁ G₂) := by
  have : Finite E(G₂) := Finite.of_equiv E(G₁) e
  let H₁ : Graph α₁ E(G₁) := relabelGraphEdges G₁ (Equiv.refl E(G₁))
  let H₂ : Graph α₂ E(G₁) := relabelGraphEdges G₂ e
  have : Finite V(H₁) := ‹Finite V(G₁)›; have : Finite V(H₂) := ‹Finite V(G₂)›
  have : Finite E(H₁) := by change Finite (Set.univ : Set E(G₁)); infer_instance
  have hH₁_simple : H₁.toSimpleGraph = G₁.toSimpleGraph := by
    ext u v; simp only [Graph.toSimpleGraph_adj]
    exact and_congr_right fun _ ↦ ⟨fun ⟨c, hc⟩ ↦ ⟨c.1, hc⟩, fun ⟨b, hb⟩ ↦ ⟨⟨b, hb.edge_mem⟩, hb⟩⟩
  have hH₁_3 : H₁.IsLooplessThreeConn := by
    rw [Graph.isLooplessThreeConn_iff]
    refine ⟨⟨fun c x hx ↦ hG₁.loopless.not_isLoopAt c.1 x hx⟩, hG₁.four_le_ncard_vertexSet, ?_⟩
    change H₁.toSimpleGraph.IsVertexConnected 3; rw [hH₁_simple]; exact hG₁.isVertexConnected_three
  have hH₂_loop : H₂.Loopless := ⟨fun c x hx ↦ hG₂.loopless.not_isLoopAt (e c).1 x hx⟩
  have hH₂_noiso : ∀ v ∈ V(H₂), (H₂.incidenceSet v).Nonempty := fun v hv ↦ by
    obtain ⟨b, hb⟩ := hG₂.incidenceSet_nonempty hv
    obtain ⟨w, hbw⟩ := (G₂.mem_incidenceSet v b).mp hb
    exact ⟨e.symm ⟨b, hbw.edge_mem⟩, (H₂.mem_incidenceSet v _).mpr ⟨w, by
      simpa [H₂, relabelGraphEdges] using hbw⟩⟩
  have hE_eq : H₁.cycleMatroid.E = H₂.cycleMatroid.E := by
    rw [Graph.cycleMatroid_ground, Graph.cycleMatroid_ground]; rfl
  have hM : H₁.cycleMatroid = H₂.cycleMatroid := by
    refine Matroid.ext_isCircuit hE_eq fun C _ ↦ ?_
    rw [relabelGraphEdges_cycleMatroid_isCircuit_iff, relabelGraphEdges_cycleMatroid_isCircuit_iff]
    simpa using he C
  obtain ⟨φ, hφ⟩ := hH₁_3.graph_iso_of_cycleMatroid_eq hH₂_loop hH₂_noiso hM
  exact ⟨{ vertexEquiv := φ, edgeEquiv := e, map_isLink_iff := fun c u v ↦ (hφ c u v).symm }⟩

/-- CGP-equivalent CSS codes built on finite loopless $3$-vertex-connected Cayley multigraphs have
isomorphic underlying Cayley multigraphs (`L1199–1203`). -/
theorem cayley_cgp_equiv_graph_iso
    {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂] [Finite G₁] [Finite G₂]
    [DecidableEq G₁] [DecidableEq G₂] {g₁ g₂ : G₁} {h₁ h₂ : G₂}
    (hconn₁ : (cayleyMultigraph G₁ g₁ g₂).IsLooplessThreeConn)
    (hconn₂ : (cayleyMultigraph G₂ h₁ h₂).IsLooplessThreeConn)
    (hcgp : IsCGPEquiv (cayleyHX G₁ g₁ g₂) (cayleyHZ G₁ g₁ g₂)
      (cayleyHX G₂ h₁ h₂) (cayleyHZ G₂ h₁ h₂)) :
    Nonempty (Graph.Iso (cayleyMultigraph G₁ g₁ g₂) (cayleyMultigraph G₂ h₁ h₂)) := by
  let _ := Fintype.ofFinite G₁; let _ := Fintype.ofFinite G₂
  obtain ⟨e, hX, _⟩ := (isCGPEquiv_iff_generatedBy _ _ _ _).mp hcgp
  have hcirc := (rem_simple_cycles_correspond hX).2
  let eE : E(cayleyMultigraph G₁ g₁ g₂) ≃ E(cayleyMultigraph G₂ h₁ h₂) :=
    (Equiv.Set.univ (G₁ ⊕ G₁)).trans (e.trans (Equiv.Set.univ (G₂ ⊕ G₂)).symm)
  have heE_val : ∀ x : E(cayleyMultigraph G₁ g₁ g₂), (eE x).1 = e x.1 := fun _ ↦ rfl
  have : Finite V(cayleyMultigraph G₁ g₁ g₂) := by rw [vertexSet_cayleyMultigraph]; infer_instance
  have : Finite V(cayleyMultigraph G₂ h₁ h₂) := by rw [vertexSet_cayleyMultigraph]; infer_instance
  have : Finite E(cayleyMultigraph G₁ g₁ g₂) := by rw [edgeSet_cayleyMultigraph]; infer_instance
  refine whitney_three_connected_iso hconn₁ hconn₂ eE fun C ↦ ?_
  have himg : Subtype.val '' (eE '' C) = e '' (Subtype.val '' C) := by
    ext y; simp only [Set.mem_image, Subtype.exists]
    refine ⟨fun ⟨_, _, ⟨x, hxE, hxC, hEq⟩, hEq2⟩ ↦ ⟨x, ⟨x, hxE, hxC, rfl⟩,
        (heE_val ⟨x, hxE⟩).symm.trans ((congrArg Subtype.val hEq).trans hEq2)⟩, ?_⟩
    rintro ⟨_, ⟨x, hxE, hxC, rfl⟩, rfl⟩
    exact ⟨(eE ⟨x, hxE⟩).1, (eE ⟨x, hxE⟩).2, ⟨x, hxE, hxC, rfl⟩, heE_val ⟨x, hxE⟩⟩
  rw [himg]; exact hcirc (Subtype.val '' C)

end WhitneyAndCycles

end
end Papers.arxiv_2507_21237
