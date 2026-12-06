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

public import Papers.arxiv_2503_05249.PauliAlgebra
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.FinCases

/-!
# Quantum Stabilizer Codes, Projector Dimension, and Generator Bases

Foundational stabilizer-code theory on `QuantumInformation.pauliQubitGroup`:
1. `PauliStabilizerCode`: subgroup `S ≤ pauliQubitGroup n` excluding `-I`, implying `S` is
   abelian, Hermitian, involutive, with normalizer equal to centralizer and nontrivial
   codespace.
2. `codespace`, `codeDistanceENat`, `codeDistance`, `pauliSyndrome`, `codespaceProjector`,
   exact dimension formula `finrank C.codespace * Nat.card C.stabilizer = 2 ^ n`, and
   `IsLogicalPauliBasis`.

## Source correspondence

- `arxiv.tex`, Section II (`Preliminary`, lines 237-246)
  (formalized for `arXiv:2503.05249v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_05249

open Finset QuantumInformation
open scoped InnerProductSpace Matrix

/-! ### 1. Pauli Stabilizer Codes, Codespace, Dimension, and Distance -/

section StabilizerCode

/-- A Pauli stabilizer code on `n` qubits is a subgroup `S ≤ pauliQubitGroup n` that does not
contain `-I` (`pauliNegOne n`). Excluding `-I` forces `S` to be abelian, every element of `S`
to be Hermitian and involutive, and the codespace to be nontrivial. -/
@[ext]
structure PauliStabilizerCode (n : ℕ) where
  /-- The stabilizer subgroup `S ≤ pauliQubitGroup n`. -/
  stabilizer : Subgroup (pauliQubitGroup n)
  /-- `-I` is not in the stabilizer group. -/
  negOne_notMem : ⟨pauliNegOne n, pauliNegOne_mem_pauliQubitGroup n⟩ ∉ stabilizer

attribute [nolint defsWithUnderscore] PauliStabilizerCode.stabilizer

namespace PauliStabilizerCode

variable {n : ℕ}

/-- Every element of `C.stabilizer` has phase `±1` (`k = 0 ∨ k = 2`) and squares to `1`. -/
theorem eq_pauliNUnitary_phase_zero_or_two (C : PauliStabilizerCode n)
    {g : pauliQubitGroup n} (hg : g ∈ C.stabilizer) :
    ∃ (k : ZMod 4) (x z : Fin n → Bool), (k = 0 ∨ k = 2) ∧
      (g : Matrix.unitaryGroup (Fin n → Bool) ℂ) = pauliNUnitary k x z := by
  obtain ⟨k, x, z, hk⟩ := mem_pauliQubitGroup_iff.mp g.2
  have hsq : g * g =
      ⟨pauliNUnitary (2 * k) (fun _ ↦ false) (fun _ ↦ false),
        pauliNUnitary_mem_pauliQubitGroup _ _ _⟩ := by
    apply Subtype.ext
    rw [Subgroup.coe_mul, hk, pauliNUnitary_sq]
  have hk_cases : k = 0 ∨ k = 2 := by
    by_contra hnot
    have h2k : (2 : ZMod 4) * k = 2 := by
      have hk4 : ∀ m : ZMod 4, m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by decide
      rcases hk4 k with rfl | rfl | rfl | rfl
      · exact False.elim (hnot (Or.inl rfl))
      · rfl
      · exact False.elim (hnot (Or.inr rfl))
      · rfl
    rw [h2k] at hsq
    have heq : (⟨pauliNegOne n, pauliNegOne_mem_pauliQubitGroup n⟩ : pauliQubitGroup n) =
        ⟨pauliNUnitary 2 (fun _ ↦ false) (fun _ ↦ false),
          pauliNUnitary_mem_pauliQubitGroup 2 _ _⟩ :=
      Subtype.ext (pauliNegOne_def n)
    have hmem := C.stabilizer.mul_mem hg hg
    rw [hsq, ← heq] at hmem
    exact C.negOne_notMem hmem
  exact ⟨k, x, z, hk_cases, hk⟩

/-- Every element of `C.stabilizer` squares to `1`. -/
theorem mul_self_eq_one (C : PauliStabilizerCode n) {g : pauliQubitGroup n}
    (hg : g ∈ C.stabilizer) : g * g = 1 := by
  obtain ⟨k, x, z, hk, heq⟩ := C.eq_pauliNUnitary_phase_zero_or_two hg
  apply Subtype.ext
  rw [Subgroup.coe_mul, heq, (pauliNUnitary_mul_self_eq_one_iff k x z).mpr hk]
  rfl

/-- Every element of `C.stabilizer` is Hermitian as a matrix. -/
theorem isHermitian_of_mem (C : PauliStabilizerCode n) {g : pauliQubitGroup n}
    (hg : g ∈ C.stabilizer) :
    ((g : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
      Matrix (Fin n → Bool) (Fin n → Bool) ℂ).IsHermitian := by
  have hinv : g = g⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    exact C.mul_self_eq_one hg
  have hm := congrArg (fun u : pauliQubitGroup n ↦
    ((u : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
      Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) hinv
  change _ = ((g.1⁻¹ : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ) at hm
  rw [Matrix.UnitaryGroup.inv_apply] at hm
  exact hm.symm

/-- Every two elements of `C.stabilizer` commute. -/
theorem commute_of_mem (C : PauliStabilizerCode n) {g h : pauliQubitGroup n}
    (hg : g ∈ C.stabilizer) (hh : h ∈ C.stabilizer) : Commute g h := by
  obtain ⟨k₁, x₁, z₁, _, hg_eq⟩ := C.eq_pauliNUnitary_phase_zero_or_two hg
  obtain ⟨k₂, x₂, z₂, _, hh_eq⟩ := C.eq_pauliNUnitary_phase_zero_or_two hh
  have hcomm_u : Commute (pauliNUnitary k₁ x₁ z₁) (pauliNUnitary k₂ x₂ z₂) := by
    rw [commute_pauliNUnitary_iff]
    by_contra hne
    have hm := pauliNUnitary_mul_comm_symplectic k₁ k₂ x₁ z₁ x₂ z₂
    simp only [hne, ↓reduceIte, ← pauliNegOne_def] at hm
    have hprod : g * h * g⁻¹ * h⁻¹ =
        ⟨pauliNegOne n, pauliNegOne_mem_pauliQubitGroup n⟩ := by
      have hg_inv : g⁻¹ = g := (eq_inv_of_mul_eq_one_left (C.mul_self_eq_one hg)).symm
      have hh_inv : h⁻¹ = h := (eq_inv_of_mul_eq_one_left (C.mul_self_eq_one hh)).symm
      rw [hg_inv, hh_inv]
      apply Subtype.ext
      simp only [Subgroup.coe_mul, hg_eq, hh_eq]
      calc pauliNUnitary k₁ x₁ z₁ * pauliNUnitary k₂ x₂ z₂ *
            pauliNUnitary k₁ x₁ z₁ * pauliNUnitary k₂ x₂ z₂
          = pauliNegOne n * (pauliNUnitary k₂ x₂ z₂ * pauliNUnitary k₁ x₁ z₁) *
              pauliNUnitary k₁ x₁ z₁ * pauliNUnitary k₂ x₂ z₂ := by rw [hm]
        _ = pauliNegOne n * (pauliNUnitary k₂ x₂ z₂ *
              (pauliNUnitary k₁ x₁ z₁ * pauliNUnitary k₁ x₁ z₁) * pauliNUnitary k₂ x₂ z₂) := by
            simp only [mul_assoc]
        _ = pauliNegOne n := by
            have h1 := C.mul_self_eq_one hg
            have h2 := C.mul_self_eq_one hh
            have h1' : pauliNUnitary k₁ x₁ z₁ * pauliNUnitary k₁ x₁ z₁ = 1 := by
              simpa [hg_eq] using congrArg Subtype.val h1
            have h2' : pauliNUnitary k₂ x₂ z₂ * pauliNUnitary k₂ x₂ z₂ = 1 := by
              simpa [hh_eq] using congrArg Subtype.val h2
            rw [h1', mul_one, h2', mul_one]
    have hmem : g * h * g⁻¹ * h⁻¹ ∈ C.stabilizer :=
      C.stabilizer.mul_mem (C.stabilizer.mul_mem (C.stabilizer.mul_mem hg hh)
        (C.stabilizer.inv_mem hg)) (C.stabilizer.inv_mem hh)
    rw [hprod] at hmem
    exact C.negOne_notMem hmem
  exact Subtype.ext (by simpa [hg_eq, hh_eq] using hcomm_u.eq)

/-- Centralizer of `C.stabilizer` inside `pauliQubitGroup n`. -/
@[nolint defsWithUnderscore]
noncomputable def normalizer (C : PauliStabilizerCode n) : Subgroup (pauliQubitGroup n) :=
  Subgroup.centralizer (C.stabilizer : Set (pauliQubitGroup n))

@[simp]
theorem mem_normalizer_iff (C : PauliStabilizerCode n) (u : pauliQubitGroup n) :
    u ∈ C.normalizer ↔ ∀ g ∈ C.stabilizer, g * u = u * g := by
  change u ∈ Subgroup.centralizer (C.stabilizer : Set (pauliQubitGroup n)) ↔ _
  exact Subgroup.mem_centralizer_iff

/-- For a Pauli stabilizer subgroup with `-I ∉ S`, the group-theoretic normalizer
`Subgroup.normalizer (C.stabilizer : Set _)` equals the centralizer `C.normalizer`. -/
theorem subgroup_normalizer_eq_normalizer (C : PauliStabilizerCode n) :
    Subgroup.normalizer (C.stabilizer : Set (pauliQubitGroup n)) = C.normalizer := by
  ext u
  rw [Subgroup.mem_set_normalizer_iff, mem_normalizer_iff]
  constructor
  · intro hu g hg
    obtain ⟨k₁, x₁, z₁, _, hg_eq⟩ := C.eq_pauliNUnitary_phase_zero_or_two hg
    obtain ⟨k₂, x₂, z₂, hu_eq⟩ := mem_pauliQubitGroup_iff.mp u.2
    by_cases h0 : symplecticInner x₁ z₁ x₂ z₂ = 0
    · exact Subtype.ext (by simpa [hg_eq, hu_eq] using
        ((commute_pauliNUnitary_iff k₁ k₂ x₁ z₁ x₂ z₂).mpr h0).eq)
    · exfalso
      have hm := pauliNUnitary_mul_comm_symplectic k₁ k₂ x₁ z₁ x₂ z₂
      simp only [h0, ↓reduceIte] at hm
      have hconj : u * g * u⁻¹ =
          ⟨pauliNegOne n, pauliNegOne_mem_pauliQubitGroup n⟩ * g := by
        apply Subtype.ext
        simp only [Subgroup.coe_mul, Subgroup.coe_inv, hg_eq, hu_eq]
        have hm' : pauliNUnitary k₂ x₂ z₂ * pauliNUnitary k₁ x₁ z₁ =
            pauliNegOne n * (pauliNUnitary k₁ x₁ z₁ * pauliNUnitary k₂ x₂ z₂) := by
          have hsym := pauliNUnitary_mul_comm_symplectic k₂ k₁ x₂ z₂ x₁ z₁
          rw [symplecticInner_comm] at hsym
          simpa [h0, ← pauliNegOne_def] using hsym
        calc pauliNUnitary k₂ x₂ z₂ * pauliNUnitary k₁ x₁ z₁ * (pauliNUnitary k₂ x₂ z₂)⁻¹
            = pauliNegOne n * (pauliNUnitary k₁ x₁ z₁ * pauliNUnitary k₂ x₂ z₂) *
                (pauliNUnitary k₂ x₂ z₂)⁻¹ := by rw [hm']
          _ = pauliNegOne n * pauliNUnitary k₁ x₁ z₁ := by
              rw [mul_assoc (pauliNegOne n), mul_assoc, mul_inv_cancel, mul_one]
      have hmem : u * g * u⁻¹ ∈ C.stabilizer := (hu g).mp hg
      rw [hconj] at hmem
      have hneg : ⟨pauliNegOne n, pauliNegOne_mem_pauliQubitGroup n⟩ ∈ C.stabilizer := by
        have hg_inv := C.stabilizer.inv_mem hg
        simpa [mul_assoc] using C.stabilizer.mul_mem hmem hg_inv
      exact C.negOne_notMem hneg
  · intro hu g
    constructor
    · intro hg
      have hcomm := hu g hg
      have heq : u * g * u⁻¹ = g := by rw [← hcomm, mul_assoc, mul_inv_cancel, mul_one]
      rwa [heq]
    · intro hmem
      have hcomm := hu (u * g * u⁻¹) hmem
      have heq : g * u = u * g := by
        calc g * u = u⁻¹ * (u * (g * u)) := by simp
          _ = u⁻¹ * ((u * g * u⁻¹) * u * u) := by simp [mul_assoc]
          _ = u⁻¹ * (u * (u * g * u⁻¹) * u) := by rw [hcomm]
          _ = (u⁻¹ * u) * (u * g * u⁻¹) * u := by simp only [mul_assoc]
          _ = u * g := by simp
      have hinv : u * g * u⁻¹ = g := by rw [← heq, mul_assoc, mul_inv_cancel, mul_one]
      rwa [hinv] at hmem

/-- The scalar phase subgroup `⟨iI⟩ ≤ pauliQubitGroup n`. -/
@[nolint defsWithUnderscore]
noncomputable def scalarPhaseSubgroup (n : ℕ) : Subgroup (pauliQubitGroup n) :=
  Subgroup.closure {⟨pauliNUnitary 1 (fun _ ↦ false) (fun _ ↦ false),
    pauliNUnitary_mem_pauliQubitGroup 1 _ _⟩}

/-- Membership characterization of `scalarPhaseSubgroup n`. -/
@[simp]
theorem mem_scalarPhaseSubgroup_iff (n : ℕ) (u : pauliQubitGroup n) :
    u ∈ scalarPhaseSubgroup n ↔
      ∃ k : ZMod 4, (u : Matrix.unitaryGroup (Fin n → Bool) ℂ) =
        pauliNUnitary k (fun _ ↦ false) (fun _ ↦ false) := by
  let gI : pauliQubitGroup n :=
    ⟨pauliNUnitary 1 (fun _ ↦ false) (fun _ ↦ false), pauliNUnitary_mem_pauliQubitGroup 1 _ _⟩
  constructor
  · intro hu
    change u ∈ Subgroup.closure {gI} at hu
    refine @Subgroup.closure_induction (pauliQubitGroup n) _ {gI}
      (fun v _ ↦ ∃ k : ZMod 4, (v : Matrix.unitaryGroup (Fin n → Bool) ℂ) =
        pauliNUnitary k (fun _ ↦ false) (fun _ ↦ false))
      (fun v hv ↦ ?_) ⟨0, by simp [pauliNUnitary_zero_false_false]⟩
      (fun _ _ _ _ ⟨k₁, h₁⟩ ⟨k₂, h₂⟩ ↦ ?_) (fun _ _ ⟨k, hk⟩ ↦ ?_) u hu
    · rw [Set.mem_singleton_iff.mp hv]
      exact ⟨1, rfl⟩
    · refine ⟨k₁ + k₂, ?_⟩
      rw [Subgroup.coe_mul, h₁, h₂, pauliNUnitary_mul]
      simp
    · refine ⟨-k, ?_⟩
      rw [Subgroup.coe_inv, hk, pauliNUnitary_inv]
  · rintro ⟨k, hk⟩
    have hpow : ∀ m : ZMod 4,
        ⟨pauliNUnitary m (fun _ ↦ false) (fun _ ↦ false),
          pauliNUnitary_mem_pauliQubitGroup m _ _⟩ ∈ scalarPhaseSubgroup n := by
      intro m
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by revert m; decide
      rcases hm with rfl | rfl | rfl | rfl
      · have h0 : (⟨pauliNUnitary (0 : ZMod 4) (fun _ ↦ false) (fun _ ↦ false),
            pauliNUnitary_mem_pauliQubitGroup 0 _ _⟩ : pauliQubitGroup n) = 1 :=
          Subtype.ext pauliNUnitary_zero_false_false
        rw [h0]
        exact (scalarPhaseSubgroup n).one_mem
      · exact Subgroup.subset_closure (Set.mem_singleton gI)
      · have h2 : gI * gI = ⟨pauliNUnitary 2 (fun _ ↦ false) (fun _ ↦ false),
            pauliNUnitary_mem_pauliQubitGroup 2 _ _⟩ := by
          apply Subtype.ext
          rw [Subgroup.coe_mul, pauliNUnitary_mul]
          simp; rfl
        rw [← h2]
        exact (scalarPhaseSubgroup n).mul_mem (Subgroup.subset_closure (Set.mem_singleton gI))
          (Subgroup.subset_closure (Set.mem_singleton gI))
      · have h3 : gI⁻¹ = ⟨pauliNUnitary 3 (fun _ ↦ false) (fun _ ↦ false),
            pauliNUnitary_mem_pauliQubitGroup 3 _ _⟩ := by
          apply Subtype.ext
          rw [Subgroup.coe_inv, pauliNUnitary_inv]; rfl
        rw [← h3]
        exact (scalarPhaseSubgroup n).inv_mem (Subgroup.subset_closure (Set.mem_singleton gI))
    have heq : u = ⟨pauliNUnitary k (fun _ ↦ false) (fun _ ↦ false),
        pauliNUnitary_mem_pauliQubitGroup k _ _⟩ := Subtype.ext hk
    rw [heq]
    exact hpow k

/-- The enlarged subgroup `⟨iI⟩ ⊔ S ≤ pauliQubitGroup n` of stabilizers up to scalar phases. -/
@[nolint defsWithUnderscore]
noncomputable def phaseStabilizer (C : PauliStabilizerCode n) : Subgroup (pauliQubitGroup n) :=
  scalarPhaseSubgroup n ⊔ C.stabilizer

/-- An element belongs to `C.phaseStabilizer` iff it equals `i^k * s` for some `k : ZMod 4`
and `s ∈ C.stabilizer`. -/
theorem mem_phaseStabilizer_iff (C : PauliStabilizerCode n) (u : pauliQubitGroup n) :
    u ∈ C.phaseStabilizer ↔ ∃ (k : ZMod 4) (s : pauliQubitGroup n), s ∈ C.stabilizer ∧
      u = ⟨pauliNUnitary k (fun _ ↦ false) (fun _ ↦ false),
        pauliNUnitary_mem_pauliQubitGroup k _ _⟩ * s := by
  have hcomm : ∀ (p : pauliQubitGroup n), p ∈ scalarPhaseSubgroup n →
      ∀ (s : pauliQubitGroup n), p * s = s * p := by
    intro p hp s
    obtain ⟨k₁, hk₁⟩ := (mem_scalarPhaseSubgroup_iff n p).mp hp
    obtain ⟨k₂, x, z, hs⟩ := mem_pauliQubitGroup_iff.mp s.2
    apply Subtype.ext
    rw [Subgroup.coe_mul, Subgroup.coe_mul, hk₁, hs]
    exact ((commute_pauliNUnitary_iff k₁ k₂ _ _ x z).mpr (symplecticInner_zero_left x z)).eq
  constructor
  · intro hu
    change u ∈ scalarPhaseSubgroup n ⊔ C.stabilizer at hu
    rw [Subgroup.sup_eq_closure] at hu
    refine @Subgroup.closure_induction (pauliQubitGroup n) _
      ((scalarPhaseSubgroup n : Set (pauliQubitGroup n)) ∪ C.stabilizer)
      (fun v _ ↦ ∃ (k : ZMod 4) (s : pauliQubitGroup n), s ∈ C.stabilizer ∧
        v = ⟨pauliNUnitary k (fun _ ↦ false) (fun _ ↦ false),
          pauliNUnitary_mem_pauliQubitGroup k _ _⟩ * s)
      (fun v hv ↦ ?_) ⟨0, 1, C.stabilizer.one_mem, by
        rw [mul_one]; exact Subtype.ext pauliNUnitary_zero_false_false.symm⟩
      (fun _ _ _ _ ⟨k₁, s₁, hs₁, h₁⟩ ⟨k₂, s₂, hs₂, h₂⟩ ↦ ?_)
      (fun _ _ ⟨k, s, hs, h⟩ ↦ ?_) u hu
    · rcases hv with hv | hv
      · obtain ⟨k, hk⟩ := (mem_scalarPhaseSubgroup_iff n v).mp hv
        exact ⟨k, 1, C.stabilizer.one_mem, by rw [mul_one]; exact Subtype.ext hk⟩
      · refine ⟨0, v, hv, ?_⟩
        have h0 : (⟨pauliNUnitary (0 : ZMod 4) (fun _ ↦ false) (fun _ ↦ false),
            pauliNUnitary_mem_pauliQubitGroup 0 _ _⟩ : pauliQubitGroup n) = 1 :=
          Subtype.ext pauliNUnitary_zero_false_false
        rw [h0, one_mul]
    · refine ⟨k₁ + k₂, s₁ * s₂, C.stabilizer.mul_mem hs₁ hs₂, ?_⟩
      let p₁ : pauliQubitGroup n :=
        ⟨pauliNUnitary k₁ (fun _ ↦ false) (fun _ ↦ false),
          pauliNUnitary_mem_pauliQubitGroup k₁ _ _⟩
      let p₂ : pauliQubitGroup n :=
        ⟨pauliNUnitary k₂ (fun _ ↦ false) (fun _ ↦ false),
          pauliNUnitary_mem_pauliQubitGroup k₂ _ _⟩
      let p₁₂ : pauliQubitGroup n :=
        ⟨pauliNUnitary (k₁ + k₂) (fun _ ↦ false) (fun _ ↦ false),
          pauliNUnitary_mem_pauliQubitGroup (k₁ + k₂) _ _⟩
      have hp₂ : p₂ ∈ scalarPhaseSubgroup n := (mem_scalarPhaseSubgroup_iff n p₂).mpr ⟨k₂, rfl⟩
      have hp_mul : p₁ * p₂ = p₁₂ := by
        apply Subtype.ext
        rw [Subgroup.coe_mul]
        change pauliNUnitary k₁ _ _ * pauliNUnitary k₂ _ _ = pauliNUnitary (k₁ + k₂) _ _
        rw [pauliNUnitary_mul]
        simp
      rw [h₁, h₂]
      calc (p₁ * s₁) * (p₂ * s₂)
          = p₁ * (s₁ * p₂) * s₂ := by simp only [mul_assoc]
        _ = p₁ * (p₂ * s₁) * s₂ := by rw [hcomm p₂ hp₂ s₁]
        _ = (p₁ * p₂) * (s₁ * s₂) := by simp only [mul_assoc]
        _ = p₁₂ * (s₁ * s₂) := by rw [hp_mul]
    · refine ⟨-k, s⁻¹, C.stabilizer.inv_mem hs, ?_⟩
      let p : pauliQubitGroup n :=
        ⟨pauliNUnitary k (fun _ ↦ false) (fun _ ↦ false),
          pauliNUnitary_mem_pauliQubitGroup k _ _⟩
      have hp : p ∈ scalarPhaseSubgroup n := (mem_scalarPhaseSubgroup_iff n p).mpr ⟨k, rfl⟩
      have hpinv : p⁻¹ = ⟨pauliNUnitary (-k) (fun _ ↦ false) (fun _ ↦ false),
          pauliNUnitary_mem_pauliQubitGroup (-k) _ _⟩ :=
        Subtype.ext (by rw [Subgroup.coe_inv, pauliNUnitary_inv])
      rw [h, mul_inv_rev, ← hpinv, (hcomm p⁻¹ ((scalarPhaseSubgroup n).inv_mem hp) s⁻¹).symm]
  · rintro ⟨k, s, hs, rfl⟩
    exact Subgroup.mul_mem_sup ((mem_scalarPhaseSubgroup_iff n _).mpr ⟨k, rfl⟩) hs

/-- The stabilizer codespace `C.codespace ≤ QubitSpace n`: common `+1`-eigenspace of all
operators in `C.stabilizer`. -/
@[nolint defsWithUnderscore]
def codespace (C : PauliStabilizerCode n) : Submodule ℂ (QubitSpace n) where
  carrier := { ψ : QubitSpace n | ∀ g ∈ C.stabilizer,
    Matrix.toEuclideanLin
      ((g : Matrix.unitaryGroup (Fin n → Bool) ℂ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) ψ =
      ψ }
  zero_mem' _ _ := map_zero _
  add_mem' hψ hφ g hg := by rw [map_add, hψ g hg, hφ g hg]
  smul_mem' c ψ hψ g hg := by rw [map_smul, hψ g hg]

@[simp]
theorem mem_codespace_iff (C : PauliStabilizerCode n) (ψ : QubitSpace n) :
    ψ ∈ C.codespace ↔ ∀ g ∈ C.stabilizer,
      Matrix.toEuclideanLin
        ((g : Matrix.unitaryGroup (Fin n → Bool) ℂ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) ψ =
        ψ := by
  change ψ ∈ C.codespace.carrier ↔ _
  exact Iff.rfl

/-- If `C.stabilizer = Subgroup.closure gens`, then `ψ ∈ C.codespace` iff `ψ` is stabilized
by every generator in `gens`. -/
theorem mem_codespace_closure_iff {gens : Set (pauliQubitGroup n)}
    (C : PauliStabilizerCode n) (hS : C.stabilizer = Subgroup.closure gens) (ψ : QubitSpace n) :
    ψ ∈ C.codespace ↔ ∀ g ∈ gens,
      Matrix.toEuclideanLin
        ((g : Matrix.unitaryGroup (Fin n → Bool) ℂ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) ψ =
        ψ := by
  rw [mem_codespace_iff, hS]
  constructor
  · intro h g hg
    exact h g (Subgroup.subset_closure hg)
  · intro h g hg
    refine Subgroup.closure_induction (fun x hx ↦ h x hx) (by simp)
      (fun x y _ _ hx hy ↦ by
        rw [Subgroup.coe_mul, Matrix.UnitaryGroup.mul_val, Matrix.toLpLin_mul_same 2,
          LinearMap.comp_apply, hy, hx])
      (fun x hxmem hx ↦ ?_) hg
    have hx_inv : x⁻¹ = x := by
      have hsq : x * x = 1 := C.mul_self_eq_one (hS ▸ hxmem)
      exact (eq_inv_of_mul_eq_one_left hsq).symm
    rw [hx_inv]
    exact hx

/-- Extended code distance `D ∈ ℕ∞`: minimum Pauli weight of an element in
`C.normalizer \ C.phaseStabilizer`. -/
@[nolint defsWithUnderscore]
noncomputable def codeDistanceENat (C : PauliStabilizerCode n) : ℕ∞ :=
  ⨅ E ∈ { u : pauliQubitGroup n | u ∈ C.normalizer ∧ u ∉ C.phaseStabilizer },
    (pauliElementWeight E : ℕ∞)

/-- Natural-number code distance `D : ℕ`. -/
@[nolint defsWithUnderscore]
noncomputable def codeDistance (C : PauliStabilizerCode n) : ℕ :=
  sInf { w : ℕ | ∃ E : pauliQubitGroup n,
    E ∈ C.normalizer ∧ E ∉ C.phaseStabilizer ∧ pauliElementWeight E = w }

/-- Lower-bound characterization of `C.codeDistanceENat`. -/
theorem le_codeDistanceENat_iff (C : PauliStabilizerCode n) (d : ℕ∞) :
    d ≤ C.codeDistanceENat ↔ ∀ E : pauliQubitGroup n,
      E ∈ C.normalizer → E ∉ C.phaseStabilizer → d ≤ (pauliElementWeight E : ℕ∞) := by
  change d ≤ ⨅ E ∈ { u : pauliQubitGroup n | u ∈ C.normalizer ∧ u ∉ C.phaseStabilizer },
    (pauliElementWeight E : ℕ∞) ↔ _
  simp only [le_iInf_iff, Set.mem_ofPred_eq, and_imp]

/-- Upper-bound witness for `C.codeDistanceENat`. -/
theorem codeDistanceENat_le_of_mem (C : PauliStabilizerCode n) {E : pauliQubitGroup n}
    (hN : E ∈ C.normalizer) (hS : E ∉ C.phaseStabilizer) :
    C.codeDistanceENat ≤ pauliElementWeight E :=
  iInf₂_le E ⟨hN, hS⟩

/-- Exact characterization `C.codeDistanceENat = d` via lower bound and witness. -/
theorem codeDistanceENat_eq_iff (C : PauliStabilizerCode n) (d : ℕ) :
    C.codeDistanceENat = d ↔
      (∀ E ∈ C.normalizer, E ∉ C.phaseStabilizer → d ≤ pauliElementWeight E) ∧
        (∃ E ∈ C.normalizer, E ∉ C.phaseStabilizer ∧ pauliElementWeight E = d) := by
  constructor
  · intro h
    refine ⟨fun E hN hS ↦ ?_, ?_⟩
    · have := (le_codeDistanceENat_iff C d).mp h.ge E hN hS
      exact Nat.cast_le.mp this
    · have hlt : C.codeDistanceENat < (d + 1 : ℕ∞) := by
        rw [h]; exact_mod_cast Nat.lt_succ_self d
      rw [codeDistanceENat] at hlt
      obtain ⟨E, hlt'⟩ := iInf_lt_iff.mp hlt
      obtain ⟨⟨hN, hS⟩, hw⟩ := iInf_lt_iff.mp hlt'
      have hge : (d : ℕ∞) ≤ pauliElementWeight E := by
        have := (le_codeDistanceENat_iff C d).mp h.ge E hN hS
        exact this
      have hw1 : pauliElementWeight E < d + 1 := by exact_mod_cast hw
      have hw2 : d ≤ pauliElementWeight E := Nat.cast_le.mp hge
      exact ⟨E, hN, hS, by omega⟩
  · rintro ⟨hlb, ⟨E, hN, hS, hw⟩⟩
    refine le_antisymm ?_ ?_
    · exact (codeDistanceENat_le_of_mem C hN hS).trans_eq (by rw [hw])
    · rw [le_codeDistanceENat_iff]
      intro F hNF hSF
      exact Nat.cast_le.mpr (hlb F hNF hSF)

/-- When `C.codeDistanceENat = (d : ℕ∞)`, `C.codeDistance = d`. -/
theorem codeDistance_eq_of_codeDistanceENat_eq (C : PauliStabilizerCode n) {d : ℕ}
    (h : C.codeDistanceENat = d) : C.codeDistance = d := by
  obtain ⟨hlb, ⟨E, hN, hS, hw⟩⟩ := (codeDistanceENat_eq_iff C d).mp h
  refine le_antisymm ?_ ?_
  · exact Nat.sInf_le ⟨E, hN, hS, hw⟩
  · refine le_csInf ⟨pauliElementWeight E, E, hN, hS, rfl⟩ ?_
    rintro w ⟨F, hNF, hSF, rfl⟩
    exact hlb F hNF hSF

/-- Stabilizer syndrome of a Pauli operator `e` relative to a family of generators
`g : Fin m → _`: `j`-th entry is `0` iff `e` commutes with `g j`, and `1` iff they anticommute. -/
@[nolint defsWithUnderscore]
noncomputable def pauliSyndrome {n m : ℕ} (g : Fin m → pauliQubitGroup n)
    (e : pauliQubitGroup n) : Fin m → ZMod 2 :=
  fun j ↦
    let pg := (equivPauliQubitGroup n).symm (g j)
    let pe := (equivPauliQubitGroup n).symm e
    symplecticInner pg.2.1 pg.2.2 pe.2.1 pe.2.2

/-- Coordinate evaluation of `pauliSyndrome`. -/
@[simp]
theorem pauliSyndrome_apply {n m : ℕ} (g : Fin m → pauliQubitGroup n)
    (e : pauliQubitGroup n) (j : Fin m) :
    pauliSyndrome g e j =
      symplecticInner ((equivPauliQubitGroup n).symm (g j)).2.1
        ((equivPauliQubitGroup n).symm (g j)).2.2
        ((equivPauliQubitGroup n).symm e).2.1
        ((equivPauliQubitGroup n).symm e).2.2 := by
  rfl

/-- Syndrome vanishes iff `e` commutes with every generator `g j`. -/
theorem pauliSyndrome_eq_zero_iff {n m : ℕ} (g : Fin m → pauliQubitGroup n)
    (e : pauliQubitGroup n) :
    pauliSyndrome g e = 0 ↔ ∀ j : Fin m, Commute (g j) e := by
  have hg_eq : ∀ j : Fin m,
      (g j : Matrix.unitaryGroup (Fin n → Bool) ℂ) =
        pauliNUnitary ((equivPauliQubitGroup n).symm (g j)).1
          ((equivPauliQubitGroup n).symm (g j)).2.1
          ((equivPauliQubitGroup n).symm (g j)).2.2 := by
    intro j
    have h := congrArg (fun x : pauliQubitGroup n ↦ x.1)
      ((equivPauliQubitGroup n).apply_symm_apply (g j))
    exact h.symm
  have he_eq : (e : Matrix.unitaryGroup (Fin n → Bool) ℂ) =
      pauliNUnitary ((equivPauliQubitGroup n).symm e).1
        ((equivPauliQubitGroup n).symm e).2.1
        ((equivPauliQubitGroup n).symm e).2.2 := by
    have h := congrArg (fun x : pauliQubitGroup n ↦ x.1)
      ((equivPauliQubitGroup n).apply_symm_apply e)
    exact h.symm
  simp only [funext_iff, Pi.zero_apply, pauliSyndrome]
  refine forall_congr' fun j ↦ ?_
  rw [← commute_pauliNUnitary_iff ((equivPauliQubitGroup n).symm (g j)).1
    ((equivPauliQubitGroup n).symm e).1]
  constructor
  · intro hc
    apply Subtype.ext
    rw [Subgroup.coe_mul, Subgroup.coe_mul, hg_eq j, he_eq]
    exact hc.eq
  · intro hc
    change _ * _ = _ * _
    rw [← hg_eq j, ← he_eq]
    exact congrArg Subtype.val hc.eq

/-- The finite subset of `pauliQubitGroup n` consisting of all elements of `C.stabilizer`. -/
@[nolint defsWithUnderscore]
noncomputable def stabFinset (C : PauliStabilizerCode n) : Finset (pauliQubitGroup n) := by
  classical
  exact ((Finset.univ : Finset (ZMod 4 × (Fin n → Bool) × (Fin n → Bool))).filter
    fun p ↦ equivPauliQubitGroup n p ∈ C.stabilizer).map
    ⟨equivPauliQubitGroup n, (equivPauliQubitGroup n).injective⟩

@[simp]
theorem mem_stabFinset_iff (C : PauliStabilizerCode n) (g : pauliQubitGroup n) :
    g ∈ C.stabFinset ↔ g ∈ C.stabilizer := by
  rw [stabFinset]
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk]
  exact ⟨fun ⟨p, hp, hpe⟩ ↦ hpe ▸ hp, fun hg ↦ ⟨(equivPauliQubitGroup n).symm g, by simpa,
    by simp⟩⟩

/-- Cardinality of `C.stabFinset` equals `Nat.card C.stabilizer`. -/
theorem stabFinset_card_eq_natCard (C : PauliStabilizerCode n) :
    C.stabFinset.card = Nat.card C.stabilizer := by
  let e : C.stabFinset ≃ C.stabilizer :=
    { toFun := fun g ↦ ⟨g.1, (C.mem_stabFinset_iff g.1).mp g.2⟩
      invFun := fun g ↦ ⟨g.1, (C.mem_stabFinset_iff g.1).mpr g.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Fintype.card_coe C.stabFinset, ← Nat.card_eq_fintype_card, Nat.card_congr e]

/-- Orthogonal projector onto `C.codespace` given by averaging over `C.stabilizer`:
`P = |S|⁻¹ ∑_{g ∈ S} U_g`. -/
@[nolint defsWithUnderscore]
noncomputable def codespaceProjector (C : PauliStabilizerCode n) :
    QubitSpace n →ₗ[ℂ] QubitSpace n :=
  ((C.stabFinset.card : ℂ)⁻¹) • ∑ g ∈ C.stabFinset,
    Matrix.toEuclideanLin ((g.1 : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
      Matrix (Fin n → Bool) (Fin n → Bool) ℂ)

/-- Definitional expansion of `C.codespaceProjector`. -/
theorem codespaceProjector_def (C : PauliStabilizerCode n) :
    C.codespaceProjector = ((C.stabFinset.card : ℂ)⁻¹) • ∑ g ∈ C.stabFinset,
      Matrix.toEuclideanLin ((g.1 : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
        Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
  change ((C.stabFinset.card : ℂ)⁻¹) • ∑ g ∈ C.stabFinset,
    Matrix.toEuclideanLin ((g.1 : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
      Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = _
  rfl

private lemma stabFinset_card_pos (C : PauliStabilizerCode n) : 0 < C.stabFinset.card :=
  Finset.card_pos.mpr ⟨1, (C.mem_stabFinset_iff 1).mpr C.stabilizer.one_mem⟩

/-- `codespaceProjector C` fixes every vector in `C.codespace`. -/
theorem codespaceProjector_eq_self_of_mem (C : PauliStabilizerCode n) {ψ : QubitSpace n}
    (hψ : ψ ∈ C.codespace) : C.codespaceProjector ψ = ψ := by
  rw [codespaceProjector_def]
  simp only [LinearMap.smul_apply, LinearMap.sum_apply]
  have hterm : ∀ g ∈ C.stabFinset, Matrix.toEuclideanLin
      ((g.1 : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
        Matrix (Fin n → Bool) (Fin n → Bool) ℂ) ψ = ψ :=
    fun g hg ↦ hψ g ((C.mem_stabFinset_iff g).mp hg)
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (C.stabFinset_card_pos).ne'), one_smul]

/-- Every output of `codespaceProjector C` lies in `C.codespace`. -/
theorem codespaceProjector_mem_codespace (C : PauliStabilizerCode n) (ψ : QubitSpace n) :
    C.codespaceProjector ψ ∈ C.codespace := by
  rw [mem_codespace_iff]
  intro h hh
  rw [codespaceProjector_def]
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
  congr 1
  refine Finset.sum_bij (fun g _ ↦ h * g) ?_ ?_ ?_ ?_
  · intro g hg
    rw [mem_stabFinset_iff] at hg ⊢
    exact C.stabilizer.mul_mem hh hg
  · intro g₁ _ g₂ _ heq
    exact mul_left_cancel heq
  · intro g hg
    refine ⟨h⁻¹ * g, (C.mem_stabFinset_iff _).mpr
      (C.stabilizer.mul_mem (C.stabilizer.inv_mem hh) ((C.mem_stabFinset_iff _).mp hg)), ?_⟩
    simp
  · intro g _
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same 2]
    rfl

/-- `codespaceProjector C` is idempotent: `P ∘ₗ P = P`. -/
theorem codespaceProjector_comp_self (C : PauliStabilizerCode n) :
    C.codespaceProjector ∘ₗ C.codespaceProjector = C.codespaceProjector := by
  ext1 ψ
  exact C.codespaceProjector_eq_self_of_mem (C.codespaceProjector_mem_codespace ψ)

/-- The range of `codespaceProjector C` equals `C.codespace`. -/
theorem range_codespaceProjector (C : PauliStabilizerCode n) :
    LinearMap.range C.codespaceProjector = C.codespace := by
  ext ψ
  constructor
  · rintro ⟨φ, rfl⟩
    exact C.codespaceProjector_mem_codespace φ
  · intro hψ
    exact ⟨ψ, C.codespaceProjector_eq_self_of_mem hψ⟩

private lemma trace_toEuclideanLin_eq_matrix_trace {n : ℕ}
    (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    LinearMap.trace ℂ (QubitSpace n) (Matrix.toEuclideanLin M) = M.trace := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq]

/-- Exact stabilizer codespace dimension formula: `dim_ℂ C.codespace * |S| = 2^n`. -/
theorem finrank_codespace_mul_natCard (C : PauliStabilizerCode n) :
    Module.finrank ℂ C.codespace * Nat.card C.stabilizer = 2 ^ n := by
  have htr : LinearMap.trace ℂ (QubitSpace n) C.codespaceProjector =
      (Module.finrank ℂ C.codespace : ℂ) := by
    rw [← C.range_codespaceProjector]
    exact (LinearMap.IsIdempotentElem.isProj_range _ C.codespaceProjector_comp_self).trace
  have htr_sum : LinearMap.trace ℂ (QubitSpace n) C.codespaceProjector =
      ((C.stabFinset.card : ℂ)⁻¹) *
        ∑ g ∈ C.stabFinset, (((g.1 : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
          Matrix (Fin n → Bool) (Fin n → Bool) ℂ).trace) := by
    rw [codespaceProjector_def]
    simp only [map_smul, map_sum, trace_toEuclideanLin_eq_matrix_trace, smul_eq_mul]
  have hg_tr : ∀ g ∈ C.stabFinset,
      (((g.1 : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
        Matrix (Fin n → Bool) (Fin n → Bool) ℂ).trace) =
        if g = 1 then (2 ^ n : ℂ) else 0 := by
    intro g hg
    rw [mem_stabFinset_iff] at hg
    obtain ⟨k, x, z, hk, hg_eq⟩ := C.eq_pauliNUnitary_phase_zero_or_two hg
    rw [hg_eq, coe_pauliNUnitary]
    by_cases hx : x = (fun _ ↦ false) ∧ z = (fun _ ↦ false)
    · rcases hx with ⟨hx0, hz0⟩
      have hk0 : k = 0 := by
        rcases hk with rfl | rfl
        · rfl
        · exfalso
          have hmem : ⟨pauliNegOne n, pauliNegOne_mem_pauliQubitGroup n⟩ ∈ C.stabilizer := by
            have heq : (⟨pauliNegOne n, pauliNegOne_mem_pauliQubitGroup n⟩ : pauliQubitGroup n) =
                g := by
              apply Subtype.ext
              change pauliNegOne n = g.1
              rw [pauliNegOne_def, hg_eq, hx0, hz0]
            exact heq ▸ hg
          exact C.negOne_notMem hmem
      have hg1 : g = 1 := by
        apply Subtype.ext
        rw [hg_eq, hk0, hx0, hz0]
        exact pauliNUnitary_zero_false_false
      simp only [hg1, ↓reduceIte, hx0, hz0, hk0]
      have hmat1 : pauliNMat (n := n) 0 (fun _ ↦ false) (fun _ ↦ false) = 1 :=
        pauliNMat_zero_false_false
      rw [hmat1, Matrix.trace_one, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      push_cast; ring
    · have hgne : g ≠ 1 := by
        intro h1
        have hval := congrArg (fun u : pauliQubitGroup n ↦ u.1) h1
        rw [hg_eq] at hval
        have h1' : ((1 : pauliQubitGroup n) : Matrix.unitaryGroup (Fin n → Bool) ℂ) =
            pauliNUnitary 0 (fun _ ↦ false) (fun _ ↦ false) := by
          exact pauliNUnitary_zero_false_false.symm
        rw [h1'] at hval
        have hp := pauliNUnitary_injective (a₁ := (k, x, z))
          (a₂ := (0, fun _ ↦ false, fun _ ↦ false)) hval
        exact hx ⟨congrArg (Prod.fst ∘ Prod.snd) hp, congrArg (Prod.snd ∘ Prod.snd) hp⟩
      simp only [hgne, ↓reduceIte]
      change (∑ a : Fin n → Bool, pauliNMat k x z a a) = 0
      have hdiag : ∀ a : Fin n → Bool, pauliNMat k x z a a =
          pauliPhase k * ∏ i : Fin n, pauliBitMat (x i) (z i)
            (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (a i)) := fun a ↦ rfl
      simp_rw [hdiag, ← Finset.mul_sum]
      have hsum : (∑ a : Fin n → Bool, ∏ i : Fin n,
          pauliBitMat (x i) (z i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (a i))) =
          ∏ i : Fin n, ∑ a' : Bool,
            pauliBitMat (x i) (z i) (finTwoEquiv.symm a') (finTwoEquiv.symm a') :=
        (Fintype.prod_sum fun i a' ↦
          pauliBitMat (x i) (z i) (finTwoEquiv.symm a') (finTwoEquiv.symm a')).symm
      rw [hsum]
      have hex : ∃ i : Fin n, x i ≠ false ∨ z i ≠ false := by
        by_contra hall
        push Not at hall
        exact hx ⟨funext fun i ↦ (hall i).1, funext fun i ↦ (hall i).2⟩
      obtain ⟨i, hi⟩ := hex
      have hzi : (∑ a' : Bool, pauliBitMat (x i) (z i)
          (finTwoEquiv.symm a') (finTwoEquiv.symm a')) = 0 := by
        cases hxi : x i <;> cases hzi' : z i
        · simp [hxi, hzi'] at hi
        · simp [finTwoEquiv]
        · simp [finTwoEquiv]
        · simp [finTwoEquiv]
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hzi, mul_zero]
  rw [Finset.sum_congr rfl hg_tr,
    Finset.sum_ite_eq' C.stabFinset (1 : pauliQubitGroup n), htr] at htr_sum
  simp only [(C.mem_stabFinset_iff 1).mpr C.stabilizer.one_mem, ↓reduceIte] at htr_sum
  have hcard_ne : (C.stabFinset.card : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr C.stabFinset_card_pos.ne'
  have hmul_c : (Module.finrank ℂ C.codespace : ℂ) * (C.stabFinset.card : ℂ) = (2 ^ n : ℕ) := by
    calc (Module.finrank ℂ C.codespace : ℂ) * (C.stabFinset.card : ℂ)
        = ((C.stabFinset.card : ℂ)⁻¹ * (2 ^ n : ℂ)) *
            (C.stabFinset.card : ℂ) := by rw [htr_sum]
      _ = (2 ^ n : ℂ) := by
          rw [mul_assoc, mul_comm (2 ^ n : ℂ), ← mul_assoc, inv_mul_cancel₀ hcard_ne, one_mul]
      _ = ((2 ^ n : ℕ) : ℂ) := by push_cast; ring
  have hnat : Module.finrank ℂ C.codespace * C.stabFinset.card = 2 ^ n := by
    exact_mod_cast hmul_c
  rwa [C.stabFinset_card_eq_natCard] at hnat

/-- For any `PauliStabilizerCode n`, the codespace is nontrivial (`C.codespace ≠ ⊥`). -/
theorem codespace_ne_bot (C : PauliStabilizerCode n) : C.codespace ≠ ⊥ := by
  intro hbot
  have h := C.finrank_codespace_mul_natCard
  rw [hbot, finrank_bot, zero_mul] at h
  exact (pow_ne_zero n (by decide : (2 : ℕ) ≠ 0)) h.symm

/-- Predicate asserting that `X̄, Z̄ : Fin K → pauliQubitGroup n` form `K` canonical logical
Pauli pairs for `C : PauliStabilizerCode n`: each operator lies in
`C.normalizer \ C.phaseStabilizer`, each squares to `1`, distinct pairs commute, and
`X̄ a`, `Z̄ a` anticommute. -/
@[nolint defsWithUnderscore]
def IsLogicalPauliBasis (C : PauliStabilizerCode n) {K : ℕ}
    (logX logZ : Fin K → pauliQubitGroup n) : Prop :=
  (∀ a, logX a ∈ C.normalizer ∧ logX a ∉ C.phaseStabilizer) ∧
  (∀ a, logZ a ∈ C.normalizer ∧ logZ a ∉ C.phaseStabilizer) ∧
  (∀ a, logX a * logX a = 1 ∧ logZ a * logZ a = 1) ∧
  (∀ a b, Commute (logX a) (logX b) ∧ Commute (logZ a) (logZ b)) ∧
  (∀ a b, a ≠ b → Commute (logX a) (logZ b)) ∧
  (∀ a, ((logX a : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
      Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
      ((logZ a : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
        Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
    -(((logZ a : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
      Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
      ((logX a : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
        Matrix (Fin n → Bool) (Fin n → Bool) ℂ)))

/-- Unfolding characterization of `IsLogicalPauliBasis`. -/
theorem isLogicalPauliBasis_iff (C : PauliStabilizerCode n) {K : ℕ}
    (logX logZ : Fin K → pauliQubitGroup n) :
    C.IsLogicalPauliBasis logX logZ ↔
      (∀ a, logX a ∈ C.normalizer ∧ logX a ∉ C.phaseStabilizer) ∧
      (∀ a, logZ a ∈ C.normalizer ∧ logZ a ∉ C.phaseStabilizer) ∧
      (∀ a, logX a * logX a = 1 ∧ logZ a * logZ a = 1) ∧
      (∀ a b, Commute (logX a) (logX b) ∧ Commute (logZ a) (logZ b)) ∧
      (∀ a b, a ≠ b → Commute (logX a) (logZ b)) ∧
      (∀ a, ((logX a : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
          Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
          ((logZ a : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
            Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
        -(((logZ a : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
          Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
          ((logX a : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
            Matrix (Fin n → Bool) (Fin n → Bool) ℂ))) := by
  change ((∀ a, logX a ∈ C.normalizer ∧ logX a ∉ C.phaseStabilizer) ∧ _) ↔ _
  exact Iff.rfl

end PauliStabilizerCode

end StabilizerCode

end Papers.arxiv_2503_05249
