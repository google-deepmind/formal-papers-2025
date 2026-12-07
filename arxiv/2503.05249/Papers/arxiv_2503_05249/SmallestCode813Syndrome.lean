module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: En-Jui Chang, "Quantum dual extended
   Hamming code immune to collective coherent errors", arXiv:2503.05249 (v5),
   https://arxiv.org/abs/2503.05249v5, DOI: https://doi.org/10.1103/qzd2-b2mx. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_05249.SmallestCode813States

import Mathlib.Tactic.FinCases

/-!
# Table II Syndrome Extraction, Degeneracy, and Recovery for `[[8, 1, 3]]`

Formalization of Table II syndrome extraction, `Z`-coset degeneracy, single-error recovery,
and composite CC + Pauli syndrome separation for the `[[8, 1, 3]]` dual extended Hamming code
(`arXiv:2503.05249v5`, Section III.A, lines 359-378):
1. Explicit Table II syndrome rows `tableIISyndromeX`, `tableIISyndromeY`, `tableIISyndromeZ`
   verified against `pauliSyndrome (dualCodeGen 2)` on all 24 weight-1 Pauli errors.
2. Pairwise distinctness of all 16 `(X_j, Y_j)` syndromes, disjointness from `Z_k`, and exact
   two-to-one degeneracy `Z_q * Z_{q+4} ∈ code813.phaseStabilizer` on the 4 `Z` cosets.
3. Table II decoder `recoverOp813` and single-error recovery theorem
   `code813_weight_le_one_recovery`.
4. Pairwise orthogonality of `ψ`, `X_m ψ`, `Y_m ψ`, `Z_m ψ` across distinct syndrome eigenspaces
   (`code813_syndrome_orthogonality`).

## Source correspondence

- `arxiv.tex`, Section III.A, Table II (`tab:syndrome_813`,
  lines 359-378) (formalized for `arXiv:2503.05249v5`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_05249

open Finset QuantumInformation PauliStabilizerCode
open scoped InnerProductSpace Matrix

/-! ### 1. Table II Syndrome Lookup, Distinctness, and Degeneracy -/

section SyndromeRecovery813

/-- Table II syndrome rows for single-qubit `X_j` errors (`j : Fin 8`). -/
@[nolint defsWithUnderscore]
def tableIISyndromeX (j : Fin 8) : Fin 7 → ZMod 2 :=
  match j with
  | 0 => ![1, 0, 0, 1, 0, 0, 0]
  | 1 => ![1, 0, 1, 0, 1, 0, 0]
  | 2 => ![0, 1, 0, 0, 0, 1, 0]
  | 3 => ![0, 1, 1, 0, 0, 0, 1]
  | 4 => ![0, 0, 0, 1, 0, 0, 0]
  | 5 => ![0, 0, 0, 0, 1, 0, 0]
  | 6 => ![0, 0, 0, 0, 0, 1, 0]
  | 7 => ![0, 0, 0, 0, 0, 0, 1]

/-- Table II syndrome rows for single-qubit `Y_j` errors (`j : Fin 8`). -/
@[nolint defsWithUnderscore]
def tableIISyndromeY (j : Fin 8) : Fin 7 → ZMod 2 :=
  match j with
  | 0 => ![1, 1, 1, 1, 0, 0, 0]
  | 1 => ![1, 1, 1, 0, 1, 0, 0]
  | 2 => ![1, 1, 1, 0, 0, 1, 0]
  | 3 => ![1, 1, 1, 0, 0, 0, 1]
  | 4 => ![0, 1, 1, 1, 0, 0, 0]
  | 5 => ![0, 1, 0, 0, 1, 0, 0]
  | 6 => ![1, 0, 1, 0, 0, 1, 0]
  | 7 => ![1, 0, 0, 0, 0, 0, 1]

/-- Table II syndrome rows for single-qubit `Z_j` errors (`j : Fin 8`). -/
@[nolint defsWithUnderscore]
def tableIISyndromeZ (j : Fin 8) : Fin 7 → ZMod 2 :=
  match j with
  | 0 => ![0, 1, 1, 0, 0, 0, 0]
  | 1 => ![0, 1, 0, 0, 0, 0, 0]
  | 2 => ![1, 0, 1, 0, 0, 0, 0]
  | 3 => ![1, 0, 0, 0, 0, 0, 0]
  | 4 => ![0, 1, 1, 0, 0, 0, 0]
  | 5 => ![0, 1, 0, 0, 0, 0, 0]
  | 6 => ![1, 0, 1, 0, 0, 0, 0]
  | 7 => ![1, 0, 0, 0, 0, 0, 0]

private noncomputable def dualCodeGen2 : Fin 7 → pauliQubitGroup 8 := dualCodeGen 2

private lemma dualCodeGen2_eq_unpacked :
    (∀ idx : Fin 7,
      ((equivPauliQubitGroup 8).symm (dualCodeGen2 idx)).2.1 = match idx with
        | 0 => ![false, false, true, true, false, false, true, true]
        | 1 => ![true, true, false, false, true, true, false, false]
        | 2 => ![true, false, true, false, true, false, true, false]
        | 3 => fun _ ↦ false
        | 4 => fun _ ↦ false
        | 5 => fun _ ↦ false
        | 6 => fun _ ↦ false) ∧
    (∀ idx : Fin 7,
      ((equivPauliQubitGroup 8).symm (dualCodeGen2 idx)).2.2 = match idx with
        | 0 => ![true, true, false, false, false, false, false, false]
        | 1 => ![false, false, true, true, false, false, false, false]
        | 2 => ![false, true, false, true, false, false, false, false]
        | 3 => ![true, false, false, false, true, false, false, false]
        | 4 => ![false, true, false, false, false, true, false, false]
        | 5 => ![false, false, true, false, false, false, true, false]
        | 6 => ![false, false, false, true, false, false, false, true]) := by
  have h0 : dualCodeGen2 0 =
      ⟨pauliNUnitary 0 ![false, false, true, true, false, false, true, true]
          ![true, true, false, false, false, false, false, false],
        pauliNUnitary_mem_pauliQubitGroup 0 _ _⟩ := dualCodeGen_two_0
  have h1 : dualCodeGen2 1 =
      ⟨pauliNUnitary 0 ![true, true, false, false, true, true, false, false]
          ![false, false, true, true, false, false, false, false],
        pauliNUnitary_mem_pauliQubitGroup 0 _ _⟩ := dualCodeGen_two_1
  have h2 : dualCodeGen2 2 =
      ⟨pauliNUnitary 0 ![true, false, true, false, true, false, true, false]
          ![false, true, false, true, false, false, false, false],
        pauliNUnitary_mem_pauliQubitGroup 0 _ _⟩ := dualCodeGen_two_2
  have h3 : dualCodeGen2 3 =
      ⟨pauliNUnitary 2 (fun _ ↦ false) ![true, false, false, false, true, false, false, false],
        pauliNUnitary_mem_pauliQubitGroup 2 _ _⟩ := dualCodeGen_two_3
  have h4 : dualCodeGen2 4 =
      ⟨pauliNUnitary 2 (fun _ ↦ false) ![false, true, false, false, false, true, false, false],
        pauliNUnitary_mem_pauliQubitGroup 2 _ _⟩ := dualCodeGen_two_4
  have h5 : dualCodeGen2 5 =
      ⟨pauliNUnitary 2 (fun _ ↦ false) ![false, false, true, false, false, false, true, false],
        pauliNUnitary_mem_pauliQubitGroup 2 _ _⟩ := dualCodeGen_two_5
  have h6 : dualCodeGen2 6 =
      ⟨pauliNUnitary 2 (fun _ ↦ false) ![false, false, false, true, false, false, false, true],
        pauliNUnitary_mem_pauliQubitGroup 2 _ _⟩ := dualCodeGen_two_6
  constructor <;> intro idx <;> fin_cases idx <;>
    simp [h0, h1, h2, h3, h4, h5, h6]

/-- Exact Table II verification for `X_j` (`j : Fin 8`). -/
theorem pauliSyndrome_code813_siteX (j : Fin 8) :
    pauliSyndrome (dualCodeGen 2) ⟨pauliSiteX j, pauliSiteX_mem_pauliQubitGroup j⟩ =
      tableIISyndromeX j := by
  ext idx
  change pauliSyndrome dualCodeGen2 ⟨pauliSiteX j, pauliSiteX_mem_pauliQubitGroup j⟩ idx =
    tableIISyndromeX j idx
  rw [pauliSyndrome_apply, symplecticInner_def]
  have hpe : (equivPauliQubitGroup 8).symm ⟨pauliSiteX j, pauliSiteX_mem_pauliQubitGroup j⟩ =
      ⟨0, Function.update (fun _ ↦ false) j true, fun _ ↦ false⟩ := by
    simp [pauliSiteX_def]
  rw [hpe, dualCodeGen2_eq_unpacked.1 idx, dualCodeGen2_eq_unpacked.2 idx]
  fin_cases j <;> fin_cases idx <;> decide

/-- Exact Table II verification for `Y_j` (`j : Fin 8`). -/
theorem pauliSyndrome_code813_siteY (j : Fin 8) :
    pauliSyndrome (dualCodeGen 2) ⟨pauliSiteY j, pauliSiteY_mem_pauliQubitGroup j⟩ =
      tableIISyndromeY j := by
  ext idx
  change pauliSyndrome dualCodeGen2 ⟨pauliSiteY j, pauliSiteY_mem_pauliQubitGroup j⟩ idx =
    tableIISyndromeY j idx
  rw [pauliSyndrome_apply, symplecticInner_def]
  have hpe : (equivPauliQubitGroup 8).symm ⟨pauliSiteY j, pauliSiteY_mem_pauliQubitGroup j⟩ =
      ⟨0, Function.update (fun _ ↦ false) j true, Function.update (fun _ ↦ false) j true⟩ := by
    simp [pauliSiteY_def]
  rw [hpe, dualCodeGen2_eq_unpacked.1 idx, dualCodeGen2_eq_unpacked.2 idx]
  fin_cases j <;> fin_cases idx <;> decide

/-- Exact Table II verification for `Z_j` (`j : Fin 8`). -/
theorem pauliSyndrome_code813_siteZ (j : Fin 8) :
    pauliSyndrome (dualCodeGen 2) ⟨pauliSiteZ j, pauliSiteZ_mem_pauliQubitGroup j⟩ =
      tableIISyndromeZ j := by
  ext idx
  change pauliSyndrome dualCodeGen2 ⟨pauliSiteZ j, pauliSiteZ_mem_pauliQubitGroup j⟩ idx =
    tableIISyndromeZ j idx
  rw [pauliSyndrome_apply, symplecticInner_def]
  have hpe : (equivPauliQubitGroup 8).symm ⟨pauliSiteZ j, pauliSiteZ_mem_pauliQubitGroup j⟩ =
      ⟨0, fun _ ↦ false, Function.update (fun _ ↦ false) j true⟩ := by
    simp [pauliSiteZ_def]
  rw [hpe, dualCodeGen2_eq_unpacked.1 idx, dualCodeGen2_eq_unpacked.2 idx]
  fin_cases j <;> fin_cases idx <;> decide

/-- Every weight-1 Pauli error on `code813` has a nonzero syndrome; all 16 `X_j`/`Y_j` syndromes
are pairwise distinct and disjoint from `Z_k`; and the 4 `Z` cosets `{Z_q, Z_{q+4}}` are
pairwise distinct with `Z_q * Z_{q+4} ∈ code813.phaseStabilizer` (degeneracy). -/
theorem tableII_distinctness_and_degeneracy :
    (∀ j : Fin 8, tableIISyndromeX j ≠ 0 ∧ tableIISyndromeY j ≠ 0 ∧ tableIISyndromeZ j ≠ 0) ∧
    (∀ i j : Fin 8, (tableIISyndromeX i = tableIISyndromeX j → i = j) ∧
      (tableIISyndromeY i = tableIISyndromeY j → i = j) ∧
      tableIISyndromeX i ≠ tableIISyndromeY j ∧
      tableIISyndromeX i ≠ tableIISyndromeZ j ∧
      tableIISyndromeY i ≠ tableIISyndromeZ j) ∧
    (∀ q₁ q₂ : Fin 4,
      (tableIISyndromeZ (Fin.castAdd 4 q₁) = tableIISyndromeZ (Fin.castAdd 4 q₂) → q₁ = q₂) ∧
      tableIISyndromeZ (Fin.castAdd 4 q₁) = tableIISyndromeZ (Fin.natAdd 4 q₁)) ∧
    (∀ q : Fin 4,
      (⟨pauliSiteZ (Fin.castAdd 4 q), pauliSiteZ_mem_pauliQubitGroup _⟩ : pauliQubitGroup 8) *
        ⟨pauliSiteZ (Fin.natAdd 4 q), pauliSiteZ_mem_pauliQubitGroup _⟩ ∈
          code813.phaseStabilizer) := by
  refine ⟨fun j ↦ ?_, fun i j ↦ ?_, fun q₁ q₂ ↦ ?_, fun q ↦ ?_⟩
  · fin_cases j <;> decide
  · fin_cases i <;> fin_cases j <;> decide
  · fin_cases q₁ <;> fin_cases q₂ <;> decide
  · have hmul :
        (⟨pauliSiteZ (Fin.castAdd 4 q), pauliSiteZ_mem_pauliQubitGroup _⟩ : pauliQubitGroup 8) *
          ⟨pauliSiteZ (Fin.natAdd 4 q), pauliSiteZ_mem_pauliQubitGroup _⟩ =
          ⟨pauliNUnitary 2 (fun _ ↦ false) (fun _ ↦ false),
              pauliNUnitary_mem_pauliQubitGroup 2 _ _⟩ *
            dualCodeGen2 (Fin.natAdd 3 q) := by
      apply Subtype.ext
      rw [Subgroup.coe_mul, Subgroup.coe_mul]
      change (pauliSiteZ (Fin.castAdd 4 q) : Matrix.unitaryGroup (Fin 8 → Bool) ℂ) *
          pauliSiteZ (Fin.natAdd 4 q) =
        pauliNUnitary 2 (fun _ ↦ false) (fun _ ↦ false) *
          ((dualCodeGen2 (Fin.natAdd 3 q) : pauliQubitGroup 8) :
            Matrix.unitaryGroup (Fin 8 → Bool) ℂ)
      rw [pauliSiteZ_def, pauliSiteZ_def, pauliNUnitary_mul]
      have hd3 : dualCodeGen2 3 = ⟨pauliNUnitary 2 (fun _ ↦ false)
          ![true, false, false, false, true, false, false, false],
          pauliNUnitary_mem_pauliQubitGroup 2 _ _⟩ := dualCodeGen_two_3
      have hd4 : dualCodeGen2 4 = ⟨pauliNUnitary 2 (fun _ ↦ false)
          ![false, true, false, false, false, true, false, false],
          pauliNUnitary_mem_pauliQubitGroup 2 _ _⟩ := dualCodeGen_two_4
      have hd5 : dualCodeGen2 5 = ⟨pauliNUnitary 2 (fun _ ↦ false)
          ![false, false, true, false, false, false, true, false],
          pauliNUnitary_mem_pauliQubitGroup 2 _ _⟩ := dualCodeGen_two_5
      have hd6 : dualCodeGen2 6 = ⟨pauliNUnitary 2 (fun _ ↦ false)
          ![false, false, false, true, false, false, false, true],
          pauliNUnitary_mem_pauliQubitGroup 2 _ _⟩ := dualCodeGen_two_6
      have hq4 : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by revert q; decide
      rcases hq4 with rfl | rfl | rfl | rfl
      · rw [show Fin.natAdd 3 (0 : Fin 4) = 3 from rfl, hd3]
        dsimp only; rw [pauliNUnitary_mul]
        exact congr (congrArg₂ pauliNUnitary (by decide) rfl)
          (funext fun p ↦ by fin_cases p <;> decide)
      · rw [show Fin.natAdd 3 (1 : Fin 4) = 4 from rfl, hd4]
        dsimp only; rw [pauliNUnitary_mul]
        exact congr (congrArg₂ pauliNUnitary (by decide) rfl)
          (funext fun p ↦ by fin_cases p <;> decide)
      · rw [show Fin.natAdd 3 (2 : Fin 4) = 5 from rfl, hd5]
        dsimp only; rw [pauliNUnitary_mul]
        exact congr (congrArg₂ pauliNUnitary (by decide) rfl)
          (funext fun p ↦ by fin_cases p <;> decide)
      · rw [show Fin.natAdd 3 (3 : Fin 4) = 6 from rfl, hd6]
        dsimp only; rw [pauliNUnitary_mul]
        exact congr (congrArg₂ pauliNUnitary (by decide) rfl)
          (funext fun p ↦ by fin_cases p <;> decide)
    rw [hmul, PauliStabilizerCode.mem_phaseStabilizer_iff]
    refine ⟨2, dualCodeGen2 (Fin.natAdd 3 q), ?_, rfl⟩
    rw [code813_def, dualCode_def, ofGenerators_stabilizer]
    exact Subgroup.subset_closure ⟨Fin.natAdd 3 q, rfl⟩

/-- Table II lookup recovery operator `recoverOp813 : (Fin 7 → ZMod 2) → pauliQubitGroup 8`. -/
@[nolint defsWithUnderscore]
noncomputable def recoverOp813 (s : Fin 7 → ZMod 2) : pauliQubitGroup 8 :=
  if hX : ∃ j : Fin 8, s = tableIISyndromeX j then
    let j := hX.choose
    ⟨pauliSiteX j, pauliSiteX_mem_pauliQubitGroup j⟩
  else if hY : ∃ j : Fin 8, s = tableIISyndromeY j then
    let j := hY.choose
    ⟨pauliSiteY j, pauliSiteY_mem_pauliQubitGroup j⟩
  else if hZ : ∃ q : Fin 4, s = tableIISyndromeZ (Fin.castAdd 4 q) then
    let q := hZ.choose
    ⟨pauliSiteZ (Fin.castAdd 4 q), pauliSiteZ_mem_pauliQubitGroup _⟩
  else 1

private lemma pauliNUnitary_eq_scalar_mul_zero {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    (⟨pauliNUnitary k x z, pauliNUnitary_mem_pauliQubitGroup k x z⟩ : pauliQubitGroup n) =
      ⟨pauliNUnitary k (fun _ ↦ false) (fun _ ↦ false),
          pauliNUnitary_mem_pauliQubitGroup k _ _⟩ *
        ⟨pauliNUnitary 0 x z, pauliNUnitary_mem_pauliQubitGroup 0 x z⟩ := by
  apply Subtype.ext
  rw [Subgroup.coe_mul, pauliNUnitary_mul]
  simp_rw [pauliMulPhase_false_false_left, Finset.sum_const_zero, add_zero, Bool.false_xor]

private lemma scalarPhase_mul_mem_phaseStabilizer {n : ℕ} (C : PauliStabilizerCode n)
    (k : ZMod 4) {u : pauliQubitGroup n} (hu : u ∈ C.phaseStabilizer) :
    ⟨pauliNUnitary k (fun _ ↦ false) (fun _ ↦ false),
        pauliNUnitary_mem_pauliQubitGroup k _ _⟩ * u ∈ C.phaseStabilizer := by
  obtain ⟨k₀, s, hs, rfl⟩ := (PauliStabilizerCode.mem_phaseStabilizer_iff C u).mp hu
  rw [PauliStabilizerCode.mem_phaseStabilizer_iff]
  refine ⟨k + k₀, s, hs, Subtype.ext ?_⟩
  rw [Subgroup.coe_mul, Subgroup.coe_mul, ← mul_assoc, Subgroup.coe_mul, pauliNUnitary_mul]
  simp_rw [pauliMulPhase_false_false_left, Finset.sum_const_zero, add_zero, Bool.false_xor]

private lemma pauliScalar_mul_comm {n : ℕ} (k : ZMod 4) (u : pauliQubitGroup n) :
    ⟨pauliNUnitary k (fun _ ↦ false) (fun _ ↦ false),
        pauliNUnitary_mem_pauliQubitGroup k _ _⟩ * u =
      u * ⟨pauliNUnitary k (fun _ ↦ false) (fun _ ↦ false),
        pauliNUnitary_mem_pauliQubitGroup k _ _⟩ := by
  obtain ⟨⟨k', x', z'⟩, hu⟩ := (equivPauliQubitGroup n).surjective u
  rw [← hu]
  apply Subtype.ext
  rw [Subgroup.coe_mul, Subgroup.coe_mul, equivPauliQubitGroup_apply]
  exact ((commute_pauliNUnitary_iff k k' (fun _ ↦ false) (fun _ ↦ false) x' z').mpr
    (symplecticInner_zero_left x' z')).eq

private lemma recover_mul_pauliNUnitary_mem {k : ZMod 4} {x z : Fin 8 → Bool}
    {r : pauliQubitGroup 8}
    (hr : r * ⟨pauliNUnitary 0 x z, pauliNUnitary_mem_pauliQubitGroup 0 x z⟩ ∈
      code813.phaseStabilizer) :
    r * ⟨pauliNUnitary k x z, pauliNUnitary_mem_pauliQubitGroup k x z⟩ ∈
      code813.phaseStabilizer := by
  rw [pauliNUnitary_eq_scalar_mul_zero k x z, ← mul_assoc, ← pauliScalar_mul_comm k r, mul_assoc]
  exact scalarPhase_mul_mem_phaseStabilizer code813 k hr

/-- **Table II Single-Error Recovery**: for every `E : pauliQubitGroup 8` of Pauli weight `≤ 1`,
`recoverOp813 (pauliSyndrome (dualCodeGen 2) E) * E` belongs to `code813.phaseStabilizer`. -/
theorem code813_weight_le_one_recovery {E : pauliQubitGroup 8} (hw : pauliElementWeight E ≤ 1) :
    recoverOp813 (pauliSyndrome (dualCodeGen 2) E) * E ∈ code813.phaseStabilizer := by
  obtain ⟨⟨k, x, z⟩, hE⟩ := (equivPauliQubitGroup 8).surjective E
  have hEeq : E = ⟨pauliNUnitary k x z, pauliNUnitary_mem_pauliQubitGroup k x z⟩ := hE.symm
  subst hEeq
  rw [pauliElementWeight_pauliNUnitary] at hw
  have hsyn_eq : pauliSyndrome (dualCodeGen 2)
      ⟨pauliNUnitary k x z, pauliNUnitary_mem_pauliQubitGroup k x z⟩ =
      pauliSyndrome (dualCodeGen 2)
        ⟨pauliNUnitary 0 x z, pauliNUnitary_mem_pauliQubitGroup 0 x z⟩ := by
    ext idx; simp [pauliSyndrome_apply]
  rw [hsyn_eq]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hw with hw0 | hw1
  · obtain ⟨rfl, rfl⟩ := (pauliWeight_eq_zero_iff x z).mp hw0
    have h1 : (⟨pauliNUnitary 0 (fun _ ↦ false) (fun _ ↦ false),
        pauliNUnitary_mem_pauliQubitGroup 0 _ _⟩ : pauliQubitGroup 8) = 1 :=
      Subtype.ext pauliNUnitary_zero_false_false
    have h0 : pauliSyndrome (dualCodeGen 2) (1 : pauliQubitGroup 8) = 0 :=
      (pauliSyndrome_eq_zero_iff (dualCodeGen 2) 1).mpr fun _ ↦ Commute.one_right _
    have hrec0 : recoverOp813 0 = 1 := by
      have hdist := tableII_distinctness_and_degeneracy.1
      rw [recoverOp813]
      split_ifs with hX hY hZ
      · obtain ⟨j, hj⟩ := hX; exact absurd hj.symm (hdist j).1
      · obtain ⟨j, hj⟩ := hY; exact absurd hj.symm (hdist j).2.1
      · obtain ⟨q, hq⟩ := hZ; exact absurd hq.symm (hdist (Fin.castAdd 4 q)).2.2
      · rfl
    rw [h1, h0, hrec0, one_mul, PauliStabilizerCode.mem_phaseStabilizer_iff]
    exact ⟨k, 1, code813.stabilizer.one_mem, by simp⟩
  · obtain ⟨m, hother, hm⟩ := (pauliWeight_eq_one_iff x z).mp hw1
    have hz : ∀ f : Fin 8 → Bool, (∀ j ≠ m, f j = false) → f m = false → f = fun _ ↦ false :=
      fun f ho h0 ↦ funext fun j ↦ if h : j = m then h ▸ h0 else ho j h
    have hu : ∀ f : Fin 8 → Bool, (∀ j ≠ m, f j = false) → f m = true →
        f = Function.update (fun _ ↦ false) m true := fun f ho h1 ↦
      funext fun j ↦ by by_cases h : j = m <;> simp [h, h1, ho]
    have hdist := tableII_distinctness_and_degeneracy
    cases hxm : x m <;> cases hzm : z m
    · simp [hxm, hzm] at hm
    · have hxp : x = fun _ ↦ false := hz x (fun j hj ↦ (hother j hj).1) hxm
      have hzp : z = Function.update (fun _ ↦ false) m true :=
        hu z (fun j hj ↦ (hother j hj).2) hzm
      subst hxp; subst hzp
      have hsiteZ : (⟨pauliNUnitary 0 (fun _ ↦ false) (Function.update (fun _ ↦ false) m true),
            pauliNUnitary_mem_pauliQubitGroup 0 _ _⟩ : pauliQubitGroup 8) =
          ⟨pauliSiteZ m, pauliSiteZ_mem_pauliQubitGroup m⟩ :=
        Subtype.ext (pauliSiteZ_def m).symm
      rw [hsiteZ, pauliSyndrome_code813_siteZ m]
      have hq : ∃ q : Fin 4, tableIISyndromeZ m = tableIISyndromeZ (Fin.castAdd 4 q) := by
        fin_cases m
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
        · exact ⟨0, (hdist.2.2.1 0 0).2.symm⟩
        · exact ⟨1, (hdist.2.2.1 1 1).2.symm⟩
        · exact ⟨2, (hdist.2.2.1 2 2).2.symm⟩
        · exact ⟨3, (hdist.2.2.1 3 3).2.symm⟩
      have hrecZ : recoverOp813 (tableIISyndromeZ m) =
          ⟨pauliSiteZ (Fin.castAdd 4 hq.choose), pauliSiteZ_mem_pauliQubitGroup _⟩ := by
        have hnX : ¬∃ j : Fin 8, tableIISyndromeZ m = tableIISyndromeX j := by
          rintro ⟨j, hj⟩; exact (hdist.2.1 j m).2.2.2.1 hj.symm
        have hnY : ¬∃ j : Fin 8, tableIISyndromeZ m = tableIISyndromeY j := by
          rintro ⟨j, hj⟩; exact (hdist.2.1 j m).2.2.2.2 hj.symm
        simp only [recoverOp813, hnX, hnY, hq, ↓reduceDIte]
      rw [hrecZ]
      refine recover_mul_pauliNUnitary_mem ?_
      rw [hsiteZ]
      by_cases hmL : m.1 < 4
      · let qm : Fin 4 := ⟨m.1, hmL⟩
        have hqm_eq : Fin.castAdd 4 qm = m := Fin.ext rfl
        have hq_eq : hq.choose = qm :=
          ((hdist.2.2.1 qm hq.choose).1 (by rw [hqm_eq]; exact hq.choose_spec)).symm
        rw [hq_eq, hqm_eq]
        have hsq : (⟨pauliSiteZ m, pauliSiteZ_mem_pauliQubitGroup m⟩ : pauliQubitGroup 8) *
            ⟨pauliSiteZ m, pauliSiteZ_mem_pauliQubitGroup m⟩ = 1 := by
          apply Subtype.ext; rw [Subgroup.coe_mul]
          change pauliSiteZ m * pauliSiteZ m = 1
          rw [pauliSiteZ_def]
          exact (pauliNUnitary_mul_self_eq_one_iff 0 _ _).mpr (Or.inl rfl)
        rw [hsq]; exact code813.phaseStabilizer.one_mem
      · let qm : Fin 4 := ⟨m.1 - 4, by omega⟩
        have hqm_eq : Fin.natAdd 4 qm = m := Fin.ext (by simp [qm]; omega)
        have hq_eq : hq.choose = qm := by
          have heq : tableIISyndromeZ (Fin.castAdd 4 qm) =
              tableIISyndromeZ (Fin.castAdd 4 hq.choose) :=
            (hdist.2.2.1 qm qm).2.trans (by rw [hqm_eq]; exact hq.choose_spec)
          exact ((hdist.2.2.1 qm hq.choose).1 heq).symm
        rw [hq_eq, ← hqm_eq]
        exact hdist.2.2.2 qm
    · have hxp : x = Function.update (fun _ ↦ false) m true :=
        hu x (fun j hj ↦ (hother j hj).1) hxm
      have hzp : z = fun _ ↦ false := hz z (fun j hj ↦ (hother j hj).2) hzm
      subst hxp; subst hzp
      have hsiteX : (⟨pauliNUnitary 0 (Function.update (fun _ ↦ false) m true) (fun _ ↦ false),
            pauliNUnitary_mem_pauliQubitGroup 0 _ _⟩ : pauliQubitGroup 8) =
          ⟨pauliSiteX m, pauliSiteX_mem_pauliQubitGroup m⟩ :=
        Subtype.ext (pauliSiteX_def m).symm
      rw [hsiteX, pauliSyndrome_code813_siteX m]
      have hrecX : recoverOp813 (tableIISyndromeX m) =
          ⟨pauliSiteX m, pauliSiteX_mem_pauliQubitGroup m⟩ := by
        have hexX : ∃ j : Fin 8, tableIISyndromeX m = tableIISyndromeX j := ⟨m, rfl⟩
        simp only [recoverOp813, hexX, ↓reduceDIte]
        exact Subtype.ext (congrArg pauliSiteX ((hdist.2.1 m hexX.choose).1 hexX.choose_spec).symm)
      rw [hrecX]
      refine recover_mul_pauliNUnitary_mem ?_
      have hsq : (⟨pauliSiteX m, pauliSiteX_mem_pauliQubitGroup m⟩ : pauliQubitGroup 8) *
          ⟨pauliNUnitary 0 (Function.update (fun _ ↦ false) m true) (fun _ ↦ false),
            pauliNUnitary_mem_pauliQubitGroup 0 _ _⟩ = 1 := by
        apply Subtype.ext; rw [Subgroup.coe_mul]
        change pauliSiteX m * pauliNUnitary 0 _ _ = 1
        rw [pauliSiteX_def]
        exact (pauliNUnitary_mul_self_eq_one_iff 0 _ _).mpr (Or.inl rfl)
      rw [hsq]; exact code813.phaseStabilizer.one_mem
    · have hxp : x = Function.update (fun _ ↦ false) m true :=
        hu x (fun j hj ↦ (hother j hj).1) hxm
      have hzp : z = Function.update (fun _ ↦ false) m true :=
        hu z (fun j hj ↦ (hother j hj).2) hzm
      subst hxp; subst hzp
      have hsiteY : (⟨pauliNUnitary 0 (Function.update (fun _ ↦ false) m true)
            (Function.update (fun _ ↦ false) m true),
            pauliNUnitary_mem_pauliQubitGroup 0 _ _⟩ : pauliQubitGroup 8) =
          ⟨pauliSiteY m, pauliSiteY_mem_pauliQubitGroup m⟩ :=
        Subtype.ext (pauliSiteY_def m).symm
      rw [hsiteY, pauliSyndrome_code813_siteY m]
      have hrecY : recoverOp813 (tableIISyndromeY m) =
          ⟨pauliSiteY m, pauliSiteY_mem_pauliQubitGroup m⟩ := by
        have hnX : ¬∃ j : Fin 8, tableIISyndromeY m = tableIISyndromeX j := by
          rintro ⟨j, hj⟩; exact (hdist.2.1 j m).2.2.1 hj.symm
        have hexY : ∃ j : Fin 8, tableIISyndromeY m = tableIISyndromeY j := ⟨m, rfl⟩
        simp only [recoverOp813, hnX, hexY, ↓reduceDIte]
        exact Subtype.ext
          (congrArg pauliSiteY ((hdist.2.1 m hexY.choose).2.1 hexY.choose_spec).symm)
      rw [hrecY]
      refine recover_mul_pauliNUnitary_mem ?_
      have hsq : (⟨pauliSiteY m, pauliSiteY_mem_pauliQubitGroup m⟩ : pauliQubitGroup 8) *
          ⟨pauliNUnitary 0 (Function.update (fun _ ↦ false) m true)
            (Function.update (fun _ ↦ false) m true),
            pauliNUnitary_mem_pauliQubitGroup 0 _ _⟩ = 1 := by
        apply Subtype.ext; rw [Subgroup.coe_mul]
        change pauliSiteY m * pauliNUnitary 0 _ _ = 1
        rw [pauliSiteY_def]
        exact (pauliNUnitary_mul_self_eq_one_iff 0 _ _).mpr (Or.inl rfl)
      rw [hsq]; exact code813.phaseStabilizer.one_mem

private lemma inner_eq_zero_of_mem_stabilizer_anticommute {n : ℕ} (C : PauliStabilizerCode n)
    {g E : pauliQubitGroup n} (hg : g ∈ C.stabilizer)
    (hanticomm : ((g : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
        Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
        ((E : Matrix.unitaryGroup (Fin n → Bool) ℂ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
      -(((E : Matrix.unitaryGroup (Fin n → Bool) ℂ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
        ((g : Matrix.unitaryGroup (Fin n → Bool) ℂ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)))
    {ψ : QubitSpace n} (hψ : ψ ∈ C.codespace) :
    ⟪ψ, Matrix.toEuclideanLin ((E : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
      Matrix (Fin n → Bool) (Fin n → Bool) ℂ) ψ⟫_ℂ = 0 := by
  let Mg : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
    (g : Matrix.unitaryGroup (Fin n → Bool) ℂ)
  let ME : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
    (E : Matrix.unitaryGroup (Fin n → Bool) ℂ)
  let Tg : QubitSpace n →ₗ[ℂ] QubitSpace n := Matrix.toEuclideanLin Mg
  let TE : QubitSpace n →ₗ[ℂ] QubitSpace n := Matrix.toEuclideanLin ME
  have hfix : Tg ψ = ψ := (PauliStabilizerCode.mem_codespace_iff C ψ).mp hψ g hg
  have hherm : Mg.IsHermitian := C.isHermitian_of_mem hg
  have hadj : LinearMap.adjoint Tg = Tg := by
    change LinearMap.adjoint (Matrix.toEuclideanLin Mg) = Matrix.toEuclideanLin Mg
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hherm.eq]
  have hcomp : Tg (TE ψ) = -TE (Tg ψ) := by
    change (Matrix.toEuclideanLin Mg ∘ₗ Matrix.toEuclideanLin ME) ψ =
      -(Matrix.toEuclideanLin ME ∘ₗ Matrix.toEuclideanLin Mg) ψ
    rw [← Matrix.toLpLin_mul_same 2, ← Matrix.toLpLin_mul_same 2]
    change Matrix.toEuclideanLin (Mg * ME) ψ = -(Matrix.toEuclideanLin (ME * Mg) ψ)
    rw [hanticomm, map_neg, LinearMap.neg_apply]
  have hneg : ⟪ψ, TE ψ⟫_ℂ = -⟪ψ, TE ψ⟫_ℂ := by
    calc ⟪ψ, TE ψ⟫_ℂ
        = ⟪Tg ψ, TE ψ⟫_ℂ := by rw [hfix]
      _ = ⟪ψ, LinearMap.adjoint Tg (TE ψ)⟫_ℂ := (LinearMap.adjoint_inner_right Tg ψ (TE ψ)).symm
      _ = ⟪ψ, Tg (TE ψ)⟫_ℂ := by rw [hadj]
      _ = ⟪ψ, -(TE (Tg ψ))⟫_ℂ := by rw [hcomp]
      _ = -⟪ψ, TE ψ⟫_ℂ := by rw [hfix, inner_neg_right]
  have h2 : (2 : ℂ) * ⟪ψ, TE ψ⟫_ℂ = 0 := by
    calc (2 : ℂ) * ⟪ψ, TE ψ⟫_ℂ = ⟪ψ, TE ψ⟫_ℂ + ⟪ψ, TE ψ⟫_ℂ := two_mul _
      _ = ⟪ψ, TE ψ⟫_ℂ + (-⟪ψ, TE ψ⟫_ℂ) := by nth_rw 2 [hneg]
      _ = 0 := add_neg_cancel _
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

private lemma anticommute_of_pauliSyndrome_eq_one {n m : ℕ} (g : Fin m → pauliQubitGroup n)
    (idx : Fin m) (E : pauliQubitGroup n) (hanti : pauliSyndrome g E idx = 1) :
    ((g idx : Matrix.unitaryGroup (Fin n → Bool) ℂ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
      ((E : Matrix.unitaryGroup (Fin n → Bool) ℂ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
      -(((E : Matrix.unitaryGroup (Fin n → Bool) ℂ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
        ((g idx : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
          Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) := by
  have hg_eq : (g idx : Matrix.unitaryGroup (Fin n → Bool) ℂ) =
      pauliNUnitary ((equivPauliQubitGroup n).symm (g idx)).1
        ((equivPauliQubitGroup n).symm (g idx)).2.1
        ((equivPauliQubitGroup n).symm (g idx)).2.2 :=
    (congrArg Subtype.val ((equivPauliQubitGroup n).apply_symm_apply _)).symm
  have hE_eq : (E : Matrix.unitaryGroup (Fin n → Bool) ℂ) =
      pauliNUnitary ((equivPauliQubitGroup n).symm E).1
        ((equivPauliQubitGroup n).symm E).2.1
        ((equivPauliQubitGroup n).symm E).2.2 :=
    (congrArg Subtype.val ((equivPauliQubitGroup n).apply_symm_apply E)).symm
  rw [hg_eq, hE_eq, coe_pauliNUnitary, coe_pauliNUnitary, anticommute_pauliNMat_iff]
  simpa [pauliSyndrome_apply] using hanti

/-- On `code813.codespace`, a codeword `ψ` and its single-qubit error images `X_m ψ`, `Y_m ψ`,
`Z_m ψ` lie in distinct, pairwise orthogonal syndrome subspaces. -/
theorem code813_syndrome_orthogonality (m : Fin 8) {ψ : QubitSpace 8}
    (hψ : ψ ∈ code813.codespace) :
    pauliSyndrome (dualCodeGen 2) ⟨pauliSiteX m, pauliSiteX_mem_pauliQubitGroup m⟩ ≠
        pauliSyndrome (dualCodeGen 2) ⟨pauliSiteY m, pauliSiteY_mem_pauliQubitGroup m⟩ ∧
      ⟪ψ, pauliXOp m ψ⟫_ℂ = 0 ∧ ⟪ψ, pauliYOp m ψ⟫_ℂ = 0 ∧ ⟪ψ, pauliZOp m ψ⟫_ℂ = 0 ∧
      ⟪pauliXOp m ψ, pauliYOp m ψ⟫_ℂ = 0 := by
  have hne : pauliSyndrome (dualCodeGen 2) ⟨pauliSiteX m, pauliSiteX_mem_pauliQubitGroup m⟩ ≠
      pauliSyndrome (dualCodeGen 2) ⟨pauliSiteY m, pauliSiteY_mem_pauliQubitGroup m⟩ := by
    rw [pauliSyndrome_code813_siteX, pauliSyndrome_code813_siteY]
    exact (tableII_distinctness_and_degeneracy.2.1 m m).2.2.1
  have horth_gen : ∀ (idx : Fin 7) (E : pauliQubitGroup 8) (U : QubitSpace 8 →ₗ[ℂ] QubitSpace 8),
      U = Matrix.toEuclideanLin ((E : Matrix.unitaryGroup (Fin 8 → Bool) ℂ) :
        Matrix (Fin 8 → Bool) (Fin 8 → Bool) ℂ) →
      pauliSyndrome dualCodeGen2 E idx = 1 → ⟪ψ, U ψ⟫_ℂ = 0 := by
    intro idx E U hU hanti
    have hg : dualCodeGen2 idx ∈ code813.stabilizer := by
      rw [code813_def, dualCode_def, ofGenerators_stabilizer]
      exact Subgroup.subset_closure ⟨idx, rfl⟩
    rw [hU]
    exact inner_eq_zero_of_mem_stabilizer_anticommute code813 hg
      (anticommute_of_pauliSyndrome_eq_one dualCodeGen2 idx E hanti) hψ
  have hex : ∀ s : Fin 7 → ZMod 2, s ≠ 0 → ∃ idx : Fin 7, s idx = 1 := by
    intro s hs
    by_contra hall
    push Not at hall
    apply hs; ext idx
    have h01 := ZMod.val_lt (s idx)
    have hne1 : (s idx).val ≠ 1 := fun h ↦ hall idx (by
      rw [← ZMod.natCast_zmod_val (s idx), h]; decide)
    have : (s idx).val = 0 := by omega
    rw [← ZMod.natCast_zmod_val (s idx), this]; rfl
  obtain ⟨ix, hix⟩ := hex
    (pauliSyndrome (dualCodeGen 2) ⟨pauliSiteX m, pauliSiteX_mem_pauliQubitGroup m⟩)
    (by rw [pauliSyndrome_code813_siteX]; exact (tableII_distinctness_and_degeneracy.1 m).1)
  obtain ⟨iy, hiy⟩ := hex
    (pauliSyndrome (dualCodeGen 2) ⟨pauliSiteY m, pauliSiteY_mem_pauliQubitGroup m⟩)
    (by rw [pauliSyndrome_code813_siteY]; exact (tableII_distinctness_and_degeneracy.1 m).2.1)
  obtain ⟨iz, hiz⟩ := hex
    (pauliSyndrome (dualCodeGen 2) ⟨pauliSiteZ m, pauliSiteZ_mem_pauliQubitGroup m⟩)
    (by rw [pauliSyndrome_code813_siteZ]; exact (tableII_distinctness_and_degeneracy.1 m).2.2)
  have hXY : ⟪pauliXOp m ψ, pauliYOp m ψ⟫_ℂ = 0 := by
    have hz : pauliSyndrome dualCodeGen2 ⟨pauliSiteZ m, pauliSiteZ_mem_pauliQubitGroup m⟩ iz =
        1 := hiz
    have hid : pauliXOp m * pauliYOp m = Complex.I • pauliZOp m := by
      ext φ a
      change (pauliXOp m (pauliYOp m φ)).ofLp a = (Complex.I • pauliZOp m φ).ofLp a
      simp only [pauliXOp_apply, pauliYOp_apply, pauliZOp_apply, bitFlip_bitFlip, bitFlip_same,
        PiLp.smul_apply, smul_eq_mul]
      cases a m <;> simp [bitSpin_true, bitSpin_false]
    have hx_adj : pauliXOp m = (Matrix.toEuclideanLin ((pauliSiteX m :
        Matrix.unitaryGroup (Fin 8 → Bool) ℂ) : Matrix (Fin 8 → Bool) (Fin 8 → Bool) ℂ)) :=
      (toEuclideanLin_pauliSiteX m).symm
    have hx_herm : ((pauliSiteX m : Matrix.unitaryGroup (Fin 8 → Bool) ℂ) :
        Matrix (Fin 8 → Bool) (Fin 8 → Bool) ℂ).IsHermitian := by
      rw [pauliSiteX_def, coe_pauliNUnitary, Matrix.IsHermitian, pauliNMat_conjTranspose, neg_zero]
    have hxm_self : LinearMap.adjoint (pauliXOp m) = pauliXOp m := by
      rw [hx_adj, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hx_herm.eq]
    rw [← LinearMap.adjoint_inner_right, hxm_self]
    have hcomp : pauliXOp m (pauliYOp m ψ) = Complex.I • pauliZOp m ψ := by
      change (pauliXOp m * pauliYOp m) ψ = _
      rw [hid, LinearMap.smul_apply]
    rw [hcomp, inner_smul_right, horth_gen iz ⟨pauliSiteZ m, pauliSiteZ_mem_pauliQubitGroup m⟩
      (pauliZOp m) (toEuclideanLin_pauliSiteZ m).symm hz, mul_zero]
  exact ⟨hne,
    horth_gen ix ⟨pauliSiteX m, pauliSiteX_mem_pauliQubitGroup m⟩
      (pauliXOp m) (toEuclideanLin_pauliSiteX m).symm hix,
    horth_gen iy ⟨pauliSiteY m, pauliSiteY_mem_pauliQubitGroup m⟩
      (pauliYOp m) (toEuclideanLin_pauliSiteY m).symm hiy,
    horth_gen iz ⟨pauliSiteZ m, pauliSiteZ_mem_pauliQubitGroup m⟩
      (pauliZOp m) (toEuclideanLin_pauliSiteZ m).symm hiz,
    hXY⟩

end SyndromeRecovery813

end Papers.arxiv_2503_05249
