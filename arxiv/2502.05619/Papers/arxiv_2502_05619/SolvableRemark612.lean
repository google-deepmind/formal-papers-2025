module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Ladra, Pilar Páez-Guillán, Andrés
   Pérez-Rodríguez, "On the subalgebra lattice of solvable evolution algebras",
   arXiv:2502.05619, https://arxiv.org/abs/2502.05619. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_05619.SolvableModularityCharacterization

import PaperLib.Algebra.EvolutionAlgebra.Structure
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Remark 6.12: Modular Example Containing `e_i - e_{i+1}, e_j ± e_{j+1}` Subalgebras

Formalization of **Remark 6.12** (`main.tex:880–925`, including the subalgebra table and the
10-vertex / 15-edge TikZ Hasse diagram) of Ladra, Páez-Guillán, and Pérez-Rodríguez, *On the
subalgebra lattice of solvable evolution algebras* (`arXiv:2502.05619`):

- `remark612Matrix`: the 4-dimensional evolution algebra with `e₁² = -e₂² = e₁ + e₂`,
  `e₃² = e₁ - e₂ + e₃ + e₄`, `e₄² = e₁ - e₂ - e₃ - e₄`.
- `remark612_hasMaxSolvabilityIndex`, `remark612_isSupersolvableMaxIndexMatrix`,
  `remark612_not_forbiddenSubalgCondition`, `remark612_isModularLattice`, and
  `remark612_all_isQuasiIdeal`.
- Exact subalgebras `remark612Subalg11`..`remark612Subalg33`, `remark612_exists_pair_subalg`,
  `remark612_subalgebra_classification`, `remark612_subalgebra_finrank`, and the 15 cover
  relations (`CovBy`) matching the Hasse diagram in `main.tex:896–922`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2502_05619

open EvolutionAlgebra NonAssocAlgebra

section Remark612

variable (K : Type*) [Field K]

/-! ### 1. Structure matrix, derived series, and modularity -/

/-- Structure matrix for **Remark 6.12** (`main.tex:881`):
`e₁² = -e₂² = e₁ + e₂`, `e₃² = e₁ - e₂ + e₃ + e₄`, `e₄² = e₁ - e₂ - e₃ - e₄`. -/
def remark612Matrix (K : Type*) [Zero K] [One K] [Neg K] : Matrix (Fin 4) (Fin 4) K :=
  Matrix.of fun i j : Fin 4 ↦
    match i.val, j.val with
    | 0, 0 => 1 | 0, 1 => 1
    | 1, 0 => -1 | 1, 1 => -1
    | 2, 0 => 1 | 2, 1 => -1 | 2, 2 => 1 | 2, 3 => 1
    | 3, 0 => 1 | 3, 1 => -1 | 3, 2 => -1 | 3, 3 => -1
    | _, _ => 0

@[simp] theorem remark612Matrix_apply {K : Type*} [Zero K] [One K] [Neg K] (i j : Fin 4) :
    remark612Matrix K i j =
      match i.val, j.val with
      | 0, 0 => 1 | 0, 1 => 1
      | 1, 0 => -1 | 1, 1 => -1
      | 2, 0 => 1 | 2, 1 => -1 | 2, 2 => 1 | 2, 3 => 1
      | 3, 0 => 1 | 3, 1 => -1 | 3, 2 => -1 | 3, 3 => -1
      | _, _ => 0 := by
  dsimp [remark612Matrix]; rfl

private theorem remark612_e0_sq :
    stdBasis (remark612Matrix K) 0 * stdBasis (remark612Matrix K) 0 =
      stdBasis (remark612Matrix K) 0 + stdBasis (remark612Matrix K) 1 :=
  ofMatrix_ext fun j ↦ by
    rw [stdBasis_mul_self]; simp only [ofMatrix_add_apply, stdBasis_apply]
    fin_cases j <;> simp

private theorem remark612_e1_sq :
    stdBasis (remark612Matrix K) 1 * stdBasis (remark612Matrix K) 1 =
      -stdBasis (remark612Matrix K) 0 - stdBasis (remark612Matrix K) 1 :=
  ofMatrix_ext fun j ↦ by
    rw [stdBasis_mul_self]; simp only [ofMatrix_sub_apply, ofMatrix_neg_apply, stdBasis_apply]
    fin_cases j <;> simp

private theorem remark612_e2_sq :
    stdBasis (remark612Matrix K) 2 * stdBasis (remark612Matrix K) 2 =
      stdBasis (remark612Matrix K) 0 - stdBasis (remark612Matrix K) 1 +
        stdBasis (remark612Matrix K) 2 + stdBasis (remark612Matrix K) 3 :=
  ofMatrix_ext fun j ↦ by
    rw [stdBasis_mul_self]; simp only [ofMatrix_add_apply, ofMatrix_sub_apply, stdBasis_apply]
    fin_cases j <;> simp

private theorem remark612_e3_sq :
    stdBasis (remark612Matrix K) 3 * stdBasis (remark612Matrix K) 3 =
      stdBasis (remark612Matrix K) 0 - stdBasis (remark612Matrix K) 1 -
        stdBasis (remark612Matrix K) 2 - stdBasis (remark612Matrix K) 3 :=
  ofMatrix_ext fun j ↦ by
    rw [stdBasis_mul_self]; simp only [ofMatrix_sub_apply, stdBasis_apply]
    fin_cases j <;> simp

theorem remark612_derivedSeries_one (hchar : ringChar K ≠ 2) :
    derivedSeries K (OfMatrix (remark612Matrix K)) 1 =
      Submodule.span K {stdBasis (remark612Matrix K) 0, stdBasis (remark612Matrix K) 1,
        stdBasis (remark612Matrix K) 2 + stdBasis (remark612Matrix K) 3} := by
  have h2ne : (2 : K) ≠ 0 := two_ne_zero_of_ringChar_ne_two hchar
  let b := stdBasis (remark612Matrix K)
  rw [derivedSeries_one, squareSubmodule_eq_span_mul_self b (isNaturalBasis_stdBasis _)]
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨i, rfl⟩; fin_cases i
    · change b 0 * b 0 ∈ _
      rw [remark612_e0_sq K]
      exact Submodule.add_mem _ (Submodule.subset_span (Set.mem_insert _ _))
        (Submodule.subset_span (by simp))
    · change b 1 * b 1 ∈ _
      rw [remark612_e1_sq K]
      exact Submodule.sub_mem _
        (Submodule.neg_mem _ (Submodule.subset_span (Set.mem_insert _ _)))
        (Submodule.subset_span (by simp))
    · change b 2 * b 2 ∈ _
      rw [remark612_e2_sq K]
      have heq : b 0 - b 1 + b 2 + b 3 = b 0 - b 1 + (b 2 + b 3) := by abel
      rw [heq]
      exact Submodule.add_mem _ (Submodule.sub_mem _
        (Submodule.subset_span (Set.mem_insert _ _)) (Submodule.subset_span (by simp [b])))
        (Submodule.subset_span (by simp [b]))
    · change b 3 * b 3 ∈ _
      rw [remark612_e3_sq K]
      have heq : b 0 - b 1 - b 2 - b 3 = b 0 - b 1 - (b 2 + b 3) := by abel
      rw [heq]
      exact Submodule.sub_mem _ (Submodule.sub_mem _
        (Submodule.subset_span (Set.mem_insert _ _)) (Submodule.subset_span (by simp [b])))
        (Submodule.subset_span (by simp [b]))
  · have hb01 : b 0 + b 1 ∈ Submodule.span K (Set.range fun i : Fin 4 ↦ b i * b i) := by
      rw [← remark612_e0_sq K]; exact Submodule.subset_span ⟨0, rfl⟩
    have hb0_sub1 : b 0 - b 1 ∈ Submodule.span K (Set.range fun i : Fin 4 ↦ b i * b i) := by
      have hsum : b 2 * b 2 + b 3 * b 3 = (2 : K) • (b 0 - b 1) := by
        rw [remark612_e2_sq K, remark612_e3_sq K, two_smul]; abel
      have hmem :
          (2 : K) • (b 0 - b 1) ∈ Submodule.span K (Set.range fun i : Fin 4 ↦ b i * b i) := by
        rw [← hsum]
        exact Submodule.add_mem _ (Submodule.subset_span ⟨2, rfl⟩) (Submodule.subset_span ⟨3, rfl⟩)
      have hres := Submodule.smul_mem _ (2 : K)⁻¹ hmem
      rwa [inv_smul_smul₀ h2ne] at hres
    have hb0 : b 0 ∈ Submodule.span K (Set.range fun i : Fin 4 ↦ b i * b i) := by
      have heq : b 0 = (2 : K)⁻¹ • ((b 0 + b 1) + (b 0 - b 1)) := by
        have hs : (b 0 + b 1) + (b 0 - b 1) = (2 : K) • b 0 := by rw [two_smul]; abel
        rw [hs, inv_smul_smul₀ h2ne]
      rw [heq]; exact Submodule.smul_mem _ _ (Submodule.add_mem _ hb01 hb0_sub1)
    have hb1 : b 1 ∈ Submodule.span K (Set.range fun i : Fin 4 ↦ b i * b i) := by
      have heq : b 1 = (b 0 + b 1) - b 0 := by abel
      rw [heq]; exact Submodule.sub_mem _ hb01 hb0
    rintro _ (rfl | rfl | rfl)
    · exact hb0
    · exact hb1
    · have heq : b 2 + b 3 = b 2 * b 2 - (b 0 - b 1) := by rw [remark612_e2_sq K]; abel
      rw [heq]; exact Submodule.sub_mem _ (Submodule.subset_span ⟨2, rfl⟩) hb0_sub1

theorem remark612_derivedSeries_two (hchar : ringChar K ≠ 2) :
    derivedSeries K (OfMatrix (remark612Matrix K)) 2 =
      Submodule.span K {stdBasis (remark612Matrix K) 0, stdBasis (remark612Matrix K) 1} := by
  have h2ne : (2 : K) ≠ 0 := two_ne_zero_of_ringChar_ne_two hchar
  let E := OfMatrix (remark612Matrix K)
  let b := stdBasis (remark612Matrix K)
  have hb := isNaturalBasis_stdBasis (remark612Matrix K)
  have hb23_sq : (b 2 + b 3) * (b 2 + b 3) = (2 : K) • (b 0 - b 1) := by
    rw [add_mul, mul_add, mul_add, hb 2 3 (by decide), hb 3 2 (by decide),
      remark612_e2_sq K, remark612_e3_sq K, two_smul]; abel
  have h0_23 : b 0 * (b 2 + b 3) = 0 := by
    rw [mul_add, hb 0 2 (by decide), hb 0 3 (by decide), add_zero]
  have h1_23 : b 1 * (b 2 + b 3) = 0 := by
    rw [mul_add, hb 1 2 (by decide), hb 1 3 (by decide), add_zero]
  rw [show derivedSeries K E 2 = derivedSeries K E (1 + 1) from rfl,
    derivedSeries_succ (R := K) (A := E) (m := 1), remark612_derivedSeries_one K hchar]
  refine le_antisymm (mulSubmodule_le_iff.mpr ?_) (Submodule.span_le.mpr ?_)
  · intro x hx y hy
    rcases Submodule.mem_span_insert.mp hx with ⟨a₁, x', hx', rfl⟩
    rcases Submodule.mem_span_pair.mp hx' with ⟨b₁, c₁, rfl⟩
    rcases Submodule.mem_span_insert.mp hy with ⟨a₂, y', hy', rfl⟩
    rcases Submodule.mem_span_pair.mp hy' with ⟨b₂, c₂, rfl⟩
    have hmul : (a₁ • b 0 + (b₁ • b 1 + c₁ • (b 2 + b 3))) *
        (a₂ • b 0 + (b₂ • b 1 + c₂ • (b 2 + b 3))) =
        (a₁ * a₂) • (b 0 + b 1) + (b₁ * b₂) • (-b 0 - b 1) +
          (2 * c₁ * c₂) • (b 0 - b 1) := by
      rw [add_mul, add_mul, mul_add, mul_add, mul_add, mul_add, mul_add, mul_add]
      simp only [smul_mul_assoc]
      simp only [mul_smul_comm]
      simp only [smul_smul, b, hb 0 1 (by decide), hb 1 0 (by decide), h0_23, h1_23,
        hb.comm (stdBasis (remark612Matrix K) 2 + stdBasis (remark612Matrix K) 3)
          (stdBasis (remark612Matrix K) 0),
        hb.comm (stdBasis (remark612Matrix K) 2 + stdBasis (remark612Matrix K) 3)
          (stdBasis (remark612Matrix K) 1),
        hb23_sq, remark612_e0_sq K, remark612_e1_sq K]
      module
    rw [hmul]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.add_mem _
        (Submodule.subset_span (Set.mem_insert _ _)) (Submodule.subset_span (by simp [b]))))
      (Submodule.smul_mem _ _ (Submodule.sub_mem _
        (Submodule.neg_mem _ (Submodule.subset_span (Set.mem_insert _ _)))
        (Submodule.subset_span (by simp [b])))))
      (Submodule.smul_mem _ _ (Submodule.sub_mem _
        (Submodule.subset_span (Set.mem_insert _ _)) (Submodule.subset_span (by simp [b]))))
  · let M1 := Submodule.span K {b 0, b 1, b 2 + b 3}
    have hb01 : b 0 + b 1 ∈ mulSubmodule K M1 M1 := by
      rw [← remark612_e0_sq K]
      exact mul_mem_mulSubmodule (Submodule.subset_span (Set.mem_insert _ _))
        (Submodule.subset_span (Set.mem_insert _ _))
    have hb0_sub1 : b 0 - b 1 ∈ mulSubmodule K M1 M1 := by
      have hm : (2 : K) • (b 0 - b 1) ∈ mulSubmodule K M1 M1 := by
        rw [← hb23_sq]
        exact mul_mem_mulSubmodule
          (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
      have hres := (mulSubmodule K M1 M1).smul_mem (2 : K)⁻¹ hm
      rwa [inv_smul_smul₀ h2ne] at hres
    have hb0 : b 0 ∈ mulSubmodule K M1 M1 := by
      have heq : b 0 = (2 : K)⁻¹ • ((b 0 + b 1) + (b 0 - b 1)) := by
        have hsum : (b 0 + b 1) + (b 0 - b 1) = (2 : K) • b 0 := by rw [two_smul]; abel
        rw [hsum, inv_smul_smul₀ h2ne]
      rw [heq]; exact Submodule.smul_mem _ _ (Submodule.add_mem _ hb01 hb0_sub1)
    rintro _ (rfl | rfl)
    · exact hb0
    · exact Eq.ndrec (motive := fun x ↦ x ∈ mulSubmodule K M1 M1)
        (Submodule.sub_mem _ hb01 hb0) (by abel : (b 0 + b 1) - b 0 = b 1)

theorem remark612_derivedSeries_three (hchar : ringChar K ≠ 2) :
    derivedSeries K (OfMatrix (remark612Matrix K)) 3 =
      Submodule.span K {stdBasis (remark612Matrix K) 0 + stdBasis (remark612Matrix K) 1} := by
  let E := OfMatrix (remark612Matrix K)
  let b := stdBasis (remark612Matrix K)
  have hb := isNaturalBasis_stdBasis (remark612Matrix K)
  rw [show derivedSeries K E 3 = derivedSeries K E (2 + 1) from rfl,
    derivedSeries_succ (R := K) (A := E) (m := 2), remark612_derivedSeries_two K hchar]
  refine le_antisymm (mulSubmodule_le_iff.mpr ?_) (Submodule.span_le.mpr ?_)
  · intro x hx y hy
    rcases Submodule.mem_span_pair.mp hx with ⟨a₁, b₁, rfl⟩
    rcases Submodule.mem_span_pair.mp hy with ⟨a₂, b₂, rfl⟩
    have hmul : (a₁ • b 0 + b₁ • b 1) * (a₂ • b 0 + b₂ • b 1) =
        (a₁ * a₂ - b₁ * b₂) • (b 0 + b 1) := by
      rw [add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
        smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, hb 0 1 (by decide),
        hb 1 0 (by decide), remark612_e0_sq K, remark612_e1_sq K]
      module
    rw [hmul]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · rintro _ rfl
    rw [← remark612_e0_sq K]
    exact mul_mem_mulSubmodule (Submodule.subset_span (Set.mem_insert _ _))
      (Submodule.subset_span (Set.mem_insert _ _))

theorem remark612_derivedSeries_four (hchar : ringChar K ≠ 2) :
    derivedSeries K (OfMatrix (remark612Matrix K)) 4 = ⊥ := by
  let E := OfMatrix (remark612Matrix K)
  let b := stdBasis (remark612Matrix K)
  have hb := isNaturalBasis_stdBasis (remark612Matrix K)
  have hsq0 : (b 0 + b 1) * (b 0 + b 1) = 0 := by
    rw [add_mul, mul_add, mul_add, hb 0 1 (by decide), hb 1 0 (by decide),
      remark612_e0_sq K, remark612_e1_sq K]; abel
  rw [show derivedSeries K E 4 = derivedSeries K E (3 + 1) from rfl,
    derivedSeries_succ (R := K) (A := E) (m := 3), remark612_derivedSeries_three K hchar,
    eq_bot_iff, mulSubmodule_le_iff]
  intro x hx y hy
  rcases Submodule.mem_span_singleton.mp hx with ⟨a, rfl⟩
  rcases Submodule.mem_span_singleton.mp hy with ⟨c, rfl⟩
  rw [smul_mul_assoc, mul_smul_comm, hsq0, smul_zero, smul_zero, Submodule.mem_bot]

theorem remark612_hasMaxSolvabilityIndex (hchar : ringChar K ≠ 2) :
    HasMaxSolvabilityIndex K (OfMatrix (remark612Matrix K)) := by
  have hfin : Module.finrank K (OfMatrix (remark612Matrix K)) = 4 := by
    rw [Module.finrank_eq_card_basis (stdBasis (remark612Matrix K)), Fintype.card_fin]
  rw [hasMaxSolvabilityIndex_iff, hfin]
  refine ⟨by omega, remark612_derivedSeries_four K hchar, fun _ h3 ↦ ?_⟩
  have hmem : stdBasis (remark612Matrix K) 0 + stdBasis (remark612Matrix K) 1 ∈
      derivedSeries K (OfMatrix (remark612Matrix K)) 3 := by
    rw [remark612_derivedSeries_three K hchar]; exact Submodule.subset_span rfl
  rw [h3, Submodule.mem_bot] at hmem
  have h0 := congrFun hmem 0
  simp [ofMatrix_add_apply, ofMatrix_zero_apply, stdBasis_apply] at h0

theorem remark612_isBlockLowerTriangularWithBlocks :
    IsBlockLowerTriangularWithBlocks (remark612Matrix K) ({0, 2} : Finset ℕ) := by
  refine ⟨fun s hs ↦ ?_, fun i j hij ↦ ?_, fun s hs ↦ ?_, fun i hi hprev ↦ ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl <;> decide
  · fin_cases i <;> fin_cases j <;> simp only [Nat.reduceLT] at hij ⊢ <;>
      first
      | omega
      | (left; first | exact ⟨0, by decide, rfl, rfl⟩ | exact ⟨2, by decide, rfl, rfl⟩)
      | (right; simp)
  · fin_cases s <;> simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
      OfNat.ofNat_ne_zero, Nat.reduceEqDiff, or_self] at hs
    · exact ⟨by decide, by simp⟩
    · exact ⟨by decide, by simp⟩
  · exfalso
    fin_cases i
    · exact hi (by decide)
    · exact hprev ⟨by decide, by decide⟩
    · exact hi (by decide)
    · exact hprev ⟨by decide, by decide⟩

theorem remark612_isSupersolvableMaxIndexMatrix (hchar : ringChar K ≠ 2) :
    IsSupersolvableMaxIndexMatrix (structureMatrix (stdBasis (remark612Matrix K))) := by
  have : FiniteDimensional K (OfMatrix (remark612Matrix K)) :=
    Module.Finite.equiv (ofMatrixEquiv _).symm
  refine ⟨?_, {0, 2}, ?_⟩
  · rw [rank_structureMatrix_eq_finrank_squareSubmodule (stdBasis (remark612Matrix K))
      (isNaturalBasis_stdBasis _)]
    have hsq := (hasMaxSolvabilityIndex_iff_finrank_squareSubmodule
      (isEvolutionAlgebra_ofMatrix _) (remark612_hasMaxSolvabilityIndex K hchar).isSolvable
      (by rw [finrank_ofMatrix, Fintype.card_fin]; decide)).mp
      (remark612_hasMaxSolvabilityIndex K hchar)
    rw [finrank_ofMatrix, Fintype.card_fin] at hsq
    omega
  · rw [structureMatrix_stdBasis]
    exact remark612_isBlockLowerTriangularWithBlocks K

theorem remark612_not_forbiddenSubalgCondition :
    ¬ ForbiddenSubalgCondition (stdBasis (remark612Matrix K)) := by
  let b := stdBasis (remark612Matrix K)
  have hstarts : twoByTwoBlockStarts (structureMatrix b) = {0, 2} := by
    rw [structureMatrix_stdBasis]
    exact twoByTwoBlockStarts_eq_of_isBlockLowerTriangularWithBlocks
      (remark612_isBlockLowerTriangularWithBlocks K)
  rintro ⟨i, j, hi1, hj1, hij, hi_s, hj_s, _, _, _, hor⟩
  rw [hstarts] at hi_s hj_s
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi_s hj_s
  have hi0 : i = 0 := by omega
  have hj2 : j = 2 := by omega
  subst hi0 hj2
  rcases hor with hnot2 | hnot3
  · apply hnot2
    rw [pairProj_mem_span_sub_iff b (Fin.ne_of_val_ne (by dsimp; omega)),
      basis_repr_mul_self_eq_row, basis_repr_mul_self_eq_row, Matrix.row_apply, Matrix.row_apply,
      structureMatrix_stdBasis]
    simp
  · apply hnot3
    rw [pairProj_mem_span_sub_iff b (Fin.ne_of_val_ne (by dsimp; omega)),
      basis_repr_mul_self_eq_row, basis_repr_mul_self_eq_row, Matrix.row_apply, Matrix.row_apply,
      structureMatrix_stdBasis]
    simp

/-- **Remark 6.12 (`main.tex:881`)**: over any field `K` (`ringChar K ≠ 2`), the subalgebra
lattice of `OfMatrix (remark612Matrix K)` is modular and all its subalgebras are quasi-ideals. -/
theorem remark612_isModularLattice (hchar : ringChar K ≠ 2) :
    IsModularLattice (NonUnitalSubalgebra K (OfMatrix (remark612Matrix K))) := by
  have : FiniteDimensional K (OfMatrix (remark612Matrix K)) :=
    Module.Finite.equiv (ofMatrixEquiv _).symm
  exact isModularLattice_of_not_forbiddenSubalgCondition hchar
    (by rw [finrank_ofMatrix, Fintype.card_fin])
    (stdBasis (remark612Matrix K)) (isNaturalBasis_stdBasis _)
    (remark612_hasMaxSolvabilityIndex K hchar)
    (remark612_isSupersolvableMaxIndexMatrix K hchar)
    (remark612_not_forbiddenSubalgCondition K)

theorem remark612_all_isQuasiIdeal (hchar : ringChar K ≠ 2)
    (U : NonUnitalSubalgebra K (OfMatrix (remark612Matrix K))) :
    IsQuasiIdeal K U := by
  have : FiniteDimensional K (OfMatrix (remark612Matrix K)) :=
    Module.Finite.equiv (ofMatrixEquiv _).symm
  have hqi : ∀ W : NonUnitalSubalgebra K (OfMatrix (remark612Matrix K)), IsQuasiIdeal K W :=
    ((isModularLattice_subalgebra_tfae K (OfMatrix (remark612Matrix K))
      (remark612_hasMaxSolvabilityIndex K hchar).isSolvable).out 1 3).mp
      (remark612_isModularLattice K hchar)
  exact hqi U

/-! ### 2. Exact 10-subalgebra table (`main.tex:884–892`) -/

private theorem span_pair_subalgebra_mul (u₁ u₂ : OfMatrix (remark612Matrix K))
    (h11 : u₁ * u₁ ∈ Submodule.span K {u₁, u₂})
    (h12 : u₁ * u₂ ∈ Submodule.span K {u₁, u₂})
    (h22 : u₂ * u₂ ∈ Submodule.span K {u₁, u₂}) :
    ∀ x y : OfMatrix (remark612Matrix K),
      x ∈ Submodule.span K {u₁, u₂} → y ∈ Submodule.span K {u₁, u₂} →
      x * y ∈ Submodule.span K {u₁, u₂} := by
  have hb := isNaturalBasis_stdBasis (remark612Matrix K)
  intro x y hx hy
  rcases Submodule.mem_span_pair.mp hx with ⟨a₁, b₁, rfl⟩
  rcases Submodule.mem_span_pair.mp hy with ⟨a₂, b₂, rfl⟩
  rw [add_mul, mul_add, mul_add]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, hb.comm u₂ u₁]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ h11)
    (Submodule.smul_mem _ _ h12))
    (Submodule.add_mem _ (Submodule.smul_mem _ _ h12) (Submodule.smul_mem _ _ h22))

/-- 1D subalgebra `span {e₁ + e₂}` from the **Remark 6.12** table (`main.tex:888`). -/
noncomputable def remark612Subalg11 :
    NonUnitalSubalgebra K (OfMatrix (remark612Matrix K)) :=
  oneDimSubalgebra (stdBasis (remark612Matrix K) 0 + stdBasis (remark612Matrix K) 1) (by
    have hb := isNaturalBasis_stdBasis (remark612Matrix K)
    rw [add_mul, mul_add, mul_add, hb 0 1 (by decide), hb 1 0 (by decide),
      remark612_e0_sq K, remark612_e1_sq K]; abel)

@[simp] theorem remark612Subalg11_toSubmodule :
    (remark612Subalg11 K).toSubmodule =
      Submodule.span K {stdBasis (remark612Matrix K) 0 + stdBasis (remark612Matrix K) 1} := by
  exact toSubmodule_oneDimSubalgebra _ _

/-- 1D subalgebra `span {e₁ - e₂}` from the **Remark 6.12** table (`main.tex:889`). -/
noncomputable def remark612Subalg12 :
    NonUnitalSubalgebra K (OfMatrix (remark612Matrix K)) :=
  oneDimSubalgebra (stdBasis (remark612Matrix K) 0 - stdBasis (remark612Matrix K) 1) (by
    have hb := isNaturalBasis_stdBasis (remark612Matrix K)
    rw [sub_mul, mul_sub, mul_sub, hb 0 1 (by decide), hb 1 0 (by decide),
      remark612_e0_sq K, remark612_e1_sq K]; abel)

@[simp] theorem remark612Subalg12_toSubmodule :
    (remark612Subalg12 K).toSubmodule =
      Submodule.span K {stdBasis (remark612Matrix K) 0 - stdBasis (remark612Matrix K) 1} := by
  exact toSubmodule_oneDimSubalgebra _ _

/-- 2D subalgebra `span {e₁, e₂}` from the **Remark 6.12** table (`main.tex:888`). -/
noncomputable def remark612Subalg21 :
    NonUnitalSubalgebra K (OfMatrix (remark612Matrix K)) :=
  (Submodule.span K
    {stdBasis (remark612Matrix K) 0, stdBasis (remark612Matrix K) 1}).toNonUnitalSubalgebra
    (span_pair_subalgebra_mul K (stdBasis (remark612Matrix K) 0) (stdBasis (remark612Matrix K) 1)
      (by rw [remark612_e0_sq K]
          exact Submodule.add_mem _ (Submodule.subset_span (Set.mem_insert _ _))
            (Submodule.subset_span (Or.inr rfl)))
      (by have hb := isNaturalBasis_stdBasis (remark612Matrix K)
          rw [hb 0 1 (by decide)]; exact Submodule.zero_mem _)
      (by rw [remark612_e1_sq K]
          exact Submodule.sub_mem _
            (Submodule.neg_mem _ (Submodule.subset_span (Set.mem_insert _ _)))
            (Submodule.subset_span (Or.inr rfl))))

@[simp] theorem remark612Subalg21_toSubmodule :
    (remark612Subalg21 K).toSubmodule =
      Submodule.span K {stdBasis (remark612Matrix K) 0, stdBasis (remark612Matrix K) 1} := by
  dsimp [remark612Subalg21]; rfl

/-- 2D subalgebra `span {e₁ - e₂, e₃ + e₄}` from the **Remark 6.12** table (`main.tex:889`). -/
noncomputable def remark612Subalg22 :
    NonUnitalSubalgebra K (OfMatrix (remark612Matrix K)) :=
  (Submodule.span K
    {stdBasis (remark612Matrix K) 0 - stdBasis (remark612Matrix K) 1,
     stdBasis (remark612Matrix K) 2 + stdBasis (remark612Matrix K) 3}).toNonUnitalSubalgebra
    (span_pair_subalgebra_mul K
      (stdBasis (remark612Matrix K) 0 - stdBasis (remark612Matrix K) 1)
      (stdBasis (remark612Matrix K) 2 + stdBasis (remark612Matrix K) 3)
      (by have hb := isNaturalBasis_stdBasis (remark612Matrix K)
          have h : (stdBasis (remark612Matrix K) 0 - stdBasis (remark612Matrix K) 1) *
              (stdBasis (remark612Matrix K) 0 - stdBasis (remark612Matrix K) 1) = 0 := by
            rw [sub_mul, mul_sub, mul_sub, hb 0 1 (by decide), hb 1 0 (by decide),
              remark612_e0_sq K, remark612_e1_sq K]; abel
          rw [h]; exact Submodule.zero_mem _)
      (by have hb := isNaturalBasis_stdBasis (remark612Matrix K)
          have h : (stdBasis (remark612Matrix K) 0 - stdBasis (remark612Matrix K) 1) *
              (stdBasis (remark612Matrix K) 2 + stdBasis (remark612Matrix K) 3) = 0 := by
            rw [sub_mul, mul_add, mul_add, hb 0 2 (by decide), hb 0 3 (by decide),
              hb 1 2 (by decide), hb 1 3 (by decide), add_zero, sub_zero]
          rw [h]; exact Submodule.zero_mem _)
      (by have hb := isNaturalBasis_stdBasis (remark612Matrix K)
          have h : (stdBasis (remark612Matrix K) 2 + stdBasis (remark612Matrix K) 3) *
              (stdBasis (remark612Matrix K) 2 + stdBasis (remark612Matrix K) 3) =
              (2 : K) • (stdBasis (remark612Matrix K) 0 - stdBasis (remark612Matrix K) 1) := by
            rw [add_mul, mul_add, mul_add, hb 2 3 (by decide), hb 3 2 (by decide),
              remark612_e2_sq K, remark612_e3_sq K, two_smul]; abel
          rw [h]; exact Submodule.smul_mem _ 2 (Submodule.subset_span (Set.mem_insert _ _))))

@[simp] theorem remark612Subalg22_toSubmodule :
    (remark612Subalg22 K).toSubmodule =
      Submodule.span K
        {stdBasis (remark612Matrix K) 0 - stdBasis (remark612Matrix K) 1,
         stdBasis (remark612Matrix K) 2 + stdBasis (remark612Matrix K) 3} := by
  dsimp [remark612Subalg22]; rfl

/-- 2D subalgebra `span {e₁ - e₂, e₃ - e₄}` from the **Remark 6.12** table (`main.tex:890`). -/
noncomputable def remark612Subalg23 :
    NonUnitalSubalgebra K (OfMatrix (remark612Matrix K)) :=
  (Submodule.span K
    {stdBasis (remark612Matrix K) 0 - stdBasis (remark612Matrix K) 1,
     stdBasis (remark612Matrix K) 2 - stdBasis (remark612Matrix K) 3}).toNonUnitalSubalgebra
    (span_pair_subalgebra_mul K
      (stdBasis (remark612Matrix K) 0 - stdBasis (remark612Matrix K) 1)
      (stdBasis (remark612Matrix K) 2 - stdBasis (remark612Matrix K) 3)
      (by have hb := isNaturalBasis_stdBasis (remark612Matrix K)
          have h : (stdBasis (remark612Matrix K) 0 - stdBasis (remark612Matrix K) 1) *
              (stdBasis (remark612Matrix K) 0 - stdBasis (remark612Matrix K) 1) = 0 := by
            rw [sub_mul, mul_sub, mul_sub, hb 0 1 (by decide), hb 1 0 (by decide),
              remark612_e0_sq K, remark612_e1_sq K]; abel
          rw [h]; exact Submodule.zero_mem _)
      (by have hb := isNaturalBasis_stdBasis (remark612Matrix K)
          have h : (stdBasis (remark612Matrix K) 0 - stdBasis (remark612Matrix K) 1) *
              (stdBasis (remark612Matrix K) 2 - stdBasis (remark612Matrix K) 3) = 0 := by
            rw [sub_mul, mul_sub, mul_sub, hb 0 2 (by decide), hb 0 3 (by decide),
              hb 1 2 (by decide), hb 1 3 (by decide), sub_zero, sub_zero]
          rw [h]; exact Submodule.zero_mem _)
      (by have hb := isNaturalBasis_stdBasis (remark612Matrix K)
          have h : (stdBasis (remark612Matrix K) 2 - stdBasis (remark612Matrix K) 3) *
              (stdBasis (remark612Matrix K) 2 - stdBasis (remark612Matrix K) 3) =
              (2 : K) • (stdBasis (remark612Matrix K) 0 - stdBasis (remark612Matrix K) 1) := by
            rw [sub_mul, mul_sub, mul_sub, hb 2 3 (by decide), hb 3 2 (by decide),
              remark612_e2_sq K, remark612_e3_sq K, two_smul]; abel
          rw [h]; exact Submodule.smul_mem _ 2 (Submodule.subset_span (Set.mem_insert _ _))))

@[simp] theorem remark612Subalg23_toSubmodule :
    (remark612Subalg23 K).toSubmodule =
      Submodule.span K
        {stdBasis (remark612Matrix K) 0 - stdBasis (remark612Matrix K) 1,
         stdBasis (remark612Matrix K) 2 - stdBasis (remark612Matrix K) 3} := by
  dsimp [remark612Subalg23]; rfl

private theorem span_triple_subalgebra_mul (u₁ u₂ u₃ : OfMatrix (remark612Matrix K))
    (h11 : u₁ * u₁ ∈ Submodule.span K {u₁, u₂, u₃})
    (h12 : u₁ * u₂ ∈ Submodule.span K {u₁, u₂, u₃})
    (h13 : u₁ * u₃ ∈ Submodule.span K {u₁, u₂, u₃})
    (h22 : u₂ * u₂ ∈ Submodule.span K {u₁, u₂, u₃})
    (h23 : u₂ * u₃ ∈ Submodule.span K {u₁, u₂, u₃})
    (h33 : u₃ * u₃ ∈ Submodule.span K {u₁, u₂, u₃}) :
    ∀ x y : OfMatrix (remark612Matrix K),
      x ∈ Submodule.span K {u₁, u₂, u₃} → y ∈ Submodule.span K {u₁, u₂, u₃} →
      x * y ∈ Submodule.span K {u₁, u₂, u₃} := by
  have hb := isNaturalBasis_stdBasis (remark612Matrix K)
  let M := Submodule.span K {u₁, u₂, u₃}
  intro x y hx hy
  rcases Submodule.mem_span_insert.mp hx with ⟨a₁, x', hx', rfl⟩
  rcases Submodule.mem_span_pair.mp hx' with ⟨b₁, c₁, rfl⟩
  rcases Submodule.mem_span_insert.mp hy with ⟨a₂, y', hy', rfl⟩
  rcases Submodule.mem_span_pair.mp hy' with ⟨b₂, c₂, rfl⟩
  rw [add_mul, add_mul, mul_add, mul_add, mul_add, mul_add, mul_add, mul_add]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, hb.comm u₂ u₁, hb.comm u₃ u₁, hb.comm u₃ u₂]
  refine M.add_mem (M.add_mem (M.smul_mem _ h11)
    (M.add_mem (M.smul_mem _ h12) (M.smul_mem _ h13)))
    (M.add_mem (M.add_mem (M.smul_mem _ h12)
      (M.add_mem (M.smul_mem _ h22) (M.smul_mem _ h23)))
      (M.add_mem (M.smul_mem _ h13)
        (M.add_mem (M.smul_mem _ h23) (M.smul_mem _ h33))))

/-- 3D subalgebra `span {e₁, e₂, e₃ + e₄}` from the **Remark 6.12** table (`main.tex:888`). -/
noncomputable def remark612Subalg31 :
    NonUnitalSubalgebra K (OfMatrix (remark612Matrix K)) :=
  (Submodule.span K
    {stdBasis (remark612Matrix K) 0, stdBasis (remark612Matrix K) 1,
     stdBasis (remark612Matrix K) 2 + stdBasis (remark612Matrix K) 3}).toNonUnitalSubalgebra
    (span_triple_subalgebra_mul K
      (stdBasis (remark612Matrix K) 0)
      (stdBasis (remark612Matrix K) 1)
      (stdBasis (remark612Matrix K) 2 + stdBasis (remark612Matrix K) 3)
      (by rw [remark612_e0_sq K]
          exact Submodule.add_mem _ (Submodule.subset_span (Set.mem_insert _ _))
            (Submodule.subset_span (Or.inr (Or.inl rfl))))
      (by have hb := isNaturalBasis_stdBasis (remark612Matrix K)
          rw [hb 0 1 (by decide)]; exact Submodule.zero_mem _)
      (by have hb := isNaturalBasis_stdBasis (remark612Matrix K)
          rw [mul_add, hb 0 2 (by decide), hb 0 3 (by decide), add_zero]
          exact Submodule.zero_mem _)
      (by rw [remark612_e1_sq K]
          exact Submodule.sub_mem _
            (Submodule.neg_mem _ (Submodule.subset_span (Set.mem_insert _ _)))
            (Submodule.subset_span (Or.inr (Or.inl rfl))))
      (by have hb := isNaturalBasis_stdBasis (remark612Matrix K)
          rw [mul_add, hb 1 2 (by decide), hb 1 3 (by decide), add_zero]
          exact Submodule.zero_mem _)
      (by have hb := isNaturalBasis_stdBasis (remark612Matrix K)
          have h : (stdBasis (remark612Matrix K) 2 + stdBasis (remark612Matrix K) 3) *
              (stdBasis (remark612Matrix K) 2 + stdBasis (remark612Matrix K) 3) =
              (2 : K) • (stdBasis (remark612Matrix K) 0 - stdBasis (remark612Matrix K) 1) := by
            rw [add_mul, mul_add, mul_add, hb 2 3 (by decide), hb 3 2 (by decide),
              remark612_e2_sq K, remark612_e3_sq K, two_smul]; abel
          rw [h]
          exact Submodule.smul_mem _ 2 (Submodule.sub_mem _
            (Submodule.subset_span (Set.mem_insert _ _))
            (Submodule.subset_span (Or.inr (Or.inl rfl))))))

@[simp] theorem remark612Subalg31_toSubmodule :
    (remark612Subalg31 K).toSubmodule =
      Submodule.span K
        {stdBasis (remark612Matrix K) 0, stdBasis (remark612Matrix K) 1,
         stdBasis (remark612Matrix K) 2 + stdBasis (remark612Matrix K) 3} := by
  dsimp [remark612Subalg31]; rfl

/-- 3D subalgebra `span {e₁, e₂, e₃ - e₄}` from the **Remark 6.12** table (`main.tex:889`). -/
noncomputable def remark612Subalg32 :
    NonUnitalSubalgebra K (OfMatrix (remark612Matrix K)) :=
  (Submodule.span K
    {stdBasis (remark612Matrix K) 0, stdBasis (remark612Matrix K) 1,
     stdBasis (remark612Matrix K) 2 - stdBasis (remark612Matrix K) 3}).toNonUnitalSubalgebra
    (span_triple_subalgebra_mul K
      (stdBasis (remark612Matrix K) 0)
      (stdBasis (remark612Matrix K) 1)
      (stdBasis (remark612Matrix K) 2 - stdBasis (remark612Matrix K) 3)
      (by rw [remark612_e0_sq K]
          exact Submodule.add_mem _ (Submodule.subset_span (Set.mem_insert _ _))
            (Submodule.subset_span (Or.inr (Or.inl rfl))))
      (by have hb := isNaturalBasis_stdBasis (remark612Matrix K)
          rw [hb 0 1 (by decide)]; exact Submodule.zero_mem _)
      (by have hb := isNaturalBasis_stdBasis (remark612Matrix K)
          rw [mul_sub, hb 0 2 (by decide), hb 0 3 (by decide), sub_zero]
          exact Submodule.zero_mem _)
      (by rw [remark612_e1_sq K]
          exact Submodule.sub_mem _
            (Submodule.neg_mem _ (Submodule.subset_span (Set.mem_insert _ _)))
            (Submodule.subset_span (Or.inr (Or.inl rfl))))
      (by have hb := isNaturalBasis_stdBasis (remark612Matrix K)
          rw [mul_sub, hb 1 2 (by decide), hb 1 3 (by decide), sub_zero]
          exact Submodule.zero_mem _)
      (by have hb := isNaturalBasis_stdBasis (remark612Matrix K)
          have h : (stdBasis (remark612Matrix K) 2 - stdBasis (remark612Matrix K) 3) *
              (stdBasis (remark612Matrix K) 2 - stdBasis (remark612Matrix K) 3) =
              (2 : K) • (stdBasis (remark612Matrix K) 0 - stdBasis (remark612Matrix K) 1) := by
            rw [sub_mul, mul_sub, mul_sub, hb 2 3 (by decide), hb 3 2 (by decide),
              remark612_e2_sq K, remark612_e3_sq K, two_smul]; abel
          rw [h]
          exact Submodule.smul_mem _ 2 (Submodule.sub_mem _
            (Submodule.subset_span (Set.mem_insert _ _))
            (Submodule.subset_span (Or.inr (Or.inl rfl))))))

@[simp] theorem remark612Subalg32_toSubmodule :
    (remark612Subalg32 K).toSubmodule =
      Submodule.span K
        {stdBasis (remark612Matrix K) 0, stdBasis (remark612Matrix K) 1,
         stdBasis (remark612Matrix K) 2 - stdBasis (remark612Matrix K) 3} := by
  dsimp [remark612Subalg32]; rfl

/-- 3D subalgebra `span {e₁ - e₂, e₃, e₄}` from the **Remark 6.12** table (`main.tex:890`). -/
noncomputable def remark612Subalg33 :
    NonUnitalSubalgebra K (OfMatrix (remark612Matrix K)) :=
  (Submodule.span K
    {stdBasis (remark612Matrix K) 0 - stdBasis (remark612Matrix K) 1,
     stdBasis (remark612Matrix K) 2, stdBasis (remark612Matrix K) 3}).toNonUnitalSubalgebra
    (span_triple_subalgebra_mul K
      (stdBasis (remark612Matrix K) 0 - stdBasis (remark612Matrix K) 1)
      (stdBasis (remark612Matrix K) 2)
      (stdBasis (remark612Matrix K) 3)
      (by have hb := isNaturalBasis_stdBasis (remark612Matrix K)
          have h : (stdBasis (remark612Matrix K) 0 - stdBasis (remark612Matrix K) 1) *
              (stdBasis (remark612Matrix K) 0 - stdBasis (remark612Matrix K) 1) = 0 := by
            rw [sub_mul, mul_sub, mul_sub, hb 0 1 (by decide), hb 1 0 (by decide),
              remark612_e0_sq K, remark612_e1_sq K]; abel
          rw [h]; exact Submodule.zero_mem _)
      (by have hb := isNaturalBasis_stdBasis (remark612Matrix K)
          rw [sub_mul, hb 0 2 (by decide), hb 1 2 (by decide), sub_zero]
          exact Submodule.zero_mem _)
      (by have hb := isNaturalBasis_stdBasis (remark612Matrix K)
          rw [sub_mul, hb 0 3 (by decide), hb 1 3 (by decide), sub_zero]
          exact Submodule.zero_mem _)
      (by rw [remark612_e2_sq K]
          have heq : stdBasis (remark612Matrix K) 0 - stdBasis (remark612Matrix K) 1 +
              stdBasis (remark612Matrix K) 2 + stdBasis (remark612Matrix K) 3 =
              (stdBasis (remark612Matrix K) 0 - stdBasis (remark612Matrix K) 1) +
                stdBasis (remark612Matrix K) 2 + stdBasis (remark612Matrix K) 3 := by abel
          rw [heq]
          exact Submodule.add_mem _ (Submodule.add_mem _
            (Submodule.subset_span (Set.mem_insert _ _))
            (Submodule.subset_span (Or.inr (Or.inl rfl))))
            (Submodule.subset_span (Or.inr (Or.inr rfl))))
      (by have hb := isNaturalBasis_stdBasis (remark612Matrix K)
          rw [hb 2 3 (by decide)]; exact Submodule.zero_mem _)
      (by rw [remark612_e3_sq K]
          have heq : stdBasis (remark612Matrix K) 0 - stdBasis (remark612Matrix K) 1 -
              stdBasis (remark612Matrix K) 2 - stdBasis (remark612Matrix K) 3 =
              (stdBasis (remark612Matrix K) 0 - stdBasis (remark612Matrix K) 1) -
                stdBasis (remark612Matrix K) 2 - stdBasis (remark612Matrix K) 3 := by abel
          rw [heq]
          exact Submodule.sub_mem _ (Submodule.sub_mem _
            (Submodule.subset_span (Set.mem_insert _ _))
            (Submodule.subset_span (Or.inr (Or.inl rfl))))
            (Submodule.subset_span (Or.inr (Or.inr rfl)))))

@[simp] theorem remark612Subalg33_toSubmodule :
    (remark612Subalg33 K).toSubmodule =
      Submodule.span K
        {stdBasis (remark612Matrix K) 0 - stdBasis (remark612Matrix K) 1,
         stdBasis (remark612Matrix K) 2, stdBasis (remark612Matrix K) 3} := by
  dsimp [remark612Subalg33]; rfl

/-- In `OfMatrix (remark612Matrix K)` there exist subalgebras of the shape
`span {e_i - e_{i+1}, e_j ± e_{j+1}}` (`i = 0, j = 2`), yet the algebra is modular because
`π_{01}(e₂²), π_{01}(e₃²) ∈ span {e₁ - e₂}`. -/
theorem remark612_exists_pair_subalg (hchar : ringChar K ≠ 2) :
    ∃ (U₁ U₂ : NonUnitalSubalgebra K (OfMatrix (remark612Matrix K))),
      U₁.toSubmodule = Submodule.span K
        {stdBasis (remark612Matrix K) 0 - stdBasis (remark612Matrix K) 1,
         stdBasis (remark612Matrix K) 2 + stdBasis (remark612Matrix K) 3} ∧
      U₂.toSubmodule = Submodule.span K
        {stdBasis (remark612Matrix K) 0 - stdBasis (remark612Matrix K) 1,
         stdBasis (remark612Matrix K) 2 - stdBasis (remark612Matrix K) 3} ∧
      IsModularLattice (NonUnitalSubalgebra K (OfMatrix (remark612Matrix K))) :=
  ⟨remark612Subalg22 K, remark612Subalg23 K, remark612Subalg22_toSubmodule K,
    remark612Subalg23_toSubmodule K, remark612_isModularLattice K hchar⟩

/-! ### 3. Complete subalgebra classification and Hasse diagram covers (`main.tex:896–922`) -/

private theorem remark612_toSubmodule_top :
    (⊤ : NonUnitalSubalgebra K (OfMatrix (remark612Matrix K))).toSubmodule = ⊤ :=
  Submodule.eq_top_iff'.mpr fun _ ↦ trivial

private theorem remark612_subalg_of_two_three_bas
    {W : NonUnitalSubalgebra K (OfMatrix (remark612Matrix K))}
    {S_bas : Set (Fin 4)} {S_neg : Set ℕ} {optPos : Option ℕ}
    (hSneg : ∀ k ∈ S_neg, k ∈ ({0, 2} : Finset ℕ))
    (hopt : ∀ k : ℕ, optPos = some k → k ∈ ({0, 2} : Finset ℕ) ∧ k ∉ S_neg ∧
      (∀ s ∈ S_bas, s.val < k) ∧ (∀ r ∈ S_neg, r < k))
    (hdisj_neg : ∀ s ∈ S_bas, ∀ k ∈ S_neg, s.val ≠ k ∧ s.val ≠ k + 1)
    (hdisj_pos : ∀ s ∈ S_bas, ∀ k : ℕ, optPos = some k → s.val ≠ k ∧ s.val ≠ k + 1)
    (hW : W.toSubmodule =
      Submodule.span K (stdBasis (remark612Matrix K) '' S_bas) ⊔
      Submodule.span K {x : OfMatrix (remark612Matrix K) |
        ∃ (k : ℕ) (hk : k + 1 < 4), k ∈ S_neg ∧
          x = stdBasis (remark612Matrix K) ⟨k, by omega⟩ -
            stdBasis (remark612Matrix K) ⟨k + 1, hk⟩} ⊔
      posBlockSubmodule (stdBasis (remark612Matrix K)) optPos)
    (h23 : (2 : Fin 4) ∈ S_bas ∨ (3 : Fin 4) ∈ S_bas) :
    (2 : Fin 4) ∈ S_bas ∧ (3 : Fin 4) ∈ S_bas ∧ optPos = none ∧ 2 ∉ S_neg ∧
      (stdBasis (remark612Matrix K) 0 - stdBasis (remark612Matrix K) 1 ∈ W) := by
  let b := stdBasis (remark612Matrix K)
  have hopt_none : optPos = none := by
    cases hopt_eq : optPos with
    | none => rfl
    | some k =>
      exfalso
      have hk := (hopt k hopt_eq).1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · rcases h23 with h2 | h3
        · exact ((hopt 0 hopt_eq).2.2.1 2 h2).not_ge (by decide)
        · exact ((hopt 0 hopt_eq).2.2.1 3 h3).not_ge (by decide)
      · rcases h23 with h2 | h3
        · exact (hdisj_pos 2 h2 2 hopt_eq).1 rfl
        · exact (hdisj_pos 3 h3 2 hopt_eq).2 rfl
  have h2_not_neg : 2 ∉ S_neg := fun h2n ↦ by
    rcases h23 with h2 | h3
    · exact (hdisj_neg 2 h2 2 h2n).1 rfl
    · exact (hdisj_neg 3 h3 2 h2n).2 rfl
  have hmem_of_bas : ∀ {s : Fin 4}, s ∈ S_bas → b s ∈ W := fun {s} hs ↦ by
    change b s ∈ W.toSubmodule; rw [hW]
    exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.subset_span ⟨s, hs, rfl⟩))
  have hmem_bas_of_repr : ∀ {w : OfMatrix (remark612Matrix K)}, w ∈ W →
      ∀ s : Fin 4, (s = 2 ∨ s = 3) → b.repr w s ≠ 0 → s ∈ S_bas := by
    intro w hw s hs_ge hne
    change w ∈ W.toSubmodule at hw; rw [hW] at hw
    rcases Submodule.mem_sup.mp hw with ⟨w₁, hw₁, w₂, hw₂, rfl⟩
    rcases Submodule.mem_sup.mp hw₁ with ⟨w₁₁, hw₁₁, w₁₂, hw₁₂, rfl⟩
    have hw2_0 : w₂ = 0 := by
      simpa only [hopt_none, posBlockSubmodule_none, Submodule.mem_bot] using hw₂
    have hw12_0 : b.repr w₁₂ s = 0 := by
      refine Submodule.span_induction (p := fun z _ ↦ b.repr z s = 0)
        ?_ (by simp) (fun _ _ _ _ ha hb' ↦ by simp [ha, hb'])
        (fun c _ _ ha ↦ by simp [ha]) hw₁₂
      rintro _ ⟨k, hk, hk_in, rfl⟩
      have hk0 : k = 0 := by
        have := hSneg k hk_in
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl
        · rfl
        · exact (h2_not_neg hk_in).elim
      subst hk0
      rcases hs_ge with rfl | rfl <;>
        simp [b, Module.Basis.repr_self, Fin.ext_iff]
    subst hw2_0
    have hw11_ne : b.repr w₁₁ s ≠ 0 := by
      simpa only [map_add, Finsupp.add_apply, hw12_0, add_zero, map_zero, Finsupp.zero_apply]
        using hne
    exact (mem_span_image_iff_support_subset b S_bas w₁₁).mp hw₁₁
      (Finsupp.mem_support_iff.mpr hw11_ne)
  have h2_mem : (2 : Fin 4) ∈ S_bas := by
    rcases h23 with h2 | h3
    · exact h2
    · refine hmem_bas_of_repr (W.mul_mem (hmem_of_bas h3) (hmem_of_bas h3)) 2 (Or.inl rfl) ?_
      dsimp only [b]; rw [remark612_e3_sq K]
      simp [Module.Basis.repr_self]
  have h3_mem : (3 : Fin 4) ∈ S_bas := by
    refine hmem_bas_of_repr (W.mul_mem (hmem_of_bas h2_mem) (hmem_of_bas h2_mem)) 3 (Or.inr rfl) ?_
    dsimp only [b]; rw [remark612_e2_sq K]
    simp [Module.Basis.repr_self]
  have h01 : b 0 - b 1 ∈ W := by
    have heq : b 0 - b 1 = b 2 * b 2 - b 2 - b 3 := by rw [remark612_e2_sq K]; abel
    rw [heq]
    exact W.sub_mem (W.sub_mem (W.mul_mem (hmem_of_bas h2_mem) (hmem_of_bas h2_mem))
      (hmem_of_bas h2_mem)) (hmem_of_bas h3_mem)
  exact ⟨h2_mem, h3_mem, hopt_none, h2_not_neg, h01⟩

private theorem remark612_zero_one_cases
    {W : NonUnitalSubalgebra K (OfMatrix (remark612Matrix K))}
    {S_bas : Set (Fin 4)} {S_neg : Set ℕ} {optPos : Option ℕ}
    (hSneg : ∀ k ∈ S_neg, k ∈ ({0, 2} : Finset ℕ))
    (hopt : ∀ k : ℕ, optPos = some k → k ∈ ({0, 2} : Finset ℕ) ∧ k ∉ S_neg ∧
      (∀ s ∈ S_bas, s.val < k) ∧ (∀ r ∈ S_neg, r < k))
    (hdisj_neg : ∀ s ∈ S_bas, ∀ k ∈ S_neg, s.val ≠ k ∧ s.val ≠ k + 1)
    (hopt0 : optPos ≠ some 0)
    (hW : W.toSubmodule =
      Submodule.span K (stdBasis (remark612Matrix K) '' S_bas) ⊔
      Submodule.span K {x : OfMatrix (remark612Matrix K) |
        ∃ (k : ℕ) (hk : k + 1 < 4), k ∈ S_neg ∧
          x = stdBasis (remark612Matrix K) ⟨k, by omega⟩ -
            stdBasis (remark612Matrix K) ⟨k + 1, hk⟩} ⊔
      posBlockSubmodule (stdBasis (remark612Matrix K)) optPos)
    (h01_bas : (0 : Fin 4) ∈ S_bas ∨ (1 : Fin 4) ∈ S_bas) :
    (0 : Fin 4) ∈ S_bas ∧ (1 : Fin 4) ∈ S_bas ∧ 0 ∉ S_neg := by
  let b := stdBasis (remark612Matrix K)
  have h0_not_neg : 0 ∉ S_neg := fun h0n ↦ by
    rcases h01_bas with h0 | h1
    · exact (hdisj_neg 0 h0 0 h0n).1 rfl
    · exact (hdisj_neg 1 h1 0 h0n).2 rfl
  have hmem_of_bas : ∀ {s : Fin 4}, s ∈ S_bas → b s ∈ W := fun {s} hs ↦ by
    change b s ∈ W.toSubmodule; rw [hW]
    exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.subset_span ⟨s, hs, rfl⟩))
  have hmem_bas_of_repr : ∀ {w : OfMatrix (remark612Matrix K)}, w ∈ W →
      ∀ s : Fin 4, (s = 0 ∨ s = 1) → b.repr w s ≠ 0 → s ∈ S_bas := by
    intro w hw s hs_le hne
    change w ∈ W.toSubmodule at hw; rw [hW] at hw
    rcases Submodule.mem_sup.mp hw with ⟨w₁, hw₁, w₂, hw₂, rfl⟩
    rcases Submodule.mem_sup.mp hw₁ with ⟨w₁₁, hw₁₁, w₁₂, hw₁₂, rfl⟩
    have hw2_0 : b.repr w₂ s = 0 := by
      cases hopt_eq : optPos with
      | none =>
        have h : w₂ = 0 := by
          simpa only [hopt_eq, posBlockSubmodule_none, Submodule.mem_bot] using hw₂
        subst h; simp
      | some k =>
        have hk : k = 2 := by
          have := (hopt k hopt_eq).1
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl
          · exact (hopt0 hopt_eq).elim
          · rfl
        subst hk
        rw [hopt_eq, posBlockSubmodule_some b (by decide)] at hw₂
        rcases Submodule.mem_span_singleton.mp hw₂ with ⟨c, rfl⟩
        rcases hs_le with rfl | rfl <;>
          simp [b, Module.Basis.repr_self, Fin.ext_iff]
    have hw12_0 : b.repr w₁₂ s = 0 := by
      refine Submodule.span_induction (p := fun z _ ↦ b.repr z s = 0)
        ?_ (by simp) (fun _ _ _ _ ha hb' ↦ by simp [ha, hb'])
        (fun c _ _ ha ↦ by simp [ha]) hw₁₂
      rintro _ ⟨k, hk, hk_in, rfl⟩
      have hk2 : k = 2 := by
        have := hSneg k hk_in
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl
        · exact (h0_not_neg hk_in).elim
        · rfl
      subst hk2
      rcases hs_le with rfl | rfl <;>
        simp [b, Module.Basis.repr_self, Fin.ext_iff]
    have hw11_ne : b.repr w₁₁ s ≠ 0 := by
      simpa only [map_add, Finsupp.add_apply, hw12_0, hw2_0, add_zero] using hne
    exact (mem_span_image_iff_support_subset b S_bas w₁₁).mp hw₁₁
      (Finsupp.mem_support_iff.mpr hw11_ne)
  have h0_mem : (0 : Fin 4) ∈ S_bas := by
    rcases h01_bas with h0 | h1
    · exact h0
    · refine hmem_bas_of_repr (W.mul_mem (hmem_of_bas h1) (hmem_of_bas h1)) 0 (Or.inl rfl) ?_
      dsimp only [b]; rw [remark612_e1_sq K]
      simp [Module.Basis.repr_self]
  have h1_mem : (1 : Fin 4) ∈ S_bas := by
    refine hmem_bas_of_repr (W.mul_mem (hmem_of_bas h0_mem) (hmem_of_bas h0_mem)) 1 (Or.inr rfl) ?_
    dsimp only [b]; rw [remark612_e0_sq K]
    simp [Module.Basis.repr_self]
  exact ⟨h0_mem, h1_mem, h0_not_neg⟩

private theorem remark612_zero_sub_one_mem_Sneg
    {W : NonUnitalSubalgebra K (OfMatrix (remark612Matrix K))}
    {S_bas : Set (Fin 4)} {S_neg : Set ℕ} {optPos : Option ℕ}
    (hSneg : ∀ k ∈ S_neg, k ∈ ({0, 2} : Finset ℕ))
    (hopt : ∀ k : ℕ, optPos = some k → k ∈ ({0, 2} : Finset ℕ) ∧ k ∉ S_neg ∧
      (∀ s ∈ S_bas, s.val < k) ∧ (∀ r ∈ S_neg, r < k))
    (hopt0 : optPos ≠ some 0)
    (hW : W.toSubmodule =
      Submodule.span K (stdBasis (remark612Matrix K) '' S_bas) ⊔
      Submodule.span K {x : OfMatrix (remark612Matrix K) |
        ∃ (k : ℕ) (hk : k + 1 < 4), k ∈ S_neg ∧
          x = stdBasis (remark612Matrix K) ⟨k, by omega⟩ -
            stdBasis (remark612Matrix K) ⟨k + 1, hk⟩} ⊔
      posBlockSubmodule (stdBasis (remark612Matrix K)) optPos)
    (h01 : stdBasis (remark612Matrix K) 0 - stdBasis (remark612Matrix K) 1 ∈ W)
    (h0_not : (0 : Fin 4) ∉ S_bas) :
    0 ∈ S_neg := by
  let b := stdBasis (remark612Matrix K)
  by_contra h0n
  have hzero : ∀ w ∈ W.toSubmodule, b.repr w 0 = 0 := by
    intro w hw
    rw [hW] at hw
    rcases Submodule.mem_sup.mp hw with ⟨w₁, hw₁, w₂, hw₂, rfl⟩
    rcases Submodule.mem_sup.mp hw₁ with ⟨w₁₁, hw₁₁, w₁₂, hw₁₂, rfl⟩
    have hz11 : b.repr w₁₁ 0 = 0 := by
      refine Submodule.span_induction (p := fun z _ ↦ b.repr z 0 = 0)
        ?_ (by simp) (fun _ _ _ _ ha hb' ↦ by simp [ha, hb'])
        (fun c _ _ ha ↦ by simp [ha]) hw₁₁
      rintro _ ⟨s, hs, rfl⟩
      have hs0 : s ≠ 0 := fun h ↦ h0_not (h ▸ hs)
      simp [b, Module.Basis.repr_self, Finsupp.single_eq_of_ne' hs0]
    have hz12 : b.repr w₁₂ 0 = 0 := by
      refine Submodule.span_induction (p := fun z _ ↦ b.repr z 0 = 0)
        ?_ (by simp) (fun _ _ _ _ ha hb' ↦ by simp [ha, hb'])
        (fun c _ _ ha ↦ by simp [ha]) hw₁₂
      rintro _ ⟨k, hk, hk_in, rfl⟩
      have hk2 : k = 2 := by
        have := hSneg k hk_in
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl
        · exact (h0n hk_in).elim
        · rfl
      subst hk2
      simp [b, Module.Basis.repr_self, Fin.ext_iff]
    have hz2 : b.repr w₂ 0 = 0 := by
      cases hopt_eq : optPos with
      | none =>
        have h : w₂ = 0 := by
          simpa only [hopt_eq, posBlockSubmodule_none, Submodule.mem_bot] using hw₂
        subst h; simp
      | some k =>
        have hk2 : k = 2 := by
          have := (hopt k hopt_eq).1
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl
          · exact (hopt0 hopt_eq).elim
          · rfl
        subst hk2
        rw [hopt_eq, posBlockSubmodule_some b (by decide)] at hw₂
        rcases Submodule.mem_span_singleton.mp hw₂ with ⟨c, rfl⟩
        simp [b, Module.Basis.repr_self, Fin.ext_iff]
    simp [hz11, hz12, hz2]
  have h1 := hzero _ h01
  simp [b, Module.Basis.repr_self] at h1

private theorem remark612_span_neg_eq {S_neg : Set ℕ}
    [Decidable (0 ∈ S_neg)] [Decidable (2 ∈ S_neg)]
    (hSneg : ∀ k ∈ S_neg, k ∈ ({0, 2} : Finset ℕ)) :
    Submodule.span K {x : OfMatrix (remark612Matrix K) |
        ∃ (k : ℕ) (hk : k + 1 < 4), k ∈ S_neg ∧
          x = stdBasis (remark612Matrix K) ⟨k, by omega⟩ -
            stdBasis (remark612Matrix K) ⟨k + 1, hk⟩} =
      (if 0 ∈ S_neg then Submodule.span K
          {stdBasis (remark612Matrix K) 0 - stdBasis (remark612Matrix K) 1} else ⊥) ⊔
      (if 2 ∈ S_neg then Submodule.span K
          {stdBasis (remark612Matrix K) 2 - stdBasis (remark612Matrix K) 3} else ⊥) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨k, hk, hk_in, rfl⟩
    have := hSneg k hk_in
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl
    · refine Submodule.mem_sup_left ?_
      simp only [hk_in, ↓reduceIte]; exact Submodule.subset_span rfl
    · refine Submodule.mem_sup_right ?_
      simp only [hk_in, ↓reduceIte]; exact Submodule.subset_span rfl
  · refine sup_le ?_ ?_
    · split_ifs with h0
      · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
          (Submodule.subset_span ⟨0, by decide, h0, rfl⟩))
      · exact bot_le
    · split_ifs with h2
      · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
          (Submodule.subset_span ⟨2, by decide, h2, rfl⟩))
      · exact bot_le

/-- Complete classification of all `10` subalgebras of `OfMatrix (remark612Matrix K)` when
`ringChar K ≠ 2` (matching `main.tex:884–922`). -/
theorem remark612_subalgebra_classification (hchar : ringChar K ≠ 2)
    (W : NonUnitalSubalgebra K (OfMatrix (remark612Matrix K))) :
    W = ⊥ ∨ W = remark612Subalg11 K ∨ W = remark612Subalg12 K ∨
    W = remark612Subalg21 K ∨ W = remark612Subalg22 K ∨ W = remark612Subalg23 K ∨
    W = remark612Subalg31 K ∨ W = remark612Subalg32 K ∨ W = remark612Subalg33 K ∨
    W = ⊤ := by
  classical
  have h2ne : (2 : K) ≠ 0 := two_ne_zero_of_ringChar_ne_two hchar
  have : FiniteDimensional K (OfMatrix (remark612Matrix K)) :=
    Module.Finite.equiv (ofMatrixEquiv _).symm
  have hdim : Module.finrank K (OfMatrix (remark612Matrix K)) = 4 := by
    rw [finrank_ofMatrix, Fintype.card_fin]
  let b := stdBasis (remark612Matrix K)
  have hblocks := remark612_isBlockLowerTriangularWithBlocks K
  rcases subalgebra_structure_of_blockNormalForm hchar 4 hdim b (isNaturalBasis_stdBasis _)
      (remark612_hasMaxSolvabilityIndex K hchar)
      (by rw [structureMatrix_stdBasis]; exact hblocks) W with
    ⟨S_bas, S_neg, optPos, hSneg, hopt, hdisj_neg, hdisj_pos, hW⟩
  have hSneg' : ∀ k ∈ S_neg, k ∈ ({0, 2} : Finset ℕ) := fun k hk ↦ by
    simpa using hSneg k hk
  have hopt' : ∀ k : ℕ, optPos = some k → k ∈ ({0, 2} : Finset ℕ) ∧ k ∉ S_neg ∧
      (∀ s ∈ S_bas, s.val < k) ∧ (∀ r ∈ S_neg, r < k) := fun k hk ↦ by
    simpa using hopt k hk
  have hW_rewrite : W.toSubmodule =
      Submodule.span K (b '' S_bas) ⊔
      ((if 0 ∈ S_neg then Submodule.span K {b 0 - b 1} else ⊥) ⊔
       (if 2 ∈ S_neg then Submodule.span K {b 2 - b 3} else ⊥)) ⊔
      posBlockSubmodule b optPos := by
    rw [hW, remark612_span_neg_eq K hSneg']
  have hbas_pair : ∀ (x y : OfMatrix (remark612Matrix K)) {S : Set (Fin 4)},
      (0 : Fin 4) ∈ S → (1 : Fin 4) ∈ S → (2 : Fin 4) ∉ S → (3 : Fin 4) ∉ S →
      S = {0, 1} := fun _ _ {S} h0 h1 h2 h3 ↦ by
    ext i; fin_cases i <;> simp [h0, h1, h2, h3]
  by_cases h23 : (2 : Fin 4) ∈ S_bas ∨ (3 : Fin 4) ∈ S_bas
  · obtain ⟨h2m, h3m, hopt_none, h2n, h01_mem⟩ :=
      remark612_subalg_of_two_three_bas K hSneg' hopt' hdisj_neg hdisj_pos hW h23
    have hopt0 : optPos ≠ some 0 := by rw [hopt_none]; simp
    by_cases h01 : (0 : Fin 4) ∈ S_bas ∨ (1 : Fin 4) ∈ S_bas
    · obtain ⟨h0m, h1m, h0n⟩ :=
        remark612_zero_one_cases K hSneg' hopt' hdisj_neg hopt0 hW h01
      have hSbas : S_bas = Set.univ := Set.eq_univ_iff_forall.mpr fun i ↦ by
        fin_cases i <;> assumption
      right; right; right; right; right; right; right; right; right
      apply NonUnitalSubalgebra.toSubmodule_injective
      rw [hW_rewrite, hSbas, Set.image_univ, hopt_none, posBlockSubmodule_none, b.span_eq,
        remark612_toSubmodule_top]
      simp only [h0n, h2n, ↓reduceIte, sup_bot_eq]
    · push Not at h01
      have h0n : 0 ∈ S_neg :=
        remark612_zero_sub_one_mem_Sneg K hSneg' hopt' hopt0 hW h01_mem h01.1
      have hSbas : S_bas = {2, 3} := by
        ext i; fin_cases i <;> simp [h01.1, h01.2, h2m, h3m]
      right; right; right; right; right; right; right; right; left
      apply NonUnitalSubalgebra.toSubmodule_injective
      rw [hW_rewrite, hSbas, Set.image_pair, hopt_none, posBlockSubmodule_none,
        remark612Subalg33_toSubmodule]
      simp only [h0n, h2n, ↓reduceIte, sup_bot_eq]
      rw [← Submodule.span_union]
      congr 1; ext x; simp [b]
  · push Not at h23
    rcases h23 with ⟨h2_not, h3_not⟩
    cases hopt_eq : optPos with
    | some k =>
      have hk := (hopt' k hopt_eq).1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · have hSbas : S_bas = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun s hs ↦ by
          have := (hopt' 0 hopt_eq).2.2.1 s hs; omega
        have h0n : 0 ∉ S_neg := fun h ↦ by have := (hopt' 0 hopt_eq).2.2.2 0 h; omega
        have h2n : 2 ∉ S_neg := fun h ↦ by have := (hopt' 0 hopt_eq).2.2.2 2 h; omega
        right; left
        apply NonUnitalSubalgebra.toSubmodule_injective
        rw [hW_rewrite, hSbas, Set.image_empty, Submodule.span_empty, hopt_eq,
          posBlockSubmodule_some b (by decide), remark612Subalg11_toSubmodule]
        simp only [h0n, h2n, ↓reduceIte, bot_sup_eq]
        dsimp only [b]; rfl
      · have hopt0 : optPos ≠ some 0 := by rw [hopt_eq]; simp
        have h2n : 2 ∉ S_neg := (hopt' 2 hopt_eq).2.1
        have h23_mem : b 2 + b 3 ∈ W := by
          change _ ∈ W.toSubmodule; rw [hW_rewrite, hopt_eq, posBlockSubmodule_some b (by decide)]
          exact Submodule.mem_sup_right (Submodule.subset_span rfl)
        have h01_mem : b 0 - b 1 ∈ W := by
          have hsq : (b 2 + b 3) * (b 2 + b 3) = (2 : K) • (b 0 - b 1) := by
            have hb := isNaturalBasis_stdBasis (remark612Matrix K)
            rw [add_mul, mul_add, mul_add, hb 2 3 (by decide), hb 3 2 (by decide),
              remark612_e2_sq K, remark612_e3_sq K, two_smul]; abel
          have hm := W.smul_mem (2 : K)⁻¹ (W.mul_mem h23_mem h23_mem)
          rwa [hsq, inv_smul_smul₀ h2ne] at hm
        by_cases h01 : (0 : Fin 4) ∈ S_bas ∨ (1 : Fin 4) ∈ S_bas
        · obtain ⟨h0m, h1m, h0n⟩ :=
            remark612_zero_one_cases K hSneg' hopt' hdisj_neg hopt0 hW h01
          have hSbas : S_bas = {0, 1} := hbas_pair (b 0) (b 1) h0m h1m h2_not h3_not
          right; right; right; right; right; right; left
          apply NonUnitalSubalgebra.toSubmodule_injective
          rw [hW_rewrite, hSbas, Set.image_pair, hopt_eq, posBlockSubmodule_some b (by decide),
            remark612Subalg31_toSubmodule]
          simp only [h0n, h2n, ↓reduceIte, sup_bot_eq]
          rw [← Submodule.span_union]
          congr 1; ext x; simp [b]; tauto
        · push Not at h01
          have h0n : 0 ∈ S_neg :=
            remark612_zero_sub_one_mem_Sneg K hSneg' hopt' hopt0 hW h01_mem h01.1
          have hSbas : S_bas = ∅ := by
            ext i; fin_cases i <;> simp [h01.1, h01.2, h2_not, h3_not]
          right; right; right; right; left
          apply NonUnitalSubalgebra.toSubmodule_injective
          rw [hW_rewrite, hSbas, Set.image_empty, Submodule.span_empty, hopt_eq,
            posBlockSubmodule_some b (by decide), remark612Subalg22_toSubmodule]
          simp only [h0n, h2n, ↓reduceIte, bot_sup_eq, sup_bot_eq]
          rw [← Submodule.span_union]
          congr 1
    | none =>
      have hopt0 : optPos ≠ some 0 := by rw [hopt_eq]; simp
      by_cases h2n : 2 ∈ S_neg
      · have h23_mem : b 2 - b 3 ∈ W := by
          change _ ∈ W.toSubmodule; rw [hW_rewrite]
          simp only [h2n, ↓reduceIte]
          exact Submodule.mem_sup_left (Submodule.mem_sup_right
            (Submodule.mem_sup_right (Submodule.subset_span rfl)))
        have h01_mem : b 0 - b 1 ∈ W := by
          have hsq : (b 2 - b 3) * (b 2 - b 3) = (2 : K) • (b 0 - b 1) := by
            have hb := isNaturalBasis_stdBasis (remark612Matrix K)
            rw [sub_mul, mul_sub, mul_sub, hb 2 3 (by decide), hb 3 2 (by decide),
              remark612_e2_sq K, remark612_e3_sq K, two_smul]; abel
          have hm := W.smul_mem (2 : K)⁻¹ (W.mul_mem h23_mem h23_mem)
          rwa [hsq, inv_smul_smul₀ h2ne] at hm
        by_cases h01 : (0 : Fin 4) ∈ S_bas ∨ (1 : Fin 4) ∈ S_bas
        · obtain ⟨h0m, h1m, h0n⟩ :=
            remark612_zero_one_cases K hSneg' hopt' hdisj_neg hopt0 hW h01
          have hSbas : S_bas = {0, 1} := hbas_pair (b 0) (b 1) h0m h1m h2_not h3_not
          right; right; right; right; right; right; right; left
          apply NonUnitalSubalgebra.toSubmodule_injective
          rw [hW_rewrite, hSbas, Set.image_pair, hopt_eq, posBlockSubmodule_none,
            remark612Subalg32_toSubmodule]
          simp only [h0n, h2n, ↓reduceIte, bot_sup_eq, sup_bot_eq]
          rw [← Submodule.span_union]
          congr 1; ext x; simp [b]; tauto
        · push Not at h01
          have h0n : 0 ∈ S_neg :=
            remark612_zero_sub_one_mem_Sneg K hSneg' hopt' hopt0 hW h01_mem h01.1
          have hSbas : S_bas = ∅ := by
            ext i; fin_cases i <;> simp [h01.1, h01.2, h2_not, h3_not]
          right; right; right; right; right; left
          apply NonUnitalSubalgebra.toSubmodule_injective
          rw [hW_rewrite, hSbas, Set.image_empty, Submodule.span_empty, hopt_eq,
            posBlockSubmodule_none, remark612Subalg23_toSubmodule]
          simp only [h0n, h2n, ↓reduceIte, bot_sup_eq, sup_bot_eq]
          rw [← Submodule.span_union]
          congr 1
      · by_cases h01 : (0 : Fin 4) ∈ S_bas ∨ (1 : Fin 4) ∈ S_bas
        · obtain ⟨h0m, h1m, h0n⟩ :=
            remark612_zero_one_cases K hSneg' hopt' hdisj_neg hopt0 hW h01
          have hSbas : S_bas = {0, 1} := hbas_pair (b 0) (b 1) h0m h1m h2_not h3_not
          right; right; right; left
          apply NonUnitalSubalgebra.toSubmodule_injective
          rw [hW_rewrite, hSbas, Set.image_pair, hopt_eq, posBlockSubmodule_none,
            remark612Subalg21_toSubmodule]
          simp only [h0n, h2n, ↓reduceIte, sup_bot_eq]
          dsimp only [b]
        · push Not at h01
          have hSbas : S_bas = ∅ := by
            ext i; fin_cases i <;> simp [h01.1, h01.2, h2_not, h3_not]
          by_cases h0n : 0 ∈ S_neg
          · right; right; left
            apply NonUnitalSubalgebra.toSubmodule_injective
            rw [hW_rewrite, hSbas, Set.image_empty, Submodule.span_empty, hopt_eq,
              posBlockSubmodule_none, remark612Subalg12_toSubmodule]
            simp only [h0n, h2n, ↓reduceIte, bot_sup_eq, sup_bot_eq]
            dsimp only [b]
          · left
            apply NonUnitalSubalgebra.toSubmodule_injective
            rw [hW_rewrite, hSbas, Set.image_empty, Submodule.span_empty, hopt_eq,
              posBlockSubmodule_none, NonUnitalAlgebra.toSubmodule_bot]
            simp only [h0n, h2n, ↓reduceIte, bot_sup_eq]

/-! ### 4. Dimensions, pairwise distinctness, and Hasse diagram cover relations -/

private theorem remark612_finrank_bot :
    Module.finrank K
      ↥(⊥ : NonUnitalSubalgebra K (OfMatrix (remark612Matrix K))).toSubmodule = 0 := by
  rw [NonUnitalAlgebra.toSubmodule_bot, finrank_bot]

private theorem remark612_finrank_top :
    Module.finrank K
      ↥(⊤ : NonUnitalSubalgebra K (OfMatrix (remark612Matrix K))).toSubmodule = 4 := by
  rw [remark612_toSubmodule_top, finrank_top, finrank_ofMatrix, Fintype.card_fin]

private theorem remark612_finrank_11 :
    Module.finrank K ↥(remark612Subalg11 K).toSubmodule = 1 := by
  rw [remark612Subalg11_toSubmodule]
  refine finrank_span_singleton fun h ↦ ?_
  have h0 := congrFun h 0
  simp [ofMatrix_add_apply, stdBasis_apply, ofMatrix_zero_apply] at h0

private theorem remark612_finrank_12 :
    Module.finrank K ↥(remark612Subalg12 K).toSubmodule = 1 := by
  rw [remark612Subalg12_toSubmodule]
  refine finrank_span_singleton fun h ↦ ?_
  have h0 := congrFun h 0
  simp [ofMatrix_sub_apply, stdBasis_apply, ofMatrix_zero_apply] at h0

private theorem remark612_finrank_21 :
    Module.finrank K ↥(remark612Subalg21 K).toSubmodule = 2 := by
  let b := stdBasis (remark612Matrix K)
  have hli : LinearIndependent K ![b 0, b 1] := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have hc0 := congrFun hg 0; have hc1 := congrFun hg 1
    simp [Fin.sum_univ_two, ofMatrix_add_apply, ofMatrix_smul_apply, b, stdBasis_apply,
      ofMatrix_zero_apply] at hc0 hc1
    intro i; fin_cases i <;> assumption
  have hrng : Set.range ![b 0, b 1] = {b 0, b 1} := by ext x; simp [or_comm]
  rw [remark612Subalg21_toSubmodule, ← hrng, finrank_span_eq_card hli, Fintype.card_fin]

private theorem remark612_finrank_22 :
    Module.finrank K ↥(remark612Subalg22 K).toSubmodule = 2 := by
  let b := stdBasis (remark612Matrix K)
  have hli : LinearIndependent K ![b 0 - b 1, b 2 + b 3] := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have hc0 := congrFun hg 0; have hc2 := congrFun hg 2
    simp [Fin.sum_univ_two, ofMatrix_add_apply, ofMatrix_sub_apply, ofMatrix_smul_apply, b,
      stdBasis_apply, ofMatrix_zero_apply] at hc0 hc2
    intro i; fin_cases i <;> assumption
  have hrng : Set.range ![b 0 - b 1, b 2 + b 3] = {b 0 - b 1, b 2 + b 3} := by
    ext x; simp [or_comm]
  rw [remark612Subalg22_toSubmodule, ← hrng, finrank_span_eq_card hli, Fintype.card_fin]

private theorem remark612_finrank_23 :
    Module.finrank K ↥(remark612Subalg23 K).toSubmodule = 2 := by
  let b := stdBasis (remark612Matrix K)
  have hli : LinearIndependent K ![b 0 - b 1, b 2 - b 3] := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have hc0 := congrFun hg 0; have hc2 := congrFun hg 2
    simp [Fin.sum_univ_two, ofMatrix_add_apply, ofMatrix_sub_apply, ofMatrix_smul_apply, b,
      stdBasis_apply, ofMatrix_zero_apply] at hc0 hc2
    intro i; fin_cases i <;> assumption
  have hrng : Set.range ![b 0 - b 1, b 2 - b 3] = {b 0 - b 1, b 2 - b 3} := by
    ext x; simp [or_comm]
  rw [remark612Subalg23_toSubmodule, ← hrng, finrank_span_eq_card hli, Fintype.card_fin]

private theorem remark612_finrank_31 :
    Module.finrank K ↥(remark612Subalg31 K).toSubmodule = 3 := by
  let b := stdBasis (remark612Matrix K)
  have hli : LinearIndependent K ![b 0, b 1, b 2 + b 3] := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have hc0 := congrFun hg 0; have hc1 := congrFun hg 1; have hc2 := congrFun hg 2
    simp [Fin.sum_univ_three, ofMatrix_add_apply, ofMatrix_smul_apply, b, stdBasis_apply,
      ofMatrix_zero_apply] at hc0 hc1 hc2
    intro i; fin_cases i <;> assumption
  have hrng : Set.range ![b 0, b 1, b 2 + b 3] = {b 0, b 1, b 2 + b 3} := by
    ext x; simp; tauto
  rw [remark612Subalg31_toSubmodule, ← hrng, finrank_span_eq_card hli, Fintype.card_fin]

private theorem remark612_finrank_32 :
    Module.finrank K ↥(remark612Subalg32 K).toSubmodule = 3 := by
  let b := stdBasis (remark612Matrix K)
  have hli : LinearIndependent K ![b 0, b 1, b 2 - b 3] := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have hc0 := congrFun hg 0; have hc1 := congrFun hg 1; have hc2 := congrFun hg 2
    simp [Fin.sum_univ_three, ofMatrix_add_apply, ofMatrix_sub_apply, ofMatrix_smul_apply, b,
      stdBasis_apply, ofMatrix_zero_apply] at hc0 hc1 hc2
    intro i; fin_cases i <;> assumption
  have hrng : Set.range ![b 0, b 1, b 2 - b 3] = {b 0, b 1, b 2 - b 3} := by
    ext x; simp; tauto
  rw [remark612Subalg32_toSubmodule, ← hrng, finrank_span_eq_card hli, Fintype.card_fin]

private theorem remark612_finrank_33 :
    Module.finrank K ↥(remark612Subalg33 K).toSubmodule = 3 := by
  let b := stdBasis (remark612Matrix K)
  have hli : LinearIndependent K ![b 0 - b 1, b 2, b 3] := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have hc0 := congrFun hg 0; have hc2 := congrFun hg 2; have hc3 := congrFun hg 3
    simp [Fin.sum_univ_three, ofMatrix_add_apply, ofMatrix_sub_apply, ofMatrix_smul_apply, b,
      stdBasis_apply, ofMatrix_zero_apply] at hc0 hc2 hc3
    intro i; fin_cases i <;> assumption
  have hrng : Set.range ![b 0 - b 1, b 2, b 3] = {b 0 - b 1, b 2, b 3} := by
    ext x; simp; tauto
  rw [remark612Subalg33_toSubmodule, ← hrng, finrank_span_eq_card hli, Fintype.card_fin]

private theorem covBy_of_le_finrank_succ
    {U V : NonUnitalSubalgebra K (OfMatrix (remark612Matrix K))}
    (hle : U ≤ V)
    (hdim : Module.finrank K ↥V.toSubmodule = Module.finrank K ↥U.toSubmodule + 1) :
    U ⋖ V := by
  have : FiniteDimensional K (OfMatrix (remark612Matrix K)) :=
    Module.Finite.equiv (ofMatrixEquiv _).symm
  refine ⟨lt_of_le_of_ne hle fun heq ↦ by subst heq; omega, fun W hUW hWV ↦ ?_⟩
  have h1 := Submodule.finrank_lt_finrank_of_lt (show U.toSubmodule < W.toSubmodule from hUW)
  have h2 := Submodule.finrank_lt_finrank_of_lt (show W.toSubmodule < V.toSubmodule from hWV)
  omega

/-- All 15 cover relations (`CovBy`) and 5 adjacent-level non-inclusions in the TikZ Hasse
diagram of **Remark 6.12** (`main.tex:896–922`). -/
theorem remark612_hasse_covers (hchar : ringChar K ≠ 2) :
    (⊥ ⋖ remark612Subalg11 K) ∧ (⊥ ⋖ remark612Subalg12 K) ∧
    (remark612Subalg11 K ⋖ remark612Subalg21 K) ∧
    ¬ (remark612Subalg11 K ≤ remark612Subalg22 K) ∧
    ¬ (remark612Subalg11 K ≤ remark612Subalg23 K) ∧
    (remark612Subalg12 K ⋖ remark612Subalg21 K) ∧
    (remark612Subalg12 K ⋖ remark612Subalg22 K) ∧
    (remark612Subalg12 K ⋖ remark612Subalg23 K) ∧
    (remark612Subalg21 K ⋖ remark612Subalg31 K) ∧
    (remark612Subalg21 K ⋖ remark612Subalg32 K) ∧
    ¬ (remark612Subalg21 K ≤ remark612Subalg33 K) ∧
    (remark612Subalg22 K ⋖ remark612Subalg31 K) ∧
    ¬ (remark612Subalg22 K ≤ remark612Subalg32 K) ∧
    (remark612Subalg22 K ⋖ remark612Subalg33 K) ∧
    ¬ (remark612Subalg23 K ≤ remark612Subalg31 K) ∧
    (remark612Subalg23 K ⋖ remark612Subalg32 K) ∧
    (remark612Subalg23 K ⋖ remark612Subalg33 K) ∧
    (remark612Subalg31 K ⋖ ⊤) ∧ (remark612Subalg32 K ⋖ ⊤) ∧
    (remark612Subalg33 K ⋖ ⊤) := by
  have h2ne : (2 : K) ≠ 0 := two_ne_zero_of_ringChar_ne_two hchar
  let b := stdBasis (remark612Matrix K)
  have h11_21 : remark612Subalg11 K ≤ remark612Subalg21 K := by
    intro x hx
    change x ∈ (remark612Subalg21 K).toSubmodule
    change x ∈ (remark612Subalg11 K).toSubmodule at hx
    rw [remark612Subalg11_toSubmodule, Submodule.mem_span_singleton] at hx
    rcases hx with ⟨c, rfl⟩
    rw [remark612Subalg21_toSubmodule]
    exact Submodule.smul_mem _ c (Submodule.add_mem _
      (Submodule.subset_span (Set.mem_insert _ _)) (Submodule.subset_span (Or.inr rfl)))
  have h12_21 : remark612Subalg12 K ≤ remark612Subalg21 K := by
    intro x hx
    change x ∈ (remark612Subalg21 K).toSubmodule
    change x ∈ (remark612Subalg12 K).toSubmodule at hx
    rw [remark612Subalg12_toSubmodule, Submodule.mem_span_singleton] at hx
    rcases hx with ⟨c, rfl⟩
    rw [remark612Subalg21_toSubmodule]
    exact Submodule.smul_mem _ c (Submodule.sub_mem _
      (Submodule.subset_span (Set.mem_insert _ _)) (Submodule.subset_span (Or.inr rfl)))
  have h12_22 : remark612Subalg12 K ≤ remark612Subalg22 K := by
    intro x hx
    change x ∈ (remark612Subalg22 K).toSubmodule
    change x ∈ (remark612Subalg12 K).toSubmodule at hx
    rw [remark612Subalg12_toSubmodule, Submodule.mem_span_singleton] at hx
    rcases hx with ⟨c, rfl⟩
    rw [remark612Subalg22_toSubmodule]
    exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_insert _ _))
  have h12_23 : remark612Subalg12 K ≤ remark612Subalg23 K := by
    intro x hx
    change x ∈ (remark612Subalg23 K).toSubmodule
    change x ∈ (remark612Subalg12 K).toSubmodule at hx
    rw [remark612Subalg12_toSubmodule, Submodule.mem_span_singleton] at hx
    rcases hx with ⟨c, rfl⟩
    rw [remark612Subalg23_toSubmodule]
    exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_insert _ _))
  have h21_31 : remark612Subalg21 K ≤ remark612Subalg31 K := by
    intro x hx
    change x ∈ (remark612Subalg31 K).toSubmodule
    change x ∈ (remark612Subalg21 K).toSubmodule at hx
    rw [remark612Subalg21_toSubmodule] at hx
    rw [remark612Subalg31_toSubmodule]
    exact Submodule.span_mono (Set.insert_subset_insert (Set.singleton_subset_iff.mpr
      (Set.mem_insert _ _))) hx
  have h21_32 : remark612Subalg21 K ≤ remark612Subalg32 K := by
    intro x hx
    change x ∈ (remark612Subalg32 K).toSubmodule
    change x ∈ (remark612Subalg21 K).toSubmodule at hx
    rw [remark612Subalg21_toSubmodule] at hx
    rw [remark612Subalg32_toSubmodule]
    exact Submodule.span_mono (Set.insert_subset_insert (Set.singleton_subset_iff.mpr
      (Set.mem_insert _ _))) hx
  have h22_31 : remark612Subalg22 K ≤ remark612Subalg31 K := by
    intro x hx
    change x ∈ (remark612Subalg31 K).toSubmodule
    change x ∈ (remark612Subalg22 K).toSubmodule at hx
    rw [remark612Subalg22_toSubmodule, Submodule.mem_span_pair] at hx
    rcases hx with ⟨a, c, rfl⟩
    rw [remark612Subalg31_toSubmodule]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ a (Submodule.sub_mem _
        (Submodule.subset_span (Set.mem_insert _ _))
        (Submodule.subset_span (Or.inr (Or.inl rfl)))))
      (Submodule.smul_mem _ c (Submodule.subset_span (Or.inr (Or.inr rfl))))
  have h22_33 : remark612Subalg22 K ≤ remark612Subalg33 K := by
    intro x hx
    change x ∈ (remark612Subalg33 K).toSubmodule
    change x ∈ (remark612Subalg22 K).toSubmodule at hx
    rw [remark612Subalg22_toSubmodule, Submodule.mem_span_pair] at hx
    rcases hx with ⟨a, c, rfl⟩
    rw [remark612Subalg33_toSubmodule]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ a (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ c (Submodule.add_mem _
        (Submodule.subset_span (Or.inr (Or.inl rfl)))
        (Submodule.subset_span (Or.inr (Or.inr rfl)))))
  have h23_32 : remark612Subalg23 K ≤ remark612Subalg32 K := by
    intro x hx
    change x ∈ (remark612Subalg32 K).toSubmodule
    change x ∈ (remark612Subalg23 K).toSubmodule at hx
    rw [remark612Subalg23_toSubmodule, Submodule.mem_span_pair] at hx
    rcases hx with ⟨a, c, rfl⟩
    rw [remark612Subalg32_toSubmodule]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ a (Submodule.sub_mem _
        (Submodule.subset_span (Set.mem_insert _ _))
        (Submodule.subset_span (Or.inr (Or.inl rfl)))))
      (Submodule.smul_mem _ c (Submodule.subset_span (Or.inr (Or.inr rfl))))
  have h23_33 : remark612Subalg23 K ≤ remark612Subalg33 K := by
    intro x hx
    change x ∈ (remark612Subalg33 K).toSubmodule
    change x ∈ (remark612Subalg23 K).toSubmodule at hx
    rw [remark612Subalg23_toSubmodule, Submodule.mem_span_pair] at hx
    rcases hx with ⟨a, c, rfl⟩
    rw [remark612Subalg33_toSubmodule]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ a (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ c (Submodule.sub_mem _
        (Submodule.subset_span (Or.inr (Or.inl rfl)))
        (Submodule.subset_span (Or.inr (Or.inr rfl)))))
  have hnot_11_22 : ¬ (remark612Subalg11 K ≤ remark612Subalg22 K) := fun hle ↦ by
    have hm : b 0 + b 1 ∈ (remark612Subalg22 K).toSubmodule := hle (by
      change _ ∈ (remark612Subalg11 K).toSubmodule
      rw [remark612Subalg11_toSubmodule]; exact Submodule.subset_span rfl)
    rw [remark612Subalg22_toSubmodule, Submodule.mem_span_pair] at hm
    rcases hm with ⟨a, c, hac⟩
    have h0 : a = (1 : K) := by
      simpa [b, ofMatrix_add_apply, ofMatrix_sub_apply, ofMatrix_smul_apply, stdBasis_apply]
        using congrFun hac 0
    have h1 : -a = (1 : K) := by
      simpa [b, ofMatrix_add_apply, ofMatrix_sub_apply, ofMatrix_smul_apply, stdBasis_apply]
        using congrFun hac 1
    exact h2ne (by linear_combination -h0 - h1)
  have hnot_11_23 : ¬ (remark612Subalg11 K ≤ remark612Subalg23 K) := fun hle ↦ by
    have hm : b 0 + b 1 ∈ (remark612Subalg23 K).toSubmodule := hle (by
      change _ ∈ (remark612Subalg11 K).toSubmodule
      rw [remark612Subalg11_toSubmodule]; exact Submodule.subset_span rfl)
    rw [remark612Subalg23_toSubmodule, Submodule.mem_span_pair] at hm
    rcases hm with ⟨a, c, hac⟩
    have h0 : a = (1 : K) := by
      simpa [b, ofMatrix_add_apply, ofMatrix_sub_apply, ofMatrix_smul_apply, stdBasis_apply]
        using congrFun hac 0
    have h1 : -a = (1 : K) := by
      simpa [b, ofMatrix_add_apply, ofMatrix_sub_apply, ofMatrix_smul_apply, stdBasis_apply]
        using congrFun hac 1
    exact h2ne (by linear_combination -h0 - h1)
  have hnot_21_33 : ¬ (remark612Subalg21 K ≤ remark612Subalg33 K) := fun hle ↦ by
    have hm : b 0 ∈ (remark612Subalg33 K).toSubmodule := hle (by
      change _ ∈ (remark612Subalg21 K).toSubmodule
      rw [remark612Subalg21_toSubmodule]; exact Submodule.subset_span (Set.mem_insert _ _))
    rw [remark612Subalg33_toSubmodule, Submodule.mem_span_insert] at hm
    rcases hm with ⟨a, y, hy, hay⟩
    rcases Submodule.mem_span_pair.mp hy with ⟨c, d, rfl⟩
    have h0 : (1 : K) = a := by
      simpa [b, ofMatrix_add_apply, ofMatrix_sub_apply, ofMatrix_smul_apply, stdBasis_apply]
        using congrFun hay 0
    have h1 : (0 : K) = -a := by
      simpa [b, ofMatrix_add_apply, ofMatrix_sub_apply, ofMatrix_smul_apply, stdBasis_apply]
        using congrFun hay 1
    exact one_ne_zero (by linear_combination h0 + h1 : (1 : K) = 0)
  have hnot_22_32 : ¬ (remark612Subalg22 K ≤ remark612Subalg32 K) := fun hle ↦ by
    have hm : b 2 + b 3 ∈ (remark612Subalg32 K).toSubmodule := hle (by
      change _ ∈ (remark612Subalg22 K).toSubmodule
      rw [remark612Subalg22_toSubmodule]; exact Submodule.subset_span (Or.inr rfl))
    rw [remark612Subalg32_toSubmodule, Submodule.mem_span_insert] at hm
    rcases hm with ⟨a, y, hy, hay⟩
    rcases Submodule.mem_span_pair.mp hy with ⟨c, d, rfl⟩
    have h2 : (1 : K) = d := by
      simpa [b, ofMatrix_add_apply, ofMatrix_sub_apply, ofMatrix_smul_apply, stdBasis_apply]
        using congrFun hay 2
    have h3 : (1 : K) = -d := by
      simpa [b, ofMatrix_add_apply, ofMatrix_sub_apply, ofMatrix_smul_apply, stdBasis_apply]
        using congrFun hay 3
    exact h2ne (by linear_combination h2 + h3)
  have hnot_23_31 : ¬ (remark612Subalg23 K ≤ remark612Subalg31 K) := fun hle ↦ by
    have hm : b 2 - b 3 ∈ (remark612Subalg31 K).toSubmodule := hle (by
      change _ ∈ (remark612Subalg23 K).toSubmodule
      rw [remark612Subalg23_toSubmodule]; exact Submodule.subset_span (Or.inr rfl))
    rw [remark612Subalg31_toSubmodule, Submodule.mem_span_insert] at hm
    rcases hm with ⟨a, y, hy, hay⟩
    rcases Submodule.mem_span_pair.mp hy with ⟨c, d, rfl⟩
    have h2 : (1 : K) = d := by
      simpa [b, ofMatrix_add_apply, ofMatrix_sub_apply, ofMatrix_smul_apply, stdBasis_apply]
        using congrFun hay 2
    have h3 : (-1 : K) = d := by
      simpa [b, ofMatrix_add_apply, ofMatrix_sub_apply, ofMatrix_smul_apply, stdBasis_apply]
        using congrFun hay 3
    exact h2ne (by linear_combination h2 - h3)
  refine ⟨covBy_of_le_finrank_succ K bot_le
      (by rw [remark612_finrank_bot, remark612_finrank_11]),
    covBy_of_le_finrank_succ K bot_le
      (by rw [remark612_finrank_bot, remark612_finrank_12]),
    covBy_of_le_finrank_succ K h11_21
      (by rw [remark612_finrank_11, remark612_finrank_21]),
    hnot_11_22, hnot_11_23,
    covBy_of_le_finrank_succ K h12_21
      (by rw [remark612_finrank_12, remark612_finrank_21]),
    covBy_of_le_finrank_succ K h12_22
      (by rw [remark612_finrank_12, remark612_finrank_22]),
    covBy_of_le_finrank_succ K h12_23
      (by rw [remark612_finrank_12, remark612_finrank_23]),
    covBy_of_le_finrank_succ K h21_31
      (by rw [remark612_finrank_21, remark612_finrank_31]),
    covBy_of_le_finrank_succ K h21_32
      (by rw [remark612_finrank_21, remark612_finrank_32]),
    hnot_21_33,
    covBy_of_le_finrank_succ K h22_31
      (by rw [remark612_finrank_22, remark612_finrank_31]),
    hnot_22_32,
    covBy_of_le_finrank_succ K h22_33
      (by rw [remark612_finrank_22, remark612_finrank_33]),
    hnot_23_31,
    covBy_of_le_finrank_succ K h23_32
      (by rw [remark612_finrank_23, remark612_finrank_32]),
    covBy_of_le_finrank_succ K h23_33
      (by rw [remark612_finrank_23, remark612_finrank_33]),
    covBy_of_le_finrank_succ K le_top
      (by rw [remark612_finrank_31, remark612_finrank_top]),
    covBy_of_le_finrank_succ K le_top
      (by rw [remark612_finrank_32, remark612_finrank_top]),
    covBy_of_le_finrank_succ K le_top
      (by rw [remark612_finrank_33, remark612_finrank_top])⟩

end Remark612

end Papers.arxiv_2502_05619
end
