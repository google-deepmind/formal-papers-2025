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


public import Papers.arxiv_2502_05619.NilpotentDistributive

import PaperLib.Algebra.EvolutionAlgebra.Structure
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Modularity and Distributivity Boundary in Nilpotent Evolution Algebras

Formalization of the second half of Section 5 (`\label{nilpotentcase}`, lines 455–689) of Ladra,
Páez-Guillán, and Pérez-Rodríguez, *On the subalgebra lattice of solvable evolution algebras*
(`arXiv:2502.05619`):

- **Example 5.3**: `example53Matrix` and modularity/distributivity analysis.
- **Proposition 5.4**:
  `mul_self_eq_zero_mem_annihilator_of_isModularLattice`.
- **Example 5.5 (L502–507)** & **Example 5.6**: modularity vs upper
  semimodularity and base-field dependence (`ℂ` vs `ℝ`).
- **Corollary 5.7**:
  `isModularLattice_iff_isDistributiveLattice_of_finrank_annihilator_eq_one`.
- **Example 5.8 (L631–689)**: `example58Matrix` (`dim ann = 2`, modular but non-distributive).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2502_05619

open EvolutionAlgebra NonAssocAlgebra

private theorem isSolvable_of_isNilpotent {R A : Type*} [CommSemiring R]
    [NonUnitalNonAssocSemiring A] [Module R A] (h : IsNilpotent R A) : IsSolvable R A := by
  have hle : ∀ k : ℕ, derivedSeries R A k ≤ lowerPower R A (2 ^ k) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [derivedSeries_succ, mulSubmodule_le_iff]
      intro x hx y hy
      rw [show 2 ^ (k + 1) = 2 ^ k + 2 ^ k by ring]
      exact mul_mem_lowerPower Nat.one_le_two_pow Nat.one_le_two_pow (ih hx) (ih hy)
  rcases h with ⟨m, hm, hbot⟩
  have hm2 : m ≤ 2 ^ m := Nat.le_of_lt (Nat.lt_pow_self (by decide : 1 < 2))
  exact ⟨m, le_bot_iff.mp (hbot ▸ le_trans (hle m) (lowerPower_antitone R A hm hm2))⟩

/-! ### 3. Example 5.3 -/

section Example53

/-- Structure matrix of **Example 5.3**: `e₁² = -e₂² = e₁ + e₂`, `e₃² = e₂`. -/
def example53Matrix (K : Type*) [CommRing K] : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j : Fin 3 ↦
    match i.val, j.val with
    | 0, 0 => 1 | 0, 1 => 1 | 0, 2 => 0
    | 1, 0 => -1 | 1, 1 => -1 | 1, 2 => 0
    | 2, 0 => 0 | 2, 1 => 1 | 2, 2 => 0
    | _, _ => 0

private theorem example53_mul_apply {K : Type*} [CommRing K]
    (x y : OfMatrix (example53Matrix K)) :
    (x * y) 0 = x 0 * y 0 - x 1 * y 1 ∧
    (x * y) 1 = x 0 * y 0 - x 1 * y 1 + x 2 * y 2 ∧
    (x * y) 2 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [ofMatrix_mul_apply, Fin.sum_univ_three]; simp [example53Matrix]; ring
  · rw [ofMatrix_mul_apply, Fin.sum_univ_three]; simp [example53Matrix]; ring
  · rw [ofMatrix_mul_apply, Fin.sum_univ_three]; simp [example53Matrix]

private theorem linearIndependent_example53_e01 {K : Type*} [Field K] :
    LinearIndependent K
      ![stdBasis (example53Matrix K) 0, stdBasis (example53Matrix K) 1] := by
  let e := stdBasis (example53Matrix K)
  rw [Fintype.linearIndependent_iff]; intro g hg
  have hc0 : g 0 = 0 := by
    simpa [Fin.sum_univ_two, ofMatrix_add_apply, ofMatrix_smul_apply, e, Fin.reduceEq,
      ofMatrix_zero_apply] using congrFun hg 0
  have hc1 : g 1 = 0 := by
    simpa [Fin.sum_univ_two, ofMatrix_add_apply, ofMatrix_smul_apply, e, Fin.reduceEq,
      ofMatrix_zero_apply] using congrFun hg 1
  intro i; fin_cases i <;> assumption

private theorem example53_isSolvable {K : Type*} [Field K] :
    IsSolvable K (OfMatrix (example53Matrix K)) := by
  refine ⟨3, le_bot_iff.mp ?_⟩
  let e := stdBasis (example53Matrix K)
  have h1 : derivedSeries K (OfMatrix (example53Matrix K)) 1 ≤ Submodule.span K {e 0, e 1} := by
    rw [derivedSeries_succ, derivedSeries_zero, mulSubmodule_le_iff]; intro x _ y _
    obtain ⟨_, _, h2⟩ := example53_mul_apply x y
    rw [Submodule.mem_span_pair]; refine ⟨(x * y) 0, (x * y) 1, ?_⟩
    apply ofMatrix_ext3
    · simp [e, ofMatrix_add_apply, ofMatrix_smul_apply]
    · simp [e, ofMatrix_add_apply, ofMatrix_smul_apply]
    · simp [e, ofMatrix_add_apply, ofMatrix_smul_apply, Fin.reduceEq, h2]
  have h2 : derivedSeries K (OfMatrix (example53Matrix K)) 2 ≤ Submodule.span K {e 0 + e 1} := by
    rw [derivedSeries_succ]
    refine le_trans (mulSubmodule_mono h1 h1) (mulSubmodule_le_iff.mpr fun x hx y hy ↦ ?_)
    rw [Submodule.mem_span_pair] at hx hy
    rcases hx with ⟨a₁, b₁, rfl⟩; rcases hy with ⟨a₂, b₂, rfl⟩
    obtain ⟨p0, p1, p2⟩ := example53_mul_apply (a₁ • e 0 + b₁ • e 1) (a₂ • e 0 + b₂ • e 1)
    simp only [ofMatrix_add_apply, ofMatrix_smul_apply, e, stdBasis_apply, Fin.reduceEq,
      ↓reduceIte, mul_one, mul_zero, add_zero, zero_add] at p0 p1 p2
    rw [Submodule.mem_span_singleton]; refine ⟨a₁ * a₂ - b₁ * b₂, ?_⟩
    apply ofMatrix_ext3
    · simp [e, ofMatrix_add_apply, ofMatrix_smul_apply, p0]
    · simp [e, ofMatrix_add_apply, ofMatrix_smul_apply, p1]
    · simp [e, ofMatrix_add_apply, ofMatrix_smul_apply, Fin.reduceEq, p2]
  rw [derivedSeries_succ]
  refine le_trans (mulSubmodule_mono h2 h2) (mulSubmodule_le_iff.mpr fun x hx y hy ↦ ?_)
  rcases Submodule.mem_span_singleton.mp hx with ⟨a, rfl⟩
  rcases Submodule.mem_span_singleton.mp hy with ⟨c, rfl⟩
  rw [Submodule.mem_bot, smul_mul_assoc, mul_smul_comm]
  obtain ⟨p0, p1, p2⟩ := example53_mul_apply (e 0 + e 1) (e 0 + e 1)
  simp only [ofMatrix_add_apply, e, stdBasis_apply, Fin.reduceEq, ↓reduceIte,
    add_zero, zero_add] at p0 p1 p2
  have h0 : (e 0 + e 1) * (e 0 + e 1) = 0 := ofMatrix_ext3
    (by rw [p0, ofMatrix_zero_apply]; ring)
    (by rw [p1, ofMatrix_zero_apply]; ring)
    (by rw [p2]; rfl)
  rw [h0, smul_zero, smul_zero]

/-- **Example 5.3, part 1**: over any field `K`,
`OfMatrix (example53Matrix K)` has maximum index of solvability (`4`). -/
theorem hasMaxSolvabilityIndex_example53Matrix {K : Type*} [Field K] :
    HasMaxSolvabilityIndex K (OfMatrix (example53Matrix K)) := by
  have : FiniteDimensional K (OfMatrix (example53Matrix K)) :=
    Module.Finite.equiv (ofMatrixEquiv _).symm
  rw [hasMaxSolvabilityIndex_iff_finrank_squareSubmodule (isEvolutionAlgebra_ofMatrix _)
    example53_isSolvable (by rw [finrank_ofMatrix, Fintype.card_fin]; decide),
    finrank_ofMatrix, Fintype.card_fin]
  let e := stdBasis (example53Matrix K)
  have hsq : squareSubmodule K (OfMatrix (example53Matrix K)) = Submodule.span K {e 0, e 1} := by
    refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
    · rw [squareSubmodule_def, mulSubmodule_le_iff]; intro x _ y _
      obtain ⟨_, _, h2⟩ := example53_mul_apply x y
      rw [Submodule.mem_span_pair]; refine ⟨(x * y) 0, (x * y) 1, ?_⟩
      apply ofMatrix_ext3
      · simp [e, ofMatrix_add_apply, ofMatrix_smul_apply]
      · simp [e, ofMatrix_add_apply, ofMatrix_smul_apply]
      · simp [e, ofMatrix_add_apply, ofMatrix_smul_apply, Fin.reduceEq, h2]
    · rintro _ (rfl | rfl)
      · have he1 : e 1 ∈ squareSubmodule K (OfMatrix (example53Matrix K)) := by
          have h22 : e 2 * e 2 = e 1 := by
            apply ofMatrix_ext3 <;>
              (dsimp only [e]; rw [stdBasis_mul_self]; simp [Fin.reduceEq]; simp [example53Matrix])
          exact h22 ▸ mul_mem_squareSubmodule (R := K) (e 2) (e 2)
        have h00 : e 0 * e 0 = e 0 + e 1 := by
          apply ofMatrix_ext3 <;>
            (dsimp only [e]; rw [stdBasis_mul_self]
             simp [ofMatrix_add_apply, Fin.reduceEq]
             simp [example53Matrix])
        have : e 0 = e 0 * e 0 - e 1 := by rw [h00]; abel
        rw [this]; exact (squareSubmodule K (OfMatrix (example53Matrix K))).sub_mem
          (mul_mem_squareSubmodule (R := K) (e 0) (e 0)) he1
      · have h22 : e 2 * e 2 = e 1 := by
          apply ofMatrix_ext3 <;>
            (dsimp only [e]; rw [stdBasis_mul_self]; simp [Fin.reduceEq]; simp [example53Matrix])
        exact h22 ▸ mul_mem_squareSubmodule (R := K) (e 2) (e 2)
  have hli : LinearIndependent K ![e 0, e 1] := linearIndependent_example53_e01
  have hdim2 : Module.finrank K ↥(Submodule.span K {e 0, e 1}) = 2 := by
    have hrng : Set.range ![e 0, e 1] = {e 0, e 1} := by ext x; simp [or_comm]
    have h := finrank_span_eq_card hli
    rwa [hrng, Fintype.card_fin] at h
  rw [hsq, hdim2]

/-- **Example 5.3, part 2**: `OfMatrix (example53Matrix K)` is supersolvable
over any field `K` (`0 ⊂ span{e₁ + e₂} ⊂ span{e₁, e₂} ⊂ E`). -/
theorem isSupersolvable_example53Matrix {K : Type*} [Field K] :
    IsSupersolvable K (OfMatrix (example53Matrix K)) := by
  have : FiniteDimensional K (OfMatrix (example53Matrix K)) :=
    Module.Finite.equiv (ofMatrixEquiv _).symm
  let e := stdBasis (example53Matrix K)
  let I : Fin 4 → Submodule K (OfMatrix (example53Matrix K)) :=
    ![⊥, Submodule.span K {e 0 + e 1}, Submodule.span K {e 0, e 1}, ⊤]
  have hli01 : LinearIndependent K ![e 0, e 1] := linearIndependent_example53_e01
  have hdim1 : Module.finrank K ↥(Submodule.span K {e 0 + e 1}) = 1 :=
    finrank_span_singleton fun h0 ↦ by
      have hc0 := congrFun h0 0
      simp [e, ofMatrix_add_apply, ofMatrix_zero_apply] at hc0
  have hdim2 : Module.finrank K ↥(Submodule.span K {e 0, e 1}) = 2 := by
    have hrng : Set.range ![e 0, e 1] = {e 0, e 1} := by ext x; simp [or_comm]
    have h := finrank_span_eq_card hli01
    rwa [hrng, Fintype.card_fin] at h
  refine ⟨3, I, rfl, rfl, fun k ↦ ?_, fun k ↦ ?_⟩
  · fin_cases k <;> dsimp [I]
    · refine ⟨lt_of_le_of_ne bot_le fun hbot ↦ ?_, ?_⟩
      · have h0 : e 0 + e 1 ∈ (⊥ : Submodule K (OfMatrix (example53Matrix K))) :=
          hbot ▸ Submodule.mem_span_singleton_self _
        have h0' : e 0 + e 1 = (0 : OfMatrix (example53Matrix K)) := (Submodule.mem_bot K).mp h0
        have hc0 := congrFun h0' 0
        simp [e, ofMatrix_add_apply, ofMatrix_zero_apply] at hc0
      · change Module.finrank K ↥(Submodule.span K {e 0 + e 1}) =
          Module.finrank K ↥(⊥ : Submodule K (OfMatrix (example53Matrix K))) + 1
        rw [hdim1, finrank_bot]
    · have hle : Submodule.span K {e 0 + e 1} ≤ Submodule.span K {e 0, e 1} :=
        Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
          (Submodule.mem_span_pair.mpr ⟨1, 1, by simp⟩))
      refine ⟨lt_of_le_of_ne hle fun heq ↦ ?_, ?_⟩
      · have h := congrArg (fun S : Submodule K _ ↦ Module.finrank K ↥S) heq
        rw [hdim1, hdim2] at h; omega
      · change Module.finrank K ↥(Submodule.span K {e 0, e 1}) =
          Module.finrank K ↥(Submodule.span K {e 0 + e 1}) + 1
        rw [hdim1, hdim2]
    · refine ⟨lt_of_le_of_ne le_top fun htop ↦ ?_, ?_⟩
      · have h := congrArg (fun S : Submodule K _ ↦ Module.finrank K ↥S) htop
        rw [hdim2, finrank_top, finrank_ofMatrix, Fintype.card_fin] at h; omega
      · change Module.finrank K ↥(⊤ : Submodule K (OfMatrix (example53Matrix K))) =
          Module.finrank K ↥(Submodule.span K {e 0, e 1}) + 1
        rw [hdim2, finrank_top, finrank_ofMatrix, Fintype.card_fin]
  · fin_cases k <;> dsimp [I]
    · exact isTwoSidedIdealSubmodule_bot K
    · refine ⟨fun a x hx ↦ ?_, fun x hx a ↦ ?_⟩
      · rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
        rw [mul_smul_comm, Submodule.mem_span_singleton]
        obtain ⟨p0, p1, p2⟩ := example53_mul_apply a (e 0 + e 1)
        simp only [ofMatrix_add_apply, e, stdBasis_apply, Fin.reduceEq, ↓reduceIte,
          add_zero, zero_add] at p0 p1 p2
        refine ⟨c * (a 0 - a 1), ofMatrix_ext3 ?_ ?_ ?_⟩
        · simp [e, ofMatrix_add_apply, ofMatrix_smul_apply, p0]
        · simp [e, ofMatrix_add_apply, ofMatrix_smul_apply, p1]
        · simp [e, ofMatrix_add_apply, ofMatrix_smul_apply, Fin.reduceEq, p2]
      · rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
        rw [smul_mul_assoc, Submodule.mem_span_singleton]
        obtain ⟨p0, p1, p2⟩ := example53_mul_apply (e 0 + e 1) a
        simp only [ofMatrix_add_apply, e, stdBasis_apply, Fin.reduceEq, ↓reduceIte,
          add_zero, zero_add] at p0 p1 p2
        refine ⟨c * (a 0 - a 1), ofMatrix_ext3 ?_ ?_ ?_⟩
        · simp [e, ofMatrix_add_apply, ofMatrix_smul_apply, p0]
        · simp [e, ofMatrix_add_apply, ofMatrix_smul_apply, p1]
        · simp [e, ofMatrix_add_apply, ofMatrix_smul_apply, Fin.reduceEq, p2]
    · refine ⟨fun a x _ ↦ ?_, fun x _ a ↦ ?_⟩
      · obtain ⟨_, _, h2⟩ := example53_mul_apply a x
        rw [Submodule.mem_span_pair]; refine ⟨(a * x) 0, (a * x) 1, ?_⟩
        apply ofMatrix_ext3
        · simp [e, ofMatrix_add_apply, ofMatrix_smul_apply]
        · simp [e, ofMatrix_add_apply, ofMatrix_smul_apply]
        · simp [e, ofMatrix_add_apply, ofMatrix_smul_apply, Fin.reduceEq, h2]
      · obtain ⟨_, _, h2⟩ := example53_mul_apply x a
        rw [Submodule.mem_span_pair]; refine ⟨(x * a) 0, (x * a) 1, ?_⟩
        apply ofMatrix_ext3
        · simp [e, ofMatrix_add_apply, ofMatrix_smul_apply]
        · simp [e, ofMatrix_add_apply, ofMatrix_smul_apply]
        · simp [e, ofMatrix_add_apply, ofMatrix_smul_apply, Fin.reduceEq, h2]
    · exact isTwoSidedIdealSubmodule_top K

/-- **Example 5.3, part 3**: classification of all one-dimensional subalgebras of
`OfMatrix (example53Matrix K)` over any field `K`. -/
theorem finrank_one_subalgebra_example53Matrix_iff {K : Type*} [Field K]
    (U : NonUnitalSubalgebra K (OfMatrix (example53Matrix K))) :
    Module.finrank K ↥U = 1 ↔
      let e := stdBasis (example53Matrix K)
      U.toSubmodule = Submodule.span K {e 0 + e 1} ∨
      U.toSubmodule = Submodule.span K {e 0 - e 1} := by
  dsimp only
  let e := stdBasis (example53Matrix K)
  constructor
  · intro hdim1
    have : FiniteDimensional K (OfMatrix (example53Matrix K)) :=
      Module.Finite.equiv (ofMatrixEquiv _).symm
    have : FiniteDimensional K ↥U :=
      FiniteDimensional.of_injective U.toSubmodule.subtype Subtype.val_injective
    have : Nontrivial ↥U := Module.finrank_pos_iff.mp (by omega : 0 < Module.finrank K ↥U)
    obtain ⟨⟨u, huU⟩, hu_ne⟩ := exists_ne (0 : ↥U)
    have hu0 : u ≠ 0 := fun h ↦ hu_ne (Subtype.ext h)
    have hdim1' : Module.finrank K ↥U.toSubmodule = 1 := hdim1
    have hspan_u : U.toSubmodule = Submodule.span K {u} :=
      (Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr huU))
        (by rw [finrank_span_singleton hu0]; exact hdim1'.symm)).symm
    have huu : u * u ∈ U.toSubmodule := U.mul_mem huU huU
    rw [hspan_u] at huu
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp huu
    obtain ⟨m0, m1, m2⟩ := example53_mul_apply u u
    have hc0 : c * u 0 = u 0 * u 0 - u 1 * u 1 := by
      simpa [ofMatrix_smul_apply, m0] using congrFun hc 0
    have hc1 : c * u 1 = u 0 * u 0 - u 1 * u 1 + u 2 * u 2 := by
      simpa [ofMatrix_smul_apply, m1] using congrFun hc 1
    have hc2 : c * u 2 = 0 := by
      simpa [ofMatrix_smul_apply, m2] using congrFun hc 2
    by_cases hc_zero : c = 0
    · rw [hc_zero, zero_mul] at hc0 hc1
      have hz2 : u 2 = 0 := by
        have h : u 2 * u 2 = 0 := by linear_combination hc0 - hc1
        exact mul_self_eq_zero.mp h
      have hxy : (u 0 - u 1) * (u 0 + u 1) = 0 := by linear_combination -hc0
      have hu0_ne : u 0 ≠ 0 := by
        intro hz0
        rw [hz0, zero_sub, zero_add] at hxy
        have hz1 : u 1 = 0 := mul_self_eq_zero.mp (by linear_combination -hxy)
        exact hu0 (ofMatrix_ext3 hz0 hz1 hz2)
      have mk_span (v : OfMatrix (example53Matrix K)) (hv : u = u 0 • v) :
          U.toSubmodule = Submodule.span K {v} := by
        rw [hspan_u, hv]
        refine le_antisymm (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
          (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v))))
          (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
        simpa [inv_smul_smul₀ hu0_ne] using
          (Submodule.span K {u 0 • v}).smul_mem (u 0)⁻¹ (Submodule.mem_span_singleton_self _)
      rcases mul_eq_zero.mp hxy with hm | hp
      · left; exact mk_span (e 0 + e 1) (ofMatrix_ext3
          (by simp [e, ofMatrix_add_apply, ofMatrix_smul_apply])
          (by simp [e, ofMatrix_add_apply, ofMatrix_smul_apply]
              linear_combination -hm)
          (by simp [e, ofMatrix_add_apply, ofMatrix_smul_apply, Fin.reduceEq, hz2]))
      · right; exact mk_span (e 0 - e 1) (ofMatrix_ext3
          (by simp [e, ofMatrix_sub_apply, ofMatrix_smul_apply])
          (by simp [e, ofMatrix_sub_apply, ofMatrix_smul_apply]
              linear_combination hp)
          (by simp [e, ofMatrix_sub_apply, ofMatrix_smul_apply, Fin.reduceEq, hz2]))
    · exfalso
      have hz2 : u 2 = 0 := (mul_eq_zero.mp hc2).resolve_left hc_zero
      rw [hz2, mul_zero, add_zero] at hc1
      have hu01 : u 0 = u 1 := by
        have h : c * (u 0 - u 1) = 0 := by linear_combination hc0 - hc1
        exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hc_zero)
      rw [← hu01] at hc0
      have hcu0 : c * u 0 = 0 := by linear_combination hc0
      have hz0 : u 0 = 0 := (mul_eq_zero.mp hcu0).resolve_left hc_zero
      exact hu0 (ofMatrix_ext3 hz0 (hu01.symm.trans hz0) hz2)
  · rintro (h1 | h2')
    · have hne : e 0 + e 1 ≠ 0 := fun h ↦ by
        have hc0 := congrFun h 0
        simp [e, ofMatrix_add_apply, ofMatrix_zero_apply] at hc0
      have hdim : Module.finrank K ↥(Submodule.span K {e 0 + e 1}) = 1 := finrank_span_singleton hne
      rw [← h1] at hdim; exact hdim
    · have hne : e 0 - e 1 ≠ 0 := fun h ↦ by
        have hc0 := congrFun h 0
        simp [e, ofMatrix_sub_apply, ofMatrix_zero_apply] at hc0
      have hdim : Module.finrank K ↥(Submodule.span K {e 0 - e 1}) = 1 := finrank_span_singleton hne
      rw [← h2'] at hdim; exact hdim

/-- **Example 5.3, part 4**: characterization of the unique two-dimensional
subalgebra `span {e₁, e₂}` over any field `K` with `ringChar K ≠ 2`. -/
theorem finrank_two_subalgebra_example53Matrix_iff {K : Type*} [Field K] (hchar : ringChar K ≠ 2)
    (U : NonUnitalSubalgebra K (OfMatrix (example53Matrix K))) :
    Module.finrank K ↥U = 2 ↔
      let e := stdBasis (example53Matrix K)
      U.toSubmodule = Submodule.span K {e 0, e 1} := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero_of_ringChar_ne_two hchar
  have : FiniteDimensional K (OfMatrix (example53Matrix K)) :=
    Module.Finite.equiv (ofMatrixEquiv _).symm
  dsimp only
  let e := stdBasis (example53Matrix K)
  let M : Submodule K (OfMatrix (example53Matrix K)) := Submodule.span K {e 0, e 1}
  have hli : LinearIndependent K ![e 0, e 1] := linearIndependent_example53_e01
  have hM_dim : Module.finrank K ↥M = 2 := by
    have hrng : Set.range ![e 0, e 1] = {e 0, e 1} := by ext x; simp [or_comm]
    have h := finrank_span_eq_card hli
    change Module.finrank K ↥(Submodule.span K {e 0, e 1}) = 2
    rwa [hrng, Fintype.card_fin] at h
  constructor
  · intro hdim2
    have hU_dim : Module.finrank K ↥U.toSubmodule = 2 := hdim2
    by_contra hne
    have hnot_le : ¬ (M ≤ U.toSubmodule) := fun hle ↦
      hne (Submodule.eq_of_le_of_finrank_eq hle (by rw [hM_dim, hU_dim])).symm
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq U.toSubmodule M
    have hsup_le : Module.finrank K ↥(U.toSubmodule ⊔ M) ≤ 3 := by
      have := Submodule.finrank_le (U.toSubmodule ⊔ M)
      rwa [finrank_ofMatrix, Fintype.card_fin] at this
    have hinf_lt : Module.finrank K ↥(U.toSubmodule ⊓ M) < 2 := by
      by_contra hge
      exact hnot_le ((Submodule.eq_of_le_of_finrank_eq (inf_le_right : U.toSubmodule ⊓ M ≤ M)
        (by have := Submodule.finrank_mono (inf_le_right : U.toSubmodule ⊓ M ≤ M); omega)) ▸
        inf_le_left)
    have hinf_dim : Module.finrank K ↥(U.toSubmodule ⊓ M) = 1 := by omega
    let W : NonUnitalSubalgebra K (OfMatrix (example53Matrix K)) :=
      (U.toSubmodule ⊓ M).toNonUnitalSubalgebra fun {x y} hx hy ↦
        ⟨U.mul_mem hx.1 hy.1, by
          obtain ⟨_, _, h2'⟩ := example53_mul_apply x y
          change x * y ∈ Submodule.span K {e 0, e 1}
          rw [Submodule.mem_span_pair]; refine ⟨(x * y) 0, (x * y) 1, ?_⟩
          apply ofMatrix_ext3
          · simp [e, ofMatrix_add_apply, ofMatrix_smul_apply]
          · simp [e, ofMatrix_add_apply, ofMatrix_smul_apply]
          · simp [e, ofMatrix_add_apply, ofMatrix_smul_apply, Fin.reduceEq, h2']⟩
    obtain ⟨v, hvU, hv_not_M⟩ : ∃ v ∈ U, v ∉ M := by
      by_contra hall; push Not at hall
      exact hne (Submodule.eq_of_le_of_finrank_eq hall (by rw [hU_dim, hM_dim]))
    have hv2_ne : v 2 ≠ 0 := fun hz2 ↦ hv_not_M (Submodule.mem_span_pair.mpr ⟨v 0, v 1,
      ofMatrix_ext3
        (by simp [e, ofMatrix_add_apply, ofMatrix_smul_apply])
        (by simp [e, ofMatrix_add_apply, ofMatrix_smul_apply])
        (by simp [e, ofMatrix_add_apply, ofMatrix_smul_apply, Fin.reduceEq, hz2])⟩)
    rcases (finrank_one_subalgebra_example53Matrix_iff W).mp hinf_dim with hW_plus | hW_minus
    · have hvv_in_W : v * v ∈ W := ⟨U.mul_mem hvU hvU, by
        obtain ⟨_, _, h2'⟩ := example53_mul_apply v v
        change v * v ∈ Submodule.span K {e 0, e 1}
        rw [Submodule.mem_span_pair]; refine ⟨(v * v) 0, (v * v) 1, ?_⟩
        apply ofMatrix_ext3
        · simp [e, ofMatrix_add_apply, ofMatrix_smul_apply]
        · simp [e, ofMatrix_add_apply, ofMatrix_smul_apply]
        · simp [e, ofMatrix_add_apply, ofMatrix_smul_apply, Fin.reduceEq, h2']⟩
      rw [show (v * v ∈ W) ↔ v * v ∈ W.toSubmodule from Iff.rfl,
        hW_plus, Submodule.mem_span_singleton] at hvv_in_W
      rcases hvv_in_W with ⟨μ, hμ⟩
      obtain ⟨q0, q1, _⟩ := example53_mul_apply v v
      have hc0 : μ = (v * v) 0 := by
        simpa [ofMatrix_smul_apply, ofMatrix_add_apply, e] using congrFun hμ 0
      have hc1 : μ = (v * v) 1 := by
        simpa [ofMatrix_smul_apply, ofMatrix_add_apply, e] using congrFun hμ 1
      rw [q0] at hc0; rw [q1] at hc1
      have hv2_sq : v 2 * v 2 = 0 := by linear_combination hc1.symm - hc0.symm
      exact hv2_ne (mul_self_eq_zero.mp hv2_sq)
    · have hm_mem : e 0 - e 1 ∈ U :=
        (show e 0 - e 1 ∈ W from by
          change e 0 - e 1 ∈ W.toSubmodule
          rw [hW_minus]; exact Submodule.mem_span_singleton_self _).1
      have hvm : v * (e 0 - e 1) ∈ U := U.mul_mem hvU hm_mem
      have hvm_eq : v * (e 0 - e 1) = (v 0 + v 1) • (e 0 + e 1) := by
        obtain ⟨p0, p1, p2⟩ := example53_mul_apply v (e 0 - e 1)
        apply ofMatrix_ext3
        · rw [p0]; simp [e, ofMatrix_add_apply, ofMatrix_sub_apply, ofMatrix_smul_apply]
        · rw [p1]; simp [e, ofMatrix_add_apply, ofMatrix_sub_apply, ofMatrix_smul_apply]
        · rw [p2]; simp [e, ofMatrix_add_apply, ofMatrix_smul_apply, Fin.reduceEq]
      by_cases hv01 : v 0 + v 1 = 0
      · have hvv_in_W : v * v ∈ W := ⟨U.mul_mem hvU hvU, by
          obtain ⟨_, _, h2'⟩ := example53_mul_apply v v
          change v * v ∈ Submodule.span K {e 0, e 1}
          rw [Submodule.mem_span_pair]; refine ⟨(v * v) 0, (v * v) 1, ?_⟩
          apply ofMatrix_ext3
          · simp [e, ofMatrix_add_apply, ofMatrix_smul_apply]
          · simp [e, ofMatrix_add_apply, ofMatrix_smul_apply]
          · simp [e, ofMatrix_add_apply, ofMatrix_smul_apply, Fin.reduceEq, h2']⟩
        rw [show (v * v ∈ W) ↔ v * v ∈ W.toSubmodule from Iff.rfl,
          hW_minus, Submodule.mem_span_singleton] at hvv_in_W
        rcases hvv_in_W with ⟨μ, hμ⟩
        obtain ⟨q0, q1, _⟩ := example53_mul_apply v v
        have hc0 : μ = (v * v) 0 := by
          simpa [ofMatrix_smul_apply, ofMatrix_sub_apply, e] using congrFun hμ 0
        have hc1 : -μ = (v * v) 1 := by
          simpa [ofMatrix_smul_apply, ofMatrix_sub_apply, e] using congrFun hμ 1
        rw [q0] at hc0; rw [q1] at hc1
        have hv2_sq : v 2 * v 2 = 0 := by
          linear_combination hc1.symm + hc0.symm - 2 * ((v 0 - v 1) * hv01)
        exact hv2_ne (mul_self_eq_zero.mp hv2_sq)
      · rw [hvm_eq] at hvm
        have hp_mem : e 0 + e 1 ∈ U := by
          simpa [inv_smul_smul₀ hv01] using U.smul_mem (v 0 + v 1)⁻¹ hvm
        have he0_mem : e 0 ∈ U := by
          have hsum : (e 0 + e 1) + (e 0 - e 1) = (2 : K) • e 0 := by
            apply ofMatrix_ext3
            · simp [e, ofMatrix_add_apply, ofMatrix_sub_apply, ofMatrix_smul_apply]; ring
            · simp [e, ofMatrix_add_apply, ofMatrix_sub_apply, ofMatrix_smul_apply]
            · simp [e, ofMatrix_add_apply, ofMatrix_sub_apply, ofMatrix_smul_apply, Fin.reduceEq]
          have hm := U.add_mem hp_mem hm_mem
          rw [hsum] at hm
          simpa [inv_smul_smul₀ h2] using U.smul_mem (2 : K)⁻¹ hm
        have he1_mem : e 1 ∈ U := by
          have : e 1 = (e 0 + e 1) - e 0 := by abel
          rw [this]; exact U.sub_mem hp_mem he0_mem
        have hM_le : M ≤ U.toSubmodule := Submodule.span_le.mpr (by
          rintro _ (rfl | rfl)
          · exact he0_mem
          · exact he1_mem)
        exact hnot_le hM_le
  · intro hU; rw [← hM_dim]
    exact LinearEquiv.finrank_eq (LinearEquiv.ofEq U.toSubmodule M hU)

/-- **Example 5.3, part 5**: over any field `K` with `ringChar K ≠ 2`, the
subalgebra lattice of `OfMatrix (example53Matrix K)` is distributive. -/
theorem isDistributiveLattice_example53Matrix {K : Type*} [Field K] (hchar : ringChar K ≠ 2) :
    IsDistribLattice (NonUnitalSubalgebra K (OfMatrix (example53Matrix K))) := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero_of_ringChar_ne_two hchar
  have : FiniteDimensional K (OfMatrix (example53Matrix K)) :=
    Module.Finite.equiv (ofMatrixEquiv _).symm
  let e := stdBasis (example53Matrix K)
  have hsq1 : (e 0 + e 1) * (e 0 + e 1) = 0 := ofMatrix_ext3
    (by rw [(example53_mul_apply _ _).1]
        simp [e, ofMatrix_add_apply, ofMatrix_zero_apply])
    (by rw [(example53_mul_apply _ _).2.1]
        simp [e, ofMatrix_add_apply, ofMatrix_zero_apply])
    (by rw [(example53_mul_apply _ _).2.2, ofMatrix_zero_apply])
  have hsq2 : (e 0 - e 1) * (e 0 - e 1) = 0 := ofMatrix_ext3
    (by rw [(example53_mul_apply _ _).1]
        simp [e, ofMatrix_sub_apply, ofMatrix_zero_apply])
    (by rw [(example53_mul_apply _ _).2.1]
        simp [e, ofMatrix_sub_apply, ofMatrix_zero_apply])
    (by rw [(example53_mul_apply _ _).2.2, ofMatrix_zero_apply])
  let U₁ := spanSingletonSubalg (K := K) hsq1
  let U₂ := spanSingletonSubalg (K := K) hsq2
  let M : NonUnitalSubalgebra K (OfMatrix (example53Matrix K)) :=
    (Submodule.span K {e 0, e 1}).toNonUnitalSubalgebra fun {x y} _ _ ↦ by
      obtain ⟨_, _, h2'⟩ := example53_mul_apply x y
      rw [Submodule.mem_span_pair]; refine ⟨(x * y) 0, (x * y) 1, ?_⟩
      apply ofMatrix_ext3
      · simp [e, ofMatrix_add_apply, ofMatrix_smul_apply]
      · simp [e, ofMatrix_add_apply, ofMatrix_smul_apply]
      · simp [e, ofMatrix_add_apply, ofMatrix_smul_apply, Fin.reduceEq, h2']
  have hU₁_M : U₁ ≤ M := fun x hx ↦ by
    change x ∈ (spanSingletonSubalg (K := K) hsq1).toSubmodule at hx
    rw [toSubmodule_spanSingletonSubalg] at hx
    exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
      (Submodule.mem_span_pair.mpr ⟨1, 1, by simp⟩)) hx
  have hU₂_M : U₂ ≤ M := fun x hx ↦ by
    change x ∈ (spanSingletonSubalg (K := K) hsq2).toSubmodule at hx
    rw [toSubmodule_spanSingletonSubalg] at hx
    exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
      (Submodule.mem_span_pair.mpr ⟨1, -1, by simp [sub_eq_add_neg]⟩)) hx
  have hU₁₂_sup : U₁ ⊔ U₂ = M := by
    refine le_antisymm (sup_le hU₁_M hU₂_M) (Submodule.span_le.mpr ?_)
    have h1 : e 0 + e 1 ∈ U₁ ⊔ U₂ :=
      NonUnitalAlgebra.mem_sup_left (by
        change e 0 + e 1 ∈ (spanSingletonSubalg (K := K) hsq1).toSubmodule
        rw [toSubmodule_spanSingletonSubalg]; exact Submodule.mem_span_singleton_self _)
    have h2' : e 0 - e 1 ∈ U₁ ⊔ U₂ :=
      NonUnitalAlgebra.mem_sup_right (by
        change e 0 - e 1 ∈ (spanSingletonSubalg (K := K) hsq2).toSubmodule
        rw [toSubmodule_spanSingletonSubalg]; exact Submodule.mem_span_singleton_self _)
    have he0 : e 0 ∈ U₁ ⊔ U₂ := by
      have hsum : (e 0 + e 1) + (e 0 - e 1) = (2 : K) • e 0 := by
        apply ofMatrix_ext3
        · simp [e, ofMatrix_add_apply, ofMatrix_sub_apply, ofMatrix_smul_apply]; ring
        · simp [e, ofMatrix_add_apply, ofMatrix_sub_apply, ofMatrix_smul_apply]
        · simp [e, ofMatrix_add_apply, ofMatrix_sub_apply, ofMatrix_smul_apply, Fin.reduceEq]
      have hm := (U₁ ⊔ U₂).add_mem h1 h2'
      rw [hsum] at hm
      simpa [inv_smul_smul₀ h2] using (U₁ ⊔ U₂).smul_mem (2 : K)⁻¹ hm
    rintro _ (rfl | rfl)
    · exact he0
    · have : e 1 = (e 0 + e 1) - e 0 := by abel
      rw [this]; exact (U₁ ⊔ U₂).sub_mem h1 he0
  have hU₁₂_inf : U₁ ⊓ U₂ = ⊥ := by
    refine eq_bot_iff.mpr fun x ⟨hx1, hx2⟩ ↦ NonUnitalAlgebra.mem_bot.mpr ?_
    change x ∈ (spanSingletonSubalg (K := K) hsq1).toSubmodule at hx1
    change x ∈ (spanSingletonSubalg (K := K) hsq2).toSubmodule at hx2
    rw [toSubmodule_spanSingletonSubalg] at hx1 hx2
    rcases Submodule.mem_span_singleton.mp hx1 with ⟨a, ha⟩
    rcases Submodule.mem_span_singleton.mp hx2 with ⟨b, hb⟩
    have hc0 : a = b := by
      simpa [ofMatrix_smul_apply, ofMatrix_add_apply, ofMatrix_sub_apply, e]
        using congrFun (ha.trans hb.symm) 0
    have hc1 : a = -b := by
      simpa [ofMatrix_smul_apply, ofMatrix_add_apply, ofMatrix_sub_apply, e]
        using congrFun (ha.trans hb.symm) 1
    have ha0 : a = 0 := by
      have : 2 * a = 0 := by linear_combination hc0 + hc1
      exact (mul_eq_zero.mp this).resolve_left h2
    rw [← ha, ha0, zero_smul]
  have hclass : ∀ X : NonUnitalSubalgebra K (OfMatrix (example53Matrix K)),
      X = ⊥ ∨ X = U₁ ∨ X = U₂ ∨ X = M ∨ X = ⊤ := by
    intro X
    have hle3 : Module.finrank K ↥X ≤ 3 := by
      have := Submodule.finrank_le X.toSubmodule
      rwa [finrank_ofMatrix, Fintype.card_fin] at this
    rcases (show Module.finrank K ↥X = 0 ∨ Module.finrank K ↥X = 1 ∨
        Module.finrank K ↥X = 2 ∨ Module.finrank K ↥X = 3 by omega) with h0 | h1 | h2' | h3
    · left
      have : FiniteDimensional K ↥X :=
        FiniteDimensional.of_injective X.toSubmodule.subtype Subtype.val_injective
      have : Subsingleton ↥X := (Module.finrank_zero_iff (R := K)).mp h0
      exact le_bot_iff.mp fun x hx ↦
        NonUnitalAlgebra.mem_bot.mpr (congrArg Subtype.val (Subsingleton.elim ⟨x, hx⟩ (0 : ↥X)))
    · rcases (finrank_one_subalgebra_example53Matrix_iff X).mp h1 with hX1 | hX2
      · right; left; exact SetLike.ext fun x ↦ by
          change x ∈ X.toSubmodule ↔ x ∈ U₁.toSubmodule; rw [hX1, toSubmodule_spanSingletonSubalg]
      · right; right; left; exact SetLike.ext fun x ↦ by
          change x ∈ X.toSubmodule ↔ x ∈ U₂.toSubmodule; rw [hX2, toSubmodule_spanSingletonSubalg]
    · right; right; right; left
      have hXM := (finrank_two_subalgebra_example53Matrix_iff hchar X).mp h2'
      exact SetLike.ext fun x ↦ by change x ∈ X.toSubmodule ↔ x ∈ M.toSubmodule; exact hXM ▸ Iff.rfl
    · right; right; right; right
      have htop : X.toSubmodule = ⊤ := Submodule.eq_top_of_finrank_eq
        (by rw [finrank_ofMatrix, Fintype.card_fin]; exact h3)
      exact NonUnitalSubalgebra.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ by
        change x ∈ X.toSubmodule; rw [htop]; trivial⟩
  refine { le_sup_inf := fun U V W ↦ ?_ }
  rcases hclass U with rfl | rfl | rfl | rfl | rfl
  · simp
  · rcases hclass V with rfl | rfl | rfl | rfl | rfl <;>
      rcases hclass W with rfl | rfl | rfl | rfl | rfl <;>
      simp only [sup_idem, inf_idem, sup_bot_eq, sup_top_eq,
        bot_inf_eq, inf_bot_eq, top_inf_eq, inf_top_eq, hU₁₂_sup, hU₁₂_inf,
        inf_comm U₂ U₁, sup_eq_right.mpr hU₁_M,
        inf_eq_left.mpr hU₁_M, inf_eq_right.mpr hU₁_M,
        inf_eq_left.mpr hU₂_M, inf_eq_right.mpr hU₂_M] <;>
      exact le_rfl
  · rcases hclass V with rfl | rfl | rfl | rfl | rfl <;>
      rcases hclass W with rfl | rfl | rfl | rfl | rfl <;>
      simp only [sup_idem, inf_idem, sup_bot_eq, sup_top_eq,
        bot_inf_eq, inf_bot_eq, top_inf_eq, inf_top_eq, hU₁₂_sup, hU₁₂_inf,
        sup_comm U₂ U₁, inf_comm U₂ U₁,
        sup_eq_right.mpr hU₂_M, inf_eq_left.mpr hU₁_M,
        inf_eq_right.mpr hU₁_M, inf_eq_left.mpr hU₂_M, inf_eq_right.mpr hU₂_M] <;>
      exact le_rfl
  · rcases hclass V with rfl | rfl | rfl | rfl | rfl <;>
      rcases hclass W with rfl | rfl | rfl | rfl | rfl <;>
      simp only [sup_idem, inf_idem, sup_bot_eq, sup_top_eq,
        bot_inf_eq, inf_bot_eq, top_inf_eq, inf_top_eq, hU₁₂_inf,
        inf_comm U₂ U₁, sup_eq_left.mpr hU₁_M,
        sup_eq_left.mpr hU₂_M, inf_eq_left.mpr hU₁_M,
        inf_eq_right.mpr hU₁_M, inf_eq_left.mpr hU₂_M, inf_eq_right.mpr hU₂_M] <;>
      exact le_rfl
  · simp

/-- **Example 5.3, part 6**: over any field `K` with `ringChar K ≠ 2`, the
subalgebra lattice of `OfMatrix (example53Matrix K)` is not a chain (`span{e₁ + e₂}` and
`span{e₁ - e₂}` are incomparable). -/
theorem not_subalgebra_total_example53Matrix {K : Type*} [Field K] (hchar : ringChar K ≠ 2) :
    ¬ ∀ U V : NonUnitalSubalgebra K (OfMatrix (example53Matrix K)), U ≤ V ∨ V ≤ U := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero_of_ringChar_ne_two hchar
  let e := stdBasis (example53Matrix K)
  have hsq1 : (e 0 + e 1) * (e 0 + e 1) = 0 := ofMatrix_ext3
    (by rw [(example53_mul_apply _ _).1]
        simp [e, ofMatrix_add_apply, ofMatrix_zero_apply])
    (by rw [(example53_mul_apply _ _).2.1]
        simp [e, ofMatrix_add_apply, ofMatrix_zero_apply])
    (by rw [(example53_mul_apply _ _).2.2, ofMatrix_zero_apply])
  have hsq2 : (e 0 - e 1) * (e 0 - e 1) = 0 := ofMatrix_ext3
    (by rw [(example53_mul_apply _ _).1]
        simp [e, ofMatrix_sub_apply, ofMatrix_zero_apply])
    (by rw [(example53_mul_apply _ _).2.1]
        simp [e, ofMatrix_sub_apply, ofMatrix_zero_apply])
    (by rw [(example53_mul_apply _ _).2.2, ofMatrix_zero_apply])
  intro htot
  rcases htot (spanSingletonSubalg (K := K) hsq1) (spanSingletonSubalg (K := K) hsq2)
      with h12 | h21
  · have hmem : e 0 + e 1 ∈ (spanSingletonSubalg (K := K) hsq2).toSubmodule :=
      h12 (by
        change e 0 + e 1 ∈ (spanSingletonSubalg (K := K) hsq1).toSubmodule
        rw [toSubmodule_spanSingletonSubalg]; exact Submodule.mem_span_singleton_self _)
    rw [toSubmodule_spanSingletonSubalg] at hmem
    rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
    have hc0 : c = 1 := by
      simpa [ofMatrix_smul_apply, ofMatrix_add_apply, ofMatrix_sub_apply, e] using congrFun hc 0
    have hc1 : -c = 1 := by
      simpa [ofMatrix_smul_apply, ofMatrix_add_apply, ofMatrix_sub_apply, e] using congrFun hc 1
    have : (2 : K) = 0 := by linear_combination -hc0 - hc1
    exact h2 this
  · have hmem : e 0 - e 1 ∈ (spanSingletonSubalg (K := K) hsq1).toSubmodule :=
      h21 (by
        change e 0 - e 1 ∈ (spanSingletonSubalg (K := K) hsq2).toSubmodule
        rw [toSubmodule_spanSingletonSubalg]; exact Submodule.mem_span_singleton_self _)
    rw [toSubmodule_spanSingletonSubalg] at hmem
    rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
    have hc0 : c = 1 := by
      simpa [ofMatrix_smul_apply, ofMatrix_add_apply, ofMatrix_sub_apply, e] using congrFun hc 0
    have hc1 : c = -1 := by
      simpa [ofMatrix_smul_apply, ofMatrix_add_apply, ofMatrix_sub_apply, e] using congrFun hc 1
    have : (2 : K) = 0 := by linear_combination hc1 - hc0
    exact h2 this

end Example53

/-! ### 4. Proposition 5.4 -/

section Proposition54

/-- **Proposition 5.4**: if a finite-dimensional nilpotent evolution
algebra `A` over a field `K` of characteristic `≠ 2` has a modular subalgebra lattice, then every
absolute nilpotent element (`u * u = 0`) lies in `annihilator K A`. -/
theorem mul_self_eq_zero_mem_annihilator_of_isModularLattice
    {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] [FiniteDimensional K A]
    (hchar : ringChar K ≠ 2) (hEvo : IsEvolutionAlgebra K A) (hnil : IsNilpotent K A)
    [IsModularLattice (NonUnitalSubalgebra K A)] :
    ∀ u : A, u * u = 0 → u ∈ annihilator K A := by
  classical
  have h2 : (2 : K) ≠ 0 := two_ne_zero_of_ringChar_ne_two hchar
  have hqi : ∀ U : NonUnitalSubalgebra K A, IsQuasiIdeal K U :=
    ((isModularLattice_subalgebra_tfae K A (isSolvable_of_isNilpotent hnil)).out 1 3).mp
      (inferInstance : IsModularLattice (NonUnitalSubalgebra K A))
  set n := Module.finrank K A
  obtain ⟨b, hb, hup⟩ := exists_strictlyUpperTriangular_fin_basis (K := K) (A := A) hEvo hnil
  intro u hu_sq
  by_contra hu_not_ann
  let w : A := ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ b i * b i ≠ 0), b.repr u i • b i
  let u_ann : A := ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ b i * b i = 0), b.repr u i • b i
  have hu_decomp : u = u_ann + w := by
    conv_lhs => rw [← b.sum_repr u]
    rw [add_comm]
    have hpart := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin n ↦ b i * b i ≠ 0) (fun i ↦ b.repr u i • b i)).symm
    simp only [not_ne_iff] at hpart
    exact hpart
  have hu_ann_mem : u_ann ∈ annihilator K A := by
    rw [annihilator_eq_span_basis_mul_self_eq_zero b hb]
    refine Submodule.sum_mem _ fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl, hi⟩)
  have hw_ne : w ≠ 0 := fun hw0 ↦ by
    rw [hu_decomp, hw0, add_zero] at hu_not_ann; exact hu_not_ann hu_ann_mem
  have hw_coord : ∀ i : Fin n,
      b.repr w i = if b i * b i ≠ 0 then b.repr u i else 0 := fun i ↦ by
    dsimp only [w]
    rw [map_sum]
    change Finsupp.applyAddHom i
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ b j * b j ≠ 0), b.repr (b.repr u j • b j)) = _
    rw [map_sum]
    by_cases hi : b i * b i ≠ 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h, Finset.sum_eq_single i]
      · simp [b.repr_self]
      · intro j _ hji; simp [b.repr_self, Ne.symm hji]
      · intro hni; exact (hni (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)).elim
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hji : i ≠ j := fun h ↦ hi (h ▸ hj)
      simp [b.repr_self, hji]
  have hw_sq : w * w = 0 := by
    have h1 : u_ann * u = 0 := (mem_annihilator_iff.mp hu_ann_mem u).1
    have h2' : w * u_ann = 0 := (mem_annihilator_iff.mp hu_ann_mem w).2
    have hwu : w * u = w * u_ann + w * w := by rw [hu_decomp, mul_add]
    have hcalc : u * u = u_ann * u + (w * u_ann + w * w) := by
      calc u * u = (u_ann + w) * u := congrArg (· * u) hu_decomp
        _ = u_ann * u + w * u := add_mul _ _ _
        _ = u_ann * u + (w * u_ann + w * w) := by rw [hwu]
    rw [hu_sq, h1, h2', zero_add, zero_add] at hcalc
    exact hcalc.symm
  have hsupp_ne : (support b w).Nonempty := (support_nonempty_iff (b := b)).mpr hw_ne
  let k : Fin n := (support b w).max' hsupp_ne
  have hk_mem : k ∈ support b w := Finset.max'_mem (support b w) hsupp_ne
  have hα_ne : b.repr w k ≠ 0 := mem_support_iff.mp hk_mem
  have hbk_sq_ne : b k * b k ≠ 0 := by
    have hc := hw_coord k; rw [hc] at hα_ne
    split_ifs at hα_ne with h
    · exact h
    · exact (hα_ne rfl).elim
  have hk_max : ∀ j : Fin n, k < j → b.repr w j = 0 := fun j hj ↦ by
    by_contra hne
    exact not_lt_of_ge (Finset.le_max' (support b w) j (mem_support_iff.mpr hne)) hj
  let α : K := b.repr w k
  let w' : A := w - α • b k
  have hw'_k : b.repr w' k = 0 := by
    simp [w', α, b.repr_self]
  have hw'_gt : ∀ j : Fin n, k < j → b.repr w' j = 0 := fun j hj ↦ by
    simp [w', hk_max j hj, b.repr_self, Finsupp.single_eq_of_ne (ne_of_gt hj)]
  have hw'_bk : w' * b k = 0 := by
    rw [hb.mul_eq_sum_repr]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hik : i = k
    · subst hik; simp [hw'_k]
    · simp [b.repr_self, hik]
  have hbk_w' : b k * w' = 0 := hb.comm w' (b k) ▸ hw'_bk
  have hw'_sq : w' * w' = -(α ^ 2) • (b k * b k) := by
    have hw_eq : w = w' + α • b k := (sub_add_cancel w (α • b k)).symm
    have hcalc : w * w = w' * w' + α ^ 2 • (b k * b k) := by
      calc w * w = (w' + α • b k) * (w' + α • b k) := by rw [hw_eq]
        _ = w' * (w' + α • b k) + (α • b k) * (w' + α • b k) := add_mul _ _ _
        _ = (w' * w' + w' * (α • b k)) + ((α • b k) * w' + (α • b k) * (α • b k)) := by
          rw [mul_add w' w', mul_add (α • b k) w']
        _ = w' * w' + α ^ 2 • (b k * b k) := by
          rw [mul_smul_comm, hw'_bk, smul_zero, add_zero,
            smul_mul_assoc, hbk_w', smul_zero, zero_add,
            smul_mul_assoc, mul_smul_comm, smul_smul, sq]
    rw [hw_sq] at hcalc
    have h0 := eq_neg_of_add_eq_zero_left hcalc.symm
    rwa [← neg_smul] at h0
  let u₁ : A := w' + α • b k
  let u₂ : A := w' - α • b k
  have hu₁_sq : u₁ * u₁ = 0 := by
    have : u₁ = w := sub_add_cancel w (α • b k)
    rwa [this]
  have hu₂_sq : u₂ * u₂ = 0 := by
    calc u₂ * u₂ = (w' - α • b k) * (w' - α • b k) := rfl
      _ = w' * (w' - α • b k) - (α • b k) * (w' - α • b k) := sub_mul _ _ _
      _ = (w' * w' - w' * (α • b k)) - ((α • b k) * w' - (α • b k) * (α • b k)) := by
        rw [mul_sub w' w', mul_sub (α • b k) w']
      _ = w' * w' - 0 - (0 - α ^ 2 • (b k * b k)) := by
        rw [mul_smul_comm, hw'_bk, smul_zero, smul_mul_assoc, hbk_w', smul_zero,
          smul_mul_assoc, mul_smul_comm, smul_smul, sq]
      _ = 0 := by rw [hw'_sq, sub_zero, zero_sub, sub_neg_eq_add, neg_smul, neg_add_cancel]
  have hu₁₂ : u₁ * u₂ = (-2 * α ^ 2) • (b k * b k) := by
    calc u₁ * u₂ = (w' + α • b k) * (w' - α • b k) := rfl
      _ = w' * (w' - α • b k) + (α • b k) * (w' - α • b k) := add_mul _ _ _
      _ = (w' * w' - w' * (α • b k)) + ((α • b k) * w' - (α • b k) * (α • b k)) := by
        rw [mul_sub w' w', mul_sub (α • b k) w']
      _ = w' * w' - 0 + (0 - α ^ 2 • (b k * b k)) := by
        rw [mul_smul_comm, hw'_bk, smul_zero, smul_mul_assoc, hbk_w', smul_zero,
          smul_mul_assoc, mul_smul_comm, smul_smul, sq]
      _ = (-2 * α ^ 2) • (b k * b k) := by
        rw [hw'_sq, sub_zero, zero_sub, ← neg_smul, ← add_smul]
        congr 1; ring
  let U₁ := spanSingletonSubalg (K := K) hu₁_sq
  let U₂ := spanSingletonSubalg (K := K) hu₂_sq
  have hmem_sup : u₁ * u₂ ∈ (U₁ ⊔ U₂).toSubmodule :=
    (U₁ ⊔ U₂).mul_mem
      (NonUnitalAlgebra.mem_sup_left (by
        change u₁ ∈ (spanSingletonSubalg (K := K) hu₁_sq).toSubmodule
        rw [toSubmodule_spanSingletonSubalg]; exact Submodule.mem_span_singleton_self u₁))
      (NonUnitalAlgebra.mem_sup_right (by
        change u₂ ∈ (spanSingletonSubalg (K := K) hu₂_sq).toSubmodule
        rw [toSubmodule_spanSingletonSubalg]; exact Submodule.mem_span_singleton_self u₂))
  rw [hqi U₁ U₂] at hmem_sup
  rcases Submodule.mem_sup.mp hmem_sup with ⟨_, hx1, _, hx2, hprod_eq⟩
  change _ ∈ (spanSingletonSubalg (K := K) hu₁_sq).toSubmodule at hx1
  change _ ∈ (spanSingletonSubalg (K := K) hu₂_sq).toSubmodule at hx2
  rw [toSubmodule_spanSingletonSubalg] at hx1 hx2
  rcases Submodule.mem_span_singleton.mp hx1 with ⟨c₁, rfl⟩
  rcases Submodule.mem_span_singleton.mp hx2 with ⟨c₂, rfl⟩
  have hprod_le_k : ∀ j : Fin n, k < j → b.repr (u₁ * u₂) j = 0 := fun j hj ↦ by
    rw [← hprod_eq]
    have hu₁_j : b.repr u₁ j = 0 := by
      simp [u₁, hw'_gt j hj, b.repr_self, Finsupp.single_eq_of_ne (ne_of_gt hj)]
    have hu₂_j : b.repr u₂ j = 0 := by
      simp [u₂, hw'_gt j hj, b.repr_self, Finsupp.single_eq_of_ne (ne_of_gt hj)]
    simp [hu₁_j, hu₂_j]
  have hprod_le_k' : ∀ j : Fin n, j ≤ k → b.repr (u₁ * u₂) j = 0 := fun j hj ↦ by
    rw [hu₁₂, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_self_eq_sum_structureMatrix, map_sum]
    change (-2 * α ^ 2) *
      Finsupp.applyAddHom j (∑ m : Fin n, b.repr (structureMatrix b k m • b m)) = 0
    rw [map_sum]; refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun m _ ↦ ?_)
    simp only [Finsupp.applyAddHom_apply, map_smul, Finsupp.smul_apply, smul_eq_mul, b.repr_self]
    by_cases hmj : m = j
    · subst hmj; rw [hup k m hj, zero_mul]
    · rw [Finsupp.single_eq_of_ne (Ne.symm hmj), mul_zero]
  have hu₁₂_zero : u₁ * u₂ = 0 := by
    apply b.repr.injective; ext j; rw [map_zero, Finsupp.zero_apply]
    rcases le_or_gt j k with hle | hgt
    · exact hprod_le_k' j hle
    · exact hprod_le_k j hgt
  rw [hu₁₂, smul_eq_zero] at hu₁₂_zero
  rcases hu₁₂_zero with hcoeff | hbk0
  · have hneg2 : (-2 : K) ≠ 0 := neg_ne_zero.mpr h2
    exact (mul_ne_zero hneg2 (pow_ne_zero 2 hα_ne)) hcoeff
  · exact hbk_sq_ne hbk0

end Proposition54

/-! ### 5. Example 5.5 (lines 502–507) -/

section Example55

/-- Structure matrix of **Example 5.5 (L502–507)**: `e₁² = e₄ + e₅ + e₆`, `e₂² = -e₅`,
`e₃² = -e₆`, and `e₄² = e₅² = e₆² = 0`. -/
def example55Matrix (K : Type*) [CommRing K] : Matrix (Fin 6) (Fin 6) K :=
  Matrix.of fun i j : Fin 6 ↦
    match i.val, j.val with
    | 0, 3 => 1 | 0, 4 => 1 | 0, 5 => 1
    | 1, 4 => -1
    | 2, 5 => -1
    | _, _ => 0

private theorem example55_mul_apply {K : Type*} [CommRing K]
    (x y : OfMatrix (example55Matrix K)) :
    (x * y) 0 = 0 ∧ (x * y) 1 = 0 ∧ (x * y) 2 = 0 ∧
    (x * y) 3 = x 0 * y 0 ∧
    (x * y) 4 = x 0 * y 0 - x 1 * y 1 ∧
    (x * y) 5 = x 0 * y 0 - x 2 * y 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ofMatrix_mul_apply, Fin.sum_univ_six]; simp [example55Matrix]
  · rw [ofMatrix_mul_apply, Fin.sum_univ_six]; simp [example55Matrix]
  · rw [ofMatrix_mul_apply, Fin.sum_univ_six]; simp [example55Matrix]
  · rw [ofMatrix_mul_apply, Fin.sum_univ_six]; simp [example55Matrix]
  · rw [ofMatrix_mul_apply, Fin.sum_univ_six]; simp [example55Matrix]; ring
  · rw [ofMatrix_mul_apply, Fin.sum_univ_six]; simp [example55Matrix]; ring

/-- **Example 5.5 (L502–507), part 1**: `OfMatrix (example55Matrix K)` is nilpotent over any
field `K`. -/
theorem isNilpotent_example55Matrix {K : Type*} [Field K] :
    IsNilpotent K (OfMatrix (example55Matrix K)) := by
  rw [isNilpotent_iff_exists_strictlyUpperTriangular (stdBasis _) (isNaturalBasis_stdBasis _)]
  refine ⟨Equiv.refl (Fin 6), fun i j hij ↦ ?_⟩
  rw [structureMatrix_stdBasis] at hij
  fin_cases i <;> fin_cases j <;> simp only [example55Matrix, Matrix.of_apply] at hij <;>
    first | exact absurd rfl hij | decide

/-- **Example 5.5 (L502–507), part 2**: every absolute nilpotent element (`u * u = 0`) of
`OfMatrix (example55Matrix K)` lies in `annihilator K (OfMatrix (example55Matrix K))`. -/
theorem mul_self_eq_zero_mem_annihilator_example55Matrix {K : Type*} [Field K]
    (u : OfMatrix (example55Matrix K)) (hu : u * u = 0) :
    u ∈ annihilator K (OfMatrix (example55Matrix K)) := by
  obtain ⟨_, _, _, h3, h4, h5⟩ := example55_mul_apply u u
  have hc3 : u 0 * u 0 = 0 := by rw [← h3, hu, ofMatrix_zero_apply]
  have hu0 : u 0 = 0 := mul_self_eq_zero.mp hc3
  have hc4 : u 1 * u 1 = 0 := by
    have : u 0 * u 0 - u 1 * u 1 = 0 := by rw [← h4, hu, ofMatrix_zero_apply]
    rw [hu0, mul_zero, zero_sub, neg_eq_zero] at this; exact this
  have hc5 : u 2 * u 2 = 0 := by
    have : u 0 * u 0 - u 2 * u 2 = 0 := by rw [← h5, hu, ofMatrix_zero_apply]
    rw [hu0, mul_zero, zero_sub, neg_eq_zero] at this; exact this
  have hu1 : u 1 = 0 := mul_self_eq_zero.mp hc4
  have hu2 : u 2 = 0 := mul_self_eq_zero.mp hc5
  rw [mem_annihilator_iff]; intro y
  obtain ⟨p0, p1, p2, p3, p4, p5⟩ := example55_mul_apply u y
  have hmul : u * y = 0 := ofMatrix_ext6
    (by rw [p0]; rfl)
    (by rw [p1]; rfl)
    (by rw [p2]; rfl)
    (by rw [p3, hu0, zero_mul]; rfl)
    (by rw [p4, hu0, hu1, zero_mul, zero_mul, sub_self]; rfl)
    (by rw [p5, hu0, hu2, zero_mul, zero_mul, sub_self]; rfl)
  exact ⟨hmul, by rw [(isNaturalBasis_stdBasis _).comm, hmul]⟩

/-- **Example 5.5 (L502–507), part 3**: `OfMatrix (example55Matrix K)` is not upper semimodular
(`¬ IsUpperModularLattice`), showing that the converse of Proposition 5.4 fails. -/
theorem not_isUpperModularLattice_example55Matrix {K : Type*} [Field K] :
    ¬ IsUpperModularLattice (NonUnitalSubalgebra K (OfMatrix (example55Matrix K))) := by
  have : FiniteDimensional K (OfMatrix (example55Matrix K)) :=
    Module.Finite.equiv (ofMatrixEquiv _).symm
  let e := stdBasis (example55Matrix K)
  let E₁ : NonUnitalSubalgebra K (OfMatrix (example55Matrix K)) :=
    (Submodule.span K {e 0 + e 1, e 3 + e 5}).toNonUnitalSubalgebra fun {x y} hx hy ↦ by
      rw [Submodule.mem_span_pair] at hx hy ⊢
      rcases hx with ⟨a₁, b₁, rfl⟩; rcases hy with ⟨a₂, b₂, rfl⟩
      refine ⟨0, a₁ * a₂, ?_⟩
      obtain ⟨p0, p1, p2, p3, p4, p5⟩ := example55_mul_apply
        (a₁ • (e 0 + e 1) + b₁ • (e 3 + e 5)) (a₂ • (e 0 + e 1) + b₂ • (e 3 + e 5))
      simp only [ofMatrix_add_apply, ofMatrix_smul_apply, e, stdBasis_apply, Fin.reduceEq,
        ↓reduceIte, mul_one, mul_zero, add_zero, zero_add, sub_self, sub_zero]
        at p0 p1 p2 p3 p4 p5
      apply ofMatrix_ext6
      · rw [p0]
        simp [ofMatrix_add_apply, ofMatrix_smul_apply, ofMatrix_zero_apply, e, Fin.reduceEq]
      · rw [p1]
        simp [ofMatrix_add_apply, ofMatrix_smul_apply, ofMatrix_zero_apply, e, Fin.reduceEq]
      · rw [p2]
        simp [ofMatrix_add_apply, ofMatrix_smul_apply, ofMatrix_zero_apply, e, Fin.reduceEq]
      · rw [p3]
        simp [ofMatrix_add_apply, ofMatrix_smul_apply, ofMatrix_zero_apply, e, Fin.reduceEq]
      · rw [p4]
        simp [ofMatrix_add_apply, ofMatrix_smul_apply, ofMatrix_zero_apply, e, Fin.reduceEq]
      · rw [p5]
        simp [ofMatrix_add_apply, ofMatrix_smul_apply, ofMatrix_zero_apply, e, Fin.reduceEq]
  let E₂ : NonUnitalSubalgebra K (OfMatrix (example55Matrix K)) :=
    (Submodule.span K {e 0 + e 2, e 3 + e 4}).toNonUnitalSubalgebra fun {x y} hx hy ↦ by
      rw [Submodule.mem_span_pair] at hx hy ⊢
      rcases hx with ⟨a₁, b₁, rfl⟩; rcases hy with ⟨a₂, b₂, rfl⟩
      refine ⟨0, a₁ * a₂, ?_⟩
      obtain ⟨p0, p1, p2, p3, p4, p5⟩ := example55_mul_apply
        (a₁ • (e 0 + e 2) + b₁ • (e 3 + e 4)) (a₂ • (e 0 + e 2) + b₂ • (e 3 + e 4))
      simp only [ofMatrix_add_apply, ofMatrix_smul_apply, e, stdBasis_apply, Fin.reduceEq,
        ↓reduceIte, mul_one, mul_zero, add_zero, zero_add, sub_self, sub_zero]
        at p0 p1 p2 p3 p4 p5
      apply ofMatrix_ext6
      · rw [p0]
        simp [ofMatrix_add_apply, ofMatrix_smul_apply, ofMatrix_zero_apply, e, Fin.reduceEq]
      · rw [p1]
        simp [ofMatrix_add_apply, ofMatrix_smul_apply, ofMatrix_zero_apply, e, Fin.reduceEq]
      · rw [p2]
        simp [ofMatrix_add_apply, ofMatrix_smul_apply, ofMatrix_zero_apply, e, Fin.reduceEq]
      · rw [p3]
        simp [ofMatrix_add_apply, ofMatrix_smul_apply, ofMatrix_zero_apply, e, Fin.reduceEq]
      · rw [p4]
        simp [ofMatrix_add_apply, ofMatrix_smul_apply, ofMatrix_zero_apply, e, Fin.reduceEq]
      · rw [p5]
        simp [ofMatrix_add_apply, ofMatrix_smul_apply, ofMatrix_zero_apply, e, Fin.reduceEq]
  intro hup_mod
  have hqi_all : ∀ U : NonUnitalSubalgebra K (OfMatrix (example55Matrix K)), IsQuasiIdeal K U :=
    ((isModularLattice_subalgebra_tfae K (OfMatrix (example55Matrix K))
      (isSolvable_of_isNilpotent isNilpotent_example55Matrix)).out 2 3).mp hup_mod
  have hqi : IsQuasiIdeal K E₁ := hqi_all E₁
  have hprod : (e 0 + e 1) * (e 0 + e 2) = e 3 + e 4 + e 5 := by
    obtain ⟨p0, p1, p2, p3, p4, p5⟩ := example55_mul_apply (e 0 + e 1) (e 0 + e 2)
    simp only [ofMatrix_add_apply, e, stdBasis_apply, Fin.reduceEq, ↓reduceIte,
      add_zero, zero_add] at p0 p1 p2 p3 p4 p5
    apply ofMatrix_ext6
    · rw [p0]; simp [ofMatrix_add_apply, e, Fin.reduceEq]
    · rw [p1]; simp [ofMatrix_add_apply, e, Fin.reduceEq]
    · rw [p2]; simp [ofMatrix_add_apply, e, Fin.reduceEq]
    · rw [p3]; simp [ofMatrix_add_apply, e, Fin.reduceEq]
    · rw [p4]; simp [ofMatrix_add_apply, e, Fin.reduceEq]
    · rw [p5]; simp [ofMatrix_add_apply, e, Fin.reduceEq]
  have hmem_sup : e 3 + e 4 + e 5 ∈ (E₁ ⊔ E₂).toSubmodule := by
    rw [← hprod]
    exact (E₁ ⊔ E₂).mul_mem
      (NonUnitalAlgebra.mem_sup_left (Submodule.mem_span_pair.mpr ⟨1, 0, by simp⟩))
      (NonUnitalAlgebra.mem_sup_right (Submodule.mem_span_pair.mpr ⟨1, 0, by simp⟩))
  rw [hqi E₂] at hmem_sup
  rcases Submodule.mem_sup.mp hmem_sup with ⟨_, hx1, _, hx2, heq⟩
  change _ ∈ Submodule.span K {e 0 + e 1, e 3 + e 5} at hx1
  change _ ∈ Submodule.span K {e 0 + e 2, e 3 + e 4} at hx2
  rw [Submodule.mem_span_pair] at hx1 hx2
  rcases hx1 with ⟨a, b, rfl⟩; rcases hx2 with ⟨c, d, rfl⟩
  have hc3 := congrFun heq 3; have hc4 := congrFun heq 4; have hc5 := congrFun heq 5
  simp only [ofMatrix_add_apply, ofMatrix_smul_apply, e, stdBasis_apply, Fin.reduceEq,
    ↓reduceIte, mul_one, mul_zero, add_zero, zero_add] at hc3 hc4 hc5
  have : (1 : K) = 0 := by linear_combination hc3 - hc4 - hc5
  exact one_ne_zero this

/-- **Example 5.5 (L502–507), part 4**: `OfMatrix (example55Matrix K)` is not modular
(`¬ IsModularLattice`). -/
theorem not_isModularLattice_example55Matrix {K : Type*} [Field K] :
    ¬ IsModularLattice (NonUnitalSubalgebra K (OfMatrix (example55Matrix K))) := fun _ ↦
  not_isUpperModularLattice_example55Matrix (K := K) inferInstance

/-- **Counterexample for Example 5.5 literal exponent (`main.tex:504`)**: in any evolution algebra
`A` over a field `K` with a natural basis `b`, no principal cube `(b i * b i) * b i` can equal
`-b j` for `i ≠ j` (showing `e_3^3 = -e_6` in `main.tex:504` is a typo for `e_3^2 = -e_6`). -/
theorem evolutionAlgebra_cube_ne_neg_basis {K A ι : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    (b : Module.Basis ι K A) (hb : IsNaturalBasis b) {i j : ι} (hij : i ≠ j) :
    (b i * b i) * b i ≠ -(b j) := by
  classical
  intro h
  have hcube : (b i * b i) * b i = b.repr (b i * b i) i • (b i * b i) := by
    rw [hb.mul_eq_sum_repr]
    by_cases hi : i ∈ (b.repr (b i * b i)).support
    · rw [Finset.sum_eq_single i]
      · simp [b.repr_self]
      · intro k _ hki; simp [b.repr_self, hki]
      · intro hni; exact (hni hi).elim
    · have h0 : b.repr (b i * b i) i = 0 := Finsupp.notMem_support_iff.mp hi
      rw [h0, zero_smul]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hki : k ≠ i := fun h' ↦ hi (h' ▸ hk)
      simp [b.repr_self, hki]
  have hj := congrArg (fun z ↦ b.repr z j) (hcube.symm.trans h)
  have hi := congrArg (fun z ↦ b.repr z i) (hcube.symm.trans h)
  simp only [map_smul, map_neg, Finsupp.smul_apply, Finsupp.neg_apply, smul_eq_mul,
    b.repr_self, Finsupp.single_eq_same] at hj
  simp only [map_smul, map_neg, Finsupp.smul_apply, Finsupp.neg_apply, smul_eq_mul,
    b.repr_self, Finsupp.single_eq_of_ne hij, neg_zero] at hi
  have hc0 : b.repr (b i * b i) i = 0 := mul_self_eq_zero.mp hi
  rw [hc0, zero_mul] at hj
  exact zero_ne_one (by linear_combination -hj)

end Example55

/-! ### 6. Example 5.6 -/

section Example56

/-- Structure matrix of **Example 5.6**: `e₁² = e₂² = e₃`, `e₃² = 0`. -/
def example56Matrix (K : Type*) [CommRing K] : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j : Fin 3 ↦
    match i.val, j.val with
    | 0, 2 => 1
    | 1, 2 => 1
    | _, _ => 0

private theorem example56_mul_apply {K : Type*} [CommRing K]
    (x y : OfMatrix (example56Matrix K)) :
    (x * y) 0 = 0 ∧ (x * y) 1 = 0 ∧ (x * y) 2 = x 0 * y 0 + x 1 * y 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [ofMatrix_mul_apply, Fin.sum_univ_three]; simp [example56Matrix]
  · rw [ofMatrix_mul_apply, Fin.sum_univ_three]; simp [example56Matrix]
  · rw [ofMatrix_mul_apply, Fin.sum_univ_three]; simp [example56Matrix]

/-- **Example 5.6, part 1**: `OfMatrix (example56Matrix K)` is nilpotent
over any field `K`. -/
theorem isNilpotent_example56Matrix {K : Type*} [Field K] :
    IsNilpotent K (OfMatrix (example56Matrix K)) := by
  rw [isNilpotent_iff_exists_strictlyUpperTriangular (stdBasis _) (isNaturalBasis_stdBasis _)]
  refine ⟨Equiv.refl (Fin 3), fun i j hij ↦ ?_⟩
  rw [structureMatrix_stdBasis] at hij
  fin_cases i <;> fin_cases j <;> simp only [example56Matrix, Matrix.of_apply] at hij <;>
    first | exact absurd rfl hij | decide

/-- **Example 5.6, part 2**: over `ℂ`, the subalgebra lattice of
`OfMatrix (example56Matrix ℂ)` is not modular (`e₁ + i e₂` is absolute nilpotent outside the
annihilator). -/
theorem not_isModularLattice_example56Matrix_complex :
    ¬ IsModularLattice (NonUnitalSubalgebra ℂ (OfMatrix (example56Matrix ℂ))) := by
  intro hmod
  have : FiniteDimensional ℂ (OfMatrix (example56Matrix ℂ)) :=
    Module.Finite.equiv (ofMatrixEquiv _).symm
  let e := stdBasis (example56Matrix ℂ)
  let u : OfMatrix (example56Matrix ℂ) := e 0 + Complex.I • e 1
  have hu_sq : u * u = 0 := by
    obtain ⟨p0, p1, p2⟩ := example56_mul_apply u u
    simp only [u, ofMatrix_add_apply, ofMatrix_smul_apply, e, stdBasis_apply, Fin.reduceEq,
      ↓reduceIte, mul_one, mul_zero, add_zero, zero_add] at p2
    apply ofMatrix_ext3
    · rw [p0]; rfl
    · rw [p1]; rfl
    · rw [p2, ofMatrix_zero_apply]
      calc 1 + Complex.I * Complex.I = 1 + Complex.I ^ 2 := by ring
        _ = 1 + (-1) := by rw [Complex.I_sq]
        _ = 0 := by ring
  have hu_ann := mul_self_eq_zero_mem_annihilator_of_isModularLattice
    (by rw [ringChar.eq_zero]; decide) (isEvolutionAlgebra_ofMatrix _)
    isNilpotent_example56Matrix u hu_sq
  have hmul0 := (mem_annihilator_iff.mp hu_ann (e 0)).1
  obtain ⟨_, _, p2⟩ := example56_mul_apply u (e 0)
  have hc2 := congrFun hmul0 2
  simp only [u, ofMatrix_add_apply, ofMatrix_smul_apply, e, stdBasis_apply, Fin.reduceEq,
    ↓reduceIte, mul_one, mul_zero, add_zero, zero_add, ofMatrix_zero_apply] at p2 hc2
  rw [p2] at hc2; exact one_ne_zero hc2

/-- **Example 5.6, part 3**: over `ℝ`, every subalgebra of
`OfMatrix (example56Matrix ℝ)` is a two-sided ideal (hence a quasi-ideal), so the subalgebra
lattice is modular. -/
theorem isModularLattice_example56Matrix_real :
    IsModularLattice (NonUnitalSubalgebra ℝ (OfMatrix (example56Matrix ℝ))) := by
  have : FiniteDimensional ℝ (OfMatrix (example56Matrix ℝ)) :=
    Module.Finite.equiv (ofMatrixEquiv _).symm
  let e := stdBasis (example56Matrix ℝ)
  have h_ideal : ∀ U : NonUnitalSubalgebra ℝ (OfMatrix (example56Matrix ℝ)),
      IsTwoSidedIdealSubmodule ℝ U.toSubmodule := by
    intro U
    refine ⟨fun a x hx ↦ ?_, fun x hx a ↦ ?_⟩
    · by_cases hx01 : x 0 = 0 ∧ x 1 = 0
      · obtain ⟨p0, p1, p2⟩ := example56_mul_apply a x
        have hzero : a * x = 0 := ofMatrix_ext3
          (by rw [p0]; rfl) (by rw [p1]; rfl)
          (by rw [p2, hx01.1, hx01.2, mul_zero, mul_zero, add_zero]; rfl)
        rw [hzero]; exact zero_mem U
      · have hpos : x 0 * x 0 + x 1 * x 1 ≠ 0 := by
          intro hsum0
          have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
          have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
          exact hx01 ⟨h0, h1⟩
        have hxx : x * x = (x 0 * x 0 + x 1 * x 1) • e 2 := by
          obtain ⟨p0, p1, p2⟩ := example56_mul_apply x x
          apply ofMatrix_ext3
          · simp [e, ofMatrix_smul_apply, p0, Fin.reduceEq]
          · simp [e, ofMatrix_smul_apply, p1, Fin.reduceEq]
          · simp [e, ofMatrix_smul_apply, p2]
        have he2_mem : e 2 ∈ U := by
          have hm := U.mul_mem hx hx
          rw [hxx] at hm
          have hres := U.smul_mem (x 0 * x 0 + x 1 * x 1)⁻¹ hm
          rwa [inv_smul_smul₀ hpos] at hres
        obtain ⟨p0, p1, p2⟩ := example56_mul_apply a x
        have hax : a * x = (a 0 * x 0 + a 1 * x 1) • e 2 := by
          apply ofMatrix_ext3
          · simp [e, ofMatrix_smul_apply, p0, Fin.reduceEq]
          · simp [e, ofMatrix_smul_apply, p1, Fin.reduceEq]
          · simp [e, ofMatrix_smul_apply, p2]
        rw [hax]; exact U.smul_mem _ he2_mem
    · by_cases hx01 : x 0 = 0 ∧ x 1 = 0
      · obtain ⟨p0, p1, p2⟩ := example56_mul_apply x a
        have hzero : x * a = 0 := ofMatrix_ext3
          (by rw [p0]; rfl) (by rw [p1]; rfl)
          (by rw [p2, hx01.1, hx01.2, zero_mul, zero_mul, add_zero]; rfl)
        rw [hzero]; exact zero_mem U
      · have hpos : x 0 * x 0 + x 1 * x 1 ≠ 0 := by
          intro hsum0
          have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
          have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
          exact hx01 ⟨h0, h1⟩
        have hxx : x * x = (x 0 * x 0 + x 1 * x 1) • e 2 := by
          obtain ⟨p0, p1, p2⟩ := example56_mul_apply x x
          apply ofMatrix_ext3
          · simp [e, ofMatrix_smul_apply, p0, Fin.reduceEq]
          · simp [e, ofMatrix_smul_apply, p1, Fin.reduceEq]
          · simp [e, ofMatrix_smul_apply, p2]
        have he2_mem : e 2 ∈ U := by
          have hm := U.mul_mem hx hx
          rw [hxx] at hm
          have hres := U.smul_mem (x 0 * x 0 + x 1 * x 1)⁻¹ hm
          rwa [inv_smul_smul₀ hpos] at hres
        obtain ⟨p0, p1, p2⟩ := example56_mul_apply x a
        have hxa : x * a = (x 0 * a 0 + x 1 * a 1) • e 2 := by
          apply ofMatrix_ext3
          · simp [e, ofMatrix_smul_apply, p0, Fin.reduceEq]
          · simp [e, ofMatrix_smul_apply, p1, Fin.reduceEq]
          · simp [e, ofMatrix_smul_apply, p2]
        rw [hxa]; exact U.smul_mem _ he2_mem
  exact (((isModularLattice_subalgebra_tfae ℝ (OfMatrix (example56Matrix ℝ))
    (isSolvable_of_isNilpotent isNilpotent_example56Matrix)).out 3 1).mp
      fun U ↦ isQuasiIdeal_of_isTwoSidedIdealSubmodule (h_ideal U))

end Example56

/-! ### 7. Corollary 5.7 -/

section Corollary57

/-- **Corollary 5.7**: for an `n`-dimensional (`1 ≤ n`) nilpotent
evolution algebra `A` over a quadratically closed field `K` of characteristic `≠ 2` whose
annihilator has dimension `1`, `NonUnitalSubalgebra K A` is modular if and only if it is
distributive. -/
theorem isModularLattice_iff_isDistributiveLattice_of_finrank_annihilator_eq_one
    {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] [FiniteDimensional K A]
    (hn : 1 ≤ Module.finrank K A) (hchar : ringChar K ≠ 2)
    (hquad : ∀ a : K, ∃ b : K, b ^ 2 = a)
    (hEvo : IsEvolutionAlgebra K A) (hnil : IsNilpotent K A)
    (hann : Module.finrank K (annihilator K A) = 1) :
    IsModularLattice (NonUnitalSubalgebra K A) ↔
      IsDistribLattice (NonUnitalSubalgebra K A) := by
  refine ⟨fun hmod ↦ ?_, fun hdist ↦ hdist.toIsModularLattice⟩
  by_contra hnot_dist
  set n := Module.finrank K A
  obtain ⟨b, hb, hup⟩ := exists_strictlyUpperTriangular_fin_basis (K := K) (A := A) hEvo hnil
  have hnot_max : ¬ HasMaxNilpotencyIndex K A := fun hmax ↦
    hnot_dist (((isDistributiveLattice_subalgebra_tfae hn hEvo hnil).out 1 3).mp hmax)
  rw [hasMaxNilpotencyIndex_iff_superdiag_ne_zero hn b hb hup] at hnot_max
  push Not at hnot_max
  obtain ⟨k, hk_zero⟩ := hnot_max
  have hn2 : 2 ≤ n := by have := k.isLt; omega
  let last : Fin n := ⟨n - 1, by omega⟩
  have hlast_sq : b last * b last = 0 := by
    rw [mul_self_eq_sum_structureMatrix]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [hup last j (Fin.le_def.mpr (by simp [last]; omega)), zero_smul]
  have hlast_mem : b last ∈ annihilator K A := by
    rw [annihilator_eq_span_basis_mul_self_eq_zero b hb]
    exact Submodule.subset_span ⟨last, rfl, hlast_sq⟩
  have hann_eq : annihilator K A = Submodule.span K {b last} :=
    (Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hlast_mem))
      (by rw [finrank_span_singleton (b.ne_zero last), hann])).symm
  let M' : Matrix (Fin (n - 1)) (Fin (n - 1)) K :=
    Matrix.of fun i j ↦ structureMatrix b ⟨i.val, by omega⟩ ⟨j.val + 1, by omega⟩
  have hM'_up : Matrix.IsUpperTriangular M' := by
    intro i j hij
    simp only [M', Matrix.of_apply]
    exact hup _ _ (Fin.le_def.mpr (by rw [Fin.lt_def] at hij; dsimp at hij ⊢; omega))
  have hM'_det : M'.det = 0 := by
    rw [Matrix.det_of_isUpperTriangular hM'_up]
    refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
    simpa [M'] using hk_zero
  have hMt_det : M'.transpose.det = 0 := by rw [Matrix.det_transpose, hM'_det]
  obtain ⟨α, hα_ne, hα_vec⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hMt_det
  choose β hβ using fun i : Fin (n - 1) ↦ hquad (α i)
  let u : A := ∑ i : Fin (n - 1), β i • b ⟨i.val, by omega⟩
  have hu_sq : u * u = 0 := by
    have hu_coord : ∀ m : Fin n,
        b.repr u m = if hm : m.val < n - 1 then β ⟨m.val, hm⟩ else 0 := fun m ↦ by
      dsimp only [u]; rw [map_sum]
      change Finsupp.applyAddHom m (∑ i : Fin (n - 1), b.repr (β i • b ⟨i.val, by omega⟩)) = _
      rw [map_sum]
      by_cases hm : m.val < n - 1
      · rw [dite_eq_left hm, Finset.sum_eq_single ⟨m.val, hm⟩]
        · simp [b.repr_self]
        · intro i _ him
          have hne : m ≠ ⟨i.val, by omega⟩ := fun h ↦ him (Fin.ext (congrArg Fin.val h).symm)
          simp [b.repr_self, hne]
        · intro hni; exact (hni (Finset.mem_univ _)).elim
      · rw [dite_eq_right hm]; refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hne : m ≠ ⟨i.val, by omega⟩ :=
          fun h ↦ hm (by have := i.isLt; have hmi : m.val = i.val := congrArg Fin.val h; omega)
        simp [b.repr_self, hne]
    apply b.repr.injective; ext m; rw [map_zero, Finsupp.zero_apply]
    rw [hb.mul_eq_sum_repr, map_sum]
    change Finsupp.applyAddHom m
      (∑ l ∈ (b.repr u).support, b.repr ((b.repr u l * b.repr u l) • (b l * b l))) = 0
    rw [map_sum]
    have hsum_all : ∑ l ∈ (b.repr u).support,
        Finsupp.applyAddHom m (b.repr ((b.repr u l * b.repr u l) • (b l * b l))) =
        ∑ i : Fin (n - 1), α i * structureMatrix b ⟨i.val, by omega⟩ m := by
      have hsub : (b.repr u).support ⊆
          Finset.univ.image (fun i : Fin (n - 1) ↦ (⟨i.val, by omega⟩ : Fin n)) := by
        intro l hl; rw [Finsupp.mem_support_iff, hu_coord] at hl
        split_ifs at hl with hlt
        · exact Finset.mem_image.mpr ⟨⟨l.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
        · exact (hl rfl).elim
      rw [Finset.sum_subset hsub, Finset.sum_image]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hci := hu_coord ⟨i.val, by omega⟩
        rw [dite_eq_left i.isLt] at hci
        simp only [Finsupp.applyAddHom_apply, map_smul, Finsupp.smul_apply, smul_eq_mul,
          ← structureMatrix_apply, hci]
        rw [← sq, hβ i]
      · intro i _ j _ hij
        have hval : (⟨i.val, by omega⟩ : Fin n).val = (⟨j.val, by omega⟩ : Fin n).val :=
          congrArg (Fin.val (n := n)) hij
        exact Fin.ext hval
      · intro l _ hnl
        have hl0 : b.repr u l = 0 := by
          by_contra hne; exact hnl (Finsupp.mem_support_iff.mpr hne)
        simp [hl0]
    rw [hsum_all]
    by_cases hm0 : m.val = 0
    · refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [hup _ m (Fin.le_def.mpr (by omega)), mul_zero]
    · have hm_eq : m = ⟨(m.val - 1) + 1, by omega⟩ := Fin.ext (by simp; omega)
      rw [hm_eq]
      have hrow := congrFun hα_vec ⟨m.val - 1, by omega⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, M', Matrix.of_apply,
        Pi.zero_apply] at hrow
      simpa [mul_comm] using hrow
  have hu_ann := mul_self_eq_zero_mem_annihilator_of_isModularLattice hchar hEvo hnil u hu_sq
  rw [hann_eq, Submodule.mem_span_singleton] at hu_ann
  rcases hu_ann with ⟨c, hc⟩
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (n - 1), α i₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hα_ne (funext hall)
  have hβi₀ : β i₀ ≠ 0 := fun h0 ↦ hi₀ (by rw [← hβ i₀, h0]; ring)
  have hu_coord_i₀ : b.repr u ⟨i₀.val, by omega⟩ = β i₀ := by
    dsimp only [u]; rw [map_sum]
    change Finsupp.applyAddHom ⟨i₀.val, by omega⟩
      (∑ i : Fin (n - 1), b.repr (β i • b ⟨i.val, by omega⟩)) = β i₀
    rw [map_sum, Finset.sum_eq_single i₀]
    · simp [b.repr_self]
    · intro i _ hne
      have hne' : (⟨i₀.val, by omega⟩ : Fin n) ≠ ⟨i.val, by omega⟩ :=
        fun h ↦ hne (Fin.ext (congrArg Fin.val h).symm)
      simp [b.repr_self, hne']
    · intro hni; exact (hni (Finset.mem_univ i₀)).elim
  have hne_last : (⟨i₀.val, by omega⟩ : Fin n) ≠ last := by
    have := i₀.isLt; simp [last, Fin.ext_iff]; omega
  have hc_coord := congrArg (fun z ↦ b.repr z ⟨i₀.val, by omega⟩) hc
  simp only [map_smul, b.repr_self, Finsupp.smul_apply, smul_eq_mul, hu_coord_i₀] at hc_coord
  rw [Finsupp.single_eq_of_ne hne_last, mul_zero] at hc_coord
  exact hβi₀ hc_coord.symm

end Corollary57

/-! ### 8. Example 5.8 (lines 631–689) -/

section Example58

/-- Structure matrix of **Example 5.8 (L631–689)**: `e₁² = e₂`, `e₂² = e₃² = 0`. -/
def example58Matrix (K : Type*) [CommRing K] : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j : Fin 3 ↦
    match i.val, j.val with
    | 0, 1 => 1
    | _, _ => 0

private theorem example58_mul_apply {K : Type*} [CommRing K]
    (x y : OfMatrix (example58Matrix K)) :
    (x * y) 0 = 0 ∧ (x * y) 1 = x 0 * y 0 ∧ (x * y) 2 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [ofMatrix_mul_apply, Fin.sum_univ_three]; simp [example58Matrix]
  · rw [ofMatrix_mul_apply, Fin.sum_univ_three]; simp [example58Matrix]
  · rw [ofMatrix_mul_apply, Fin.sum_univ_three]; simp [example58Matrix]

/-- **Example 5.8 (L631–689), part 1**: `OfMatrix (example58Matrix K)` is nilpotent over any
field `K`. -/
theorem isNilpotent_example58Matrix {K : Type*} [Field K] :
    IsNilpotent K (OfMatrix (example58Matrix K)) := by
  rw [isNilpotent_iff_exists_strictlyUpperTriangular (stdBasis _) (isNaturalBasis_stdBasis _)]
  refine ⟨Equiv.refl (Fin 3), fun i j hij ↦ ?_⟩
  rw [structureMatrix_stdBasis] at hij
  fin_cases i <;> fin_cases j <;> simp only [example58Matrix, Matrix.of_apply] at hij <;>
    first | exact absurd rfl hij | decide

/-- **Example 5.8 (L631–689), part 2**: over `ℂ`, the annihilator of
`OfMatrix (example58Matrix ℂ)` has dimension `2` (`ann(E) = span{e₂, e₃}`). -/
theorem finrank_annihilator_example58Matrix_complex :
    Module.finrank ℂ (annihilator ℂ (OfMatrix (example58Matrix ℂ))) = 2 := by
  let e := stdBasis (example58Matrix ℂ)
  have hann : annihilator ℂ (OfMatrix (example58Matrix ℂ)) = Submodule.span ℂ {e 1, e 2} := by
    rw [annihilator_eq_span_basis_mul_self_eq_zero e (isNaturalBasis_stdBasis _)]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨i, rfl, hi⟩
      fin_cases i
      · exfalso
        have hc1 := congrFun hi 1
        dsimp only [e] at hc1
        rw [stdBasis_mul_self, ofMatrix_zero_apply] at hc1
        simp [example58Matrix] at hc1
      · exact Submodule.mem_span_pair.mpr ⟨1, 0, by simp⟩
      · exact Submodule.mem_span_pair.mpr ⟨0, 1, by simp⟩
    · rintro _ (rfl | rfl)
      · refine Submodule.subset_span ⟨1, rfl, ofMatrix_ext3 ?_ ?_ ?_⟩ <;>
          (dsimp only [e]; rw [stdBasis_mul_self, ofMatrix_zero_apply]; simp [example58Matrix])
      · refine Submodule.subset_span ⟨2, rfl, ofMatrix_ext3 ?_ ?_ ?_⟩ <;>
          (dsimp only [e]; rw [stdBasis_mul_self, ofMatrix_zero_apply]; simp [example58Matrix])
  have hli : LinearIndependent ℂ ![e 1, e 2] := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have hc1 := congrFun hg 1; have hc2 := congrFun hg 2
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, ofMatrix_add_apply,
      ofMatrix_smul_apply, e, stdBasis_apply, Fin.reduceEq, ↓reduceIte,
      mul_one, mul_zero, add_zero, zero_add, ofMatrix_zero_apply] at hc1 hc2
    intro i; fin_cases i <;> assumption
  have hdim2 : Module.finrank ℂ ↥(Submodule.span ℂ {e 1, e 2}) = 2 := by
    have hrng : Set.range ![e 1, e 2] = {e 1, e 2} := by ext x; simp [or_comm]
    have h := finrank_span_eq_card hli
    rwa [hrng, Fintype.card_fin] at h
  rw [hann, hdim2]

/-- **Example 5.8 (L631–689), part 3**: over `ℂ`, every subalgebra of
`OfMatrix (example58Matrix ℂ)` is a two-sided ideal, so the subalgebra lattice is modular. -/
theorem isModularLattice_example58Matrix_complex :
    IsModularLattice (NonUnitalSubalgebra ℂ (OfMatrix (example58Matrix ℂ))) := by
  have : FiniteDimensional ℂ (OfMatrix (example58Matrix ℂ)) :=
    Module.Finite.equiv (ofMatrixEquiv _).symm
  let e := stdBasis (example58Matrix ℂ)
  have h_ideal : ∀ U : NonUnitalSubalgebra ℂ (OfMatrix (example58Matrix ℂ)),
      IsTwoSidedIdealSubmodule ℂ U.toSubmodule := by
    intro U
    refine ⟨fun a x hx ↦ ?_, fun x hx a ↦ ?_⟩
    · by_cases hx0 : x 0 = 0
      · obtain ⟨p0, p1, p2⟩ := example58_mul_apply a x
        have hzero : a * x = 0 := ofMatrix_ext3
          (by rw [p0]; rfl)
          (by rw [p1, hx0, mul_zero]; rfl)
          (by rw [p2]; rfl)
        rw [hzero]; exact zero_mem U
      · have hxx : x * x = (x 0 * x 0) • e 1 := by
          obtain ⟨p0, p1, p2⟩ := example58_mul_apply x x
          apply ofMatrix_ext3
          · simp [e, ofMatrix_smul_apply, p0]
          · simp [e, ofMatrix_smul_apply, p1]
          · simp [e, ofMatrix_smul_apply, p2, Fin.reduceEq]
        have he1_mem : e 1 ∈ U := by
          have hm := U.mul_mem hx hx
          rw [hxx] at hm
          have hres := U.smul_mem (x 0 * x 0)⁻¹ hm
          rwa [inv_smul_smul₀ (mul_ne_zero hx0 hx0)] at hres
        obtain ⟨p0, p1, p2⟩ := example58_mul_apply a x
        have hax : a * x = (a 0 * x 0) • e 1 := by
          apply ofMatrix_ext3
          · simp [e, ofMatrix_smul_apply, p0]
          · simp [e, ofMatrix_smul_apply, p1]
          · simp [e, ofMatrix_smul_apply, p2, Fin.reduceEq]
        rw [hax]; exact U.smul_mem _ he1_mem
    · by_cases hx0 : x 0 = 0
      · obtain ⟨p0, p1, p2⟩ := example58_mul_apply x a
        have hzero : x * a = 0 := ofMatrix_ext3
          (by rw [p0]; rfl)
          (by rw [p1, hx0, zero_mul]; rfl)
          (by rw [p2]; rfl)
        rw [hzero]; exact zero_mem U
      · have hxx : x * x = (x 0 * x 0) • e 1 := by
          obtain ⟨p0, p1, p2⟩ := example58_mul_apply x x
          apply ofMatrix_ext3
          · simp [e, ofMatrix_smul_apply, p0]
          · simp [e, ofMatrix_smul_apply, p1]
          · simp [e, ofMatrix_smul_apply, p2, Fin.reduceEq]
        have he1_mem : e 1 ∈ U := by
          have hm := U.mul_mem hx hx
          rw [hxx] at hm
          have hres := U.smul_mem (x 0 * x 0)⁻¹ hm
          rwa [inv_smul_smul₀ (mul_ne_zero hx0 hx0)] at hres
        obtain ⟨p0, p1, p2⟩ := example58_mul_apply x a
        have hxa : x * a = (x 0 * a 0) • e 1 := by
          apply ofMatrix_ext3
          · simp [e, ofMatrix_smul_apply, p0]
          · simp [e, ofMatrix_smul_apply, p1]
          · simp [e, ofMatrix_smul_apply, p2, Fin.reduceEq]
        rw [hxa]; exact U.smul_mem _ he1_mem
  exact (((isModularLattice_subalgebra_tfae ℂ (OfMatrix (example58Matrix ℂ))
    (isSolvable_of_isNilpotent isNilpotent_example58Matrix)).out 3 1).mp
      fun U ↦ isQuasiIdeal_of_isTwoSidedIdealSubmodule (h_ideal U))

/-- **Example 5.8 (L631–689), part 4**: over `ℂ`, the subalgebra lattice of
`OfMatrix (example58Matrix ℂ)` is not distributive, showing that Corollary 5.7 fails when
`dim ann(E) > 1`. -/
theorem not_isDistributiveLattice_example58Matrix_complex :
    ¬ IsDistribLattice (NonUnitalSubalgebra ℂ (OfMatrix (example58Matrix ℂ))) := by
  let e := stdBasis (example58Matrix ℂ)
  have hsq1 : e 1 * e 1 = 0 := ofMatrix_ext3
    (by dsimp only [e]; rw [stdBasis_mul_self, ofMatrix_zero_apply]; simp [example58Matrix])
    (by dsimp only [e]; rw [stdBasis_mul_self, ofMatrix_zero_apply]; simp [example58Matrix])
    (by dsimp only [e]; rw [stdBasis_mul_self, ofMatrix_zero_apply]; simp [example58Matrix])
  have hsq2 : e 2 * e 2 = 0 := ofMatrix_ext3
    (by dsimp only [e]; rw [stdBasis_mul_self, ofMatrix_zero_apply]; simp [example58Matrix])
    (by dsimp only [e]; rw [stdBasis_mul_self, ofMatrix_zero_apply]; simp [example58Matrix])
    (by dsimp only [e]; rw [stdBasis_mul_self, ofMatrix_zero_apply]; simp [example58Matrix])
  have hsq12 : (e 1 + e 2) * (e 1 + e 2) = 0 := by
    obtain ⟨p0, p1, p2⟩ := example58_mul_apply (e 1 + e 2) (e 1 + e 2)
    simp only [ofMatrix_add_apply, e, stdBasis_apply, Fin.reduceEq, ↓reduceIte,
      add_zero, mul_zero] at p1
    exact ofMatrix_ext3 (by rw [p0]; rfl) (by rw [p1]; rfl) (by rw [p2]; rfl)
  let U := spanSingletonSubalg (K := ℂ) hsq1
  let V := spanSingletonSubalg (K := ℂ) hsq2
  let W := spanSingletonSubalg (K := ℂ) hsq12
  intro hdist
  have hVW : V ⊓ W ≤ U := by
    intro x ⟨hxV, hxW⟩
    change x ∈ (spanSingletonSubalg (K := ℂ) hsq2).toSubmodule at hxV
    change x ∈ (spanSingletonSubalg (K := ℂ) hsq12).toSubmodule at hxW
    rw [toSubmodule_spanSingletonSubalg] at hxV hxW
    rcases Submodule.mem_span_singleton.mp hxV with ⟨a, ha⟩
    rcases Submodule.mem_span_singleton.mp hxW with ⟨b, hb⟩
    have hc1 := congrFun (ha.trans hb.symm) 1
    simp only [ofMatrix_smul_apply, ofMatrix_add_apply, e, stdBasis_apply, Fin.reduceEq,
      ↓reduceIte, mul_one, mul_zero, add_zero] at hc1
    have hb0 : b = 0 := hc1.symm
    have hc2 := congrFun (ha.trans hb.symm) 2
    simp only [ofMatrix_smul_apply, ofMatrix_add_apply, e, stdBasis_apply, Fin.reduceEq,
      ↓reduceIte, mul_one, zero_add, hb0] at hc2
    rw [← ha, hc2, zero_smul]; exact zero_mem U
  have hU_sup : U ⊔ (V ⊓ W) = U := sup_eq_left.mpr hVW
  have he2_UV : e 2 ∈ U ⊔ V :=
    NonUnitalAlgebra.mem_sup_right (by
      change e 2 ∈ (spanSingletonSubalg (K := ℂ) hsq2).toSubmodule
      rw [toSubmodule_spanSingletonSubalg]; exact Submodule.mem_span_singleton_self _)
  have he2_UW : e 2 ∈ U ⊔ W := by
    have h1 : e 1 ∈ U ⊔ W :=
      NonUnitalAlgebra.mem_sup_left (by
        change e 1 ∈ (spanSingletonSubalg (K := ℂ) hsq1).toSubmodule
        rw [toSubmodule_spanSingletonSubalg]; exact Submodule.mem_span_singleton_self _)
    have h12 : e 1 + e 2 ∈ U ⊔ W :=
      NonUnitalAlgebra.mem_sup_right (by
        change e 1 + e 2 ∈ (spanSingletonSubalg (K := ℂ) hsq12).toSubmodule
        rw [toSubmodule_spanSingletonSubalg]; exact Submodule.mem_span_singleton_self _)
    have : e 2 = (e 1 + e 2) - e 1 := by abel
    rw [this]; exact (U ⊔ W).sub_mem h12 h1
  have he2_in_U : e 2 ∈ U := by
    have hle := hdist.le_sup_inf U V W ⟨he2_UV, he2_UW⟩
    rwa [hU_sup] at hle
  change e 2 ∈ (spanSingletonSubalg (K := ℂ) hsq1).toSubmodule at he2_in_U
  rw [toSubmodule_spanSingletonSubalg] at he2_in_U
  rcases Submodule.mem_span_singleton.mp he2_in_U with ⟨c, hc⟩
  have hc2 := congrFun hc 2
  simp only [ofMatrix_smul_apply, e, stdBasis_apply, Fin.reduceEq, ↓reduceIte,
    mul_zero] at hc2
  exact zero_ne_one hc2

end Example58

end Papers.arxiv_2502_05619
