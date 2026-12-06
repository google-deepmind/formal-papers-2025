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

public import Papers.arxiv_2502_05619.SolvableModularitySufficiency

import PaperLib.Algebra.EvolutionAlgebra.Structure
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Characterization of Modularity for Max-Index Solvable Evolution Algebras (`Corollary 6.11`)

Formalization of **Corollary 6.11** (`main.tex:860–879`) of Ladra, Páez-Guillán, and
Pérez-Rodríguez, *On the subalgebra lattice of solvable evolution algebras* (`arXiv:2502.05619`):

- `not_forbiddenSubalgCondition_of_isModularLattice`: necessity of `¬ ForbiddenSubalgCondition b`
  when `NonUnitalSubalgebra K A` is modular (`ringChar K ≠ 2`), using the truncated basis set
  `S₀' = {s ∈ S₀ | s.val < j}` so both `U₊` and `U₋` close under multiplication.
- `not_forbiddenSubalgConditionLiteral_of_blockNormalForm`, `corollary611_literal_false`, and
  `corollary611_literal_not_universal`: disproof of the literal `main.tex:868` statement (with
  un-squared `e_j, e_{j+1}`) on `OfMatrix (remark69Matrix K)` (`ringChar K ≠ 2`).
- `isModularLattice_iff_not_forbiddenSubalgCondition_of_normalForm`,
  `isModularLattice_maxIndex_solvable_iff`, and `isModularLattice_maxIndex_solvable_iff_exists`:
  the repaired **Corollary 6.11** characterization of modularity for maximum-index solvable
  evolution algebras over fields of characteristic different from `2`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2502_05619

open EvolutionAlgebra NonAssocAlgebra

/-! ### 1. Necessity direction of Corollary 6.11 -/

section Necessity

private noncomputable def makePairSubalg {K A : Type*} [Field K] [NonUnitalNonAssocRing A]
    [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    {n : ℕ} (b : Module.Basis (Fin n) K A) (hb : IsNaturalBasis b)
    {i j : ℕ} (hi0 : i < n) (hi1 : i + 1 < n) (hj0 : j < n) (hj1 : j + 1 < n)
    {S₀' : Set (Fin n)}
    (hS₀' : ∀ s ∈ S₀', s.val ≠ i ∧ s.val ≠ i + 1 ∧ s.val ≠ j ∧ s.val ≠ j + 1)
    (hij : i + 1 < j) (δ : K)
    (hsq_bas : ∀ s ∈ S₀', b s * b s ∈ Submodule.span K (b '' S₀') ⊔
      Submodule.span K {b ⟨i, hi0⟩ - b ⟨i + 1, hi1⟩})
    (hsq_sub : (b ⟨i, hi0⟩ - b ⟨i + 1, hi1⟩) * (b ⟨i, hi0⟩ - b ⟨i + 1, hi1⟩) ∈
      Submodule.span K (b '' S₀') ⊔ Submodule.span K {b ⟨i, hi0⟩ - b ⟨i + 1, hi1⟩})
    (hsq_pair : (b ⟨j, hj0⟩ + δ • b ⟨j + 1, hj1⟩) * (b ⟨j, hj0⟩ + δ • b ⟨j + 1, hj1⟩) ∈
      Submodule.span K (b '' S₀') ⊔ Submodule.span K {b ⟨i, hi0⟩ - b ⟨i + 1, hi1⟩}) :
    NonUnitalSubalgebra K A :=
  let M : Submodule K A :=
    Submodule.span K (b '' S₀') ⊔
    Submodule.span K {b ⟨i, hi0⟩ - b ⟨i + 1, hi1⟩, b ⟨j, hj0⟩ + δ • b ⟨j + 1, hj1⟩}
  let Mcore : Submodule K A :=
    Submodule.span K (b '' S₀') ⊔ Submodule.span K {b ⟨i, hi0⟩ - b ⟨i + 1, hi1⟩}
  have hcore_le : Mcore ≤ M := sup_le le_sup_left
    (le_trans (Submodule.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)))
      le_sup_right)
  have hmul_bas : ∀ {s : Fin n}, s ∈ S₀' → ∀ {y : A}, y ∈ M → b s * y ∈ M := by
    intro s hs y hy
    rcases Submodule.mem_sup.mp hy with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
    rw [mul_add]
    refine Submodule.add_mem _ ?_ ?_
    · refine Submodule.span_induction (p := fun z _ ↦ b s * z ∈ M)
        ?_ (by rw [mul_zero]; exact M.zero_mem)
        (fun _ _ _ _ ha hb' ↦ by rw [mul_add]; exact M.add_mem ha hb')
        (fun c _ _ ha ↦ by rw [mul_smul_comm]; exact M.smul_mem c ha) hy₁
      rintro _ ⟨t, ht, rfl⟩
      by_cases hst : s = t
      · subst hst; exact hcore_le (hsq_bas s hs)
      · rw [hb s t hst]; exact M.zero_mem
    · rcases Submodule.mem_span_pair.mp hy₂ with ⟨c₁, c₂, rfl⟩
      have hdisj := hS₀' s hs
      have hsi : b s * (b ⟨i, hi0⟩ - b ⟨i + 1, hi1⟩) = 0 := by
        rw [mul_sub, hb _ _ (Fin.ne_of_val_ne hdisj.1),
          hb _ _ (Fin.ne_of_val_ne hdisj.2.1), sub_zero]
      have hsj : b s * (b ⟨j, hj0⟩ + δ • b ⟨j + 1, hj1⟩) = 0 := by
        rw [mul_add, mul_smul_comm, hb _ _ (Fin.ne_of_val_ne hdisj.2.2.1),
          hb _ _ (Fin.ne_of_val_ne hdisj.2.2.2), smul_zero, add_zero]
      rw [mul_add, mul_smul_comm, mul_smul_comm, hsi, hsj, smul_zero, smul_zero, add_zero]
      exact M.zero_mem
  have hmul_sub : ∀ {y : A}, y ∈ M → (b ⟨i, hi0⟩ - b ⟨i + 1, hi1⟩) * y ∈ M := by
    intro y hy
    rcases Submodule.mem_sup.mp hy with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
    rw [mul_add]
    refine Submodule.add_mem _ ?_ ?_
    · refine Submodule.span_induction
        (p := fun z _ ↦ (b ⟨i, hi0⟩ - b ⟨i + 1, hi1⟩) * z ∈ M)
        ?_ (by rw [mul_zero]; exact M.zero_mem)
        (fun _ _ _ _ ha hb' ↦ by rw [mul_add]; exact M.add_mem ha hb')
        (fun c _ _ ha ↦ by rw [mul_smul_comm]; exact M.smul_mem c ha) hy₁
      rintro _ ⟨t, ht, rfl⟩
      rw [hb.comm]
      exact hmul_bas ht (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_insert _ _)))
    · rcases Submodule.mem_span_pair.mp hy₂ with ⟨c₁, c₂, rfl⟩
      have hij_mul : (b ⟨i, hi0⟩ - b ⟨i + 1, hi1⟩) *
          (b ⟨j, hj0⟩ + δ • b ⟨j + 1, hj1⟩) = 0 := by
        rw [sub_mul, mul_add, mul_add, mul_smul_comm, mul_smul_comm,
          hb _ _ (Fin.ne_of_val_ne (by dsimp; omega)),
          hb _ _ (Fin.ne_of_val_ne (by dsimp; omega)),
          hb _ _ (Fin.ne_of_val_ne (by dsimp; omega)),
          hb _ _ (Fin.ne_of_val_ne (by dsimp; omega)),
          smul_zero, add_zero, sub_zero]
      rw [mul_add, mul_smul_comm, mul_smul_comm, hij_mul, smul_zero, add_zero]
      exact M.smul_mem _ (hcore_le hsq_sub)
  have hmul_pair : ∀ {y : A}, y ∈ M → (b ⟨j, hj0⟩ + δ • b ⟨j + 1, hj1⟩) * y ∈ M := by
    intro y hy
    rcases Submodule.mem_sup.mp hy with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
    rw [mul_add]
    refine Submodule.add_mem _ ?_ ?_
    · refine Submodule.span_induction
        (p := fun z _ ↦ (b ⟨j, hj0⟩ + δ • b ⟨j + 1, hj1⟩) * z ∈ M)
        ?_ (by rw [mul_zero]; exact M.zero_mem)
        (fun _ _ _ _ ha hb' ↦ by rw [mul_add]; exact M.add_mem ha hb')
        (fun c _ _ ha ↦ by rw [mul_smul_comm]; exact M.smul_mem c ha) hy₁
      rintro _ ⟨t, ht, rfl⟩
      rw [hb.comm]
      exact hmul_bas ht (Submodule.mem_sup_right (Submodule.subset_span (Or.inr rfl)))
    · rcases Submodule.mem_span_pair.mp hy₂ with ⟨c₁, c₂, rfl⟩
      have hji_mul : (b ⟨j, hj0⟩ + δ • b ⟨j + 1, hj1⟩) *
          (b ⟨i, hi0⟩ - b ⟨i + 1, hi1⟩) = 0 := by
        rw [add_mul, mul_sub, mul_sub, smul_mul_assoc, smul_mul_assoc,
          hb _ _ (Fin.ne_of_val_ne (by dsimp; omega)),
          hb _ _ (Fin.ne_of_val_ne (by dsimp; omega)),
          hb _ _ (Fin.ne_of_val_ne (by dsimp; omega)),
          hb _ _ (Fin.ne_of_val_ne (by dsimp; omega)),
          smul_zero, sub_zero, add_zero]
      rw [mul_add, mul_smul_comm, mul_smul_comm, hji_mul, smul_zero, zero_add]
      exact M.smul_mem _ (hcore_le hsq_pair)
  M.toNonUnitalSubalgebra fun {x y} hx hy ↦ by
    rcases Submodule.mem_sup.mp hx with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
    rw [add_mul]
    refine Submodule.add_mem _ ?_ ?_
    · refine Submodule.span_induction (p := fun z _ ↦ z * y ∈ M)
        ?_ (by rw [zero_mul]; exact M.zero_mem)
        (fun _ _ _ _ ha hb' ↦ by rw [add_mul]; exact M.add_mem ha hb')
        (fun c _ _ ha ↦ by rw [smul_mul_assoc]; exact M.smul_mem c ha) hx₁
      rintro _ ⟨s, hs, rfl⟩
      exact hmul_bas hs hy
    · rcases Submodule.mem_span_pair.mp hx₂ with ⟨c₁, c₂, rfl⟩
      rw [add_mul, smul_mul_assoc, smul_mul_assoc]
      exact M.add_mem (M.smul_mem _ (hmul_sub hy)) (M.smul_mem _ (hmul_pair hy))

/-- **Corollary 6.11 (necessity)**: if `A` is a finite-dimensional solvable evolution algebra over a
field `K` (`ringChar K ≠ 2`) whose structure matrix relative to a natural basis `b` is in normal
form `IsSupersolvableMaxIndexMatrix`, and `NonUnitalSubalgebra K A` is modular, then
`¬ ForbiddenSubalgCondition b`. -/
theorem not_forbiddenSubalgCondition_of_isModularLattice {K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [FiniteDimensional K A] (hchar : ringChar K ≠ 2)
    {n : ℕ} (b : Module.Basis (Fin n) K A) (hb : IsNaturalBasis b)
    (hsolv : IsSolvable K A)
    (hsuper : IsSupersolvableMaxIndexMatrix (structureMatrix b))
    (hmod : IsModularLattice (NonUnitalSubalgebra K A)) :
    ¬ ForbiddenSubalgCondition b := by
  classical
  have h2ne : (2 : K) ≠ 0 := two_ne_zero_of_ringChar_ne_two hchar
  rcases hsuper with ⟨_, starts, hblocks⟩
  have hstarts : twoByTwoBlockStarts (structureMatrix b) = starts :=
    twoByTwoBlockStarts_eq_of_isBlockLowerTriangularWithBlocks hblocks
  rintro ⟨i, j, hi1, hj1, hij, hi_s, hj_s, S₀, hS₀_disj, ⟨ε, hε, U, hU⟩, hproj⟩
  have hi_in : i ∈ starts := hstarts ▸ hi_s
  have hj_in : j ∈ starts := hstarts ▸ hj_s
  have hi1_not : i + 1 ∉ starts := (hblocks.1 i hi_in).2
  have hij1 : i + 1 < j := by
    have hne : i + 1 ≠ j := fun h ↦ hi1_not (h ▸ hj_in)
    omega
  have hi0 : i < n := by omega
  have hj0 : j < n := by omega
  let S₀' : Set (Fin n) := {s ∈ S₀ | s.val < j}
  have hS₀'_disj : ∀ s ∈ S₀', s.val ≠ i ∧ s.val ≠ i + 1 ∧ s.val ≠ j ∧ s.val ≠ j + 1 :=
    fun s hs ↦ hS₀_disj s hs.1
  let Mcore : Submodule K A :=
    Submodule.span K (b '' S₀') ⊔ Submodule.span K {b ⟨i, hi0⟩ - b ⟨i + 1, hi1⟩}
  have hmem_core : ∀ {z : A}, z ∈ U.toSubmodule →
      (∀ m : Fin n, j ≤ m.val → b.repr z m = 0) → z ∈ Mcore := by
    intro z hz hz_supp
    rw [hU] at hz
    rcases Submodule.mem_sup.mp hz with ⟨z₁, hz₁, z₂, hz₂, rfl⟩
    rcases Submodule.mem_span_pair.mp hz₂ with ⟨c₁, c₂, rfl⟩
    have hz₁_supp : ((b.repr z₁).support : Set (Fin n)) ⊆ S₀ :=
      (mem_span_image_iff_support_subset b S₀ z₁).mp hz₁
    have hz₁_j : b.repr z₁ ⟨j, hj0⟩ = 0 := by
      by_contra hne
      have hj_mem : (⟨j, hj0⟩ : Fin n) ∈ (b.repr z₁).support :=
        Finsupp.mem_support_iff.mpr hne
      exact (hS₀_disj ⟨j, hj0⟩ (hz₁_supp hj_mem)).2.2.1 rfl
    have hc₂ : c₂ = 0 := by
      have hj0_eq := hz_supp ⟨j, hj0⟩ le_rfl
      have hne_i : (⟨i, hi0⟩ : Fin n) ≠ ⟨j, hj0⟩ := Fin.ne_of_val_ne (by dsimp; omega)
      have hne_i1 : (⟨i + 1, hi1⟩ : Fin n) ≠ ⟨j, hj0⟩ := Fin.ne_of_val_ne (by dsimp; omega)
      have hne_j1 : (⟨j + 1, hj1⟩ : Fin n) ≠ ⟨j, hj0⟩ := Fin.ne_of_val_ne (by dsimp; omega)
      simp only [map_add, map_sub, map_smul, Finsupp.add_apply, Finsupp.sub_apply,
        Finsupp.smul_apply, smul_eq_mul, b.repr_self, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne' hne_i, Finsupp.single_eq_of_ne' hne_i1,
        Finsupp.single_eq_of_ne' hne_j1, hz₁_j, sub_self, mul_zero, mul_one,
        zero_add, add_zero] at hj0_eq
      exact hj0_eq
    subst hc₂
    have hz₁_sub : ((b.repr z₁).support : Set (Fin n)) ⊆ S₀' := by
      intro m hm
      have hmS₀ : m ∈ S₀ := hz₁_supp hm
      refine ⟨hmS₀, ?_⟩
      by_contra hlt; push Not at hlt
      have hm_ne0 : b.repr z₁ m ≠ 0 := Finsupp.mem_support_iff.mp (Finset.mem_coe.mp hm)
      have hdisj := hS₀_disj m hmS₀
      have hne_i : (⟨i, hi0⟩ : Fin n) ≠ m := Fin.ne_of_val_ne hdisj.1.symm
      have hne_i1 : (⟨i + 1, hi1⟩ : Fin n) ≠ m := Fin.ne_of_val_ne hdisj.2.1.symm
      have hzm := hz_supp m hlt
      rw [zero_smul, add_zero] at hzm
      simp only [map_add, map_sub, map_smul, Finsupp.add_apply, Finsupp.sub_apply,
        Finsupp.smul_apply, smul_eq_mul, b.repr_self, Finsupp.single_eq_of_ne' hne_i,
        Finsupp.single_eq_of_ne' hne_i1, sub_self, mul_zero, add_zero] at hzm
      exact hm_ne0 hzm
    rw [zero_smul, add_zero]
    exact Submodule.mem_sup.mpr ⟨z₁, (mem_span_image_iff_support_subset b S₀' z₁).mpr hz₁_sub,
      c₁ • (b ⟨i, hi0⟩ - b ⟨i + 1, hi1⟩),
      Submodule.smul_mem _ _ (Submodule.subset_span rfl), rfl⟩
  have hsupp_lt_j : ∀ {r : ℕ} (hr : r < j) (m : Fin n), j ≤ m.val →
      b.repr (b ⟨r, by omega⟩ * b ⟨r, by omega⟩) m = 0 := by
    intro r hr m hm
    rw [basis_repr_mul_self_eq_row, Matrix.row_apply]
    rcases hblocks.2.1 ⟨r, by omega⟩ m (by dsimp; omega) with ⟨s, hs, hs0, hms⟩ | hz
    · exfalso; dsimp at hs0 hms
      have hs1_not : s + 1 ∉ starts := (hblocks.1 s hs).2
      have hjs : s + 1 = j := by omega
      exact hs1_not (hjs ▸ hj_in)
    · exact hz
  have hsq_bas : ∀ s ∈ S₀', b s * b s ∈ Mcore := fun s hs ↦ by
    have hbs_in_U : b s ∈ U := by
      change b s ∈ U.toSubmodule; rw [hU]
      exact Submodule.mem_sup_left (Submodule.subset_span ⟨s, hs.1, rfl⟩)
    exact hmem_core (U.mul_mem hbs_in_U hbs_in_U) (hsupp_lt_j hs.2)
  have hsq_sub : (b ⟨i, hi0⟩ - b ⟨i + 1, hi1⟩) *
      (b ⟨i, hi0⟩ - b ⟨i + 1, hi1⟩) ∈ Mcore := by
    have hsub_in_U : b ⟨i, hi0⟩ - b ⟨i + 1, hi1⟩ ∈ U := by
      change _ ∈ U.toSubmodule; rw [hU]
      exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_insert _ _))
    have h01 : b ⟨i, hi0⟩ * b ⟨i + 1, hi1⟩ = 0 :=
      hb _ _ (Fin.ne_of_val_ne (by dsimp; omega))
    have h10 : b ⟨i + 1, hi1⟩ * b ⟨i, hi0⟩ = 0 :=
      hb _ _ (Fin.ne_of_val_ne (by dsimp; omega))
    have hsq : (b ⟨i, hi0⟩ - b ⟨i + 1, hi1⟩) * (b ⟨i, hi0⟩ - b ⟨i + 1, hi1⟩) =
        b ⟨i, hi0⟩ * b ⟨i, hi0⟩ + b ⟨i + 1, hi1⟩ * b ⟨i + 1, hi1⟩ := by
      rw [sub_mul, mul_sub, mul_sub, h01, h10, sub_zero, zero_sub, sub_neg_eq_add]
    refine hmem_core (U.mul_mem hsub_in_U hsub_in_U) fun m hm ↦ ?_
    rw [hsq, map_add, Finsupp.add_apply, hsupp_lt_j hij m hm, hsupp_lt_j hij1 m hm, add_zero]
  have hsq_pair : ∀ {δ : K}, δ = ε ∨ δ = -ε →
      (b ⟨j, hj0⟩ + δ • b ⟨j + 1, hj1⟩) *
        (b ⟨j, hj0⟩ + δ • b ⟨j + 1, hj1⟩) ∈ Mcore := by
    intro δ hδ
    have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
    have hδ2 : δ * δ = 1 := by rcases hδ with rfl | rfl <;> simp [hε2]
    have h01 : b ⟨j, hj0⟩ * b ⟨j + 1, hj1⟩ = 0 :=
      hb _ _ (Fin.ne_of_val_ne (by dsimp; omega))
    have h10 : b ⟨j + 1, hj1⟩ * b ⟨j, hj0⟩ = 0 :=
      hb _ _ (Fin.ne_of_val_ne (by dsimp; omega))
    have hsq_eq : (b ⟨j, hj0⟩ + δ • b ⟨j + 1, hj1⟩) *
        (b ⟨j, hj0⟩ + δ • b ⟨j + 1, hj1⟩) =
        b ⟨j, hj0⟩ * b ⟨j, hj0⟩ + b ⟨j + 1, hj1⟩ * b ⟨j + 1, hj1⟩ := by
      simp only [add_mul, mul_add, mul_smul_comm, smul_mul_assoc, h01, h10, smul_smul, hδ2,
        one_smul, smul_zero, add_zero, zero_add]
    have hpos_in_U : b ⟨j, hj0⟩ + ε • b ⟨j + 1, hj1⟩ ∈ U := by
      change _ ∈ U.toSubmodule; rw [hU]
      exact Submodule.mem_sup_right (Submodule.subset_span (Or.inr rfl))
    have hsq_pos : (b ⟨j, hj0⟩ + ε • b ⟨j + 1, hj1⟩) *
        (b ⟨j, hj0⟩ + ε • b ⟨j + 1, hj1⟩) =
        b ⟨j, hj0⟩ * b ⟨j, hj0⟩ + b ⟨j + 1, hj1⟩ * b ⟨j + 1, hj1⟩ := by
      simp only [add_mul, mul_add, mul_smul_comm, smul_mul_assoc, h01, h10, smul_smul, hε2,
        one_smul, smul_zero, add_zero, zero_add]
    rw [hsq_eq, ← hsq_pos]
    refine hmem_core (U.mul_mem hpos_in_U hpos_in_U) fun m hm ↦ ?_
    rw [hsq_pos, map_add, Finsupp.add_apply, basis_repr_mul_self_eq_row,
      basis_repr_mul_self_eq_row, Matrix.row_apply, Matrix.row_apply]
    obtain ⟨_, m00, m01, m10, m11⟩ := hblocks.2.2.1 ⟨j, hj0⟩ hj_in
    have hj1_not : j + 1 ∉ starts := (hblocks.1 j hj_in).2
    by_cases hmj : m.val = j
    · rw [show m = ⟨j, hj0⟩ from Fin.ext hmj, m00, m10, add_neg_cancel]
    · by_cases hmj1 : m.val = j + 1
      · rw [show m = ⟨j + 1, hj1⟩ from Fin.ext hmj1, m01, m11, add_neg_cancel]
      · rcases hblocks.2.1 ⟨j, hj0⟩ m (by dsimp; omega) with ⟨s, _, hs0, hs1⟩ | hz0
        · exfalso; dsimp at hs0 hs1; exact hmj1 (by omega)
        · rcases hblocks.2.1 ⟨j + 1, hj1⟩ m (by dsimp; omega) with ⟨s, hs, hs1, _⟩ | hz1
          · exfalso; dsimp at hs1; exact hj1_not (hs1 ▸ hs)
          · rw [hz0, hz1, add_zero]
  let Upos : NonUnitalSubalgebra K A :=
    makePairSubalg b hb hi0 hi1 hj0 hj1 hS₀'_disj hij1 ε hsq_bas hsq_sub
      (hsq_pair (Or.inl rfl))
  let Uneg : NonUnitalSubalgebra K A :=
    makePairSubalg b hb hi0 hi1 hj0 hj1 hS₀'_disj hij1 (-ε) hsq_bas hsq_sub
      (hsq_pair (Or.inr rfl))
  have hqi_all := ((isModularLattice_subalgebra_tfae K A hsolv).out 1 3).mp hmod
  have hqi : IsQuasiIdeal K Upos := hqi_all Upos
  have hsup_eq : (Upos ⊔ Uneg).toSubmodule = Upos.toSubmodule ⊔ Uneg.toSubmodule := hqi Uneg
  have hv_pos : b ⟨j, hj0⟩ + ε • b ⟨j + 1, hj1⟩ ∈ Upos ⊔ Uneg :=
    NonUnitalAlgebra.mem_sup_left (Submodule.mem_sup_right (Submodule.subset_span (Or.inr rfl)))
  have hv_neg : b ⟨j, hj0⟩ + (-ε) • b ⟨j + 1, hj1⟩ ∈ Upos ⊔ Uneg :=
    NonUnitalAlgebra.mem_sup_right (Submodule.mem_sup_right (Submodule.subset_span (Or.inr rfl)))
  have hε_ne : ε ≠ 0 := by rcases hε with rfl | rfl <;> simp
  have hbj : b ⟨j, hj0⟩ ∈ Upos ⊔ Uneg := by
    have hsum : b ⟨j, hj0⟩ =
        (2 : K)⁻¹ • ((b ⟨j, hj0⟩ + ε • b ⟨j + 1, hj1⟩) +
          (b ⟨j, hj0⟩ + (-ε) • b ⟨j + 1, hj1⟩)) := by
      have hid : (b ⟨j, hj0⟩ + ε • b ⟨j + 1, hj1⟩) +
          (b ⟨j, hj0⟩ + (-ε) • b ⟨j + 1, hj1⟩) = (2 : K) • b ⟨j, hj0⟩ := by
        rw [two_smul, neg_smul]; abel
      rw [hid, inv_smul_smul₀ h2ne]
    rw [hsum]
    exact (Upos ⊔ Uneg).smul_mem _ ((Upos ⊔ Uneg).add_mem hv_pos hv_neg)
  have hbj1 : b ⟨j + 1, hj1⟩ ∈ Upos ⊔ Uneg := by
    have hdiff : b ⟨j + 1, hj1⟩ =
        (2 * ε)⁻¹ • ((b ⟨j, hj0⟩ + ε • b ⟨j + 1, hj1⟩) -
          (b ⟨j, hj0⟩ + (-ε) • b ⟨j + 1, hj1⟩)) := by
      have hid : (b ⟨j, hj0⟩ + ε • b ⟨j + 1, hj1⟩) -
          (b ⟨j, hj0⟩ + (-ε) • b ⟨j + 1, hj1⟩) = (2 * ε) • b ⟨j + 1, hj1⟩ := by
        rw [neg_smul, two_mul, add_smul]; abel
      rw [hid, inv_smul_smul₀ (mul_ne_zero h2ne hε_ne)]
    rw [hdiff]
    exact (Upos ⊔ Uneg).smul_mem _ ((Upos ⊔ Uneg).sub_mem hv_pos hv_neg)
  have hproj_in : ∀ {z : A}, z ∈ Upos.toSubmodule ⊔ Uneg.toSubmodule →
      pairProj b ⟨i, hi0⟩ ⟨i + 1, hi1⟩ z ∈
        Submodule.span K {b ⟨i, hi0⟩ - b ⟨i + 1, hi1⟩} := by
    intro z hz
    rw [pairProj_mem_span_sub_iff b (Fin.ne_of_val_ne (by dsimp; omega))]
    have hzero_gen : ∀ {δ : K}, ∀ w ∈ Submodule.span K (b '' S₀') ⊔
        Submodule.span K {b ⟨i, hi0⟩ - b ⟨i + 1, hi1⟩,
          b ⟨j, hj0⟩ + δ • b ⟨j + 1, hj1⟩},
        b.repr w ⟨i, hi0⟩ + b.repr w ⟨i + 1, hi1⟩ = 0 := by
      intro δ w hw
      rcases Submodule.mem_sup.mp hw with ⟨w₁, hw₁, w₂, hw₂, rfl⟩
      have h1 : b.repr w₁ ⟨i, hi0⟩ + b.repr w₁ ⟨i + 1, hi1⟩ = 0 := by
        refine Submodule.span_induction (p := fun y _ ↦
            b.repr y ⟨i, hi0⟩ + b.repr y ⟨i + 1, hi1⟩ = 0)
          ?_ (by simp) (fun _ _ _ _ ha hb' ↦ by
            simp only [map_add, Finsupp.add_apply]; linear_combination ha + hb')
          (fun c _ _ ha ↦ by
            simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]; linear_combination c * ha) hw₁
        rintro _ ⟨s, hs, rfl⟩
        have hdisj := hS₀'_disj s hs
        have hf0 : s ≠ ⟨i, hi0⟩ := Fin.ne_of_val_ne hdisj.1
        have hf1 : s ≠ ⟨i + 1, hi1⟩ := Fin.ne_of_val_ne hdisj.2.1
        simp [b.repr_self, Finsupp.single_eq_of_ne' hf0, Finsupp.single_eq_of_ne' hf1]
      have h2 : b.repr w₂ ⟨i, hi0⟩ + b.repr w₂ ⟨i + 1, hi1⟩ = 0 := by
        rcases Submodule.mem_span_pair.mp hw₂ with ⟨c₁, c₂, rfl⟩
        have hf01 : (⟨i, hi0⟩ : Fin n) ≠ ⟨i + 1, hi1⟩ := Fin.ne_of_val_ne (by dsimp; omega)
        have hf10 : (⟨i + 1, hi1⟩ : Fin n) ≠ ⟨i, hi0⟩ := hf01.symm
        have hfj0 : (⟨j, hj0⟩ : Fin n) ≠ ⟨i, hi0⟩ := Fin.ne_of_val_ne (by dsimp; omega)
        have hfj1 : (⟨j, hj0⟩ : Fin n) ≠ ⟨i + 1, hi1⟩ := Fin.ne_of_val_ne (by dsimp; omega)
        have hfj'0 : (⟨j + 1, hj1⟩ : Fin n) ≠ ⟨i, hi0⟩ := Fin.ne_of_val_ne (by dsimp; omega)
        have hfj'1 : (⟨j + 1, hj1⟩ : Fin n) ≠ ⟨i + 1, hi1⟩ := Fin.ne_of_val_ne (by dsimp; omega)
        simp only [map_add, map_sub, map_smul, Finsupp.add_apply, Finsupp.sub_apply,
          Finsupp.smul_apply, smul_eq_mul, b.repr_self, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne' hf01, Finsupp.single_eq_of_ne' hf10,
          Finsupp.single_eq_of_ne' hfj0, Finsupp.single_eq_of_ne' hfj1,
          Finsupp.single_eq_of_ne' hfj'0, Finsupp.single_eq_of_ne' hfj'1]
        ring
      simp only [map_add, Finsupp.add_apply]
      linear_combination h1 + h2
    rcases Submodule.mem_sup.mp hz with ⟨z₁, hz₁, z₂, hz₂, rfl⟩
    simp only [map_add, Finsupp.add_apply]
    linear_combination hzero_gen z₁ hz₁ + hzero_gen z₂ hz₂
  rcases hproj with hnot0 | hnot1
  · apply hnot0
    apply hproj_in
    rw [← hsup_eq]
    exact (Upos ⊔ Uneg).mul_mem hbj hbj
  · apply hnot1
    apply hproj_in
    rw [← hsup_eq]
    exact (Upos ⊔ Uneg).mul_mem hbj1 hbj1

end Necessity

/-! ### 2. Literal Corollary 6.11 counterexample and sharp equivalence -/

section Corollary611

/-- Under `IsBlockLowerTriangularWithBlocks`, the literal `main.tex:868` condition
`ForbiddenSubalgConditionLiteral` (using un-squared `e_j, e_{j+1}`) is always false. -/
theorem not_forbiddenSubalgConditionLiteral_of_blockNormalForm {K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A]
    {n : ℕ} (b : Module.Basis (Fin n) K A) {starts : Finset ℕ}
    (hblocks : IsBlockLowerTriangularWithBlocks (structureMatrix b) starts) :
    ¬ ForbiddenSubalgConditionLiteral b := by
  have hstarts : twoByTwoBlockStarts (structureMatrix b) = starts :=
    twoByTwoBlockStarts_eq_of_isBlockLowerTriangularWithBlocks hblocks
  rintro ⟨i, j, hi1, hj1, hij, hi_s, hj_s, _, _, _, hor⟩
  have hi_in : i ∈ starts := hstarts ▸ hi_s
  have hj_in : j ∈ starts := hstarts ▸ hj_s
  have hi1_not : i + 1 ∉ starts := (hblocks.1 i hi_in).2
  have hij1 : i + 1 < j := by
    have hne : i + 1 ≠ j := fun h ↦ hi1_not (h ▸ hj_in)
    omega
  rcases hor with hnot0 | hnot1
  · apply hnot0
    rw [pairProj_basis_of_ne b (Fin.ne_of_val_ne (by dsimp; omega))
      (Fin.ne_of_val_ne (by dsimp; omega))]
    exact Submodule.zero_mem _
  · apply hnot1
    rw [pairProj_basis_of_ne b (Fin.ne_of_val_ne (by dsimp; omega))
      (Fin.ne_of_val_ne (by dsimp; omega))]
    exact Submodule.zero_mem _

private theorem remark69_isBlockLowerTriangularWithBlocks (K : Type*) [Field K] :
    IsBlockLowerTriangularWithBlocks (remark69Matrix K) ({0, 2} : Finset ℕ) := by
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

theorem remark69_isSupersolvableMaxIndexMatrix {K : Type*} [Field K] (hchar : ringChar K ≠ 2) :
    IsSupersolvableMaxIndexMatrix (structureMatrix (stdBasis (remark69Matrix K))) := by
  have : FiniteDimensional K (OfMatrix (remark69Matrix K)) :=
    Module.Finite.equiv (ofMatrixEquiv _).symm
  refine ⟨?_, {0, 2}, ?_⟩
  · rw [rank_structureMatrix_eq_finrank_squareSubmodule (stdBasis (remark69Matrix K))
      (isNaturalBasis_stdBasis _)]
    have hsq := (hasMaxSolvabilityIndex_iff_finrank_squareSubmodule
      (isEvolutionAlgebra_ofMatrix _) (remark69_hasMaxSolvabilityIndex K hchar).isSolvable
      (by rw [finrank_ofMatrix, Fintype.card_fin]; decide)).mp
      (remark69_hasMaxSolvabilityIndex K hchar)
    rw [finrank_ofMatrix, Fintype.card_fin] at hsq
    omega
  · rw [structureMatrix_stdBasis]
    exact remark69_isBlockLowerTriangularWithBlocks K

theorem remark69_forbiddenSubalgCondition {K : Type*} [Field K] :
    ForbiddenSubalgCondition (stdBasis (remark69Matrix K)) := by
  let b := stdBasis (remark69Matrix K)
  have hstarts : twoByTwoBlockStarts (structureMatrix b) = {0, 2} := by
    rw [structureMatrix_stdBasis]
    exact twoByTwoBlockStarts_eq_of_isBlockLowerTriangularWithBlocks
      (remark69_isBlockLowerTriangularWithBlocks K)
  refine ⟨0, 2, by decide, by decide, by decide, ?_, ?_, ∅, fun _ h ↦ h.elim,
    ⟨1, Or.inl rfl, remark69Subalg1 K, ?_⟩, Or.inl ?_⟩
  · rw [hstarts]; decide
  · rw [hstarts]; decide
  · rw [remark69Subalg1_toSubmodule, Set.image_empty, Submodule.span_empty, bot_sup_eq, one_smul]
    rfl
  · rw [pairProj_mem_span_sub_iff b (by decide), basis_repr_mul_self_eq_row,
      basis_repr_mul_self_eq_row, Matrix.row_apply, Matrix.row_apply, structureMatrix_stdBasis]
    simp

/-- **Case-1 literal disproof (`Corollary 6.11`, `main.tex:868`)**: over any field `K` with
`ringChar K ≠ 2`, `OfMatrix (remark69Matrix K)` is a 4-dimensional solvable evolution algebra
with maximum index of solvability whose structure matrix is in normal form
`IsSupersolvableMaxIndexMatrix`, whose derived series has no two consecutive non-basic ideals, and
which vacuously satisfies `¬ ForbiddenSubalgConditionLiteral` (using un-squared `e_j, e_{j+1}`),
yet its subalgebra lattice is not modular. -/
theorem corollary611_literal_false {K : Type*} [Field K] (hchar : ringChar K ≠ 2) :
    ∃ (b : Module.Basis (Fin 4) K (OfMatrix (remark69Matrix K))),
      IsNaturalBasis b ∧ HasMaxSolvabilityIndex K (OfMatrix (remark69Matrix K)) ∧
      IsSupersolvableMaxIndexMatrix (structureMatrix b) ∧
      (∀ k : ℕ, IsBasicIdeal b (derivedSeries K (OfMatrix (remark69Matrix K)) k) ∨
        IsBasicIdeal b (derivedSeries K (OfMatrix (remark69Matrix K)) (k + 1))) ∧
      ¬ ForbiddenSubalgConditionLiteral b ∧
      ForbiddenSubalgCondition b ∧
      ¬ IsModularLattice (NonUnitalSubalgebra K (OfMatrix (remark69Matrix K))) := by
  refine ⟨stdBasis (remark69Matrix K), isNaturalBasis_stdBasis _,
    remark69_hasMaxSolvabilityIndex K hchar, remark69_isSupersolvableMaxIndexMatrix hchar,
    remark69_not_two_consecutive_not_isBasicIdeal K hchar, ?_,
    remark69_forbiddenSubalgCondition, remark69_not_isModularLattice K hchar⟩
  refine not_forbiddenSubalgConditionLiteral_of_blockNormalForm (starts := {0, 2})
    (stdBasis (remark69Matrix K)) ?_
  rw [structureMatrix_stdBasis]
  exact remark69_isBlockLowerTriangularWithBlocks K

/-- The literal universal equivalence in `main.tex:868` with `ForbiddenSubalgConditionLiteral` is
false over every field `K` of characteristic different from `2`. -/
theorem corollary611_literal_not_universal.{u} {K : Type u} [Field K] (hchar : ringChar K ≠ 2) :
    ¬ (∀ {A : Type u} [NonUnitalNonAssocRing A] [Module K A]
        [IsScalarTower K A A] [SMulCommClass K A A] [FiniteDimensional K A]
        {n : ℕ} (b : Module.Basis (Fin n) K A),
        IsNaturalBasis b → HasMaxSolvabilityIndex K A →
        IsSupersolvableMaxIndexMatrix (structureMatrix b) →
        (IsModularLattice (NonUnitalSubalgebra K A) ↔
          (∀ k : ℕ, IsBasicIdeal b (derivedSeries K A k) ∨
            IsBasicIdeal b (derivedSeries K A (k + 1))) ∧
          ¬ ForbiddenSubalgConditionLiteral b)) := by
  intro hall
  have : FiniteDimensional K (OfMatrix (remark69Matrix K)) :=
    Module.Finite.equiv (ofMatrixEquiv _).symm
  obtain ⟨b, hb, hmax, hsuper, hder, hlit, _, hnot_mod⟩ :=
    corollary611_literal_false (K := K) hchar
  exact hnot_mod ((hall b hb hmax hsuper).mpr ⟨hder, hlit⟩)

/-- **Repaired Corollary 6.11 (fixed normal-form basis)**: for a finite-dimensional solvable
evolution algebra `A` with maximum index of solvability over a field `K` (`ringChar K ≠ 2`) whose
structure matrix relative to a natural basis `b` satisfies `IsSupersolvableMaxIndexMatrix`,
`NonUnitalSubalgebra K A` is a modular lattice if and only if `¬ ForbiddenSubalgCondition b`. -/
theorem isModularLattice_iff_not_forbiddenSubalgCondition_of_normalForm {K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [FiniteDimensional K A] (hchar : ringChar K ≠ 2)
    (b : Module.Basis (Fin (Module.finrank K A)) K A) (hb : IsNaturalBasis b)
    (hmax : HasMaxSolvabilityIndex K A)
    (hsuper : IsSupersolvableMaxIndexMatrix (structureMatrix b)) :
    IsModularLattice (NonUnitalSubalgebra K A) ↔ ¬ ForbiddenSubalgCondition b :=
  ⟨fun hmod ↦ not_forbiddenSubalgCondition_of_isModularLattice hchar b hb hmax.isSolvable
    hsuper hmod,
   fun hforbid ↦ isModularLattice_of_not_forbiddenSubalgCondition hchar rfl b hb hmax
    hsuper hforbid⟩

/-- **Repaired Corollary 6.11 (full characterization, universal form)**: for a finite-dimensional
solvable evolution algebra `A` with maximum index of solvability over a field `K`
(`ringChar K ≠ 2`) and any natural basis `b₀`, `NonUnitalSubalgebra K A` is modular if and only if
the derived series has no two consecutive non-basic ideals relative to `b₀` and every normal-form
natural basis satisfies `¬ ForbiddenSubalgCondition`. -/
theorem isModularLattice_maxIndex_solvable_iff {K A ι : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [FiniteDimensional K A] (hchar : ringChar K ≠ 2)
    (b₀ : Module.Basis ι K A) (hb₀ : IsNaturalBasis b₀)
    (hmax : HasMaxSolvabilityIndex K A) :
    IsModularLattice (NonUnitalSubalgebra K A) ↔
      (∀ k : ℕ, IsBasicIdeal b₀ (derivedSeries K A k) ∨
        IsBasicIdeal b₀ (derivedSeries K A (k + 1))) ∧
      (∀ b : Module.Basis (Fin (Module.finrank K A)) K A,
        IsNaturalBasis b → IsSupersolvableMaxIndexMatrix (structureMatrix b) →
        ¬ ForbiddenSubalgCondition b) := by
  constructor
  · intro hmod
    refine ⟨not_two_consecutive_not_isBasicIdeal_derivedSeries_of_isModularLattice
      hchar b₀ hb₀ hmax.isSolvable hmax hmod, fun b hb hsuper ↦ ?_⟩
    exact not_forbiddenSubalgCondition_of_isModularLattice hchar b hb hmax.isSolvable
      hsuper hmod
  · rintro ⟨hder, hforbid⟩
    have htfae := isSupersolvable_maxIndex_solvable_tfae b₀ hb₀ hmax.isSolvable hmax
    obtain ⟨b, hb, hsuper⟩ := (htfae.out 3 2).mp hder
    exact isModularLattice_of_not_forbiddenSubalgCondition hchar rfl b hb hmax hsuper
      (hforbid b hb hsuper)

/-- **Repaired Corollary 6.11 (existential normal-form version matching `main.tex:860–868`)**: for
a finite-dimensional solvable evolution algebra `A` with maximum index of solvability over a field
`K` (`ringChar K ≠ 2`), `NonUnitalSubalgebra K A` is modular if and only if the derived series has
no two consecutive non-basic ideals relative to `b₀` and there exists a normal-form natural basis
`b` satisfying `¬ ForbiddenSubalgCondition b`. -/
theorem isModularLattice_maxIndex_solvable_iff_exists {K A ι : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [FiniteDimensional K A] (hchar : ringChar K ≠ 2)
    (b₀ : Module.Basis ι K A) (hb₀ : IsNaturalBasis b₀)
    (hmax : HasMaxSolvabilityIndex K A) :
    IsModularLattice (NonUnitalSubalgebra K A) ↔
      (∀ k : ℕ, IsBasicIdeal b₀ (derivedSeries K A k) ∨
        IsBasicIdeal b₀ (derivedSeries K A (k + 1))) ∧
      ∃ b : Module.Basis (Fin (Module.finrank K A)) K A,
        IsNaturalBasis b ∧ IsSupersolvableMaxIndexMatrix (structureMatrix b) ∧
        ¬ ForbiddenSubalgCondition b := by
  constructor
  · intro hmod
    have hiff := (isModularLattice_maxIndex_solvable_iff hchar b₀ hb₀ hmax).mp hmod
    have htfae := isSupersolvable_maxIndex_solvable_tfae b₀ hb₀ hmax.isSolvable hmax
    obtain ⟨b, hb, hsuper⟩ := (htfae.out 3 2).mp hiff.1
    exact ⟨hiff.1, b, hb, hsuper, hiff.2 b hb hsuper⟩
  · rintro ⟨_, b, hb, hsuper, hforbid⟩
    exact isModularLattice_of_not_forbiddenSubalgCondition hchar rfl b hb hmax hsuper hforbid

end Corollary611

end Papers.arxiv_2502_05619
end
