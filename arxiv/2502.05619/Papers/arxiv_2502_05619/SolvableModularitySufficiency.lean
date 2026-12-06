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

public import Papers.arxiv_2502_05619.SolvablePrefixPropagation

import PaperLib.Algebra.EvolutionAlgebra.Structure
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Sufficiency Direction of Modularity Characterization (`Corollary 6.11`)

Formalization of the sufficiency implication in **Corollary 6.11** (`main.tex:867–879`) of Ladra,
Páez-Guillán, and Pérez-Rodríguez, *On the subalgebra lattice of solvable evolution algebras*
(`arXiv:2502.05619`):

- `isModularLattice_of_not_forbiddenSubalgCondition`: if `A` is a finite-dimensional solvable
  evolution algebra with maximum index of solvability over a field `K` (`ringChar K ≠ 2`), its
  structure matrix relative to a natural basis `b` satisfies `IsSupersolvableMaxIndexMatrix`, and
  `¬ ForbiddenSubalgCondition b`, then every subalgebra of `A` is a quasi-ideal and hence
  `NonUnitalSubalgebra K A` is a modular lattice.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2502_05619

open EvolutionAlgebra NonAssocAlgebra

/-! ### 1. Projection containment and block-splitting identities -/

section ModularitySufficiency

private theorem pairProj_mem_span_sub_of_mem_subalgebra {K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A]
    {n : ℕ} (b : Module.Basis (Fin n) K A) {starts : Finset ℕ}
    (hblocks : IsBlockLowerTriangularWithBlocks (structureMatrix b) starts)
    {W : NonUnitalSubalgebra K A}
    {S_bas : Set (Fin n)} {S_neg : Set ℕ} {optPos : Option ℕ}
    (hSneg : ∀ r ∈ S_neg, r ∈ starts)
    (hopt : ∀ r : ℕ, optPos = some r → r ∈ starts ∧ r ∉ S_neg ∧
      (∀ s ∈ S_bas, s.val < r) ∧ (∀ t ∈ S_neg, t < r))
    (hW : W.toSubmodule =
      Submodule.span K (b '' S_bas) ⊔
      Submodule.span K {x : A | ∃ (r : ℕ) (hr : r + 1 < n), r ∈ S_neg ∧
        x = b ⟨r, by omega⟩ - b ⟨r + 1, hr⟩} ⊔
      posBlockSubmodule b optPos)
    {k i : ℕ} (hi_in : i ∈ starts) (hik : i < k) (hi1 : i + 1 < n)
    (hopt_ge : ∀ p : ℕ, optPos = some p → k ≤ p)
    (hi0_not : (⟨i, by omega⟩ : Fin n) ∉ S_bas)
    (hi1_not : (⟨i + 1, hi1⟩ : Fin n) ∉ S_bas)
    {w : A} (hw : w ∈ W.toSubmodule) :
    pairProj b ⟨i, by omega⟩ ⟨i + 1, hi1⟩ w ∈
      Submodule.span K {b ⟨i, by omega⟩ - b ⟨i + 1, hi1⟩} := by
  rw [pairProj_mem_span_sub_iff b (Fin.ne_of_val_ne (by dsimp; omega))]
  rw [hW] at hw
  rcases Submodule.mem_sup.mp hw with ⟨w₁, hw₁, w₂, hw₂, rfl⟩
  rcases Submodule.mem_sup.mp hw₁ with ⟨w₁₁, hw₁₁, w₁₂, hw₁₂, rfl⟩
  have hz11 : b.repr w₁₁ ⟨i, by omega⟩ + b.repr w₁₁ ⟨i + 1, hi1⟩ = 0 := by
    refine Submodule.span_induction (p := fun z _ ↦
        b.repr z ⟨i, by omega⟩ + b.repr z ⟨i + 1, hi1⟩ = 0)
      ?_ (by simp) (fun _ _ _ _ ha hb' ↦ by
        simp only [map_add, Finsupp.add_apply]; linear_combination ha + hb')
      (fun c _ _ ha ↦ by
        simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]; linear_combination c * ha) hw₁₁
    rintro _ ⟨s, hs, rfl⟩
    have hs0 : s ≠ ⟨i, by omega⟩ := fun h ↦ hi0_not (h ▸ hs)
    have hs1 : s ≠ ⟨i + 1, hi1⟩ := fun h ↦ hi1_not (h ▸ hs)
    simp [b.repr_self, Finsupp.single_eq_of_ne' hs0, Finsupp.single_eq_of_ne' hs1]
  have hz12 : b.repr w₁₂ ⟨i, by omega⟩ + b.repr w₁₂ ⟨i + 1, hi1⟩ = 0 := by
    refine Submodule.span_induction (p := fun z _ ↦
        b.repr z ⟨i, by omega⟩ + b.repr z ⟨i + 1, hi1⟩ = 0)
      ?_ (by simp) (fun _ _ _ _ ha hb' ↦ by
        simp only [map_add, Finsupp.add_apply]; linear_combination ha + hb')
      (fun c _ _ ha ↦ by
        simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]; linear_combination c * ha) hw₁₂
    rintro _ ⟨r, hr, hr_in, rfl⟩
    by_cases hri : r = i
    · subst hri
      have hne01 : (⟨r, by omega⟩ : Fin n) ≠ ⟨r + 1, hi1⟩ := Fin.ne_of_val_ne (by dsimp; omega)
      have hne10 : (⟨r + 1, hr⟩ : Fin n) ≠ ⟨r, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
      simp [b.repr_self, Finsupp.single_eq_of_ne' hne01, Finsupp.single_eq_of_ne' hne10]
    · have hr_s := hSneg r hr_in
      have hi1_not_starts : i + 1 ∉ starts := (hblocks.1 i hi_in).2
      have hr1_not_starts : r + 1 ∉ starts := (hblocks.1 r hr_s).2
      have hf00 : (⟨r, by omega⟩ : Fin n) ≠ ⟨i, by omega⟩ := Fin.ne_of_val_ne (by dsimp; exact hri)
      have hf01 : (⟨r, by omega⟩ : Fin n) ≠ ⟨i + 1, hi1⟩ :=
        Fin.ne_of_val_ne (fun h ↦ by dsimp at h; exact hi1_not_starts (h ▸ hr_s))
      have hf10 : (⟨r + 1, hr⟩ : Fin n) ≠ ⟨i, by omega⟩ :=
        Fin.ne_of_val_ne (fun h ↦ by dsimp at h; exact hr1_not_starts (h ▸ hi_in))
      have hf11 : (⟨r + 1, hr⟩ : Fin n) ≠ ⟨i + 1, hi1⟩ := Fin.ne_of_val_ne (by dsimp; omega)
      simp [b.repr_self, Finsupp.single_eq_of_ne' hf00, Finsupp.single_eq_of_ne' hf01,
        Finsupp.single_eq_of_ne' hf10, Finsupp.single_eq_of_ne' hf11]
  have hz2 : b.repr w₂ ⟨i, by omega⟩ + b.repr w₂ ⟨i + 1, hi1⟩ = 0 := by
    cases hopt_eq : optPos with
    | none =>
      have hw₂' : w₂ = 0 := by
        simpa only [hopt_eq, posBlockSubmodule_none, Submodule.mem_bot] using hw₂
      subst hw₂'; simp
    | some p =>
      have hp_ge := hopt_ge p hopt_eq
      have hp_s : p ∈ starts := (hopt p hopt_eq).1
      have hi1_not_s : i + 1 ∉ starts := (hblocks.1 i hi_in).2
      have hp1 : p + 1 < n := (hblocks.1 p hp_s).1
      rw [hopt_eq, posBlockSubmodule_some b hp1] at hw₂
      rcases Submodule.mem_span_singleton.mp hw₂ with ⟨c, rfl⟩
      have hf00 : (⟨p, by omega⟩ : Fin n) ≠ ⟨i, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
      have hf01 : (⟨p, by omega⟩ : Fin n) ≠ ⟨i + 1, hi1⟩ :=
        Fin.ne_of_val_ne (fun h ↦ by dsimp at h; exact hi1_not_s (h ▸ hp_s))
      have hf10 : (⟨p + 1, hp1⟩ : Fin n) ≠ ⟨i, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
      have hf11 : (⟨p + 1, hp1⟩ : Fin n) ≠ ⟨i + 1, hi1⟩ := Fin.ne_of_val_ne (by dsimp; omega)
      simp [b.repr_self, Finsupp.single_eq_of_ne' hf00, Finsupp.single_eq_of_ne' hf01,
        Finsupp.single_eq_of_ne' hf10, Finsupp.single_eq_of_ne' hf11]
  simp only [map_add, Finsupp.add_apply]
  linear_combination hz11 + hz12 + hz2

private theorem mem_pairSubalg_span_of_supp_lt {K A : Type*} [Field K] [NonUnitalNonAssocRing A]
    [Module K A] {n : ℕ} (b : Module.Basis (Fin n) K A) {i j : ℕ}
    (hij : i + 1 < j) (hj1 : j + 1 < n) {ε : K}
    {S₀ : Set (Fin n)} (hS₀ : S₀ = {s : Fin n | s.val < j ∧ s.val ≠ i ∧ s.val ≠ i + 1})
    {w : A} (hsupp : ∀ m : Fin n, j ≤ m.val → b.repr w m = 0)
    (hproj : pairProj b ⟨i, by omega⟩ ⟨i + 1, by omega⟩ w ∈
      Submodule.span K {b ⟨i, by omega⟩ - b ⟨i + 1, by omega⟩}) :
    w ∈ Submodule.span K (b '' S₀) ⊔
      Submodule.span K
        {b ⟨i, by omega⟩ - b ⟨i + 1, by omega⟩, b ⟨j, by omega⟩ + ε • b ⟨j + 1, hj1⟩} := by
  classical
  have hi1 : i + 1 < n := by omega
  have hsum_ij : b.repr w ⟨i, by omega⟩ + b.repr w ⟨i + 1, hi1⟩ = 0 :=
    (pairProj_mem_span_sub_iff b (Fin.ne_of_val_ne (by dsimp; omega)) w).mp hproj
  have hw_eq : w = (∑ m ∈ Finset.univ.filter fun m : Fin n ↦
      m.val < j ∧ m.val ≠ i ∧ m.val ≠ i + 1, b.repr w m • b m) +
      b.repr w ⟨i, by omega⟩ • (b ⟨i, by omega⟩ - b ⟨i + 1, hi1⟩) := by
    apply b.repr.injective; ext m
    rw [map_add, map_sum, map_smul, map_sub, Finsupp.add_apply,
      finsupp_finset_sum_apply_crit, Finsupp.smul_apply, Finsupp.sub_apply, Finset.sum_filter]
    simp only [map_smul, Finsupp.smul_apply, b.repr_self, smul_eq_mul]
    rw [Finset.sum_eq_single m]
    · by_cases hm_lt : m.val < j
      · by_cases hmi : m.val = i
        · have hmi_not : ¬ (m.val < j ∧ m.val ≠ i ∧ m.val ≠ i + 1) := by simp [hmi]
          have hm_eq : (⟨i, by omega⟩ : Fin n) = m := Fin.ext hmi.symm
          have hne : (⟨i + 1, hi1⟩ : Fin n) ≠ m := Fin.ne_of_val_ne (by dsimp; omega)
          simp [hmi_not, hm_eq, Finsupp.single_eq_of_ne' hne]
        · by_cases hmi1 : m.val = i + 1
          · have hmi1_not : ¬ (m.val < j ∧ m.val ≠ i ∧ m.val ≠ i + 1) := by simp [hmi1]
            have hm_eq : (⟨i + 1, hi1⟩ : Fin n) = m := Fin.ext hmi1.symm
            have hne : (⟨i, by omega⟩ : Fin n) ≠ m := Fin.ne_of_val_ne (by dsimp; omega)
            simp only [hmi1_not, ↓reduceIte, hm_eq, Finsupp.single_eq_same,
              Finsupp.single_eq_of_ne' hne, zero_add]
            have hmw : m = ⟨i + 1, hi1⟩ := hm_eq.symm
            rw [hmw]
            linear_combination hsum_ij
          · have hf0 : (⟨i, by omega⟩ : Fin n) ≠ m := Fin.ne_of_val_ne (Ne.symm hmi)
            have hf1 : (⟨i + 1, hi1⟩ : Fin n) ≠ m := Fin.ne_of_val_ne (Ne.symm hmi1)
            simp [hm_lt, hmi, hmi1, Finsupp.single_eq_of_ne' hf0, Finsupp.single_eq_of_ne' hf1]
      · have hf0 : (⟨i, by omega⟩ : Fin n) ≠ m := Fin.ne_of_val_ne (by dsimp; omega)
        have hf1 : (⟨i + 1, hi1⟩ : Fin n) ≠ m := Fin.ne_of_val_ne (by dsimp; omega)
        simp [hm_lt, Finsupp.single_eq_of_ne' hf0, Finsupp.single_eq_of_ne' hf1,
          hsupp m (Nat.le_of_not_lt hm_lt)]
    · intro t _ htm
      split_ifs <;> simp [Finsupp.single_eq_of_ne' htm]
    · intro hm_not; exact (hm_not (Finset.mem_univ m)).elim
  rw [hw_eq]
  refine Submodule.mem_sup.mpr ⟨_, Submodule.sum_mem _ fun m hm ↦ ?_, _,
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)), rfl⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, hS₀ ▸ hm, rfl⟩)

private theorem sup_toSubmodule_eq_of_mul_mem {K A : Type*} [CommRing K] [NonUnitalNonAssocRing A]
    [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    (hcomm : ∀ x y : A, x * y = y * x)
    (U V : NonUnitalSubalgebra K A)
    (hmul : ∀ u ∈ U.toSubmodule, ∀ v ∈ V.toSubmodule, u * v ∈ U.toSubmodule ⊔ V.toSubmodule) :
    (U ⊔ V).toSubmodule = U.toSubmodule ⊔ V.toSubmodule := by
  let M : NonUnitalSubalgebra K A :=
    (U.toSubmodule ⊔ V.toSubmodule).toNonUnitalSubalgebra fun {x y} hx hy ↦ by
      rcases Submodule.mem_sup.mp hx with ⟨u₁, hu₁, v₁, hv₁, rfl⟩
      rcases Submodule.mem_sup.mp hy with ⟨u₂, hu₂, v₂, hv₂, rfl⟩
      rw [add_mul, mul_add, mul_add]
      exact Submodule.add_mem _
        (Submodule.add_mem _ (Submodule.mem_sup_left (U.mul_mem hu₁ hu₂)) (hmul u₁ hu₁ v₂ hv₂))
        (Submodule.add_mem _ (by rw [hcomm]; exact hmul u₂ hu₂ v₁ hv₁)
          (Submodule.mem_sup_right (V.mul_mem hv₁ hv₂)))
  have hUV : U ⊔ V ≤ M := sup_le (fun _ hx ↦ Submodule.mem_sup_left hx)
    (fun _ hx ↦ Submodule.mem_sup_right hx)
  exact le_antisymm hUV (sup_le (show U ≤ U ⊔ V from le_sup_left)
    (show V ≤ U ⊔ V from le_sup_right))

private theorem cross_block_split_identity {K A : Type*} [Field K] [NonUnitalNonAssocRing A]
    [Module K A]
    {n : ℕ} (b : Module.Basis (Fin n) K A) (hb : IsNaturalBasis b) {starts : Finset ℕ}
    (hblocks : IsBlockLowerTriangularWithBlocks (structureMatrix b) starts)
    {k : ℕ} (hk_in : k ∈ starts) (hk1 : k + 1 < n) :
    (b ⟨k, by omega⟩ + b ⟨k + 1, hk1⟩) * (b ⟨k, by omega⟩ - b ⟨k + 1, hk1⟩) =
      (2 : K) • (b ⟨k, by omega⟩ + b ⟨k + 1, hk1⟩) -
      (b ⟨k, by omega⟩ + b ⟨k + 1, hk1⟩) * (b ⟨k, by omega⟩ + b ⟨k + 1, hk1⟩) +
      (2 : K) • (∑ m ∈ Finset.univ.filter fun m : Fin n ↦ m.val < k,
        structureMatrix b ⟨k, by omega⟩ m • b m) := by
  classical
  have h01 : b ⟨k, by omega⟩ * b ⟨k + 1, hk1⟩ = 0 := hb _ _ (Fin.ne_of_val_ne (by dsimp; omega))
  have h10 : b ⟨k + 1, hk1⟩ * b ⟨k, by omega⟩ = 0 := hb _ _ (Fin.ne_of_val_ne (by dsimp; omega))
  have hlhs : (b ⟨k, by omega⟩ + b ⟨k + 1, hk1⟩) * (b ⟨k, by omega⟩ - b ⟨k + 1, hk1⟩) =
      b ⟨k, by omega⟩ * b ⟨k, by omega⟩ - b ⟨k + 1, hk1⟩ * b ⟨k + 1, hk1⟩ := by
    rw [add_mul, mul_sub, mul_sub, h01, h10, sub_zero, zero_sub, ← sub_eq_add_neg]
  have hadd : (b ⟨k, by omega⟩ + b ⟨k + 1, hk1⟩) * (b ⟨k, by omega⟩ + b ⟨k + 1, hk1⟩) =
      b ⟨k, by omega⟩ * b ⟨k, by omega⟩ + b ⟨k + 1, hk1⟩ * b ⟨k + 1, hk1⟩ := by
    rw [add_mul, mul_add, mul_add, h01, h10, add_zero, zero_add]
  rw [hlhs, hadd]
  apply b.repr.injective; ext m
  simp only [map_sub, map_add, map_smul, map_sum, Finsupp.sub_apply, Finsupp.add_apply,
    Finsupp.smul_apply, finsupp_finset_sum_apply_crit, smul_eq_mul,
    basis_repr_mul_self_eq_row, Matrix.row_apply]
  rw [Finset.sum_filter]
  have hsum : (∑ x : Fin n, if x.val < k then
      structureMatrix b ⟨k, by omega⟩ x * b.repr (b x) m else 0) =
      if m.val < k then structureMatrix b ⟨k, by omega⟩ m else 0 := by
    rw [Finset.sum_eq_single m]
    · split_ifs with hm <;> simp [b.repr_self]
    · intro x _ hxm
      split_ifs <;> simp [b.repr_self, Finsupp.single_eq_of_ne' hxm]
    · intro hm; exact (hm (Finset.mem_univ m)).elim
  rw [hsum]
  obtain ⟨_, m00, m01, m10, m11⟩ := hblocks.2.2.1 ⟨k, by omega⟩ hk_in
  have hk1_not : k + 1 ∉ starts := (hblocks.1 k hk_in).2
  by_cases hm_lt : m.val < k
  · have hf0 : (⟨k, by omega⟩ : Fin n) ≠ m := Fin.ne_of_val_ne (by dsimp; omega)
    have hf1 : (⟨k + 1, hk1⟩ : Fin n) ≠ m := Fin.ne_of_val_ne (by dsimp; omega)
    simp only [hm_lt, ↓reduceIte, b.repr_self, Finsupp.single_eq_of_ne' hf0,
      Finsupp.single_eq_of_ne' hf1, add_zero, mul_zero]
    ring
  · by_cases hmk : m.val = k
    · have hm_eq : m = ⟨k, by omega⟩ := Fin.ext hmk
      have h10 : structureMatrix b ⟨k + 1, hk1⟩ ⟨k, by omega⟩ = -1 := by
        simpa only [Fin.val_mk] using m10
      rw [hm_eq]
      simp only [b.repr_self, Finsupp.single_apply, Fin.ext_iff, m00, h10, ↓reduceIte]
      split_ifs <;> first | omega | ring
    · by_cases hmk1 : m.val = k + 1
      · have hm_eq' : m = ⟨k + 1, hk1⟩ := Fin.ext hmk1
        have h01 : structureMatrix b ⟨k, by omega⟩ ⟨k + 1, hk1⟩ = 1 := by
          simpa only [Fin.val_mk] using m01
        have h11 : structureMatrix b ⟨k + 1, hk1⟩ ⟨k + 1, hk1⟩ = -1 := by
          simpa only [Fin.val_mk] using m11
        rw [hm_eq']
        simp only [b.repr_self, Finsupp.single_apply, Fin.ext_iff, h01, h11, ↓reduceIte]
        split_ifs <;> first | omega | ring
      · have hgt : k < m.val ∧ k + 1 < m.val := ⟨by omega, by omega⟩
        have hz0 : structureMatrix b ⟨k, by omega⟩ m = 0 := by
          rcases hblocks.2.1 ⟨k, by omega⟩ m (by dsimp; omega) with ⟨s, _, hs0, hm1⟩ | hz
          · exfalso; dsimp at hs0 hm1; omega
          · exact hz
        have hz1 : structureMatrix b ⟨k + 1, hk1⟩ m = 0 := by
          rcases hblocks.2.1 ⟨k + 1, hk1⟩ m (by dsimp; omega) with ⟨s, hs, hs1, _⟩ | hz
          · exfalso; dsimp at hs1; exact hk1_not (hs1 ▸ hs)
          · exact hz
        have hf0 : (⟨k, by omega⟩ : Fin n) ≠ m := Fin.ne_of_val_ne (by dsimp; omega)
        have hf1 : (⟨k + 1, hk1⟩ : Fin n) ≠ m := Fin.ne_of_val_ne (by dsimp; omega)
        simp only [hm_lt, ↓reduceIte, hz0, hz1, b.repr_self, Finsupp.single_eq_of_ne' hf0,
          Finsupp.single_eq_of_ne' hf1, add_zero, mul_zero, sub_self]

private theorem prefix_sum_split_blocks {K A : Type*} [Field K] [NonUnitalNonAssocRing A]
    [Module K A] {n : ℕ} (b : Module.Basis (Fin n) K A) {starts : Finset ℕ}
    (hblocks : IsBlockLowerTriangularWithBlocks (structureMatrix b) starts)
    {k : ℕ} (hk_in : k ∈ starts) (_hk1 : k + 1 < n) (x : A) :
    (∑ m ∈ Finset.univ.filter fun m : Fin n ↦ m.val < k, b.repr x m • b m) =
      (∑ m ∈ Finset.univ.filter fun m : Fin n ↦
          m.val < k ∧ m.val ∉ starts ∧ ¬ (0 < m.val ∧ m.val - 1 ∈ starts),
        b.repr x m • b m) +
      (∑ r ∈ Finset.univ.filter fun r : Fin n ↦ r.val ∈ starts ∧ r.val < k,
        if hr1 : r.val + 1 < n then pairProj b r ⟨r.val + 1, hr1⟩ x else 0) := by
  classical
  have hr_bound : ∀ r : Fin n, r.val ∈ starts → r.val < k → r.val + 1 < k := fun r hr_in hr_lt ↦ by
    have hr1_not : r.val + 1 ∉ starts := (hblocks.1 r.val hr_in).2
    have : r.val + 1 ≠ k := fun h ↦ hr1_not (h ▸ hk_in)
    omega
  apply b.repr.injective; ext m
  simp only [map_add, map_sum, Finsupp.add_apply, finsupp_finset_sum_apply_crit]
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter]
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, b.repr_self]
  have hL : (∑ x_1 : Fin n, if x_1.val < k then b.repr x x_1 *
      (Finsupp.single x_1 (1 : K)) m else 0) = if m.val < k then b.repr x m else 0 := by
    rw [Finset.sum_eq_single m]
    · split_ifs <;> simp
    · intro t _ htm; split_ifs <;> simp [Finsupp.single_eq_of_ne' htm]
    · intro hm; exact (hm (Finset.mem_univ m)).elim
  have hR1 : (∑ x_1 : Fin n, if x_1.val < k ∧ x_1.val ∉ starts ∧
        ¬ (0 < x_1.val ∧ x_1.val - 1 ∈ starts) then
      b.repr x x_1 * (Finsupp.single x_1 (1 : K)) m else 0) =
      if m.val < k ∧ m.val ∉ starts ∧ ¬ (0 < m.val ∧ m.val - 1 ∈ starts) then
        b.repr x m else 0 := by
    rw [Finset.sum_eq_single m]
    · split_ifs <;> simp
    · intro t _ htm; split_ifs <;> simp [Finsupp.single_eq_of_ne' htm]
    · intro hm; exact (hm (Finset.mem_univ m)).elim
  rw [hL, hR1]
  by_cases hm_lt : m.val < k
  · have hL' : (if m.val < k then b.repr x m else 0) = b.repr x m := by
      split_ifs; rfl
    rw [hL']
    by_cases hm_s : m.val ∈ starts
    · have hm_prev : ¬ (0 < m.val ∧ m.val - 1 ∈ starts) := fun ⟨_, hp⟩ ↦ by
        have := (hblocks.1 (m.val - 1) hp).2
        rw [show m.val - 1 + 1 = m.val by omega] at this
        exact this hm_s
      have hR1' : (if m.val < k ∧ m.val ∉ starts ∧ ¬ (0 < m.val ∧ m.val - 1 ∈ starts) then
          b.repr x m else 0) = 0 := by
        split_ifs with h
        · exact absurd hm_s h.2.1
        · rfl
      rw [hR1', zero_add, Finset.sum_eq_single m]
      · have hm1 : m.val + 1 < n := (hblocks.1 m.val hm_s).1
        have hne : (⟨m.val + 1, hm1⟩ : Fin n) ≠ m := Fin.ne_of_val_ne (by dsimp; omega)
        simp [hm_s, hm_lt, hm1, pairProj_apply, b.repr_self, Finsupp.single_eq_of_ne' hne]
      · intro r _ hrm
        split_ifs with hr hr1
        · have hne0 : r ≠ m := hrm
          have hne1 : (⟨r.val + 1, hr1⟩ : Fin n) ≠ m := fun h ↦ by
            have := congrArg Fin.val h; dsimp at this
            exact (hblocks.1 r.val hr.1).2 (this ▸ hm_s)
          simp [pairProj_apply, b.repr_self, Finsupp.single_eq_of_ne' hne0,
            Finsupp.single_eq_of_ne' hne1]
        · simp
        · simp
      · intro hm; exact (hm (Finset.mem_univ m)).elim
    · by_cases hm_prev : 0 < m.val ∧ m.val - 1 ∈ starts
      · have hR1' : (if m.val < k ∧ m.val ∉ starts ∧ ¬ (0 < m.val ∧ m.val - 1 ∈ starts) then
            b.repr x m else 0) = 0 := by
          split_ifs with h
          · exact absurd hm_prev h.2.2
          · rfl
        let p : Fin n := ⟨m.val - 1, by omega⟩
        rw [hR1', zero_add, Finset.sum_eq_single p]
        · have hp_s : p.val ∈ starts := hm_prev.2
          have hp_lt : p.val < k := by dsimp [p]; omega
          have hp1 : p.val + 1 < n := by dsimp [p]; omega
          have hp_ne : p ≠ m := Fin.ne_of_val_ne (by dsimp [p]; omega)
          have hp1_eq : (⟨p.val + 1, hp1⟩ : Fin n) = m := Fin.ext (by dsimp [p]; omega)
          simp [hp_s, hp_lt, hp1, pairProj_apply, b.repr_self, Finsupp.single_eq_of_ne' hp_ne,
            hp1_eq]
        · intro r _ hrp
          split_ifs with hr hr1
          · have hr0 : r ≠ m := fun h ↦ hm_s (h ▸ hr.1)
            have hr1_ne : (⟨r.val + 1, hr1⟩ : Fin n) ≠ m := fun h ↦ hrp (Fin.ext (by
              have := congrArg Fin.val h; dsimp [p] at this ⊢; omega))
            simp [pairProj_apply, b.repr_self, Finsupp.single_eq_of_ne' hr0,
              Finsupp.single_eq_of_ne' hr1_ne]
          · simp
          · simp
        · intro hp; exact (hp (Finset.mem_univ p)).elim
      · have hR1' : (if m.val < k ∧ m.val ∉ starts ∧ ¬ (0 < m.val ∧ m.val - 1 ∈ starts) then
            b.repr x m else 0) = b.repr x m := by
          split_ifs with h
          · rfl
          · exact absurd ⟨hm_lt, hm_s, hm_prev⟩ h
        rw [hR1', Finset.sum_eq_zero]
        · ring
        · intro r _
          split_ifs with hr hr1
          · have hr0 : r ≠ m := fun h ↦ hm_s (h ▸ hr.1)
            have hr1_ne : (⟨r.val + 1, hr1⟩ : Fin n) ≠ m := fun h ↦ by
              have hval : r.val + 1 = m.val := congrArg Fin.val h
              have hm_pos : 0 < m.val := by omega
              have hrm1 : r.val = m.val - 1 := by omega
              exact hm_prev ⟨hm_pos, hrm1 ▸ hr.1⟩
            simp [pairProj_apply, b.repr_self, Finsupp.single_eq_of_ne' hr0,
              Finsupp.single_eq_of_ne' hr1_ne]
          · simp
          · simp
  · have hL' : (if m.val < k then b.repr x m else 0) = 0 := by
      split_ifs; rfl
    have hR1' : (if m.val < k ∧ m.val ∉ starts ∧ ¬ (0 < m.val ∧ m.val - 1 ∈ starts) then
        b.repr x m else 0) = 0 := by
      split_ifs with h
      · exact absurd h.1 hm_lt
      · rfl
    rw [hL', hR1', zero_add, Finset.sum_eq_zero]
    intro r _
    split_ifs with hr hr1
    · have hrb := hr_bound r hr.1 hr.2
      have hr0 : r ≠ m := Fin.ne_of_val_ne (by dsimp; omega)
      have hr1_ne : (⟨r.val + 1, hr1⟩ : Fin n) ≠ m := Fin.ne_of_val_ne (by dsimp; omega)
      simp [pairProj_apply, b.repr_self, Finsupp.single_eq_of_ne' hr0,
        Finsupp.single_eq_of_ne' hr1_ne]
    · simp
    · simp

end ModularitySufficiency

/-! ### 2. Cross-block closure and modularity under `¬ ForbiddenSubalgCondition` -/

section CrossBlockClosure

private theorem cross_block_mul_mem_sup {K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    {n : ℕ} (b : Module.Basis (Fin n) K A) (hb : IsNaturalBasis b) {starts : Finset ℕ}
    (hblocks : IsBlockLowerTriangularWithBlocks (structureMatrix b) starts)
    (hrk : (structureMatrix b).rank = n - 1)
    (hforbid : ¬ ForbiddenSubalgCondition b)
    (W₁ W₂ : NonUnitalSubalgebra K A)
    {S_bas₁ : Set (Fin n)} {S_neg₁ : Set ℕ} {optPos₁ : Option ℕ}
    (hSneg₁ : ∀ r ∈ S_neg₁, r ∈ starts)
    (hopt₁ : ∀ r : ℕ, optPos₁ = some r → r ∈ starts ∧ r ∉ S_neg₁ ∧
      (∀ s ∈ S_bas₁, s.val < r) ∧ (∀ t ∈ S_neg₁, t < r))
    (hdisj_neg₁ : ∀ s ∈ S_bas₁, ∀ r ∈ S_neg₁, s.val ≠ r ∧ s.val ≠ r + 1)
    (hdisj_pos₁ : ∀ s ∈ S_bas₁, ∀ r : ℕ, optPos₁ = some r → s.val ≠ r ∧ s.val ≠ r + 1)
    (hW₁ : W₁.toSubmodule =
      Submodule.span K (b '' S_bas₁) ⊔
      Submodule.span K {x : A | ∃ (r : ℕ) (hr : r + 1 < n), r ∈ S_neg₁ ∧
        x = b ⟨r, by omega⟩ - b ⟨r + 1, hr⟩} ⊔
      posBlockSubmodule b optPos₁)
    {k : ℕ} (hk_in : k ∈ starts) (hk1 : k + 1 < n) (hopt₁_k : optPos₁ = some k)
    (hpos₁ : b ⟨k, by omega⟩ + b ⟨k + 1, hk1⟩ ∈ W₁) :
    (b ⟨k, by omega⟩ + b ⟨k + 1, hk1⟩) * (b ⟨k, by omega⟩ - b ⟨k + 1, hk1⟩) ∈
      W₁.toSubmodule ⊔ W₂.toSubmodule := by
  classical
  by_contra hnot_mem
  have hstarts : twoByTwoBlockStarts (structureMatrix b) = starts :=
    twoByTwoBlockStarts_eq_of_isBlockLowerTriangularWithBlocks hblocks
  have hW₁_dc : IsCanonicalNormalFormSubalgebra b starts W₁ :=
    ⟨S_bas₁, S_neg₁, optPos₁, hSneg₁, hopt₁, hdisj_neg₁, hdisj_pos₁, hW₁⟩
  have hopt_ge₁ : ∀ p : ℕ, optPos₁ = some p → k ≤ p := fun p hp ↦ by
    have heq : p = k := Option.some.inj (hp.symm.trans hopt₁_k)
    omega
  have hsum_not : (∑ m ∈ Finset.univ.filter fun m : Fin n ↦ m.val < k,
      structureMatrix b ⟨k, by omega⟩ m • b m) ∉ W₁.toSubmodule ⊔ W₂.toSubmodule := by
    intro hmem_sum
    apply hnot_mem
    rw [cross_block_split_identity b hb hblocks hk_in hk1]
    have h1 : (2 : K) • (b ⟨k, by omega⟩ + b ⟨k + 1, hk1⟩) ∈ W₁.toSubmodule ⊔ W₂.toSubmodule :=
      Submodule.mem_sup_left (W₁.smul_mem 2 hpos₁)
    have h2 : (b ⟨k, by omega⟩ + b ⟨k + 1, hk1⟩) * (b ⟨k, by omega⟩ + b ⟨k + 1, hk1⟩) ∈
        W₁.toSubmodule ⊔ W₂.toSubmodule :=
      Submodule.mem_sup_left (W₁.mul_mem hpos₁ hpos₁)
    exact Submodule.add_mem _ (Submodule.sub_mem _ h1 h2) (Submodule.smul_mem _ 2 hmem_sum)
  obtain ⟨hW₁_singles, hW₁_pairs⟩ := mem_blocks_below_of_mem_pair b hb hblocks hrk hW₁_dc
    hk_in hk1 (Or.inl rfl) (by simpa only [one_smul] using hpos₁)
  have hsum_repr : (∑ m ∈ Finset.univ.filter fun m : Fin n ↦ m.val < k,
      structureMatrix b ⟨k, by omega⟩ m • b m) =
      (∑ m ∈ Finset.univ.filter fun m : Fin n ↦ m.val < k,
        b.repr (b ⟨k, by omega⟩ * b ⟨k, by omega⟩) m • b m) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [basis_repr_mul_self_eq_row, Matrix.row_apply]
  rw [hsum_repr, prefix_sum_split_blocks b hblocks hk_in hk1] at hsum_not
  have hsing_in : (∑ m ∈ Finset.univ.filter fun m : Fin n ↦
        m.val < k ∧ m.val ∉ starts ∧ ¬ (0 < m.val ∧ m.val - 1 ∈ starts),
      b.repr (b ⟨k, by omega⟩ * b ⟨k, by omega⟩) m • b m) ∈
      W₁.toSubmodule ⊔ W₂.toSubmodule := by
    refine Submodule.sum_mem _ fun m hm ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
    exact Submodule.mem_sup_left (W₁.smul_mem _ (hW₁_singles m hm.1 hm.2.1 hm.2.2))
  have hpair_sum_not : (∑ r ∈ Finset.univ.filter fun r : Fin n ↦
        r.val ∈ starts ∧ r.val < k,
      if hr1 : r.val + 1 < n then
        pairProj b r ⟨r.val + 1, hr1⟩ (b ⟨k, by omega⟩ * b ⟨k, by omega⟩)
      else 0) ∉ W₁.toSubmodule ⊔ W₂.toSubmodule := fun hp ↦
    hsum_not (Submodule.add_mem _ hsing_in hp)
  have hex_r : ∃ r ∈ Finset.univ.filter fun r : Fin n ↦ r.val ∈ starts ∧ r.val < k,
      (if hr1 : r.val + 1 < n then
        pairProj b r ⟨r.val + 1, hr1⟩ (b ⟨k, by omega⟩ * b ⟨k, by omega⟩)
      else 0) ∉ W₁.toSubmodule ⊔ W₂.toSubmodule := by
    by_contra hall; push Not at hall
    exact hpair_sum_not (Submodule.sum_mem _ hall)
  rcases hex_r with ⟨r_fin, hr_filt, hr_not_mem⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr_filt
  set i := r_fin.val
  have hi_in : i ∈ starts := hr_filt.1
  have hik : i < k := hr_filt.2
  have hi1 : i + 1 < n := (hblocks.1 i hi_in).1
  have hproj_not_sup : pairProj b ⟨i, by omega⟩ ⟨i + 1, hi1⟩
      (b ⟨k, by omega⟩ * b ⟨k, by omega⟩) ∉ W₁.toSubmodule ⊔ W₂.toSubmodule := by
    simpa only [hi1, ↓reduceDIte] using hr_not_mem
  obtain ⟨_, hsub_i_mem⟩ := hW₁_pairs i hi_in hik
  have hproj_not_span : pairProj b ⟨i, by omega⟩ ⟨i + 1, hi1⟩
      (b ⟨k, by omega⟩ * b ⟨k, by omega⟩) ∉
      Submodule.span K {b ⟨i, by omega⟩ - b ⟨i + 1, hi1⟩} := fun hsp ↦
    hproj_not_sup (Submodule.mem_sup_left
      ((Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hsub_i_mem)) hsp))
  have hi_not_bas : (⟨i, by omega⟩ : Fin n) ∉ S_bas₁ ∧ (⟨i + 1, hi1⟩ : Fin n) ∉ S_bas₁ := by
    have hnot_either : ¬ ((⟨i, by omega⟩ : Fin n) ∈ S_bas₁ ∨ (⟨i + 1, hi1⟩ : Fin n) ∈ S_bas₁) := by
      intro hor
      obtain ⟨hs0, hs1⟩ := mem_pair_of_mem_single_below hblocks hSneg₁ hopt₁ hdisj_neg₁ hW₁
        hk_in hopt_ge₁ hi_in hik hi1 hor
      have hb0 : b ⟨i, by omega⟩ ∈ W₁.toSubmodule := by
        rw [hW₁]
        exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.subset_span ⟨_, hs0, rfl⟩))
      have hb1 : b ⟨i + 1, hi1⟩ ∈ W₁.toSubmodule := by
        rw [hW₁]
        exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.subset_span ⟨_, hs1, rfl⟩))
      apply hproj_not_sup
      rw [pairProj_apply]
      exact Submodule.mem_sup_left (W₁.add_mem (W₁.smul_mem _ hb0) (W₁.smul_mem _ hb1))
    push Not at hnot_either; exact hnot_either
  let C : Finset ℕ := starts.filter fun r ↦ i < r ∧ r ≤ k ∧
    ∃ hr1 : r + 1 < n,
      pairProj b ⟨i, by omega⟩ ⟨i + 1, hi1⟩ (b ⟨r, by omega⟩ * b ⟨r, by omega⟩) ∉
        Submodule.span K {b ⟨i, by omega⟩ - b ⟨i + 1, hi1⟩} ∨
      pairProj b ⟨i, by omega⟩ ⟨i + 1, hi1⟩ (b ⟨r + 1, hr1⟩ * b ⟨r + 1, hr1⟩) ∉
        Submodule.span K {b ⟨i, by omega⟩ - b ⟨i + 1, hi1⟩}
  have hk_in_C : k ∈ C := Finset.mem_filter.mpr ⟨hk_in, hik, le_rfl, hk1, Or.inl hproj_not_span⟩
  let j := C.min' ⟨k, hk_in_C⟩
  have hj_in_C : j ∈ C := Finset.min'_mem C ⟨k, hk_in_C⟩
  have hj_min : ∀ r ∈ C, j ≤ r := fun r hr ↦ Finset.min'_le C r hr
  rcases Finset.mem_filter.mp hj_in_C with ⟨hj_in, hij, hjk, hj1, hj_cond⟩
  have hi1_not : i + 1 ∉ starts := (hblocks.1 i hi_in).2
  have hij1 : i + 1 < j := by
    have : i + 1 ≠ j := fun h ↦ hi1_not (h ▸ hj_in)
    omega
  let S₀ : Set (Fin n) := {s : Fin n | s.val < j ∧ s.val ≠ i ∧ s.val ≠ i + 1}
  have hS₀_disj : ∀ s ∈ S₀, s.val ≠ i ∧ s.val ≠ i + 1 ∧ s.val ≠ j ∧ s.val ≠ j + 1 :=
    fun s hs ↦ by
      have hs1 : s.val < j := hs.1
      exact ⟨hs.2.1, hs.2.2, by omega, by omega⟩
  let ε : K := if j = k then 1 else -1
  have hε : ε = 1 ∨ ε = -1 := by dsimp [ε]; split_ifs <;> simp
  have hj_pair_in_W₁ : b ⟨j, by omega⟩ + ε • b ⟨j + 1, hj1⟩ ∈ W₁ := by
    dsimp [ε]
    split_ifs with hjk_eq
    · rw [show (⟨j, by omega⟩ : Fin n) = ⟨k, by omega⟩ from Fin.ext hjk_eq,
        show (⟨j + 1, hj1⟩ : Fin n) = ⟨k + 1, hk1⟩ from Fin.ext (by dsimp; omega), one_smul]
      exact hpos₁
    · obtain ⟨_, hsub_j⟩ := hW₁_pairs j hj_in (by omega)
      simpa only [neg_one_smul, ← sub_eq_add_neg] using hsub_j
  have hW₁_proj : ∀ {w : A}, w ∈ W₁.toSubmodule →
      pairProj b ⟨i, by omega⟩ ⟨i + 1, hi1⟩ w ∈
        Submodule.span K {b ⟨i, by omega⟩ - b ⟨i + 1, hi1⟩} := fun hw ↦
    pairProj_mem_span_sub_of_mem_subalgebra b hblocks hSneg₁ hopt₁ hW₁ hi_in hik hi1
      hopt_ge₁ hi_not_bas.1 hi_not_bas.2 hw
  let M₀ : Submodule K A :=
    Submodule.span K (b '' S₀) ⊔
    Submodule.span K
      {b ⟨i, by omega⟩ - b ⟨i + 1, hi1⟩, b ⟨j, by omega⟩ + ε • b ⟨j + 1, hj1⟩}
  have hsupp_of_lt_j : ∀ {r : ℕ} (hr : r < j) (m : Fin n), j ≤ m.val →
      b.repr (b ⟨r, by omega⟩ * b ⟨r, by omega⟩) m = 0 := by
    intro r hr m hm
    rw [basis_repr_mul_self_eq_row, Matrix.row_apply]
    rcases hblocks.2.1 ⟨r, by omega⟩ m (by dsimp; omega) with ⟨s, hs, hs0, hms⟩ | hz
    · exfalso; dsimp at hs0 hms
      have hs1_not : s + 1 ∉ starts := (hblocks.1 s hs).2
      have hjs : s + 1 = j := by omega
      exact hs1_not (hjs ▸ hj_in)
    · exact hz
  have hsq_bas_mem : ∀ s ∈ S₀, b s * b s ∈ M₀ := fun s hs ↦ by
    have hs_lt_j : s.val < j := hs.1
    refine mem_pairSubalg_span_of_supp_lt b hij1 hj1 rfl
      (hsupp_of_lt_j hs_lt_j) ?_
    by_cases hsi : s.val < i
    · have h0 : structureMatrix b s ⟨i, by omega⟩ = 0 := by
        rcases hblocks.2.1 s ⟨i, by omega⟩ (by dsimp; omega) with ⟨r, hr, _, hri⟩ | hz
        · exfalso; dsimp at hri
          have hr1_not : r + 1 ∉ starts := (hblocks.1 r hr).2
          exact hr1_not (hri ▸ hi_in)
        · exact hz
      have h1 : structureMatrix b s ⟨i + 1, hi1⟩ = 0 := by
        rcases hblocks.2.1 s ⟨i + 1, hi1⟩ (by dsimp; omega) with ⟨r, hr, hsr, hr1⟩ | hz
        · exfalso; dsimp at hsr hr1; omega
        · exact hz
      rw [pairProj_mem_span_sub_iff b (Fin.ne_of_val_ne (by dsimp; omega)),
        basis_repr_mul_self_eq_row, basis_repr_mul_self_eq_row, Matrix.row_apply, Matrix.row_apply,
        h0, h1, add_zero]
    · have his : i + 1 < s.val := by have := hs.2.1; have := hs.2.2; omega
      by_cases hs_in : s.val ∈ starts
      · have hs_not_C : s.val ∉ C := fun hC ↦ by have := hj_min s.val hC; omega
        have hs1 : s.val + 1 < n := (hblocks.1 s.val hs_in).1
        by_contra hnot
        exact hs_not_C (Finset.mem_filter.mpr
          ⟨hs_in, by omega, by omega, hs1, Or.inl hnot⟩)
      · by_cases hs_prev : 0 < s.val ∧ s.val - 1 ∈ starts
        · let r := s.val - 1
          have hr_in : r ∈ starts := hs_prev.2
          have hr1 : r + 1 < n := by dsimp [r]; omega
          have hr_not_C : r ∉ C := fun hC ↦ by
            have := hj_min r hC; dsimp [r] at this; omega
          have hs_eq : (⟨r + 1, hr1⟩ : Fin n) = s := Fin.ext (by dsimp [r]; omega)
          by_contra hnot
          exact hr_not_C (Finset.mem_filter.mpr
            ⟨hr_in, by dsimp [r]; omega, by dsimp [r]; omega, hr1, Or.inr (hs_eq ▸ hnot)⟩)
        · have hb_s_mem : b s ∈ W₁.toSubmodule := hW₁_singles s (by omega) hs_in hs_prev
          exact hW₁_proj (W₁.mul_mem hb_s_mem hb_s_mem)
  have hsq_sub_mem : (b ⟨i, by omega⟩ - b ⟨i + 1, hi1⟩) *
      (b ⟨i, by omega⟩ - b ⟨i + 1, hi1⟩) ∈ M₀ := by
    have h01 : b ⟨i, by omega⟩ * b ⟨i + 1, hi1⟩ = 0 := hb _ _ (Fin.ne_of_val_ne (by dsimp; omega))
    have h10 : b ⟨i + 1, hi1⟩ * b ⟨i, by omega⟩ = 0 := hb _ _ (Fin.ne_of_val_ne (by dsimp; omega))
    have hsq : (b ⟨i, by omega⟩ - b ⟨i + 1, hi1⟩) * (b ⟨i, by omega⟩ - b ⟨i + 1, hi1⟩) =
        b ⟨i, by omega⟩ * b ⟨i, by omega⟩ + b ⟨i + 1, hi1⟩ * b ⟨i + 1, hi1⟩ := by
      rw [sub_mul, mul_sub, mul_sub, h01, h10, sub_zero, zero_sub, sub_neg_eq_add]
    refine mem_pairSubalg_span_of_supp_lt b hij1 hj1 rfl ?_
      (hW₁_proj (W₁.mul_mem hsub_i_mem hsub_i_mem))
    intro m hm
    rw [hsq, map_add, Finsupp.add_apply]
    have hm0 := hsupp_of_lt_j (r := i) (by omega) m hm
    have hm1 := hsupp_of_lt_j (r := i + 1) hij1 m hm
    rw [hm0, hm1, add_zero]
  have hsq_j_mem : (b ⟨j, by omega⟩ + ε • b ⟨j + 1, hj1⟩) *
      (b ⟨j, by omega⟩ + ε • b ⟨j + 1, hj1⟩) ∈ M₀ := by
    have hε2 : ε * ε = 1 := by rcases hε with hε1 | hε1 <;> rw [hε1] <;> norm_num
    have h01 : b ⟨j, by omega⟩ * b ⟨j + 1, hj1⟩ = 0 := hb _ _ (Fin.ne_of_val_ne (by dsimp; omega))
    have h10 : b ⟨j + 1, hj1⟩ * b ⟨j, by omega⟩ = 0 := hb _ _ (Fin.ne_of_val_ne (by dsimp; omega))
    have hsq : (b ⟨j, by omega⟩ + ε • b ⟨j + 1, hj1⟩) *
        (b ⟨j, by omega⟩ + ε • b ⟨j + 1, hj1⟩) =
        b ⟨j, by omega⟩ * b ⟨j, by omega⟩ + b ⟨j + 1, hj1⟩ * b ⟨j + 1, hj1⟩ := by
      simp only [add_mul, mul_add, mul_smul_comm, smul_mul_assoc, h01, h10, smul_smul, hε2,
        one_smul, smul_zero, add_zero, zero_add]
    refine mem_pairSubalg_span_of_supp_lt b hij1 hj1 rfl ?_
      (hW₁_proj (W₁.mul_mem hj_pair_in_W₁ hj_pair_in_W₁))
    intro m hm
    rw [hsq, map_add, Finsupp.add_apply, basis_repr_mul_self_eq_row, basis_repr_mul_self_eq_row,
      Matrix.row_apply, Matrix.row_apply]
    obtain ⟨_, m00, m01, m10, m11⟩ := hblocks.2.2.1 ⟨j, by omega⟩ hj_in
    have hj1_not : j + 1 ∉ starts := (hblocks.1 j hj_in).2
    by_cases hmj : m.val = j
    · rw [show m = ⟨j, by omega⟩ from Fin.ext hmj, m00, m10, add_neg_cancel]
    · by_cases hmj1 : m.val = j + 1
      · rw [show m = ⟨j + 1, hj1⟩ from Fin.ext hmj1, m01, m11, add_neg_cancel]
      · rcases hblocks.2.1 ⟨j, by omega⟩ m (by dsimp; omega) with ⟨s, _, hs0, hs1⟩ | hz0
        · exfalso; dsimp at hs0 hs1; exact hmj1 (by omega)
        · rcases hblocks.2.1 ⟨j + 1, hj1⟩ m (by dsimp; omega) with ⟨s, hs, hs1, _⟩ | hz1
          · exfalso; dsimp at hs1; exact hj1_not (hs1 ▸ hs)
          · rw [hz0, hz1, add_zero]
  have hM₀_mul : ∀ {x y : A}, x ∈ M₀ → y ∈ M₀ → x * y ∈ M₀ := by
    have hmul_bas : ∀ {s : Fin n}, s ∈ S₀ → ∀ {y : A}, y ∈ M₀ → b s * y ∈ M₀ := by
      intro s hs y hy
      rcases Submodule.mem_sup.mp hy with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
      rw [mul_add]
      refine Submodule.add_mem _ ?_ ?_
      · refine Submodule.span_induction (p := fun z _ ↦ b s * z ∈ M₀)
          ?_ (by rw [mul_zero]; exact M₀.zero_mem)
          (fun _ _ _ _ ha hb' ↦ by rw [mul_add]; exact M₀.add_mem ha hb')
          (fun c _ _ ha ↦ by rw [mul_smul_comm]; exact M₀.smul_mem c ha) hy₁
        rintro _ ⟨t, ht, rfl⟩
        by_cases hst : s = t
        · subst hst; exact hsq_bas_mem s hs
        · rw [hb s t hst]; exact M₀.zero_mem
      · rcases Submodule.mem_span_pair.mp hy₂ with ⟨c₁, c₂, rfl⟩
        have hdisj := hS₀_disj s hs
        have hsi : b s * (b ⟨i, by omega⟩ - b ⟨i + 1, hi1⟩) = 0 := by
          rw [mul_sub, hb _ _ (Fin.ne_of_val_ne hdisj.1), hb _ _ (Fin.ne_of_val_ne hdisj.2.1),
            sub_zero]
        have hsj : b s * (b ⟨j, by omega⟩ + ε • b ⟨j + 1, hj1⟩) = 0 := by
          rw [mul_add, mul_smul_comm, hb _ _ (Fin.ne_of_val_ne hdisj.2.2.1),
            hb _ _ (Fin.ne_of_val_ne hdisj.2.2.2), smul_zero, add_zero]
        rw [mul_add, mul_smul_comm, mul_smul_comm, hsi, hsj, smul_zero, smul_zero, add_zero]
        exact M₀.zero_mem
    have hmul_sub : ∀ {y : A}, y ∈ M₀ → (b ⟨i, by omega⟩ - b ⟨i + 1, hi1⟩) * y ∈ M₀ := by
      intro y hy
      rcases Submodule.mem_sup.mp hy with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
      rw [mul_add]
      refine Submodule.add_mem _ ?_ ?_
      · refine Submodule.span_induction
          (p := fun z _ ↦ (b ⟨i, by omega⟩ - b ⟨i + 1, hi1⟩) * z ∈ M₀)
          ?_ (by rw [mul_zero]; exact M₀.zero_mem)
          (fun _ _ _ _ ha hb' ↦ by rw [mul_add]; exact M₀.add_mem ha hb')
          (fun c _ _ ha ↦ by rw [mul_smul_comm]; exact M₀.smul_mem c ha) hy₁
        rintro _ ⟨t, ht, rfl⟩
        rw [hb.comm]; exact hmul_bas ht (Submodule.mem_sup_right
          (Submodule.subset_span (Set.mem_insert _ _)))
      · rcases Submodule.mem_span_pair.mp hy₂ with ⟨c₁, c₂, rfl⟩
        have hij_mul : (b ⟨i, by omega⟩ - b ⟨i + 1, hi1⟩) *
            (b ⟨j, by omega⟩ + ε • b ⟨j + 1, hj1⟩) = 0 := by
          rw [sub_mul, mul_add, mul_add, mul_smul_comm, mul_smul_comm,
            hb _ _ (Fin.ne_of_val_ne (by dsimp; omega)),
            hb _ _ (Fin.ne_of_val_ne (by dsimp; omega)),
            hb _ _ (Fin.ne_of_val_ne (by dsimp; omega)),
            hb _ _ (Fin.ne_of_val_ne (by dsimp; omega)),
            smul_zero, add_zero, sub_zero]
        rw [mul_add, mul_smul_comm, mul_smul_comm, hij_mul, smul_zero, add_zero]
        exact M₀.smul_mem _ hsq_sub_mem
    have hmul_j : ∀ {y : A}, y ∈ M₀ → (b ⟨j, by omega⟩ + ε • b ⟨j + 1, hj1⟩) * y ∈ M₀ := by
      intro y hy
      rcases Submodule.mem_sup.mp hy with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
      rw [mul_add]
      refine Submodule.add_mem _ ?_ ?_
      · refine Submodule.span_induction
          (p := fun z _ ↦ (b ⟨j, by omega⟩ + ε • b ⟨j + 1, hj1⟩) * z ∈ M₀)
          ?_ (by rw [mul_zero]; exact M₀.zero_mem)
          (fun _ _ _ _ ha hb' ↦ by rw [mul_add]; exact M₀.add_mem ha hb')
          (fun c _ _ ha ↦ by rw [mul_smul_comm]; exact M₀.smul_mem c ha) hy₁
        rintro _ ⟨t, ht, rfl⟩
        rw [hb.comm]; exact hmul_bas ht (Submodule.mem_sup_right
          (Submodule.subset_span (Or.inr rfl)))
      · rcases Submodule.mem_span_pair.mp hy₂ with ⟨c₁, c₂, rfl⟩
        have hji_mul : (b ⟨j, by omega⟩ + ε • b ⟨j + 1, hj1⟩) *
            (b ⟨i, by omega⟩ - b ⟨i + 1, hi1⟩) = 0 := by
          rw [add_mul, mul_sub, mul_sub, smul_mul_assoc, smul_mul_assoc,
            hb _ _ (Fin.ne_of_val_ne (by dsimp; omega)),
            hb _ _ (Fin.ne_of_val_ne (by dsimp; omega)),
            hb _ _ (Fin.ne_of_val_ne (by dsimp; omega)),
            hb _ _ (Fin.ne_of_val_ne (by dsimp; omega)),
            smul_zero, sub_zero, add_zero]
        rw [mul_add, mul_smul_comm, mul_smul_comm, hji_mul, smul_zero, zero_add]
        exact M₀.smul_mem _ hsq_j_mem
    intro x y hx hy
    rcases Submodule.mem_sup.mp hx with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
    rw [add_mul]
    refine Submodule.add_mem _ ?_ ?_
    · refine Submodule.span_induction (p := fun z _ ↦ z * y ∈ M₀)
        ?_ (by rw [zero_mul]; exact M₀.zero_mem)
        (fun _ _ _ _ ha hb' ↦ by rw [add_mul]; exact M₀.add_mem ha hb')
        (fun c _ _ ha ↦ by rw [smul_mul_assoc]; exact M₀.smul_mem c ha) hx₁
      rintro _ ⟨s, hs, rfl⟩
      exact hmul_bas hs hy
    · rcases Submodule.mem_span_pair.mp hx₂ with ⟨c₁, c₂, rfl⟩
      rw [add_mul, smul_mul_assoc, smul_mul_assoc]
      exact M₀.add_mem (M₀.smul_mem _ (hmul_sub hy)) (M₀.smul_mem _ (hmul_j hy))
  let U₀ : NonUnitalSubalgebra K A := M₀.toNonUnitalSubalgebra fun _ _ hx hy ↦ hM₀_mul hx hy
  exact hforbid ⟨i, j, hi1, hj1, hij, hstarts.symm ▸ hi_in, hstarts.symm ▸ hj_in,
    S₀, hS₀_disj, ⟨ε, hε, U₀, rfl⟩, hj_cond⟩

private theorem mul_gen_mem_sup_of_not_forbiddenSubalgCondition {K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [FiniteDimensional K A] (hchar : ringChar K ≠ 2)
    {n : ℕ} (hdim : Module.finrank K A = n)
    (b : Module.Basis (Fin n) K A) (hb : IsNaturalBasis b)
    (hmax : HasMaxSolvabilityIndex K A) {starts : Finset ℕ}
    (hblocks : IsBlockLowerTriangularWithBlocks (structureMatrix b) starts)
    (hrk : (structureMatrix b).rank = n - 1)
    (hforbid : ¬ ForbiddenSubalgCondition b)
    (U V : NonUnitalSubalgebra K A) :
    ∀ u ∈ U.toSubmodule, ∀ v ∈ V.toSubmodule, u * v ∈ U.toSubmodule ⊔ V.toSubmodule := by
  classical
  have hU_dc := subalgebra_structure_of_blockNormalForm hchar n hdim b hb hmax hblocks U
  have hV_dc := subalgebra_structure_of_blockNormalForm hchar n hdim b hb hmax hblocks V
  rcases hU_dc with ⟨S_bas_U, S_neg_U, optPos_U, hSneg_U, hopt_U, hdisj_neg_U, hdisj_pos_U, hU⟩
  rcases hV_dc with ⟨S_bas_V, S_neg_V, optPos_V, hSneg_V, hopt_V, hdisj_neg_V, hdisj_pos_V, hV⟩
  have hmul_basis_right : ∀ (W₁ W₂ : NonUnitalSubalgebra K A) {s : Fin n} (hs : b s ∈ W₁)
      (y : A), b s * y ∈ W₁.toSubmodule ⊔ W₂.toSubmodule := fun W₁ _ s hs y ↦ by
    have hy_eq : b s * y = b.repr y s • (b s * b s) := by
      conv_lhs => rw [← b.sum_repr y]
      rw [Finset.mul_sum, Finset.sum_eq_single s]
      · rw [mul_smul_comm]
      · intro t _ hts; rw [mul_smul_comm, hb s t hts.symm, smul_zero]
      · intro hs'; exact (hs' (Finset.mem_univ s)).elim
    rw [hy_eq]
    exact Submodule.mem_sup_left (W₁.smul_mem _ (W₁.mul_mem hs hs))
  have hmul_neg_neg : ∀ {r q : ℕ} (hr : r + 1 < n) (hq : q + 1 < n),
      r ∈ S_neg_U → q ∈ S_neg_V →
      (b ⟨r, by omega⟩ - b ⟨r + 1, hr⟩) * (b ⟨q, by omega⟩ - b ⟨q + 1, hq⟩) ∈
        U.toSubmodule ⊔ V.toSubmodule := fun {r q} hr hq hr_in hq_in ↦ by
    by_cases hrq : r = q
    · subst hrq
      have hu : b ⟨r, by omega⟩ - b ⟨r + 1, hr⟩ ∈ U := by
        change _ ∈ U.toSubmodule; rw [hU]
        exact Submodule.mem_sup_left (Submodule.mem_sup_right
          (Submodule.subset_span ⟨r, hr, hr_in, rfl⟩))
      exact Submodule.mem_sup_left (U.mul_mem hu hu)
    · have hr_s := hSneg_U r hr_in
      have hq_s := hSneg_V q hq_in
      have hr1_not : r + 1 ∉ starts := (hblocks.1 r hr_s).2
      have hq1_not : q + 1 ∉ starts := (hblocks.1 q hq_s).2
      have h00 := hb ⟨r, by omega⟩ ⟨q, by omega⟩ (Fin.ne_of_val_ne (by dsimp; exact hrq))
      have h01 := hb ⟨r, by omega⟩ ⟨q + 1, hq⟩
        (Fin.ne_of_val_ne (fun h ↦ by dsimp at h; exact hq1_not (h ▸ hr_s)))
      have h10 := hb ⟨r + 1, hr⟩ ⟨q, by omega⟩
        (Fin.ne_of_val_ne (fun h ↦ by dsimp at h; exact hr1_not (h ▸ hq_s)))
      have h11 := hb ⟨r + 1, hr⟩ ⟨q + 1, hq⟩ (Fin.ne_of_val_ne (by dsimp; omega))
      rw [sub_mul, mul_sub, mul_sub, h00, h01, h10, h11, sub_zero, sub_self]
      exact Submodule.zero_mem _
  have hmul_pos_pos : ∀ {p q : ℕ} (hp : p + 1 < n) (hq : q + 1 < n),
      optPos_U = some p → optPos_V = some q →
      (b ⟨p, by omega⟩ + b ⟨p + 1, hp⟩) * (b ⟨q, by omega⟩ + b ⟨q + 1, hq⟩) ∈
        U.toSubmodule ⊔ V.toSubmodule := fun {p q} hp hq hp_eq hq_eq ↦ by
    by_cases hpq : p = q
    · subst hpq
      have hu : b ⟨p, by omega⟩ + b ⟨p + 1, hp⟩ ∈ U := by
        change _ ∈ U.toSubmodule; rw [hU]
        exact Submodule.mem_sup_right (by
          rw [hp_eq, posBlockSubmodule_some b hp]; exact Submodule.subset_span rfl)
      exact Submodule.mem_sup_left (U.mul_mem hu hu)
    · have hp_s := (hopt_U p hp_eq).1
      have hq_s := (hopt_V q hq_eq).1
      have hp1_not : p + 1 ∉ starts := (hblocks.1 p hp_s).2
      have hq1_not : q + 1 ∉ starts := (hblocks.1 q hq_s).2
      have h00 := hb ⟨p, by omega⟩ ⟨q, by omega⟩ (Fin.ne_of_val_ne (by dsimp; exact hpq))
      have h01 := hb ⟨p, by omega⟩ ⟨q + 1, hq⟩
        (Fin.ne_of_val_ne (fun h ↦ by dsimp at h; exact hq1_not (h ▸ hp_s)))
      have h10 := hb ⟨p + 1, hp⟩ ⟨q, by omega⟩
        (Fin.ne_of_val_ne (fun h ↦ by dsimp at h; exact hp1_not (h ▸ hq_s)))
      have h11 := hb ⟨p + 1, hp⟩ ⟨q + 1, hq⟩ (Fin.ne_of_val_ne (by dsimp; omega))
      rw [add_mul, mul_add, mul_add, h00, h01, h10, h11, add_zero, add_zero]
      exact Submodule.zero_mem _
  have hmul_pos_neg : ∀ (W₁ W₂ : NonUnitalSubalgebra K A)
      {S_bas₁ : Set (Fin n)} {S_neg₁ : Set ℕ} {optPos₁ : Option ℕ}
      (hSneg₁ : ∀ r ∈ S_neg₁, r ∈ starts)
      (hopt₁ : ∀ r : ℕ, optPos₁ = some r → r ∈ starts ∧ r ∉ S_neg₁ ∧
        (∀ s ∈ S_bas₁, s.val < r) ∧ (∀ t ∈ S_neg₁, t < r))
      (hdisj_neg₁ : ∀ s ∈ S_bas₁, ∀ r ∈ S_neg₁, s.val ≠ r ∧ s.val ≠ r + 1)
      (hdisj_pos₁ : ∀ s ∈ S_bas₁, ∀ r : ℕ, optPos₁ = some r → s.val ≠ r ∧ s.val ≠ r + 1)
      (hW₁ : W₁.toSubmodule =
        Submodule.span K (b '' S_bas₁) ⊔
        Submodule.span K {x : A | ∃ (r : ℕ) (hr : r + 1 < n), r ∈ S_neg₁ ∧
          x = b ⟨r, by omega⟩ - b ⟨r + 1, hr⟩} ⊔
        posBlockSubmodule b optPos₁)
      {S_neg₂ : Set ℕ} (hSneg₂ : ∀ r ∈ S_neg₂, r ∈ starts)
      {p q : ℕ} (hp : p + 1 < n) (hq : q + 1 < n)
      (hp_eq : optPos₁ = some p) (hq_in : q ∈ S_neg₂),
      (b ⟨p, by omega⟩ + b ⟨p + 1, hp⟩) * (b ⟨q, by omega⟩ - b ⟨q + 1, hq⟩) ∈
        W₁.toSubmodule ⊔ W₂.toSubmodule := by
    intro W₁ W₂ S_bas₁ S_neg₁ optPos₁ hSneg₁ hopt₁ hdisj_neg₁ hdisj_pos₁ hW₁ S_neg₂ hSneg₂
      p q hp hq hp_eq hq_in
    have hp_s := (hopt₁ p hp_eq).1
    have hq_s := hSneg₂ q hq_in
    by_cases hpq : p = q
    · subst hpq
      have hpos₁ : b ⟨p, by omega⟩ + b ⟨p + 1, hp⟩ ∈ W₁ := by
        change _ ∈ W₁.toSubmodule; rw [hW₁]
        exact Submodule.mem_sup_right (by
          rw [hp_eq, posBlockSubmodule_some b hp]; exact Submodule.subset_span rfl)
      exact cross_block_mul_mem_sup b hb hblocks hrk hforbid W₁ W₂
        hSneg₁ hopt₁ hdisj_neg₁ hdisj_pos₁ hW₁ hp_s hp hp_eq hpos₁
    · have hp1_not : p + 1 ∉ starts := (hblocks.1 p hp_s).2
      have hq1_not : q + 1 ∉ starts := (hblocks.1 q hq_s).2
      have h00 := hb ⟨p, by omega⟩ ⟨q, by omega⟩ (Fin.ne_of_val_ne (by dsimp; exact hpq))
      have h01 := hb ⟨p, by omega⟩ ⟨q + 1, hq⟩
        (Fin.ne_of_val_ne (fun h ↦ by dsimp at h; exact hq1_not (h ▸ hp_s)))
      have h10 := hb ⟨p + 1, hp⟩ ⟨q, by omega⟩
        (Fin.ne_of_val_ne (fun h ↦ by dsimp at h; exact hp1_not (h ▸ hq_s)))
      have h11 := hb ⟨p + 1, hp⟩ ⟨q + 1, hq⟩ (Fin.ne_of_val_ne (by dsimp; omega))
      rw [add_mul, mul_sub, mul_sub, h00, h01, h10, h11, sub_zero, add_zero]
      exact Submodule.zero_mem _
  intro u hu v hv
  rw [hU] at hu
  rcases Submodule.mem_sup.mp hu with ⟨u₁, hu₁, u₂, hu₂, rfl⟩
  rcases Submodule.mem_sup.mp hu₁ with ⟨u₁₁, hu₁₁, u₁₂, hu₁₂, rfl⟩
  rw [add_mul, add_mul]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · refine Submodule.span_induction (p := fun x _ ↦ x * v ∈ U.toSubmodule ⊔ V.toSubmodule)
      ?_ (by rw [zero_mul]; exact Submodule.zero_mem _)
      (fun _ _ _ _ ha hb' ↦ by rw [add_mul]; exact Submodule.add_mem _ ha hb')
      (fun c _ _ ha ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha) hu₁₁
    rintro _ ⟨s, hs, rfl⟩
    have hbs : b s ∈ U := by
      change _ ∈ U.toSubmodule; rw [hU]
      exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.subset_span ⟨s, hs, rfl⟩))
    exact hmul_basis_right U V hbs v
  · rw [hV] at hv
    rcases Submodule.mem_sup.mp hv with ⟨v₁, hv₁, v₂, hv₂, rfl⟩
    rcases Submodule.mem_sup.mp hv₁ with ⟨v₁₁, hv₁₁, v₁₂, hv₁₂, rfl⟩
    rw [mul_add, mul_add]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · refine Submodule.span_induction (p := fun y _ ↦ u₁₂ * y ∈ U.toSubmodule ⊔ V.toSubmodule)
        ?_ (by rw [mul_zero]; exact Submodule.zero_mem _)
        (fun _ _ _ _ ha hb' ↦ by rw [mul_add]; exact Submodule.add_mem _ ha hb')
        (fun c _ _ ha ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha) hv₁₁
      rintro _ ⟨t, ht, rfl⟩
      have hbt : b t ∈ V := by
        change _ ∈ V.toSubmodule; rw [hV]
        exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.subset_span ⟨t, ht, rfl⟩))
      rw [hb.comm, sup_comm]
      exact hmul_basis_right V U hbt u₁₂
    · refine Submodule.span_induction (p := fun x _ ↦ x * v₁₂ ∈ U.toSubmodule ⊔ V.toSubmodule)
        ?_ (by rw [zero_mul]; exact Submodule.zero_mem _)
        (fun _ _ _ _ ha hb' ↦ by rw [add_mul]; exact Submodule.add_mem _ ha hb')
        (fun c _ _ ha ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha) hu₁₂
      rintro _ ⟨r, hr, hr_in, rfl⟩
      refine Submodule.span_induction
        (p := fun y _ ↦ (b ⟨r, by omega⟩ - b ⟨r + 1, hr⟩) * y ∈ U.toSubmodule ⊔ V.toSubmodule)
        ?_ (by rw [mul_zero]; exact Submodule.zero_mem _)
        (fun _ _ _ _ ha hb' ↦ by rw [mul_add]; exact Submodule.add_mem _ ha hb')
        (fun c _ _ ha ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha) hv₁₂
      rintro _ ⟨q, hq, hq_in, rfl⟩
      exact hmul_neg_neg hr hq hr_in hq_in
    · cases hopt_V_eq : optPos_V with
      | none =>
        have hv₂' : v₂ = 0 := by
          simpa only [hopt_V_eq, posBlockSubmodule_none, Submodule.mem_bot] using hv₂
        rw [hv₂', mul_zero]; exact Submodule.zero_mem _
      | some q =>
        have hq : q + 1 < n := (hblocks.1 q (hopt_V q hopt_V_eq).1).1
        rw [hopt_V_eq, posBlockSubmodule_some b hq] at hv₂
        rcases Submodule.mem_span_singleton.mp hv₂ with ⟨c, rfl⟩
        rw [mul_smul_comm]
        refine Submodule.smul_mem _ c ?_
        refine Submodule.span_induction (p := fun x _ ↦
            x * (b ⟨q, by omega⟩ + b ⟨q + 1, hq⟩) ∈ U.toSubmodule ⊔ V.toSubmodule)
          ?_ (by rw [zero_mul]; exact Submodule.zero_mem _)
          (fun _ _ _ _ ha hb' ↦ by rw [add_mul]; exact Submodule.add_mem _ ha hb')
          (fun d _ _ ha ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ d ha) hu₁₂
        rintro _ ⟨r, hr, hr_in, rfl⟩
        rw [hb.comm, sup_comm]
        exact hmul_pos_neg V U hSneg_V hopt_V hdisj_neg_V hdisj_pos_V hV hSneg_U hq hr
          hopt_V_eq hr_in
  · cases hopt_U_eq : optPos_U with
    | none =>
      have hu₂' : u₂ = 0 := by
        simpa only [hopt_U_eq, posBlockSubmodule_none, Submodule.mem_bot] using hu₂
      rw [hu₂', zero_mul]; exact Submodule.zero_mem _
    | some p =>
      have hp : p + 1 < n := (hblocks.1 p (hopt_U p hopt_U_eq).1).1
      rw [hopt_U_eq, posBlockSubmodule_some b hp] at hu₂
      rcases Submodule.mem_span_singleton.mp hu₂ with ⟨c₁, rfl⟩
      rw [smul_mul_assoc]
      refine Submodule.smul_mem _ c₁ ?_
      rw [hV] at hv
      rcases Submodule.mem_sup.mp hv with ⟨v₁, hv₁, v₂, hv₂, rfl⟩
      rcases Submodule.mem_sup.mp hv₁ with ⟨v₁₁, hv₁₁, v₁₂, hv₁₂, rfl⟩
      rw [mul_add, mul_add]
      refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
      · refine Submodule.span_induction (p := fun y _ ↦
            (b ⟨p, by omega⟩ + b ⟨p + 1, hp⟩) * y ∈ U.toSubmodule ⊔ V.toSubmodule)
          ?_ (by rw [mul_zero]; exact Submodule.zero_mem _)
          (fun _ _ _ _ ha hb' ↦ by rw [mul_add]; exact Submodule.add_mem _ ha hb')
          (fun c _ _ ha ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha) hv₁₁
        rintro _ ⟨t, ht, rfl⟩
        have hbt : b t ∈ V := by
          change _ ∈ V.toSubmodule; rw [hV]
          exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.subset_span ⟨t, ht, rfl⟩))
        rw [hb.comm, sup_comm]
        exact hmul_basis_right V U hbt (b ⟨p, by omega⟩ + b ⟨p + 1, hp⟩)
      · refine Submodule.span_induction (p := fun y _ ↦
            (b ⟨p, by omega⟩ + b ⟨p + 1, hp⟩) * y ∈ U.toSubmodule ⊔ V.toSubmodule)
          ?_ (by rw [mul_zero]; exact Submodule.zero_mem _)
          (fun _ _ _ _ ha hb' ↦ by rw [mul_add]; exact Submodule.add_mem _ ha hb')
          (fun c _ _ ha ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha) hv₁₂
        rintro _ ⟨q, hq, hq_in, rfl⟩
        exact hmul_pos_neg U V hSneg_U hopt_U hdisj_neg_U hdisj_pos_U hU hSneg_V hp hq
          hopt_U_eq hq_in
      · cases hopt_V_eq : optPos_V with
        | none =>
          have hv₂' : v₂ = 0 := by
            simpa only [hopt_V_eq, posBlockSubmodule_none, Submodule.mem_bot] using hv₂
          rw [hv₂', mul_zero]; exact Submodule.zero_mem _
        | some q =>
          have hq : q + 1 < n := (hblocks.1 q (hopt_V q hopt_V_eq).1).1
          rw [hopt_V_eq, posBlockSubmodule_some b hq] at hv₂
          rcases Submodule.mem_span_singleton.mp hv₂ with ⟨c₂, rfl⟩
          rw [mul_smul_comm]
          exact Submodule.smul_mem _ c₂ (hmul_pos_pos hp hq hopt_U_eq hopt_V_eq)

/-- **Corollary 6.11 (sufficiency)**: if a finite-dimensional solvable evolution algebra `A`
with maximum index of solvability over a field `K` (`ringChar K ≠ 2`) is in normal form
`IsSupersolvableMaxIndexMatrix` relative to a natural basis `b` and satisfies
`¬ ForbiddenSubalgCondition b`, then `NonUnitalSubalgebra K A` is a modular lattice. -/
theorem isModularLattice_of_not_forbiddenSubalgCondition {K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [FiniteDimensional K A] (hchar : ringChar K ≠ 2)
    {n : ℕ} (hdim : Module.finrank K A = n)
    (b : Module.Basis (Fin n) K A) (hb : IsNaturalBasis b)
    (hmax : HasMaxSolvabilityIndex K A)
    (hsuper : IsSupersolvableMaxIndexMatrix (structureMatrix b))
    (hforbid : ¬ ForbiddenSubalgCondition b) :
    IsModularLattice (NonUnitalSubalgebra K A) := by
  rcases hsuper with ⟨hrk, starts, hblocks⟩
  have hQI : ∀ U : NonUnitalSubalgebra K A, IsQuasiIdeal K U := fun U V ↦
    sup_toSubmodule_eq_of_mul_mem hb.comm U V
      (mul_gen_mem_sup_of_not_forbiddenSubalgCondition hchar hdim b hb hmax hblocks hrk hforbid U V)
  exact ((isModularLattice_subalgebra_tfae K A hmax.isSolvable).out 3 1).mp hQI

end CrossBlockClosure

end Papers.arxiv_2502_05619
end
