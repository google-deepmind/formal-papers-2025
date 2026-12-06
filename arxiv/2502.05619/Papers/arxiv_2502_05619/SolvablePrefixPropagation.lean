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

public import Papers.arxiv_2502_05619.SolvableNormalFormSubalgebraDecomp

import PaperLib.Algebra.EvolutionAlgebra.Structure
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Prefix Row-Space Kernel and Downward Block Propagation (`Corollary 6.11`)

Formalization of **Corollary 6.11** (`main.tex:860–879`) and **Remark 6.12** (`main.tex:880–925`)
of Ladra, Páez-Guillán, and Pérez-Rodríguez, *On the subalgebra lattice of solvable evolution
algebras* (`arXiv:2502.05619`):

- **Corollary 6.11 literal disproof** (`corollary611_literal_false`): `OfMatrix (remark69Matrix K)`
  (`ringChar K ≠ 2`) is solvable with maximum index of solvability, has no two consecutive
  non-basic derived ideals, satisfies `IsSupersolvableMaxIndexMatrix (structureMatrix _)`, fails
  `IsModularLattice`, yet satisfies `¬ ForbiddenSubalgConditionLiteral (stdBasis _)`.
- **Repaired Corollary 6.11** (`isModularLattice_iff_not_forbiddenSubalgCondition_of_normalForm` and
  `isModularLattice_maxIndex_solvable_iff`): equivalence between modularity of
  `NonUnitalSubalgebra K A` and absence of a forbidden subalgebra `U = K₀ + span {e_i - e_{i+1},
  e_j ± e_{j+1}}` with `π_{i(i+1)}(e_j^2) ∉ ⟨e_i - e_{i+1}⟩` or
  `π_{i(i+1)}(e_{j+1}^2) ∉ ⟨e_i - e_{i+1}⟩`.
- **Remark 6.12**: modularity and exact 10-subalgebra classification of
  `OfMatrix (remark612Matrix K)`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2502_05619

open EvolutionAlgebra NonAssocAlgebra

/-! ### 1. Prefix row-space equality and downward block propagation -/

section PrefixPropagation

private noncomputable def prefixRowKernel {n t : ℕ} (ht1 : 1 ≤ t) (ht_le : t ≤ n)
    (K : Type*) [Field K] (starts : Finset ℕ) : Submodule K (Fin n → K) where
  carrier := {v : Fin n → K | (∀ k : Fin n, t ≤ k.val → v k = 0) ∧
    (if 2 ≤ t ∧ t - 2 ∈ starts then v ⟨t - 2, by omega⟩ = v ⟨t - 1, by omega⟩
     else v ⟨t - 1, by omega⟩ = 0)}
  add_mem' {u v} hu hv := ⟨fun k hk ↦ by simp [hu.1 k hk, hv.1 k hk], by
    split_ifs with h2
    · have hu2 := hu.2; simp only [h2, and_self, ↓reduceIte] at hu2
      have hv2 := hv.2; simp only [h2, and_self, ↓reduceIte] at hv2
      simp [hu2, hv2]
    · have hu2 := hu.2; simp only [h2, ↓reduceIte] at hu2
      have hv2 := hv.2; simp only [h2, ↓reduceIte] at hv2
      simp [hu2, hv2]⟩
  zero_mem' := ⟨fun _ _ ↦ rfl, by split_ifs <;> rfl⟩
  smul_mem' r {u} hu := ⟨fun k hk ↦ by simp [hu.1 k hk], by
    split_ifs with h2
    · have hu2 := hu.2; simp only [h2, and_self, ↓reduceIte] at hu2
      simp [hu2]
    · have hu2 := hu.2; simp only [h2, ↓reduceIte] at hu2
      simp [hu2]⟩

private theorem prefix_row_span_eq_kernel {n t : ℕ} {K : Type*} [Field K]
    {M : Matrix (Fin n) (Fin n) K} {starts : Finset ℕ}
    (hblocks : IsBlockLowerTriangularWithBlocks M starts) (hrk : M.rank = n - 1)
    (ht1 : 1 ≤ t) (ht_le : t ≤ n) (htprev_not : t - 1 ∉ starts) :
    Submodule.span K {v : Fin n → K | ∃ i : Fin n, i.val < t ∧ v = M.row i} =
      prefixRowKernel ht1 ht_le K starts := by
  let R_t : Submodule K (Fin n → K) :=
    Submodule.span K {v : Fin n → K | ∃ i : Fin n, i.val < t ∧ v = M.row i}
  let K_t := prefixRowKernel ht1 ht_le K starts
  have hRt_le : R_t ≤ K_t := by
    rw [Submodule.span_le]
    rintro _ ⟨i, hi_lt, rfl⟩
    refine ⟨fun k hk ↦ ?_, ?_⟩
    · rcases hblocks.2.1 i k (by omega) with ⟨s, hs, his, hks⟩ | hz
      · exfalso
        have : s = t - 1 := by omega
        exact htprev_not (this ▸ hs)
      · exact hz
    · change (if 2 ≤ t ∧ t - 2 ∈ starts then
          M.row i ⟨t - 2, by omega⟩ = M.row i ⟨t - 1, by omega⟩
        else M.row i ⟨t - 1, by omega⟩ = 0)
      split_ifs with h2
      · by_cases hi_eq : i.val = t - 2
        · obtain ⟨h_lt2, m00, m01, _, _⟩ := hblocks.2.2.1 ⟨t - 2, by omega⟩ h2.2
          have hrow : ∀ col : Fin n, M i col = M ⟨t - 2, by omega⟩ col :=
            fun col ↦ congrFun (congrArg M (Fin.ext hi_eq)) col
          have hcol1 : (⟨t - 1, by omega⟩ : Fin n) =
              ⟨(⟨t - 2, by omega⟩ : Fin n).val + 1, h_lt2⟩ := Fin.ext (by dsimp; omega)
          change M i ⟨t - 2, by omega⟩ = M i ⟨t - 1, by omega⟩
          rw [hrow _, hrow _, hcol1, m00, m01]
        · by_cases hi_eq1 : i.val = t - 1
          · obtain ⟨h_lt2, _, _, m10, m11⟩ := hblocks.2.2.1 ⟨t - 2, by omega⟩ h2.2
            have hrow : ∀ col : Fin n,
                M i col = M ⟨(⟨t - 2, by omega⟩ : Fin n).val + 1, h_lt2⟩ col :=
              fun col ↦ congrFun (congrArg M (Fin.ext (by dsimp; omega))) col
            have hcol1 : (⟨t - 1, by omega⟩ : Fin n) =
                ⟨(⟨t - 2, by omega⟩ : Fin n).val + 1, h_lt2⟩ := Fin.ext (by dsimp; omega)
            change M i ⟨t - 2, by omega⟩ = M i ⟨t - 1, by omega⟩
            rw [hrow _, hrow _, hcol1, m10, m11]
          · have h0 : M i ⟨t - 2, by omega⟩ = 0 := by
              rcases hblocks.2.1 i ⟨t - 2, by omega⟩ (by dsimp; omega) with
                ⟨s, hs, _, hks⟩ | hz
              · exfalso; dsimp at hks
                have hno := (hblocks.1 s hs).2
                rw [← hks] at hno
                exact hno h2.2
              · exact hz
            have h1 : M i ⟨t - 1, by omega⟩ = 0 := by
              rcases hblocks.2.1 i ⟨t - 1, by omega⟩ (by dsimp; omega) with
                ⟨s, _, _, hks⟩ | hz
              · exfalso; dsimp at hks; omega
              · exact hz
            change M i ⟨t - 2, by omega⟩ = M i ⟨t - 1, by omega⟩; rw [h0, h1]
      · have hnot2 : ¬ (0 < t - 1 ∧ (t - 1) - 1 ∈ starts) := by
          rintro ⟨hp, hs⟩
          rw [show t - 1 - 1 = t - 2 by omega] at hs
          exact h2 ⟨by omega, hs⟩
        by_cases hi_eq : i.val = t - 1
        · rw [show i = ⟨t - 1, by omega⟩ from Fin.ext hi_eq]
          exact hblocks.2.2.2 ⟨t - 1, by omega⟩ htprev_not hnot2
        · rcases hblocks.2.1 i ⟨t - 1, by omega⟩ (by dsimp; omega) with
            ⟨s, hs, _, hks⟩ | hz
          · exfalso; dsimp at hks
            have : s = t - 2 := by omega
            exact h2 ⟨by omega, this ▸ hs⟩
          · exact hz
  let φ : K_t →ₗ[K] (Fin (t - 1) → K) :=
    { toFun := fun v j ↦ v.1 ⟨j.val, by omega⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hφ_inj : Function.Injective φ := fun u v huv ↦ by
    have hsub : ∀ w ∈ K_t, (∀ j : Fin (t - 1), w ⟨j.val, by omega⟩ = 0) → w = 0 := by
      intro w hw hw0
      ext k
      by_cases hk_ge : t ≤ k.val
      · exact hw.1 k hk_ge
      · by_cases hk_last : k.val = t - 1
        · rw [show k = ⟨t - 1, by omega⟩ from Fin.ext hk_last]
          by_cases h2 : 2 ≤ t ∧ t - 2 ∈ starts
          · have hw2 := hw.2; simp only [h2, and_self, ↓reduceIte] at hw2
            rw [← hw2]
            exact hw0 ⟨t - 2, by omega⟩
          · have hw2 := hw.2; simp only [h2, ↓reduceIte] at hw2
            exact hw2
        · exact hw0 ⟨k.val, by omega⟩
    have hdiff_zero := hsub (u.1 - v.1) (K_t.sub_mem u.2 v.2) fun j ↦ by
      have hj := congrFun huv j
      dsimp [φ] at hj
      exact sub_eq_zero.mpr hj
    exact Subtype.ext (sub_eq_zero.mp hdiff_zero)
  have hKt_dim : Module.finrank K ↥K_t ≤ t - 1 := by
    have h := LinearMap.finrank_le_finrank_of_injective hφ_inj
    rwa [Module.finrank_fin_fun] at h
  let tail : Fin (n - t) → (Fin n → K) := fun j ↦ M.row ⟨t + j.val, by omega⟩
  have hRn_le : Submodule.span K (Set.range M.row) ≤ R_t ⊔ Submodule.span K (Set.range tail) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    by_cases hi_lt : i.val < t
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨i, hi_lt, rfl⟩)
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨⟨i.val - t, by omega⟩, by
        simp only [tail]; congr 1; exact Fin.ext (by dsimp; omega)⟩)
  have hRn_dim : Module.finrank K ↥(Submodule.span K (Set.range M.row)) = n - 1 := by
    rw [← Matrix.rank_eq_finrank_span_row]; exact hrk
  have hmono := Submodule.finrank_mono hRn_le
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq R_t (Submodule.span K (Set.range tail))
  have htail_dim : Module.finrank K ↥(Submodule.span K (Set.range tail)) ≤ n - t :=
    (finrank_range_le_card (R := K) tail).trans (by simp)
  have hRt_mono := Submodule.finrank_mono hRt_le
  have hRt_eq : Module.finrank K ↥R_t = Module.finrank K ↥K_t := by
    have h1 : Module.finrank K ↥R_t ≤ Module.finrank K ↥K_t := hRt_mono
    have h2 : Module.finrank K ↥(R_t ⊔ Submodule.span K (Set.range tail)) +
        Module.finrank K ↥(R_t ⊓ Submodule.span K (Set.range tail)) =
        Module.finrank K ↥R_t + Module.finrank K ↥(Submodule.span K (Set.range tail)) := hsup
    omega
  exact Submodule.eq_of_le_of_finrank_eq hRt_le hRt_eq

/-- Basis coordinate of `b i * b i` at `m` equals row `i` column `m` of `structureMatrix b`. -/
theorem basis_repr_mul_self_eq_row {K A : Type*} [Field K] [NonUnitalNonAssocRing A]
    [Module K A]
    {n : ℕ} (b : Module.Basis (Fin n) K A) (i m : Fin n) :
    b.repr (b i * b i) m = (structureMatrix b).row i m := by
  rw [mul_self_eq_sum_structureMatrix b i, map_sum]
  change Finsupp.applyAddHom m (∑ j : Fin n, b.repr (structureMatrix b i j • b j)) = _
  rw [map_sum, Finset.sum_eq_single m]
  · simp [b.repr_self, Matrix.row_apply]
  · intro j _ hjm
    simp [b.repr_self, Finsupp.single_eq_of_ne' hjm]
  · intro hm; exact (hm (Finset.mem_univ m)).elim

/-- Any positive block position `optPos = some p` in a subalgebra containing `b k + ε • b (k + 1)`
satisfies `k ≤ p`. -/
theorem optPos_not_lt_of_mem_pair {K A : Type*} [Field K] [NonUnitalNonAssocRing A]
    [Module K A]
    {n : ℕ} {b : Module.Basis (Fin n) K A} {starts : Finset ℕ}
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
    {k : ℕ} (hk_in : k ∈ starts) (hk1 : k + 1 < n)
    {ε : K} (hmem : b ⟨k, by omega⟩ + ε • b ⟨k + 1, hk1⟩ ∈ W)
    {p : ℕ} (hp : optPos = some p) : k ≤ p := by
  by_contra hlt
  have hpk : p < k := by omega
  obtain ⟨hp_in, _, hs_lt, hr_lt⟩ := hopt p hp
  have hp_lt : p + 1 < n := (hblocks.1 p hp_in).1
  have hp1_not : p + 1 ∉ starts := (hblocks.1 p hp_in).2
  have hp1_lt_k : p + 1 < k := by
    have : p + 1 ≠ k := fun h ↦ hp1_not (h ▸ hk_in)
    omega
  have hzero : ∀ w ∈ W.toSubmodule, b.repr w ⟨k, by omega⟩ = 0 := by
    intro w hw
    rw [hW] at hw
    rcases Submodule.mem_sup.mp hw with ⟨w₁, hw₁, w₂, hw₂, rfl⟩
    rcases Submodule.mem_sup.mp hw₁ with ⟨w₁₁, hw₁₁, w₁₂, hw₁₂, rfl⟩
    have hz11 : b.repr w₁₁ ⟨k, by omega⟩ = 0 := by
      refine Submodule.span_induction (p := fun z _ ↦ b.repr z ⟨k, by omega⟩ = 0)
        ?_ (by simp) (fun _ _ _ _ ha hb' ↦ by simp [ha, hb'])
        (fun c _ _ ha ↦ by simp [ha]) hw₁₁
      rintro _ ⟨s, hs, rfl⟩
      have hsk := hs_lt s hs
      have hne : s ≠ ⟨k, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
      simp [b.repr_self, Finsupp.single_eq_of_ne' hne]
    have hz12 : b.repr w₁₂ ⟨k, by omega⟩ = 0 := by
      refine Submodule.span_induction (p := fun z _ ↦ b.repr z ⟨k, by omega⟩ = 0)
        ?_ (by simp) (fun _ _ _ _ ha hb' ↦ by simp [ha, hb'])
        (fun c _ _ ha ↦ by simp [ha]) hw₁₂
      rintro _ ⟨r, hr, hr_in, rfl⟩
      have hrk := hr_lt r hr_in
      have hr_s := hSneg r hr_in
      have hr1_not : r + 1 ∉ starts := (hblocks.1 r hr_s).2
      have hne1 : (⟨r, by omega⟩ : Fin n) ≠ ⟨k, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
      have hne2 : (⟨r + 1, hr⟩ : Fin n) ≠ ⟨k, by omega⟩ :=
        Fin.ne_of_val_ne (fun h ↦ by dsimp at h; exact hr1_not (h ▸ hk_in))
      simp [b.repr_self, Finsupp.single_eq_of_ne' hne1, Finsupp.single_eq_of_ne' hne2]
    have hz2 : b.repr w₂ ⟨k, by omega⟩ = 0 := by
      rw [hp, posBlockSubmodule_some b hp_lt] at hw₂
      rcases Submodule.mem_span_singleton.mp hw₂ with ⟨c, rfl⟩
      have hne1 : (⟨p, by omega⟩ : Fin n) ≠ ⟨k, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
      have hne2 : (⟨p + 1, hp_lt⟩ : Fin n) ≠ ⟨k, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
      simp [b.repr_self, Finsupp.single_eq_of_ne' hne1, Finsupp.single_eq_of_ne' hne2]
    simp [hz11, hz12, hz2]
  have h1 := hzero _ hmem
  have hne : (⟨k + 1, hk1⟩ : Fin n) ≠ ⟨k, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
  simp [b.repr_self, Finsupp.single_eq_of_ne' hne] at h1

private theorem mem_Sbas_of_repr_ne_zero {K A : Type*} [Field K] [NonUnitalNonAssocRing A]
    [Module K A]
    {n : ℕ} {b : Module.Basis (Fin n) K A} {starts : Finset ℕ}
    (hblocks : IsBlockLowerTriangularWithBlocks (structureMatrix b) starts)
    {W : NonUnitalSubalgebra K A}
    {S_bas : Set (Fin n)} {S_neg : Set ℕ} {optPos : Option ℕ}
    (hopt : ∀ r : ℕ, optPos = some r → r ∈ starts ∧ r ∉ S_neg ∧
      (∀ s ∈ S_bas, s.val < r) ∧ (∀ t ∈ S_neg, t < r))
    (hW : W.toSubmodule =
      Submodule.span K (b '' S_bas) ⊔
      Submodule.span K {x : A | ∃ (r : ℕ) (hr : r + 1 < n), r ∈ S_neg ∧
        x = b ⟨r, by omega⟩ - b ⟨r + 1, hr⟩} ⊔
      posBlockSubmodule b optPos)
    {k : ℕ} (hopt_ge : ∀ p : ℕ, optPos = some p → k ≤ p)
    {j : Fin n} (hj_lt : j.val < k)
    (hj_neg : ∀ r ∈ S_neg, j.val ≠ r ∧ j.val ≠ r + 1)
    {w : A} (hw : w ∈ W.toSubmodule) (hwj : b.repr w j ≠ 0) : j ∈ S_bas := by
  classical
  rw [hW] at hw
  rcases Submodule.mem_sup.mp hw with ⟨w₁, hw₁, w₂, hw₂, rfl⟩
  rcases Submodule.mem_sup.mp hw₁ with ⟨w₁₁, hw₁₁, w₁₂, hw₁₂, rfl⟩
  have hz12 : b.repr w₁₂ j = 0 := by
    refine Submodule.span_induction (p := fun z _ ↦ b.repr z j = 0)
      ?_ (by simp) (fun _ _ _ _ ha hb' ↦ by simp [ha, hb'])
      (fun c _ _ ha ↦ by simp [ha]) hw₁₂
    rintro _ ⟨r, hr, hr_in, rfl⟩
    obtain ⟨hne1, hne2⟩ := hj_neg r hr_in
    have hf1 : (⟨r, by omega⟩ : Fin n) ≠ j := Fin.ne_of_val_ne (Ne.symm hne1)
    have hf2 : (⟨r + 1, hr⟩ : Fin n) ≠ j := Fin.ne_of_val_ne (Ne.symm hne2)
    simp [b.repr_self, Finsupp.single_eq_of_ne' hf1, Finsupp.single_eq_of_ne' hf2]
  have hz2 : b.repr w₂ j = 0 := by
    cases hopt_eq : optPos with
    | none =>
      have hw₂' : w₂ = 0 := by
        simpa only [hopt_eq, posBlockSubmodule_none, Submodule.mem_bot] using hw₂
      subst hw₂'; simp
    | some p =>
      have hp_ge := hopt_ge p hopt_eq
      have hp1 : p + 1 < n := (hblocks.1 p (hopt p hopt_eq).1).1
      rw [hopt_eq, posBlockSubmodule_some b hp1] at hw₂
      rcases Submodule.mem_span_singleton.mp hw₂ with ⟨c, rfl⟩
      have hf1 : (⟨p, by omega⟩ : Fin n) ≠ j := Fin.ne_of_val_ne (by dsimp; omega)
      have hf2 : (⟨p + 1, hp1⟩ : Fin n) ≠ j := Fin.ne_of_val_ne (by dsimp; omega)
      simp [b.repr_self, Finsupp.single_eq_of_ne' hf1, Finsupp.single_eq_of_ne' hf2]
  have hw11_ne : b.repr w₁₁ j ≠ 0 := by
    simp only [map_add, Finsupp.add_apply, hz12, hz2, add_zero] at hwj
    exact hwj
  have hj_supp : j ∈ ((b.repr w₁₁).support : Set (Fin n)) :=
    Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr hw11_ne)
  exact (mem_span_image_iff_support_subset b S_bas w₁₁).mp hw₁₁ hj_supp

/-- In a `2 × 2` block `(r, r + 1)` below `k`, containment of either basis vector in `S_bas` forces
both `b r` and `b (r + 1)` to lie in `S_bas`. -/
theorem mem_pair_of_mem_single_below {K A : Type*} [Field K] [NonUnitalNonAssocRing A]
    [Module K A]
    {n : ℕ} {b : Module.Basis (Fin n) K A} {starts : Finset ℕ}
    (hblocks : IsBlockLowerTriangularWithBlocks (structureMatrix b) starts)
    {W : NonUnitalSubalgebra K A}
    {S_bas : Set (Fin n)} {S_neg : Set ℕ} {optPos : Option ℕ}
    (hSneg : ∀ r ∈ S_neg, r ∈ starts)
    (hopt : ∀ r : ℕ, optPos = some r → r ∈ starts ∧ r ∉ S_neg ∧
      (∀ s ∈ S_bas, s.val < r) ∧ (∀ t ∈ S_neg, t < r))
    (hdisj_neg : ∀ s ∈ S_bas, ∀ r ∈ S_neg, s.val ≠ r ∧ s.val ≠ r + 1)
    (hW : W.toSubmodule =
      Submodule.span K (b '' S_bas) ⊔
      Submodule.span K {x : A | ∃ (r : ℕ) (hr : r + 1 < n), r ∈ S_neg ∧
        x = b ⟨r, by omega⟩ - b ⟨r + 1, hr⟩} ⊔
      posBlockSubmodule b optPos)
    {k : ℕ} (hk_in : k ∈ starts) (hopt_ge : ∀ p : ℕ, optPos = some p → k ≤ p)
    {r : ℕ} (hr_in : r ∈ starts) (hr_lt : r < k) (hr1 : r + 1 < n)
    (hor : (⟨r, by omega⟩ : Fin n) ∈ S_bas ∨ (⟨r + 1, hr1⟩ : Fin n) ∈ S_bas) :
    (⟨r, by omega⟩ : Fin n) ∈ S_bas ∧ (⟨r + 1, hr1⟩ : Fin n) ∈ S_bas := by
  have hr1_not : r + 1 ∉ starts := (hblocks.1 r hr_in).2
  have hr_lt1 : r + 1 < k := by
    have hne : r + 1 ≠ k := fun h ↦ hr1_not (h ▸ hk_in)
    omega
  obtain ⟨h_lt, m00, m01, m10, m11⟩ := hblocks.2.2.1 ⟨r, by omega⟩ hr_in
  have hr1_neg : ∀ t ∈ S_neg, r + 1 ≠ t ∧ r + 1 ≠ t + 1 := fun t ht ↦ by
    refine ⟨fun heq ↦ hr1_not (heq ▸ hSneg t ht), fun heq ↦ ?_⟩
    have hrt : r = t := by omega
    subst hrt
    rcases hor with hs | hs
    · exact (hdisj_neg ⟨r, by omega⟩ hs r ht).1 rfl
    · exact (hdisj_neg ⟨r + 1, hr1⟩ hs r ht).2 rfl
  have hr_neg : ∀ t ∈ S_neg, r ≠ t ∧ r ≠ t + 1 := fun t ht ↦ by
    refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
    · subst heq
      rcases hor with hs | hs
      · exact (hdisj_neg ⟨r, by omega⟩ hs r ht).1 rfl
      · exact (hdisj_neg ⟨r + 1, hr1⟩ hs r ht).2 rfl
    · have ht1_not : t + 1 ∉ starts := (hblocks.1 t (hSneg t ht)).2
      exact ht1_not (heq ▸ hr_in)
  rcases hor with hr0 | hr1'
  · refine ⟨hr0, ?_⟩
    have hmem_sq : b ⟨r, by omega⟩ * b ⟨r, by omega⟩ ∈ W.toSubmodule := by
      have hb0 : b ⟨r, by omega⟩ ∈ W.toSubmodule := by
        rw [hW]
        exact Submodule.mem_sup_left (Submodule.mem_sup_left
          (Submodule.subset_span ⟨⟨r, by omega⟩, hr0, rfl⟩))
      exact W.mul_mem hb0 hb0
    have hrepr_ne : b.repr (b ⟨r, by omega⟩ * b ⟨r, by omega⟩) ⟨r + 1, hr1⟩ ≠ 0 := by
      rw [basis_repr_mul_self_eq_row, Matrix.row_apply]
      change structureMatrix b ⟨r, by omega⟩ ⟨r + 1, hr1⟩ ≠ 0
      rw [show (⟨r + 1, hr1⟩ : Fin n) = ⟨(⟨r, by omega⟩ : Fin n).val + 1, h_lt⟩ from rfl, m01]
      exact one_ne_zero
    exact mem_Sbas_of_repr_ne_zero hblocks hopt hW hopt_ge hr_lt1 hr1_neg hmem_sq hrepr_ne
  · refine ⟨?_, hr1'⟩
    have hmem_sq : b ⟨r + 1, hr1⟩ * b ⟨r + 1, hr1⟩ ∈ W.toSubmodule := by
      have hb1 : b ⟨r + 1, hr1⟩ ∈ W.toSubmodule := by
        rw [hW]
        exact Submodule.mem_sup_left (Submodule.mem_sup_left
          (Submodule.subset_span ⟨⟨r + 1, hr1⟩, hr1', rfl⟩))
      exact W.mul_mem hb1 hb1
    have hrepr_ne : b.repr (b ⟨r + 1, hr1⟩ * b ⟨r + 1, hr1⟩) ⟨r, by omega⟩ ≠ 0 := by
      rw [basis_repr_mul_self_eq_row, Matrix.row_apply]
      change structureMatrix b ⟨r + 1, hr1⟩ ⟨r, by omega⟩ ≠ 0
      rw [show (⟨r + 1, hr1⟩ : Fin n) = ⟨(⟨r, by omega⟩ : Fin n).val + 1, h_lt⟩ from rfl, m10]
      exact neg_ne_zero.mpr one_ne_zero
    exact mem_Sbas_of_repr_ne_zero hblocks hopt hW hopt_ge hr_lt hr_neg hmem_sq hrepr_ne

/-- Downward propagation: any subalgebra containing `b k + ε • b (k + 1)` in a max-index normal-form
algebra contains every `1 × 1` zero block vector `b s` (`s < k`) and every `2 × 2` difference
`b r - b (r + 1)` (`r ∈ starts`, `r < k`). -/
theorem mem_blocks_below_of_mem_pair {K A : Type*} [Field K] [NonUnitalNonAssocRing A]
    [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    {n : ℕ} (b : Module.Basis (Fin n) K A) (hb : IsNaturalBasis b) {starts : Finset ℕ}
    (hblocks : IsBlockLowerTriangularWithBlocks (structureMatrix b) starts)
    (hrk : (structureMatrix b).rank = n - 1)
    {W : NonUnitalSubalgebra K A} (hdecomp : IsCanonicalNormalFormSubalgebra b starts W)
    {k : ℕ} (hk_in : k ∈ starts) (hk1 : k + 1 < n)
    {ε : K} (hε : ε = 1 ∨ ε = -1)
    (hmem : b ⟨k, by omega⟩ + ε • b ⟨k + 1, hk1⟩ ∈ W) :
    (∀ s : Fin n, s.val < k → s.val ∉ starts → ¬ (0 < s.val ∧ s.val - 1 ∈ starts) → b s ∈ W) ∧
    (∀ r ∈ starts, r < k → ∃ hr1 : r + 1 < n,
      b ⟨r, by omega⟩ - b ⟨r + 1, hr1⟩ ∈ W) := by
  classical
  rcases hdecomp with ⟨S_bas, S_neg, optPos, hSneg, hopt, hdisj_neg, _, hW⟩
  have hopt_ge : ∀ p : ℕ, optPos = some p → k ≤ p := fun p hp ↦
    optPos_not_lt_of_mem_pair hblocks hSneg hopt hW hk_in hk1 hmem hp
  let M := structureMatrix b
  let StepProp (t : ℕ) : Prop :=
    (t < k → t ∈ starts → ∃ ht1 : t + 1 < n, b ⟨t, by omega⟩ - b ⟨t + 1, ht1⟩ ∈ W) ∧
    (t < k → t ∉ starts → ¬ (0 < t ∧ t - 1 ∈ starts) →
      ∃ ht : t < n, b ⟨t, ht⟩ ∈ W) ∧
    (∀ ht1 : 1 ≤ t, ∃ ht_le : t ≤ n, ∃ w ∈ W,
      (∀ m : Fin n, t ≤ m.val → b.repr w m = 0) ∧
      (fun m ↦ b.repr w m) ∉ prefixRowKernel ht1 ht_le K starts)
  have hdown : ∀ d : ℕ, ∀ t ≤ k, k - t = d → ¬ (0 < t ∧ t - 1 ∈ starts) → StepProp t := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro t ht_le hd hboundary
      by_cases htk : t = k
      · subst htk
        refine ⟨fun h ↦ (lt_irrefl _ h).elim, fun _ hnot _ ↦ (hnot hk_in).elim, fun ht1 ↦ ?_⟩
        refine ⟨by omega,
          (b ⟨t, by omega⟩ + ε • b ⟨t + 1, hk1⟩) * (b ⟨t, by omega⟩ + ε • b ⟨t + 1, hk1⟩),
          W.mul_mem hmem hmem, ?_, ?_⟩
        · have hmul : (b ⟨t, by omega⟩ + ε • b ⟨t + 1, hk1⟩) *
              (b ⟨t, by omega⟩ + ε • b ⟨t + 1, hk1⟩) =
              b ⟨t, by omega⟩ * b ⟨t, by omega⟩ + b ⟨t + 1, hk1⟩ * b ⟨t + 1, hk1⟩ := by
            have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
            have h01 : b ⟨t, by omega⟩ * b ⟨t + 1, hk1⟩ = 0 :=
              hb _ _ (Fin.ne_of_val_ne (by simp))
            have h10 : b ⟨t + 1, hk1⟩ * b ⟨t, by omega⟩ = 0 :=
              hb _ _ (Fin.ne_of_val_ne (by simp))
            simp only [add_mul, mul_add, mul_smul_comm, smul_mul_assoc, h01, h10, smul_smul, hε2,
              one_smul, smul_zero, add_zero, zero_add]
          intro m hm
          rw [hmul, map_add, Finsupp.add_apply, basis_repr_mul_self_eq_row,
            basis_repr_mul_self_eq_row, Matrix.row_apply, Matrix.row_apply]
          by_cases hm0 : m.val = t
          · obtain ⟨_, m00, _, m10, _⟩ := hblocks.2.2.1 ⟨t, by omega⟩ hk_in
            rw [show m = ⟨t, by omega⟩ from Fin.ext hm0, m00, m10, add_neg_cancel]
          · by_cases hm1 : m.val = t + 1
            · obtain ⟨h_lt, _, m01, _, m11⟩ := hblocks.2.2.1 ⟨t, by omega⟩ hk_in
              rw [show m = ⟨t + 1, h_lt⟩ from Fin.ext hm1, m01, m11, add_neg_cancel]
            · have ht1_not : t + 1 ∉ starts := (hblocks.1 t hk_in).2
              rcases hblocks.2.1 ⟨t, by omega⟩ m (by dsimp; omega) with ⟨s, _, hs0, hm1'⟩ | hz0
              · exfalso; dsimp at hs0 hm1'; exact hm1 (by omega)
              · rcases hblocks.2.1 ⟨t + 1, hk1⟩ m (by dsimp; omega) with ⟨s, hs, hs1, _⟩ | hz1
                · exfalso; dsimp at hs1; exact ht1_not (hs1 ▸ hs)
                · rw [hz0, hz1, add_zero]
        · have hrow_eq : (fun m : Fin n ↦
              b.repr ((b ⟨t, by omega⟩ + ε • b ⟨t + 1, hk1⟩) *
                (b ⟨t, by omega⟩ + ε • b ⟨t + 1, hk1⟩)) m) =
              M.row ⟨t, Nat.lt_of_succ_lt (hblocks.1 t hk_in).1⟩ +
                M.row ⟨t + 1, (hblocks.1 t hk_in).1⟩ := by
            have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
            have h01 : b ⟨t, by omega⟩ * b ⟨t + 1, hk1⟩ = 0 :=
              hb _ _ (Fin.ne_of_val_ne (by simp))
            have h10 : b ⟨t + 1, hk1⟩ * b ⟨t, by omega⟩ = 0 :=
              hb _ _ (Fin.ne_of_val_ne (by simp))
            have hmul : (b ⟨t, by omega⟩ + ε • b ⟨t + 1, hk1⟩) *
                (b ⟨t, by omega⟩ + ε • b ⟨t + 1, hk1⟩) =
                b ⟨t, by omega⟩ * b ⟨t, by omega⟩ + b ⟨t + 1, hk1⟩ * b ⟨t + 1, hk1⟩ := by
              simp only [add_mul, mul_add, mul_smul_comm, smul_mul_assoc, h01, h10, smul_smul, hε2,
                one_smul, smul_zero, add_zero, zero_add]
            ext m
            rw [hmul, map_add, Finsupp.add_apply, basis_repr_mul_self_eq_row,
              basis_repr_mul_self_eq_row, Pi.add_apply]
          rw [hrow_eq, ← prefix_row_span_eq_kernel hblocks hrk ht1 (by omega)
            (fun hp ↦ hboundary ⟨ht1, hp⟩)]
          exact row_add_next_notMem_prefix_span_two hblocks hrk ht1 hk_in
      · have ht_lt_k : t < k := by omega
        by_cases ht_in : t ∈ starts
        · have ht1 : t + 1 < n := (hblocks.1 t ht_in).1
          have ht1_not : t + 1 ∉ starts := (hblocks.1 t ht_in).2
          have ht2_le : t + 2 ≤ k := by
            have : t + 1 ≠ k := fun h ↦ ht1_not (h ▸ hk_in)
            omega
          have hbnd2 : ¬ (0 < t + 2 ∧ t + 2 - 1 ∈ starts) := by
            rintro ⟨_, h⟩; rw [show t + 2 - 1 = t + 1 by omega] at h; exact ht1_not h
          have ih2 := ih (k - (t + 2)) (by omega) (t + 2) ht2_le rfl hbnd2
          obtain ⟨_, w', hw'W, hw'_supp, hw'_ker⟩ := ih2.2.2 (by omega)
          have hpair_ne : b.repr w' ⟨t, by omega⟩ ≠ b.repr w' ⟨t + 1, ht1⟩ := fun heq ↦ by
            apply hw'_ker
            refine ⟨hw'_supp, ?_⟩
            have h2 : 2 ≤ t + 2 ∧ t + 2 - 2 ∈ starts := ⟨by omega, by simpa using ht_in⟩
            change (if 2 ≤ t + 2 ∧ t + 2 - 2 ∈ starts then
                b.repr w' ⟨t + 2 - 2, by omega⟩ = b.repr w' ⟨t + 2 - 1, by omega⟩
              else b.repr w' ⟨t + 2 - 1, by omega⟩ = 0)
            simp only [h2, and_self, ↓reduceIte]
            exact heq
          have hcase : (⟨t, by omega⟩ : Fin n) ∈ S_bas ∨
              (⟨t + 1, ht1⟩ : Fin n) ∈ S_bas ∨ t ∈ S_neg := by
            by_contra hnone
            push Not at hnone
            obtain ⟨ht0_not, ht1_not_bas, ht_neg_not⟩ := hnone
            have hdiff_zero : ∀ w ∈ W.toSubmodule,
                b.repr w ⟨t, by omega⟩ = b.repr w ⟨t + 1, ht1⟩ := fun w hw ↦ by
              rw [hW] at hw
              rcases Submodule.mem_sup.mp hw with ⟨w₁, hw₁, w₂, hw₂, rfl⟩
              rcases Submodule.mem_sup.mp hw₁ with ⟨w₁₁, hw₁₁, w₁₂, hw₁₂, rfl⟩
              have hz11 : b.repr w₁₁ ⟨t, by omega⟩ = 0 ∧
                  b.repr w₁₁ ⟨t + 1, ht1⟩ = 0 := by
                refine Submodule.span_induction (p := fun z _ ↦
                    b.repr z ⟨t, by omega⟩ = 0 ∧ b.repr z ⟨t + 1, ht1⟩ = 0)
                  ?_ ⟨by simp, by simp⟩
                  (fun _ _ _ _ ha hb' ↦ ⟨by simp [ha.1, hb'.1], by simp [ha.2, hb'.2]⟩)
                  (fun c _ _ ha ↦ ⟨by simp [ha.1], by simp [ha.2]⟩) hw₁₁
                rintro _ ⟨s, hs, rfl⟩
                have hs0 : s ≠ ⟨t, by omega⟩ := fun h ↦ ht0_not (h ▸ hs)
                have hs1 : s ≠ ⟨t + 1, ht1⟩ := fun h ↦ ht1_not_bas (h ▸ hs)
                simp [b.repr_self, Finsupp.single_eq_of_ne' hs0, Finsupp.single_eq_of_ne' hs1]
              have hz12 : b.repr w₁₂ ⟨t, by omega⟩ = 0 ∧
                  b.repr w₁₂ ⟨t + 1, ht1⟩ = 0 := by
                refine Submodule.span_induction (p := fun z _ ↦
                    b.repr z ⟨t, by omega⟩ = 0 ∧ b.repr z ⟨t + 1, ht1⟩ = 0)
                  ?_ ⟨by simp, by simp⟩
                  (fun _ _ _ _ ha hb' ↦ ⟨by simp [ha.1, hb'.1], by simp [ha.2, hb'.2]⟩)
                  (fun c _ _ ha ↦ ⟨by simp [ha.1], by simp [ha.2]⟩) hw₁₂
                rintro _ ⟨r, hr, hr_in, rfl⟩
                have hr_s := hSneg r hr_in
                have hr1_not : r + 1 ∉ starts := (hblocks.1 r hr_s).2
                have hrt : r ≠ t := fun h ↦ ht_neg_not (h ▸ hr_in)
                have hr00 : (⟨r, by omega⟩ : Fin n) ≠ ⟨t, by omega⟩ :=
                  Fin.ne_of_val_ne (by dsimp; exact hrt)
                have hr01 : (⟨r, by omega⟩ : Fin n) ≠ ⟨t + 1, ht1⟩ :=
                  Fin.ne_of_val_ne (fun h ↦ by dsimp at h; exact ht1_not (h ▸ hr_s))
                have hr10 : (⟨r + 1, hr⟩ : Fin n) ≠ ⟨t, by omega⟩ :=
                  Fin.ne_of_val_ne (fun h ↦ by dsimp at h; exact hr1_not (h ▸ ht_in))
                have hr11 : (⟨r + 1, hr⟩ : Fin n) ≠ ⟨t + 1, ht1⟩ :=
                  Fin.ne_of_val_ne (by dsimp; omega)
                simp [b.repr_self, Finsupp.single_eq_of_ne' hr00, Finsupp.single_eq_of_ne' hr01,
                  Finsupp.single_eq_of_ne' hr10, Finsupp.single_eq_of_ne' hr11]
              have hz2 : b.repr w₂ ⟨t, by omega⟩ = 0 ∧ b.repr w₂ ⟨t + 1, ht1⟩ = 0 := by
                cases hopt_eq : optPos with
                | none =>
                  have hw₂' : w₂ = 0 := by
                    simpa only [hopt_eq, posBlockSubmodule_none, Submodule.mem_bot] using hw₂
                  subst hw₂'; simp
                | some p =>
                  have hp_ge := hopt_ge p hopt_eq
                  have hp1 : p + 1 < n := (hblocks.1 p (hopt p hopt_eq).1).1
                  rw [hopt_eq, posBlockSubmodule_some b hp1] at hw₂
                  rcases Submodule.mem_span_singleton.mp hw₂ with ⟨c, rfl⟩
                  have hf00 : (⟨p, by omega⟩ : Fin n) ≠ ⟨t, by omega⟩ :=
                    Fin.ne_of_val_ne (by dsimp; omega)
                  have hf01 : (⟨p, by omega⟩ : Fin n) ≠ ⟨t + 1, ht1⟩ :=
                    Fin.ne_of_val_ne (by dsimp; omega)
                  have hf10 : (⟨p + 1, hp1⟩ : Fin n) ≠ ⟨t, by omega⟩ :=
                    Fin.ne_of_val_ne (by dsimp; omega)
                  have hf11 : (⟨p + 1, hp1⟩ : Fin n) ≠ ⟨t + 1, ht1⟩ :=
                    Fin.ne_of_val_ne (by dsimp; omega)
                  simp [b.repr_self, Finsupp.single_eq_of_ne' hf00,
                    Finsupp.single_eq_of_ne' hf01, Finsupp.single_eq_of_ne' hf10,
                    Finsupp.single_eq_of_ne' hf11]
              simp [hz11.1, hz11.2, hz12.1, hz12.2, hz2.1, hz2.2]
            exact hpair_ne (hdiff_zero w' hw'W)
          have hsub_mem : b ⟨t, by omega⟩ - b ⟨t + 1, ht1⟩ ∈ W := by
            rcases hcase with ht0_bas | ht1_bas | ht_neg
            · obtain ⟨hs0, hs1⟩ := mem_pair_of_mem_single_below hblocks hSneg hopt hdisj_neg hW
                hk_in hopt_ge ht_in ht_lt_k ht1 (Or.inl ht0_bas)
              have hb0 : b ⟨t, by omega⟩ ∈ W := by
                change b ⟨t, by omega⟩ ∈ W.toSubmodule; rw [hW]
                exact Submodule.mem_sup_left (Submodule.mem_sup_left
                  (Submodule.subset_span ⟨_, hs0, rfl⟩))
              have hb1 : b ⟨t + 1, ht1⟩ ∈ W := by
                change b ⟨t + 1, ht1⟩ ∈ W.toSubmodule; rw [hW]
                exact Submodule.mem_sup_left (Submodule.mem_sup_left
                  (Submodule.subset_span ⟨_, hs1, rfl⟩))
              exact W.sub_mem hb0 hb1
            · obtain ⟨hs0, hs1⟩ := mem_pair_of_mem_single_below hblocks hSneg hopt hdisj_neg hW
                hk_in hopt_ge ht_in ht_lt_k ht1 (Or.inr ht1_bas)
              have hb0 : b ⟨t, by omega⟩ ∈ W := by
                change b ⟨t, by omega⟩ ∈ W.toSubmodule; rw [hW]
                exact Submodule.mem_sup_left (Submodule.mem_sup_left
                  (Submodule.subset_span ⟨_, hs0, rfl⟩))
              have hb1 : b ⟨t + 1, ht1⟩ ∈ W := by
                change b ⟨t + 1, ht1⟩ ∈ W.toSubmodule; rw [hW]
                exact Submodule.mem_sup_left (Submodule.mem_sup_left
                  (Submodule.subset_span ⟨_, hs1, rfl⟩))
              exact W.sub_mem hb0 hb1
            · change _ ∈ W.toSubmodule; rw [hW]
              exact Submodule.mem_sup_left (Submodule.mem_sup_right
                (Submodule.subset_span ⟨t, ht1, ht_neg, rfl⟩))
          refine ⟨fun _ _ ↦ ⟨ht1, hsub_mem⟩, fun _ hnot _ ↦ (hnot ht_in).elim, fun ht_pos ↦ ?_⟩
          refine ⟨by omega, (b ⟨t, by omega⟩ - b ⟨t + 1, ht1⟩) *
            (b ⟨t, by omega⟩ - b ⟨t + 1, ht1⟩), W.mul_mem hsub_mem hsub_mem, ?_, ?_⟩
          · have hmul : (b ⟨t, by omega⟩ - b ⟨t + 1, ht1⟩) *
                (b ⟨t, by omega⟩ - b ⟨t + 1, ht1⟩) =
                b ⟨t, by omega⟩ * b ⟨t, by omega⟩ + b ⟨t + 1, ht1⟩ * b ⟨t + 1, ht1⟩ := by
              have h01 : b ⟨t, by omega⟩ * b ⟨t + 1, ht1⟩ = 0 :=
                hb _ _ (Fin.ne_of_val_ne (by simp))
              have h10 : b ⟨t + 1, ht1⟩ * b ⟨t, by omega⟩ = 0 :=
                hb _ _ (Fin.ne_of_val_ne (by simp))
              rw [sub_mul, mul_sub, mul_sub, h01, h10, sub_zero, zero_sub, sub_neg_eq_add]
            intro m hm
            rw [hmul, map_add, Finsupp.add_apply, basis_repr_mul_self_eq_row,
              basis_repr_mul_self_eq_row, Matrix.row_apply, Matrix.row_apply]
            by_cases hm0 : m.val = t
            · obtain ⟨_, m00, _, m10, _⟩ := hblocks.2.2.1 ⟨t, by omega⟩ ht_in
              rw [show m = ⟨t, by omega⟩ from Fin.ext hm0, m00, m10, add_neg_cancel]
            · by_cases hm1 : m.val = t + 1
              · obtain ⟨_, _, m01, _, m11⟩ := hblocks.2.2.1 ⟨t, by omega⟩ ht_in
                rw [show m = ⟨t + 1, ht1⟩ from Fin.ext hm1, m01, m11, add_neg_cancel]
              · rcases hblocks.2.1 ⟨t, by omega⟩ m (by dsimp; omega) with ⟨s, _, hs0, hm1'⟩ | hz0
                · exfalso; dsimp at hs0 hm1'; exact hm1 (by omega)
                · rcases hblocks.2.1 ⟨t + 1, ht1⟩ m (by dsimp; omega) with ⟨s, hs, hs1, _⟩ | hz1
                  · exfalso; dsimp at hs1; exact ht1_not (hs1 ▸ hs)
                  · rw [hz0, hz1, add_zero]
          · have hrow_eq : (fun m : Fin n ↦
                b.repr ((b ⟨t, by omega⟩ - b ⟨t + 1, ht1⟩) *
                  (b ⟨t, by omega⟩ - b ⟨t + 1, ht1⟩)) m) =
                M.row ⟨t, Nat.lt_of_succ_lt (hblocks.1 t ht_in).1⟩ +
                  M.row ⟨t + 1, (hblocks.1 t ht_in).1⟩ := by
              have h01 : b ⟨t, by omega⟩ * b ⟨t + 1, ht1⟩ = 0 :=
                hb _ _ (Fin.ne_of_val_ne (by simp))
              have h10 : b ⟨t + 1, ht1⟩ * b ⟨t, by omega⟩ = 0 :=
                hb _ _ (Fin.ne_of_val_ne (by simp))
              have hmul : (b ⟨t, by omega⟩ - b ⟨t + 1, ht1⟩) *
                  (b ⟨t, by omega⟩ - b ⟨t + 1, ht1⟩) =
                  b ⟨t, by omega⟩ * b ⟨t, by omega⟩ + b ⟨t + 1, ht1⟩ * b ⟨t + 1, ht1⟩ := by
                rw [sub_mul, mul_sub, mul_sub, h01, h10, sub_zero, zero_sub, sub_neg_eq_add]
              ext m
              rw [hmul, map_add, Finsupp.add_apply, basis_repr_mul_self_eq_row,
                basis_repr_mul_self_eq_row, Pi.add_apply]
            rw [hrow_eq, ← prefix_row_span_eq_kernel hblocks hrk ht_pos (by omega)
              (fun hp ↦ hboundary ⟨ht_pos, hp⟩)]
            exact row_add_next_notMem_prefix_span_two hblocks hrk ht_pos ht_in
        · have hbnd1 : ¬ (0 < t + 1 ∧ t + 1 - 1 ∈ starts) := by
            rintro ⟨_, h⟩; rw [show t + 1 - 1 = t by omega] at h; exact ht_in h
          have ih1 := ih (k - (t + 1)) (by omega) (t + 1) (by omega) rfl hbnd1
          obtain ⟨_, w', hw'W, hw'_supp, hw'_ker⟩ := ih1.2.2 (by omega)
          have ht_ne0 : b.repr w' ⟨t, by omega⟩ ≠ 0 := fun hz ↦ by
            apply hw'_ker
            refine ⟨hw'_supp, ?_⟩
            have hnot2 : ¬ (2 ≤ t + 1 ∧ t + 1 - 2 ∈ starts) := by
              rintro ⟨hp, h⟩; exact hboundary ⟨by omega, by simpa using h⟩
            change (if 2 ≤ t + 1 ∧ t + 1 - 2 ∈ starts then
                b.repr w' ⟨t + 1 - 2, by omega⟩ = b.repr w' ⟨t + 1 - 1, by omega⟩
              else b.repr w' ⟨t + 1 - 1, by omega⟩ = 0)
            simp only [hnot2, ↓reduceIte]
            exact hz
          have ht_neg : ∀ r ∈ S_neg, t ≠ r ∧ t ≠ r + 1 := fun r hr ↦
            ⟨fun h ↦ ht_in (h ▸ hSneg r hr), fun h ↦ by
              have hp : 0 < t := by omega
              exact hboundary ⟨hp, by simpa [h] using hSneg r hr⟩⟩
          have ht_bas : (⟨t, by omega⟩ : Fin n) ∈ S_bas :=
            mem_Sbas_of_repr_ne_zero hblocks hopt hW hopt_ge ht_lt_k ht_neg hw'W ht_ne0
          have hb_t_mem : b ⟨t, by omega⟩ ∈ W := by
            change b ⟨t, by omega⟩ ∈ W.toSubmodule; rw [hW]
            exact Submodule.mem_sup_left (Submodule.mem_sup_left
              (Submodule.subset_span ⟨_, ht_bas, rfl⟩))
          refine ⟨fun _ h_in ↦ (ht_in h_in).elim, fun _ _ _ ↦ ⟨by omega, hb_t_mem⟩,
            fun ht_pos ↦ ?_⟩
          have hnot_prev : ¬ (0 < t ∧ t - 1 ∈ starts) := hboundary
          refine ⟨by omega, b ⟨t, by omega⟩ * b ⟨t, by omega⟩, W.mul_mem hb_t_mem hb_t_mem, ?_, ?_⟩
          · intro m hm
            rw [basis_repr_mul_self_eq_row, Matrix.row_apply]
            by_cases hm0 : m.val = t
            · rw [show m = ⟨t, by omega⟩ from Fin.ext hm0]
              exact hblocks.2.2.2 ⟨t, by omega⟩ ht_in hnot_prev
            · rcases hblocks.2.1 ⟨t, by omega⟩ m (by dsimp; omega) with ⟨s, hs, hs0, _⟩ | hz
              · exfalso; dsimp at hs0; exact ht_in (hs0 ▸ hs)
              · exact hz
          · have hrow_eq : (fun m : Fin n ↦ b.repr (b ⟨t, by omega⟩ * b ⟨t, by omega⟩) m) =
                M.row ⟨t, by omega⟩ := by
              ext m; rw [basis_repr_mul_self_eq_row]
            rw [hrow_eq, ← prefix_row_span_eq_kernel hblocks hrk ht_pos (by omega)
              (fun hp ↦ hboundary ⟨ht_pos, hp⟩)]
            exact row_next_notMem_prefix_span_one hblocks hrk ht_pos (by omega) ht_in
              (fun hp ↦ hboundary ⟨ht_pos, hp⟩)
  refine ⟨fun s hs_lt hs_not hs_prev ↦ ?_, fun r hr_in hr_lt ↦ ?_⟩
  · exact (hdown (k - s.val) s.val (Nat.le_of_lt hs_lt) rfl hs_prev).2.1 hs_lt hs_not hs_prev |>.2
  · have hbnd : ¬ (0 < r ∧ r - 1 ∈ starts) := fun ⟨_, hp⟩ ↦ by
      have := (hblocks.1 (r - 1) hp).2
      rw [show r - 1 + 1 = r by omega] at this
      exact this hr_in
    exact (hdown (k - r) r (Nat.le_of_lt hr_lt) rfl hbnd).1 hr_lt hr_in

end PrefixPropagation

end Papers.arxiv_2502_05619
end
