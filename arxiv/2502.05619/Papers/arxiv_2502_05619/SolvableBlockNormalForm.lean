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


public import Papers.arxiv_2502_05619.SolvableOneDimModularity

import PaperLib.Algebra.EvolutionAlgebra.Structure
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Normal-Form Subalgebra Classification for Single-Block Solvable Evolution Algebras

Formalization of the subalgebra lattice classification and distributivity proof for a solvable
evolution algebra with structure matrix `[[[1, 1], [-1, -1]], 0; C, L]` where `L` is strictly
lower triangular with nonzero subdiagonal entries (`L_{i+1, i} ≠ 0`), used in Theorem 6.3 of
Ladra, Páez-Guillán, and Pérez-Rodríguez (`arXiv:2502.05619`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2502_05619

open EvolutionAlgebra NonAssocAlgebra

section BlockNormalForm

private theorem normalized_block_basis_mul_rules {K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A]
    {n : ℕ} (hm : 2 ≤ n) (b : Module.Basis (Fin n) K A) (hb : IsNaturalBasis b)
    (C : Matrix (Fin (n - 2)) (Fin 2) K)
    (L : Matrix (Fin (n - 2)) (Fin (n - 2)) K)
    (hmat : structureMatrix b =
      (Matrix.fromBlocks (maxIndexTwoDimMatrix K)
        (0 : Matrix (Fin 2) (Fin (n - 2)) K) C L).submatrix
        (blockSplitEquiv hm).symm (blockSplitEquiv hm).symm) :
    let e₀ := b ⟨0, by omega⟩
    let e₁ := b ⟨1, by omega⟩
    (e₀ * e₀ = e₀ + e₁) ∧
    (e₁ * e₁ = -(e₀ + e₁)) ∧
    (e₀ * e₁ = 0) ∧
    (e₁ * e₀ = 0) ∧
    (∀ u : Fin (n - 2),
      b ⟨2 + u.val, by omega⟩ * b ⟨2 + u.val, by omega⟩ =
        C u 0 • e₀ + C u 1 • e₁ + ∑ v : Fin (n - 2), L u v • b ⟨2 + v.val, by omega⟩) := by
  intro e₀ e₁
  have hb0 : e₀ * e₀ = e₀ + e₁ := by
    rw [mul_self_eq_sum_structureMatrix b ⟨0, by omega⟩]
    have h0_eq : (⟨0, by omega⟩ : Fin n) = blockSplitEquiv hm (Sum.inl 0) := by
      ext; rw [blockSplitEquiv_inl_val]; rfl
    have h1_eq : (⟨1, by omega⟩ : Fin n) = blockSplitEquiv hm (Sum.inl 1) := by
      ext; rw [blockSplitEquiv_inl_val]; rfl
    rw [← Equiv.sum_comp (blockSplitEquiv hm), Fintype.sum_sum_type, Fin.sum_univ_two]
    have hright : (∑ v : Fin (n - 2),
        structureMatrix b ⟨0, by omega⟩ (blockSplitEquiv hm (Sum.inr v)) •
          b (blockSplitEquiv hm (Sum.inr v))) = 0 := by
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      rw [h0_eq, hmat, Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
        Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_smul]
    have h00 : structureMatrix b ⟨0, by omega⟩ (blockSplitEquiv hm (Sum.inl 0)) = 1 := by
      rw [h0_eq, hmat]; simp [maxIndexTwoDimMatrix_apply]
    have h01 : structureMatrix b ⟨0, by omega⟩ (blockSplitEquiv hm (Sum.inl 1)) = 1 := by
      rw [h0_eq, hmat]; simp [maxIndexTwoDimMatrix_apply]
    rw [hright, add_zero, h00, h01, ← h0_eq, ← h1_eq, one_smul, one_smul]
  have hb1 : e₁ * e₁ = -(e₀ + e₁) := by
    rw [mul_self_eq_sum_structureMatrix b ⟨1, by omega⟩]
    have h0_eq : (⟨0, by omega⟩ : Fin n) = blockSplitEquiv hm (Sum.inl 0) := by
      ext; rw [blockSplitEquiv_inl_val]; rfl
    have h1_eq : (⟨1, by omega⟩ : Fin n) = blockSplitEquiv hm (Sum.inl 1) := by
      ext; rw [blockSplitEquiv_inl_val]; rfl
    rw [← Equiv.sum_comp (blockSplitEquiv hm), Fintype.sum_sum_type, Fin.sum_univ_two]
    have hright : (∑ v : Fin (n - 2),
        structureMatrix b ⟨1, by omega⟩ (blockSplitEquiv hm (Sum.inr v)) •
          b (blockSplitEquiv hm (Sum.inr v))) = 0 := by
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      rw [h1_eq, hmat, Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
        Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_smul]
    have h10 : structureMatrix b ⟨1, by omega⟩ (blockSplitEquiv hm (Sum.inl 0)) = -1 := by
      rw [h1_eq, hmat]; simp [maxIndexTwoDimMatrix_apply]
    have h11 : structureMatrix b ⟨1, by omega⟩ (blockSplitEquiv hm (Sum.inl 1)) = -1 := by
      rw [h1_eq, hmat]; simp [maxIndexTwoDimMatrix_apply]
    rw [hright, add_zero, h10, h11, ← h0_eq, ← h1_eq, neg_one_smul, neg_one_smul, ← neg_add]
  have he01 : e₀ * e₁ = 0 := hb _ _ (by intro h; have := congrArg Fin.val h; simp at this)
  have he10 : e₁ * e₀ = 0 := hb _ _ (by intro h; have := congrArg Fin.val h; simp at this)
  refine ⟨hb0, hb1, he01, he10, fun u ↦ ?_⟩
  rw [mul_self_eq_sum_structureMatrix b ⟨2 + u.val, by omega⟩,
    ← Equiv.sum_comp (blockSplitEquiv hm), Fintype.sum_sum_type, Fin.sum_univ_two]
  have hu_eq : (⟨2 + u.val, by omega⟩ : Fin n) = blockSplitEquiv hm (Sum.inr u) := by
    ext; rw [blockSplitEquiv_inr_val]
  have h0_eq : (⟨0, by omega⟩ : Fin n) = blockSplitEquiv hm (Sum.inl 0) := by
    ext; rw [blockSplitEquiv_inl_val]; rfl
  have h1_eq : (⟨1, by omega⟩ : Fin n) = blockSplitEquiv hm (Sum.inl 1) := by
    ext; rw [blockSplitEquiv_inl_val]; rfl
  rw [hu_eq, hmat]
  simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂]
  rw [← h0_eq, ← h1_eq]
  congr 1

private theorem subalgebra_classification_of_normalized_block_basis {K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [FiniteDimensional K A] (hchar : ringChar K ≠ 2) {n : ℕ} (hm : 2 ≤ n)
    (b : Module.Basis (Fin n) K A) (hb : IsNaturalBasis b)
    (C : Matrix (Fin (n - 2)) (Fin 2) K)
    (L : Matrix (Fin (n - 2)) (Fin (n - 2)) K)
    (hL_tri : ∀ u v : Fin (n - 2), u ≤ v → L u v = 0)
    (hL_sub : ∀ i : Fin (n - 3), L ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩ ≠ 0)
    (hmat : structureMatrix b =
      (Matrix.fromBlocks (maxIndexTwoDimMatrix K)
        (0 : Matrix (Fin 2) (Fin (n - 2)) K) C L).submatrix
        (blockSplitEquiv hm).symm (blockSplitEquiv hm).symm)
    (hcodim : Module.finrank K (squareSubmodule K A) = n - 1) :
    let e₀ := b ⟨0, by omega⟩
    let e₁ := b ⟨1, by omega⟩
    let P₀ := Submodule.span K {e₀ + e₁}
    let M : ℕ → Submodule K A := fun k ↦
      Submodule.span K (insert (e₀ - e₁)
        {x : A | ∃ u : Fin (n - 2), u.val < k ∧ x = b ⟨2 + u.val, by omega⟩})
    let T : ℕ → Submodule K A := fun k ↦
      Submodule.span K {x : A | ∃ i : Fin n, i.val < 2 + k ∧ x = b i}
    ∀ U : NonUnitalSubalgebra K A,
      U = ⊥ ∨ U.toSubmodule = P₀ ∨
      (∃ k : ℕ, k ≤ n - 2 ∧ U.toSubmodule = M k) ∨
      (∃ k : ℕ, k ≤ n - 2 ∧ U.toSubmodule = T k) := by
  intro e₀ e₁ P₀ M T U; classical
  have h2ne : (2 : K) ≠ 0 := two_ne_zero_of_ringChar_ne_two hchar
  obtain ⟨hb0, hb1, he01, he10, hb_high_sq⟩ :=
    normalized_block_basis_mul_rules hm b hb C L hmat
  have hC0_diff : ∀ (h3 : 3 ≤ n), C ⟨0, by omega⟩ 0 ≠ C ⟨0, by omega⟩ 1 := by
    intro h3 heq
    let f : Fin (n - 1) → A := fun j ↦
      if hj : j.val = 0 then e₀ + e₁
      else b ⟨1 + j.val, by omega⟩ * b ⟨1 + j.val, by omega⟩
    have hsq_le : squareSubmodule K A ≤ Submodule.span K (Set.range f) := by
      rw [squareSubmodule_eq_span_mul_self b hb, Submodule.span_le]
      rintro _ ⟨i, rfl⟩; dsimp only
      by_cases hi0 : i.val = 0
      · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [hi_eq, show b ⟨0, by omega⟩ * b ⟨0, by omega⟩ = f ⟨0, by omega⟩ by
          simp only [f, ↓reduceDIte]; exact hb0]
        exact Submodule.subset_span ⟨⟨0, by omega⟩, rfl⟩
      · by_cases hi1 : i.val = 1
        · have hi_eq : i = ⟨1, by omega⟩ := Fin.ext hi1
          rw [hi_eq, show b ⟨1, by omega⟩ * b ⟨1, by omega⟩ = -f ⟨0, by omega⟩ by
            simp only [f, ↓reduceDIte]; exact hb1]
          exact Submodule.neg_mem _ (Submodule.subset_span ⟨⟨0, by omega⟩, rfl⟩)
        · have hi_eq : b i * b i = f ⟨i.val - 1, by omega⟩ := by
            simp only [f, show i.val - 1 ≠ 0 by omega, ↓reduceDIte]
            have hi' : (⟨1 + (i.val - 1), by omega⟩ : Fin n) = i := Fin.ext (by simp; omega)
            rw [hi']
          rw [hi_eq]
          exact Submodule.subset_span ⟨⟨i.val - 1, by omega⟩, rfl⟩
    have hb2_sq : b ⟨2, by omega⟩ * b ⟨2, by omega⟩ = C ⟨0, by omega⟩ 0 • (e₀ + e₁) := by
      have h := hb_high_sq ⟨0, by omega⟩
      have hL0 : ∑ v : Fin (n - 2), L ⟨0, by omega⟩ v • b ⟨2 + v.val, by omega⟩ = 0 :=
        Finset.sum_eq_zero fun v _ ↦ by
          rw [hL_tri ⟨0, by omega⟩ v (Fin.le_def.mpr (by dsimp; omega)), zero_smul]
      rw [hL0, add_zero (C ⟨0, by omega⟩ 0 • b ⟨0, by omega⟩ +
        C ⟨0, by omega⟩ 1 • b ⟨1, by omega⟩), ← heq, ← smul_add] at h
      calc b ⟨2, by omega⟩ * b ⟨2, by omega⟩
          = b ⟨2 + (⟨0, by omega⟩ : Fin (n - 2)).val, by omega⟩ *
              b ⟨2 + (⟨0, by omega⟩ : Fin (n - 2)).val, by omega⟩ := rfl
        _ = C ⟨0, by omega⟩ 0 • (e₀ + e₁) := by exact h
    have hrange_eq : Submodule.span K (Set.range f) =
        Submodule.span K (Set.range fun j : Fin (n - 2) ↦
          if hj : j.val = 0 then e₀ + e₁
          else b ⟨2 + j.val, by omega⟩ * b ⟨2 + j.val, by omega⟩) := by
      refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
      · rintro _ ⟨j, rfl⟩
        by_cases hj0 : j.val = 0
        · simp only [f, hj0, ↓reduceDIte]
          exact Submodule.subset_span ⟨⟨0, by omega⟩, by simp⟩
        · by_cases hj1 : j.val = 1
          · simp only [f, hj1, one_ne_zero, ↓reduceDIte]
            have hidx : (⟨1 + 1, by omega⟩ : Fin n) = ⟨2, by omega⟩ := Fin.ext rfl
            rw [hidx, hb2_sq]
            exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨0, by omega⟩, by simp⟩)
          · simp only [f, hj0, ↓reduceDIte]
            have hidx : (⟨1 + j.val, by omega⟩ : Fin n) = ⟨2 + (j.val - 1), by omega⟩ :=
              Fin.ext (by simp; omega)
            rw [hidx]
            exact Submodule.subset_span ⟨⟨j.val - 1, by omega⟩, by
              simp [show j.val - 1 ≠ 0 by omega]⟩
      · rintro _ ⟨j, rfl⟩
        by_cases hj0 : j.val = 0
        · simp only [hj0, ↓reduceDIte]
          exact Submodule.subset_span ⟨⟨0, by omega⟩, by simp [f]⟩
        · simp only [hj0, ↓reduceDIte]
          have hidx : (⟨2 + j.val, by omega⟩ : Fin n) = ⟨1 + (j.val + 1), by omega⟩ :=
            Fin.ext (by simp; omega)
          rw [hidx]
          exact Submodule.subset_span ⟨⟨j.val + 1, by omega⟩, by simp [f]⟩
    have hfin_le : Module.finrank K (squareSubmodule K A) ≤ n - 2 := by
      have h1 := Submodule.finrank_mono (hsq_le.trans (le_of_eq hrange_eq))
      have h2 := finrank_range_le_card (R := K) (fun j : Fin (n - 2) ↦
        if hj : j.val = 0 then e₀ + e₁
        else b ⟨2 + j.val, by omega⟩ * b ⟨2 + j.val, by omega⟩)
      rw [Set.finrank, Fintype.card_fin] at h2
      exact h1.trans h2
    rw [hcodim] at hfin_le; omega
  have hT0_cases : ∀ W : NonUnitalSubalgebra K A, W.toSubmodule ≤ T 0 →
      W = ⊥ ∨ W.toSubmodule = P₀ ∨ W.toSubmodule = M 0 ∨ W.toSubmodule = T 0 := by
    intro W hW_le
    let φ : OfMatrix (maxIndexTwoDimMatrix K) →ₙₐ[K] A :=
      { toFun := fun x ↦ x 0 • e₀ + x 1 • e₁
        map_add' := fun x y ↦ by simp only [ofMatrix_add_apply, add_smul]; abel
        map_zero' := by change (0 : K) • e₀ + (0 : K) • e₁ = 0; simp
        map_smul' := fun r x ↦ by
          change (r * x 0) • e₀ + (r * x 1) • e₁ = r • (x 0 • e₀ + x 1 • e₁)
          simp only [mul_smul, smul_add]
        map_mul' := fun x y ↦ by
          have hmul : (x * y) 0 = x 0 * y 0 - x 1 * y 1 := by
            rw [ofMatrix_mul_apply, Fin.sum_univ_two]
            simp [maxIndexTwoDimMatrix_apply, sub_eq_add_neg]
          have hmul1 : (x * y) 1 = x 0 * y 0 - x 1 * y 1 := by
            rw [ofMatrix_mul_apply, Fin.sum_univ_two]
            simp [maxIndexTwoDimMatrix_apply, sub_eq_add_neg]
          rw [hmul, hmul1, add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
            smul_mul_assoc, mul_smul_comm, smul_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
            smul_mul_assoc, mul_smul_comm, smul_smul, hb0, hb1, he01, he10]
          simp only [smul_zero, zero_add, add_zero, smul_neg, smul_add, sub_smul]
          abel }
    let W' : NonUnitalSubalgebra K (OfMatrix (maxIndexTwoDimMatrix K)) := W.comap φ
    have hW_eq_map : W.toSubmodule = W'.toSubmodule.map (φ : _ →ₗ[K] A) := by
      refine le_antisymm (fun x hx ↦ ?_) (Submodule.map_le_iff_le_comap.mpr fun _ h ↦ h)
      have hxT := hW_le hx
      have hx_exp : x = b.repr x ⟨0, by omega⟩ • e₀ + b.repr x ⟨1, by omega⟩ • e₁ := by
        conv_lhs => rw [← b.sum_repr x]
        rw [Finset.sum_eq_add ⟨0, by omega⟩ ⟨1, by omega⟩
          (by intro h; have := congrArg Fin.val h; simp at this)]
        · intro i _ ⟨hi0, hi1⟩
          have hi_ge : 2 ≤ i.val := by
            have h0 : i.val ≠ 0 := fun h ↦ hi0 (Fin.ext h)
            have h1 : i.val ≠ 1 := fun h ↦ hi1 (Fin.ext h)
            omega
          have h0 : b.repr x i = 0 := by
            have hker : T 0 ≤ LinearMap.ker (b.coord i) := by
              dsimp only [T]
              refine Submodule.span_le.mpr ?_
              rintro _ ⟨j, hj, rfl⟩
              rw [SetLike.mem_coe, LinearMap.mem_ker, b.coord_apply, b.repr_self,
                Finsupp.single_eq_of_ne]
              intro h; have := congrArg Fin.val h; omega
            exact hker hxT
          rw [h0, zero_smul]
        · intro h; exact (h (Finset.mem_univ _)).elim
        · intro h; exact (h (Finset.mem_univ _)).elim
      let y : OfMatrix (maxIndexTwoDimMatrix K) :=
        ![b.repr x ⟨0, by omega⟩, b.repr x ⟨1, by omega⟩]
      refine Submodule.mem_map.mpr ⟨y, ?_, ?_⟩
      · change φ y ∈ W; simpa [φ, y, ← hx_exp] using hx
      · simpa [φ, y] using hx_exp.symm
    rcases subalgebra_maxIndexTwoDimMatrix_cases hchar W' with hbot | hUp | hUm | htop
    · left; apply NonUnitalSubalgebra.toSubmodule_injective
      rw [hW_eq_map, hbot, NonUnitalAlgebra.toSubmodule_bot, Submodule.map_bot,
        NonUnitalAlgebra.toSubmodule_bot]
    · right; left
      rw [hW_eq_map, hUp, Submodule.map_span, Set.image_singleton]
      have hφp : (φ : _ →ₗ[K] A) (stdBasis (maxIndexTwoDimMatrix K) 0 +
          stdBasis (maxIndexTwoDimMatrix K) 1) = e₀ + e₁ := by
        change φ (stdBasis (maxIndexTwoDimMatrix K) 0 +
          stdBasis (maxIndexTwoDimMatrix K) 1) = e₀ + e₁
        rw [map_add]; simp [φ]
      rw [hφp]
    · right; right; left
      rw [hW_eq_map, hUm, Submodule.map_span, Set.image_singleton]
      have hφm : (φ : _ →ₗ[K] A) (stdBasis (maxIndexTwoDimMatrix K) 0 -
          stdBasis (maxIndexTwoDimMatrix K) 1) = e₀ - e₁ := by
        change φ (stdBasis (maxIndexTwoDimMatrix K) 0 -
          stdBasis (maxIndexTwoDimMatrix K) 1) = e₀ - e₁
        rw [map_sub]; simp [φ]
      rw [hφm]
      have hM0 : M 0 = Submodule.span K {e₀ - e₁} := by
        dsimp only [M]; congr 1; ext x; simp
      exact hM0.symm
    · right; right; right
      rw [hW_eq_map, htop, NonUnitalAlgebra.top_toSubmodule, Submodule.map_top]
      dsimp only [T]
      refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
      · rintro _ ⟨x, rfl⟩
        change x 0 • e₀ + x 1 • e₁ ∈ Submodule.span K _
        exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨0, by omega⟩, by simp, rfl⟩))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨1, by omega⟩, by simp, rfl⟩))
      · rintro _ ⟨i, hi, rfl⟩
        by_cases hi0 : i.val = 0
        · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0]
          exact ⟨stdBasis (maxIndexTwoDimMatrix K) 0, by
            change φ (stdBasis (maxIndexTwoDimMatrix K) 0) = b ⟨0, by omega⟩
            simp [φ, e₀]⟩
        · rw [show i = ⟨1, by omega⟩ from Fin.ext (by dsimp at hi ⊢; omega)]
          exact ⟨stdBasis (maxIndexTwoDimMatrix K) 1, by
            change φ (stdBasis (maxIndexTwoDimMatrix K) 1) = b ⟨1, by omega⟩
            simp [φ, e₁]⟩
  by_cases hU_le_T0 : U.toSubmodule ≤ T 0
  · rcases hT0_cases U hU_le_T0 with h1 | h2 | h3 | h4
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl ⟨0, Nat.zero_le _, h3⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨0, Nat.zero_le _, h4⟩))
  · have hn3 : 3 ≤ n := by
      by_contra hlt3; apply hU_le_T0; intro x _; rw [← b.sum_repr x]
      refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span ⟨i, by omega, rfl⟩
    let S_hi : Finset (Fin (n - 2)) := Finset.univ.filter fun u : Fin (n - 2) ↦
      ∃ x ∈ U, b.repr x ⟨2 + u.val, by omega⟩ ≠ 0
    have hS_ne : S_hi.Nonempty := by
      by_contra h_empty; rw [Finset.not_nonempty_iff_eq_empty] at h_empty
      apply hU_le_T0; intro x hx; rw [← b.sum_repr x]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      by_cases hi2 : i.val < 2
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi2, rfl⟩)
      · have hnot : ⟨i.val - 2, by omega⟩ ∉ S_hi := by rw [h_empty]; simp
        simp only [S_hi, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
          not_and] at hnot
        have h0 : b.repr x i = 0 := by
          have hi_eq : i = ⟨2 + (i.val - 2), by omega⟩ := Fin.ext (by simp; omega)
          rw [hi_eq]; exact not_not.mp (hnot x hx)
        rw [h0, zero_smul]; exact Submodule.zero_mem _
    let u_max : Fin (n - 2) := S_hi.max' hS_ne
    let k := u_max.val + 1
    have hk_le : k ≤ n - 2 := by have := u_max.isLt; omega
    have hU_le_Tk : U.toSubmodule ≤ T k := by
      intro x hx; rw [← b.sum_repr x]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      by_cases hik : i.val < 2 + k
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hik, rfl⟩)
      · have hu_gt : u_max < ⟨i.val - 2, by omega⟩ := by
          dsimp only [k] at hik; exact Fin.lt_def.mpr (by dsimp; omega)
        have hnot : ⟨i.val - 2, by omega⟩ ∉ S_hi := fun hm ↦
          not_lt_of_ge (Finset.le_max' S_hi _ hm) hu_gt
        simp only [S_hi, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
          not_and] at hnot
        have h0 : b.repr x i = 0 := by
          have hi_eq : i = ⟨2 + (i.val - 2), by omega⟩ := Fin.ext (by simp; omega)
          rw [hi_eq]; exact not_not.mp (hnot x hx)
        rw [h0, zero_smul]; exact Submodule.zero_mem _
    obtain ⟨x₀, hx₀U, hx₀_max⟩ :=
      (Finset.mem_filter.mp (Finset.max'_mem S_hi hS_ne)).2
    have hplenary_mem : ∀ (x : A), x ∈ U → ∀ d : ℕ, plenaryPow x (d + 1) ∈ U := fun x hx d ↦ by
      induction d with
      | zero => exact hx
      | succ d ih =>
        have hpow : plenaryPow x (d + 2) = plenaryPow x (d + 1) * plenaryPow x (d + 1) := rfl
        rw [hpow]; exact U.mul_mem ih ih
    have hplenary_lead : ∀ (r : ℕ) (hr : r ≤ u_max.val),
        b.repr (plenaryPow x₀ (r + 1)) ⟨2 + (u_max.val - r), by omega⟩ ≠ 0 ∧
        ∀ v : Fin (n - 2), u_max.val - r < v.val →
          b.repr (plenaryPow x₀ (r + 1)) ⟨2 + v.val, by omega⟩ = 0 := by
      intro r; induction r with
      | zero =>
        intro _
        refine ⟨hx₀_max, fun v hv ↦ ?_⟩
        have hnot : v ∉ S_hi := fun hm ↦
          not_lt_of_ge (Finset.le_max' S_hi v hm) (Fin.lt_def.mpr (by omega))
        simp only [S_hi, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
          not_and] at hnot
        change b.repr x₀ ⟨2 + v.val, by omega⟩ = 0
        exact not_not.mp (hnot x₀ hx₀U)
      | succ r ih =>
        intro hr
        obtain ⟨hlead, habove⟩ := ih (by omega)
        let z := plenaryPow x₀ (r + 1)
        have hpow : plenaryPow x₀ (r + 1 + 1) = z * z := rfl
        rw [hpow, hb.mul_eq_sum_repr]
        have hsq_coord : ∀ (i : Fin n) (w : Fin (n - 2)),
            b.repr (b i * b i) ⟨2 + w.val, by omega⟩ =
              if hi2 : 2 ≤ i.val then L ⟨i.val - 2, by omega⟩ w else 0 := fun i w ↦ by
          by_cases hi2 : 2 ≤ i.val
          · simp only [hi2, ↓reduceDIte]
            have hb_sq : b i * b i =
                b ⟨2 + (i.val - 2), by omega⟩ * b ⟨2 + (i.val - 2), by omega⟩ :=
              congrArg (fun k ↦ b k * b k) (Fin.ext (by dsimp; omega))
            have hsq := hb_high_sq ⟨i.val - 2, by omega⟩
            dsimp only at hsq
            rw [hb_sq, hsq]
            simp only [map_add, map_smul, map_sum, b.repr_self, Finsupp.add_apply,
              smul_eq_mul, Finsupp.smul_single, mul_one]
            have h0_ne : (⟨0, by omega⟩ : Fin n) ≠ ⟨2 + w.val, by omega⟩ := by
              intro h; have := congrArg Fin.val h; dsimp at this; omega
            have h1_ne : (⟨1, by omega⟩ : Fin n) ≠ ⟨2 + w.val, by omega⟩ := by
              intro h; have := congrArg Fin.val h; dsimp at this; omega
            rw [Finsupp.single_eq_of_ne' h0_ne, Finsupp.single_eq_of_ne' h1_ne,
              add_zero, zero_add]
            have hsum_app : ∀ s : Finset (Fin (n - 2)),
                (∑ v ∈ s, Finsupp.single (⟨2 + v.val, by omega⟩ : Fin n)
                  (L ⟨i.val - 2, by omega⟩ v)) ⟨2 + w.val, by omega⟩ =
                ∑ v ∈ s, (Finsupp.single (⟨2 + v.val, by omega⟩ : Fin n)
                  (L ⟨i.val - 2, by omega⟩ v)) ⟨2 + w.val, by omega⟩ := fun s ↦
              Finset.induction_on s (by simp) fun a s ha ihs ↦ by
                simp [Finset.sum_insert ha, Finsupp.add_apply, ihs]
            rw [hsum_app, Finset.sum_eq_single w]
            · simp
            · intro v _ hvw
              have hne : (⟨2 + v.val, by omega⟩ : Fin n) ≠ ⟨2 + w.val, by omega⟩ := by
                intro h; exact hvw (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
              simp [hne]
            · intro hni; exact (hni (Finset.mem_univ w)).elim
          · simp only [hi2, ↓reduceDIte]
            have hne0 : (⟨0, by omega⟩ : Fin n) ≠ ⟨2 + w.val, by omega⟩ := by
              intro h; have := congrArg Fin.val h; dsimp at this; omega
            have hne1 : (⟨1, by omega⟩ : Fin n) ≠ ⟨2 + w.val, by omega⟩ := by
              intro h; have := congrArg Fin.val h; dsimp at this; omega
            by_cases hi0 : i.val = 0
            · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0,
                show b ⟨0, by omega⟩ * b ⟨0, by omega⟩ = e₀ + e₁ from hb0]
              simp only [e₀, e₁, map_add, b.repr_self, Finsupp.add_apply,
                Finsupp.single_eq_of_ne' hne0, Finsupp.single_eq_of_ne' hne1, add_zero]
            · rw [show i = ⟨1, by omega⟩ from Fin.ext (by dsimp; omega),
                show b ⟨1, by omega⟩ * b ⟨1, by omega⟩ = -(e₀ + e₁) from hb1]
              simp only [e₀, e₁, map_neg, map_add, b.repr_self, Finsupp.neg_apply,
                Finsupp.add_apply, Finsupp.single_eq_of_ne' hne0,
                Finsupp.single_eq_of_ne' hne1, add_zero, neg_zero]
        have hsum_coord : ∀ w : Fin (n - 2),
            b.repr (∑ i ∈ (b.repr z).support, (b.repr z i * b.repr z i) • (b i * b i))
              ⟨2 + w.val, by omega⟩ =
            ∑ u : Fin (n - 2), (b.repr z ⟨2 + u.val, by omega⟩) ^ 2 * L u w := by
          intro w
          rw [map_sum]
          have hsupp_eq :
              (∑ i ∈ (b.repr z).support, b.repr ((b.repr z i * b.repr z i) • (b i * b i)))
                ⟨2 + w.val, by omega⟩ =
              ∑ i : Fin n, (b.repr z i * b.repr z i) *
                b.repr (b i * b i) ⟨2 + w.val, by omega⟩ := by
            have h1 : ∀ s : Finset (Fin n),
                (∑ i ∈ s, b.repr ((b.repr z i * b.repr z i) • (b i * b i)))
                  ⟨2 + w.val, by omega⟩ =
                ∑ i ∈ s, (b.repr z i * b.repr z i) *
                  b.repr (b i * b i) ⟨2 + w.val, by omega⟩ := fun s ↦
              Finset.induction_on s (by simp) fun a s ha ihs ↦ by
                rw [Finset.sum_insert ha, Finsupp.add_apply, map_smul, Finsupp.smul_apply,
                  smul_eq_mul, ihs, Finset.sum_insert ha]
            rw [h1, Finset.sum_subset (Finset.subset_univ _)]
            intro i _ hni; simp [Finsupp.notMem_support_iff.mp hni]
          rw [hsupp_eq, ← Equiv.sum_comp (blockSplitEquiv hm), Fintype.sum_sum_type,
            Fin.sum_univ_two]
          have h0 : (blockSplitEquiv hm (Sum.inl 0)).val = 0 := blockSplitEquiv_inl_val hm 0
          have h1 : (blockSplitEquiv hm (Sum.inl 1)).val = 1 := blockSplitEquiv_inl_val hm 1
          rw [hsq_coord _ w, hsq_coord _ w]
          simp only [h0, h1, show ¬ (2 ≤ 0) by omega, show ¬ (2 ≤ 1) by omega, ↓reduceDIte,
            mul_zero, add_zero, zero_add]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          have hu_val : (blockSplitEquiv hm (Sum.inr u)).val = 2 + u.val :=
            blockSplitEquiv_inr_val hm u
          have hu_eq : blockSplitEquiv hm (Sum.inr u) = ⟨2 + u.val, by omega⟩ := Fin.ext hu_val
          rw [hu_eq, hsq_coord _ w]
          have hu' : (⟨2 + u.val - 2, by omega⟩ : Fin (n - 2)) = u := Fin.ext (by simp)
          simp only [show 2 ≤ 2 + u.val by omega, ↓reduceDIte, sq, hu']
        refine ⟨?_, fun v hv ↦ ?_⟩
        · rw [hsum_coord ⟨u_max.val - (r + 1), by omega⟩]
          let u₀ : Fin (n - 2) := ⟨u_max.val - r, by omega⟩
          rw [Finset.sum_eq_single u₀]
          · have hsub_ne : L u₀ ⟨u_max.val - (r + 1), by omega⟩ ≠ 0 := by
              have hu0_eq : u₀ = ⟨(u_max.val - (r + 1)) + 1, by omega⟩ :=
                Fin.ext (by simp [u₀]; omega)
              rw [hu0_eq]; exact hL_sub ⟨u_max.val - (r + 1), by omega⟩
            exact mul_ne_zero (pow_ne_zero 2 hlead) hsub_ne
          · intro u _ hu_ne
            by_cases hgt : u_max.val - r < u.val
            · rw [habove u hgt]; simp
            · have hlt : u.val < u_max.val - r := by
                have : u.val ≠ u_max.val - r := fun h ↦ hu_ne (Fin.ext h)
                omega
              rw [hL_tri u _ (Fin.le_def.mpr (by dsimp; omega)), mul_zero]
          · intro hni; exact (hni (Finset.mem_univ u₀)).elim
        · rw [hsum_coord]
          refine Finset.sum_eq_zero fun u _ ↦ ?_
          by_cases hgt : u_max.val - r < u.val
          · rw [habove u hgt]; simp
          · rw [hL_tri u v (Fin.le_def.mpr (by omega)), mul_zero]
    obtain ⟨hlead_bot', hzero_above_bot'⟩ := hplenary_lead u_max.val le_rfl
    have hlead_bot : b.repr (plenaryPow x₀ (u_max.val + 1)) ⟨2, by omega⟩ ≠ 0 := by
      convert hlead_bot' using 2; ext; simp
    have hzero_above_bot : ∀ v : Fin (n - 2), 0 < v.val →
        b.repr (plenaryPow x₀ (u_max.val + 1)) ⟨2 + v.val, by omega⟩ = 0 :=
      fun v hv ↦ hzero_above_bot' v (by simp only [tsub_self]; exact hv)
    let z_bot := plenaryPow x₀ (u_max.val + 1)
    have hz_bot_U : z_bot ∈ U := hplenary_mem x₀ hx₀U u_max.val
    have hz_bot_sq_U : z_bot * z_bot ∈ U := U.mul_mem hz_bot_U hz_bot_U
    have hz_bot_expand : z_bot =
        b.repr z_bot ⟨0, by omega⟩ • e₀ + b.repr z_bot ⟨1, by omega⟩ • e₁ +
          b.repr z_bot ⟨2, by omega⟩ • b ⟨2, by omega⟩ := by
      conv_lhs => rw [← b.sum_repr z_bot]
      have hsub : Finset.univ =
          ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin n)) ∪
            Finset.univ.filter fun j : Fin n ↦ 3 ≤ j.val := by
        ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton, Finset.mem_filter, true_and, true_iff, Fin.ext_iff]; omega
      rw [hsub, Finset.sum_union, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
      · have hrest0 : ∑ j ∈ Finset.univ.filter fun j : Fin n ↦ 3 ≤ j.val,
            b.repr z_bot j • b j = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          have h0 := hzero_above_bot ⟨j.val - 2, by omega⟩ (by dsimp; omega)
          have hj_eq : (⟨2 + (j.val - 2), by omega⟩ : Fin n) = j := Fin.ext (by simp; omega)
          rw [hj_eq] at h0; rw [h0, zero_smul]
        rw [hrest0, add_zero, add_assoc]
      · simp [Fin.ext_iff]
      · simp [Fin.ext_iff]
      · rw [Finset.disjoint_left]; intro j hj1 hj2
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hj1
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj2; omega
    have hz_bot_sq_eq : z_bot * z_bot =
        ((b.repr z_bot ⟨0, by omega⟩) ^ 2 - (b.repr z_bot ⟨1, by omega⟩) ^ 2) • (e₀ + e₁) +
          ((b.repr z_bot ⟨2, by omega⟩) ^ 2) • (b ⟨2, by omega⟩ * b ⟨2, by omega⟩) := by
      have he02 : e₀ * b ⟨2, by omega⟩ = 0 :=
        hb _ _ (by intro h; have := congrArg Fin.val h; simp at this)
      have he20 : b ⟨2, by omega⟩ * e₀ = 0 :=
        hb _ _ (by intro h; have := congrArg Fin.val h; simp at this)
      have he12 : e₁ * b ⟨2, by omega⟩ = 0 :=
        hb _ _ (by intro h; have := congrArg Fin.val h; simp at this)
      have he21 : b ⟨2, by omega⟩ * e₁ = 0 :=
        hb _ _ (by intro h; have := congrArg Fin.val h; simp at this)
      conv_lhs => rw [hz_bot_expand]
      simp only [e₀, e₁, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
        hb0, hb1, he01, he10, he02, he20, he12, he21, smul_zero, zero_add, add_zero, sq]
      module
    have hb2_sq : b ⟨2, by omega⟩ * b ⟨2, by omega⟩ =
        C ⟨0, by omega⟩ 0 • e₀ + C ⟨0, by omega⟩ 1 • e₁ := by
      have h := hb_high_sq ⟨0, by omega⟩
      have hL0 : ∑ v : Fin (n - 2), L ⟨0, by omega⟩ v • b ⟨2 + v.val, by omega⟩ = 0 :=
        Finset.sum_eq_zero fun v _ ↦ by
          rw [hL_tri ⟨0, by omega⟩ v (Fin.le_def.mpr (by dsimp; omega)), zero_smul]
      rw [hL0, add_zero (C ⟨0, by omega⟩ 0 • b ⟨0, by omega⟩ +
        C ⟨0, by omega⟩ 1 • b ⟨1, by omega⟩)] at h
      calc b ⟨2, by omega⟩ * b ⟨2, by omega⟩
          = b ⟨2 + (⟨0, by omega⟩ : Fin (n - 2)).val, by omega⟩ *
              b ⟨2 + (⟨0, by omega⟩ : Fin (n - 2)).val, by omega⟩ := rfl
        _ = C ⟨0, by omega⟩ 0 • e₀ + C ⟨0, by omega⟩ 1 • e₁ := h
    have hz_bot_sq_T0 : z_bot * z_bot ∈ T 0 := by
      rw [hz_bot_sq_eq, hb2_sq]
      refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
      · exact Submodule.add_mem _
          (Submodule.subset_span ⟨⟨0, by omega⟩, by simp, rfl⟩)
          (Submodule.subset_span ⟨⟨1, by omega⟩, by simp, rfl⟩)
      · exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨0, by omega⟩, by simp, rfl⟩))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨1, by omega⟩, by simp, rfl⟩))
    have hz_bot_sq_ne : z_bot * z_bot ≠ 0 := by
      intro h0
      have hc0 := congrArg (fun x ↦ b.repr x ⟨0, by omega⟩) h0
      have hc1 := congrArg (fun x ↦ b.repr x ⟨1, by omega⟩) h0
      rw [hz_bot_sq_eq, hb2_sq] at hc0 hc1
      simp only [e₀, e₁, map_add, map_smul, map_zero, b.repr_self, Finsupp.add_apply,
        Finsupp.smul_apply, Finsupp.zero_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by intro h; have := congrArg Fin.val h; simp at this :
          (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩),
        Finsupp.single_eq_of_ne (by intro h; have := congrArg Fin.val h; simp at this :
          (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩),
        smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] at hc0 hc1
      have hdiff : (b.repr z_bot ⟨2, by omega⟩) ^ 2 *
          (C ⟨0, by omega⟩ 0 - C ⟨0, by omega⟩ 1) = 0 := by linear_combination hc0 - hc1
      exact mul_ne_zero (pow_ne_zero 2 hlead_bot)
        (sub_ne_zero.mpr (hC0_diff hn3)) hdiff
    let T0_alg : NonUnitalSubalgebra K A :=
      { carrier := T 0
        mul_mem' := fun {x y} hx hy ↦ by
          rw [hb.mul_eq_sum_repr]
          refine Submodule.sum_mem _ fun i _ ↦ ?_
          by_cases hi2 : i.val < 2
          · by_cases hi0 : i.val = 0
            · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0,
                show b ⟨0, by omega⟩ * b ⟨0, by omega⟩ = e₀ + e₁ from hb0]
              dsimp only [e₀, e₁]
              exact Submodule.smul_mem _ _ (Submodule.add_mem _
                (Submodule.subset_span ⟨⟨0, by omega⟩, by simp, rfl⟩)
                (Submodule.subset_span ⟨⟨1, by omega⟩, by simp, rfl⟩))
            · rw [show i = ⟨1, by omega⟩ from Fin.ext (by dsimp; omega),
                show b ⟨1, by omega⟩ * b ⟨1, by omega⟩ = -(e₀ + e₁) from hb1]
              dsimp only [e₀, e₁]
              exact Submodule.smul_mem _ _ (Submodule.neg_mem _ (Submodule.add_mem _
                (Submodule.subset_span ⟨⟨0, by omega⟩, by simp, rfl⟩)
                (Submodule.subset_span ⟨⟨1, by omega⟩, by simp, rfl⟩)))
          · have h0 : b.repr x i = 0 := by
              have hker : T 0 ≤ LinearMap.ker (b.coord i) := by
                dsimp only [T]
                refine Submodule.span_le.mpr ?_
                rintro _ ⟨j, hj, rfl⟩
                rw [SetLike.mem_coe, LinearMap.mem_ker, b.coord_apply, b.repr_self,
                  Finsupp.single_eq_of_ne]
                intro h; have := congrArg Fin.val h; omega
              exact hker hx
            rw [h0, zero_mul, zero_smul]; exact Submodule.zero_mem _
        zero_mem' := Submodule.zero_mem _
        add_mem' := Submodule.add_mem _
        smul_mem' := fun c _ hx ↦ Submodule.smul_mem _ c hx }
    have hem_in_U : e₀ - e₁ ∈ U := by
      rcases hT0_cases (U ⊓ T0_alg) (fun _ h ↦ h.2) with hbot | hP0 | hM0 | hT0
      · exfalso; apply hz_bot_sq_ne
        have hmem : z_bot * z_bot ∈ (U ⊓ T0_alg) := ⟨hz_bot_sq_U, hz_bot_sq_T0⟩
        rwa [hbot, NonUnitalAlgebra.mem_bot] at hmem
      · exfalso
        have hmem : z_bot * z_bot ∈ P₀ := by
          rw [← hP0]; exact ⟨hz_bot_sq_U, hz_bot_sq_T0⟩
        rcases Submodule.mem_span_singleton.mp hmem with ⟨γ, hγ⟩
        have hc0 := congrArg (fun x ↦ b.repr x ⟨0, by omega⟩) hγ
        have hc1 := congrArg (fun x ↦ b.repr x ⟨1, by omega⟩) hγ
        rw [hz_bot_sq_eq, hb2_sq] at hc0 hc1
        simp only [e₀, e₁, map_add, map_smul, b.repr_self, Finsupp.add_apply, Finsupp.smul_apply,
          Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by intro h; have := congrArg Fin.val h; simp at this :
            (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩),
          Finsupp.single_eq_of_ne (by intro h; have := congrArg Fin.val h; simp at this :
            (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩),
          smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] at hc0 hc1
        have hdiff : (b.repr z_bot ⟨2, by omega⟩) ^ 2 *
            (C ⟨0, by omega⟩ 0 - C ⟨0, by omega⟩ 1) = 0 := by linear_combination hc1 - hc0
        exact mul_ne_zero (pow_ne_zero 2 hlead_bot)
          (sub_ne_zero.mpr (hC0_diff hn3)) hdiff
      · have hmem : e₀ - e₁ ∈ (U ⊓ T0_alg).toSubmodule := by
          rw [hM0]; exact Submodule.subset_span (Set.mem_insert _ _)
        exact hmem.1
      · have hmem : e₀ - e₁ ∈ (U ⊓ T0_alg).toSubmodule := by
          rw [hT0]; exact Submodule.sub_mem _
            (Submodule.subset_span ⟨⟨0, by omega⟩, by simp, rfl⟩)
            (Submodule.subset_span ⟨⟨1, by omega⟩, by simp, rfl⟩)
        exact hmem.1
    have hbasis_in_U : ∀ (m : ℕ) (hm_le : m ≤ u_max.val),
        b ⟨2 + m, by omega⟩ ∈ U := by
      intro m; induction m using Nat.strong_induction_on with
      | ind m ih =>
        cases m with
        | zero =>
          intro _
          let α := b.repr z_bot ⟨0, by omega⟩
          let β := b.repr z_bot ⟨1, by omega⟩
          let c := b.repr z_bot ⟨2, by omega⟩
          have he₀ : (α + β) * (2 : K)⁻¹ + (α - β) * (2 : K)⁻¹ = α := by
            field_simp [h2ne]; ring
          have he₁ : (α + β) * (2 : K)⁻¹ - (α - β) * (2 : K)⁻¹ = β := by
            field_simp [h2ne]; ring
          have hz_exp : z_bot = ((α + β) * (2 : K)⁻¹) • (e₀ + e₁) +
              ((α - β) * (2 : K)⁻¹) • (e₀ - e₁) + c • b ⟨2, by omega⟩ := by
            dsimp only [α, β] at he₀ he₁
            rw [hz_bot_expand]; conv_lhs => rw [← he₀, ← he₁]
            module
          let y := z_bot - ((α - β) * (2 : K)⁻¹) • (e₀ - e₁)
          have hyU : y ∈ U := U.sub_mem hz_bot_U (U.smul_mem _ hem_in_U)
          have hy_eq : y = ((α + β) * (2 : K)⁻¹) • (e₀ + e₁) + c • b ⟨2, by omega⟩ := by
            dsimp [y]; rw [hz_exp]; abel
          have hem_mul_y : (e₀ - e₁) * y = (α + β) • (e₀ + e₁) := by
            have he_orth : (e₀ - e₁) * b ⟨2, by omega⟩ = 0 := by
              rw [sub_mul,
                hb _ _ (by intro h; have := congrArg Fin.val h; simp at this),
                hb _ _ (by intro h; have := congrArg Fin.val h; simp at this), sub_zero]
            rw [hy_eq, mul_add, mul_smul_comm, mul_smul_comm, he_orth, smul_zero, add_zero,
              sub_mul, mul_add, mul_add, hb0, hb1, he01, he10]
            simp only [zero_add, add_zero, sub_neg_eq_add, ← two_smul K, smul_smul]
            congr 1; field_simp [h2ne]
          have h_ep_term_in_U : ((α + β) * (2 : K)⁻¹) • (e₀ + e₁) ∈ U := by
            by_cases hab0 : α + β = 0
            · simp [hab0]
            · have hmul_U : (α + β) • (e₀ + e₁) ∈ U := hem_mul_y ▸ U.mul_mem hem_in_U hyU
              have hep_U : e₀ + e₁ ∈ U := by
                have h := U.smul_mem (α + β)⁻¹ hmul_U
                rwa [smul_smul, inv_mul_cancel₀ hab0, one_smul] at h
              exact U.smul_mem _ hep_U
          have hc_mul_U : c • b ⟨2, by omega⟩ ∈ U := by
            have heq : c • b ⟨2, by omega⟩ =
                y - ((α + β) * (2 : K)⁻¹) • (e₀ + e₁) := by rw [hy_eq]; abel
            rw [heq]; exact U.sub_mem hyU h_ep_term_in_U
          have hres := U.smul_mem c⁻¹ hc_mul_U
          rw [smul_smul, inv_mul_cancel₀ hlead_bot, one_smul] at hres
          exact hres
        | succ m =>
          intro hm_le
          let r := u_max.val - (m + 1)
          obtain ⟨hlead', habove'⟩ := hplenary_lead r (by dsimp [r]; omega)
          have hsub_r : u_max.val - r = m + 1 := by dsimp [r]; omega
          have hlead : b.repr (plenaryPow x₀ (r + 1)) ⟨2 + (m + 1), by omega⟩ ≠ 0 := by
            convert hlead' using 2; ext; simp [hsub_r]
          have habove : ∀ v : Fin (n - 2), m + 1 < v.val →
              b.repr (plenaryPow x₀ (r + 1)) ⟨2 + v.val, by omega⟩ = 0 :=
            fun v hv ↦ habove' v (by omega)
          let z := plenaryPow x₀ (r + 1)
          have hzU : z ∈ U := hplenary_mem x₀ hx₀U r
          let tail := ∑ t : Fin (m + 1),
            b.repr z ⟨2 + t.val, by omega⟩ • b ⟨2 + t.val, by omega⟩
          have htail_U : tail ∈ U :=
            Submodule.sum_mem U.toSubmodule fun t _ ↦
              U.smul_mem _ (ih t.val (by omega) (by omega))
          let w := z - tail
          have hwU : w ∈ U := U.sub_mem hzU htail_U
          let α := b.repr w ⟨0, by omega⟩
          let β := b.repr w ⟨1, by omega⟩
          let c := b.repr z ⟨2 + (m + 1), by omega⟩
          have hw_exp : w = ((α + β) * (2 : K)⁻¹) • (e₀ + e₁) +
              ((α - β) * (2 : K)⁻¹) • (e₀ - e₁) + c • b ⟨2 + (m + 1), by omega⟩ := by
            apply b.repr.injective; ext j
            simp only [map_add, map_sub, map_smul, b.repr_self, Finsupp.add_apply,
              Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, e₀, e₁]
            by_cases hj0 : j.val = 0
            · have hne10 : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by
                intro h; have := congrArg Fin.val h; dsimp at this; omega
              have hne20 : (⟨2 + (m + 1), by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by
                intro h; have := congrArg Fin.val h; dsimp at this; omega
              rw [show j = ⟨0, by omega⟩ from Fin.ext hj0]
              simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne' hne10,
                Finsupp.single_eq_of_ne' hne20, mul_one, mul_zero, add_zero, sub_zero, α]
              field_simp [h2ne]; ring
            · by_cases hj1 : j.val = 1
              · have hne01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
                  intro h; have := congrArg Fin.val h; dsimp at this; omega
                have hne21 : (⟨2 + (m + 1), by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
                  intro h; have := congrArg Fin.val h; dsimp at this; omega
                rw [show j = ⟨1, by omega⟩ from Fin.ext hj1]
                simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne' hne01,
                  Finsupp.single_eq_of_ne' hne21, mul_one, mul_zero, add_zero, zero_sub,
                  zero_add, β]
                field_simp [h2ne]; ring
              · by_cases hj_u : j.val = 2 + (m + 1)
                · have hne0u : (⟨0, by omega⟩ : Fin n) ≠ ⟨2 + (m + 1), by omega⟩ := by
                    intro h; have := congrArg Fin.val h; dsimp at this; omega
                  have hne1u : (⟨1, by omega⟩ : Fin n) ≠ ⟨2 + (m + 1), by omega⟩ := by
                    intro h; have := congrArg Fin.val h; dsimp at this; omega
                  rw [show j = ⟨2 + (m + 1), by omega⟩ from Fin.ext hj_u]
                  simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne' hne0u,
                    Finsupp.single_eq_of_ne' hne1u, mul_one, mul_zero, add_zero, zero_add,
                    sub_zero, c]
                  dsimp [w, tail]
                  rw [map_sub, map_sum, Finsupp.sub_apply, Finsupp.coe_finsetSum, Finset.sum_apply]
                  have htail0 : (∑ t : Fin (m + 1),
                      (b.repr (b.repr z ⟨2 + t.val, by omega⟩ • b ⟨2 + t.val, by omega⟩))
                        ⟨2 + (m + 1), by omega⟩) = 0 := by
                    refine Finset.sum_eq_zero fun t _ ↦ ?_
                    have hne : (⟨2 + t.val, by omega⟩ : Fin n) ≠ ⟨2 + (m + 1), by omega⟩ := by
                      intro h; have := congrArg Fin.val h; dsimp at this; omega
                    simp [map_smul, b.repr_self, Finsupp.single_eq_of_ne' hne]
                  rw [htail0, sub_zero]
                · have hne0 : (⟨0, by omega⟩ : Fin n) ≠ j := fun h ↦ hj0 (congrArg Fin.val h).symm
                  have hne1 : (⟨1, by omega⟩ : Fin n) ≠ j := fun h ↦ hj1 (congrArg Fin.val h).symm
                  have hneu : (⟨2 + (m + 1), by omega⟩ : Fin n) ≠ j :=
                    fun h ↦ hj_u (congrArg Fin.val h).symm
                  simp only [Finsupp.single_eq_of_ne' hne0, Finsupp.single_eq_of_ne' hne1,
                    Finsupp.single_eq_of_ne' hneu, mul_zero, add_zero, sub_zero]
                  by_cases hj_lt : j.val < 2 + (m + 1)
                  · dsimp [w, tail]
                    rw [map_sub, map_sum, Finsupp.sub_apply, Finsupp.coe_finsetSum,
                      Finset.sum_apply,
                      Finset.sum_eq_single (⟨j.val - 2, by omega⟩ : Fin (m + 1))]
                    · have hj_eq : (⟨2 + (j.val - 2), by omega⟩ : Fin n) = j :=
                        Fin.ext (by dsimp; omega)
                      simp [hj_eq, map_smul, b.repr_self]
                    · intro t _ ht_ne
                      have hne : (⟨2 + t.val, by omega⟩ : Fin n) ≠ j := by
                        intro h; apply ht_ne
                        exact Fin.ext (by have := congrArg Fin.val h; dsimp at this ⊢; omega)
                      simp [map_smul, b.repr_self, Finsupp.single_eq_of_ne' hne]
                    · intro hni; exact (hni (Finset.mem_univ _)).elim
                  · have h0 := habove ⟨j.val - 2, by omega⟩ (by dsimp; omega)
                    have hj_eq : (⟨2 + (j.val - 2), by omega⟩ : Fin n) = j :=
                      Fin.ext (by dsimp; omega)
                    rw [hj_eq] at h0
                    dsimp [w, tail]
                    rw [map_sub, map_sum, Finsupp.sub_apply, Finsupp.coe_finsetSum,
                      Finset.sum_apply, h0, zero_sub, neg_eq_zero]
                    refine Finset.sum_eq_zero fun t _ ↦ ?_
                    have hne : (⟨2 + t.val, by omega⟩ : Fin n) ≠ j := by
                      intro h; have := congrArg Fin.val h; dsimp at this; omega
                    simp [map_smul, b.repr_self, Finsupp.single_eq_of_ne' hne]
          let y := w - ((α - β) * (2 : K)⁻¹) • (e₀ - e₁)
          have hyU : y ∈ U := U.sub_mem hwU (U.smul_mem _ hem_in_U)
          have hy_eq : y = ((α + β) * (2 : K)⁻¹) • (e₀ + e₁) +
              c • b ⟨2 + (m + 1), by omega⟩ := by
            dsimp [y]; rw [hw_exp]; abel
          have hem_mul_y : (e₀ - e₁) * y = (α + β) • (e₀ + e₁) := by
            have he_orth : (e₀ - e₁) * b ⟨2 + (m + 1), by omega⟩ = 0 := by
              rw [sub_mul,
                hb _ _ (by intro h; have := congrArg Fin.val h; dsimp at this; omega),
                hb _ _ (by intro h; have := congrArg Fin.val h; dsimp at this; omega), sub_zero]
            rw [hy_eq, mul_add, mul_smul_comm, mul_smul_comm, he_orth, smul_zero, add_zero,
              sub_mul, mul_add, mul_add, hb0, hb1, he01, he10]
            simp only [zero_add, add_zero, sub_neg_eq_add, ← two_smul K, smul_smul]
            congr 1; field_simp [h2ne]
          have h_ep_term_in_U : ((α + β) * (2 : K)⁻¹) • (e₀ + e₁) ∈ U := by
            by_cases hab0 : α + β = 0
            · simp [hab0]
            · have hmul_U : (α + β) • (e₀ + e₁) ∈ U := hem_mul_y ▸ U.mul_mem hem_in_U hyU
              have hep_U : e₀ + e₁ ∈ U := by
                have h := U.smul_mem (α + β)⁻¹ hmul_U
                rwa [smul_smul, inv_mul_cancel₀ hab0, one_smul] at h
              exact U.smul_mem _ hep_U
          have hc_mul_U : c • b ⟨2 + (m + 1), by omega⟩ ∈ U := by
            have heq : c • b ⟨2 + (m + 1), by omega⟩ =
                y - ((α + β) * (2 : K)⁻¹) • (e₀ + e₁) := by rw [hy_eq]; abel
            rw [heq]; exact U.sub_mem hyU h_ep_term_in_U
          have hres := U.smul_mem c⁻¹ hc_mul_U
          rw [smul_smul, inv_mul_cancel₀ hlead, one_smul] at hres
          exact hres
    have hMk_le_U : M k ≤ U.toSubmodule := by
      dsimp only [M]
      refine Submodule.span_le.mpr ?_
      rintro _ (rfl | ⟨u, hu, rfl⟩)
      · exact hem_in_U
      · exact hbasis_in_U u.val (by dsimp [k] at hu; omega)
    have hfin_Tk : Module.finrank K (T k) = 2 + k := by
      let fT : Fin (2 + k) → A := fun j ↦ b ⟨j.val, by omega⟩
      have hfT_li : LinearIndependent K fT :=
        b.linearIndependent.comp (fun j : Fin (2 + k) ↦ (⟨j.val, by omega⟩ : Fin n))
          (fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; simpa using this))
      have hfT_rng : Set.range fT = {x : A | ∃ i : Fin n, i.val < 2 + k ∧ x = b i} := by
        ext x; simp only [Set.mem_range, fT, Set.mem_ofPred_eq]
        exact ⟨fun ⟨j, hj⟩ ↦ ⟨⟨j.val, by omega⟩, j.isLt, hj.symm⟩,
          fun ⟨i, hi, hx⟩ ↦ ⟨⟨i.val, hi⟩, hx.symm⟩⟩
      change Module.finrank K (Submodule.span K _) = 2 + k
      rw [← hfT_rng, finrank_span_eq_card hfT_li, Fintype.card_fin]
    have hfin_Mk : Module.finrank K (M k) = 1 + k := by
      let fM : Fin (k + 1) → A := fun j ↦
        if hj : j.val = 0 then e₀ - e₁ else b ⟨1 + j.val, by omega⟩
      have hfM_li : LinearIndependent K fM := by
        rw [Fintype.linearIndependent_iff]; intro c hc
        have hc0_coord := congrArg (fun x ↦ b.repr x ⟨0, by omega⟩) hc
        rw [map_sum, map_zero, Finsupp.zero_apply, Finsupp.coe_finsetSum, Finset.sum_apply,
          Fin.sum_univ_succ] at hc0_coord
        have htail0 : ∀ i : Fin k,
            b.repr (c i.succ • fM i.succ) ⟨0, by omega⟩ = 0 := fun i ↦ by
          simp only [fM, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
            map_smul, b.repr_self, Finsupp.smul_apply, smul_eq_mul]
          rw [Finsupp.single_eq_of_ne (by intro h; have := congrArg Fin.val h; simp at this)]
          ring
        simp only [htail0, Finset.sum_const_zero, add_zero] at hc0_coord
        simp only [fM, Fin.val_zero, ↓reduceDIte, e₀, e₁, map_smul, map_sub, b.repr_self,
          Finsupp.smul_apply, Finsupp.sub_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne' (by intro h; have := congrArg Fin.val h; dsimp at this; omega :
            (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩),
          smul_eq_mul, mul_one, sub_zero] at hc0_coord
        have hc0_eq : c 0 = 0 := hc0_coord
        intro j; refine Fin.cases hc0_eq (fun i ↦ ?_) j
        have hci_coord := congrArg (fun x ↦ b.repr x ⟨2 + i.val, by omega⟩) hc
        rw [map_sum, map_zero, Finsupp.zero_apply, Finsupp.coe_finsetSum, Finset.sum_apply,
          Fin.sum_univ_succ, hc0_eq, zero_smul, map_zero, Finsupp.zero_apply, zero_add,
          Finset.sum_eq_single i] at hci_coord
        · simp only [fM, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
            map_smul, b.repr_self, Finsupp.smul_apply, smul_eq_mul] at hci_coord
          have hidx : (⟨1 + (i.val + 1), by omega⟩ : Fin n) = ⟨2 + i.val, by omega⟩ :=
            Fin.ext (by simp; omega)
          rw [hidx, Finsupp.single_eq_same, mul_one] at hci_coord; exact hci_coord
        · intro r _ hri
          simp only [fM, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
            map_smul, b.repr_self, Finsupp.smul_apply, smul_eq_mul]
          have hne : (⟨1 + (r.val + 1), by omega⟩ : Fin n) ≠ ⟨2 + i.val, by omega⟩ := by
            intro h; apply hri; ext; have := congrArg Fin.val h; simp at this; omega
          rw [Finsupp.single_eq_of_ne' hne, mul_zero]
        · intro hni; exact (hni (Finset.mem_univ i)).elim
      have hfM_rng : Set.range fM = insert (e₀ - e₁)
          {x : A | ∃ u : Fin (n - 2), u.val < k ∧ x = b ⟨2 + u.val, by omega⟩} := by
        ext x; simp only [Set.mem_range, fM, Set.mem_insert_iff, Set.mem_ofPred_eq]
        refine ⟨?_, ?_⟩
        · rintro ⟨j, rfl⟩
          by_cases hj0 : j.val = 0
          · simp [hj0]
          · simp only [hj0, ↓reduceDIte]
            right; refine ⟨⟨j.val - 1, by omega⟩, by dsimp; omega, ?_⟩
            have hj' : (⟨1 + j.val, by omega⟩ : Fin n) = ⟨2 + (j.val - 1), by omega⟩ :=
              Fin.ext (by simp; omega)
            rw [hj']
        · rintro (rfl | ⟨u, hu, rfl⟩)
          · exact ⟨⟨0, by omega⟩, by simp⟩
          · refine ⟨⟨u.val + 1, by omega⟩, ?_⟩
            dsimp only [fM]
            simp only [show u.val + 1 ≠ 0 by omega, ↓reduceDIte]
            have hu' : (⟨1 + (u.val + 1), by omega⟩ : Fin n) = ⟨2 + u.val, by omega⟩ :=
              Fin.ext (by simp; omega)
            rw [hu']
      change Module.finrank K (Submodule.span K _) = 1 + k
      rw [← hfM_rng, finrank_span_eq_card hfM_li, Fintype.card_fin]; omega
    have hfin_between := Submodule.finrank_mono hMk_le_U
    have hfin_above := Submodule.finrank_mono hU_le_Tk
    by_cases heq_dim : Module.finrank K U.toSubmodule = 1 + k
    · right; right; left
      exact ⟨k, hk_le, (Submodule.eq_of_le_of_finrank_eq hMk_le_U
        (hfin_Mk.trans heq_dim.symm)).symm⟩
    · right; right; right
      exact ⟨k, hk_le, Submodule.eq_of_le_of_finrank_eq hU_le_Tk (by omega)⟩

theorem isDistributiveLattice_of_normalized_block_basis {K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [FiniteDimensional K A] (hchar : ringChar K ≠ 2) {n : ℕ} (hm : 2 ≤ n)
    (b : Module.Basis (Fin n) K A) (hb : IsNaturalBasis b)
    (C : Matrix (Fin (n - 2)) (Fin 2) K)
    (L : Matrix (Fin (n - 2)) (Fin (n - 2)) K)
    (hL_tri : ∀ u v : Fin (n - 2), u ≤ v → L u v = 0)
    (hL_sub : ∀ i : Fin (n - 3), L ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩ ≠ 0)
    (hmat : structureMatrix b =
      (Matrix.fromBlocks (maxIndexTwoDimMatrix K)
        (0 : Matrix (Fin 2) (Fin (n - 2)) K) C L).submatrix
        (blockSplitEquiv hm).symm (blockSplitEquiv hm).symm)
    (hcodim : Module.finrank K (squareSubmodule K A) = n - 1) :
    IsDistribLattice (NonUnitalSubalgebra K A) := by
  classical
  have h2ne : (2 : K) ≠ 0 := two_ne_zero_of_ringChar_ne_two hchar
  let e₀ := b ⟨0, by omega⟩
  let e₁ := b ⟨1, by omega⟩
  let P₀ := Submodule.span K {e₀ + e₁}
  let M : ℕ → Submodule K A := fun k ↦
    Submodule.span K (insert (e₀ - e₁)
      {x : A | ∃ u : Fin (n - 2), u.val < k ∧ x = b ⟨2 + u.val, by omega⟩})
  let T : ℕ → Submodule K A := fun k ↦
    Submodule.span K {x : A | ∃ i : Fin n, i.val < 2 + k ∧ x = b i}
  have hcases := subalgebra_classification_of_normalized_block_basis
    hchar hm b hb C L hL_tri hL_sub hmat hcodim
  obtain ⟨hb0, hb1, _, _, hb_high_sq⟩ :=
    normalized_block_basis_mul_rules hm b hb C L hmat
  let inv : NonUnitalSubalgebra K A → Bool × Bool × ℕ := fun U ↦
    (decide (e₀ + e₁ ∈ U), decide (e₀ - e₁ ∈ U),
      ((Finset.univ : Finset (Fin (n - 2))).filter fun u ↦ b ⟨2 + u.val, by omega⟩ ∈ U).card)
  have hmem_coord : ∀ (S : Set (Fin n)) (i : Fin n),
      b i ∈ Submodule.span K (b '' S) ↔ i ∈ S := fun S i ↦ by
    refine ⟨fun hmem ↦ ?_, fun hiS ↦ Submodule.subset_span ⟨i, hiS, rfl⟩⟩
    have hsupp := (mem_span_image_iff_support_subset b S (b i)).mp hmem
    rw [support_basis] at hsupp; exact hsupp (by simp)
  have hep_not_M : ∀ k : ℕ, e₀ + e₁ ∉ M k := fun k hmem ↦ by
    have hle : M k ≤ LinearMap.ker (b.coord ⟨0, by omega⟩ + b.coord ⟨1, by omega⟩) := by
      dsimp only [M]
      refine Submodule.span_le.mpr ?_
      rintro _ (rfl | ⟨u, _, rfl⟩)
      · simp [LinearMap.mem_ker, e₀, e₁, b.coord_apply, b.repr_self,
          Finsupp.single_eq_of_ne (by intro h; have := congrArg Fin.val h; simp at this :
            (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩),
          Finsupp.single_eq_of_ne (by intro h; have := congrArg Fin.val h; simp at this :
            (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩)]
      · rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.add_apply, b.coord_apply,
          b.coord_apply, b.repr_self,
          Finsupp.single_eq_of_ne' (by intro h; have := congrArg Fin.val h; dsimp at this; omega :
            (⟨2 + u.val, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩),
          Finsupp.single_eq_of_ne' (by intro h; have := congrArg Fin.val h; dsimp at this; omega :
            (⟨2 + u.val, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩),
          add_zero]
    have h0 := hle hmem
    simp only [LinearMap.mem_ker, LinearMap.add_apply, map_add, e₀, e₁, b.coord_apply,
      b.repr_self, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by intro h; have := congrArg Fin.val h; simp at this :
        (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩),
      Finsupp.single_eq_of_ne (by intro h; have := congrArg Fin.val h; simp at this :
        (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩),
      add_zero, zero_add] at h0
    exact h2ne (by linear_combination h0)
  have hem_not_P0 : e₀ - e₁ ∉ P₀ := by
    rw [Submodule.mem_span_singleton]; rintro ⟨c, hc⟩
    have h0 := congrArg (fun x ↦ b.repr x ⟨0, by omega⟩) hc
    have h1 := congrArg (fun x ↦ b.repr x ⟨1, by omega⟩) hc
    simp only [e₀, e₁, map_smul, map_add, map_sub, b.repr_self, Finsupp.smul_apply,
      Finsupp.add_apply, Finsupp.sub_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by intro h; have := congrArg Fin.val h; simp at this :
        (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩),
      Finsupp.single_eq_of_ne (by intro h; have := congrArg Fin.val h; simp at this :
        (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩),
      smul_eq_mul, mul_one, add_zero, zero_add, sub_zero, zero_sub] at h0 h1
    rw [h0] at h1; exact h2ne (by linear_combination h1)
  have hhi_not_P0 : ∀ u : Fin (n - 2), b ⟨2 + u.val, by omega⟩ ∉ P₀ := fun u hmem ↦ by
    rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
    have h := congrArg (fun x ↦ b.repr x ⟨2 + u.val, by omega⟩) hc
    simp only [e₀, e₁, map_smul, map_add, b.repr_self, Finsupp.smul_apply, Finsupp.add_apply,
      Finsupp.single_apply, Fin.ext_iff] at h
    simp only [show (0 : ℕ) ≠ 2 + u.val by omega, show (1 : ℕ) ≠ 2 + u.val by omega,
      ↓reduceIte, add_zero, smul_zero] at h
    exact zero_ne_one h
  have hhi_mem_M : ∀ (k : ℕ) (u : Fin (n - 2)),
      b ⟨2 + u.val, by omega⟩ ∈ M k ↔ u.val < k := fun k u ↦ by
    refine ⟨fun hmem ↦ ?_, fun hu ↦ Submodule.subset_span (Set.mem_insert_of_mem _ ⟨u, hu, rfl⟩)⟩
    by_contra hge
    have hle : M k ≤ LinearMap.ker (b.coord ⟨2 + u.val, by omega⟩) := by
      dsimp only [M]
      refine Submodule.span_le.mpr ?_
      rintro _ (rfl | ⟨v, hv, rfl⟩)
      · have h0_ne : (⟨0, by omega⟩ : Fin n) ≠ ⟨2 + u.val, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        have h1_ne : (⟨1, by omega⟩ : Fin n) ≠ ⟨2 + u.val, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        rw [SetLike.mem_coe, LinearMap.mem_ker, b.coord_apply, map_sub]
        change b.repr (b ⟨0, by omega⟩) ⟨2 + u.val, by omega⟩ -
          b.repr (b ⟨1, by omega⟩) ⟨2 + u.val, by omega⟩ = 0
        rw [b.repr_self, b.repr_self, Finsupp.single_eq_of_ne' h0_ne,
          Finsupp.single_eq_of_ne' h1_ne, sub_self]
      · rw [SetLike.mem_coe, LinearMap.mem_ker, b.coord_apply, b.repr_self,
          Finsupp.single_eq_of_ne]
        intro h; have := congrArg Fin.val h; dsimp at this; omega
    have h0 := hle hmem
    simp [LinearMap.mem_ker, b.coord_apply, b.repr_self] at h0
  have hhi_mem_T : ∀ (k : ℕ) (u : Fin (n - 2)),
      b ⟨2 + u.val, by omega⟩ ∈ T k ↔ u.val < k := fun k u ↦ by
    have hTeq : T k = Submodule.span K (b '' {i : Fin n | i.val < 2 + k}) := by
      dsimp only [T]; congr 1; ext x; simp only [Set.mem_ofPred_eq, Set.mem_image, eq_comm]
    rw [hTeq, hmem_coord]; simp
  have hcard_lt : ∀ k : ℕ, k ≤ n - 2 →
      ((Finset.univ : Finset (Fin (n - 2))).filter fun u ↦ u.val < k).card = k := fun k hk ↦ by
    refine (Finset.card_bij (fun (u : Fin (n - 2)) _ ↦ u.val)
      (fun u hu ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hu).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun m hm ↦ ⟨⟨m, by have := Finset.mem_range.mp hm; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)).trans
      (Finset.card_range k)
  have hinv_bot : inv ⊥ = (false, false, 0) := by
    have hep_ne0 : e₀ + e₁ ≠ 0 := fun h0 ↦ by
      have h := congrArg (fun x ↦ b.repr x ⟨0, by omega⟩) h0
      simp [e₀, e₁, b.repr_self,
        Finsupp.single_eq_of_ne' (by intro h; have := congrArg Fin.val h; simp at this :
          (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩)] at h
    have hem_ne0 : e₀ - e₁ ≠ 0 := fun h0 ↦ by
      have h := congrArg (fun x ↦ b.repr x ⟨0, by omega⟩) h0
      simp [e₀, e₁, b.repr_self,
        Finsupp.single_eq_of_ne' (by intro h; have := congrArg Fin.val h; simp at this :
          (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩)] at h
    simp [inv, NonUnitalAlgebra.mem_bot, hep_ne0, hem_ne0, b.ne_zero]
  have hinv_P0 : ∀ U : NonUnitalSubalgebra K A, U.toSubmodule = P₀ →
      inv U = (true, false, 0) := fun U hU ↦ by
    have hp : e₀ + e₁ ∈ U := by
      change e₀ + e₁ ∈ U.toSubmodule; rw [hU]; exact Submodule.subset_span rfl
    have hm' : e₀ - e₁ ∉ U := by
      change e₀ - e₁ ∈ U.toSubmodule → False; rw [hU]; exact hem_not_P0
    have hhi : ∀ u : Fin (n - 2), b ⟨2 + u.val, by omega⟩ ∉ U := fun u ↦ by
      change b ⟨2 + u.val, by omega⟩ ∈ U.toSubmodule → False; rw [hU]; exact hhi_not_P0 u
    simp [inv, hp, hm', hhi]
  have hinv_M : ∀ (U : NonUnitalSubalgebra K A) (k : ℕ) (hk : k ≤ n - 2),
      U.toSubmodule = M k → inv U = (false, true, k) := fun U k hk hU ↦ by
    have hp : e₀ + e₁ ∉ U := by
      change e₀ + e₁ ∈ U.toSubmodule → False; rw [hU]; exact hep_not_M k
    have hm' : e₀ - e₁ ∈ U := by
      change e₀ - e₁ ∈ U.toSubmodule; rw [hU]; exact Submodule.subset_span (Set.mem_insert _ _)
    have hfilt : ((Finset.univ : Finset (Fin (n - 2))).filter fun u ↦
        b ⟨2 + u.val, by omega⟩ ∈ U) =
        (Finset.univ : Finset (Fin (n - 2))).filter fun u ↦ u.val < k := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change b ⟨2 + u.val, by omega⟩ ∈ U.toSubmodule ↔ u.val < k
      rw [hU]; exact hhi_mem_M k u
    simp [inv, hp, hm', hfilt, hcard_lt k hk]
  have hinv_T : ∀ (U : NonUnitalSubalgebra K A) (k : ℕ) (hk : k ≤ n - 2),
      U.toSubmodule = T k → inv U = (true, true, k) := fun U k hk hU ↦ by
    have hp : e₀ + e₁ ∈ U := by
      change e₀ + e₁ ∈ U.toSubmodule; rw [hU]
      exact Submodule.add_mem _ (Submodule.subset_span ⟨⟨0, by omega⟩, by dsimp; omega, rfl⟩)
        (Submodule.subset_span ⟨⟨1, by omega⟩, by dsimp; omega, rfl⟩)
    have hm' : e₀ - e₁ ∈ U := by
      change e₀ - e₁ ∈ U.toSubmodule; rw [hU]
      exact Submodule.sub_mem _ (Submodule.subset_span ⟨⟨0, by omega⟩, by dsimp; omega, rfl⟩)
        (Submodule.subset_span ⟨⟨1, by omega⟩, by dsimp; omega, rfl⟩)
    have hfilt : ((Finset.univ : Finset (Fin (n - 2))).filter fun u ↦
        b ⟨2 + u.val, by omega⟩ ∈ U) =
        (Finset.univ : Finset (Fin (n - 2))).filter fun u ↦ u.val < k := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change b ⟨2 + u.val, by omega⟩ ∈ U.toSubmodule ↔ u.val < k
      rw [hU]; exact hhi_mem_T k u
    simp [inv, hp, hm', hfilt, hcard_lt k hk]
  have hM_le_T : ∀ {j k : ℕ}, j ≤ k → M j ≤ T k := fun {j k} hjk ↦ by
    dsimp only [M]
    refine Submodule.span_le.mpr ?_
    rintro _ (rfl | ⟨u, hu, rfl⟩)
    · exact Submodule.sub_mem _ (Submodule.subset_span ⟨⟨0, by omega⟩, by dsimp; omega, rfl⟩)
        (Submodule.subset_span ⟨⟨1, by omega⟩, by dsimp; omega, rfl⟩)
    · exact Submodule.subset_span ⟨⟨2 + u.val, by omega⟩, by dsimp; omega, rfl⟩
  have hM_mono : Monotone M := fun j k hjk ↦ Submodule.span_mono <|
    Set.insert_subset_insert fun _ ⟨u, hu, hx⟩ ↦ ⟨u, lt_of_lt_of_le hu hjk, hx⟩
  have hT_mono : Monotone T := fun j k hjk ↦ Submodule.span_mono <|
    fun _ ⟨i, hi, hx⟩ ↦ ⟨i, by omega, hx⟩
  have hP0_le_T : ∀ k : ℕ, P₀ ≤ T k := fun k ↦ by
    dsimp only [P₀]
    refine Submodule.span_le.mpr ?_
    rintro _ rfl
    exact Submodule.add_mem _ (Submodule.subset_span ⟨⟨0, by omega⟩, by dsimp; omega, rfl⟩)
      (Submodule.subset_span ⟨⟨1, by omega⟩, by dsimp; omega, rfl⟩)
  have hinv_le_iff : ∀ U V : NonUnitalSubalgebra K A, U ≤ V ↔ inv U ≤ inv V := by
    intro U V
    refine ⟨fun hUV ↦ ?_, fun hinv ↦ ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · by_cases hp : e₀ + e₁ ∈ U
        · simp [inv, hp, hUV hp]
        · simp [inv, hp]
      · by_cases hm' : e₀ - e₁ ∈ U
        · simp [inv, hm', hUV hm']
        · simp [inv, hm']
      · dsimp only [inv]
        exact Finset.card_le_card fun u hu ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
          exact hUV hu
    · rcases hcases U with rfl | hU_P0 | ⟨j, hj, hU_M⟩ | ⟨j, hj, hU_T⟩
      · exact bot_le
      · rw [hinv_P0 U hU_P0] at hinv
        rcases hcases V with rfl | hV_P0 | ⟨k, hk, hV_M⟩ | ⟨k, hk, hV_T⟩
        · rw [hinv_bot] at hinv
          exact absurd (le_antisymm (Bool.false_le _) hinv.1) Bool.false_ne_true
        · intro x hx; change x ∈ V.toSubmodule; rw [hV_P0, ← hU_P0]; exact hx
        · rw [hinv_M V k hk hV_M] at hinv
          exact absurd (le_antisymm (Bool.false_le _) hinv.1) Bool.false_ne_true
        · intro x hx; change x ∈ U.toSubmodule at hx; rw [hU_P0] at hx
          change x ∈ V.toSubmodule; rw [hV_T]; exact hP0_le_T k hx
      · rw [hinv_M U j hj hU_M] at hinv
        rcases hcases V with rfl | hV_P0 | ⟨k, hk, hV_M⟩ | ⟨k, hk, hV_T⟩
        · rw [hinv_bot] at hinv
          exact absurd (le_antisymm (Bool.false_le _) hinv.2.1) Bool.false_ne_true
        · rw [hinv_P0 V hV_P0] at hinv
          exact absurd (le_antisymm (Bool.false_le _) hinv.2.1) Bool.false_ne_true
        · rw [hinv_M V k hk hV_M] at hinv
          intro x hx; change x ∈ U.toSubmodule at hx; rw [hU_M] at hx
          change x ∈ V.toSubmodule; rw [hV_M]; exact hM_mono hinv.2.2 hx
        · rw [hinv_T V k hk hV_T] at hinv
          intro x hx; change x ∈ U.toSubmodule at hx; rw [hU_M] at hx
          change x ∈ V.toSubmodule; rw [hV_T]; exact hM_le_T hinv.2.2 hx
      · rw [hinv_T U j hj hU_T] at hinv
        rcases hcases V with rfl | hV_P0 | ⟨k, hk, hV_M⟩ | ⟨k, hk, hV_T⟩
        · rw [hinv_bot] at hinv
          exact absurd (le_antisymm (Bool.false_le _) hinv.1) Bool.false_ne_true
        · rw [hinv_P0 V hV_P0] at hinv
          exact absurd (le_antisymm (Bool.false_le _) hinv.2.1) Bool.false_ne_true
        · rw [hinv_M V k hk hV_M] at hinv
          exact absurd (le_antisymm (Bool.false_le _) hinv.1) Bool.false_ne_true
        · rw [hinv_T V k hk hV_T] at hinv
          intro x hx; change x ∈ U.toSubmodule at hx; rw [hU_T] at hx
          change x ∈ V.toSubmodule; rw [hV_T]; exact hT_mono hinv.2.2 hx
  have hT_subalg : ∀ k : ℕ, k ≤ n - 2 → ∃ W : NonUnitalSubalgebra K A, W.toSubmodule = T k := by
    intro k hk
    refine ⟨{ carrier := T k
              mul_mem' := fun {x y} hx hy ↦ by
                rw [hb.mul_eq_sum_repr]
                refine Submodule.sum_mem _ fun i _ ↦ ?_
                by_cases hik : i.val < 2 + k
                · by_cases hi0 : i.val = 0
                  · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0,
                      show b ⟨0, by omega⟩ * b ⟨0, by omega⟩ = e₀ + e₁ from hb0]
                    exact Submodule.smul_mem _ _ (hP0_le_T k (Submodule.subset_span rfl))
                  · by_cases hi1 : i.val = 1
                    · rw [show i = ⟨1, by omega⟩ from Fin.ext hi1,
                        show b ⟨1, by omega⟩ * b ⟨1, by omega⟩ = -(e₀ + e₁) from hb1]
                      exact Submodule.smul_mem _ _
                        (Submodule.neg_mem _ (hP0_le_T k (Submodule.subset_span rfl)))
                    · have hi_eq : i = ⟨2 + (i.val - 2), by omega⟩ := Fin.ext (by simp; omega)
                      rw [hi_eq, hb_high_sq ⟨i.val - 2, by omega⟩]
                      refine Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.add_mem _
                        (Submodule.smul_mem _ _
                          (Submodule.subset_span ⟨⟨0, by omega⟩, by dsimp; omega, rfl⟩))
                        (Submodule.smul_mem _ _
                          (Submodule.subset_span ⟨⟨1, by omega⟩, by dsimp; omega, rfl⟩)))
                        (Submodule.sum_mem _ fun v _ ↦ ?_))
                      by_cases hv : v.val < i.val - 2
                      · exact Submodule.smul_mem _ _
                          (Submodule.subset_span ⟨⟨2 + v.val, by omega⟩, by dsimp; omega, rfl⟩)
                      · rw [hL_tri ⟨i.val - 2, by omega⟩ v (Fin.le_def.mpr (by dsimp; omega)),
                          zero_smul]; exact Submodule.zero_mem _
                · have h0 : b.repr x i = 0 := by
                    have hker : T k ≤ LinearMap.ker (b.coord i) := by
                      dsimp only [T]
                      refine Submodule.span_le.mpr ?_
                      rintro _ ⟨j, hj, rfl⟩
                      rw [SetLike.mem_coe, LinearMap.mem_ker, b.coord_apply, b.repr_self,
                        Finsupp.single_eq_of_ne]
                      intro h; have := congrArg Fin.val h; omega
                    exact hker hx
                  rw [h0, zero_mul, zero_smul]; exact Submodule.zero_mem _
              zero_mem' := Submodule.zero_mem _
              add_mem' := Submodule.add_mem _
              smul_mem' := fun c _ hx ↦ Submodule.smul_mem _ c hx }, rfl⟩
  have hM_inf_T_eq : ∀ {j k : ℕ}, k ≤ j → M j ⊓ T k = M k := fun {j k} hkj ↦ by
    refine le_antisymm (fun z ⟨hzM, hzT⟩ ↦ ?_) (le_inf (hM_mono hkj) (hM_le_T le_rfl))
    have hM_ker : M j ≤ LinearMap.ker (b.coord ⟨0, by omega⟩ + b.coord ⟨1, by omega⟩) := by
      dsimp only [M]
      refine Submodule.span_le.mpr ?_
      rintro _ (rfl | ⟨u, _, rfl⟩)
      · simp [LinearMap.mem_ker, e₀, e₁, b.coord_apply, b.repr_self,
          Finsupp.single_eq_of_ne (by intro h; have := congrArg Fin.val h; simp at this :
            (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩),
          Finsupp.single_eq_of_ne (by intro h; have := congrArg Fin.val h; simp at this :
            (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩)]
      · rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.add_apply, b.coord_apply,
          b.coord_apply, b.repr_self,
          Finsupp.single_eq_of_ne' (by intro h; have := congrArg Fin.val h; dsimp at this; omega :
            (⟨2 + u.val, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩),
          Finsupp.single_eq_of_ne' (by intro h; have := congrArg Fin.val h; dsimp at this; omega :
            (⟨2 + u.val, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩),
          add_zero]
    have hz_sum0 : b.repr z ⟨0, by omega⟩ + b.repr z ⟨1, by omega⟩ = 0 := hM_ker hzM
    have hz_hi0 : ∀ i : Fin n, ¬ (i.val < 2 + k) → b.repr z i = 0 := fun i hi ↦ by
      have hker : T k ≤ LinearMap.ker (b.coord i) := by
        dsimp only [T]
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨l, hl, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker, b.coord_apply, b.repr_self,
          Finsupp.single_eq_of_ne]
        intro h; have := congrArg Fin.val h; omega
      exact hker hzT
    have hz_eq : z = b.repr z ⟨0, by omega⟩ • (e₀ - e₁) +
        ∑ i : Fin n, if 2 ≤ i.val ∧ i.val < 2 + k then b.repr z i • b i else 0 := by
      conv_lhs => rw [← b.sum_repr z]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin n)),
        ← Finset.add_sum_erase _ _
          (Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; simp at this,
            Finset.mem_univ (⟨1, by omega⟩ : Fin n)⟩)]
      have hz1_neg : b.repr z ⟨1, by omega⟩ = -b.repr z ⟨0, by omega⟩ :=
        eq_neg_of_add_eq_zero_right hz_sum0
      have hrest : ∑ i ∈ (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩,
          b.repr z i • b i =
          ∑ i : Fin n, if 2 ≤ i.val ∧ i.val < 2 + k then b.repr z i • b i else 0 := by
        have hcongr : ∑ i ∈ (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩,
            b.repr z i • b i =
            ∑ i ∈ (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩,
              if 2 ≤ i.val ∧ i.val < 2 + k then b.repr z i • b i else 0 := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          simp only [Finset.mem_erase, ne_eq, Fin.ext_iff, Finset.mem_univ, and_true] at hi
          have hi2 : 2 ≤ i.val := by omega
          by_cases hik : i.val < 2 + k
          · simp [hi2, hik]
          · simp [hi2, hik, hz_hi0 i hik]
        rw [hcongr, Finset.sum_subset (Finset.subset_univ _)]
        intro i _ hni
        simp only [Finset.mem_erase, ne_eq, Finset.mem_univ, and_true, not_and, not_not] at hni
        by_cases hi1 : i = ⟨1, by omega⟩
        · simp [hi1]
        · have hi0 := hni hi1; simp [hi0]
      rw [hrest, hz1_neg, ← add_assoc]
      congr 1; change _ = b.repr z ⟨0, by omega⟩ • (e₀ - e₁); dsimp [e₀, e₁]; module
    rw [hz_eq]
    refine Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.sum_mem _ fun i _ ↦ ?_)
    by_cases hcond : 2 ≤ i.val ∧ i.val < 2 + k
    · simp only [hcond]
      have hi_eq : b i = b ⟨2 + (i.val - 2), by omega⟩ :=
        congrArg b (Fin.ext (by dsimp; omega))
      rw [hi_eq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _
        ⟨⟨i.val - 2, by omega⟩, by dsimp; omega, rfl⟩))
    · simp only [hcond, ↓reduceIte, Submodule.zero_mem]
  have hinv_inf_sup : ∀ U V : NonUnitalSubalgebra K A,
      inv (U ⊓ V) = inv U ⊓ inv V ∧ inv (U ⊔ V) = inv U ⊔ inv V := by
    intro U V
    have hbot_triple : (⊥ : Bool × Bool × ℕ) = (false, false, 0) := rfl
    have hmax_sup : ∀ j k : ℕ, max j k = j ⊔ k := fun j k ↦
      le_antisymm (max_le le_sup_left le_sup_right) (sup_le (le_max_left _ _) (le_max_right _ _))
    have hex_pair : ∃ W_inf W_sup : NonUnitalSubalgebra K A,
        inv W_inf = inv U ⊓ inv V ∧ inv W_sup = inv U ⊔ inv V := by
      rcases hcases U with rfl | hU_P0 | ⟨j, hj, hU_M⟩ | ⟨j, hj, hU_T⟩
      · exact ⟨⊥, V, by rw [hinv_bot, ← hbot_triple, bot_inf_eq],
          by rw [hinv_bot, ← hbot_triple, bot_sup_eq]⟩
      · rcases hcases V with rfl | hV_P0 | ⟨k, hk, hV_M⟩ | ⟨k, hk, hV_T⟩
        · exact ⟨⊥, U, by rw [hinv_bot, ← hbot_triple, inf_bot_eq],
            by rw [hinv_bot, ← hbot_triple, sup_bot_eq]⟩
        · exact ⟨U, U,
            by rw [hinv_P0 U hU_P0, hinv_P0 V hV_P0]
               exact Prod.ext rfl (Prod.ext rfl (by simp)),
            by rw [hinv_P0 U hU_P0, hinv_P0 V hV_P0]
               exact Prod.ext rfl (Prod.ext rfl (by simp))⟩
        · obtain ⟨Tk, hTk⟩ := hT_subalg k hk
          exact ⟨⊥, Tk,
            by rw [hinv_bot, hinv_P0 U hU_P0, hinv_M V k hk hV_M]
               exact Prod.ext rfl (Prod.ext rfl (by simp)),
            by rw [hinv_T Tk k hk hTk, hinv_P0 U hU_P0, hinv_M V k hk hV_M]
               exact Prod.ext rfl (Prod.ext rfl (by simp))⟩
        · exact ⟨U, V,
            by rw [hinv_P0 U hU_P0, hinv_T V k hk hV_T]
               exact Prod.ext rfl (Prod.ext rfl (by simp)),
            by rw [hinv_P0 U hU_P0, hinv_T V k hk hV_T]
               exact Prod.ext rfl (Prod.ext rfl (by simp))⟩
      · rcases hcases V with rfl | hV_P0 | ⟨k, hk, hV_M⟩ | ⟨k, hk, hV_T⟩
        · exact ⟨⊥, U, by rw [hinv_bot, ← hbot_triple, inf_bot_eq],
            by rw [hinv_bot, ← hbot_triple, sup_bot_eq]⟩
        · obtain ⟨Tj, hTj⟩ := hT_subalg j hj
          exact ⟨⊥, Tj,
            by rw [hinv_bot, hinv_M U j hj hU_M, hinv_P0 V hV_P0]
               exact Prod.ext rfl (Prod.ext rfl (by simp)),
            by rw [hinv_T Tj j hj hTj, hinv_M U j hj hU_M, hinv_P0 V hV_P0]
               exact Prod.ext rfl (Prod.ext rfl (by simp))⟩
        · by_cases hjk : j ≤ k
          · exact ⟨U, V,
              by rw [hinv_M U j hj hU_M, hinv_M V k hk hV_M]
                 exact Prod.ext rfl (Prod.ext rfl (inf_of_le_left hjk).symm),
              by rw [hinv_M U j hj hU_M, hinv_M V k hk hV_M]
                 exact Prod.ext rfl (Prod.ext rfl (sup_of_le_right hjk).symm)⟩
          · exact ⟨V, U,
              by rw [hinv_M U j hj hU_M, hinv_M V k hk hV_M]
                 exact Prod.ext rfl
                   (Prod.ext rfl (inf_of_le_right (le_of_not_ge hjk)).symm),
              by rw [hinv_M U j hj hU_M, hinv_M V k hk hV_M]
                 exact Prod.ext rfl
                   (Prod.ext rfl (sup_of_le_left (le_of_not_ge hjk)).symm)⟩
        · obtain ⟨Tmax, hTmax⟩ := hT_subalg (max j k) (max_le hj hk)
          by_cases hjk : j ≤ k
          · exact ⟨U, Tmax,
              by rw [hinv_M U j hj hU_M, hinv_T V k hk hV_T]
                 exact Prod.ext rfl (Prod.ext rfl (inf_of_le_left hjk).symm),
              by rw [hinv_T Tmax (max j k) (max_le hj hk) hTmax, hinv_M U j hj hU_M,
                   hinv_T V k hk hV_T]
                 exact Prod.ext rfl (Prod.ext rfl (hmax_sup j k))⟩
          · have hkj : k ≤ j := le_of_not_ge hjk
            obtain ⟨Tk, hTk⟩ := hT_subalg k hk
            let Mk : NonUnitalSubalgebra K A := U ⊓ Tk
            have hMk : Mk.toSubmodule = M k := Submodule.ext fun x ↦ by
              change x ∈ U.toSubmodule ∧ x ∈ Tk.toSubmodule ↔ x ∈ M k
              rw [hU_M, hTk]
              exact SetLike.ext_iff.mp (hM_inf_T_eq hkj) x
            exact ⟨Mk, Tmax,
              by rw [hinv_M Mk k hk hMk, hinv_M U j hj hU_M, hinv_T V k hk hV_T]
                 exact Prod.ext rfl (Prod.ext rfl (inf_of_le_right hkj).symm),
              by rw [hinv_T Tmax (max j k) (max_le hj hk) hTmax, hinv_M U j hj hU_M,
                   hinv_T V k hk hV_T]
                 exact Prod.ext rfl (Prod.ext rfl (hmax_sup j k))⟩
      · rcases hcases V with rfl | hV_P0 | ⟨k, hk, hV_M⟩ | ⟨k, hk, hV_T⟩
        · exact ⟨⊥, U, by rw [hinv_bot, ← hbot_triple, inf_bot_eq],
            by rw [hinv_bot, ← hbot_triple, sup_bot_eq]⟩
        · exact ⟨V, U,
            by rw [hinv_T U j hj hU_T, hinv_P0 V hV_P0]
               exact Prod.ext rfl (Prod.ext rfl (by simp)),
            by rw [hinv_T U j hj hU_T, hinv_P0 V hV_P0]
               exact Prod.ext rfl (Prod.ext rfl (by simp))⟩
        · obtain ⟨Tmax, hTmax⟩ := hT_subalg (max j k) (max_le hj hk)
          by_cases hkj : k ≤ j
          · exact ⟨V, Tmax,
              by rw [hinv_T U j hj hU_T, hinv_M V k hk hV_M]
                 exact Prod.ext rfl (Prod.ext rfl (inf_of_le_right hkj).symm),
              by rw [hinv_T Tmax (max j k) (max_le hj hk) hTmax, hinv_T U j hj hU_T,
                   hinv_M V k hk hV_M]
                 exact Prod.ext rfl (Prod.ext rfl (hmax_sup j k))⟩
          · have hjk : j ≤ k := le_of_not_ge hkj
            obtain ⟨Tj, hTj⟩ := hT_subalg j hj
            let Mj : NonUnitalSubalgebra K A := V ⊓ Tj
            have hMj : Mj.toSubmodule = M j := Submodule.ext fun x ↦ by
              change x ∈ V.toSubmodule ∧ x ∈ Tj.toSubmodule ↔ x ∈ M j
              rw [hV_M, hTj]
              exact SetLike.ext_iff.mp (hM_inf_T_eq hjk) x
            exact ⟨Mj, Tmax,
              by rw [hinv_M Mj j hj hMj, hinv_T U j hj hU_T, hinv_M V k hk hV_M]
                 exact Prod.ext rfl (Prod.ext rfl (inf_of_le_left hjk).symm),
              by rw [hinv_T Tmax (max j k) (max_le hj hk) hTmax, hinv_T U j hj hU_T,
                   hinv_M V k hk hV_M]
                 exact Prod.ext rfl (Prod.ext rfl (hmax_sup j k))⟩
        · by_cases hjk : j ≤ k
          · exact ⟨U, V,
              by rw [hinv_T U j hj hU_T, hinv_T V k hk hV_T]
                 exact Prod.ext rfl (Prod.ext rfl (inf_of_le_left hjk).symm),
              by rw [hinv_T U j hj hU_T, hinv_T V k hk hV_T]
                 exact Prod.ext rfl (Prod.ext rfl (sup_of_le_right hjk).symm)⟩
          · exact ⟨V, U,
              by rw [hinv_T U j hj hU_T, hinv_T V k hk hV_T]
                 exact Prod.ext rfl
                   (Prod.ext rfl (inf_of_le_right (le_of_not_ge hjk)).symm),
              by rw [hinv_T U j hj hU_T, hinv_T V k hk hV_T]
                 exact Prod.ext rfl
                   (Prod.ext rfl (sup_of_le_left (le_of_not_ge hjk)).symm)⟩
    obtain ⟨W_inf, W_sup, hW_inf, hW_sup⟩ := hex_pair
    have hinf_eq : U ⊓ V = W_inf := by
      refine le_antisymm ?_ (le_inf ((hinv_le_iff W_inf U).mpr (hW_inf ▸ inf_le_left))
        ((hinv_le_iff W_inf V).mpr (hW_inf ▸ inf_le_right)))
      rw [hinv_le_iff, hW_inf]
      exact le_inf ((hinv_le_iff _ _).mp inf_le_left) ((hinv_le_iff _ _).mp inf_le_right)
    have hsup_eq : U ⊔ V = W_sup := by
      refine le_antisymm (sup_le ((hinv_le_iff U W_sup).mpr (hW_sup ▸ le_sup_left))
        ((hinv_le_iff V W_sup).mpr (hW_sup ▸ le_sup_right))) ?_
      rw [hinv_le_iff, hW_sup]
      exact sup_le ((hinv_le_iff _ _).mp le_sup_left) ((hinv_le_iff _ _).mp le_sup_right)
    exact ⟨hinf_eq ▸ hW_inf, hsup_eq ▸ hW_sup⟩
  refine ⟨fun X Y Z ↦ (hinv_le_iff _ _).mpr ?_⟩
  rw [(hinv_inf_sup (X ⊔ Y) (X ⊔ Z)).1, (hinv_inf_sup X Y).2, (hinv_inf_sup X Z).2,
    (hinv_inf_sup X (Y ⊓ Z)).2, (hinv_inf_sup Y Z).1]
  exact _root_.le_sup_inf

end BlockNormalForm

end Papers.arxiv_2502_05619
