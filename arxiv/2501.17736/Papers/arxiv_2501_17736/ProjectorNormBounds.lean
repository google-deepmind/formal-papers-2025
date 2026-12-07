module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Schleppy, Emina Soljanin, "Winning
   Rates of $(n,k)$ Quantum Coset Monogamy Games", arXiv:2501.17736 (v2),
   https://arxiv.org/abs/2501.17736v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2501_17736.CosetMonogamyGame

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Projector Norm Bounds and Finite-$(n, k)$ Coset Monogamy Upper Bound

This module formalizes the orthogonal projector decomposition and operator-product norm
bounds of Schleppy and Soljanin (`arXiv:2501.17736v2`, Section 3 & Section 4):

1. **Game and Marginal Projectors (`ProjectorNormBounds`)**:
   - Defines $\Pi^W$, $P^V$, and $Q^W$ on $\mathcal{H}_A \otimes \mathcal{H}_B \otimes
     \mathcal{H}_C$
     for any pure state and PVM strategy (`piOp`, `pOp`, `qOp`), proving they are orthogonal
     projections (`isStarProjection_piOp`, `isStarProjection_pOp`, `isStarProjection_qOp`) with
     operator order $\Pi^V \le P^V$ (`piOp_le_pOp`) and $\Pi^W \le Q^W$ (`piOp_le_qOp`).
   - Proves the core norm bound $\|P^V Q^W\| \le \sqrt{2^{\dim(V \cap W) - k}}$
     (`norm_pOp_comp_qOp_le`) via block-orthogonal decomposition
     (`norm_sum_le_of_orthogonal_blocks`)
     and `norm_sum_rankOne_cosetState_mul_le`, obtaining
     $\|\Pi^V \Pi^W\| \le \sqrt{2^{\dim(V \cap W) - k}}$ (`norm_piOp_comp_piOp_le`).
   - Deduces the finite-$(n, k)$ winning probability upper bound
     $p_{\mathrm{win}} \le g(n, k) = \frac{1}{N} \sum_{m=0}^k 2^{m^2}
     \binom{n-k}{m}_2 \binom{k}{m}_2 2^{-m/2}$
     for both pure PVM strategies (`purePVMGameWinProb_le_cosetWinBoundSum`) and arbitrary general
     CPTP+POVM strategies (`cosetGameWinProb_le_cosetWinBoundSum`, `cosetGameWinProb_le_one`).

## Main declarations

- `Papers.arxiv_2501_17736.piOp`, `Papers.arxiv_2501_17736.pOp`,
  `Papers.arxiv_2501_17736.qOp`: tripartite game and marginal projectors.
- `Papers.arxiv_2501_17736.norm_pOp_comp_qOp_le`,
  `Papers.arxiv_2501_17736.norm_piOp_comp_piOp_le`: subspace-intersection norm bounds.
- `Papers.arxiv_2501_17736.cosetGameWinProb_le_cosetWinBoundSum`: general strategy bound
  $p_{\mathrm{win}}(S) \le g(n, k)$.
- `Papers.arxiv_2501_17736.cosetGameWinProb_le_one`: universal validity $p_{\mathrm{win}}(S) \le
  1$.

## Source correspondence

- `Allerton2025.tex`:
  - Eq. (7): `purePVMGameWinProb_le_norm_sum`
  - Eq. (8): `piOp`, `pOp`, `qOp`, `piOp_le_pOp`, `piOp_le_qOp`,
    `norm_pOp_comp_qOp_le`, `norm_piOp_comp_piOp_le`
  - Eq. (9): `purePVMGameWinProb_le_cosetWinBoundSum`,
    `cosetGameWinProb_le_cosetWinBoundSum`, `cosetGameWinProb_le_one`

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace InnerProduct TensorProduct ComplexOrder Papers.arxiv_2501_17736

namespace Papers.arxiv_2501_17736

section ProjectorNormBounds

/-- The game projector $\Pi^W = \sum_{x \in \mathrm{CS}(W)} \sum_{z \in \mathrm{CS}(W^\perp)}
\ket{W_{x,z}}\bra{W_{x,z}} \otimes B_x^W \otimes C_z^W$. -/
noncomputable def piOp {H_B H_C : Type*} [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B]
    [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C] {n k : ℕ}
    (B : BinSubspace n k → (Fin n → ZMod 2) → (H_B →L[ℂ] H_B))
    (C : BinSubspace n k → (Fin n → ZMod 2) → (H_C →L[ℂ] H_C))
    (W : BinSubspace n k) :
    (QubitVec n ⊗[ℂ] (H_B ⊗[ℂ] H_C)) →L[ℂ] (QubitVec n ⊗[ℂ] (H_B ⊗[ℂ] H_C)) :=
  ∑ x ∈ cosetReps W.submodule,
    ∑ z ∈ cosetReps (dualSubmodule W.submodule),
      TensorProduct.mapL
        (InnerProductSpace.rankOne ℂ (cosetState W x z) (cosetState W x z))
        (TensorProduct.mapL (B W x) (C W z))

/-- The auxiliary projector
$P^V = \sum_{x \in \mathrm{CS}(V)} \sum_{z \in \mathrm{CS}(V^\perp)}
\ket{V_{x,z}}\bra{V_{x,z}} \otimes \mathrm{Id}_B \otimes C_z^V$. -/
noncomputable def pOp {H_B H_C : Type*} [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B]
    [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C] {n k : ℕ}
    (C : BinSubspace n k → (Fin n → ZMod 2) → (H_C →L[ℂ] H_C))
    (V : BinSubspace n k) :
    (QubitVec n ⊗[ℂ] (H_B ⊗[ℂ] H_C)) →L[ℂ] (QubitVec n ⊗[ℂ] (H_B ⊗[ℂ] H_C)) :=
  ∑ x ∈ cosetReps V.submodule,
    ∑ z ∈ cosetReps (dualSubmodule V.submodule),
      TensorProduct.mapL
        (InnerProductSpace.rankOne ℂ (cosetState V x z) (cosetState V x z))
        (TensorProduct.mapL (ContinuousLinearMap.id ℂ H_B) (C V z))

/-- The auxiliary projector
$Q^W = \sum_{x \in \mathrm{CS}(W)} \sum_{z \in \mathrm{CS}(W^\perp)}
\ket{W_{x,z}}\bra{W_{x,z}} \otimes B_x^W \otimes \mathrm{Id}_C$. -/
noncomputable def qOp {H_B H_C : Type*} [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B]
    [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C] {n k : ℕ}
    (B : BinSubspace n k → (Fin n → ZMod 2) → (H_B →L[ℂ] H_B))
    (W : BinSubspace n k) :
    (QubitVec n ⊗[ℂ] (H_B ⊗[ℂ] H_C)) →L[ℂ] (QubitVec n ⊗[ℂ] (H_B ⊗[ℂ] H_C)) :=
  ∑ x ∈ cosetReps W.submodule,
    ∑ z ∈ cosetReps (dualSubmodule W.submodule),
      TensorProduct.mapL
        (InnerProductSpace.rankOne ℂ (cosetState W x z) (cosetState W x z))
        (TensorProduct.mapL (B W x) (ContinuousLinearMap.id ℂ H_C))

private lemma rankOne_cosetState_comp_eq_zero {n k : ℕ} (W : BinSubspace n k)
    {x x' : Fin n → ZMod 2} (hx : x ∈ cosetReps W.submodule) (hx' : x' ∈ cosetReps W.submodule)
    {z z' : Fin n → ZMod 2} (hz : z ∈ cosetReps (dualSubmodule W.submodule))
    (hz' : z' ∈ cosetReps (dualSubmodule W.submodule)) (hne : (x, z) ≠ (x', z')) :
    InnerProductSpace.rankOne ℂ (cosetState W x z) (cosetState W x z) ∘L
      InnerProductSpace.rankOne ℂ (cosetState W x' z') (cosetState W x' z') = 0 := by
  have hinner : ⟪cosetState W x z, cosetState W x' z'⟫_ℂ = 0 := by
    apply inner_cosetState_same_eq_zero
    by_cases hxx : x = x'
    · right
      have hzz : z ≠ z' := fun h ↦ hne (Prod.ext hxx h)
      intro hmem
      have hq :
          (QuotientAddGroup.mk z' : (Fin n → ZMod 2) ⧸ dualSubmodule W.submodule) =
            QuotientAddGroup.mk z :=
        (QuotientAddGroup.eq_iff_sub_mem).mpr (by simpa using Submodule.neg_mem _ hmem)
      exact hzz (((isCosetRepSet_cosetReps (dualSubmodule W.submodule))
        (QuotientAddGroup.mk z)).unique ⟨hz', hq⟩ ⟨hz, rfl⟩).symm
    · left
      intro hmem
      have hq :
          (QuotientAddGroup.mk x' : (Fin n → ZMod 2) ⧸ W.submodule) =
            QuotientAddGroup.mk x :=
        (QuotientAddGroup.eq_iff_sub_mem).mpr (by simpa using Submodule.neg_mem _ hmem)
      exact hxx (((isCosetRepSet_cosetReps W.submodule)
        (QuotientAddGroup.mk x)).unique ⟨hx', hq⟩ ⟨hx, rfl⟩).symm
  ext ψ
  simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.rankOne_apply, inner_smul_right,
    hinner, mul_zero, zero_smul, zero_apply]

theorem isStarProjection_piOp {H_B H_C : Type*} [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B]
    [CompleteSpace H_B] [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C] [CompleteSpace H_C]
    {n : ℕ} [CompleteSpace (H_B ⊗[ℂ] H_C)]
    [CompleteSpace (QubitVec n ⊗[ℂ] (H_B ⊗[ℂ] H_C))] {k : ℕ}
    {B : BinSubspace n k → (Fin n → ZMod 2) → (H_B →L[ℂ] H_B)}
    (hB : ∀ W, IsPVMOn (cosetReps W.submodule) (B W))
    {C : BinSubspace n k → (Fin n → ZMod 2) → (H_C →L[ℂ] H_C)}
    (hC : ∀ W, IsPVMOn (cosetReps (dualSubmodule W.submodule)) (C W))
    (W : BinSubspace n k) :
    IsStarProjection (piOp B C W) := by
  classical
  rw [piOp, ← Finset.sum_product']
  refine isStarProjection_sum_of_pairwise_orthogonal _ _ ?_ ?_
  · rintro ⟨x, z⟩ hxz
    rcases Finset.mem_product.mp hxz with ⟨hx, hz⟩
    exact isStarProjection_mapL (isStarProjection_rankOne_self (norm_cosetState W x z))
      (isStarProjection_mapL ((hB W).1 x hx) ((hC W).1 z hz))
  · rintro ⟨x, z⟩ hxz ⟨x', z'⟩ hxz' hne
    rcases Finset.mem_product.mp hxz with ⟨hx, hz⟩
    rcases Finset.mem_product.mp hxz' with ⟨hx', hz'⟩
    rw [← TensorProduct.mapL_comp, rankOne_cosetState_comp_eq_zero W hx hx' hz hz' hne,
      TensorProduct.mapL_zero_left]

theorem isStarProjection_pOp {H_B H_C : Type*} [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B]
    [CompleteSpace H_B] [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C] [CompleteSpace H_C]
    {n : ℕ} [CompleteSpace (H_B ⊗[ℂ] H_C)]
    [CompleteSpace (QubitVec n ⊗[ℂ] (H_B ⊗[ℂ] H_C))] {k : ℕ}
    {C : BinSubspace n k → (Fin n → ZMod 2) → (H_C →L[ℂ] H_C)}
    (hC : ∀ W, IsPVMOn (cosetReps (dualSubmodule W.submodule)) (C W))
    (V : BinSubspace n k) :
    IsStarProjection (pOp (H_B := H_B) C V) := by
  classical
  rw [pOp, ← Finset.sum_product']
  refine isStarProjection_sum_of_pairwise_orthogonal _ _ ?_ ?_
  · rintro ⟨x, z⟩ hxz
    rcases Finset.mem_product.mp hxz with ⟨hx, hz⟩
    exact isStarProjection_mapL (isStarProjection_rankOne_self (norm_cosetState V x z))
      (isStarProjection_mapL (isStarProjection_id H_B) ((hC V).1 z hz))
  · rintro ⟨x, z⟩ hxz ⟨x', z'⟩ hxz' hne
    rcases Finset.mem_product.mp hxz with ⟨hx, hz⟩
    rcases Finset.mem_product.mp hxz' with ⟨hx', hz'⟩
    rw [← TensorProduct.mapL_comp, rankOne_cosetState_comp_eq_zero V hx hx' hz hz' hne,
      TensorProduct.mapL_zero_left]

theorem isStarProjection_qOp {H_B H_C : Type*} [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B]
    [CompleteSpace H_B] [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C] [CompleteSpace H_C]
    {n : ℕ} [CompleteSpace (H_B ⊗[ℂ] H_C)]
    [CompleteSpace (QubitVec n ⊗[ℂ] (H_B ⊗[ℂ] H_C))] {k : ℕ}
    {B : BinSubspace n k → (Fin n → ZMod 2) → (H_B →L[ℂ] H_B)}
    (hB : ∀ W, IsPVMOn (cosetReps W.submodule) (B W))
    (W : BinSubspace n k) :
    IsStarProjection (qOp (H_C := H_C) B W) := by
  classical
  rw [qOp, ← Finset.sum_product']
  refine isStarProjection_sum_of_pairwise_orthogonal _ _ ?_ ?_
  · rintro ⟨x, z⟩ hxz
    rcases Finset.mem_product.mp hxz with ⟨hx, hz⟩
    exact isStarProjection_mapL (isStarProjection_rankOne_self (norm_cosetState W x z))
      (isStarProjection_mapL ((hB W).1 x hx) (isStarProjection_id H_C))
  · rintro ⟨x, z⟩ hxz ⟨x', z'⟩ hxz' hne
    rcases Finset.mem_product.mp hxz with ⟨hx, hz⟩
    rcases Finset.mem_product.mp hxz' with ⟨hx', hz'⟩
    rw [← TensorProduct.mapL_comp, rankOne_cosetState_comp_eq_zero W hx hx' hz hz' hne,
      TensorProduct.mapL_zero_left]

theorem piOp_le_pOp {H_B H_C : Type*} [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B]
    [FiniteDimensional ℂ H_B]
    [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C]
    [FiniteDimensional ℂ H_C] {n k : ℕ}
    {B : BinSubspace n k → (Fin n → ZMod 2) → (H_B →L[ℂ] H_B)}
    (hB : ∀ W, IsPVMOn (cosetReps W.submodule) (B W))
    {C : BinSubspace n k → (Fin n → ZMod 2) → (H_C →L[ℂ] H_C)}
    (hC : ∀ W, IsPVMOn (cosetReps (dualSubmodule W.submodule)) (C W))
    (V : BinSubspace n k) :
    piOp B C V ≤ pOp (H_B := H_B) C V := by
  classical
  rw [ContinuousLinearMap.le_def, pOp, piOp, ← Finset.sum_sub_distrib]
  refine ContinuousLinearMap.isPositive_sum _ fun x hx ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine ContinuousLinearMap.isPositive_sum _ fun z hz ↦ ?_
  have hsub :
      TensorProduct.mapL
          (InnerProductSpace.rankOne ℂ (cosetState V x z) (cosetState V x z))
          (TensorProduct.mapL (ContinuousLinearMap.id ℂ H_B) (C V z)) -
        TensorProduct.mapL
          (InnerProductSpace.rankOne ℂ (cosetState V x z) (cosetState V x z))
          (TensorProduct.mapL (B V x) (C V z)) =
        TensorProduct.mapL
          (InnerProductSpace.rankOne ℂ (cosetState V x z) (cosetState V x z))
          (TensorProduct.mapL (ContinuousLinearMap.id ℂ H_B - B V x) (C V z)) := by
    ext v
    induction v using TensorProduct.inductionOn with
    | tmul a bc =>
      induction bc using TensorProduct.inductionOn with
      | tmul b c =>
        simp only [sub_apply, TensorProduct.mapL_tmul,
          ContinuousLinearMap.id_apply, TensorProduct.sub_tmul, TensorProduct.tmul_sub]
      | add bc₁ bc₂ h₁ h₂ =>
        simp only [sub_apply, TensorProduct.tmul_add, map_add] at h₁ h₂ ⊢
        rw [h₁, h₂]
    | add v₁ v₂ h₁ h₂ =>
      simp only [sub_apply, map_add] at h₁ h₂ ⊢
      rw [h₁, h₂]
  rw [hsub, ← ContinuousLinearMap.nonneg_iff_isPositive]
  have hid_sub : 0 ≤ ContinuousLinearMap.id ℂ H_B - B V x := by
    have hsplit := Finset.add_sum_erase (cosetReps V.submodule) (B V) hx
    rw [(hB V).2.2] at hsplit
    have heq : ContinuousLinearMap.id ℂ H_B - B V x =
        ∑ x' ∈ (cosetReps V.submodule).erase x, B V x' :=
      sub_eq_of_eq_add' hsplit.symm
    rw [heq, ContinuousLinearMap.nonneg_iff_isPositive]
    exact ContinuousLinearMap.isPositive_sum _ fun x' hx' ↦
      ContinuousLinearMap.IsPositive.of_isStarProjection
        ((hB V).1 x' (Finset.mem_of_mem_erase hx'))
  have hCz : 0 ≤ C V z :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr
      (ContinuousLinearMap.IsPositive.of_isStarProjection ((hC V).1 z hz))
  have hrank : 0 ≤ InnerProductSpace.rankOne ℂ (cosetState V x z) (cosetState V x z) :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr (InnerProductSpace.isPositive_rankOne_self _)
  exact isPositive_mapL hrank (isPositive_mapL hid_sub hCz)

theorem piOp_le_qOp {H_B H_C : Type*} [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B]
    [FiniteDimensional ℂ H_B]
    [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C]
    [FiniteDimensional ℂ H_C] {n k : ℕ}
    {B : BinSubspace n k → (Fin n → ZMod 2) → (H_B →L[ℂ] H_B)}
    (hB : ∀ W, IsPVMOn (cosetReps W.submodule) (B W))
    {C : BinSubspace n k → (Fin n → ZMod 2) → (H_C →L[ℂ] H_C)}
    (hC : ∀ W, IsPVMOn (cosetReps (dualSubmodule W.submodule)) (C W))
    (W : BinSubspace n k) :
    piOp B C W ≤ qOp (H_C := H_C) B W := by
  classical
  let _ := FiniteDimensional.completeSpace ℂ (H_B ⊗[ℂ] H_C)
  let _ := FiniteDimensional.completeSpace ℂ (QubitVec n)
  let _ := FiniteDimensional.completeSpace ℂ (QubitVec n ⊗[ℂ] (H_B ⊗[ℂ] H_C))
  rw [ContinuousLinearMap.le_def, qOp, piOp, ← Finset.sum_sub_distrib]
  refine ContinuousLinearMap.isPositive_sum _ fun x hx ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine ContinuousLinearMap.isPositive_sum _ fun z hz ↦ ?_
  have hsub :
      TensorProduct.mapL
          (InnerProductSpace.rankOne ℂ (cosetState W x z) (cosetState W x z))
          (TensorProduct.mapL (B W x) (ContinuousLinearMap.id ℂ H_C)) -
        TensorProduct.mapL
          (InnerProductSpace.rankOne ℂ (cosetState W x z) (cosetState W x z))
          (TensorProduct.mapL (B W x) (C W z)) =
        TensorProduct.mapL
          (InnerProductSpace.rankOne ℂ (cosetState W x z) (cosetState W x z))
          (TensorProduct.mapL (B W x) (ContinuousLinearMap.id ℂ H_C - C W z)) := by
    ext v
    induction v using TensorProduct.inductionOn with
    | tmul a bc =>
      induction bc using TensorProduct.inductionOn with
      | tmul b c =>
        simp only [sub_apply, TensorProduct.mapL_tmul,
          ContinuousLinearMap.id_apply, TensorProduct.tmul_sub]
      | add bc₁ bc₂ h₁ h₂ =>
        simp only [sub_apply, TensorProduct.tmul_add, map_add] at h₁ h₂ ⊢
        rw [h₁, h₂]
    | add v₁ v₂ h₁ h₂ =>
      simp only [sub_apply, map_add] at h₁ h₂ ⊢
      rw [h₁, h₂]
  rw [hsub, ← ContinuousLinearMap.nonneg_iff_isPositive]
  have hid_sub : 0 ≤ ContinuousLinearMap.id ℂ H_C - C W z := by
    have hsplit := Finset.add_sum_erase (cosetReps (dualSubmodule W.submodule)) (C W) hz
    rw [(hC W).2.2] at hsplit
    have heq : ContinuousLinearMap.id ℂ H_C - C W z =
        ∑ z' ∈ (cosetReps (dualSubmodule W.submodule)).erase z, C W z' :=
      sub_eq_of_eq_add' hsplit.symm
    rw [heq, ContinuousLinearMap.nonneg_iff_isPositive]
    exact ContinuousLinearMap.isPositive_sum _ fun z' hz' ↦
      ContinuousLinearMap.IsPositive.of_isStarProjection
        ((hC W).1 z' (Finset.mem_of_mem_erase hz'))
  have hBx : 0 ≤ B W x :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr
      (ContinuousLinearMap.IsPositive.of_isStarProjection ((hB W).1 x hx))
  have hrank : 0 ≤ InnerProductSpace.rankOne ℂ (cosetState W x z) (cosetState W x z) :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr (InnerProductSpace.isPositive_rankOne_self _)
  exact isPositive_mapL hrank (isPositive_mapL hBx hid_sub)

private lemma clm_sum_comp {E F G ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (s : Finset ι) (f : ι → (F →L[ℂ] G)) (T : E →L[ℂ] F) :
    (∑ i ∈ s, f i) ∘L T = ∑ i ∈ s, f i ∘L T := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext
    simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ContinuousLinearMap.add_comp, ih]

private lemma clm_comp_sum {E F G ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (T : F →L[ℂ] G) (s : Finset ι) (f : ι → (E →L[ℂ] F)) :
    T ∘L (∑ i ∈ s, f i) = ∑ i ∈ s, T ∘L f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext
    simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ContinuousLinearMap.comp_add, ih]

private lemma sum_mapL_left {A B ι : Type*} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] (s : Finset ι) (f : ι → (A →L[ℂ] A))
    (T : B →L[ℂ] B) :
    TensorProduct.mapL (∑ i ∈ s, f i) T = ∑ i ∈ s, TensorProduct.mapL (f i) T := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext
    simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, TensorProduct.mapL_add_left, ih]

/-- Operator norm bound for $P^V Q^W$:
$$\|P^V Q^W\| \le \sqrt{2^{\dim(V \cap W) - k}}.$$ -/
theorem norm_pOp_comp_qOp_le {H_B H_C : Type*} [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B]
    [CompleteSpace H_B] [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C] [CompleteSpace H_C]
    {n : ℕ} [CompleteSpace (H_B ⊗[ℂ] H_C)]
    [CompleteSpace (QubitVec n ⊗[ℂ] (H_B ⊗[ℂ] H_C))] {k : ℕ} (hkn : k ≤ n)
    {B : BinSubspace n k → (Fin n → ZMod 2) → (H_B →L[ℂ] H_B)}
    (hB : ∀ W, IsPVMOn (cosetReps W.submodule) (B W))
    {C : BinSubspace n k → (Fin n → ZMod 2) → (H_C →L[ℂ] H_C)}
    (hC : ∀ W, IsPVMOn (cosetReps (dualSubmodule W.submodule)) (C W))
    (V W : BinSubspace n k) :
    ‖pOp (H_B := H_B) C V ∘L qOp (H_C := H_C) B W‖ ≤
      Real.sqrt ((2 : ℝ) ^
        ((Module.finrank (ZMod 2) ↥(V.submodule ⊓ W.submodule) : ℤ) - (k : ℤ))) := by
  classical
  let sProd := (cosetReps (dualSubmodule V.submodule)) ×ˢ (cosetReps W.submodule)
  let Rop : (Fin n → ZMod 2) × (Fin n → ZMod 2) → (QubitVec n →L[ℂ] QubitVec n) := fun p ↦
    (∑ x ∈ cosetReps V.submodule,
        InnerProductSpace.rankOne ℂ (cosetState V x p.1) (cosetState V x p.1)) ∘L
      (∑ z' ∈ cosetReps (dualSubmodule W.submodule),
        InnerProductSpace.rankOne ℂ (cosetState W p.2 z') (cosetState W p.2 z'))
  let blockOp : sProd →
      ((QubitVec n ⊗[ℂ] (H_B ⊗[ℂ] H_C)) →L[ℂ] (QubitVec n ⊗[ℂ] (H_B ⊗[ℂ] H_C))) := fun p ↦
    TensorProduct.mapL (Rop p.1) (TensorProduct.mapL (B W p.1.2) (C V p.1.1))
  let projOp : sProd →
      ((QubitVec n ⊗[ℂ] (H_B ⊗[ℂ] H_C)) →L[ℂ] (QubitVec n ⊗[ℂ] (H_B ⊗[ℂ] H_C))) := fun p ↦
    TensorProduct.mapL (ContinuousLinearMap.id ℂ (QubitVec n))
      (TensorProduct.mapL (B W p.1.2) (C V p.1.1))
  have hdecomp : pOp (H_B := H_B) C V ∘L qOp (H_C := H_C) B W = ∑ p : sProd, blockOp p := by
    rw [pOp, qOp, clm_sum_comp]
    have hinner1 : ∀ x ∈ cosetReps V.submodule,
        (∑ z ∈ cosetReps (dualSubmodule V.submodule),
          TensorProduct.mapL
            (InnerProductSpace.rankOne ℂ (cosetState V x z) (cosetState V x z))
            (TensorProduct.mapL (ContinuousLinearMap.id ℂ H_B) (C V z))) ∘L
          (∑ x' ∈ cosetReps W.submodule,
            ∑ z' ∈ cosetReps (dualSubmodule W.submodule),
              TensorProduct.mapL
                (InnerProductSpace.rankOne ℂ (cosetState W x' z') (cosetState W x' z'))
                (TensorProduct.mapL (B W x') (ContinuousLinearMap.id ℂ H_C))) =
          ∑ z ∈ cosetReps (dualSubmodule V.submodule),
            ∑ x' ∈ cosetReps W.submodule,
              ∑ z' ∈ cosetReps (dualSubmodule W.submodule),
                TensorProduct.mapL
                  (InnerProductSpace.rankOne ℂ (cosetState V x z) (cosetState V x z) ∘L
                    InnerProductSpace.rankOne ℂ (cosetState W x' z') (cosetState W x' z'))
                  (TensorProduct.mapL (B W x') (C V z)) := by
      intro x _
      rw [clm_sum_comp]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [clm_comp_sum]
      refine Finset.sum_congr rfl fun x' _ ↦ ?_
      rw [clm_comp_sum]
      refine Finset.sum_congr rfl fun z' _ ↦ ?_
      rw [← TensorProduct.mapL_comp, ← TensorProduct.mapL_comp, ContinuousLinearMap.id_comp,
        ContinuousLinearMap.comp_id]
    rw [Finset.sum_congr rfl hinner1, Finset.sum_comm]
    have hswap2 : ∀ z ∈ cosetReps (dualSubmodule V.submodule),
        (∑ x ∈ cosetReps V.submodule,
          ∑ x' ∈ cosetReps W.submodule,
            ∑ z' ∈ cosetReps (dualSubmodule W.submodule),
              TensorProduct.mapL
                (InnerProductSpace.rankOne ℂ (cosetState V x z) (cosetState V x z) ∘L
                  InnerProductSpace.rankOne ℂ (cosetState W x' z') (cosetState W x' z'))
                (TensorProduct.mapL (B W x') (C V z))) =
          ∑ x' ∈ cosetReps W.submodule,
            TensorProduct.mapL (Rop (z, x')) (TensorProduct.mapL (B W x') (C V z)) := by
      intro z _
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x' _ ↦ ?_
      dsimp only [Rop]
      rw [clm_sum_comp, sum_mapL_left]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [clm_comp_sum, sum_mapL_left]
    rw [Finset.sum_congr rfl hswap2, ← Finset.sum_product']
    exact (Finset.sum_coe_sort sProd fun p ↦
      TensorProduct.mapL (Rop p) (TensorProduct.mapL (B W p.2) (C V p.1))).symm
  have hproj : ∀ p : sProd, IsStarProjection (projOp p) := fun p ↦ by
    rcases Finset.mem_product.mp p.2 with ⟨hz, hx'⟩
    exact isStarProjection_mapL (isStarProjection_id (QubitVec n))
      (isStarProjection_mapL ((hB W).1 p.1.2 hx') ((hC V).1 p.1.1 hz))
  have horth : Pairwise (fun p q : sProd ↦ projOp p ∘L projOp q = 0) := by
    intro p q hpq
    rcases Finset.mem_product.mp p.2 with ⟨hp1, hp2⟩
    rcases Finset.mem_product.mp q.2 with ⟨hq1, hq2⟩
    dsimp only [projOp]
    rw [← TensorProduct.mapL_comp, ← TensorProduct.mapL_comp]
    by_cases h2 : p.1.2 = q.1.2
    · have h1 : p.1.1 ≠ q.1.1 := fun h ↦ hpq (Subtype.ext (Prod.ext h h2))
      rw [(hC V).2.1 p.1.1 hp1 q.1.1 hq1 h1, TensorProduct.mapL_zero_right,
        TensorProduct.mapL_zero_right]
    · rw [(hB W).2.1 p.1.2 hp2 q.1.2 hq2 h2, TensorProduct.mapL_zero_left,
        TensorProduct.mapL_zero_right]
  have hcomp : ∀ p : sProd, projOp p ∘L blockOp p ∘L projOp p = blockOp p := fun p ↦ by
    rcases Finset.mem_product.mp p.2 with ⟨hp1, hp2⟩
    dsimp only [projOp, blockOp]
    rw [← TensorProduct.mapL_comp, ← TensorProduct.mapL_comp,
      ← TensorProduct.mapL_comp, ← TensorProduct.mapL_comp]
    have hB_idem : B W p.1.2 ∘L B W p.1.2 ∘L B W p.1.2 = B W p.1.2 := by
      have hid := ((hB W).1 p.1.2 hp2).isIdempotentElem.eq
      change (B W p.1.2 * B W p.1.2) * B W p.1.2 = B W p.1.2
      rw [hid, hid]
    have hC_idem : C V p.1.1 ∘L C V p.1.1 ∘L C V p.1.1 = C V p.1.1 := by
      have hid := ((hC V).1 p.1.1 hp1).isIdempotentElem.eq
      change (C V p.1.1 * C V p.1.1) * C V p.1.1 = C V p.1.1
      rw [hid, hid]
    rw [ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id, hB_idem, hC_idem]
  have hblock_le := norm_sum_le_of_orthogonal_blocks hproj horth hcomp
  rw [← hdecomp] at hblock_le
  refine hblock_le.trans (finSupNorm_le (Real.sqrt_nonneg _) fun p ↦ ?_)
  rcases Finset.mem_product.mp p.2 with ⟨hp1, hp2⟩
  dsimp only [blockOp]
  have hR_le :
      ‖Rop p.1‖ ≤
        Real.sqrt ((2 : ℝ) ^
          ((Module.finrank (ZMod 2) ↥(V.submodule ⊓ W.submodule) : ℤ) - (k : ℤ))) :=
    norm_sum_rankOne_cosetState_mul_le hkn V W p.1.1 p.1.2
  have hB_le : ‖B W p.1.2‖ ≤ 1 := opNorm_le_one_of_isStarProjection ((hB W).1 p.1.2 hp2)
  have hC_le : ‖C V p.1.1‖ ≤ 1 := opNorm_le_one_of_isStarProjection ((hC V).1 p.1.1 hp1)
  calc
    ‖TensorProduct.mapL (Rop p.1) (TensorProduct.mapL (B W p.1.2) (C V p.1.1))‖
        ≤ ‖Rop p.1‖ * ‖TensorProduct.mapL (B W p.1.2) (C V p.1.1)‖ :=
          TensorProduct.norm_mapL_le _ _
    _ ≤ ‖Rop p.1‖ * (‖B W p.1.2‖ * ‖C V p.1.1‖) :=
          mul_le_mul_of_nonneg_left (TensorProduct.norm_mapL_le _ _) (norm_nonneg _)
    _ ≤ Real.sqrt ((2 : ℝ) ^
          ((Module.finrank (ZMod 2) ↥(V.submodule ⊓ W.submodule) : ℤ) - (k : ℤ))) *
          (1 * 1) :=
          mul_le_mul hR_le (mul_le_mul hB_le hC_le (norm_nonneg _) zero_le_one)
            (by positivity) (Real.sqrt_nonneg _)
    _ = Real.sqrt ((2 : ℝ) ^
          ((Module.finrank (ZMod 2) ↥(V.submodule ⊓ W.submodule) : ℤ) - (k : ℤ))) := by
          ring

/-- Overlap norm bound for $\Pi^V \Pi^W$:
$$\|\Pi^V \Pi^W\| \le \sqrt{2^{\dim(V \cap W) - k}}.$$ -/
theorem norm_piOp_comp_piOp_le {H_B H_C : Type*} [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B]
    [FiniteDimensional ℂ H_B]
    [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C]
    [FiniteDimensional ℂ H_C]
    {n k : ℕ} (hkn : k ≤ n)
    {B : BinSubspace n k → (Fin n → ZMod 2) → (H_B →L[ℂ] H_B)}
    (hB : ∀ W, IsPVMOn (cosetReps W.submodule) (B W))
    {C : BinSubspace n k → (Fin n → ZMod 2) → (H_C →L[ℂ] H_C)}
    (hC : ∀ W, IsPVMOn (cosetReps (dualSubmodule W.submodule)) (C W))
    (V W : BinSubspace n k) :
    ‖piOp B C V ∘L piOp B C W‖ ≤
      Real.sqrt ((2 : ℝ) ^
        ((Module.finrank (ZMod 2) ↥(V.submodule ⊓ W.submodule) : ℤ) - (k : ℤ))) := by
  have h1 := norm_comp_le_of_isStarProjection_le
    (isStarProjection_piOp hB hC V) (isStarProjection_pOp hC V)
    (isStarProjection_piOp hB hC W) (isStarProjection_qOp hB W)
    (piOp_le_pOp hB hC V) (piOp_le_qOp hB hC W)
  exact h1.trans (norm_pOp_comp_qOp_le hkn hB hC V W)

/-- Winning-probability upper bound in terms of the projector sum norm:
$$p_{\mathrm{win}} \le \frac{1}{\binom{n}{k}_2}
  \left\| \sum_{W \in \mathrm{Gr}_2(n, k)} \Pi^W \right\|.$$ -/
theorem purePVMGameWinProb_le_norm_sum {H_B H_C : Type*}
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B]
    [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C]
    {n k : ℕ} {Ψ : QubitVec n ⊗[ℂ] (H_B ⊗[ℂ] H_C)} (hΨ : ‖Ψ‖ = 1)
    (B : BinSubspace n k → (Fin n → ZMod 2) → (H_B →L[ℂ] H_B))
    (C : BinSubspace n k → (Fin n → ZMod 2) → (H_C →L[ℂ] H_C)) :
    purePVMGameWinProb Ψ B C ≤
      ((qBinom 2 n k : ℕ) : ℝ)⁻¹ * ‖∑ W : BinSubspace n k, piOp B C W‖ := by
  rw [purePVMGameWinProb_def]
  have hsum_eq :
      (∑ W : BinSubspace n k,
        ∑ x ∈ cosetReps W.submodule,
          ∑ z ∈ cosetReps (dualSubmodule W.submodule),
            (⟪Ψ,
              (TensorProduct.mapL
                (InnerProductSpace.rankOne ℂ (cosetState W x z) (cosetState W x z))
                (TensorProduct.mapL (B W x) (C W z))) Ψ⟫_ℂ).re) =
        (⟪Ψ, (∑ W : BinSubspace n k, piOp B C W) Ψ⟫_ℂ).re := by
    simp only [piOp, sum_apply, inner_sum, Complex.re_sum]
  rw [hsum_eq]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc
    (⟪Ψ, (∑ W : BinSubspace n k, piOp B C W) Ψ⟫_ℂ).re
        ≤ ‖⟪Ψ, (∑ W : BinSubspace n k, piOp B C W) Ψ⟫_ℂ‖ := Complex.re_le_norm _
    _ ≤ ‖Ψ‖ * ‖(∑ W : BinSubspace n k, piOp B C W) Ψ‖ := norm_inner_le_norm _ _
    _ ≤ ‖Ψ‖ * (‖∑ W : BinSubspace n k, piOp B C W‖ * ‖Ψ‖) :=
          mul_le_mul_of_nonneg_left ((∑ W : BinSubspace n k, piOp B C W).le_opNorm Ψ)
            (norm_nonneg _)
    _ = ‖∑ W : BinSubspace n k, piOp B C W‖ := by
          rw [hΨ, mul_one, one_mul]

theorem purePVMGameWinProb_le_cosetWinBoundSum {H_B H_C : Type*}
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [FiniteDimensional ℂ H_B]
    [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C] [FiniteDimensional ℂ H_C]
    {n k : ℕ} (hkn : k ≤ n) {Ψ : QubitVec n ⊗[ℂ] (H_B ⊗[ℂ] H_C)} (hΨ : ‖Ψ‖ = 1)
    {B : BinSubspace n k → (Fin n → ZMod 2) → (H_B →L[ℂ] H_B)}
    (hB : ∀ W, IsPVMOn (cosetReps W.submodule) (B W))
    {C : BinSubspace n k → (Fin n → ZMod 2) → (H_C →L[ℂ] H_C)}
    (hC : ∀ W, IsPVMOn (cosetReps (dualSubmodule W.submodule)) (C W)) :
    purePVMGameWinProb Ψ B C ≤ cosetWinBoundSum n k := by
  classical
  obtain ⟨π, mOf, hπ_orth, hπ_int, hπ_card⟩ := exists_orthogonal_perms_all hkn
  have hnorm_sum :=
    norm_sum_le_of_isStarProjection_of_mutuallyOrthogonalPerms
      (fun W ↦ isStarProjection_piOp hB hC W) hπ_orth
  have hterm_le : ∀ j : BinSubspace n k,
      finSupNorm (fun W : BinSubspace n k ↦ piOp B C W ∘L piOp B C (π j W)) ≤
        (Real.sqrt 2)⁻¹ ^ (k - mOf j) := by
    intro j
    refine finSupNorm_le (by positivity) fun W ↦ ?_
    have hcomp := norm_piOp_comp_piOp_le hkn hB hC W (π j W)
    have hint : Module.finrank (ZMod 2) ↥(W.submodule ⊓ (π j W).submodule) = mOf j :=
      (hπ_int j).2 W
    have hmk : mOf j ≤ k := (hπ_int j).1
    have hexp :
        Real.sqrt ((2 : ℝ) ^ ((mOf j : ℤ) - (k : ℤ))) = (Real.sqrt 2)⁻¹ ^ (k - mOf j) := by
      have hsub : ((mOf j : ℤ) - (k : ℤ)) = -((k - mOf j : ℕ) : ℤ) := by omega
      rw [hsub, zpow_neg, zpow_natCast, Real.sqrt_inv, inv_pow]
      congr 1
      induction (k - mOf j) with
      | zero => simp
      | succ m ih => rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]
    rwa [hint, hexp] at hcomp
  have hsum_j :
      (∑ j : BinSubspace n k,
        finSupNorm (fun W : BinSubspace n k ↦ piOp B C W ∘L piOp B C (π j W))) ≤
        ∑ m ∈ Finset.range (k + 1),
          (subspaceIntersectionCount n k m : ℝ) * (Real.sqrt 2)⁻¹ ^ (k - m) := by
    have hfw :
        (∑ m ∈ Finset.range (k + 1),
          ∑ j ∈ Finset.univ.filter (fun j : BinSubspace n k ↦ mOf j = m),
            (Real.sqrt 2)⁻¹ ^ (k - mOf j)) =
          ∑ j : BinSubspace n k, (Real.sqrt 2)⁻¹ ^ (k - mOf j) :=
      Finset.sum_fiberwise_of_maps_to
        (fun j _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (hπ_int j).1))
        (fun j ↦ (Real.sqrt 2)⁻¹ ^ (k - mOf j))
    calc
      ∑ j : BinSubspace n k,
          finSupNorm (fun W : BinSubspace n k ↦ piOp B C W ∘L piOp B C (π j W))
          ≤ ∑ j : BinSubspace n k, (Real.sqrt 2)⁻¹ ^ (k - mOf j) :=
            Finset.sum_le_sum fun j _ ↦ hterm_le j
      _ = ∑ m ∈ Finset.range (k + 1),
            ∑ j ∈ Finset.univ.filter (fun j : BinSubspace n k ↦ mOf j = m),
              (Real.sqrt 2)⁻¹ ^ (k - mOf j) := hfw.symm
      _ = ∑ m ∈ Finset.range (k + 1),
            ∑ _j ∈ Finset.univ.filter (fun j : BinSubspace n k ↦ mOf j = m),
              (Real.sqrt 2)⁻¹ ^ (k - m) := by
            refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
            rw [(Finset.mem_filter.mp hj).2]
      _ = ∑ m ∈ Finset.range (k + 1),
            (subspaceIntersectionCount n k m : ℝ) * (Real.sqrt 2)⁻¹ ^ (k - m) := by
            refine Finset.sum_congr rfl fun m hm ↦ ?_
            rw [Finset.sum_const, hπ_card m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)),
              nsmul_eq_mul]
  calc
    purePVMGameWinProb Ψ B C
        ≤ ((qBinom 2 n k : ℕ) : ℝ)⁻¹ * ‖∑ W : BinSubspace n k, piOp B C W‖ :=
          purePVMGameWinProb_le_norm_sum hΨ B C
    _ ≤ ((qBinom 2 n k : ℕ) : ℝ)⁻¹ *
          ∑ j : BinSubspace n k,
            finSupNorm (fun W : BinSubspace n k ↦ piOp B C W ∘L piOp B C (π j W)) :=
          mul_le_mul_of_nonneg_left hnorm_sum (by positivity)
    _ ≤ ((qBinom 2 n k : ℕ) : ℝ)⁻¹ *
          ∑ m ∈ Finset.range (k + 1),
            (subspaceIntersectionCount n k m : ℝ) * (Real.sqrt 2)⁻¹ ^ (k - m) :=
          mul_le_mul_of_nonneg_left hsum_j (by positivity)
    _ = cosetWinBoundSum n k := cosetWinBoundSum_eq_sum_subspaceIntersectionCount.symm

/-- Finite-$(n, k)$ winning-probability upper bound for every $(n, k)$ Coset Monogamy Game
strategy $S$:
$$p_{\mathrm{win}}(S) \le \frac{1}{\binom{n}{k}_2} \sum_{m=0}^k 2^{m^2}
  \binom{n-k}{m}_2 \binom{k}{m}_2 2^{-m/2}.$$ -/
theorem cosetGameWinProb_le_cosetWinBoundSum {H_B H_C : Type*}
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [FiniteDimensional ℂ H_B]
    [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C] [FiniteDimensional ℂ H_C]
    {n k : ℕ} (hkn : k ≤ n) (S : CosetMonogamyStrategy H_B H_C n k) :
    cosetGameWinProb S ≤ cosetWinBoundSum n k := by
  rw [cosetGameWinProb_eq_extendedGameWinProb]
  obtain ⟨H_B', H_C', _, _, _, _, _, _, Ψ', B', C', hΨ', hB', hC', heq⟩ :=
    extendedGameWinProb_eq_purePVMGameWinProb hkn (isDensityOp_choiState S.isChannel)
      S.isPOVM_B S.isPOVM_C
  rw [heq]
  exact purePVMGameWinProb_le_cosetWinBoundSum hkn hΨ' hB' hC'

theorem cosetGameWinProb_le_one {H_B H_C : Type*}
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [FiniteDimensional ℂ H_B]
    [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C] [FiniteDimensional ℂ H_C]
    {n k : ℕ} (hkn : k ≤ n) (S : CosetMonogamyStrategy H_B H_C n k) :
    cosetGameWinProb S ≤ 1 :=
  (cosetGameWinProb_le_cosetWinBoundSum hkn S).trans (cosetWinBoundSum_le_one hkn)

end ProjectorNormBounds

end Papers.arxiv_2501_17736
