module

/- Source paper attribution (adapted work):
   Adapted from: De-xuan Xu, Zhun Gou, and Nan-jing Huang,
   "Linear-quadratic stochastic nonzero-sum differential games between graphon teams",
   arXiv:2506.11468 (v1), https://arxiv.org/abs/2506.11468.
   Copyright (c) 2025 De-xuan Xu, Zhun Gou, and Nan-jing Huang, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors or licensors is implied.
   See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Papers.arxiv_2506_11468.GraphonOperators
public import TauCeti.Analysis.Normed.Lp.ProdLp

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2506_11468.Tikhonov
import TauCeti.Analysis.ODE.DysonSeries

/-!
# Operator-Valued Riccati Equations and Small-Coupling Existence

Formalizes Section 3 of `arXiv:2506.11468v1` ("Existence of solutions for operator-valued
Riccati-type equations") in Lean with standard axioms:

1. **Banach space of block-diagonal self-adjoint operators (Lemma 3.1)**: `FourTeamSpace`,
   `DiagSelfAdjointSubmodule`, `DiagSelfAdjointOp`, `isClosed_diagSelfAdjointSubmodule`, and
   `norm_diagSelfAdjointOp_eq_max`.
2. **Block Riccati operators and Eq. (12) ↔ Eq. (10) equivalence**: `bigDriftOp`,
   `bigControlQuadOp`, `bigCrossControlOp`, `bigSwapOp`, `bigStateCostOp`, `bigTermCostOp`,
   `bigRiccatiRhs`, and `hasDerivWithinAt_bigRiccati_iff_coupled`.
3. **Local existence and uniqueness at `ε = 1` (Theorem 3.1)**: `thm_localExistence_unitCoupling`.
4. **Global existence at `ε = 0` & small-coupling existence (Theorem 3.2)**:
   `exists_global_riccatiSingle`, `exists_global_bigRiccati_zeroCoupling`,
   `exists_global_decoupled_riccati_blocks`, and `thm_exists_coupledRiccati_smallEps`.

## Source correspondence

Cites `LQSNDGBGFT.tex` (`arXiv:2506.11468v1`):
* Lemma 3.1 (Eq. (11), `LQSNDGBGFT.tex:327–340`): `DiagSelfAdjointSubmodule`,
  `isClosed_diagSelfAdjointSubmodule`, `norm_diagSelfAdjointOp_eq_max`.
* Eq. (10) & Eq. (12) (`LQSNDGBGFT.tex:307–321, 357–364`): `bigRiccatiRhs`,
  `hasDerivWithinAt_bigRiccati_iff_coupled`.
* Theorem 3.1 (`LQSNDGBGFT.tex:368–381`): `thm_localExistence_unitCoupling`.
* Theorem 3.2 (`LQSNDGBGFT.tex:390–392`): `exists_global_bigRiccati_zeroCoupling`,
  `thm_exists_coupledRiccati_smallEps`.

-/

public section
noncomputable section
open ContinuousLinearMap Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2506_11468

/-! ### 1. Banach space of block-diagonal self-adjoint operators (Lemma 3.1) -/

section DiagSelfAdjointSpace

/-- Four-team Hilbert state space `H⁴ = H² ⊕ H²` with the `L²` product inner product and norm. -/
abbrev FourTeamSpace : Type := WithLp 2 (JointStateSpace × JointStateSpace)

/-- Closed `ℝ`-submodule `𝒟 = {T₁ ⊕ T₂ | T₁, T₂ ∈ 𝕊(H²)}` of block-diagonal self-adjoint bounded
operators on `FourTeamSpace`. -/
@[expose] def DiagSelfAdjointSubmodule : Submodule ℝ (FourTeamSpace →L[ℝ] FourTeamSpace) where
  carrier := {T | ∃ (T₁ T₂ : JointStateSpace →L[ℝ] JointStateSpace),
    IsSelfAdjoint T₁ ∧ IsSelfAdjoint T₂ ∧ T = blockOp T₁ 0 0 T₂}
  zero_mem' := ⟨0, 0, IsSelfAdjoint.zero _, IsSelfAdjoint.zero _, blockOp_zero.symm⟩
  add_mem' := by
    rintro _ _ ⟨T₁, T₂, hT₁, hT₂, rfl⟩ ⟨S₁, S₂, hS₁, hS₂, rfl⟩
    exact ⟨T₁ + S₁, T₂ + S₂, hT₁.add hS₁, hT₂.add hS₂, by rw [← blockOp_add, add_zero]⟩
  smul_mem' := by
    rintro c _ ⟨T₁, T₂, hT₁, hT₂, rfl⟩
    refine ⟨c • T₁, c • T₂, ?_, ?_, by rw [← blockOp_smul, smul_zero]⟩ <;>
      rw [isSelfAdjoint_iff', map_smul, IsSelfAdjoint.adjoint_eq (by assumption)]

theorem diagSelfAdjointSubmodule_def :
    (DiagSelfAdjointSubmodule : Set (FourTeamSpace →L[ℝ] FourTeamSpace)) =
      {T | ∃ (T₁ T₂ : JointStateSpace →L[ℝ] JointStateSpace),
        IsSelfAdjoint T₁ ∧ IsSelfAdjoint T₂ ∧ T = blockOp T₁ 0 0 T₂} := rfl
@[grind =]
theorem mem_diagSelfAdjointSubmodule_iff (T : FourTeamSpace →L[ℝ] FourTeamSpace) :
    T ∈ DiagSelfAdjointSubmodule ↔
      ∃ (T₁ T₂ : JointStateSpace →L[ℝ] JointStateSpace),
        IsSelfAdjoint T₁ ∧ IsSelfAdjoint T₂ ∧ T = blockOp T₁ 0 0 T₂ := Iff.rfl
/-- Characterization of `DiagSelfAdjointSubmodule` in terms of the four `2 × 2` block entries. -/
theorem mem_diagSelfAdjointSubmodule_iff_entries (T : FourTeamSpace →L[ℝ] FourTeamSpace) :
    T ∈ DiagSelfAdjointSubmodule ↔ T.blockEntry12 = 0 ∧ T.blockEntry21 = 0 ∧
      IsSelfAdjoint T.blockEntry11 ∧ IsSelfAdjoint T.blockEntry22 := by
  refine ⟨fun ⟨T₁, T₂, h₁, h₂, hEq⟩ ↦ by subst hEq; simp [h₁, h₂], fun ⟨h12, h21, h11, h22⟩ ↦ ?_⟩
  refine ⟨T.blockEntry11, T.blockEntry22, h11, h22, ?_⟩
  conv_lhs => rw [← blockOp_blockEntries T, h12, h21]
private def prePostCompL {E F G H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H'] [NormedSpace ℝ H'] (L : G →L[ℝ] H') (R : E →L[ℝ] F) :
    (F →L[ℝ] G) →L[ℝ] (E →L[ℝ] H') :=
  (ContinuousLinearMap.compL ℝ E G H' L).comp ((ContinuousLinearMap.compL ℝ E F G).flip R)
private abbrev blockEntry11L := prePostCompL (WithLp.fstL 2 ℝ JointStateSpace JointStateSpace)
  (WithLp.inlL 2 ℝ JointStateSpace JointStateSpace)
private abbrev blockEntry22L := prePostCompL (WithLp.sndL 2 ℝ JointStateSpace JointStateSpace)
  (WithLp.inrL 2 ℝ JointStateSpace JointStateSpace)
/-- Closedness of `DiagSelfAdjointSubmodule` in `FourTeamSpace →L[ℝ] FourTeamSpace`. -/
theorem isClosed_diagSelfAdjointSubmodule :
    IsClosed (DiagSelfAdjointSubmodule : Set (FourTeamSpace →L[ℝ] FourTeamSpace)) := by
  let e12 := prePostCompL (WithLp.fstL 2 ℝ JointStateSpace JointStateSpace)
    (WithLp.inrL 2 ℝ JointStateSpace JointStateSpace)
  let e21 := prePostCompL (WithLp.sndL 2 ℝ JointStateSpace JointStateSpace)
    (WithLp.inlL 2 ℝ JointStateSpace JointStateSpace)
  have hadj : Continuous (ContinuousLinearMap.adjoint :
      (JointStateSpace →L[ℝ] JointStateSpace) → (JointStateSpace →L[ℝ] JointStateSpace)) :=
    ContinuousLinearMap.adjoint.isometry.continuous
  rw [show (DiagSelfAdjointSubmodule : Set (FourTeamSpace →L[ℝ] FourTeamSpace)) =
      {T | e12 T = 0} ∩ {T | e21 T = 0} ∩ {T | (blockEntry11L T).adjoint = blockEntry11L T} ∩
        {T | (blockEntry22L T).adjoint = blockEntry22L T} by
    ext T; rw [SetLike.mem_coe, mem_diagSelfAdjointSubmodule_iff_entries, isSelfAdjoint_iff',
      isSelfAdjoint_iff']; simp only [mem_inter_iff, mem_ofPred_eq, and_assoc]; rfl]
  exact (((isClosed_eq e12.continuous continuous_const).inter
    (isClosed_eq e21.continuous continuous_const)).inter
    (isClosed_eq (hadj.comp blockEntry11L.continuous) blockEntry11L.continuous)).inter
    (isClosed_eq (hadj.comp blockEntry22L.continuous) blockEntry22L.continuous)

/-- The Banach space `𝒟` of block-diagonal self-adjoint operators on `FourTeamSpace`. -/
abbrev DiagSelfAdjointOp : Type := DiagSelfAdjointSubmodule
instance instCompleteSpaceDiagSelfAdjointOp : CompleteSpace DiagSelfAdjointOp :=
  isClosed_diagSelfAdjointSubmodule.completeSpace_coe

/-- First diagonal block entry of an element of `DiagSelfAdjointOp`. -/
@[expose] def DiagSelfAdjointOp.block1 (op : DiagSelfAdjointOp) :
    JointStateSpace →L[ℝ] JointStateSpace :=
  (op : FourTeamSpace →L[ℝ] FourTeamSpace).blockEntry11
/-- Second diagonal block entry of an element of `DiagSelfAdjointOp`. -/
@[expose] def DiagSelfAdjointOp.block2 (op : DiagSelfAdjointOp) :
    JointStateSpace →L[ℝ] JointStateSpace :=
  (op : FourTeamSpace →L[ℝ] FourTeamSpace).blockEntry22
theorem DiagSelfAdjointOp.block1_def (op : DiagSelfAdjointOp) :
    op.block1 = (op : FourTeamSpace →L[ℝ] FourTeamSpace).blockEntry11 := rfl
theorem DiagSelfAdjointOp.block2_def (op : DiagSelfAdjointOp) :
    op.block2 = (op : FourTeamSpace →L[ℝ] FourTeamSpace).blockEntry22 := rfl

/-- Construct an element of `DiagSelfAdjointOp` from two self-adjoint operators on
`JointStateSpace`. -/
@[expose] def diagSelfAdjointMk (T₁ T₂ : JointStateSpace →L[ℝ] JointStateSpace)
    (h₁ : IsSelfAdjoint T₁) (h₂ : IsSelfAdjoint T₂) : DiagSelfAdjointOp :=
  ⟨blockOp T₁ 0 0 T₂, ⟨T₁, T₂, h₁, h₂, rfl⟩⟩
theorem diagSelfAdjointMk_def (T₁ T₂ : JointStateSpace →L[ℝ] JointStateSpace)
    (h₁ : IsSelfAdjoint T₁) (h₂ : IsSelfAdjoint T₂) :
    diagSelfAdjointMk T₁ T₂ h₁ h₂ = ⟨blockOp T₁ 0 0 T₂, ⟨T₁, T₂, h₁, h₂, rfl⟩⟩ := rfl
@[simp, grind =]
theorem coe_diagSelfAdjointMk (T₁ T₂ : JointStateSpace →L[ℝ] JointStateSpace)
    (h₁ : IsSelfAdjoint T₁) (h₂ : IsSelfAdjoint T₂) :
    ((diagSelfAdjointMk T₁ T₂ h₁ h₂ : DiagSelfAdjointOp) : FourTeamSpace →L[ℝ] FourTeamSpace) =
      blockOp T₁ 0 0 T₂ := rfl
@[simp, grind =]
theorem block1_diagSelfAdjointMk (T₁ T₂ : JointStateSpace →L[ℝ] JointStateSpace)
    (h₁ : IsSelfAdjoint T₁) (h₂ : IsSelfAdjoint T₂) :
    (diagSelfAdjointMk T₁ T₂ h₁ h₂).block1 = T₁ := by simp [DiagSelfAdjointOp.block1_def]
@[simp, grind =]
theorem block2_diagSelfAdjointMk (T₁ T₂ : JointStateSpace →L[ℝ] JointStateSpace)
    (h₁ : IsSelfAdjoint T₁) (h₂ : IsSelfAdjoint T₂) :
    (diagSelfAdjointMk T₁ T₂ h₁ h₂).block2 = T₂ := by simp [DiagSelfAdjointOp.block2_def]
theorem diagSelfAdjointOp_blockEntry12_eq_zero (op : DiagSelfAdjointOp) :
    (op : FourTeamSpace →L[ℝ] FourTeamSpace).blockEntry12 = 0 :=
  ((mem_diagSelfAdjointSubmodule_iff_entries _).mp op.2).1
theorem diagSelfAdjointOp_blockEntry21_eq_zero (op : DiagSelfAdjointOp) :
    (op : FourTeamSpace →L[ℝ] FourTeamSpace).blockEntry21 = 0 :=
  ((mem_diagSelfAdjointSubmodule_iff_entries _).mp op.2).2.1
theorem diagSelfAdjointOp_block1_selfAdjoint (op : DiagSelfAdjointOp) : IsSelfAdjoint op.block1 :=
  ((mem_diagSelfAdjointSubmodule_iff_entries _).mp op.2).2.2.1
theorem diagSelfAdjointOp_block2_selfAdjoint (op : DiagSelfAdjointOp) : IsSelfAdjoint op.block2 :=
  ((mem_diagSelfAdjointSubmodule_iff_entries _).mp op.2).2.2.2
theorem diagSelfAdjointOp_eq_diagSelfAdjointMk (op : DiagSelfAdjointOp) :
    op = diagSelfAdjointMk op.block1 op.block2
      (diagSelfAdjointOp_block1_selfAdjoint op) (diagSelfAdjointOp_block2_selfAdjoint op) := by
  ext1; conv_lhs => rw [← blockOp_blockEntries (op : FourTeamSpace →L[ℝ] FourTeamSpace)]
  rw [diagSelfAdjointOp_blockEntry12_eq_zero op, diagSelfAdjointOp_blockEntry21_eq_zero op,
    coe_diagSelfAdjointMk]; rfl

/-- Operator norm identity: the operator norm of a block-diagonal operator `blockOp T₁ 0 0 T₂` on
`FourTeamSpace` equals `max ‖T₁‖ ‖T₂‖`. -/
theorem norm_diagSelfAdjointOp_eq_max (T₁ T₂ : JointStateSpace →L[ℝ] JointStateSpace) :
    ‖(blockOp T₁ 0 0 T₂ : FourTeamSpace →L[ℝ] FourTeamSpace)‖ = max ‖T₁‖ ‖T₂‖ := by
  refine le_antisymm ?_ (max_le (by simpa using opNorm_blockEntry11_le (blockOp T₁ 0 0 T₂))
    (by simpa using opNorm_blockEntry22_le (blockOp T₁ 0 0 T₂)))
  have hM : 0 ≤ max ‖T₁‖ ‖T₂‖ := le_max_of_le_left (norm_nonneg T₁)
  refine opNorm_le_bound _ hM fun x ↦ ?_
  have h1 : ‖T₁ x.fst‖ ≤ max ‖T₁‖ ‖T₂‖ * ‖x.fst‖ :=
    (le_opNorm T₁ x.fst).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have h2 : ‖T₂ x.snd‖ ≤ max ‖T₁‖ ‖T₂‖ * ‖x.snd‖ :=
    (le_opNorm T₂ x.snd).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  have hsq : ‖(blockOp T₁ 0 0 T₂) x‖ ^ 2 ≤ (max ‖T₁‖ ‖T₂‖ * ‖x‖) ^ 2 := by
    rw [blockOp_apply, _root_.zero_apply, _root_.zero_apply, add_zero, zero_add,
      WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (T₁ x.fst, T₂ x.snd)), mul_pow,
      WithLp.prod_norm_sq_eq_of_L2 x]
    exact (add_le_add (pow_le_pow_left₀ (norm_nonneg _) h1 2)
      (pow_le_pow_left₀ (norm_nonneg _) h2 2)).trans_eq (by ring)
  nlinarith [norm_nonneg ((blockOp T₁ 0 0 T₂) x), mul_nonneg hM (norm_nonneg x)]

theorem norm_diagSelfAdjointMk (T₁ T₂ : JointStateSpace →L[ℝ] JointStateSpace)
    (h₁ : IsSelfAdjoint T₁) (h₂ : IsSelfAdjoint T₂) :
    ‖diagSelfAdjointMk T₁ T₂ h₁ h₂‖ = max ‖T₁‖ ‖T₂‖ := norm_diagSelfAdjointOp_eq_max T₁ T₂
end DiagSelfAdjointSpace

/-! ### 2. Block operators on `FourTeamSpace` and equivalence of Eq. (12) and Eq. (10) -/
section BigRiccatiOperators
/-- Block drift operator `K_ε = diag(A_ε, A_ε)` on `FourTeamSpace`. -/
@[expose] def bigDriftOp (P : TeamGameParams) (ε : ℝ) : FourTeamSpace →L[ℝ] FourTeamSpace :=
  blockOp (driftOp P ε) 0 0 (driftOp P ε)
/-- Block own-control quadratic operator `S = diag((2 / R₁₁) B₁ B₁^*, (2 / R₂₂) B₂ B₂^*)` on
`FourTeamSpace`. -/
@[expose] def bigControlQuadOp (P : TeamGameParams) : FourTeamSpace →L[ℝ] FourTeamSpace :=
  blockOp ((2 / P.R₁₁) • (controlOp₁ P ∘L (controlOp₁ P).adjoint)) 0 0
    ((2 / P.R₂₂) • (controlOp₂ P ∘L (controlOp₂ P).adjoint))
/-- Block cross-control quadratic operator
`S₀ = diag((2 R₁₂ / R₂₂²) B₂ B₂^*, (2 R₂₁ / R₁₁²) B₁ B₁^*)` on `FourTeamSpace`. -/
@[expose] def bigCrossControlOp (P : TeamGameParams) : FourTeamSpace →L[ℝ] FourTeamSpace :=
  blockOp ((2 * P.R₁₂ / P.R₂₂ ^ 2) • (controlOp₂ P ∘L (controlOp₂ P).adjoint)) 0 0
    ((2 * P.R₂₁ / P.R₁₁ ^ 2) • (controlOp₁ P ∘L (controlOp₁ P).adjoint))
/-- Block swap involution `J = [[0, I], [I, 0]]` on `FourTeamSpace`. -/
@[expose] def bigSwapOp : FourTeamSpace →L[ℝ] FourTeamSpace :=
  blockOp 0 (ContinuousLinearMap.id ℝ JointStateSpace) (ContinuousLinearMap.id ℝ JointStateSpace) 0
/-- Block running state cost operator `Q̄ = diag(stateCostOp₁ P, stateCostOp₂ P)` on
`FourTeamSpace`. -/
@[expose] def bigStateCostOp (P : TeamGameParams) : FourTeamSpace →L[ℝ] FourTeamSpace :=
  blockOp (stateCostOp₁ P) 0 0 (stateCostOp₂ P)
/-- Block terminal cost operator `G = diag(termCostOp₁ P, termCostOp₂ P)` in
`DiagSelfAdjointOp`. -/
@[expose] def bigTermCostOp (P : TeamGameParams) : DiagSelfAdjointOp :=
  diagSelfAdjointMk (termCostOp₁ P) (termCostOp₂ P)
    (isSelfAdjoint_termCostOp₁ P) (isSelfAdjoint_termCostOp₂ P)
theorem bigDriftOp_def (P : TeamGameParams) (ε : ℝ) :
    bigDriftOp P ε = blockOp (driftOp P ε) 0 0 (driftOp P ε) := rfl
theorem bigControlQuadOp_def (P : TeamGameParams) :
    bigControlQuadOp P = blockOp ((2 / P.R₁₁) • (controlOp₁ P ∘L (controlOp₁ P).adjoint)) 0 0
      ((2 / P.R₂₂) • (controlOp₂ P ∘L (controlOp₂ P).adjoint)) := rfl
theorem bigCrossControlOp_def (P : TeamGameParams) :
    bigCrossControlOp P =
      blockOp ((2 * P.R₁₂ / P.R₂₂ ^ 2) • (controlOp₂ P ∘L (controlOp₂ P).adjoint)) 0 0
        ((2 * P.R₂₁ / P.R₁₁ ^ 2) • (controlOp₁ P ∘L (controlOp₁ P).adjoint)) := rfl
theorem bigSwapOp_def : bigSwapOp = blockOp 0 (ContinuousLinearMap.id ℝ JointStateSpace)
    (ContinuousLinearMap.id ℝ JointStateSpace) 0 := rfl
theorem bigStateCostOp_def (P : TeamGameParams) :
    bigStateCostOp P = blockOp (stateCostOp₁ P) 0 0 (stateCostOp₂ P) := rfl
theorem bigTermCostOp_def (P : TeamGameParams) :
    bigTermCostOp P = diagSelfAdjointMk (termCostOp₁ P) (termCostOp₂ P)
      (isSelfAdjoint_termCostOp₁ P) (isSelfAdjoint_termCostOp₂ P) := rfl
@[simp, grind =]
theorem coe_bigTermCostOp (P : TeamGameParams) :
    ((bigTermCostOp P : DiagSelfAdjointOp) : FourTeamSpace →L[ℝ] FourTeamSpace) =
      blockOp (termCostOp₁ P) 0 0 (termCostOp₂ P) := by
  rw [bigTermCostOp_def, coe_diagSelfAdjointMk]
@[simp, grind =]
theorem block1_bigTermCostOp (P : TeamGameParams) : (bigTermCostOp P).block1 = termCostOp₁ P := by
  rw [bigTermCostOp_def, block1_diagSelfAdjointMk]
@[simp, grind =]
theorem block2_bigTermCostOp (P : TeamGameParams) : (bigTermCostOp P).block2 = termCostOp₂ P := by
  rw [bigTermCostOp_def, block2_diagSelfAdjointMk]
@[simp, grind =]
theorem bigSwapOp_apply (x : FourTeamSpace) : bigSwapOp x = WithLp.toLp 2 (x.snd, x.fst) := by
  rw [bigSwapOp_def]; exact WithLp.ofLp_injective 2 <| Prod.ext (zero_add _) (add_zero _)
@[simp, grind =]
theorem bigSwapOp_comp_bigSwapOp :
    bigSwapOp ∘L bigSwapOp = ContinuousLinearMap.id ℝ FourTeamSpace := by
  ext x; simp only [comp_apply, bigSwapOp_apply, ContinuousLinearMap.id_apply]
  exact WithLp.ofLp_injective 2 rfl
theorem isSelfAdjoint_bigSwapOp : IsSelfAdjoint bigSwapOp := by
  rw [bigSwapOp_def, isSelfAdjoint_blockOp_iff]
  exact ⟨IsSelfAdjoint.zero _, IsSelfAdjoint.zero _, adjoint_id.symm⟩
theorem norm_bigSwapOp_le_one : ‖bigSwapOp‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun x ↦ ?_; rw [one_mul]
  have hsq : ‖bigSwapOp x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [bigSwapOp_apply, WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (x.snd, x.fst)),
      WithLp.prod_norm_sq_eq_of_L2 x]; simp [add_comm]
  nlinarith [norm_nonneg (bigSwapOp x), norm_nonneg x]
private lemma isSelfAdjoint_comp_adjoint {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℝ H₂] [CompleteSpace H₂] (B : H₁ →L[ℝ] H₂) :
    IsSelfAdjoint (B ∘L B.adjoint) := by rw [isSelfAdjoint_iff', adjoint_comp, adjoint_adjoint]
private lemma isSelfAdjoint_smul_real {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (c : ℝ) {T : H →L[ℝ] H} (hT : IsSelfAdjoint T) :
    IsSelfAdjoint (c • T) := by rw [isSelfAdjoint_iff', map_smul, hT.adjoint_eq]
private lemma isSelfAdjoint_inner_symm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {T : H →L[ℝ] H} (hT : IsSelfAdjoint T) (x y : H) :
    ⟪T x, y⟫_ℝ = ⟪T y, x⟫_ℝ := by
  rw [real_inner_comm, ← hT.adjoint_eq, adjoint_inner_left, hT.adjoint_eq]
private lemma inner_self_sq_of_isSelfAdjoint {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {T : H →L[ℝ] H} (hT : IsSelfAdjoint T) (x : H) :
    ⟪T (T x), x⟫_ℝ = ‖T x‖ ^ 2 := by
  rw [← hT.adjoint_eq, adjoint_inner_left, hT.adjoint_eq, real_inner_self_eq_norm_sq]
theorem isSelfAdjoint_bigControlQuadOp (P : TeamGameParams) :
    IsSelfAdjoint (bigControlQuadOp P) := by
  rw [bigControlQuadOp_def, isSelfAdjoint_blockOp_iff]
  exact ⟨isSelfAdjoint_smul_real _ (isSelfAdjoint_comp_adjoint (controlOp₁ P)),
    isSelfAdjoint_smul_real _ (isSelfAdjoint_comp_adjoint (controlOp₂ P)), by simp⟩
theorem isSelfAdjoint_bigCrossControlOp (P : TeamGameParams) :
    IsSelfAdjoint (bigCrossControlOp P) := by
  rw [bigCrossControlOp_def, isSelfAdjoint_blockOp_iff]
  exact ⟨isSelfAdjoint_smul_real _ (isSelfAdjoint_comp_adjoint (controlOp₂ P)),
    isSelfAdjoint_smul_real _ (isSelfAdjoint_comp_adjoint (controlOp₁ P)), by simp⟩
theorem isSelfAdjoint_bigStateCostOp (P : TeamGameParams) : IsSelfAdjoint (bigStateCostOp P) := by
  rw [bigStateCostOp_def, isSelfAdjoint_blockOp_iff]
  exact ⟨isSelfAdjoint_stateCostOp₁ P, isSelfAdjoint_stateCostOp₂ P, by simp⟩
/-- First diagonal block of the coupled Riccati right-hand side on `JointStateSpace`. -/
@[expose] def coupledRiccatiBlock₁ (P : TeamGameParams) (ε : ℝ)
    (Pi₁ Pi₂ : JointStateSpace →L[ℝ] JointStateSpace) : JointStateSpace →L[ℝ] JointStateSpace :=
  -(Pi₁ ∘L driftOp P ε + (driftOp P ε).adjoint ∘L Pi₁ -
    (2 / P.R₁₁) • (Pi₁ ∘L controlOp₁ P ∘L (controlOp₁ P).adjoint ∘L Pi₁) -
    (2 / P.R₂₂) • (Pi₁ ∘L controlOp₂ P ∘L (controlOp₂ P).adjoint ∘L Pi₂) -
    (2 / P.R₂₂) • (Pi₂ ∘L controlOp₂ P ∘L (controlOp₂ P).adjoint ∘L Pi₁) +
    (ε * (2 * P.R₁₂ / P.R₂₂ ^ 2)) • (Pi₂ ∘L controlOp₂ P ∘L (controlOp₂ P).adjoint ∘L Pi₂) +
    stateCostOp₁ P)
theorem coupledRiccatiBlock₁_def (P : TeamGameParams) (ε : ℝ)
    (Pi₁ Pi₂ : JointStateSpace →L[ℝ] JointStateSpace) : coupledRiccatiBlock₁ P ε Pi₁ Pi₂ =
      -(Pi₁ ∘L driftOp P ε + (driftOp P ε).adjoint ∘L Pi₁ -
        (2 / P.R₁₁) • (Pi₁ ∘L controlOp₁ P ∘L (controlOp₁ P).adjoint ∘L Pi₁) -
        (2 / P.R₂₂) • (Pi₁ ∘L controlOp₂ P ∘L (controlOp₂ P).adjoint ∘L Pi₂) -
        (2 / P.R₂₂) • (Pi₂ ∘L controlOp₂ P ∘L (controlOp₂ P).adjoint ∘L Pi₁) +
        (ε * (2 * P.R₁₂ / P.R₂₂ ^ 2)) • (Pi₂ ∘L controlOp₂ P ∘L (controlOp₂ P).adjoint ∘L Pi₂) +
        stateCostOp₁ P) := rfl
/-- Second diagonal block of the coupled Riccati right-hand side on `JointStateSpace`. -/
@[expose] def coupledRiccatiBlock₂ (P : TeamGameParams) (ε : ℝ)
    (Pi₁ Pi₂ : JointStateSpace →L[ℝ] JointStateSpace) : JointStateSpace →L[ℝ] JointStateSpace :=
  -(Pi₂ ∘L driftOp P ε + (driftOp P ε).adjoint ∘L Pi₂ -
    (2 / P.R₂₂) • (Pi₂ ∘L controlOp₂ P ∘L (controlOp₂ P).adjoint ∘L Pi₂) -
    (2 / P.R₁₁) • (Pi₂ ∘L controlOp₁ P ∘L (controlOp₁ P).adjoint ∘L Pi₁) -
    (2 / P.R₁₁) • (Pi₁ ∘L controlOp₁ P ∘L (controlOp₁ P).adjoint ∘L Pi₂) +
    (ε * (2 * P.R₂₁ / P.R₁₁ ^ 2)) • (Pi₁ ∘L controlOp₁ P ∘L (controlOp₁ P).adjoint ∘L Pi₁) +
    stateCostOp₂ P)
theorem coupledRiccatiBlock₂_def (P : TeamGameParams) (ε : ℝ)
    (Pi₁ Pi₂ : JointStateSpace →L[ℝ] JointStateSpace) : coupledRiccatiBlock₂ P ε Pi₁ Pi₂ =
      -(Pi₂ ∘L driftOp P ε + (driftOp P ε).adjoint ∘L Pi₂ -
        (2 / P.R₂₂) • (Pi₂ ∘L controlOp₂ P ∘L (controlOp₂ P).adjoint ∘L Pi₂) -
        (2 / P.R₁₁) • (Pi₂ ∘L controlOp₁ P ∘L (controlOp₁ P).adjoint ∘L Pi₁) -
        (2 / P.R₁₁) • (Pi₁ ∘L controlOp₁ P ∘L (controlOp₁ P).adjoint ∘L Pi₂) +
        (ε * (2 * P.R₂₁ / P.R₁₁ ^ 2)) • (Pi₁ ∘L controlOp₁ P ∘L (controlOp₁ P).adjoint ∘L Pi₁) +
        stateCostOp₂ P) := rfl
private lemma isSelfAdjoint_sandwich {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {P S : H →L[ℝ] H} (hP : IsSelfAdjoint P) (hS : IsSelfAdjoint S) :
    IsSelfAdjoint (P ∘L S ∘L P) := by
  rw [isSelfAdjoint_iff', adjoint_comp, adjoint_comp, hP.adjoint_eq, hS.adjoint_eq, comp_assoc]
private lemma isSelfAdjoint_coupledBlock_aux
    {K S_own S_cross Q Pi_own Pi_other : JointStateSpace →L[ℝ] JointStateSpace}
    (hown : IsSelfAdjoint Pi_own) (hother : IsSelfAdjoint Pi_other)
    (hS_own : IsSelfAdjoint S_own) (hS_cross : IsSelfAdjoint S_cross)
    (hQ : IsSelfAdjoint Q) (c₁ c₂ c₃ : ℝ) :
    IsSelfAdjoint (-(Pi_own ∘L K + K.adjoint ∘L Pi_own - c₁ • (Pi_own ∘L S_own ∘L Pi_own) -
      c₂ • (Pi_own ∘L S_cross ∘L Pi_other) - c₂ • (Pi_other ∘L S_cross ∘L Pi_own) +
      c₃ • (Pi_other ∘L S_cross ∘L Pi_other) + Q)) := by
  have hlyap : IsSelfAdjoint (Pi_own ∘L K + K.adjoint ∘L Pi_own) := by
    rw [isSelfAdjoint_iff', map_add, adjoint_comp, adjoint_comp, adjoint_adjoint, hown.adjoint_eq,
      add_comm]
  have h2 : IsSelfAdjoint
      (c₂ • (Pi_own ∘L S_cross ∘L Pi_other) + c₂ • (Pi_other ∘L S_cross ∘L Pi_own)) := by
    rw [← smul_add]; refine isSelfAdjoint_smul_real c₂ ?_
    rw [isSelfAdjoint_iff', map_add, adjoint_comp, adjoint_comp, adjoint_comp, adjoint_comp,
      hown.adjoint_eq, hS_cross.adjoint_eq, hother.adjoint_eq, comp_assoc, comp_assoc, add_comm]
  rw [show Pi_own ∘L K + K.adjoint ∘L Pi_own - c₁ • (Pi_own ∘L S_own ∘L Pi_own) -
      c₂ • (Pi_own ∘L S_cross ∘L Pi_other) - c₂ • (Pi_other ∘L S_cross ∘L Pi_own) +
      c₃ • (Pi_other ∘L S_cross ∘L Pi_other) + Q =
    (Pi_own ∘L K + K.adjoint ∘L Pi_own) - c₁ • (Pi_own ∘L S_own ∘L Pi_own) -
      (c₂ • (Pi_own ∘L S_cross ∘L Pi_other) + c₂ • (Pi_other ∘L S_cross ∘L Pi_own)) +
      c₃ • (Pi_other ∘L S_cross ∘L Pi_other) + Q by abel]
  exact ((((hlyap.sub (isSelfAdjoint_smul_real c₁ (isSelfAdjoint_sandwich hown hS_own))).sub h2).add
    (isSelfAdjoint_smul_real c₃ (isSelfAdjoint_sandwich hother hS_cross))).add hQ).neg
theorem isSelfAdjoint_coupledRiccatiBlock₁ (P : TeamGameParams) (ε : ℝ)
    {Pi₁ Pi₂ : JointStateSpace →L[ℝ] JointStateSpace}
    (h₁ : IsSelfAdjoint Pi₁) (h₂ : IsSelfAdjoint Pi₂) :
    IsSelfAdjoint (coupledRiccatiBlock₁ P ε Pi₁ Pi₂) := by
  unfold coupledRiccatiBlock₁
  simpa only [comp_assoc] using isSelfAdjoint_coupledBlock_aux h₁ h₂
    (isSelfAdjoint_comp_adjoint (controlOp₁ P)) (isSelfAdjoint_comp_adjoint (controlOp₂ P))
    (isSelfAdjoint_stateCostOp₁ P) (2 / P.R₁₁) (2 / P.R₂₂) (ε * (2 * P.R₁₂ / P.R₂₂ ^ 2))
theorem isSelfAdjoint_coupledRiccatiBlock₂ (P : TeamGameParams) (ε : ℝ)
    {Pi₁ Pi₂ : JointStateSpace →L[ℝ] JointStateSpace}
    (h₁ : IsSelfAdjoint Pi₁) (h₂ : IsSelfAdjoint Pi₂) :
    IsSelfAdjoint (coupledRiccatiBlock₂ P ε Pi₁ Pi₂) := by
  unfold coupledRiccatiBlock₂
  simpa only [comp_assoc] using isSelfAdjoint_coupledBlock_aux h₂ h₁
    (isSelfAdjoint_comp_adjoint (controlOp₂ P)) (isSelfAdjoint_comp_adjoint (controlOp₁ P))
    (isSelfAdjoint_stateCostOp₂ P) (2 / P.R₂₂) (2 / P.R₁₁) (ε * (2 * P.R₂₁ / P.R₁₁ ^ 2))
/-- Ambient operator-valued Riccati right-hand side on `FourTeamSpace →L[ℝ] FourTeamSpace`. -/
def bigRiccatiRaw (P : TeamGameParams) (ε : ℝ) (T : FourTeamSpace →L[ℝ] FourTeamSpace) :
    FourTeamSpace →L[ℝ] FourTeamSpace :=
  -(T ∘L bigDriftOp P ε + (bigDriftOp P ε).adjoint ∘L T -
    T ∘L bigControlQuadOp P ∘L T -
    T ∘L bigSwapOp ∘L bigControlQuadOp P ∘L T ∘L bigSwapOp -
    bigSwapOp ∘L T ∘L bigControlQuadOp P ∘L bigSwapOp ∘L T +
    ε • (bigSwapOp ∘L T ∘L bigSwapOp ∘L bigCrossControlOp P ∘L bigSwapOp ∘L T ∘L bigSwapOp) +
    bigStateCostOp P)
theorem bigRiccatiRaw_def (P : TeamGameParams) (ε : ℝ)
    (T : FourTeamSpace →L[ℝ] FourTeamSpace) :
    bigRiccatiRaw P ε T = -(T ∘L bigDriftOp P ε + (bigDriftOp P ε).adjoint ∘L T -
      T ∘L bigControlQuadOp P ∘L T -
      T ∘L bigSwapOp ∘L bigControlQuadOp P ∘L T ∘L bigSwapOp -
      bigSwapOp ∘L T ∘L bigControlQuadOp P ∘L bigSwapOp ∘L T +
      ε • (bigSwapOp ∘L T ∘L bigSwapOp ∘L bigCrossControlOp P ∘L bigSwapOp ∘L
        T ∘L bigSwapOp) +
      bigStateCostOp P) := by rfl
theorem bigRiccatiRaw_blockOp (P : TeamGameParams) (ε : ℝ)
    (Pi₁ Pi₂ : JointStateSpace →L[ℝ] JointStateSpace) :
    bigRiccatiRaw P ε (blockOp Pi₁ 0 0 Pi₂) =
      blockOp (coupledRiccatiBlock₁ P ε Pi₁ Pi₂) 0 0 (coupledRiccatiBlock₂ P ε Pi₁ Pi₂) := by
  ext x; refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_ <;>
    simp [bigRiccatiRaw, coupledRiccatiBlock₁, coupledRiccatiBlock₂, bigDriftOp_def,
      bigControlQuadOp_def, bigCrossControlOp_def, bigSwapOp_def, bigStateCostOp_def,
      adjoint_blockOp, smul_smul, mul_assoc]
/-- Right-hand side of the block-diagonal Riccati differential equation on `DiagSelfAdjointOp`. -/
def bigRiccatiRhs (P : TeamGameParams) (ε : ℝ) (op : DiagSelfAdjointOp) : DiagSelfAdjointOp :=
  diagSelfAdjointMk (coupledRiccatiBlock₁ P ε op.block1 op.block2)
    (coupledRiccatiBlock₂ P ε op.block1 op.block2)
    (isSelfAdjoint_coupledRiccatiBlock₁ P ε
      (diagSelfAdjointOp_block1_selfAdjoint op) (diagSelfAdjointOp_block2_selfAdjoint op))
    (isSelfAdjoint_coupledRiccatiBlock₂ P ε
      (diagSelfAdjointOp_block1_selfAdjoint op) (diagSelfAdjointOp_block2_selfAdjoint op))
theorem bigRiccatiRhs_def (P : TeamGameParams) (ε : ℝ) (op : DiagSelfAdjointOp) :
    bigRiccatiRhs P ε op = diagSelfAdjointMk (coupledRiccatiBlock₁ P ε op.block1 op.block2)
      (coupledRiccatiBlock₂ P ε op.block1 op.block2) (isSelfAdjoint_coupledRiccatiBlock₁ P ε
        (diagSelfAdjointOp_block1_selfAdjoint op) (diagSelfAdjointOp_block2_selfAdjoint op))
      (isSelfAdjoint_coupledRiccatiBlock₂ P ε (diagSelfAdjointOp_block1_selfAdjoint op)
        (diagSelfAdjointOp_block2_selfAdjoint op)) := by rfl
@[simp, grind =]
theorem coe_bigRiccatiRhs (P : TeamGameParams) (ε : ℝ) (op : DiagSelfAdjointOp) :
    ((bigRiccatiRhs P ε op : DiagSelfAdjointOp) : FourTeamSpace →L[ℝ] FourTeamSpace) =
      bigRiccatiRaw P ε (op : FourTeamSpace →L[ℝ] FourTeamSpace) := by
  rw [bigRiccatiRhs, coe_diagSelfAdjointMk, ← bigRiccatiRaw_blockOp]
  congr 1; exact congrArg Subtype.val (diagSelfAdjointOp_eq_diagSelfAdjointMk op).symm
@[simp, grind =]
theorem block1_bigRiccatiRhs (P : TeamGameParams) (ε : ℝ) (op : DiagSelfAdjointOp) :
    (bigRiccatiRhs P ε op).block1 = coupledRiccatiBlock₁ P ε op.block1 op.block2 :=
  block1_diagSelfAdjointMk _ _ _ _
@[simp, grind =]
theorem block2_bigRiccatiRhs (P : TeamGameParams) (ε : ℝ) (op : DiagSelfAdjointOp) :
    (bigRiccatiRhs P ε op).block2 = coupledRiccatiBlock₂ P ε op.block1 op.block2 :=
  block2_diagSelfAdjointMk _ _ _ _
private lemma continuous_bigRiccatiRaw_aux
    (K : ℝ → FourTeamSpace →L[ℝ] FourTeamSpace) (hK : Continuous K)
    (S J S₀ Q : FourTeamSpace →L[ℝ] FourTeamSpace) :
    Continuous (fun p : (FourTeamSpace →L[ℝ] FourTeamSpace) × ℝ ↦
      -(p.1 ∘L K p.2 + (K p.2).adjoint ∘L p.1 - p.1 ∘L S ∘L p.1 -
        p.1 ∘L J ∘L S ∘L p.1 ∘L J - J ∘L p.1 ∘L S ∘L J ∘L p.1 +
        p.2 • (J ∘L p.1 ∘L J ∘L S₀ ∘L J ∘L p.1 ∘L J) + Q)) := by
  let P := (FourTeamSpace →L[ℝ] FourTeamSpace) × ℝ
  have hc {f g : P → FourTeamSpace →L[ℝ] FourTeamSpace} (hf : Continuous f) (hg : Continuous g) :
      Continuous (fun p ↦ f p ∘L g p) :=
    (ContinuousLinearMap.compL ℝ FourTeamSpace FourTeamSpace
      FourTeamSpace).isBoundedBilinearMap.continuous.comp (hf.prodMk hg)
  have hT : Continuous (fun p : P ↦ p.1) := continuous_fst
  have hKt : Continuous (fun p : P ↦ K p.2) := hK.comp continuous_snd
  exact (((((hc hT hKt).add (hc (ContinuousLinearMap.adjoint.isometry.continuous.comp hKt) hT)).sub
    (hc (hc hT continuous_const) hT)).sub
    (hc (hc (hc (hc hT continuous_const) continuous_const) hT) continuous_const)).sub
    (hc (hc (hc (hc continuous_const hT) continuous_const) continuous_const) hT)).add
    (continuous_snd.smul (hc (hc (hc (hc (hc (hc continuous_const hT) continuous_const)
      continuous_const) continuous_const) hT) continuous_const)) |>.add continuous_const |>.neg
/-- Joint continuity of `bigRiccatiRhs` in `(op, ε)`. -/
theorem continuous_bigRiccatiRhs (P : TeamGameParams) :
    Continuous (fun p : DiagSelfAdjointOp × ℝ ↦ bigRiccatiRhs P p.2 p.1) := by
  rw [continuous_induced_rng]
  let C_coup := blockOp (blockOp 0 (P.F₁ • meanGraphonOp) (P.F₂ • meanGraphonOp) 0) 0 0
    (blockOp 0 (P.F₁ • meanGraphonOp) (P.F₂ • meanGraphonOp) 0)
  have hK : Continuous (bigDriftOp P) := by
    rw [show bigDriftOp P = fun ε : ℝ ↦ bigDriftOp P 0 + ε • C_coup by
      ext ε : 1
      have hdr : driftOp P ε = driftOp P 0 + ε • blockOp 0 (P.F₁ • meanGraphonOp)
          (P.F₂ • meanGraphonOp) 0 := by
        simp only [driftOp_def, ← blockOp_add, ← blockOp_smul, mul_smul]; simp
      simp only [bigDriftOp_def, hdr, C_coup, ← blockOp_add, ← blockOp_smul, add_zero, smul_zero]]
    exact continuous_const.add (continuous_id.smul continuous_const)
  rw [show (Subtype.val ∘ fun p : DiagSelfAdjointOp × ℝ ↦ bigRiccatiRhs P p.2 p.1) =
      (fun q : (FourTeamSpace →L[ℝ] FourTeamSpace) × ℝ ↦ bigRiccatiRaw P q.2 q.1) ∘
        (fun p : DiagSelfAdjointOp × ℝ ↦ ((p.1 : FourTeamSpace →L[ℝ] FourTeamSpace), p.2)) by
      ext p : 1; exact coe_bigRiccatiRhs P p.2 p.1]
  exact (continuous_bigRiccatiRaw_aux (bigDriftOp P) hK (bigControlQuadOp P)
    bigSwapOp (bigCrossControlOp P) (bigStateCostOp P)).comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
private lemma opNorm_comp3_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (A B C : H →L[ℝ] H) : ‖A ∘L B ∘L C‖ ≤ ‖A‖ * ‖B‖ * ‖C‖ :=
  ((opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _)
    (norm_nonneg A))).trans_eq (by ring)
private lemma opNorm_comp5_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (A B C D E : H →L[ℝ] H) : ‖A ∘L B ∘L C ∘L D ∘L E‖ ≤ ‖A‖ * ‖B‖ * ‖C‖ * ‖D‖ * ‖E‖ :=
  ((opNorm_comp3_le A B _).trans (mul_le_mul_of_nonneg_left (opNorm_comp3_le C D E)
    (by positivity))).trans_eq (by ring)
private lemma norm_bigRiccatiRaw_le_aux
    (T K S J S₀ Q : FourTeamSpace →L[ℝ] FourTeamSpace) (ε r : ℝ) (hr : 0 ≤ r) (hT : ‖T‖ ≤ r) :
    ‖-(T ∘L K + K.adjoint ∘L T - T ∘L S ∘L T - T ∘L J ∘L S ∘L T ∘L J -
        J ∘L T ∘L S ∘L J ∘L T + ε • (J ∘L T ∘L J ∘L S₀ ∘L J ∘L T ∘L J) + Q)‖ ≤
      2 * r * ‖K‖ + r ^ 2 * ‖S‖ + 2 * r ^ 2 * ‖J‖ ^ 2 * ‖S‖ +
        |ε| * r ^ 2 * ‖J‖ ^ 4 * ‖S₀‖ + ‖Q‖ := by
  have h1 : ‖T ∘L K‖ ≤ r * ‖K‖ := (opNorm_comp_le T K).trans (by gcongr)
  have h2 : ‖K.adjoint ∘L T‖ ≤ r * ‖K‖ := by
    rw [← ContinuousLinearMap.adjoint.norm_map K]
    exact (opNorm_comp_le _ _).trans ((by gcongr : ‖K.adjoint‖ * ‖T‖ ≤ ‖K.adjoint‖ * r).trans_eq
      (mul_comm _ _))
  have h3 : ‖T ∘L S ∘L T‖ ≤ r ^ 2 * ‖S‖ := (opNorm_comp3_le T S T).trans
    ((by gcongr : ‖T‖ * ‖S‖ * ‖T‖ ≤ r * ‖S‖ * r).trans_eq (by ring))
  have h4 : ‖T ∘L J ∘L S ∘L T ∘L J‖ ≤ r ^ 2 * ‖J‖ ^ 2 * ‖S‖ := (opNorm_comp5_le T J S T J).trans
    ((by gcongr : ‖T‖ * ‖J‖ * ‖S‖ * ‖T‖ * ‖J‖ ≤ r * ‖J‖ * ‖S‖ * r * ‖J‖).trans_eq (by ring))
  have h5 : ‖J ∘L T ∘L S ∘L J ∘L T‖ ≤ r ^ 2 * ‖J‖ ^ 2 * ‖S‖ := (opNorm_comp5_le J T S J T).trans
    ((by gcongr : ‖J‖ * ‖T‖ * ‖S‖ * ‖J‖ * ‖T‖ ≤ ‖J‖ * r * ‖S‖ * ‖J‖ * r).trans_eq (by ring))
  have h6 : ‖ε • (J ∘L T ∘L J ∘L S₀ ∘L J ∘L T ∘L J)‖ ≤ |ε| * r ^ 2 * ‖J‖ ^ 4 * ‖S₀‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hc : ‖J ∘L T ∘L J ∘L S₀ ∘L J ∘L T ∘L J‖ ≤ ‖J‖ * ‖T‖ * ‖J ∘L S₀ ∘L J‖ * ‖T‖ * ‖J‖ := by
      simpa only [comp_assoc] using opNorm_comp5_le J T (J ∘L S₀ ∘L J) T J
    have hJ3 := opNorm_comp3_le J S₀ J
    have hi : ‖J ∘L T ∘L J ∘L S₀ ∘L J ∘L T ∘L J‖ ≤ r ^ 2 * ‖J‖ ^ 4 * ‖S₀‖ :=
      (hc.trans (by gcongr : _ ≤ ‖J‖ * r * (‖J‖ * ‖S₀‖ * ‖J‖) * r * ‖J‖)).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_left hi (abs_nonneg ε)).trans_eq (by ring)
  rw [norm_neg]
  grw [norm_add_le, norm_add_le, norm_sub_le, norm_sub_le, norm_sub_le, norm_add_le]; linarith
/-- Uniform norm bound on `bigRiccatiRhs P ε op` on a closed ball of radius `r`. -/
theorem norm_bigRiccatiRhs_le (P : TeamGameParams) (ε : ℝ) {r : ℝ} (hr : 0 ≤ r)
    {op : DiagSelfAdjointOp} (hop : ‖op‖ ≤ r) :
    ‖bigRiccatiRhs P ε op‖ ≤
      2 * r * ‖bigDriftOp P ε‖ + r ^ 2 * ‖bigControlQuadOp P‖ +
        2 * r ^ 2 * ‖bigSwapOp‖ ^ 2 * ‖bigControlQuadOp P‖ +
        |ε| * r ^ 2 * ‖bigSwapOp‖ ^ 4 * ‖bigCrossControlOp P‖ + ‖bigStateCostOp P‖ := by
  change ‖((bigRiccatiRhs P ε op : DiagSelfAdjointOp) : FourTeamSpace →L[ℝ] FourTeamSpace)‖ ≤ _
  rw [coe_bigRiccatiRhs]; exact norm_bigRiccatiRaw_le_aux _ _ _ _ _ _ ε r hr hop
private lemma opNorm_bilin_diff_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {T₁ T₂ : H →L[ℝ] H} (L C R : H →L[ℝ] H) {r : ℝ} (h₁ : ‖T₁‖ ≤ r) (h₂ : ‖T₂‖ ≤ r) :
    ‖L ∘L T₁ ∘L C ∘L T₁ ∘L R - L ∘L T₂ ∘L C ∘L T₂ ∘L R‖ ≤
      2 * r * ‖L‖ * ‖C‖ * ‖R‖ * ‖T₁ - T₂‖ := by
  rw [show L ∘L T₁ ∘L C ∘L T₁ ∘L R - L ∘L T₂ ∘L C ∘L T₂ ∘L R =
      L ∘L (T₁ - T₂) ∘L C ∘L T₁ ∘L R + L ∘L T₂ ∘L C ∘L (T₁ - T₂) ∘L R by
    simp only [sub_comp, comp_sub]; abel]
  have ha : ‖L ∘L (T₁ - T₂) ∘L C ∘L T₁ ∘L R‖ ≤ r * ‖L‖ * ‖C‖ * ‖R‖ * ‖T₁ - T₂‖ :=
    ((opNorm_comp5_le L _ C T₁ R).trans
      (by gcongr : _ ≤ ‖L‖ * ‖T₁ - T₂‖ * ‖C‖ * r * ‖R‖)).trans_eq (by ring)
  have hb : ‖L ∘L T₂ ∘L C ∘L (T₁ - T₂) ∘L R‖ ≤ r * ‖L‖ * ‖C‖ * ‖R‖ * ‖T₁ - T₂‖ :=
    ((opNorm_comp5_le L T₂ C _ R).trans
      (by gcongr : _ ≤ ‖L‖ * r * ‖C‖ * ‖T₁ - T₂‖ * ‖R‖)).trans_eq (by ring)
  exact ((norm_add_le _ _).trans (add_le_add ha hb)).trans_eq (by ring)
private lemma norm_bigRiccatiRaw_sub_le_aux
    (T₁ T₂ K S J S₀ Q : FourTeamSpace →L[ℝ] FourTeamSpace)
    (ε r : ℝ) (hr : 0 ≤ r) (h₁ : ‖T₁‖ ≤ r) (h₂ : ‖T₂‖ ≤ r) :
    ‖-(T₁ ∘L K + K.adjoint ∘L T₁ - T₁ ∘L S ∘L T₁ - T₁ ∘L J ∘L S ∘L T₁ ∘L J -
        J ∘L T₁ ∘L S ∘L J ∘L T₁ + ε • (J ∘L T₁ ∘L J ∘L S₀ ∘L J ∘L T₁ ∘L J) + Q) -
      -(T₂ ∘L K + K.adjoint ∘L T₂ - T₂ ∘L S ∘L T₂ - T₂ ∘L J ∘L S ∘L T₂ ∘L J -
        J ∘L T₂ ∘L S ∘L J ∘L T₂ + ε • (J ∘L T₂ ∘L J ∘L S₀ ∘L J ∘L T₂ ∘L J) + Q)‖ ≤
      (2 * ‖K‖ + 2 * r * ‖S‖ + 4 * r * ‖J‖ ^ 2 * ‖S‖ +
        2 * |ε| * r * ‖J‖ ^ 4 * ‖S₀‖) * ‖T₁ - T₂‖ := by
  let I : FourTeamSpace →L[ℝ] FourTeamSpace := ContinuousLinearMap.id ℝ FourTeamSpace
  have h1 : ‖T₁ ∘L K - T₂ ∘L K‖ ≤ ‖K‖ * ‖T₁ - T₂‖ := by
    rw [← sub_comp]; exact (opNorm_comp_le _ _).trans_eq (mul_comm _ _)
  have h2 : ‖K.adjoint ∘L T₁ - K.adjoint ∘L T₂‖ ≤ ‖K‖ * ‖T₁ - T₂‖ := by
    rw [← comp_sub, ← ContinuousLinearMap.adjoint.norm_map K]; exact opNorm_comp_le _ _
  have h3 : ‖T₁ ∘L S ∘L T₁ - T₂ ∘L S ∘L T₂‖ ≤ 2 * r * ‖S‖ * ‖T₁ - T₂‖ := by
    have hI := (opNorm_bilin_diff_le I S I h₁ h₂).trans (mul_le_mul_of_nonneg_right
      (by have : ‖I‖ ≤ 1 := norm_id_le; gcongr : 2 * r * ‖I‖ * ‖S‖ * ‖I‖ ≤ 2 * r * 1 * ‖S‖ * 1)
      (norm_nonneg _))
    simpa only [I, id_comp, comp_id] using hI.trans_eq (by ring)
  have h4 : ‖T₁ ∘L J ∘L S ∘L T₁ ∘L J - T₂ ∘L J ∘L S ∘L T₂ ∘L J‖ ≤
      2 * r * ‖J‖ ^ 2 * ‖S‖ * ‖T₁ - T₂‖ := by
    have h := opNorm_bilin_diff_le I (J ∘L S) J h₁ h₂
    have hJS := opNorm_comp_le J S; have hI : ‖I‖ ≤ 1 := norm_id_le
    simpa only [I, id_comp, comp_assoc] using
      (h.trans (mul_le_mul_of_nonneg_right (by gcongr : 2 * r * ‖I‖ * ‖J ∘L S‖ * ‖J‖ ≤
        2 * r * 1 * (‖J‖ * ‖S‖) * ‖J‖) (norm_nonneg _))).trans_eq (by ring)
  have h5 : ‖J ∘L T₁ ∘L S ∘L J ∘L T₁ - J ∘L T₂ ∘L S ∘L J ∘L T₂‖ ≤
      2 * r * ‖J‖ ^ 2 * ‖S‖ * ‖T₁ - T₂‖ := by
    have h := opNorm_bilin_diff_le J (S ∘L J) I h₁ h₂
    have hSJ := opNorm_comp_le S J; have hI : ‖I‖ ≤ 1 := norm_id_le
    simpa only [I, comp_id, comp_assoc] using
      (h.trans (mul_le_mul_of_nonneg_right (by gcongr : 2 * r * ‖J‖ * ‖S ∘L J‖ * ‖I‖ ≤
        2 * r * ‖J‖ * (‖S‖ * ‖J‖) * 1) (norm_nonneg _))).trans_eq (by ring)
  have h6 : ‖ε • (J ∘L T₁ ∘L J ∘L S₀ ∘L J ∘L T₁ ∘L J) -
      ε • (J ∘L T₂ ∘L J ∘L S₀ ∘L J ∘L T₂ ∘L J)‖ ≤
      2 * |ε| * r * ‖J‖ ^ 4 * ‖S₀‖ * ‖T₁ - T₂‖ := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs]
    have h := opNorm_bilin_diff_le J (J ∘L S₀ ∘L J) J h₁ h₂
    have hJ3 := opNorm_comp3_le J S₀ J
    have hcomp : ‖J ∘L T₁ ∘L J ∘L S₀ ∘L J ∘L T₁ ∘L J - J ∘L T₂ ∘L J ∘L S₀ ∘L J ∘L T₂ ∘L J‖ ≤
        2 * r * ‖J‖ ^ 4 * ‖S₀‖ * ‖T₁ - T₂‖ :=
      ((by simpa only [comp_assoc] using h :
        _ ≤ 2 * r * ‖J‖ * ‖J ∘L S₀ ∘L J‖ * ‖J‖ * ‖T₁ - T₂‖).trans
        (by gcongr : _ ≤ 2 * r * ‖J‖ * (‖J‖ * ‖S₀‖ * ‖J‖) * ‖J‖ * ‖T₁ - T₂‖)).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_left hcomp (abs_nonneg ε)).trans_eq (by ring)
  rw [show -(T₁ ∘L K + K.adjoint ∘L T₁ - T₁ ∘L S ∘L T₁ - T₁ ∘L J ∘L S ∘L T₁ ∘L J -
        J ∘L T₁ ∘L S ∘L J ∘L T₁ + ε • (J ∘L T₁ ∘L J ∘L S₀ ∘L J ∘L T₁ ∘L J) + Q) -
      -(T₂ ∘L K + K.adjoint ∘L T₂ - T₂ ∘L S ∘L T₂ - T₂ ∘L J ∘L S ∘L T₂ ∘L J -
        J ∘L T₂ ∘L S ∘L J ∘L T₂ + ε • (J ∘L T₂ ∘L J ∘L S₀ ∘L J ∘L T₂ ∘L J) + Q) =
      -((T₁ ∘L K - T₂ ∘L K) + (K.adjoint ∘L T₁ - K.adjoint ∘L T₂) -
        (T₁ ∘L S ∘L T₁ - T₂ ∘L S ∘L T₂) - (T₁ ∘L J ∘L S ∘L T₁ ∘L J - T₂ ∘L J ∘L S ∘L T₂ ∘L J) -
        (J ∘L T₁ ∘L S ∘L J ∘L T₁ - J ∘L T₂ ∘L S ∘L J ∘L T₂) +
        (ε • (J ∘L T₁ ∘L J ∘L S₀ ∘L J ∘L T₁ ∘L J) -
          ε • (J ∘L T₂ ∘L J ∘L S₀ ∘L J ∘L T₂ ∘L J))) by abel, norm_neg]
  grw [norm_add_le, norm_sub_le, norm_sub_le, norm_sub_le, norm_add_le]
  linarith
/-- Local Lipschitz bound for `bigRiccatiRhs P ε` on a closed ball of radius `r`. -/
theorem norm_bigRiccatiRhs_sub_le (P : TeamGameParams) (ε : ℝ) {r : ℝ} (hr : 0 ≤ r)
    {op₁ op₂ : DiagSelfAdjointOp} (hop₁ : ‖op₁‖ ≤ r) (hop₂ : ‖op₂‖ ≤ r) :
    ‖bigRiccatiRhs P ε op₁ - bigRiccatiRhs P ε op₂‖ ≤
      (2 * ‖bigDriftOp P ε‖ + 2 * r * ‖bigControlQuadOp P‖ +
        4 * r * ‖bigSwapOp‖ ^ 2 * ‖bigControlQuadOp P‖ +
        2 * |ε| * r * ‖bigSwapOp‖ ^ 4 * ‖bigCrossControlOp P‖) * ‖op₁ - op₂‖ := by
  change ‖((bigRiccatiRhs P ε op₁ : DiagSelfAdjointOp) : FourTeamSpace →L[ℝ] FourTeamSpace) -
      ((bigRiccatiRhs P ε op₂ : DiagSelfAdjointOp) : FourTeamSpace →L[ℝ] FourTeamSpace)‖ ≤ _
  rw [coe_bigRiccatiRhs, coe_bigRiccatiRhs]
  exact norm_bigRiccatiRaw_sub_le_aux _ _ _ _ _ _ _ ε r hr hop₁ hop₂
private lemma coupledBlock_inner_self
    {K T₁ T₂ T₃ T₄ Q Pi : JointStateSpace →L[ℝ] JointStateSpace}
    (hPi : IsSelfAdjoint Pi) (x : JointStateSpace) :
    ⟪-(Pi ∘L K + K.adjoint ∘L Pi - T₁ - T₂ - T₃ + T₄ + Q) x, x⟫_ℝ =
      -(2 * ⟪Pi (K x), x⟫_ℝ - ⟪T₁ x, x⟫_ℝ - ⟪T₂ x, x⟫_ℝ - ⟪T₃ x, x⟫_ℝ +
        ⟪T₄ x, x⟫_ℝ + ⟪Q x, x⟫_ℝ) := by
  simp only [add_apply, sub_apply, comp_apply, inner_neg_left, inner_add_left, inner_sub_left]
  rw [adjoint_inner_left, isSelfAdjoint_inner_symm hPi]; ring
/-- Quadratic-form expansion of the first coupled Riccati block when `Pi₁` is self-adjoint. -/
theorem coupledRiccatiBlock₁_inner_self (P : TeamGameParams) (ε : ℝ)
    {Pi₁ Pi₂ : JointStateSpace →L[ℝ] JointStateSpace} (h₁ : IsSelfAdjoint Pi₁)
    (x : JointStateSpace) :
    ⟪coupledRiccatiBlock₁ P ε Pi₁ Pi₂ x, x⟫_ℝ =
      -(2 * ⟪Pi₁ (driftOp P ε x), x⟫_ℝ -
        ⟪((2 / P.R₁₁) • (Pi₁ ∘L controlOp₁ P ∘L (controlOp₁ P).adjoint ∘L Pi₁)) x, x⟫_ℝ -
        ⟪((2 / P.R₂₂) • (Pi₁ ∘L controlOp₂ P ∘L (controlOp₂ P).adjoint ∘L Pi₂)) x, x⟫_ℝ -
        ⟪((2 / P.R₂₂) • (Pi₂ ∘L controlOp₂ P ∘L (controlOp₂ P).adjoint ∘L Pi₁)) x, x⟫_ℝ +
        ⟪((ε * (2 * P.R₁₂ / P.R₂₂ ^ 2)) •
          (Pi₂ ∘L controlOp₂ P ∘L (controlOp₂ P).adjoint ∘L Pi₂)) x, x⟫_ℝ +
        ⟪stateCostOp₁ P x, x⟫_ℝ) := coupledBlock_inner_self h₁ x
/-- Quadratic-form expansion of the second coupled Riccati block when `Pi₂` is self-adjoint. -/
theorem coupledRiccatiBlock₂_inner_self (P : TeamGameParams) (ε : ℝ)
    {Pi₁ Pi₂ : JointStateSpace →L[ℝ] JointStateSpace} (h₂ : IsSelfAdjoint Pi₂)
    (x : JointStateSpace) :
    ⟪coupledRiccatiBlock₂ P ε Pi₁ Pi₂ x, x⟫_ℝ =
      -(2 * ⟪Pi₂ (driftOp P ε x), x⟫_ℝ -
        ⟪((2 / P.R₂₂) • (Pi₂ ∘L controlOp₂ P ∘L (controlOp₂ P).adjoint ∘L Pi₂)) x, x⟫_ℝ -
        ⟪((2 / P.R₁₁) • (Pi₂ ∘L controlOp₁ P ∘L (controlOp₁ P).adjoint ∘L Pi₁)) x, x⟫_ℝ -
        ⟪((2 / P.R₁₁) • (Pi₁ ∘L controlOp₁ P ∘L (controlOp₁ P).adjoint ∘L Pi₂)) x, x⟫_ℝ +
        ⟪((ε * (2 * P.R₂₁ / P.R₁₁ ^ 2)) •
          (Pi₁ ∘L controlOp₁ P ∘L (controlOp₁ P).adjoint ∘L Pi₁)) x, x⟫_ℝ +
        ⟪stateCostOp₂ P x, x⟫_ℝ) := coupledBlock_inner_self h₂ x
private def innerFormCLM {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y : H) : (H →L[ℝ] H) →L[ℝ] ℝ where
  toLinearMap :=
    { toFun := fun T ↦ ⟪T x, y⟫_ℝ
      map_add' := fun _ _ ↦ by simp [inner_add_left]
      map_smul' := fun _ _ ↦ by simp [inner_smul_left] }
  cont := (continuous_id.inner continuous_const).comp (ContinuousLinearMap.apply ℝ H x).continuous
private lemma hasDerivWithinAt_block1 {f : ℝ → DiagSelfAdjointOp}
    {D : DiagSelfAdjointOp} {s : Set ℝ} {t : ℝ} (hf : HasDerivWithinAt f D s t) :
    HasDerivWithinAt (fun u ↦ (f u).block1) D.block1 s t :=
  blockEntry11L.hasFDerivAt.comp_hasDerivWithinAt
    (f := fun u ↦ (f u : FourTeamSpace →L[ℝ] FourTeamSpace)) t
    (DiagSelfAdjointSubmodule.subtypeL.hasFDerivAt.comp_hasDerivWithinAt t hf)
private lemma hasDerivWithinAt_block2 {f : ℝ → DiagSelfAdjointOp}
    {D : DiagSelfAdjointOp} {s : Set ℝ} {t : ℝ} (hf : HasDerivWithinAt f D s t) :
    HasDerivWithinAt (fun u ↦ (f u).block2) D.block2 s t :=
  blockEntry22L.hasFDerivAt.comp_hasDerivWithinAt
    (f := fun u ↦ (f u : FourTeamSpace →L[ℝ] FourTeamSpace)) t
    (DiagSelfAdjointSubmodule.subtypeL.hasFDerivAt.comp_hasDerivWithinAt t hf)
private lemma hasDerivWithinAt_diagSelfAdjointMk
    {Pi₁ Pi₁' Pi₂ Pi₂' : ℝ → JointStateSpace →L[ℝ] JointStateSpace}
    (h₁ : ∀ u, IsSelfAdjoint (Pi₁ u)) (h₂ : ∀ u, IsSelfAdjoint (Pi₂ u))
    (h₁' : ∀ u, IsSelfAdjoint (Pi₁' u)) (h₂' : ∀ u, IsSelfAdjoint (Pi₂' u))
    {s : Set ℝ} {t : ℝ}
    (hd₁ : HasDerivWithinAt Pi₁ (Pi₁' t) s t) (hd₂ : HasDerivWithinAt Pi₂ (Pi₂' t) s t) :
    HasDerivWithinAt (fun u ↦ diagSelfAdjointMk (Pi₁ u) (Pi₂ u) (h₁ u) (h₂ u))
      (diagSelfAdjointMk (Pi₁' t) (Pi₂' t) (h₁' t) (h₂' t)) s t := by
  rw [@hasDerivWithinAt_iff_tendsto_slope ℝ _ DiagSelfAdjointOp _ _]
  have h1s := hasDerivWithinAt_iff_tendsto_slope.mp hd₁
  have h2s := hasDerivWithinAt_iff_tendsto_slope.mp hd₂
  have hnorm : ∀ u : ℝ,
      ‖slope (fun w ↦ diagSelfAdjointMk (Pi₁ w) (Pi₂ w) (h₁ w) (h₂ w)) t u -
        diagSelfAdjointMk (Pi₁' t) (Pi₂' t) (h₁' t) (h₂' t)‖ =
      max ‖slope Pi₁ t u - Pi₁' t‖ ‖slope Pi₂ t u - Pi₂' t‖ := fun u ↦ by
    change ‖((slope (fun w ↦ diagSelfAdjointMk (Pi₁ w) (Pi₂ w) (h₁ w) (h₂ w)) t u -
        diagSelfAdjointMk (Pi₁' t) (Pi₂' t) (h₁' t) (h₂' t) : DiagSelfAdjointOp) :
        FourTeamSpace →L[ℝ] FourTeamSpace)‖ = _
    rw [show ((slope (fun w ↦ diagSelfAdjointMk (Pi₁ w) (Pi₂ w) (h₁ w) (h₂ w)) t u -
        diagSelfAdjointMk (Pi₁' t) (Pi₂' t) (h₁' t) (h₂' t) : DiagSelfAdjointOp) :
        FourTeamSpace →L[ℝ] FourTeamSpace) =
        blockOp (slope Pi₁ t u - Pi₁' t) 0 0 (slope Pi₂ t u - Pi₂' t) by
      simp only [slope, vsub_eq_sub, Submodule.coe_sub, Submodule.coe_smul,
        coe_diagSelfAdjointMk, ← blockOp_sub, ← blockOp_smul, smul_zero, sub_zero],
      norm_diagSelfAdjointOp_eq_max]
  rw [tendsto_iff_norm_sub_tendsto_zero] at h1s h2s ⊢; simp_rw [hnorm]; simpa using h1s.max h2s
private lemma selfAdjoint_inner_polarization {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {T : H →L[ℝ] H} (hT : IsSelfAdjoint T) (x y : H) :
    ⟪T x, y⟫_ℝ = (1 / 4 : ℝ) * (⟪T (x + y), x + y⟫_ℝ - ⟪T (x - y), x - y⟫_ℝ) := by
  have hxy := isSelfAdjoint_inner_symm hT y x
  simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
  linarith
private lemma isSelfAdjoint_derivWithin_Icc {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {F : ℝ → H →L[ℝ] H} {T : ℝ} (hT : 0 < T)
    (hFsa : ∀ u ∈ Icc 0 T, IsSelfAdjoint (F u)) {t : ℝ} (ht : t ∈ Icc 0 T)
    {D : H →L[ℝ] H} (hD : HasDerivWithinAt F D (Icc 0 T) t) : IsSelfAdjoint D := by
  rw [isSelfAdjoint_iff']; ext x; refine ext_inner_right ℝ fun y ↦ ?_
  have heqOn : EqOn (fun u ↦ ⟪F u x, y⟫_ℝ) (fun u ↦ ⟪F u y, x⟫_ℝ) (Icc 0 T) :=
    fun u hu ↦ isSelfAdjoint_inner_symm (hFsa u hu) x y
  have huniq := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) ((uniqueDiffOn_Icc hT t ht).eq
    (((innerFormCLM x y).hasFDerivAt.comp_hasDerivWithinAt t hD).congr
      heqOn.symm (heqOn.symm ht)).hasFDerivWithinAt
    ((innerFormCLM y x).hasFDerivAt.comp_hasDerivWithinAt t hD).hasFDerivWithinAt)
  simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] at huniq
  change ⟪D x, y⟫_ℝ = ⟪D y, x⟫_ℝ at huniq; rw [adjoint_inner_left, real_inner_comm, huniq]
private lemma eq_of_inner_derivWithin_Icc {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {F : ℝ → H →L[ℝ] H} {T : ℝ} (hT : 0 < T)
    {t : ℝ} (ht : t ∈ Icc 0 T) {D R : H →L[ℝ] H}
    (hDsa : IsSelfAdjoint D) (hRsa : IsSelfAdjoint R)
    (hD : HasDerivWithinAt F D (Icc 0 T) t)
    (hquad : ∀ x : H, HasDerivWithinAt (fun u ↦ ⟪F u x, x⟫_ℝ) ⟪R x, x⟫_ℝ (Icc 0 T) t) : D = R := by
  ext x; refine ext_inner_right ℝ fun y ↦ ?_
  rw [selfAdjoint_inner_polarization hDsa, selfAdjoint_inner_polarization hRsa]
  have hq (z : H) : ⟪D z, z⟫_ℝ = ⟪R z, z⟫_ℝ := by
    have heq := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) ((uniqueDiffOn_Icc hT t ht).eq
      ((innerFormCLM z z).hasFDerivAt.comp_hasDerivWithinAt t hD).hasFDerivWithinAt
      (hquad z).hasFDerivWithinAt)
    simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] at heq; exact heq
  rw [hq (x + y), hq (x - y)]
/-- Forward implication from the block Riccati equation to its coupled quadratic-form system: any
solution to `bigRiccatiRhs` in `DiagSelfAdjointOp` solves the coupled quadratic-form system on
`[0, P.T]`. -/
theorem coupledRiccatiForm_of_hasDerivWithinAt_bigRiccati (P : TeamGameParams) (ε : ℝ)
    {Pi : ℝ → DiagSelfAdjointOp}
    (hderiv : ∀ t ∈ Icc (0 : ℝ) P.T,
      HasDerivWithinAt Pi (bigRiccatiRhs P ε (Pi t)) (Icc (0 : ℝ) P.T) t)
    (hterm : Pi P.T = bigTermCostOp P) :
    (∀ t ∈ Icc (0 : ℝ) P.T, IsSelfAdjoint (Pi t).block1 ∧ IsSelfAdjoint (Pi t).block2) ∧
    (Pi P.T).block1 = termCostOp₁ P ∧ (Pi P.T).block2 = termCostOp₂ P ∧
    (∀ t ∈ Icc (0 : ℝ) P.T, ∀ x : JointStateSpace,
      HasDerivWithinAt (fun s ↦ ⟪(Pi s).block1 x, x⟫_ℝ)
        (⟪coupledRiccatiBlock₁ P ε (Pi t).block1 (Pi t).block2 x, x⟫_ℝ) (Icc (0 : ℝ) P.T) t ∧
      HasDerivWithinAt (fun s ↦ ⟪(Pi s).block2 x, x⟫_ℝ)
        (⟪coupledRiccatiBlock₂ P ε (Pi t).block1 (Pi t).block2 x, x⟫_ℝ) (Icc (0 : ℝ) P.T) t) :=
  ⟨fun t _ ↦ ⟨diagSelfAdjointOp_block1_selfAdjoint (Pi t),
    diagSelfAdjointOp_block2_selfAdjoint (Pi t)⟩,
    (congrArg DiagSelfAdjointOp.block1 hterm).trans (block1_bigTermCostOp P),
    (congrArg DiagSelfAdjointOp.block2 hterm).trans (block2_bigTermCostOp P), fun t ht x ↦
    ⟨(innerFormCLM x x).hasFDerivAt.comp_hasDerivWithinAt t
      ((hasDerivWithinAt_block1 (hderiv t ht)).congr_deriv (block1_bigRiccatiRhs P ε (Pi t))),
    (innerFormCLM x x).hasFDerivAt.comp_hasDerivWithinAt t
      ((hasDerivWithinAt_block2 (hderiv t ht)).congr_deriv (block2_bigRiccatiRhs P ε (Pi t)))⟩⟩
/-- Equivalence between the block Riccati equation in `DiagSelfAdjointOp` and the coupled
quadratic-form system for differentiable self-adjoint block curves `(Pi₁, Pi₂)` when
`0 < P.T`. -/
theorem hasDerivWithinAt_bigRiccati_iff_coupled (P : TeamGameParams) (hT : 0 < P.T) (ε : ℝ)
    {Pi₁ Pi₂ : ℝ → JointStateSpace →L[ℝ] JointStateSpace}
    (hsa₁ : ∀ t, IsSelfAdjoint (Pi₁ t)) (hsa₂ : ∀ t, IsSelfAdjoint (Pi₂ t))
    (hdiff₁ : ∀ t ∈ Icc (0 : ℝ) P.T, DifferentiableWithinAt ℝ Pi₁ (Icc (0 : ℝ) P.T) t)
    (hdiff₂ : ∀ t ∈ Icc (0 : ℝ) P.T, DifferentiableWithinAt ℝ Pi₂ (Icc (0 : ℝ) P.T) t) :
    ((∀ t ∈ Icc (0 : ℝ) P.T,
        HasDerivWithinAt (fun s ↦ diagSelfAdjointMk (Pi₁ s) (Pi₂ s) (hsa₁ s) (hsa₂ s))
          (bigRiccatiRhs P ε (diagSelfAdjointMk (Pi₁ t) (Pi₂ t) (hsa₁ t) (hsa₂ t)))
          (Icc (0 : ℝ) P.T) t) ∧
      diagSelfAdjointMk (Pi₁ P.T) (Pi₂ P.T) (hsa₁ P.T) (hsa₂ P.T) = bigTermCostOp P) ↔
    (Pi₁ P.T = termCostOp₁ P ∧ Pi₂ P.T = termCostOp₂ P ∧
      ∀ t ∈ Icc (0 : ℝ) P.T, ∀ x : JointStateSpace,
        HasDerivWithinAt (fun s ↦ ⟪Pi₁ s x, x⟫_ℝ)
          (⟪coupledRiccatiBlock₁ P ε (Pi₁ t) (Pi₂ t) x, x⟫_ℝ) (Icc (0 : ℝ) P.T) t ∧
        HasDerivWithinAt (fun s ↦ ⟪Pi₂ s x, x⟫_ℝ)
          (⟪coupledRiccatiBlock₂ P ε (Pi₁ t) (Pi₂ t) x, x⟫_ℝ) (Icc (0 : ℝ) P.T) t) := by
  refine ⟨fun ⟨hd, hterm⟩ ↦ by
    simpa only [block1_diagSelfAdjointMk, block2_diagSelfAdjointMk] using
      (coupledRiccatiForm_of_hasDerivWithinAt_bigRiccati P ε hd hterm).2,
    fun ⟨ht1, ht2, hquad⟩ ↦ ⟨fun t ht ↦ ?_, by ext1; simp [ht1, ht2]⟩⟩
  obtain ⟨F₁, hF₁⟩ := hdiff₁ t ht; obtain ⟨F₂, hF₂⟩ := hdiff₂ t ht
  have hD₁ := hF₁.hasDerivWithinAt; have hD₂ := hF₂.hasDerivWithinAt
  have hD₁_sa := isSelfAdjoint_derivWithin_Icc hT (fun _ _ ↦ hsa₁ _) ht hD₁
  have hD₂_sa := isSelfAdjoint_derivWithin_Icc hT (fun _ _ ↦ hsa₂ _) ht hD₂
  have hD₁_eq := eq_of_inner_derivWithin_Icc hT ht hD₁_sa
    (isSelfAdjoint_coupledRiccatiBlock₁ P ε (hsa₁ t) (hsa₂ t)) hD₁ fun x ↦ (hquad t ht x).1
  have hD₂_eq := eq_of_inner_derivWithin_Icc hT ht hD₂_sa
    (isSelfAdjoint_coupledRiccatiBlock₂ P ε (hsa₁ t) (hsa₂ t)) hD₂ fun x ↦ (hquad t ht x).2
  rw [show bigRiccatiRhs P ε (diagSelfAdjointMk (Pi₁ t) (Pi₂ t) (hsa₁ t) (hsa₂ t)) =
      diagSelfAdjointMk (F₁ 1) (F₂ 1) hD₁_sa hD₂_sa by
    ext1; simp [hD₁_eq, hD₂_eq, bigRiccatiRaw_blockOp]]
  exact hasDerivWithinAt_diagSelfAdjointMk hsa₁ hsa₂ (fun _ ↦ hD₁_sa) (fun _ ↦ hD₂_sa) hD₁ hD₂
end BigRiccatiOperators

/-! ### 3. Local existence and uniqueness at unit coupling `ε = 1` (Theorem 3.1) -/
section Theorem3_1
/-- Local existence and uniqueness at unit coupling `ε = 1`: with `r = 2 ‖bigTermCostOp P‖`,
`α ∈ (0, 1)`, and `τ > 0` satisfying the contraction and ball-invariance bounds, the
block-diagonal operator Riccati equation `bigRiccatiRhs` admits a unique `C¹` solution on
`[P.T - τ, P.T]` in the closed ball of radius `r` in `DiagSelfAdjointOp`. -/
theorem thm_localExistence_unitCoupling (P : TeamGameParams) {α τ : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) (hτ : 0 < τ)
    (hineq₁ :
      let r := 2 * ‖(bigTermCostOp P : FourTeamSpace →L[ℝ] FourTeamSpace)‖
      τ * (2 * r * ‖bigDriftOp P 1‖ + r ^ 2 * ‖bigControlQuadOp P‖ +
        2 * r ^ 2 * ‖bigSwapOp‖ ^ 2 * ‖bigControlQuadOp P‖ +
        r ^ 2 * ‖bigSwapOp‖ ^ 4 * ‖bigCrossControlOp P‖ + ‖bigStateCostOp P‖) ≤
        ‖(bigTermCostOp P : FourTeamSpace →L[ℝ] FourTeamSpace)‖)
    (hineq₂ :
      let r := 2 * ‖(bigTermCostOp P : FourTeamSpace →L[ℝ] FourTeamSpace)‖
      τ * (2 * ‖bigDriftOp P 1‖ + 2 * r * ‖bigControlQuadOp P‖ +
        4 * r * ‖bigSwapOp‖ ^ 2 * ‖bigControlQuadOp P‖ +
        2 * r * ‖bigSwapOp‖ ^ 4 * ‖bigCrossControlOp P‖) ≤ α) :
    let r := 2 * ‖(bigTermCostOp P : FourTeamSpace →L[ℝ] FourTeamSpace)‖
    (∃ Pi : ℝ → DiagSelfAdjointOp,
      ContDiffOn ℝ 1 Pi (Icc ((P.T : ℝ) - τ) P.T) ∧ Pi P.T = bigTermCostOp P ∧
      (∀ t ∈ Icc ((P.T : ℝ) - τ) P.T, ‖Pi t‖ ≤ r) ∧
      (∀ t ∈ Icc ((P.T : ℝ) - τ) P.T,
        HasDerivWithinAt Pi (bigRiccatiRhs P 1 (Pi t)) (Icc ((P.T : ℝ) - τ) P.T) t)) ∧
    (∀ Pi₁ Pi₂ : ℝ → DiagSelfAdjointOp,
      Pi₁ P.T = bigTermCostOp P → (∀ t ∈ Icc ((P.T : ℝ) - τ) P.T, ‖Pi₁ t‖ ≤ r) →
        (∀ t ∈ Icc ((P.T : ℝ) - τ) P.T,
          HasDerivWithinAt Pi₁ (bigRiccatiRhs P 1 (Pi₁ t)) (Icc ((P.T : ℝ) - τ) P.T) t) →
      Pi₂ P.T = bigTermCostOp P → (∀ t ∈ Icc ((P.T : ℝ) - τ) P.T, ‖Pi₂ t‖ ≤ r) →
        (∀ t ∈ Icc ((P.T : ℝ) - τ) P.T,
          HasDerivWithinAt Pi₂ (bigRiccatiRhs P 1 (Pi₂ t)) (Icc ((P.T : ℝ) - τ) P.T) t) →
      EqOn Pi₁ Pi₂ (Icc ((P.T : ℝ) - τ) P.T)) := by
  dsimp only at hineq₁ hineq₂ ⊢
  set r : ℝ := 2 * ‖(bigTermCostOp P : FourTeamSpace →L[ℝ] FourTeamSpace)‖
  let M : ℝ := 2 * r * ‖bigDriftOp P 1‖ + r ^ 2 * ‖bigControlQuadOp P‖ +
    2 * r ^ 2 * ‖bigSwapOp‖ ^ 2 * ‖bigControlQuadOp P‖ +
    r ^ 2 * ‖bigSwapOp‖ ^ 4 * ‖bigCrossControlOp P‖ + ‖bigStateCostOp P‖
  have hr : 0 ≤ r := by dsimp [r]; positivity
  exact existsUnique_terminal_ode_closedBall (M := M) hτ hr hα
    ((continuous_bigRiccatiRhs P).comp (continuous_snd.prodMk continuous_const)).continuousOn
    (by change ‖(bigTermCostOp P : FourTeamSpace →L[ℝ] FourTeamSpace)‖ + τ * M ≤ r
        dsimp [r, M] at hineq₁ ⊢; linarith)
    (fun _ _ op hop ↦ by
      rw [mem_closedBall, dist_eq_norm, sub_zero] at hop
      simpa only [abs_one, one_mul] using norm_bigRiccatiRhs_le P 1 hr hop)
    (fun _ _ op₁ hop₁ op₂ hop₂ ↦ by
      rw [mem_closedBall, dist_eq_norm, sub_zero] at hop₁ hop₂
      simpa only [abs_one, mul_one] using norm_bigRiccatiRhs_sub_le P 1 hr hop₁ hop₂)
    hineq₂
end Theorem3_1

/-! ### 4. Global existence at `ε = 0` via decoupled single-team Riccati equations -/
section SingleTeamRiccati
/-- Closed `ℝ`-submodule of self-adjoint bounded operators on a real Hilbert space `H`. -/
@[expose] def SelfAdjointOp (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] : Submodule ℝ (H →L[ℝ] H) where
  carrier := {T : H →L[ℝ] H | IsSelfAdjoint T}
  zero_mem' := IsSelfAdjoint.zero _
  add_mem' h₁ h₂ := h₁.add h₂
  smul_mem' c _ h := by rw [Set.mem_ofPred_eq, isSelfAdjoint_iff', map_smul, h.adjoint_eq]
theorem isClosed_selfAdjointOp (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] : IsClosed (SelfAdjointOp H : Set (H →L[ℝ] H)) := by
  rw [show (SelfAdjointOp H : Set (H →L[ℝ] H)) = {T : H →L[ℝ] H | T.adjoint = T} by
    ext T; change IsSelfAdjoint T ↔ T.adjoint = T; rw [isSelfAdjoint_iff']]
  exact isClosed_eq ContinuousLinearMap.adjoint.isometry.continuous continuous_id
instance instCompleteSpaceSelfAdjointOp (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] : CompleteSpace (SelfAdjointOp H) :=
  (isClosed_selfAdjointOp H).completeSpace_coe
/-- Single-team Riccati right-hand side `-(X A + A X - c X² + Q)` on `H →L[ℝ] H`. -/
def riccatiSingleRaw {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : H →L[ℝ] H) (c : ℝ) (Q X : H →L[ℝ] H) : H →L[ℝ] H :=
  -(X ∘L A + A ∘L X - c • (X ∘L X) + Q)
theorem riccatiSingleRaw_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : H →L[ℝ] H) (c : ℝ) (Q X : H →L[ℝ] H) :
    riccatiSingleRaw A c Q X = -(X ∘L A + A ∘L X - c • (X ∘L X) + Q) := by rfl
private lemma isSelfAdjoint_riccatiSingleRaw {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A Q X : H →L[ℝ] H}
    (hA : IsSelfAdjoint A) (hQ : IsSelfAdjoint Q) (hX : IsSelfAdjoint X) (c : ℝ) :
    IsSelfAdjoint (riccatiSingleRaw A c Q X) := by
  unfold riccatiSingleRaw
  have h1 : IsSelfAdjoint (X ∘L A + A ∘L X) := by
    rw [isSelfAdjoint_iff', map_add, adjoint_comp, adjoint_comp, hA.adjoint_eq, hX.adjoint_eq,
      add_comm]
  exact ((h1.sub (isSelfAdjoint_smul_real c
    (by rw [isSelfAdjoint_iff', adjoint_comp, hX.adjoint_eq]))).add hQ).neg
/-- Single-team Riccati right-hand side restricted to `SelfAdjointOp H`. -/
def riccatiSingleRhs {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (A : H →L[ℝ] H) (hA : IsSelfAdjoint A) (c : ℝ)
    (Q : H →L[ℝ] H) (hQ : IsSelfAdjoint Q) (X : SelfAdjointOp H) : SelfAdjointOp H :=
  ⟨riccatiSingleRaw A c Q X, isSelfAdjoint_riccatiSingleRaw hA hQ X.2 c⟩
@[grind =]
theorem riccatiSingleRhs_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (A : H →L[ℝ] H) (hA : IsSelfAdjoint A) (c : ℝ)
    (Q : H →L[ℝ] H) (hQ : IsSelfAdjoint Q) (X : SelfAdjointOp H) :
    (riccatiSingleRhs A hA c Q hQ X : H →L[ℝ] H) = riccatiSingleRaw A c Q X := by rfl
private lemma continuous_riccatiSingleRhs {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (A : H →L[ℝ] H) (hA : IsSelfAdjoint A) (c : ℝ)
    (Q : H →L[ℝ] H) (hQ : IsSelfAdjoint Q) : Continuous (riccatiSingleRhs A hA c Q hQ) := by
  rw [continuous_induced_rng]
  have hcomp : Continuous (fun q : (H →L[ℝ] H) × (H →L[ℝ] H) ↦ q.1 ∘L q.2) :=
    (ContinuousLinearMap.compL ℝ H H H).isBoundedBilinearMap.continuous
  have hcoe : Continuous (fun X : SelfAdjointOp H ↦ (X : H →L[ℝ] H)) := continuous_subtype_val
  rw [show (Subtype.val ∘ riccatiSingleRhs A hA c Q hQ : SelfAdjointOp H → (H →L[ℝ] H)) =
      fun X : SelfAdjointOp H ↦ -((X : H →L[ℝ] H) ∘L A + A ∘L (X : H →L[ℝ] H) -
        c • ((X : H →L[ℝ] H) ∘L (X : H →L[ℝ] H)) + Q) by ext X : 1; rfl]
  exact (((hcomp.comp (hcoe.prodMk continuous_const)).add
    (hcomp.comp (continuous_const.prodMk hcoe))).sub
    ((continuous_const : Continuous (fun _ : SelfAdjointOp H ↦ c)).smul
      (hcomp.comp (hcoe.prodMk hcoe)))).add continuous_const |>.neg

private lemma norm_riccatiSingleRhs_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (A : H →L[ℝ] H) (hA : IsSelfAdjoint A) {c : ℝ}
    (hc : 0 ≤ c) (Q : H →L[ℝ] H) (hQ : IsSelfAdjoint Q) {R : ℝ}
    {X : SelfAdjointOp H} (hX : ‖X‖ ≤ R) :
    ‖riccatiSingleRhs A hA c Q hQ X‖ ≤ 2 * ‖A‖ * R + c * R ^ 2 + ‖Q‖ := by
  change ‖riccatiSingleRaw A c Q (X : H →L[ℝ] H)‖ ≤ _; unfold riccatiSingleRaw
  set T := (X : H →L[ℝ] H); have hT : ‖T‖ ≤ R := hX; have hR : 0 ≤ R := (norm_nonneg T).trans hT
  have h1 : ‖T ∘L A‖ ≤ ‖A‖ * R :=
    (opNorm_comp_le T A).trans ((by gcongr : ‖T‖ * ‖A‖ ≤ R * ‖A‖).trans_eq (mul_comm _ _))
  have h2 : ‖A ∘L T‖ ≤ ‖A‖ * R := (opNorm_comp_le A T).trans (by gcongr)
  have h3 : ‖c • (T ∘L T)‖ ≤ c * R ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hc]
    exact (mul_le_mul_of_nonneg_left
      ((opNorm_comp_le T T).trans (by gcongr : ‖T‖ * ‖T‖ ≤ R * R)) hc).trans_eq (by ring)
  rw [norm_neg]; grw [norm_add_le, norm_sub_le, norm_add_le]; linarith

private lemma norm_riccatiSingleRhs_sub_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (A : H →L[ℝ] H) (hA : IsSelfAdjoint A) {c : ℝ}
    (hc : 0 ≤ c) (Q : H →L[ℝ] H) (hQ : IsSelfAdjoint Q) {R : ℝ}
    {X₁ X₂ : SelfAdjointOp H} (hX₁ : ‖X₁‖ ≤ R) (hX₂ : ‖X₂‖ ≤ R) :
    ‖riccatiSingleRhs A hA c Q hQ X₁ - riccatiSingleRhs A hA c Q hQ X₂‖ ≤
      (2 * ‖A‖ + 2 * c * R) * ‖X₁ - X₂‖ := by
  change ‖riccatiSingleRaw A c Q (X₁ : H →L[ℝ] H) - riccatiSingleRaw A c Q (X₂ : H →L[ℝ] H)‖ ≤ _
  unfold riccatiSingleRaw; set T₁ := (X₁ : H →L[ℝ] H); set T₂ := (X₂ : H →L[ℝ] H)
  have hT₁ : ‖T₁‖ ≤ R := hX₁; have hT₂ : ‖T₂‖ ≤ R := hX₂
  have h1 : ‖T₁ ∘L A - T₂ ∘L A‖ ≤ ‖A‖ * ‖T₁ - T₂‖ := by
    rw [← sub_comp]; exact (opNorm_comp_le _ _).trans_eq (mul_comm _ _)
  have h2 : ‖A ∘L T₁ - A ∘L T₂‖ ≤ ‖A‖ * ‖T₁ - T₂‖ := by rw [← comp_sub]; exact opNorm_comp_le _ _
  have h3 : ‖c • (T₁ ∘L T₁) - c • (T₂ ∘L T₂)‖ ≤ 2 * c * R * ‖T₁ - T₂‖ := by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hc, show T₁ ∘L T₁ - T₂ ∘L T₂ =
      (T₁ - T₂) ∘L T₁ + T₂ ∘L (T₁ - T₂) by simp only [sub_comp, comp_sub]; abel]
    have hsq1 : ‖(T₁ - T₂) ∘L T₁‖ ≤ R * ‖T₁ - T₂‖ :=
      (opNorm_comp_le _ _).trans
        ((mul_le_mul_of_nonneg_left hT₁ (norm_nonneg _)).trans_eq (mul_comm _ _))
    have hsq2 : ‖T₂ ∘L (T₁ - T₂)‖ ≤ R * ‖T₁ - T₂‖ := (opNorm_comp_le _ _).trans (by gcongr)
    exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hsq1 hsq2)) hc).trans_eq
      (by ring)
  rw [show -(T₁ ∘L A + A ∘L T₁ - c • (T₁ ∘L T₁) + Q) - -(T₂ ∘L A + A ∘L T₂ - c • (T₂ ∘L T₂) + Q) =
      -((T₁ ∘L A - T₂ ∘L A) + (A ∘L T₁ - A ∘L T₂) - (c • (T₁ ∘L T₁) - c • (T₂ ∘L T₂))) by abel,
    norm_neg]
  grw [norm_sub_le, norm_add_le]
  change _ ≤ (2 * ‖A‖ + 2 * c * R) * ‖T₁ - T₂‖; linarith

private lemma hasDerivWithinAt_selfAdjoint_quadForm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {Y Y' : ℝ → H →L[ℝ] H} {z z' : ℝ → H}
    {s : Set ℝ} {t : ℝ} (hYsa : IsSelfAdjoint (Y t))
    (hY : HasDerivWithinAt Y (Y' t) s t) (hz : HasDerivWithinAt z (z' t) s t) :
    HasDerivWithinAt (fun u ↦ ⟪Y u (z u), z u⟫_ℝ)
      (⟪Y' t (z t), z t⟫_ℝ + 2 * ⟪Y t (z' t), z t⟫_ℝ) s t := by
  have hinner := HasDerivWithinAt.inner ℝ (hY.clm_apply hz) hz
  rwa [show ⟪Y t (z t), z' t⟫_ℝ + ⟪Y' t (z t) + Y t (z' t), z t⟫_ℝ =
      ⟪Y' t (z t), z t⟫_ℝ + 2 * ⟪Y t (z' t), z t⟫_ℝ by
    rw [inner_add_left, isSelfAdjoint_inner_symm hYsa]; ring] at hinner

private lemma norm_exp_le_real_exp {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace H] (B : H →L[ℝ] H) : ‖NormedSpace.exp B‖ ≤ Real.exp ‖B‖ := by
  have hpow : ∀ n : ℕ, ‖B ^ n‖ ≤ ‖B‖ ^ n := fun n ↦ by
    induction n with
    | zero => rw [pow_zero]; exact norm_id_le
    | succ k ih => rw [pow_succ', pow_succ']; exact (opNorm_comp_le B (B ^ k)).trans (by gcongr)
  refine le_of_tendsto_of_tendsto (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) B).norm
    (by rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp ‖B‖)
    (Eventually.of_forall fun s ↦ (norm_sum_le s _).trans (Finset.sum_le_sum fun n _ ↦ ?_))
  have hnn : (0 : ℝ) ≤ (n.factorial : ℝ) := Nat.cast_nonneg n.factorial
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hnn), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (hpow n) (inv_nonneg.mpr hnn)

private lemma hasDerivAt_dysonSeriesLeft_shift {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [CompleteSpace H] {B : ℝ → H →L[ℝ] H} (hB : Continuous B) (t : ℝ) (x : H)
    (s : ℝ) : HasDerivAt (fun u ↦ TauCeti.dysonSeriesLeft B (u - t) x)
      (B (s - t) (TauCeti.dysonSeriesLeft B (s - t) x)) s := by
  simpa only [Function.comp_def, id_eq, one_smul] using
    (TauCeti.hasDerivAt_dysonSeriesLeft_apply hB x (s - t)).scomp s ((hasDerivAt_id s).sub_const t)

private lemma hasDerivWithinAt_riccatiSingle_quad {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A Q : H →L[ℝ] H}
    (hA : IsSelfAdjoint A) (hQ : IsSelfAdjoint Q) {c a T t : ℝ} (ht : t ∈ Icc a T)
    {X : ℝ → SelfAdjointOp H}
    (hX_deriv : ∀ u ∈ Icc a T,
      HasDerivWithinAt X (riccatiSingleRhs A hA c Q hQ (X u)) (Icc a T) u)
    {B : ℝ → H →L[ℝ] H} (hB : Continuous B) (x : H) {s : ℝ} (hs : s ∈ Icc t T) :
    HasDerivWithinAt
      (fun u ↦ ⟪(X u : H →L[ℝ] H) (TauCeti.dysonSeriesLeft B (u - t) x),
        TauCeti.dysonSeriesLeft B (u - t) x⟫_ℝ)
      (c * ‖(X s : H →L[ℝ] H) (TauCeti.dysonSeriesLeft B (s - t) x)‖ ^ 2 -
        ⟪Q (TauCeti.dysonSeriesLeft B (s - t) x), TauCeti.dysonSeriesLeft B (s - t) x⟫_ℝ +
        2 * ⟪(X s : H →L[ℝ] H) ((B (s - t) - A) (TauCeti.dysonSeriesLeft B (s - t) x)),
          TauCeti.dysonSeriesLeft B (s - t) x⟫_ℝ) (Icc t T) s := by
  let z : ℝ → H := fun u ↦ TauCeti.dysonSeriesLeft B (u - t) x
  have hsub : Icc t T ⊆ Icc a T := Icc_subset_Icc_left ht.1
  have hraw := hasDerivWithinAt_selfAdjoint_quadForm (Y := fun u ↦ (X u : H →L[ℝ] H))
    (Y' := fun u ↦ riccatiSingleRaw A c Q (X u)) (z := z) (z' := fun u ↦ B (u - t) (z u))
    (X s).2 ((SelfAdjointOp H).subtypeL.hasFDerivAt.comp_hasDerivWithinAt s
      ((hX_deriv s (hsub hs)).mono hsub))
    (hasDerivAt_dysonSeriesLeft_shift hB t x s).hasDerivWithinAt
  have hsymA : ⟪A ((X s : H →L[ℝ] H) (z s)), z s⟫_ℝ = ⟪(X s : H →L[ℝ] H) (A (z s)), z s⟫_ℝ := by
    rw [isSelfAdjoint_inner_symm hA ((X s : H →L[ℝ] H) (z s)) (z s),
      real_inner_comm ((X s : H →L[ℝ] H) (z s)) (A (z s)),
      isSelfAdjoint_inner_symm (X s).2 (z s) (A (z s)),
      real_inner_comm (z s) ((X s : H →L[ℝ] H) (A (z s)))]
  rwa [show ⟪riccatiSingleRaw A c Q (X s) (z s), z s⟫_ℝ +
      2 * ⟪(X s : H →L[ℝ] H) (B (s - t) (z s)), z s⟫_ℝ =
      c * ‖(X s : H →L[ℝ] H) (z s)‖ ^ 2 - ⟪Q (z s), z s⟫_ℝ +
        2 * ⟪(X s : H →L[ℝ] H) ((B (s - t) - A) (z s)), z s⟫_ℝ by
    unfold riccatiSingleRaw; simp only [neg_apply, add_apply, sub_apply, smul_apply,
      ContinuousLinearMap.comp_apply, map_sub, inner_neg_left, inner_add_left, inner_sub_left,
      inner_smul_left, conj_trivial]; rw [hsymA, inner_self_sq_of_isSelfAdjoint (X s).2]; ring]
    at hraw

/-- Uniform a priori lower bound `0 ≤ ⟪X(t) x, x⟫_ℝ` for any self-adjoint Riccati solution on
`[a, T]` with `0 ≤ c`, `0 ≤ Q`, `0 ≤ G`, proved via `TauCeti.dysonSeriesLeft`. -/
private lemma riccatiSingle_inner_nonneg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A Q G : H →L[ℝ] H}
    (hA : IsSelfAdjoint A) (hQ : IsSelfAdjoint Q) {c a T : ℝ} (haT : a ≤ T)
    (hQ_nn : ∀ x : H, 0 ≤ ⟪Q x, x⟫_ℝ) (hG_nn : ∀ x : H, 0 ≤ ⟪G x, x⟫_ℝ)
    {X : ℝ → SelfAdjointOp H}
    (hX_deriv : ∀ t ∈ Icc a T,
      HasDerivWithinAt X (riccatiSingleRhs A hA c Q hQ (X t)) (Icc a T) t)
    (hX_T : (X T : H →L[ℝ] H) = G) {t : ℝ} (ht : t ∈ Icc a T) (x : H) :
    0 ≤ ⟪(X t : H →L[ℝ] H) x, x⟫_ℝ := by
  have hX_cont : ContinuousOn (fun u ↦ (X u : H →L[ℝ] H)) (Icc a T) :=
    continuous_subtype_val.comp_continuousOn fun u hu ↦ (hX_deriv u hu).continuousWithinAt
  let φ_idx : ℝ → ℝ := fun r ↦ max a (min T (t + r))
  have hX_comp : Continuous (fun r ↦ (X (φ_idx r) : H →L[ℝ] H)) := hX_cont.comp_continuous
    (continuous_const.max (continuous_const.min (continuous_const.add continuous_id)))
    fun r ↦ ⟨le_max_left _ _, max_le haT (min_le_left _ _)⟩
  let A_cl : ℝ → H →L[ℝ] H := fun r ↦ A - (c / 2) • (X (φ_idx r) : H →L[ℝ] H)
  have hAcl_cont : Continuous A_cl :=
    continuous_const.sub ((continuous_const : Continuous fun _ : ℝ ↦ c / 2).smul hX_comp)
  let z : ℝ → H := fun s ↦ TauCeti.dysonSeriesLeft A_cl (s - t) x
  let φ : ℝ → ℝ := fun s ↦ ⟪(X s : H →L[ℝ] H) (z s), z s⟫_ℝ
  have hsub : Icc t T ⊆ Icc a T := Icc_subset_Icc_left ht.1
  have hφ_deriv : ∀ s ∈ Icc t T, HasDerivWithinAt φ (-⟪Q (z s), z s⟫_ℝ) (Icc t T) s := fun s hs ↦ by
    have hq := hasDerivWithinAt_riccatiSingle_quad hA hQ ht hX_deriv hAcl_cont x hs
    have hAcl_s : A_cl (s - t) - A = -((c / 2) • (X s : H →L[ℝ] H)) := by
      dsimp [A_cl, φ_idx]
      rw [add_sub_cancel, min_eq_right (hsub hs).2, max_eq_right (hsub hs).1]; abel
    rwa [show c * ‖(X s : H →L[ℝ] H) (z s)‖ ^ 2 - ⟪Q (z s), z s⟫_ℝ +
        2 * ⟪(X s : H →L[ℝ] H) ((A_cl (s - t) - A) (z s)), z s⟫_ℝ = -⟪Q (z s), z s⟫_ℝ by
      rw [hAcl_s]; simp only [neg_apply, smul_apply, map_neg, map_smul, inner_neg_left,
        inner_smul_left, conj_trivial]; rw [inner_self_sq_of_isSelfAdjoint (X s).2]; ring] at hq
  have hφ_anti : AntitoneOn φ (Icc t T) := antitoneOn_of_deriv_nonpos (convex_Icc t T)
    (fun s hs ↦ (hφ_deriv s hs).continuousWithinAt)
    (fun s hs ↦ ((hφ_deriv s (interior_subset hs)).mono interior_subset).differentiableWithinAt)
    (fun s hs ↦ by
      rw [interior_Icc] at hs; rw [((hφ_deriv s (Ioo_subset_Icc_self hs)).hasDerivAt
        (mem_nhds_iff.mpr ⟨Ioo t T, Ioo_subset_Icc_self, isOpen_Ioo, hs⟩)).deriv]
      linarith [hQ_nn (z s)])
  have hT_le_t : φ T ≤ φ t := hφ_anti ⟨le_rfl, ht.2⟩ ⟨ht.2, le_rfl⟩ ht.2
  have hφ_t : φ t = ⟪(X t : H →L[ℝ] H) x, x⟫_ℝ := by
    dsimp [φ, z]; rw [sub_self, TauCeti.dysonSeriesLeft_zero, one_apply_eq_self]
  have hφ_T : 0 ≤ φ T := by dsimp [φ]; rw [hX_T]; exact hG_nn (z T)
  linarith

/-- Uniform a priori upper bound `⟪X(t) x, x⟫_ℝ ≤ ((‖G‖ + T * ‖Q‖) * exp(2 * T * ‖A‖) + 1) * ‖x‖²`
on `[a, T]` (`0 ≤ a ≤ T`) via comparison with the linear Lyapunov semigroup `NormedSpace.exp`. -/
private lemma riccatiSingle_inner_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A Q G : H →L[ℝ] H}
    (hA : IsSelfAdjoint A) (hQ : IsSelfAdjoint Q) {c a T : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a)
    {X : ℝ → SelfAdjointOp H}
    (hX_deriv : ∀ t ∈ Icc a T, HasDerivWithinAt X (riccatiSingleRhs A hA c Q hQ (X t)) (Icc a T) t)
    (hX_T : (X T : H →L[ℝ] H) = G) {t : ℝ} (ht : t ∈ Icc a T) (x : H) :
    ⟪(X t : H →L[ℝ] H) x, x⟫_ℝ ≤ ((‖G‖ + T * ‖Q‖) * Real.exp (2 * T * ‖A‖) + 1) * ‖x‖ ^ 2 := by
  let w : ℝ → H := fun s ↦ TauCeti.dysonSeriesLeft (fun _ : ℝ ↦ A) (s - t) x
  have hw_norm : ∀ s ∈ Icc t T, ‖w s‖ ≤ Real.exp (T * ‖A‖) * ‖x‖ := fun s hs ↦ by
    rw [show w s = NormedSpace.exp ((s - t) • A) x by dsimp [w]; rw [TauCeti.dysonSeriesLeft_const]]
    have hexp_le : ‖NormedSpace.exp ((s - t) • A)‖ ≤ Real.exp (T * ‖A‖) :=
      ((norm_exp_le_real_exp _).trans_eq (by rw [norm_smul, Real.norm_of_nonneg
        (sub_nonneg.mpr hs.1)])).trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (by linarith [ht.1, hs.2]) (norm_nonneg A)))
    exact (le_opNorm _ x).trans (mul_le_mul_of_nonneg_right hexp_le (norm_nonneg x))
  let ψ : ℝ → ℝ := fun s ↦ ⟪(X s : H →L[ℝ] H) (w s), w s⟫_ℝ
  have hsub : Icc t T ⊆ Icc a T := Icc_subset_Icc_left ht.1
  have hψ_deriv : ∀ s ∈ Icc t T,
      HasDerivWithinAt ψ (c * ‖(X s : H →L[ℝ] H) (w s)‖ ^ 2 - ⟪Q (w s), w s⟫_ℝ) (Icc t T) s :=
    fun s hs ↦ by
      have hq := hasDerivWithinAt_riccatiSingle_quad hA hQ ht hX_deriv
        (continuous_const : Continuous fun _ : ℝ ↦ A) x hs
      simpa only [sub_self, _root_.zero_apply, zero_mul, add_zero, map_zero, inner_zero_left,
        mul_zero] using hq
  have hw_cont : Continuous w := ((ContinuousLinearMap.apply ℝ H x).continuous.comp
    (TauCeti.continuous_dysonSeriesLeft continuous_const)).comp (continuous_id.sub continuous_const)
  have hQ_cont : ContinuousOn (fun s ↦ ⟪Q (w s), w s⟫_ℝ) (Icc t T) :=
    ((continuous_const.clm_apply hw_cont).inner hw_cont).continuousOn
  have hψ'_cont : ContinuousOn
      (fun s ↦ c * ‖(X s : H →L[ℝ] H) (w s)‖ ^ 2 - ⟪Q (w s), w s⟫_ℝ) (Icc t T) :=
    (continuousOn_const.mul (((continuous_subtype_val.comp_continuousOn fun u hu ↦
      ((hX_deriv u (hsub hu)).mono hsub).continuousWithinAt).clm_apply
      hw_cont.continuousOn).norm.pow 2)).sub hQ_cont
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.2
    (fun s hs ↦ (hψ_deriv s hs).continuousWithinAt)
    (fun s hs ↦ (hψ_deriv s ⟨hs.1.le, hs.2.le⟩).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
    (hψ'_cont.intervalIntegrable_of_Icc ht.2)
  have hint_ge : -(∫ s in t..T, ⟪Q (w s), w s⟫_ℝ) ≤
      ∫ s in t..T, (c * ‖(X s : H →L[ℝ] H) (w s)‖ ^ 2 - ⟪Q (w s), w s⟫_ℝ) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_mono_on ht.2 (hQ_cont.neg.intervalIntegrable_of_Icc ht.2)
      (hψ'_cont.intervalIntegrable_of_Icc ht.2) fun s _ ↦ by
        have hsq : 0 ≤ c * ‖(X s : H →L[ℝ] H) (w s)‖ ^ 2 := by positivity
        linarith
  have hquad_le : ∀ {S : H →L[ℝ] H} {s : ℝ}, s ∈ Icc t T →
      ⟪S (w s), w s⟫_ℝ ≤ ‖S‖ * Real.exp (2 * T * ‖A‖) * ‖x‖ ^ 2 := fun {S s} hs ↦ by
    have hws := hw_norm s hs
    calc _ ≤ ‖S (w s)‖ * ‖w s‖ := real_inner_le_norm _ _
      _ ≤ (‖S‖ * ‖w s‖) * ‖w s‖ := mul_le_mul_of_nonneg_right (le_opNorm S _) (norm_nonneg _)
      _ ≤ ‖S‖ * (Real.exp (T * ‖A‖) * ‖x‖) ^ 2 := by
          rw [mul_assoc, ← sq]; exact mul_le_mul_of_nonneg_left (by gcongr) (norm_nonneg S)
      _ = ‖S‖ * Real.exp (2 * T * ‖A‖) * ‖x‖ ^ 2 := by rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
  have hψ_t : ψ t = ⟪(X t : H →L[ℝ] H) x, x⟫_ℝ := by
    dsimp [ψ, w]; rw [sub_self, TauCeti.dysonSeriesLeft_zero, one_apply_eq_self]
  have hψ_T : ψ T ≤ ‖G‖ * Real.exp (2 * T * ‖A‖) * ‖x‖ ^ 2 := by
    dsimp [ψ]; rw [hX_T]; exact hquad_le ⟨ht.2, le_rfl⟩
  have hint_Q : ∫ s in t..T, ⟪Q (w s), w s⟫_ℝ ≤ T * ‖Q‖ * Real.exp (2 * T * ‖A‖) * ‖x‖ ^ 2 := by
    let Cq : ℝ := ‖Q‖ * Real.exp (2 * T * ‖A‖) * ‖x‖ ^ 2
    have h1 : ∫ s in t..T, ⟪Q (w s), w s⟫_ℝ ≤ ∫ _ in t..T, Cq :=
      intervalIntegral.integral_mono_on ht.2 (hQ_cont.intervalIntegrable_of_Icc ht.2)
        (intervalIntegrable_const (μ := volume) (a := t) (b := T) (c := Cq))
        fun _ hs ↦ hquad_le (S := Q) hs
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    exact h1.trans ((mul_le_mul_of_nonneg_right (by linarith [ha, ht.1] : T - t ≤ T)
      (by positivity)).trans_eq (by dsimp [Cq]; ring))
  have hlin : ⟪(X t : H →L[ℝ] H) x, x⟫_ℝ ≤ ψ T + ∫ s in t..T, ⟪Q (w s), w s⟫_ℝ := by linarith
  exact hlin.trans (by nlinarith [sq_nonneg ‖x‖])

private lemma opNorm_le_of_selfAdjoint_inner_bounds {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {S : H →L[ℝ] H} (hS : IsSelfAdjoint S)
    {M : ℝ} (hM : 0 ≤ M) (hnn : ∀ x : H, 0 ≤ ⟪S x, x⟫_ℝ)
    (hub : ∀ x : H, ⟪S x, x⟫_ℝ ≤ M * ‖x‖ ^ 2) : ‖S‖ ≤ M := by
  refine opNorm_le_bound _ hM fun x ↦ ?_
  by_cases hSx : S x = 0
  · rw [hSx, norm_zero]; exact mul_nonneg hM (norm_nonneg x)
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr fun hx ↦ hSx (by rw [hx, map_zero])
    have hSx_pos : 0 < ‖S x‖ := norm_pos_iff.mpr hSx
    let y : H := (‖x‖ / ‖S x‖) • S x
    have hy_norm : ‖y‖ = ‖x‖ := by
      dsimp [y]; rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hSx_pos.ne']
    have hpar : ‖x + y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
      have hp := parallelogram_law_with_norm ℝ x y; nlinarith [sq_nonneg ‖x - y‖]
    have hpol : ⟪S x, y⟫_ℝ ≤ M * ‖x‖ ^ 2 := by
      have hp := selfAdjoint_inner_polarization hS x y; have h1 := hnn (x - y)
      have h2 := (hub (x + y)).trans (mul_le_mul_of_nonneg_left hpar hM)
      rw [hy_norm] at h2; linarith
    have hinner_y : ⟪S x, y⟫_ℝ = ‖x‖ * ‖S x‖ := by
      dsimp [y]; rw [inner_smul_right, real_inner_self_eq_norm_sq, div_mul_eq_mul_div,
        mul_div_assoc, sq, mul_div_cancel_right₀ _ hSx_pos.ne']
    rw [hinner_y] at hpol; nlinarith

private lemma riccatiSingle_backward_step {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (A : H →L[ℝ] H) (hA : IsSelfAdjoint A)
    {c T a_n a_next M_up : ℝ} (hc : 0 ≤ c) (hM_up : 0 < M_up)
    (Q : H →L[ℝ] H) (hQ : IsSelfAdjoint Q) (G : H →L[ℝ] H)
    (hQ_nn : ∀ x : H, 0 ≤ ⟪Q x, x⟫_ℝ) (hG_nn : ∀ x : H, 0 ≤ ⟪G x, x⟫_ℝ)
    (hM_eq : M_up = (‖G‖ + T * ‖Q‖) * Real.exp (2 * T * ‖A‖) + 1)
    {Xn : ℝ → SelfAdjointOp H} (hXn_T : (Xn T : H →L[ℝ] H) = G)
    (hXn_deriv : ∀ t ∈ Icc a_n T,
      HasDerivWithinAt Xn (riccatiSingleRhs A hA c Q hQ (Xn t)) (Icc a_n T) t)
    (hXn_an : ‖Xn a_n‖ ≤ M_up) (ha_n_le_T : a_n ≤ T) (ha_next_nn : 0 ≤ a_next)
    (ha_next_le_T : a_next ≤ T)
    (ha_step_le : a_n - (1 / ((2 * ‖A‖ * (M_up + 1) + c * (M_up + 1) ^ 2 + ‖Q‖) +
      2 * (2 * ‖A‖ + 2 * c * (M_up + 1)) + 2)) ≤ a_next) :
    ∃ X' : ℝ → SelfAdjointOp H, ContDiffOn ℝ 1 X' (Icc a_next T) ∧ (X' T : H →L[ℝ] H) = G ∧
      (∀ t ∈ Icc a_next T,
        HasDerivWithinAt X' (riccatiSingleRhs A hA c Q hQ (X' t)) (Icc a_next T) t) ∧
      (∀ t ∈ Icc a_next T, ‖X' t‖ ≤ M_up) := by
  let R : ℝ := M_up + 1; have hR_pos : 0 < R := by linarith
  let M_step : ℝ := 2 * ‖A‖ * R + c * R ^ 2 + ‖Q‖
  let L_step : ℝ := 2 * ‖A‖ + 2 * c * R; let K_step : ℝ := M_step + 2 * L_step + 2
  have hK_pos : 0 < K_step := by dsimp [K_step, M_step, L_step]; positivity
  let τ : ℝ := 1 / K_step; have hτ_pos : 0 < τ := one_div_pos.mpr hK_pos
  have hτM : τ * M_step ≤ 1 := by
    rw [show τ * M_step = M_step / K_step by dsimp [τ]; ring, div_le_one hK_pos]
    have : 0 ≤ L_step := by dsimp [L_step]; positivity
    dsimp [K_step]; linarith
  have hτL : τ * L_step ≤ 1 / 2 := by
    rw [show τ * L_step = L_step / K_step by dsimp [τ]; ring, div_le_div_iff₀ hK_pos zero_lt_two]
    have : 0 ≤ M_step := by dsimp [M_step]; positivity
    dsimp [K_step]; linarith
  obtain ⟨⟨Xstep, _, hstep_an, _, hstep_deriv⟩, _⟩ :=
    existsUnique_terminal_ode_closedBall (T := a_n) (τ := τ) (r := R) (M := M_step) (L := L_step)
      (y_T := Xn a_n) (g := fun _ X ↦ riccatiSingleRhs A hA c Q hQ X)
      hτ_pos hR_pos.le ⟨by norm_num, by norm_num⟩
      ((continuous_riccatiSingleRhs A hA c Q hQ).comp continuous_snd).continuousOn
      (by change ‖Xn a_n‖ + τ * M_step ≤ M_up + 1; linarith [hτM, hXn_an])
      (fun _ _ X opX ↦ by
        rw [mem_closedBall, dist_eq_norm, sub_zero] at opX
        exact norm_riccatiSingleRhs_le A hA hc Q hQ opX)
      (fun _ _ X₁ op₁ X₂ op₂ ↦ by
        rw [mem_closedBall, dist_eq_norm, sub_zero] at op₁ op₂
        exact norm_riccatiSingleRhs_sub_le A hA hc Q hQ op₁ op₂) hτL
  let Xcomb : ℝ → SelfAdjointOp H := fun t ↦ if t ≤ a_n then Xstep t else Xn t
  have hL : EqOn Xcomb Xstep (Icc (a_n - τ) a_n) := fun t ht ↦
    ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ht.2)
  have hR : EqOn Xcomb Xn (Icc a_n T) := fun t ht ↦ by
    dsimp [Xcomb]; rcases lt_or_eq_of_le ht.1 with hlt | rfl
    · exact ite_eq_right_iff.mpr fun hle ↦ False.elim ((not_le.mpr hlt) hle)
    · rw [ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot le_rfl), hstep_an]
  have hdL : ∀ t ∈ Icc (a_n - τ) a_n,
      HasDerivWithinAt Xcomb (riccatiSingleRhs A hA c Q hQ (Xcomb t)) (Icc (a_n - τ) a_n) t :=
    fun t ht ↦ by
      have hd := (hstep_deriv t ht).congr hL (hL (x := t) ht); rwa [← hL (x := t) ht] at hd
  have hdR : ∀ t ∈ Icc a_n T,
      HasDerivWithinAt Xcomb (riccatiSingleRhs A hA c Q hQ (Xcomb t)) (Icc a_n T) t :=
    fun t ht ↦ by
      have hd := (hXn_deriv t ht).congr hR (hR (x := t) ht); rwa [← hR (x := t) ht] at hd
  have hXcomb_deriv : ∀ t ∈ Icc a_next T,
      HasDerivWithinAt Xcomb (riccatiSingleRhs A hA c Q hQ (Xcomb t)) (Icc a_next T) t :=
    fun t ht ↦ (by
      rcases lt_trichotomy t a_n with hlt | rfl | hgt
      · exact (hdL t ⟨(Icc_subset_Icc_left ha_step_le ht).1, hlt.le⟩).mono_of_mem_nhdsWithin
          (mem_nhdsWithin.mpr ⟨Iio a_n, isOpen_Iio, hlt, fun _ ⟨hu1, hu2⟩ ↦ ⟨hu2.1, hu1.le⟩⟩)
      · rw [← Icc_union_Icc_eq_Icc (by linarith) ha_n_le_T]
        exact (hdL t ⟨by linarith, le_rfl⟩).union (hdR t ⟨le_rfl, ha_n_le_T⟩)
      · exact (hdR t ⟨hgt.le, ht.2⟩).mono_of_mem_nhdsWithin
          (mem_nhdsWithin.mpr ⟨Ioi a_n, isOpen_Ioi, hgt, fun _ ⟨hu1, hu2⟩ ↦ ⟨hu1.le, hu2.2⟩⟩) :
      HasDerivWithinAt Xcomb (riccatiSingleRhs A hA c Q hQ (Xcomb t)) (Icc (a_n - τ) T) t).mono
      (Icc_subset_Icc_left ha_step_le)
  have hXcomb_T : (Xcomb T : H →L[ℝ] H) = G := by rw [hR ⟨ha_n_le_T, le_rfl⟩, hXn_T]
  exact ⟨Xcomb, contDiffOn_one_Icc_of_hasDerivWithinAt ha_next_le_T hXcomb_deriv
    ((continuous_riccatiSingleRhs A hA c Q hQ).comp_continuousOn fun t ht ↦
      (hXcomb_deriv t ht).continuousWithinAt), hXcomb_T, hXcomb_deriv, fun t ht ↦
    opNorm_le_of_selfAdjoint_inner_bounds (Xcomb t).2 hM_up.le
      (fun x ↦ riccatiSingle_inner_nonneg hA hQ ha_next_le_T hQ_nn hG_nn hXcomb_deriv hXcomb_T ht x)
      (fun x ↦ (riccatiSingle_inner_le hA hQ hc ha_next_nn hXcomb_deriv hXcomb_T ht x).trans_eq
        (by rw [← hM_eq]))⟩

/-- Global existence on `[0, T]` for the self-adjoint Hilbert-space Riccati equation
`X'(t) = -(X(t) A + A X(t) - c X(t)² + Q)`, `X(T) = G` when `0 ≤ T`, `0 ≤ c`, `0 ≤ Q`, `0 ≤ G`. -/
theorem exists_global_riccatiSingle {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (A : H →L[ℝ] H) (hA : IsSelfAdjoint A)
    {c T : ℝ} (hc : 0 ≤ c) (hT : 0 ≤ T) (Q : H →L[ℝ] H) (hQ : IsSelfAdjoint Q)
    (G : H →L[ℝ] H) (hG : IsSelfAdjoint G)
    (hQ_nn : ∀ x : H, 0 ≤ ⟪Q x, x⟫_ℝ) (hG_nn : ∀ x : H, 0 ≤ ⟪G x, x⟫_ℝ) :
    ∃ X : ℝ → SelfAdjointOp H,
      ContDiffOn ℝ 1 X (Icc 0 T) ∧ (X T : H →L[ℝ] H) = G ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt X (riccatiSingleRhs A hA c Q hQ (X t)) (Icc 0 T) t := by
  let M_up : ℝ := (‖G‖ + T * ‖Q‖) * Real.exp (2 * T * ‖A‖) + 1
  have hM_up_pos : 0 < M_up := by dsimp [M_up]; positivity
  let R : ℝ := M_up + 1
  let τ : ℝ := 1 / ((2 * ‖A‖ * R + c * R ^ 2 + ‖Q‖) + 2 * (2 * ‖A‖ + 2 * c * R) + 2)
  have hτ_pos : 0 < τ := one_div_pos.mpr (by dsimp [R]; positivity)
  have hG_norm : ‖(⟨G, hG⟩ : SelfAdjointOp H)‖ ≤ M_up := by
    change ‖G‖ ≤ M_up; dsimp [M_up]
    have hexp1 : 1 ≤ Real.exp (2 * T * ‖A‖) := Real.one_le_exp (by positivity)
    nlinarith [norm_nonneg G, norm_nonneg Q, hT, mul_nonneg hT (norm_nonneg Q)]
  have hind : ∀ n : ℕ, ∃ X : ℝ → SelfAdjointOp H,
      ContDiffOn ℝ 1 X (Icc (max 0 (T - (n : ℝ) * τ)) T) ∧ (X T : H →L[ℝ] H) = G ∧
      (∀ t ∈ Icc (max 0 (T - (n : ℝ) * τ)) T, HasDerivWithinAt X
        (riccatiSingleRhs A hA c Q hQ (X t)) (Icc (max 0 (T - (n : ℝ) * τ)) T) t) ∧
      (∀ t ∈ Icc (max 0 (T - (n : ℝ) * τ)) T, ‖X t‖ ≤ M_up) := fun n ↦ by
    induction n with
    | zero =>
      have ha0 : max 0 (T - (0 : ℕ) * τ) = T := by simp [hT]
      refine ⟨fun _ ↦ ⟨G, hG⟩, ?_, rfl, ?_, fun _ _ ↦ hG_norm⟩
      · rw [ha0, Icc_self]; exact fun t ht ↦ eq_of_mem_singleton ht ▸ contDiffWithinAt_singleton
      · rw [ha0, Icc_self]; exact fun t ht ↦
          eq_of_mem_singleton ht ▸ (hasDerivWithinAt_iff_hasFDerivWithinAt.mpr .singleton)
    | succ n ih =>
      obtain ⟨Xn, _, hXn_T, hXn_deriv, hXn_bound⟩ := ih
      set a_n := max 0 (T - (n : ℝ) * τ); set a_next := max 0 (T - ((n + 1 : ℕ) : ℝ) * τ)
      have ha_n_le_T : a_n ≤ T := max_le hT (sub_le_self T (by positivity))
      have ha_step_le : a_n - τ ≤ a_next := by
        dsimp [a_next, a_n]
        rw [show T - ((n + 1 : ℕ) : ℝ) * τ = (T - (n : ℝ) * τ) - τ by rw [Nat.cast_add_one]; ring]
        rcases le_total 0 (T - (n : ℝ) * τ) with hpos | hneg
        · rw [max_eq_right hpos]; exact le_max_right 0 _
        · rw [max_eq_left hneg]; exact le_trans (sub_nonpos.mpr hτ_pos.le) (le_max_left 0 _)
      exact riccatiSingle_backward_step A hA hc hM_up_pos Q hQ G hQ_nn hG_nn rfl hXn_T hXn_deriv
        (hXn_bound a_n ⟨le_rfl, ha_n_le_T⟩) ha_n_le_T (le_max_left _ _)
        (max_le hT (sub_le_self T (by positivity))) ha_step_le
  obtain ⟨N, hN⟩ := exists_nat_gt (T / τ); obtain ⟨X, hX_c1, hX_T, hX_deriv, _⟩ := hind N
  rw [max_eq_left (sub_nonpos.mpr ((div_lt_iff₀ hτ_pos).mp hN).le)] at hX_c1 hX_deriv
  exact ⟨X, hX_c1, hX_T, hX_deriv⟩

private lemma coupledRiccatiBlock₁_zero_diag (P : TeamGameParams)
    (Y₁ Y₂ : TeamSpace →L[ℝ] TeamSpace) :
    coupledRiccatiBlock₁ P 0 (blockOp Y₁ 0 0 0) (blockOp 0 0 0 Y₂) =
      blockOp (riccatiSingleRaw (teamDriftOp₁ P) (2 * P.B₁ ^ 2 / P.R₁₁)
        (((1 / 2 : ℝ) * P.Qbar₁) • (trackingOp₁ P ∘L trackingOp₁ P)) Y₁) 0 0 0 := by
  ext x; refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
  · simp [coupledRiccatiBlock₁, riccatiSingleRaw, driftOp_def, stateCostOp₁_def,
      adjoint_blockOp, (isSelfAdjoint_teamDriftOp₁ P).adjoint_eq, smul_smul]; congr 1; ring_nf
  · simp [coupledRiccatiBlock₁, driftOp_def, stateCostOp₁_def, adjoint_blockOp]
private lemma coupledRiccatiBlock₂_zero_diag (P : TeamGameParams)
    (Y₁ Y₂ : TeamSpace →L[ℝ] TeamSpace) :
    coupledRiccatiBlock₂ P 0 (blockOp Y₁ 0 0 0) (blockOp 0 0 0 Y₂) =
      blockOp 0 0 0 (riccatiSingleRaw (teamDriftOp₂ P) (2 * P.B₂ ^ 2 / P.R₂₂)
        (((1 / 2 : ℝ) * P.Qbar₂) • (trackingOp₂ P ∘L trackingOp₂ P)) Y₂) := by
  ext x; refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
  · simp [coupledRiccatiBlock₂, driftOp_def, stateCostOp₂_def, adjoint_blockOp]
  · simp [coupledRiccatiBlock₂, riccatiSingleRaw, driftOp_def, stateCostOp₂_def,
      adjoint_blockOp, (isSelfAdjoint_teamDriftOp₂ P).adjoint_eq, smul_smul]; congr 1; ring_nf
private def liftBlock11L :
    (TeamSpace →L[ℝ] TeamSpace) →L[ℝ] (JointStateSpace →L[ℝ] JointStateSpace) :=
  prePostCompL (WithLp.inlL 2 ℝ TeamSpace TeamSpace) (WithLp.fstL 2 ℝ TeamSpace TeamSpace)
private def liftBlock22L :
    (TeamSpace →L[ℝ] TeamSpace) →L[ℝ] (JointStateSpace →L[ℝ] JointStateSpace) :=
  prePostCompL (WithLp.inrL 2 ℝ TeamSpace TeamSpace) (WithLp.sndL 2 ℝ TeamSpace TeamSpace)
private lemma liftBlock11L_apply (Q : TeamSpace →L[ℝ] TeamSpace) :
    liftBlock11L Q = blockOp Q 0 0 0 :=
  ext fun _ ↦ WithLp.ofLp_injective 2 <| Prod.ext (by simp [liftBlock11L, prePostCompL])
    (by simp [liftBlock11L, prePostCompL])
private lemma liftBlock22L_apply (Q : TeamSpace →L[ℝ] TeamSpace) :
    liftBlock22L Q = blockOp 0 0 0 Q :=
  ext fun _ ↦ WithLp.ofLp_injective 2 <| Prod.ext (by simp [liftBlock22L, prePostCompL])
    (by simp [liftBlock22L, prePostCompL])
private lemma isSelfAdjoint_and_nonneg_sq {a : ℝ} (ha : 0 ≤ a) {S : TeamSpace →L[ℝ] TeamSpace}
    (hS : IsSelfAdjoint S) :
    IsSelfAdjoint (a • (S ∘L S)) ∧ ∀ x : TeamSpace, 0 ≤ ⟪(a • (S ∘L S)) x, x⟫_ℝ :=
  ⟨isSelfAdjoint_smul_real _ (by rw [isSelfAdjoint_iff', adjoint_comp, hS.adjoint_eq]), fun x ↦ by
    rw [smul_apply, comp_apply, inner_smul_left, conj_trivial, inner_self_sq_of_isSelfAdjoint hS]
    positivity⟩
private lemma isSelfAdjoint_and_nonneg_smul_id {a : ℝ} (ha : 0 ≤ a) :
    IsSelfAdjoint (a • ContinuousLinearMap.id ℝ TeamSpace) ∧
      ∀ x : TeamSpace, 0 ≤ ⟪(a • ContinuousLinearMap.id ℝ TeamSpace) x, x⟫_ℝ :=
  ⟨isSelfAdjoint_smul_real _ (by rw [isSelfAdjoint_iff', adjoint_id]), fun x ↦ by
    rw [smul_apply, ContinuousLinearMap.id_apply, inner_smul_left, conj_trivial,
      real_inner_self_eq_norm_sq]; positivity⟩
private lemma liftBlock11L_isSelfAdjoint (X : SelfAdjointOp TeamSpace) :
    IsSelfAdjoint (liftBlock11L (X : TeamSpace →L[ℝ] TeamSpace)) := by
  rw [liftBlock11L_apply, isSelfAdjoint_blockOp_iff]; exact ⟨X.2, IsSelfAdjoint.zero _, by simp⟩
private lemma liftBlock22L_isSelfAdjoint (X : SelfAdjointOp TeamSpace) :
    IsSelfAdjoint (liftBlock22L (X : TeamSpace →L[ℝ] TeamSpace)) := by
  rw [liftBlock22L_apply, isSelfAdjoint_blockOp_iff]; exact ⟨IsSelfAdjoint.zero _, X.2, by simp⟩
private def zeroCouplingPair (X₁ X₂ : ℝ → SelfAdjointOp TeamSpace) (u : ℝ) : DiagSelfAdjointOp :=
  diagSelfAdjointMk (liftBlock11L (X₁ u : TeamSpace →L[ℝ] TeamSpace))
    (liftBlock22L (X₂ u : TeamSpace →L[ℝ] TeamSpace))
    (liftBlock11L_isSelfAdjoint (X₁ u)) (liftBlock22L_isSelfAdjoint (X₂ u))
private lemma exists_zeroCoupling_witness {P : TeamGameParams} (hP : P.IsStandard) :
    ∃ X₁ X₂ : ℝ → SelfAdjointOp TeamSpace, zeroCouplingPair X₁ X₂ P.T = bigTermCostOp P ∧
      ∀ t ∈ Icc (0 : ℝ) P.T, HasDerivWithinAt (zeroCouplingPair X₁ X₂)
        (bigRiccatiRhs P 0 (zeroCouplingPair X₁ X₂ t)) (Icc (0 : ℝ) P.T) t := by
  obtain ⟨_, hQ₁_nn, hQ₂_nn, hG₁_nn, hG₂_nn, hR₁_pos, hR₂_pos⟩ := hP
  have hQ₁ := isSelfAdjoint_and_nonneg_sq (a := (1 / 2 : ℝ) * P.Qbar₁) (by positivity)
    (isSelfAdjoint_trackingOp₁ P)
  have hQ₂ := isSelfAdjoint_and_nonneg_sq (a := (1 / 2 : ℝ) * P.Qbar₂) (by positivity)
    (isSelfAdjoint_trackingOp₂ P)
  have hG₁ := isSelfAdjoint_and_nonneg_smul_id (a := (1 / 2 : ℝ) * P.Qbar₁f) (by positivity)
  have hG₂ := isSelfAdjoint_and_nonneg_smul_id (a := (1 / 2 : ℝ) * P.Qbar₂f) (by positivity)
  obtain ⟨X₁, _, hX₁_T, hX₁_deriv⟩ := exists_global_riccatiSingle (teamDriftOp₁ P)
    (isSelfAdjoint_teamDriftOp₁ P) (by positivity : 0 ≤ 2 * P.B₁ ^ 2 / P.R₁₁) P.T.coe_nonneg
    _ hQ₁.1 _ hG₁.1 hQ₁.2 hG₁.2
  obtain ⟨X₂, _, hX₂_T, hX₂_deriv⟩ := exists_global_riccatiSingle (teamDriftOp₂ P)
    (isSelfAdjoint_teamDriftOp₂ P) (by positivity : 0 ≤ 2 * P.B₂ ^ 2 / P.R₂₂) P.T.coe_nonneg
    _ hQ₂.1 _ hG₂.1 hQ₂.2 hG₂.2
  refine ⟨X₁, X₂, ?_, fun t ht ↦ ?_⟩
  · ext1; rw [zeroCouplingPair, coe_diagSelfAdjointMk, coe_bigTermCostOp, liftBlock11L_apply,
      liftBlock22L_apply, hX₁_T, hX₂_T, termCostOp₁_def, termCostOp₂_def]
  · let L₁ (u : ℝ) := liftBlock11L (X₁ u : TeamSpace →L[ℝ] TeamSpace)
    let L₂ (u : ℝ) := liftBlock22L (X₂ u : TeamSpace →L[ℝ] TeamSpace)
    have hd1 : HasDerivWithinAt L₁ (coupledRiccatiBlock₁ P 0 (L₁ t) (L₂ t))
        (Icc (0 : ℝ) P.T) t :=
      (liftBlock11L.hasFDerivAt.comp_hasDerivWithinAt
        (f := fun u ↦ (X₁ u : TeamSpace →L[ℝ] TeamSpace)) t
        ((SelfAdjointOp TeamSpace).subtypeL.hasFDerivAt.comp_hasDerivWithinAt t
          (hX₁_deriv t ht))).congr_deriv <| by
        change liftBlock11L (riccatiSingleRaw _ _ _ (X₁ t)) = _
        rw [liftBlock11L_apply, ← coupledRiccatiBlock₁_zero_diag P (X₁ t) (X₂ t),
          ← liftBlock11L_apply, ← liftBlock22L_apply]
    have hd2 : HasDerivWithinAt L₂ (coupledRiccatiBlock₂ P 0 (L₁ t) (L₂ t))
        (Icc (0 : ℝ) P.T) t :=
      (liftBlock22L.hasFDerivAt.comp_hasDerivWithinAt
        (f := fun u ↦ (X₂ u : TeamSpace →L[ℝ] TeamSpace)) t
        ((SelfAdjointOp TeamSpace).subtypeL.hasFDerivAt.comp_hasDerivWithinAt t
          (hX₂_deriv t ht))).congr_deriv <| by
        change liftBlock22L (riccatiSingleRaw _ _ _ (X₂ t)) = _
        rw [liftBlock22L_apply, ← coupledRiccatiBlock₂_zero_diag P (X₁ t) (X₂ t),
          ← liftBlock11L_apply, ← liftBlock22L_apply]
    refine (hasDerivWithinAt_diagSelfAdjointMk (fun u ↦ liftBlock11L_isSelfAdjoint (X₁ u))
      (fun u ↦ liftBlock22L_isSelfAdjoint (X₂ u)) (fun u ↦ isSelfAdjoint_coupledRiccatiBlock₁ P 0
        (liftBlock11L_isSelfAdjoint (X₁ u)) (liftBlock22L_isSelfAdjoint (X₂ u)))
      (fun u ↦ isSelfAdjoint_coupledRiccatiBlock₂ P 0
        (liftBlock11L_isSelfAdjoint (X₁ u)) (liftBlock22L_isSelfAdjoint (X₂ u)))
      hd1 hd2).congr_deriv ?_
    ext1; rw [coe_diagSelfAdjointMk, coe_bigRiccatiRhs, zeroCouplingPair, coe_diagSelfAdjointMk]
    exact (bigRiccatiRaw_blockOp P 0 _ _).symm

/-- Global existence on `[0, P.T]` at zero coupling `ε = 0`: decoupling into single-team
self-adjoint Riccati equations on `TeamSpace` yields a `C¹` solution `Pi_zero : ℝ →
DiagSelfAdjointOp` to `bigRiccatiRhs` on `[0, P.T]` at `ε = 0`. -/
theorem exists_global_bigRiccati_zeroCoupling {P : TeamGameParams} (hP : P.IsStandard) :
    ∃ Pi : ℝ → DiagSelfAdjointOp,
      ContDiffOn ℝ 1 Pi (Icc (0 : ℝ) P.T) ∧ Pi P.T = bigTermCostOp P ∧
      ∀ t ∈ Icc (0 : ℝ) P.T,
        HasDerivWithinAt Pi (bigRiccatiRhs P 0 (Pi t)) (Icc (0 : ℝ) P.T) t := by
  obtain ⟨X₁, X₂, hPi_T, hPi_deriv⟩ := exists_zeroCoupling_witness hP
  have hPi_cont : ContinuousOn (fun t ↦ bigRiccatiRhs P 0 (zeroCouplingPair X₁ X₂ t))
      (Icc (0 : ℝ) P.T) :=
    (continuous_bigRiccatiRhs P).comp_continuousOn (f := fun t ↦ (zeroCouplingPair X₁ X₂ t, 0))
      (ContinuousOn.prodMk (fun t ht ↦ (hPi_deriv t ht).continuousWithinAt) continuousOn_const)
  exact ⟨zeroCouplingPair X₁ X₂, contDiffOn_one_Icc_of_hasDerivWithinAt P.T.coe_nonneg hPi_deriv
    hPi_cont, hPi_T, hPi_deriv⟩

/-- Global existence on `[0, P.T]` at `ε = 0` in block-diagonal operator form `(X₁ ⊕ 0, 0 ⊕ X₂)`
solving the coupled Riccati equations `coupledRiccatiBlock₁` and `coupledRiccatiBlock₂`. -/
theorem exists_global_decoupled_riccati_blocks {P : TeamGameParams} (hP : P.IsStandard) :
    ∃ X₁ X₂ : ℝ → TeamSpace →L[ℝ] TeamSpace,
      let Pi₁ : ℝ → JointStateSpace →L[ℝ] JointStateSpace := fun t ↦ blockOp (X₁ t) 0 0 0
      let Pi₂ : ℝ → JointStateSpace →L[ℝ] JointStateSpace := fun t ↦ blockOp 0 0 0 (X₂ t)
      (∀ t ∈ Icc (0 : ℝ) P.T, IsSelfAdjoint (Pi₁ t) ∧ IsSelfAdjoint (Pi₂ t)) ∧
      Pi₁ P.T = termCostOp₁ P ∧ Pi₂ P.T = termCostOp₂ P ∧
      (∀ t ∈ Icc (0 : ℝ) P.T,
        HasDerivWithinAt Pi₁ (coupledRiccatiBlock₁ P 0 (Pi₁ t) (Pi₂ t)) (Icc (0 : ℝ) P.T) t ∧
        HasDerivWithinAt Pi₂ (coupledRiccatiBlock₂ P 0 (Pi₁ t) (Pi₂ t)) (Icc (0 : ℝ) P.T) t) := by
  obtain ⟨X₁, X₂, hPi_T, hPi_deriv⟩ := exists_zeroCoupling_witness hP
  let Z := zeroCouplingPair X₁ X₂
  have hb1 (t : ℝ) : (Z t).block1 = blockOp (X₁ t : TeamSpace →L[ℝ] TeamSpace) 0 0 0 := by
    dsimp only [Z, zeroCouplingPair]; rw [block1_diagSelfAdjointMk, liftBlock11L_apply]
  have hb2 (t : ℝ) : (Z t).block2 = blockOp 0 0 0 (X₂ t : TeamSpace →L[ℝ] TeamSpace) := by
    dsimp only [Z, zeroCouplingPair]; rw [block2_diagSelfAdjointMk, liftBlock22L_apply]
  refine ⟨fun t ↦ (X₁ t : TeamSpace →L[ℝ] TeamSpace), fun t ↦ (X₂ t : TeamSpace →L[ℝ] TeamSpace),
    fun t _ ↦ ⟨by dsimp only; rw [← hb1 t]; exact diagSelfAdjointOp_block1_selfAdjoint (Z t),
      by dsimp only; rw [← hb2 t]; exact diagSelfAdjointOp_block2_selfAdjoint (Z t)⟩,
    (hb1 P.T).symm.trans ((congrArg DiagSelfAdjointOp.block1 hPi_T).trans (block1_bigTermCostOp P)),
    (hb2 P.T).symm.trans ((congrArg DiagSelfAdjointOp.block2 hPi_T).trans (block2_bigTermCostOp P)),
    fun t ht ↦ ⟨?_, ?_⟩⟩
  · exact ((hasDerivWithinAt_block1 (hPi_deriv t ht)).congr
      (fun s _ ↦ (hb1 s).symm) (hb1 t).symm).congr_deriv
      (by dsimp only; rw [block1_bigRiccatiRhs, hb1 t, hb2 t])
  · exact ((hasDerivWithinAt_block2 (hPi_deriv t ht)).congr
      (fun s _ ↦ (hb2 s).symm) (hb2 t).symm).congr_deriv
      (by dsimp only; rw [block2_bigRiccatiRhs, hb1 t, hb2 t])

end SingleTeamRiccati

/-! ### 5. Small-coupling existence for coupled operator Riccati equations (Theorem 3.2) -/

section Theorem3_2

private lemma norm_driftOp_le (P : TeamGameParams) {ε : ℝ} (hε : |ε| ≤ 1) :
    ‖driftOp P ε‖ ≤ ‖teamDriftOp₁ P‖ + |P.F₁| + |P.F₂| + ‖teamDriftOp₂ P‖ := by
  rw [driftOp_def]
  have h1 := opNorm_blockOp_le (teamDriftOp₁ P) ((ε * P.F₁) • meanGraphonOp)
    ((ε * P.F₂) • meanGraphonOp) (teamDriftOp₂ P)
  have hF (F : ℝ) : ‖(ε * F) • meanGraphonOp‖ ≤ |F| := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right hε (abs_nonneg F))
      (norm_graphonOp_le_one meanGraphon) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  linarith [hF P.F₁, hF P.F₂]

/-- Small-coupling global existence on `[0, P.T]`: under the standard parameter regime
`P.IsStandard`, there exists `ε₀ > 0` such that for every coupling parameter `ε ∈ [-ε₀, ε₀]`, the
block-diagonal Riccati equation and the coupled quadratic-form Riccati system admit a `C¹`
self-adjoint solution `(Pi₁, Pi₂)` on `[0, P.T]`. -/
theorem thm_exists_coupledRiccati_smallEps {P : TeamGameParams} (hP : P.IsStandard) :
    ∃ ε₀ > 0, ∀ ε ∈ Icc (-ε₀) ε₀,
      ∃ (Pi₁ Pi₂ : ℝ → JointStateSpace →L[ℝ] JointStateSpace),
        ContDiffOn ℝ 1 Pi₁ (Icc (0 : ℝ) P.T) ∧ ContDiffOn ℝ 1 Pi₂ (Icc (0 : ℝ) P.T) ∧
        (∀ t ∈ Icc (0 : ℝ) P.T, IsSelfAdjoint (Pi₁ t) ∧ IsSelfAdjoint (Pi₂ t)) ∧
        Pi₁ P.T = termCostOp₁ P ∧ Pi₂ P.T = termCostOp₂ P ∧
        (∀ t ∈ Icc (0 : ℝ) P.T,
          HasDerivWithinAt Pi₁ (coupledRiccatiBlock₁ P ε (Pi₁ t) (Pi₂ t)) (Icc (0 : ℝ) P.T) t ∧
          HasDerivWithinAt Pi₂ (coupledRiccatiBlock₂ P ε (Pi₁ t) (Pi₂ t)) (Icc (0 : ℝ) P.T) t) ∧
        (∀ t ∈ Icc (0 : ℝ) P.T, ∀ x : JointStateSpace,
          HasDerivWithinAt (fun s ↦ ⟪Pi₁ s x, x⟫_ℝ)
            (⟪coupledRiccatiBlock₁ P ε (Pi₁ t) (Pi₂ t) x, x⟫_ℝ) (Icc (0 : ℝ) P.T) t ∧
          HasDerivWithinAt (fun s ↦ ⟪Pi₂ s x, x⟫_ℝ)
            (⟪coupledRiccatiBlock₂ P ε (Pi₁ t) (Pi₂ t) x, x⟫_ℝ) (Icc (0 : ℝ) P.T) t) := by
  obtain ⟨Pibar, hPibar_c1, hPibar_T, hPibar_deriv⟩ := exists_global_bigRiccati_zeroCoupling hP
  have hT_nn : 0 ≤ (P.T : ℝ) := P.T.coe_nonneg
  let b : ℝ := sSup ((fun t ↦ ‖Pibar t‖) '' Icc (0 : ℝ) P.T) + 1
  have hbdd : BddAbove ((fun t ↦ ‖Pibar t‖) '' Icc (0 : ℝ) P.T) :=
    (isCompact_Icc.image_of_continuousOn
      (continuous_norm.comp_continuousOn (f := Pibar) hPibar_c1.continuousOn)).bddAbove
  have hPibar_mem : ∀ t ∈ Icc (0 : ℝ) P.T, (Pibar t, t) ∈ tikhonovTube b P.T := fun t ht ↦ by
    have hle := le_csSup hbdd ⟨t, ht, rfl⟩
    exact ⟨by change ‖Pibar t‖ < sSup ((fun u ↦ ‖Pibar u‖) '' Icc (0 : ℝ) P.T) + 1; linarith, ht⟩
  have hb_pos : 0 < b := lt_of_le_of_lt (norm_nonneg (Pibar 0)) (hPibar_mem 0 ⟨le_rfl, hT_nn⟩).1
  clear_value b
  let C_K : ℝ := ‖teamDriftOp₁ P‖ + |P.F₁| + |P.F₂| + ‖teamDriftOp₂ P‖
  let N : ℝ := 2 * C_K + 2 * b * ‖bigControlQuadOp P‖ +
    4 * b * ‖bigSwapOp‖ ^ 2 * ‖bigControlQuadOp P‖ +
    2 * b * ‖bigSwapOp‖ ^ 4 * ‖bigCrossControlOp P‖
  have hf_lip : ∀ ⦃op₁ op₂ : DiagSelfAdjointOp⦄, ‖op₁‖ < b → ‖op₂‖ < b →
      ∀ _ : ℝ, ∀ ⦃ε : ℝ⦄, |ε| ≤ 1 →
      ‖bigRiccatiRhs P ε op₁ - bigRiccatiRhs P ε op₂‖ ≤ N * ‖op₁ - op₂‖ :=
    fun op₁ op₂ hop₁ hop₂ _ ε hε ↦ by
      have hK : ‖bigDriftOp P ε‖ ≤ C_K := by
        rw [bigDriftOp_def, norm_diagSelfAdjointOp_eq_max, max_self]; exact norm_driftOp_le P hε
      have hterm4 : 2 * |ε| * b * ‖bigSwapOp‖ ^ 4 * ‖bigCrossControlOp P‖ ≤
          2 * b * ‖bigSwapOp‖ ^ 4 * ‖bigCrossControlOp P‖ := by
        have hpos : 0 ≤ 2 * b * ‖bigSwapOp‖ ^ 4 * ‖bigCrossControlOp P‖ := by positivity
        nlinarith [mul_le_mul_of_nonneg_right hε hpos]
      exact (norm_bigRiccatiRhs_sub_le P ε hb_pos.le hop₁.le hop₂.le).trans
        (mul_le_mul_of_nonneg_right (by dsimp [N]; linarith) (norm_nonneg _))
  obtain ⟨ε₀, hε₀_pos, _, hex⟩ := exists_perturbed_terminal_ode_solution hT_nn zero_lt_one
    ((continuous_bigRiccatiRhs P).comp
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).continuousOn
    hf_lip hPibar_deriv hPibar_T hPibar_mem
  refine ⟨ε₀, hε₀_pos, fun ε hε ↦ ?_⟩
  obtain ⟨Pi, hPi_T, _, hPi_deriv, hPi_c1⟩ := hex ε hε
  have hPi_coe_c1 : ContDiffOn ℝ 1
      (fun t ↦ (Pi t : FourTeamSpace →L[ℝ] FourTeamSpace)) (Icc (0 : ℝ) P.T) :=
    DiagSelfAdjointSubmodule.subtypeL.contDiff.comp_contDiffOn hPi_c1
  have hforw := coupledRiccatiForm_of_hasDerivWithinAt_bigRiccati P ε hPi_deriv hPi_T
  exact ⟨fun t ↦ (Pi t).block1, fun t ↦ (Pi t).block2,
    blockEntry11L.contDiff.comp_contDiffOn hPi_coe_c1,
    blockEntry22L.contDiff.comp_contDiffOn hPi_coe_c1,
    hforw.1, hforw.2.1, hforw.2.2.1, fun t ht ↦
    ⟨(hasDerivWithinAt_block1 (hPi_deriv t ht)).congr_deriv (block1_bigRiccatiRhs P ε (Pi t)),
     (hasDerivWithinAt_block2 (hPi_deriv t ht)).congr_deriv (block2_bigRiccatiRhs P ε (Pi t))⟩,
    hforw.2.2.2⟩

end Theorem3_2

end Papers.arxiv_2506_11468
