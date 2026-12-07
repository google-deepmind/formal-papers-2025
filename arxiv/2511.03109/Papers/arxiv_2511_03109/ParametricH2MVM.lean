module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abraham Khan, Chao Chen, Vishwas Rao,
   Arvind K. Saibaba, "Parametric Hierarchical Matrix Approximations to Kernel Matrices",
   arXiv:2511.03109v2, https://arxiv.org/abs/2511.03109. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_03109.HMatrix
public import Papers.arxiv_2511_03109.PTTK
public import Papers.arxiv_2511_03109.NearFieldPTTK

/-!
# Parametric $\mathcal{H}$- and $\mathcal{H}^2$-Matrix Pipelines and $\mathcal{H}$-MVM

Formalization of `main_draft.tex` (`arXiv:2511.03109v2`,
*Parametric Hierarchical Matrix Approximations to Kernel Matrices*), Sections 4.4, 4.5.1,
and 8.7.2 (`alg:param_hmatrix_offline`, `alg:param_h2matrix_offline`,
`alg:param_h_and_h2_online`), under standard Lean axioms:

1. **Offline and online parametric $\mathcal{H}$- and $\mathcal{H}^2$-matrix pipelines**
   (`alg:param_hmatrix_offline`, `alg:param_h2matrix_offline`, `alg:param_h_and_h2_online`):
   `ParamH2OfflineFactors`, `ParamHMatrixOfflineFactors`,
   `ParamH2OfflineFactors.toParamHMatrixOffline`, `paramNearFieldBlock`,
   `paramHMatrixOnlineBlock`, `paramHMatrixOnline`, `paramH2OnlineCoupling`, and
   `paramH2MatrixOnline`, together with structural properties
   (`paramHMatrixOnline_isParametricHMatrix`, `paramHMatrixOnline_isHMatrixOfRank`,
   `paramH2MatrixOnline_eq_paramHMatrixOnline`, `paramH2MatrixOnline_isParametricH2Matrix`,
   `paramH2MatrixOnline_isHMatrixOfRank`) and exact interpolant recovery on far-field and
   near-field blocks (`paramH2MatrixOnline_farField_eq_phiInterp`,
   `paramH2MatrixOnline_nearField_eq_psiInterp`).
2. **Parametric $\mathcal{H}$-matrix MVM** (Section 4.5.1): `paramHMatrixMVM` and
   `paramHMatrixMVM_eq_mulVec`.
3. **$\mathcal{H}^2$-HCA comparison method** (Section 8.7.2):
   `H2HCAFactors`, `H2HCAFactors.couplingMat`, `H2HCAFactors.toMatrix`,
   `H2HCAFactors.toMatrix_isHMatrixOfRank`, and `H2HCAFactors.mvm_eq_mulVec` (noting that the
   $\mathcal{H}$-ACA comparison method of Section 8.7.1, is represented
   directly by `HMatrixFactors` in `HMatrix.lean`).

## Main declarations

* `Papers.arxiv_2511_03109.ParamH2OfflineFactors`,
  `Papers.arxiv_2511_03109.ParamHMatrixOfflineFactors`,
  `Papers.arxiv_2511_03109.ParamH2OfflineFactors.toParamHMatrixOffline`,
  `Papers.arxiv_2511_03109.paramNearFieldBlock`,
  `Papers.arxiv_2511_03109.paramHMatrixOnlineBlock`,
  `Papers.arxiv_2511_03109.paramHMatrixOnline`,
  `Papers.arxiv_2511_03109.paramHMatrixOnline_isParametricHMatrix`,
  `Papers.arxiv_2511_03109.paramHMatrixOnline_isHMatrixOfRank`,
  `Papers.arxiv_2511_03109.paramH2OnlineCoupling`,
  `Papers.arxiv_2511_03109.paramH2MatrixOnline`,
  `Papers.arxiv_2511_03109.paramH2MatrixOnline_eq_paramHMatrixOnline`,
  `Papers.arxiv_2511_03109.paramH2MatrixOnline_isParametricH2Matrix`,
  `Papers.arxiv_2511_03109.paramH2MatrixOnline_isHMatrixOfRank`,
  `Papers.arxiv_2511_03109.paramH2MatrixOnline_farField_eq_phiInterp`,
  `Papers.arxiv_2511_03109.paramH2MatrixOnline_nearField_eq_psiInterp`.
* `Papers.arxiv_2511_03109.paramHMatrixMVM`,
  `Papers.arxiv_2511_03109.paramHMatrixMVM_eq_mulVec`.
* `Papers.arxiv_2511_03109.H2HCAFactors`,
  `Papers.arxiv_2511_03109.H2HCAFactors.couplingMat`,
  `Papers.arxiv_2511_03109.H2HCAFactors.toMatrix`,
  `Papers.arxiv_2511_03109.H2HCAFactors.toMatrix_isHMatrixOfRank`,
  `Papers.arxiv_2511_03109.H2HCAFactors.mvm_eq_mulVec`.

## Source correspondence

Corresponds to `main_draft.tex` (`arXiv:2511.03109v2`):
* Section 4.4:
  `ParamH2OfflineFactors`, `ParamHMatrixOfflineFactors`, `paramHMatrixOnline`,
  `paramH2MatrixOnline`, and their structural and interpolation recovery theorems.
* Section 4.5.1: `paramHMatrixMVM` and `paramHMatrixMVM_eq_mulVec`.
* Section 8.7.2: `H2HCAFactors`, `H2HCAFactors.couplingMat`,
  `H2HCAFactors.toMatrix`, `H2HCAFactors.toMatrix_isHMatrixOfRank`, and
  `H2HCAFactors.mvm_eq_mulVec`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_03109

open scoped Matrix

/-! ### 1. Offline and Online Parametric $\mathcal{H}$- and $\mathcal{H}^2$-Matrix Pipelines -/

section Pipelines

/-- Offline TT storage for a parametric $\mathcal{H}^2$-matrix (`alg:param_h2matrix_offline`):
stores the far-field $\Delta$-way TT approximations $\widehat{\mathcal{M}}_b$ and near-field
$(d_\theta + 1)$-way TT approximations $\widehat{\mathcal{A}}_b$ for all block clusters `b`,
without explicitly forming $\mathbf{S}_b, \mathbf{T}_b, \mathbf{L}_b,$ or $\mathbf{R}_b$. -/
structure ParamH2OfflineFactors {d n : ℕ} (dθ lmax : ℕ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (B : ClusterTree.Box d) (pₛ pθ : ℕ) where
  /-- Far-field TT rank profile `(r_{b, 0}, …, r_{b, Δ})` for each block cluster `b`. -/
  ffRanks : ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax →
    Fin (deltaDim d dθ + 1) → ℕ
  /-- Left boundary rank condition `r_{b, 0} = 1` for each far-field TT decomposition. -/
  ffRankZero : ∀ b, ffRanks b 0 = 1
  /-- Right boundary rank condition `r_{b, Δ} = 1` for each far-field TT decomposition. -/
  ffRankLast : ∀ b, ffRanks b (Fin.last (deltaDim d dθ)) = 1
  /-- Compressed $\Delta$-way far-field TT decomposition $\widehat{\mathcal{M}}_b$. -/
  ffTT : (b : ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax) →
    TensorTrain.TTDecomposition (deltaDim d dθ) (pttkModeDims d dθ pₛ pθ) (ffRanks b) ℝ
  /-- Near-field TT rank profile `(r_{b, 0}, …, r_{b, d_θ + 1})` for each block cluster `b`. -/
  nfRanks : ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax →
    Fin (dθ + 2) → ℕ
  /-- Left boundary rank condition `r_{b, 0} = 1` for each near-field TT decomposition. -/
  nfRankZero : ∀ b, nfRanks b 0 = 1
  /-- Right boundary rank condition `r_{b, d_θ + 1} = 1` for each near-field TT decomposition. -/
  nfRankLast : ∀ b, nfRanks b (Fin.last (dθ + 1)) = 1
  /-- Compressed $(d_\theta + 1)$-way near-field TT decomposition $\widehat{\mathcal{A}}_b$. -/
  nfTT : (b : ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax) →
    TensorTrain.TTDecomposition (dθ + 1)
      (nfTTModeDims
        (((ClusterTree.bisectClusterTree lmax X B).indexSet b.2).card *
          ((ClusterTree.bisectClusterTree lmax X B).indexSet b.1).card) dθ pθ)
      (nfRanks b) ℝ

/-- Left boundary rank `r_{b, 0} = 1` of `F.ffRanks b` is nonzero. -/
instance ParamH2OfflineFactors.instNeZeroFFZero {d dθ lmax n : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {B : ClusterTree.Box d} {pₛ pθ : ℕ}
    (F : ParamH2OfflineFactors dθ lmax X B pₛ pθ)
    (b : ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax) :
    NeZero (F.ffRanks b 0) :=
  ⟨by rw [F.ffRankZero b]; exact one_ne_zero⟩

/-- Right boundary rank `r_{b, Δ} = 1` of `F.ffRanks b` is nonzero. -/
instance ParamH2OfflineFactors.instNeZeroFFLast {d dθ lmax n : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {B : ClusterTree.Box d} {pₛ pθ : ℕ}
    (F : ParamH2OfflineFactors dθ lmax X B pₛ pθ)
    (b : ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax) :
    NeZero (F.ffRanks b (Fin.last (deltaDim d dθ))) :=
  ⟨by rw [F.ffRankLast b]; exact one_ne_zero⟩

/-- Left boundary rank `r_{b, 0} = 1` of `F.nfRanks b` is nonzero. -/
instance ParamH2OfflineFactors.instNeZeroNFZero {d dθ lmax n : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {B : ClusterTree.Box d} {pₛ pθ : ℕ}
    (F : ParamH2OfflineFactors dθ lmax X B pₛ pθ)
    (b : ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax) :
    NeZero (F.nfRanks b 0) :=
  ⟨by rw [F.nfRankZero b]; exact one_ne_zero⟩

/-- Right boundary rank `r_{b, d_θ + 1} = 1` of `F.nfRanks b` is nonzero. -/
instance ParamH2OfflineFactors.instNeZeroNFLast {d dθ lmax n : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {B : ClusterTree.Box d} {pₛ pθ : ℕ}
    (F : ParamH2OfflineFactors dθ lmax X B pₛ pθ)
    (b : ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax) :
    NeZero (F.nfRanks b (Fin.last (dθ + 1))) :=
  ⟨by rw [F.nfRankLast b]; exact one_ne_zero⟩

/-- Offline factor storage for a parametric $\mathcal{H}$-matrix (`alg:param_hmatrix_offline`):
extends `ParamH2OfflineFactors` with the precomputed Phase 3 spatial factor matrices
$\mathbf{S}_b \in \mathbb{R}^{n_\sigma \times r_{b, d}}$ and
$\mathbf{T}_b \in \mathbb{R}^{n_\tau \times r_{b, d + d_\theta}}$. -/
structure ParamHMatrixOfflineFactors {d n : ℕ} (dθ lmax : ℕ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (B : ClusterTree.Box d) (pₛ pθ : ℕ)
    extends ParamH2OfflineFactors dθ lmax X B pₛ pθ where
  /-- Precomputed offline left factor $\mathbf{S}_b \in \mathbb{R}^{n_\sigma \times r_{b, d}}$. -/
  S : (b : ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax) →
    Matrix (Fin ((ClusterTree.bisectClusterTree lmax X B).indexSet b.1).card)
      (Fin (ffRanks b ⟨d, Nat.lt_succ_of_le (le_deltaDim_of_le le_rfl)⟩)) ℝ
  /-- Precomputed offline right factor
  $\mathbf{T}_b \in \mathbb{R}^{n_\tau \times r_{b, d + d_\theta}}$. -/
  Tmat : (b : ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax) →
    Matrix (Fin ((ClusterTree.bisectClusterTree lmax X B).indexSet b.2).card)
      (Fin (ffRanks b ⟨d + dθ, Nat.lt_succ_of_le (add_add_le_deltaDim (Nat.zero_le d))⟩)) ℝ

/-- Construct parametric $\mathcal{H}$-matrix offline factors from `ParamH2OfflineFactors` by
running Phase 3 (`alg:offline`) to form $\mathbf{S}_b$ and $\mathbf{T}_b$. -/
noncomputable def ParamH2OfflineFactors.toParamHMatrixOffline {d dθ lmax n : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {B : ClusterTree.Box d} {pₛ pθ : ℕ}
    (hpₛ : 0 < pₛ) (F : ParamH2OfflineFactors dθ lmax X B pₛ pθ) :
    ParamHMatrixOfflineFactors dθ lmax X B pₛ pθ where
  toParamH2OfflineFactors := F
  S b := offlineLeftFactor X (ClusterTree.bisectClusterTree lmax X B)
    (fun ν ↦ ν.boxOf B) hpₛ b.1 (F.ffTT b)
  Tmat b := offlineRightFactor X (ClusterTree.bisectClusterTree lmax X B)
    (fun ν ↦ ν.boxOf B) hpₛ b.2 (F.ffTT b)

/-- Definitional expansion of `ParamH2OfflineFactors.toParamHMatrixOffline`. -/
theorem ParamH2OfflineFactors.toParamHMatrixOffline_def {d dθ lmax n : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {B : ClusterTree.Box d} {pₛ pθ : ℕ}
    (hpₛ : 0 < pₛ) (F : ParamH2OfflineFactors dθ lmax X B pₛ pθ) :
    F.toParamHMatrixOffline hpₛ =
      { toParamH2OfflineFactors := F
        S := fun b ↦ offlineLeftFactor X (ClusterTree.bisectClusterTree lmax X B)
          (fun ν ↦ ν.boxOf B) hpₛ b.1 (F.ffTT b)
        Tmat := fun b ↦ offlineRightFactor X (ClusterTree.bisectClusterTree lmax X B)
          (fun ν ↦ ν.boxOf B) hpₛ b.2 (F.ffTT b) } := by rfl

/-- Instantiated near-field block $\mathbf{D}_b(\vec{\theta}) =
\mathrm{reshape}(\widehat{\vec{a}}_b(\vec{\theta}), [n_\sigma, n_\tau])$
(`alg:param_h_and_h2_online`). -/
noncomputable def paramNearFieldBlock {d dθ lmax n : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {B : ClusterTree.Box d} {pₛ pθ : ℕ}
    (F : ParamH2OfflineFactors dθ lmax X B pₛ pθ) (Bθ : ClusterTree.Box dθ) (hpθ : 0 < pθ)
    (θ : EuclideanSpace ℝ (Fin dθ))
    (b : ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax) :
    Matrix
      (Fin ((ClusterTree.bisectClusterTree lmax X B).indexSet b.1).card)
      (Fin ((ClusterTree.bisectClusterTree lmax X B).indexSet b.2).card) ℝ :=
  nfBlockMat (F.nfTT b) Bθ hpθ θ

/-- Definitional expansion of `paramNearFieldBlock`. -/
theorem paramNearFieldBlock_def {d dθ lmax n : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {B : ClusterTree.Box d} {pₛ pθ : ℕ}
    (F : ParamH2OfflineFactors dθ lmax X B pₛ pθ) (Bθ : ClusterTree.Box dθ) (hpθ : 0 < pθ)
    (θ : EuclideanSpace ℝ (Fin dθ))
    (b : ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax) :
    paramNearFieldBlock F Bθ hpθ θ b = nfBlockMat (F.nfTT b) Bθ hpθ θ := by rfl

/-- Online leaf block of a parametric $\mathcal{H}$-matrix (`alg:param_h_and_h2_online`):
equals $\mathbf{S}_b \mathbf{H}_b(\vec{\theta}) \mathbf{T}_b^\top$ on far-field blocks and
$\mathbf{D}_b(\vec{\theta})$ on near-field blocks. -/
noncomputable def paramHMatrixOnlineBlock {d dθ lmax n : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {B : ClusterTree.Box d} {pₛ pθ : ℕ}
    (H : ParamHMatrixOfflineFactors dθ lmax X B pₛ pθ) (η : ℝ) (Bθ : ClusterTree.Box dθ)
    (hpθ : 0 < pθ) (θ : EuclideanSpace ℝ (Fin dθ))
    (b : ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax) :
    Matrix
      (Fin ((ClusterTree.bisectClusterTree lmax X B).indexSet b.1).card)
      (Fin ((ClusterTree.bisectClusterTree lmax X B).indexSet b.2).card) ℝ :=
  if b ∈ farFieldBlocks (lmax := lmax) B η then
    H.S b * pttkOnlineParamMat (H.ffTT b) Bθ hpθ θ * (H.Tmat b)ᵀ
  else
    paramNearFieldBlock H.toParamH2OfflineFactors Bθ hpθ θ b

/-- Definitional expansion of `paramHMatrixOnlineBlock`. -/
theorem paramHMatrixOnlineBlock_def {d dθ lmax n : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {B : ClusterTree.Box d} {pₛ pθ : ℕ}
    (H : ParamHMatrixOfflineFactors dθ lmax X B pₛ pθ) (η : ℝ) (Bθ : ClusterTree.Box dθ)
    (hpθ : 0 < pθ) (θ : EuclideanSpace ℝ (Fin dθ))
    (b : ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax) :
    paramHMatrixOnlineBlock H η Bθ hpθ θ b =
      if b ∈ farFieldBlocks (lmax := lmax) B η then
        H.S b * pttkOnlineParamMat (H.ffTT b) Bθ hpθ θ * (H.Tmat b)ᵀ
      else
        paramNearFieldBlock H.toParamH2OfflineFactors Bθ hpθ θ b := by rfl

/-- Evaluation of `paramHMatrixOnlineBlock` on a far-field block. -/
theorem paramHMatrixOnlineBlock_of_mem_farFieldBlocks {d dθ lmax n : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {B : ClusterTree.Box d} {pₛ pθ : ℕ}
    (H : ParamHMatrixOfflineFactors dθ lmax X B pₛ pθ) {η : ℝ} (Bθ : ClusterTree.Box dθ)
    (hpθ : 0 < pθ) (θ : EuclideanSpace ℝ (Fin dθ))
    {b : ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax}
    (hb : b ∈ farFieldBlocks (lmax := lmax) B η) :
    paramHMatrixOnlineBlock H η Bθ hpθ θ b =
      H.S b * pttkOnlineParamMat (H.ffTT b) Bθ hpθ θ * (H.Tmat b)ᵀ := by
  rw [paramHMatrixOnlineBlock_def, ite_eq_left_iff]
  exact fun h ↦ absurd hb h

/-- Evaluation of `paramHMatrixOnlineBlock` on a near-field block. -/
theorem paramHMatrixOnlineBlock_of_mem_nearFieldBlocks {d dθ lmax n : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {B : ClusterTree.Box d} {pₛ pθ : ℕ}
    (H : ParamHMatrixOfflineFactors dθ lmax X B pₛ pθ) {η : ℝ} (Bθ : ClusterTree.Box dθ)
    (hpθ : 0 < pθ) (θ : EuclideanSpace ℝ (Fin dθ))
    {b : ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax}
    (hb : b ∈ nearFieldBlocks (lmax := lmax) B η) :
    paramHMatrixOnlineBlock H η Bθ hpθ θ b =
      paramNearFieldBlock H.toParamH2OfflineFactors Bθ hpθ θ b := by
  have hnot : b ∉ farFieldBlocks (lmax := lmax) B η :=
    Finset.disjoint_right.mp (disjoint_farField_nearField B η) hb
  rw [paramHMatrixOnlineBlock_def, ite_eq_right_iff]
  exact fun h ↦ absurd h hnot

/-- Online assembled parametric $\mathcal{H}$-matrix $\widehat{\mathbf{K}}(\vec{\theta})$
(`alg:param_h_and_h2_online`). -/
noncomputable def paramHMatrixOnline {d dθ lmax n : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {B : ClusterTree.Box d} {pₛ pθ : ℕ}
    (H : ParamHMatrixOfflineFactors dθ lmax X B pₛ pθ) (η : ℝ) (Bθ : ClusterTree.Box dθ)
    (hpθ : 0 < pθ) (θ : EuclideanSpace ℝ (Fin dθ)) : Matrix (Fin n) (Fin n) ℝ :=
  blockAssemble lmax X B η (paramHMatrixOnlineBlock H η Bθ hpθ θ)

/-- Definitional expansion of `paramHMatrixOnline`. -/
theorem paramHMatrixOnline_def {d dθ lmax n : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {B : ClusterTree.Box d} {pₛ pθ : ℕ}
    (H : ParamHMatrixOfflineFactors dθ lmax X B pₛ pθ) (η : ℝ) (Bθ : ClusterTree.Box dθ)
    (hpθ : 0 < pθ) (θ : EuclideanSpace ℝ (Fin dθ)) :
    paramHMatrixOnline H η Bθ hpθ θ =
      blockAssemble lmax X B η (paramHMatrixOnlineBlock H η Bθ hpθ θ) := by rfl

/-- Every online-instantiated `paramHMatrixOnline` family satisfies `IsParametricHMatrix`
(`\label{def:param_h_matrix}`, `alg:param_hmatrix_offline`, `alg:param_h_and_h2_online`). -/
theorem paramHMatrixOnline_isParametricHMatrix {d dθ lmax n : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {B : ClusterTree.Box d} {pₛ pθ : ℕ}
    (H : ParamHMatrixOfflineFactors dθ lmax X B pₛ pθ) (η : ℝ) (Bθ : ClusterTree.Box dθ)
    (hpθ : 0 < pθ) (Θ : Set (EuclideanSpace ℝ (Fin dθ))) :
    IsParametricHMatrix (ClusterTree.bisectClusterTree lmax X B) B η Θ
      (paramHMatrixOnline H η Bθ hpθ) := by
  rw [isParametricHMatrix_iff]
  refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · refine ⟨_, _, H.S b, fun θ ↦ pttkOnlineParamMat (H.ffTT b) Bθ hpθ θ, H.Tmat b, fun θ _ ↦ ?_⟩
    rw [paramHMatrixOnline_def,
      submatrixBlock_blockAssemble X B η _ (farFieldBlocks_subset_blockLeaves B η hb),
      paramHMatrixOnlineBlock_of_mem_farFieldBlocks H Bθ hpθ θ hb]
  · refine ⟨fun θ ↦ paramNearFieldBlock H.toParamH2OfflineFactors Bθ hpθ θ b, fun θ _ ↦ ?_⟩
    rw [paramHMatrixOnline_def,
      submatrixBlock_blockAssemble X B η _ (nearFieldBlocks_subset_blockLeaves B η hb),
      paramHMatrixOnlineBlock_of_mem_nearFieldBlocks H Bθ hpθ θ hb]

/-- Rank bound for `paramHMatrixOnline`: for every fixed parameter `θ`, `paramHMatrixOnline` is an
$\mathcal{H}$-matrix of rank `r0` whenever every far-field block satisfies
$\min(r_{b, d}, r_{b, d + d_\theta}) \le r_0$. -/
theorem paramHMatrixOnline_isHMatrixOfRank {d dθ lmax n : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {B : ClusterTree.Box d} {pₛ pθ : ℕ}
    (H : ParamHMatrixOfflineFactors dθ lmax X B pₛ pθ) (η : ℝ) (Bθ : ClusterTree.Box dθ)
    (hpθ : 0 < pθ) (r0 : ℕ)
    (hr : ∀ b ∈ farFieldBlocks (lmax := lmax) B η,
      min (H.ffRanks b ⟨d, Nat.lt_succ_of_le (le_deltaDim_of_le le_rfl)⟩)
        (H.ffRanks b ⟨d + dθ, Nat.lt_succ_of_le (add_add_le_deltaDim (Nat.zero_le d))⟩) ≤ r0)
    (θ : EuclideanSpace ℝ (Fin dθ)) :
    IsHMatrixOfRank lmax X B η r0 (paramHMatrixOnline H η Bθ hpθ θ) := by
  rw [isHMatrixOfRank_def]
  intro b hb
  rw [paramHMatrixOnline_def,
    submatrixBlock_blockAssemble X B η _ (farFieldBlocks_subset_blockLeaves B η hb),
    paramHMatrixOnlineBlock_of_mem_farFieldBlocks H Bθ hpθ θ hb]
  rcases min_le_iff.mp (hr b hb) with hleft | hright
  · exact ((Matrix.rank_mul_le_left _ _).trans
      ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width (H.S b)))).trans hleft
  · exact ((Matrix.rank_mul_le_right _ _).trans (Matrix.rank_le_height (H.Tmat b)ᵀ)).trans hright

/-- Online parametric $\mathcal{H}^2$-matrix coupling matrix
$\mathbf{C}_b(\vec{\theta}) = \mathbf{L}_b \mathbf{H}_b(\vec{\theta}) \mathbf{R}_b^\top$. -/
noncomputable def paramH2OnlineCoupling {d dθ lmax n : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {B : ClusterTree.Box d} {pₛ pθ : ℕ}
    (F : ParamH2OfflineFactors dθ lmax X B pₛ pθ) (Bθ : ClusterTree.Box dθ) (hpθ : 0 < pθ)
    (θ : EuclideanSpace ℝ (Fin dθ))
    (b : ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax) :
    Matrix (Fin (pₛ ^ d)) (Fin (pₛ ^ d)) ℝ :=
  pttkLeftMat (F.ffTT b) * pttkOnlineParamMat (F.ffTT b) Bθ hpθ θ *
    pttkRightMatTranspose (F.ffTT b)

/-- Definitional expansion of `paramH2OnlineCoupling`. -/
theorem paramH2OnlineCoupling_def {d dθ lmax n : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {B : ClusterTree.Box d} {pₛ pθ : ℕ}
    (F : ParamH2OfflineFactors dθ lmax X B pₛ pθ) (Bθ : ClusterTree.Box dθ) (hpθ : 0 < pθ)
    (θ : EuclideanSpace ℝ (Fin dθ))
    (b : ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax) :
    paramH2OnlineCoupling F Bθ hpθ θ b =
      pttkLeftMat (F.ffTT b) * pttkOnlineParamMat (F.ffTT b) Bθ hpθ θ *
        pttkRightMatTranspose (F.ffTT b) := by rfl

/-- Online assembled parametric $\mathcal{H}^2$-matrix $\widehat{\mathbf{K}}(\vec{\theta})$
(`alg:param_h2matrix_offline`, `alg:param_h_and_h2_online`). -/
noncomputable def paramH2MatrixOnline {d dθ lmax n : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {B : ClusterTree.Box d} {pₛ pθ : ℕ}
    (hpₛ : 0 < pₛ) (F : ParamH2OfflineFactors dθ lmax X B pₛ pθ) (η : ℝ) (Bθ : ClusterTree.Box dθ)
    (hpθ : 0 < pθ) (θ : EuclideanSpace ℝ (Fin dθ)) : Matrix (Fin n) (Fin n) ℝ :=
  blockAssemble lmax X B η
    (h2Block X B η pₛ hpₛ (paramH2OnlineCoupling F Bθ hpθ θ) (paramNearFieldBlock F Bθ hpθ θ))

/-- Definitional expansion of `paramH2MatrixOnline`. -/
theorem paramH2MatrixOnline_def {d dθ lmax n : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {B : ClusterTree.Box d} {pₛ pθ : ℕ}
    (hpₛ : 0 < pₛ) (F : ParamH2OfflineFactors dθ lmax X B pₛ pθ) (η : ℝ) (Bθ : ClusterTree.Box dθ)
    (hpθ : 0 < pθ) (θ : EuclideanSpace ℝ (Fin dθ)) :
    paramH2MatrixOnline hpₛ F η Bθ hpθ θ =
      blockAssemble lmax X B η
        (h2Block X B η pₛ hpₛ (paramH2OnlineCoupling F Bθ hpθ θ)
          (paramNearFieldBlock F Bθ hpθ θ)) := by rfl

/-- **Exact equivalence of parametric $\mathcal{H}$- and $\mathcal{H}^2$-matrix online
instantiations**: assembling via $\mathcal{H}^2$ cluster bases and coupling matrices
$\mathbf{C}_b(\vec{\theta})$ yields the exact same global matrix as assembling via Phase 3
factors $\mathbf{S}_b \mathbf{H}_b(\vec{\theta}) \mathbf{T}_b^\top$. -/
theorem paramH2MatrixOnline_eq_paramHMatrixOnline {d dθ lmax n : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {B : ClusterTree.Box d} {pₛ pθ : ℕ}
    (hpₛ : 0 < pₛ) (F : ParamH2OfflineFactors dθ lmax X B pₛ pθ) (η : ℝ) (Bθ : ClusterTree.Box dθ)
    (hpθ : 0 < pθ) (θ : EuclideanSpace ℝ (Fin dθ)) :
    paramH2MatrixOnline hpₛ F η Bθ hpθ θ =
      paramHMatrixOnline (F.toParamHMatrixOffline hpₛ) η Bθ hpθ θ := by
  rw [paramH2MatrixOnline_def, paramHMatrixOnline_def]
  congr 1; funext b
  rw [h2Block_def, paramHMatrixOnlineBlock_def]
  split_ifs
  · rw [paramH2OnlineCoupling_def, ParamH2OfflineFactors.toParamHMatrixOffline_def]
    exact (offlinePhase3_eq X (ClusterTree.bisectClusterTree lmax X B) (fun ν ↦ ν.boxOf B)
      Bθ hpₛ hpθ b.1 b.2 (F.ffTT b) θ).symm
  · rfl

/-- Every online-instantiated `paramH2MatrixOnline` family satisfies `IsParametricH2Matrix`
(`\label{def:param_h2_matrix}`, `alg:param_h2matrix_offline`, `alg:param_h_and_h2_online`). -/
theorem paramH2MatrixOnline_isParametricH2Matrix {d dθ lmax n : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {B : ClusterTree.Box d} {pₛ pθ : ℕ}
    (hpₛ : 0 < pₛ) (F : ParamH2OfflineFactors dθ lmax X B pₛ pθ) (η : ℝ) (Bθ : ClusterTree.Box dθ)
    (hpθ : 0 < pθ) (Θ : Set (EuclideanSpace ℝ (Fin dθ))) :
    IsParametricH2Matrix X (ClusterTree.bisectClusterTree lmax X B) B η pₛ hpₛ Θ
      (paramH2MatrixOnline hpₛ F η Bθ hpθ) := by
  rw [isParametricH2Matrix_iff]
  refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · refine ⟨fun θ ↦ paramH2OnlineCoupling F Bθ hpθ θ b, fun θ _ ↦ ?_⟩
    rw [paramH2MatrixOnline_def,
      submatrixBlock_blockAssemble X B η _ (farFieldBlocks_subset_blockLeaves B η hb),
      h2Block_of_mem_farFieldBlocks X B η pₛ hpₛ _ _ hb]
  · refine ⟨fun θ ↦ paramNearFieldBlock F Bθ hpθ θ b, fun θ _ ↦ ?_⟩
    rw [paramH2MatrixOnline_def,
      submatrixBlock_blockAssemble X B η _ (nearFieldBlocks_subset_blockLeaves B η hb),
      h2Block_of_mem_nearFieldBlocks X B η pₛ hpₛ _ _ hb]

/-- Every fixed-parameter instantiation of `paramH2MatrixOnline` is an $\mathcal{H}$-matrix of
rank `pₛ ^ d`. -/
theorem paramH2MatrixOnline_isHMatrixOfRank {d dθ lmax n : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {B : ClusterTree.Box d} {pₛ pθ : ℕ}
    (hpₛ : 0 < pₛ) (F : ParamH2OfflineFactors dθ lmax X B pₛ pθ) (η : ℝ) (Bθ : ClusterTree.Box dθ)
    (hpθ : 0 < pθ) (θ : EuclideanSpace ℝ (Fin dθ)) :
    IsHMatrixOfRank lmax X B η (pₛ ^ d) (paramH2MatrixOnline hpₛ F η Bθ hpθ θ) := by
  rw [paramH2MatrixOnline_def]
  exact blockAssemble_h2_isHMatrixOfRank X B η pₛ hpₛ _ _

/-- Exact far-field kernel-interpolant recovery: whenever `(F.ffTT b).eval` equals `pttkTensor`,
the `b`-submatrix of `paramH2MatrixOnline` (and hence `paramHMatrixOnline`) reproduces
$\phi^{(\sigma \times \tau)}(\mathbf{x}_{\sigma, i}, \mathbf{x}_{\tau, j}; \vec{\theta})$
entrywise. -/
theorem paramH2MatrixOnline_farField_eq_phiInterp {d dθ lmax n : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {B : ClusterTree.Box d} {pₛ pθ : ℕ}
    (hpₛ : 0 < pₛ) (F : ParamH2OfflineFactors dθ lmax X B pₛ pθ) (η : ℝ) (Bθ : ClusterTree.Box dθ)
    (hpθ : 0 < pθ)
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin dθ) → ℝ)
    {b : ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax}
    (hb : b ∈ farFieldBlocks (lmax := lmax) B η)
    (hff : (F.ffTT b).eval = pttkTensor κ (b.1.boxOf B) (b.2.boxOf B) Bθ pₛ pθ hpₛ hpθ)
    (θ : EuclideanSpace ℝ (Fin dθ))
    (i : Fin ((ClusterTree.bisectClusterTree lmax X B).indexSet b.1).card)
    (j : Fin ((ClusterTree.bisectClusterTree lmax X B).indexSet b.2).card) :
    submatrixBlock (paramH2MatrixOnline hpₛ F η Bθ hpθ θ)
        (clusterIndexEmb (ClusterTree.bisectClusterTree lmax X B) b.1)
        (clusterIndexEmb (ClusterTree.bisectClusterTree lmax X B) b.2) i j =
      phiInterp κ (b.1.boxOf B) (b.2.boxOf B) Bθ pₛ pθ hpₛ hpθ
        (clusterPoints X (ClusterTree.bisectClusterTree lmax X B) b.1 i)
        (clusterPoints X (ClusterTree.bisectClusterTree lmax X B) b.2 j) θ := by
  rw [paramH2MatrixOnline_def,
    submatrixBlock_blockAssemble X B η _ (farFieldBlocks_subset_blockLeaves B η hb),
    h2Block_of_mem_farFieldBlocks X B η pₛ hpₛ _ _ hb, paramH2OnlineCoupling_def]
  exact phiInterp_eq_clusterBasis_mul_pttk κ X (ClusterTree.bisectClusterTree lmax X B)
    (fun ν ↦ ν.boxOf B) Bθ pₛ pθ hpₛ hpθ b.1 b.2 (F.ffTT b) hff θ i j

/-- Exact near-field kernel-interpolant recovery: whenever `(F.nfTT b).eval` equals `nfTensor`,
the `b`-submatrix of `paramH2MatrixOnline` (and hence `paramHMatrixOnline`) reproduces
$\psi(\mathbf{x}_{\sigma, i}, \mathbf{x}_{\tau, j}; \vec{\theta})$ entrywise. -/
theorem paramH2MatrixOnline_nearField_eq_psiInterp {d dθ lmax n : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {B : ClusterTree.Box d} {pₛ pθ : ℕ}
    (hpₛ : 0 < pₛ) (F : ParamH2OfflineFactors dθ lmax X B pₛ pθ) (η : ℝ) (Bθ : ClusterTree.Box dθ)
    (hpθ : 0 < pθ)
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin dθ) → ℝ)
    {b : ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax}
    (hb : b ∈ nearFieldBlocks (lmax := lmax) B η)
    (hnf : (F.nfTT b).eval =
      nfTensor κ X (ClusterTree.bisectClusterTree lmax X B) Bθ pθ hpθ b.1 b.2)
    (θ : EuclideanSpace ℝ (Fin dθ))
    (i : Fin ((ClusterTree.bisectClusterTree lmax X B).indexSet b.1).card)
    (j : Fin ((ClusterTree.bisectClusterTree lmax X B).indexSet b.2).card) :
    submatrixBlock (paramH2MatrixOnline hpₛ F η Bθ hpθ θ)
        (clusterIndexEmb (ClusterTree.bisectClusterTree lmax X B) b.1)
        (clusterIndexEmb (ClusterTree.bisectClusterTree lmax X B) b.2) i j =
      psiInterp κ Bθ pθ hpθ
        (clusterPoints X (ClusterTree.bisectClusterTree lmax X B) b.1 i)
        (clusterPoints X (ClusterTree.bisectClusterTree lmax X B) b.2 j) θ := by
  rw [paramH2MatrixOnline_def,
    submatrixBlock_blockAssemble X B η _ (nearFieldBlocks_subset_blockLeaves B η hb),
    h2Block_of_mem_nearFieldBlocks X B η pₛ hpₛ _ _ hb, paramNearFieldBlock_def]
  exact nfBlockMat_eq_psiInterp κ X (ClusterTree.bisectClusterTree lmax X B)
    Bθ pθ hpθ b.1 b.2 (F.nfTT b) hnf θ i j

end Pipelines

/-! ### 2. Parametric $\mathcal{H}$-Matrix MVM (Section 4.5.1) -/

section ParametricHMatrixMVM

/-- Parametric $\mathcal{H}$-matrix–vector multiplication: accumulates
$\mathbf{S}_b (\mathbf{H}_b(\bar{\vec{\theta}}) (\mathbf{T}_b^\top \vec{x}|_{I_\tau}))$ over
far-field blocks and $\mathbf{D}_b(\bar{\vec{\theta}}) \vec{x}|_{I_\tau}$ over near-field
blocks. -/
noncomputable def paramHMatrixMVM {d dθ lmax n : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {B : ClusterTree.Box d} {pₛ pθ : ℕ}
    (H : ParamHMatrixOfflineFactors dθ lmax X B pₛ pθ) (η : ℝ) (Bθ : ClusterTree.Box dθ)
    (hpθ : 0 < pθ) (θ : EuclideanSpace ℝ (Fin dθ)) (x : Fin n → ℝ) : Fin n → ℝ :=
  let T := ClusterTree.bisectClusterTree lmax X B
  (∑ b ∈ farFieldBlocks (lmax := lmax) B η,
    scatterBlockVec T b.1
      (H.S b *ᵥ (pttkOnlineParamMat (H.ffTT b) Bθ hpθ θ *ᵥ
        ((H.Tmat b)ᵀ *ᵥ vecRestrict T b.2 x)))) +
  (∑ b ∈ nearFieldBlocks (lmax := lmax) B η,
    scatterBlockVec T b.1
      (paramNearFieldBlock H.toParamH2OfflineFactors Bθ hpθ θ b *ᵥ vecRestrict T b.2 x))

/-- Definitional expansion of `paramHMatrixMVM`. -/
theorem paramHMatrixMVM_def {d dθ lmax n : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {B : ClusterTree.Box d} {pₛ pθ : ℕ}
    (H : ParamHMatrixOfflineFactors dθ lmax X B pₛ pθ) (η : ℝ) (Bθ : ClusterTree.Box dθ)
    (hpθ : 0 < pθ) (θ : EuclideanSpace ℝ (Fin dθ)) (x : Fin n → ℝ) :
    paramHMatrixMVM H η Bθ hpθ θ x =
      (∑ b ∈ farFieldBlocks (lmax := lmax) B η,
        scatterBlockVec (ClusterTree.bisectClusterTree lmax X B) b.1
          (H.S b *ᵥ (pttkOnlineParamMat (H.ffTT b) Bθ hpθ θ *ᵥ
            ((H.Tmat b)ᵀ *ᵥ
              vecRestrict (ClusterTree.bisectClusterTree lmax X B) b.2 x)))) +
      (∑ b ∈ nearFieldBlocks (lmax := lmax) B η,
        scatterBlockVec (ClusterTree.bisectClusterTree lmax X B) b.1
          (paramNearFieldBlock H.toParamH2OfflineFactors Bθ hpθ θ b *ᵥ
            vecRestrict (ClusterTree.bisectClusterTree lmax X B) b.2 x)) := by rfl

/-- **Correctness of parametric $\mathcal{H}$-matrix MVM**: `paramHMatrixMVM` equals
matrix-vector multiplication by `paramHMatrixOnline`. -/
theorem paramHMatrixMVM_eq_mulVec {d dθ lmax n : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {B : ClusterTree.Box d} {pₛ pθ : ℕ}
    (H : ParamHMatrixOfflineFactors dθ lmax X B pₛ pθ) (η : ℝ) (Bθ : ClusterTree.Box dθ)
    (hpθ : 0 < pθ) (θ : EuclideanSpace ℝ (Fin dθ)) (x : Fin n → ℝ) :
    paramHMatrixMVM H η Bθ hpθ θ x = paramHMatrixOnline H η Bθ hpθ θ *ᵥ x := by
  rw [paramHMatrixMVM_def, paramHMatrixOnline_def, blockAssemble_mulVec, blockLeaves_eq_union,
    Finset.sum_union (disjoint_farField_nearField B η)]
  congr 1
  · refine Finset.sum_congr rfl fun b hb ↦ ?_
    rw [paramHMatrixOnlineBlock_of_mem_farFieldBlocks H Bθ hpθ θ hb, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec]
  · refine Finset.sum_congr rfl fun b hb ↦ ?_
    rw [paramHMatrixOnlineBlock_of_mem_nearFieldBlocks H Bθ hpθ θ hb]

end ParametricHMatrixMVM

/-! ### 3. Comparison Method: $\mathcal{H}^2$-HCA (Section 8.7.2) -/

section H2HCA

/-- Factor storage for the $\mathcal{H}^2$-HCA comparison method:
for each far-field block cluster `b = (σ, τ)`, stores an inner ACA rank `acaRank b` (`t_b`) and
low-rank coupling factors `Xfac b, Yfac b ∈ ℝ^{p_s^d × t_b}` approximating the coupling matrix
$\mathbf{W}_b \approx \mathbf{X}_b \mathbf{Y}_b^\top$, together with near-field blocks `D b`. -/
structure H2HCAFactors {d n : ℕ} (lmax : ℕ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (B : ClusterTree.Box d) (pₛ : ℕ) where
  /-- Inner ACA rank `t_b` for each block cluster `b = (σ, τ)`. -/
  acaRank : ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax → ℕ
  /-- Left ACA coupling factor $\mathbf{X}_b \in \mathbb{R}^{p_s^d \times t_b}$. -/
  Xfac : (b : ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax) →
    Matrix (Fin (pₛ ^ d)) (Fin (acaRank b)) ℝ
  /-- Right ACA coupling factor $\mathbf{Y}_b \in \mathbb{R}^{p_s^d \times t_b}$ (applied via
  transpose $\mathbf{Y}_b^\top$). -/
  Yfac : (b : ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax) →
    Matrix (Fin (pₛ ^ d)) (Fin (acaRank b)) ℝ
  /-- Dense near-field block matrix $\mathbf{D}_b \in \mathbb{R}^{n_\sigma \times n_\tau}$. -/
  D : (b : ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax) →
    Matrix (Fin ((ClusterTree.bisectClusterTree lmax X B).indexSet b.1).card)
      (Fin ((ClusterTree.bisectClusterTree lmax X B).indexSet b.2).card) ℝ

/-- ACA-compressed $\mathcal{H}^2$-HCA coupling matrix
$\mathbf{X}_b \mathbf{Y}_b^\top \in \mathbb{R}^{p_s^d \times p_s^d}$. -/
noncomputable def H2HCAFactors.couplingMat {d lmax n : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {B : ClusterTree.Box d} {pₛ : ℕ}
    (F : H2HCAFactors lmax X B pₛ)
    (b : ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax) :
    Matrix (Fin (pₛ ^ d)) (Fin (pₛ ^ d)) ℝ :=
  F.Xfac b * (F.Yfac b)ᵀ

/-- Definitional expansion of `H2HCAFactors.couplingMat`. -/
theorem H2HCAFactors.couplingMat_def {d lmax n : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {B : ClusterTree.Box d} {pₛ : ℕ}
    (F : H2HCAFactors lmax X B pₛ)
    (b : ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax) :
    F.couplingMat b = F.Xfac b * (F.Yfac b)ᵀ := by rfl

/-- Factorized matrix-vector product `F.couplingMat b *ᵥ v = F.Xfac b *ᵥ ((F.Yfac b)ᵀ *ᵥ v)`
for a compressed $\mathcal{H}^2$-HCA coupling block. -/
theorem H2HCAFactors.couplingMat_mulVec {d lmax n : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {B : ClusterTree.Box d} {pₛ : ℕ}
    (F : H2HCAFactors lmax X B pₛ)
    (b : ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax)
    (v : Fin (pₛ ^ d) → ℝ) :
    F.couplingMat b *ᵥ v = F.Xfac b *ᵥ ((F.Yfac b)ᵀ *ᵥ v) := by
  rw [H2HCAFactors.couplingMat_def, Matrix.mulVec_mulVec]

/-- Global $\mathcal{H}^2$-HCA matrix assembled from the nested cluster bases $\mathbf{U}_\sigma$,
ACA-compressed coupling matrices `F.couplingMat`, and near-field blocks `F.D`. -/
noncomputable def H2HCAFactors.toMatrix {d lmax n : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {B : ClusterTree.Box d} {pₛ : ℕ}
    (F : H2HCAFactors lmax X B pₛ) (η : ℝ) (hpₛ : 0 < pₛ) : Matrix (Fin n) (Fin n) ℝ :=
  blockAssemble lmax X B η (h2Block X B η pₛ hpₛ F.couplingMat F.D)

/-- Definitional expansion of `H2HCAFactors.toMatrix`. -/
theorem H2HCAFactors.toMatrix_def {d lmax n : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {B : ClusterTree.Box d} {pₛ : ℕ}
    (F : H2HCAFactors lmax X B pₛ) (η : ℝ) (hpₛ : 0 < pₛ) :
    F.toMatrix η hpₛ =
      blockAssemble lmax X B η (h2Block X B η pₛ hpₛ F.couplingMat F.D) := by rfl

/-- Every assembled $\mathcal{H}^2$-HCA matrix whose far-field ACA ranks satisfy
`F.acaRank b ≤ r0` is an $\mathcal{H}$-matrix of rank `min (pₛ ^ d) r0`. -/
theorem H2HCAFactors.toMatrix_isHMatrixOfRank {d lmax n : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {B : ClusterTree.Box d} {pₛ : ℕ}
    (F : H2HCAFactors lmax X B pₛ) (η : ℝ) (hpₛ : 0 < pₛ) (r0 : ℕ)
    (hr : ∀ b ∈ farFieldBlocks (lmax := lmax) B η, F.acaRank b ≤ r0) :
    IsHMatrixOfRank lmax X B η (min (pₛ ^ d) r0) (F.toMatrix η hpₛ) := by
  rw [isHMatrixOfRank_def]
  intro b hb
  rw [H2HCAFactors.toMatrix_def,
    submatrixBlock_blockAssemble X B η _ (farFieldBlocks_subset_blockLeaves B η hb),
    h2Block_of_mem_farFieldBlocks X B η pₛ hpₛ _ _ hb, H2HCAFactors.couplingMat_def]
  refine le_min ?_ ?_
  · exact (Matrix.rank_mul_le_left _ _).trans
      ((Matrix.rank_mul_le_right _ _).trans (Matrix.rank_le_width (F.Xfac b * (F.Yfac b)ᵀ)))
  · exact (Matrix.rank_mul_le_left _ _).trans
      ((Matrix.rank_mul_le_right _ _).trans
        (((Matrix.rank_mul_le_left (F.Xfac b) (F.Yfac b)ᵀ).trans
          (Matrix.rank_le_width (F.Xfac b))).trans (hr b hb)))

/-- **Correctness of $\mathcal{H}^2$-HCA MVM**: running the three-stage $\mathcal{H}^2$ MVM
`h2MatrixMVMWith` with the ACA-compressed coupling matrices `F.couplingMat` and near-field blocks
`F.D` equals matrix-vector multiplication by `F.toMatrix η hpₛ`. -/
theorem H2HCAFactors.mvm_eq_mulVec {d lmax n : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {B : ClusterTree.Box d} {pₛ : ℕ}
    (F : H2HCAFactors lmax X B pₛ) (hB : ∀ k : Fin d, B.lo k < B.hi k)
    (η : ℝ) (hpₛ : 0 < pₛ) (x : Fin n → ℝ) :
    h2MatrixMVMWith X B η pₛ hpₛ F.couplingMat F.D x = F.toMatrix η hpₛ *ᵥ x := by
  rw [H2HCAFactors.toMatrix_def, h2MatrixMVMWith_eq_mulVec X B η pₛ hpₛ F.couplingMat F.D hB]

end H2HCA

end Papers.arxiv_2511_03109
