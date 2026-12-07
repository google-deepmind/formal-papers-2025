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

public import Papers.arxiv_2511_03109.ClusterBasis
public import Papers.arxiv_2511_03109.BlockClusterTree

/-!
# Parametric Hierarchical Matrices and the PTTK Method

Formalization of `main_draft.tex` (`arXiv:2511.03109v2`,
*Parametric Hierarchical Matrix Approximations to Kernel Matrices*), Sections 4.1–4.2 and 8.4,
under standard Lean axioms:

1. **Parametric $\mathcal{H}$- and $\mathcal{H}^2$-matrices**: `IsParametricHMatrix`,
`IsParametricH2Matrix`, and
   `IsParametricH2Matrix.isParametricHMatrix`.
2. **Parametric vectors and PTTK coefficient tensors**:
   `paramVec`, `pttkModeDims`, `pttkTensor`, and `pttkContractedTensor`.
3. **Far-field PTTK factorization and online stage**:
   `pttkOnlineParamMat`, `pttkLeftMat`, `pttkRightMatTranspose`, `pttk_factorization_eq`, and
   `phiInterp_eq_clusterBasis_mul_pttk`.
4. **Offline Phase 3 recurrences**: `offlineLeftFactor`,
   `offlineRightFactor`, `offlineLeftFactor_eq`, `offlineRightFactor_eq`, and `offlinePhase3_eq`.

## Main declarations

* `Papers.arxiv_2511_03109.IsParametricHMatrix`,
  `Papers.arxiv_2511_03109.IsParametricH2Matrix`,
  `Papers.arxiv_2511_03109.IsParametricH2Matrix.isParametricHMatrix`.
* `Papers.arxiv_2511_03109.paramVec`, `Papers.arxiv_2511_03109.pttkModeDims`,
  `Papers.arxiv_2511_03109.pttkTensor`, `Papers.arxiv_2511_03109.pttkContractedTensor`,
  `Papers.arxiv_2511_03109.pttkOnlineParamMat`, `Papers.arxiv_2511_03109.pttkLeftMat`,
  `Papers.arxiv_2511_03109.pttkRightMatTranspose`,
  `Papers.arxiv_2511_03109.pttk_factorization_eq`,
  `Papers.arxiv_2511_03109.phiInterp_eq_clusterBasis_mul_pttk`.
* `Papers.arxiv_2511_03109.offlineLeftFactor`, `Papers.arxiv_2511_03109.offlineRightFactor`,
  `Papers.arxiv_2511_03109.offlineLeftFactor_eq`,
  `Papers.arxiv_2511_03109.offlineRightFactor_eq`, `Papers.arxiv_2511_03109.offlinePhase3_eq`.

## Source correspondence

Corresponds to `main_draft.tex` (`arXiv:2511.03109v2`):
* Section 4.1:
  `IsParametricHMatrix`, `IsParametricH2Matrix`.
* Section 4.2 and
  Appendix: `paramVec`, `pttkTensor`, `pttkContractedTensor`, `pttkOnlineParamMat`,
  `pttkLeftMat`, `pttkRightMatTranspose`, `pttk_factorization_eq`,
  `phiInterp_eq_clusterBasis_mul_pttk`, `offlineLeftFactor`, `offlineRightFactor`,
  `offlinePhase3_eq`.

## Formalization Notes

In `main_draft.tex` Section 4.2.1 (`\label{eqn:ff_h2_approx}`, line 619) and Section 4.3.2
(line 845), the display writes `R_b` instead of `R_b^\top` in
`\mathbf{U}_\sigma (\mathbf{L}_b \mathbf{H}_b(\vec{\theta}) \mathbf{R}_b) \mathbf{U}_\tau^\top`;
the coupling matrix definition on line 621, the online MVM display on line 838, and Section 8.4
(lines 1768, 1785, 1789) all use `R_b^\top`, which is adopted throughout this formalization.
-/

public section

namespace Papers.arxiv_2511_03109

open scoped Matrix Kronecker

/-! ### 1. Parametric H-Matrices and Parametric H2-Matrices -/

/-- A parametric matrix family `Khat : EuclideanSpace ℝ (Fin dθ) → Matrix (Fin n) (Fin n) ℝ`
is a *parametric $\mathcal{H}$-matrix* over parameter domain `Θ`,
cluster tree `T`, and block cluster tree `(farFieldBlocks B η, nearFieldBlocks B η)` if every
far-field block admits a factorization $\mathbf{S}_b \mathbf{H}_b(\vec{\theta}) \mathbf{T}_b^\top$
with parameter-independent factors $\mathbf{S}_b, \mathbf{T}_b$ and every near-field block
equals a parametric matrix $\mathbf{D}_b(\vec{\theta})$. -/
def IsParametricHMatrix {d dθ lmax n : ℕ}
    (T : ClusterTree.Tree (Fin n) (ClusterTree.DyadicNode d lmax)) (B : ClusterTree.Box d) (η : ℝ)
    (Θ : Set (EuclideanSpace ℝ (Fin dθ)))
    (Khat : EuclideanSpace ℝ (Fin dθ) → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ b ∈ farFieldBlocks (lmax := lmax) B η,
    ∃ (s t : ℕ) (S : Matrix (Fin (T.indexSet b.1).card) (Fin s) ℝ)
      (H : EuclideanSpace ℝ (Fin dθ) → Matrix (Fin s) (Fin t) ℝ)
      (Tmat : Matrix (Fin (T.indexSet b.2).card) (Fin t) ℝ), ∀ θ ∈ Θ,
      submatrixBlock (Khat θ) (clusterIndexEmb T b.1) (clusterIndexEmb T b.2) = S * H θ * Tmatᵀ)
  ∧ (∀ b ∈ nearFieldBlocks (lmax := lmax) B η,
    ∃ D : EuclideanSpace ℝ (Fin dθ) →
      Matrix (Fin (T.indexSet b.1).card) (Fin (T.indexSet b.2).card) ℝ, ∀ θ ∈ Θ,
      submatrixBlock (Khat θ) (clusterIndexEmb T b.1) (clusterIndexEmb T b.2) = D θ)

/-- Definitional expansion of `IsParametricHMatrix`. -/
theorem isParametricHMatrix_def {d dθ lmax n : ℕ}
    (T : ClusterTree.Tree (Fin n) (ClusterTree.DyadicNode d lmax)) (B : ClusterTree.Box d) (η : ℝ)
    (Θ : Set (EuclideanSpace ℝ (Fin dθ)))
    (Khat : EuclideanSpace ℝ (Fin dθ) → Matrix (Fin n) (Fin n) ℝ) :
    IsParametricHMatrix T B η Θ Khat = ((∀ b ∈ farFieldBlocks (lmax := lmax) B η,
      ∃ (s t : ℕ) (S : Matrix (Fin (T.indexSet b.1).card) (Fin s) ℝ)
        (H : EuclideanSpace ℝ (Fin dθ) → Matrix (Fin s) (Fin t) ℝ)
        (Tmat : Matrix (Fin (T.indexSet b.2).card) (Fin t) ℝ), ∀ θ ∈ Θ,
        submatrixBlock (Khat θ) (clusterIndexEmb T b.1) (clusterIndexEmb T b.2) = S * H θ * Tmatᵀ)
      ∧ (∀ b ∈ nearFieldBlocks (lmax := lmax) B η, ∃ D : EuclideanSpace ℝ (Fin dθ) →
        Matrix (Fin (T.indexSet b.1).card) (Fin (T.indexSet b.2).card) ℝ, ∀ θ ∈ Θ,
        submatrixBlock (Khat θ) (clusterIndexEmb T b.1) (clusterIndexEmb T b.2) = D θ)) := by rfl

/-- Iff expansion of `IsParametricHMatrix`. -/
theorem isParametricHMatrix_iff {d dθ lmax n : ℕ}
    (T : ClusterTree.Tree (Fin n) (ClusterTree.DyadicNode d lmax)) (B : ClusterTree.Box d) (η : ℝ)
    (Θ : Set (EuclideanSpace ℝ (Fin dθ)))
    (Khat : EuclideanSpace ℝ (Fin dθ) → Matrix (Fin n) (Fin n) ℝ) :
    IsParametricHMatrix T B η Θ Khat ↔ (∀ b ∈ farFieldBlocks (lmax := lmax) B η,
      ∃ (s t : ℕ) (S : Matrix (Fin (T.indexSet b.1).card) (Fin s) ℝ)
        (H : EuclideanSpace ℝ (Fin dθ) → Matrix (Fin s) (Fin t) ℝ)
        (Tmat : Matrix (Fin (T.indexSet b.2).card) (Fin t) ℝ), ∀ θ ∈ Θ,
        submatrixBlock (Khat θ) (clusterIndexEmb T b.1) (clusterIndexEmb T b.2) = S * H θ * Tmatᵀ)
      ∧ (∀ b ∈ nearFieldBlocks (lmax := lmax) B η, ∃ D : EuclideanSpace ℝ (Fin dθ) →
        Matrix (Fin (T.indexSet b.1).card) (Fin (T.indexSet b.2).card) ℝ, ∀ θ ∈ Θ,
        submatrixBlock (Khat θ) (clusterIndexEmb T b.1) (clusterIndexEmb T b.2) = D θ) := by
  exact Iff.rfl

/-- A parametric matrix family `Khat` is a *parametric $\mathcal{H}^2$-matrix* with respect to
`clusterBasis X T (fun σ ↦ σ.boxOf B) pₛ hpₛ`
if every far-field block equals $\mathbf{U}_\sigma \mathbf{C}_b(\vec{\theta}) \mathbf{U}_\tau^\top$
and every near-field block equals a parametric matrix $\mathbf{D}_b(\vec{\theta})$. -/
def IsParametricH2Matrix {d dθ lmax n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (T : ClusterTree.Tree (Fin n) (ClusterTree.DyadicNode d lmax)) (B : ClusterTree.Box d)
    (η : ℝ) (pₛ : ℕ) (hpₛ : 0 < pₛ) (Θ : Set (EuclideanSpace ℝ (Fin dθ)))
    (Khat : EuclideanSpace ℝ (Fin dθ) → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ b ∈ farFieldBlocks (lmax := lmax) B η,
    ∃ C : EuclideanSpace ℝ (Fin dθ) → Matrix (Fin (pₛ ^ d)) (Fin (pₛ ^ d)) ℝ, ∀ θ ∈ Θ,
      submatrixBlock (Khat θ) (clusterIndexEmb T b.1) (clusterIndexEmb T b.2) =
        clusterBasis X T (fun σ ↦ σ.boxOf B) pₛ hpₛ b.1 * C θ *
          (clusterBasis X T (fun σ ↦ σ.boxOf B) pₛ hpₛ b.2)ᵀ)
  ∧ (∀ b ∈ nearFieldBlocks (lmax := lmax) B η, ∃ D : EuclideanSpace ℝ (Fin dθ) →
      Matrix (Fin (T.indexSet b.1).card) (Fin (T.indexSet b.2).card) ℝ, ∀ θ ∈ Θ,
      submatrixBlock (Khat θ) (clusterIndexEmb T b.1) (clusterIndexEmb T b.2) = D θ)

/-- Definitional expansion of `IsParametricH2Matrix`. -/
theorem isParametricH2Matrix_def {d dθ lmax n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (T : ClusterTree.Tree (Fin n) (ClusterTree.DyadicNode d lmax)) (B : ClusterTree.Box d)
    (η : ℝ) (pₛ : ℕ) (hpₛ : 0 < pₛ) (Θ : Set (EuclideanSpace ℝ (Fin dθ)))
    (Khat : EuclideanSpace ℝ (Fin dθ) → Matrix (Fin n) (Fin n) ℝ) :
    IsParametricH2Matrix X T B η pₛ hpₛ Θ Khat = ((∀ b ∈ farFieldBlocks (lmax := lmax) B η,
      ∃ C : EuclideanSpace ℝ (Fin dθ) → Matrix (Fin (pₛ ^ d)) (Fin (pₛ ^ d)) ℝ, ∀ θ ∈ Θ,
        submatrixBlock (Khat θ) (clusterIndexEmb T b.1) (clusterIndexEmb T b.2) =
          clusterBasis X T (fun σ ↦ σ.boxOf B) pₛ hpₛ b.1 * C θ *
            (clusterBasis X T (fun σ ↦ σ.boxOf B) pₛ hpₛ b.2)ᵀ) ∧
      (∀ b ∈ nearFieldBlocks (lmax := lmax) B η, ∃ D : EuclideanSpace ℝ (Fin dθ) →
        Matrix (Fin (T.indexSet b.1).card) (Fin (T.indexSet b.2).card) ℝ, ∀ θ ∈ Θ,
        submatrixBlock (Khat θ) (clusterIndexEmb T b.1) (clusterIndexEmb T b.2) = D θ)) := by rfl

/-- Iff expansion of `IsParametricH2Matrix`. -/
theorem isParametricH2Matrix_iff {d dθ lmax n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (T : ClusterTree.Tree (Fin n) (ClusterTree.DyadicNode d lmax)) (B : ClusterTree.Box d)
    (η : ℝ) (pₛ : ℕ) (hpₛ : 0 < pₛ) (Θ : Set (EuclideanSpace ℝ (Fin dθ)))
    (Khat : EuclideanSpace ℝ (Fin dθ) → Matrix (Fin n) (Fin n) ℝ) :
    IsParametricH2Matrix X T B η pₛ hpₛ Θ Khat ↔ (∀ b ∈ farFieldBlocks (lmax := lmax) B η,
      ∃ C : EuclideanSpace ℝ (Fin dθ) → Matrix (Fin (pₛ ^ d)) (Fin (pₛ ^ d)) ℝ, ∀ θ ∈ Θ,
        submatrixBlock (Khat θ) (clusterIndexEmb T b.1) (clusterIndexEmb T b.2) =
          clusterBasis X T (fun σ ↦ σ.boxOf B) pₛ hpₛ b.1 * C θ *
            (clusterBasis X T (fun σ ↦ σ.boxOf B) pₛ hpₛ b.2)ᵀ) ∧
      (∀ b ∈ nearFieldBlocks (lmax := lmax) B η, ∃ D : EuclideanSpace ℝ (Fin dθ) →
        Matrix (Fin (T.indexSet b.1).card) (Fin (T.indexSet b.2).card) ℝ, ∀ θ ∈ Θ,
        submatrixBlock (Khat θ) (clusterIndexEmb T b.1) (clusterIndexEmb T b.2) = D θ) := by
  exact Iff.rfl

/-- Every parametric $\mathcal{H}^2$-matrix is in particular a parametric $\mathcal{H}$-matrix. -/
theorem IsParametricH2Matrix.isParametricHMatrix {d dθ lmax n : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)}
    {T : ClusterTree.Tree (Fin n) (ClusterTree.DyadicNode d lmax)} {B : ClusterTree.Box d} {η : ℝ}
    {pₛ : ℕ} {hpₛ : 0 < pₛ} {Θ : Set (EuclideanSpace ℝ (Fin dθ))}
    {Khat : EuclideanSpace ℝ (Fin dθ) → Matrix (Fin n) (Fin n) ℝ}
    (h : IsParametricH2Matrix X T B η pₛ hpₛ Θ Khat) : IsParametricHMatrix T B η Θ Khat := by
  rw [isParametricH2Matrix_iff] at h; rw [isParametricHMatrix_iff]
  exact ⟨fun b hb ↦ let ⟨C, hC⟩ := h.1 b hb; ⟨pₛ ^ d, pₛ ^ d,
    clusterBasis X T (fun σ ↦ σ.boxOf B) pₛ hpₛ b.1, C,
    clusterBasis X T (fun σ ↦ σ.boxOf B) pₛ hpₛ b.2, hC⟩, h.2⟩

/-! ### 2. Parametric Vectors, PTTK Mode Dimensions, and Coefficient Tensors -/

/-- Parametric vector $\vec{v}_k(\theta_k) \in \mathbb{R}^{p_\theta}$ whose $i$-th entry is
$\ell_i^{(B_{\theta, k})}(\theta_k)$ (`main_draft.tex`, line 1758). -/
noncomputable def paramVec {dθ : ℕ} (Bθ : ClusterTree.Box dθ) (pθ : ℕ) (hpθ : 0 < pθ)
    (k : Fin dθ) (θk : ℝ) : Fin pθ → ℝ :=
  fun i ↦ (lagrangePoly1D (Bθ.lo k) (Bθ.hi k) pθ hpθ i).eval θk

/-- Definitional expansion of `paramVec`. -/
theorem paramVec_def {dθ : ℕ} (Bθ : ClusterTree.Box dθ) (pθ : ℕ) (hpθ : 0 < pθ)
    (k : Fin dθ) (θk : ℝ) :
    paramVec Bθ pθ hpθ k θk =
      fun i ↦ (lagrangePoly1D (Bθ.lo k) (Bθ.hi k) pθ hpθ i).eval θk := by rfl

/-- Entrywise evaluation of `paramVec`. -/
@[simp, grind =]
theorem paramVec_apply {dθ : ℕ} (Bθ : ClusterTree.Box dθ) (pθ : ℕ) (hpθ : 0 < pθ)
    (k : Fin dθ) (θk : ℝ) (i : Fin pθ) :
    paramVec Bθ pθ hpθ k θk i =
      (lagrangePoly1D (Bθ.lo k) (Bθ.hi k) pθ hpθ i).eval θk := by rfl

/-- The tensor product of `paramVec` entries across `Fin dθ` recovers `boxLagrangePoly`. -/
theorem prod_paramVec_eq_boxLagrangePoly {dθ : ℕ} (Bθ : ClusterTree.Box dθ) (pθ : ℕ)
    (hpθ : 0 < pθ) (idx : Fin dθ → Fin pθ) (θ : EuclideanSpace ℝ (Fin dθ)) :
    ∏ k : Fin dθ, paramVec Bθ pθ hpθ k (θ k) (idx k) = boxLagrangePoly Bθ pθ hpθ idx θ := by
  rw [boxLagrangePoly_def]; exact Finset.prod_congr rfl fun k _ ↦ rfl

/-- Mode dimensions of the $\Delta$-way far-field PTTK tensor $\boldsymbol{\mathcal{M}}_b$:
the first $d$ modes have size $p_s$, the middle $d_\theta$ modes have size $p_\theta$, and the
final $d$ modes have size $p_s$. -/
def pttkModeDims (d dθ pₛ pθ : ℕ) : Fin (deltaDim d dθ) → ℕ :=
  fun m ↦ if m.1 < d then pₛ else if m.1 < d + dθ then pθ else pₛ

/-- Definitional expansion of `pttkModeDims`. -/
theorem pttkModeDims_def (d dθ pₛ pθ : ℕ) :
    pttkModeDims d dθ pₛ pθ =
      fun m ↦ if m.1 < d then pₛ else if m.1 < d + dθ then pθ else pₛ := by rfl

/-- Left spatial mode dimension of `pttkModeDims`. -/
@[simp, grind =]
theorem pttkModeDims_left (d dθ pₛ pθ : ℕ) (a : Fin d) :
    pttkModeDims d dθ pₛ pθ ⟨a.1, by rw [deltaDim_def]; omega⟩ = pₛ := by
  rw [pttkModeDims_def]; simp [a.2]

/-- Parameter mode dimension of `pttkModeDims`. -/
@[simp, grind =]
theorem pttkModeDims_param (d dθ pₛ pθ : ℕ) (a : Fin dθ) :
    pttkModeDims d dθ pₛ pθ ⟨d + a.1, by rw [deltaDim_def]; omega⟩ = pθ := by
  rw [pttkModeDims_def]; simp [show ¬ d + a.1 < d by omega, show d + a.1 < d + dθ by omega]

/-- Right spatial mode dimension of `pttkModeDims`. -/
@[simp, grind =]
theorem pttkModeDims_right (d dθ pₛ pθ : ℕ) (a : Fin d) :
    pttkModeDims d dθ pₛ pθ ⟨d + dθ + a.1, by rw [deltaDim_def]; omega⟩ = pₛ := by
  rw [pttkModeDims_def]; dsimp only; split_ifs <;> first | rfl | omega

/-- Extract the left spatial multi-index from a $\Delta$-way PTTK multi-index. -/
def pttkLeftCoord {d dθ pₛ pθ : ℕ}
    (idx : (m : Fin (deltaDim d dθ)) → Fin (pttkModeDims d dθ pₛ pθ m)) (a : Fin d) : Fin pₛ :=
  Fin.cast (pttkModeDims_left d dθ pₛ pθ a) (idx ⟨a.1, by rw [deltaDim_def]; omega⟩)

/-- Extract the parameter multi-index from a $\Delta$-way PTTK multi-index. -/
def pttkParamCoord {d dθ pₛ pθ : ℕ}
    (idx : (m : Fin (deltaDim d dθ)) → Fin (pttkModeDims d dθ pₛ pθ m)) (a : Fin dθ) : Fin pθ :=
  Fin.cast (pttkModeDims_param d dθ pₛ pθ a) (idx ⟨d + a.1, by rw [deltaDim_def]; omega⟩)

/-- Extract the right spatial multi-index from a $\Delta$-way PTTK multi-index. -/
def pttkRightCoord {d dθ pₛ pθ : ℕ}
    (idx : (m : Fin (deltaDim d dθ)) → Fin (pttkModeDims d dθ pₛ pθ m)) (a : Fin d) : Fin pₛ :=
  Fin.cast (pttkModeDims_right d dθ pₛ pθ a) (idx ⟨d + dθ + a.1, by rw [deltaDim_def]; omega⟩)

/-- Assemble left spatial, parameter, and right spatial multi-indices into a $\Delta$-way
PTTK multi-index. -/
def pttkMultiIdx {d dθ pₛ pθ : ℕ}
    (i : Fin d → Fin pₛ) (k : Fin dθ → Fin pθ) (j : Fin d → Fin pₛ)
    (m : Fin (deltaDim d dθ)) : Fin (pttkModeDims d dθ pₛ pθ m) :=
  if h1 : m.1 < d then
    Fin.cast (by simp [pttkModeDims_def, h1]) (i ⟨m.1, h1⟩)
  else if h2 : m.1 < d + dθ then
    Fin.cast (by simp [pttkModeDims_def, h1, h2]) (k ⟨m.1 - d, by omega⟩)
  else
    Fin.cast (by simp [pttkModeDims_def, h1, h2])
      (j ⟨m.1 - (d + dθ), by have hm : m.1 < 2 * d + dθ := deltaDim_def d dθ ▸ m.2; omega⟩)

/-- Coordinate value of `pttkMultiIdx i k j m` across the left, parameter, and right blocks. -/
@[simp, grind =]
theorem val_pttkMultiIdx {d dθ pₛ pθ : ℕ}
    (i : Fin d → Fin pₛ) (k : Fin dθ → Fin pθ) (j : Fin d → Fin pₛ)
    (m : Fin (deltaDim d dθ)) :
    (pttkMultiIdx i k j m).1 =
      if h1 : m.1 < d then (i ⟨m.1, h1⟩).1
      else if h2 : m.1 < d + dθ then (k ⟨m.1 - d, by omega⟩).1
      else (j ⟨m.1 - (d + dθ),
        by have hm : m.1 < 2 * d + dθ := deltaDim_def d dθ ▸ m.2; omega⟩).1 := by
  dsimp only [pttkMultiIdx]; split_ifs <;> rfl

/-- Projecting left coordinates from `pttkMultiIdx i k j` recovers `i`. -/
@[simp, grind =]
theorem pttkLeftCoord_pttkMultiIdx {d dθ pₛ pθ : ℕ}
    (i : Fin d → Fin pₛ) (k : Fin dθ → Fin pθ) (j : Fin d → Fin pₛ) :
    pttkLeftCoord (pttkMultiIdx i k j) = i := by
  ext a; simp [pttkLeftCoord, pttkMultiIdx, a.2]

/-- Projecting parameter coordinates from `pttkMultiIdx i k j` recovers `k`. -/
@[simp, grind =]
theorem pttkParamCoord_pttkMultiIdx {d dθ pₛ pθ : ℕ}
    (i : Fin d → Fin pₛ) (k : Fin dθ → Fin pθ) (j : Fin d → Fin pₛ) :
    pttkParamCoord (pttkMultiIdx i k j) = k := by
  ext a; dsimp [pttkParamCoord, pttkMultiIdx]; split_ifs <;> (try omega); simp

/-- Projecting right coordinates from `pttkMultiIdx i k j` recovers `j`. -/
@[simp, grind =]
theorem pttkRightCoord_pttkMultiIdx {d dθ pₛ pθ : ℕ}
    (i : Fin d → Fin pₛ) (k : Fin dθ → Fin pθ) (j : Fin d → Fin pₛ) :
    pttkRightCoord (pttkMultiIdx i k j) = j := by
  ext a; dsimp [pttkRightCoord, pttkMultiIdx]; split_ifs <;> (try omega); simp

/-- Reassembling the three coordinate projections of `idx` recovers `idx`. -/
@[simp]
theorem pttkMultiIdx_coords {d dθ pₛ pθ : ℕ}
    (idx : (m : Fin (deltaDim d dθ)) → Fin (pttkModeDims d dθ pₛ pθ m)) :
    pttkMultiIdx (pttkLeftCoord idx) (pttkParamCoord idx) (pttkRightCoord idx) = idx := by
  ext m
  have hdd := deltaDim_def d dθ; have hm : m.1 < 2 * d + dθ := hdd ▸ m.2
  by_cases h1 : m.1 < d
  · simp [pttkMultiIdx, pttkLeftCoord, h1]
  · by_cases h2 : m.1 < d + dθ
    · have heq : (⟨d + (m.1 - d), by omega⟩ : Fin _) = m := Fin.ext (by dsimp only; omega)
      simp only [pttkMultiIdx, pttkParamCoord, h1, h2, ↓reduceDIte, Fin.val_cast]; rw [heq]
    · have heq : (⟨d + dθ + (m.1 - (d + dθ)), by omega⟩ : Fin _) = m :=
        Fin.ext (by dsimp only; omega)
      simp only [pttkMultiIdx, pttkRightCoord, h1, h2, ↓reduceDIte, Fin.val_cast]; rw [heq]

/-- Equivalence splitting $\Delta$-way PTTK multi-indices into left spatial, parameter, and
right spatial multi-indices. -/
def pttkIdxEquiv (d dθ pₛ pθ : ℕ) :
    ((Fin d → Fin pₛ) × (Fin dθ → Fin pθ) × (Fin d → Fin pₛ)) ≃
      ((m : Fin (deltaDim d dθ)) → Fin (pttkModeDims d dθ pₛ pθ m)) where
  toFun p := pttkMultiIdx p.1 p.2.1 p.2.2
  invFun idx := (pttkLeftCoord idx, pttkParamCoord idx, pttkRightCoord idx)
  left_inv p := by ext a <;> simp
  right_inv idx := pttkMultiIdx_coords idx

/-- Far-field PTTK kernel coefficient tensor $\boldsymbol{\mathcal{M}}_b$
(`main_draft.tex`, line 1731) with entries
$\kappa(\vec{\eta}_{\vec{\imath}}^{(B_\sigma)}, \vec{\eta}_{\vec{\jmath}}^{(B_\tau)};
\vec{\eta}_{\vec{k}}^{(B_\theta)})$. -/
noncomputable def pttkTensor {d dθ : ℕ}
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin dθ) → ℝ)
    (Bσ Bτ : ClusterTree.Box d) (Bθ : ClusterTree.Box dθ)
    (pₛ pθ : ℕ) (hpₛ : 0 < pₛ) (hpθ : 0 < pθ)
    (idx : (m : Fin (deltaDim d dθ)) → Fin (pttkModeDims d dθ pₛ pθ m)) : ℝ :=
  κ (boxChebNode Bσ pₛ hpₛ (pttkLeftCoord idx)) (boxChebNode Bτ pₛ hpₛ (pttkRightCoord idx))
    (boxChebNode Bθ pθ hpθ (pttkParamCoord idx))

/-- Definitional expansion of `pttkTensor`. -/
theorem pttkTensor_def {d dθ : ℕ}
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin dθ) → ℝ)
    (Bσ Bτ : ClusterTree.Box d) (Bθ : ClusterTree.Box dθ)
    (pₛ pθ : ℕ) (hpₛ : 0 < pₛ) (hpθ : 0 < pθ)
    (idx : (m : Fin (deltaDim d dθ)) → Fin (pttkModeDims d dθ pₛ pθ m)) :
    pttkTensor κ Bσ Bτ Bθ pₛ pθ hpₛ hpθ idx =
      κ (boxChebNode Bσ pₛ hpₛ (pttkLeftCoord idx)) (boxChebNode Bτ pₛ hpₛ (pttkRightCoord idx))
        (boxChebNode Bθ pθ hpθ (pttkParamCoord idx)) := by rfl

/-- Evaluation of `pttkTensor` on a split multi-index `pttkMultiIdx i k j`. -/
@[simp, grind =]
theorem pttkTensor_pttkMultiIdx {d dθ : ℕ}
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin dθ) → ℝ)
    (Bσ Bτ : ClusterTree.Box d) (Bθ : ClusterTree.Box dθ)
    (pₛ pθ : ℕ) (hpₛ : 0 < pₛ) (hpθ : 0 < pθ)
    (i : Fin d → Fin pₛ) (k : Fin dθ → Fin pθ) (j : Fin d → Fin pₛ) :
    pttkTensor κ Bσ Bτ Bθ pₛ pθ hpₛ hpθ (pttkMultiIdx i k j) =
      κ (boxChebNode Bσ pₛ hpₛ i) (boxChebNode Bτ pₛ hpₛ j) (boxChebNode Bθ pθ hpθ k) := by
  simp [pttkTensor_def]

/-- Parameter-contracted $2d$-way tensor $\widehat{\boldsymbol{\mathcal{M}}}_{b, F}(\vec{\theta})$
induced by a $\Delta$-way tensor `M` (`main_draft.tex`, lines 1775–1781). -/
noncomputable def pttkContractedTensor {d dθ pₛ pθ : ℕ}
    (M : ((m : Fin (deltaDim d dθ)) → Fin (pttkModeDims d dθ pₛ pθ m)) → ℝ)
    (Bθ : ClusterTree.Box dθ) (hpθ : 0 < pθ) (θ : EuclideanSpace ℝ (Fin dθ))
    (i j : Fin d → Fin pₛ) : ℝ :=
  ∑ k : Fin dθ → Fin pθ, M (pttkMultiIdx i k j) * boxLagrangePoly Bθ pθ hpθ k θ

/-- Definitional expansion of `pttkContractedTensor`. -/
theorem pttkContractedTensor_def {d dθ pₛ pθ : ℕ}
    (M : ((m : Fin (deltaDim d dθ)) → Fin (pttkModeDims d dθ pₛ pθ m)) → ℝ)
    (Bθ : ClusterTree.Box dθ) (hpθ : 0 < pθ) (θ : EuclideanSpace ℝ (Fin dθ))
    (i j : Fin d → Fin pₛ) :
    pttkContractedTensor M Bθ hpθ θ i j =
      ∑ k : Fin dθ → Fin pθ, M (pttkMultiIdx i k j) * boxLagrangePoly Bθ pθ hpθ k θ := by rfl

/-! ### 3. Online Core Matrix, Left/Right Factors, and Exact PTTK Factorization -/

/-- Left spatial mode index bound `k < deltaDim d dθ` from `k < d`. -/
theorem lt_deltaDim_of_lt {d dθ k : ℕ} (hk : k < d) : k < deltaDim d dθ := by
  rw [deltaDim_def]; omega

/-- Left spatial rank boundary bound `k ≤ deltaDim d dθ` from `k ≤ d`. -/
theorem le_deltaDim_of_le {d dθ k : ℕ} (hk : k ≤ d) : k ≤ deltaDim d dθ := by
  rw [deltaDim_def]; omega

/-- Parameter mode index bound `d + m < deltaDim d dθ` from `m < dθ`. -/
theorem add_lt_deltaDim_of_lt {d dθ m : ℕ} (hm : m < dθ) : d + m < deltaDim d dθ := by
  rw [deltaDim_def]; omega

/-- Parameter rank boundary bound `d + m ≤ deltaDim d dθ` from `m ≤ dθ`. -/
theorem add_le_deltaDim_of_le {d dθ m : ℕ} (hm : m ≤ dθ) : d + m ≤ deltaDim d dθ := by
  rw [deltaDim_def]; omega

/-- Right spatial mode index bound `d + dθ + m < deltaDim d dθ` from `m < d`. -/
theorem add_add_lt_deltaDim {d dθ m : ℕ} (hm : m < d) : d + dθ + m < deltaDim d dθ := by
  rw [deltaDim_def]; omega

/-- Right spatial rank boundary bound `d + dθ + m ≤ deltaDim d dθ` from `m ≤ d`. -/
theorem add_add_le_deltaDim {d dθ m : ℕ} (hm : m ≤ d) : d + dθ + m ≤ deltaDim d dθ := by
  rw [deltaDim_def]; omega

private lemma pow_sub_succ {d m : ℕ} (p : ℕ) (hlt : m < d) :
    p ^ (d - m) = p ^ (d - (m + 1)) * p := by
  rw [show d - m = d - (m + 1) + 1 by omega, pow_succ]

private lemma suffixMat_eq_last_of_eq {d : ℕ} {n : Fin d → ℕ} {ranks : Fin (d + 1) → ℕ}
    {R : Type*} [Semiring R] [NeZero (ranks (Fin.last d))]
    (T : TensorTrain.TTDecomposition d n ranks R) {a : ℕ} (ha : a ≤ d) (had : a = d)
    (i : (p : Fin d) → Fin (n p)) (α : Fin (ranks ⟨a, Nat.lt_succ_of_le ha⟩)) :
    T.suffixMat a ha i α ⟨0, NeZero.pos (ranks (Fin.last d))⟩ =
      if α.1 = 0 then 1 else 0 := by
  subst had; rw [T.suffixMat_last, Matrix.one_apply]; simp [Fin.ext_iff]

private lemma coreMode2Contract_eq_sum_slice {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (T : TensorTrain.TTDecomposition d n r ℝ) (p : Fin d) {m : ℕ} (hm : n p = m)
    (v : Fin m → ℝ) :
    coreMode2Contract (T.cores p) (fun s ↦ v (Fin.cast hm s)) =
      ∑ s : Fin m, v s • T.slice p (Fin.cast hm.symm s) := by
  ext α β; rw [coreMode2Contract_apply, Matrix.sum_apply]
  exact Fintype.sum_equiv (finCongr hm) _ _ fun s ↦ by
    simp [Matrix.smul_apply, smul_eq_mul, mul_comm]

private def finSnocEquiv (m p : ℕ) : (Fin m → Fin p) × Fin p ≃ (Fin (m + 1) → Fin p) where
  toFun q := Fin.snoc q.1 q.2
  invFun kv := (fun a ↦ kv a.castSucc, kv (Fin.last m))
  left_inv q := Prod.ext (by ext a; simp) (by simp)
  right_inv kv := by funext a; exact congrFun (Fin.snoc_init_self kv) a

private lemma finProdFinEquiv_symm_cast_left {a a' b : ℕ} (ha : a = a')
    (x : Fin a') (y : Fin b) :
    finProdFinEquiv.symm ((finCongr (congrArg (· * b) ha)).symm (finProdFinEquiv (x, y))) =
      (Fin.cast ha.symm x, y) := by subst ha; simp

private lemma finProdFinEquiv_symm_cast_right {a b b' : ℕ} (hb : b = b')
    (x : Fin a) (y : Fin b') :
    finProdFinEquiv.symm ((finCongr (congrArg (a * ·) hb)).symm (finProdFinEquiv (x, y))) =
      (x, Fin.cast hb.symm y) := by subst hb; simp

private lemma val_colMajorEquivConst_eq {d p : ℕ} (idx : Fin d → Fin p) :
    (colMajorEquivConst d p idx : ℕ) = ∑ a : Fin d, (idx a : ℕ) * p ^ a.1 := by
  simp only [val_colMajorEquivConst, Matrix.val_colMajorEquiv]
  exact Finset.sum_congr rfl fun a _ ↦ by simp [Finset.prod_const]

/-- Single parameter-core mode-2 contraction $\boldsymbol{\mathcal{G}}_{b, d+k+1} \times_2
\vec{v}_{k+1}(\theta_{k+1})$ with shape $r_{b, d+k} \times r_{b, d+k+1}$. -/
noncomputable def pttkParamCoreMat {d dθ pₛ pθ : ℕ} {ranks : Fin (deltaDim d dθ + 1) → ℕ}
    (T : TensorTrain.TTDecomposition (deltaDim d dθ) (pttkModeDims d dθ pₛ pθ) ranks ℝ)
    (Bθ : ClusterTree.Box dθ) (hpθ : 0 < pθ) (θ : EuclideanSpace ℝ (Fin dθ)) (k : Fin dθ) :
    Matrix (Fin (ranks ⟨d + k.1, Nat.lt_succ_of_le (add_le_deltaDim_of_le k.2.le)⟩))
      (Fin (ranks ⟨d + k.1 + 1, Nat.lt_succ_of_le (add_le_deltaDim_of_le k.2)⟩)) ℝ :=
  coreMode2Contract (T.cores ⟨d + k.1, add_lt_deltaDim_of_lt k.2⟩)
    (fun s ↦ paramVec Bθ pθ hpθ k (θ k) (Fin.cast (pttkModeDims_param d dθ pₛ pθ k) s))

/-- Definitional expansion of `pttkParamCoreMat`. -/
theorem pttkParamCoreMat_def {d dθ pₛ pθ : ℕ} {ranks : Fin (deltaDim d dθ + 1) → ℕ}
    (T : TensorTrain.TTDecomposition (deltaDim d dθ) (pttkModeDims d dθ pₛ pθ) ranks ℝ)
    (Bθ : ClusterTree.Box dθ) (hpθ : 0 < pθ) (θ : EuclideanSpace ℝ (Fin dθ)) (k : Fin dθ) :
    pttkParamCoreMat T Bθ hpθ θ k =
      coreMode2Contract (T.cores ⟨d + k.1, add_lt_deltaDim_of_lt k.2⟩)
        (fun s ↦ paramVec Bθ pθ hpθ k (θ k) (Fin.cast (pttkModeDims_param d dθ pₛ pθ k) s)) := by
  rfl

/-- Inductive prefix product forming $\mathbf{H}_b(\vec{\theta})$ over the first `k ≤ dθ`
parameter modes (`alg:online`, lines 1852–1856). -/
noncomputable def pttkOnlineParamPrefix {d dθ pₛ pθ : ℕ} {ranks : Fin (deltaDim d dθ + 1) → ℕ}
    (T : TensorTrain.TTDecomposition (deltaDim d dθ) (pttkModeDims d dθ pₛ pθ) ranks ℝ)
    (Bθ : ClusterTree.Box dθ) (hpθ : 0 < pθ) (θ : EuclideanSpace ℝ (Fin dθ)) :
    (k : ℕ) → (hk : k ≤ dθ) →
      Matrix (Fin (ranks ⟨d, Nat.lt_succ_of_le (add_le_deltaDim_of_le (Nat.zero_le dθ))⟩))
        (Fin (ranks ⟨d + k, Nat.lt_succ_of_le (add_le_deltaDim_of_le hk)⟩)) ℝ
  | 0, _ => 1
  | k + 1, hk =>
      pttkOnlineParamPrefix T Bθ hpθ θ k (Nat.le_of_succ_le hk) *
        pttkParamCoreMat T Bθ hpθ θ ⟨k, hk⟩

/-- Base case `k = 0` of `pttkOnlineParamPrefix`. -/
@[simp, grind =]
theorem pttkOnlineParamPrefix_zero {d dθ pₛ pθ : ℕ} {ranks : Fin (deltaDim d dθ + 1) → ℕ}
    (T : TensorTrain.TTDecomposition (deltaDim d dθ) (pttkModeDims d dθ pₛ pθ) ranks ℝ)
    (Bθ : ClusterTree.Box dθ) (hpθ : 0 < pθ) (θ : EuclideanSpace ℝ (Fin dθ)) (h0 : 0 ≤ dθ) :
    pttkOnlineParamPrefix T Bθ hpθ θ 0 h0 = 1 := by rfl

/-- Step equation `k + 1` of `pttkOnlineParamPrefix`. -/
@[simp, grind =]
theorem pttkOnlineParamPrefix_succ {d dθ pₛ pθ : ℕ} {ranks : Fin (deltaDim d dθ + 1) → ℕ}
    (T : TensorTrain.TTDecomposition (deltaDim d dθ) (pttkModeDims d dθ pₛ pθ) ranks ℝ)
    (Bθ : ClusterTree.Box dθ) (hpθ : 0 < pθ) (θ : EuclideanSpace ℝ (Fin dθ))
    (k : ℕ) (hk : k + 1 ≤ dθ) :
    pttkOnlineParamPrefix T Bθ hpθ θ (k + 1) hk =
      pttkOnlineParamPrefix T Bθ hpθ θ k (Nat.le_of_succ_le hk) *
        pttkParamCoreMat T Bθ hpθ θ ⟨k, hk⟩ := by rfl

/-- Online PTTK parameter core matrix $\mathbf{H}_b(\vec{\theta}) \in
\mathbb{R}^{r_{b, d} \times r_{b, d + d_\theta}}$ (`alg:online`, lines 1852–1856). -/
noncomputable def pttkOnlineParamMat {d dθ pₛ pθ : ℕ} {ranks : Fin (deltaDim d dθ + 1) → ℕ}
    (T : TensorTrain.TTDecomposition (deltaDim d dθ) (pttkModeDims d dθ pₛ pθ) ranks ℝ)
    (Bθ : ClusterTree.Box dθ) (hpθ : 0 < pθ) (θ : EuclideanSpace ℝ (Fin dθ)) :
    Matrix (Fin (ranks ⟨d, Nat.lt_succ_of_le (add_le_deltaDim_of_le (Nat.zero_le dθ))⟩))
      (Fin (ranks ⟨d + dθ, Nat.lt_succ_of_le (add_le_deltaDim_of_le le_rfl)⟩)) ℝ :=
  pttkOnlineParamPrefix T Bθ hpθ θ dθ le_rfl

/-- Definitional expansion of `pttkOnlineParamMat`. -/
theorem pttkOnlineParamMat_def {d dθ pₛ pθ : ℕ} {ranks : Fin (deltaDim d dθ + 1) → ℕ}
    (T : TensorTrain.TTDecomposition (deltaDim d dθ) (pttkModeDims d dθ pₛ pθ) ranks ℝ)
    (Bθ : ClusterTree.Box dθ) (hpθ : 0 < pθ) (θ : EuclideanSpace ℝ (Fin dθ)) :
    pttkOnlineParamMat T Bθ hpθ θ = pttkOnlineParamPrefix T Bθ hpθ θ dθ le_rfl := by rfl

private def pttkParamSliceChain {d dθ pₛ pθ : ℕ} {ranks : Fin (deltaDim d dθ + 1) → ℕ}
    (T : TensorTrain.TTDecomposition (deltaDim d dθ) (pttkModeDims d dθ pₛ pθ) ranks ℝ) :
    (m : ℕ) → (hm : m ≤ dθ) → (Fin m → Fin pθ) →
      Matrix (Fin (ranks ⟨d, Nat.lt_succ_of_le (add_le_deltaDim_of_le (Nat.zero_le dθ))⟩))
        (Fin (ranks ⟨d + m, Nat.lt_succ_of_le (add_le_deltaDim_of_le hm)⟩)) ℝ
  | 0, _, _ => 1
  | m + 1, hm, kv =>
      pttkParamSliceChain T m (Nat.le_of_succ_le hm) (fun a ↦ kv a.castSucc) *
        T.slice ⟨d + m, add_lt_deltaDim_of_lt hm⟩
          (Fin.cast (pttkModeDims_param d dθ pₛ pθ ⟨m, hm⟩).symm (kv (Fin.last m)))

private lemma prefixMat_add_eq_mul_pttkParamSliceChain {d dθ pₛ pθ : ℕ}
    {ranks : Fin (deltaDim d dθ + 1) → ℕ}
    (T : TensorTrain.TTDecomposition (deltaDim d dθ) (pttkModeDims d dθ pₛ pθ) ranks ℝ)
    (i : Fin d → Fin pₛ) (k : Fin dθ → Fin pθ) (j : Fin d → Fin pₛ) (m : ℕ) (hm : m ≤ dθ) :
    T.prefixMat (d + m) (add_le_deltaDim_of_le hm) (pttkMultiIdx i k j) =
      T.prefixMat d (add_le_deltaDim_of_le (Nat.zero_le dθ)) (pttkMultiIdx i k j) *
        pttkParamSliceChain T m hm (fun a ↦ k ⟨a.1, lt_of_lt_of_le a.2 hm⟩) := by
  induction m with
  | zero => rw [pttkParamSliceChain, Matrix.mul_one]; rfl
  | succ m ih =>
      change T.prefixMat ((d + m) + 1) (add_le_deltaDim_of_le hm) (pttkMultiIdx i k j) = _
      rw [TensorTrain.TTDecomposition.prefixMat_succ, ih (Nat.le_of_succ_le hm),
        pttkParamSliceChain, Matrix.mul_assoc]
      congr 2; ext
      simp [pttkMultiIdx, show ¬ d + m < d by omega, show d + m < d + dθ by omega]

private lemma pttkOnlineParamPrefix_eq_sum {d dθ pₛ pθ : ℕ}
    {ranks : Fin (deltaDim d dθ + 1) → ℕ}
    (T : TensorTrain.TTDecomposition (deltaDim d dθ) (pttkModeDims d dθ pₛ pθ) ranks ℝ)
    (Bθ : ClusterTree.Box dθ) (hpθ : 0 < pθ) (θ : EuclideanSpace ℝ (Fin dθ))
    (m : ℕ) (hm : m ≤ dθ) :
    pttkOnlineParamPrefix T Bθ hpθ θ m hm =
      ∑ kv : Fin m → Fin pθ,
        (∏ a : Fin m, paramVec Bθ pθ hpθ ⟨a.1, lt_of_lt_of_le a.2 hm⟩
          (θ ⟨a.1, lt_of_lt_of_le a.2 hm⟩) (kv a)) • pttkParamSliceChain T m hm kv := by
  induction m with
  | zero => simp [pttkOnlineParamPrefix_zero, pttkParamSliceChain]
  | succ m ih =>
      rw [pttkOnlineParamPrefix_succ, ih (Nat.le_of_succ_le hm), pttkParamCoreMat_def,
        coreMode2Contract_eq_sum_slice T ⟨d + m, add_lt_deltaDim_of_lt hm⟩
          (pttkModeDims_param d dθ pₛ pθ ⟨m, hm⟩) (paramVec Bθ pθ hpθ ⟨m, hm⟩ (θ ⟨m, hm⟩)),
        Matrix.sum_mul]
      simp_rw [Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [← Fintype.sum_prod_type', Fintype.sum_equiv (finSnocEquiv m pθ)]
      intro p; congr 1 <;> simp [finSnocEquiv, Fin.prod_univ_castSucc, pttkParamSliceChain]

/-- Recursive left PTTK factor $\mathbf{L}_{b, \le k} \in
\mathbb{R}^{p_s^k \times r_{b, k}}$ for $0 \le k \le d$, satisfying
$\mathbf{L}_{b, \le k+1} = (\mathbf{I}_{p_s} \otimes \mathbf{L}_{b, \le k})
\mathbf{G}_{b, k+1}^{\{2\}}$. -/
def pttkLeftPrefix {d dθ pₛ pθ : ℕ} {ranks : Fin (deltaDim d dθ + 1) → ℕ}
    (T : TensorTrain.TTDecomposition (deltaDim d dθ) (pttkModeDims d dθ pₛ pθ) ranks ℝ) :
    (k : ℕ) → (hk : k ≤ d) →
      Matrix (Fin (pₛ ^ k)) (Fin (ranks ⟨k, Nat.lt_succ_of_le (le_deltaDim_of_le hk)⟩)) ℝ
  | 0, _ => Matrix.of fun _ β ↦ if β.1 = 0 then 1 else 0
  | k + 1, hk =>
      let p : Fin (deltaDim d dθ) := ⟨k, lt_deltaDim_of_lt hk⟩
      ((1 : Matrix (Fin pₛ) (Fin pₛ) ℝ) ⊗ₖ
          pttkLeftPrefix T k (Nat.le_of_succ_le hk)).submatrix
        ((finCongr (pow_succ' pₛ k)).trans finProdFinEquiv.symm) finProdFinEquiv.symm *
        ((coreUnfold2 (T.cores p)).submatrix
          (finCongr (congrArg (· * ranks p.castSucc)
            (pttkModeDims_left d dθ pₛ pθ ⟨k, hk⟩))).symm id :
          Matrix (Fin (pₛ * ranks ⟨k, Nat.lt_succ_of_le (le_deltaDim_of_le
            (Nat.le_of_succ_le hk))⟩))
            (Fin (ranks ⟨k + 1, Nat.lt_succ_of_le (le_deltaDim_of_le hk)⟩)) ℝ)

/-- Base case `k = 0` of `pttkLeftPrefix`. -/
@[simp]
theorem pttkLeftPrefix_zero {d dθ pₛ pθ : ℕ} {ranks : Fin (deltaDim d dθ + 1) → ℕ}
    (T : TensorTrain.TTDecomposition (deltaDim d dθ) (pttkModeDims d dθ pₛ pθ) ranks ℝ)
    (h0 : 0 ≤ d) :
    pttkLeftPrefix T 0 h0 = Matrix.of fun _ β ↦ if β.1 = 0 then 1 else 0 := by rfl

/-- Step equation `k + 1` of `pttkLeftPrefix`. -/
theorem pttkLeftPrefix_succ {d dθ pₛ pθ : ℕ} {ranks : Fin (deltaDim d dθ + 1) → ℕ}
    (T : TensorTrain.TTDecomposition (deltaDim d dθ) (pttkModeDims d dθ pₛ pθ) ranks ℝ)
    (k : ℕ) (hk : k + 1 ≤ d) :
    pttkLeftPrefix T (k + 1) hk = (((1 : Matrix (Fin pₛ) (Fin pₛ) ℝ) ⊗ₖ
          pttkLeftPrefix T k (Nat.le_of_succ_le hk)).submatrix
        ((finCongr (pow_succ' pₛ k)).trans finProdFinEquiv.symm) finProdFinEquiv.symm) *
        ((coreUnfold2 (T.cores ⟨k, lt_deltaDim_of_lt hk⟩)).submatrix
          (finCongr (congrArg (· * ranks (⟨k, lt_deltaDim_of_lt hk⟩ :
              Fin (deltaDim d dθ)).castSucc) (pttkModeDims_left d dθ pₛ pθ ⟨k, hk⟩))).symm id :
          Matrix (Fin (pₛ * ranks ⟨k, Nat.lt_succ_of_le (le_deltaDim_of_le
            (Nat.le_of_succ_le hk))⟩))
            (Fin (ranks ⟨k + 1, Nat.lt_succ_of_le (le_deltaDim_of_le hk)⟩)) ℝ) := by rfl

/-- Left PTTK factor matrix $\mathbf{L}_b \in \mathbb{R}^{p_s^d \times r_{b, d}}$
(`main_draft.tex`, lines 1763–1766). -/
def pttkLeftMat {d dθ pₛ pθ : ℕ} {ranks : Fin (deltaDim d dθ + 1) → ℕ}
    (T : TensorTrain.TTDecomposition (deltaDim d dθ) (pttkModeDims d dθ pₛ pθ) ranks ℝ) :
    Matrix (Fin (pₛ ^ d)) (Fin (ranks ⟨d, Nat.lt_succ_of_le (le_deltaDim_of_le le_rfl)⟩)) ℝ :=
  pttkLeftPrefix T d le_rfl

/-- Definitional expansion of `pttkLeftMat`. -/
theorem pttkLeftMat_def {d dθ pₛ pθ : ℕ} {ranks : Fin (deltaDim d dθ + 1) → ℕ}
    (T : TensorTrain.TTDecomposition (deltaDim d dθ) (pttkModeDims d dθ pₛ pθ) ranks ℝ) :
    pttkLeftMat T = pttkLeftPrefix T d le_rfl := by rfl

private lemma colMajorEquivConst_succ {k p : ℕ} (i : Fin (k + 1) → Fin p) :
    finProdFinEquiv.symm (Fin.cast (pow_succ' p k) (colMajorEquivConst (k + 1) p i)) =
      (i (Fin.last k), colMajorEquivConst k p fun a ↦ i a.castSucc) := by
  refine finProdFinEquiv.symm_apply_eq.mpr ?_; ext
  simp only [Fin.val_cast, val_colMajorEquivConst_eq, finProdFinEquiv_apply_val,
    Fin.sum_univ_castSucc, Fin.val_last, Fin.val_castSucc]
  rw [Finset.sum_congr rfl fun a _ ↦ mul_comm ((i a.castSucc : ℕ)) (p ^ a.1)]; ring

private lemma pttkLeftPrefix_apply_colMajor {d dθ pₛ pθ : ℕ}
    {ranks : Fin (deltaDim d dθ + 1) → ℕ} [NeZero (ranks 0)]
    (T : TensorTrain.TTDecomposition (deltaDim d dθ) (pttkModeDims d dθ pₛ pθ) ranks ℝ)
    (k : ℕ) (hk : k ≤ d) (i : Fin d → Fin pₛ) (k₀ : Fin dθ → Fin pθ) (j₀ : Fin d → Fin pₛ)
    (β : Fin (ranks ⟨k, Nat.lt_succ_of_le (le_deltaDim_of_le hk)⟩)) :
    pttkLeftPrefix T k hk (colMajorEquivConst k pₛ fun a ↦ i ⟨a.1, lt_of_lt_of_le a.2 hk⟩) β =
      T.prefixMat k (le_deltaDim_of_le hk) (pttkMultiIdx i k₀ j₀)
        ⟨0, NeZero.pos (ranks 0)⟩ β := by
  induction k with
  | zero =>
      simp only [pttkLeftPrefix_zero, TensorTrain.TTDecomposition.prefixMat_zero, Matrix.of_apply,
        Matrix.one_apply, Fin.ext_iff]
      simp [eq_comm]
  | succ k ih =>
      rw [pttkLeftPrefix_succ, Matrix.mul_apply, ← finProdFinEquiv.sum_comp,
        Fintype.sum_prod_type]
      have hrow := colMajorEquivConst_succ (fun a : Fin (k + 1) ↦ i ⟨a.1, lt_of_lt_of_le a.2 hk⟩)
      simp only [Matrix.submatrix_apply, Equiv.trans_apply, finCongr_apply, hrow,
        Equiv.symm_apply_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, id_eq,
        coreUnfold2_apply, finProdFinEquiv_symm_cast_left (pttkModeDims_left d dθ pₛ pθ ⟨k, hk⟩)]
      rw [Finset.sum_eq_single_of_mem (i ⟨k, hk⟩) (Finset.mem_univ _) fun s _ hs ↦ by
        simp [Fin.val_last, Ne.symm hs]]
      simp only [Fin.val_last, ↓reduceIte, one_mul, Fin.val_castSucc,
        TensorTrain.TTDecomposition.prefixMat_succ, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [ih (Nat.le_of_succ_le hk) α, TensorTrain.TTDecomposition.slice_apply]
      congr 1; exact congrArg (fun s ↦ T.cores ⟨k, lt_deltaDim_of_lt hk⟩ α s β)
        (by ext; simp [pttkMultiIdx, show k < d from hk])

/-- Entrywise characterization of `pttkLeftMat` at `colMajorEquivConst d pₛ i` in terms of
`T.prefixMat d`. -/
theorem pttkLeftMat_apply_colMajor {d dθ pₛ pθ : ℕ}
    {ranks : Fin (deltaDim d dθ + 1) → ℕ} [NeZero (ranks 0)]
    (T : TensorTrain.TTDecomposition (deltaDim d dθ) (pttkModeDims d dθ pₛ pθ) ranks ℝ)
    (i : Fin d → Fin pₛ) (k₀ : Fin dθ → Fin pθ) (j₀ : Fin d → Fin pₛ)
    (β : Fin (ranks ⟨d, Nat.lt_succ_of_le (le_deltaDim_of_le le_rfl)⟩)) :
    pttkLeftMat T (colMajorEquivConst d pₛ i) β =
      T.prefixMat d (le_deltaDim_of_le le_rfl) (pttkMultiIdx i k₀ j₀)
        ⟨0, NeZero.pos (ranks 0)⟩ β := by
  rw [pttkLeftMat_def]; simpa using pttkLeftPrefix_apply_colMajor T d le_rfl i k₀ j₀ β

/-- Inductive suffix product forming $\mathbf{R}_b^\top$ over right spatial modes `m ≤ d`
(`main_draft.tex`, lines 1768–1771). -/
def pttkRightSuffixTranspose {d dθ pₛ pθ : ℕ} {ranks : Fin (deltaDim d dθ + 1) → ℕ}
    (T : TensorTrain.TTDecomposition (deltaDim d dθ) (pttkModeDims d dθ pₛ pθ) ranks ℝ)
    (m : ℕ) (hm : m ≤ d) :
    Matrix (Fin (ranks ⟨d + dθ + m, Nat.lt_succ_of_le (add_add_le_deltaDim hm)⟩))
      (Fin (pₛ ^ (d - m))) ℝ :=
  if hlt : m < d then
    let p : Fin (deltaDim d dθ) := ⟨d + dθ + m, add_add_lt_deltaDim hlt⟩
    ((coreUnfold1 (T.cores p)).submatrix id
        (finCongr (congrArg (ranks p.succ * ·) (pttkModeDims_right d dθ pₛ pθ ⟨m, hlt⟩))).symm :
      Matrix (Fin (ranks ⟨d + dθ + m, Nat.lt_succ_of_le (add_add_le_deltaDim hm)⟩))
        (Fin (ranks ⟨d + dθ + (m + 1), Nat.lt_succ_of_le (add_add_le_deltaDim hlt)⟩ * pₛ)) ℝ) *
      ((pttkRightSuffixTranspose T (m + 1) hlt ⊗ₖ (1 : Matrix (Fin pₛ) (Fin pₛ) ℝ)).submatrix
        finProdFinEquiv.symm
        ((finCongr (pow_sub_succ pₛ hlt)).trans finProdFinEquiv.symm))
  else
    Matrix.of fun α _ ↦ if α.1 = 0 then 1 else 0
termination_by d - m
decreasing_by omega

/-- Step equation (`m < d`) of `pttkRightSuffixTranspose`. -/
theorem pttkRightSuffixTranspose_lt {d dθ pₛ pθ : ℕ} {ranks : Fin (deltaDim d dθ + 1) → ℕ}
    (T : TensorTrain.TTDecomposition (deltaDim d dθ) (pttkModeDims d dθ pₛ pθ) ranks ℝ)
    {m : ℕ} (hm : m ≤ d) (hlt : m < d) :
    pttkRightSuffixTranspose T m hm =
      ((coreUnfold1 (T.cores ⟨d + dθ + m, add_add_lt_deltaDim hlt⟩)).submatrix id
          (finCongr (congrArg
            (ranks (⟨d + dθ + m, add_add_lt_deltaDim hlt⟩ : Fin (deltaDim d dθ)).succ * ·)
            (pttkModeDims_right d dθ pₛ pθ ⟨m, hlt⟩))).symm :
        Matrix (Fin (ranks ⟨d + dθ + m, Nat.lt_succ_of_le (add_add_le_deltaDim hm)⟩))
          (Fin (ranks ⟨d + dθ + (m + 1), Nat.lt_succ_of_le (add_add_le_deltaDim hlt)⟩ * pₛ)) ℝ) *
        ((pttkRightSuffixTranspose T (m + 1) hlt ⊗ₖ (1 : Matrix (Fin pₛ) (Fin pₛ) ℝ)).submatrix
          finProdFinEquiv.symm
          ((finCongr (by rw [show d - m = d - (m + 1) + 1 by omega, pow_succ])).trans
            finProdFinEquiv.symm)) := by
  rw [pttkRightSuffixTranspose]; simp only [hlt, ↓reduceDIte]

/-- Base equation (`m = d`) of `pttkRightSuffixTranspose`. -/
@[simp]
theorem pttkRightSuffixTranspose_self {d dθ pₛ pθ : ℕ} {ranks : Fin (deltaDim d dθ + 1) → ℕ}
    (T : TensorTrain.TTDecomposition (deltaDim d dθ) (pttkModeDims d dθ pₛ pθ) ranks ℝ) :
    pttkRightSuffixTranspose T d le_rfl = Matrix.of fun α _ ↦ if α.1 = 0 then 1 else 0 := by
  rw [pttkRightSuffixTranspose]; simp

/-- Transposed right PTTK factor matrix $\mathbf{R}_b^\top \in
\mathbb{R}^{r_{b, d + d_\theta} \times p_s^d}$ (`main_draft.tex`, lines 1768–1771). -/
def pttkRightMatTranspose {d dθ pₛ pθ : ℕ} {ranks : Fin (deltaDim d dθ + 1) → ℕ}
    (T : TensorTrain.TTDecomposition (deltaDim d dθ) (pttkModeDims d dθ pₛ pθ) ranks ℝ) :
    Matrix (Fin (ranks ⟨d + dθ, Nat.lt_succ_of_le (add_add_le_deltaDim (Nat.zero_le d))⟩))
      (Fin (pₛ ^ d)) ℝ :=
  (pttkRightSuffixTranspose T 0 (Nat.zero_le d)).submatrix id
    (finCongr (congrArg (pₛ ^ ·) (Nat.sub_zero d)))

/-- Definitional expansion of `pttkRightMatTranspose`. -/
theorem pttkRightMatTranspose_def {d dθ pₛ pθ : ℕ} {ranks : Fin (deltaDim d dθ + 1) → ℕ}
    (T : TensorTrain.TTDecomposition (deltaDim d dθ) (pttkModeDims d dθ pₛ pθ) ranks ℝ) :
    pttkRightMatTranspose T =
      (pttkRightSuffixTranspose T 0 (Nat.zero_le d)).submatrix id
        (finCongr (congrArg (pₛ ^ ·) (Nat.sub_zero d))) := by rfl

private lemma colMajorEquivConst_succ_head {k p : ℕ} (j : Fin (k + 1) → Fin p) :
    finProdFinEquiv.symm (Fin.cast (pow_succ p k) (colMajorEquivConst (k + 1) p j)) =
      (colMajorEquivConst k p (fun a ↦ j a.succ), j 0) := by
  refine finProdFinEquiv.symm_apply_eq.mpr ?_; ext
  simp only [Fin.val_cast, val_colMajorEquivConst_eq, finProdFinEquiv_apply_val,
    Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
  have hp : ∀ a : Fin k, (j a.succ : ℕ) * p ^ (a.1 + 1) = p * ((j a.succ : ℕ) * p ^ a.1) :=
    fun a ↦ by rw [pow_succ']; ring
  simp_rw [hp, ← Finset.mul_sum]

private lemma colMajorEquivConst_sub_succ {d m pₛ : ℕ} (hlt : m < d)
    (j : Fin (d - m) → Fin pₛ) :
    ((finCongr (pow_sub_succ pₛ hlt)).trans finProdFinEquiv.symm)
        (colMajorEquivConst (d - m) pₛ j) =
      (colMajorEquivConst (d - (m + 1)) pₛ (fun a ↦ j ⟨a.1 + 1, by omega⟩), j ⟨0, by omega⟩) := by
  let jsub : Fin (d - (m + 1) + 1) → Fin pₛ := fun a ↦ j ⟨a.1, by omega⟩
  have hsub_val : (colMajorEquivConst (d - m) pₛ j : ℕ) =
      (colMajorEquivConst (d - (m + 1) + 1) pₛ jsub : ℕ) := by
    simp only [val_colMajorEquivConst_eq]
    exact Fintype.sum_equiv (finCongr (by omega : d - m = d - (m + 1) + 1)) _ _ fun a ↦ by
      simp [jsub]
  have hmain := congrArg (fun p ↦ (finProdFinEquiv p : ℕ)) (colMajorEquivConst_succ_head jsub)
  simp only [Equiv.apply_symm_apply, Fin.val_cast, finProdFinEquiv_apply_val] at hmain
  refine finProdFinEquiv.symm_apply_eq.mpr ?_; ext
  simp only [finCongr_apply, Fin.val_cast, finProdFinEquiv_apply_val, hsub_val]; exact hmain

private lemma pttkRightSuffixTranspose_apply_colMajor {d dθ pₛ pθ : ℕ}
    {ranks : Fin (deltaDim d dθ + 1) → ℕ} [NeZero (ranks (Fin.last (deltaDim d dθ)))]
    (T : TensorTrain.TTDecomposition (deltaDim d dθ) (pttkModeDims d dθ pₛ pθ) ranks ℝ)
    (i₀ : Fin d → Fin pₛ) (k₀ : Fin dθ → Fin pθ) (j : Fin d → Fin pₛ) :
    ∀ (t m : ℕ) (hm : m ≤ d), d - m = t →
      ∀ α : Fin (ranks ⟨d + dθ + m, Nat.lt_succ_of_le (add_add_le_deltaDim hm)⟩),
        pttkRightSuffixTranspose T m hm α
            (colMajorEquivConst (d - m) pₛ fun a ↦ j ⟨m + a.1, by omega⟩) =
          T.suffixMat (d + dθ + m) (add_add_le_deltaDim hm) (pttkMultiIdx i₀ k₀ j)
            α ⟨0, NeZero.pos (ranks (Fin.last (deltaDim d dθ)))⟩ := by
  intro t; induction t with
  | zero =>
      intro m hm hdiff α
      rw [pttkRightSuffixTranspose]
      simp only [show ¬ m < d by omega, ↓reduceDIte, Matrix.of_apply]
      rw [suffixMat_eq_last_of_eq T (add_add_le_deltaDim hm) (by rw [deltaDim_def]; omega)]
  | succ t ih =>
      intro m hm hdiff α; have hlt : m < d := by omega
      rw [pttkRightSuffixTranspose]
      simp only [hlt, ↓reduceDIte, Matrix.mul_apply, ← finProdFinEquiv.sum_comp,
        Fintype.sum_prod_type]
      have hcol := colMajorEquivConst_sub_succ hlt (fun a : Fin (d - m) ↦ j ⟨m + a.1, by omega⟩)
      simp only [Nat.add_zero] at hcol
      rw [show (fun a : Fin (d - (m + 1)) ↦ j ⟨m + (a.1 + 1), by omega⟩) =
          fun a ↦ j ⟨m + 1 + a.1, by omega⟩ from
          funext fun a ↦ by simp [Nat.add_assoc, Nat.add_comm 1]] at hcol
      simp only [Matrix.submatrix_apply, id_eq, coreUnfold1_apply,
        finProdFinEquiv_symm_cast_right (pttkModeDims_right d dθ pₛ pθ ⟨m, hlt⟩),
        Equiv.symm_apply_apply, hcol, Matrix.kroneckerMap_apply, Matrix.one_apply,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [T.suffixMat_eq_slice_mul (d + dθ + m) (add_add_lt_deltaDim hlt) (pttkMultiIdx i₀ k₀ j),
        Matrix.mul_apply]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [ih (m + 1) hlt (by omega) β, TensorTrain.TTDecomposition.slice_apply]
      congr 2; ext
      simp [pttkMultiIdx, show ¬ d + dθ + m < d by omega, show ¬ d + dθ + m < d + dθ by omega]

/-- Entrywise characterization of `pttkRightMatTranspose` at `colMajorEquivConst d pₛ j` in
terms of `T.suffixMat (d + dθ)`. -/
theorem pttkRightMatTranspose_apply_colMajor {d dθ pₛ pθ : ℕ}
    {ranks : Fin (deltaDim d dθ + 1) → ℕ} [NeZero (ranks (Fin.last (deltaDim d dθ)))]
    (T : TensorTrain.TTDecomposition (deltaDim d dθ) (pttkModeDims d dθ pₛ pθ) ranks ℝ)
    (i₀ : Fin d → Fin pₛ) (k₀ : Fin dθ → Fin pθ) (j : Fin d → Fin pₛ)
    (β : Fin (ranks ⟨d + dθ, Nat.lt_succ_of_le (add_add_le_deltaDim (Nat.zero_le d))⟩)) :
    pttkRightMatTranspose T β (colMajorEquivConst d pₛ j) =
      T.suffixMat (d + dθ) (add_add_le_deltaDim (Nat.zero_le d)) (pttkMultiIdx i₀ k₀ j)
        β ⟨0, NeZero.pos (ranks (Fin.last (deltaDim d dθ)))⟩ := by
  rw [pttkRightMatTranspose_def, Matrix.submatrix_apply, id_eq]
  have hcol : finCongr (congrArg (pₛ ^ ·) (Nat.sub_zero d)) (colMajorEquivConst d pₛ j) =
      colMajorEquivConst (d - 0) pₛ (fun a ↦ j ⟨0 + a.1, by omega⟩) := by
    ext; simp only [finCongr_apply, Fin.val_cast, val_colMajorEquivConst_eq]
    exact Fintype.sum_equiv (finCongr (Nat.sub_zero d).symm) _ _ fun a ↦ by simp
  rw [hcol]; exact pttkRightSuffixTranspose_apply_colMajor T i₀ k₀ j d 0 (Nat.zero_le d) rfl β

/-- **Exact PTTK factorization identity** (`\label{eqn:param_h2_relate}`, lines 1783–1787):
for any TT decomposition `T` of the $\Delta$-way PTTK tensor space with unit boundary ranks,
$(\mathbf{L}_b \mathbf{H}_b(\vec{\theta}) \mathbf{R}_b^\top)_{\overline{\vec{\imath}},
\overline{\vec{\jmath}}}$ equals the parameter-contracted tensor
$\widehat{\boldsymbol{\mathcal{M}}}_{b, F}(\vec{\theta})_{\vec{\imath}, \vec{\jmath}}$
evaluated on `T.eval`. -/
theorem pttk_factorization_eq {d dθ pₛ pθ : ℕ} {ranks : Fin (deltaDim d dθ + 1) → ℕ}
    [NeZero (ranks 0)] [NeZero (ranks (Fin.last (deltaDim d dθ)))]
    (T : TensorTrain.TTDecomposition (deltaDim d dθ) (pttkModeDims d dθ pₛ pθ) ranks ℝ)
    (Bθ : ClusterTree.Box dθ) (hpθ : 0 < pθ) (θ : EuclideanSpace ℝ (Fin dθ))
    (i j : Fin d → Fin pₛ) :
    (pttkLeftMat T * pttkOnlineParamMat T Bθ hpθ θ * pttkRightMatTranspose T)
        (colMajorEquivConst d pₛ i) (colMajorEquivConst d pₛ j) =
      pttkContractedTensor T.eval Bθ hpθ θ i j := by
  rw [Matrix.mul_apply, pttkOnlineParamMat_def, pttkOnlineParamPrefix_eq_sum T Bθ hpθ θ dθ le_rfl]
  simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm,
    pttkContractedTensor_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← prod_paramVec_eq_boxLagrangePoly Bθ pθ hpθ k θ,
    T.eval_eq_prefixMat_mul_suffixMat (d + dθ) (add_le_deltaDim_of_le le_rfl)
      (pttkMultiIdx i k j), prefixMat_add_eq_mul_pttkParamSliceChain T i k j dθ le_rfl]
  simp only [Matrix.mul_apply, Finset.sum_mul, Fin.eta]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  rw [pttkLeftMat_apply_colMajor T i k j x, pttkRightMatTranspose_apply_colMajor T i k j y]; ring

/-- Exact equivalence between the PTTK $\mathcal{H}^2$-block factorization
$\mathbf{U}_\sigma (\mathbf{L}_b \mathbf{H}_b(\vec{\theta}) \mathbf{R}_b^\top)
\mathbf{U}_\tau^\top$ and the multidimensional Chebyshev-Lagrange interpolant
$\phi^{(\sigma \times \tau)}$ whenever `T.eval = pttkTensor ...` (`main_draft.tex`, equations
`eqn:ff_h2_approx` and `eqn:ff_bc_eqn1`). -/
theorem phiInterp_eq_clusterBasis_mul_pttk {d dθ n : ℕ} {Node : Type*} [Fintype Node]
    [DecidableEq Node]
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin dθ) → ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Ttree : ClusterTree.Tree (Fin n) Node)
    (boxOf : Node → ClusterTree.Box d) (Bθ : ClusterTree.Box dθ) (pₛ pθ : ℕ)
    (hpₛ : 0 < pₛ) (hpθ : 0 < pθ) (σ τ : Node) {ranks : Fin (deltaDim d dθ + 1) → ℕ}
    [NeZero (ranks 0)] [NeZero (ranks (Fin.last (deltaDim d dθ)))]
    (T : TensorTrain.TTDecomposition (deltaDim d dθ) (pttkModeDims d dθ pₛ pθ) ranks ℝ)
    (hT : T.eval = pttkTensor κ (boxOf σ) (boxOf τ) Bθ pₛ pθ hpₛ hpθ)
    (θ : EuclideanSpace ℝ (Fin dθ)) (x : Fin (Ttree.indexSet σ).card)
    (y : Fin (Ttree.indexSet τ).card) :
    (clusterBasis X Ttree boxOf pₛ hpₛ σ *
        (pttkLeftMat T * pttkOnlineParamMat T Bθ hpθ θ * pttkRightMatTranspose T) *
        (clusterBasis X Ttree boxOf pₛ hpₛ τ)ᵀ) x y =
      phiInterp κ (boxOf σ) (boxOf τ) Bθ pₛ pθ hpₛ hpθ
        (clusterPoints X Ttree σ x) (clusterPoints X Ttree τ y) θ := by
  let C := pttkLeftMat T * pttkOnlineParamMat T Bθ hpθ θ * pttkRightMatTranspose T
  change (clusterBasis X Ttree boxOf pₛ hpₛ σ * C *
    (clusterBasis X Ttree boxOf pₛ hpₛ τ)ᵀ) x y = _
  rw [Matrix.mul_apply, ← (colMajorEquivConst d pₛ).sum_comp]
  simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul,
    ← (colMajorEquivConst d pₛ).sum_comp]
  rw [Finset.sum_comm, phiInterp_def]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_congr rfl fun i _ ↦ ?_, Finset.sum_comm]
  rw [show C (colMajorEquivConst d pₛ j) (colMajorEquivConst d pₛ i) =
      pttkContractedTensor T.eval Bθ hpθ θ j i from pttk_factorization_eq T Bθ hpθ θ j i,
    pttkContractedTensor_def, hT, clusterBasis_apply_colMajor, clusterBasis_apply_colMajor,
    Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [pttkTensor_pttkMultiIdx]; ring

/-! ### 4. Offline Phase 3 Recurrences (`alg:offline`) -/

private lemma faceSplitFin_submatrix_colMajor {m k p : ℕ} (hk : p ^ k = ∏ _ : Fin k, p)
    (f : Fin k → Matrix (Fin m) (Fin p) ℝ) (r : Fin m) (idx : Fin k → Fin p) :
    ((Matrix.faceSplitFin f).submatrix id (finCongr hk)) r (colMajorEquivConst k p idx) =
      ∏ j : Fin k, f j r (idx j) := by
  rw [Matrix.submatrix_apply, id_eq, colMajorEquivConst_apply, finCongr_apply, Fin.cast_cast,
    Fin.cast_refl, id_eq, Matrix.faceSplitFin_apply_colMajorEquiv, Matrix.piFaceSplit_apply]

private noncomputable def clusterBasisPrefix {d n : ℕ} {Node : Type*} [Fintype Node]
    [DecidableEq Node] (X : Fin n → EuclideanSpace ℝ (Fin d))
    (Ttree : ClusterTree.Tree (Fin n) Node)
    (boxOf : Node → ClusterTree.Box d) (pₛ : ℕ) (hpₛ : 0 < pₛ) (σ : Node)
    (k : ℕ) (hk : k ≤ d) : Matrix (Fin (Ttree.indexSet σ).card) (Fin (pₛ ^ k)) ℝ :=
  (Matrix.faceSplitFin fun j : Fin k ↦
    clusterBasisFactor X Ttree boxOf pₛ hpₛ σ ⟨j.1, lt_of_lt_of_le j.2 hk⟩).submatrix
      id (finCongr (by simp))

private lemma clusterBasisPrefix_apply_colMajor {d n : ℕ} {Node : Type*} [Fintype Node]
    [DecidableEq Node] (X : Fin n → EuclideanSpace ℝ (Fin d))
    (Ttree : ClusterTree.Tree (Fin n) Node)
    (boxOf : Node → ClusterTree.Box d) (pₛ : ℕ) (hpₛ : 0 < pₛ) (σ : Node) (m : ℕ)
    (hm : m ≤ d) (x : Fin (Ttree.indexSet σ).card) (idx : Fin m → Fin pₛ) :
    clusterBasisPrefix X Ttree boxOf pₛ hpₛ σ m hm x (colMajorEquivConst m pₛ idx) =
      ∏ j : Fin m,
        clusterBasisFactor X Ttree boxOf pₛ hpₛ σ ⟨j.1, lt_of_lt_of_le j.2 hm⟩ x (idx j) :=
  faceSplitFin_submatrix_colMajor (m := (Ttree.indexSet σ).card) _ _ x idx

private lemma clusterBasisPrefix_succ {d n : ℕ} {Node : Type*} [Fintype Node] [DecidableEq Node]
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Ttree : ClusterTree.Tree (Fin n) Node)
    (boxOf : Node → ClusterTree.Box d) (pₛ : ℕ) (hpₛ : 0 < pₛ) (σ : Node)
    (k : ℕ) (hk : k + 1 ≤ d) :
    clusterBasisPrefix X Ttree boxOf pₛ hpₛ σ (k + 1) hk =
      ((clusterBasisFactor X Ttree boxOf pₛ hpₛ σ ⟨k, hk⟩).faceSplit
        (clusterBasisPrefix X Ttree boxOf pₛ hpₛ σ k (Nat.le_of_succ_le hk))).submatrix
        id ((finCongr (pow_succ' pₛ k)).trans finProdFinEquiv.symm) := by
  ext x c; obtain ⟨idx, rfl⟩ := (colMajorEquivConst (k + 1) pₛ).surjective c
  rw [Matrix.submatrix_apply, id_eq, Equiv.trans_apply, finCongr_apply,
    colMajorEquivConst_succ idx, Matrix.faceSplit_apply]
  dsimp only
  rw [clusterBasisPrefix_apply_colMajor, clusterBasisPrefix_apply_colMajor,
    Fin.prod_univ_castSucc, mul_comm]; rfl

/-- Recursive Phase 3 left factor $\mathbf{S}_{b, \le k} \in
\mathbb{R}^{n_\sigma \times r_{b, k}}$ (`alg:offline`, lines 1831–1834), satisfying
$\mathbf{S}_{b, \le k+1} = (\mathbf{U}_{\sigma, k+1} \ltimes \mathbf{S}_{b, \le k})
\mathbf{G}_{b, k+1}^{\{2\}}$. -/
noncomputable def offlineLeftPrefix {d dθ pₛ pθ n : ℕ} {Node : Type*} [Fintype Node]
    [DecidableEq Node] (X : Fin n → EuclideanSpace ℝ (Fin d))
    (Ttree : ClusterTree.Tree (Fin n) Node)
    (boxOf : Node → ClusterTree.Box d) (hpₛ : 0 < pₛ) (σ : Node)
    {ranks : Fin (deltaDim d dθ + 1) → ℕ}
    (T : TensorTrain.TTDecomposition (deltaDim d dθ) (pttkModeDims d dθ pₛ pθ) ranks ℝ) :
    (k : ℕ) → (hk : k ≤ d) →
      Matrix (Fin (Ttree.indexSet σ).card)
        (Fin (ranks ⟨k, Nat.lt_succ_of_le (le_deltaDim_of_le hk)⟩)) ℝ
  | 0, _ => Matrix.of fun _ β ↦ if β.1 = 0 then 1 else 0
  | k + 1, hk =>
      let p : Fin (deltaDim d dθ) := ⟨k, lt_deltaDim_of_lt hk⟩
      ((clusterBasisFactor X Ttree boxOf pₛ hpₛ σ ⟨k, hk⟩).faceSplit
        (offlineLeftPrefix X Ttree boxOf hpₛ σ T k (Nat.le_of_succ_le hk))).submatrix
        id finProdFinEquiv.symm *
        ((coreUnfold2 (T.cores p)).submatrix
          (finCongr (congrArg (· * ranks p.castSucc)
            (pttkModeDims_left d dθ pₛ pθ ⟨k, hk⟩))).symm id :
          Matrix (Fin (pₛ * ranks ⟨k, Nat.lt_succ_of_le (le_deltaDim_of_le
            (Nat.le_of_succ_le hk))⟩))
            (Fin (ranks ⟨k + 1, Nat.lt_succ_of_le (le_deltaDim_of_le hk)⟩)) ℝ)

/-- Base case `k = 0` of `offlineLeftPrefix`. -/
@[simp]
theorem offlineLeftPrefix_zero {d dθ pₛ pθ n : ℕ} {Node : Type*} [Fintype Node] [DecidableEq Node]
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Ttree : ClusterTree.Tree (Fin n) Node)
    (boxOf : Node → ClusterTree.Box d) (hpₛ : 0 < pₛ) (σ : Node)
    {ranks : Fin (deltaDim d dθ + 1) → ℕ}
    (T : TensorTrain.TTDecomposition (deltaDim d dθ) (pttkModeDims d dθ pₛ pθ) ranks ℝ)
    (h0 : 0 ≤ d) :
    offlineLeftPrefix X Ttree boxOf hpₛ σ T 0 h0 =
      Matrix.of fun _ β ↦ if β.1 = 0 then 1 else 0 := by rfl

/-- Step equation `k + 1` of `offlineLeftPrefix`. -/
theorem offlineLeftPrefix_succ {d dθ pₛ pθ n : ℕ} {Node : Type*} [Fintype Node] [DecidableEq Node]
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Ttree : ClusterTree.Tree (Fin n) Node)
    (boxOf : Node → ClusterTree.Box d) (hpₛ : 0 < pₛ) (σ : Node)
    {ranks : Fin (deltaDim d dθ + 1) → ℕ}
    (T : TensorTrain.TTDecomposition (deltaDim d dθ) (pttkModeDims d dθ pₛ pθ) ranks ℝ)
    (k : ℕ) (hk : k + 1 ≤ d) :
    offlineLeftPrefix X Ttree boxOf hpₛ σ T (k + 1) hk =
      ((clusterBasisFactor X Ttree boxOf pₛ hpₛ σ ⟨k, hk⟩).faceSplit
        (offlineLeftPrefix X Ttree boxOf hpₛ σ T k (Nat.le_of_succ_le hk))).submatrix
        id finProdFinEquiv.symm *
        ((coreUnfold2 (T.cores ⟨k, lt_deltaDim_of_lt hk⟩)).submatrix
          (finCongr (congrArg (· * ranks (⟨k, lt_deltaDim_of_lt hk⟩ :
              Fin (deltaDim d dθ)).castSucc) (pttkModeDims_left d dθ pₛ pθ ⟨k, hk⟩))).symm id :
          Matrix (Fin (pₛ * ranks ⟨k, Nat.lt_succ_of_le (le_deltaDim_of_le
            (Nat.le_of_succ_le hk))⟩))
            (Fin (ranks ⟨k + 1, Nat.lt_succ_of_le (le_deltaDim_of_le hk)⟩)) ℝ) := by rfl

/-- Phase 3 offline left factor $\mathbf{S}_b \in \mathbb{R}^{n_\sigma \times r_{b, d}}$
(`alg:offline`, lines 1831–1834). -/
noncomputable def offlineLeftFactor {d dθ pₛ pθ n : ℕ} {Node : Type*} [Fintype Node]
    [DecidableEq Node] (X : Fin n → EuclideanSpace ℝ (Fin d))
    (Ttree : ClusterTree.Tree (Fin n) Node)
    (boxOf : Node → ClusterTree.Box d) (hpₛ : 0 < pₛ) (σ : Node)
    {ranks : Fin (deltaDim d dθ + 1) → ℕ}
    (T : TensorTrain.TTDecomposition (deltaDim d dθ) (pttkModeDims d dθ pₛ pθ) ranks ℝ) :
    Matrix (Fin (Ttree.indexSet σ).card)
      (Fin (ranks ⟨d, Nat.lt_succ_of_le (le_deltaDim_of_le le_rfl)⟩)) ℝ :=
  offlineLeftPrefix X Ttree boxOf hpₛ σ T d le_rfl

/-- Definitional expansion of `offlineLeftFactor`. -/
theorem offlineLeftFactor_def {d dθ pₛ pθ n : ℕ} {Node : Type*} [Fintype Node] [DecidableEq Node]
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Ttree : ClusterTree.Tree (Fin n) Node)
    (boxOf : Node → ClusterTree.Box d) (hpₛ : 0 < pₛ) (σ : Node)
    {ranks : Fin (deltaDim d dθ + 1) → ℕ}
    (T : TensorTrain.TTDecomposition (deltaDim d dθ) (pttkModeDims d dθ pₛ pθ) ranks ℝ) :
    offlineLeftFactor X Ttree boxOf hpₛ σ T =
      offlineLeftPrefix X Ttree boxOf hpₛ σ T d le_rfl := by rfl

private lemma offlineLeftPrefix_eq {d dθ pₛ pθ n : ℕ} {Node : Type*} [Fintype Node]
    [DecidableEq Node] (X : Fin n → EuclideanSpace ℝ (Fin d))
    (Ttree : ClusterTree.Tree (Fin n) Node)
    (boxOf : Node → ClusterTree.Box d) (hpₛ : 0 < pₛ) (σ : Node)
    {ranks : Fin (deltaDim d dθ + 1) → ℕ}
    (T : TensorTrain.TTDecomposition (deltaDim d dθ) (pttkModeDims d dθ pₛ pθ) ranks ℝ)
    (k : ℕ) (hk : k ≤ d) :
    offlineLeftPrefix X Ttree boxOf hpₛ σ T k hk =
      clusterBasisPrefix X Ttree boxOf pₛ hpₛ σ k hk * pttkLeftPrefix T k hk := by
  induction k with
  | zero =>
      ext x β
      have hz : clusterBasisPrefix X Ttree boxOf pₛ hpₛ σ 0 hk = Matrix.of fun _ _ ↦ 1 := by
        ext r c; rw [clusterBasisPrefix, Matrix.submatrix_apply, Matrix.faceSplitFin_zero]; rfl
      rw [offlineLeftPrefix_zero, hz, pttkLeftPrefix_zero, Matrix.mul_apply]
      simp only [Matrix.of_apply, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        pow_zero, nsmul_eq_mul, Nat.cast_one]
  | succ k ih =>
      rw [offlineLeftPrefix_succ, clusterBasisPrefix_succ, pttkLeftPrefix_succ,
        ← Matrix.mul_assoc, ih (Nat.le_of_succ_le hk)]
      congr 1
      rw [Matrix.submatrix_mul_equiv, Matrix.faceSplit_mul_kronecker, Matrix.mul_one]

/-- Exact Phase 3 identity $\mathbf{S}_b = \mathbf{U}_\sigma \mathbf{L}_b$ (`main_draft.tex`,
line 603). -/
theorem offlineLeftFactor_eq {d dθ pₛ pθ n : ℕ} {Node : Type*} [Fintype Node] [DecidableEq Node]
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Ttree : ClusterTree.Tree (Fin n) Node)
    (boxOf : Node → ClusterTree.Box d) (hpₛ : 0 < pₛ) (σ : Node)
    {ranks : Fin (deltaDim d dθ + 1) → ℕ}
    (T : TensorTrain.TTDecomposition (deltaDim d dθ) (pttkModeDims d dθ pₛ pθ) ranks ℝ) :
    offlineLeftFactor X Ttree boxOf hpₛ σ T =
      clusterBasis X Ttree boxOf pₛ hpₛ σ * pttkLeftMat T := by
  have hd : clusterBasisPrefix X Ttree boxOf pₛ hpₛ σ d le_rfl =
      clusterBasis X Ttree boxOf pₛ hpₛ σ := by
    ext x c; simp [clusterBasisPrefix, clusterBasis_def, Matrix.faceSplitFin_eq_piFaceSplit]
  rw [offlineLeftFactor_def, pttkLeftMat_def, ← hd]
  exact offlineLeftPrefix_eq X Ttree boxOf hpₛ σ T d le_rfl

private noncomputable def clusterBasisSuffix {d n : ℕ} {Node : Type*} [Fintype Node]
    [DecidableEq Node] (X : Fin n → EuclideanSpace ℝ (Fin d))
    (Ttree : ClusterTree.Tree (Fin n) Node)
    (boxOf : Node → ClusterTree.Box d) (pₛ : ℕ) (hpₛ : 0 < pₛ) (τ : Node)
    (m : ℕ) (hm : m ≤ d) : Matrix (Fin (Ttree.indexSet τ).card) (Fin (pₛ ^ (d - m))) ℝ :=
  (Matrix.faceSplitFin fun a : Fin (d - m) ↦
    clusterBasisFactor X Ttree boxOf pₛ hpₛ τ ⟨m + a.1, by omega⟩).submatrix
      id (finCongr (by simp))

private lemma clusterBasisSuffix_apply_colMajor {d n : ℕ} {Node : Type*} [Fintype Node]
    [DecidableEq Node] (X : Fin n → EuclideanSpace ℝ (Fin d))
    (Ttree : ClusterTree.Tree (Fin n) Node)
    (boxOf : Node → ClusterTree.Box d) (pₛ : ℕ) (hpₛ : 0 < pₛ) (τ : Node) (k : ℕ)
    (hk : k ≤ d) (y : Fin (Ttree.indexSet τ).card) (idx : Fin (d - k) → Fin pₛ) :
    clusterBasisSuffix X Ttree boxOf pₛ hpₛ τ k hk y (colMajorEquivConst (d - k) pₛ idx) =
      ∏ a : Fin (d - k),
        clusterBasisFactor X Ttree boxOf pₛ hpₛ τ ⟨k + a.1, by omega⟩ y (idx a) :=
  faceSplitFin_submatrix_colMajor (m := (Ttree.indexSet τ).card) _ _ y idx

private lemma clusterBasisSuffix_zero_submatrix {d n : ℕ} {Node : Type*} [Fintype Node]
    [DecidableEq Node] (X : Fin n → EuclideanSpace ℝ (Fin d))
    (Ttree : ClusterTree.Tree (Fin n) Node)
    (boxOf : Node → ClusterTree.Box d) (pₛ : ℕ) (hpₛ : 0 < pₛ) (τ : Node) :
    (clusterBasisSuffix X Ttree boxOf pₛ hpₛ τ 0 (Nat.zero_le d)).submatrix id
        (finCongr (congrArg (pₛ ^ ·) (Nat.sub_zero d))) =
      clusterBasis X Ttree boxOf pₛ hpₛ τ := by
  ext y c; obtain ⟨j, rfl⟩ := (colMajorEquivConst d pₛ).surjective c
  have hcol : finCongr (congrArg (pₛ ^ ·) (Nat.sub_zero d)) (colMajorEquivConst d pₛ j) =
      colMajorEquivConst (d - 0) pₛ (fun a ↦ j ⟨0 + a.1, by omega⟩) := by
    ext; simp only [finCongr_apply, Fin.val_cast, val_colMajorEquivConst_eq]
    exact Fintype.sum_equiv (finCongr (Nat.sub_zero d).symm) _ _ fun a ↦ by simp
  rw [Matrix.submatrix_apply, id_eq, hcol,
    clusterBasisSuffix_apply_colMajor X Ttree boxOf pₛ hpₛ τ 0 (Nat.zero_le d) y,
    clusterBasis_def, faceSplitFin_submatrix_colMajor]
  exact Fintype.prod_equiv (finCongr (Nat.sub_zero d)) _ _ fun a ↦ by simp

private lemma clusterBasisSuffix_transpose_step {d n : ℕ} {Node : Type*} [Fintype Node]
    [DecidableEq Node] (X : Fin n → EuclideanSpace ℝ (Fin d))
    (Ttree : ClusterTree.Tree (Fin n) Node)
    (boxOf : Node → ClusterTree.Box d) (pₛ : ℕ) (hpₛ : 0 < pₛ) (τ : Node)
    (m : ℕ) (hlt : m < d) :
    (clusterBasisSuffix X Ttree boxOf pₛ hpₛ τ m hlt.le)ᵀ =
      (((clusterBasisSuffix X Ttree boxOf pₛ hpₛ τ (m + 1) hlt)ᵀ).khatriRao
          ((clusterBasisFactor X Ttree boxOf pₛ hpₛ τ ⟨m, hlt⟩)ᵀ)).submatrix
        ((finCongr (pow_sub_succ pₛ hlt)).trans finProdFinEquiv.symm) id := by
  ext c y; obtain ⟨j, rfl⟩ := (colMajorEquivConst (d - m) pₛ).surjective c
  have hcol := colMajorEquivConst_sub_succ hlt j
  simp only [Matrix.transpose_apply, Matrix.submatrix_apply, id_eq, hcol, Matrix.khatriRao_apply]
  rw [clusterBasisSuffix_apply_colMajor, clusterBasisSuffix_apply_colMajor]
  have hprod : (∏ a : Fin (d - m),
        clusterBasisFactor X Ttree boxOf pₛ hpₛ τ ⟨m + a.1, by omega⟩ y (j a)) =
      ∏ a : Fin (d - (m + 1) + 1),
        clusterBasisFactor X Ttree boxOf pₛ hpₛ τ ⟨m + a.1, by omega⟩ y (j ⟨a.1, by omega⟩) :=
    Fintype.prod_equiv (finCongr (by omega : d - m = d - (m + 1) + 1)) _ _ fun a ↦ by simp
  rw [hprod, Fin.prod_univ_succ, mul_comm]; congr 1
  exact Finset.prod_congr rfl fun a _ ↦ by simp [Nat.add_assoc, Nat.add_comm 1]

/-- Recursive Phase 3 intermediate right factor $\mathbf{T}_{b, \ge m} \in
\mathbb{R}^{r_{b, d+d_\theta+m} \times n_\tau}$ (`alg:offline`, lines 1835–1838), satisfying
$\mathbf{T}_{b, \ge m} = \mathbf{G}_{b, d+d_\theta+m+1}^{\{1\}}
(\mathbf{T}_{b, \ge m+1} \rtimes \mathbf{U}_{\tau, m+1}^\top)$. -/
noncomputable def offlineRightSuffixTranspose {d dθ pₛ pθ n : ℕ} {Node : Type*} [Fintype Node]
    [DecidableEq Node] (X : Fin n → EuclideanSpace ℝ (Fin d))
    (Ttree : ClusterTree.Tree (Fin n) Node)
    (boxOf : Node → ClusterTree.Box d) (hpₛ : 0 < pₛ) (τ : Node)
    {ranks : Fin (deltaDim d dθ + 1) → ℕ}
    (T : TensorTrain.TTDecomposition (deltaDim d dθ) (pttkModeDims d dθ pₛ pθ) ranks ℝ)
    (m : ℕ) (hm : m ≤ d) :
    Matrix (Fin (ranks ⟨d + dθ + m, Nat.lt_succ_of_le (add_add_le_deltaDim hm)⟩))
      (Fin (Ttree.indexSet τ).card) ℝ :=
  if hlt : m < d then
    let p : Fin (deltaDim d dθ) := ⟨d + dθ + m, add_add_lt_deltaDim hlt⟩
    ((coreUnfold1 (T.cores p)).submatrix id
        (finCongr (congrArg (ranks p.succ * ·) (pttkModeDims_right d dθ pₛ pθ ⟨m, hlt⟩))).symm :
      Matrix (Fin (ranks ⟨d + dθ + m, Nat.lt_succ_of_le (add_add_le_deltaDim hm)⟩))
        (Fin (ranks ⟨d + dθ + (m + 1), Nat.lt_succ_of_le (add_add_le_deltaDim hlt)⟩ * pₛ)) ℝ) *
      ((offlineRightSuffixTranspose X Ttree boxOf hpₛ τ T (m + 1) hlt).khatriRao
        (clusterBasisFactor X Ttree boxOf pₛ hpₛ τ ⟨m, hlt⟩)ᵀ).submatrix
        finProdFinEquiv.symm id
  else
    Matrix.of fun α _ ↦ if α.1 = 0 then 1 else 0
termination_by d - m
decreasing_by omega

/-- Phase 3 offline right factor $\mathbf{T}_b \in \mathbb{R}^{n_\tau \times r_{b, d+d_\theta}}$
obtained by transposing the completed recurrence (`alg:offline`, line 1839). -/
noncomputable def offlineRightFactor {d dθ pₛ pθ n : ℕ} {Node : Type*} [Fintype Node]
    [DecidableEq Node] (X : Fin n → EuclideanSpace ℝ (Fin d))
    (Ttree : ClusterTree.Tree (Fin n) Node)
    (boxOf : Node → ClusterTree.Box d) (hpₛ : 0 < pₛ) (τ : Node)
    {ranks : Fin (deltaDim d dθ + 1) → ℕ}
    (T : TensorTrain.TTDecomposition (deltaDim d dθ) (pttkModeDims d dθ pₛ pθ) ranks ℝ) :
    Matrix (Fin (Ttree.indexSet τ).card)
      (Fin (ranks ⟨d + dθ, Nat.lt_succ_of_le (add_add_le_deltaDim (Nat.zero_le d))⟩)) ℝ :=
  (offlineRightSuffixTranspose X Ttree boxOf hpₛ τ T 0 (Nat.zero_le d))ᵀ

/-- Definitional expansion of `offlineRightFactor`. -/
theorem offlineRightFactor_def {d dθ pₛ pθ n : ℕ} {Node : Type*} [Fintype Node] [DecidableEq Node]
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Ttree : ClusterTree.Tree (Fin n) Node)
    (boxOf : Node → ClusterTree.Box d) (hpₛ : 0 < pₛ) (τ : Node)
    {ranks : Fin (deltaDim d dθ + 1) → ℕ}
    (T : TensorTrain.TTDecomposition (deltaDim d dθ) (pttkModeDims d dθ pₛ pθ) ranks ℝ) :
    offlineRightFactor X Ttree boxOf hpₛ τ T =
      (offlineRightSuffixTranspose X Ttree boxOf hpₛ τ T 0 (Nat.zero_le d))ᵀ := by rfl

private lemma offlineRightSuffixTranspose_eq {d dθ pₛ pθ n : ℕ} {Node : Type*} [Fintype Node]
    [DecidableEq Node] (X : Fin n → EuclideanSpace ℝ (Fin d))
    (Ttree : ClusterTree.Tree (Fin n) Node)
    (boxOf : Node → ClusterTree.Box d) (hpₛ : 0 < pₛ) (τ : Node)
    {ranks : Fin (deltaDim d dθ + 1) → ℕ}
    (T : TensorTrain.TTDecomposition (deltaDim d dθ) (pttkModeDims d dθ pₛ pθ) ranks ℝ) :
    ∀ (t m : ℕ) (hm : m ≤ d), d - m = t →
      pttkRightSuffixTranspose T m hm * (clusterBasisSuffix X Ttree boxOf pₛ hpₛ τ m hm)ᵀ =
        offlineRightSuffixTranspose X Ttree boxOf hpₛ τ T m hm := by
  intro t; induction t with
  | zero =>
      intro m hm hdiff; have hmd : m = d := by omega
      ext α y; rw [Matrix.mul_apply, pttkRightSuffixTranspose, offlineRightSuffixTranspose]
      simp only [show ¬ m < d by omega, ↓reduceDIte, Matrix.of_apply, Matrix.transpose_apply]
      have hone : ∀ c, clusterBasisSuffix X Ttree boxOf pₛ hpₛ τ m hm y c = 1 := fun c ↦ by
        rw [clusterBasisSuffix, Matrix.submatrix_apply, id_eq, Matrix.faceSplitFin_eq_piFaceSplit,
          Matrix.submatrix_apply, id_eq, Matrix.piFaceSplit_apply]
        exact Finset.prod_eq_one fun a _ ↦ absurd a.2 (by omega)
      simp_rw [hone, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      rw [show pₛ ^ (d - m) = 1 by rw [hmd, Nat.sub_self, pow_zero], nsmul_eq_mul,
        Nat.cast_one, one_mul]
  | succ t ih =>
      intro m hm hdiff; have hlt : m < d := by omega
      rw [pttkRightSuffixTranspose, offlineRightSuffixTranspose]
      simp only [hlt, ↓reduceDIte, Matrix.mul_assoc]; congr 1
      rw [clusterBasisSuffix_transpose_step X Ttree boxOf pₛ hpₛ τ m hlt,
        Matrix.submatrix_mul_equiv, Matrix.kronecker_mul_khatriRao, Matrix.one_mul,
        ih (m + 1) hlt (by omega)]

/-- Exact Phase 3 identity $\mathbf{T}_b = \mathbf{U}_\tau \mathbf{R}_b$ (`main_draft.tex`,
line 603). -/
theorem offlineRightFactor_eq {d dθ pₛ pθ n : ℕ} {Node : Type*} [Fintype Node] [DecidableEq Node]
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Ttree : ClusterTree.Tree (Fin n) Node)
    (boxOf : Node → ClusterTree.Box d) (hpₛ : 0 < pₛ) (τ : Node)
    {ranks : Fin (deltaDim d dθ + 1) → ℕ}
    (T : TensorTrain.TTDecomposition (deltaDim d dθ) (pttkModeDims d dθ pₛ pθ) ranks ℝ) :
    offlineRightFactor X Ttree boxOf hpₛ τ T =
      clusterBasis X Ttree boxOf pₛ hpₛ τ * (pttkRightMatTranspose T)ᵀ := by
  have heq := offlineRightSuffixTranspose_eq X Ttree boxOf hpₛ τ T d 0 (Nat.zero_le d) rfl
  have hmul : pttkRightMatTranspose T * (clusterBasis X Ttree boxOf pₛ hpₛ τ)ᵀ =
      pttkRightSuffixTranspose T 0 (Nat.zero_le d) *
        (clusterBasisSuffix X Ttree boxOf pₛ hpₛ τ 0 (Nat.zero_le d))ᵀ := by
    rw [pttkRightMatTranspose_def, ← clusterBasisSuffix_zero_submatrix X Ttree boxOf pₛ hpₛ τ]
    ext α y; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
    exact (finCongr (congrArg (pₛ ^ ·) (Nat.sub_zero d))).sum_comp
      (fun c ↦ pttkRightSuffixTranspose T 0 (Nat.zero_le d) α c *
        clusterBasisSuffix X Ttree boxOf pₛ hpₛ τ 0 (Nat.zero_le d) y c)
  rw [← hmul] at heq
  rw [offlineRightFactor_def, ← heq, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Exact equivalence of Phase 3 offline/online evaluation with the full PTTK far-field block
factorization (`main_draft.tex`, line 622 and `alg:offline`):
$\mathbf{S}_b \mathbf{H}_b(\vec{\theta}) \mathbf{T}_b^\top =
\mathbf{U}_\sigma (\mathbf{L}_b \mathbf{H}_b(\vec{\theta})
\mathbf{R}_b^\top) \mathbf{U}_\tau^\top$. -/
theorem offlinePhase3_eq {d dθ pₛ pθ n : ℕ} {Node : Type*} [Fintype Node] [DecidableEq Node]
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Ttree : ClusterTree.Tree (Fin n) Node)
    (boxOf : Node → ClusterTree.Box d) (Bθ : ClusterTree.Box dθ) (hpₛ : 0 < pₛ)
    (hpθ : 0 < pθ) (σ τ : Node) {ranks : Fin (deltaDim d dθ + 1) → ℕ}
    (T : TensorTrain.TTDecomposition (deltaDim d dθ) (pttkModeDims d dθ pₛ pθ) ranks ℝ)
    (θ : EuclideanSpace ℝ (Fin dθ)) :
    offlineLeftFactor X Ttree boxOf hpₛ σ T * pttkOnlineParamMat T Bθ hpθ θ *
        (offlineRightFactor X Ttree boxOf hpₛ τ T)ᵀ =
      clusterBasis X Ttree boxOf pₛ hpₛ σ *
        (pttkLeftMat T * pttkOnlineParamMat T Bθ hpθ θ * pttkRightMatTranspose T) *
        (clusterBasis X Ttree boxOf pₛ hpₛ τ)ᵀ := by
  rw [offlineLeftFactor_eq, offlineRightFactor_eq, Matrix.transpose_mul,
    Matrix.transpose_transpose]
  simp only [Matrix.mul_assoc]

end Papers.arxiv_2511_03109
