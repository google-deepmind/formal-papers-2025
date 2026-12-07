module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tommi Heikkilä, "MultiResolution Low-Rank
   Regularization of Dynamic Imaging Problems", arXiv:2502.20977 (v1),
   https://arxiv.org/abs/2502.20977, DOI: https://doi.org/10.1007/978-3-031-92366-1_6. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_20977.LowRankOperator

/-!
# Non-Overlapping Patch Partitions, Patched Casorati Operator, and Locally Low-Rank (LLR) Method

This module formalizes Section 2.1 (`Locally low-rank methods`) of Tommi Heikkilä,
*MultiResolution Low-Rank Regularization of Dynamic Imaging Problems* (`arXiv:2502.20977v1`).

## Main declarations

* `Papers.arxiv_2502_20977.PatchPartition`,
  `Papers.arxiv_2502_20977.uniformSquarePartition`: non-overlapping spatial patch partitions of
  an `Nr × Nc` image grid with arbitrary per-patch pixel counts `\bm{p}(k)` as well as uniform
  `p × p` square patch tilings.
* `Papers.arxiv_2502_20977.patchedCasoratiOp`,
  `Papers.arxiv_2502_20977.patchedCasoratiInv`,
  `Papers.arxiv_2502_20977.sum_frobeniusBilin_patchedCasoratiOp`: the patched Casorati operator
  `\mathcal{M}_{\bm{p}}`, its exact inverse `\mathcal{M}_{\bm{p}}^{-1}`, and patchwise Frobenius
  inner product preservation.
* `Papers.arxiv_2502_20977.llrFunctional`: the Locally Low-Rank (LLR) regularization objective.
* `Papers.arxiv_2502_20977.patchedLowRankOp`, `Papers.arxiv_2502_20977.patchedLowRankAdj`,
  `Papers.arxiv_2502_20977.patchedLowRankOp_adjoint_inner`,
  `Papers.arxiv_2502_20977.patchedLowRankOp_patchedLowRankAdj`,
  `Papers.arxiv_2502_20977.llrFunctional_eq_patchedLowRankOp_l1`: the patched low-rank operator
  `\mathcal{L}_{\bm{p}}`, its adjoint `\mathcal{L}_{\bm{p}}^*`, co-isometry, and `\ell^1`
  equivalence with `\mathrm{LLR}`.

## Source correspondence

Corresponds to `main.tex`, Subsection 2.1 (Figure 1 and LLR objective, lines 214–284).
-/

public section

namespace Papers.arxiv_2502_20977

open scoped Matrix Matrix.Norms.Frobenius

/-! ### 1. Non-Overlapping Spatial Patch Partitions -/

section PatchPartitions

/-- A partition of the `Nr × Nc` pixel grid into `K` non-overlapping spatial patches, where the
`k`-th patch contains `patchSize k` pixels indexed bijectively by `pixelEquiv`. -/
@[ext]
structure PatchPartition (Nr Nc K : ℕ) where
  /-- Number of pixels `\bm{p}(k)` in the `k`-th patch. -/
  patchSize : Fin K → ℕ
  /-- Bijection assigning each `(k, idx)` pair to its `(row, col)` pixel coordinate. -/
  pixelEquiv : (Σ k : Fin K, Fin (patchSize k)) ≃ (Fin Nr × Fin Nc)

/-- Single-patch partition covering the entire `Nr × Nc` frame in column-major order. -/
@[expose] def globalPatchPartition (Nr Nc : ℕ) : PatchPartition Nr Nc 1 where
  patchSize := fun _ ↦ Nr * Nc
  pixelEquiv :=
    { toFun := fun q ↦ (colMajorEquiv Nr Nc).symm q.2
      invFun := fun p ↦ ⟨0, colMajorEquiv Nr Nc p⟩
      left_inv := fun ⟨k, idx⟩ ↦ by fin_cases k; simp
      right_inv := fun p ↦ by simp }

@[simp, grind =]
theorem globalPatchPartition_pixelEquiv_apply (Nr Nc : ℕ)
    (idx : Fin ((globalPatchPartition Nr Nc).patchSize 0)) :
    (globalPatchPartition Nr Nc).pixelEquiv ⟨0, idx⟩ = (colMajorEquiv Nr Nc).symm idx := by rfl

/-- Uniform `p × p` non-overlapping square patch partition of a `(Kr * p) × (Kc * p)` grid into
`Kr * Kc` patches, with column-major pixel ordering inside each `p × p` patch (`fig:casoratis`). -/
def uniformSquarePartition (p Kr Kc : ℕ) : PatchPartition (Kr * p) (Kc * p) (Kr * Kc) where
  patchSize := fun _ ↦ p * p
  pixelEquiv :=
    ((Equiv.sigmaEquivProd (Fin (Kr * Kc)) (Fin (p * p))).trans
      ((colMajorEquiv Kr Kc).symm.prodCongr (colMajorEquiv p p).symm)).trans
      ((Equiv.prodProdProdComm (Fin Kr) (Fin Kc) (Fin p) (Fin p)).trans
        (finProdFinEquiv.prodCongr finProdFinEquiv))

end PatchPartitions

/-! ### 2. Patched Casorati Operator `\mathcal{M}_{\bm{p}}` and Inverse `\mathcal{M}_{\bm{p}}^{-1}`
-/

section PatchedCasorati

/-- Patched Casorati operator
`\mathcal{M}_{\bm{p}} : \bm{f} \mapsto (F_k)_{k=1}^K`, mapping an image sequence to `K` patch
Casorati matrices `F_k \in \mathbb{R}^{\bm{p}(k) \times T}`. -/
def patchedCasoratiOp {T Nr Nc K : ℕ} (P : PatchPartition Nr Nc K) :
    ImageSeq T Nr Nc →ₗ[ℝ] (∀ k : Fin K, Matrix (Fin (P.patchSize k)) (Fin T) ℝ) where
  toFun f k := Matrix.of fun idx t ↦
    let px := P.pixelEquiv ⟨k, idx⟩
    seqEntry f t px.1 px.2
  map_add' f g := by ext k idx t; simp [seqEntry_def]
  map_smul' c f := by ext k idx t; simp [seqEntry_def]

/-- Definitional expansion of `patchedCasoratiOp`. -/
theorem patchedCasoratiOp_def {T Nr Nc K : ℕ} (P : PatchPartition Nr Nc K) :
    ⇑(patchedCasoratiOp (T := T) P) = fun f k ↦ Matrix.of fun idx t ↦
      let px := P.pixelEquiv ⟨k, idx⟩
      seqEntry f t px.1 px.2 := by rfl

@[simp, grind =]
theorem patchedCasoratiOp_apply {T Nr Nc K : ℕ} (P : PatchPartition Nr Nc K)
    (f : ImageSeq T Nr Nc) (k : Fin K) (idx : Fin (P.patchSize k)) (t : Fin T) :
    patchedCasoratiOp P f k idx t =
      let px := P.pixelEquiv ⟨k, idx⟩
      seqEntry f t px.1 px.2 := by rfl

/-- Inverse patched Casorati operator
`\mathcal{M}_{\bm{p}}^{-1} : (F_k)_{k=1}^K \mapsto \bm{f}`, reassembling the `K` patch Casorati
matrices into a full `T`-frame `Nr × Nc` image sequence. -/
def patchedCasoratiInv {T Nr Nc K : ℕ} (P : PatchPartition Nr Nc K) :
    (∀ k : Fin K, Matrix (Fin (P.patchSize k)) (Fin T) ℝ) →ₗ[ℝ] ImageSeq T Nr Nc where
  toFun F := WithLp.toLp 2 fun q : Fin T × Fin Nr × Fin Nc ↦
    let s := P.pixelEquiv.symm (q.2.1, q.2.2)
    F s.1 s.2 q.1
  map_add' F G := by ext ⟨t, i, j⟩; rfl
  map_smul' c F := by ext ⟨t, i, j⟩; rfl

/-- Definitional expansion of `patchedCasoratiInv`. -/
theorem patchedCasoratiInv_def {T Nr Nc K : ℕ} (P : PatchPartition Nr Nc K) :
    ⇑(patchedCasoratiInv (T := T) P) = fun F ↦ WithLp.toLp 2 fun q : Fin T × Fin Nr × Fin Nc ↦
      let s := P.pixelEquiv.symm (q.2.1, q.2.2)
      F s.1 s.2 q.1 := by rfl

@[simp, grind =]
theorem patchedCasoratiInv_patchedCasoratiOp {T Nr Nc K : ℕ} (P : PatchPartition Nr Nc K)
    (f : ImageSeq T Nr Nc) :
    patchedCasoratiInv P (patchedCasoratiOp P f) = f := by
  ext ⟨t, i, j⟩
  simp [patchedCasoratiInv, patchedCasoratiOp, seqEntry_def]

@[simp, grind =]
theorem patchedCasoratiOp_patchedCasoratiInv {T Nr Nc K : ℕ} (P : PatchPartition Nr Nc K)
    (F : ∀ k : Fin K, Matrix (Fin (P.patchSize k)) (Fin T) ℝ) :
    patchedCasoratiOp P (patchedCasoratiInv P F) = F := by
  ext k idx t
  have hs : P.pixelEquiv.symm ((P.pixelEquiv ⟨k, idx⟩).1, (P.pixelEquiv ⟨k, idx⟩).2) =
      ⟨k, idx⟩ :=
    P.pixelEquiv.symm_apply_apply ⟨k, idx⟩
  simp only [patchedCasoratiOp_apply, patchedCasoratiInv, LinearMap.coe_mk, AddHom.coe_mk,
    seqEntry_def]
  rw [hs]

/-- Patchwise Frobenius inner product preservation:
`\sum_{k=1}^K \langle (\mathcal{M}_{\bm{p}}\bm{f})_k, (\mathcal{M}_{\bm{p}}\bm{g})_k \rangle_F =
\langle \bm{f}, \bm{g} \rangle`. -/
theorem sum_frobeniusBilin_patchedCasoratiOp {T Nr Nc K : ℕ} (P : PatchPartition Nr Nc K)
    (f g : ImageSeq T Nr Nc) :
    ∑ k : Fin K,
        Matrix.frobeniusBilin (Fin (P.patchSize k)) (Fin T)
          (patchedCasoratiOp P f k) (patchedCasoratiOp P g k) =
      inner ℝ f g := by
  simp only [Matrix.frobeniusBilin_apply, patchedCasoratiOp_apply]
  conv_lhs => enter [2, k]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  have hsigma : ∀ t : Fin T,
      (∑ k : Fin K, ∑ idx : Fin (P.patchSize k),
        seqEntry f t (P.pixelEquiv ⟨k, idx⟩).1 (P.pixelEquiv ⟨k, idx⟩).2 *
          seqEntry g t (P.pixelEquiv ⟨k, idx⟩).1 (P.pixelEquiv ⟨k, idx⟩).2) =
      ∑ px : Fin Nr × Fin Nc, seqEntry f t px.1 px.2 * seqEntry g t px.1 px.2 := by
    intro t
    rw [← Fintype.sum_sigma (fun s : Σ k : Fin K, Fin (P.patchSize k) ↦
      seqEntry f t (P.pixelEquiv s).1 (P.pixelEquiv s).2 *
        seqEntry g t (P.pixelEquiv s).1 (P.pixelEquiv s).2)]
    exact P.pixelEquiv.sum_comp (fun px : Fin Nr × Fin Nc ↦
      seqEntry f t px.1 px.2 * seqEntry g t px.1 px.2)
  simp_rw [hsigma]
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ ↦
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [seqEntry_def, star_trivial, mul_comm]

end PatchedCasorati

/-! ### 3. Locally Low-Rank (LLR) Objective and Patched Low-Rank Operator `\mathcal{L}_{\bm{p}}` -/

section LLR

/-- Locally Low-Rank (LLR) regularization functional (`main.tex:276–278`):
`\mathrm{LLR}(\bm{f}) = \|\bm{\mathcal{A}}\bm{f} - \bm{m}\|_2^2 +
\lambda \sum_{k=1}^K \|(\mathcal{M}_{\bm{p}}\bm{f})_k\|_*`. -/
noncomputable def llrFunctional {T Nr Nc K : ℕ} {M : Fin T → ℕ} (P : PatchPartition Nr Nc K)
    (A : ∀ t : Fin T, ImageFrame Nr Nc →ₗ[ℝ] EuclideanSpace ℝ (Fin (M t)))
    (m : MeasurementSeq M) (lam : ℝ) (f : ImageSeq T Nr Nc) : ℝ :=
  ‖blockDiagForward A f - m‖ ^ 2 +
    lam * ∑ k : Fin K, Matrix.nuclearNorm (patchedCasoratiOp P f k)

/-- Definitional expansion of `llrFunctional`. -/
theorem llrFunctional_def {T Nr Nc K : ℕ} {M : Fin T → ℕ} (P : PatchPartition Nr Nc K)
    (A : ∀ t : Fin T, ImageFrame Nr Nc →ₗ[ℝ] EuclideanSpace ℝ (Fin (M t)))
    (m : MeasurementSeq M) (lam : ℝ) (f : ImageSeq T Nr Nc) :
    llrFunctional P A m lam f =
      ‖blockDiagForward A f - m‖ ^ 2 +
        lam * ∑ k : Fin K, Matrix.nuclearNorm (patchedCasoratiOp P f k) :=
  by rfl

/-- Non-negativity of `llrFunctional` for `0 ≤ lam`. -/
theorem llrFunctional_nonneg {T Nr Nc K : ℕ} {M : Fin T → ℕ} (P : PatchPartition Nr Nc K)
    (A : ∀ t : Fin T, ImageFrame Nr Nc →ₗ[ℝ] EuclideanSpace ℝ (Fin (M t)))
    (m : MeasurementSeq M) {lam : ℝ} (hlam : 0 ≤ lam) (f : ImageSeq T Nr Nc) :
    0 ≤ llrFunctional P A m lam f := by
  rw [llrFunctional_def P A m lam f]
  refine add_nonneg (sq_nonneg _) (mul_nonneg hlam ?_)
  exact Finset.sum_nonneg fun k _ ↦ Matrix.nuclearNorm_nonneg _

/-- Patched low-rank analysis operator
`\mathcal{L}_{\bm{p}} : \bm{x} \mapsto
(\mathrm{diag}(U_k^T (\mathcal{M}_{\bm{p}}\bm{x})_k V_k))_{k=1}^K`
(line 279 and Section 3). -/
def patchedLowRankOp {T Nr Nc K : ℕ} (P : PatchPartition Nr Nc K) (r : Fin K → ℕ)
    (U : ∀ k : Fin K, Matrix (Fin (P.patchSize k)) (Fin (r k)) ℝ)
    (V : ∀ k : Fin K, Matrix (Fin T) (Fin (r k)) ℝ) :
    ImageSeq T Nr Nc →ₗ[ℝ] EuclideanSpace ℝ (Σ k : Fin K, Fin (r k)) where
  toFun x := WithLp.toLp 2 fun q : Σ k : Fin K, Fin (r k) ↦
    Matrix.diag ((U q.1)ᵀ * patchedCasoratiOp P x q.1 * V q.1) q.2
  map_add' x y := by
    ext ⟨k, i⟩
    simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c x := by
    ext ⟨k, i⟩
    simp [Matrix.mul_smul, Matrix.smul_mul]

/-- Definitional expansion of `patchedLowRankOp`. -/
theorem patchedLowRankOp_def {T Nr Nc K : ℕ} (P : PatchPartition Nr Nc K) (r : Fin K → ℕ)
    (U : ∀ k : Fin K, Matrix (Fin (P.patchSize k)) (Fin (r k)) ℝ)
    (V : ∀ k : Fin K, Matrix (Fin T) (Fin (r k)) ℝ) :
    ⇑(patchedLowRankOp (T := T) P r U V) =
      fun x ↦ WithLp.toLp 2 fun q : Σ k : Fin K, Fin (r k) ↦
        Matrix.diag ((U q.1)ᵀ * patchedCasoratiOp P x q.1 * V q.1) q.2 := by rfl

@[simp, grind =]
theorem patchedLowRankOp_apply {T Nr Nc K : ℕ} (P : PatchPartition Nr Nc K) (r : Fin K → ℕ)
    (U : ∀ k : Fin K, Matrix (Fin (P.patchSize k)) (Fin (r k)) ℝ)
    (V : ∀ k : Fin K, Matrix (Fin T) (Fin (r k)) ℝ)
    (x : ImageSeq T Nr Nc) (k : Fin K) (i : Fin (r k)) :
    WithLp.ofLp (patchedLowRankOp P r U V x) ⟨k, i⟩ =
      ((U k)ᵀ * patchedCasoratiOp P x k * V k) i i := by rfl

/-- Adjoint synthesis operator
`\mathcal{L}_{\bm{p}}^* : (y_k)_{k=1}^K \mapsto
\mathcal{M}_{\bm{p}}^{-1}((U_k \mathrm{diag}^*(y_k) V_k^T)_{k=1}^K)`. -/
def patchedLowRankAdj {T Nr Nc K : ℕ} (P : PatchPartition Nr Nc K) (r : Fin K → ℕ)
    (U : ∀ k : Fin K, Matrix (Fin (P.patchSize k)) (Fin (r k)) ℝ)
    (V : ∀ k : Fin K, Matrix (Fin T) (Fin (r k)) ℝ) :
    EuclideanSpace ℝ (Σ k : Fin K, Fin (r k)) →ₗ[ℝ] ImageSeq T Nr Nc where
  toFun y := patchedCasoratiInv P fun k ↦
    U k * Matrix.diagonal (fun i : Fin (r k) ↦ WithLp.ofLp y ⟨k, i⟩) * (V k)ᵀ
  map_add' y z := by
    have hd : ∀ k : Fin K,
        Matrix.diagonal (fun i : Fin (r k) ↦ WithLp.ofLp (y + z) ⟨k, i⟩) =
        Matrix.diagonal (fun i : Fin (r k) ↦ WithLp.ofLp y ⟨k, i⟩) +
          Matrix.diagonal (fun i : Fin (r k) ↦ WithLp.ofLp z ⟨k, i⟩) := by
      intro k; ext i j; by_cases h : i = j <;> simp [Matrix.diagonal, h]
    have hmat : (fun k : Fin K ↦
        U k * Matrix.diagonal (fun i : Fin (r k) ↦ WithLp.ofLp (y + z) ⟨k, i⟩) * (V k)ᵀ) =
        (fun k : Fin K ↦
          U k * Matrix.diagonal (fun i : Fin (r k) ↦ WithLp.ofLp y ⟨k, i⟩) * (V k)ᵀ) +
        (fun k : Fin K ↦
          U k * Matrix.diagonal (fun i : Fin (r k) ↦ WithLp.ofLp z ⟨k, i⟩) * (V k)ᵀ) := by
      funext k
      simp only [Pi.add_apply, hd k, Matrix.mul_add, Matrix.add_mul]
    rw [hmat, map_add]
  map_smul' c y := by
    have hd : ∀ k : Fin K,
        Matrix.diagonal (fun i : Fin (r k) ↦ WithLp.ofLp (c • y) ⟨k, i⟩) =
        c • Matrix.diagonal (fun i : Fin (r k) ↦ WithLp.ofLp y ⟨k, i⟩) := by
      intro k; ext i j; by_cases h : i = j <;> simp [Matrix.diagonal, h]
    have hmat : (fun k : Fin K ↦
        U k * Matrix.diagonal (fun i : Fin (r k) ↦ WithLp.ofLp (c • y) ⟨k, i⟩) * (V k)ᵀ) =
        c • (fun k : Fin K ↦
          U k * Matrix.diagonal (fun i : Fin (r k) ↦ WithLp.ofLp y ⟨k, i⟩) * (V k)ᵀ) := by
      funext k
      simp only [Pi.smul_apply, hd k, Matrix.mul_smul, Matrix.smul_mul]
    rw [hmat, map_smul]
    simp

/-- Exact adjointness
`\langle \mathcal{L}_{\bm{p}}\bm{x}, y \rangle =
\langle \bm{x}, \mathcal{L}_{\bm{p}}^* y \rangle`. -/
theorem patchedLowRankOp_adjoint_inner {T Nr Nc K : ℕ} (P : PatchPartition Nr Nc K) (r : Fin K → ℕ)
    (U : ∀ k : Fin K, Matrix (Fin (P.patchSize k)) (Fin (r k)) ℝ)
    (V : ∀ k : Fin K, Matrix (Fin T) (Fin (r k)) ℝ)
    (x : ImageSeq T Nr Nc) (y : EuclideanSpace ℝ (Σ k : Fin K, Fin (r k))) :
    inner ℝ (patchedLowRankOp P r U V x) y = inner ℝ x (patchedLowRankAdj P r U V y) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_sigma]
  rw [← sum_frobeniusBilin_patchedCasoratiOp P]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let yk : EuclideanSpace ℝ (Fin (r k)) :=
    WithLp.toLp 2 fun i : Fin (r k) ↦ WithLp.ofLp y ⟨k, i⟩
  calc
    (∑ i : Fin (r k), WithLp.ofLp y ⟨k, i⟩ *
        star (WithLp.ofLp (patchedLowRankOp P r U V x) ⟨k, i⟩))
        = inner ℝ (WithLp.toLp 2 (Matrix.diag ((U k)ᵀ * patchedCasoratiOp P x k * V k))) yk := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
          refine Finset.sum_congr rfl fun i _ ↦ rfl
    _ = Matrix.frobeniusBilin (Fin (P.patchSize k)) (Fin T)
          (patchedCasoratiOp P x k) (patchedCasoratiOp P (patchedLowRankAdj P r U V y) k) := by
          rw [inner_diag_eq_frobeniusBilin_diagonal, Matrix.frobeniusBilin_eq_trace_transpose_mul]
          simp only [patchedLowRankAdj, LinearMap.coe_mk, AddHom.coe_mk,
            patchedCasoratiOp_patchedCasoratiInv, Matrix.frobeniusBilin_eq_trace_transpose_mul]
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
          rw [Matrix.trace_mul_comm (V k)ᵀ]
          simp only [Matrix.mul_assoc]
          rfl

/-- Co-isometry identity `\mathcal{L}_{\bm{p}}(\mathcal{L}_{\bm{p}}^* y) = y` when each
patch factor pair `(U k, V k)` has orthonormal columns. -/
theorem patchedLowRankOp_patchedLowRankAdj {T Nr Nc K : ℕ} (P : PatchPartition Nr Nc K)
    (r : Fin K → ℕ)
    {U : ∀ k : Fin K, Matrix (Fin (P.patchSize k)) (Fin (r k)) ℝ}
    {V : ∀ k : Fin K, Matrix (Fin T) (Fin (r k)) ℝ}
    (hU : ∀ k : Fin K, (U k).IsOrthonormalCols)
    (hV : ∀ k : Fin K, (V k).IsOrthonormalCols)
    (y : EuclideanSpace ℝ (Σ k : Fin K, Fin (r k))) :
    patchedLowRankOp P r U V (patchedLowRankAdj P r U V y) = y := by
  ext ⟨k, i⟩
  have hUk := Matrix.isOrthonormalCols_iff.mp (hU k)
  have hVk := Matrix.isOrthonormalCols_iff.mp (hV k)
  have hmat : (U k)ᵀ * patchedCasoratiOp P (patchedLowRankAdj P r U V y) k * V k =
      Matrix.diagonal (fun j : Fin (r k) ↦ WithLp.ofLp y ⟨k, j⟩) := by
    simp only [patchedLowRankAdj, LinearMap.coe_mk, AddHom.coe_mk,
      patchedCasoratiOp_patchedCasoratiInv]
    calc
      (U k)ᵀ * (U k * Matrix.diagonal (fun j ↦ WithLp.ofLp y ⟨k, j⟩) * (V k)ᵀ) * V k
          = ((U k)ᵀ * U k) * Matrix.diagonal (fun j ↦ WithLp.ofLp y ⟨k, j⟩) * ((V k)ᵀ * V k) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun j ↦ WithLp.ofLp y ⟨k, j⟩) := by
            rw [hUk, hVk, Matrix.one_mul, Matrix.mul_one]
  simp only [patchedLowRankOp_apply, hmat, Matrix.diagonal_apply_eq]

/-- Equivalence between `llrFunctional` and the `\ell^1` penalty on `patchedLowRankOp` when
each `(U k, V k)` comes from a compact SVD of `(\mathcal{M}_{\bm{p}}\bm{f})_k`. -/
theorem llrFunctional_eq_patchedLowRankOp_l1 {T Nr Nc K : ℕ} {M : Fin T → ℕ}
    (P : PatchPartition Nr Nc K)
    (A : ∀ t : Fin T, ImageFrame Nr Nc →ₗ[ℝ] EuclideanSpace ℝ (Fin (M t)))
    (m : MeasurementSeq M) (lam : ℝ) (r : Fin K → ℕ)
    (D : ∀ k : Fin K, Matrix.CompactSVD (P.patchSize k) T (r k))
    {f : ImageSeq T Nr Nc}
    (hD : ∀ k : Fin K, (D k).IsCompactSVD (patchedCasoratiOp P f k)) :
    llrFunctional P A m lam f =
      ‖blockDiagForward A f - m‖ ^ 2 +
        lam * ∑ k : Fin K, ∑ i : Fin (r k),
          |WithLp.ofLp
            (patchedLowRankOp P r (fun k ↦ (D k).U) (fun k ↦ (D k).V) f) ⟨k, i⟩| := by
  rw [llrFunctional_def]
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.CompactSVD.IsCompactSVD.nuclearNorm_eq (hD k)]
  rcases (Matrix.CompactSVD.isCompactSVD_iff (D k) (patchedCasoratiOp P f k)).mp (hD k) with
    ⟨hUk, hVk, hsk, hEval⟩
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmat : (D k).Uᵀ * patchedCasoratiOp P f k * (D k).V = Matrix.diagonal (D k).s := by
    rw [hEval, Matrix.CompactSVD.eval_def]
    calc
      (D k).Uᵀ * ((D k).U * Matrix.diagonal (D k).s * (D k).Vᵀ) * (D k).V
          = ((D k).Uᵀ * (D k).U) * Matrix.diagonal (D k).s * ((D k).Vᵀ * (D k).V) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (D k).s := by
            rw [hUk, hVk, Matrix.one_mul, Matrix.mul_one]
  simp only [patchedLowRankOp_apply, hmat, Matrix.diagonal_apply_eq]
  exact (abs_of_nonneg (hsk i)).symm

end LLR

end Papers.arxiv_2502_20977
