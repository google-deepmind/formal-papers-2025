module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peng Chen, Deliang Wei, Jiale Yao, Fang Li,
   "Tensor Completion via Monotone Inclusion: Generalized Low-Rank Priors Meet Deep Denoisers",
   arXiv:2510.12425 (v2), https://arxiv.org/abs/2510.12425v2. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_12425.Convergence
public import Papers.arxiv_2510_12425.GTCTV
public import Papers.arxiv_2510_12425.ResolventAndFFT

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.PSeries
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Tensor $f$-Shrinkage, ADMM Subproblems, Algorithm 2 (GTCTV-DPC), and Convergence

Formalizes the main algorithmic and convergence results of `arXiv:2510.12425v2`:
* Complex and real tensor singular-value $f$-shrinkage ($\mathrm{t\text{-}SVF}_{\eta f}$) and
  proximal optimality (Lemma 6, `main.tex` L494–500).
* The ADMM augmented Lagrangian (Eq. (14), `main.tex` L465–471), global
  optimality of the multi-dimensional FFT $\mathcal{M}$-update (Eq. (16)),
  and global optimality of the $\mathrm{t\text{-}SVF}$ $\mathcal{G}$-update
  (Eqs. (17)–(18)).
* Concrete tensor-completion MIP operators (Eqs. (9), (10)), Algorithm 2 (GTCTV-DPC), and strong
  global convergence in the finite-dimensional tensor Hilbert space $\mathbb{V}$ (Corollary 8,
  `main.tex` L565–571).
* The paper's relaxation schedule (`main.tex` L606), the concrete `Abs-TCTV-DPC` and
  `SCAD-TCTV-DPC` specializations (`main.tex` L608–627), and joint non-vacuity witnesses for both
  Theorem 7 and Corollary 8.

## Main declarations

* `shrinkDiagC`, `tensorSVFC`, `shrinkDiagR`, `tensorSVFR`, `tensor_f_shrinkage_complex_minimizes`,
  `realToComplexTensor_shrinkDiagR`, `realToComplexTensor_tensorSVFR`,
  `tensor_f_shrinkage_real_minimizes`, `exists_tensor_f_shrinkage_real_minimizer`: Lemma 6 over
  $\mathbb{C}$ and $\mathbb{R}$.
* `admmAugmentedLagrangian`, `admmAugmentedLagrangian_eq_mSubproblemObj_add`,
  `isMinOn_admmAugmentedLagrangian_M`, `admmAugmentedLagrangian_at_feasible`,
  `gSubproblem_minimized_by_tensorSVFR`, `exists_gSubproblem_minimizer`: ADMM augmented Lagrangian
  and $\mathcal{M}$/$\mathcal{G}$ subproblem optimality.
* `concreteA`, `concreteB`, `concreteC`, `isCocoercive_concreteC`, `gtctvDPCOp`, `gtctvDPCZ`,
  `gtctvDPCXB`, `gtctvDPCXA`, `gtctvDPC_XA_eq_alg_main`, `gtctvDPC_Z_succ_eq_alg_main`,
  `tendsto_of_tendsto_toWeakSpace_tensor`, `gtctvDPC_convergence`: Concrete MIP, Algorithm 2, and
  Corollary 8.
* `paperRelaxation`, `paperRelaxation_mem_Icc`, `not_summable_paperRelaxation`,
  `summable_paperRelaxation_sq`, `gtctvDPC_convergence_abs`, `gtctvDPC_convergence_scad`:
  relaxation schedule and Abs- and SCAD-TCTV-DPC convergence.
* `exists_nonvacuous_dys_convergence_witness`, `exists_nonvacuous_gtctvDPC_convergence_witness`:
  joint non-vacuity witnesses strictly inside the extended stepsize regime $(2\beta, 4\beta)$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2510.12425v2`):
* Eqs. (9) and (10) (L392–403).
* Eqs. (14), (16), (17), Lemma 6, and Eq. (18) (L448–505).
* Algorithm 2 and Corollary 8 (L514–571).
* Relaxation schedule and Abs- and SCAD-TCTV-DPC settings (L603–627).

## Formalization Notes

* As in Theorem 1 (`t-SVD`, `TensorAlgebra.lean`), real-valuedness of `tensorSVFR` in Lemma 6
  requires `IsConjSymmetric L`; the complex version holds for all
  scaled-unitary transforms `L`, and the real version holds for all conjugate-symmetric `L`
  (covering DCT/orthogonal transforms and the unnormalized DFT).
* As in Theorem 7 (`Convergence.lean`), Corollary 8
  requires solution existence
  `(zeroSet (opAdd concreteA (opAdd concreteB (ofFun concreteC)))).Nonempty` together with the
  monotonicity assumption on $x \mapsto f(x) + \frac{\mu}{2} x^2$ from Lemma 3. See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2510_12425

open Filter Topology MonotoneOperator VariationalAnalysis
open scoped BigOperators Matrix InnerProductSpace NNReal

/-! ### 1. Lemma 6 (`main.tex` L494–500), Augmented Lagrangian, and ADMM Subproblems -/

section TensorFShrinkage

variable {N : ℕ} {dims : Fin N → ℕ}

/-- Complex transform-domain singular-value shrinkage diagonal factor $\mathcal{S}_{\eta f}$
(`main.tex` L499), applying the scalar proximal map `proxF` to each transform-domain diagonal
entry of `S`. -/
noncomputable def shrinkDiagC (hN : 3 ≤ N) (L : ScaledUnitaryTransform dims) {n₁ n₂ : ℕ}
    (proxF : ℝ → ℝ) (S : ComplexTensorSpace (replaceFrontDims dims n₁ n₂)) :
    ComplexTensorSpace (replaceFrontDims dims n₁ n₂) :=
  invTransformC (L.replaceFront n₁ n₂) (WithLp.toLp 2 (ofFrontFaceSlices hN fun k ↦
    rectDiagC n₁ n₂ fun i ↦
      (proxF (frontFaceSlice hN (WithLp.ofLp (transformC (L.replaceFront n₁ n₂) S)) k
        (Fin.castLE (min_le_left n₁ n₂) i)
        (Fin.castLE (min_le_right n₁ n₂) i)).re : ℂ)))

theorem shrinkDiagC_def (hN : 3 ≤ N) (L : ScaledUnitaryTransform dims) {n₁ n₂ : ℕ}
    (proxF : ℝ → ℝ) (S : ComplexTensorSpace (replaceFrontDims dims n₁ n₂)) :
    shrinkDiagC hN L proxF S =
      invTransformC (L.replaceFront n₁ n₂) (WithLp.toLp 2 (ofFrontFaceSlices hN fun k ↦
        rectDiagC n₁ n₂ fun i ↦
          (proxF (frontFaceSlice hN (WithLp.ofLp (transformC (L.replaceFront n₁ n₂) S)) k
            (Fin.castLE (min_le_left n₁ n₂) i)
            (Fin.castLE (min_le_right n₁ n₂) i)).re : ℂ))) := by rfl

theorem frontFaceSlice_transformC_shrinkDiagC (hN : 3 ≤ N) (L : ScaledUnitaryTransform dims)
    {n₁ n₂ : ℕ} (proxF : ℝ → ℝ) (S : ComplexTensorSpace (replaceFrontDims dims n₁ n₂))
    (k : FaceIdx dims) :
    frontFaceSlice hN
        (WithLp.ofLp (transformC (L.replaceFront n₁ n₂) (shrinkDiagC hN L proxF S))) k =
      rectDiagC n₁ n₂ fun i ↦
        (proxF (frontFaceSlice hN (WithLp.ofLp (transformC (L.replaceFront n₁ n₂) S)) k
          (Fin.castLE (min_le_left n₁ n₂) i)
          (Fin.castLE (min_le_right n₁ n₂) i)).re : ℂ) := by
  rw [shrinkDiagC_def, transformC_invTransformC (L.replaceFront n₁ n₂), WithLp.ofLp_toLp,
    frontFaceSlice_ofFrontFaceSlices]

/-- Complex tensor singular-value $f$-shrinkage operator
$\mathrm{t\text{-}SVF}_{\eta f}(\mathcal{T}) =
\mathcal{U} *_{\mathfrak{L}} \mathcal{S}_{\eta f} *_{\mathfrak{L}} \mathcal{V}^*$
(`main.tex` L499). -/
noncomputable def tensorSVFC (hN : 3 ≤ N) (L : ScaledUnitaryTransform dims) {n₁ n₂ : ℕ}
    (proxF : ℝ → ℝ)
    (U : ComplexTensorSpace (replaceFrontDims dims n₁ n₁))
    (S : ComplexTensorSpace (replaceFrontDims dims n₁ n₂))
    (V : ComplexTensorSpace (replaceFrontDims dims n₂ n₂)) :
    ComplexTensorSpace (replaceFrontDims dims n₁ n₂) :=
  tProdC hN L (tProdC hN L U (shrinkDiagC hN L proxF S)) (tConjTransposeC hN L V)

theorem tensorSVFC_def (hN : 3 ≤ N) (L : ScaledUnitaryTransform dims) {n₁ n₂ : ℕ}
    (proxF : ℝ → ℝ)
    (U : ComplexTensorSpace (replaceFrontDims dims n₁ n₁))
    (S : ComplexTensorSpace (replaceFrontDims dims n₁ n₂))
    (V : ComplexTensorSpace (replaceFrontDims dims n₂ n₂)) :
    tensorSVFC hN L proxF U S V =
      tProdC hN L (tProdC hN L U (shrinkDiagC hN L proxF S)) (tConjTransposeC hN L V) := by rfl

theorem frontFaceSlice_transformC_tensorSVFC (hN : 3 ≤ N) (L : ScaledUnitaryTransform dims)
    {n₁ n₂ : ℕ} (proxF : ℝ → ℝ)
    (U : ComplexTensorSpace (replaceFrontDims dims n₁ n₁))
    (S : ComplexTensorSpace (replaceFrontDims dims n₁ n₂))
    (V : ComplexTensorSpace (replaceFrontDims dims n₂ n₂)) (k : FaceIdx dims) :
    frontFaceSlice hN
        (WithLp.ofLp (transformC (L.replaceFront n₁ n₂) (tensorSVFC hN L proxF U S V))) k =
      frontFaceSlice hN (WithLp.ofLp (transformC (L.replaceFront n₁ n₁) U)) k *
        (rectDiagC n₁ n₂ fun i ↦
          (proxF (frontFaceSlice hN (WithLp.ofLp (transformC (L.replaceFront n₁ n₂) S)) k
            (Fin.castLE (min_le_left n₁ n₂) i)
            (Fin.castLE (min_le_right n₁ n₂) i)).re : ℂ)) *
        (frontFaceSlice hN (WithLp.ofLp (transformC (L.replaceFront n₂ n₂) V)) k)ᴴ := by
  rw [tensorSVFC_def hN L, frontFaceSlice_transformC_tProdC, frontFaceSlice_transformC_tProdC,
    frontFaceSlice_transformC_tConjTransposeC, frontFaceSlice_transformC_shrinkDiagC]

/-- Real transform-domain singular-value shrinkage diagonal factor $\mathcal{S}_{\eta f}$. -/
noncomputable def shrinkDiagR (hN : 3 ≤ N) (L : ScaledUnitaryTransform dims) {n₁ n₂ : ℕ}
    (proxF : ℝ → ℝ) (S : TensorSpace (replaceFrontDims dims n₁ n₂)) :
    TensorSpace (replaceFrontDims dims n₁ n₂) :=
  invTransformR (L.replaceFront n₁ n₂)
    (transformC (L.replaceFront n₁ n₂) (shrinkDiagC hN L proxF (realToComplexTensor S)))

theorem shrinkDiagR_def (hN : 3 ≤ N) (L : ScaledUnitaryTransform dims) {n₁ n₂ : ℕ}
    (proxF : ℝ → ℝ) (S : TensorSpace (replaceFrontDims dims n₁ n₂)) :
    shrinkDiagR hN L proxF S =
      invTransformR (L.replaceFront n₁ n₂)
        (transformC (L.replaceFront n₁ n₂) (shrinkDiagC hN L proxF (realToComplexTensor S))) :=
  by rfl

/-- Real tensor singular-value $f$-shrinkage operator
$\mathrm{t\text{-}SVF}_{\eta f}(\mathcal{T}) =
\mathcal{U} *_{\mathfrak{L}} \mathcal{S}_{\eta f} *_{\mathfrak{L}} \mathcal{V}^*$
(`main.tex` L499). -/
noncomputable def tensorSVFR (hN : 3 ≤ N) (L : ScaledUnitaryTransform dims) {n₁ n₂ : ℕ}
    (proxF : ℝ → ℝ)
    (U : TensorSpace (replaceFrontDims dims n₁ n₁))
    (S : TensorSpace (replaceFrontDims dims n₁ n₂))
    (V : TensorSpace (replaceFrontDims dims n₂ n₂)) :
    TensorSpace (replaceFrontDims dims n₁ n₂) :=
  tProdR hN L (tProdR hN L U (shrinkDiagR hN L proxF S)) (tConjTransposeR hN L V)

theorem tensorSVFR_def (hN : 3 ≤ N) (L : ScaledUnitaryTransform dims) {n₁ n₂ : ℕ}
    (proxF : ℝ → ℝ)
    (U : TensorSpace (replaceFrontDims dims n₁ n₁))
    (S : TensorSpace (replaceFrontDims dims n₁ n₂))
    (V : TensorSpace (replaceFrontDims dims n₂ n₂)) :
    tensorSVFR hN L proxF U S V =
      tProdR hN L (tProdR hN L U (shrinkDiagR hN L proxF S)) (tConjTransposeR hN L V) := by rfl

private def faceIdxCastEquiv (dims : Fin N → ℕ) (m₁ m₂ : ℕ) :
    FaceIdx (replaceFrontDims dims m₁ m₂) ≃ FaceIdx dims where
  toFun k d := Fin.cast (replaceFrontDims_higher dims m₁ m₂ d) (k d)
  invFun k d := Fin.cast (replaceFrontDims_higher dims m₁ m₂ d).symm (k d)
  left_inv k := by funext d; simp
  right_inv k := by funext d; simp

private lemma faceSlice_eq_frontFaceSlice_cast {𝕜 : Type*} (hN : 3 ≤ N) {n₁ n₂ : ℕ}
    (X : TensorIdx (replaceFrontDims dims n₁ n₂) → 𝕜)
    (k : FaceIdx (replaceFrontDims dims n₁ n₂))
    (i : Fin (replaceFrontDims dims n₁ n₂ ⟨0, by omega⟩))
    (j : Fin (replaceFrontDims dims n₁ n₂ ⟨1, by omega⟩)) :
    faceSlice hN X k i j =
      frontFaceSlice hN X (faceIdxCastEquiv dims n₁ n₂ k)
        (Fin.cast (replaceFrontDims_zero hN dims n₁ n₂) i)
        (Fin.cast (replaceFrontDims_one hN dims n₁ n₂) j) := by
  rw [frontFaceSlice_def, Matrix.submatrix_apply]
  have hk : (fun d ↦ Fin.cast (replaceFrontDims_higher dims n₁ n₂ d).symm
      (faceIdxCastEquiv dims n₁ n₂ k d)) = k := by
    funext d; simp [faceIdxCastEquiv]
  rw [hk]; simp

private lemma matrixFPenalty_submatrix_finCast {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂)
    (f : ℝ → ℝ) (M : Matrix (Fin m₂) (Fin n₂) ℂ) :
    matrixFPenalty f (M.submatrix (Fin.cast hm) (Fin.cast hn)) = matrixFPenalty f M := by
  subst hm; subst hn; rfl

private lemma sum_norm_sq_submatrix_finCast {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂)
    (M : Matrix (Fin m₂) (Fin n₂) ℂ) :
    ∑ i : Fin m₁, ∑ j : Fin n₁, ‖M.submatrix (Fin.cast hm) (Fin.cast hn) i j‖ ^ 2 =
      ∑ i : Fin m₂, ∑ j : Fin n₂, ‖M i j‖ ^ 2 := by
  subst hm; subst hn; rfl

private lemma tensorFPenaltyC_replaceFront_eq (hN : 3 ≤ N) (L : ScaledUnitaryTransform dims)
    {n₁ n₂ : ℕ} (f : ℝ → ℝ) (A : ComplexTensorSpace (replaceFrontDims dims n₁ n₂)) :
    tensorFPenaltyC hN (L.replaceFront n₁ n₂) f A =
      (L.compositeScale ^ 2)⁻¹ * ∑ k : FaceIdx dims,
        matrixFPenalty f
          (frontFaceSlice hN (WithLp.ofLp (transformC (L.replaceFront n₁ n₂) A)) k) := by
  rw [tensorFPenaltyC_def, ScaledUnitaryTransform.compositeScale_replaceFront,
    ← Equiv.sum_comp (faceIdxCastEquiv dims n₁ n₂).symm]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [frontFaceSlice_def]
  exact (matrixFPenalty_submatrix_finCast (replaceFrontDims_zero hN dims n₁ n₂).symm
    (replaceFrontDims_one hN dims n₁ n₂).symm f _).symm

private lemma norm_sq_sub_replaceFront_eq (hN : 3 ≤ N) (L : ScaledUnitaryTransform dims)
    {n₁ n₂ : ℕ} (A T : ComplexTensorSpace (replaceFrontDims dims n₁ n₂)) :
    ‖A - T‖ ^ 2 =
      (L.compositeScale ^ 2)⁻¹ * ∑ k : FaceIdx dims, ∑ i : Fin n₁, ∑ j : Fin n₂,
        ‖frontFaceSlice hN (WithLp.ofLp (transformC (L.replaceFront n₁ n₂) A)) k i j -
          frontFaceSlice hN (WithLp.ofLp (transformC (L.replaceFront n₁ n₂) T)) k i j‖ ^ 2 := by
  have hscale : L.compositeScale ^ 2 ≠ 0 := pow_ne_zero 2 L.compositeScale_ne_zero
  have hparseval := norm_sq_transformC_eq_sum_faceSlice hN (L.replaceFront n₁ n₂) (A - T)
  rw [ScaledUnitaryTransform.compositeScale_replaceFront,
    ← Equiv.sum_comp (faceIdxCastEquiv dims n₁ n₂).symm] at hparseval
  have hsum :
      (∑ k : FaceIdx dims,
          ∑ i : Fin (replaceFrontDims dims n₁ n₂ ⟨0, by omega⟩),
          ∑ j : Fin (replaceFrontDims dims n₁ n₂ ⟨1, by omega⟩),
            ‖faceSlice hN (WithLp.ofLp (transformC (L.replaceFront n₁ n₂) (A - T)))
              ((faceIdxCastEquiv dims n₁ n₂).symm k) i j‖ ^ 2) =
        ∑ k : FaceIdx dims, ∑ i : Fin n₁, ∑ j : Fin n₂,
          ‖frontFaceSlice hN (WithLp.ofLp (transformC (L.replaceFront n₁ n₂) A)) k i j -
            frontFaceSlice hN (WithLp.ofLp (transformC (L.replaceFront n₁ n₂) T)) k i j‖ ^ 2 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsub := (sum_norm_sq_submatrix_finCast (replaceFrontDims_zero hN dims n₁ n₂).symm
      (replaceFrontDims_one hN dims n₁ n₂).symm
      (faceSlice hN (WithLp.ofLp (transformC (L.replaceFront n₁ n₂) (A - T)))
        ((faceIdxCastEquiv dims n₁ n₂).symm k))).symm
    refine hsub.trans (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
    simp [frontFaceSlice_def, faceIdxCastEquiv, transformC_sub, faceSlice_sub]
  rw [hsum] at hparseval
  rw [← hparseval, inv_mul_cancel_left₀ hscale]

/-- **Complex Lemma 6** (`main.tex` L494–500): for any scaled-unitary transform $\mathfrak{L}$,
$\eta > 0$, scalar proximal selector `proxF` for $f$,
and complex t-SVD $\mathcal{T} = \mathcal{U} *_{\mathfrak{L}} \mathcal{S} *_{\mathfrak{L}}
\mathcal{V}^*$, the tensor singular-value $f$-shrinkage output `tensorSVFC hN L proxF U S V`
globally minimizes $\mathcal{G} \mapsto \|\mathcal{G}\|_{f, \mathfrak{L}} +
\frac{1}{2\eta} \|\mathcal{G} - \mathcal{T}\|_F^2$ over all complex tensors $\mathcal{G}$. -/
theorem tensor_f_shrinkage_complex_minimizes (hN : 3 ≤ N) (L : ScaledUnitaryTransform dims)
    {n₁ n₂ : ℕ} (f proxF : ℝ → ℝ) {η : ℝ} (hη : 0 < η)
    (hprox_nonneg : ∀ t ≥ 0, 0 ≤ proxF t)
    (hprox_min : ∀ t ≥ 0, ∀ s ≥ 0,
      f (proxF t) + (2 * η)⁻¹ * (proxF t - t) ^ 2 ≤ f s + (2 * η)⁻¹ * (s - t) ^ 2)
    (T : ComplexTensorSpace (replaceFrontDims dims n₁ n₂))
    {U : ComplexTensorSpace (replaceFrontDims dims n₁ n₁)}
    {S : ComplexTensorSpace (replaceFrontDims dims n₁ n₂)}
    {V : ComplexTensorSpace (replaceFrontDims dims n₂ n₂)}
    (hU : IsTOrthogonalC hN L U) (hV : IsTOrthogonalC hN L V) (hS : IsFDiagonalC hN S)
    (hT : T = tProdC hN L (tProdC hN L U S) (tConjTransposeC hN L V))
    (hdiag : ∀ (k : FaceIdx dims) (i : Fin (min n₁ n₂)),
      frontFaceSlice hN (WithLp.ofLp (transformC (L.replaceFront n₁ n₂) S)) k
          (Fin.castLE (min_le_left n₁ n₂) i) (Fin.castLE (min_le_right n₁ n₂) i) =
        ((Matrix.toEuclideanLin (frontFaceSlice hN
            (WithLp.ofLp (transformC (L.replaceFront n₁ n₂) T)) k)).singularValues i : ℂ))
    (G : ComplexTensorSpace (replaceFrontDims dims n₁ n₂)) :
    tensorFPenaltyC hN (L.replaceFront n₁ n₂) f (tensorSVFC hN L proxF U S V) +
        (2 * η)⁻¹ * ‖tensorSVFC hN L proxF U S V - T‖ ^ 2 ≤
      tensorFPenaltyC hN (L.replaceFront n₁ n₂) f G + (2 * η)⁻¹ * ‖G - T‖ ^ 2 := by
  let Gstar := tensorSVFC hN L proxF U S V
  have hS_tr : IsFDiagonalC hN (transformC (L.replaceFront n₁ n₂) S) :=
    (isFDiagonalC_iff_transformC hN L S).mp hS
  rw [isFDiagonalC_def] at hS_tr
  have hU_u := (isTOrthogonalC_iff_faceSlice_unitary hN L U).mp hU
  have hV_u := (isTOrthogonalC_iff_faceSlice_unitary hN L V).mp hV
  have hrewrite : ∀ X : ComplexTensorSpace (replaceFrontDims dims n₁ n₂),
      tensorFPenaltyC hN (L.replaceFront n₁ n₂) f X + (2 * η)⁻¹ * ‖X - T‖ ^ 2 =
        (L.compositeScale ^ 2)⁻¹ * ∑ k : FaceIdx dims,
          (matrixFPenalty f
              (frontFaceSlice hN (WithLp.ofLp (transformC (L.replaceFront n₁ n₂) X)) k) +
            (2 * η)⁻¹ * ∑ i : Fin n₁, ∑ j : Fin n₂,
              ‖frontFaceSlice hN (WithLp.ofLp (transformC (L.replaceFront n₁ n₂) X)) k i j -
                frontFaceSlice hN (WithLp.ofLp (transformC (L.replaceFront n₁ n₂) T)) k i j‖ ^ 2) :=
    fun X ↦ by
      rw [tensorFPenaltyC_replaceFront_eq hN, norm_sq_sub_replaceFront_eq hN,
        ← mul_assoc, mul_comm (2 * η)⁻¹, mul_assoc, ← mul_add, Finset.mul_sum,
        ← Finset.sum_add_distrib]
  rw [hrewrite Gstar, hrewrite G]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (inv_nonneg.mpr (sq_nonneg _))
  let Tk := frontFaceSlice hN (WithLp.ofLp (transformC (L.replaceFront n₁ n₂) T)) k
  let Uk := frontFaceSlice hN (WithLp.ofLp (transformC (L.replaceFront n₁ n₁) U)) k
  let Vk := frontFaceSlice hN (WithLp.ofLp (transformC (L.replaceFront n₂ n₂) V)) k
  let Sk := frontFaceSlice hN (WithLp.ofLp (transformC (L.replaceFront n₁ n₂) S)) k
  let Gk := frontFaceSlice hN (WithLp.ofLp (transformC (L.replaceFront n₁ n₂) G)) k
  have hSk : Sk = rectDiagC n₁ n₂ fun i ↦ ((Matrix.toEuclideanLin Tk).singularValues i : ℂ) := by
    refine eq_rectDiagC_of_diag (fun i j hij ↦ ?_) (fun i ↦ hdiag k i)
    dsimp only [Sk]
    rw [frontFaceSlice_def, Matrix.submatrix_apply]
    exact hS_tr ((faceIdxCastEquiv dims n₁ n₂).symm k)
      (Fin.cast (replaceFrontDims_zero hN dims n₁ n₂).symm i)
      (Fin.cast (replaceFrontDims_one hN dims n₁ n₂).symm j) (by simpa using hij)
  have hTk : Tk = Uk * rectDiagC n₁ n₂
      (fun i ↦ ((Matrix.toEuclideanLin Tk).singularValues i : ℂ)) * Vkᴴ := by
    have hslice := congrArg
      (fun X ↦ frontFaceSlice hN (WithLp.ofLp (transformC (L.replaceFront n₁ n₂) X)) k) hT
    rw [frontFaceSlice_transformC_tProdC, frontFaceSlice_transformC_tProdC,
      frontFaceSlice_transformC_tConjTransposeC] at hslice
    simpa only [Tk, Uk, Vk, Sk, hSk] using hslice
  have hGstar_k : frontFaceSlice hN (WithLp.ofLp (transformC (L.replaceFront n₁ n₂) Gstar)) k =
      Uk * rectDiagC n₁ n₂
        (fun i ↦ (proxF ((Matrix.toEuclideanLin Tk).singularValues i) : ℂ)) * Vkᴴ := by
    rw [frontFaceSlice_transformC_tensorSVFC]
    congr 2
    ext i j
    simp only [rectDiagC_apply]
    split_ifs with h
    · rw [hdiag k ⟨i.1, Nat.lt_min.2 ⟨i.2, h ▸ j.2⟩⟩, Complex.ofReal_re]
    · rfl
  rw [hGstar_k, matrixFPenalty_def, matrixFPenalty_def]
  exact matrix_f_shrinkage_minimizes f proxF hη hprox_nonneg hprox_min Tk
    (hU_u k).1 (hV_u k).1 hTk Gk

/-- Under conjugate symmetry of `L`, `shrinkDiagR` embeds to `shrinkDiagC` under
`realToComplexTensor`. -/
theorem realToComplexTensor_shrinkDiagR (hN : 3 ≤ N) {L : ScaledUnitaryTransform dims}
    (hL : IsConjSymmetric L) {n₁ n₂ : ℕ} (proxF : ℝ → ℝ)
    (S : TensorSpace (replaceFrontDims dims n₁ n₂)) :
    realToComplexTensor (shrinkDiagR hN L proxF S) =
      shrinkDiagC hN L proxF (realToComplexTensor S) := by
  have hL' : IsConjSymmetric (L.replaceFront n₁ n₂) := hL.replaceFront n₁ n₂
  rw [isConjSymmetric_iff] at hL'
  rcases hL' with ⟨σ⟩
  let B : ComplexTensorSpace (replaceFrontDims dims n₁ n₂) :=
    transformC (L.replaceFront n₁ n₂) (shrinkDiagC hN L proxF (realToComplexTensor S))
  have hsymm : ∀ (k : FaceIdx (replaceFrontDims dims n₁ n₂))
      (i : Fin (replaceFrontDims dims n₁ n₂ ⟨0, by omega⟩))
      (j : Fin (replaceFrontDims dims n₁ n₂ ⟨1, by omega⟩)),
      star (faceSlice hN (WithLp.ofLp B) k i j) =
        faceSlice hN (WithLp.ofLp B) (σ.faceInv k) i j := by
    intro k i j
    rw [faceSlice_eq_frontFaceSlice_cast hN, faceSlice_eq_frontFaceSlice_cast hN]
    simp only [B, frontFaceSlice_transformC_shrinkDiagC, rectDiagC_apply, Fin.val_cast]
    split_ifs with h
    · simp only [RCLike.star_def, Complex.conj_ofReal]
      congr 2
      have hi : Fin.cast (replaceFrontDims_zero hN dims n₁ n₂) i =
          Fin.castLE (min_le_left n₁ n₂)
            ⟨i.1, Nat.lt_min.2 ⟨(Fin.cast (replaceFrontDims_zero hN dims n₁ n₂) i).2,
              h ▸ (Fin.cast (replaceFrontDims_one hN dims n₁ n₂) j).2⟩⟩ := Fin.ext rfl
      have hj : Fin.cast (replaceFrontDims_one hN dims n₁ n₂) j =
          Fin.castLE (min_le_right n₁ n₂)
            ⟨i.1, Nat.lt_min.2 ⟨(Fin.cast (replaceFrontDims_zero hN dims n₁ n₂) i).2,
              h ▸ (Fin.cast (replaceFrontDims_one hN dims n₁ n₂) j).2⟩⟩ := Fin.ext h.symm
      rw [← hi, ← hj, ← faceSlice_eq_frontFaceSlice_cast hN,
        ← faceSlice_eq_frontFaceSlice_cast hN, ← transformR_def]
      have hre := congrArg Complex.re (σ.star_faceSlice_transformR hN S k i j)
      rwa [RCLike.star_def, Complex.conj_re] at hre
    · simp
  calc realToComplexTensor (shrinkDiagR hN L proxF S)
      = realToComplexTensor (invTransformR (L.replaceFront n₁ n₂) B) := rfl
    _ = invTransformC (L.replaceFront n₁ n₂) B := σ.realToComplexTensor_invTransformR hN B hsymm
    _ = shrinkDiagC hN L proxF (realToComplexTensor S) :=
        invTransformC_transformC (L.replaceFront n₁ n₂) _

/-- Under conjugate symmetry of `L`, `tensorSVFR` embeds to `tensorSVFC` under
`realToComplexTensor`. -/
theorem realToComplexTensor_tensorSVFR (hN : 3 ≤ N) {L : ScaledUnitaryTransform dims}
    (hL : IsConjSymmetric L) {n₁ n₂ : ℕ} (proxF : ℝ → ℝ)
    (U : TensorSpace (replaceFrontDims dims n₁ n₁))
    (S : TensorSpace (replaceFrontDims dims n₁ n₂))
    (V : TensorSpace (replaceFrontDims dims n₂ n₂)) :
    realToComplexTensor (tensorSVFR hN L proxF U S V) =
      tensorSVFC hN L proxF (realToComplexTensor U) (realToComplexTensor S)
        (realToComplexTensor V) := by
  rw [tensorSVFR_def, realToComplexTensor_tProdR hN hL, realToComplexTensor_tProdR hN hL,
    realToComplexTensor_tConjTransposeR hN hL, realToComplexTensor_shrinkDiagR hN hL,
    tensorSVFC_def]

/-- **Real Lemma 6** (`main.tex` L494–500): for any
conjugate-symmetric scaled-unitary transform $\mathfrak{L}$ (such as DCT/orthogonal transforms or
the unnormalized DFT), $\eta > 0$, scalar proximal selector `proxF` for $f$, and real t-SVD
$\mathcal{T} = \mathcal{U} *_{\mathfrak{L}} \mathcal{S} *_{\mathfrak{L}} \mathcal{V}^*$, the real
tensor singular-value $f$-shrinkage output `tensorSVFR hN L proxF U S V` globally minimizes
$\mathcal{G} \mapsto \|\mathcal{G}\|_{f, \mathfrak{L}} +
\frac{1}{2\eta} \|\mathcal{G} - \mathcal{T}\|_F^2$ over all real tensors $\mathcal{G}$. -/
theorem tensor_f_shrinkage_real_minimizes (hN : 3 ≤ N) {L : ScaledUnitaryTransform dims}
    (hL : IsConjSymmetric L) {n₁ n₂ : ℕ} (f proxF : ℝ → ℝ) {η : ℝ} (hη : 0 < η)
    (hprox_nonneg : ∀ t ≥ 0, 0 ≤ proxF t)
    (hprox_min : ∀ t ≥ 0, ∀ s ≥ 0,
      f (proxF t) + (2 * η)⁻¹ * (proxF t - t) ^ 2 ≤ f s + (2 * η)⁻¹ * (s - t) ^ 2)
    (T : TensorSpace (replaceFrontDims dims n₁ n₂))
    {U : TensorSpace (replaceFrontDims dims n₁ n₁)}
    {S : TensorSpace (replaceFrontDims dims n₁ n₂)}
    {V : TensorSpace (replaceFrontDims dims n₂ n₂)}
    (hU : IsTOrthogonalR hN L U) (hV : IsTOrthogonalR hN L V) (hS : IsFDiagonalR hN S)
    (hT : T = tProdR hN L (tProdR hN L U S) (tConjTransposeR hN L V))
    (hdiag : ∀ (k : FaceIdx dims) (i : Fin (min n₁ n₂)),
      frontFaceSlice hN (WithLp.ofLp (transformR (L.replaceFront n₁ n₂) S)) k
          (Fin.castLE (min_le_left n₁ n₂) i) (Fin.castLE (min_le_right n₁ n₂) i) =
        ((Matrix.toEuclideanLin (frontFaceSlice hN
            (WithLp.ofLp (transformR (L.replaceFront n₁ n₂) T)) k)).singularValues i : ℂ))
    (G : TensorSpace (replaceFrontDims dims n₁ n₂)) :
    tensorFPenalty hN (L.replaceFront n₁ n₂) f (tensorSVFR hN L proxF U S V) +
        (2 * η)⁻¹ * ‖tensorSVFR hN L proxF U S V - T‖ ^ 2 ≤
      tensorFPenalty hN (L.replaceFront n₁ n₂) f G + (2 * η)⁻¹ * ‖G - T‖ ^ 2 := by
  have hU_c := (isTOrthogonalR_iff_isTOrthogonalC hN hL U).mp hU
  have hV_c := (isTOrthogonalR_iff_isTOrthogonalC hN hL V).mp hV
  have hS_c := (isFDiagonalR_iff_isFDiagonalC hN S).mp hS
  have hT_c : realToComplexTensor T =
      tProdC hN L (tProdC hN L (realToComplexTensor U) (realToComplexTensor S))
        (tConjTransposeC hN L (realToComplexTensor V)) := by
    rw [hT, realToComplexTensor_tProdR hN hL, realToComplexTensor_tProdR hN hL,
      realToComplexTensor_tConjTransposeR hN hL]
  have h := tensor_f_shrinkage_complex_minimizes hN L f proxF hη hprox_nonneg hprox_min
    (realToComplexTensor T) hU_c hV_c hS_c hT_c (by simpa only [transformR_def] using hdiag)
    (realToComplexTensor G)
  rw [← realToComplexTensor_tensorSVFR hN hL, ← map_sub, ← map_sub, norm_realToComplexTensor,
    norm_realToComplexTensor, ← tensorFPenalty_def, ← tensorFPenalty_def] at h
  exact h

private lemma norm_sub_cast_left {dims₁ dims₂ : Fin N → ℕ} (h : dims₁ = dims₂)
    (A : TensorSpace dims₁) (B : TensorSpace dims₂) :
    ‖(h ▸ A : TensorSpace dims₂) - B‖ = ‖A - (h.symm ▸ B : TensorSpace dims₁)‖ := by
  subst h; rfl

private lemma norm_sub_cast_both {dims₁ dims₂ : Fin N → ℕ} (h : dims₁ = dims₂)
    (A B : TensorSpace dims₂) :
    ‖A - B‖ = ‖(h.symm ▸ A : TensorSpace dims₁) - (h.symm ▸ B : TensorSpace dims₁)‖ := by
  subst h; rfl

/-- `TensorSpace dims`-level existence corollary of Lemma 6 (`main.tex` L494–500) using
`exists_tSVD_real_dims` and `replaceFrontDims_self`. -/
theorem exists_tensor_f_shrinkage_real_minimizer (hN : 3 ≤ N) {L : ScaledUnitaryTransform dims}
    (hL : IsConjSymmetric L) (f proxF : ℝ → ℝ) {η : ℝ} (hη : 0 < η)
    (hprox_nonneg : ∀ t ≥ 0, 0 ≤ proxF t)
    (hprox_min : ∀ t ≥ 0, ∀ s ≥ 0,
      f (proxF t) + (2 * η)⁻¹ * (proxF t - t) ^ 2 ≤ f s + (2 * η)⁻¹ * (s - t) ^ 2)
    (T : TensorSpace dims) :
    let n₁ := dims ⟨0, by omega⟩
    let n₂ := dims ⟨1, by omega⟩
    ∃ (U : TensorSpace (replaceFrontDims dims n₁ n₁))
      (S : TensorSpace (replaceFrontDims dims n₁ n₂))
      (V : TensorSpace (replaceFrontDims dims n₂ n₂)),
      IsTOrthogonalR hN L U ∧ IsTOrthogonalR hN L V ∧ IsFDiagonalR hN S ∧
      (replaceFrontDims_self hN dims).symm ▸ T =
        tProdR hN L (tProdR hN L U S) (tConjTransposeR hN L V) ∧
      ∀ G : TensorSpace dims,
        tensorFPenalty hN (L.replaceFront n₁ n₂) f (tensorSVFR hN L proxF U S V) +
            (2 * η)⁻¹ *
              ‖((replaceFrontDims_self hN dims) ▸ tensorSVFR hN L proxF U S V :
                TensorSpace dims) - T‖ ^ 2 ≤
          tensorFPenalty hN (L.replaceFront n₁ n₂) f ((replaceFrontDims_self hN dims).symm ▸ G) +
            (2 * η)⁻¹ * ‖G - T‖ ^ 2 := by
  intro n₁ n₂
  obtain ⟨U, S, V, hU, hV, hS, hT, hdiag⟩ := exists_tSVD_real_dims hN hL T
  refine ⟨U, S, V, hU, hV, hS, hT, fun G ↦ ?_⟩
  rw [norm_sub_cast_left (replaceFrontDims_self hN dims),
    norm_sub_cast_both (replaceFrontDims_self hN dims) G T]
  exact tensor_f_shrinkage_real_minimizes hN hL (n₁ := n₁) (n₂ := n₂) f proxF hη hprox_nonneg
    hprox_min ((replaceFrontDims_self hN dims).symm ▸ T) hU hV hS hT hdiag
    ((replaceFrontDims_self hN dims).symm ▸ G)

/-! #### ADMM Augmented Lagrangian (Eq. (14)) and Subproblem Optimality -/

/-- ADMM augmented Lagrangian Eq. (14) (`main.tex` L465–471) for the
resolvent of $\tau \partial (\|\cdot\|_{\mathrm{GTCTV}} + 2\mu \|\cdot\|_F^2)$. -/
noncomputable def admmAugmentedLagrangian (hN : 3 ≤ N) (L : ScaledUnitaryTransform dims)
    (f : ℝ → ℝ) (Γ : Finset (Fin N)) (τ ρ μ : ℝ)
    (X M : TensorSpace dims) (G B : Fin N → TensorSpace dims) : ℝ :=
  (∑ d ∈ Γ, ((Γ.card : ℝ)⁻¹ * tensorFPenalty hN L f (G d) +
      (ρ / 2) * ‖modeGrad d M - G d + ρ⁻¹ • B d‖ ^ 2)) +
    2 * μ * ‖M‖ ^ 2 + (2 * τ)⁻¹ * ‖M - X‖ ^ 2

theorem admmAugmentedLagrangian_def (hN : 3 ≤ N) (L : ScaledUnitaryTransform dims)
    (f : ℝ → ℝ) (Γ : Finset (Fin N)) (τ ρ μ : ℝ)
    (X M : TensorSpace dims) (G B : Fin N → TensorSpace dims) :
    admmAugmentedLagrangian hN L f Γ τ ρ μ X M G B =
      (∑ d ∈ Γ, ((Γ.card : ℝ)⁻¹ * tensorFPenalty hN L f (G d) +
          (ρ / 2) * ‖modeGrad d M - G d + ρ⁻¹ • B d‖ ^ 2)) +
        2 * μ * ‖M‖ ^ 2 + (2 * τ)⁻¹ * ‖M - X‖ ^ 2 := by rfl

/-- Isolating the $\mathcal{M}$-dependent quadratic objective `mSubproblemObj` inside
`admmAugmentedLagrangian`. -/
theorem admmAugmentedLagrangian_eq_mSubproblemObj_add (hN : 3 ≤ N)
    (L : ScaledUnitaryTransform dims) (f : ℝ → ℝ) (Γ : Finset (Fin N)) (τ ρ μ : ℝ)
    (X M : TensorSpace dims) (G B : Fin N → TensorSpace dims) :
    admmAugmentedLagrangian hN L f Γ τ ρ μ X M G B =
      mSubproblemObj Γ τ ρ μ X G B M +
        ∑ d ∈ Γ, (Γ.card : ℝ)⁻¹ * tensorFPenalty hN L f (G d) := by
  rw [admmAugmentedLagrangian_def hN L, mSubproblemObj_def, Finset.sum_add_distrib]; ring

/-- Global optimality of the multi-dimensional FFT solution Eq. (16) for
the $\mathcal{M}$-subproblem of `admmAugmentedLagrangian`. -/
theorem isMinOn_admmAugmentedLagrangian_M [∀ e : Fin N, NeZero (dims e)] (hN : 3 ≤ N)
    (L : ScaledUnitaryTransform dims) (f : ℝ → ℝ) (Γ : Finset (Fin N)) {τ ρ μ : ℝ}
    (hτ : 0 < τ) (hρ : 0 < ρ) (hμ : 0 ≤ μ)
    (X : TensorSpace dims) (G B : Fin N → TensorSpace dims) :
    IsMinOn (fun M ↦ admmAugmentedLagrangian hN L f Γ τ ρ μ X M G B) Set.univ
      (mSubproblemFFTSol Γ τ ρ μ X G B) := by
  rw [isMinOn_univ_iff]
  intro M
  rw [admmAugmentedLagrangian_eq_mSubproblemObj_add hN L,
    admmAugmentedLagrangian_eq_mSubproblemObj_add hN L]
  have hmin := isMinOn_univ_iff.mp (isMinOn_mSubproblemFFTSol Γ hτ hρ hμ X G B) M
  linarith

/-- On feasible points $\mathcal{G}_d = \nabla_d \mathcal{M}$ with $\mathcal{B}_d = 0$, the ADMM
augmented Lagrangian reduces to the shifted GTCTV proximal objective. -/
theorem admmAugmentedLagrangian_at_feasible (hN : 3 ≤ N) (L : ScaledUnitaryTransform dims)
    (f : ℝ → ℝ) (Γ : Finset (Fin N)) (τ ρ μ : ℝ)
    (X M : TensorSpace dims) (G B : Fin N → TensorSpace dims)
    (hG : ∀ d ∈ Γ, G d = modeGrad d M) (hB : ∀ d ∈ Γ, B d = 0) :
    admmAugmentedLagrangian hN L f Γ τ ρ μ X M G B =
      gtctv hN L f Γ M + 2 * μ * ‖M‖ ^ 2 + (2 * τ)⁻¹ * ‖M - X‖ ^ 2 := by
  rw [admmAugmentedLagrangian_def hN L, gtctv_def hN L, Finset.mul_sum]
  congr 2
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [hG d hd, hB d hd, sub_self, smul_zero, add_zero, norm_zero]
  ring

/-- **ADMM $\mathcal{G}$-subproblem optimality (Eqs. (17) and (18), `main.tex` L488–505)**:
for `0 < ρ`, `d ∈ Γ`, and any
real t-SVD `(U, S, V)` of $\mathcal{T} = \nabla_d \mathcal{M} + \rho^{-1} \mathcal{B}_d$, applying
$\mathrm{t\text{-}SVF}_{(|\Gamma| \rho)^{-1} f}$ globally minimizes both the isolated
$\mathcal{G}_d$-subproblem objective and `admmAugmentedLagrangian` in coordinate `d`. -/
theorem gSubproblem_minimized_by_tensorSVFR (hN : 3 ≤ N) {L : ScaledUnitaryTransform dims}
    (hL : IsConjSymmetric L) {n₁ n₂ : ℕ} (f proxF : ℝ → ℝ) {Γ : Finset (Fin N)}
    (τ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (μ : ℝ)
    (X M : TensorSpace (replaceFrontDims dims n₁ n₂))
    (G B : Fin N → TensorSpace (replaceFrontDims dims n₁ n₂)) {d : Fin N} (hd : d ∈ Γ)
    (hprox_nonneg : ∀ t ≥ 0, 0 ≤ proxF t)
    (hprox_min : ∀ t ≥ 0, ∀ s ≥ 0,
      f (proxF t) + (2 * ((Γ.card : ℝ) * ρ)⁻¹)⁻¹ * (proxF t - t) ^ 2 ≤
        f s + (2 * ((Γ.card : ℝ) * ρ)⁻¹)⁻¹ * (s - t) ^ 2)
    {U : TensorSpace (replaceFrontDims dims n₁ n₁)}
    {S : TensorSpace (replaceFrontDims dims n₁ n₂)}
    {V : TensorSpace (replaceFrontDims dims n₂ n₂)}
    (hU : IsTOrthogonalR hN L U) (hV : IsTOrthogonalR hN L V) (hS : IsFDiagonalR hN S)
    (hT : modeGrad d M + ρ⁻¹ • B d =
      tProdR hN L (tProdR hN L U S) (tConjTransposeR hN L V))
    (hdiag : ∀ (k : FaceIdx dims) (i : Fin (min n₁ n₂)),
      frontFaceSlice hN (WithLp.ofLp (transformR (L.replaceFront n₁ n₂) S)) k
          (Fin.castLE (min_le_left n₁ n₂) i) (Fin.castLE (min_le_right n₁ n₂) i) =
        ((Matrix.toEuclideanLin (frontFaceSlice hN (WithLp.ofLp
            (transformR (L.replaceFront n₁ n₂) (modeGrad d M + ρ⁻¹ • B d))) k)).singularValues i :
          ℂ)) :
    let G_star := tensorSVFR hN L proxF U S V
    (∀ Gd : TensorSpace (replaceFrontDims dims n₁ n₂),
      (Γ.card : ℝ)⁻¹ * tensorFPenalty hN (L.replaceFront n₁ n₂) f G_star +
          (ρ / 2) * ‖G_star - (modeGrad d M + ρ⁻¹ • B d)‖ ^ 2 ≤
        (Γ.card : ℝ)⁻¹ * tensorFPenalty hN (L.replaceFront n₁ n₂) f Gd +
          (ρ / 2) * ‖Gd - (modeGrad d M + ρ⁻¹ • B d)‖ ^ 2) ∧
    IsMinOn (fun Gd ↦ admmAugmentedLagrangian hN (L.replaceFront n₁ n₂) f Γ τ ρ μ X M
      (Function.update G d Gd) B) Set.univ G_star := by
  intro G_star
  have hcard_pos : (0 : ℝ) < (Γ.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨d, hd⟩)
  have hη : 0 < ((Γ.card : ℝ) * ρ)⁻¹ := inv_pos.mpr (mul_pos hcard_pos hρ)
  have hsub_min : ∀ Gd : TensorSpace (replaceFrontDims dims n₁ n₂),
      (Γ.card : ℝ)⁻¹ * tensorFPenalty hN (L.replaceFront n₁ n₂) f G_star +
          (ρ / 2) * ‖G_star - (modeGrad d M + ρ⁻¹ • B d)‖ ^ 2 ≤
        (Γ.card : ℝ)⁻¹ * tensorFPenalty hN (L.replaceFront n₁ n₂) f Gd +
          (ρ / 2) * ‖Gd - (modeGrad d M + ρ⁻¹ • B d)‖ ^ 2 := by
    intro Gd
    have hmin := tensor_f_shrinkage_real_minimizes hN hL f proxF hη hprox_nonneg hprox_min
      (modeGrad d M + ρ⁻¹ • B d) hU hV hS hT hdiag Gd
    have hmul := mul_le_mul_of_nonneg_left hmin (inv_nonneg.mpr hcard_pos.le)
    have hcoeff : (Γ.card : ℝ)⁻¹ * (2 * ((Γ.card : ℝ) * ρ)⁻¹)⁻¹ = ρ / 2 := by
      field_simp [hcard_pos.ne', hρ.ne']
    rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, hcoeff] at hmul
    exact hmul
  refine ⟨hsub_min, isMinOn_univ_iff.mpr fun Gd ↦ ?_⟩
  rw [admmAugmentedLagrangian_def, admmAugmentedLagrangian_def]
  have hsplit : ∀ Z : TensorSpace (replaceFrontDims dims n₁ n₂),
      ∑ e ∈ Γ, ((Γ.card : ℝ)⁻¹ * tensorFPenalty hN (L.replaceFront n₁ n₂) f
            (Function.update G d Z e) +
          (ρ / 2) * ‖modeGrad e M - Function.update G d Z e + ρ⁻¹ • B e‖ ^ 2) =
        ((Γ.card : ℝ)⁻¹ * tensorFPenalty hN (L.replaceFront n₁ n₂) f Z +
          (ρ / 2) * ‖Z - (modeGrad d M + ρ⁻¹ • B d)‖ ^ 2) +
        ∑ e ∈ Γ.erase d, ((Γ.card : ℝ)⁻¹ * tensorFPenalty hN (L.replaceFront n₁ n₂) f (G e) +
          (ρ / 2) * ‖modeGrad e M - G e + ρ⁻¹ • B e‖ ^ 2) := by
    intro Z
    rw [← Finset.add_sum_erase _ _ hd, Function.update_self]
    congr 1
    · have hnorm : ‖modeGrad d M - Z + ρ⁻¹ • B d‖ = ‖Z - (modeGrad d M + ρ⁻¹ • B d)‖ := by
        rw [← norm_neg]; congr 1; abel
      rw [hnorm]
    · exact Finset.sum_congr rfl fun e he ↦ by
        simp [Function.update_of_ne (Finset.ne_of_mem_erase he)]
  rw [hsplit G_star, hsplit Gd]
  linarith [hsub_min Gd]

/-- Existence corollary for the ADMM $\mathcal{G}$-update Eq. (18). -/
theorem exists_gSubproblem_minimizer (hN : 3 ≤ N) {L : ScaledUnitaryTransform dims}
    (hL : IsConjSymmetric L) {n₁ n₂ : ℕ} (f proxF : ℝ → ℝ) {Γ : Finset (Fin N)}
    (τ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (μ : ℝ)
    (X M : TensorSpace (replaceFrontDims dims n₁ n₂))
    (G B : Fin N → TensorSpace (replaceFrontDims dims n₁ n₂)) {d : Fin N} (hd : d ∈ Γ)
    (hprox_nonneg : ∀ t ≥ 0, 0 ≤ proxF t)
    (hprox_min : ∀ t ≥ 0, ∀ s ≥ 0,
      f (proxF t) + (2 * ((Γ.card : ℝ) * ρ)⁻¹)⁻¹ * (proxF t - t) ^ 2 ≤
        f s + (2 * ((Γ.card : ℝ) * ρ)⁻¹)⁻¹ * (s - t) ^ 2) :
    ∃ G_star : TensorSpace (replaceFrontDims dims n₁ n₂),
      (∀ Gd : TensorSpace (replaceFrontDims dims n₁ n₂),
        (Γ.card : ℝ)⁻¹ * tensorFPenalty hN (L.replaceFront n₁ n₂) f G_star +
            (ρ / 2) * ‖G_star - (modeGrad d M + ρ⁻¹ • B d)‖ ^ 2 ≤
          (Γ.card : ℝ)⁻¹ * tensorFPenalty hN (L.replaceFront n₁ n₂) f Gd +
            (ρ / 2) * ‖Gd - (modeGrad d M + ρ⁻¹ • B d)‖ ^ 2) ∧
      IsMinOn (fun Gd ↦ admmAugmentedLagrangian hN (L.replaceFront n₁ n₂) f Γ τ ρ μ X M
        (Function.update G d Gd) B) Set.univ G_star := by
  obtain ⟨U, S, V, hU, hV, hS, hT, hdiag⟩ :=
    exists_tSVD_real hN hL (modeGrad d M + ρ⁻¹ • B d)
  exact ⟨tensorSVFR hN L proxF U S V,
    gSubproblem_minimized_by_tensorSVFR hN hL f proxF τ hρ μ X M G B hd
      hprox_nonneg hprox_min hU hV hS hT hdiag⟩

end TensorFShrinkage

/-! ### 2. Concrete MIP, Algorithm 2 (GTCTV-DPC), and Corollary 8 (`main.tex` L565–571) -/

section ConcreteGTCTVDPC

variable {N : ℕ} {dims : Fin N → ℕ}

/-- Concrete data-consistency operator $\mathrm{A} = \partial \delta_{\mathcal{Y}, \Omega}$ of
Eq. (9) (`main.tex` L394–396). -/
noncomputable def concreteA (Y : TensorSpace dims) (Ω : Set (TensorIdx dims)) :
    TensorSpace dims → Set (TensorSpace dims) :=
  TauCeti.subdifferential (innerₗ (TensorSpace dims)) (dataIndicator Y Ω)

theorem concreteA_def (Y : TensorSpace dims) (Ω : Set (TensorIdx dims)) :
    concreteA Y Ω = TauCeti.subdifferential (innerₗ (TensorSpace dims)) (dataIndicator Y Ω) := by
  rfl

/-- Concrete shifted-GTCTV operator
$\mathrm{B} = \partial (\|\cdot\|_{\mathrm{GTCTV}} + 2\mu \|\cdot\|_F^2)$ of
Eq. (9) (`main.tex` L394–396). -/
noncomputable def concreteB (hN : 3 ≤ N) (L : ScaledUnitaryTransform dims) (f : ℝ → ℝ)
    (Γ : Finset (Fin N)) (μ : ℝ) : TensorSpace dims → Set (TensorSpace dims) :=
  TauCeti.subdifferential (innerₗ (TensorSpace dims)) (gtctvShifted hN L f Γ μ)

theorem concreteB_def (hN : 3 ≤ N) (L : ScaledUnitaryTransform dims) (f : ℝ → ℝ)
    (Γ : Finset (Fin N)) (μ : ℝ) :
    concreteB hN L f Γ μ =
      TauCeti.subdifferential (innerₗ (TensorSpace dims)) (gtctvShifted hN L f Γ μ) := by rfl

/-- Concrete denoiser-residual operator $\mathrm{C} = \alpha (\mathrm{Id} - \mathrm{D}_\sigma)$
of Eq. (9) (`main.tex` L394–396). -/
def concreteC (α : ℝ) (Dσ : TensorSpace dims → TensorSpace dims) :
    TensorSpace dims → TensorSpace dims :=
  fun X ↦ α • (X - Dσ X)

theorem concreteC_def (α : ℝ) (Dσ : TensorSpace dims → TensorSpace dims) :
    concreteC α Dσ = fun X ↦ α • (X - Dσ X) := by rfl

@[simp]
theorem concreteC_apply (α : ℝ) (Dσ : TensorSpace dims → TensorSpace dims) (X : TensorSpace dims) :
    concreteC α Dσ X = α • (X - Dσ X) := by rfl

/-- Cocoercivity of $\mathrm{C} = \alpha (\mathrm{Id} - \mathrm{D}_\sigma)$: if
$\mathrm{D}_\sigma$ is $k$-SPC ($k \in (0, 1)$) and $\alpha > 0$, then $\mathrm{C}$ is
$\frac{1 - k}{2\alpha}$-cocoercive with $\frac{1 - k}{2\alpha} > 0$. -/
theorem isCocoercive_concreteC {k α : ℝ} {Dσ : TensorSpace dims → TensorSpace dims}
    (hD : IsStrictlyPseudoContractive k Dσ) (hα : 0 < α) :
    0 < (1 - k) / (2 * α) ∧ IsCocoercive ((1 - k) / (2 * α)) (concreteC α Dσ) := by
  have hk : k < 1 := ((isStrictlyPseudoContractive_iff.mp hD).1).2
  have hβ : 0 < (1 - k) / (2 * α) := div_pos (sub_pos.mpr hk) (by positivity)
  have hcoc := isCocoercive_smul hD.isCocoercive_id_sub hα
  rw [div_div] at hcoc
  exact ⟨hβ, hcoc⟩

/-- Concrete Davis–Yin splitting operator $\mathrm{T}$ of Algorithm 2. -/
noncomputable def gtctvDPCOp (hN : 3 ≤ N) (L : ScaledUnitaryTransform dims)
    (Y : TensorSpace dims) (Ω : Set (TensorIdx dims)) (f : ℝ → ℝ) (Γ : Finset (Fin N))
    (μ α : ℝ) (Dσ : TensorSpace dims → TensorSpace dims) (τ : ℝ) :
    TensorSpace dims → TensorSpace dims :=
  davisYinOp (concreteA Y Ω) (concreteB hN L f Γ μ) (concreteC α Dσ) τ

theorem gtctvDPCOp_def (hN : 3 ≤ N) (L : ScaledUnitaryTransform dims)
    (Y : TensorSpace dims) (Ω : Set (TensorIdx dims)) (f : ℝ → ℝ) (Γ : Finset (Fin N))
    (μ α : ℝ) (Dσ : TensorSpace dims → TensorSpace dims) (τ : ℝ) :
    gtctvDPCOp hN L Y Ω f Γ μ α Dσ τ =
      davisYinOp (concreteA Y Ω) (concreteB hN L f Γ μ) (concreteC α Dσ) τ := by rfl

/-- Main sequence $\{\mathcal{Z}_t\}_{t \ge 0}$ of Algorithm 2 (GTCTV-DPC). -/
noncomputable def gtctvDPCZ (hN : 3 ≤ N) (L : ScaledUnitaryTransform dims)
    (Y : TensorSpace dims) (Ω : Set (TensorIdx dims)) (f : ℝ → ℝ) (Γ : Finset (Fin N))
    (μ α : ℝ) (Dσ : TensorSpace dims → TensorSpace dims) (τ : ℝ) (lam : ℕ → ℝ)
    (Z₀ : TensorSpace dims) : ℕ → TensorSpace dims :=
  dysZ (concreteA Y Ω) (concreteB hN L f Γ μ) (concreteC α Dσ) τ lam Z₀

theorem gtctvDPC_Z_def (hN : 3 ≤ N) (L : ScaledUnitaryTransform dims)
    (Y : TensorSpace dims) (Ω : Set (TensorIdx dims)) (f : ℝ → ℝ) (Γ : Finset (Fin N))
    (μ α : ℝ) (Dσ : TensorSpace dims → TensorSpace dims) (τ : ℝ) (lam : ℕ → ℝ)
    (Z₀ : TensorSpace dims) :
    gtctvDPCZ hN L Y Ω f Γ μ α Dσ τ lam Z₀ =
      dysZ (concreteA Y Ω) (concreteB hN L f Γ μ) (concreteC α Dσ) τ lam Z₀ := by rfl

/-- $\mathrm{B}$-resolvent sequence $\{\mathcal{X}_{t+1}^{\mathrm{B}}\}_{t \ge 0}$ of
Algorithm 2 (GTCTV-DPC). -/
noncomputable def gtctvDPCXB (hN : 3 ≤ N) (L : ScaledUnitaryTransform dims)
    (Y : TensorSpace dims) (Ω : Set (TensorIdx dims)) (f : ℝ → ℝ) (Γ : Finset (Fin N))
    (μ α : ℝ) (Dσ : TensorSpace dims → TensorSpace dims) (τ : ℝ) (lam : ℕ → ℝ)
    (Z₀ : TensorSpace dims) : ℕ → TensorSpace dims :=
  dysXB (concreteA Y Ω) (concreteB hN L f Γ μ) (concreteC α Dσ) τ lam Z₀

theorem gtctvDPC_XB_def (hN : 3 ≤ N) (L : ScaledUnitaryTransform dims)
    (Y : TensorSpace dims) (Ω : Set (TensorIdx dims)) (f : ℝ → ℝ) (Γ : Finset (Fin N))
    (μ α : ℝ) (Dσ : TensorSpace dims → TensorSpace dims) (τ : ℝ) (lam : ℕ → ℝ)
    (Z₀ : TensorSpace dims) :
    gtctvDPCXB hN L Y Ω f Γ μ α Dσ τ lam Z₀ =
      dysXB (concreteA Y Ω) (concreteB hN L f Γ μ) (concreteC α Dσ) τ lam Z₀ := by rfl

/-- $\mathrm{A}$-resolvent sequence $\{\mathcal{X}_{t+1}^{\mathrm{A}}\}_{t \ge 0}$ of
Algorithm 2 (GTCTV-DPC). -/
noncomputable def gtctvDPCXA (hN : 3 ≤ N) (L : ScaledUnitaryTransform dims)
    (Y : TensorSpace dims) (Ω : Set (TensorIdx dims)) (f : ℝ → ℝ) (Γ : Finset (Fin N))
    (μ α : ℝ) (Dσ : TensorSpace dims → TensorSpace dims) (τ : ℝ) (lam : ℕ → ℝ)
    (Z₀ : TensorSpace dims) : ℕ → TensorSpace dims :=
  dysXA (concreteA Y Ω) (concreteB hN L f Γ μ) (concreteC α Dσ) τ lam Z₀

theorem gtctvDPC_XA_def (hN : 3 ≤ N) (L : ScaledUnitaryTransform dims)
    (Y : TensorSpace dims) (Ω : Set (TensorIdx dims)) (f : ℝ → ℝ) (Γ : Finset (Fin N))
    (μ α : ℝ) (Dσ : TensorSpace dims → TensorSpace dims) (τ : ℝ) (lam : ℕ → ℝ)
    (Z₀ : TensorSpace dims) :
    gtctvDPCXA hN L Y Ω f Γ μ α Dσ τ lam Z₀ =
      dysXA (concreteA Y Ω) (concreteB hN L f Γ μ) (concreteC α Dσ) τ lam Z₀ := by rfl

/-- Closed-form $\mathcal{X}_{t+1}^{\mathrm{A}}$ update of Algorithm 2
(`main.tex` L537–538): for $\tau > 0$,
$\mathcal{X}_{t+1}^{\mathrm{A}} = \mathcal{P}_\Omega(\mathcal{Y}) +
\mathcal{P}_{\Omega^\perp}(2 \mathcal{X}_{t+1}^{\mathrm{B}} - \mathcal{Z}_t -
\tau \alpha (\mathcal{X}_{t+1}^{\mathrm{B}} - \mathrm{D}_\sigma(\mathcal{X}_{t+1}^{\mathrm{B}})))$.
-/
theorem gtctvDPC_XA_eq_alg_main (hN : 3 ≤ N) (L : ScaledUnitaryTransform dims)
    (Y : TensorSpace dims) (Ω : Set (TensorIdx dims)) (f : ℝ → ℝ) (Γ : Finset (Fin N))
    (μ α : ℝ) (Dσ : TensorSpace dims → TensorSpace dims) {τ : ℝ} (hτ : 0 < τ)
    (lam : ℕ → ℝ) (Z₀ : TensorSpace dims) (t : ℕ) :
    gtctvDPCXA hN L Y Ω f Γ μ α Dσ τ lam Z₀ t =
      maskProj Ω Y +
        maskProjCompl Ω
          ((2 : ℝ) • gtctvDPCXB hN L Y Ω f Γ μ α Dσ τ lam Z₀ t -
            gtctvDPCZ hN L Y Ω f Γ μ α Dσ τ lam Z₀ t -
            (τ * α) • (gtctvDPCXB hN L Y Ω f Γ μ α Dσ τ lam Z₀ t -
              Dσ (gtctvDPCXB hN L Y Ω f Γ μ α Dσ τ lam Z₀ t))) := by
  rw [gtctvDPC_XA_def hN L, dysXA_apply, ← gtctvDPC_XB_def hN L, ← gtctvDPC_Z_def hN L,
    concreteA_def, resolvent_subdifferential_dataIndicator Y Ω hτ, concreteC_apply, smul_smul]

/-- Explicit $\mathcal{Z}_{t+1}$ update of Algorithm 2 (`main.tex` L540):
$\mathcal{Z}_{t+1} = \mathcal{Z}_t + \lambda_t (\mathcal{X}_{t+1}^{\mathrm{A}} -
\mathcal{X}_{t+1}^{\mathrm{B}})$. -/
theorem gtctvDPC_Z_succ_eq_alg_main (hN : 3 ≤ N) (L : ScaledUnitaryTransform dims)
    (Y : TensorSpace dims) (Ω : Set (TensorIdx dims)) (f : ℝ → ℝ) (Γ : Finset (Fin N))
    (μ α : ℝ) (Dσ : TensorSpace dims → TensorSpace dims) (τ : ℝ) (lam : ℕ → ℝ)
    (Z₀ : TensorSpace dims) (t : ℕ) :
    gtctvDPCZ hN L Y Ω f Γ μ α Dσ τ lam Z₀ (t + 1) =
      gtctvDPCZ hN L Y Ω f Γ μ α Dσ τ lam Z₀ t +
        lam t • (gtctvDPCXA hN L Y Ω f Γ μ α Dσ τ lam Z₀ t -
          gtctvDPCXB hN L Y Ω f Γ μ α Dσ τ lam Z₀ t) :=
  dysZ_succ_eq_add_sub (concreteA Y Ω) (concreteB hN L f Γ μ) (concreteC α Dσ) τ lam Z₀ t

/-- In the finite-dimensional tensor Hilbert space `TensorSpace dims`, weak convergence implies
strong (Frobenius-norm) convergence. -/
theorem tendsto_of_tendsto_toWeakSpace_tensor {x : ℕ → TensorSpace dims}
    {xStar : TensorSpace dims}
    (hx : Tendsto (fun t ↦ toWeakSpace ℝ (TensorSpace dims) (x t)) atTop
      (𝓝 (toWeakSpace ℝ (TensorSpace dims) xStar))) :
    Tendsto x atTop (𝓝 xStar) := by
  have hcoord : ∀ idx : TensorIdx dims, Tendsto (fun t ↦ x t idx) atTop (𝓝 (xStar idx)) := by
    intro idx
    have heval := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hx)
      (innerSL ℝ (EuclideanSpace.single idx (1 : ℝ)))
    simpa only [innerSL_apply_apply, EuclideanSpace.inner_single_left, one_mul, conj_trivial]
      using heval
  have hpi : Tendsto (fun t ↦ WithLp.ofLp (x t)) atTop (𝓝 (WithLp.ofLp xStar)) :=
    tendsto_pi_nhds.mpr hcoord
  exact (PiLp.continuous_toLp 2 (fun _ : TensorIdx dims ↦ ℝ)).continuousAt.tendsto.comp hpi

/-- **Corollary 8** (`main.tex` L565–571): global strong convergence of
Algorithm 2 (GTCTV-DPC) in the finite-dimensional tensor space $\mathbb{V}$.
For $\Gamma \neq \emptyset$, $\mu \ge 0$, $x \mapsto f(x) + \frac{\mu}{2} x^2$ convex and
non-decreasing on $[0, \infty)$, $\alpha > 0$, $k$-SPC denoiser $\mathrm{D}_\sigma$, stepsize
$\tau \in (0, \frac{2 - 2k}{\alpha})$, nonempty solution set of the concrete MIP
Eq. (10), and relaxation sequence $\lambda_t \in [0, 1]$ with
$\sum_{t=0}^\infty \lambda_t = \infty$ and $\sum_{t=0}^\infty \lambda_t^2 < \infty$, the iterates
$\mathcal{Z}_t$ converge strongly to a fixed point $\mathcal{Z}^*$ of $\mathrm{T}$, while
$\mathcal{X}_{t+1}^{\mathrm{B}}$ and $\mathcal{X}_{t+1}^{\mathrm{A}}$ converge strongly to the
solution $\mathcal{X}^* = \mathrm{J}_{\tau \mathrm{B}}(\mathcal{Z}^*)$ of Eq. (10). -/
theorem gtctvDPC_convergence (hN : 3 ≤ N) (L : ScaledUnitaryTransform dims)
    (Y : TensorSpace dims) (Ω : Set (TensorIdx dims)) {Γ : Finset (Fin N)} (hΓ : Γ.Nonempty)
    {μ : ℝ} (hμ : 0 ≤ μ) {f : ℝ → ℝ}
    (hf_conv : ConvexOn ℝ (Set.Ici 0) (fun x ↦ f x + (μ / 2) * x ^ 2))
    (hf_mono : MonotoneOn (fun x ↦ f x + (μ / 2) * x ^ 2) (Set.Ici 0))
    {α : ℝ} (hα : 0 < α) {k : ℝ} {Dσ : TensorSpace dims → TensorSpace dims}
    (hD : IsStrictlyPseudoContractive k Dσ) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < (2 - 2 * k) / α)
    (hsol : (zeroSet (opAdd (concreteA Y Ω)
      (opAdd (concreteB hN L f Γ μ) (ofFun (concreteC α Dσ))))).Nonempty)
    {lam : ℕ → ℝ} (hlam_mem : ∀ t, lam t ∈ Set.Icc (0 : ℝ) 1)
    (hlam_sum : ¬ Summable lam) (hlam_sq : Summable (fun t ↦ lam t ^ 2))
    (Z₀ : TensorSpace dims) :
    ∃ ZStar XStar : TensorSpace dims,
      ZStar ∈ Function.fixedPoints (gtctvDPCOp hN L Y Ω f Γ μ α Dσ τ) ∧
      XStar = resolvent (concreteB hN L f Γ μ) τ ZStar ∧
      XStar ∈ zeroSet (opAdd (concreteA Y Ω)
        (opAdd (concreteB hN L f Γ μ) (ofFun (concreteC α Dσ)))) ∧
      Tendsto (gtctvDPCZ hN L Y Ω f Γ μ α Dσ τ lam Z₀) atTop (𝓝 ZStar) ∧
      Tendsto (gtctvDPCXB hN L Y Ω f Γ μ α Dσ τ lam Z₀) atTop (𝓝 XStar) ∧
      Tendsto (gtctvDPCXA hN L Y Ω f Γ μ α Dσ τ lam Z₀) atTop (𝓝 XStar) := by
  have hA : IsMaximalMonotone (concreteA Y Ω) :=
    isMaximalMonotone_subdifferential_dataIndicator Y Ω
  have hB : IsMaximalMonotone (concreteB hN L f Γ μ) :=
    isMaximalMonotone_subdifferential_gtctvShifted hN L hΓ hμ hf_conv hf_mono
  obtain ⟨hβ, hC⟩ := isCocoercive_concreteC hD hα
  have h4β : 4 * ((1 - k) / (2 * α)) = (2 - 2 * k) / α := by field_simp [hα.ne']; ring
  obtain ⟨ZStar, XStar, hfix, hres, hzero, hZ_w, hXB_w, hXA_w⟩ :=
    dys_convergence hA hB hC hβ hτ0 (h4β.symm ▸ hτ1) hsol hlam_mem hlam_sum hlam_sq Z₀
  exact ⟨ZStar, XStar, hfix, hres, hzero,
    tendsto_of_tendsto_toWeakSpace_tensor hZ_w,
    tendsto_of_tendsto_toWeakSpace_tensor hXB_w,
    tendsto_of_tendsto_toWeakSpace_tensor hXA_w⟩

end ConcreteGTCTVDPC

/-! ### 3. Relaxation Schedule (`main.tex` L606) and Abs- and SCAD-TCTV-DPC Specializations -/

section ScheduleAndSpecializations

/-- Relaxation schedule used in Section 4.2 (`main.tex` L606):
$\lambda_t = 1$ for $t < 100$ and $\lambda_t = 100 / t$ for $t \ge 100$. -/
noncomputable def paperRelaxation (t : ℕ) : ℝ :=
  if t < 100 then 1 else 100 / (t : ℝ)

theorem paperRelaxation_def (t : ℕ) :
    paperRelaxation t = if t < 100 then 1 else 100 / (t : ℝ) := by rfl

/-- Every value of `paperRelaxation` lies in $[0, 1]$. -/
theorem paperRelaxation_mem_Icc (t : ℕ) : paperRelaxation t ∈ Set.Icc (0 : ℝ) 1 := by
  rw [paperRelaxation_def]
  split_ifs with ht
  · exact ⟨zero_le_one, le_rfl⟩
  · have ht100 : (100 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (not_lt.mp ht)
    have htpos : (0 : ℝ) < (t : ℝ) := by linarith
    exact ⟨div_nonneg (by norm_num) htpos.le, (div_le_one htpos).mpr ht100⟩

/-- Divergence of the relaxation sum $\sum_{t=0}^\infty \lambda_t = \infty$ (`main.tex` L606). -/
theorem not_summable_paperRelaxation : ¬ Summable paperRelaxation := by
  intro hsum
  have hshift : Summable (fun k : ℕ ↦ paperRelaxation (k + 100)) :=
    (summable_nat_add_iff 100).mpr hsum
  have heq : (fun k : ℕ ↦ paperRelaxation (k + 100)) =
      fun k : ℕ ↦ (100 : ℝ) * (((k + 100 : ℕ) : ℝ)⁻¹) := by
    funext k
    simp [paperRelaxation_def, show ¬ k + 100 < 100 by omega, div_eq_mul_inv]
  rw [heq] at hshift
  have hinv_tail : Summable (fun k : ℕ ↦ (((k + 100 : ℕ) : ℝ)⁻¹)) :=
    (summable_mul_left_iff (by norm_num : (100 : ℝ) ≠ 0)).mp hshift
  have hinv : Summable (fun t : ℕ ↦ ((t : ℝ)⁻¹)) :=
    (summable_nat_add_iff 100).mp hinv_tail
  exact Real.not_summable_natCast_inv hinv

/-- Square-summability $\sum_{t=0}^\infty \lambda_t^2 < \infty$ (`main.tex` L606). -/
theorem summable_paperRelaxation_sq : Summable (fun t : ℕ ↦ paperRelaxation t ^ 2) := by
  refine (summable_nat_add_iff 100).mp ?_
  have heq : (fun k : ℕ ↦ paperRelaxation (k + 100) ^ 2) =
      fun k : ℕ ↦ (100 : ℝ) ^ 2 * (1 / ((k + 100 : ℕ) : ℝ) ^ 2) := by
    funext k
    simp [paperRelaxation_def, show ¬ k + 100 < 100 by omega, div_eq_mul_inv, mul_pow, inv_pow]
  rw [heq]
  have hp : Summable (fun t : ℕ ↦ (1 : ℝ) / (t : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  exact ((summable_nat_add_iff 100).mpr hp).mul_left ((100 : ℝ) ^ 2)

variable {N : ℕ} {dims : Fin N → ℕ}

/-- **Abs-TCTV-DPC convergence** (`main.tex` L608–612): specialization of Corollary 8
to $f(x) = |x|$ and $\mu = 0$. -/
theorem gtctvDPC_convergence_abs (hN : 3 ≤ N) (L : ScaledUnitaryTransform dims)
    (Y : TensorSpace dims) (Ω : Set (TensorIdx dims)) {Γ : Finset (Fin N)} (hΓ : Γ.Nonempty)
    {α : ℝ} (hα : 0 < α) {k : ℝ} {Dσ : TensorSpace dims → TensorSpace dims}
    (hD : IsStrictlyPseudoContractive k Dσ) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < (2 - 2 * k) / α)
    (hsol : (zeroSet (opAdd (concreteA Y Ω)
      (opAdd (concreteB hN L abs Γ 0) (ofFun (concreteC α Dσ))))).Nonempty)
    {lam : ℕ → ℝ} (hlam_mem : ∀ t, lam t ∈ Set.Icc (0 : ℝ) 1)
    (hlam_sum : ¬ Summable lam) (hlam_sq : Summable (fun t ↦ lam t ^ 2))
    (Z₀ : TensorSpace dims) :
    ∃ ZStar XStar : TensorSpace dims,
      ZStar ∈ Function.fixedPoints (gtctvDPCOp hN L Y Ω abs Γ 0 α Dσ τ) ∧
      XStar = resolvent (concreteB hN L abs Γ 0) τ ZStar ∧
      XStar ∈ zeroSet (opAdd (concreteA Y Ω)
        (opAdd (concreteB hN L abs Γ 0) (ofFun (concreteC α Dσ)))) ∧
      Tendsto (gtctvDPCZ hN L Y Ω abs Γ 0 α Dσ τ lam Z₀) atTop (𝓝 ZStar) ∧
      Tendsto (gtctvDPCXB hN L Y Ω abs Γ 0 α Dσ τ lam Z₀) atTop (𝓝 XStar) ∧
      Tendsto (gtctvDPCXA hN L Y Ω abs Γ 0 α Dσ τ lam Z₀) atTop (𝓝 XStar) :=
  gtctvDPC_convergence hN L Y Ω hΓ le_rfl convexOn_abs_add_zero_Ici monotoneOn_abs_add_zero_Ici
    hα hD hτ0 hτ1 hsol hlam_mem hlam_sum hlam_sq Z₀

/-- **SCAD-TCTV-DPC convergence** (`main.tex` L614–627): specialization of Corollary 8
to the SCAD penalty $f_{\varphi, \omega}$ ($\varphi > 0$, $\omega > 1$)
with weak convexity parameter $\mu = (\omega - 1)^{-1}$. -/
theorem gtctvDPC_convergence_scad (hN : 3 ≤ N) (L : ScaledUnitaryTransform dims)
    (Y : TensorSpace dims) (Ω : Set (TensorIdx dims)) {Γ : Finset (Fin N)} (hΓ : Γ.Nonempty)
    {φ ω : ℝ} (hφ : 0 < φ) (hω : 1 < ω)
    {α : ℝ} (hα : 0 < α) {k : ℝ} {Dσ : TensorSpace dims → TensorSpace dims}
    (hD : IsStrictlyPseudoContractive k Dσ) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < (2 - 2 * k) / α)
    (hsol : (zeroSet (opAdd (concreteA Y Ω)
      (opAdd (concreteB hN L (scadPenalty φ ω) Γ (ω - 1)⁻¹) (ofFun (concreteC α Dσ))))).Nonempty)
    {lam : ℕ → ℝ} (hlam_mem : ∀ t, lam t ∈ Set.Icc (0 : ℝ) 1)
    (hlam_sum : ¬ Summable lam) (hlam_sq : Summable (fun t ↦ lam t ^ 2))
    (Z₀ : TensorSpace dims) :
    ∃ ZStar XStar : TensorSpace dims,
      ZStar ∈ Function.fixedPoints (gtctvDPCOp hN L Y Ω (scadPenalty φ ω) Γ (ω - 1)⁻¹ α Dσ τ) ∧
      XStar = resolvent (concreteB hN L (scadPenalty φ ω) Γ (ω - 1)⁻¹) τ ZStar ∧
      XStar ∈ zeroSet (opAdd (concreteA Y Ω)
        (opAdd (concreteB hN L (scadPenalty φ ω) Γ (ω - 1)⁻¹) (ofFun (concreteC α Dσ)))) ∧
      Tendsto (gtctvDPCZ hN L Y Ω (scadPenalty φ ω) Γ (ω - 1)⁻¹ α Dσ τ lam Z₀) atTop
        (𝓝 ZStar) ∧
      Tendsto (gtctvDPCXB hN L Y Ω (scadPenalty φ ω) Γ (ω - 1)⁻¹ α Dσ τ lam Z₀) atTop
        (𝓝 XStar) ∧
      Tendsto (gtctvDPCXA hN L Y Ω (scadPenalty φ ω) Γ (ω - 1)⁻¹ α Dσ τ lam Z₀) atTop
        (𝓝 XStar) :=
  gtctvDPC_convergence hN L Y Ω hΓ (inv_nonneg.mpr (by linarith))
    (scadPenalty_add_half_inv_convexOn_Ici hφ hω)
    (scadPenalty_add_half_inv_monotoneOn_Ici hφ hω)
    hα hD hτ0 hτ1 hsol hlam_mem hlam_sum hlam_sq Z₀

end ScheduleAndSpecializations

/-! ### 4. Joint Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Joint non-vacuity witness for Theorem 7 (`dys_convergence`) on
`EuclideanSpace ℝ (Fin 2)` with nontrivial operators `A`, `B`, `C`, extended stepsize
$\tau \in (2\beta, 4\beta)$, `lam = paperRelaxation`, nonzero starting point `z₀`, and a unique
nonzero solution `xStar ≠ 0`. -/
theorem exists_nonvacuous_dys_convergence_witness :
    ∃ (A B : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)))
      (C : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (β τ : ℝ) (z₀ zStar xStar : EuclideanSpace ℝ (Fin 2)),
      A ≠ ofFun 0 ∧ B ≠ ofFun 0 ∧ C ≠ 0 ∧ z₀ ≠ 0 ∧ xStar ≠ 0 ∧
      IsMaximalMonotone A ∧ IsMaximalMonotone B ∧ IsCocoercive β C ∧
      0 < β ∧ 2 * β < τ ∧ τ < 4 * β ∧
      zStar ∈ Function.fixedPoints (davisYinOp A B C τ) ∧
      xStar = resolvent B τ zStar ∧
      xStar ∈ zeroSet (opAdd A (opAdd B (ofFun C))) ∧
      Tendsto (fun t ↦ toWeakSpace ℝ (EuclideanSpace ℝ (Fin 2))
          (dysZ A B C τ paperRelaxation z₀ t))
        atTop (𝓝 (toWeakSpace ℝ (EuclideanSpace ℝ (Fin 2)) zStar)) ∧
      Tendsto (fun t ↦ toWeakSpace ℝ (EuclideanSpace ℝ (Fin 2))
          (dysXB A B C τ paperRelaxation z₀ t))
        atTop (𝓝 (toWeakSpace ℝ (EuclideanSpace ℝ (Fin 2)) xStar)) ∧
      Tendsto (fun t ↦ toWeakSpace ℝ (EuclideanSpace ℝ (Fin 2))
          (dysXA A B C τ paperRelaxation z₀ t))
        atTop (𝓝 (toWeakSpace ℝ (EuclideanSpace ℝ (Fin 2)) xStar)) := by
  let H := EuclideanSpace ℝ (Fin 2)
  let e₀ : H := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e₁ : H := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  let fA : H → H := fun x ↦ x - e₀
  let fB : H → H := fun x ↦ (2 : ℝ) • x - e₁
  let A : H → Set H := ofFun fA
  let B : H → Set H := ofFun fB
  let C : H → H := fun x ↦ x
  have he₀_ne : e₀ ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : H ↦ v (0 : Fin 2)) h
    simp [e₀] at h0
  have he₁_ne : e₁ ≠ 0 := by
    intro h
    have h1 := congrArg (fun v : H ↦ v (1 : Fin 2)) h
    simp [e₁] at h1
  have hA_coc : IsCocoercive (1 : ℝ) fA := isCocoercive_iff.mpr fun x y ↦ by
    simp only [fA, sub_sub_sub_cancel_right, one_mul, real_inner_self_eq_norm_sq, le_rfl]
  have hB_coc : IsCocoercive (1 / 2 : ℝ) fB := isCocoercive_iff.mpr fun x y ↦ by
    have hdiff : fB x - fB y = (2 : ℝ) • (x - y) := by
      simp only [fB, sub_sub_sub_cancel_right, smul_sub]
    rw [hdiff, real_inner_smul_left, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      mul_pow, real_inner_self_eq_norm_sq]
    linarith
  have hA_max : IsMaximalMonotone A := isMaximalMonotone_ofFun_of_isCocoercive hA_coc zero_lt_one
  have hB_max : IsMaximalMonotone B :=
    isMaximalMonotone_ofFun_of_isCocoercive hB_coc (by norm_num)
  have hC_coc : IsCocoercive (1 : ℝ) C := isCocoercive_iff.mpr fun x y ↦ by
    simp only [C, one_mul, real_inner_self_eq_norm_sq, le_rfl]
  let x₀ : H := (1 / 4 : ℝ) • (e₀ + e₁)
  have hx₀_sol : x₀ ∈ zeroSet (opAdd A (opAdd B (ofFun C))) := by
    rw [mem_zeroSet_iff, mem_opAdd_iff]
    refine ⟨fA x₀, rfl, fB x₀ + C x₀, mem_opAdd_iff.mpr ⟨fB x₀, rfl, C x₀, rfl, rfl⟩, ?_⟩
    simp only [fA, fB, C, x₀, smul_add]
    module
  obtain ⟨zStar, xStar, hfix, hres, hzero, hZ, hXB, hXA⟩ :=
    dys_convergence hA_max hB_max hC_coc zero_lt_one (by norm_num : (0 : ℝ) < 3)
      (by norm_num : (3 : ℝ) < 4 * 1) ⟨x₀, hx₀_sol⟩ paperRelaxation_mem_Icc
      not_summable_paperRelaxation summable_paperRelaxation_sq e₀
  have hxStar_ne : xStar ≠ 0 := by
    intro h0
    rw [h0, mem_zeroSet_iff, mem_opAdd_iff] at hzero
    rcases hzero with ⟨u, hu, v, hv, huv⟩
    rw [mem_ofFun_iff] at hu
    rw [mem_opAdd_iff] at hv
    rcases hv with ⟨w₁, hw₁, w₂, hw₂, hw⟩
    rw [mem_ofFun_iff] at hw₁ hw₂
    have hsum : fA 0 + (fB 0 + C 0) = 0 := by rw [← hu, ← hw₁, ← hw₂, hw, huv]
    have hinner := congrArg (fun x : H ↦ ⟪e₀, x⟫_ℝ) hsum
    simp only [fA, fB, C, smul_zero, zero_sub, add_zero, inner_add_right, inner_neg_right,
      inner_zero_right, e₀, e₁] at hinner
    rw [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left] at hinner
    simp at hinner
  have hA_ne : A ≠ ofFun 0 := by
    intro h
    have h0 : fA 0 ∈ (ofFun (0 : H → H)) 0 := h ▸ (rfl : fA 0 ∈ A 0)
    rw [mem_ofFun_iff] at h0
    simp only [fA, zero_sub, Pi.zero_apply, neg_eq_zero] at h0
    exact he₀_ne h0
  have hB_ne : B ≠ ofFun 0 := by
    intro h
    have h0 : fB 0 ∈ (ofFun (0 : H → H)) 0 := h ▸ (rfl : fB 0 ∈ B 0)
    rw [mem_ofFun_iff] at h0
    simp only [fB, smul_zero, zero_sub, Pi.zero_apply, neg_eq_zero] at h0
    exact he₁_ne h0
  have hC_ne : C ≠ 0 := by
    intro h
    have h0 := congrFun h e₀
    simp only [C, Pi.zero_apply] at h0
    exact he₀_ne h0
  exact ⟨A, B, C, 1, 3, e₀, zStar, xStar, hA_ne, hB_ne, hC_ne, he₀_ne, hxStar_ne,
    hA_max, hB_max, hC_coc, zero_lt_one, by norm_num, by norm_num,
    hfix, hres, hzero, hZ, hXB, hXA⟩

/-- Joint non-vacuity witness for Corollary 8 (`gtctvDPC_convergence_scad`)
on `TensorSpace ![2, 2, 2]` using `unnormalizedDFTTransform`, `Γ = {0, 1, 2}`, SCAD penalty
$f_{1, 2}$ ($\mu = 1$), proper partial observation mask $\Omega = \{0\}$, genuinely non-nonexpansive
$(1/3)$-SPC denoiser $\mathrm{D}_\sigma(\mathcal{X}) = -2\mathcal{X}$, $\alpha = 1/2$, extended
stepsize $\tau = 2 \in (4/3, 8/3) = (2\beta, 4\beta)$, `lam = paperRelaxation`, and nonzero
initial point $\mathcal{Z}_0 \neq 0$. -/
theorem exists_nonvacuous_gtctvDPC_convergence_witness :
    let dims : Fin 3 → ℕ := ![2, 2, 2]
    let hN : 3 ≤ 3 := le_rfl
    ∃ (L : ScaledUnitaryTransform dims) (Ω : Set (TensorIdx dims)) (Γ : Finset (Fin 3))
      (Dσ : TensorSpace dims → TensorSpace dims) (k α τ : ℝ)
      (Z₀ ZStar XStar : TensorSpace dims),
      IsConjSymmetric L ∧ Ω.Nonempty ∧ Ωᶜ.Nonempty ∧ Γ.Nonempty ∧
      IsStrictlyPseudoContractive k Dσ ∧ ¬ LipschitzWith 1 Dσ ∧
      0 < α ∧ 0 < τ ∧ 2 * ((1 - k) / (2 * α)) < τ ∧ τ < (2 - 2 * k) / α ∧
      Z₀ ≠ 0 ∧
      ZStar ∈ Function.fixedPoints
        (gtctvDPCOp hN L (0 : TensorSpace dims) Ω (scadPenalty 1 2) Γ (2 - 1)⁻¹ α Dσ τ) ∧
      XStar = resolvent (concreteB hN L (scadPenalty 1 2) Γ (2 - 1)⁻¹) τ ZStar ∧
      XStar ∈ zeroSet (opAdd (concreteA (0 : TensorSpace dims) Ω)
        (opAdd (concreteB hN L (scadPenalty 1 2) Γ (2 - 1)⁻¹) (ofFun (concreteC α Dσ)))) ∧
      Tendsto
        (gtctvDPCZ hN L (0 : TensorSpace dims) Ω (scadPenalty 1 2) Γ (2 - 1)⁻¹ α Dσ τ
          paperRelaxation Z₀) atTop (𝓝 ZStar) ∧
      Tendsto
        (gtctvDPCXB hN L (0 : TensorSpace dims) Ω (scadPenalty 1 2) Γ (2 - 1)⁻¹ α Dσ τ
          paperRelaxation Z₀) atTop (𝓝 XStar) ∧
      Tendsto
        (gtctvDPCXA hN L (0 : TensorSpace dims) Ω (scadPenalty 1 2) Γ (2 - 1)⁻¹ α Dσ τ
          paperRelaxation Z₀) atTop (𝓝 XStar) := by
  let dims : Fin 3 → ℕ := ![2, 2, 2]
  have hN : 3 ≤ 3 := le_rfl
  have hdim : ∀ d : HigherMode 3, NeZero (dims d.1) := fun ⟨d, hd⟩ ↦ by
    have hd2 : d = 2 := Fin.ext (by omega)
    subst hd2
    exact ⟨by change ![2, 2, 2] (2 : Fin 3) ≠ 0; decide⟩
  let L : ScaledUnitaryTransform dims := unnormalizedDFTTransform hdim
  have hL : IsConjSymmetric L := isConjSymmetric_unnormalizedDFTTransform hdim
  let idx0 : TensorIdx dims := fun d ↦ ⟨0, by fin_cases d <;> decide⟩
  let idx1 : TensorIdx dims := fun d ↦ ⟨1, by fin_cases d <;> decide⟩
  let Ω : Set (TensorIdx dims) := {idx0}
  have hΩ_ne : Ω.Nonempty := ⟨idx0, rfl⟩
  have hΩc_ne : Ωᶜ.Nonempty := ⟨idx1, fun h ↦ by
    have h0 := congrFun h (0 : Fin 3)
    simp [idx0, idx1] at h0⟩
  let Γ : Finset (Fin 3) := {0, 1, 2}
  have hΓ : Γ.Nonempty := ⟨0, by simp [Γ]⟩
  let Dσ : TensorSpace dims → TensorSpace dims := fun X ↦ (-2 : ℝ) • X
  have hD_spc : IsStrictlyPseudoContractive (1 / 3 : ℝ) Dσ := by
    rw [isStrictlyPseudoContractive_iff]
    refine ⟨⟨by norm_num, by norm_num⟩, fun X Y ↦ ?_⟩
    have h1 : Dσ X - Dσ Y = (-2 : ℝ) • (X - Y) := by simp only [Dσ, smul_sub]
    have h2 : (X - Dσ X) - (Y - Dσ Y) = (3 : ℝ) • (X - Y) := by
      simp only [Dσ]
      module
    rw [h1, h2, norm_smul, norm_smul, Real.norm_of_nonpos (by norm_num : (-2 : ℝ) ≤ 0),
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), mul_pow, mul_pow]
    linarith
  let Z₀ : TensorSpace dims := EuclideanSpace.single idx0 (1 : ℝ)
  have hZ₀_ne : Z₀ ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : TensorSpace dims ↦ v idx0) h
    simp [Z₀] at h0
  have hZ₀_norm : ‖Z₀‖ = 1 := by simp [Z₀]
  have hD_not_lip : ¬ LipschitzWith 1 Dσ := by
    intro hlip
    have hdist := hlip.dist_le_mul Z₀ 0
    simp only [Dσ, smul_zero, dist_zero_right, NNReal.coe_one, one_mul, norm_smul,
      Real.norm_of_nonpos (by norm_num : (-2 : ℝ) ≤ 0), hZ₀_norm] at hdist
    linarith
  have h0_memA : (0 : TensorSpace dims) ∈ concreteA (0 : TensorSpace dims) Ω 0 :=
    zero_mem_subdifferential_dataIndicator_of_mem rfl
  have h0_memB :
      (0 : TensorSpace dims) ∈ concreteB hN L (scadPenalty 1 2) Γ (2 - 1)⁻¹ 0 := by
    have hpcc := isProperClosedConvex_gtctvShifted hN L hΓ (by norm_num : (0 : ℝ) ≤ (2 - 1)⁻¹)
      (scadPenalty_add_half_inv_convexOn_Ici zero_lt_one one_lt_two)
      (scadPenalty_add_half_inv_monotoneOn_Ici zero_lt_one one_lt_two)
    rw [concreteB_def, zero_mem_subdifferential_iff_isMinOn _ (isProperClosedConvex_iff.mp hpcc).1,
      isMinOn_univ_iff]
    intro X
    rw [gtctvShifted_def, gtctvShifted_def, EReal.coe_le_coe_iff]
    have h0_val : gtctv hN L (scadPenalty 1 2) Γ 0 + 2 * (2 - 1)⁻¹ * ‖(0 : TensorSpace dims)‖ ^ 2 =
        0 := by
      have hpen0 : tensorFPenalty hN L (scadPenalty 1 2) 0 = 0 := by
        rw [tensorFPenalty_eq]
        have hzero : ∀ k : FaceIdx dims,
            matrixFPenalty (scadPenalty 1 2)
              (faceSlice hN (WithLp.ofLp (transformR L (0 : TensorSpace dims))) k) = 0 := fun k ↦ by
          rw [transformR_zero, matrixFPenalty_def]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          rw [WithLp.ofLp_zero, faceSlice_zero, map_zero, LinearMap.singularValues_zero]
          simp [scadPenalty_of_lt zero_lt_one]
        rw [Finset.sum_eq_zero fun k _ ↦ hzero k, mul_zero]
      rw [gtctv_def]
      simp [hpen0]
    rw [h0_val]
    have hgtctv_nn : 0 ≤ gtctv hN L (scadPenalty 1 2) Γ X := by
      rw [gtctv_def]
      refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun d _ ↦ ?_)
      rw [tensorFPenalty_eq]
      refine mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (Finset.sum_nonneg fun k _ ↦ ?_)
      rw [matrixFPenalty_def]
      exact Finset.sum_nonneg fun j _ ↦
        scadPenalty_nonneg zero_lt_one one_lt_two
          ((Matrix.toEuclideanLin (faceSlice hN (WithLp.ofLp (transformR L (modeGrad d X)))
            k)).singularValues_nonneg j)
    have hquad_nn : 0 ≤ 2 * (2 - 1)⁻¹ * ‖X‖ ^ 2 := by positivity
    linarith
  have h0_sol : (0 : TensorSpace dims) ∈ zeroSet (opAdd (concreteA (0 : TensorSpace dims) Ω)
      (opAdd (concreteB hN L (scadPenalty 1 2) Γ (2 - 1)⁻¹)
        (ofFun (concreteC (1 / 2 : ℝ) Dσ)))) := by
    rw [mem_zeroSet_iff, mem_opAdd_iff]
    refine ⟨0, h0_memA, 0, mem_opAdd_iff.mpr ⟨0, h0_memB, 0, ?_, add_zero 0⟩, add_zero 0⟩
    rw [mem_ofFun_iff, concreteC_apply]
    simp [Dσ]
  obtain ⟨ZStar, XStar, hfix, hres, hzero, hZ, hXB, hXA⟩ :=
    gtctvDPC_convergence_scad hN L (0 : TensorSpace dims) Ω hΓ zero_lt_one one_lt_two
      (by norm_num : (0 : ℝ) < 1 / 2) hD_spc (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (2 : ℝ) < (2 - 2 * (1 / 3)) / (1 / 2)) ⟨0, h0_sol⟩
      paperRelaxation_mem_Icc not_summable_paperRelaxation summable_paperRelaxation_sq Z₀
  exact ⟨L, Ω, Γ, Dσ, 1 / 3, 1 / 2, 2, Z₀, ZStar, XStar, hL, hΩ_ne, hΩc_ne, hΓ, hD_spc,
    hD_not_lip, by norm_num, by norm_num, by norm_num, by norm_num, hZ₀_ne,
    hfix, hres, hzero, hZ, hXB, hXA⟩

end NonVacuityWitnesses

end Papers.arxiv_2510_12425
