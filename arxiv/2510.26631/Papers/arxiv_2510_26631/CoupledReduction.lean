module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail S. Arbatskiy, Maksim V. Kukushkin,
   Dmitriy E. Balandin, Alexey V. Churov, "Natural methods of unsupervised topological
   alignment", arXiv:2510.26631v2, https://arxiv.org/abs/2510.26631v2. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2510_26631.RayleighOptimization

/-!
# Coupled Dimensionality Reduction and Multimodal Alignment

Formalization of Subsection 3.1.2 (coupled weight matrices, phase-angle identities, strict
quadratic-form positivity on generalized eigenvectors, complexified multimodal input/output
correspondences, and coupled alignment optimality) of *Natural methods of unsupervised topological
alignment* (`arXiv:2510.26631v2`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_26631.coupledRealMatrix`, `Papers.arxiv_2510_26631.coupledWeightMatrix`,
  `Papers.arxiv_2510_26631.realPart_coupledWeightMatrix`,
  `Papers.arxiv_2510_26631.imagPart_coupledWeightMatrix`,
  `Papers.arxiv_2510_26631.commute_realPart_imagPart_coupledWeightMatrix`,
  `Papers.arxiv_2510_26631.isStarNormal_coupledWeightMatrix`: real coupled weight matrix
  `H = \eta W^{(1)} + \mu W^{(2)}`, complex matrix `W = (\alpha + i\beta) H`, commuting Hermitian
  parts, and normality of `W`.
- `Papers.arxiv_2510_26631.arctan_im_div_re_cInner_coupledDegree_coupledWeightMatrix`,
  `Papers.arxiv_2510_26631.arg_cInner_coupledDegree_coupledWeightMatrix`,
  `Papers.arxiv_2510_26631.arctan_im_div_re_cInner_coupledLaplacian_coupledWeightMatrix`,
  `Papers.arxiv_2510_26631.arg_cInner_coupledLaplacian_coupledWeightMatrix`,
  `Papers.arxiv_2510_26631.re_and_im_cInner_coupledLaplacian_eigenvector_pos`: constant phase
  angles `\arctan(\beta / \alpha)` and strict positivity of `\mathrm{Re}(L e_j, e_j)` and
  `\mathrm{Im}(L e_j, e_j)` on perpendicular generalized eigenvectors for connected graphs.
- `Papers.arxiv_2510_26631.coupledInputVec`, `Papers.arxiv_2510_26631.inducedRealMap`,
  `Papers.arxiv_2510_26631.inducedImagMap`, `Papers.arxiv_2510_26631.coupledRealEmbedding`,
  `Papers.arxiv_2510_26631.coupledImagEmbedding`,
  `Papers.arxiv_2510_26631.phaseStiefelZeroMeanSet`,
  `Papers.arxiv_2510_26631.coupledPairwiseObjective`,
  `Papers.arxiv_2510_26631.IsCoupledAlignmentMinimizer`,
  `Papers.arxiv_2510_26631.IsMultimodalCoupledAlignment`: complexified multimodal inputs,
  induced real/imaginary maps, and alignment optimality predicates.
- `Papers.arxiv_2510_26631.exists_coupledLaplacian_alignment_minimizer`,
  `Papers.arxiv_2510_26631.coupledHeatKernel_alignment_minimizer`,
  `Papers.arxiv_2510_26631.coupledHeatKernel_epsNeighborhood_alignment_minimizer`,
  `Papers.arxiv_2510_26631.coupledHeatKernel_knnSymmetric_alignment_minimizer`,
  `Papers.arxiv_2510_26631.finThree_coupledAlignment_witness`: Theorem 4 alignment optimality
  (for general graphs as well as `ε`-neighborhood and symmetric `k`-nearest-neighbor proximity
  graphs), and 3-vertex non-Hermitian witness.

## Source correspondence

- Subsection 3.1.2 (`\label{3.1.2}`, eqs. `\eqref{9ys}`, `\eqref{10ys}`, `\eqref{19ys}`,
  `\eqref{11ys}`, lines 747–800): `coupledRealMatrix`, `coupledWeightMatrix`,
  `isSymm_coupledWeightMatrix`, `realPart_coupledWeightMatrix`, `imagPart_coupledWeightMatrix`,
  `commute_realPart_imagPart_coupledWeightMatrix`, `isStarNormal_coupledWeightMatrix`,
  `arctan_im_div_re_cInner_coupledDegree_coupledWeightMatrix`,
  `arg_cInner_coupledDegree_coupledWeightMatrix`,
  `arctan_im_div_re_cInner_coupledLaplacian_coupledWeightMatrix`,
  `arg_cInner_coupledLaplacian_coupledWeightMatrix`,
  `re_and_im_cInner_coupledLaplacian_pos_of_bInner_oneVec_eq_zero`,
  `re_and_im_cInner_coupledLaplacian_eigenvector_pos`, `coupledInputVec`, `inducedRealMap`,
  `inducedImagMap`, `coupledRealEmbedding`, `coupledImagEmbedding`,
  `rowVec_eq_coupledRealEmbedding_add_I_coupledImagEmbedding`, `phaseStiefelZeroMeanSet`,
  `coupledPairwiseObjective`, `coupledPairwiseObjective_eq_two_mul_norm_trace`.
- Theorem 4 (`\label{T4}`, eq. `\eqref{12yg}`, lines 753, 802–869 of `Aligh-arXive.tex`):
  `IsCoupledAlignmentMinimizer`, `IsMultimodalCoupledAlignment`,
  `exists_coupledLaplacian_alignment_minimizer`, `coupledHeatKernel_alignment_minimizer`,
  `coupledHeatKernel_epsNeighborhood_alignment_minimizer`,
  `coupledHeatKernel_knnSymmetric_alignment_minimizer`, `finThree_coupledAlignment_witness`.

## Formalization Notes

None.
-/

public section
open PaperLib
open scoped ComplexOrder InnerProductSpace Matrix
namespace Papers.arxiv_2510_26631

/-! ### Subsection 3.1.2: Coupled Weight Matrix, Commuting Hermitian Parts, and Phase Angle -/

/-- The real coupled weight matrix `H = \eta W^{(1)} + \mu W^{(2)}`. -/
def coupledRealMatrix {n : Type*} (η μ : ℝ) (W₁ W₂ : Matrix n n ℝ) : Matrix n n ℝ :=
  η • W₁ + μ • W₂
/-- Definitional unfolding of `coupledRealMatrix`. -/
theorem coupledRealMatrix_def {n : Type*} (η μ : ℝ) (W₁ W₂ : Matrix n n ℝ) :
    coupledRealMatrix η μ W₁ W₂ = η • W₁ + μ • W₂ := by rfl
/-- Entry evaluation of `coupledRealMatrix`. -/
@[simp, grind =] theorem coupledRealMatrix_apply {n : Type*} (η μ : ℝ) (W₁ W₂ : Matrix n n ℝ)
    (s j : n) : coupledRealMatrix η μ W₁ W₂ s j = η * W₁ s j + μ * W₂ s j := by rfl

/-- The complex coupled weight matrix `W = (\alpha + i \beta) H`. -/
noncomputable def coupledWeightMatrix {n : Type*} (α β η μ : ℝ) (W₁ W₂ : Matrix n n ℝ) :
    Matrix n n ℂ :=
  ((α : ℂ) + Complex.I * (β : ℂ)) • (coupledRealMatrix η μ W₁ W₂).map Complex.ofReal
/-- Definitional unfolding of `coupledWeightMatrix`. -/
theorem coupledWeightMatrix_def {n : Type*} (α β η μ : ℝ) (W₁ W₂ : Matrix n n ℝ) :
    coupledWeightMatrix α β η μ W₁ W₂ =
      ((α : ℂ) + Complex.I * (β : ℂ)) • (coupledRealMatrix η μ W₁ W₂).map Complex.ofReal := by rfl
/-- Entry evaluation of `coupledWeightMatrix`. -/
@[simp, grind =] theorem coupledWeightMatrix_apply {n : Type*} (α β η μ : ℝ)
    (W₁ W₂ : Matrix n n ℝ) (s j : n) : coupledWeightMatrix α β η μ W₁ W₂ s j =
      ((α : ℂ) + Complex.I * (β : ℂ)) * (coupledRealMatrix η μ W₁ W₂ s j : ℂ) := by rfl

/-- Complex symmetry (`Wᵀ = W`) of `coupledWeightMatrix` when `W₁` and `W₂` are symmetric. -/
theorem isSymm_coupledWeightMatrix {n : Type*} {α β η μ : ℝ} {W₁ W₂ : Matrix n n ℝ}
    (hW₁ : W₁.IsSymm) (hW₂ : W₂.IsSymm) : (coupledWeightMatrix α β η μ W₁ W₂).IsSymm := by
  ext s j; simp [hW₁.apply s j, hW₂.apply s j]
/-- Hermitian real component `\mathfrak{Re} W = \alpha H` for symmetric `W₁`, `W₂`. -/
theorem realPart_coupledWeightMatrix {n : Type*} {α β η μ : ℝ} {W₁ W₂ : Matrix n n ℝ}
    (hW₁ : W₁.IsSymm) (hW₂ : W₂.IsSymm) :
    Matrix.realPart (coupledWeightMatrix α β η μ W₁ W₂) =
      (α : ℂ) • (coupledRealMatrix η μ W₁ W₂).map Complex.ofReal := by
  rw [realPart_eq_entryRe_of_isSymm (isSymm_coupledWeightMatrix hW₁ hW₂)]
  ext s j; simp [entryRe_apply, coupledWeightMatrix_apply]
/-- Hermitian imaginary component `\mathfrak{Im} W = \beta H` for symmetric `W₁`, `W₂`. -/
theorem imagPart_coupledWeightMatrix {n : Type*} {α β η μ : ℝ} {W₁ W₂ : Matrix n n ℝ}
    (hW₁ : W₁.IsSymm) (hW₂ : W₂.IsSymm) :
    Matrix.imagPart (coupledWeightMatrix α β η μ W₁ W₂) =
      (β : ℂ) • (coupledRealMatrix η μ W₁ W₂).map Complex.ofReal := by
  rw [imagPart_eq_entryIm_of_isSymm (isSymm_coupledWeightMatrix hW₁ hW₂)]
  ext s j; simp [entryIm_apply, coupledWeightMatrix_apply]
/-- Commutativity of the Hermitian real and imaginary components of `coupledWeightMatrix`. -/
theorem commute_realPart_imagPart_coupledWeightMatrix {n : Type*} [Fintype n] {α β η μ : ℝ}
    {W₁ W₂ : Matrix n n ℝ} (hW₁ : W₁.IsSymm) (hW₂ : W₂.IsSymm) :
    Commute (Matrix.realPart (coupledWeightMatrix α β η μ W₁ W₂))
      (Matrix.imagPart (coupledWeightMatrix α β η μ W₁ W₂)) := by
  rw [commute_iff_eq, realPart_coupledWeightMatrix hW₁ hW₂, imagPart_coupledWeightMatrix hW₁ hW₂,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
    mul_comm]
/-- Normality (`W^* W = W W^*`) of `coupledWeightMatrix` from commuting Hermitian parts. -/
theorem isStarNormal_coupledWeightMatrix {n : Type*} [Fintype n] {α β η μ : ℝ}
    {W₁ W₂ : Matrix n n ℝ} (hW₁ : W₁.IsSymm) (hW₂ : W₂.IsSymm) :
    IsStarNormal (coupledWeightMatrix α β η μ W₁ W₂) := by
  let W := coupledWeightMatrix α β η μ W₁ W₂
  let A := Matrix.realPart W; let B := Matrix.imagPart W
  have hcomm : A * B = B * A :=
    (commute_realPart_imagPart_coupledWeightMatrix
      (α := α) (β := β) (η := η) (μ := μ) hW₁ hW₂).eq
  have hW : W = A + Complex.I • B := (realPart_add_I_smul_imagPart W).symm
  have hWstar : Wᴴ = A - Complex.I • B := by
    rw [hW, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, (Matrix.isHermitian_realPart W).eq,
      (Matrix.isHermitian_imagPart W).eq, Complex.star_def, Complex.conj_I, neg_smul,
      ← sub_eq_add_neg]
  refine ⟨?_⟩; change Wᴴ * W = W * Wᴴ; rw [hWstar, hW]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_sub, hcomm]; abel

private theorem coupledRealMatrix_nonneg {n : Type*} {η μ : ℝ} {W₁ W₂ : Matrix n n ℝ}
    (hη : 0 ≤ η) (hμ : 0 ≤ μ) (hW₁ : ∀ s j, 0 ≤ W₁ s j) (hW₂ : ∀ s j, 0 ≤ W₂ s j) (s j : n) :
    0 ≤ coupledRealMatrix η μ W₁ W₂ s j :=
  add_nonneg (mul_nonneg hη (hW₁ s j)) (mul_nonneg hμ (hW₂ s j))
private theorem coupledRealMatrix_map_props {n : Type*} {η μ : ℝ} {W₁ W₂ : Matrix n n ℝ}
    (hη : 0 ≤ η) (hμ : 0 ≤ μ) (hW₁ : W₁.IsSymm) (hW₂ : W₂.IsSymm)
    (hW₁_nn : ∀ s j, 0 ≤ W₁ s j) (hW₂_nn : ∀ s j, 0 ≤ W₂ s j) :
    let Hc : Matrix n n ℂ := (coupledRealMatrix η μ W₁ W₂).map Complex.ofReal
    Hc.IsSymm ∧ (∀ s j, 0 ≤ (Hc s j).re) ∧ (∀ s j, 0 ≤ (Hc s j).im) :=
  ⟨by ext s j; simp [coupledRealMatrix_apply, hW₁.apply s j, hW₂.apply s j],
   fun s j ↦ coupledRealMatrix_nonneg hη hμ hW₁_nn hW₂_nn s j, fun _ _ ↦ by simp⟩
private theorem coupledDegree_coupledWeightMatrix_eq_smul {n : Type*} [Fintype n] [DecidableEq n]
    (α β η μ : ℝ) (W₁ W₂ : Matrix n n ℝ) :
    coupledDegree (coupledWeightMatrix α β η μ W₁ W₂) = ((α : ℂ) + Complex.I * (β : ℂ)) •
      coupledDegree ((coupledRealMatrix η μ W₁ W₂).map Complex.ofReal) := by
  ext s j; by_cases hsj : s = j
  · subst hsj; simp [coupledDegree_apply_same, Finset.mul_sum]
  · simp [coupledDegree_apply_ne _ hsj]
private theorem supportGraph_coupledRealMatrix_connected {n : Type*}
    {α β η μ : ℝ} {W₁ W₂ : Matrix n n ℝ} (hW₁ : W₁.IsSymm) (hW₂ : W₂.IsSymm) (hη : 0 ≤ η)
    (hμ : 0 ≤ μ) (hW₁_nn : ∀ s j, 0 ≤ W₁ s j) (hW₂_nn : ∀ s j, 0 ≤ W₂ s j)
    (hconn : (supportGraph (coupledWeightMatrix α β η μ W₁ W₂)).Connected) :
    (supportGraph ((coupledRealMatrix η μ W₁ W₂).map Complex.ofReal)).Connected := by
  have hHc := (coupledRealMatrix_map_props hη hμ hW₁ hW₂ hW₁_nn hW₂_nn).1
  refine hconn.mono fun u v huv ↦ ?_
  rw [supportGraph_adj_of_isSymm (isSymm_coupledWeightMatrix hW₁ hW₂)] at huv
  rw [supportGraph_adj_of_isSymm hHc]
  exact ⟨huv.1, fun h0 ↦ huv.2 (by
    rw [coupledWeightMatrix_apply, show (coupledRealMatrix η μ W₁ W₂ u v : ℂ) = 0 from h0,
      mul_zero])⟩
private theorem toEuclideanLin_smul_matrix {n : Type*} [Fintype n] [DecidableEq n]
    (c : ℂ) (M : Matrix n n ℂ) (w : EuclideanSpace ℂ n) :
    Matrix.toEuclideanLin (c • M) w = c • Matrix.toEuclideanLin M w := by
  ext i; simp [toEuclideanLin_apply, Finset.mul_sum]
private theorem arg_mul_ofReal_eq_arctan {α β r : ℝ} (hα : 0 < α) (hr : 0 < r) :
    Complex.arg (((α : ℂ) + Complex.I * (β : ℂ)) * (r : ℂ)) = Real.arctan (β / α) := by
  let z : ℂ := (α : ℂ) + Complex.I * (β : ℂ)
  have harg : Complex.arg z ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by simpa [z] using hα)))
  rw [Complex.arg_mul_real hr z, ← Real.arctan_tan harg.1 harg.2, Complex.tan_arg]; simp [z]
private theorem cInner_coupledDegree_coupledWeightMatrix_eq {n : Type*} [Fintype n]
    [DecidableEq n] (α β η μ : ℝ) (W₁ W₂ : Matrix n n ℝ) (z : EuclideanSpace ℂ n) :
    cInner (Matrix.toEuclideanLin (coupledDegree (coupledWeightMatrix α β η μ W₁ W₂)) z) z =
      ((α : ℂ) + Complex.I * (β : ℂ)) *
        ((∑ s : n, (∑ k : n, coupledRealMatrix η μ W₁ W₂ k s) * ‖z s‖ ^ 2 : ℝ) : ℂ) := by
  rw [cInner_def, Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [toEuclideanLin_apply, Finset.sum_eq_single s
    (fun j _ hjs ↦ by simp [coupledDegree_apply_ne _ hjs.symm])
    (fun hs ↦ absurd (Finset.mem_univ s) hs), coupledDegree_apply_same]
  simp only [coupledWeightMatrix_apply, ← Finset.mul_sum, Complex.ofReal_mul,
    Complex.ofReal_sum, Complex.ofReal_pow]
  rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]; ring
private theorem sum_coupledRealMatrix_mul_norm_sq_pos {n : Type*} [Fintype n] [DecidableEq n]
    {α β η μ : ℝ} {W₁ W₂ : Matrix n n ℝ} (hη : 0 < η) (hμ : 0 < μ)
    (hW₁_nn : ∀ s j, 0 ≤ W₁ s j) (hW₂_nn : ∀ s j, 0 ≤ W₂ s j)
    (hdeg : ∀ s : n, coupledDegree (coupledWeightMatrix α β η μ W₁ W₂) s s ≠ 0)
    {z : EuclideanSpace ℂ n} (hz : z ≠ 0) :
    0 < ∑ s : n, (∑ k : n, coupledRealMatrix η μ W₁ W₂ k s) * ‖z s‖ ^ 2 := by
  let H := coupledRealMatrix η μ W₁ W₂
  have hd_pos : ∀ s : n, 0 < ∑ k : n, H k s := fun s ↦ lt_of_le_of_ne
    (Finset.sum_nonneg fun k _ ↦ coupledRealMatrix_nonneg hη.le hμ.le hW₁_nn hW₂_nn k s)
    (Ne.symm fun h0 ↦ hdeg s (by
      rw [coupledDegree_apply_same]
      simp_rw [coupledWeightMatrix_apply, ← Finset.mul_sum, ← Complex.ofReal_sum]
      rw [show ∑ k : n, H k s = 0 from h0, Complex.ofReal_zero, mul_zero]))
  have hz_ne : ∃ s : n, z s ≠ 0 := by by_contra h; push Not at h; exact hz (by ext s; exact h s)
  rcases hz_ne with ⟨s₀, hs₀⟩
  exact Finset.sum_pos' (fun s _ ↦ mul_nonneg (hd_pos s).le (sq_nonneg _))
    ⟨s₀, Finset.mem_univ s₀, mul_pos (hd_pos s₀) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hs₀))⟩

/-- Arctan ratio identity
`\arctan(\mathrm{Im}(D z, z) / \mathrm{Re}(D z, z)) = \arctan(\beta / \alpha)` for nonzero `z`. -/
theorem arctan_im_div_re_cInner_coupledDegree_coupledWeightMatrix {n : Type*} [Fintype n]
    [DecidableEq n] {α β η μ : ℝ} {W₁ W₂ : Matrix n n ℝ} (hη : 0 < η) (hμ : 0 < μ)
    (hW₁_nn : ∀ s j, 0 ≤ W₁ s j) (hW₂_nn : ∀ s j, 0 ≤ W₂ s j)
    (hdeg : ∀ s : n, coupledDegree (coupledWeightMatrix α β η μ W₁ W₂) s s ≠ 0)
    {z : EuclideanSpace ℂ n} (hz : z ≠ 0) :
    Real.arctan ((cInner (Matrix.toEuclideanLin
        (coupledDegree (coupledWeightMatrix α β η μ W₁ W₂)) z) z).im /
      (cInner (Matrix.toEuclideanLin
        (coupledDegree (coupledWeightMatrix α β η μ W₁ W₂)) z) z).re) = Real.arctan (β / α) := by
  have hr := sum_coupledRealMatrix_mul_norm_sq_pos hη hμ hW₁_nn hW₂_nn hdeg hz
  rw [cInner_coupledDegree_coupledWeightMatrix_eq]; congr 1
  simp only [Complex.mul_im, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, one_mul, zero_mul, add_zero,
    zero_add, sub_zero]; exact mul_div_mul_right β α hr.ne'
/-- Phase-angle identity `\arg(D z, z)_{\mathbb{C}^n} = \arctan(\beta / \alpha)` for `D`. -/
theorem arg_cInner_coupledDegree_coupledWeightMatrix {n : Type*} [Fintype n] [DecidableEq n]
    {α β η μ : ℝ} {W₁ W₂ : Matrix n n ℝ} (hα : 0 < α) (hη : 0 < η) (hμ : 0 < μ)
    (hW₁_nn : ∀ s j, 0 ≤ W₁ s j) (hW₂_nn : ∀ s j, 0 ≤ W₂ s j)
    (hdeg : ∀ s : n, coupledDegree (coupledWeightMatrix α β η μ W₁ W₂) s s ≠ 0)
    {z : EuclideanSpace ℂ n} (hz : z ≠ 0) :
    Complex.arg (cInner (Matrix.toEuclideanLin
      (coupledDegree (coupledWeightMatrix α β η μ W₁ W₂)) z) z) = Real.arctan (β / α) := by
  rw [cInner_coupledDegree_coupledWeightMatrix_eq]
  exact arg_mul_ofReal_eq_arctan hα
    (sum_coupledRealMatrix_mul_norm_sq_pos hη hμ hW₁_nn hW₂_nn hdeg hz)
private theorem cInner_coupledLaplacian_coupledWeightMatrix_eq {n : Type*} [Fintype n]
    [DecidableEq n] {α β η μ : ℝ} {W₁ W₂ : Matrix n n ℝ}
    (hW₁ : W₁.IsSymm) (hW₂ : W₂.IsSymm) (z : EuclideanSpace ℂ n) :
    cInner (Matrix.toEuclideanLin (coupledLaplacian (coupledWeightMatrix α β η μ W₁ W₂)) z) z =
      ((α : ℂ) + Complex.I * (β : ℂ)) * (((1 / 2 : ℝ) * ∑ s : n, ∑ j : n, ‖z s - z j‖ ^ 2 *
        coupledRealMatrix η μ W₁ W₂ s j : ℝ) : ℂ) := by
  rw [cInner_coupledLaplacian_eq_half_sum (isSymm_coupledWeightMatrix hW₁ hW₂) z]
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
    Complex.ofReal_sum, Complex.ofReal_pow, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [coupledWeightMatrix_apply]; ring
private theorem half_sum_coupledRealMatrix_pos {n : Type*} [Fintype n] [DecidableEq n]
    {η μ : ℝ} {W₁ W₂ : Matrix n n ℝ} (hη : 0 < η) (hμ : 0 < μ)
    (hW₁ : W₁.IsSymm) (hW₂ : W₂.IsSymm) (hW₁_nn : ∀ s j, 0 ≤ W₁ s j)
    (hW₂_nn : ∀ s j, 0 ≤ W₂ s j) {z : EuclideanSpace ℂ n} (hz : Matrix.toEuclideanLin
      (coupledLaplacian ((coupledRealMatrix η μ W₁ W₂).map Complex.ofReal)) z ≠ 0) :
    0 < (1 / 2 : ℝ) * ∑ s : n, ∑ j : n, ‖z s - z j‖ ^ 2 * coupledRealMatrix η μ W₁ W₂ s j := by
  let H := coupledRealMatrix η μ W₁ W₂; let Hc : Matrix n n ℂ := H.map Complex.ofReal
  obtain ⟨hHc_symm, hHc_re, hHc_im⟩ :=
    coupledRealMatrix_map_props hη.le hμ.le hW₁ hW₂ hW₁_nn hW₂_nn
  let r : ℝ := (1 / 2 : ℝ) * ∑ s : n, ∑ j : n, ‖z s - z j‖ ^ 2 * H s j
  have hr_nn : 0 ≤ r := mul_nonneg (by positivity) (Finset.sum_nonneg fun s _ ↦
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (sq_nonneg _) (hHc_re s j))
  refine lt_of_le_of_ne hr_nn (Ne.symm fun hr0 ↦ hz ?_)
  have hL0 : coupledLaplacian Hc *ᵥ z.ofLp = 0 := by
    rw [coupledLaplacian_mulVec_eq_zero_iff hHc_symm hHc_re hHc_im]; intro s j hHsj
    have hterm : ‖z s - z j‖ ^ 2 * H s j = 0 := by
      have hsum0 : ∑ u : n, ∑ v : n, ‖z u - z v‖ ^ 2 * H u v = 0 := by
        dsimp only [r] at hr0; linarith
      have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦
        Finset.sum_nonneg fun v _ ↦ mul_nonneg (sq_nonneg _) (hHc_re u v)).mp
        hsum0 s (Finset.mem_univ s)
      exact (Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦
        mul_nonneg (sq_nonneg _) (hHc_re s v)).mp hrow j (Finset.mem_univ j)
    have hHsj_r : H s j ≠ 0 := fun h0 ↦ hHsj
      (by change (H s j : ℂ) = 0; rw [h0, Complex.ofReal_zero])
    exact sub_eq_zero.mp
      (norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm).resolve_right hHsj_r)))
  ext i; simpa [Matrix.toLpLin_apply] using congrFun hL0 i
/-- Arctan ratio identity
`\arctan(\mathrm{Im}(L z, z) / \mathrm{Re}(L z, z)) = \arctan(\beta / \alpha)` outside `\ker L_H`.
-/
theorem arctan_im_div_re_cInner_coupledLaplacian_coupledWeightMatrix {n : Type*} [Fintype n]
    [DecidableEq n] {α β η μ : ℝ} {W₁ W₂ : Matrix n n ℝ} (hη : 0 < η) (hμ : 0 < μ)
    (hW₁ : W₁.IsSymm) (hW₂ : W₂.IsSymm) (hW₁_nn : ∀ s j, 0 ≤ W₁ s j)
    (hW₂_nn : ∀ s j, 0 ≤ W₂ s j) {z : EuclideanSpace ℂ n} (hz : Matrix.toEuclideanLin
      (coupledLaplacian ((coupledRealMatrix η μ W₁ W₂).map Complex.ofReal)) z ≠ 0) :
    Real.arctan ((cInner (Matrix.toEuclideanLin
        (coupledLaplacian (coupledWeightMatrix α β η μ W₁ W₂)) z) z).im /
      (cInner (Matrix.toEuclideanLin
        (coupledLaplacian (coupledWeightMatrix α β η μ W₁ W₂)) z) z).re) =
      Real.arctan (β / α) := by
  have hr := half_sum_coupledRealMatrix_pos hη hμ hW₁ hW₂ hW₁_nn hW₂_nn hz
  rw [cInner_coupledLaplacian_coupledWeightMatrix_eq hW₁ hW₂]; congr 1
  simp only [Complex.mul_im, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, one_mul, zero_mul, add_zero,
    zero_add, sub_zero]; exact mul_div_mul_right β α hr.ne'
/-- Phase-angle identity `\arg(L z, z)_{\mathbb{C}^n} = \arctan(\beta / \alpha)` for `L`. -/
theorem arg_cInner_coupledLaplacian_coupledWeightMatrix {n : Type*} [Fintype n] [DecidableEq n]
    {α β η μ : ℝ} {W₁ W₂ : Matrix n n ℝ} (hα : 0 < α) (hη : 0 < η) (hμ : 0 < μ)
    (hW₁ : W₁.IsSymm) (hW₂ : W₂.IsSymm) (hW₁_nn : ∀ s j, 0 ≤ W₁ s j)
    (hW₂_nn : ∀ s j, 0 ≤ W₂ s j) {z : EuclideanSpace ℂ n} (hz : Matrix.toEuclideanLin
      (coupledLaplacian ((coupledRealMatrix η μ W₁ W₂).map Complex.ofReal)) z ≠ 0) :
    Complex.arg (cInner (Matrix.toEuclideanLin
      (coupledLaplacian (coupledWeightMatrix α β η μ W₁ W₂)) z) z) = Real.arctan (β / α) := by
  rw [cInner_coupledLaplacian_coupledWeightMatrix_eq hW₁ hW₂]
  exact arg_mul_ofReal_eq_arctan hα
    (half_sum_coupledRealMatrix_pos hη hμ hW₁ hW₂ hW₁_nn hW₂_nn hz)
private theorem posDef_coupledDegree_coupledRealMatrix {n : Type*} [Fintype n] [DecidableEq n]
    {α β η μ : ℝ} {W₁ W₂ : Matrix n n ℝ} (hη : 0 < η) (hμ : 0 < μ)
    (hW₁_nn : ∀ s j, 0 ≤ W₁ s j) (hW₂_nn : ∀ s j, 0 ≤ W₂ s j)
    (hdeg : ∀ s : n, coupledDegree (coupledWeightMatrix α β η μ W₁ W₂) s s ≠ 0) :
    (coupledDegree ((coupledRealMatrix η μ W₁ W₂).map Complex.ofReal)).PosDef := by
  let H := coupledRealMatrix η μ W₁ W₂; let Hc : Matrix n n ℂ := H.map Complex.ofReal
  have hdiag : coupledDegree Hc = Matrix.diagonal fun j : n ↦ ((∑ k : n, H k j : ℝ) : ℂ) := by
    ext s j; by_cases hsj : s = j
    · subst hsj; rw [coupledDegree_apply_same, Matrix.diagonal_apply_eq]; simp [Hc]
    · rw [coupledDegree_apply_ne _ hsj, Matrix.diagonal_apply_ne _ hsj]
  rw [hdiag, Matrix.posDef_diagonal_iff]; intro s
  have hnn : 0 ≤ ∑ k : n, H k s :=
    Finset.sum_nonneg fun k _ ↦ coupledRealMatrix_nonneg hη.le hμ.le hW₁_nn hW₂_nn k s
  have hne : ∑ k : n, H k s ≠ 0 := fun h0 ↦ hdeg s (by
    rw [coupledDegree_apply_same]
    simp_rw [coupledWeightMatrix_apply, ← Finset.mul_sum, ← Complex.ofReal_sum]
    rw [show ∑ k : n, H k s = 0 from h0, Complex.ofReal_zero, mul_zero])
  exact Complex.zero_lt_real.mpr (lt_of_le_of_ne hnn (Ne.symm hne))

/-- On a connected support graph, every nonzero vector `v` that is `D`-orthogonal to `\mathbf{1}`
satisfies `\mathrm{Re}(L v, v) > 0` and `\mathrm{Im}(L v, v) > 0`. -/
theorem re_and_im_cInner_coupledLaplacian_pos_of_bInner_oneVec_eq_zero {n : ℕ}
    {α β η μ : ℝ} {W₁ W₂ : Matrix (Fin n) (Fin n) ℝ}
    (hW₁ : W₁.IsSymm) (hW₂ : W₂.IsSymm) (hW₁_nn : ∀ s j, 0 ≤ W₁ s j)
    (hW₂_nn : ∀ s j, 0 ≤ W₂ s j) (hα : 0 < α) (hβ : 0 < β) (hη : 0 < η) (hμ : 0 < μ)
    (hdeg : ∀ s : Fin n, coupledDegree (coupledWeightMatrix α β η μ W₁ W₂) s s ≠ 0)
    (hconn : (supportGraph (coupledWeightMatrix α β η μ W₁ W₂)).Connected)
    {v : EuclideanSpace ℂ (Fin n)} (hv : v ≠ 0)
    (hperp : bInner (coupledDegree (coupledWeightMatrix α β η μ W₁ W₂)) v (oneVec (Fin n)) = 0) :
    let W := coupledWeightMatrix α β η μ W₁ W₂
    0 < (cInner (Matrix.toEuclideanLin (coupledLaplacian W) v) v).re ∧
      0 < (cInner (Matrix.toEuclideanLin (coupledLaplacian W) v) v).im := by
  dsimp only
  set z : ℂ := (α : ℂ) + Complex.I * (β : ℂ)
  set Hc : Matrix (Fin n) (Fin n) ℂ := (coupledRealMatrix η μ W₁ W₂).map Complex.ofReal
  have hz_ne : z ≠ 0 := fun h0 ↦ hα.ne' (by simpa [z] using congrArg Complex.re h0)
  obtain ⟨hHc_symm, hHc_re, hHc_im⟩ :=
    coupledRealMatrix_map_props hη.le hμ.le hW₁ hW₂ hW₁_nn hW₂_nn
  have hconnH :=
    supportGraph_coupledRealMatrix_connected hW₁ hW₂ hη.le hμ.le hW₁_nn hW₂_nn hconn
  have hDH_pos := posDef_coupledDegree_coupledRealMatrix hη hμ hW₁_nn hW₂_nn hdeg
  have hperpH : bInner (coupledDegree Hc) v (oneVec (Fin n)) = 0 := by
    rw [bInner_def, coupledDegree_coupledWeightMatrix_eq_smul, toEuclideanLin_smul_matrix,
      cInner_smul_left, ← bInner_def] at hperp
    exact (mul_eq_zero.mp hperp).resolve_left hz_ne
  have hLH_ne : Matrix.toEuclideanLin (coupledLaplacian Hc) v ≠ 0 := fun h0 ↦ by
    have hmul0 : coupledLaplacian Hc *ᵥ v.ofLp = 0 := by
      ext i; simpa [Matrix.toLpLin_apply] using
        congrArg (fun u : EuclideanSpace ℂ (Fin n) ↦ u i) h0
    obtain ⟨a, ha⟩ :=
      (coupledLaplacian_mulVec_eq_zero_iff_const hHc_symm hHc_re hHc_im hconnH v.ofLp).mp hmul0
    have hv_eq : v = a • oneVec (Fin n) := by ext i; simpa [oneVec_apply] using congrFun ha i
    rw [hv_eq, bInner_smul_left] at hperpH; obtain ⟨i₀⟩ := hconn.nonempty
    have hOne_ne : oneVec (Fin n) ≠ 0 := fun hOne0 ↦ (one_ne_zero : (1 : ℂ) ≠ 0)
      (by simpa [oneVec_apply] using congrArg (fun u : EuclideanSpace ℂ (Fin n) ↦ u i₀) hOne0)
    have ha0 : a = 0 := (mul_eq_zero.mp hperpH).resolve_right
      ((bInner_self_eq_zero_iff_of_posDef hDH_pos (oneVec (Fin n))).not.mpr hOne_ne)
    rw [ha0, zero_smul] at hv_eq; exact hv hv_eq
  have hr_pos := half_sum_coupledRealMatrix_pos hη hμ hW₁ hW₂ hW₁_nn hW₂_nn hLH_ne
  rw [cInner_coupledLaplacian_coupledWeightMatrix_eq hW₁ hW₂]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, one_mul, zero_mul, add_zero,
    zero_add, sub_zero]
  exact ⟨mul_pos hα hr_pos, mul_pos hβ hr_pos⟩

/-- Strict positivity `\mathrm{Re}(L e_j, e_j) > 0` and `\mathrm{Im}(L e_j, e_j) > 0` on every
perpendicular `D_H`-orthonormal eigenvector `e_j` when `supportGraph W` is connected. -/
theorem re_and_im_cInner_coupledLaplacian_eigenvector_pos {n : ℕ}
    {α β η μ : ℝ} {W₁ W₂ : Matrix (Fin n) (Fin n) ℝ}
    (hW₁ : W₁.IsSymm) (hW₂ : W₂.IsSymm) (hW₁_nn : ∀ s j, 0 ≤ W₁ s j)
    (hW₂_nn : ∀ s j, 0 ≤ W₂ s j) (hα : 0 < α) (hβ : 0 < β) (hη : 0 < η) (hμ : 0 < μ)
    (hdeg : ∀ s : Fin n, coupledDegree (coupledWeightMatrix α β η μ W₁ W₂) s s ≠ 0)
    (hconn : (supportGraph (coupledWeightMatrix α β η μ W₁ W₂)).Connected)
    {e : Fin (n - 1) → EuclideanSpace ℂ (Fin n)} {lam : Fin (n - 1) → ℂ}
    (he : IsPerpBOrthonormalEigenbasis ((coupledRealMatrix η μ W₁ W₂).map Complex.ofReal)
      (coupledDegree ((coupledRealMatrix η μ W₁ W₂).map Complex.ofReal)) e lam)
    (j : Fin (n - 1)) :
    let W := coupledWeightMatrix α β η μ W₁ W₂
    0 < (cInner (Matrix.toEuclideanLin (coupledLaplacian W) (e j)) (e j)).re ∧
      0 < (cInner (Matrix.toEuclideanLin (coupledLaplacian W) (e j)) (e j)).im := by
  obtain ⟨hOrth, hPerp, _⟩ := (isPerpBOrthonormalEigenbasis_def _ _ e lam).mp he
  obtain ⟨hO1, _⟩ := (isBOrthonormal_def _ e).mp hOrth
  have he_ne : e j ≠ 0 := fun h0 ↦ by
    have h1 := hO1 j; rw [h0, bInner_zero_left] at h1; exact zero_ne_one h1
  have hperpD :
      bInner (coupledDegree (coupledWeightMatrix α β η μ W₁ W₂)) (e j) (oneVec (Fin n)) = 0 := by
    rw [bInner_def, coupledDegree_coupledWeightMatrix_eq_smul, toEuclideanLin_smul_matrix,
      cInner_smul_left, ← bInner_def, hPerp j, mul_zero]
  exact re_and_im_cInner_coupledLaplacian_pos_of_bInner_oneVec_eq_zero
    hW₁ hW₂ hW₁_nn hW₂_nn hα hβ hη hμ hdeg hconn he_ne hperpD

/-! ### Subsection 3.1.2: Multimodal Complexified Inputs, Induced Maps, and Alignment Minimizer -/

/-- Complexified multimodal input vector `x = u + i v` in `EuclideanSpace ℂ (Fin l)`, padding `v`
by zero on coordinates `s.val ≥ p`. -/
noncomputable def coupledInputVec {l p : ℕ}
    (u : EuclideanSpace ℝ (Fin l)) (v : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℂ (Fin l) :=
  WithLp.toLp 2 fun s : Fin l ↦
    (u s : ℂ) + Complex.I * if hs : s.val < p then (v ⟨s.val, hs⟩ : ℂ) else 0
/-- Definitional unfolding of `coupledInputVec`. -/
theorem coupledInputVec_def {l p : ℕ} (u : EuclideanSpace ℝ (Fin l))
    (v : EuclideanSpace ℝ (Fin p)) : coupledInputVec u v = WithLp.toLp 2 fun s : Fin l ↦
      (u s : ℂ) + Complex.I * if hs : s.val < p then (v ⟨s.val, hs⟩ : ℂ) else 0 := by rfl
/-- Coordinate evaluation of `coupledInputVec`. -/
@[simp, grind =] theorem coupledInputVec_apply {l p : ℕ} (u : EuclideanSpace ℝ (Fin l))
    (v : EuclideanSpace ℝ (Fin p)) (s : Fin l) : coupledInputVec u v s =
      (u s : ℂ) + Complex.I * if hs : s.val < p then (v ⟨s.val, hs⟩ : ℂ) else 0 := by rfl
/-- Real part of `coupledInputVec u v` recovers `u` at every coordinate `s : Fin l`. -/
theorem re_coupledInputVec_apply {l p : ℕ} (u : EuclideanSpace ℝ (Fin l))
    (v : EuclideanSpace ℝ (Fin p)) (s : Fin l) : (coupledInputVec u v s).re = u s := by
  rw [coupledInputVec_apply]; split_ifs <;> simp
/-- Imaginary part of `coupledInputVec u v` on the first `p ≤ l` coordinates recovers `v`. -/
theorem im_coupledInputVec_castLE {l p : ℕ} (hp : p ≤ l) (u : EuclideanSpace ℝ (Fin l))
    (v : EuclideanSpace ℝ (Fin p)) (k : Fin p) :
    (coupledInputVec u v (Fin.castLE hp k)).im = v k := by
  rw [coupledInputVec_apply]; simp [k.isLt]
/-- Imaginary part of `coupledInputVec u v` vanishes on padded coordinates `s.val ≥ p`. -/
theorem im_coupledInputVec_of_le {l p : ℕ} (u : EuclideanSpace ℝ (Fin l))
    (v : EuclideanSpace ℝ (Fin p)) {s : Fin l} (hs : p ≤ s.val) :
    (coupledInputVec u v s).im = 0 := by rw [coupledInputVec_apply]; simp [not_lt_of_ge hs]

/-- Coupled real component mapping `F_1 : \mathbb{R}^l \to \mathbb{R}^m` induced by a complex map
`F : \mathbb{C}^l \to \mathbb{C}^m` via `u \mapsto \mathrm{Re}\, F(u + i \cdot 0)`. -/
noncomputable def inducedRealMap {l m : ℕ}
    (F : EuclideanSpace ℂ (Fin l) → EuclideanSpace ℂ (Fin m))
    (u : EuclideanSpace ℝ (Fin l)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun q : Fin m ↦ (F (WithLp.toLp 2 fun s : Fin l ↦ (u s : ℂ)) q).re
/-- Definitional unfolding of `inducedRealMap`. -/
theorem inducedRealMap_def {l m : ℕ} (F : EuclideanSpace ℂ (Fin l) → EuclideanSpace ℂ (Fin m))
    (u : EuclideanSpace ℝ (Fin l)) : inducedRealMap F u =
      WithLp.toLp 2 fun q : Fin m ↦ (F (WithLp.toLp 2 fun s : Fin l ↦ (u s : ℂ)) q).re := by rfl
/-- Coordinate evaluation of `inducedRealMap`. -/
@[simp, grind =] theorem inducedRealMap_apply {l m : ℕ}
    (F : EuclideanSpace ℂ (Fin l) → EuclideanSpace ℂ (Fin m))
    (u : EuclideanSpace ℝ (Fin l)) (q : Fin m) :
    inducedRealMap F u q = (F (WithLp.toLp 2 fun s : Fin l ↦ (u s : ℂ)) q).re := by rfl
/-- `inducedRealMap F u` agrees with `\mathrm{Re}\, F(\mathrm{coupledInputVec}\, u\, 0)`. -/
theorem inducedRealMap_eq_re_coupledInputVec_zero {l m : ℕ} (p : ℕ)
    (F : EuclideanSpace ℂ (Fin l) → EuclideanSpace ℂ (Fin m))
    (u : EuclideanSpace ℝ (Fin l)) (q : Fin m) :
    inducedRealMap F u q = (F (coupledInputVec u (0 : EuclideanSpace ℝ (Fin p))) q).re := by
  have heq : coupledInputVec u (0 : EuclideanSpace ℝ (Fin p)) =
      WithLp.toLp 2 fun s : Fin l ↦ (u s : ℂ) := by ext s; simp [coupledInputVec_apply]
  rw [heq, inducedRealMap_apply]

/-- Coupled imaginary component mapping `F_2 : \mathbb{R}^p \to \mathbb{R}^m` induced by a complex
map `F : \mathbb{C}^l \to \mathbb{C}^m` via `v \mapsto \mathrm{Im}\, F(0 + i v)`. -/
noncomputable def inducedImagMap {l p m : ℕ}
    (F : EuclideanSpace ℂ (Fin l) → EuclideanSpace ℂ (Fin m))
    (v : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun q : Fin m ↦ (F (coupledInputVec (0 : EuclideanSpace ℝ (Fin l)) v) q).im
/-- Definitional unfolding of `inducedImagMap`. -/
theorem inducedImagMap_def {l p m : ℕ} (F : EuclideanSpace ℂ (Fin l) → EuclideanSpace ℂ (Fin m))
    (v : EuclideanSpace ℝ (Fin p)) : inducedImagMap F v =
      WithLp.toLp 2 fun q : Fin m ↦
        (F (coupledInputVec (0 : EuclideanSpace ℝ (Fin l)) v) q).im := by rfl
/-- Coordinate evaluation of `inducedImagMap`. -/
@[simp, grind =] theorem inducedImagMap_apply {l p m : ℕ}
    (F : EuclideanSpace ℂ (Fin l) → EuclideanSpace ℂ (Fin m))
    (v : EuclideanSpace ℝ (Fin p)) (q : Fin m) :
    inducedImagMap F v q = (F (coupledInputVec (0 : EuclideanSpace ℝ (Fin l)) v) q).im := by rfl

/-- Row-wise real latent embedding `j ↦ \mathrm{Re}(y_j^\cdot) ∈ ℝ^m`. -/
noncomputable def coupledRealEmbedding {n m : ℕ} (Y : Matrix (Fin n) (Fin m) ℂ) (j : Fin n) :
    EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun q : Fin m ↦ (Y j q).re
/-- Definitional unfolding of `coupledRealEmbedding`. -/
theorem coupledRealEmbedding_def {n m : ℕ} (Y : Matrix (Fin n) (Fin m) ℂ) (j : Fin n) :
    coupledRealEmbedding Y j = WithLp.toLp 2 fun q : Fin m ↦ (Y j q).re := by rfl
/-- Coordinate evaluation of `coupledRealEmbedding`. -/
@[simp, grind =] theorem coupledRealEmbedding_apply {n m : ℕ} (Y : Matrix (Fin n) (Fin m) ℂ)
    (j : Fin n) (q : Fin m) : coupledRealEmbedding Y j q = (Y j q).re := by rfl

/-- Row-wise imaginary latent embedding `j ↦ \mathrm{Im}(y_j^\cdot) ∈ ℝ^m`. -/
noncomputable def coupledImagEmbedding {n m : ℕ} (Y : Matrix (Fin n) (Fin m) ℂ) (j : Fin n) :
    EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun q : Fin m ↦ (Y j q).im
/-- Definitional unfolding of `coupledImagEmbedding`. -/
theorem coupledImagEmbedding_def {n m : ℕ} (Y : Matrix (Fin n) (Fin m) ℂ) (j : Fin n) :
    coupledImagEmbedding Y j = WithLp.toLp 2 fun q : Fin m ↦ (Y j q).im := by rfl
/-- Coordinate evaluation of `coupledImagEmbedding`. -/
@[simp, grind =] theorem coupledImagEmbedding_apply {n m : ℕ} (Y : Matrix (Fin n) (Fin m) ℂ)
    (j : Fin n) (q : Fin m) : coupledImagEmbedding Y j q = (Y j q).im := by rfl
/-- Reconstruction of the complex row embedding from its real and imaginary parts. -/
theorem rowVec_eq_coupledRealEmbedding_add_I_coupledImagEmbedding {n m : ℕ}
    (Y : Matrix (Fin n) (Fin m) ℂ) (j : Fin n) (q : Fin m) :
    rowVec Y j q =
      (coupledRealEmbedding Y j q : ℂ) + Complex.I * (coupledImagEmbedding Y j q : ℂ) := by
  simp only [rowVec_apply, coupledRealEmbedding_apply, coupledImagEmbedding_apply]
  exact (Complex.re_add_im (Y j q)).symm.trans (by ring)

/-- Phase-scaled zero-mean `D`-Stiefel feasible set
`\{X \in \mathbb{C}^{n \times m} \mid X^* D X = e^{i\theta} I_m \wedge X^* D \mathbf{1} = 0\}`. -/
def phaseStiefelZeroMeanSet {n m : ℕ} (D : Matrix (Fin n) (Fin n) ℂ) (θ : ℝ) :
    Set (Matrix (Fin n) (Fin m) ℂ) :=
  {X | Xᴴ * D * X = Complex.exp (Complex.I * θ) • (1 : Matrix (Fin m) (Fin m) ℂ) ∧
       (Xᴴ * D) *ᵥ 1 = 0}
/-- Definitional unfolding of `phaseStiefelZeroMeanSet`. -/
theorem phaseStiefelZeroMeanSet_def {n m : ℕ} (D : Matrix (Fin n) (Fin n) ℂ) (θ : ℝ) :
    phaseStiefelZeroMeanSet (m := m) D θ =
      {X | Xᴴ * D * X = Complex.exp (Complex.I * θ) • (1 : Matrix (Fin m) (Fin m) ℂ) ∧
           (Xᴴ * D) *ᵥ 1 = 0} := by rfl
/-- Membership characterization for `phaseStiefelZeroMeanSet`. -/
@[simp, grind =] theorem mem_phaseStiefelZeroMeanSet_iff {n m : ℕ} {D : Matrix (Fin n) (Fin n) ℂ}
    {θ : ℝ} {X : Matrix (Fin n) (Fin m) ℂ} : X ∈ phaseStiefelZeroMeanSet D θ ↔
      Xᴴ * D * X = Complex.exp (Complex.I * θ) • (1 : Matrix (Fin m) (Fin m) ℂ) ∧
        (Xᴴ * D) *ᵥ 1 = 0 := Iff.rfl

/-- Coupled pairwise alignment objective
`\left|\sum_{s,j=1}^n ‖x_s^\cdot - x_j^\cdot‖_{\mathbb{C}^m}^2 W_{sj}\right|`. -/
noncomputable def coupledPairwiseObjective {n m : ℕ} (W : Matrix (Fin n) (Fin n) ℂ)
    (X : Matrix (Fin n) (Fin m) ℂ) : ℝ :=
  ‖∑ s : Fin n, ∑ j : Fin n, ((‖rowVec X s - rowVec X j‖ ^ 2 : ℝ) : ℂ) * W s j‖
/-- Definitional unfolding of `coupledPairwiseObjective`. -/
theorem coupledPairwiseObjective_def {n m : ℕ} (W : Matrix (Fin n) (Fin n) ℂ)
    (X : Matrix (Fin n) (Fin m) ℂ) : coupledPairwiseObjective W X =
      ‖∑ s : Fin n, ∑ j : Fin n, ((‖rowVec X s - rowVec X j‖ ^ 2 : ℝ) : ℂ) * W s j‖ := by rfl
/-- Bridge expressing `coupledPairwiseObjective W X` as `2 * ‖\mathrm{tr}(X^* L X)‖`. -/
theorem coupledPairwiseObjective_eq_two_mul_norm_trace {n m : ℕ} {W : Matrix (Fin n) (Fin n) ℂ}
    (hW : W.IsSymm) (X : Matrix (Fin n) (Fin m) ℂ) :
    coupledPairwiseObjective W X = 2 * ‖(Xᴴ * coupledLaplacian W * X).trace‖ := by
  rw [coupledPairwiseObjective_def, trace_conjTranspose_mul_coupledLaplacian_mul hW X,
    norm_mul, show (‖(1 / 2 : ℂ)‖ : ℝ) = 1 / 2 by norm_num]; ring

private theorem cInner_coupledLaplacian_of_bEig {n : ℕ} {W B : Matrix (Fin n) (Fin n) ℂ}
    {v : EuclideanSpace ℂ (Fin n)} {μ : ℂ} (hBv : bInner B v v = 1)
    (heig : Matrix.toEuclideanLin (coupledLaplacian W) v = μ • Matrix.toEuclideanLin B v) :
    cInner (Matrix.toEuclideanLin (coupledLaplacian W) v) v = μ := by
  rw [heig, cInner_smul_left, ← bInner_def, hBv, mul_one]

/-- Predicate characterizing a sorted generalized-eigenpair `(lam, Y)` that minimizes
`coupledPairwiseObjective W` over `phaseStiefelZeroMeanSet (coupledDegree W) θ` and satisfies
strict quadratic-form positivity on connected support graphs. -/
def IsCoupledAlignmentMinimizer {n m : ℕ} (hm : m ≤ n - 1) (W : Matrix (Fin n) (Fin n) ℂ)
    (θ : ℝ) (lam : Fin (n - 1) → ℝ) (Y : Matrix (Fin n) (Fin m) ℂ) : Prop :=
  Monotone lam ∧ (∀ s : Fin (n - 1), 0 ≤ lam s) ∧
  ((supportGraph W).Connected → ∀ s : Fin (n - 1), 0 < lam s) ∧
  ((supportGraph W).Connected → ∀ j : Fin m,
    0 < (cInner (Matrix.toEuclideanLin (coupledLaplacian W) (colVec Y j)) (colVec Y j)).re ∧
      0 < (cInner (Matrix.toEuclideanLin (coupledLaplacian W) (colVec Y j)) (colVec Y j)).im) ∧
  (∀ j : Fin m, Matrix.toEuclideanLin (coupledLaplacian W) (colVec Y j) =
    (lam (Fin.castLE hm j) : ℂ) • Matrix.toEuclideanLin (coupledDegree W) (colVec Y j)) ∧
  Y ∈ Optimization.argminOn (phaseStiefelZeroMeanSet (coupledDegree W) θ)
    (coupledPairwiseObjective W) ∧
  IsLeast (coupledPairwiseObjective W '' phaseStiefelZeroMeanSet (m := m) (coupledDegree W) θ)
    (2 * ∑ j : Fin m, lam (Fin.castLE hm j)) ∧
  coupledPairwiseObjective W Y = 2 * ∑ j : Fin m, lam (Fin.castLE hm j)

/-- Definitional unfolding of `IsCoupledAlignmentMinimizer`. -/
theorem isCoupledAlignmentMinimizer_def {n m : ℕ} (hm : m ≤ n - 1) (W : Matrix (Fin n) (Fin n) ℂ)
    (θ : ℝ) (lam : Fin (n - 1) → ℝ) (Y : Matrix (Fin n) (Fin m) ℂ) :
    IsCoupledAlignmentMinimizer hm W θ lam Y ↔
      Monotone lam ∧ (∀ s : Fin (n - 1), 0 ≤ lam s) ∧
      ((supportGraph W).Connected → ∀ s : Fin (n - 1), 0 < lam s) ∧
      ((supportGraph W).Connected → ∀ j : Fin m,
        0 < (cInner (Matrix.toEuclideanLin (coupledLaplacian W) (colVec Y j)) (colVec Y j)).re ∧
          0 < (cInner (Matrix.toEuclideanLin (coupledLaplacian W) (colVec Y j)) (colVec Y j)).im) ∧
      (∀ j : Fin m, Matrix.toEuclideanLin (coupledLaplacian W) (colVec Y j) =
        (lam (Fin.castLE hm j) : ℂ) • Matrix.toEuclideanLin (coupledDegree W) (colVec Y j)) ∧
      Y ∈ Optimization.argminOn (phaseStiefelZeroMeanSet (coupledDegree W) θ)
        (coupledPairwiseObjective W) ∧
      IsLeast (coupledPairwiseObjective W '' phaseStiefelZeroMeanSet (m := m) (coupledDegree W) θ)
        (2 * ∑ j : Fin m, lam (Fin.castLE hm j)) ∧
      coupledPairwiseObjective W Y = 2 * ∑ j : Fin m, lam (Fin.castLE hm j) := Iff.rfl

/-- Characterization of `IsCoupledAlignmentMinimizer`. -/
@[simp] theorem isCoupledAlignmentMinimizer_iff {n m : ℕ} (hm : m ≤ n - 1)
    (W : Matrix (Fin n) (Fin n) ℂ) (θ : ℝ) (lam : Fin (n - 1) → ℝ)
    (Y : Matrix (Fin n) (Fin m) ℂ) :
    IsCoupledAlignmentMinimizer hm W θ lam Y ↔
      Monotone lam ∧ (∀ s : Fin (n - 1), 0 ≤ lam s) ∧
      ((supportGraph W).Connected → ∀ s : Fin (n - 1), 0 < lam s) ∧
      ((supportGraph W).Connected → ∀ j : Fin m,
        0 < (cInner (Matrix.toEuclideanLin (coupledLaplacian W) (colVec Y j)) (colVec Y j)).re ∧
          0 < (cInner (Matrix.toEuclideanLin (coupledLaplacian W) (colVec Y j)) (colVec Y j)).im) ∧
      (∀ j : Fin m, Matrix.toEuclideanLin (coupledLaplacian W) (colVec Y j) =
        (lam (Fin.castLE hm j) : ℂ) • Matrix.toEuclideanLin (coupledDegree W) (colVec Y j)) ∧
      Y ∈ Optimization.argminOn (phaseStiefelZeroMeanSet (coupledDegree W) θ)
        (coupledPairwiseObjective W) ∧
      IsLeast (coupledPairwiseObjective W '' phaseStiefelZeroMeanSet (m := m) (coupledDegree W) θ)
        (2 * ∑ j : Fin m, lam (Fin.castLE hm j)) ∧
      coupledPairwiseObjective W Y = 2 * ∑ j : Fin m, lam (Fin.castLE hm j) := Iff.rfl

/-- Predicate bundling `IsCoupledAlignmentMinimizer` with the complexified multimodal input and
real/imaginary latent embedding reconstruction identities. -/
def IsMultimodalCoupledAlignment {n m l p : ℕ} (hm : m ≤ n - 1) (hp : p ≤ l)
    (W : Matrix (Fin n) (Fin n) ℂ) (θ : ℝ)
    (u : Fin n → EuclideanSpace ℝ (Fin l)) (v : Fin n → EuclideanSpace ℝ (Fin p))
    (lam : Fin (n - 1) → ℝ) (Y : Matrix (Fin n) (Fin m) ℂ) : Prop :=
  IsCoupledAlignmentMinimizer hm W θ lam Y ∧
  (∀ (j : Fin n) (q : Fin m), rowVec Y j q =
    (coupledRealEmbedding Y j q : ℂ) + Complex.I * (coupledImagEmbedding Y j q : ℂ)) ∧
  (∀ (j : Fin n) (s : Fin l), (coupledInputVec (u j) (v j) s).re = u j s) ∧
  (∀ j k, (coupledInputVec (u j) (v j) (Fin.castLE hp k)).im = v j k)

/-- Definitional unfolding of `IsMultimodalCoupledAlignment`. -/
theorem isMultimodalCoupledAlignment_def {n m l p : ℕ} (hm : m ≤ n - 1) (hp : p ≤ l)
    (W : Matrix (Fin n) (Fin n) ℂ) (θ : ℝ)
    (u : Fin n → EuclideanSpace ℝ (Fin l)) (v : Fin n → EuclideanSpace ℝ (Fin p))
    (lam : Fin (n - 1) → ℝ) (Y : Matrix (Fin n) (Fin m) ℂ) :
    IsMultimodalCoupledAlignment hm hp W θ u v lam Y ↔
      IsCoupledAlignmentMinimizer hm W θ lam Y ∧
      (∀ (j : Fin n) (q : Fin m), rowVec Y j q =
        (coupledRealEmbedding Y j q : ℂ) + Complex.I * (coupledImagEmbedding Y j q : ℂ)) ∧
      (∀ (j : Fin n) (s : Fin l), (coupledInputVec (u j) (v j) s).re = u j s) ∧
      (∀ j k, (coupledInputVec (u j) (v j) (Fin.castLE hp k)).im = v j k) := Iff.rfl

/-- Characterization of `IsMultimodalCoupledAlignment`. -/
theorem isMultimodalCoupledAlignment_iff {n m l p : ℕ} (hm : m ≤ n - 1) (hp : p ≤ l)
    (W : Matrix (Fin n) (Fin n) ℂ) (θ : ℝ)
    (u : Fin n → EuclideanSpace ℝ (Fin l)) (v : Fin n → EuclideanSpace ℝ (Fin p))
    (lam : Fin (n - 1) → ℝ) (Y : Matrix (Fin n) (Fin m) ℂ) :
    IsMultimodalCoupledAlignment hm hp W θ u v lam Y ↔
      IsCoupledAlignmentMinimizer hm W θ lam Y ∧
      (∀ (j : Fin n) (q : Fin m), rowVec Y j q =
        (coupledRealEmbedding Y j q : ℂ) + Complex.I * (coupledImagEmbedding Y j q : ℂ)) ∧
      (∀ (j : Fin n) (s : Fin l), (coupledInputVec (u j) (v j) s).re = u j s) ∧
      (∀ j k, (coupledInputVec (u j) (v j) (Fin.castLE hp k)).im = v j k) := Iff.rfl

/-- Existence and generalized-eigenvector optimality for the coupled Laplacian dimensionality
reduction problem (valid for all positive weights `0 < α`, `0 < β`, `0 < η`, `0 < μ`, generalizing
the unit-simplex normalizations `α + β = 1` and `η + μ = 1`). -/
theorem exists_coupledLaplacian_alignment_minimizer {n m : ℕ} (hn : 1 ≤ n) (hm : m ≤ n - 1)
    {W₁ W₂ : Matrix (Fin n) (Fin n) ℝ} {α β η μ : ℝ}
    (hW₁ : W₁.IsSymm) (hW₂ : W₂.IsSymm) (hW₁_nn : ∀ s j, 0 ≤ W₁ s j)
    (hW₂_nn : ∀ s j, 0 ≤ W₂ s j) (hα : 0 < α) (hβ : 0 < β) (hη : 0 < η) (hμ : 0 < μ)
    (hdeg : ∀ s : Fin n, coupledDegree (coupledWeightMatrix α β η μ W₁ W₂) s s ≠ 0) :
    ∃ (lam : Fin (n - 1) → ℝ) (Y : Matrix (Fin n) (Fin m) ℂ),
      IsCoupledAlignmentMinimizer hm (coupledWeightMatrix α β η μ W₁ W₂)
        (Real.arctan (β / α)) lam Y := by
  set z : ℂ := (α : ℂ) + Complex.I * (β : ℂ)
  set Hc : Matrix (Fin n) (Fin n) ℂ := (coupledRealMatrix η μ W₁ W₂).map Complex.ofReal
  set D_H : Matrix (Fin n) (Fin n) ℂ := coupledDegree Hc
  set L_H : Matrix (Fin n) (Fin n) ℂ := coupledLaplacian Hc
  set W := coupledWeightMatrix α β η μ W₁ W₂
  set D := coupledDegree W; set L := coupledLaplacian W; set θ := Real.arctan (β / α)
  have hz_ne : z ≠ 0 := fun h0 ↦ hα.ne' (by simpa [z] using congrArg Complex.re h0)
  have hz_norm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
  have hz_polar : (‖z‖ : ℂ) * Complex.exp (Complex.I * θ) = z := by
    have harg : Complex.arg z = θ := by
      simpa [z, θ] using arg_mul_ofReal_eq_arctan (α := α) (β := β) hα one_pos
    rw [← harg, mul_comm Complex.I _, Complex.norm_mul_exp_arg_mul_I]
  obtain ⟨hHc_symm, hHc_re, hHc_im⟩ :=
    coupledRealMatrix_map_props hη.le hμ.le hW₁ hW₂ hW₁_nn hW₂_nn
  have hLH_herm : L_H.IsHermitian := by
    dsimp only [L_H]
    rw [Matrix.IsHermitian, conjTranspose_coupledLaplacian_eq_conjMatrix hHc_symm]
    ext s j; by_cases hsj : s = j <;> simp [coupledLaplacian_def, coupledDegree_def, Hc, hsj]
  have hD_eq : D = z • D_H := coupledDegree_coupledWeightMatrix_eq_smul α β η μ W₁ W₂
  have hL_eq : L = z • L_H := by
    ext s j; dsimp only [L, L_H]
    simp only [coupledLaplacian_def, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    rw [show coupledDegree W s j = (z • D_H) s j from congrFun (congrFun hD_eq s) j,
      Matrix.smul_apply, smul_eq_mul, show W s j = z * Hc s j from rfl]
    dsimp only [D_H]; ring
  have hDH_pos : D_H.PosDef := posDef_coupledDegree_coupledRealMatrix hη hμ hW₁_nn hW₂_nn hdeg
  have hBNorm : IsBNormal D_H (D_H⁻¹ * L_H) := by
    rw [isBNormal_inv_mul_iff hDH_pos.isHermitian hDH_pos.isUnit, hLH_herm.eq]
  obtain ⟨e₀, lam₀, he₀⟩ := exists_perp_bOrthonormalEigenbasis hn hHc_symm
    ((hasCompleteBOrthonormalEigenbasis_iff L_H hDH_pos.isUnit).mpr ⟨hDH_pos, hBNorm⟩)
  obtain ⟨hOrth₀, hPerp₀, heig₀⟩ := (isPerpBOrthonormalEigenbasis_def Hc D_H e₀ lam₀).mp he₀
  obtain ⟨hO1₀, _⟩ := (isBOrthonormal_def D_H e₀).mp hOrth₀
  obtain ⟨β₀, γ₀, hsort₀⟩ := exists_isSortedReImEnumeration lam₀
  obtain ⟨⟨σ, hβ₀⟩, _, hβ_mono, _⟩ := (isSortedReImEnumeration_def lam₀ β₀ γ₀).mp hsort₀
  have hlam₀_real : ∀ s : Fin (n - 1), (lam₀ s).im = 0 := fun s ↦ by
    have hval := cInner_coupledLaplacian_of_bEig (hO1₀ s) (heig₀ s)
    have h0 := bInner_conj_symm_of_isHermitian hLH_herm (e₀ s) (e₀ s)
    rw [bInner_def, hval] at h0; exact Complex.conj_eq_iff_im.mp h0
  let lam : Fin (n - 1) → ℝ := fun s ↦ (β₀ s).re
  let e : Fin (n - 1) → EuclideanSpace ℂ (Fin n) := fun s ↦ e₀ (σ s)
  have hOrth : IsBOrthonormal D_H e := hOrth₀.comp σ σ.injective
  obtain ⟨hO1, hO2⟩ := (isBOrthonormal_def D_H e).mp hOrth
  have hPerp : ∀ s : Fin (n - 1), bInner D_H (e s) (oneVec (Fin n)) = 0 := fun s ↦ hPerp₀ (σ s)
  have heig : ∀ s : Fin (n - 1),
      Matrix.toEuclideanLin L_H (e s) = (lam s : ℂ) • Matrix.toEuclideanLin D_H (e s) :=
    fun s ↦ by
      have hreal : (lam₀ (σ s) : ℂ) = (lam s : ℂ) :=
        Complex.ext (by simp [lam, hβ₀]) (by simpa [lam] using hlam₀_real (σ s))
      simpa [e, hreal] using heig₀ (σ s)
  have he : IsPerpBOrthonormalEigenbasis Hc D_H e (fun s ↦ (lam s : ℂ)) :=
    (isPerpBOrthonormalEigenbasis_def Hc D_H e _).mpr ⟨hOrth, hPerp, heig⟩
  have hlam_nn : ∀ s : Fin (n - 1), 0 ≤ lam s := fun s ↦ by
    have hval := cInner_coupledLaplacian_of_bEig (hO1 s) (heig s)
    have hre := re_cInner_coupledLaplacian_nonneg hHc_symm hHc_re (e s)
    rwa [hval, Complex.ofReal_re] at hre
  have hlam_conn : (supportGraph W).Connected → ∀ s : Fin (n - 1), 0 < lam s := fun hconn s ↦ by
    have hconnH :=
      supportGraph_coupledRealMatrix_connected hW₁ hW₂ hη.le hμ.le hW₁_nn hW₂_nn hconn
    have hne := perpEigenvalues_ne_zero_of_connected hDH_pos hHc_symm hHc_re hHc_im hconnH he s
    exact lt_of_le_of_ne (hlam_nn s) (Ne.symm fun hs0 ↦ hne (by simp [hs0]))
  have hsort_lam : IsSortedReImEnumeration (fun s ↦ (lam s : ℂ))
      (fun s ↦ (lam s : ℂ)) (fun s ↦ (lam s : ℂ)) :=
    (isSortedReImEnumeration_def _ _ _).mpr
      ⟨⟨Equiv.refl _, rfl⟩, ⟨Equiv.refl _, rfl⟩, hβ_mono, fun _ _ _ ↦ by simp⟩
  have hL2 := isLeast_norm_sum_cInner_bStiefelZeroMeanSet hm hDH_pos hHc_symm hHc_re hHc_im he
    hsort_lam ⟨⟨Equiv.refl _, fun _ ↦ rfl⟩, ⟨Equiv.refl _, fun _ ↦ rfl⟩⟩
  have hnorm_sum : ‖∑ j : Fin m, (lam (Fin.castLE hm j) : ℂ)‖ =
      ∑ j : Fin m, lam (Fin.castLE hm j) := by
    rw [← Complex.ofReal_sum,
      Complex.norm_of_nonneg (Finset.sum_nonneg fun j _ ↦ hlam_nn (Fin.castLE hm j))]
  rw [hnorm_sum] at hL2
  let s₀ : ℂ := ((Real.sqrt ‖z‖ : ℝ) : ℂ)
  have hs₀_ne : s₀ ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hz_norm_pos).ne'
  have hs₀_star : star s₀ = s₀ := by simp [s₀]
  have hs₀_sq : s₀ * s₀ = (‖z‖ : ℂ) := by
    simp only [s₀, ← Complex.ofReal_mul, Real.mul_self_sqrt hz_norm_pos.le]
  have hX_mem : ∀ X : Matrix (Fin n) (Fin m) ℂ,
      X ∈ phaseStiefelZeroMeanSet D θ ↔ s₀ • X ∈ bStiefelZeroMeanSet D_H := by
    intro X; rw [mem_phaseStiefelZeroMeanSet_iff, mem_bStiefelZeroMeanSet_iff]
    have hmul_eq : (s₀ • X)ᴴ * D_H * (s₀ • X) = (‖z‖ : ℂ) • (Xᴴ * D_H * X) := by
      rw [Matrix.conjTranspose_smul, hs₀_star, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
        smul_smul, hs₀_sq]
    have hD_scale : Xᴴ * D * X = Complex.exp (Complex.I * θ) • ((‖z‖ : ℂ) • (Xᴴ * D_H * X)) := by
      rw [hD_eq, Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_comm, hz_polar]
    have hvec_eq : ((s₀ • X)ᴴ * D_H) *ᵥ 1 = (s₀ * z⁻¹) • ((Xᴴ * D) *ᵥ 1) := by
      rw [hD_eq, Matrix.conjTranspose_smul, hs₀_star, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_mulVec, Matrix.smul_mulVec, smul_smul, mul_assoc, inv_mul_cancel₀ hz_ne,
        mul_one]
    refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
    · rw [hD_scale] at h1; have h1' := congrArg (Complex.exp (-(Complex.I * θ)) • ·) h1
      simp only [smul_smul, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero,
        one_mul, one_smul] at h1'
      exact ⟨hmul_eq.trans h1', by rw [hvec_eq, h2, smul_zero]⟩
    · rw [hmul_eq] at h1; have hinv := congrArg ((s₀ * z⁻¹)⁻¹ • ·) hvec_eq
      rw [h2, smul_zero, smul_smul,
        inv_mul_cancel₀ (mul_ne_zero hs₀_ne (inv_ne_zero hz_ne)), one_smul] at hinv
      exact ⟨by rw [hD_scale, h1], hinv.symm⟩
  have hObj_eq : ∀ X : Matrix (Fin n) (Fin m) ℂ, coupledPairwiseObjective W X =
      2 * ‖∑ j : Fin m, cInner (Matrix.toEuclideanLin L_H (colVec (s₀ • X) j))
        (colVec (s₀ • X) j)‖ := fun X ↦ by
    rw [coupledPairwiseObjective_eq_two_mul_norm_trace (isSymm_coupledWeightMatrix hW₁ hW₂) X]
    change 2 * ‖(Xᴴ * L * X).trace‖ = _
    rw [hL_eq, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, norm_mul,
      ← trace_conjTranspose_mul_eq_sum_cInner]
    have htr : ((s₀ • X)ᴴ * L_H * (s₀ • X)).trace = (‖z‖ : ℂ) * (Xᴴ * L_H * X).trace := by
      rw [Matrix.conjTranspose_smul, hs₀_star, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
        smul_smul, hs₀_sq, Matrix.trace_smul, smul_eq_mul]
    rw [htr, norm_mul, Complex.norm_of_nonneg hz_norm_pos.le]
  let Y₀ : Matrix (Fin n) (Fin m) ℂ := Matrix.of fun s (j : Fin m) ↦ e (Fin.castLE hm j) s
  let Y : Matrix (Fin n) (Fin m) ℂ := s₀⁻¹ • Y₀
  have hs₀Y : s₀ • Y = Y₀ := by rw [smul_smul, mul_inv_cancel₀ hs₀_ne, one_smul]
  have hY₀_col : ∀ j : Fin m, colVec Y₀ j = e (Fin.castLE hm j) :=
    fun j ↦ by ext s; simp [Y₀, colVec_apply]
  have hY₀_mem : Y₀ ∈ bStiefelZeroMeanSet D_H := by
    rw [mem_bStiefelZeroMeanSet_iff, conjTranspose_mul_mul_eq_one_iff_isBOrthonormal,
      isBOrthonormal_iff_ite, conjTranspose_mul_mulVec_one_eq_zero_iff]
    refine ⟨fun j k ↦ ?_, fun j ↦ ?_⟩
    · rw [hY₀_col j, hY₀_col k]; by_cases hjk : j = k
      · subst hjk; simp [hO1 _]
      · simp [hjk, hO2 ((Fin.castLE_injective hm).ne hjk)]
    · rw [hY₀_col j, bInner_oneVec_eq_zero_iff hDH_pos.isHermitian]; exact hPerp _
  have hY_obj : coupledPairwiseObjective W Y = 2 * ∑ j : Fin m, lam (Fin.castLE hm j) := by
    rw [hObj_eq Y, hs₀Y]; congr 1
    have hval : ∑ j : Fin m, cInner (Matrix.toEuclideanLin L_H (colVec Y₀ j)) (colVec Y₀ j) =
        ∑ j : Fin m, (lam (Fin.castLE hm j) : ℂ) := Finset.sum_congr rfl fun j _ ↦ by
      rw [hY₀_col j]; exact cInner_coupledLaplacian_of_bEig (hO1 _) (heig _)
    rw [hval, hnorm_sum]
  have hIsLeast : IsLeast (coupledPairwiseObjective W '' phaseStiefelZeroMeanSet (m := m) D θ)
      (2 * ∑ j : Fin m, lam (Fin.castLE hm j)) := by
    refine ⟨⟨Y, (hX_mem Y).mpr (hs₀Y ▸ hY₀_mem), hY_obj⟩, ?_⟩
    rintro _ ⟨X, hX, rfl⟩; rw [hObj_eq X]
    exact mul_le_mul_of_nonneg_left (hL2.2 ⟨s₀ • X, (hX_mem X).mp hX, rfl⟩) (by norm_num)
  have hY_eig : ∀ j : Fin m, Matrix.toEuclideanLin L (colVec Y j) =
      (lam (Fin.castLE hm j) : ℂ) • Matrix.toEuclideanLin D (colVec Y j) := fun j ↦ by
    have hcol : colVec Y j = s₀⁻¹ • colVec Y₀ j := by ext s; simp [Y, colVec_apply]
    rw [hcol, map_smul, map_smul, hL_eq, hD_eq, toEuclideanLin_smul_matrix,
      toEuclideanLin_smul_matrix, hY₀_col j, heig (Fin.castLE hm j), smul_smul, smul_smul,
      smul_smul, smul_smul]; congr 1; ring
  have hY_re_im : (supportGraph W).Connected → ∀ j : Fin m,
      0 < (cInner (Matrix.toEuclideanLin L (colVec Y j)) (colVec Y j)).re ∧
        0 < (cInner (Matrix.toEuclideanLin L (colVec Y j)) (colVec Y j)).im := fun hconn j ↦ by
    have hcol : colVec Y j = s₀⁻¹ • e (Fin.castLE hm j) := by ext s; simp [Y, Y₀, colVec_apply]
    have he_ne : e (Fin.castLE hm j) ≠ 0 := fun h0 ↦
      zero_ne_one (by have h1 := hO1 (Fin.castLE hm j); rwa [h0, bInner_zero_left] at h1)
    have hcol_ne : colVec Y j ≠ 0 := hcol ▸ smul_ne_zero (inv_ne_zero hs₀_ne) he_ne
    have hcol_perp : bInner D (colVec Y j) (oneVec (Fin n)) = 0 := by
      rw [hcol, bInner_def, hD_eq, toEuclideanLin_smul_matrix, map_smul, cInner_smul_left,
        cInner_smul_left, ← bInner_def, hPerp (Fin.castLE hm j), mul_zero, mul_zero]
    exact re_and_im_cInner_coupledLaplacian_pos_of_bInner_oneVec_eq_zero
      hW₁ hW₂ hW₁_nn hW₂_nn hα hβ hη hμ hdeg hconn hcol_ne hcol_perp
  exact ⟨lam, Y, hβ_mono, hlam_nn, hlam_conn, hY_re_im, hY_eig,
    (mem_argminOn_iff_eq_of_isLeast hIsLeast Y).mpr ⟨(hX_mem Y).mpr (hs₀Y ▸ hY₀_mem), hY_obj⟩,
    hIsLeast, hY_obj⟩

/-- End-to-end multimodal heat-kernel alignment theorem connecting datasets `u`, `v` (`p ≤ l`) and
graphs `G₁`, `G₂` directly to `coupledInputVec`, `Y`, and
`coupledRealEmbedding`/`coupledImagEmbedding`. -/
theorem coupledHeatKernel_alignment_minimizer {n m l p : ℕ} (hn : 1 ≤ n) (hm : m ≤ n - 1)
    (hp : p ≤ l) (G₁ G₂ : SimpleGraph (Fin n)) (t₁ t₂ : ℝ)
    (u : Fin n → EuclideanSpace ℝ (Fin l)) (v : Fin n → EuclideanSpace ℝ (Fin p))
    {α β η μ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hη : 0 < η) (hμ : 0 < μ)
    (hadj : ∀ s : Fin n, (∃ j : Fin n, G₁.Adj s j) ∨ (∃ j : Fin n, G₂.Adj s j)) :
    let W₁ := heatWeightMatrix G₁ t₁ u; let W₂ := heatWeightMatrix G₂ t₂ v
    let W := coupledWeightMatrix α β η μ W₁ W₂
    ∃ (lam : Fin (n - 1) → ℝ) (Y : Matrix (Fin n) (Fin m) ℂ),
      IsMultimodalCoupledAlignment hm hp W (Real.arctan (β / α)) u v lam Y := by
  dsimp only
  have hdeg : ∀ s : Fin n, coupledDegree (coupledWeightMatrix α β η μ
      (heatWeightMatrix G₁ t₁ u) (heatWeightMatrix G₂ t₂ v)) s s ≠ 0 := by
    intro s h0; have hre := congrArg Complex.re h0
    rw [coupledDegree_apply_same, Complex.re_sum, Complex.zero_re] at hre
    have hre_eq : ∀ k : Fin n, (coupledWeightMatrix α β η μ
        (heatWeightMatrix G₁ t₁ u) (heatWeightMatrix G₂ t₂ v) k s).re =
        α * coupledRealMatrix η μ (heatWeightMatrix G₁ t₁ u) (heatWeightMatrix G₂ t₂ v) k s :=
      fun k ↦ by simp [coupledWeightMatrix_apply]
    have hnn : ∀ k : Fin n, 0 ≤ (coupledWeightMatrix α β η μ
        (heatWeightMatrix G₁ t₁ u) (heatWeightMatrix G₂ t₂ v) k s).re := fun k ↦ by
      rw [hre_eq k]; exact mul_nonneg hα.le (coupledRealMatrix_nonneg hη.le hμ.le
        (heatWeightMatrix_nonneg G₁ t₁ u) (heatWeightMatrix_nonneg G₂ t₂ v) k s)
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hnn k).mp hre
    rcases hadj s with ⟨j, hj⟩ | ⟨j, hj⟩
    · exact (mul_pos hα (add_pos_of_pos_of_nonneg
        (mul_pos hη (heatWeightMatrix_pos_of_adj t₁ u hj.symm))
        (mul_nonneg hμ.le (heatWeightMatrix_nonneg G₂ t₂ v j s)))).ne'
        (by simpa [hre_eq j, coupledRealMatrix_apply] using hzero j (Finset.mem_univ j))
    · exact (mul_pos hα (add_pos_of_nonneg_of_pos
        (mul_nonneg hη.le (heatWeightMatrix_nonneg G₁ t₁ u j s))
        (mul_pos hμ (heatWeightMatrix_pos_of_adj t₂ v hj.symm)))).ne'
        (by simpa [hre_eq j, coupledRealMatrix_apply] using hzero j (Finset.mem_univ j))
  obtain ⟨lam, Y, hmin⟩ := exists_coupledLaplacian_alignment_minimizer
    hn hm (isSymm_heatWeightMatrix G₁ t₁ u) (isSymm_heatWeightMatrix G₂ t₂ v)
    (heatWeightMatrix_nonneg G₁ t₁ u) (heatWeightMatrix_nonneg G₂ t₂ v) hα hβ hη hμ hdeg
  exact ⟨lam, Y, hmin,
    fun j q ↦ rowVec_eq_coupledRealEmbedding_add_I_coupledImagEmbedding Y j q,
    fun j s ↦ re_coupledInputVec_apply (u j) (v j) s,
    fun j k ↦ im_coupledInputVec_castLE hp (u j) (v j) k⟩

/-- Concrete three-point, two-modality (`n = 3`, `m = 2`, `l = 3`, `p = 2`) non-Hermitian
witness satisfying all hypotheses of the coupled alignment theorem. -/
theorem finThree_coupledAlignment_witness :
    let G₁ : SimpleGraph (Fin 3) := ⊤; let G₂ : SimpleGraph (Fin 3) := ⊤
    let u : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun k ↦ EuclideanSpace.single k (1 : ℝ)
    let v : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![0, 0]]
    let W := coupledWeightMatrix (1 / 3) (2 / 3) (1 / 2) (1 / 2)
      (heatWeightMatrix G₁ 1 u) (heatWeightMatrix G₂ 1 v)
    let D := coupledDegree W; let L := coupledLaplacian W
    let θ := Real.arctan ((2 / 3) / (1 / 3))
    (supportGraph W).Connected ∧ ¬ L.IsHermitian ∧
    ∃ (lam : Fin 2 → ℝ) (Y : Matrix (Fin 3) (Fin 2) ℂ), Monotone lam ∧ (∀ s : Fin 2, 0 < lam s) ∧
      (∀ j : Fin 2, Matrix.toEuclideanLin L (colVec Y j) =
        (lam j : ℂ) • Matrix.toEuclideanLin D (colVec Y j)) ∧
      Y ∈ Optimization.argminOn (phaseStiefelZeroMeanSet D θ) (coupledPairwiseObjective W) ∧
      IsLeast (coupledPairwiseObjective W '' phaseStiefelZeroMeanSet (m := 2) D θ)
        (2 * ∑ j : Fin 2, lam j) ∧ 0 < coupledPairwiseObjective W Y := by
  dsimp only
  let G : SimpleGraph (Fin 3) := ⊤
  let u : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun k ↦ EuclideanSpace.single k (1 : ℝ)
  let v : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![0, 0]]
  let W₁ := heatWeightMatrix G 1 u; let W₂ := heatWeightMatrix G 1 v
  let W := coupledWeightMatrix (1 / 3) (2 / 3) (1 / 2) (1 / 2) W₁ W₂
  have hW_symm := isSymm_coupledWeightMatrix (α := 1 / 3) (β := 2 / 3) (η := 1 / 2) (μ := 1 / 2)
    (isSymm_heatWeightMatrix G 1 u) (isSymm_heatWeightMatrix G 1 v)
  have hW_pos_re : ∀ {s j : Fin 3}, s ≠ j → 0 < (W s j).re := fun {s j} hsj ↦ by
    have h₁ : 0 < W₁ s j := heatWeightMatrix_pos_of_adj 1 u (show G.Adj s j from hsj)
    have h₂ : 0 ≤ W₂ s j := heatWeightMatrix_nonneg G 1 v s j
    simp only [W, coupledWeightMatrix_apply, coupledRealMatrix_apply, Complex.mul_re,
      Complex.add_re, Complex.ofReal_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]; nlinarith
  have hW_pos_im : ∀ {s j : Fin 3}, s ≠ j → 0 < (W s j).im := fun {s j} hsj ↦ by
    have h₁ : 0 < W₁ s j := heatWeightMatrix_pos_of_adj 1 u (show G.Adj s j from hsj)
    have h₂ : 0 ≤ W₂ s j := heatWeightMatrix_nonneg G 1 v s j
    simp only [W, coupledWeightMatrix_apply, coupledRealMatrix_apply, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im]; nlinarith
  have hGconn : G.Connected :=
    ⟨fun a b ↦ if hab : a = b then hab ▸ .rfl else SimpleGraph.Adj.reachable hab⟩
  have hconn : (supportGraph W).Connected := hGconn.mono fun s j hsj ↦ by
    rw [supportGraph_adj_of_isSymm hW_symm]
    exact ⟨hsj, fun h0 ↦ (hW_pos_re hsj).ne' (by rw [show W s j = 0 from h0, Complex.zero_re])⟩
  have hnotHerm : ¬ (coupledLaplacian W).IsHermitian := fun hH ↦ by
    have h01 := congrFun (congrFun hH 0) 1; have hne : (0 : Fin 3) ≠ 1 := by decide
    rw [Matrix.conjTranspose_apply, coupledLaplacian_apply_ne _ hne,
      coupledLaplacian_apply_ne _ hne.symm] at h01
    have him := congrArg Complex.im h01
    rw [Complex.star_def, Complex.conj_im, Complex.neg_im, Complex.neg_im] at him
    have hsym := congrArg Complex.im (hW_symm.apply 1 0)
    change (W 0 1).im = (W 1 0).im at hsym; linarith [hW_pos_im hne]
  have hadj : ∀ s : Fin 3, (∃ j : Fin 3, G.Adj s j) ∨ (∃ j : Fin 3, G.Adj s j) := fun s ↦ by
    fin_cases s <;> [exact Or.inl ⟨1, by decide⟩; exact Or.inl ⟨0, by decide⟩;
      exact Or.inl ⟨0, by decide⟩]
  obtain ⟨lam, Y, ⟨hmono, _, hpos, _, heig, harg, hleast, hobj⟩, _, _, _⟩ :=
    coupledHeatKernel_alignment_minimizer (n := 3) (m := 2) (l := 3) (p := 2)
      (by decide) (by decide) (by decide) G G 1 1 u v
      (α := 1 / 3) (β := 2 / 3) (by norm_num) (by norm_num)
      (η := 1 / 2) (μ := 1 / 2) (by norm_num) (by norm_num) hadj
  have hobj_pos : 0 < coupledPairwiseObjective W Y := by
    rw [hobj]
    exact mul_pos (by norm_num) (Finset.sum_pos (fun j _ ↦ hpos hconn j) Finset.univ_nonempty)
  exact ⟨hconn, hnotHerm, lam, Y, hmono, hpos hconn, fun j ↦ by simpa using heig j,
    harg, by simpa using hleast, hobj_pos⟩

/-- Multimodal coupled Laplacian alignment minimizer specialized to `\varepsilon`-neighborhood
proximity graphs `epsNeighborhoodGraph ε₁ u` and `epsNeighborhoodGraph ε₂ v`. -/
theorem coupledHeatKernel_epsNeighborhood_alignment_minimizer {n m l p : ℕ} (hn : 1 ≤ n)
    (hm : m ≤ n - 1) (hp : p ≤ l) (ε₁ ε₂ t₁ t₂ : ℝ)
    (u : Fin n → EuclideanSpace ℝ (Fin l)) (v : Fin n → EuclideanSpace ℝ (Fin p))
    {α β η μ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hη : 0 < η) (hμ : 0 < μ)
    (hadj : ∀ s : Fin n,
      (∃ j : Fin n, s ≠ j ∧ ‖u s - u j‖ < ε₁) ∨ (∃ j : Fin n, s ≠ j ∧ ‖v s - v j‖ < ε₂)) :
    let W₁ := heatWeightMatrix (epsNeighborhoodGraph ε₁ u) t₁ u
    let W₂ := heatWeightMatrix (epsNeighborhoodGraph ε₂ v) t₂ v
    let W := coupledWeightMatrix α β η μ W₁ W₂
    ∃ (lam : Fin (n - 1) → ℝ) (Y : Matrix (Fin n) (Fin m) ℂ),
      IsMultimodalCoupledAlignment hm hp W (Real.arctan (β / α)) u v lam Y :=
  coupledHeatKernel_alignment_minimizer hn hm hp (epsNeighborhoodGraph ε₁ u)
    (epsNeighborhoodGraph ε₂ v) t₁ t₂ u v hα hβ hη hμ fun s ↦
    (hadj s).elim
      (fun ⟨j, hj⟩ ↦ Or.inl ⟨j, (epsNeighborhoodGraph_adj ε₁ u s j).mpr hj⟩)
      (fun ⟨j, hj⟩ ↦ Or.inr ⟨j, (epsNeighborhoodGraph_adj ε₂ v s j).mpr hj⟩)

private theorem exists_knnSymmetricGraph_adj {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    (hn₂ : 2 ≤ n) {k : ℕ} (hk : 1 ≤ k) (x : Fin n → E) (s : Fin n) :
    ∃ j : Fin n, (knnSymmetricGraph k x).Adj s j := by
  classical
  have hne : (Finset.univ.erase s).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ,
      Fintype.card_fin]
    omega
  obtain ⟨j₀, hj₀, hmin⟩ := Finset.exists_min_image (Finset.univ.erase s) (fun j ↦ ‖x j - x s‖) hne
  have hsj₀ : s ≠ j₀ := (Finset.ne_of_mem_erase hj₀).symm
  refine ⟨j₀, (knnSymmetricGraph_adj_filter k x s j₀).mpr ⟨hsj₀, Or.inr ?_⟩⟩
  have hemp : (Finset.univ.filter fun r ↦ r ≠ s ∧ ‖x r - x s‖ < ‖x j₀ - x s‖) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro r _ hr
    exact not_lt_of_ge (hmin r (Finset.mem_erase.mpr ⟨hr.1, Finset.mem_univ r⟩)) hr.2
  rw [hemp, Finset.card_empty]
  omega

/-- Multimodal coupled Laplacian alignment minimizer specialized to symmetric `k`-nearest-neighbor
proximity graphs `knnSymmetricGraph k₁ u` and `knnSymmetricGraph k₂ v` on `n ≥ 2` points with
`k₁ ≥ 1` or `k₂ ≥ 1`. -/
theorem coupledHeatKernel_knnSymmetric_alignment_minimizer {n m l p : ℕ} (hn₂ : 2 ≤ n)
    (hm : m ≤ n - 1) (hp : p ≤ l) (k₁ k₂ : ℕ) (hk : 1 ≤ k₁ ∨ 1 ≤ k₂) (t₁ t₂ : ℝ)
    (u : Fin n → EuclideanSpace ℝ (Fin l)) (v : Fin n → EuclideanSpace ℝ (Fin p))
    {α β η μ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hη : 0 < η) (hμ : 0 < μ) :
    let W₁ := heatWeightMatrix (knnSymmetricGraph k₁ u) t₁ u
    let W₂ := heatWeightMatrix (knnSymmetricGraph k₂ v) t₂ v
    let W := coupledWeightMatrix α β η μ W₁ W₂
    ∃ (lam : Fin (n - 1) → ℝ) (Y : Matrix (Fin n) (Fin m) ℂ),
      IsMultimodalCoupledAlignment hm hp W (Real.arctan (β / α)) u v lam Y :=
  coupledHeatKernel_alignment_minimizer (by omega) hm hp (knnSymmetricGraph k₁ u)
    (knnSymmetricGraph k₂ v) t₁ t₂ u v hα hβ hη hμ fun s ↦
      hk.elim (fun h1 ↦ Or.inl (exists_knnSymmetricGraph_adj hn₂ h1 u s))
        (fun h2 ↦ Or.inr (exists_knnSymmetricGraph_adj hn₂ h2 v s))

end Papers.arxiv_2510_26631
