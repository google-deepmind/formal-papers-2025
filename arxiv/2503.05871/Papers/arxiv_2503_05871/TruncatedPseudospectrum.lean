module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Carballo, Christiana Pantelidou,
   Benjamin Withers, "Non-modal effects in black hole perturbation theory: Transient
   Superradiance", arXiv:2503.05871 (v2), https://arxiv.org/abs/2503.05871v2, DOI:
   https://doi.org/10.1007/JHEP08(2025)179. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Cholesky
public import PaperLib.Analysis.Matrix.TransientGrowth.Pseudospectrum
public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Truncated-Hamiltonian Subspace, Optimal Energy Growth, and Pseudospectrum

This module formalizes the finite-dimensional QNM subspace construction of Section 3.4, the
truncated-Hamiltonian pseudospectrum and Kreiss Matrix Theorem bound of Section 3.5, and the
resolvent-norm equality of Appendix C.

## Main declarations

- `Papers.arxiv_2503_05871.QNMSubspace`: an $M$-dimensional complex inner product space $W$
  (carrying the energy inner product) spanned by $M$ linearly independent normalized QNMs
  $\tilde{\xi}_1, \dots, \tilde{\xi}_M$ with eigenfrequencies $\omega_1, \dots, \omega_M$.
- `Papers.arxiv_2503_05871.QNMSubspace.orthonormalBasis`: the Gram–Schmidt orthonormal basis
  $\{\zeta_1, \dots, \zeta_M\}$ constructed in Step 4 of Section 3.4.
- `Papers.arxiv_2503_05871.QNMSubspace.changeOfBasisMatrix`: the upper-triangular matrix
  $U_W$ with entries $(U_W)_{ij} = \langle \zeta_i, \tilde{\xi}_j \rangle$,
  with proof of upper triangularity (`changeOfBasisMatrix_eq_zero_of_lt`) and invertibility
  (`isUnit_changeOfBasisMatrix`).
- `Papers.arxiv_2503_05871.QNMSubspace.qnmGramMatrix`,
  `Papers.arxiv_2503_05871.QNMSubspace.posSemidef_qnmGramMatrix`,
  `Papers.arxiv_2503_05871.QNMSubspace.inner_sum_tildeMode_eq_qnmGramMatrix`,
  `Papers.arxiv_2503_05871.norm_choleskyLower_apply_sq`,
  `Papers.arxiv_2503_05871.inner_choleskyLower_eq_inner_gram`: QNM Gram matrix factorization
  $G_W = U_W^* U_W$ and discretized quadrature Cholesky norm/polarization identities via
  `Matrix.PosSemidef.choleskyLower`.
- `Papers.arxiv_2503_05871.QNMSubspace.truncatedHamiltonianMatrix`: the matrix
  $H_W = U_W D_W U_W^{-1}$ (`\label{sec:optimal}`, Step 5), with exact spectrum equality
  `spectrum_truncatedHamiltonianMatrix`.
- `Papers.arxiv_2503_05871.QNMSubspace.energyGrowthCurve`: the optimal energy growth curve
  $G_W(\tau) = \|e^{-i H_W \tau}\|_2^2$, Rayleigh-quotient bound
  (`norm_truncatedPropagator_sq_le_energyGrowthCurve`), Step 6 SVD optimal perturbation
  (`exists_optimalPerturbation`, `energyGrowthCurve_eq_sSup_unit`,
  `energyGrowthCurve_eq_sSup_ratio`), and growth factor `growthFactor`.
- `Papers.arxiv_2503_05871.QNMSubspace.resolvent_opNorm_eq`: Appendix C proof that
  $\|R(\omega; \mathcal{H}_W)\|_{E_\psi} = \|R(\omega; H_W)\|_2$ for all
  $\omega \notin \{\omega_1, \dots, \omega_M\}$.
- `Papers.arxiv_2503_05871.QNMSubspace.truncatedPseudospectrum`,
  `Papers.arxiv_2503_05871.QNMSubspace.truncatedKreissConst`,
  `Papers.arxiv_2503_05871.QNMSubspace.kreissConst_sq_le_sSup_energyGrowthCurve`,
  `Papers.arxiv_2503_05871.QNMSubspace.kreissConst_sq_le_growthFactor`,
  `Papers.arxiv_2503_05871.QNMSubspace.exists_transient_growth_of_one_lt_kreissConst`,
  `Papers.arxiv_2503_05871.QNMSubspace.truncatedKreissConst_eq_sSup_im_mul_resolvent`:
  the truncated pseudospectrum characterizations,
  Kreiss Matrix Theorem bound $\mathcal{K}^2(\mathcal{H}_W) \le \sup_{\tau \ge 0} G_W(\tau)$,
  and transient-growth criterion $\mathcal{K}(\mathcal{H}_W) >
  1$.
- `Papers.arxiv_2503_05871.twoModeExampleSubspace`: explicit non-normal $M = 2$ modally decaying
  witness exhibiting $\mathcal{K}(\mathcal{H}_W) > 1$ and transient energy growth.

## Source correspondence

- `paper.tex` (`arXiv:2503.05871v2`), Sections 3.4–3.5 &
  Appendix C:
  - `\label{sec:optimal}`, `\label{eq:expansion}`: `QNMSubspace`,
    `orthonormalBasis`, `changeOfBasisMatrix`, `qnmGramMatrix`, `posSemidef_qnmGramMatrix`,
    `inner_sum_tildeMode_eq_qnmGramMatrix`, `norm_choleskyLower_apply_sq`,
    `inner_choleskyLower_eq_inner_gram`, `truncatedHamiltonianMatrix`, `energyGrowthCurve`,
    `growthFactor`, `norm_truncatedPropagator_sq_le_energyGrowthCurve`,
    `exists_optimalPerturbation`, `energyGrowthCurve_eq_sSup_unit`,
    `energyGrowthCurve_eq_sSup_ratio`.
  - `\label{eq:pseudo_W}`, `\label{app:pseudoW}`:
    `truncatedPseudospectrum`, `resolvent_opNorm_eq`, `spectrum_truncatedHamiltonianMatrix`,
    `pseudospectrum_subset_truncatedPseudospectrum`,
    `truncatedPseudospectrum_subset_pseudospectrum_of_lt`,
    `minSingularValue_eq_opNorm_inv_inv`, `mem_truncatedPseudospectrum_iff_minSingularValue_le`,
    `mem_truncatedPseudospectrum_iff_exists_norm_one`.
  - `\label{KMT}`, `\label{Kconstval}`: `truncatedKreissConst`,
    `kreissConst_sq_le_sSup_energyGrowthCurve`, `kreissConst_sq_le_growthFactor`,
    `exists_transient_growth_of_one_lt_kreissConst`,
    `truncatedKreissConst_eq_sSup_im_mul_resolvent`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_05871

open scoped Matrix InnerProductSpace Matrix.Norms.L2Operator ComplexOrder

/-- Strict positivity of the minimum singular value `Matrix.minSingularValue` for any invertible
complex square matrix `A : Matrix (Fin n) (Fin n) ℂ` with `[NeZero n]`. -/
theorem minSingularValue_pos_of_isUnit {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsUnit A) : 0 < A.minSingularValue := by
  rw [Matrix.minSingularValue_def, Fintype.card_fin]
  exact Matrix.singularValues_pred_pos_of_isUnit hA

/-- Exact identity `‖A⁻¹‖ = (A.minSingularValue)⁻¹` for any invertible complex square matrix
`A : Matrix (Fin n) (Fin n) ℂ` with `[NeZero n]`. -/
theorem l2_opNorm_inv_eq_inv_minSingularValue {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsUnit A) :
    ‖A⁻¹‖ = A.minSingularValue⁻¹ := by
  rw [Matrix.minSingularValue_def, Fintype.card_fin]
  exact Matrix.l2_opNorm_inv_eq_inv_singularValues_pred hA

/-- Vanishing of `Matrix.minSingularValue` for any singular matrix
`A : Matrix (Fin n) (Fin n) ℂ`. -/
theorem minSingularValue_eq_zero_of_not_isUnit {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : ¬ IsUnit A) : A.minSingularValue = 0 := by
  refine le_antisymm ?_ (Matrix.minSingularValue_nonneg A)
  by_contra! hpos
  obtain ⟨_, hinj⟩ := (Matrix.minSingularValue_pos_iff A).mp hpos
  have hdet : A.det = 0 := by
    simpa [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] using hA
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let x : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 v
  have hx : A.toEuclideanLin x = 0 := by
    apply WithLp.ofLp_injective (p := 2)
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, x] using hv
  have hx0 : x = 0 := hinj (hx.trans (map_zero A.toEuclideanLin).symm)
  exact hv0 (congrArg WithLp.ofLp hx0)

/-- An $M$-dimensional QNM subspace $W$ equipped with the energy inner product, spanned by $M$
linearly independent normalized QNM eigenmodes $\tilde{\xi}_1, \dots, \tilde{\xi}_M$ with
eigenfrequencies $\omega_1, \dots, \omega_M \in \mathbb{C}$ (Section 3.4, Steps 1–3). -/
structure QNMSubspace (M : ℕ) (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℂ W] where
  /-- Normalized QNM eigenmodes $\tilde{\xi}_n = \xi_n / \sqrt{\langle \xi_n, \xi_n \rangle}$. -/
  tildeMode : Fin M → W
  /-- Associated QNM eigenfrequencies $\omega_n$. -/
  eigenfreq : Fin M → ℂ
  /-- Unit energy norm $\|\tilde{\xi}_n\|_{E_\psi} = 1$. -/
  norm_tildeMode : ∀ n : Fin M, ‖tildeMode n‖ = 1
  /-- Linear independence of the $M$ selected QNMs. -/
  linearIndependent : LinearIndependent ℂ tildeMode
  /-- Spanning property of the $M$ selected QNMs in $W$. -/
  span_eq_top : Submodule.span ℂ (Set.range tildeMode) = ⊤

namespace QNMSubspace

variable {M : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- Basis of $W$ formed by the normalized QNM eigenmodes. -/
def qnmBasis (S : QNMSubspace M W) : Module.Basis (Fin M) ℂ W :=
  Module.Basis.mk S.linearIndependent (le_of_eq S.span_eq_top.symm)

@[simp]
theorem qnmBasis_apply (S : QNMSubspace M W) (n : Fin M) :
    S.qnmBasis n = S.tildeMode n := by
  simp [qnmBasis]

/-- The Gram–Schmidt orthonormal basis $\{\zeta_1, \dots, \zeta_M\}$ constructed in Step 4 of
Section 3.4, satisfying $\langle \zeta_i, \zeta_j \rangle = \delta_{ij}$. -/
def orthonormalBasis (S : QNMSubspace M W) : OrthonormalBasis (Fin M) ℂ W :=
  have _ : FiniteDimensional ℂ W := Module.Finite.of_basis S.qnmBasis
  InnerProductSpace.gramSchmidtOrthonormalBasis
    (Module.finrank_eq_card_basis S.qnmBasis) S.tildeMode

/-- Orthonormality relation $\langle \zeta_i, \zeta_j \rangle = \delta_{ij}$. -/
theorem inner_orthonormalBasis (S : QNMSubspace M W) (i j : Fin M) :
    ⟪S.orthonormalBasis i, S.orthonormalBasis j⟫_ℂ = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij
    simp [S.orthonormalBasis.orthonormal.1 i]
  · simp [hij, S.orthonormalBasis.orthonormal.2 hij]

/-- The change-of-basis matrix $U_W \in M_M(\mathbb{C})$ with entries
$(U_W)_{ij} = \langle \zeta_i, \tilde{\xi}_j \rangle$ (Section 3.4, Step 4). -/
def changeOfBasisMatrix (S : QNMSubspace M W) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.of fun i j ↦ ⟪S.orthonormalBasis i, S.tildeMode j⟫_ℂ

/-- Upper triangularity of $U_W$: $(U_W)_{ij} = 0$ whenever $j < i$. -/
theorem changeOfBasisMatrix_eq_zero_of_lt (S : QNMSubspace M W) {i j : Fin M} (hji : j < i) :
    S.changeOfBasisMatrix i j = 0 := by
  have _ : FiniteDimensional ℂ W := Module.Finite.of_basis S.qnmBasis
  unfold changeOfBasisMatrix orthonormalBasis
  simp only [Matrix.of_apply]
  exact InnerProductSpace.gramSchmidtOrthonormalBasis_inv_triangular _ S.tildeMode hji

/-- Expansion $\tilde{\xi}_n = \sum_{m=1}^M (U_W)_{mn} \zeta_m$ of each normalized QNM in the
Gram–Schmidt orthonormal basis (Appendix C). -/
theorem tildeMode_eq_sum_orthonormalBasis (S : QNMSubspace M W) (n : Fin M) :
    S.tildeMode n = ∑ m : Fin M, S.changeOfBasisMatrix m n • S.orthonormalBasis m := by
  conv_lhs => rw [← S.orthonormalBasis.sum_repr (S.tildeMode n)]
  congr 1; ext m
  simp [changeOfBasisMatrix, OrthonormalBasis.repr_apply_apply]

/-- Identification of $U_W$ with the basis transition matrix
`S.orthonormalBasis.toBasis.toMatrix S.qnmBasis`. -/
theorem changeOfBasisMatrix_eq_toMatrix (S : QNMSubspace M W) :
    S.changeOfBasisMatrix = S.orthonormalBasis.toBasis.toMatrix S.qnmBasis := by
  ext i j
  simp [changeOfBasisMatrix, Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply]

/-- Invertibility of $U_W$ (`IsUnit U_W`). -/
theorem isUnit_changeOfBasisMatrix (S : QNMSubspace M W) : IsUnit S.changeOfBasisMatrix := by
  rw [changeOfBasisMatrix_eq_toMatrix]
  have _ : Invertible (S.orthonormalBasis.toBasis.toMatrix S.qnmBasis) :=
    S.orthonormalBasis.toBasis.invertibleToMatrix S.qnmBasis
  exact isUnit_of_invertible _

/-- Two-sided inverse $U_W^{-1}$ of the change-of-basis matrix $U_W$. -/
def changeOfBasisMatrixInv (S : QNMSubspace M W) : Matrix (Fin M) (Fin M) ℂ :=
  (S.orthonormalBasis.toBasis.invertibleToMatrix S.qnmBasis).invOf

@[simp]
theorem changeOfBasisMatrix_mul_inv (S : QNMSubspace M W) :
    S.changeOfBasisMatrix * S.changeOfBasisMatrixInv = 1 := by
  rw [changeOfBasisMatrix_eq_toMatrix]
  let _ : Invertible (S.orthonormalBasis.toBasis.toMatrix S.qnmBasis) :=
    S.orthonormalBasis.toBasis.invertibleToMatrix S.qnmBasis
  exact mul_invOf_self _

@[simp]
theorem changeOfBasisMatrixInv_mul (S : QNMSubspace M W) :
    S.changeOfBasisMatrixInv * S.changeOfBasisMatrix = 1 := by
  rw [changeOfBasisMatrix_eq_toMatrix]
  let _ : Invertible (S.orthonormalBasis.toBasis.toMatrix S.qnmBasis) :=
    S.orthonormalBasis.toBasis.invertibleToMatrix S.qnmBasis
  exact invOf_mul_self _

/-- The diagonal matrix $D_W = \mathrm{diag}(\omega_1, \dots, \omega_M)$ of QNM
eigenfrequencies (Section 3.4, Step 5). -/
def diagEigenfreqMatrix (S : QNMSubspace M W) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.diagonal S.eigenfreq

/-- The truncated Hamiltonian matrix $H_W = U_W D_W U_W^{-1}$ (Section 3.4, Step 5). -/
def truncatedHamiltonianMatrix (S : QNMSubspace M W) : Matrix (Fin M) (Fin M) ℂ :=
  S.changeOfBasisMatrix * S.diagEigenfreqMatrix * S.changeOfBasisMatrixInv

/-- Isometric coordinate map $\Phi_W : W \simeq_{\mathrm{li}} \mathbb{C}^M$ (Euclidean norm)
given by expansion in the Gram–Schmidt orthonormal basis $\{\zeta_1, \dots, \zeta_M\}$. -/
def coordIso (S : QNMSubspace M W) : W ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin M) :=
  S.orthonormalBasis.repr

/-- Coordinate relation $\vec{d} = U_W \vec{c}$ between QNM expansion coefficients $\vec{c}$
and orthonormal-basis coefficients $\vec{d}$:
for $\xi = \sum_n c_n \tilde{\xi}_n$, $\Phi_W(\xi) = U_W \vec{c}$. -/
theorem coordIso_sum_tildeMode (S : QNMSubspace M W) (c : Fin M → ℂ) :
    (S.coordIso (∑ n : Fin M, c n • S.tildeMode n)).ofLp = S.changeOfBasisMatrix *ᵥ c := by
  ext m
  have hsum : (S.coordIso (∑ n : Fin M, c n • S.tildeMode n)).ofLp m =
      ∑ n : Fin M, c n * S.coordIso (S.tildeMode n) m := by
    simp only [map_sum, map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
  rw [hsum]
  simp only [coordIso, OrthonormalBasis.repr_apply_apply, Matrix.mulVec, dotProduct,
    changeOfBasisMatrix, Matrix.of_apply]
  congr 1; ext n
  ring

/-- Energy norm identity $\|\sum_n c_n \tilde{\xi}_n\|_{E_\psi}^2 = \|U_W \vec{c}\|_2^2$
(Appendix C). -/
theorem norm_sq_sum_tildeMode (S : QNMSubspace M W) (c : Fin M → ℂ) :
    ‖∑ n : Fin M, c n • S.tildeMode n‖ ^ 2 =
      ‖(WithLp.toLp 2 (S.changeOfBasisMatrix *ᵥ c) : EuclideanSpace ℂ (Fin M))‖ ^ 2 := by
  have hnorm : ‖∑ n : Fin M, c n • S.tildeMode n‖ =
      ‖S.coordIso (∑ n : Fin M, c n • S.tildeMode n)‖ :=
    (S.coordIso.norm_map _).symm
  rw [hnorm]
  congr 2
  exact WithLp.ofLp_injective (p := 2) (S.coordIso_sum_tildeMode c)

private lemma coordIso_tildeMode_ofLp (S : QNMSubspace M W) (n : Fin M) :
    (S.coordIso (S.tildeMode n)).ofLp = S.changeOfBasisMatrix.col n := by
  ext i
  simp [coordIso, OrthonormalBasis.repr_apply_apply, changeOfBasisMatrix]

private lemma changeOfBasis_conj_mulVec_col (S : QNMSubspace M W) (D : Fin M → ℂ) (n : Fin M) :
    (S.changeOfBasisMatrix * Matrix.diagonal D * S.changeOfBasisMatrixInv) *ᵥ
      S.changeOfBasisMatrix.col n = D n • S.changeOfBasisMatrix.col n := by
  have hinv : S.changeOfBasisMatrixInv *ᵥ S.changeOfBasisMatrix.col n = Pi.single n 1 := by
    ext i
    have hmul := congrFun (congrFun S.changeOfBasisMatrixInv_mul i) n
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply, Pi.single_apply,
      eq_comm] using hmul
  ext i
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hinv]
  simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply, Pi.single_apply, mul_comm]

private lemma coordIso_conj_linMap (S : QNMSubspace M W) (T : W →ₗ[ℂ] W) (D : Fin M → ℂ)
    (A : Matrix (Fin M) (Fin M) ℂ)
    (hT : ∀ n : Fin M, T (S.tildeMode n) = D n • S.tildeMode n)
    (hA : A = S.changeOfBasisMatrix * Matrix.diagonal D * S.changeOfBasisMatrixInv)
    (x : W) :
    S.coordIso (T x) = A.toEuclideanLin (S.coordIso x) := by
  suffices h : ∀ n : Fin M, S.coordIso (T (S.tildeMode n)) =
      A.toEuclideanLin (S.coordIso (S.tildeMode n)) by
    have hx : x = ∑ n : Fin M, S.qnmBasis.repr x n • S.tildeMode n := by
      conv_lhs => rw [← S.qnmBasis.sum_repr x]
      simp
    rw [hx]
    simp only [map_sum, map_smul, h]
  intro n
  rw [hT n, map_smul]
  apply WithLp.ofLp_injective (p := 2)
  change D n • (S.coordIso (S.tildeMode n)).ofLp = A *ᵥ (S.coordIso (S.tildeMode n)).ofLp
  rw [S.coordIso_tildeMode_ofLp, hA, S.changeOfBasis_conj_mulVec_col]

/-! ### Truncated Propagator, Resolvent Equality, and Optimal Growth Curve -/

/-- The truncated Hamiltonian operator $\mathcal{H}_W : W \to_{\mathbb{C}} W$ sending each
normalized QNM $\tilde{\xi}_n$ to $\omega_n \tilde{\xi}_n$. -/
def truncatedHamiltonianOp (S : QNMSubspace M W) : W →ₗ[ℂ] W :=
  S.qnmBasis.constr (M' := W) ℂ fun n ↦ S.eigenfreq n • S.tildeMode n

@[simp]
theorem truncatedHamiltonianOp_tildeMode (S : QNMSubspace M W) (n : Fin M) :
    S.truncatedHamiltonianOp (S.tildeMode n) = S.eigenfreq n • S.tildeMode n := by
  unfold truncatedHamiltonianOp
  conv_lhs => rw [← S.qnmBasis_apply]
  exact Module.Basis.constr_basis (M' := W) S.qnmBasis ℂ _ n

/-- Conjugation identity: under the orthonormal coordinate isometry $\Phi_W$,
$\mathcal{H}_W$ corresponds to the matrix $H_W = U_W D_W U_W^{-1}$. -/
theorem coordIso_truncatedHamiltonianOp (S : QNMSubspace M W) (x : W) :
    S.coordIso (S.truncatedHamiltonianOp x) =
      S.truncatedHamiltonianMatrix.toEuclideanLin (S.coordIso x) :=
  S.coordIso_conj_linMap S.truncatedHamiltonianOp S.eigenfreq S.truncatedHamiltonianMatrix
    S.truncatedHamiltonianOp_tildeMode rfl x

/-- For $\lambda \notin \mathrm{range}(\omega)$, the resolvent operator
$R(\lambda; \mathcal{H}_W) : W \to_{\mathbb{C}} W$ acting by
$R(\lambda; \mathcal{H}_W) \tilde{\xi}_n = (\lambda - \omega_n)^{-1} \tilde{\xi}_n$. -/
def truncatedResolventOp (S : QNMSubspace M W) (lam : ℂ) : W →ₗ[ℂ] W :=
  S.qnmBasis.constr (M' := W) ℂ fun n ↦ (lam - S.eigenfreq n)⁻¹ • S.tildeMode n

@[simp]
theorem truncatedResolventOp_tildeMode (S : QNMSubspace M W) (lam : ℂ) (n : Fin M) :
    S.truncatedResolventOp lam (S.tildeMode n) = (lam - S.eigenfreq n)⁻¹ • S.tildeMode n := by
  unfold truncatedResolventOp
  conv_lhs => rw [← S.qnmBasis_apply]
  exact Module.Basis.constr_basis (M' := W) S.qnmBasis ℂ _ n

/-- Conjugation identity for the resolvent: for every
$\lambda \notin \mathrm{range}(\omega)$,
$\Phi_W(R(\lambda; \mathcal{H}_W) x) = (\lambda I - H_W)^{-1} \Phi_W(x)$. -/
theorem coordIso_truncatedResolventOp (S : QNMSubspace M W) {lam : ℂ}
    (hlam : ∀ n : Fin M, lam ≠ S.eigenfreq n) (x : W) :
    S.coordIso (S.truncatedResolventOp lam x) =
      (lam • (1 : Matrix (Fin M) (Fin M) ℂ) - S.truncatedHamiltonianMatrix)⁻¹.toEuclideanLin
        (S.coordIso x) := by
  have hdiag : lam • (1 : Matrix (Fin M) (Fin M) ℂ) - S.diagEigenfreqMatrix =
      Matrix.diagonal fun n ↦ lam - S.eigenfreq n := by
    ext i j
    by_cases hij : i = j <;> simp [hij, diagEigenfreqMatrix]
  have hdiag_unit : IsUnit (lam • (1 : Matrix (Fin M) (Fin M) ℂ) - S.diagEigenfreqMatrix) := by
    rw [hdiag, Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
    exact IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr fun n _ ↦ sub_ne_zero.mpr (hlam n))
  have hconj : lam • (1 : Matrix (Fin M) (Fin M) ℂ) - S.truncatedHamiltonianMatrix =
      S.changeOfBasisMatrix *
        (lam • (1 : Matrix (Fin M) (Fin M) ℂ) - S.diagEigenfreqMatrix) *
        S.changeOfBasisMatrixInv := by
    unfold truncatedHamiltonianMatrix
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      S.changeOfBasisMatrix_mul_inv]
  have hinv_eq : (lam • (1 : Matrix (Fin M) (Fin M) ℂ) - S.truncatedHamiltonianMatrix)⁻¹ =
      S.changeOfBasisMatrix *
        (Matrix.diagonal fun n ↦ (lam - S.eigenfreq n)⁻¹) *
        S.changeOfBasisMatrixInv := by
    have hdiag_inv : (lam • (1 : Matrix (Fin M) (Fin M) ℂ) - S.diagEigenfreqMatrix)⁻¹ =
        Matrix.diagonal fun n ↦ (lam - S.eigenfreq n)⁻¹ := by
      rw [hdiag]
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij; simp [sub_ne_zero.mpr (hlam i)]
      · simp [hij]
    rw [← hdiag_inv]
    refine Matrix.inv_eq_right_inv ?_
    rw [hconj]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc S.changeOfBasisMatrixInv S.changeOfBasisMatrix,
      S.changeOfBasisMatrixInv_mul, Matrix.one_mul,
      ← Matrix.mul_assoc (lam • 1 - S.diagEigenfreqMatrix) _ S.changeOfBasisMatrixInv,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hdiag_unit),
      Matrix.one_mul, S.changeOfBasisMatrix_mul_inv]
  exact S.coordIso_conj_linMap (S.truncatedResolventOp lam) (fun n ↦ (lam - S.eigenfreq n)⁻¹)
    (lam • (1 : Matrix (Fin M) (Fin M) ℂ) - S.truncatedHamiltonianMatrix)⁻¹
    (S.truncatedResolventOp_tildeMode lam) hinv_eq x

/-- **Appendix C Resolvent Norm Equality**:
For all $\lambda \notin \mathrm{range}(\omega)$, the energy operator norm of
$R(\lambda; \mathcal{H}_W)$ equals the Euclidean $\ell^2$ operator norm of $R(\lambda; H_W)$:
$\|R(\lambda; \mathcal{H}_W)\|_{E_\psi} = \|(\lambda I - H_W)^{-1}\|_2$. -/
theorem resolvent_opNorm_eq (S : QNMSubspace M W) {lam : ℂ}
    (hlam : ∀ n : Fin M, lam ≠ S.eigenfreq n) :
    have _ : FiniteDimensional ℂ W := Module.Finite.of_basis S.qnmBasis
    ‖(S.truncatedResolventOp lam).toContinuousLinearMap‖ =
      ‖(lam • (1 : Matrix (Fin M) (Fin M) ℂ) - S.truncatedHamiltonianMatrix)⁻¹‖ := by
  have _ : FiniteDimensional ℂ W := Module.Finite.of_basis S.qnmBasis
  let Rop : W →L[ℂ] W := (S.truncatedResolventOp lam).toContinuousLinearMap
  let Rmat : Matrix (Fin M) (Fin M) ℂ :=
    (lam • (1 : Matrix (Fin M) (Fin M) ℂ) - S.truncatedHamiltonianMatrix)⁻¹
  change ‖Rop‖ = ‖Rmat‖
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    rw [← S.coordIso.norm_map (Rop x)]
    change ‖S.coordIso (S.truncatedResolventOp lam x)‖ ≤ _
    rw [S.coordIso_truncatedResolventOp hlam x]
    have hle := (Matrix.toEuclideanCLM (𝕜 := ℂ) Rmat).le_opNorm (S.coordIso x)
    simpa [Matrix.toEuclideanCLM_apply, Matrix.l2_opNorm_toEuclideanCLM,
      LinearIsometryEquiv.norm_map] using hle
  · rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Rop) fun y ↦ ?_
    have hact : (Matrix.toEuclideanCLM (𝕜 := ℂ) Rmat) y = S.coordIso (Rop (S.coordIso.symm y)) := by
      change Rmat.toEuclideanLin y = S.coordIso (S.truncatedResolventOp lam (S.coordIso.symm y))
      rw [S.coordIso_truncatedResolventOp hlam (S.coordIso.symm y),
        LinearIsometryEquiv.apply_symm_apply]
    rw [hact, LinearIsometryEquiv.norm_map]
    simpa only [LinearIsometryEquiv.norm_map] using Rop.le_opNorm (S.coordIso.symm y)

/-- The truncated time-evolution propagator $\mathcal{U}_W(\tau) : W \to_{\mathbb{C}} W$ sending
$\tilde{\xi}_n \mapsto e^{-i \omega_n \tau} \tilde{\xi}_n$. -/
def truncatedPropagator (S : QNMSubspace M W) (τ : ℝ) : W →ₗ[ℂ] W :=
  S.qnmBasis.constr (M' := W) ℂ fun n ↦
    Complex.exp (-Complex.I * S.eigenfreq n * (τ : ℂ)) • S.tildeMode n

@[simp]
theorem truncatedPropagator_tildeMode (S : QNMSubspace M W) (τ : ℝ) (n : Fin M) :
    S.truncatedPropagator τ (S.tildeMode n) =
      Complex.exp (-Complex.I * S.eigenfreq n * (τ : ℂ)) • S.tildeMode n := by
  unfold truncatedPropagator
  conv_lhs => rw [← S.qnmBasis_apply]
  exact Module.Basis.constr_basis (M' := W) S.qnmBasis ℂ _ n

/-- Conjugation of $\mathcal{U}_W(\tau)$ to the matrix exponential $e^{-i H_W \tau}$ on
$\mathrm{EuclideanSpace}\ \mathbb{C}\ (\mathrm{Fin}\ M)$. -/
theorem coordIso_truncatedPropagator (S : QNMSubspace M W) (τ : ℝ) (x : W) :
    S.coordIso (S.truncatedPropagator τ x) =
      (NormedSpace.exp ((-Complex.I * (τ : ℂ)) • S.truncatedHamiltonianMatrix)).toEuclideanLin
        (S.coordIso x) := by
  let +nondep : NormedAlgebra ℚ (Matrix (Fin M) (Fin M) ℂ) := .restrictScalars ℚ ℂ _
  let u := S.isUnit_changeOfBasisMatrix.unit
  have hunit_coe : (u : Matrix (Fin M) (Fin M) ℂ) = S.changeOfBasisMatrix :=
    S.isUnit_changeOfBasisMatrix.unit_spec
  have hunit_inv : ((u⁻¹ : (Matrix (Fin M) (Fin M) ℂ)ˣ) : Matrix (Fin M) (Fin M) ℂ) =
      S.changeOfBasisMatrixInv := by
    rw [← Matrix.one_mul S.changeOfBasisMatrixInv]
    conv_lhs => rw [← Matrix.mul_one ((u⁻¹ : (Matrix (Fin M) (Fin M) ℂ)ˣ).val),
      ← S.changeOfBasisMatrix_mul_inv, ← hunit_coe, ← Matrix.mul_assoc, ← Units.val_mul,
      inv_mul_cancel, Units.val_one]
  have hexp_conj : NormedSpace.exp ((-Complex.I * (τ : ℂ)) • S.truncatedHamiltonianMatrix) =
      S.changeOfBasisMatrix *
        NormedSpace.exp ((-Complex.I * (τ : ℂ)) • S.diagEigenfreqMatrix) *
        S.changeOfBasisMatrixInv := by
    have hsmul : (-Complex.I * (τ : ℂ)) • S.truncatedHamiltonianMatrix =
        (u : Matrix (Fin M) (Fin M) ℂ) * ((-Complex.I * (τ : ℂ)) • S.diagEigenfreqMatrix) *
          ((u⁻¹ : (Matrix (Fin M) (Fin M) ℂ)ˣ) : Matrix (Fin M) (Fin M) ℂ) := by
      rw [hunit_coe, hunit_inv]
      unfold truncatedHamiltonianMatrix
      rw [Matrix.mul_smul, Matrix.smul_mul]
    rw [hsmul, NormedSpace.exp_units_conj, hunit_coe, hunit_inv]
  have hexp_diag : NormedSpace.exp ((-Complex.I * (τ : ℂ)) • S.diagEigenfreqMatrix) =
      Matrix.diagonal fun n ↦ Complex.exp (-Complex.I * S.eigenfreq n * (τ : ℂ)) := by
    have hsmul_diag : (-Complex.I * (τ : ℂ)) • S.diagEigenfreqMatrix =
        Matrix.diagonal fun n ↦ -Complex.I * S.eigenfreq n * (τ : ℂ) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [diagEigenfreqMatrix]; ring
      · simp [hij, diagEigenfreqMatrix]
    rw [hsmul_diag, Matrix.exp_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Pi.exp_def, Complex.exp_eq_exp_ℂ]
    · simp [hij]
  exact S.coordIso_conj_linMap (S.truncatedPropagator τ)
    (fun n ↦ Complex.exp (-Complex.I * S.eigenfreq n * (τ : ℂ)))
    (NormedSpace.exp ((-Complex.I * (τ : ℂ)) • S.truncatedHamiltonianMatrix))
    (S.truncatedPropagator_tildeMode τ) (hexp_conj.trans (by rw [hexp_diag])) x

/-- The energy growth curve $G_W(\tau) = \|e^{-i H_W \tau}\|_2^2$ on the $M$-dimensional QNM
subspace $W$. -/
def energyGrowthCurve (S : QNMSubspace M W) (τ : ℝ) : ℝ :=
  ‖NormedSpace.exp ((-Complex.I * (τ : ℂ)) • S.truncatedHamiltonianMatrix)‖ ^ 2

/-- Rayleigh-quotient bound for the energy growth curve:
for every perturbation $\xi_0 \in W$,
$\|\mathcal{U}_W(\tau) \xi_0\|_{E_\psi}^2 \le G_W(\tau) \|\xi_0\|_{E_\psi}^2$. -/
theorem norm_truncatedPropagator_sq_le_energyGrowthCurve (S : QNMSubspace M W) (τ : ℝ) (x : W) :
    ‖S.truncatedPropagator τ x‖ ^ 2 ≤ S.energyGrowthCurve τ * ‖x‖ ^ 2 := by
  have h1 : ‖S.truncatedPropagator τ x‖ = ‖S.coordIso (S.truncatedPropagator τ x)‖ :=
    (S.coordIso.norm_map _).symm
  rw [h1, S.coordIso_truncatedPropagator]
  have h2 := (NormedSpace.exp ((-Complex.I * (τ : ℂ)) •
    S.truncatedHamiltonianMatrix)).toEuclideanLin.toContinuousLinearMap.le_opNorm (S.coordIso x)
  rw [LinearIsometryEquiv.norm_map] at h2
  change ‖(NormedSpace.exp ((-Complex.I * (τ : ℂ)) •
    S.truncatedHamiltonianMatrix)).toEuclideanLin.toContinuousLinearMap (S.coordIso x)‖ ^ 2 ≤ _
  unfold energyGrowthCurve
  exact (sq_le_sq.mpr (by
    rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact h2)).trans_eq (mul_pow _ _ 2)

/-- **Step 6 SVD Optimal Perturbation Expansion**:
For `[NeZero M]` and every $\tau \in \mathbb{R}$, the right principal singular vector
$\vec{d} \in \mathbb{C}^M$ of $e^{-i H_W \tau}$ gives unit initial data
$\xi_0 = \sum_{n=1}^M c_n \tilde{\xi}_n$ ($\vec{c} = U_W^{-1} \vec{d}$) attaining
$\|\mathcal{U}_W(\tau) \xi_0\|_{E_\psi}^2 = G_W(\tau)$. -/
theorem exists_optimalPerturbation_expansion (S : QNMSubspace M W) [NeZero M] (τ : ℝ) :
    ∃ (d : EuclideanSpace ℂ (Fin M)) (c : Fin M → ℂ),
      ‖d‖ = 1 ∧ c = S.changeOfBasisMatrixInv *ᵥ d.ofLp ∧
        let ξ₀ : W := ∑ n : Fin M, c n • S.tildeMode n
        ‖ξ₀‖ = 1 ∧ S.coordIso ξ₀ = d ∧
          ‖S.truncatedPropagator τ ξ₀‖ ^ 2 = S.energyGrowthCurve τ := by
  let E : Matrix (Fin M) (Fin M) ℂ :=
    NormedSpace.exp ((-Complex.I * (τ : ℂ)) • S.truncatedHamiltonianMatrix)
  let d : EuclideanSpace ℂ (Fin M) := E.l2OpNormMaximizer
  let c : Fin M → ℂ := S.changeOfBasisMatrixInv *ᵥ d.ofLp
  let ξ₀ : W := ∑ n : Fin M, c n • S.tildeMode n
  have hd1 : ‖d‖ = 1 := Matrix.norm_l2OpNormMaximizer E
  have hEd : ‖E.toEuclideanLin d‖ = ‖E‖ := Matrix.norm_toEuclideanLin_l2OpNormMaximizer E
  have hcoord : S.coordIso ξ₀ = d := by
    apply WithLp.ofLp_injective (p := 2)
    rw [S.coordIso_sum_tildeMode c]
    dsimp only [c]
    rw [Matrix.mulVec_mulVec, S.changeOfBasisMatrix_mul_inv, Matrix.one_mulVec]
  have hξ₀1 : ‖ξ₀‖ = 1 := by
    rw [← S.coordIso.norm_map, hcoord, hd1]
  have hprop : ‖S.truncatedPropagator τ ξ₀‖ ^ 2 = S.energyGrowthCurve τ := by
    rw [← S.coordIso.norm_map, S.coordIso_truncatedPropagator, hcoord]
    change ‖E.toEuclideanLin d‖ ^ 2 = ‖E‖ ^ 2
    rw [hEd]
  exact ⟨d, c, hd1, rfl, hξ₀1, hcoord, hprop⟩

/-- **Step 6 Optimal Perturbation**:
For `[NeZero M]` and every $\tau \in \mathbb{R}$, there exists unit initial data $\xi_0 \in W$
($\|\xi_0\|_{E_\psi} = 1$) attaining the optimal energy growth curve $G_W(\tau)$. -/
theorem exists_optimalPerturbation (S : QNMSubspace M W) [NeZero M] (τ : ℝ) :
    ∃ ξ₀ : W, ‖ξ₀‖ = 1 ∧ ‖S.truncatedPropagator τ ξ₀‖ ^ 2 = S.energyGrowthCurve τ := by
  obtain ⟨_, c, _, _, hξ₀1, _, hprop⟩ := S.exists_optimalPerturbation_expansion τ
  exact ⟨∑ n : Fin M, c n • S.tildeMode n, hξ₀1, hprop⟩

/-- Variational characterization of the energy growth curve:
$G_W(\tau) = \sup_{\|\xi_0\|_{E_\psi} = 1} \|\mathcal{U}_W(\tau) \xi_0\|_{E_\psi}^2$. -/
theorem energyGrowthCurve_eq_sSup_unit (S : QNMSubspace M W) [NeZero M] (τ : ℝ) :
    S.energyGrowthCurve τ =
      sSup ((fun x : W ↦ ‖S.truncatedPropagator τ x‖ ^ 2) '' {x : W | ‖x‖ = 1}) := by
  obtain ⟨ξ₀, hξ₀1, hξ₀eq⟩ := S.exists_optimalPerturbation τ
  refine le_antisymm ?_ ?_
  · rw [← hξ₀eq]
    refine le_csSup ⟨S.energyGrowthCurve τ, ?_⟩ ⟨ξ₀, hξ₀1, rfl⟩
    rintro _ ⟨x, hx1, rfl⟩
    have hle := S.norm_truncatedPropagator_sq_le_energyGrowthCurve τ x
    rw [hx1, one_pow, mul_one] at hle
    exact hle
  · refine csSup_le ⟨‖S.truncatedPropagator τ ξ₀‖ ^ 2, ξ₀, hξ₀1, rfl⟩ ?_
    rintro _ ⟨x, hx1, rfl⟩
    have hle := S.norm_truncatedPropagator_sq_le_energyGrowthCurve τ x
    rw [hx1, one_pow, mul_one] at hle
    exact hle

/-- Definitional unfolding of `QNMSubspace.energyGrowthCurve`. -/
theorem energyGrowthCurve_def (S : QNMSubspace M W) (τ : ℝ) :
    S.energyGrowthCurve τ =
      ‖NormedSpace.exp ((-Complex.I * (τ : ℂ)) • S.truncatedHamiltonianMatrix)‖ ^ 2 := by
  rfl

/-- Non-negativity of the energy growth curve $G_W(\tau) \ge 0$. -/
theorem energyGrowthCurve_nonneg (S : QNMSubspace M W) (τ : ℝ) :
    0 ≤ S.energyGrowthCurve τ :=
  sq_nonneg _

/-- Variational Rayleigh-quotient characterization of the energy growth curve:
$G_W(\tau) = \sup_{\xi_0 \in W \setminus \{0\}}
\frac{\|\mathcal{U}_W(\tau) \xi_0\|_{E_\psi}^2}{\|\xi_0\|_{E_\psi}^2}$. -/
theorem energyGrowthCurve_eq_sSup_ratio (S : QNMSubspace M W) [NeZero M] (τ : ℝ) :
    S.energyGrowthCurve τ =
      sSup ((fun x : W ↦ ‖S.truncatedPropagator τ x‖ ^ 2 / ‖x‖ ^ 2) '' {x : W | x ≠ 0}) := by
  obtain ⟨ξ₀, hξ₀1, hξ₀eq⟩ := S.exists_optimalPerturbation τ
  have hξ₀ne : ξ₀ ≠ 0 := by
    intro h0
    simp [h0] at hξ₀1
  have hmem : S.energyGrowthCurve τ ∈
      (fun x : W ↦ ‖S.truncatedPropagator τ x‖ ^ 2 / ‖x‖ ^ 2) '' {x : W | x ≠ 0} := by
    refine ⟨ξ₀, hξ₀ne, ?_⟩
    dsimp only
    rw [hξ₀eq, hξ₀1, one_pow, div_one]
  have hbound : ∀ r ∈
      (fun x : W ↦ ‖S.truncatedPropagator τ x‖ ^ 2 / ‖x‖ ^ 2) '' {x : W | x ≠ 0},
      r ≤ S.energyGrowthCurve τ := by
    rintro _ ⟨x, hx0, rfl⟩
    have hpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx0)
    exact (div_le_iff₀ hpos).mpr (S.norm_truncatedPropagator_sq_le_energyGrowthCurve τ x)
  exact le_antisymm (le_csSup ⟨S.energyGrowthCurve τ, hbound⟩ hmem)
    (csSup_le ⟨S.energyGrowthCurve τ, hmem⟩ hbound)

/-! ### Truncated-Hamiltonian Pseudospectrum and Kreiss Matrix Theorem -/

private lemma smul_one_sub_truncatedHamiltonian_conj (S : QNMSubspace M W) (lam : ℂ) :
    lam • (1 : Matrix (Fin M) (Fin M) ℂ) - S.truncatedHamiltonianMatrix =
      S.changeOfBasisMatrix *
        (lam • (1 : Matrix (Fin M) (Fin M) ℂ) - S.diagEigenfreqMatrix) *
        S.changeOfBasisMatrixInv := by
  unfold truncatedHamiltonianMatrix
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    S.changeOfBasisMatrix_mul_inv]

private lemma isUnit_smul_one_sub_truncatedHamiltonian_iff (S : QNMSubspace M W) (lam : ℂ) :
    IsUnit (lam • (1 : Matrix (Fin M) (Fin M) ℂ) - S.truncatedHamiltonianMatrix) ↔
      ∀ n : Fin M, lam ≠ S.eigenfreq n := by
  have hdiag : lam • (1 : Matrix (Fin M) (Fin M) ℂ) - S.diagEigenfreqMatrix =
      Matrix.diagonal fun n ↦ lam - S.eigenfreq n := by
    ext i j
    by_cases hij : i = j <;> simp [hij, diagEigenfreqMatrix]
  have hdetU : S.changeOfBasisMatrix.det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp S.isUnit_changeOfBasisMatrix).ne_zero
  have hdetUinv : S.changeOfBasisMatrixInv.det ≠ 0 := by
    have h1 : S.changeOfBasisMatrix.det * S.changeOfBasisMatrixInv.det = 1 := by
      rw [← Matrix.det_mul, S.changeOfBasisMatrix_mul_inv, Matrix.det_one]
    exact right_ne_zero_of_mul_eq_one h1
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    S.smul_one_sub_truncatedHamiltonian_conj lam, Matrix.det_mul, Matrix.det_mul, hdiag,
    Matrix.det_diagonal]
  simp [mul_eq_zero, hdetU, hdetUinv, Finset.prod_eq_zero_iff, sub_eq_zero]

/-- Exact spectrum of the truncated Hamiltonian matrix:
$\sigma(H_W) = \{\omega_1, \dots, \omega_M\}$. -/
theorem spectrum_truncatedHamiltonianMatrix (S : QNMSubspace M W) :
    spectrum ℂ S.truncatedHamiltonianMatrix = Set.range S.eigenfreq := by
  ext lam
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one,
    S.isUnit_smul_one_sub_truncatedHamiltonian_iff]
  push Not
  simp only [Set.mem_range, eq_comm]

/-- The $\varepsilon$-pseudospectrum $\sigma_\varepsilon(\mathcal{H}_W)$ of the truncated
Hamiltonian: frequencies $\lambda \in \mathbb{C}$ with $\varepsilon > 0$
such that either $\lambda \in \mathrm{range}(\omega)$ or
$\varepsilon^{-1} \le \|(\lambda I - H_W)^{-1}\|_2$. -/
def truncatedPseudospectrum (S : QNMSubspace M W) (ε : ℝ) : Set ℂ :=
  {lam : ℂ | 0 < ε ∧ (lam ∈ Set.range S.eigenfreq ∨
    ε⁻¹ ≤ ‖(lam • (1 : Matrix (Fin M) (Fin M) ℂ) - S.truncatedHamiltonianMatrix)⁻¹‖)}

/-- Containment of the open `PaperLib` matrix pseudospectrum (`<`) inside the closed
truncated pseudospectrum `\label{eq:pseudo_W}` (`≤`). -/
theorem pseudospectrum_subset_truncatedPseudospectrum (S : QNMSubspace M W) (ε : ℝ) :
    S.truncatedHamiltonianMatrix.pseudospectrum ε ⊆ S.truncatedPseudospectrum ε := by
  intro lam hmem
  rw [Matrix.mem_pseudospectrum_iff] at hmem
  rcases hmem with ⟨hε, hspec | hnorm⟩
  · refine ⟨hε, Or.inl ?_⟩
    rwa [← S.spectrum_truncatedHamiltonianMatrix]
  · exact ⟨hε, Or.inr hnorm.le⟩

/-- Strict-to-closed sandwich: for `0 < ε' < ε`, the closed
$\varepsilon'$-pseudospectrum is contained in the open $\varepsilon$-pseudospectrum. -/
theorem truncatedPseudospectrum_subset_pseudospectrum_of_lt (S : QNMSubspace M W)
    {ε' ε : ℝ} (hε' : 0 < ε') (hlt : ε' < ε) :
    S.truncatedPseudospectrum ε' ⊆ S.truncatedHamiltonianMatrix.pseudospectrum ε := by
  intro lam ⟨_, hmem⟩
  rw [Matrix.mem_pseudospectrum_iff]
  refine ⟨hε'.trans hlt, ?_⟩
  rcases hmem with hrange | hnorm
  · left; rwa [S.spectrum_truncatedHamiltonianMatrix]
  · right; exact (inv_strictAnti₀ hε' hlt).trans_le hnorm

/-- Vanishing of the minimum singular value on the QNM spectrum. -/
theorem minSingularValue_sub_truncatedHamiltonian_of_mem_range (S : QNMSubspace M W) {lam : ℂ}
    (hlam : lam ∈ Set.range S.eigenfreq) :
    (lam • (1 : Matrix (Fin M) (Fin M) ℂ) - S.truncatedHamiltonianMatrix).minSingularValue = 0 := by
  refine minSingularValue_eq_zero_of_not_isUnit ?_
  rw [S.isUnit_smul_one_sub_truncatedHamiltonian_iff]
  push Not
  rcases hlam with ⟨n, rfl⟩
  exact ⟨n, rfl⟩

/-- Minimum-singular-value resolvent identity: for
$\lambda \notin \mathrm{range}(\omega)$,
$s_{\min}(\lambda I - H_W) = \|(\lambda I - H_W)^{-1}\|_2^{-1}$. -/
theorem minSingularValue_eq_opNorm_inv_inv (S : QNMSubspace M W) [NeZero M] {lam : ℂ}
    (hlam : ∀ n : Fin M, lam ≠ S.eigenfreq n) :
    (lam • (1 : Matrix (Fin M) (Fin M) ℂ) - S.truncatedHamiltonianMatrix).minSingularValue =
      ‖(lam • (1 : Matrix (Fin M) (Fin M) ℂ) - S.truncatedHamiltonianMatrix)⁻¹‖⁻¹ := by
  have hu := (S.isUnit_smul_one_sub_truncatedHamiltonian_iff lam).mpr hlam
  rw [l2_opNorm_inv_eq_inv_minSingularValue hu, inv_inv]

/-- Minimum-singular-value characterization of the truncated pseudospectrum matching Figure 12:
$\lambda \in \sigma_\varepsilon(\mathcal{H}_W) \iff
0 < \varepsilon \land s_{\min}(\lambda I - H_W) \le \varepsilon$. -/
theorem mem_truncatedPseudospectrum_iff_minSingularValue_le (S : QNMSubspace M W) [NeZero M]
    {lam : ℂ} {ε : ℝ} :
    lam ∈ S.truncatedPseudospectrum ε ↔
      0 < ε ∧
        (lam • (1 : Matrix (Fin M) (Fin M) ℂ) - S.truncatedHamiltonianMatrix).minSingularValue ≤
          ε := by
  constructor
  · rintro ⟨hε, hrange | hnorm⟩
    · rw [S.minSingularValue_sub_truncatedHamiltonian_of_mem_range hrange]
      exact ⟨hε, hε.le⟩
    · refine ⟨hε, ?_⟩
      by_cases hrange : lam ∈ Set.range S.eigenfreq
      · rw [S.minSingularValue_sub_truncatedHamiltonian_of_mem_range hrange]
        exact hε.le
      · have hlam : ∀ n : Fin M, lam ≠ S.eigenfreq n := fun n h ↦ hrange ⟨n, h.symm⟩
        have hu := (S.isUnit_smul_one_sub_truncatedHamiltonian_iff lam).mpr hlam
        have hs_pos := minSingularValue_pos_of_isUnit hu
        rw [l2_opNorm_inv_eq_inv_minSingularValue hu] at hnorm
        exact (inv_le_inv₀ hε hs_pos).mp hnorm
  · rintro ⟨hε, hsle⟩
    refine ⟨hε, ?_⟩
    by_cases hrange : lam ∈ Set.range S.eigenfreq
    · exact Or.inl hrange
    · right
      have hlam : ∀ n : Fin M, lam ≠ S.eigenfreq n := fun n h ↦ hrange ⟨n, h.symm⟩
      have hu := (S.isUnit_smul_one_sub_truncatedHamiltonian_iff lam).mpr hlam
      have hs_pos := minSingularValue_pos_of_isUnit hu
      rw [l2_opNorm_inv_eq_inv_minSingularValue hu]
      exact (inv_le_inv₀ hε hs_pos).mpr hsle

/-- Unit-vector characterization of the truncated pseudospectrum: $\lambda \in
\sigma_\varepsilon(\mathcal{H}_W)$ iff $0 < \varepsilon$
and there exists a unit vector $\xi \in W$ with
$\|(\lambda I - \mathcal{H}_W)\xi\|_{E_\psi} \le \varepsilon$. -/
theorem mem_truncatedPseudospectrum_iff_exists_norm_one (S : QNMSubspace M W) [NeZero M]
    {lam : ℂ} {ε : ℝ} :
    lam ∈ S.truncatedPseudospectrum ε ↔
      0 < ε ∧ ∃ x : W, ‖x‖ = 1 ∧ ‖lam • x - S.truncatedHamiltonianOp x‖ ≤ ε := by
  rw [S.mem_truncatedPseudospectrum_iff_minSingularValue_le]
  refine and_congr_right fun _ ↦ ?_
  let A : Matrix (Fin M) (Fin M) ℂ :=
    lam • (1 : Matrix (Fin M) (Fin M) ℂ) - S.truncatedHamiltonianMatrix
  have hiso (x : W) : ‖lam • x - S.truncatedHamiltonianOp x‖ =
      ‖A.toEuclideanLin (S.coordIso x)‖ := by
    rw [← S.coordIso.norm_map, map_sub, map_smul, S.coordIso_truncatedHamiltonianOp]
    congr 1
    dsimp only [A]
    rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, Matrix.toEuclideanLin,
      Matrix.toLpLin_one, LinearMap.id_apply]
  constructor
  · intro hsle
    have hfin : Module.finrank ℂ (EuclideanSpace ℂ (Fin M)) = M := finrank_euclideanSpace_fin
    let idx : Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin M))) :=
      ⟨M - 1, by rw [hfin]; exact Nat.sub_lt (NeZero.pos M) Nat.one_pos⟩
    let v : EuclideanSpace ℂ (Fin M) := A.toEuclideanLin.rightSingularBasis idx
    refine ⟨S.coordIso.symm v, ?_, ?_⟩
    · rw [LinearIsometryEquiv.norm_map]
      exact A.toEuclideanLin.rightSingularBasis.orthonormal.1 idx
    · rw [hiso, LinearIsometryEquiv.apply_symm_apply, LinearMap.norm_apply_rightSingularBasis]
      have hmin : A.toEuclideanLin.singularValues idx = A.minSingularValue := by
        rw [Matrix.minSingularValue_def, Fintype.card_fin]
      rw [hmin]
      exact hsle
  · rintro ⟨x, hx1, hxle⟩
    rw [hiso] at hxle
    have hmul := A.minSingularValue_mul_norm_le (S.coordIso x)
    rw [LinearIsometryEquiv.norm_map, hx1, mul_one] at hmul
    exact hmul.trans hxle

/-- The continuous-time Kreiss constant $\mathcal{K}(\mathcal{H}_W)$ of the truncated
Hamiltonian, defined via the rotated Hurwitz generator $A = -i H_W$ in
`PaperLib.Analysis.Matrix.TransientGrowth.Pseudospectrum`. -/
def truncatedKreissConst (S : QNMSubspace M W) : ℝ :=
  ((-Complex.I) • S.truncatedHamiltonianMatrix).kreissConst

/-- Spectrum characterization of $-i H_W$: every eigenvalue of $-i H_W$ has the form $-i \omega_n$
for some $n : \mathrm{Fin}\ M$. -/
theorem spectrum_neg_I_smul_truncatedHamiltonian (S : QNMSubspace M W) :
    spectrum ℂ ((-Complex.I) • S.truncatedHamiltonianMatrix) ⊆
      Set.range (fun n : Fin M ↦ -Complex.I * S.eigenfreq n) := by
  intro μ hμ
  have hdet : (μ • (1 : Matrix (Fin M) (Fin M) ℂ) -
      (-Complex.I) • S.truncatedHamiltonianMatrix).det = 0 := by
    simpa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
      isUnit_iff_ne_zero] using hμ
  have hconj : μ • (1 : Matrix (Fin M) (Fin M) ℂ) -
      (-Complex.I) • S.truncatedHamiltonianMatrix =
      S.changeOfBasisMatrix *
        (μ • (1 : Matrix (Fin M) (Fin M) ℂ) - (-Complex.I) • S.diagEigenfreqMatrix) *
        S.changeOfBasisMatrixInv := by
    unfold truncatedHamiltonianMatrix
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      S.changeOfBasisMatrix_mul_inv, Matrix.mul_smul, Matrix.smul_mul]
  have hdetU : S.changeOfBasisMatrix.det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp S.isUnit_changeOfBasisMatrix).ne_zero
  have hdetUinv : S.changeOfBasisMatrixInv.det ≠ 0 := right_ne_zero_of_mul_eq_one <| by
    rw [← Matrix.det_mul, S.changeOfBasisMatrix_mul_inv, Matrix.det_one]
  have hdiag : μ • (1 : Matrix (Fin M) (Fin M) ℂ) - (-Complex.I) • S.diagEigenfreqMatrix =
      Matrix.diagonal fun n ↦ μ - (-Complex.I * S.eigenfreq n) := by
    ext i j
    by_cases hij : i = j <;> simp [hij, diagEigenfreqMatrix]
  rw [hconj, Matrix.det_mul, Matrix.det_mul, hdiag, Matrix.det_diagonal] at hdet
  simp only [mul_eq_zero, hdetU, hdetUinv, false_or, or_false, Finset.prod_eq_zero_iff,
    Finset.mem_univ, true_and, sub_eq_zero] at hdet
  exact hdet.imp fun n hn ↦ hn.symm

private lemma hurwitz_neg_I_smul_truncatedHamiltonian (S : QNMSubspace M W)
    (hstable : ∀ n : Fin M, (S.eigenfreq n).im < 0) :
    ∀ μ ∈ spectrum ℂ ((-Complex.I) • S.truncatedHamiltonianMatrix), μ.re < 0 := by
  intro μ hμ
  obtain ⟨n, rfl⟩ := S.spectrum_neg_I_smul_truncatedHamiltonian hμ
  have hre : (-Complex.I * S.eigenfreq n).re = (S.eigenfreq n).im := by
    simp [Complex.mul_re]
  rw [hre]
  exact hstable n

private lemma norm_inv_neg_I_smul_sub_truncatedHamiltonian (S : QNMSubspace M W) (ω : ℂ) :
    ‖((-Complex.I * ω) • (1 : Matrix (Fin M) (Fin M) ℂ) -
        (-Complex.I) • S.truncatedHamiltonianMatrix)⁻¹‖ =
      ‖(ω • (1 : Matrix (Fin M) (Fin M) ℂ) - S.truncatedHamiltonianMatrix)⁻¹‖ := by
  let B : Matrix (Fin M) (Fin M) ℂ :=
    ω • (1 : Matrix (Fin M) (Fin M) ℂ) - S.truncatedHamiltonianMatrix
  have hsub : (-Complex.I * ω) • (1 : Matrix (Fin M) (Fin M) ℂ) -
      (-Complex.I) • S.truncatedHamiltonianMatrix = (-Complex.I) • B := by
    simp only [B, smul_sub, smul_smul]
  rw [hsub]
  change ‖((-Complex.I) • B)⁻¹‖ = ‖B⁻¹‖
  by_cases hu : IsUnit B
  · have hinv : ((-Complex.I) • B)⁻¹ = Complex.I • B⁻¹ := by
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)]
      simp
    rw [hinv, norm_smul, Complex.norm_I, one_mul]
  · have hdetB : B.det = 0 := by
      simpa [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] using hu
    rw [Matrix.nonsing_inv_apply_not_isUnit _ (by simp [Matrix.det_neg, hdetB]),
      Matrix.nonsing_inv_apply_not_isUnit _ (by simp [hdetB])]

/-- **Upper Half-Plane Kreiss Constant Formula**:
When all selected QNMs are modally decaying ($\forall n,\; \mathrm{Im}\,\omega_n < 0$), the
truncated Kreiss constant equals the upper half-plane matrix-resolvent supremum
$\mathcal{K}(\mathcal{H}_W) = \sup_{\mathrm{Im}\,\omega > 0} (\mathrm{Im}\,\omega)
\|(\omega I - H_W)^{-1}\|_2$. -/
theorem truncatedKreissConst_eq_sSup_im_mul_resolvent (S : QNMSubspace M W)
    (hstable : ∀ n : Fin M, (S.eigenfreq n).im < 0) :
    S.truncatedKreissConst =
      sSup ((fun ω : ℂ ↦
        ω.im * ‖(ω • (1 : Matrix (Fin M) (Fin M) ℂ) -
          S.truncatedHamiltonianMatrix)⁻¹‖) '' {ω : ℂ | 0 < ω.im}) := by
  have hbdd := Matrix.bddAbove_pseudospectralAbscissa_div_of_hurwitz
    ((-Complex.I) • S.truncatedHamiltonianMatrix)
    (S.hurwitz_neg_I_smul_truncatedHamiltonian hstable)
  rw [truncatedKreissConst, Matrix.kreissConst_eq_sSup_re_mul_l2_opNorm_inv _ hbdd]
  congr 1
  ext r
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨Complex.I * z, by simpa [Complex.mul_im] using hz, ?_⟩
    dsimp only
    have hneg : -Complex.I * (Complex.I * z) = z := by
      rw [← mul_assoc]; simp
    rw [← S.norm_inv_neg_I_smul_sub_truncatedHamiltonian (Complex.I * z), hneg,
      show (Complex.I * z).im = z.re by simp]
  · rintro ⟨ω, hω, rfl⟩
    refine ⟨-Complex.I * ω, by simpa [Complex.mul_re] using hω, ?_⟩
    dsimp only
    rw [show (-Complex.I * ω).re = ω.im by simp,
      S.norm_inv_neg_I_smul_sub_truncatedHamiltonian ω]

/-- **Upper Half-Plane Operator Kreiss Formula**:
When $\forall n,\; \mathrm{Im}\,\omega_n < 0$,
$\mathcal{K}(\mathcal{H}_W) = \sup_{\mathrm{Im}\,\omega > 0} (\mathrm{Im}\,\omega)
\|R(\omega; \mathcal{H}_W)\|_{E_\psi}$. -/
theorem truncatedKreissConst_eq_sSup_im_mul_resolventOp (S : QNMSubspace M W)
    (hstable : ∀ n : Fin M, (S.eigenfreq n).im < 0) :
    have _ : FiniteDimensional ℂ W := Module.Finite.of_basis S.qnmBasis
    S.truncatedKreissConst =
      sSup ((fun ω : ℂ ↦ ω.im * ‖(S.truncatedResolventOp ω).toContinuousLinearMap‖) ''
        {ω : ℂ | 0 < ω.im}) := by
  have _ : FiniteDimensional ℂ W := Module.Finite.of_basis S.qnmBasis
  rw [S.truncatedKreissConst_eq_sSup_im_mul_resolvent hstable]
  congr 1
  refine Set.image_congr fun ω hω ↦ ?_
  have hlam : ∀ n : Fin M, ω ≠ S.eigenfreq n := fun n h ↦ by
    have hlt := hstable n
    rw [← h] at hlt
    exact lt_asymm hω hlt
  rw [S.resolvent_opNorm_eq hlam]

/-- Upper half-plane lower bound on the Kreiss constant: for every $\omega$ with
$\mathrm{Im}\,\omega > 0$,
$(\mathrm{Im}\,\omega) \|(\omega I - H_W)^{-1}\|_2 \le \mathcal{K}(\mathcal{H}_W)$. -/
theorem im_mul_l2_opNorm_inv_le_truncatedKreissConst (S : QNMSubspace M W)
    (hstable : ∀ n : Fin M, (S.eigenfreq n).im < 0) {ω : ℂ} (hω : 0 < ω.im) :
    ω.im * ‖(ω • (1 : Matrix (Fin M) (Fin M) ℂ) - S.truncatedHamiltonianMatrix)⁻¹‖ ≤
      S.truncatedKreissConst := by
  have hre : (-Complex.I * ω).re = ω.im := by simp
  have hle := Matrix.re_mul_l2_opNorm_inv_le_kreissConst_of_hurwitz
    ((-Complex.I) • S.truncatedHamiltonianMatrix)
    (S.hurwitz_neg_I_smul_truncatedHamiltonian hstable)
    (hre.symm ▸ hω)
  rwa [hre, S.norm_inv_neg_I_smul_sub_truncatedHamiltonian ω] at hle

/-- The growth factor in $W$ (`paper.tex`, Section 3.4):
$G_W(\tau_{\mathrm{peak}}) \equiv \sup_{\tau \ge 0} G_W(\tau)$. -/
def growthFactor (S : QNMSubspace M W) : ℝ :=
  sSup (S.energyGrowthCurve '' Set.Ici 0)

/-- Definitional unfolding of `QNMSubspace.growthFactor`. -/
theorem growthFactor_def (S : QNMSubspace M W) :
    S.growthFactor = sSup (S.energyGrowthCurve '' Set.Ici 0) := by
  rfl

/-- Non-negativity of the growth factor $\sup_{\tau \ge 0} G_W(\tau) \ge 0$. -/
theorem growthFactor_nonneg (S : QNMSubspace M W) : 0 ≤ S.growthFactor :=
  Real.sSup_nonneg fun _ ⟨_, _, hw⟩ ↦ hw ▸ sq_nonneg _

private lemma bddAbove_energyGrowthCurve_Ici_of_hurwitz (S : QNMSubspace M W)
    (hstable : ∀ n : Fin M, (S.eigenfreq n).im < 0) :
    BddAbove (S.energyGrowthCurve '' Set.Ici 0) := by
  obtain ⟨hbdd, _⟩ := Matrix.kreissConst_le_sSup_l2_opNorm_exp_of_hurwitz
    ((-Complex.I) • S.truncatedHamiltonianMatrix)
    (S.hurwitz_neg_I_smul_truncatedHamiltonian hstable)
  obtain ⟨B, hB⟩ := hbdd
  refine ⟨max B 0 ^ 2, ?_⟩
  rintro _ ⟨τ, hτ, rfl⟩
  unfold energyGrowthCurve
  have hsmul : (τ : ℂ) • ((-Complex.I) • S.truncatedHamiltonianMatrix) =
      (-Complex.I * (τ : ℂ)) • S.truncatedHamiltonianMatrix := by
    rw [smul_smul, mul_comm]
  rw [← hsmul]
  exact pow_le_pow_left₀ (norm_nonneg _) ((hB ⟨τ, hτ, rfl⟩).trans (le_max_left B 0)) 2

/-- When all QNMs are modally decaying ($\forall n,\; \mathrm{Im}\,\omega_n < 0$), the energy
growth curve is bounded above by `S.growthFactor` for every $\tau \ge 0$. -/
theorem energyGrowthCurve_le_growthFactor_of_hurwitz (S : QNMSubspace M W)
    (hstable : ∀ n : Fin M, (S.eigenfreq n).im < 0) (τ : ℝ) (hτ : 0 ≤ τ) :
    S.energyGrowthCurve τ ≤ S.growthFactor :=
  le_csSup (S.bddAbove_energyGrowthCurve_Ici_of_hurwitz hstable) ⟨τ, hτ, rfl⟩

/-- **Kreiss Matrix Theorem for the Truncated Hamiltonian**:
When all $M$ selected QNMs are modally decaying ($\forall n,\; \mathrm{Im} \omega_n < 0$),
the Kreiss constant $\mathcal{K}(\mathcal{H}_W)$ bounds the peak transient energy growth curve from
below:
$\mathcal{K}^2(\mathcal{H}_W) \le \sup_{\tau \ge 0} G_W(\tau)$. -/
theorem kreissConst_sq_le_sSup_energyGrowthCurve (S : QNMSubspace M W)
    (hstable : ∀ n : Fin M, (S.eigenfreq n).im < 0) :
    S.truncatedKreissConst ^ 2 ≤ sSup (S.energyGrowthCurve '' Set.Ici 0) := by
  obtain ⟨_, hle⟩ := Matrix.kreissConst_le_sSup_l2_opNorm_exp_of_hurwitz
    ((-Complex.I) • S.truncatedHamiltonianMatrix)
    (S.hurwitz_neg_I_smul_truncatedHamiltonian hstable)
  have hK_nonneg : 0 ≤ S.truncatedKreissConst :=
    Matrix.kreissConst_nonneg ((-Complex.I) • S.truncatedHamiltonianMatrix)
  have hsmul_eq : ∀ τ : ℝ, (τ : ℂ) • ((-Complex.I) • S.truncatedHamiltonianMatrix) =
      (-Complex.I * (τ : ℂ)) • S.truncatedHamiltonianMatrix := fun τ ↦ by
    rw [smul_smul, mul_comm]
  have hbdd_sq := S.bddAbove_energyGrowthCurve_Ici_of_hurwitz hstable
  have hle_sqrt : sSup ((fun t : ℝ ↦
      ‖NormedSpace.exp ((t : ℂ) • ((-Complex.I) • S.truncatedHamiltonianMatrix))‖) ''
        Set.Ici 0) ≤
      Real.sqrt (sSup (S.energyGrowthCurve '' Set.Ici 0)) := by
    refine csSup_le ⟨_, (0 : ℝ), by simp, rfl⟩ ?_
    rintro _ ⟨τ, hτ, rfl⟩
    dsimp only
    rw [hsmul_eq τ]
    exact Real.le_sqrt_of_sq_le (le_csSup hbdd_sq ⟨τ, hτ, rfl⟩)
  have hsup_nonneg : 0 ≤ sSup (S.energyGrowthCurve '' Set.Ici 0) := S.growthFactor_nonneg
  exact (pow_le_pow_left₀ hK_nonneg (hle.trans hle_sqrt) 2).trans_eq (Real.sq_sqrt hsup_nonneg)

/-- **Kreiss Matrix Theorem in terms of `QNMSubspace.growthFactor`**:
when all $M$ selected QNMs are modally decaying ($\forall n,\; \mathrm{Im}\,\omega_n < 0$),
$\mathcal{K}^2(\mathcal{H}_W) \le G_W(\tau_{\mathrm{peak}})$. -/
theorem kreissConst_sq_le_growthFactor (S : QNMSubspace M W)
    (hstable : ∀ n : Fin M, (S.eigenfreq n).im < 0) :
    S.truncatedKreissConst ^ 2 ≤ S.growthFactor := by
  rw [growthFactor_def]
  exact S.kreissConst_sq_le_sSup_energyGrowthCurve hstable

/-- **Sufficient Condition for Transient Energy Growth (`\label{KMT}`, Section 3.5)**:
If all QNMs in $W$ are modally decaying ($\mathrm{Im} \omega_n < 0$) and the truncated
Kreiss constant satisfies $\mathcal{K}(\mathcal{H}_W) > 1$, then there exists a finite time
$\tau \ge 0$ at which the energy growth curve exceeds unity ($G_W(\tau) > 1$). -/
theorem exists_transient_growth_of_one_lt_kreissConst (S : QNMSubspace M W)
    (hstable : ∀ n : Fin M, (S.eigenfreq n).im < 0) (hK : 1 < S.truncatedKreissConst) :
    ∃ τ : ℝ, 0 ≤ τ ∧ 1 < S.energyGrowthCurve τ := by
  have h1 : 1 < S.truncatedKreissConst ^ 2 := one_lt_pow₀ hK (by decide)
  have hlt : 1 < sSup (S.energyGrowthCurve '' Set.Ici 0) :=
    h1.trans_le (S.kreissConst_sq_le_sSup_energyGrowthCurve hstable)
  by_contra hno
  push Not at hno
  have hle : sSup (S.energyGrowthCurve '' Set.Ici 0) ≤ 1 := by
    refine csSup_le ⟨S.energyGrowthCurve 0, 0, by simp, rfl⟩ ?_
    rintro _ ⟨τ, hτ, rfl⟩
    exact hno τ hτ
  linarith

/-! ### QNM Gram Matrix and Discretized Quadrature Cholesky Factorization -/

/-- The $M \times M$ QNM energy Gram matrix with entries
$(G_W)_{ij} = \langle \tilde{\xi}_i, \tilde{\xi}_j \rangle_{E_\psi}$ (Section 3.4). -/
def qnmGramMatrix (S : QNMSubspace M W) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.of fun i j ↦ ⟪S.tildeMode i, S.tildeMode j⟫_ℂ

/-- Definitional unfolding of `QNMSubspace.qnmGramMatrix`. -/
theorem qnmGramMatrix_def (S : QNMSubspace M W) :
    S.qnmGramMatrix = Matrix.of fun i j ↦ ⟪S.tildeMode i, S.tildeMode j⟫_ℂ := by
  rfl

/-- Entrywise evaluation of `QNMSubspace.qnmGramMatrix`. -/
@[simp]
theorem qnmGramMatrix_apply (S : QNMSubspace M W) (i j : Fin M) :
    S.qnmGramMatrix i j = ⟪S.tildeMode i, S.tildeMode j⟫_ℂ := by
  rfl

/-- Gram factorization $G_W = U_W^* U_W$ in terms of the Gram–Schmidt change-of-basis matrix
`S.changeOfBasisMatrix`. -/
theorem qnmGramMatrix_eq_conjTranspose_mul_changeOfBasisMatrix (S : QNMSubspace M W) :
    S.qnmGramMatrix = S.changeOfBasisMatrixᴴ * S.changeOfBasisMatrix := by
  ext i j
  rw [qnmGramMatrix_apply, ← S.coordIso.inner_map_map, Matrix.mul_apply]
  simp only [PiLp.inner_apply, RCLike.inner_apply, Matrix.conjTranspose_apply, RCLike.star_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hi : S.coordIso (S.tildeMode i) k = S.changeOfBasisMatrix k i :=
    congrFun (S.coordIso_tildeMode_ofLp i) k
  have hj : S.coordIso (S.tildeMode j) k = S.changeOfBasisMatrix k j :=
    congrFun (S.coordIso_tildeMode_ofLp j) k
  rw [hi, hj, mul_comm]

/-- Positive semidefiniteness of the QNM energy Gram matrix `S.qnmGramMatrix`. -/
theorem posSemidef_qnmGramMatrix (S : QNMSubspace M W) : S.qnmGramMatrix.PosSemidef := by
  rw [S.qnmGramMatrix_eq_conjTranspose_mul_changeOfBasisMatrix]
  exact Matrix.posSemidef_conjTranspose_mul_self S.changeOfBasisMatrix

/-- Energy inner product on $W$ expressed via the QNM Gram matrix `S.qnmGramMatrix`:
$\langle \sum_n c_{1,n} \tilde{\xi}_n, \sum_n c_{2,n} \tilde{\xi}_n \rangle =
\vec{c}_1^{\,*} G_W \vec{c}_2$. -/
theorem inner_sum_tildeMode_eq_qnmGramMatrix (S : QNMSubspace M W) (c₁ c₂ : Fin M → ℂ) :
    ⟪∑ n, c₁ n • S.tildeMode n, ∑ n, c₂ n • S.tildeMode n⟫_ℂ =
      ⟪WithLp.toLp 2 c₁, S.qnmGramMatrix.toEuclideanLin (WithLp.toLp 2 c₂)⟫_ℂ := by
  rw [← S.coordIso.inner_map_map]
  have hc1 : S.coordIso (∑ n, c₁ n • S.tildeMode n) =
      S.changeOfBasisMatrix.toEuclideanLin (WithLp.toLp 2 c₁) :=
    WithLp.ofLp_injective (p := 2) (S.coordIso_sum_tildeMode c₁)
  have hc2 : S.coordIso (∑ n, c₂ n • S.tildeMode n) =
      S.changeOfBasisMatrix.toEuclideanLin (WithLp.toLp 2 c₂) :=
    WithLp.ofLp_injective (p := 2) (S.coordIso_sum_tildeMode c₂)
  rw [hc1, hc2, S.qnmGramMatrix_eq_conjTranspose_mul_changeOfBasisMatrix,
    Matrix.mul_toEuclideanLin_apply]
  calc
    ⟪S.changeOfBasisMatrix.toEuclideanLin (WithLp.toLp 2 c₁),
        S.changeOfBasisMatrix.toEuclideanLin (WithLp.toLp 2 c₂)⟫_ℂ
        = ⟪S.changeOfBasisMatrixᴴᴴ.toEuclideanLin (WithLp.toLp 2 c₁),
            S.changeOfBasisMatrix.toEuclideanLin (WithLp.toLp 2 c₂)⟫_ℂ := by
      rw [Matrix.conjTranspose_conjTranspose]
    _ = ⟪WithLp.toLp 2 c₁, S.changeOfBasisMatrixᴴ.toEuclideanLin
          (S.changeOfBasisMatrix.toEuclideanLin (WithLp.toLp 2 c₂))⟫_ℂ :=
      (Matrix.inner_toEuclideanLin_eq_inner_conjTranspose
        S.changeOfBasisMatrixᴴ (WithLp.toLp 2 c₁) _).symm

end QNMSubspace

/-- Discretized quadrature norm via the canonical lower-triangular Cholesky factor
`F := hG.choleskyLower` (`paper.tex`, Section 3.4):
$\|F \vec{x}\|_2^2 = \mathrm{Re}(\vec{x}^* G \vec{x})$, where `F.IsLowerTriangular` and
`∀ i, 0 ≤ F i i`. -/
theorem norm_choleskyLower_apply_sq {N : ℕ} {G : Matrix (Fin N) (Fin N) ℂ}
    (hG : G.PosSemidef) (x : EuclideanSpace ℂ (Fin N)) :
    ‖hG.choleskyLower.toEuclideanLin x‖ ^ 2 = (⟪x, G.toEuclideanLin x⟫_ℂ).re := by
  have hsq := congrArg Complex.re (hG.norm_choleskyLower_toEuclideanLin_sq x)
  simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow, Complex.ofReal_re] at hsq
  exact hsq

/-- Discretized quadrature inner-product polarization via the canonical lower-triangular Cholesky
factor `F := hG.choleskyLower` (`paper.tex`, Section 3.4):
$(F \vec{x})^* (F \vec{y}) = \vec{x}^* G \vec{y}$, with `F.IsLowerTriangular` and
`∀ i, 0 ≤ F i i`. -/
theorem inner_choleskyLower_eq_inner_gram {N : ℕ} {G : Matrix (Fin N) (Fin N) ℂ}
    (hG : G.PosSemidef) (x y : EuclideanSpace ℂ (Fin N)) :
    ⟪hG.choleskyLower.toEuclideanLin x, hG.choleskyLower.toEuclideanLin y⟫_ℂ =
      ⟪x, G.toEuclideanLin y⟫_ℂ := by
  calc
    ⟪hG.choleskyLower.toEuclideanLin x, hG.choleskyLower.toEuclideanLin y⟫_ℂ
        = ⟪hG.choleskyLowerᴴᴴ.toEuclideanLin x, hG.choleskyLower.toEuclideanLin y⟫_ℂ := by
      rw [Matrix.conjTranspose_conjTranspose]
    _ = ⟪x, hG.choleskyLowerᴴ.toEuclideanLin (hG.choleskyLower.toEuclideanLin y)⟫_ℂ :=
      (Matrix.inner_toEuclideanLin_eq_inner_conjTranspose hG.choleskyLowerᴴ x _).symm
    _ = ⟪x, (hG.choleskyLowerᴴ * hG.choleskyLower).toEuclideanLin y⟫_ℂ := by
      rw [Matrix.mul_toEuclideanLin_apply]
    _ = ⟪x, G.toEuclideanLin y⟫_ℂ := by
      rw [hG.conjTranspose_choleskyLower_mul_self]

/-- Specialization of the Cholesky factorization (`Matrix.PosSemidef.choleskyLower`) to the QNM
Gram matrix `S.qnmGramMatrix`, relating the energy inner product on $W$ to the Euclidean inner
product of `F \vec{c}_1` and `F \vec{c}_2`. -/
theorem inner_sum_tildeMode_eq_choleskyLower {M : ℕ} {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (S : QNMSubspace M W) (c₁ c₂ : Fin M → ℂ) :
    let F := S.posSemidef_qnmGramMatrix.choleskyLower
    F.IsLowerTriangular ∧ (∀ i, 0 ≤ F i i) ∧
      ⟪∑ n, c₁ n • S.tildeMode n, ∑ n, c₂ n • S.tildeMode n⟫_ℂ =
        ⟪F.toEuclideanLin (WithLp.toLp 2 c₁), F.toEuclideanLin (WithLp.toLp 2 c₂)⟫_ℂ := by
  refine ⟨S.posSemidef_qnmGramMatrix.isLowerTriangular_choleskyLower,
    S.posSemidef_qnmGramMatrix.choleskyLower_diag_nonneg, ?_⟩
  rw [inner_choleskyLower_eq_inner_gram S.posSemidef_qnmGramMatrix,
    ← S.inner_sum_tildeMode_eq_qnmGramMatrix]

/-! ### Non-Normal Two-Mode Witness for Transient Growth -/

private lemma finTwo_norm_sq (x : EuclideanSpace ℂ (Fin 2)) :
    ‖x‖ ^ 2 = (x 0).re ^ 2 + (x 0).im ^ 2 + ((x 1).re ^ 2 + (x 1).im ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  ring

/-- Concrete non-normal $M = 2$ QNM subspace witness in $\mathbb{C}^2$ with unit non-orthogonal
modes $\tilde{\xi}_0 = (1, 0)$, $\tilde{\xi}_1 = (12/13, 5/13)$ and decaying eigenfrequencies
$\omega_0 = 1 - i/4$, $\omega_1 = -1 - i/4$. -/
def twoModeExampleSubspace : QNMSubspace 2 (EuclideanSpace ℂ (Fin 2)) where
  tildeMode := ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![(12 / 13 : ℂ), 5 / 13]]
  eigenfreq := ![1 - Complex.I / 4, -1 - Complex.I / 4]
  norm_tildeMode := by
    intro n
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [finTwo_norm_sq, one_pow]
    fin_cases n
    · simp
    · simp; norm_num
  linearIndependent := by
    rw [Fintype.linearIndependent_iff]
    intro c hc n
    have h0 : c 0 * 1 + c 1 * (12 / 13 : ℂ) = 0 := by
      have hc0 := congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x 0) hc
      simpa [Fin.sum_univ_two] using hc0
    have h1 : c 0 * 0 + c 1 * (5 / 13 : ℂ) = 0 := by
      have hc1 := congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x 1) hc
      simpa [Fin.sum_univ_two] using hc1
    have hc1 : c 1 = 0 := by
      have hmul : c 1 * (5 / 13 : ℂ) = 0 := by simpa using h1
      exact (mul_eq_zero.mp hmul).resolve_right (by norm_num)
    have hc0 : c 0 = 0 := by
      rw [hc1, mul_one, zero_mul, add_zero] at h0
      exact h0
    fin_cases n
    · exact hc0
    · exact hc1
  span_eq_top := by
    rw [Submodule.eq_top_iff']
    intro x
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨![x 0 - (12 / 5 : ℂ) * x 1, (13 / 5 : ℂ) * x 1], ?_⟩
    apply WithLp.ofLp_injective (p := 2)
    ext i
    fin_cases i <;> (simp [Fin.sum_univ_two]; ring)

@[simp]
theorem twoModeExampleSubspace_tildeMode_zero :
    twoModeExampleSubspace.tildeMode 0 = WithLp.toLp 2 ![(1 : ℂ), 0] := by
  rfl

@[simp]
theorem twoModeExampleSubspace_tildeMode_one :
    twoModeExampleSubspace.tildeMode 1 = WithLp.toLp 2 ![(12 / 13 : ℂ), 5 / 13] := by
  rfl

@[simp]
theorem twoModeExampleSubspace_eigenfreq_zero :
    twoModeExampleSubspace.eigenfreq 0 = 1 - Complex.I / 4 := by
  rfl

@[simp]
theorem twoModeExampleSubspace_eigenfreq_one :
    twoModeExampleSubspace.eigenfreq 1 = -1 - Complex.I / 4 := by
  rfl

/-- All modes of `twoModeExampleSubspace` are strictly modally decaying
($\mathrm{Im}\,\omega_n = -1/4 < 0$). -/
theorem twoModeExampleSubspace_modal_stable :
    ∀ n : Fin 2, (twoModeExampleSubspace.eigenfreq n).im < 0 := by
  intro n
  fin_cases n <;> simp

/-- Non-normality of `twoModeExampleSubspace` yields $\mathcal{K}(\mathcal{H}_W) > 1$ via the
upper half-plane resolvent at $\omega = i$ (`\|(i I - H_W)^{-1}\|_2^2 \ge 163856 / 42025 > 1`). -/
theorem one_lt_twoModeExampleSubspace_kreissConst :
    1 < twoModeExampleSubspace.truncatedKreissConst := by
  let v : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hv1 : ‖v‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [finTwo_norm_sq, one_pow]
    simp [v]
  have hv_exp : v = (-(12 / 5 : ℂ)) • twoModeExampleSubspace.tildeMode 0 +
      (13 / 5 : ℂ) • twoModeExampleSubspace.tildeMode 1 := by
    apply WithLp.ofLp_injective (p := 2)
    ext i
    fin_cases i <;> simp [v]
  have hinv0 : (Complex.I - twoModeExampleSubspace.eigenfreq 0)⁻¹ =
      ((-16 : ℂ) - 20 * Complex.I) / 41 := by
    refine inv_eq_of_mul_eq_one_right ?_
    apply Complex.ext <;> simp <;> norm_num
  have hinv1 : (Complex.I - twoModeExampleSubspace.eigenfreq 1)⁻¹ =
      ((16 : ℂ) - 20 * Complex.I) / 41 := by
    refine inv_eq_of_mul_eq_one_right ?_
    apply Complex.ext <;> simp <;> norm_num
  have hres_v : twoModeExampleSubspace.truncatedResolventOp Complex.I v =
      WithLp.toLp 2 ![(384 / 205 : ℂ), (16 / 41 : ℂ) - (20 / 41 : ℂ) * Complex.I] := by
    rw [hv_exp, map_add, map_smul, map_smul, QNMSubspace.truncatedResolventOp_tildeMode,
      QNMSubspace.truncatedResolventOp_tildeMode, hinv0, hinv1]
    apply WithLp.ofLp_injective (p := 2)
    ext i
    fin_cases i <;> apply Complex.ext <;> simp <;> norm_num
  have hnorm_res_sq : (163856 : ℝ) / 42025 =
      ‖twoModeExampleSubspace.truncatedResolventOp Complex.I v‖ ^ 2 := by
    rw [hres_v, finTwo_norm_sq]
    simp
    norm_num
  have hgt1 : 1 < ‖twoModeExampleSubspace.truncatedResolventOp Complex.I v‖ := by
    have hsq : 1 ^ 2 < ‖twoModeExampleSubspace.truncatedResolventOp Complex.I v‖ ^ 2 := by
      rw [← hnorm_res_sq]
      norm_num
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq
  have hlam : ∀ n : Fin 2, Complex.I ≠ twoModeExampleSubspace.eigenfreq n := by
    intro n h
    have hlt := twoModeExampleSubspace_modal_stable n
    rw [← h, Complex.I_im] at hlt
    linarith
  have hop_gt : 1 < ‖(Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      twoModeExampleSubspace.truncatedHamiltonianMatrix)⁻¹‖ := by
    rw [← twoModeExampleSubspace.resolvent_opNorm_eq hlam]
    have hle :=
      (twoModeExampleSubspace.truncatedResolventOp Complex.I).toContinuousLinearMap.le_opNorm v
    rw [hv1, mul_one] at hle
    exact hgt1.trans_le hle
  have hK := twoModeExampleSubspace.im_mul_l2_opNorm_inv_le_truncatedKreissConst
    twoModeExampleSubspace_modal_stable (ω := Complex.I) (by simp)
  rw [Complex.I_im, one_mul] at hK
  exact hop_gt.trans_le hK

/-- **Concrete Transient Growth Witness**:
Although `twoModeExampleSubspace` is strictly modally stable, there exist $\tau \ge 0$ and a
unit vector $x \in \mathbb{C}^2$ whose energy strictly exceeds unity at time $\tau$. -/
theorem exists_transient_growth_twoModeExampleSubspace :
    ∃ τ : ℝ, 0 ≤ τ ∧
      ∃ x : EuclideanSpace ℂ (Fin 2), ‖x‖ = 1 ∧
        1 < ‖twoModeExampleSubspace.truncatedPropagator τ x‖ ^ 2 := by
  obtain ⟨τ, hτ, hG⟩ := twoModeExampleSubspace.exists_transient_growth_of_one_lt_kreissConst
    twoModeExampleSubspace_modal_stable one_lt_twoModeExampleSubspace_kreissConst
  obtain ⟨x, hx1, hxG⟩ := twoModeExampleSubspace.exists_optimalPerturbation τ
  exact ⟨τ, hτ, x, hx1, hG.trans_eq hxG.symm⟩

end Papers.arxiv_2503_05871
