module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Grazioli, Yukuan Hu, Eric Cancès,
   "Critical point search and linear response theory for computing electronic excitation
   energies of molecular systems. Part I: General framework, application to Hartree-Fock and
   DFT", arXiv:2506.16420 (v2), https://arxiv.org/abs/2506.16420, DOI:
   https://doi.org/10.1063/5.0302841. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Analysis.Matrix.SymplecticEigenvalues
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.SymplecticGroup
public import Papers.arxiv_2506_16420.KahlerDynamics
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Fintype.Sort
import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import TauCeti.LinearAlgebra.SymplecticGroup

/-!
# Darboux Coordinates, Williamson Normal Form & Separable Hamiltonians (Section 2.4)

Formalization under standard Lean axioms of Darboux tangent frames, the `2n × 2n` Riemannian
Hessian block matrix, Williamson's normal form theorem, basis independence of symplectic
eigenvalues, harmonic-oscillator normal coordinates, and separable block-diagonal Hamiltonians
(`arXiv:2506.16420v2`, Section 2, lines 306–373).

## Main declarations

* `stdJ`, `IsSymplecticMatrix`, `darbouxVectors`, `darbouxOrthonormalBasis`.
* `hessianBlockMatrix`, `hessianBlockMatrix_eq_toMatrix`, `hessianBlockMatrix_posDef`.
* `williamson_posDef`, `williamson_frequencies_unique`, `williamson_symplecticEigenvalues_eq`,
  `hessian_symplectic_eigenvalues_basis_independent`.
* `harmonicOscillatorHam`, `gradient_harmonicOscillatorHam`, `harmonic_oscillator_normal_form`.
* `separable_hamiltonian_williamson`, `separable_hamiltonian_frequencies_eq`,
  `separable_hamiltonian_symplecticEigenvalues`.

## Source correspondence

* `LR_Kahler_v2.tex` (`arXiv:2506.16420v2`), Section 2
  (`\label{sec:Kahler}`, lines 306–373).

## Formalization Notes

None.
-/
public section
open Bundle Filter Matrix Set TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold MatrixOrder Topology
noncomputable section
namespace Papers.arxiv_2506_16420
section DarbouxAndWilliamson
/-- The standard `2n × 2n` skew-symmetric symplectic matrix
`J = \begin{pmatrix} 0 & I_n \\ -I_n & 0 \end{pmatrix}` (canonical `Matrix.symplecticJ n`). -/
abbrev stdJ (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := Matrix.symplecticJ n
theorem stdJ_def (n : ℕ) : stdJ n = Matrix.fromBlocks 0 1 (-1) 0 := Matrix.symplecticJ_def n
theorem stdJ_eq_neg_J (n : ℕ) : stdJ n = -Matrix.J (Fin n) ℝ := Matrix.symplecticJ_eq_neg_J n
theorem stdJ_transpose (n : ℕ) : (stdJ n)ᵀ = -stdJ n := Matrix.symplecticJ_transpose n
theorem stdJ_transpose_mul_self (n : ℕ) : (stdJ n)ᵀ * stdJ n = 1 := by
  rw [stdJ_transpose, neg_mul, Matrix.symplecticJ_mul_symplecticJ, neg_neg]
theorem stdJ_mul_self (n : ℕ) : stdJ n * stdJ n = -1 := Matrix.symplecticJ_mul_symplecticJ n
/-- A real `2n × 2n` matrix `S` is symplectic if `Sᵀ J S = J` where `J = stdJ n`. -/
def IsSymplecticMatrix (n : ℕ) (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) : Prop :=
  Sᵀ * stdJ n * S = stdJ n
theorem isSymplecticMatrix_def (n : ℕ) (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    IsSymplecticMatrix n S ↔ Sᵀ * stdJ n * S = stdJ n := Iff.rfl
@[simp, grind =] theorem isSymplecticMatrix_iff (n : ℕ)
    (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    IsSymplecticMatrix n S ↔ Sᵀ * stdJ n * S = stdJ n := Iff.rfl
theorem isSymplecticMatrix_iff_mem_symplecticGroup (n : ℕ)
    (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    IsSymplecticMatrix n S ↔ S ∈ Matrix.symplecticGroup (Fin n) ℝ :=
  (Matrix.mem_symplecticGroup_iff_transpose_mul_symplecticJ_mul).symm
theorem IsSymplecticMatrix.one (n : ℕ) : IsSymplecticMatrix n 1 := by simp [isSymplecticMatrix_iff]
theorem IsSymplecticMatrix.mul {n : ℕ} {S₁ S₂ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (h₁ : IsSymplecticMatrix n S₁) (h₂ : IsSymplecticMatrix n S₂) :
    IsSymplecticMatrix n (S₁ * S₂) := by
  rw [isSymplecticMatrix_iff_mem_symplecticGroup] at h₁ h₂ ⊢
  exact (Matrix.symplecticGroup (Fin n) ℝ).mul_mem h₁ h₂
theorem IsSymplecticMatrix.transpose {n : ℕ} {S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hS : IsSymplecticMatrix n S) : IsSymplecticMatrix n Sᵀ := by
  rw [isSymplecticMatrix_iff_mem_symplecticGroup] at hS ⊢; exact SymplecticGroup.transpose_mem hS
theorem IsSymplecticMatrix.inv {n : ℕ} {S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hS : IsSymplecticMatrix n S) : IsSymplecticMatrix n S⁻¹ := by
  rw [isSymplecticMatrix_iff_mem_symplecticGroup] at hS ⊢
  rw [SymplecticGroup.inv_eq_symplectic_inv S hS]
  exact (Matrix.symplecticGroup (Fin n) ℝ).mul_mem ((Matrix.symplecticGroup (Fin n) ℝ).mul_mem
    (SymplecticGroup.neg_mem (SymplecticGroup.J_mem (Fin n) ℝ))
    (SymplecticGroup.transpose_mem hS)) (SymplecticGroup.J_mem (Fin n) ℝ)
theorem IsSymplecticMatrix.isUnit {n : ℕ} {S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hS : IsSymplecticMatrix n S) : IsUnit S := by
  rw [isSymplecticMatrix_iff_mem_symplecticGroup] at hS
  exact (Matrix.isUnit_iff_isUnit_det S).mpr (SymplecticGroup.symplectic_det hS)
theorem IsSymplecticMatrix.det_eq_one {n : ℕ} {S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hS : IsSymplecticMatrix n S) : S.det = 1 := by
  rw [isSymplecticMatrix_iff_mem_symplecticGroup] at hS; exact SymplecticGroup.det_eq_one hS
section DarbouxBasis
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
/-- The Darboux real family `(u_1, \dots, u_n, -J u_1, \dots, -J u_n)`. -/
@[expose] def darbouxVectors {n : ℕ} (J : AlmostComplexStructure V) (u : Fin n → V) :
    (Fin n ⊕ Fin n) → V := Sum.elim u (fun j ↦ -J (u j))
@[simp] theorem darbouxVectors_inl {n : ℕ} (J : AlmostComplexStructure V) (u : Fin n → V)
    (j : Fin n) : darbouxVectors J u (Sum.inl j) = u j := rfl
@[simp] theorem darbouxVectors_inr {n : ℕ} (J : AlmostComplexStructure V) (u : Fin n → V)
    (j : Fin n) : darbouxVectors J u (Sum.inr j) = -J (u j) := rfl
/-- Orthonormality of `(u_1, \dots, u_n, -J u_1, \dots, -J u_n)` for `g`. -/
theorem orthonormal_darbouxVectors {n : ℕ} (omegaForm : SymplecticForm V)
    (J : AlmostComplexStructure V) (hg : ∀ v w : V, ⟪v, w⟫_ℝ = kahlerMetric omegaForm J v w)
    (u : Fin n → V)
    (hu : ∀ j k : Fin n, kahlerHermitian omegaForm J (u j) (u k) = if j = k then 1 else 0) :
    Orthonormal ℝ (darbouxVectors J u) := by
  have hcompat : omegaForm.Compatible J := SymplecticForm.Compatible.of_tames
    (omegaForm.invariant_of_apply_apply_eq_inner (fun v w ↦ (hg v w).symm))
    (fun v hv ↦ by rw [← kahlerMetric_apply, ← hg v v]; exact real_inner_self_pos.mpr hv)
  have hu_re : ∀ j k : Fin n, ⟪u j, u k⟫_ℝ = if j = k then 1 else 0 := fun j k ↦ by
    rw [hg, ← kahlerHermitian_re, hu j k]; split_ifs <;> simp
  have hu_im : ∀ j k : Fin n, omegaForm (u j) (u k) = 0 := fun j k ↦ by
    rw [← kahlerHermitian_im, hu j k]; split_ifs <;> simp
  rw [orthonormal_iff_ite]; rintro (j | j) (k | k)
  · simp [hu_re j k]
  · simp only [darbouxVectors_inl, darbouxVectors_inr, inner_neg_right, reduceCtorEq, ↓reduceIte]
    rw [hg, ← symplecticForm_eq_neg_kahlerMetric_right, hu_im j k]
  · simp only [darbouxVectors_inr, darbouxVectors_inl, real_inner_comm, inner_neg_right,
      reduceCtorEq, ↓reduceIte]
    rw [hg, ← symplecticForm_eq_neg_kahlerMetric_right, hu_im k j]
  · simp only [darbouxVectors_inr, inner_neg_left, inner_neg_right, neg_neg, Sum.inr.injEq]
    rw [hg, kahlerMetric_invariant hcompat, ← hg, hu_re j k]
/-- The Darboux orthonormal basis of a `2n`-dimensional compatible Hermitian space. -/
@[irreducible] def darbouxOrthonormalBasis {n : ℕ} [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ
  V = 2 * n)
    (omegaForm : SymplecticForm V) (J : AlmostComplexStructure V)
    (hg : ∀ v w : V, ⟪v, w⟫_ℝ = kahlerMetric omegaForm J v w) (u : Fin n → V)
    (hu : ∀ j k : Fin n, kahlerHermitian omegaForm J (u j) (u k) = if j = k then 1 else 0) :
    OrthonormalBasis (Fin n ⊕ Fin n) ℝ V :=
  let hon := orthonormal_darbouxVectors omegaForm J hg u hu
  let bas := basisOfLinearIndependentOfCardEqFinrank' (darbouxVectors J u) hon.linearIndependent
    (by simp only [Fintype.card_sum, Fintype.card_fin, hdim, two_mul])
  bas.toOrthonormalBasis (by
    dsimp only [bas]; rw [coe_basisOfLinearIndependentOfCardEqFinrank']; exact hon)
@[simp] theorem coe_darbouxOrthonormalBasis {n : ℕ} [FiniteDimensional ℝ V]
    (hdim : Module.finrank ℝ V = 2 * n) (omegaForm : SymplecticForm V)
    (J : AlmostComplexStructure V) (hg : ∀ v w : V, ⟪v, w⟫_ℝ = kahlerMetric omegaForm J v w)
    (u : Fin n → V)
    (hu : ∀ j k : Fin n, kahlerHermitian omegaForm J (u j) (u k) = if j = k then 1 else 0) :
    ⇑(darbouxOrthonormalBasis hdim omegaForm J hg u hu) = darbouxVectors J u := by
  unfold darbouxOrthonormalBasis
  rw [Module.Basis.coe_toOrthonormalBasis, coe_basisOfLinearIndependentOfCardEqFinrank']
private lemma darbouxOrthonormalBasis_repr {n : ℕ} [FiniteDimensional ℝ V]
    (hdim : Module.finrank ℝ V = 2 * n) (omegaForm : SymplecticForm V)
    (J : AlmostComplexStructure V) (hg : ∀ v w : V, ⟪v, w⟫_ℝ = kahlerMetric omegaForm J v w)
    (u : Fin n → V)
    (hu : ∀ j k : Fin n, kahlerHermitian omegaForm J (u j) (u k) = if j = k then 1 else 0)
    (v : V) (r : Fin n ⊕ Fin n) :
    (darbouxOrthonormalBasis hdim omegaForm J hg u hu).toBasis.repr v r =
      ⟪darbouxVectors J u r, v⟫_ℝ := by
  change ((darbouxOrthonormalBasis hdim omegaForm J hg u hu).repr v) r = _
  rw [OrthonormalBasis.repr_apply_apply, coe_darbouxOrthonormalBasis]
/-- In the Darboux orthonormal basis, `J` is represented by `stdJ n`. -/
theorem toMatrix_almostComplex_darbouxOrthonormalBasis {n : ℕ} [FiniteDimensional ℝ V]
    (hdim : Module.finrank ℝ V = 2 * n) (omegaForm : SymplecticForm V)
    (J : AlmostComplexStructure V) (hg : ∀ v w : V, ⟪v, w⟫_ℝ = kahlerMetric omegaForm J v w)
    (u : Fin n → V)
    (hu : ∀ j k : Fin n, kahlerHermitian omegaForm J (u j) (u k) = if j = k then 1 else 0) :
    let b := darbouxOrthonormalBasis hdim omegaForm J hg u hu
    LinearMap.toMatrix b.toBasis b.toBasis J.toLinearMap = stdJ n := by
  intro b; ext r c
  rw [LinearMap.toMatrix_apply, darbouxOrthonormalBasis_repr]; erw [coe_darbouxOrthonormalBasis]
  have hon := orthonormal_darbouxVectors omegaForm J hg u hu
  rcases r with i | i <;> rcases c with j | j
  · change ⟪darbouxVectors J u (Sum.inl i), J (u j)⟫_ℝ = stdJ n (Sum.inl i) (Sum.inl j)
    rw [show J (u j) = -darbouxVectors J u (Sum.inr j) by simp, inner_neg_right,
      orthonormal_iff_ite.mp hon (Sum.inl i) (Sum.inr j)]; simp [stdJ_def]
  · change ⟪darbouxVectors J u (Sum.inl i), J (-J (u j))⟫_ℝ = stdJ n (Sum.inl i) (Sum.inr j)
    rw [map_neg, J.apply_apply, neg_neg]
    simpa [stdJ_def, Matrix.one_apply] using orthonormal_iff_ite.mp hon (Sum.inl i) (Sum.inl j)
  · change ⟪darbouxVectors J u (Sum.inr i), J (u j)⟫_ℝ = stdJ n (Sum.inr i) (Sum.inl j)
    rw [show J (u j) = -darbouxVectors J u (Sum.inr j) by simp, inner_neg_right,
      orthonormal_iff_ite.mp hon (Sum.inr i) (Sum.inr j)]; simp [stdJ_def, Matrix.one_apply]
  · change ⟪darbouxVectors J u (Sum.inr i), J (-J (u j))⟫_ℝ = stdJ n (Sum.inr i) (Sum.inr j)
    rw [map_neg, J.apply_apply, neg_neg]
    simpa [stdJ_def] using orthonormal_iff_ite.mp hon (Sum.inr i) (Sum.inl j)
end DarbouxBasis
section ManifoldHessianMatrix
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 V (fun x : M ↦ TangentSpace I x)]
variable (I) in
/-- The `2n × 2n` real block Hessian matrix `\mathfrak{H}_\star^{\mathrm{LR}}` of `E` at `x_0`. -/
def hessianBlockMatrix {n : ℕ} (J : SmoothAlmostComplexStructure I M)
    (E : M → ℝ) (x₀ : M) (u : Fin n → TangentSpace I x₀) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  let _ : IsManifold I 2 M := IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)
  Matrix.fromBlocks (Matrix.of fun j k ↦ hessian I E x₀ (u j) (u k))
    (Matrix.of fun j k ↦ hessian I E x₀ (u j) (-J x₀ (u k)))
    (Matrix.of fun j k ↦ hessian I E x₀ (-J x₀ (u j)) (u k))
    (Matrix.of fun j k ↦ hessian I E x₀ (-J x₀ (u j)) (-J x₀ (u k)))
theorem hessianBlockMatrix_apply {n : ℕ} (J : SmoothAlmostComplexStructure I M)
    (E : M → ℝ) (x₀ : M) (u : Fin n → TangentSpace I x₀) (a c : Fin n ⊕ Fin n) :
    hessianBlockMatrix I J E x₀ u a c =
      (let _ : IsManifold I 2 M := IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)
       hessian I E x₀ (darbouxVectors (J.almostComplexStructureAt x₀) u a)
         (darbouxVectors (J.almostComplexStructureAt x₀) u c)) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)
  rcases a with j | j <;> rcases c with k | k <;> simp [hessianBlockMatrix, darbouxVectors]
/-- `hessianBlockMatrix` is the matrix of `hessianOperator I E x₀` in the Darboux basis. -/
theorem hessianBlockMatrix_eq_toMatrix {n : ℕ} {x₀ : M}
    (hdim : Module.finrank ℝ (TangentSpace I x₀) = 2 * n)
    (omegaForm : SmoothTwoForm I M) (J : SmoothAlmostComplexStructure I M)
    (hcompat : ∀ x u v, ⟪u, v⟫_ℝ = omegaForm.eval₂ x u (J x v))
    (E : M → ℝ) (hE : ContMDiffAt I 𝓘(ℝ) 2 E x₀) (u : Fin n → TangentSpace I x₀)
    (hu : ∀ j k : Fin n, kahlerHermitian
        ((SmoothTwoForm.compatible_of_inner_eq hcompat).isNondegenerate.symplecticFormAt x₀)
        (J.almostComplexStructureAt x₀) (u j) (u k) = if j = k then 1 else 0) :
    let hnd := (SmoothTwoForm.compatible_of_inner_eq hcompat).isNondegenerate
    let b := darbouxOrthonormalBasis hdim (hnd.symplecticFormAt x₀) (J.almostComplexStructureAt x₀)
      (fun v w ↦ by simpa [kahlerMetric_apply] using hcompat x₀ v w) u hu
    hessianBlockMatrix I J E x₀ u =
      LinearMap.toMatrix b.toBasis b.toBasis (hessianOperator I E x₀).toLinearMap := by
  intro hnd b
  let _ : IsManifold I 2 M := IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)
  ext r c
  rw [hessianBlockMatrix_apply, LinearMap.toMatrix_apply, darbouxOrthonormalBasis_repr]
  dsimp only [b]; rw [OrthonormalBasis.coe_toBasis, coe_darbouxOrthonormalBasis]
  exact (inner_hessianOperator_right hE _ _).symm
/-- Symmetry of `hessianBlockMatrix`: `\mathfrak{H}_\star^{\mathrm{LR}}` is real symmetric. -/
theorem hessianBlockMatrix_isHermitian {n : ℕ} (J : SmoothAlmostComplexStructure I M)
    (E : M → ℝ) (x₀ : M) (hE : ContMDiffAt I 𝓘(ℝ) 2 E x₀) (u : Fin n → TangentSpace I x₀) :
    (hessianBlockMatrix I J E x₀ u).IsHermitian := by
  let _ : IsManifold I 2 M := IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)
  ext r c; simp only [Matrix.conjTranspose_apply, star_trivial, hessianBlockMatrix_apply]
  exact hessian_symm x₀ hE _ _
/-- Positive definiteness of `hessianBlockMatrix` at a strict local minimizer. -/
theorem hessianBlockMatrix_posDef {n : ℕ} {x₀ : M}
    (hdim : Module.finrank ℝ (TangentSpace I x₀) = 2 * n)
    (omegaForm : SmoothTwoForm I M) (J : SmoothAlmostComplexStructure I M)
    (hcompat : ∀ x u v, ⟪u, v⟫_ℝ = omegaForm.eval₂ x u (J x v))
    (E : M → ℝ) (hE : ContMDiffAt I 𝓘(ℝ) 2 E x₀)
    (hpos : ∀ v : TangentSpace I x₀, v ≠ 0 →
      let _ : IsManifold I 2 M := IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide);
        0 < hessian I E x₀ v v)
    (u : Fin n → TangentSpace I x₀)
    (hu : ∀ j k : Fin n, kahlerHermitian
        ((SmoothTwoForm.compatible_of_inner_eq hcompat).isNondegenerate.symplecticFormAt x₀)
        (J.almostComplexStructureAt x₀) (u j) (u k) = if j = k then 1 else 0) :
    (hessianBlockMatrix I J E x₀ u).PosDef := by
  let _ : IsManifold I 2 M := IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)
  let hnd := (SmoothTwoForm.compatible_of_inner_eq hcompat).isNondegenerate
  let b := darbouxOrthonormalBasis hdim (hnd.symplecticFormAt x₀) (J.almostComplexStructureAt x₀)
    (fun v w ↦ by simpa [kahlerMetric_apply] using hcompat x₀ v w) u hu
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (hessianBlockMatrix_isHermitian J E x₀ hE u)
    fun y hy ↦ ?_
  let v : TangentSpace I x₀ := ∑ a, y a • b a
  have hv_ne : v ≠ 0 := by
    intro hv0; apply hy; ext a
    have ha := congrArg (fun w ↦ b.toBasis.repr w a) hv0
    rcases a with i | i <;> simpa [v, map_sum, map_smul, Fintype.sum_sum_type] using ha
  have hquad : star y ⬝ᵥ (hessianBlockMatrix I J E x₀ u *ᵥ y) = hessian I E x₀ v v := by
    rw [(inner_hessianOperator_left E x₀ v v).symm]
    simp only [dotProduct, Matrix.mulVec, star_trivial, v, map_sum, map_smul, sum_inner,
      inner_sum, real_inner_smul_left, real_inner_smul_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    rw [hessianBlockMatrix_apply, ← coe_darbouxOrthonormalBasis hdim (hnd.symplecticFormAt x₀)
      (J.almostComplexStructureAt x₀)
      (fun v w ↦ by simpa [kahlerMetric_apply] using hcompat x₀ v w) u hu,
      ← inner_hessianOperator_left, hessianOperator_symm hE (b a) (b c), real_inner_comm]; ring
  rw [hquad]; exact hpos v hv_ne
end ManifoldHessianMatrix
section WilliamsonTheorem
private lemma spd_sqrt_props {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.PosDef) : (CFC.sqrt A).PosDef ∧ (CFC.sqrt A)ᵀ = CFC.sqrt A ∧
      CFC.sqrt A * CFC.sqrt A = A ∧ IsUnit (CFC.sqrt A).det ∧ (CFC.sqrt A)⁻¹ * CFC.sqrt A = 1 ∧
      CFC.sqrt A * (CFC.sqrt A)⁻¹ = 1 ∧ ((CFC.sqrt A)⁻¹)ᵀ = (CFC.sqrt A)⁻¹ := by
  have hpos := Matrix.isStrictlyPositive_iff_posDef.mp (IsStrictlyPositive.sqrt A
    hA.isStrictlyPositive)
  have hsym : (CFC.sqrt A)ᵀ = CFC.sqrt A := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
  have hsq := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hpos.isUnit
  exact ⟨hpos, hsym, hsq, hdet, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_nonsing_inv _ hdet,
    by rw [Matrix.transpose_nonsing_inv, hsym]⟩
/-- **Williamson's Symplectic Normal Form Theorem**: for any real symmetric positive-definite
`2n × 2n` matrix `M`, there exist a symplectic matrix `S` and a monotone strictly positive
frequency vector `freqs : Fin n → ℝ` such that
`Sᵀ M S = \mathrm{blockDiag}(\mathrm{diag}(\mathrm{freqs}), \mathrm{diag}(\mathrm{freqs}))`. -/
theorem williamson_posDef (n : ℕ) {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hM : M.PosDef) : ∃ (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (freqs : Fin n → ℝ),
      IsSymplecticMatrix n S ∧ Monotone freqs ∧ (∀ i, 0 < freqs i) ∧
        Sᵀ * M * S = Matrix.fromBlocks (Matrix.diagonal freqs) 0 0 (Matrix.diagonal freqs) := by
  obtain ⟨S, hS, freqs, hpos, hmono, hdiag⟩ := Matrix.PosDef.exists_williamsonDiag hM
  exact ⟨S, freqs, (isSymplecticMatrix_iff_mem_symplecticGroup n S).mpr hS, hmono, hpos,
    hdiag.trans (Matrix.williamsonDiag_def freqs)⟩
/-- **Uniqueness of Williamson Symplectic Eigenvalues**: for any real symmetric positive-definite
`2n × 2n` matrix `M`, the monotone positive frequency vector `freqs : Fin n → ℝ` in Williamson's
normal form is uniquely determined by `M`. -/
theorem williamson_frequencies_unique (n : ℕ) {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (_hM : M.PosDef) {S₁ S₂ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    {freqs₁ freqs₂ : Fin n → ℝ}
    (hS₁ : IsSymplecticMatrix n S₁) (hω₁_mono : Monotone freqs₁) (hω₁_pos : ∀ i, 0 < freqs₁ i)
    (hdiag₁ : S₁ᵀ * M * S₁ =
      Matrix.fromBlocks (Matrix.diagonal freqs₁) 0 0 (Matrix.diagonal freqs₁))
    (hS₂ : IsSymplecticMatrix n S₂) (hω₂_mono : Monotone freqs₂) (hω₂_pos : ∀ i, 0 < freqs₂ i)
    (hdiag₂ : S₂ᵀ * M * S₂ =
      Matrix.fromBlocks (Matrix.diagonal freqs₂) 0 0 (Matrix.diagonal freqs₂)) :
    freqs₁ = freqs₂ :=
  Matrix.williamsonDiag_unique
    ((isSymplecticMatrix_iff_mem_symplecticGroup n S₁).mp hS₁)
    ((isSymplecticMatrix_iff_mem_symplecticGroup n S₂).mp hS₂)
    hω₁_pos hω₂_pos hω₁_mono hω₂_mono
    (hdiag₁.trans (Matrix.williamsonDiag_def freqs₁).symm)
    (hdiag₂.trans (Matrix.williamsonDiag_def freqs₂).symm)
/-- **Basis Independence of the Symplectic Eigenvalues of `\mathrm{Hess} E(x_\star)`**:
any two complex orthonormal bases of `T_{x_\star} \mathcal{M}` produce the same Williamson
symplectic eigenvalues. -/
theorem hessian_symplectic_eigenvalues_basis_independent
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 V (fun x : M ↦ TangentSpace I x)]
    {n : ℕ} {x₀ : M} (hdim : Module.finrank ℝ (TangentSpace I x₀) = 2 * n)
    (omegaForm : SmoothTwoForm I M) (J : SmoothAlmostComplexStructure I M)
    (hcompat : ∀ x u v, ⟪u, v⟫_ℝ = omegaForm.eval₂ x u (J x v))
    (E : M → ℝ) (hE : ContMDiffAt I 𝓘(ℝ) 2 E x₀)
    (hpos : ∀ v : TangentSpace I x₀, v ≠ 0 →
      let _ : IsManifold I 2 M := IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide);
        0 < hessian I E x₀ v v)
    (u₁ u₂ : Fin n → TangentSpace I x₀)
    (hu₁ : ∀ j k : Fin n, kahlerHermitian
        ((SmoothTwoForm.compatible_of_inner_eq hcompat).isNondegenerate.symplecticFormAt x₀)
        (J.almostComplexStructureAt x₀) (u₁ j) (u₁ k) = if j = k then 1 else 0)
    (hu₂ : ∀ j k : Fin n, kahlerHermitian
        ((SmoothTwoForm.compatible_of_inner_eq hcompat).isNondegenerate.symplecticFormAt x₀)
        (J.almostComplexStructureAt x₀) (u₂ j) (u₂ k) = if j = k then 1 else 0)
    {S₁ S₂ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} {freqs₁ freqs₂ : Fin n → ℝ}
    (hS₁ : IsSymplecticMatrix n S₁) (hω₁_mono : Monotone freqs₁) (hω₁_pos : ∀ i, 0 < freqs₁ i)
    (hdiag₁ : S₁ᵀ * hessianBlockMatrix I J E x₀ u₁ * S₁ =
      Matrix.fromBlocks (Matrix.diagonal freqs₁) 0 0 (Matrix.diagonal freqs₁))
    (hS₂ : IsSymplecticMatrix n S₂) (hω₂_mono : Monotone freqs₂) (hω₂_pos : ∀ i, 0 < freqs₂ i)
    (hdiag₂ : S₂ᵀ * hessianBlockMatrix I J E x₀ u₂ * S₂ =
      Matrix.fromBlocks (Matrix.diagonal freqs₂) 0 0 (Matrix.diagonal freqs₂)) :
    freqs₁ = freqs₂ := by
  let _ : IsManifold I 2 M := IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)
  let hnd := (SmoothTwoForm.compatible_of_inner_eq hcompat).isNondegenerate
  let ω₀ := hnd.symplecticFormAt x₀; let J₀ := J.almostComplexStructureAt x₀
  have hg₀ : ∀ v w : TangentSpace I x₀, ⟪v, w⟫_ℝ = kahlerMetric ω₀ J₀ v w :=
    fun v w ↦ by simpa [ω₀, J₀, kahlerMetric_apply] using hcompat x₀ v w
  let b₁ := darbouxOrthonormalBasis hdim ω₀ J₀ hg₀ u₁ hu₁
  let b₂ := darbouxOrthonormalBasis hdim ω₀ J₀ hg₀ u₂ hu₂
  let P : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := Matrix.of fun a c ↦ ⟪b₁ a, b₂ c⟫_ℝ
  have hexpand : ∀ (b : OrthonormalBasis (Fin n ⊕ Fin n) ℝ (TangentSpace I x₀))
      (v : TangentSpace I x₀), v = ∑ k, ⟪b k, v⟫_ℝ • b k := fun b v ↦ by
    apply ext_inner_left ℝ; intro w; rw [inner_sum, ← b.repr.inner_map_map w v, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [real_inner_smul_right, RCLike.inner_apply, conj_trivial]
    simp only [OrthonormalBasis.repr_apply_apply]; rw [real_inner_comm (b k) w]
  have hPTP : Pᵀ * P = 1 := by
    ext a c
    have h1 : (Pᵀ * P) a c = ⟪b₂ a, b₂ c⟫_ℝ := by
      rw [← b₁.repr.inner_map_map (b₂ a) (b₂ c), PiLp.inner_apply]
      simp [Matrix.mul_apply, P, b₁.repr_apply_apply, mul_comm]
    rw [h1, orthonormal_iff_ite.mp b₂.orthonormal a c, Matrix.one_apply]
  have hP_symp : IsSymplecticMatrix n P := by
    rw [isSymplecticMatrix_iff]
    have hPJ : P * stdJ n = stdJ n * P := by
      have hJ₁ := toMatrix_almostComplex_darbouxOrthonormalBasis hdim ω₀ J₀ hg₀ u₁ hu₁
      have hJ₂ := toMatrix_almostComplex_darbouxOrthonormalBasis hdim ω₀ J₀ hg₀ u₂ hu₂
      have hskew : ∀ u v : TangentSpace I x₀, ⟪u, J₀ v⟫_ℝ = -⟪J₀ u, v⟫_ℝ := fun u v ↦ by
        rw [hg₀ u (J₀ v), kahlerMetric_apply, J₀.apply_apply,
          real_inner_comm, hg₀ v (J₀ u), kahlerMetric_apply, J₀.apply_apply]
        change (ω₀.toBilinForm u) (-v) = -(ω₀.toBilinForm v) (-u)
        rw [map_neg, map_neg, neg_inj]; exact symplecticForm_antisymm ω₀ u v
      have hJb : ∀ (u : Fin n → TangentSpace I x₀)
          (hu : ∀ j k, kahlerHermitian ω₀ J₀ (u j) (u k) = if j = k then 1 else 0),
          let b := darbouxOrthonormalBasis hdim ω₀ J₀ hg₀ u hu
          LinearMap.toMatrix b.toBasis b.toBasis J₀.toLinearMap = stdJ n →
          ∀ c, J₀ (darbouxOrthonormalBasis hdim ω₀ J₀ hg₀ u hu c) =
            ∑ k, stdJ n k c • darbouxOrthonormalBasis hdim ω₀ J₀ hg₀ u hu k := by
        intro u hu b hJb c
        conv_lhs => rw [hexpand b (J₀ (b c))]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hk := congrArg (fun M ↦ M k c) hJb
        simp only [LinearMap.toMatrix_apply] at hk
        rw [← hk]; congr 1
        exact (b.repr_apply_apply (J₀ (b c)) k).symm
      ext a c
      have lhs_eq : ⟪b₁ a, J₀ (b₂ c)⟫_ℝ = (P * stdJ n) a c := by
        rw [hJb u₂ hu₂ hJ₂ c, inner_sum]
        simp only [Matrix.mul_apply, real_inner_smul_right, P, Matrix.of_apply, mul_comm]
        change ∑ x, stdJ n x c * ⟪b₁ a, b₂ x⟫_ℝ = ∑ j, stdJ n j c * ⟪b₁ a, b₂ j⟫_ℝ; rfl
      have rhs_eq : -⟪J₀ (b₁ a), b₂ c⟫_ℝ = (stdJ n * P) a c := by
        rw [hJb u₁ hu₁ hJ₁ a, sum_inner, ← Finset.sum_neg_distrib]
        simp only [Matrix.mul_apply, real_inner_smul_left, P]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        have hJT : stdJ n a l = -stdJ n l a := by
          have h := congrArg (fun M ↦ M a l) (stdJ_transpose n)
          simp only [Matrix.transpose_apply, Matrix.neg_apply] at h; linarith
        rw [hJT, neg_mul]; rfl
      rw [← lhs_eq, ← rhs_eq, hskew]
    calc Pᵀ * stdJ n * P = Pᵀ * (P * stdJ n) := by rw [Matrix.mul_assoc, hPJ]
      _ = (Pᵀ * P) * stdJ n := by rw [← Matrix.mul_assoc]
      _ = stdJ n := by rw [hPTP, Matrix.one_mul]
  have hM_cong : hessianBlockMatrix I J E x₀ u₂ = Pᵀ * hessianBlockMatrix I J E x₀ u₁ * P := by
    have hb₁_coe := coe_darbouxOrthonormalBasis hdim ω₀ J₀ hg₀ u₁ hu₁
    have hb₂_coe := coe_darbouxOrthonormalBasis hdim ω₀ J₀ hg₀ u₂ hu₂
    ext a c
    have hL : hessianBlockMatrix I J E x₀ u₂ a c = ⟪hessianOperator I E x₀ (b₂ a), b₂ c⟫_ℝ := by
      rw [hessianBlockMatrix_apply, ← congrFun hb₂_coe a, ← congrFun hb₂_coe c,
        ← inner_hessianOperator_left]
    rw [hL, hexpand b₁ (b₂ a), hexpand b₁ (b₂ c), map_sum, sum_inner]
    simp only [map_smul, inner_sum, real_inner_smul_left, real_inner_smul_right]
    rw [Finset.sum_comm]; simp only [Matrix.mul_apply, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hE1 : hessianBlockMatrix I J E x₀ u₁ l m = ⟪hessianOperator I E x₀ (b₁ l), b₁ m⟫_ℝ := by
      rw [hessianBlockMatrix_apply, ← congrFun hb₁_coe l, ← congrFun hb₁_coe m,
        ← inner_hessianOperator_left]
    rw [hE1]; dsimp only [P]; simp only [Matrix.of_apply]; ring
  have hM₁_pos := hessianBlockMatrix_posDef hdim omegaForm J hcompat E hE hpos u₁ hu₁
  have hdiag₂' : (P * S₂)ᵀ * hessianBlockMatrix I J E x₀ u₁ * (P * S₂) =
      Matrix.fromBlocks (Matrix.diagonal freqs₂) 0 0 (Matrix.diagonal freqs₂) := by
    calc (P * S₂)ᵀ * hessianBlockMatrix I J E x₀ u₁ * (P * S₂)
        = S₂ᵀ * (Pᵀ * hessianBlockMatrix I J E x₀ u₁ * P) * S₂ := by simp [Matrix.mul_assoc]
      _ = Matrix.fromBlocks (Matrix.diagonal freqs₂) 0 0 (Matrix.diagonal freqs₂) := by
          rw [← hM_cong, hdiag₂]
  exact williamson_frequencies_unique n hM₁_pos hS₁ hω₁_mono hω₁_pos hdiag₁
    (hP_symp.mul hS₂) hω₂_mono hω₂_pos hdiag₂'
/-- The harmonic oscillator quadratic Hamiltonian
`\mathfrak{H}^{\mathrm{HO}}_\star(q, p) = \frac{1}{2} \|p\|^2 + \frac{1}{2} q^T \Omega^2 q`. -/
@[expose] def harmonicOscillatorHam (n : ℕ) (freqs : Fin n → ℝ)
    (Z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin n, Z (Sum.inr i) ^ 2 +
    (1 / 2 : ℝ) * ∑ i : Fin n, freqs i ^ 2 * Z (Sum.inl i) ^ 2
theorem harmonicOscillatorHam_def (n : ℕ) (freqs : Fin n → ℝ)
    (Z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) : harmonicOscillatorHam n freqs Z =
      (1 / 2 : ℝ) * ∑ i : Fin n, Z (Sum.inr i) ^ 2 +
        (1 / 2 : ℝ) * ∑ i : Fin n, freqs i ^ 2 * Z (Sum.inl i) ^ 2 := rfl
@[simp, grind =] theorem harmonicOscillatorHam_apply (n : ℕ) (freqs : Fin n → ℝ)
    (Z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) : harmonicOscillatorHam n freqs Z =
      (1 / 2 : ℝ) * ∑ i : Fin n, Z (Sum.inr i) ^ 2 +
        (1 / 2 : ℝ) * ∑ i : Fin n, freqs i ^ 2 * Z (Sum.inl i) ^ 2 := rfl
/-- Gradient of the harmonic oscillator Hamiltonian:
`\nabla \mathfrak{H}^{\mathrm{HO}}_\star(q, p) = (\Omega^2 q, p)`. -/
theorem gradient_harmonicOscillatorHam (n : ℕ) (freqs : Fin n → ℝ)
    (Z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) : gradient (harmonicOscillatorHam n freqs) Z =
      WithLp.toLp 2 (Sum.elim (fun i ↦ freqs i ^ 2 * Z (Sum.inl i)) (fun i ↦ Z (Sum.inr i))) := by
  refine HasGradientAt.gradient ?_; rw [hasGradientAt_iff_hasFDerivAt]
  have hc : ∀ a : Fin n ⊕ Fin n, HasFDerivAt (fun W : EuclideanSpace ℝ (Fin n ⊕ Fin n) ↦ W a)
      (EuclideanSpace.proj (𝕜 := ℝ) a) Z := fun a ↦ by
    rw [show (fun W : EuclideanSpace ℝ (Fin n ⊕ Fin n) ↦ W a) =
      ⇑(EuclideanSpace.proj (𝕜 := ℝ) a) by ext W; simp]
    exact (EuclideanSpace.proj (𝕜 := ℝ) a).hasFDerivAt
  have hp := (HasFDerivAt.sum fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) ↦
    (hc (Sum.inr i)).pow 2).const_mul (1 / 2 : ℝ)
  have hq := (HasFDerivAt.sum fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) ↦
    ((hc (Sum.inl i)).pow 2).const_mul (freqs i ^ 2)).const_mul (1 / 2 : ℝ)
  have hse : harmonicOscillatorHam n freqs = (fun W ↦ (1 / 2 : ℝ) * (∑ i : Fin n,
        fun x : EuclideanSpace ℝ (Fin n ⊕ Fin n) ↦ x (Sum.inr i) ^ 2) W) +
      (fun W ↦ (1 / 2 : ℝ) * (∑ i : Fin n,
        fun x : EuclideanSpace ℝ (Fin n ⊕ Fin n) ↦ freqs i ^ 2 * x (Sum.inl i) ^ 2) W) := by
    ext W; simp [harmonicOscillatorHam, Finset.sum_apply]
  rw [hse]; refine (hp.add hq).congr_fderiv ?_; ext δZ
  simp only [InnerProductSpace.toDual_apply_apply, add_apply, smul_apply, sum_apply,
    EuclideanSpace.coe_proj, smul_eq_mul, PiLp.inner_apply, Fintype.sum_sum_type,
    RCLike.inner_apply, conj_trivial, Sum.elim_inl, Sum.elim_inr, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- **Harmonic Oscillator Normal Coordinates**: if `dY/dt = J M Y` and `S` puts `M` into
Williamson normal form `Sᵀ M S = \mathrm{blockDiag}(\Omega, \Omega)`, then
`Z(t) = \mathrm{blockDiag}(\Omega^{-1/2}, \Omega^{1/2}) S^{-1} Y(t)` satisfies
`dZ/dt = J \nabla \mathfrak{H}^{\mathrm{HO}}_\star(Z)`. -/
theorem harmonic_oscillator_normal_form (n : ℕ)
    (M S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (freqs : Fin n → ℝ)
    (hS : IsSymplecticMatrix n S) (hfreqs : ∀ i, 0 < freqs i)
    (hdiag : Sᵀ * M * S = Matrix.fromBlocks (Matrix.diagonal freqs) 0 0 (Matrix.diagonal freqs))
    (Y : ℝ → EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (hY : ∀ t : ℝ, HasDerivAt Y ((stdJ n * M).toEuclideanLin (Y t)) t) :
    let Dhalf : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
      Matrix.fromBlocks (Matrix.diagonal (fun i ↦ (Real.sqrt (freqs i))⁻¹)) 0 0
        (Matrix.diagonal (fun i ↦ Real.sqrt (freqs i)))
    let Z : ℝ → EuclideanSpace ℝ (Fin n ⊕ Fin n) := fun t ↦ (Dhalf * S⁻¹).toEuclideanLin (Y t)
    ∀ t : ℝ, HasDerivAt Z
      ((stdJ n).toEuclideanLin (gradient (harmonicOscillatorHam n freqs) (Z t))) t := by
  intro Dhalf Z t
  let DhalfInv : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
    Matrix.fromBlocks (Matrix.diagonal (fun i ↦ Real.sqrt (freqs i))) 0 0
      (Matrix.diagonal (fun i ↦ (Real.sqrt (freqs i))⁻¹))
  have hsp : ∀ i, 0 < Real.sqrt (freqs i) := fun i ↦ Real.sqrt_pos.mpr (hfreqs i)
  have hss : ∀ i, Real.sqrt (freqs i) * Real.sqrt (freqs i) = freqs i :=
    fun i ↦ Real.mul_self_sqrt (hfreqs i).le
  have hDi : Dhalf * DhalfInv = 1 := by
    dsimp [Dhalf, DhalfInv]; rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.diagonal_mul_diagonal]
    rw [show Matrix.diagonal (fun i ↦ (Real.sqrt (freqs i))⁻¹ * Real.sqrt (freqs i)) = 1 by
        ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply, inv_mul_cancel₀ (hsp i).ne'],
      show Matrix.diagonal (fun i ↦ Real.sqrt (freqs i) * (Real.sqrt (freqs i))⁻¹) = 1 by
        ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply, mul_inv_cancel₀ (hsp i).ne'],
      Matrix.fromBlocks_one]
  have hDi' := mul_eq_one_comm.mp hDi
  have hSim := Matrix.nonsing_inv_mul S ((Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit)
  have hSmi := Matrix.mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit)
  have hSJ : S * stdJ n * Sᵀ = stdJ n := by
    have hST := hS.transpose; rw [isSymplecticMatrix_iff, Matrix.transpose_transpose] at hST
    exact hST
  have hSiJ : S⁻¹ * stdJ n = stdJ n * Sᵀ := by
    calc S⁻¹ * stdJ n = S⁻¹ * (S * stdJ n * Sᵀ) := by rw [hSJ]
      _ = (S⁻¹ * S) * (stdJ n * Sᵀ) := by simp only [Matrix.mul_assoc]
      _ = stdJ n * Sᵀ := by rw [hSim, Matrix.one_mul]
  let Hmat : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
    Matrix.fromBlocks (Matrix.diagonal (fun i ↦ freqs i ^ 2)) 0 0 1
  have hconj : (Dhalf * S⁻¹) * (stdJ n * M) * (S * DhalfInv) = stdJ n * Hmat := by
    calc (Dhalf * S⁻¹) * (stdJ n * M) * (S * DhalfInv)
        = Dhalf * (S⁻¹ * stdJ n) * M * S * DhalfInv := by simp [Matrix.mul_assoc]
      _ = Dhalf * stdJ n * (Sᵀ * M * S) * DhalfInv := by rw [hSiJ]; simp only [Matrix.mul_assoc]
      _ = stdJ n * Hmat := by
          rw [hdiag, stdJ_def]
          simp only [Dhalf, Hmat, DhalfInv, Matrix.fromBlocks_multiply, Matrix.mul_zero,
            Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one, Matrix.one_mul, Matrix.mul_neg,
            Matrix.neg_mul, Matrix.diagonal_mul_diagonal]
          rw [Matrix.fromBlocks_inj]; refine ⟨by simp, ?_, ?_, by simp⟩
          · ext i j; by_cases hij : i = j
            · subst hij; simp only [Matrix.diagonal_apply, ↓reduceIte, Matrix.one_apply]
              calc (Real.sqrt (freqs i))⁻¹ * freqs i * (Real.sqrt (freqs i))⁻¹
                  = (Real.sqrt (freqs i))⁻¹ * (Real.sqrt (freqs i) * Real.sqrt (freqs i)) *
                      (Real.sqrt (freqs i))⁻¹ := by rw [hss i]
                _ = 1 := by field_simp [(hsp i).ne']
            · simp [hij]
          · congr 1; congr 1; ext i
            rw [mul_comm (Real.sqrt (freqs i)) (freqs i), mul_assoc, hss i, sq]
  have hmul : ∀ (A B : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
      (v : EuclideanSpace ℝ (Fin n ⊕ Fin n)),
      (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := fun A B v ↦ by
    ext a; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  have hZ : HasDerivAt Z ((stdJ n * Hmat).toEuclideanLin (Z t)) t := by
    refine ((Dhalf * S⁻¹).toEuclideanLin.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
      t (hY t)).congr_deriv ?_
    simp only [LinearMap.coe_toContinuousLinearMap', ← hmul, Z]; congr 1
    rw [← Matrix.mul_assoc (stdJ n * Hmat), ← hconj]; simp [Matrix.mul_assoc, hDi', hSmi]
  have hgrad : gradient (harmonicOscillatorHam n freqs) (Z t) = Hmat.toEuclideanLin (Z t) := by
    rw [gradient_harmonicOscillatorHam]; ext (i | i) <;>
      simp [Hmat, Matrix.toLpLin_apply, Matrix.fromBlocks_mulVec, Matrix.mulVec_diagonal]
  rwa [hgrad, ← hmul]
/-- **Separable Hamiltonians**: for a block-diagonal positive-definite Hessian
`M = \mathrm{blockDiag}(H^{\mathrm{rr}}, H^{\mathrm{ii}})`, setting
`\widetilde{\Omega} = ((H^{\mathrm{rr}})^{1/2} H^{\mathrm{ii}} (H^{\mathrm{rr}})^{1/2})^{1/2}`
and `R = (H^{\mathrm{rr}})^{-1/2} \widetilde{\Omega}^{1/2}` yields a symplectic matrix
`S = \mathrm{blockDiag}(R, (R^{-1})^T)` such that
`S^T M S = \mathrm{blockDiag}(\widetilde{\Omega}, \widetilde{\Omega})`. -/
theorem separable_hamiltonian_williamson (n : ℕ)
    {Hrr Hii : Matrix (Fin n) (Fin n) ℝ} (hrr : Hrr.PosDef) (hii : Hii.PosDef) :
    let Ωtilde := CFC.sqrt (CFC.sqrt Hrr * Hii * CFC.sqrt Hrr)
    let R := (CFC.sqrt Hrr)⁻¹ * CFC.sqrt Ωtilde; let S := Matrix.fromBlocks R 0 0 (R⁻¹)ᵀ
    IsSymplecticMatrix n S ∧ Ωtilde.PosDef ∧
      Sᵀ * Matrix.fromBlocks Hrr 0 0 Hii * S = Matrix.fromBlocks Ωtilde 0 0 Ωtilde := by
  intro Ωtilde R S
  let A := CFC.sqrt Hrr; obtain ⟨hAp, hAs, hAsq, _, hAim, hAmi, hAis⟩ := spd_sqrt_props hrr
  let W := A * Hii * A
  have hWp : W.PosDef := by
    have h1 := hii.mul_mul_conjTranspose_same (Matrix.vecMul_injective_of_isUnit hAp.isUnit)
    dsimp [W, A]; simpa [Matrix.conjTranspose_eq_transpose_of_trivial, hAs] using h1
  obtain ⟨hΩp, _, hΩsq, _, _, _, _⟩ := spd_sqrt_props hWp
  let Q := CFC.sqrt Ωtilde; obtain ⟨_, hQs, hQsq, _, hQim, hQmi, _⟩ := spd_sqrt_props hΩp
  have hRmi : R * (Q⁻¹ * A) = 1 := by
    dsimp only [R]
    calc (A⁻¹ * Q) * (Q⁻¹ * A) = A⁻¹ * (Q * Q⁻¹) * A := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hQmi, Matrix.mul_one, hAim]
  have hRim := Matrix.nonsing_inv_mul R
    (IsUnit.of_mul_eq_one (Q⁻¹ * A).det (by rw [← Matrix.det_mul, hRmi, Matrix.det_one]))
  have hS : IsSymplecticMatrix n S := by
    rw [isSymplecticMatrix_iff_mem_symplecticGroup, SymplecticGroup.fromBlocks_mem_iff]
    refine ⟨by simp, by simp, ?_⟩
    simp only [Matrix.transpose_zero, Matrix.zero_mul, sub_zero]
    rw [← Matrix.transpose_mul, hRim, Matrix.transpose_one]
  have hRT : Rᵀ = Q * A⁻¹ := by dsimp [R]; rw [Matrix.transpose_mul, hQs, hAis]
  have hRinv : R⁻¹ = Q⁻¹ * A := Matrix.inv_eq_left_inv (by
    dsimp only [R]
    calc (Q⁻¹ * A) * (A⁻¹ * Q) = Q⁻¹ * (A * A⁻¹) * Q := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hAmi, Matrix.mul_one, hQim])
  have hUL : Rᵀ * Hrr * R = Ωtilde := by
    calc Rᵀ * Hrr * R = (Q * A⁻¹) * (A * A) * (A⁻¹ * Q) := by rw [hRT, ← hAsq]
      _ = Q * (A⁻¹ * A) * (A * A⁻¹) * Q := by simp only [Matrix.mul_assoc]
      _ = Ωtilde := by
          rw [show A⁻¹ * A = 1 from hAim, show A * A⁻¹ = 1 from hAmi,
            Matrix.mul_one, Matrix.mul_one, show Q * Q = Ωtilde from hQsq]
  have hLR : ((R⁻¹)ᵀ)ᵀ * Hii * (R⁻¹)ᵀ = Ωtilde := by
    calc ((R⁻¹)ᵀ)ᵀ * Hii * (R⁻¹)ᵀ = R⁻¹ * Hii * (R⁻¹)ᵀ := by rw [Matrix.transpose_transpose]
      _ = (Q⁻¹ * A) * Hii * (A * Q⁻¹) := by
          rw [hRinv, Matrix.transpose_mul, hAs, Matrix.transpose_nonsing_inv, hQs]
      _ = Q⁻¹ * W * Q⁻¹ := by simp only [W, Matrix.mul_assoc]
      _ = (Q⁻¹ * Q) * (Q * Q) * (Q * Q⁻¹) := by
          rw [← show Ωtilde * Ωtilde = W from hΩsq, ← show Q * Q = Ωtilde from hQsq]
          simp only [Matrix.mul_assoc]
      _ = Ωtilde := by
          rw [show Q⁻¹ * Q = 1 from hQim, show Q * Q⁻¹ = 1 from hQmi,
            Matrix.one_mul, Matrix.mul_one, show Q * Q = Ωtilde from hQsq]
  have hSMS : Sᵀ * Matrix.fromBlocks Hrr 0 0 Hii * S = Matrix.fromBlocks Ωtilde 0 0 Ωtilde := by
    simp only [S, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.transpose_zero,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    rw [hUL, hLR]
  exact ⟨hS, hΩp, hSMS⟩
/-- For a separable positive-definite Hessian, the Williamson symplectic eigenvalues coincide with
the sorted positive eigenvalues of
`\widetilde{\Omega} = ((H^{\mathrm{rr}})^{1/2} H^{\mathrm{ii}} (H^{\mathrm{rr}})^{1/2})^{1/2}`. -/
theorem separable_hamiltonian_frequencies_eq (n : ℕ)
    {Hrr Hii : Matrix (Fin n) (Fin n) ℝ} (hrr : Hrr.PosDef) (hii : Hii.PosDef) :
    let Ωtilde := CFC.sqrt (CFC.sqrt Hrr * Hii * CFC.sqrt Hrr)
    ∃ (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (freqs : Fin n → ℝ),
      IsSymplecticMatrix n S ∧ Monotone freqs ∧ (∀ i, 0 < freqs i) ∧
        (∃ U : Matrix (Fin n) (Fin n) ℝ, Uᵀ * U = 1 ∧ Uᵀ * Ωtilde * U = Matrix.diagonal freqs) ∧
        Sᵀ * Matrix.fromBlocks Hrr 0 0 Hii * S =
          Matrix.fromBlocks (Matrix.diagonal freqs) 0 0 (Matrix.diagonal freqs) := by
  intro Ωtilde
  let R := (CFC.sqrt Hrr)⁻¹ * CFC.sqrt Ωtilde; let S₀ := Matrix.fromBlocks R 0 0 (R⁻¹)ᵀ
  obtain ⟨hS₀, hΩp, hS₀eq⟩ := separable_hamiltonian_williamson n hrr hii
  have hΩh : (Ωtilde : Matrix (Fin n) (Fin n) ℝ).IsHermitian := (hΩp : Ωtilde.PosDef).isHermitian
  let U₀ : Matrix (Fin n) (Fin n) ℝ := (hΩh.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let σ := Tuple.sort hΩh.eigenvalues; let U : Matrix (Fin n) (Fin n) ℝ := U₀.submatrix id σ
  let freqs := hΩh.eigenvalues ∘ σ
  have hU₀o : U₀ᵀ * U₀ = 1 := by
    simpa [U₀, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hΩh.eigenvectorUnitary
  have hUo : Uᵀ * U = 1 := by
    ext i j; simpa [U, Matrix.mul_apply, Matrix.one_apply, σ.injective.eq_iff] using
      congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M (σ i) (σ j)) hU₀o
  have hU₀d : U₀ᵀ * Ωtilde * U₀ = Matrix.diagonal hΩh.eigenvalues := by
    have h2 : U₀ᵀ * Ωtilde * U₀ = Matrix.diagonal (RCLike.ofReal ∘ hΩh.eigenvalues) := by
      simpa [U₀, Matrix.star_eq_conjTranspose] using hΩh.conjStarAlgAut_star_eigenvectorUnitary
    exact h2.trans rfl
  have hUd : Uᵀ * Ωtilde * U = Matrix.diagonal freqs := by
    ext i j; simpa [U, freqs, Matrix.mul_apply, Matrix.diagonal_apply, σ.injective.eq_iff] using
      congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M (σ i) (σ j)) hU₀d
  let Sblk := Matrix.fromBlocks U 0 0 U
  have hSblk : IsSymplecticMatrix n Sblk := by
    rw [isSymplecticMatrix_iff_mem_symplecticGroup, SymplecticGroup.fromBlocks_mem_iff]
    exact ⟨by simp, by simp, by simp [hUo]⟩
  refine ⟨S₀ * Sblk, freqs, hS₀.mul hSblk, Tuple.monotone_sort hΩh.eigenvalues,
    fun i ↦ (hΩp : Ωtilde.PosDef).eigenvalues_pos (σ i), ⟨U, hUo, hUd⟩, ?_⟩
  calc (S₀ * Sblk)ᵀ * Matrix.fromBlocks Hrr 0 0 Hii * (S₀ * Sblk)
      = Sblkᵀ * (S₀ᵀ * Matrix.fromBlocks Hrr 0 0 Hii * S₀) * Sblk := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = Sblkᵀ * Matrix.fromBlocks Ωtilde 0 0 Ωtilde * Sblk := by
        rw [show S₀ᵀ * Matrix.fromBlocks Hrr 0 0 Hii * S₀ =
          Matrix.fromBlocks Ωtilde 0 0 Ωtilde from hS₀eq]
    _ = Matrix.fromBlocks (Matrix.diagonal freqs) 0 0 (Matrix.diagonal freqs) := by
        dsimp only [Sblk]
        rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
        simp only [Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
        rw [hUd]
/-- Bridge to `Matrix.PosDef.symplecticEigenvalues`: the unique monotone positive Williamson
frequencies of `hM : M.PosDef` coincide with `hM.symplecticEigenvalues`. -/
theorem williamson_symplecticEigenvalues_eq (n : ℕ)
    {M S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hM : M.PosDef)
    {freqs : Fin n → ℝ} (hS : IsSymplecticMatrix n S) (hmono : Monotone freqs)
    (hpos : ∀ i, 0 < freqs i)
    (hdiag : Sᵀ * M * S = Matrix.fromBlocks (Matrix.diagonal freqs) 0 0 (Matrix.diagonal freqs)) :
    hM.symplecticEigenvalues = freqs :=
  hM.symplecticEigenvalues_eq_of_williamson
    ((isSymplecticMatrix_iff_mem_symplecticGroup n S).mp hS) hpos hmono
    (hdiag.trans (Matrix.williamsonDiag_def freqs).symm)

/-- For a separable positive-definite Hessian
`M = \mathrm{blockDiag}(H^{\mathrm{rr}}, H^{\mathrm{ii}})`, `M` is positive-definite and its
canonical symplectic eigenvalues `hM.symplecticEigenvalues` equal the sorted eigenvalues of
`\widetilde{\Omega} = ((H^{\mathrm{rr}})^{1/2} H^{\mathrm{ii}} (H^{\mathrm{rr}})^{1/2})^{1/2}`. -/
theorem separable_hamiltonian_symplecticEigenvalues (n : ℕ)
    {Hrr Hii : Matrix (Fin n) (Fin n) ℝ} (hrr : Hrr.PosDef) (hii : Hii.PosDef) :
    let M := Matrix.fromBlocks Hrr 0 0 Hii
    let Ωtilde := CFC.sqrt (CFC.sqrt Hrr * Hii * CFC.sqrt Hrr)
    M.PosDef ∧ ∀ hM : M.PosDef, ∃ U : Matrix (Fin n) (Fin n) ℝ,
      Uᵀ * U = 1 ∧ Uᵀ * Ωtilde * U = Matrix.diagonal hM.symplecticEigenvalues := by
  intro M Ωtilde
  have hM₀ : M.PosDef := Matrix.PosDef.fromBlocks_zero hrr hii
  refine ⟨hM₀, fun hM ↦ ?_⟩
  obtain ⟨S, freqs, hS, hmono, hpos, ⟨U, hUo, hUd⟩, hdiag⟩ :=
    separable_hamiltonian_frequencies_eq n hrr hii
  have hfeq : hM.symplecticEigenvalues = freqs :=
    williamson_symplecticEigenvalues_eq n hM hS hmono hpos hdiag
  exact ⟨U, hUo, hfeq ▸ hUd⟩

end WilliamsonTheorem
end DarbouxAndWilliamson
end Papers.arxiv_2506_16420
