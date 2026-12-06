module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui Han, Moises Gomez Solis, "On the
   Ballistic Transport for limit-periodic Jacobi Matrices", arXiv:2509.16787 (v1),
   https://arxiv.org/abs/2509.16787. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_16787.LastSlopeBounds
public import Papers.arxiv_2509_16787.FloquetGauge
public import Papers.arxiv_2509_16787.FloquetIntertwining
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

import PaperLib.Probability.AntiConcentration.LeastCommonDenom
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Floquet Spectral Projections, Group-Velocity Operator, and Paley–Zygmund Lower Bound

Section 4, Section 5.3, and Appendix B of Rui Han and Moises Gomez Solis, *On the Ballistic
Transport for limit-periodic Jacobi Matrices* (`arXiv:2509.16787v1`), proved under standard Lean
axioms:
- Orthogonal spectral projections $P_k(\theta)$ onto $\ker(\mathfrak{J}_q(\theta) -
  \lambda_{q,k}(\theta) I)$, algebraic properties, and Lagrange interpolation away from
  $\sin(2\pi\theta) = 0$.
- The Floquet group-velocity identity (`[DYL, Eq. (10)]`, Section 4):
  $P_k(\theta) A_q(\theta) P_k(\theta) = \frac{q}{2\pi} \dot{\lambda}_{q,k}(\theta) P_k(\theta)$.
- The fiberwise group-velocity matrix $Q_q(\theta)$ and whole-line bounded self-adjoint operator
  $Q_q$ on $\ell^2(\mathbb{Z}; \mathbb{C})$ satisfying $\|Q_q\| \le 2\|a\|_\infty \le 2R$.
- The Paley–Zygmund $\ell^1(\mathbb{Z})$ lower bound `[Fil2017, Eq. (3.6)]` for $\|Q_q \phi\|_2$
  using Last's sharp slope lower bound.

## Main declarations

- `floquetEigenspace`, `floquetSpectralProj`: eigenspaces and spectral projection matrices
  $P_k(\theta)$.
- `floquetSpectralProj_eq_lagrange`: Lagrange interpolation formula for $P_k(\theta)$ away from
  $\sin(2\pi\theta) = 0$.
- `floquetSpectralProj_mul_momentumMatrix_mul_floquetSpectralProj`: `[DYL, Eq. (10)]` identity.
- `groupVelocityMatrix`, `groupVelocityOp`, `isSelfAdjoint_groupVelocityOp`,
  `norm_groupVelocityOp_le`, `norm_groupVelocityOp_le_two_mul_R`: group-velocity matrix and
  whole-line operator $Q_q$.
- `norm_groupVelocityOp_ge_of_mem_l1`: Paley–Zygmund lower bound (`[Fil2017, Eq. (3.6)]`).

## Source correspondence

Corresponds to `Ballistic_paper.tex` (`arXiv:2509.16787v1`):
- Section 4 (Eq. (46), line 585; line 624) and Appendix B (line 997): `floquetEigenspace`,
  `floquetSpectralProj`,
  `floquetSpectralProj_mul_momentumMatrix_mul_floquetSpectralProj`, `groupVelocityMatrix`,
  `groupVelocityOp`.
- Section 5.3 (`[Fil2017, Eq. (3.6)]`): `norm_groupVelocityOp_ge_of_mem_l1`.

## Formalization notes

See `Papers/arxiv_2509_16787/README.md` (`## Formalization Notes`) for the $1/(2\pi)$
parameterization factor on $[0, 1)$ in `[DYL, Eq. (10)]` and $Q_q(\theta)$.
-/

public section

noncomputable section

open Filter Topology Complex MeasureTheory Polynomial
open scoped BigOperators ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator Real

namespace Papers.arxiv_2509_16787

/-! ### Floquet Spectral Projections $P_k(\theta)$ and Lagrange Interpolation -/

/-- Eigenspace $\ker(\mathfrak{J}_q(\theta) - \lambda_{q,k}(\theta) I) \subseteq \mathbb{C}^q$
(`Appendix B`, line 986). -/
@[nolint defsWithUnderscore]
def floquetEigenspace (q : ℕ) (a b : LInftyReal) (θ : ℝ) (k : Fin q) :
    Submodule ℂ (EuclideanSpace ℂ (Fin q)) :=
  LinearMap.ker ((floquetMatrix q a b θ).toEuclideanLin -
    (floquetEigenvalue q a b θ k : ℂ) • LinearMap.id)

lemma floquetEigenspace_def (q : ℕ) (a b : LInftyReal) (θ : ℝ) (k : Fin q) :
    floquetEigenspace q a b θ k =
      LinearMap.ker ((floquetMatrix q a b θ).toEuclideanLin -
        (floquetEigenvalue q a b θ k : ℂ) • LinearMap.id) := by rfl

@[simp]
lemma mem_floquetEigenspace_iff (q : ℕ) (a b : LInftyReal) (θ : ℝ) (k : Fin q)
    (v : EuclideanSpace ℂ (Fin q)) :
    v ∈ floquetEigenspace q a b θ k ↔
      (floquetMatrix q a b θ).toEuclideanLin v = (floquetEigenvalue q a b θ k : ℂ) • v := by
  simp [floquetEigenspace_def, LinearMap.mem_ker, sub_eq_zero]

/-- $q \times q$ orthogonal spectral projection matrix $P_k(\theta)$ onto `floquetEigenspace`. -/
@[nolint defsWithUnderscore]
def floquetSpectralProj (q : ℕ) (a b : LInftyReal) (θ : ℝ) (k : Fin q) :
    Matrix (Fin q) (Fin q) ℂ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin q) ℂ).toBasis
    (EuclideanSpace.basisFun (Fin q) ℂ).toBasis
    ((floquetEigenspace q a b θ k).starProjection).toLinearMap

lemma floquetSpectralProj_def (q : ℕ) (a b : LInftyReal) (θ : ℝ) (k : Fin q) :
    floquetSpectralProj q a b θ k =
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin q) ℂ).toBasis
        (EuclideanSpace.basisFun (Fin q) ℂ).toBasis
        ((floquetEigenspace q a b θ k).starProjection).toLinearMap := by rfl

/-- Action of `floquetSpectralProj` on $\mathbb{C}^q$ agrees with `Submodule.starProjection`. -/
@[simp]
lemma toEuclideanLin_floquetSpectralProj (q : ℕ) (a b : LInftyReal) (θ : ℝ) (k : Fin q)
    (v : EuclideanSpace ℂ (Fin q)) :
    (floquetSpectralProj q a b θ k).toEuclideanLin v =
      (floquetEigenspace q a b θ k).starProjection v := by
  have h : (floquetSpectralProj q a b θ k).toEuclideanLin =
      ((floquetEigenspace q a b θ k).starProjection).toLinearMap := by
    rw [floquetSpectralProj_def, Matrix.toEuclideanLin_eq_toLin_orthonormal,
      Matrix.toLin_toMatrix]
  exact LinearMap.congr_fun h v

private lemma toEuclideanLin_floquetSpectralProj_eq (q : ℕ) (a b : LInftyReal) (θ : ℝ)
    (k : Fin q) :
    (floquetSpectralProj q a b θ k).toEuclideanLin =
      ((floquetEigenspace q a b θ k).starProjection).toLinearMap := by
  ext v : 1
  exact toEuclideanLin_floquetSpectralProj q a b θ k v

private lemma toEuclideanLin_mul_eq {q : ℕ} (A B : Matrix (Fin q) (Fin q) ℂ) :
    (A * B).toEuclideanLin = A.toEuclideanLin ∘ₗ B.toEuclideanLin := by
  let b := (EuclideanSpace.basisFun (Fin q) ℂ).toBasis
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_mul b b b]

private lemma toEuclideanLin_one_eq {q : ℕ} :
    (1 : Matrix (Fin q) (Fin q) ℂ).toEuclideanLin = LinearMap.id := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_one]

/-- Each spectral projection matrix $P_k(\theta)$ is Hermitian. -/
theorem isHermitian_floquetSpectralProj (q : ℕ) (a b : LInftyReal) (θ : ℝ) (k : Fin q) :
    (floquetSpectralProj q a b θ k).IsHermitian := by
  rw [← Matrix.isSymmetric_toEuclideanLin_iff, toEuclideanLin_floquetSpectralProj_eq,
    ← ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  exact isSelfAdjoint_starProjection _

/-- Each spectral projection matrix $P_k(\theta)$ is idempotent: $P_k(\theta)^2 = P_k(\theta)$. -/
theorem floquetSpectralProj_mul_self (q : ℕ) (a b : LInftyReal) (θ : ℝ) (k : Fin q) :
    floquetSpectralProj q a b θ k * floquetSpectralProj q a b θ k =
      floquetSpectralProj q a b θ k := by
  apply (Matrix.toEuclideanLin : Matrix (Fin q) (Fin q) ℂ ≃ₗ[ℂ] _).injective
  rw [toEuclideanLin_mul_eq]
  ext v : 1
  simp only [LinearMap.comp_apply, toEuclideanLin_floquetSpectralProj]
  have hid := Submodule.isIdempotentElem_starProjection (K := floquetEigenspace q a b θ k)
  exact congrArg (fun f : EuclideanSpace ℂ (Fin q) →L[ℂ] EuclideanSpace ℂ (Fin q) ↦ f v) hid.eq

/-- $\mathfrak{J}_q(\theta) P_k(\theta) = \lambda_{q,k}(\theta) P_k(\theta)$. -/
theorem floquetMatrix_mul_floquetSpectralProj (q : ℕ) (a b : LInftyReal) (θ : ℝ) (k : Fin q) :
    floquetMatrix q a b θ * floquetSpectralProj q a b θ k =
      (floquetEigenvalue q a b θ k : ℂ) • floquetSpectralProj q a b θ k := by
  apply (Matrix.toEuclideanLin : Matrix (Fin q) (Fin q) ℂ ≃ₗ[ℂ] _).injective
  rw [toEuclideanLin_mul_eq, map_smul]
  ext v : 1
  rw [LinearMap.comp_apply, LinearMap.smul_apply, toEuclideanLin_floquetSpectralProj]
  exact (mem_floquetEigenspace_iff q a b θ k _).mp (Submodule.starProjection_apply_mem _ v)

/-- $P_k(\theta) \mathfrak{J}_q(\theta) = \lambda_{q,k}(\theta) P_k(\theta)$. -/
theorem floquetSpectralProj_mul_floquetMatrix (q : ℕ) (a b : LInftyReal) (θ : ℝ) (k : Fin q) :
    floquetSpectralProj q a b θ k * floquetMatrix q a b θ =
      (floquetEigenvalue q a b θ k : ℂ) • floquetSpectralProj q a b θ k := by
  have h := congrArg Matrix.conjTranspose (floquetMatrix_mul_floquetSpectralProj q a b θ k)
  rw [Matrix.conjTranspose_mul, (isHermitian_floquetSpectralProj q a b θ k).eq,
    (isHermitian_floquetMatrix q a b θ).eq, Matrix.conjTranspose_smul,
    (isHermitian_floquetSpectralProj q a b θ k).eq, Complex.star_def, Complex.conj_ofReal] at h
  exact h

private lemma eigenspace_ortho_of_ne {q : ℕ} {a b : LInftyReal} {θ : ℝ} {j k : Fin q}
    (hne : floquetEigenvalue q a b θ j ≠ floquetEigenvalue q a b θ k) :
    floquetEigenspace q a b θ j ⟂ floquetEigenspace q a b θ k := by
  rw [Submodule.isOrtho_iff_inner_eq]
  intro u hu v hv
  rw [mem_floquetEigenspace_iff] at hu hv
  have hJ : (floquetMatrix q a b θ).toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_floquetMatrix q a b θ)
  have h1 : ⟪(floquetMatrix q a b θ).toEuclideanLin u, v⟫_ℂ =
      ⟪u, (floquetMatrix q a b θ).toEuclideanLin v⟫_ℂ := hJ u v
  rw [hu, hv, inner_smul_left, inner_smul_right, starRingEnd_apply, Complex.star_def,
    Complex.conj_ofReal] at h1
  have hsub : ((floquetEigenvalue q a b θ j : ℂ) - (floquetEigenvalue q a b θ k : ℂ)) *
      ⟪u, v⟫_ℂ = 0 := by linear_combination h1
  have hnz : (floquetEigenvalue q a b θ j : ℂ) - (floquetEigenvalue q a b θ k : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_sub, ne_eq, Complex.ofReal_eq_zero, sub_eq_zero]
    exact hne
  exact (mul_eq_zero.mp hsub).resolve_left hnz

/-- Distinct spectral projections are mutually orthogonal:
$P_j(\theta) P_k(\theta) = 0$ for $j \neq k$ when $\sin(2\pi\theta) \neq 0$. -/
theorem floquetSpectralProj_mul_of_ne {q : ℕ} (hq : 0 < q) {a b : LInftyReal}
    (ha : ∀ n : ℤ, 0 < a n) {θ : ℝ} (hθ : Real.sin (2 * Real.pi * θ) ≠ 0) {j k : Fin q}
    (hjk : j ≠ k) :
    floquetSpectralProj q a b θ j * floquetSpectralProj q a b θ k = 0 := by
  have hne : floquetEigenvalue q a b θ j ≠ floquetEigenvalue q a b θ k :=
    (floquetEigenvalue_strictMono hq ha hθ).injective.ne hjk
  have hortho := eigenspace_ortho_of_ne hne
  have hcomp : (floquetEigenspace q a b θ j).starProjection ∘L
      (floquetEigenspace q a b θ k).starProjection = 0 :=
    hortho.starProjection_comp_starProjection
  apply (Matrix.toEuclideanLin : Matrix (Fin q) (Fin q) ℂ ≃ₗ[ℂ] _).injective
  rw [toEuclideanLin_mul_eq, map_zero]
  ext v : 1
  rw [LinearMap.comp_apply, toEuclideanLin_floquetSpectralProj,
    toEuclideanLin_floquetSpectralProj, LinearMap.zero_apply]
  exact congrArg (fun f : EuclideanSpace ℂ (Fin q) →L[ℂ] EuclideanSpace ℂ (Fin q) ↦ f v) hcomp

private lemma floquetEigenspace_eq_span_of_sin_ne_zero {q : ℕ} (hq : 0 < q)
    {a b : LInftyReal} (ha : ∀ n : ℤ, 0 < a n) {θ : ℝ}
    (hθ : Real.sin (2 * Real.pi * θ) ≠ 0) (k : Fin q) :
    let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_floquetMatrix q a b θ)
    let b_eig := hT.eigenvectorBasis finrank_euclideanSpace
    let r_k : Fin (Fintype.card (Fin q)) := (Fin.cast (Fintype.card_fin q).symm k).rev
    floquetEigenspace q a b θ k = ℂ ∙ b_eig r_k := by
  intro hT b_eig r_k
  have hmono : StrictMono (floquetEigenvalue q a b θ) := floquetEigenvalue_strictMono hq ha hθ
  have heig_r (m : Fin q) :
      (floquetMatrix q a b θ).toEuclideanLin (b_eig (Fin.cast (Fintype.card_fin q).symm m).rev) =
        (floquetEigenvalue q a b θ m : ℂ) •
          b_eig (Fin.cast (Fintype.card_fin q).symm m).rev := by
    have h := hT.apply_eigenvectorBasis finrank_euclideanSpace
      (Fin.cast (Fintype.card_fin q).symm m).rev
    have hμ : (hT.eigenvalues finrank_euclideanSpace
        (Fin.cast (Fintype.card_fin q).symm m).rev : ℝ) = floquetEigenvalue q a b θ m := by
      simp [floquetEigenvalue_def, Matrix.IsHermitian.eigenvaluesInc_def,
        Matrix.IsHermitian.eigenvalues₀]
    rwa [hμ] at h
  apply le_antisymm
  · intro v hv
    rw [mem_floquetEigenspace_iff] at hv
    rw [Submodule.mem_span_singleton]
    refine ⟨⟪b_eig r_k, v⟫_ℂ, ?_⟩
    conv_rhs => rw [← b_eig.sum_repr' v]
    have hcoeff : ∀ r : Fin (Fintype.card (Fin q)), r ≠ r_k → ⟪b_eig r, v⟫_ℂ = 0 := by
      intro r hr
      let m : Fin q := Fin.cast (Fintype.card_fin q) r.rev
      have hrm : (Fin.cast (Fintype.card_fin q).symm m).rev = r := by
        ext; simp [m]
      have hmk : m ≠ k := by
        intro heq
        apply hr
        rw [← hrm, heq]
      have hm_eig : (floquetMatrix q a b θ).toEuclideanLin (b_eig r) =
          (floquetEigenvalue q a b θ m : ℂ) • b_eig r := by
        rw [← hrm]; exact heig_r m
      have hsymm : ⟪(floquetMatrix q a b θ).toEuclideanLin (b_eig r), v⟫_ℂ =
          ⟪b_eig r, (floquetMatrix q a b θ).toEuclideanLin v⟫_ℂ := hT _ _
      rw [hm_eig, hv, inner_smul_left, inner_smul_right, starRingEnd_apply, Complex.star_def,
        Complex.conj_ofReal] at hsymm
      have hsub : ((floquetEigenvalue q a b θ m : ℂ) - (floquetEigenvalue q a b θ k : ℂ)) *
          ⟪b_eig r, v⟫_ℂ = 0 := by linear_combination hsymm
      have hnz : (floquetEigenvalue q a b θ m : ℂ) - (floquetEigenvalue q a b θ k : ℂ) ≠ 0 := by
        rw [← Complex.ofReal_sub, ne_eq, Complex.ofReal_eq_zero, sub_eq_zero]
        exact hmono.injective.ne hmk
      exact (mul_eq_zero.mp hsub).resolve_left hnz
    rw [Finset.sum_eq_single r_k]
    · intro r _ hr
      rw [hcoeff r hr, zero_smul]
    · exact fun h ↦ absurd (Finset.mem_univ r_k) h
  · rw [Submodule.span_singleton_le_iff_mem, mem_floquetEigenspace_iff]
    exact heig_r k

/-- Resolution of the identity $\sum_{k=0}^{q-1} P_k(\theta) = I$ when $\sin(2\pi\theta) \neq 0$. -/
theorem sum_floquetSpectralProj {q : ℕ} (hq : 0 < q) {a b : LInftyReal}
    (ha : ∀ n : ℤ, 0 < a n) {θ : ℝ} (hθ : Real.sin (2 * Real.pi * θ) ≠ 0) :
    ∑ k : Fin q, floquetSpectralProj q a b θ k = 1 := by
  let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_floquetMatrix q a b θ)
  let b_eig := hT.eigenvectorBasis finrank_euclideanSpace
  let e : Fin q ≃ Fin (Fintype.card (Fin q)) :=
    (Fin.castOrderIso (Fintype.card_fin q).symm).toEquiv.trans Fin.revPerm
  apply (Matrix.toEuclideanLin : Matrix (Fin q) (Fin q) ℂ ≃ₗ[ℂ] _).injective
  rw [map_sum, toEuclideanLin_one_eq]
  ext v : 1
  rw [LinearMap.sum_apply, LinearMap.id_apply]
  have hterm (k : Fin q) :
      (floquetSpectralProj q a b θ k).toEuclideanLin v = ⟪b_eig (e k), v⟫_ℂ • b_eig (e k) := by
    rw [toEuclideanLin_floquetSpectralProj,
      floquetEigenspace_eq_span_of_sin_ne_zero hq ha hθ k]
    exact Submodule.starProjection_unit_singleton ℂ (b_eig.orthonormal.norm_eq_one _) v
  simp_rw [hterm]
  rw [e.sum_comp (fun r ↦ ⟪b_eig r, v⟫_ℂ • b_eig r)]
  exact b_eig.sum_repr' v

/-- Lagrange interpolation formula for $P_k(\theta)$ away from $\sin(2\pi\theta) = 0$
(`Appendix B`):
$P_k(\theta) = \prod_{m \neq k} (\lambda_{q,k}(\theta) - \lambda_{q,m}(\theta))^{-1}
(\mathfrak{J}_q(\theta) - \lambda_{q,m}(\theta) I)$. -/
theorem floquetSpectralProj_eq_lagrange {q : ℕ} (hq : 0 < q) {a b : LInftyReal}
    (ha : ∀ n : ℤ, 0 < a n) {θ : ℝ} (hθ : Real.sin (2 * Real.pi * θ) ≠ 0) (k : Fin q) :
    floquetSpectralProj q a b θ k =
      Polynomial.aeval (floquetMatrix q a b θ)
        (∏ m ∈ Finset.univ.erase k,
          Polynomial.C (((floquetEigenvalue q a b θ k -
            floquetEigenvalue q a b θ m)⁻¹ : ℝ) : ℂ) *
            (Polynomial.X - Polynomial.C (floquetEigenvalue q a b θ m : ℂ))) := by
  let J := floquetMatrix q a b θ
  let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_floquetMatrix q a b θ)
  let b_eig := hT.eigenvectorBasis finrank_euclideanSpace
  let e : Fin q ≃ Fin (Fintype.card (Fin q)) :=
    (Fin.castOrderIso (Fintype.card_fin q).symm).toEquiv.trans Fin.revPerm
  have heig (j : Fin q) :
      J.toEuclideanLin (b_eig (e j)) = (floquetEigenvalue q a b θ j : ℂ) • b_eig (e j) := by
    have h := hT.apply_eigenvectorBasis finrank_euclideanSpace (e j)
    have hμ : (hT.eigenvalues finrank_euclideanSpace (e j) : ℝ) = floquetEigenvalue q a b θ j := by
      simp [e, floquetEigenvalue_def, Matrix.IsHermitian.eigenvaluesInc_def,
        Matrix.IsHermitian.eigenvalues₀]
    rwa [hμ] at h
  have haeval_factor (m : Fin q) (v : EuclideanSpace ℂ (Fin q)) :
      (Polynomial.aeval J
          (Polynomial.C (((floquetEigenvalue q a b θ k -
            floquetEigenvalue q a b θ m)⁻¹ : ℝ) : ℂ) *
            (Polynomial.X - Polynomial.C (floquetEigenvalue q a b θ m : ℂ)))).toEuclideanLin v =
        (((floquetEigenvalue q a b θ k - floquetEigenvalue q a b θ m)⁻¹ : ℝ) : ℂ) •
          (J.toEuclideanLin v - (floquetEigenvalue q a b θ m : ℂ) • v) := by
    rw [map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, map_sub,
      Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul, map_smul, map_sub, map_smul, toEuclideanLin_one_eq]
    simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply]
  have haeval_prod :
      ∀ (s : Finset (Fin q)) (j : Fin q),
        (Polynomial.aeval J (∏ m ∈ s,
          Polynomial.C (((floquetEigenvalue q a b θ k -
            floquetEigenvalue q a b θ m)⁻¹ : ℝ) : ℂ) *
            (Polynomial.X - Polynomial.C (floquetEigenvalue q a b θ m : ℂ)))).toEuclideanLin
          (b_eig (e j)) =
        (∏ m ∈ s,
          (((floquetEigenvalue q a b θ k - floquetEigenvalue q a b θ m)⁻¹ : ℝ) : ℂ) *
            ((floquetEigenvalue q a b θ j : ℂ) - (floquetEigenvalue q a b θ m : ℂ))) •
          b_eig (e j) := by
    intro s j
    classical
    induction s using Finset.induction_on with
    | empty => simp [map_one]
    | @insert m s hm ih =>
      rw [Finset.prod_insert hm, map_mul, toEuclideanLin_mul_eq, LinearMap.comp_apply, ih,
        map_smul, haeval_factor m, heig j, ← sub_smul, smul_smul, smul_smul, Finset.prod_insert hm]
      congr 1
      ring
  have hmono : StrictMono (floquetEigenvalue q a b θ) := floquetEigenvalue_strictMono hq ha hθ
  apply (Matrix.toEuclideanLin : Matrix (Fin q) (Fin q) ℂ ≃ₗ[ℂ] _).injective
  refine LinearMap.ext fun v ↦ ?_
  have hv : v = ∑ j : Fin q, ⟪b_eig (e j), v⟫_ℂ • b_eig (e j) := by
    rw [e.sum_comp (fun r ↦ ⟪b_eig r, v⟫_ℂ • b_eig r)]
    exact (b_eig.sum_repr' v).symm
  conv_lhs => rw [hv, map_sum]
  conv_rhs => rw [hv, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [map_smul]
  congr 1
  rw [haeval_prod (Finset.univ.erase k) j, toEuclideanLin_floquetSpectralProj,
    floquetEigenspace_eq_span_of_sin_ne_zero hq ha hθ k,
    Submodule.starProjection_unit_singleton ℂ (b_eig.orthonormal.norm_eq_one _)]
  change ⟪b_eig (e k), b_eig (e j)⟫_ℂ • b_eig (e k) = _
  by_cases hjk : j = k
  · subst hjk
    have hprod1 : (∏ m ∈ Finset.univ.erase j,
        (((floquetEigenvalue q a b θ j - floquetEigenvalue q a b θ m)⁻¹ : ℝ) : ℂ) *
          ((floquetEigenvalue q a b θ j : ℂ) - (floquetEigenvalue q a b θ m : ℂ))) = 1 := by
      refine Finset.prod_eq_one fun m hm ↦ ?_
      have hne : floquetEigenvalue q a b θ j - floquetEigenvalue q a b θ m ≠ 0 :=
        sub_ne_zero.mpr (hmono.injective.ne (Finset.mem_erase.mp hm).1.symm)
      rw [← Complex.ofReal_sub, ← Complex.ofReal_mul, inv_mul_cancel₀ hne, Complex.ofReal_one]
    rw [b_eig.inner_eq_one, one_smul, hprod1, one_smul]
  · have horth : ⟪b_eig (e k), b_eig (e j)⟫_ℂ = 0 :=
      b_eig.inner_eq_zero (e.injective.ne (Ne.symm hjk))
    have hprod0 : (∏ m ∈ Finset.univ.erase k,
        (((floquetEigenvalue q a b θ k - floquetEigenvalue q a b θ m)⁻¹ : ℝ) : ℂ) *
          ((floquetEigenvalue q a b θ j : ℂ) - (floquetEigenvalue q a b θ m : ℂ))) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩) ?_
      simp
    rw [horth, zero_smul, hprod0, zero_smul]

/-! ### Floquet Group-Velocity Identity (`[DYL, Eq. (10)]`) -/

private lemma differentiableAt_floquetMatrix_apply (q : ℕ) (a b : LInftyReal) (θ : ℝ)
    (i j : Fin q) :
    DifferentiableAt ℝ (fun x : ℝ ↦ floquetMatrix q a b x i j) θ :=
  (hasDerivAt_floquetMatrix_apply q a b θ i j).differentiableAt

private lemma differentiableAt_matrix_mul {q : ℕ} {f g : ℝ → Matrix (Fin q) (Fin q) ℂ}
    {θ : ℝ} (hf : ∀ i j, DifferentiableAt ℝ (fun x ↦ f x i j) θ)
    (hg : ∀ i j, DifferentiableAt ℝ (fun x ↦ g x i j) θ) (i j : Fin q) :
    DifferentiableAt ℝ (fun x ↦ (f x * g x) i j) θ := by
  simp only [Matrix.mul_apply]
  exact DifferentiableAt.fun_sum fun k _ ↦ (hf i k).mul (hg k j)

private lemma differentiableAt_lagrange_factor_coeff {q : ℕ} (hq : 0 < q) {a b : LInftyReal}
    (ha : ∀ n : ℤ, 0 < a n) {θ : ℝ} (hθ : Real.sin (2 * Real.pi * θ) ≠ 0)
    (k m : Fin q) (hm : m ∈ Finset.univ.erase k) (n : ℕ) :
    DifferentiableAt ℝ (fun x ↦
      (Polynomial.C (((floquetEigenvalue q a b x k -
        floquetEigenvalue q a b x m)⁻¹ : ℝ) : ℂ) *
        (Polynomial.X - Polynomial.C (floquetEigenvalue q a b x m : ℂ))).coeff n) θ := by
  have hdk : DifferentiableAt ℝ (fun x ↦ floquetEigenvalue q a b x k) θ :=
    (analyticAt_floquetEigenvalue hq ha hθ k).differentiableAt
  have hdm : DifferentiableAt ℝ (fun x ↦ floquetEigenvalue q a b x m) θ :=
    (analyticAt_floquetEigenvalue hq ha hθ m).differentiableAt
  have hsub_ne : floquetEigenvalue q a b θ k - floquetEigenvalue q a b θ m ≠ 0 :=
    sub_ne_zero.mpr
      ((floquetEigenvalue_strictMono hq ha hθ).injective.ne (Finset.mem_erase.mp hm).1.symm)
  have hinv : DifferentiableAt ℝ
      (fun x ↦ (((floquetEigenvalue q a b x k - floquetEigenvalue q a b x m)⁻¹ : ℝ) : ℂ)) θ :=
    (((hdk.sub hdm).inv hsub_ne).hasDerivAt.ofReal_comp).differentiableAt
  have hmc : DifferentiableAt ℝ (fun x ↦ (floquetEigenvalue q a b x m : ℂ)) θ :=
    (hdm.hasDerivAt.ofReal_comp).differentiableAt
  have hcf : (fun x ↦ (Polynomial.C (((floquetEigenvalue q a b x k -
      floquetEigenvalue q a b x m)⁻¹ : ℝ) : ℂ) *
      (Polynomial.X - Polynomial.C (floquetEigenvalue q a b x m : ℂ))).coeff n) =
      fun x ↦ (((floquetEigenvalue q a b x k - floquetEigenvalue q a b x m)⁻¹ : ℝ) : ℂ) *
        ((if n = 1 then (1 : ℂ) else 0) -
          if n = 0 then (floquetEigenvalue q a b x m : ℂ) else 0) := by
    ext x
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_X,
      Polynomial.coeff_C]
    simp only [eq_comm]
  rw [hcf]
  rcases n with _ | _ | n
  · simpa using hinv.fun_mul hmc.fun_neg
  · simpa using hinv
  · have hne1 : n + 1 + 1 ≠ 1 := by omega
    have hne0 : n + 1 + 1 ≠ 0 := by omega
    simp only [hne1, hne0, ↓reduceIte, sub_zero, mul_zero, differentiableAt_const]

private lemma continuousAt_lagrange_factor_coeff {q : ℕ} (hq : 0 < q) {a b : LInftyReal}
    (ha : ∀ n : ℤ, 0 < a n) {θ : ℝ} (hθ : Real.sin (2 * Real.pi * θ) ≠ 0)
    (k m : Fin q) (hm : m ∈ Finset.univ.erase k) (n : ℕ) :
    ContinuousAt (fun x ↦
      (Polynomial.C (((floquetEigenvalue q a b x k -
        floquetEigenvalue q a b x m)⁻¹ : ℝ) : ℂ) *
        (Polynomial.X - Polynomial.C (floquetEigenvalue q a b x m : ℂ))).coeff n) θ :=
  (differentiableAt_lagrange_factor_coeff hq ha hθ k m hm n).continuousAt

private lemma differentiableAt_finset_prod_coeff {ι : Type*} (t : Finset ι)
    (f : ι → ℝ → Polynomial ℂ) {θ : ℝ}
    (hf : ∀ m ∈ t, ∀ n : ℕ, DifferentiableAt ℝ (fun x ↦ (f m x).coeff n) θ) (n : ℕ) :
    DifferentiableAt ℝ (fun x ↦ (∏ m ∈ t, f m x).coeff n) θ := by
  classical
  induction t using Finset.induction_on generalizing n with
  | empty => simp only [Finset.prod_empty, Polynomial.coeff_one]; exact differentiableAt_const _
  | @insert m s hm ih =>
    have hcoeff : (fun x ↦ (∏ m' ∈ insert m s, f m' x).coeff n) =
        fun x ↦ ∑ p ∈ Finset.antidiagonal n, (f m x).coeff p.1 * (∏ m' ∈ s, f m' x).coeff p.2 := by
      ext x; rw [Finset.prod_insert hm, Polynomial.coeff_mul]
    rw [hcoeff]
    exact DifferentiableAt.fun_sum fun p _ ↦
      (hf m (Finset.mem_insert_self m s) p.1).mul
        (ih (fun m' hm' ↦ hf m' (Finset.mem_insert_of_mem hm')) p.2)

private lemma natDegree_lagrange_poly_le {q : ℕ} (a b : LInftyReal) (k : Fin q) (x : ℝ) :
    (∏ m ∈ Finset.univ.erase k,
      Polynomial.C (((floquetEigenvalue q a b x k -
        floquetEigenvalue q a b x m)⁻¹ : ℝ) : ℂ) *
        (Polynomial.X - Polynomial.C (floquetEigenvalue q a b x m : ℂ))).natDegree ≤ q := by
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc ∑ m ∈ Finset.univ.erase k,
        (Polynomial.C (((floquetEigenvalue q a b x k -
          floquetEigenvalue q a b x m)⁻¹ : ℝ) : ℂ) *
          (Polynomial.X - Polynomial.C (floquetEigenvalue q a b x m : ℂ))).natDegree
      ≤ ∑ _ ∈ Finset.univ.erase k, 1 := by
        refine Finset.sum_le_sum fun m _ ↦ ?_
        refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
        refine (Polynomial.natDegree_sub_le _ _).trans ?_
        simp [Polynomial.natDegree_X, Polynomial.natDegree_C]
    _ ≤ q := by simp

private lemma differentiableAt_floquetSpectralProj_apply {q : ℕ} (hq : 0 < q)
    {a b : LInftyReal} (ha : ∀ n : ℤ, 0 < a n) {θ : ℝ}
    (hθ : Real.sin (2 * Real.pi * θ) ≠ 0) (k i j : Fin q) :
    DifferentiableAt ℝ (fun x : ℝ ↦ floquetSpectralProj q a b x k i j) θ := by
  classical
  let fac : Fin q → ℝ → Polynomial ℂ := fun m x ↦
    Polynomial.C (((floquetEigenvalue q a b x k -
      floquetEigenvalue q a b x m)⁻¹ : ℝ) : ℂ) *
      (Polynomial.X - Polynomial.C (floquetEigenvalue q a b x m : ℂ))
  let P : ℝ → Polynomial ℂ := fun x ↦ ∏ m ∈ Finset.univ.erase k, fac m x
  have hopen : IsOpen {x : ℝ | Real.sin (2 * Real.pi * x) ≠ 0} :=
    isOpen_ne_fun (Real.continuous_sin.comp (continuous_const.mul continuous_id)) continuous_const
  have hev : (fun x : ℝ ↦ floquetSpectralProj q a b x k i j) =ᶠ[𝓝 θ]
      fun x : ℝ ↦ (Polynomial.aeval (floquetMatrix q a b x) (P x)) i j := by
    filter_upwards [hopen.mem_nhds hθ] with x hx
    rw [floquetSpectralProj_eq_lagrange hq ha hx k]
  refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
  have hcoeff : ∀ n : ℕ, DifferentiableAt ℝ (fun x ↦ (P x).coeff n) θ :=
    differentiableAt_finset_prod_coeff (Finset.univ.erase k) fac
      fun m hm n ↦ differentiableAt_lagrange_factor_coeff hq ha hθ k m hm n
  have hsum_eq : (fun x ↦ (Polynomial.aeval (floquetMatrix q a b x) (P x)) i j) =
      fun x ↦ ∑ n ∈ Finset.range (q + 1),
        (P x).coeff n * ((floquetMatrix q a b x ^ n) i j) := by
    ext x
    rw [Polynomial.aeval_eq_sum_range'
      (lt_of_le_of_lt (natDegree_lagrange_poly_le a b k x) (Nat.lt_succ_self q))]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rfl
  rw [hsum_eq]
  have hpow : ∀ n : ℕ, ∀ i' j' : Fin q,
      DifferentiableAt ℝ (fun x ↦ (floquetMatrix q a b x ^ n) i' j') θ := by
    intro n; induction n with
    | zero => intro i' j'; simp only [pow_zero]; exact differentiableAt_const _
    | succ n ih =>
      intro i' j'; simp_rw [pow_succ]
      exact differentiableAt_matrix_mul ih
        (fun u v ↦ differentiableAt_floquetMatrix_apply q a b θ u v) i' j'
  exact DifferentiableAt.fun_sum fun n _ ↦ (hcoeff n).mul (hpow n i j)

private lemma hasDerivAt_toEuclideanLin_apply {q : ℕ} (M M' : Matrix (Fin q) (Fin q) ℂ)
    (f : ℝ → Matrix (Fin q) (Fin q) ℂ) {θ : ℝ}
    (hf : ∀ i j, HasDerivAt (fun x ↦ f x i j) (M' i j) θ)
    (w : ℝ → EuclideanSpace ℂ (Fin q)) {w₀ w' : EuclideanSpace ℂ (Fin q)}
    (hw : HasDerivAt w w' θ) (hw₀ : w θ = w₀) (hf₀ : f θ = M) :
    HasDerivAt (fun x ↦ (f x).toEuclideanLin (w x))
      (M'.toEuclideanLin w₀ + M.toEuclideanLin w') θ := by
  have hcomp : ∀ i : Fin q, HasDerivAt (fun x ↦ ((f x).toEuclideanLin (w x)).ofLp i)
      ((M'.toEuclideanLin w₀ + M.toEuclideanLin w').ofLp i) θ := by
    intro i
    have hi_eq : (fun x ↦ ((f x).toEuclideanLin (w x)).ofLp i) =
        fun x ↦ ∑ j : Fin q, f x i j * (w x).ofLp j := by
      ext x; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [hi_eq]
    let e_lp : EuclideanSpace ℂ (Fin q) →L[ℝ] (Fin q → ℂ) :=
      (EuclideanSpace.equiv (Fin q) ℂ).toContinuousLinearMap.restrictScalars ℝ
    let proj_j (j : Fin q) : (Fin q → ℂ) →L[ℝ] ℂ :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin q ↦ ℂ) j).restrictScalars ℝ
    have hwj (j : Fin q) : HasDerivAt (fun x ↦ (w x).ofLp j) (w'.ofLp j) θ :=
      ((proj_j j).comp e_lp).hasFDerivAt.comp_hasDerivAt θ hw
    have hsum := HasDerivAt.fun_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin q))) ↦
      (hf i j).mul (hwj j)
    refine hsum.congr_deriv ?_
    simp only [WithLp.ofLp_add, Pi.add_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, hw₀, hf₀, Finset.sum_add_distrib]
  have hpi : HasDerivAt (fun x ↦ ((f x).toEuclideanLin (w x)).ofLp)
      (M'.toEuclideanLin w₀ + M.toEuclideanLin w').ofLp θ := by
    let φ' : Fin q → ℝ →L[ℝ] ℂ := fun i ↦
      ContinuousLinearMap.toSpanSingleton ℝ ((M'.toEuclideanLin w₀ + M.toEuclideanLin w').ofLp i)
    refine (hasFDerivAt_pi.mpr fun i ↦ (hcomp i).hasFDerivAt).hasDerivAt.congr_deriv ?_
    ext i; simp [ContinuousLinearMap.pi_apply, ContinuousLinearMap.toSpanSingleton_apply]
  exact ((EuclideanSpace.equiv (Fin q) ℂ).symm.toContinuousLinearMap.restrictScalars
    ℝ).hasFDerivAt.comp_hasDerivAt θ hpi

private lemma inner_floquetMatrixDeriv_eigenvector {q : ℕ} (hq : 0 < q) {a b : LInftyReal}
    (ha : ∀ n : ℤ, 0 < a n) {θ : ℝ} (hθ : Real.sin (2 * Real.pi * θ) ≠ 0) (k : Fin q)
    {v : EuclideanSpace ℂ (Fin q)}
    (hv : (floquetMatrix q a b θ).toEuclideanLin v = (floquetEigenvalue q a b θ k : ℂ) • v)
    (hv_norm : ‖v‖ = 1) :
    ⟪v, (floquetMatrixDeriv q a θ).toEuclideanLin v⟫_ℂ =
      ((deriv (fun x : ℝ ↦ floquetEigenvalue q a b x k) θ : ℝ) : ℂ) := by
  let w : ℝ → EuclideanSpace ℂ (Fin q) := fun x ↦ (floquetSpectralProj q a b x k).toEuclideanLin v
  have hw_diff : DifferentiableAt ℝ w θ := by
    have hpi : DifferentiableAt ℝ (fun x ↦ (w x).ofLp) θ := by
      rw [differentiableAt_pi]
      intro i
      have hi_eq : (fun x ↦ (w x).ofLp i) =
          fun x ↦ ∑ j : Fin q, floquetSpectralProj q a b x k i j * v.ofLp j := by
        ext x; simp [w, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      rw [hi_eq]
      exact DifferentiableAt.fun_sum fun j _ ↦
        (differentiableAt_floquetSpectralProj_apply hq ha hθ k i j).mul_const _
    exact ((EuclideanSpace.equiv (Fin q) ℂ).symm.toContinuousLinearMap.restrictScalars
      ℝ).differentiableAt.comp θ hpi
  have hw_deriv := hw_diff.hasDerivAt
  have hwθ : w θ = v := by
    dsimp only [w]
    rw [toEuclideanLin_floquetSpectralProj, Submodule.starProjection_eq_self_iff,
      mem_floquetEigenspace_iff]
    exact hv
  have hJw : HasDerivAt (fun x ↦ (floquetMatrix q a b x).toEuclideanLin (w x))
      ((floquetMatrixDeriv q a θ).toEuclideanLin v +
        (floquetMatrix q a b θ).toEuclideanLin (deriv w θ)) θ :=
    hasDerivAt_toEuclideanLin_apply (floquetMatrix q a b θ) (floquetMatrixDeriv q a θ)
      (floquetMatrix q a b) (fun i j ↦ hasDerivAt_floquetMatrix_apply q a b θ i j)
      w hw_deriv hwθ rfl
  have hLHS : HasDerivAt (fun x ↦ ⟪v, (floquetMatrix q a b x).toEuclideanLin (w x)⟫_ℂ)
      ⟪v, (floquetMatrixDeriv q a θ).toEuclideanLin v +
        (floquetMatrix q a b θ).toEuclideanLin (deriv w θ)⟫_ℂ θ := by
    simpa only [inner_zero_left, add_zero] using HasDerivAt.inner ℂ (hasDerivAt_const θ v) hJw
  have heigD : HasDerivAt (fun x ↦ (floquetEigenvalue q a b x k : ℂ))
      ((deriv (fun x : ℝ ↦ floquetEigenvalue q a b x k) θ : ℝ) : ℂ) θ :=
    (analyticAt_floquetEigenvalue hq ha hθ (b := b) k).differentiableAt.hasDerivAt.ofReal_comp
  have hRHS : HasDerivAt (fun x ↦ (floquetEigenvalue q a b x k : ℂ) * ⟪v, w x⟫_ℂ)
      (((deriv (fun x : ℝ ↦ floquetEigenvalue q a b x k) θ : ℝ) : ℂ) * ⟪v, v⟫_ℂ +
        (floquetEigenvalue q a b θ k : ℂ) * ⟪v, deriv w θ⟫_ℂ) θ := by
    have hin : HasDerivAt (fun x ↦ ⟪v, w x⟫_ℂ) ⟪v, deriv w θ⟫_ℂ θ := by
      simpa only [inner_zero_left, add_zero] using
        HasDerivAt.inner ℂ (hasDerivAt_const θ v) hw_deriv
    have hmul := heigD.mul hin
    rw [hwθ] at hmul
    exact hmul
  have heq_fn : (fun x ↦ ⟪v, (floquetMatrix q a b x).toEuclideanLin (w x)⟫_ℂ) =
      fun x ↦ (floquetEigenvalue q a b x k : ℂ) * ⟪v, w x⟫_ℂ := by
    ext x
    have heig_x : (floquetMatrix q a b x).toEuclideanLin (w x) =
        (floquetEigenvalue q a b x k : ℂ) • w x := by
      dsimp only [w]
      rw [toEuclideanLin_floquetSpectralProj]
      exact (mem_floquetEigenspace_iff q a b x k _).mp (Submodule.starProjection_apply_mem _ v)
    rw [heig_x, inner_smul_right]
  rw [heq_fn] at hLHS
  have huniq := hLHS.unique hRHS
  have hsymm : ⟪v, (floquetMatrix q a b θ).toEuclideanLin (deriv w θ)⟫_ℂ =
      (floquetEigenvalue q a b θ k : ℂ) * ⟪v, deriv w θ⟫_ℂ := by
    have hJ : (floquetMatrix q a b θ).toEuclideanLin.IsSymmetric :=
      Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_floquetMatrix q a b θ)
    rw [← hJ v (deriv w θ), hv, inner_smul_left, starRingEnd_apply, Complex.star_def,
      Complex.conj_ofReal]
  have hvv : ⟪v, v⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hv_norm]; norm_num
  rw [inner_add_right, hsymm, hvv, mul_one] at huniq
  exact add_right_cancel huniq

/-- Floquet group-velocity identity (`[DYL, Eq. (10)]`, Section 4 line 624):
$P_k(\theta) A_q(\theta) P_k(\theta) = \frac{q}{2\pi} \dot{\lambda}_{q,k}(\theta) P_k(\theta)$
whenever $\sin(2\pi\theta) \neq 0$. -/
theorem floquetSpectralProj_mul_momentumMatrix_mul_floquetSpectralProj {q : ℕ} (hq : 0 < q)
    {a b : LInftyReal} (ha : ∀ n : ℤ, 0 < a n) {θ : ℝ}
    (hθ : Real.sin (2 * Real.pi * θ) ≠ 0) (k : Fin q) :
    floquetSpectralProj q a b θ k * momentumMatrix q a θ * floquetSpectralProj q a b θ k =
      (((q : ℝ) / (2 * Real.pi) * deriv (fun x ↦ floquetEigenvalue q a b x k) θ : ℝ) : ℂ) •
        floquetSpectralProj q a b θ k := by
  let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_floquetMatrix q a b θ)
  let b_eig := hT.eigenvectorBasis finrank_euclideanSpace
  let r_k : Fin (Fintype.card (Fin q)) := (Fin.cast (Fintype.card_fin q).symm k).rev
  let v : EuclideanSpace ℂ (Fin q) := b_eig r_k
  have hv_norm : ‖v‖ = 1 := b_eig.orthonormal.norm_eq_one r_k
  have hv_eig :
      (floquetMatrix q a b θ).toEuclideanLin v = (floquetEigenvalue q a b θ k : ℂ) • v := by
    have h := hT.apply_eigenvectorBasis finrank_euclideanSpace r_k
    have hμ : (hT.eigenvalues finrank_euclideanSpace r_k : ℝ) = floquetEigenvalue q a b θ k := by
      simp [r_k, floquetEigenvalue_def, Matrix.IsHermitian.eigenvaluesInc_def,
        Matrix.IsHermitian.eigenvalues₀]
    rwa [hμ] at h
  have hgauge := inner_floquetMatrixDeriv_eq_momentumMatrix hq a b θ hv_eig
  have hderiv := inner_floquetMatrixDeriv_eigenvector hq ha hθ k hv_eig hv_norm
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hpi0 : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hinner_A : ⟪v, (momentumMatrix q a θ).toEuclideanLin v⟫_ℂ =
      (((q : ℝ) / (2 * Real.pi) * deriv (fun x ↦ floquetEigenvalue q a b x k) θ : ℝ) : ℂ) := by
    rw [hderiv] at hgauge
    have hinv : (((q : ℝ) / (2 * Real.pi) : ℝ) : ℂ) *
        (((2 * Real.pi / (q : ℝ) : ℝ) : ℂ)) = 1 := by
      rw [← Complex.ofReal_mul]; norm_cast; field_simp [hq0, hpi0]
    calc ⟪v, (momentumMatrix q a θ).toEuclideanLin v⟫_ℂ
        = 1 * ⟪v, (momentumMatrix q a θ).toEuclideanLin v⟫_ℂ := (one_mul _).symm
      _ = (((q : ℝ) / (2 * Real.pi) : ℝ) : ℂ) *
            (((2 * Real.pi / (q : ℝ) : ℝ) : ℂ) *
              ⟪v, (momentumMatrix q a θ).toEuclideanLin v⟫_ℂ) := by rw [← mul_assoc, hinv]
      _ = (((q : ℝ) / (2 * Real.pi) : ℝ) : ℂ) *
            ((deriv (fun x : ℝ ↦ floquetEigenvalue q a b x k) θ : ℝ) : ℂ) := by rw [← hgauge]
      _ = (((q : ℝ) / (2 * Real.pi) *
            deriv (fun x ↦ floquetEigenvalue q a b x k) θ : ℝ) : ℂ) :=
          (Complex.ofReal_mul _ _).symm
  apply (Matrix.toEuclideanLin : Matrix (Fin q) (Fin q) ℂ ≃ₗ[ℂ] _).injective
  rw [toEuclideanLin_mul_eq, toEuclideanLin_mul_eq, map_smul]
  ext u : 1
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    toEuclideanLin_floquetSpectralProj, toEuclideanLin_floquetSpectralProj,
    floquetEigenspace_eq_span_of_sin_ne_zero hq ha hθ k,
    Submodule.starProjection_unit_singleton ℂ hv_norm,
    Submodule.starProjection_unit_singleton ℂ hv_norm,
    map_smul, inner_smul_right, hinner_A, smul_smul, mul_comm]

/-! ### Group-Velocity Fiber Matrix $Q_q(\theta)$ and Whole-Line Operator $Q_q$ -/

/-- Fiberwise group-velocity matrix $Q_q(\theta) = \frac{q}{2\pi} \sum_{k=0}^{q-1}
\dot{\lambda}_{q,k}(\theta) P_k(\theta)$ for $\sin(2\pi\theta) \neq 0$ (and $0$ on the
measure-zero set $\sin(2\pi\theta) = 0$; Eq. (46), line 585; Appendix B, line 997; see
`README.md` for the $1/(2\pi)$ factor on $[0, 1)$). -/
@[nolint defsWithUnderscore]
def groupVelocityMatrix (q : ℕ) (a b : LInftyReal) (θ : ℝ) : Matrix (Fin q) (Fin q) ℂ :=
  if Real.sin (2 * Real.pi * θ) = 0 then 0
  else (((q : ℝ) / (2 * Real.pi) : ℝ) : ℂ) •
    ∑ k : Fin q, ((deriv (fun x ↦ floquetEigenvalue q a b x k) θ : ℝ) : ℂ) •
      floquetSpectralProj q a b θ k

lemma groupVelocityMatrix_def (q : ℕ) (a b : LInftyReal) (θ : ℝ) :
    groupVelocityMatrix q a b θ =
      if Real.sin (2 * Real.pi * θ) = 0 then 0
      else (((q : ℝ) / (2 * Real.pi) : ℝ) : ℂ) •
        ∑ k : Fin q, ((deriv (fun x ↦ floquetEigenvalue q a b x k) θ : ℝ) : ℂ) •
          floquetSpectralProj q a b θ k := by rfl

/-- Pinch decomposition $Q_q(\theta) = \sum_{k=0}^{q-1} P_k(\theta) A_q(\theta) P_k(\theta)$
away from $\sin(2\pi\theta) = 0$. -/
theorem groupVelocityMatrix_eq_sum_pinch {q : ℕ} (hq : 0 < q) {a b : LInftyReal}
    (ha : ∀ n : ℤ, 0 < a n) {θ : ℝ} (hθ : Real.sin (2 * Real.pi * θ) ≠ 0) :
    groupVelocityMatrix q a b θ =
      ∑ k : Fin q,
        floquetSpectralProj q a b θ k * momentumMatrix q a θ * floquetSpectralProj q a b θ k := by
  rw [groupVelocityMatrix_def, ite_eq_right_iff.mpr (fun h ↦ (hθ h).elim)]
  simp_rw [floquetSpectralProj_mul_momentumMatrix_mul_floquetSpectralProj hq ha hθ,
    Complex.ofReal_mul, ← smul_smul, ← Finset.smul_sum]

private lemma isHermitian_finset_sum_local {ι q : ℕ} {s : Finset (Fin ι)}
    {f : Fin ι → Matrix (Fin q) (Fin q) ℂ} (hf : ∀ k ∈ s, (f k).IsHermitian) :
    (∑ k ∈ s, f k).IsHermitian := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Matrix.isHermitian_zero
  | @insert k s hk ih =>
    rw [Finset.sum_insert hk]
    exact (hf k (Finset.mem_insert_self k s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Each group-velocity fiber matrix $Q_q(\theta)$ is Hermitian. -/
theorem isHermitian_groupVelocityMatrix (q : ℕ) (a b : LInftyReal) (θ : ℝ) :
    (groupVelocityMatrix q a b θ).IsHermitian := by
  rw [groupVelocityMatrix_def]
  split_ifs
  · exact Matrix.isHermitian_zero
  · have hsa (r : ℝ) : IsSelfAdjoint (r : ℂ) := by
      rw [isSelfAdjoint_iff, Complex.star_def, Complex.conj_ofReal]
    refine (isHermitian_finset_sum_local fun k _ ↦
      (isHermitian_floquetSpectralProj q a b θ k).smul (hsa _)).smul (hsa _)

private lemma floquetEigenspace_add_one (q : ℕ) (a b : LInftyReal) (θ : ℝ) (k : Fin q) :
    floquetEigenspace q a b (θ + 1) k = floquetEigenspace q a b θ k := by
  simp only [floquetEigenspace_def, periodic_floquetMatrix, floquetEigenvalue_periodic]

private lemma floquetSpectralProj_add_one (q : ℕ) (a b : LInftyReal) (θ : ℝ) (k : Fin q) :
    floquetSpectralProj q a b (θ + 1) k = floquetSpectralProj q a b θ k := by
  simp only [floquetSpectralProj_def, floquetEigenspace_add_one]

/-- $1$-periodicity $Q_q(\theta + 1) = Q_q(\theta)$. -/
theorem periodic_groupVelocityMatrix (q : ℕ) (a b : LInftyReal) (θ : ℝ) :
    groupVelocityMatrix q a b (θ + 1) = groupVelocityMatrix q a b θ := by
  have hsin : Real.sin (2 * Real.pi * (θ + 1)) = Real.sin (2 * Real.pi * θ) := by
    rw [show 2 * Real.pi * (θ + 1) = 2 * Real.pi * θ + 2 * Real.pi by ring,
      Real.sin_add_two_pi]
  have hderiv (k : Fin q) :
      deriv (fun x ↦ floquetEigenvalue q a b x k) (θ + 1) =
        deriv (fun x ↦ floquetEigenvalue q a b x k) θ := by
    have hfun : (fun x ↦ floquetEigenvalue q a b (x + 1) k) =
        fun x ↦ floquetEigenvalue q a b x k :=
      funext fun x ↦ floquetEigenvalue_periodic q a b x k
    rw [← deriv_comp_add_const (fun x ↦ floquetEigenvalue q a b x k) 1 θ, hfun]
  simp only [groupVelocityMatrix_def, hsin, hderiv, floquetSpectralProj_add_one]

private lemma continuous_floquetPhase_local : Continuous floquetPhase := by
  have h : floquetPhase = fun θ : ℝ ↦ Complex.exp (2 * Real.pi * (θ : ℂ) * Complex.I) :=
    funext floquetPhase_def
  rw [h]
  exact Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul
    continuous_const)

private lemma continuous_floquetMatrix_apply_local (q : ℕ) (a b : LInftyReal) (i j : Fin q) :
    Continuous (fun θ : ℝ ↦ floquetMatrix q a b θ i j) := by
  have heq : (fun θ : ℝ ↦ floquetMatrix q a b θ i j) = fun θ : ℝ ↦
      (if i = j then (b (i.1 : ℤ) : ℂ) else 0) +
      (if (i.1 + 1) % q = j.1 then
        if i.1 + 1 = q then (a (i.1 : ℤ) : ℂ) * floquetPhase θ else (a (i.1 : ℤ) : ℂ) else 0) +
      (if (j.1 + 1) % q = i.1 then
        if j.1 + 1 = q then (a (j.1 : ℤ) : ℂ) * floquetPhase (-θ) else (a (j.1 : ℤ) : ℂ)
      else 0) := by
    ext θ; simp only [floquetMatrix_apply]; split_ifs <;> simp
  rw [heq]
  refine (continuous_const.add ?_).add ?_
  · split_ifs
    exacts [continuous_const.mul continuous_floquetPhase_local, continuous_const, continuous_const]
  · split_ifs
    exacts [continuous_const.mul (continuous_floquetPhase_local.comp continuous_neg),
      continuous_const, continuous_const]

private lemma continuous_momentumMatrix_apply_local (q : ℕ) (a : LInftyReal) (i j : Fin q) :
    Continuous (fun θ : ℝ ↦ momentumMatrix q a θ i j) := by
  have heq : (fun θ : ℝ ↦ momentumMatrix q a θ i j) = fun θ : ℝ ↦
      (if (i.1 + 1) % q = j.1 then
        if i.1 + 1 = q then Complex.I * (a (i.1 : ℤ) : ℂ) * floquetPhase θ
        else Complex.I * (a (i.1 : ℤ) : ℂ) else 0) +
      (if (j.1 + 1) % q = i.1 then
        if j.1 + 1 = q then -(Complex.I * (a (j.1 : ℤ) : ℂ)) * floquetPhase (-θ)
        else -(Complex.I * (a (j.1 : ℤ) : ℂ)) else 0) := by
    ext θ; simp only [momentumMatrix_apply]; split_ifs <;> simp
  rw [heq]
  refine Continuous.add ?_ ?_
  · split_ifs
    exacts [continuous_const.mul continuous_floquetPhase_local, continuous_const, continuous_const]
  · split_ifs
    exacts [continuous_const.mul (continuous_floquetPhase_local.comp continuous_neg),
      continuous_const, continuous_const]

private lemma continuousAt_finset_sum_local {ι α M : Type*} [TopologicalSpace α]
    [TopologicalSpace M] [AddCommMonoid M] [ContinuousAdd M] (s : Finset ι) (f : ι → α → M)
    (a : α) (hf : ∀ i ∈ s, ContinuousAt (f i) a) :
    ContinuousAt (fun x ↦ ∑ i ∈ s, f i x) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousAt_const]
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuousOn_finset_sum_local {ι α M : Type*} [TopologicalSpace α]
    [TopologicalSpace M] [AddCommMonoid M] [ContinuousAdd M] (s : Finset ι) (f : ι → α → M)
    (t : Set α) (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuousAt_finset_prod_coeff {ι : Type*} (t : Finset ι)
    (f : ι → ℝ → Polynomial ℂ) {θ : ℝ}
    (hf : ∀ m ∈ t, ∀ n : ℕ, ContinuousAt (fun x ↦ (f m x).coeff n) θ) (n : ℕ) :
    ContinuousAt (fun x ↦ (∏ m ∈ t, f m x).coeff n) θ := by
  classical
  induction t using Finset.induction_on generalizing n with
  | empty => simp only [Finset.prod_empty, Polynomial.coeff_one]; exact continuousAt_const
  | @insert m s hm ih =>
    have hcoeff : (fun x ↦ (∏ m' ∈ insert m s, f m' x).coeff n) =
        fun x ↦ ∑ p ∈ Finset.antidiagonal n, (f m x).coeff p.1 * (∏ m' ∈ s, f m' x).coeff p.2 := by
      ext x; rw [Finset.prod_insert hm, Polynomial.coeff_mul]
    rw [hcoeff]
    exact continuousAt_finset_sum_local _ _ θ fun p _ ↦
      (hf m (Finset.mem_insert_self m s) p.1).mul
        (ih (fun m' hm' ↦ hf m' (Finset.mem_insert_of_mem hm')) p.2)

/-- Entrywise measurability of `groupVelocityMatrix q a b`. -/
theorem measurable_groupVelocityMatrix {q : ℕ} (hq : 0 < q) {a b : LInftyReal}
    (ha : ∀ n : ℤ, 0 < a n) (i j : Fin q) :
    Measurable fun θ : ℝ ↦ groupVelocityMatrix q a b θ i j := by
  classical
  let s : Set ℝ := {θ : ℝ | Real.sin (2 * Real.pi * θ) = 0}
  have hs_meas : MeasurableSet s :=
    (isClosed_eq (Real.continuous_sin.comp (continuous_const.mul continuous_id))
      continuous_const).measurableSet
  let L : Fin q → ℝ → Matrix (Fin q) (Fin q) ℂ := fun k θ ↦
    Polynomial.aeval (floquetMatrix q a b θ)
      (∏ m ∈ Finset.univ.erase k,
        Polynomial.C (((floquetEigenvalue q a b θ k -
          floquetEigenvalue q a b θ m)⁻¹ : ℝ) : ℂ) *
          (Polynomial.X - Polynomial.C (floquetEigenvalue q a b θ m : ℂ)))
  let pinch : ℝ → ℂ := fun θ ↦ (∑ k : Fin q, L k θ * momentumMatrix q a θ * L k θ) i j
  have hcont_L : ∀ k (u v : Fin q), ContinuousOn (fun θ ↦ L k θ u v) sᶜ := by
    intro k u v θ hθ
    have hθ' : Real.sin (2 * Real.pi * θ) ≠ 0 := hθ
    let fk : Fin q → ℝ → Polynomial ℂ := fun m x ↦
      Polynomial.C (((floquetEigenvalue q a b x k -
        floquetEigenvalue q a b x m)⁻¹ : ℝ) : ℂ) *
        (Polynomial.X - Polynomial.C (floquetEigenvalue q a b x m : ℂ))
    let P : ℝ → Polynomial ℂ := fun x ↦ ∏ m ∈ Finset.univ.erase k, fk m x
    have hcoeff : ∀ n : ℕ, ContinuousAt (fun x ↦ (P x).coeff n) θ :=
      continuousAt_finset_prod_coeff (Finset.univ.erase k) fk
        fun m hm n ↦ continuousAt_lagrange_factor_coeff hq ha hθ' k m hm n
    have hpow_cont : ∀ n : ℕ, ∀ i' j' : Fin q,
        ContinuousAt (fun x ↦ (floquetMatrix q a b x ^ n) i' j') θ := by
      intro n; induction n with
      | zero => intro i' j'; simp only [pow_zero]; exact continuousAt_const
      | succ n ih =>
        intro i' j'; simp_rw [pow_succ, Matrix.mul_apply]
        exact continuousAt_finset_sum_local Finset.univ _ θ fun r _ ↦
          (ih i' r).mul (continuous_floquetMatrix_apply_local q a b r j').continuousAt
    have hsum_eq : (fun x ↦ L k x u v) =
        fun x ↦ ∑ n ∈ Finset.range (q + 1),
          (P x).coeff n * ((floquetMatrix q a b x ^ n) u v) := by
      ext x; dsimp only [L]
      rw [Polynomial.aeval_eq_sum_range'
        (lt_of_le_of_lt (natDegree_lagrange_poly_le a b k x) (Nat.lt_succ_self q))]
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rfl
    rw [hsum_eq]
    exact (continuousAt_finset_sum_local (Finset.range (q + 1)) _ θ fun n _ ↦
      (hcoeff n).mul (hpow_cont n u v)).continuousWithinAt
  have hcont_pinch : ContinuousOn pinch sᶜ := by
    have hmat_mul : ∀ k u v, ContinuousOn (fun θ ↦ (L k θ * momentumMatrix q a θ * L k θ) u v)
        sᶜ := by
      intro k u v; simp_rw [Matrix.mul_apply]
      refine continuousOn_finset_sum_local Finset.univ _ sᶜ fun r _ ↦
        ContinuousOn.mul (continuousOn_finset_sum_local Finset.univ _ sᶜ fun w _ ↦
          (hcont_L k u w).mul (continuous_momentumMatrix_apply_local q a w r).continuousOn)
          (hcont_L k r v)
    simp only [pinch, Matrix.sum_apply]
    exact continuousOn_finset_sum_local Finset.univ _ sᶜ fun k _ ↦ hmat_mul k i j
  have hpiece : (fun θ : ℝ ↦ groupVelocityMatrix q a b θ i j) = s.piecewise (fun _ ↦ 0) pinch := by
    ext θ
    by_cases hθ : Real.sin (2 * Real.pi * θ) = 0
    · simp [s, Set.piecewise, hθ, groupVelocityMatrix_def]
    · have hθ_mem : θ ∉ s := hθ
      simp only [s, Set.piecewise, hθ_mem, ↓reduceIte]
      rw [groupVelocityMatrix_eq_sum_pinch hq ha hθ]
      simp only [pinch, L, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [floquetSpectralProj_eq_lagrange hq ha hθ k]
  rw [hpiece]
  exact ContinuousOn.measurable_piecewise continuousOn_const hcont_pinch hs_meas

private lemma floquetSpectralProj_apply_ortho {q : ℕ} (hq : 0 < q) {a b : LInftyReal}
    (ha : ∀ n : ℤ, 0 < a n) {θ : ℝ} (hθ : Real.sin (2 * Real.pi * θ) ≠ 0)
    (v : EuclideanSpace ℂ (Fin q)) {j k : Fin q} (hjk : j ≠ k) :
    ⟪(floquetSpectralProj q a b θ j).toEuclideanLin v,
      (floquetSpectralProj q a b θ k).toEuclideanLin v⟫_ℂ = 0 := by
  have hmem_j : (floquetSpectralProj q a b θ j).toEuclideanLin v ∈ floquetEigenspace q a b θ j := by
    rw [toEuclideanLin_floquetSpectralProj]; exact Submodule.starProjection_apply_mem _ v
  have hmem_k : (floquetSpectralProj q a b θ k).toEuclideanLin v ∈ floquetEigenspace q a b θ k := by
    rw [toEuclideanLin_floquetSpectralProj]; exact Submodule.starProjection_apply_mem _ v
  exact (eigenspace_ortho_of_ne ((floquetEigenvalue_strictMono hq ha hθ).injective.ne hjk)).inner_eq
    hmem_j hmem_k

private lemma inner_groupVelocityMatrix_self_sq {q : ℕ} (hq : 0 < q) {a b : LInftyReal}
    (ha : ∀ n : ℤ, 0 < a n) {θ : ℝ} (hθ : Real.sin (2 * Real.pi * θ) ≠ 0)
    (v : EuclideanSpace ℂ (Fin q)) :
    ‖(groupVelocityMatrix q a b θ).toEuclideanLin v‖ ^ 2 =
      ((q : ℝ) / (2 * Real.pi)) ^ 2 *
        ∑ k : Fin q, (deriv (fun x ↦ floquetEigenvalue q a b x k) θ) ^ 2 *
          ‖(floquetSpectralProj q a b θ k).toEuclideanLin v‖ ^ 2 := by
  let c : Fin q → ℝ := fun k ↦
    (q : ℝ) / (2 * Real.pi) * deriv (fun x ↦ floquetEigenvalue q a b x k) θ
  let u : Fin q → EuclideanSpace ℂ (Fin q) := fun k ↦
    (floquetSpectralProj q a b θ k).toEuclideanLin v
  have hQ_apply : (groupVelocityMatrix q a b θ).toEuclideanLin v =
      ∑ k : Fin q, (c k : ℂ) • u k := by
    rw [groupVelocityMatrix_def, ite_eq_right_iff.mpr (fun h ↦ (hθ h).elim), map_smul, map_sum,
      LinearMap.smul_apply, LinearMap.sum_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [map_smul, LinearMap.smul_apply, smul_smul, c, u, Complex.ofReal_mul]
  have hnorm_sq : ‖∑ k : Fin q, (c k : ℂ) • u k‖ ^ 2 = ∑ k : Fin q, c k ^ 2 * ‖u k‖ ^ 2 := by
    have h1 : ((‖∑ k : Fin q, (c k : ℂ) • u k‖ ^ 2 : ℝ) : ℂ) =
        ⟪∑ j : Fin q, (c j : ℂ) • u j, ∑ k : Fin q, (c k : ℂ) • u k⟫_ℂ := by
      simp [inner_self_eq_norm_sq_to_K]
    rw [sum_inner] at h1
    simp_rw [inner_sum, inner_smul_left, inner_smul_right, starRingEnd_apply, Complex.star_def,
      Complex.conj_ofReal] at h1
    have hdiag (j : Fin q) :
        (∑ k : Fin q, (c j : ℂ) * ((c k : ℂ) * ⟪u j, u k⟫_ℂ)) =
          ((c j ^ 2 * ‖u j‖ ^ 2 : ℝ) : ℂ) := by
      rw [Finset.sum_eq_single j]
      · simp [inner_self_eq_norm_sq_to_K]; ring
      · intro k _ hkj
        rw [floquetSpectralProj_apply_ortho hq ha hθ v hkj.symm, mul_zero, mul_zero]
      · intro h; exact absurd (Finset.mem_univ j) h
    simp_rw [hdiag, ← Complex.ofReal_sum] at h1
    exact Complex.ofReal_injective h1
  rw [hQ_apply, hnorm_sq]
  simp only [c, mul_pow]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private lemma sum_norm_sq_floquetSpectralProj_apply {q : ℕ} (hq : 0 < q)
    {a b : LInftyReal} (ha : ∀ n : ℤ, 0 < a n) {θ : ℝ}
    (hθ : Real.sin (2 * Real.pi * θ) ≠ 0) (v : EuclideanSpace ℂ (Fin q)) :
    ∑ k : Fin q, ‖(floquetSpectralProj q a b θ k).toEuclideanLin v‖ ^ 2 = ‖v‖ ^ 2 := by
  let u : Fin q → EuclideanSpace ℂ (Fin q) := fun k ↦
    (floquetSpectralProj q a b θ k).toEuclideanLin v
  have hsum : ∑ k : Fin q, u k = v := by
    have h := congrArg (fun M : Matrix (Fin q) (Fin q) ℂ ↦ M.toEuclideanLin v)
      (sum_floquetSpectralProj (b := b) hq ha hθ)
    rw [map_sum, LinearMap.sum_apply, toEuclideanLin_one_eq, LinearMap.id_apply] at h
    exact h
  have h1 : ((‖v‖ ^ 2 : ℝ) : ℂ) = ⟪∑ j : Fin q, u j, ∑ k : Fin q, u k⟫_ℂ := by
    conv_lhs => rw [← hsum]
    simp [inner_self_eq_norm_sq_to_K]
  rw [sum_inner] at h1
  simp_rw [inner_sum] at h1
  have hdiag (j : Fin q) : (∑ k : Fin q, ⟪u j, u k⟫_ℂ) = ((‖u j‖ ^ 2 : ℝ) : ℂ) := by
    rw [Finset.sum_eq_single j]
    · simp [inner_self_eq_norm_sq_to_K]
    · intro k _ hkj; exact floquetSpectralProj_apply_ortho hq ha hθ v hkj.symm
    · intro h; exact absurd (Finset.mem_univ j) h
  simp_rw [hdiag, ← Complex.ofReal_sum] at h1
  exact (Complex.ofReal_injective h1).symm

private lemma groupVelocityMatrix_apply_proj {q : ℕ} (hq : 0 < q) {a b : LInftyReal}
    (ha : ∀ n : ℤ, 0 < a n) {θ : ℝ} (hθ : Real.sin (2 * Real.pi * θ) ≠ 0) (k : Fin q)
    (v : EuclideanSpace ℂ (Fin q)) :
    (groupVelocityMatrix q a b θ).toEuclideanLin
        ((floquetSpectralProj q a b θ k).toEuclideanLin v) =
      (floquetSpectralProj q a b θ k * momentumMatrix q a θ *
        floquetSpectralProj q a b θ k).toEuclideanLin v := by
  rw [floquetSpectralProj_mul_momentumMatrix_mul_floquetSpectralProj hq ha hθ k,
    groupVelocityMatrix_def, ite_eq_right_iff.mpr (fun h ↦ (hθ h).elim), map_smul, map_sum,
    LinearMap.smul_apply, LinearMap.sum_apply, Finset.smul_sum]
  have hzero : ∀ j : Fin q, j ≠ k →
      (((q : ℝ) / (2 * Real.pi) : ℝ) : ℂ) •
        (((deriv (fun x ↦ floquetEigenvalue q a b x j) θ : ℝ) : ℂ) •
          floquetSpectralProj q a b θ j).toEuclideanLin
          ((floquetSpectralProj q a b θ k).toEuclideanLin v) = 0 := by
    intro j hjk
    have hmul := congrArg (fun M : Matrix (Fin q) (Fin q) ℂ ↦ M.toEuclideanLin v)
      (floquetSpectralProj_mul_of_ne (b := b) hq ha hθ hjk)
    rw [toEuclideanLin_mul_eq, LinearMap.comp_apply, map_zero, LinearMap.zero_apply] at hmul
    rw [map_smul, LinearMap.smul_apply, hmul, smul_zero, smul_zero]
  rw [Finset.sum_eq_single k (fun j _ hjk ↦ hzero j hjk)
      (fun h ↦ absurd (Finset.mem_univ k) h)]
  have hidem := congrArg (fun M : Matrix (Fin q) (Fin q) ℂ ↦ M.toEuclideanLin v)
    (floquetSpectralProj_mul_self q a b θ k)
  rw [toEuclideanLin_mul_eq, LinearMap.comp_apply] at hidem
  rw [map_smul, LinearMap.smul_apply, hidem, map_smul, LinearMap.smul_apply,
    Complex.ofReal_mul, smul_smul]

/-- Uniform fiberwise operator-norm bound `‖groupVelocityMatrix q a b θ‖ ≤ 2 * ‖a‖`. -/
theorem norm_groupVelocityMatrix_le {q : ℕ} (hq : 0 < q) {a b : LInftyReal}
    (ha : ∀ n : ℤ, 0 < a n) (θ : ℝ) :
    ‖groupVelocityMatrix q a b θ‖ ≤ 2 * ‖a‖ := by
  by_cases hθ : Real.sin (2 * Real.pi * θ) = 0
  · rw [groupVelocityMatrix_def, ite_eq_left_iff.mpr (fun h ↦ (h hθ).elim), norm_zero]
    positivity
  · rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    have hsq : ‖(groupVelocityMatrix q a b θ).toEuclideanLin v‖ ^ 2 ≤ (2 * ‖a‖ * ‖v‖) ^ 2 := by
      have heq := inner_groupVelocityMatrix_self_sq hq ha hθ (b := b) v
      have hterm : ∀ k : Fin q,
          ‖(groupVelocityMatrix q a b θ).toEuclideanLin
              ((floquetSpectralProj q a b θ k).toEuclideanLin v)‖ ^ 2 =
            (((q : ℝ) / (2 * Real.pi)) * deriv (fun x ↦ floquetEigenvalue q a b x k) θ) ^ 2 *
              ‖(floquetSpectralProj q a b θ k).toEuclideanLin v‖ ^ 2 := by
        intro k
        rw [groupVelocityMatrix_apply_proj hq ha hθ k v,
          floquetSpectralProj_mul_momentumMatrix_mul_floquetSpectralProj hq ha hθ k,
          map_smul, LinearMap.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs,
          mul_pow, sq_abs]
      have hbd_k (k : Fin q) :
          (((q : ℝ) / (2 * Real.pi)) * deriv (fun x ↦ floquetEigenvalue q a b x k) θ) ^ 2 *
              ‖(floquetSpectralProj q a b θ k).toEuclideanLin v‖ ^ 2 ≤
            (2 * ‖a‖) ^ 2 * ‖(floquetSpectralProj q a b θ k).toEuclideanLin v‖ ^ 2 := by
        have hP_le : ‖(groupVelocityMatrix q a b θ).toEuclideanLin
            ((floquetSpectralProj q a b θ k).toEuclideanLin v)‖ ≤
            2 * ‖a‖ * ‖(floquetSpectralProj q a b θ k).toEuclideanLin v‖ := by
          have hP' : (floquetSpectralProj q a b θ k * momentumMatrix q a θ *
              floquetSpectralProj q a b θ k).toEuclideanLin v =
              (floquetSpectralProj q a b θ k).toEuclideanLin
                ((momentumMatrix q a θ).toEuclideanLin
                  ((floquetSpectralProj q a b θ k).toEuclideanLin v)) := by
            rw [toEuclideanLin_mul_eq, toEuclideanLin_mul_eq]; rfl
          have h1 : ‖(floquetSpectralProj q a b θ k).toEuclideanLin
              ((momentumMatrix q a θ).toEuclideanLin
                ((floquetSpectralProj q a b θ k).toEuclideanLin v))‖ ≤
              ‖(momentumMatrix q a θ).toEuclideanLin
                ((floquetSpectralProj q a b θ k).toEuclideanLin v)‖ := by
            rw [toEuclideanLin_floquetSpectralProj]
            exact Submodule.norm_starProjection_apply_le (floquetEigenspace q a b θ k) _
          have h2 : ‖(momentumMatrix q a θ).toEuclideanLin
              ((floquetSpectralProj q a b θ k).toEuclideanLin v)‖ ≤
              2 * ‖a‖ * ‖(floquetSpectralProj q a b θ k).toEuclideanLin v‖ := by
            have hop := ContinuousLinearMap.le_opNorm
              (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin q) (momentumMatrix q a θ))
              ((floquetSpectralProj q a b θ k).toEuclideanLin v)
            rw [Matrix.l2_opNorm_toEuclideanCLM] at hop
            exact hop.trans (mul_le_mul_of_nonneg_right (norm_momentumMatrix_le q a θ)
              (norm_nonneg _))
          rw [groupVelocityMatrix_apply_proj hq ha hθ k v, hP']
          exact h1.trans h2
        rw [← hterm k]
        have hsq' : ‖(groupVelocityMatrix q a b θ).toEuclideanLin
            ((floquetSpectralProj q a b θ k).toEuclideanLin v)‖ ^ 2 ≤
            (2 * ‖a‖ * ‖(floquetSpectralProj q a b θ k).toEuclideanLin v‖) ^ 2 :=
          sq_le_sq.mpr (by
            rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]
            exact hP_le)
        linarith [show (2 * ‖a‖ * ‖(floquetSpectralProj q a b θ k).toEuclideanLin v‖) ^ 2 =
          (2 * ‖a‖) ^ 2 * ‖(floquetSpectralProj q a b θ k).toEuclideanLin v‖ ^ 2 by ring]
      calc ‖(groupVelocityMatrix q a b θ).toEuclideanLin v‖ ^ 2
          = ∑ k : Fin q,
              (((q : ℝ) / (2 * Real.pi)) * deriv (fun x ↦ floquetEigenvalue q a b x k) θ) ^ 2 *
                ‖(floquetSpectralProj q a b θ k).toEuclideanLin v‖ ^ 2 := by
            rw [heq, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
        _ ≤ ∑ k : Fin q, (2 * ‖a‖) ^ 2 *
              ‖(floquetSpectralProj q a b θ k).toEuclideanLin v‖ ^ 2 :=
            Finset.sum_le_sum fun k _ ↦ hbd_k k
        _ = (2 * ‖a‖) ^ 2 *
              ∑ k : Fin q, ‖(floquetSpectralProj q a b θ k).toEuclideanLin v‖ ^ 2 := by
            rw [← Finset.mul_sum]
        _ = (2 * ‖a‖ * ‖v‖) ^ 2 := by
            rw [sum_norm_sq_floquetSpectralProj_apply hq ha hθ v]; ring
    exact le_of_sq_le_sq hsq (by positivity)

/-- Asymptotic group-velocity operator $Q_q = \mathcal{F}_q^{-1}
(\int^\oplus_{[0,1)} Q_q(\theta)\,d\theta) \mathcal{F}_q$ on $\ell^2(\mathbb{Z}; \mathbb{C})$
(`Section 4`, line 589). -/
@[nolint defsWithUnderscore]
def groupVelocityOp {q : ℕ} (hq : 0 < q) (a b : LInftyReal) (ha : ∀ n : ℤ, 0 < a n) :
    L2Z →L[ℂ] L2Z :=
  floquetConjugate hq (groupVelocityMatrix q a b)
    (measurable_groupVelocityMatrix hq ha) (periodic_groupVelocityMatrix q a b)
    (by positivity) (norm_groupVelocityMatrix_le hq ha)

lemma groupVelocityOp_def {q : ℕ} (hq : 0 < q) (a b : LInftyReal) (ha : ∀ n : ℤ, 0 < a n) :
    groupVelocityOp hq a b ha =
      floquetConjugate hq (groupVelocityMatrix q a b)
        (measurable_groupVelocityMatrix hq ha) (periodic_groupVelocityMatrix q a b)
        (by positivity) (norm_groupVelocityMatrix_le hq ha) := by rfl

/-- $Q_q$ is self-adjoint on $\ell^2(\mathbb{Z}; \mathbb{C})$. -/
theorem isSelfAdjoint_groupVelocityOp {q : ℕ} (hq : 0 < q) (a b : LInftyReal)
    (ha : ∀ n : ℤ, 0 < a n) :
    IsSelfAdjoint (groupVelocityOp hq a b ha) :=
  isSelfAdjoint_floquetConjugate hq (groupVelocityMatrix q a b)
    (measurable_groupVelocityMatrix hq ha) (periodic_groupVelocityMatrix q a b)
    (by positivity) (norm_groupVelocityMatrix_le hq ha) (isHermitian_groupVelocityMatrix q a b)

/-- Operator-norm bound `‖groupVelocityOp hq a b ha‖ ≤ 2 * ‖a‖`. -/
theorem norm_groupVelocityOp_le {q : ℕ} (hq : 0 < q) (a b : LInftyReal)
    (ha : ∀ n : ℤ, 0 < a n) :
    ‖groupVelocityOp hq a b ha‖ ≤ 2 * ‖a‖ :=
  norm_floquetConjugate_le hq (groupVelocityMatrix q a b)
    (measurable_groupVelocityMatrix hq ha) (periodic_groupVelocityMatrix q a b)
    (by positivity) (norm_groupVelocityMatrix_le hq ha)

/-- Positivity of all hopping weights `a n` for an $R$-bounded Jacobi matrix. -/
lemma pos_of_isRBounded {R : ℝ} {a b : LInftyReal} (hR : isRBounded R a b) (n : ℤ) : 0 < a n :=
  lt_of_lt_of_le (div_pos zero_lt_one hR.1) (hR.2 n).1

/-- For $\mathfrak{J}_{a,b} \in \mathcal{J}_q(R)$, $\|Q_q\| \le 2R$. -/
theorem norm_groupVelocityOp_le_two_mul_R {q : ℕ} {R : ℝ} {a b : LInftyReal}
    (hR : isPeriodicRBounded q R a b) :
    ‖groupVelocityOp hR.2.1 a b (pos_of_isRBounded hR.1)‖ ≤ 2 * R := by
  have ha_norm : ‖a‖ ≤ R := lp.norm_le_of_forall_le hR.1.1.le fun n ↦ by
    rw [Real.norm_eq_abs, abs_of_pos (pos_of_isRBounded hR.1 n)]
    exact (hR.1.2 n).2.1
  exact (norm_groupVelocityOp_le hR.2.1 a b (pos_of_isRBounded hR.1)).trans (by linarith)

/-! ### Paley–Zygmund Lower Bound (`[Fil2017, Eq. (3.6)]`) -/

private lemma abs_sin_two_pi_ge_two_mul_torusDist (θ : ℝ) :
    2 * ProbabilityTheory.torusDist (2 * θ) ≤ |Real.sin (2 * Real.pi * θ)| := by
  let x : ℝ := 2 * θ - (round (2 * θ) : ℝ)
  have hx_eq : ProbabilityTheory.torusDist (2 * θ) = |x| :=
    ProbabilityTheory.torusDist_def (2 * θ)
  have hx_bd : |x| ≤ 1 / 2 := abs_sub_round (2 * θ)
  have hpi_bd : |Real.pi * x| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith [Real.pi_pos]
  have hsin_eq : |Real.sin (2 * Real.pi * θ)| = |Real.sin (Real.pi * x)| := by
    have h1 : 2 * Real.pi * θ = Real.pi * x + (round (2 * θ) : ℤ) * Real.pi := by
      dsimp only [x]; ring
    rw [h1, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  have hjordan := Real.mul_abs_le_abs_sin hpi_bd
  rw [abs_mul, abs_of_pos Real.pi_pos] at hjordan
  have hcalc : 2 / Real.pi * (Real.pi * |x|) = 2 * |x| := by field_simp [Real.pi_pos.ne']
  rw [hcalc, ← hsin_eq] at hjordan
  rwa [hx_eq]

private lemma integrable_finset_sum_torus_gv {ι : Type*} (s : Finset ι)
    (f : ι → AddCircle (1 : ℝ) → ℝ) (hf : ∀ i ∈ s, Integrable (f i) torusHaar) :
    Integrable (fun t ↦ ∑ i ∈ s, f i t) torusHaar := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_torus_gv {ι : Type*} (s : Finset ι)
    (f : ι → AddCircle (1 : ℝ) → ℝ) (hf : ∀ i ∈ s, Integrable (f i) torusHaar) :
    ∫ t, ∑ i ∈ s, f i t ∂torusHaar = ∑ i ∈ s, ∫ t, f i t ∂torusHaar := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_torus_gv s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma lp_norm_sq_eq_integral_gv (f : Lp ℂ 2 torusHaar) :
    ‖f‖ ^ 2 = ∫ t, ‖f t‖ ^ 2 ∂torusHaar := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ) f, L2.inner_def, ← integral_re (L2.integrable_inner f f)]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  simp only [RCLike.inner_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  norm_cast

private lemma norm_l2_le_norm_l1 (ϕ : L2Z) (hϕ1 : Memℓp (ϕ : ℤ → ℂ) 1) :
    ‖ϕ‖ ≤ ‖(⟨(ϕ : ℤ → ℂ), hϕ1⟩ : L1Z)‖ := by
  let ϕ₁ : L1Z := ⟨(ϕ : ℤ → ℂ), hϕ1⟩
  have hsum1 : Summable (fun n : ℤ ↦ ‖ϕ n‖) := by
    simpa [Real.rpow_one] using hϕ1.summable (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)
  have hsum2 : Summable (fun n : ℤ ↦ ‖ϕ n‖ ^ 2) := by
    simpa [Real.rpow_two] using ϕ.2.summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  have hle_sq : ‖ϕ‖ ^ 2 ≤ ‖ϕ₁‖ ^ 2 := by
    have h2 : ‖ϕ‖ ^ 2 = ∑' n : ℤ, ‖ϕ n‖ ^ 2 := by
      have hr := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) ϕ
      simpa [ENNReal.toReal_ofNat] using hr
    have h1 : ‖ϕ₁‖ = ∑' n : ℤ, ‖ϕ n‖ := by
      have hr := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal) ϕ₁
      simpa [ENNReal.toReal_one, ϕ₁] using hr
    rw [h2]
    have hpt : ∀ n : ℤ, ‖ϕ n‖ ^ 2 ≤ ‖ϕ n‖ * ‖ϕ₁‖ := fun n ↦ by
      have hn : ‖ϕ n‖ ≤ ‖ϕ₁‖ := by
        simpa [ϕ₁] using lp.norm_apply_le_norm one_ne_zero ϕ₁ n
      nlinarith [norm_nonneg (ϕ n)]
    calc ∑' n : ℤ, ‖ϕ n‖ ^ 2
        ≤ ∑' n : ℤ, ‖ϕ n‖ * ‖ϕ₁‖ := Summable.tsum_le_tsum hpt hsum2 (hsum1.mul_right _)
      _ = (∑' n : ℤ, ‖ϕ n‖) * ‖ϕ₁‖ := tsum_mul_right
      _ = ‖ϕ₁‖ ^ 2 := by rw [← h1, sq]
  exact le_of_sq_le_sq hle_sq (norm_nonneg ϕ₁)

private lemma periodic_sin_sq_two_pi :
    Function.Periodic (fun θ : ℝ ↦ Real.sin (2 * Real.pi * θ) ^ 2) 1 := by
  intro θ
  dsimp only
  rw [show 2 * Real.pi * (θ + 1) = 2 * Real.pi * θ + 2 * Real.pi by ring, Real.sin_add_two_pi]

private lemma torusHaar_sin_sq_le_bound {δ : ℝ} (hδ : 0 ≤ δ) :
    (torusHaar {t : AddCircle (1 : ℝ) | periodic_sin_sq_two_pi.lift t ≤ δ ^ 2}).toReal ≤ δ := by
  let S : Set (AddCircle (1 : ℝ)) :=
    {t : AddCircle (1 : ℝ) | periodic_sin_sq_two_pi.lift t ≤ δ ^ 2}
  by_cases hδ1 : 1 ≤ δ
  · have hle : torusHaar S ≤ torusHaar Set.univ := measure_mono (Set.subset_univ S)
    rw [IsProbabilityMeasure.measure_univ] at hle
    exact (ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using hle)).trans hδ1
  · push Not at hδ1
    have hcont_lift : Continuous periodic_sin_sq_two_pi.lift :=
      (Real.continuous_sin.comp (continuous_const.mul continuous_id) |>.pow 2).quotient_lift _
    have hS_meas : MeasurableSet S := (isClosed_le hcont_lift continuous_const).measurableSet
    have hvol_eq : (volume : Measure (AddCircle (1 : ℝ))) S = torusHaar S := by
      rw [AddCircle.volume_eq_smul_haarAddCircle, smul_apply, ENNReal.ofReal_one,
        smul_eq_mul, one_mul]
    rw [← hvol_eq, AddCircle.add_projection_respects_measure 1 0 hS_meas, zero_add]
    have hsub : (QuotientAddGroup.mk ⁻¹' S) ∩ Set.Ioc (0 : ℝ) 1 ⊆
        Set.Icc (0 : ℝ) (δ / 4) ∪
        Set.Icc (1 / 2 - δ / 4) (1 / 2 + δ / 4) ∪
        Set.Icc (1 - δ / 4) 1 := by
      intro θ hθ
      rcases hθ with ⟨hθS, h0, h1⟩
      simp only [Set.mem_preimage, S, Set.mem_ofPred_eq, Function.Periodic.lift_coe] at hθS
      have hsin_sq : |Real.sin (2 * Real.pi * θ)| ^ 2 ≤ δ ^ 2 := by simpa [sq_abs] using hθS
      have hsin : |Real.sin (2 * Real.pi * θ)| ≤ δ := le_of_sq_le_sq hsin_sq hδ
      have htd' : ProbabilityTheory.torusDist (2 * θ) ≤ δ / 2 := by
        linarith [abs_sin_two_pi_ge_two_mul_torusDist θ]
      obtain ⟨p, hp⟩ : ∃ p : ℤ, |2 * θ - (p : ℝ)| ≤ δ / 2 :=
        ⟨round (2 * θ), by rwa [← ProbabilityTheory.torusDist_def]⟩
      have hp_abs := abs_le.mp hp
      have hp_lo : 0 ≤ p := by
        by_contra hlt
        have hp' : (p : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt (not_le.mp hlt)
        linarith [hp_abs.1]
      have hp_hi : p ≤ 2 := by
        by_contra hgt
        have hp' : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast Int.add_one_le_of_lt (not_le.mp hgt)
        linarith [hp_abs.2]
      have h2θ : |θ - (p : ℝ) / 2| ≤ δ / 4 := by
        have : |2 * θ - (p : ℝ)| = 2 * |θ - (p : ℝ) / 2| := by
          rw [show 2 * θ - (p : ℝ) = 2 * (θ - (p : ℝ) / 2) by ring, abs_mul,
            abs_of_pos (by positivity)]
        linarith
      have hcases : p = 0 ∨ p = 1 ∨ p = 2 := by omega
      rcases hcases with rfl | rfl | rfl
      · left; left
        exact ⟨h0.le, by linarith [(abs_le.mp h2θ).2]⟩
      · left; right
        have := abs_le.mp h2θ
        exact ⟨by linarith, by linarith⟩
      · right
        exact ⟨by linarith [(abs_le.mp h2θ).1], h1⟩
    have hvol_le : volume ((QuotientAddGroup.mk ⁻¹' S) ∩ Set.Ioc (0 : ℝ) 1) ≤
        ENNReal.ofReal δ := by
      calc volume ((QuotientAddGroup.mk ⁻¹' S) ∩ Set.Ioc (0 : ℝ) 1)
          ≤ volume (Set.Icc (0 : ℝ) (δ / 4) ∪
              Set.Icc (1 / 2 - δ / 4) (1 / 2 + δ / 4) ∪
              Set.Icc (1 - δ / 4) 1) := measure_mono hsub
        _ ≤ volume (Set.Icc (0 : ℝ) (δ / 4) ∪
              Set.Icc (1 / 2 - δ / 4) (1 / 2 + δ / 4)) +
              volume (Set.Icc (1 - δ / 4) 1) := measure_union_le _ _
        _ ≤ volume (Set.Icc (0 : ℝ) (δ / 4)) +
              volume (Set.Icc (1 / 2 - δ / 4) (1 / 2 + δ / 4)) +
              volume (Set.Icc (1 - δ / 4) 1) := by
            gcongr; exact measure_union_le _ _
        _ = ENNReal.ofReal (δ / 4 - 0) +
              ENNReal.ofReal ((1 / 2 + δ / 4) - (1 / 2 - δ / 4)) +
              ENNReal.ofReal (1 - (1 - δ / 4)) := by
            rw [Real.volume_Icc, Real.volume_Icc, Real.volume_Icc]
        _ = ENNReal.ofReal δ := by
            rw [← ENNReal.ofReal_add (by linarith) (by linarith),
              ← ENNReal.ofReal_add (by linarith) (by linarith)]
            congr 1; ring
    exact ENNReal.toReal_le_of_le_ofReal hδ hvol_le

private lemma ae_sin_two_pi_lift_ne_zero :
    ∀ᵐ t ∂torusHaar, periodic_sin_sq_two_pi.lift t ≠ 0 := by
  rw [ae_iff]
  have hset : {a : AddCircle (1 : ℝ) | ¬periodic_sin_sq_two_pi.lift a ≠ 0} =
      {t : AddCircle (1 : ℝ) | periodic_sin_sq_two_pi.lift t = 0} := by
    ext t; simp
  rw [hset]
  have hle : ∀ n : ℕ, torusHaar {t : AddCircle (1 : ℝ) | periodic_sin_sq_two_pi.lift t = 0} ≤
      ENNReal.ofReal ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
    intro n
    have hsub : {t : AddCircle (1 : ℝ) | periodic_sin_sq_two_pi.lift t = 0} ⊆
        {t : AddCircle (1 : ℝ) |
          periodic_sin_sq_two_pi.lift t ≤ ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ 2} := by
      intro t ht
      simp only [Set.mem_ofPred_eq] at ht ⊢
      rw [ht]
      positivity
    have hbound := torusHaar_sin_sq_le_bound (δ := (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) (by positivity)
    have hfin : torusHaar {t : AddCircle (1 : ℝ) |
        periodic_sin_sq_two_pi.lift t ≤ ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ 2} ≠ ⊤ :=
      measure_ne_top _ _
    have hpos_d : 0 ≤ (1 : ℝ) / ((n + 1 : ℕ) : ℝ) := by positivity
    exact (measure_mono hsub).trans ((ENNReal.le_ofReal_iff_toReal_le hfin hpos_d).mpr hbound)
  by_contra hne0
  have hpos :
      0 < (torusHaar {t : AddCircle (1 : ℝ) | periodic_sin_sq_two_pi.lift t = 0}).toReal :=
    ENNReal.toReal_pos hne0 (measure_ne_top _ _)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
  have h1 := (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr (hle n)
  rw [ENNReal.toReal_ofReal (by positivity)] at h1
  push_cast at hn h1
  linarith

/-- Paley–Zygmund lower bound on $\|Q_q \phi\|_2$ (`[Fil2017, Eq. (3.6)]`, Section 5.3 line 791). -/
theorem norm_groupVelocityOp_ge_of_mem_l1 {q : ℕ} {R : ℝ} {a b : LInftyReal}
    (hR : isPeriodicRBounded q R a b) {ϕ : L2Z} (hϕ1 : Memℓp (ϕ : ℤ → ℂ) 1) (hϕ0 : ϕ ≠ 0) :
    (‖ϕ‖ ^ 3 / (Real.sqrt 2 * ‖(⟨(ϕ : ℤ → ℂ), hϕ1⟩ : L1Z)‖ ^ 2)) * (q : ℝ) *
        Real.exp (6 * (q : ℝ)) * Real.exp (-c1Last R * (q : ℝ)) ≤
      ‖groupVelocityOp hR.2.1 a b (pos_of_isRBounded hR.1) ϕ‖ := by
  have hq : 0 < q := hR.2.1
  have ha : ∀ n : ℤ, 0 < a n := pos_of_isRBounded hR.1
  let ϕ₁ : L1Z := ⟨(ϕ : ℤ → ℂ), hϕ1⟩
  let M : ℝ := ‖ϕ₁‖
  have hϕ_pos : 0 < ‖ϕ‖ := norm_pos_iff.mpr hϕ0
  have hϕ_le_M : ‖ϕ‖ ≤ M := norm_l2_le_norm_l1 ϕ hϕ1
  have hM_pos : 0 < M := lt_of_lt_of_le hϕ_pos hϕ_le_M
  let f : FloquetSpace q := floquetTransform hq ϕ
  let Qmat := groupVelocityMatrix q a b
  have hmeas_Q := measurable_groupVelocityMatrix hq (b := b) ha
  have hper_Q := periodic_groupVelocityMatrix q a b
  have hbdd_Q := norm_groupVelocityMatrix_le hq (b := b) ha
  let Qf : FloquetSpace q := fiberwiseOp Qmat hmeas_Q hper_Q (by positivity) hbdd_Q f
  have hQϕ_norm : ‖groupVelocityOp hq a b ha ϕ‖ = ‖Qf‖ := by
    simp only [groupVelocityOp_def, floquetConjugate_def, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      LinearIsometryEquiv.norm_map]
    rfl
  have hf_norm : ‖f‖ = ‖ϕ‖ := LinearIsometryEquiv.norm_map _ ϕ
  have hf_sq : ∫ t, ∑ i : Fin q, ‖f.ofLp i t‖ ^ 2 ∂torusHaar = ‖ϕ‖ ^ 2 := by
    have h_int (i : Fin q) : Integrable (fun t ↦ ‖f.ofLp i t‖ ^ 2) torusHaar :=
      (Lp.memLp (f.ofLp i)).norm.integrable_sq
    rw [integral_finset_sum_torus_gv Finset.univ _ fun i _ ↦ h_int i]
    simp_rw [← lp_norm_sq_eq_integral_gv]
    rw [← hf_norm, PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  have hQf_sq : ‖Qf‖ ^ 2 = ∫ t, ∑ i : Fin q, ‖Qf.ofLp i t‖ ^ 2 ∂torusHaar := by
    have h_int (i : Fin q) : Integrable (fun t ↦ ‖Qf.ofLp i t‖ ^ 2) torusHaar :=
      (Lp.memLp (Qf.ofLp i)).norm.integrable_sq
    rw [PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    simp_rw [lp_norm_sq_eq_integral_gv]
    exact (integral_finset_sum_torus_gv Finset.univ _ fun i _ ↦ h_int i).symm
  let Cexp : ℝ := 4 * (q : ℝ) ^ 2 * Real.exp (12 * (q : ℝ)) * Real.exp (-2 * c1Last R * (q : ℝ))
  have hCexp_nn : 0 ≤ Cexp := by positivity
  have hint_f : Integrable (fun t ↦ ∑ i : Fin q, ‖f.ofLp i t‖ ^ 2) torusHaar :=
    integrable_finset_sum_torus_gv Finset.univ _ fun i _ ↦ (Lp.memLp (f.ofLp i)).norm.integrable_sq
  have hint_Qf : Integrable (fun t ↦ ∑ i : Fin q, ‖Qf.ofLp i t‖ ^ 2) torusHaar :=
    integrable_finset_sum_torus_gv Finset.univ _ fun i _ ↦ (Lp.memLp (Qf.ofLp i)).norm.integrable_sq
  have hae_coord := ae_all_iff.mpr fun i ↦ fiberwiseOp_apply_ae Qmat hmeas_Q hper_Q (by positivity)
    hbdd_Q f i
  have hpt_ae : ∀ᵐ t ∂torusHaar,
      Cexp * periodic_sin_sq_two_pi.lift t * (∑ i : Fin q, ‖f.ofLp i t‖ ^ 2) ≤
        ∑ i : Fin q, ‖Qf.ofLp i t‖ ^ 2 := by
    filter_upwards [hae_coord, ae_sin_two_pi_lift_ne_zero] with t ht hsin_lift
    obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective t
    rw [Function.Periodic.lift_coe] at hsin_lift ⊢
    have hsin : Real.sin (2 * Real.pi * θ) ≠ 0 := by
      intro h0
      apply hsin_lift
      simp [h0]
    let v : EuclideanSpace ℂ (Fin q) :=
      WithLp.toLp 2 fun j : Fin q ↦ f.ofLp j (θ : AddCircle (1 : ℝ))
    have hQf_vec : ∑ i : Fin q, ‖Qf.ofLp i (θ : AddCircle (1 : ℝ))‖ ^ 2 =
        ‖(Qmat θ).toEuclideanLin v‖ ^ 2 := by
      rw [PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [ht i]
      congr 1
    have hv_norm : ∑ j : Fin q, ‖f.ofLp j (θ : AddCircle (1 : ℝ))‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    rw [hQf_vec, hv_norm, inner_groupVelocityMatrix_self_sq hq ha hsin v]
    have hslope (k : Fin q) :
        16 * Real.pi ^ 2 * Real.exp (12 * (q : ℝ)) * Real.exp (-2 * c1Last R * (q : ℝ)) *
            Real.sin (2 * Real.pi * θ) ^ 2 ≤
          (deriv (fun x ↦ floquetEigenvalue q a b x k) θ) ^ 2 := by
      have hsh := abs_deriv_floquetEigenvalue_ge_sharp hR θ k
      have hsq' : (4 * Real.pi * Real.exp (6 * (q : ℝ)) * Real.exp (-c1Last R * (q : ℝ)) *
            |Real.sin (2 * Real.pi * θ)|) ^ 2 ≤
          |deriv (fun x ↦ floquetEigenvalue q a b x k) θ| ^ 2 :=
        sq_le_sq.mpr (by
          rw [abs_of_nonneg (by positivity), abs_abs]
          exact hsh)
      rw [sq_abs] at hsq'
      calc 16 * Real.pi ^ 2 * Real.exp (12 * (q : ℝ)) * Real.exp (-2 * c1Last R * (q : ℝ)) *
              Real.sin (2 * Real.pi * θ) ^ 2
          = (4 * Real.pi * Real.exp (6 * (q : ℝ)) * Real.exp (-c1Last R * (q : ℝ)) *
              |Real.sin (2 * Real.pi * θ)|) ^ 2 := by
            rw [mul_pow, mul_pow, mul_pow, mul_pow, sq_abs]
            have he1 : Real.exp (6 * (q : ℝ)) ^ 2 = Real.exp (12 * (q : ℝ)) := by
              rw [← Real.exp_nat_mul]; congr 1; ring
            have he2 : Real.exp (-c1Last R * (q : ℝ)) ^ 2 = Real.exp (-2 * c1Last R * (q : ℝ)) := by
              rw [← Real.exp_nat_mul]; congr 1; ring
            rw [he1, he2]; ring
        _ ≤ (deriv (fun x ↦ floquetEigenvalue q a b x k) θ) ^ 2 := hsq'
    have hsum_k :
        ∑ k : Fin q,
            16 * Real.pi ^ 2 * Real.exp (12 * (q : ℝ)) * Real.exp (-2 * c1Last R * (q : ℝ)) *
              Real.sin (2 * Real.pi * θ) ^ 2 *
              ‖(floquetSpectralProj q a b θ k).toEuclideanLin v‖ ^ 2 ≤
          ∑ k : Fin q,
            (deriv (fun x ↦ floquetEigenvalue q a b x k) θ) ^ 2 *
              ‖(floquetSpectralProj q a b θ k).toEuclideanLin v‖ ^ 2 :=
      Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hslope k) (sq_nonneg _)
    rw [← Finset.mul_sum, sum_norm_sq_floquetSpectralProj_apply hq ha hsin v] at hsum_k
    have hpi : (2 * Real.pi) ^ 2 ≠ 0 := by positivity
    calc Cexp * Real.sin (2 * Real.pi * θ) ^ 2 * ‖v‖ ^ 2
        = ((q : ℝ) / (2 * Real.pi)) ^ 2 *
            (16 * Real.pi ^ 2 * Real.exp (12 * (q : ℝ)) * Real.exp (-2 * c1Last R * (q : ℝ)) *
              Real.sin (2 * Real.pi * θ) ^ 2 * ‖v‖ ^ 2) := by
          dsimp only [Cexp]; field_simp [Real.pi_pos.ne']; ring
      _ ≤ ((q : ℝ) / (2 * Real.pi)) ^ 2 *
            ∑ k : Fin q, (deriv (fun x ↦ floquetEigenvalue q a b x k) θ) ^ 2 *
              ‖(floquetSpectralProj q a b θ k).toEuclideanLin v‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hsum_k (sq_nonneg _)
  let δ : ℝ := ‖ϕ‖ ^ 2 / (2 * M ^ 2)
  have hδ_pos : 0 < δ := by positivity
  let S : Set (AddCircle (1 : ℝ)) :=
    {t : AddCircle (1 : ℝ) | periodic_sin_sq_two_pi.lift t ≤ δ ^ 2}
  have hcont_lift : Continuous periodic_sin_sq_two_pi.lift :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id) |>.pow 2).quotient_lift _
  have hS_meas : MeasurableSet S := (isClosed_le hcont_lift continuous_const).measurableSet
  have htorus_S : (torusHaar S).toReal ≤ δ := torusHaar_sin_sq_le_bound hδ_pos.le
  have hS_int : ∫ t in S, ∑ i : Fin q, ‖f.ofLp i t‖ ^ 2 ∂torusHaar ≤ ‖ϕ‖ ^ 2 / 2 := by
    have hae_M := ae_sum_norm_floquetTransform_sq_le hq ϕ hϕ1
    have hmono : ∫ t in S, ∑ i : Fin q, ‖f.ofLp i t‖ ^ 2 ∂torusHaar ≤
        ∫ _t in S, M ^ 2 ∂torusHaar :=
      setIntegral_mono_ae hint_f.integrableOn (integrableOn_const (hs := measure_ne_top _ _))
        (hae_M.mono fun t (ht : ∑ k : Fin q, ‖f.ofLp k t‖ ^ 2 ≤ M ^ 2) ↦ ht)
    rw [setIntegral_const, Measure.real_def, smul_eq_mul] at hmono
    calc ∫ t in S, ∑ i : Fin q, ‖f.ofLp i t‖ ^ 2 ∂torusHaar
        ≤ (torusHaar S).toReal * M ^ 2 := hmono
      _ ≤ δ * M ^ 2 := mul_le_mul_of_nonneg_right htorus_S (sq_nonneg M)
      _ = ‖ϕ‖ ^ 2 / 2 := by dsimp only [δ]; field_simp [hM_pos.ne']
  have hSc_int : ‖ϕ‖ ^ 2 / 2 ≤ ∫ t in Sᶜ, ∑ i : Fin q, ‖f.ofLp i t‖ ^ 2 ∂torusHaar := by
    have hsplit := integral_add_compl hS_meas hint_f
    rw [hf_sq] at hsplit
    linarith
  have hSc_meas : MeasurableSet Sᶜ := hS_meas.compl
  have h_lower_Sc :
      Cexp * δ ^ 2 * ∫ t in Sᶜ, ∑ i : Fin q, ‖f.ofLp i t‖ ^ 2 ∂torusHaar ≤
        ∫ t in Sᶜ, ∑ i : Fin q, ‖Qf.ofLp i t‖ ^ 2 ∂torusHaar := by
    have h_mul :
        Cexp * δ ^ 2 * ∫ t in Sᶜ, ∑ i : Fin q, ‖f.ofLp i t‖ ^ 2 ∂torusHaar =
          ∫ t in Sᶜ, Cexp * δ ^ 2 * ∑ i : Fin q, ‖f.ofLp i t‖ ^ 2 ∂torusHaar := by
      rw [integral_const_mul]
    rw [h_mul]
    refine setIntegral_mono_ae_restrict (hint_f.integrableOn.const_mul _) hint_Qf.integrableOn ?_
    filter_upwards [ae_restrict_of_ae hpt_ae,
      ae_restrict_mem (μ := torusHaar) hSc_meas] with t ht htSc
    have hgt : δ ^ 2 < periodic_sin_sq_two_pi.lift t := by
      simpa [S, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] using htSc
    have h1 : Cexp * δ ^ 2 * ∑ i : Fin q, ‖f.ofLp i t‖ ^ 2 ≤
        Cexp * periodic_sin_sq_two_pi.lift t * ∑ i : Fin q, ‖f.ofLp i t‖ ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      exact mul_le_mul_of_nonneg_left hgt.le hCexp_nn
    exact h1.trans ht
  have h_total_Sc :
      ∫ t in Sᶜ, ∑ i : Fin q, ‖Qf.ofLp i t‖ ^ 2 ∂torusHaar ≤ ‖Qf‖ ^ 2 := by
    rw [hQf_sq]
    exact setIntegral_le_integral hint_Qf
      (ae_of_all _ fun t ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hsq_final :
      ((‖ϕ‖ ^ 3 / (Real.sqrt 2 * M ^ 2)) * (q : ℝ) *
          Real.exp (6 * (q : ℝ)) * Real.exp (-c1Last R * (q : ℝ))) ^ 2 ≤
        ‖groupVelocityOp hq a b ha ϕ‖ ^ 2 := by
    rw [hQϕ_norm]
    have hchain : Cexp * δ ^ 2 * (‖ϕ‖ ^ 2 / 2) ≤ ‖Qf‖ ^ 2 := by
      calc Cexp * δ ^ 2 * (‖ϕ‖ ^ 2 / 2)
          ≤ Cexp * δ ^ 2 * ∫ t in Sᶜ, ∑ i : Fin q, ‖f.ofLp i t‖ ^ 2 ∂torusHaar :=
            mul_le_mul_of_nonneg_left hSc_int (by positivity)
        _ ≤ ∫ t in Sᶜ, ∑ i : Fin q, ‖Qf.ofLp i t‖ ^ 2 ∂torusHaar := h_lower_Sc
        _ ≤ ‖Qf‖ ^ 2 := h_total_Sc
    have hlhs_eq :
        ((‖ϕ‖ ^ 3 / (Real.sqrt 2 * M ^ 2)) * (q : ℝ) *
            Real.exp (6 * (q : ℝ)) * Real.exp (-c1Last R * (q : ℝ))) ^ 2 =
          Cexp * δ ^ 2 * (‖ϕ‖ ^ 2 / 2) := by
      dsimp only [Cexp, δ]
      have he1 : Real.exp (6 * (q : ℝ)) ^ 2 = Real.exp (12 * (q : ℝ)) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      have he2 : Real.exp (-c1Last R * (q : ℝ)) ^ 2 = Real.exp (-2 * c1Last R * (q : ℝ)) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      have hrt : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      rw [mul_pow, mul_pow, mul_pow, div_pow, div_pow, mul_pow, hrt, he1, he2]
      field_simp [hM_pos.ne']
      ring
    rwa [hlhs_eq]
  exact le_of_sq_le_sq hsq_final (norm_nonneg _)

end Papers.arxiv_2509_16787
