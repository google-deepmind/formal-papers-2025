module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paulo L. Dattori da Silva, André Pedroso
   Kowacs, "Directional Poincaré inequality on compact Lie groups", arXiv:2510.05409v1,
   https://arxiv.org/abs/2510.05409. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.SU2.FrobeniusSchur
public import Papers.arxiv_2510_05409.DirectionalPoincare
public import Papers.arxiv_2510_05409.SU2WeightModel
public import Papers.arxiv_2510_05409.TridiagonalSl2

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Directional Poincaré Inequality on the 3-Sphere $\mathbb{S}^3 \cong SU(2)$

This module formalizes Section 3.2 (`main.tex:666`, Theorem 3.14,
`main.tex:749`) of Dattori da Silva and Pedroso Kowacs (`arXiv:2510.05409v1`):

* Pulling back the embedded Lie subgroup structure of `TauCeti.GLSpecialUnitary (Fin 2) ℂ` equips
  `TauCeti.SU2` with a smooth Lie group structure (`su2ChartedSpace`, `su2LieGroup`), coordinate
  left-invariant vector fields `su2D : Fin 3 → LeftInvariantDerivation ... SU2` generating the
  Pauli one-parameter subgroups, and `su2LieVectorField α = ∑ a, α a • su2D a`.
* Rescaling the weight basis of `Symᵈ(ℂ²)` by Bombieri binomial weights `\sqrt{\binom{d}{k}}`
  builds an explicit unitary irreducible skeleton `su2WeightModel : ℕ → IrrepModel ℂ SU2`
  (`isIrrepSkeleton_su2WeightModel`), in which `su2VectorFieldSymbol α d` is defined directly as
  `lieVectorFieldSymbol su2WeightModel (su2LieVectorField α) d` (`su2VectorFieldSymbol_def`),
  yielding the global order-1 matrix symbol `\sigma_Y(d)` of Ruzhansky--Turunen (§12.2).
* Diagonal similarity and spherical coordinates reduce `\sigma_Y(d)` to `C_1(\ell, \theta)`
  (odd `d`) and `C_2(\ell, \theta)` (even `d`) from `TridiagonalSl2`, establishing
  `\lambda_{\min}^{>0}[\sigma_Y(d)] \ge \|\alpha\|_2 / 2` (`su2_symbol_smallestPosSingularValue_ge`)
  and the directional Poincaré inequality
  `\|\langle \nabla_{\mathbb{S}^3} f, \alpha \rangle\|_{L^2(\mathbb{S}^3)} \ge
  \frac{\|\alpha\|_2}{2} \|f\|_{L^2(\mathbb{S}^3)}` (`directional_poincare_sphere` and
  `directional_poincare_sphere_lieVectorField`) for all `\alpha \in \mathbb{R}^3` and
  `f \in (\ker Y|_{H^1(\mathbb{S}^3)})^\perp`.

## Main declarations

* `Papers.arxiv_2510_05409.su2ChartedSpace`,
  `Papers.arxiv_2510_05409.su2LieGroup`,
  `Papers.arxiv_2510_05409.su2D`,
  `Papers.arxiv_2510_05409.su2LieVectorField`,
  `Papers.arxiv_2510_05409.su2WeightModel`,
  `Papers.arxiv_2510_05409.isIrrepSkeleton_su2WeightModel`
* `Papers.arxiv_2510_05409.su2LaplacianEig`,
  `Papers.arxiv_2510_05409.su2VectorFieldSymbol`,
  `Papers.arxiv_2510_05409.su2IrrepModelSymbol`,
  `Papers.arxiv_2510_05409.su2IrrepModelMultiplier`
* `Papers.arxiv_2510_05409.vec3Norm`
* `Papers.arxiv_2510_05409.su2_symbol_smallestPosSingularValue_ge`,
  `Papers.arxiv_2510_05409.su2VectorFieldSymbol_ne_zero`,
  `Papers.arxiv_2510_05409.directional_poincare_sphere`,
  `Papers.arxiv_2510_05409.directional_poincare_sphere_lieVectorField`

## Source correspondence

* `main.tex`:
  * Theorem 3.14: `su2_symbol_smallestPosSingularValue_ge`,
    `directional_poincare_sphere`, `directional_poincare_sphere_lieVectorField`.
-/

public section

open Matrix Complex Real Filter
open scoped BigOperators InnerProductSpace Matrix.Norms.Operator

namespace Papers.arxiv_2510_05409

/-! ### Directional Poincaré inequality on $\mathbb{S}^3 \cong SU(2)$
(Theorem 3.14) -/

section SphereSU2

/-- Laplace--Beltrami eigenvalue `\nu_d = \frac{d(d+2)}{4} = \ell(\ell+1)` (`d = 2\ell`) on
`\mathbb{S}^3 \cong SU(2)`. -/
noncomputable def su2LaplacianEig (d : ℕ) : ℝ :=
  ((d : ℝ) * ((d : ℝ) + 2)) / 4

/-- Definitional unfolding of `su2LaplacianEig`. -/
theorem su2LaplacianEig_def (d : ℕ) :
    su2LaplacianEig d = ((d : ℝ) * ((d : ℝ) + 2)) / 4 := (rfl)

theorem su2LaplacianEig_nonneg (d : ℕ) : 0 ≤ su2LaplacianEig d := by
  unfold su2LaplacianEig; positivity

@[simp]
theorem su2LaplacianEig_zero : su2LaplacianEig 0 = 0 := by
  simp [su2LaplacianEig]

theorem three_quarters_le_su2LaplacianEig {d : ℕ} (hd : d ≠ 0) :
    3 / 4 ≤ su2LaplacianEig d := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd
  unfold su2LaplacianEig
  nlinarith

attribute [local instance] su2ChartedSpace su2IsManifold su2LieGroup
/-- Global matrix symbol `\sigma_Y(d) \in \mathbb{C}^{(d+1) \times (d+1)}` (`d = 2\ell`) of the
left-invariant vector field `Y = \alpha_1 D_1 + \alpha_2 D_2 + \alpha_3 D_3` on
`\mathbb{S}^3 \cong SU(2)`, defined directly via `lieVectorFieldSymbol` on `su2LieVectorField α`
in the Bombieri-weighted unitary skeleton `su2WeightModel` (Ruzhansky--Turunen, §12.2). -/
noncomputable def su2VectorFieldSymbol (α : Fin 3 → ℝ) (d : ℕ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
  lieVectorFieldSymbol (E := TauCeti.SU2.lieAlgebra.toSubmodule)
    su2WeightModel (su2LieVectorField α) d

/-- Definitional unfolding of `su2VectorFieldSymbol` as the explicit tridiagonal matrix symbol. -/
theorem su2VectorFieldSymbol_def (α : Fin 3 → ℝ) (d : ℕ) :
    su2VectorFieldSymbol α d =
      let αStar : ℂ := (Complex.I * (α 0 : ℂ) - (α 1 : ℂ)) / 2
      Matrix.of fun j k : Fin (d + 1) =>
        if (j : ℕ) = (k : ℕ) then
          Complex.I * (α 2 : ℂ) * (((d : ℂ) - 2 * (j : ℂ)) / 2)
        else if (k : ℕ) = (j : ℕ) + 1 then
          -star αStar * (Real.sqrt (((d : ℝ) - (j : ℝ)) * ((j : ℝ) + 1)) : ℂ)
        else if (j : ℕ) = (k : ℕ) + 1 then
          αStar * (Real.sqrt (((d : ℝ) - (k : ℝ)) * ((k : ℝ) + 1)) : ℂ)
        else 0 :=
  (lieVectorFieldSymbol_su2LieVectorField α d).trans (su2RawSymbol_def α d)

@[simp]
theorem su2VectorFieldSymbol_zero (α : Fin 3 → ℝ) : su2VectorFieldSymbol α 0 = 0 := by
  ext j k
  fin_cases j; fin_cases k
  simp [su2VectorFieldSymbol_def]

/-- `\sigma_Y(d)` is anti-Hermitian: `\sigma_Y(d)^* = -\sigma_Y(d)`. -/
theorem su2VectorFieldSymbol_conjTranspose (α : Fin 3 → ℝ) (d : ℕ) :
    (su2VectorFieldSymbol α d)ᴴ = -su2VectorFieldSymbol α d := by
  rw [su2VectorFieldSymbol, lieVectorFieldSymbol_su2LieVectorField]
  exact su2RawSymbol_conjTranspose α d


/-- Euclidean norm `\|\alpha\|_2 = \sqrt{\alpha_1^2 + \alpha_2^2 + \alpha_3^2}` on
`\mathbb{R}^3`. -/
noncomputable def vec3Norm (α : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (α 0 ^ 2 + α 1 ^ 2 + α 2 ^ 2)

/-- Definitional unfolding of `vec3Norm`. -/
theorem vec3Norm_def (α : Fin 3 → ℝ) :
    vec3Norm α = Real.sqrt (α 0 ^ 2 + α 1 ^ 2 + α 2 ^ 2) := (rfl)

theorem vec3Norm_nonneg (α : Fin 3 → ℝ) : 0 ≤ vec3Norm α := Real.sqrt_nonneg _

/-- Helper: for an anti-Hermitian matrix `A` (`Aᴴ = -A`) conjugated by an invertible matrix `U`
to a diagonal matrix `D` (`U * A * U⁻¹ = D`), every nonzero singular value of `A` is bounded
below by the minimum of `‖D r r‖` over `D r r ≠ 0`. -/
private theorem smallestPosSingularValue_ge_of_antiHermitian_isConj_diag {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hAnti : Aᴴ = -A) (hA : A ≠ 0)
    (U : (Matrix (Fin n) (Fin n) ℂ)ˣ) (diag : Fin n → ℂ)
    (hConj : U.1 * A * U⁻¹.1 = Matrix.diagonal diag)
    {c : ℝ} (hc : 0 < c) (hdiag : ∀ r : Fin n, diag r ≠ 0 → c ≤ ‖diag r‖) :
    c ≤ smallestPosSingularValue A := by
  obtain ⟨v, hv_orth, hv_norm, hv_apply⟩ :=
    exists_unit_mem_orthKer_norm_apply_eq_smallestPosSingularValue hA
  rw [← hv_apply]
  have hAv_ne : Matrix.toEuclideanLin A v ≠ 0 := by
    intro h0
    have hv_ker : v ∈ LinearMap.ker (Matrix.toEuclideanLin A) := LinearMap.mem_ker.mpr h0
    have hdisj :
        LinearMap.ker (Matrix.toEuclideanLin A) ⊓ (LinearMap.ker (Matrix.toEuclideanLin A))ᗮ =
          ⊥ :=
      (Submodule.orthogonal_disjoint (LinearMap.ker (Matrix.toEuclideanLin A))).eq_bot
    have hv0 : v = 0 := by
      rw [← Submodule.mem_bot (R := ℂ), ← hdisj]
      exact Submodule.mem_inf.mpr ⟨hv_ker, hv_orth⟩
    rw [hv0, norm_zero] at hv_norm
    exact zero_ne_one hv_norm
  set w : Fin n → ℂ := U.1 *ᵥ WithLp.ofLp v
  have hw_ne : w ≠ 0 := by
    intro hw0
    have hv0 : WithLp.ofLp v = 0 := by
      calc WithLp.ofLp v = (U⁻¹.1 * U.1) *ᵥ WithLp.ofLp v := by simp
        _ = U⁻¹.1 *ᵥ w := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hw0, Matrix.mulVec_zero]
    have : v = 0 := by
      ext r
      exact congrFun hv0 r
    rw [this, norm_zero] at hv_norm
    exact zero_ne_one hv_norm
  have hUAw : U.1 *ᵥ (A *ᵥ WithLp.ofLp v) = fun r => diag r * w r := by
    have hmul : U.1 * A = Matrix.diagonal diag * U.1 := by
      calc U.1 * A = (U.1 * A * U⁻¹.1) * U.1 := by simp [mul_assoc]
        _ = Matrix.diagonal diag * U.1 := by rw [hConj]
    ext r
    have hr := congrFun (congrArg (fun M => M *ᵥ WithLp.ofLp v) hmul) r
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal] at hr
    exact hr
  have hw_supp : ∀ r : Fin n, diag r = 0 → w r = 0 := by
    intro r hdr
    let u_r : Fin n → ℂ := fun k => star (U.1 r k)
    have hur_ker : (WithLp.toLp 2 u_r : EuclideanSpace ℂ (Fin n)) ∈
        LinearMap.ker (Matrix.toEuclideanLin A) := by
      rw [LinearMap.mem_ker]
      ext k
      have hmul : U.1 * A = Matrix.diagonal diag * U.1 := by
        calc U.1 * A = (U.1 * A * U⁻¹.1) * U.1 := by simp [mul_assoc]
          _ = Matrix.diagonal diag * U.1 := by rw [hConj]
      have hrk := congrFun (congrFun hmul r) k
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, hdr, ite_self, zero_mul,
        Finset.sum_const_zero] at hrk
      have hAk : (Matrix.toEuclideanLin A (WithLp.toLp 2 u_r)).ofLp k =
          -star (∑ j : Fin n, U.1 r j * A j k) := by
        change (A *ᵥ u_r) k = -star (∑ j : Fin n, U.1 r j * A j k)
        simp only [Matrix.mulVec, dotProduct, u_r, star_sum, star_mul]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hjk := congrFun (congrFun hAnti j) k
        simp only [Matrix.conjTranspose_apply, Matrix.neg_apply] at hjk
        have hkj : A k j = -star (A j k) := by
          have := congrArg star hjk
          simpa using this
        rw [hkj]
        ring
      rw [hAk, hrk, star_zero, neg_zero]
      rfl
    have horth_r := (Submodule.mem_orthogonal _ _).mp hv_orth _ hur_ker
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, u_r] at horth_r
    simpa [w, Matrix.mulVec, dotProduct, mul_comm] using horth_r
  have hHerm : Matrix.IsHermitian (Complex.I • A) := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hAnti]
    simp
  let b := Matrix.IsHermitian.eigenvectorBasis hHerm
  let ev := Matrix.IsHermitian.eigenvalues hHerm
  have hv_norm_sq : ∑ i : Fin n, ‖b.repr v i‖ ^ 2 = 1 := by
    have h1 := b.repr.norm_map v
    have h2 : ‖b.repr v‖ ^ 2 = 1 := by rw [h1, hv_norm, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at h2
    simpa using h2
  have hAv_norm_sq : ‖Matrix.toEuclideanLin A v‖ ^ 2 =
      ∑ i : Fin n, (ev i : ℝ) ^ 2 * ‖b.repr v i‖ ^ 2 := by
    have hIA : ‖Matrix.toEuclideanLin (Complex.I • A) v‖ = ‖Matrix.toEuclideanLin A v‖ := by
      have hsmul : Matrix.toEuclideanLin (Complex.I • A) v =
          Complex.I • Matrix.toEuclideanLin A v := by
        ext k
        change ((Complex.I • A) *ᵥ WithLp.ofLp v) k = Complex.I * (A *ᵥ WithLp.ofLp v) k
        simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
      rw [hsmul, norm_smul, Complex.norm_I, one_mul]
    rw [← hIA]
    have hrepr := b.repr.norm_map (Matrix.toEuclideanLin (Complex.I • A) v)
    rw [← hrepr, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : b.repr (Matrix.toEuclideanLin (Complex.I • A) v) i =
        (ev i : ℂ) * b.repr v i := by
      rw [OrthonormalBasis.repr_apply_apply, ← b.sum_repr v, map_sum, inner_sum]
      rw [Finset.sum_eq_single i]
      · dsimp [b, ev]
        rw [map_smul, Matrix.IsHermitian.toEuclideanLin_eigenvectorBasis, inner_smul_right,
          inner_smul_right, OrthonormalBasis.inner_eq_one, mul_one, mul_comm, b.sum_repr v]; rfl
      · intro x _ hxi
        dsimp [b, ev]
        rw [map_smul, Matrix.IsHermitian.toEuclideanLin_eigenvectorBasis, inner_smul_right,
          inner_smul_right, OrthonormalBasis.inner_eq_zero _ hxi.symm, mul_zero, mul_zero]
      · intro hi_mem; exact absurd (Finset.mem_univ i) hi_mem
    rw [hi, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have hev_bound : ∀ i : Fin n, b.repr v i ≠ 0 → c ^ 2 ≤ (ev i : ℝ) ^ 2 := by
    intro i hvi
    have hbi_eig : A *ᵥ WithLp.ofLp (b i) = (-Complex.I * (ev i : ℂ)) • WithLp.ofLp (b i) := by
      have heig := Matrix.IsHermitian.mulVec_eigenvectorBasis hHerm i
      have h1 : Complex.I • (A *ᵥ WithLp.ofLp (b i)) = (ev i : ℂ) • WithLp.ofLp (b i) := by
        simpa [Matrix.smul_mulVec] using heig
      have h2 := congrArg ((-Complex.I) • ·) h1
      ext k
      have hk := congrFun h2 k
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_assoc] at hk ⊢
      rw [neg_mul, Complex.I_mul_I, neg_neg, one_mul] at hk
      exact hk
    have hevi_ne : ev i ≠ 0 := by
      intro hev0
      have hker_bi : b i ∈ LinearMap.ker (Matrix.toEuclideanLin A) := by
        rw [LinearMap.mem_ker]
        ext k
        have hk := congrFun hbi_eig k
        change (A *ᵥ WithLp.ofLp (b i)) k = 0
        simpa [hev0] using hk
      have horth_bi := (Submodule.mem_orthogonal _ _).mp hv_orth _ hker_bi
      rw [← OrthonormalBasis.repr_apply_apply] at horth_bi
      exact hvi horth_bi
    let z : Fin n → ℂ := U.1 *ᵥ WithLp.ofLp (b i)
    have hz_ne : z ≠ 0 := by
      intro hz0
      have hbi0 : WithLp.ofLp (b i) = 0 := by
        calc WithLp.ofLp (b i) = (U⁻¹.1 * U.1) *ᵥ WithLp.ofLp (b i) := by simp
          _ = U⁻¹.1 *ᵥ z := by rw [Matrix.mulVec_mulVec]
          _ = 0 := by rw [hz0, Matrix.mulVec_zero]
      have hbi0' : b i = 0 := by
        ext r
        exact congrFun hbi0 r
      have hnorm1 := b.norm_eq_one i
      rw [hbi0', norm_zero] at hnorm1
      exact zero_ne_one hnorm1
    obtain ⟨r, hzr⟩ := Function.ne_iff.mp hz_ne
    have hmul : U.1 * A = Matrix.diagonal diag * U.1 := by
      calc U.1 * A = (U.1 * A * U⁻¹.1) * U.1 := by simp [mul_assoc]
        _ = Matrix.diagonal diag * U.1 := by rw [hConj]
    have hzr_eq : diag r * z r = (-Complex.I * (ev i : ℂ)) * z r := by
      have h1 := congrFun (congrArg (fun M => M *ᵥ WithLp.ofLp (b i)) hmul) r
      have h2 : (U.1 * A) *ᵥ WithLp.ofLp (b i) = (-Complex.I * (ev i : ℂ)) • z := by
        rw [← Matrix.mulVec_mulVec, hbi_eig, Matrix.mulVec_smul]
      rw [h2, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal] at h1
      exact h1.symm
    have hdiag_eq : diag r = -Complex.I * (ev i : ℂ) :=
      mul_right_cancel₀ hzr hzr_eq
    have hdr_ne : diag r ≠ 0 := by
      rw [hdiag_eq]
      exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hevi_ne)
    have hc_le : c ≤ ‖diag r‖ := hdiag r hdr_ne
    rw [hdiag_eq, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs] at hc_le
    nlinarith [abs_nonneg (ev i), sq_abs (ev i)]
  have hsq : c ^ 2 ≤ ‖Matrix.toEuclideanLin A v‖ ^ 2 := by
    rw [hAv_norm_sq]
    calc c ^ 2 = c ^ 2 * ∑ i : Fin n, ‖b.repr v i‖ ^ 2 := by rw [hv_norm_sq, mul_one]
      _ = ∑ i : Fin n, c ^ 2 * ‖b.repr v i‖ ^ 2 := by rw [Finset.mul_sum]
      _ ≤ ∑ i : Fin n, (ev i : ℝ) ^ 2 * ‖b.repr v i‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          by_cases hvi : b.repr v i = 0
          · simp [hvi]
          · exact mul_le_mul_of_nonneg_right (hev_bound i hvi) (sq_nonneg _)
  nlinarith [norm_nonneg (Matrix.toEuclideanLin A v)]

/-- **Theorem 3.14, symbol lower bound**:
For every `\alpha \in \mathbb{R}^3` and every `d \in \mathbb{N}` such that `\sigma_Y(d) \ne 0`,
`\lambda_{\min}^{>0}[\sigma_Y(d)] \ge \frac{\|\alpha\|_2}{2}`. -/
theorem su2_symbol_smallestPosSingularValue_ge (α : Fin 3 → ℝ) (d : ℕ)
    (hσ : su2VectorFieldSymbol α d ≠ 0) :
    vec3Norm α / 2 ≤ smallestPosSingularValue (su2VectorFieldSymbol α d) := by
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact hσ (su2VectorFieldSymbol_zero α)
  have hα_ne : α ≠ 0 := by
    rintro rfl
    apply hσ
    ext j k
    simp [su2VectorFieldSymbol_def]
  have hα_pos : 0 < vec3Norm α := by
    unfold vec3Norm
    refine Real.sqrt_pos.mpr ?_
    have h012 : α 0 ^ 2 + α 1 ^ 2 + α 2 ^ 2 ≠ 0 := by
      intro hsum
      have h0 : α 0 = 0 :=
        sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (α 0), sq_nonneg (α 1), sq_nonneg (α 2)])
      have h1 : α 1 = 0 :=
        sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (α 0), sq_nonneg (α 1), sq_nonneg (α 2)])
      have h2 : α 2 = 0 :=
        sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (α 0), sq_nonneg (α 1), sq_nonneg (α 2)])
      apply hα_ne
      ext i; fin_cases i <;> simp [h0, h1, h2]
    exact lt_of_le_of_ne (by positivity) (Ne.symm h012)
  -- Case 1: `\alpha_0 = 0` and `\alpha_1 = 0`, so `\sigma_Y(d)` is diagonal.
  by_cases hperp0 : α 0 = 0 ∧ α 1 = 0
  · obtain ⟨hα0, hα1⟩ := hperp0
    have hα2_ne : α 2 ≠ 0 := by
      intro hα2
      apply hα_ne
      ext i; fin_cases i <;> simp [hα0, hα1, hα2]
    have hv_eq : vec3Norm α = |α 2| := by
      unfold vec3Norm
      rw [hα0, hα1]
      simp [Real.sqrt_sq_eq_abs]
    let diag : Fin (d + 1) → ℂ := fun j => Complex.I * (α 2 : ℂ) * (((d : ℂ) - 2 * (j : ℂ)) / 2)
    have hdiag_eq : su2VectorFieldSymbol α d = Matrix.diagonal diag := by
      ext j k
      simp only [su2VectorFieldSymbol_def, hα0, hα1, Complex.ofReal_zero, mul_zero, zero_sub,
        neg_zero, zero_div, star_zero, Matrix.of_apply, Matrix.diagonal_apply, Fin.ext_iff, diag]
      split_ifs <;> simp
    refine smallestPosSingularValue_ge_of_antiHermitian_isConj_diag
      (su2VectorFieldSymbol_conjTranspose α d) hσ 1 diag
      (by simpa using hdiag_eq) (by rw [hv_eq]; positivity) fun r hdr => ?_
    have hnum_ne : (d : ℂ) - 2 * (r : ℂ) ≠ 0 := by
      intro h0
      apply hdr
      simp [diag, h0]
    have hnum_int : (d : ℤ) - 2 * (r : ℤ) ≠ 0 := by
      intro h0
      apply hnum_ne
      exact_mod_cast h0
    have habs_ge1 : (1 : ℝ) ≤ |(d : ℝ) - 2 * (r : ℝ)| := by
      have h1 : (1 : ℤ) ≤ |(d : ℤ) - 2 * (r : ℤ)| := Int.one_le_abs hnum_int
      exact_mod_cast h1
    rw [hv_eq]
    simp only [diag, norm_mul, norm_div, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_ofNat]
    have hreal : ‖(d : ℂ) - 2 * (r : ℂ)‖ = |(d : ℝ) - 2 * (r : ℝ)| := by
      have : (d : ℂ) - 2 * (r : ℂ) = (((d : ℝ) - 2 * (r : ℝ) : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs]
    rw [hreal]
    nlinarith [abs_nonneg (α 2)]
  -- Case 2: `(\alpha_0, \alpha_1) \ne (0, 0)` and `d \ge 1`.
  · have hr_sq_pos : 0 < α 0 ^ 2 + α 1 ^ 2 := by
      by_contra! hle
      have h0 : α 0 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (α 0), sq_nonneg (α 1)])
      have h1 : α 1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (α 0), sq_nonneg (α 1)])
      exact hperp0 ⟨h0, h1⟩
    set rPerp : ℝ := Real.sqrt (α 0 ^ 2 + α 1 ^ 2)
    have hrPerp_pos : 0 < rPerp := Real.sqrt_pos.mpr hr_sq_pos
    set N : ℝ := vec3Norm α
    have hN_sq : N ^ 2 = rPerp ^ 2 + α 2 ^ 2 := by
      unfold N vec3Norm rPerp
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt hr_sq_pos.le]
    -- Spherical coordinate angle `\theta = \arcsin(\alpha_2 / N)`.
    set θ : ℝ := Real.arcsin (α 2 / N)
    have hsin_θ : Real.sin θ = α 2 / N := by
      have hα2_le : |α 2| ≤ N := by
        unfold N vec3Norm
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (α 0), sq_nonneg (α 1)])
      have hbounds := abs_le.mp hα2_le
      refine Real.sin_arcsin ?_ ?_
      · rw [le_div_iff₀ hα_pos, neg_one_mul]; exact hbounds.1
      · rw [div_le_iff₀ hα_pos, one_mul]; exact hbounds.2
    have hcos_θ : Real.cos θ = rPerp / N := by
      have hcos_nonneg : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc
        ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
      have hsq : Real.cos θ ^ 2 = (rPerp / N) ^ 2 := by
        have := Real.sin_sq_add_cos_sq θ
        rw [hsin_θ, div_pow] at this
        rw [div_pow]
        have hN2 : N ^ 2 ≠ 0 := (pow_pos hα_pos 2).ne'
        field_simp at this ⊢
        linarith
      nlinarith [div_nonneg hrPerp_pos.le hα_pos.le]
    let αStar : ℂ := (Complex.I * (α 0 : ℂ) - (α 1 : ℂ)) / 2
    have hαStar_norm : ‖2 * αStar‖ = rPerp := by
      have h2 : 2 * αStar = Complex.I * (α 0 : ℂ) - (α 1 : ℂ) := by dsimp [αStar]; ring
      rw [h2, Complex.norm_def, Complex.normSq_apply]
      simp [rPerp, sq, add_comm]
    have hαStar2_ne : (2 * αStar) ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hαStar_norm
      exact hrPerp_pos.ne' hαStar_norm.symm
    let phase : ℂ := (Complex.I * (rPerp : ℂ)) / (2 * αStar)
    have hphase_norm : ‖phase‖ = 1 := by
      rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg hrPerp_pos.le, hαStar_norm, div_self hrPerp_pos.ne']
    have hphase_ne : phase ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hphase_norm
      exact zero_ne_one hphase_norm
    let scale : ℕ → ℝ := fun k =>
      ∏ r ∈ Finset.range k, Real.sqrt (((d : ℝ) - (r : ℝ)) / ((r : ℝ) + 1))
    have hscale_pos : ∀ k : ℕ, k ≤ d → 0 < scale k := by
      intro k hk
      refine Finset.prod_pos fun r hr => ?_
      rw [Finset.mem_range] at hr
      have hr_lt : (r : ℝ) < (d : ℝ) := by exact_mod_cast (lt_of_lt_of_le hr hk)
      exact Real.sqrt_pos.mpr (div_pos (by linarith) (by positivity))
    have hscale_succ : ∀ k : ℕ, k < d →
        scale (k + 1) = scale k * Real.sqrt (((d : ℝ) - (k : ℝ)) / ((k : ℝ) + 1)) := by
      intro k _
      simp [scale, Finset.prod_range_succ]
    let dEntry : Fin (d + 1) → ℂ := fun k => phase ^ (k : ℕ) * (scale (k : ℕ) : ℂ)
    have hdEntry_ne : ∀ k : Fin (d + 1), dEntry k ≠ 0 := by
      intro k
      have hk_le : (k : ℕ) ≤ d := Nat.lt_succ_iff.mp k.isLt
      exact mul_ne_zero (pow_ne_zero _ hphase_ne)
        (Complex.ofReal_ne_zero.mpr (hscale_pos (k : ℕ) hk_le).ne')
    let D : (Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)ˣ :=
      { val := Matrix.diagonal dEntry
        inv := Matrix.diagonal fun k => (dEntry k)⁻¹
        val_inv := by
          rw [Matrix.diagonal_mul_diagonal]
          ext j k
          simp [Matrix.diagonal_apply, Matrix.one_apply, mul_inv_cancel₀ (hdEntry_ne j)]
        inv_val := by
          rw [Matrix.diagonal_mul_diagonal]
          ext j k
          simp [Matrix.diagonal_apply, Matrix.one_apply, inv_mul_cancel₀ (hdEntry_ne j)] }
    have hαStar_phase : αStar * phase = Complex.I * (rPerp : ℂ) / 2 := by
      dsimp [phase]
      calc αStar * (Complex.I * (rPerp : ℂ) / (2 * αStar))
          = ((2 * αStar) * (Complex.I * (rPerp : ℂ) / (2 * αStar))) / 2 := by ring
        _ = Complex.I * (rPerp : ℂ) / 2 := by rw [mul_div_cancel₀ _ hαStar2_ne]
    have hstar_phase : -star αStar * phase⁻¹ = Complex.I * (rPerp : ℂ) / 2 := by
      have hprod_norm : -star αStar * (2 * αStar) = -((rPerp : ℂ) ^ 2 / 2) := by
        have hr2 : (rPerp : ℂ) ^ 2 = (α 0 : ℂ) ^ 2 + (α 1 : ℂ) ^ 2 := by
          have : rPerp ^ 2 = α 0 ^ 2 + α 1 ^ 2 := Real.sq_sqrt hr_sq_pos.le
          exact_mod_cast this
        have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
        have hst : star αStar = (-Complex.I * (α 0 : ℂ) - (α 1 : ℂ)) / 2 := by
          dsimp [αStar]
          simp only [map_div₀, map_sub, map_mul, Complex.conj_I, Complex.conj_ofReal,
            Complex.conj_ofNat]
        rw [hst, hr2]
        dsimp [αStar]
        linear_combination ((α 0 : ℂ) ^ 2 / 2) * hI
      have hr_ne : (rPerp : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrPerp_pos.ne'
      have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
      dsimp [phase]
      rw [inv_div]
      calc -star αStar * (2 * αStar / (Complex.I * (rPerp : ℂ)))
          = (-star αStar * (2 * αStar)) / (Complex.I * (rPerp : ℂ)) := by ring
        _ = (-((rPerp : ℂ) ^ 2 / 2)) / (Complex.I * (rPerp : ℂ)) := by rw [hprod_norm]
        _ = Complex.I * (rPerp : ℂ) / 2 := by
            field_simp
            rw [show Complex.I ^ 2 = Complex.I * Complex.I from sq Complex.I, hI]
    have hsuper_calc : ∀ (j : ℕ) (hj : j < d),
        dEntry ⟨j, by omega⟩ *
          (-star αStar * (Real.sqrt (((d : ℝ) - (j : ℝ)) * ((j : ℝ) + 1)) : ℂ)) *
          (dEntry ⟨j + 1, by omega⟩)⁻¹ =
        (N : ℂ) * (Complex.I * ((rPerp : ℂ) / (N : ℂ)) * (((j : ℂ) + 1) / 2)) := by
      intro j hj
      have hj_le : j ≤ d := hj.le
      have hj_real : (j : ℝ) < (d : ℝ) := by exact_mod_cast hj
      have hsc_ne : (scale j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hscale_pos j hj_le).ne'
      have hsqrt_dn_pos : 0 < Real.sqrt ((d : ℝ) - (j : ℝ)) := Real.sqrt_pos.mpr (by linarith)
      have hsqrt_dn_ne : (Real.sqrt ((d : ℝ) - (j : ℝ)) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr hsqrt_dn_pos.ne'
      have hsqrt_num_pos : 0 < Real.sqrt ((j : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
      have hsqrt_num_ne : (Real.sqrt ((j : ℝ) + 1) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr hsqrt_num_pos.ne'
      have hN_ne : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα_pos.ne'
      have hratio : dEntry ⟨j, by omega⟩ * (dEntry ⟨j + 1, by omega⟩)⁻¹ =
          phase⁻¹ * ((Real.sqrt ((j : ℝ) + 1) : ℂ) / (Real.sqrt ((d : ℝ) - (j : ℝ)) : ℂ)) := by
        have hph_inv : (phase ^ (j + 1))⁻¹ = (phase ^ j)⁻¹ * phase⁻¹ := by
          rw [pow_succ, mul_inv]
        have hsc_inv : ((scale (j + 1) : ℂ))⁻¹ =
            (scale j : ℂ)⁻¹ *
              ((Real.sqrt ((j : ℝ) + 1) : ℂ) / (Real.sqrt ((d : ℝ) - (j : ℝ)) : ℂ)) := by
          rw [hscale_succ j hj, Real.sqrt_div (by linarith), Complex.ofReal_mul,
            Complex.ofReal_div, mul_inv, inv_div]
        dsimp [dEntry]
        rw [mul_inv, hph_inv, hsc_inv]
        have hph : phase ^ j * ((phase ^ j)⁻¹ * phase⁻¹) = phase⁻¹ := by
          rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hphase_ne), one_mul]
        have hsc : (scale j : ℂ) * (scale j : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hsc_ne
        calc phase ^ j * ↑(scale j) *
              ((phase ^ j)⁻¹ * phase⁻¹ * ((↑(scale j))⁻¹ *
                (↑(Real.sqrt (↑j + 1)) / ↑(Real.sqrt (↑d - ↑j)))))
            = (phase ^ j * ((phase ^ j)⁻¹ * phase⁻¹)) * ((scale j : ℂ) * (scale j : ℂ)⁻¹) *
                (↑(Real.sqrt (↑j + 1)) / ↑(Real.sqrt (↑d - ↑j))) := by ring
          _ = phase⁻¹ * (↑(Real.sqrt (↑j + 1)) / ↑(Real.sqrt (↑d - ↑j))) := by
              rw [hph, hsc, mul_one]
      have hsqrt_prod :
          (Real.sqrt (((d : ℝ) - (j : ℝ)) * ((j : ℝ) + 1)) : ℂ) =
            (Real.sqrt ((d : ℝ) - (j : ℝ)) : ℂ) * (Real.sqrt ((j : ℝ) + 1) : ℂ) := by
        rw [Real.sqrt_mul (by linarith), Complex.ofReal_mul]
      have hsq_j1 : (Real.sqrt ((j : ℝ) + 1) : ℂ) ^ 2 = (j : ℂ) + 1 := by
        have : Real.sqrt ((j : ℝ) + 1) ^ 2 = (j : ℝ) + 1 := Real.sq_sqrt (by positivity)
        exact_mod_cast this
      calc dEntry ⟨j, by omega⟩ *
              (-star αStar * (Real.sqrt (((d : ℝ) - (j : ℝ)) * ((j : ℝ) + 1)) : ℂ)) *
              (dEntry ⟨j + 1, by omega⟩)⁻¹
          = (-star αStar * (dEntry ⟨j, by omega⟩ * (dEntry ⟨j + 1, by omega⟩)⁻¹)) *
              (Real.sqrt (((d : ℝ) - (j : ℝ)) * ((j : ℝ) + 1)) : ℂ) := by ring
        _ = (-star αStar * phase⁻¹) *
              ((Real.sqrt ((j : ℝ) + 1) : ℂ) / (Real.sqrt ((d : ℝ) - (j : ℝ)) : ℂ)) *
              ((Real.sqrt ((d : ℝ) - (j : ℝ)) : ℂ) * (Real.sqrt ((j : ℝ) + 1) : ℂ)) := by
            rw [hratio, hsqrt_prod]; ring
        _ = (Complex.I * (rPerp : ℂ) / 2) * ((Real.sqrt ((j : ℝ) + 1) : ℂ) ^ 2) := by
            rw [hstar_phase]
            field_simp
        _ = (N : ℂ) * (Complex.I * ((rPerp : ℂ) / (N : ℂ)) * (((j : ℂ) + 1) / 2)) := by
            rw [hsq_j1]
            field_simp
    have hsub_calc : ∀ (k : ℕ) (hk : k < d),
        dEntry ⟨k + 1, by omega⟩ *
          (αStar * (Real.sqrt (((d : ℝ) - (k : ℝ)) * ((k : ℝ) + 1)) : ℂ)) *
          (dEntry ⟨k, by omega⟩)⁻¹ =
        (N : ℂ) * (Complex.I * ((rPerp : ℂ) / (N : ℂ)) * (((d : ℂ) - (k : ℂ)) / 2)) := by
      intro k hk
      have hk_le : k ≤ d := hk.le
      have hk_real : (k : ℝ) < (d : ℝ) := by exact_mod_cast hk
      have hsc_ne : (scale k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hscale_pos k hk_le).ne'
      have hsqrt_dn_pos : 0 < Real.sqrt ((d : ℝ) - (k : ℝ)) := Real.sqrt_pos.mpr (by linarith)
      have hsqrt_dn_ne : (Real.sqrt ((d : ℝ) - (k : ℝ)) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr hsqrt_dn_pos.ne'
      have hsqrt_num_pos : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
      have hsqrt_num_ne : (Real.sqrt ((k : ℝ) + 1) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr hsqrt_num_pos.ne'
      have hN_ne : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα_pos.ne'
      have hratio : dEntry ⟨k + 1, by omega⟩ * (dEntry ⟨k, by omega⟩)⁻¹ =
          phase * ((Real.sqrt ((d : ℝ) - (k : ℝ)) : ℂ) / (Real.sqrt ((k : ℝ) + 1) : ℂ)) := by
        have hsc_succ : (scale (k + 1) : ℂ) =
            (scale k : ℂ) *
              ((Real.sqrt ((d : ℝ) - (k : ℝ)) : ℂ) / (Real.sqrt ((k : ℝ) + 1) : ℂ)) := by
          rw [hscale_succ k hk, Real.sqrt_div (by linarith), Complex.ofReal_mul,
            Complex.ofReal_div]
        dsimp [dEntry]
        rw [pow_succ, hsc_succ, mul_inv]
        have hph : phase ^ k * phase * ((phase ^ k)⁻¹) = phase := by
          calc phase ^ k * phase * (phase ^ k)⁻¹
              = (phase ^ k * (phase ^ k)⁻¹) * phase := by ring
            _ = phase := by rw [mul_inv_cancel₀ (pow_ne_zero _ hphase_ne), one_mul]
        have hsc : (scale k : ℂ) * (scale k : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hsc_ne
        calc phase ^ k * phase *
              (↑(scale k) * (↑(Real.sqrt (↑d - ↑k)) / ↑(Real.sqrt (↑k + 1)))) *
              ((phase ^ k)⁻¹ * (↑(scale k))⁻¹)
            = (phase ^ k * phase * (phase ^ k)⁻¹) * ((scale k : ℂ) * (scale k : ℂ)⁻¹) *
                (↑(Real.sqrt (↑d - ↑k)) / ↑(Real.sqrt (↑k + 1))) := by ring
          _ = phase * (↑(Real.sqrt (↑d - ↑k)) / ↑(Real.sqrt (↑k + 1))) := by
              rw [hph, hsc, mul_one]
      have hsqrt_prod :
          (Real.sqrt (((d : ℝ) - (k : ℝ)) * ((k : ℝ) + 1)) : ℂ) =
            (Real.sqrt ((d : ℝ) - (k : ℝ)) : ℂ) * (Real.sqrt ((k : ℝ) + 1) : ℂ) := by
        rw [Real.sqrt_mul (by linarith), Complex.ofReal_mul]
      have hsq_dk : (Real.sqrt ((d : ℝ) - (k : ℝ)) : ℂ) ^ 2 = (d : ℂ) - (k : ℂ) := by
        have : Real.sqrt ((d : ℝ) - (k : ℝ)) ^ 2 = (d : ℝ) - (k : ℝ) := Real.sq_sqrt (by linarith)
        exact_mod_cast this
      calc dEntry ⟨k + 1, by omega⟩ *
              (αStar * (Real.sqrt (((d : ℝ) - (k : ℝ)) * ((k : ℝ) + 1)) : ℂ)) *
              (dEntry ⟨k, by omega⟩)⁻¹
          = (αStar * (dEntry ⟨k + 1, by omega⟩ * (dEntry ⟨k, by omega⟩)⁻¹)) *
              (Real.sqrt (((d : ℝ) - (k : ℝ)) * ((k : ℝ) + 1)) : ℂ) := by ring
        _ = (αStar * phase) *
              ((Real.sqrt ((d : ℝ) - (k : ℝ)) : ℂ) / (Real.sqrt ((k : ℝ) + 1) : ℂ)) *
              ((Real.sqrt ((d : ℝ) - (k : ℝ)) : ℂ) * (Real.sqrt ((k : ℝ) + 1) : ℂ)) := by
            rw [hratio, hsqrt_prod]; ring
        _ = (Complex.I * (rPerp : ℂ) / 2) * ((Real.sqrt ((d : ℝ) - (k : ℝ)) : ℂ) ^ 2) := by
            rw [hαStar_phase]
            field_simp
        _ = (N : ℂ) * (Complex.I * ((rPerp : ℂ) / (N : ℂ)) * (((d : ℂ) - (k : ℂ)) / 2)) := by
            rw [hsq_dk]
            field_simp
    -- Split by parity `d = 2ℓ + 1` (half-integer spin) vs `d = 2ℓ` (integer spin).
    rcases Nat.even_or_odd d with ⟨ℓ, hd_even⟩ | ⟨ℓ, hd_odd⟩
    · have hd2 : d = 2 * ℓ := by omega
      subst hd2
      obtain ⟨U0, hU0⟩ := tridiagIntMatrix_isConj_diag ℓ θ
      let D' : (Matrix (Fin (2 * ℓ + 1)) (Fin (2 * ℓ + 1)) ℂ)ˣ := D
      have hD'_val : D'.1 = Matrix.diagonal dEntry := rfl
      have hD'_inv : D'⁻¹.1 = Matrix.diagonal fun k => (dEntry k)⁻¹ := rfl
      have hD_conj : D'.1 * su2VectorFieldSymbol α (2 * ℓ) * D'⁻¹.1 =
          (N : ℂ) • (Complex.I • tridiagIntMatrix ℓ θ) := by
        ext j k
        rw [hD'_val, hD'_inv, Matrix.mul_diagonal, Matrix.diagonal_mul]
        simp only [Matrix.smul_apply, su2VectorFieldSymbol_def, tridiagIntMatrix_def,
          Matrix.of_apply, smul_eq_mul, hcos_θ, hsin_θ]
        split_ifs with h1 h2 h3
        · have hjk : j = k := Fin.ext h1
          subst hjk
          have hinv : dEntry j * (dEntry j)⁻¹ = 1 := mul_inv_cancel₀ (hdEntry_ne j)
          push_cast
          have hN_ne : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα_pos.ne'
          calc dEntry j * (Complex.I * (α 2 : ℂ) * ((2 * (ℓ : ℂ) - 2 * (j : ℂ)) / 2)) *
                (dEntry j)⁻¹
              = (dEntry j * (dEntry j)⁻¹) *
                  (Complex.I * (α 2 : ℂ) * ((2 * (ℓ : ℂ) - 2 * (j : ℂ)) / 2)) := by ring
            _ = Complex.I * (α 2 : ℂ) * ((ℓ : ℂ) - (j : ℂ)) := by rw [hinv]; ring
            _ = (N : ℂ) * (Complex.I * ((α 2 : ℂ) / (N : ℂ)) * ((ℓ : ℂ) - (j : ℂ))) := by
                rw [show (N : ℂ) * (Complex.I * ((α 2 : ℂ) / (N : ℂ)) * ((ℓ : ℂ) - (j : ℂ))) =
                    Complex.I * ((N : ℂ) * ((α 2 : ℂ) / (N : ℂ))) * ((ℓ : ℂ) - (j : ℂ)) by ring,
                  mul_div_cancel₀ _ hN_ne]
            _ = (N : ℂ) * (Complex.I * ((α 2 : ℂ) / (N : ℂ) * ((ℓ : ℂ) - (j : ℂ)))) := by
                simp only [mul_assoc]
        · have hj : (j : ℕ) < 2 * ℓ := by omega
          have hj_eq : (⟨(j : ℕ), by omega⟩ : Fin (2 * ℓ + 1)) = j := Fin.ext rfl
          have hk_eq : (⟨(j : ℕ) + 1, by omega⟩ : Fin (2 * ℓ + 1)) = k := Fin.ext h2.symm
          have hsc := hsuper_calc (j : ℕ) hj
          rw [hj_eq, hk_eq] at hsc
          simpa [αStar, mul_assoc] using hsc
        · have hk : (k : ℕ) < 2 * ℓ := by omega
          have hk_eq : (⟨(k : ℕ), by omega⟩ : Fin (2 * ℓ + 1)) = k := Fin.ext rfl
          have hj_eq : (⟨(k : ℕ) + 1, by omega⟩ : Fin (2 * ℓ + 1)) = j := Fin.ext h3.symm
          have hsc := hsub_calc (k : ℕ) hk
          rw [hj_eq, hk_eq] at hsc
          simpa [αStar, mul_assoc] using hsc
        · simp
      let U : (Matrix (Fin (2 * ℓ + 1)) (Fin (2 * ℓ + 1)) ℂ)ˣ := U0 * D'
      let diag : Fin (2 * ℓ + 1) → ℂ := fun r => (N : ℂ) * (Complex.I * ((ℓ : ℂ) - (r : ℂ)))
      have hU_conj : U.1 * su2VectorFieldSymbol α (2 * ℓ) * U⁻¹.1 = Matrix.diagonal diag := by
        calc (U0 * D').1 * su2VectorFieldSymbol α (2 * ℓ) * (U0 * D')⁻¹.1
            = U0.1 * (D'.1 * su2VectorFieldSymbol α (2 * ℓ) * D'⁻¹.1) * U0⁻¹.1 := by
              simp [_root_.mul_inv_rev, mul_assoc]
          _ = U0.1 * ((N : ℂ) • (Complex.I • tridiagIntMatrix ℓ θ)) * U0⁻¹.1 := by
              rw [hD_conj]
          _ = (N : ℂ) • (U0.1 * (Complex.I • tridiagIntMatrix ℓ θ) * U0⁻¹.1) := by
              simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
          _ = Matrix.diagonal diag := by
              rw [hU0]
              ext r s
              simp [diag, Matrix.diagonal_apply]
      refine smallestPosSingularValue_ge_of_antiHermitian_isConj_diag
        (su2VectorFieldSymbol_conjTranspose α (2 * ℓ)) hσ U diag hU_conj
        (by linarith) fun r hdr => ?_
      have hnum_ne : (ℓ : ℂ) - (r : ℂ) ≠ 0 := by
        intro h0
        apply hdr
        simp [diag, h0]
      have hnum_int : (ℓ : ℤ) - (r : ℤ) ≠ 0 := by
        intro h0
        apply hnum_ne
        exact_mod_cast h0
      have habs_ge1 : (1 : ℝ) ≤ |(ℓ : ℝ) - (r : ℝ)| := by
        have h1 : (1 : ℤ) ≤ |(ℓ : ℤ) - (r : ℤ)| := Int.one_le_abs hnum_int
        exact_mod_cast h1
      have hreal : ‖(ℓ : ℂ) - (r : ℂ)‖ = |(ℓ : ℝ) - (r : ℝ)| := by
        have : (ℓ : ℂ) - (r : ℂ) = (((ℓ : ℝ) - (r : ℝ) : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.norm_real, Real.norm_eq_abs]
      simp only [diag, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg hα_pos.le, hreal]
      change N / 2 ≤ N * |(ℓ : ℝ) - (r : ℝ)|
      nlinarith
    · subst hd_odd
      obtain ⟨U0, hU0⟩ := tridiagHalfIntMatrix_isConj_diag ℓ θ
      let D' : (Matrix (Fin (2 * ℓ + 1 + 1)) (Fin (2 * ℓ + 1 + 1)) ℂ)ˣ := D
      have hD'_val : D'.1 = Matrix.diagonal dEntry := rfl
      have hD'_inv : D'⁻¹.1 = Matrix.diagonal fun k => (dEntry k)⁻¹ := rfl
      have hD_conj : D'.1 * su2VectorFieldSymbol α (2 * ℓ + 1) * D'⁻¹.1 =
          (N : ℂ) • (Complex.I • tridiagHalfIntMatrix ℓ θ) := by
        ext j k
        rw [hD'_val, hD'_inv, Matrix.mul_diagonal, Matrix.diagonal_mul]
        simp only [Matrix.smul_apply, su2VectorFieldSymbol_def, tridiagHalfIntMatrix_def,
          Matrix.of_apply, smul_eq_mul, hcos_θ, hsin_θ]
        split_ifs with h1 h2 h3
        · have hjk : j = k := Fin.ext h1
          subst hjk
          have hinv : dEntry j * (dEntry j)⁻¹ = 1 := mul_inv_cancel₀ (hdEntry_ne j)
          push_cast
          have hN_ne : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα_pos.ne'
          calc dEntry j *
                  (Complex.I * (α 2 : ℂ) * (((2 * (ℓ : ℂ) + 1) - 2 * (j : ℂ)) / 2)) *
                  (dEntry j)⁻¹
              = (dEntry j * (dEntry j)⁻¹) *
                  (Complex.I * (α 2 : ℂ) * (((2 * (ℓ : ℂ) + 1) - 2 * (j : ℂ)) / 2)) := by ring
            _ = Complex.I * (α 2 : ℂ) * (((2 * (ℓ : ℂ) + 1) - 2 * (j : ℂ)) / 2) := by
                rw [hinv, one_mul]
            _ = (N : ℂ) * (Complex.I * ((α 2 : ℂ) / (N : ℂ)) *
                  (((2 * (ℓ : ℂ) + 1) - 2 * (j : ℂ)) / 2)) := by
                rw [show (N : ℂ) * (Complex.I * ((α 2 : ℂ) / (N : ℂ)) *
                      (((2 * (ℓ : ℂ) + 1) - 2 * (j : ℂ)) / 2)) =
                    Complex.I * ((N : ℂ) * ((α 2 : ℂ) / (N : ℂ))) *
                      (((2 * (ℓ : ℂ) + 1) - 2 * (j : ℂ)) / 2) by ring,
                  mul_div_cancel₀ _ hN_ne]
            _ = (N : ℂ) * (Complex.I * ((α 2 : ℂ) / (N : ℂ) *
                  (((2 * (ℓ : ℂ) + 1) - 2 * (j : ℂ)) / 2))) := by
                simp only [mul_assoc]
        · have hj : (j : ℕ) < 2 * ℓ + 1 := by omega
          have hj_eq : (⟨(j : ℕ), by omega⟩ : Fin (2 * ℓ + 1 + 1)) = j := Fin.ext rfl
          have hk_eq : (⟨(j : ℕ) + 1, by omega⟩ : Fin (2 * ℓ + 1 + 1)) = k := Fin.ext h2.symm
          have hsc := hsuper_calc (j : ℕ) hj
          rw [hj_eq, hk_eq] at hsc
          simpa [αStar, mul_assoc] using hsc
        · have hk : (k : ℕ) < 2 * ℓ + 1 := by omega
          have hk_eq : (⟨(k : ℕ), by omega⟩ : Fin (2 * ℓ + 1 + 1)) = k := Fin.ext rfl
          have hj_eq : (⟨(k : ℕ) + 1, by omega⟩ : Fin (2 * ℓ + 1 + 1)) = j := Fin.ext h3.symm
          have hsc := hsub_calc (k : ℕ) hk
          rw [hj_eq, hk_eq] at hsc
          simpa [αStar, mul_assoc] using hsc
        · simp
      let U : (Matrix (Fin (2 * ℓ + 2)) (Fin (2 * ℓ + 2)) ℂ)ˣ := U0 * D'
      let diag : Fin (2 * ℓ + 2) → ℂ := fun r =>
        (N : ℂ) * (Complex.I * ((2 * (ℓ : ℂ) + 1 - 2 * (r : ℂ)) / 2))
      have hU_conj : U.1 * su2VectorFieldSymbol α (2 * ℓ + 1) * U⁻¹.1 = Matrix.diagonal diag := by
        calc (U0 * D').1 * su2VectorFieldSymbol α (2 * ℓ + 1) * (U0 * D')⁻¹.1
            = U0.1 * (D'.1 * su2VectorFieldSymbol α (2 * ℓ + 1) * D'⁻¹.1) * U0⁻¹.1 := by
              simp [_root_.mul_inv_rev, mul_assoc]
          _ = U0.1 * ((N : ℂ) • (Complex.I • tridiagHalfIntMatrix ℓ θ)) * U0⁻¹.1 := by
              rw [hD_conj]
          _ = (N : ℂ) • (U0.1 * (Complex.I • tridiagHalfIntMatrix ℓ θ) * U0⁻¹.1) := by
              simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
          _ = Matrix.diagonal diag := by
              rw [hU0]
              ext r s
              simp [diag, Matrix.diagonal_apply]
      refine smallestPosSingularValue_ge_of_antiHermitian_isConj_diag
        (su2VectorFieldSymbol_conjTranspose α (2 * ℓ + 1)) hσ U diag hU_conj
        (by linarith) fun r _ => ?_
      have hnum_int : 2 * (ℓ : ℤ) + 1 - 2 * (r : ℤ) ≠ 0 := by omega
      have habs_ge1 : (1 : ℝ) ≤ |2 * (ℓ : ℝ) + 1 - 2 * (r : ℝ)| := by
        have h1 : (1 : ℤ) ≤ |2 * (ℓ : ℤ) + 1 - 2 * (r : ℤ)| := Int.one_le_abs hnum_int
        exact_mod_cast h1
      have hreal : ‖2 * (ℓ : ℂ) + 1 - 2 * (r : ℂ)‖ = |2 * (ℓ : ℝ) + 1 - 2 * (r : ℝ)| := by
        have : 2 * (ℓ : ℂ) + 1 - 2 * (r : ℂ) = ((2 * (ℓ : ℝ) + 1 - 2 * (r : ℝ) : ℝ) : ℂ) := by
          push_cast; ring
        rw [this, Complex.norm_real, Real.norm_eq_abs]
      simp only [diag, norm_mul, norm_div, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg hα_pos.le, Complex.norm_ofNat, hreal]
      change N / 2 ≤ N * (|2 * (ℓ : ℝ) + 1 - 2 * (r : ℝ)| / 2)
      nlinarith

/-- For every nonzero `\alpha \in \mathbb{R}^3` and every `d \ge 1`, `\sigma_Y(d) \ne 0`. -/
theorem su2VectorFieldSymbol_ne_zero {α : Fin 3 → ℝ} (hα : α ≠ 0) {d : ℕ} (hd : d ≠ 0) :
    su2VectorFieldSymbol α d ≠ 0 := by
  intro h0
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
  have hα2 : α 2 = 0 := by
    have h00 := congrFun (congrFun h0 ⟨0, by omega⟩) ⟨0, by omega⟩
    simp only [su2VectorFieldSymbol_def, Matrix.of_apply, ↓reduceIte, CharP.cast_eq_zero,
      mul_zero, sub_zero, Matrix.zero_apply, mul_eq_zero, Complex.I_ne_zero, false_or,
      Complex.ofReal_eq_zero, div_eq_zero_iff, Nat.cast_eq_zero, OfNat.ofNat_ne_zero, or_false]
      at h00
    exact h00.resolve_right hd
  have h01 := congrFun (congrFun h0 ⟨0, by omega⟩) ⟨1, by omega⟩
  simp only [su2VectorFieldSymbol_def, Matrix.of_apply, zero_ne_one, ↓reduceIte,
    CharP.cast_eq_zero, sub_zero, zero_add, mul_one, Matrix.zero_apply, mul_eq_zero, neg_eq_zero,
    star_eq_zero, Complex.ofReal_eq_zero, Real.sqrt_eq_zero'] at h01
  have hd_not_le : ¬ ((d : ℝ) ≤ 0) := not_le.mpr (Nat.cast_pos.mpr hd_pos)
  have hαStar0 : (Complex.I * (α 0 : ℂ) - (α 1 : ℂ)) / 2 = 0 :=
    h01.resolve_right hd_not_le
  have hα01 : Complex.I * (α 0 : ℂ) - (α 1 : ℂ) = 0 := by linear_combination 2 * hαStar0
  have hα0 : α 0 = 0 := by
    have := congrArg Complex.im hα01
    simpa using this
  have hα1 : α 1 = 0 := by
    have := congrArg Complex.re hα01
    simpa using this
  apply hα
  ext i; fin_cases i <;> simp [hα0, hα1, hα2]

/-- Global symbol of `Y = \alpha_1 D_1 + \alpha_2 D_2 + \alpha_3 D_3` indexed directly by the
canonical unitary dual skeleton `TauCeti.SU2.su2IrrepModel`. -/
noncomputable def su2IrrepModelSymbol (α : Fin 3 → ℝ) (d : ℕ) :
    Matrix (Fin (TauCeti.SU2.su2IrrepModel d).dim)
      (Fin (TauCeti.SU2.su2IrrepModel d).dim) ℂ :=
  (TauCeti.SU2.su2IrrepModel_dim d).symm ▸ su2VectorFieldSymbol α d

/-- Definitional unfolding of `su2IrrepModelSymbol`. -/
theorem su2IrrepModelSymbol_def (α : Fin 3 → ℝ) (d : ℕ) :
    su2IrrepModelSymbol α d =
      (TauCeti.SU2.su2IrrepModel_dim d).symm ▸ su2VectorFieldSymbol α d := (rfl)

/-- Operator norm bound `\|\sigma_Y(d)\|_{\mathrm{op}} \le 3 (\sum_a |\alpha_a|) d` for the
tridiagonal `SU(2)` vector-field symbol. -/
private theorem su2VectorFieldSymbol_opNorm_le (α : Fin 3 → ℝ) (d : ℕ) :
    ‖(Matrix.toEuclideanLin (su2VectorFieldSymbol α d)).toContinuousLinearMap‖ ≤
      3 * (|α 0| + |α 1| + |α 2|) * (d : ℝ) := by
  set M : ℝ := |α 0| + |α 1| + |α 2|
  have hM : 0 ≤ M := by positivity
  have hentry : ∀ j k : Fin (d + 1),
      ‖su2VectorFieldSymbol α d j k‖ ≤ M * (d : ℝ) ∧
      ((k : ℕ) ≠ (j : ℕ) → (k : ℕ) ≠ (j : ℕ) + 1 → (j : ℕ) ≠ (k : ℕ) + 1 →
        su2VectorFieldSymbol α d j k = 0) := by
    intro j k
    simp only [su2VectorFieldSymbol_def, Matrix.of_apply]
    split_ifs with h1 h2 h3
    · refine ⟨?_, fun hne _ _ => absurd h1 hne.symm⟩
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        norm_div, Complex.norm_ofNat]
      have hj_le : (j : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp j.isLt
      have habs : ‖(d : ℂ) - 2 * (j : ℂ)‖ ≤ (d : ℝ) := by
        have hcast : (d : ℂ) - 2 * (j : ℂ) = (((d : ℝ) - 2 * (j : ℝ) : ℝ) : ℂ) := by
          push_cast; ring
        rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_le]
        constructor <;> linarith
      calc |α 2| * (‖(d : ℂ) - 2 * (j : ℂ)‖ / 2)
          ≤ |α 2| * ((d : ℝ) / 2) := by gcongr
        _ ≤ M * (d : ℝ) := by
            have : |α 2| ≤ M := by dsimp [M]; linarith [abs_nonneg (α 0), abs_nonneg (α 1)]
            nlinarith
    · refine ⟨?_, fun _ hne _ => absurd h2 hne⟩
      rw [norm_mul, norm_neg, norm_star, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have hαStar : ‖(Complex.I * (α 0 : ℂ) - (α 1 : ℂ)) / 2‖ ≤ M := by
        rw [norm_div, Complex.norm_ofNat]
        have htri := norm_sub_le (Complex.I * (α 0 : ℂ)) (α 1 : ℂ)
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_real, Real.norm_eq_abs] at htri
        dsimp [M]; linarith [abs_nonneg (α 2)]
      have hj_le : (j : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp j.isLt
      have hsqrt_le : Real.sqrt (((d : ℝ) - (j : ℝ)) * ((j : ℝ) + 1)) ≤ (d : ℝ) := by
        have hk_le : (j : ℝ) + 1 ≤ (d : ℝ) := by
          have : (j : ℕ) + 1 ≤ d := by omega
          exact_mod_cast this
        calc Real.sqrt (((d : ℝ) - (j : ℝ)) * ((j : ℝ) + 1))
            ≤ Real.sqrt ((d : ℝ) ^ 2) :=
              Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ((d : ℝ) - (j : ℝ))])
          _ = (d : ℝ) := Real.sqrt_sq (Nat.cast_nonneg d)
      exact mul_le_mul hαStar hsqrt_le (Real.sqrt_nonneg _) hM
    · refine ⟨?_, fun _ _ hne => absurd h3 hne⟩
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have hαStar : ‖(Complex.I * (α 0 : ℂ) - (α 1 : ℂ)) / 2‖ ≤ M := by
        rw [norm_div, Complex.norm_ofNat]
        have htri := norm_sub_le (Complex.I * (α 0 : ℂ)) (α 1 : ℂ)
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_real, Real.norm_eq_abs] at htri
        dsimp [M]; linarith [abs_nonneg (α 2)]
      have hk_le : (k : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp k.isLt
      have hsqrt_le : Real.sqrt (((d : ℝ) - (k : ℝ)) * ((k : ℝ) + 1)) ≤ (d : ℝ) := by
        have hj_le : (k : ℝ) + 1 ≤ (d : ℝ) := by
          have : (k : ℕ) + 1 ≤ d := by omega
          exact_mod_cast this
        calc Real.sqrt (((d : ℝ) - (k : ℝ)) * ((k : ℝ) + 1))
            ≤ Real.sqrt ((d : ℝ) ^ 2) :=
              Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ((d : ℝ) - (k : ℝ))])
          _ = (d : ℝ) := Real.sqrt_sq (Nat.cast_nonneg d)
      exact mul_le_mul hαStar hsqrt_le (Real.sqrt_nonneg _) hM
    · exact ⟨by simp only [norm_zero]; positivity, fun _ _ _ => rfl⟩
  have hsum_union_le : ∀ (A B : Finset (Fin (d + 1))) (f : Fin (d + 1) → ℝ),
      (∀ x, 0 ≤ f x) → ∑ x ∈ A ∪ B, f x ≤ ∑ x ∈ A, f x + ∑ x ∈ B, f x := by
    intro A B f hf
    have h1 := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := f)
    have h2 : 0 ≤ ∑ x ∈ A ∩ B, f x := Finset.sum_nonneg fun x _ => hf x
    linarith
  rw [ContinuousLinearMap.opNorm_le_iff (by positivity)]
  intro v
  have hsq :
      ‖(Matrix.toEuclideanLin (su2VectorFieldSymbol α d)).toContinuousLinearMap v‖ ^ 2 ≤
        (3 * M * (d : ℝ) * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hcoord : ∀ j : Fin (d + 1),
        ‖((Matrix.toEuclideanLin (su2VectorFieldSymbol α d)).toContinuousLinearMap v) j‖ ^ 2 ≤
          3 * (M * (d : ℝ)) ^ 2 *
            (‖v j‖ ^ 2 +
              (if h : (j : ℕ) + 1 < d + 1 then ‖v ⟨(j : ℕ) + 1, h⟩‖ ^ 2 else 0) +
              (if h : 0 < (j : ℕ) then ‖v ⟨(j : ℕ) - 1, by omega⟩‖ ^ 2 else 0)) := by
      intro j
      have hval :
          ((Matrix.toEuclideanLin (su2VectorFieldSymbol α d)).toContinuousLinearMap v) j =
            ∑ k : Fin (d + 1), su2VectorFieldSymbol α d j k * v k := by
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      rw [hval]
      let t0 : ℝ := ‖v j‖
      let t1 : ℝ := if h : (j : ℕ) + 1 < d + 1 then ‖v ⟨(j : ℕ) + 1, h⟩‖ else 0
      let t2 : ℝ := if h : 0 < (j : ℕ) then ‖v ⟨(j : ℕ) - 1, by omega⟩‖ else 0
      have hsum_le :
          ‖∑ k : Fin (d + 1), su2VectorFieldSymbol α d j k * v k‖ ≤
            M * (d : ℝ) * (t0 + t1 + t2) := by
        let S1 : Finset (Fin (d + 1)) :=
          if h : (j : ℕ) + 1 < d + 1 then {⟨(j : ℕ) + 1, h⟩} else ∅
        let S2 : Finset (Fin (d + 1)) :=
          if h : 0 < (j : ℕ) then {⟨(j : ℕ) - 1, by omega⟩} else ∅
        let S : Finset (Fin (d + 1)) := ({j} ∪ S1) ∪ S2
        have hsupp : ∀ k ∈ (Finset.univ : Finset (Fin (d + 1))), k ∉ S →
            su2VectorFieldSymbol α d j k * v k = 0 := by
          intro k _ hkS
          have h0 : su2VectorFieldSymbol α d j k = 0 := by
            refine (hentry j k).2 (fun h => hkS ?_) (fun h => hkS ?_) (fun h => hkS ?_)
            · have hkj : k = j := Fin.ext h
              subst hkj
              exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self _))
            · have hklt : (j : ℕ) + 1 < d + 1 := h ▸ k.isLt
              have hkeq : k = ⟨(j : ℕ) + 1, hklt⟩ := Fin.ext h
              refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
              simp only [S1, hklt, ↓reduceDIte, Finset.mem_singleton]
              exact hkeq
            · have hjpos : 0 < (j : ℕ) := by omega
              have hjlt : (j : ℕ) - 1 < d + 1 := by omega
              have hkeq : k = ⟨(j : ℕ) - 1, hjlt⟩ := Fin.ext (by dsimp; omega)
              refine Finset.mem_union_right _ ?_
              simp only [S2, hjpos, ↓reduceDIte, Finset.mem_singleton]
              exact hkeq
          rw [h0, zero_mul]
        rw [← Finset.sum_subset (Finset.subset_univ S) hsupp]
        calc ‖∑ k ∈ S, su2VectorFieldSymbol α d j k * v k‖
            ≤ ∑ k ∈ S, ‖su2VectorFieldSymbol α d j k * v k‖ := norm_sum_le _ _
          _ ≤ ∑ k ∈ S, (M * (d : ℝ)) * ‖v k‖ := by
              refine Finset.sum_le_sum fun k _ => ?_
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_right (hentry j k).1 (norm_nonneg _)
          _ = M * (d : ℝ) * ∑ k ∈ S, ‖v k‖ := (Finset.mul_sum _ _ _).symm
          _ ≤ M * (d : ℝ) * (t0 + t1 + t2) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have hu1 := hsum_union_le ({j} ∪ S1) S2 (fun k => ‖v k‖) (fun _ => norm_nonneg _)
              have hu2 := hsum_union_le {j} S1 (fun k => ‖v k‖) (fun _ => norm_nonneg _)
              have hs0 : ∑ k ∈ ({j} : Finset (Fin (d + 1))), ‖v k‖ = t0 := by simp [t0]
              have hs1 : ∑ k ∈ S1, ‖v k‖ = t1 := by
                dsimp [S1, t1]; split_ifs <;> simp
              have hs2 : ∑ k ∈ S2, ‖v k‖ = t2 := by
                dsimp [S2, t2]; split_ifs <;> simp
              calc ∑ k ∈ S, ‖v k‖
                  ≤ ∑ k ∈ ({j} ∪ S1), ‖v k‖ + ∑ k ∈ S2, ‖v k‖ := hu1
                _ ≤ (∑ k ∈ ({j} : Finset (Fin (d + 1))), ‖v k‖ + ∑ k ∈ S1, ‖v k‖) +
                      ∑ k ∈ S2, ‖v k‖ := by linarith
                _ = t0 + t1 + t2 := by rw [hs0, hs1, hs2]
      have hsq1 :
          ‖∑ k : Fin (d + 1), su2VectorFieldSymbol α d j k * v k‖ ^ 2 ≤
            (M * (d : ℝ) * (t0 + t1 + t2)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hsum_le 2
      have h3sq : (t0 + t1 + t2) ^ 2 ≤ 3 * (t0 ^ 2 + t1 ^ 2 + t2 ^ 2) := by
        nlinarith [sq_nonneg (t0 - t1), sq_nonneg (t1 - t2), sq_nonneg (t0 - t2)]
      have ht0_sq : t0 ^ 2 = ‖v j‖ ^ 2 := rfl
      have ht1_sq : t1 ^ 2 =
          if h : (j : ℕ) + 1 < d + 1 then ‖v ⟨(j : ℕ) + 1, h⟩‖ ^ 2 else 0 := by
        dsimp [t1]; split_ifs <;> simp
      have ht2_sq : t2 ^ 2 =
          if h : 0 < (j : ℕ) then ‖v ⟨(j : ℕ) - 1, by omega⟩‖ ^ 2 else 0 := by
        dsimp [t2]; split_ifs <;> simp
      calc ‖∑ k : Fin (d + 1), su2VectorFieldSymbol α d j k * v k‖ ^ 2
          ≤ (M * (d : ℝ)) ^ 2 * (t0 + t1 + t2) ^ 2 := by
            calc _ ≤ (M * (d : ℝ) * (t0 + t1 + t2)) ^ 2 := hsq1
              _ = (M * (d : ℝ)) ^ 2 * (t0 + t1 + t2) ^ 2 := by ring
        _ ≤ (M * (d : ℝ)) ^ 2 * (3 * (t0 ^ 2 + t1 ^ 2 + t2 ^ 2)) := by gcongr
        _ = 3 * (M * (d : ℝ)) ^ 2 *
              (‖v j‖ ^ 2 +
                (if h : (j : ℕ) + 1 < d + 1 then ‖v ⟨(j : ℕ) + 1, h⟩‖ ^ 2 else 0) +
                (if h : 0 < (j : ℕ) then ‖v ⟨(j : ℕ) - 1, by omega⟩‖ ^ 2 else 0)) := by
            rw [ht0_sq, ht1_sq, ht2_sq]; ring
    have hsum_t1 :
        ∑ j : Fin (d + 1),
          (if h : (j : ℕ) + 1 < d + 1 then ‖v ⟨(j : ℕ) + 1, h⟩‖ ^ 2 else 0) ≤
            ∑ k : Fin (d + 1), ‖v k‖ ^ 2 := by
      have hterm : ∀ j : Fin (d + 1),
          (if h : (j : ℕ) + 1 < d + 1 then ‖v ⟨(j : ℕ) + 1, h⟩‖ ^ 2 else 0) =
            ∑ k : Fin (d + 1), if (k : ℕ) = (j : ℕ) + 1 then ‖v k‖ ^ 2 else 0 := by
        intro j
        split_ifs with h
        · rw [Finset.sum_eq_single ⟨(j : ℕ) + 1, h⟩]
          · simp
          · intro k _ hk
            rw [ite_eq_right (fun h' => hk (Fin.ext h'))]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        · symm
          refine Finset.sum_eq_zero fun k _ => ?_
          rw [ite_eq_right (by have := k.isLt; omega)]
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun k _ => ?_
      by_cases hk0 : 0 < (k : ℕ)
      · rw [Finset.sum_eq_single ⟨(k : ℕ) - 1, by omega⟩]
        · rw [ite_eq_left_iff.mpr (by dsimp; omega)]
        · intro j _ hj
          rw [ite_eq_right (fun h' => hj (Fin.ext (by dsimp; omega)))]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · have h0 : ∑ j : Fin (d + 1), (if (k : ℕ) = (j : ℕ) + 1 then ‖v k‖ ^ 2 else 0) = 0 :=
          Finset.sum_eq_zero fun j _ => ite_eq_right (by omega)
        rw [h0]
        exact sq_nonneg _
    have hsum_t2 :
        ∑ j : Fin (d + 1),
          (if h : 0 < (j : ℕ) then ‖v ⟨(j : ℕ) - 1, by omega⟩‖ ^ 2 else 0) ≤
            ∑ k : Fin (d + 1), ‖v k‖ ^ 2 := by
      have hterm : ∀ j : Fin (d + 1),
          (if h : 0 < (j : ℕ) then ‖v ⟨(j : ℕ) - 1, by omega⟩‖ ^ 2 else 0) =
            ∑ k : Fin (d + 1), if (k : ℕ) + 1 = (j : ℕ) then ‖v k‖ ^ 2 else 0 := by
        intro j
        split_ifs with h
        · rw [Finset.sum_eq_single ⟨(j : ℕ) - 1, by omega⟩]
          · rw [ite_eq_left_iff.mpr (by dsimp; omega)]
          · intro k _ hk
            rw [ite_eq_right (fun h' => hk (Fin.ext (by dsimp; omega)))]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        · symm
          refine Finset.sum_eq_zero fun k _ => ?_
          rw [ite_eq_right (by omega)]
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun k _ => ?_
      by_cases hklt : (k : ℕ) + 1 < d + 1
      · rw [Finset.sum_eq_single ⟨(k : ℕ) + 1, hklt⟩]
        · simp
        · intro j _ hj
          rw [ite_eq_right (fun h' => hj (Fin.ext (by dsimp; omega)))]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · have h0 : ∑ j : Fin (d + 1), (if (k : ℕ) + 1 = (j : ℕ) then ‖v k‖ ^ 2 else 0) = 0 :=
          Finset.sum_eq_zero fun j _ => ite_eq_right (by have := j.isLt; omega)
        rw [h0]
        exact sq_nonneg _
    calc ∑ j : Fin (d + 1),
          ‖((Matrix.toEuclideanLin (su2VectorFieldSymbol α d)).toContinuousLinearMap v) j‖ ^ 2
        ≤ ∑ j : Fin (d + 1), 3 * (M * (d : ℝ)) ^ 2 *
            (‖v j‖ ^ 2 +
              (if h : (j : ℕ) + 1 < d + 1 then ‖v ⟨(j : ℕ) + 1, h⟩‖ ^ 2 else 0) +
              (if h : 0 < (j : ℕ) then ‖v ⟨(j : ℕ) - 1, by omega⟩‖ ^ 2 else 0)) :=
          Finset.sum_le_sum fun j _ => hcoord j
      _ = 3 * (M * (d : ℝ)) ^ 2 *
            (∑ j : Fin (d + 1), ‖v j‖ ^ 2 +
              ∑ j : Fin (d + 1),
                (if h : (j : ℕ) + 1 < d + 1 then ‖v ⟨(j : ℕ) + 1, h⟩‖ ^ 2 else 0) +
              ∑ j : Fin (d + 1),
                (if h : 0 < (j : ℕ) then ‖v ⟨(j : ℕ) - 1, by omega⟩‖ ^ 2 else 0)) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ ≤ 3 * (M * (d : ℝ)) ^ 2 *
            (∑ j : Fin (d + 1), ‖v j‖ ^ 2 + ∑ k : Fin (d + 1), ‖v k‖ ^ 2 +
              ∑ k : Fin (d + 1), ‖v k‖ ^ 2) := by gcongr
      _ = (3 * M * (d : ℝ)) ^ 2 * ‖v‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]; ring
      _ = (3 * M * (d : ℝ) * ‖v‖) ^ 2 := by ring
  have hmul_nonneg : 0 ≤ 3 * M * (d : ℝ) * ‖v‖ := by positivity
  have hnorm_v :=
    norm_nonneg ((Matrix.toEuclideanLin (su2VectorFieldSymbol α d)).toContinuousLinearMap v)
  nlinarith

private theorem opNorm_recast_eq {m n : ℕ} (h : m = n) (A : Matrix (Fin m) (Fin m) ℂ) :
    ‖(Matrix.toEuclideanLin (h ▸ A)).toContinuousLinearMap‖ =
      ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖ := by
  subst h; rfl

/-- Bundled `FourierMultiplierSymbol` of order `1` for the real left-invariant vector field
`Y = \alpha_1 D_1 + \alpha_2 D_2 + \alpha_3 D_3` on `\mathbb{S}^3 \cong SU(2)`. -/
noncomputable def su2IrrepModelMultiplier (α : Fin 3 → ℝ) :
    FourierMultiplierSymbol (fun d : ℕ => TauCeti.SU2.su2IrrepModel d) su2LaplacianEig 1 where
  symbol := su2IrrepModelSymbol α
  bound := by
    let B : ℝ := 1 + 6 * (|α 0| + |α 1| + |α 2|)
    refine ⟨B, by positivity, fun d => ?_⟩
    have hd_le : (d : ℝ) ≤ 2 * laplacianWeight (su2LaplacianEig d) := by
      rw [laplacianWeight_def, su2LaplacianEig_def]
      have hsq : (d : ℝ) ^ 2 ≤ (2 * Real.sqrt (1 + (d : ℝ) * ((d : ℝ) + 2) / 4)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        nlinarith [Nat.cast_nonneg (α := ℝ) d]
      nlinarith [Nat.cast_nonneg (α := ℝ) d,
        Real.sqrt_nonneg (1 + (d : ℝ) * ((d : ℝ) + 2) / 4)]
    have hop_eq :
        ‖(Matrix.toEuclideanLin (su2IrrepModelSymbol α d)).toContinuousLinearMap‖ =
          ‖(Matrix.toEuclideanLin (su2VectorFieldSymbol α d)).toContinuousLinearMap‖ :=
      opNorm_recast_eq (TauCeti.SU2.su2IrrepModel_dim d).symm (su2VectorFieldSymbol α d)
    rw [hop_eq, Real.rpow_one]
    calc ‖(Matrix.toEuclideanLin (su2VectorFieldSymbol α d)).toContinuousLinearMap‖
        ≤ 3 * (|α 0| + |α 1| + |α 2|) * (d : ℝ) := su2VectorFieldSymbol_opNorm_le α d
      _ ≤ 3 * (|α 0| + |α 1| + |α 2|) * (2 * laplacianWeight (su2LaplacianEig d)) := by gcongr
      _ ≤ B * laplacianWeight (su2LaplacianEig d) := by
          dsimp [B]
          have hw := laplacianWeight_pos (su2LaplacianEig_nonneg d)
          nlinarith

/-- Real left-invariant vector field symbol on `\mathbb{S}^3 \cong SU(2)` with trivial
representation index `d = 0`. -/
noncomputable def su2RealVectorFieldSymbol (α : Fin 3 → ℝ) :
    RealVectorFieldSymbol (fun d : ℕ => TauCeti.SU2.su2IrrepModel d) su2LaplacianEig 0 where
  toFourierMultiplierSymbol := su2IrrepModelMultiplier α
  skew_hermitian d := by
    have hd := TauCeti.SU2.su2IrrepModel_dim d
    change (su2IrrepModelSymbol α d)ᴴ = -su2IrrepModelSymbol α d
    rw [su2IrrepModelSymbol_def]
    generalize_proofs hdim
    revert hdim
    rw [hd]
    intro _
    exact su2VectorFieldSymbol_conjTranspose α d
  symbol_trivial := by
    have hd := TauCeti.SU2.su2IrrepModel_dim 0
    change su2IrrepModelSymbol α 0 = 0
    rw [su2IrrepModelSymbol_def]
    generalize_proofs hdim
    revert hdim
    rw [hd]
    intro _
    exact su2VectorFieldSymbol_zero α

/-- **Theorem 3.14, directional Poincaré inequality on
`\mathbb{S}^3 \cong SU(2)`**:
Every left-invariant vector field `Y = \alpha_1 D_1 + \alpha_2 D_2 + \alpha_3 D_3` on
`\mathbb{S}^3 \cong SU(2)` satisfies the directional Poincaré inequality
`\|Yf\|_{L^2(\mathbb{S}^3)} \ge \frac{\|\alpha\|_2}{2} \|f\|_{L^2(\mathbb{S}^3)}`
for every `f \in (\ker Y|_{H^1(\mathbb{S}^3)})^\perp`. -/
theorem directional_poincare_sphere (α : Fin 3 → ℝ)
    {u : FourierSeq (fun d : ℕ => TauCeti.SU2.su2IrrepModel d)}
    (hu : MemSobolev su2LaplacianEig 1 u)
    (horth : u ∈ orthKerSobolev su2LaplacianEig 1 0 (su2IrrepModelSymbol α)) :
    (vec3Norm α / 2) * sobolevNorm su2LaplacianEig 0 u ≤
      sobolevNorm su2LaplacianEig 0 (multiplierApply (su2IrrepModelSymbol α) u) := by
  have hYu : MemSobolev su2LaplacianEig 0 (multiplierApply (su2IrrepModelSymbol α) u) :=
    (su2IrrepModelMultiplier α).memSobolev_apply su2LaplacianEig_nonneg (by simpa using hu)
  have hsym_eq : ∀ d : ℕ,
      smallestPosSingularValue (su2IrrepModelSymbol α d) =
        smallestPosSingularValue (su2VectorFieldSymbol α d) ∧
      (su2IrrepModelSymbol α d = 0 ↔ su2VectorFieldSymbol α d = 0) := by
    intro d
    have hd : (TauCeti.SU2.su2IrrepModel d).dim = d + 1 := TauCeti.SU2.su2IrrepModel_dim d
    dsimp [su2IrrepModelSymbol]
    generalize_proofs hdim
    revert hdim
    rw [hd]
    intro _
    exact ⟨rfl, Iff.rfl⟩
  refine sobolevNorm_zero_le_of_smallestPosSingularValue_ge su2LaplacianEig_nonneg
    (su2IrrepModelSymbol α) (by have := vec3Norm_nonneg α; positivity)
    (fun d hσ => ?_) hu hYu horth
  rw [(hsym_eq d).1]
  exact su2_symbol_smallestPosSingularValue_ge α d (fun h0 => hσ ((hsym_eq d).2.mpr h0))

/-- Order-1 `FourierMultiplierSymbol` on `su2WeightModel` whose symbol is literally
`lieVectorFieldSymbol su2WeightModel (su2LieVectorField α)`. -/
noncomputable def su2WeightModelMultiplier (α : Fin 3 → ℝ) :
    FourierMultiplierSymbol su2WeightModel su2LaplacianEig 1 where
  symbol := lieVectorFieldSymbol (E := TauCeti.SU2.lieAlgebra.toSubmodule)
    su2WeightModel (su2LieVectorField α)
  bound := by
    let B : ℝ := 1 + 6 * (|α 0| + |α 1| + |α 2|)
    refine ⟨B, by positivity, fun d => ?_⟩
    have hd_le : (d : ℝ) ≤ 2 * laplacianWeight (su2LaplacianEig d) := by
      rw [laplacianWeight_def, su2LaplacianEig_def]
      have hsq : (d : ℝ) ^ 2 ≤ (2 * Real.sqrt (1 + (d : ℝ) * ((d : ℝ) + 2) / 4)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        nlinarith [Nat.cast_nonneg (α := ℝ) d]
      nlinarith [Nat.cast_nonneg (α := ℝ) d,
        Real.sqrt_nonneg (1 + (d : ℝ) * ((d : ℝ) + 2) / 4)]
    rw [Real.rpow_one]
    calc ‖(Matrix.toEuclideanLin (lieVectorFieldSymbol (E := TauCeti.SU2.lieAlgebra.toSubmodule)
            su2WeightModel (su2LieVectorField α) d)).toContinuousLinearMap‖
        ≤ 3 * (|α 0| + |α 1| + |α 2|) * (d : ℝ) := su2VectorFieldSymbol_opNorm_le α d
      _ ≤ 3 * (|α 0| + |α 1| + |α 2|) * (2 * laplacianWeight (su2LaplacianEig d)) := by gcongr
      _ ≤ B * laplacianWeight (su2LaplacianEig d) := by
          dsimp [B]
          have hw := laplacianWeight_pos (su2LaplacianEig_nonneg d)
          nlinarith

/-- `RealVectorFieldSymbol` on `su2WeightModel` for the genuine `LeftInvariantDerivation`
`su2LieVectorField α`. -/
noncomputable def su2WeightRealVectorFieldSymbol (α : Fin 3 → ℝ) :
    RealVectorFieldSymbol su2WeightModel su2LaplacianEig 0 where
  toFourierMultiplierSymbol := su2WeightModelMultiplier α
  skew_hermitian d := su2VectorFieldSymbol_conjTranspose α d
  symbol_trivial := su2VectorFieldSymbol_zero α

/-- **Theorem 3.14** stated directly for the genuine
`LeftInvariantDerivation` `su2LieVectorField α` on `SU(2)` via `lieVectorFieldSymbol` in the
unitary irreducible skeleton `su2WeightModel`. -/
theorem directional_poincare_sphere_lieVectorField (α : Fin 3 → ℝ)
    {u : FourierSeq su2WeightModel}
    (hu : MemSobolev su2LaplacianEig 1 u)
    (horth : u ∈ orthKerSobolev su2LaplacianEig 1 0
      (lieVectorFieldSymbol (E := TauCeti.SU2.lieAlgebra.toSubmodule)
        su2WeightModel (su2LieVectorField α))) :
    (vec3Norm α / 2) * sobolevNorm su2LaplacianEig 0 u ≤
      sobolevNorm su2LaplacianEig 0
        (multiplierApply (lieVectorFieldSymbol (E := TauCeti.SU2.lieAlgebra.toSubmodule)
          su2WeightModel (su2LieVectorField α)) u) := by
  have hYu : MemSobolev su2LaplacianEig 0
      (multiplierApply (lieVectorFieldSymbol (E := TauCeti.SU2.lieAlgebra.toSubmodule)
        su2WeightModel (su2LieVectorField α)) u) :=
    (su2WeightModelMultiplier α).memSobolev_apply su2LaplacianEig_nonneg (by simpa using hu)
  refine sobolevNorm_zero_le_of_smallestPosSingularValue_ge su2LaplacianEig_nonneg
    (lieVectorFieldSymbol (E := TauCeti.SU2.lieAlgebra.toSubmodule)
      su2WeightModel (su2LieVectorField α))
    (by have := vec3Norm_nonneg α; positivity)
    (fun d hσ => su2_symbol_smallestPosSingularValue_ge α d hσ) hu hYu horth

end SphereSU2

end Papers.arxiv_2510_05409
