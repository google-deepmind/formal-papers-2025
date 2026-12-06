module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Masoudi, Davod Khojasteh Salkuyeh,
   "Positive semidefinite and positive semidefinite splitting iteration methods for solving
   nonsingular positive semidefinite systems", arXiv:2503.02361,
   https://arxiv.org/abs/2503.02361, DOI: https://doi.org/10.4208/nmtma.OA-2025-0134. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2503_02361.Method
public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.TridiagonalPosDef
public import PaperLib.NumericalAnalysis.SaddlePoint.Spectral
public import TauCeti.LinearAlgebra.Matrix.Eigenvectors

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Normal
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Cayley Norm, Eigenvalue Bounds, and Example Test1 for the PPS Method

This module formalizes Remark 3.1, Theorem 3.1, the skew-Hermitian/normal specializations from
Section 3 of Masoudi and Salkuyeh (`NMTA0134.tex`, `arXiv:2503.02361v2`), and the
Example `test1` construction from an earlier preprint draft, together with Euclidean quadratic-form
helper lemmas (including `isHermitian_add_conjTranspose`) used in
`Papers/arxiv_2503_02361/Convergence.lean`.

## Main declarations

- `ppsCayleyNorm`, `ppsCayleyNorm_of_skewHermitian`, `isGreatest_ppsCayleyNorm_of_isStarNormal`,
  `isAccretive_iff_isUnit_and_ppsCayleyNorm_le_one`,
  `isStrictlyAccretive_iff_isUnit_and_ppsCayleyNorm_lt_one`: Cayley norm $f(\mathcal{P})$ and the
  four parts of Remark 3.1.
- `ppsFactorRatio`, `ppsM1`, `ppsM2`, `boundPPS_eigenvalue`, `boundPPS_spectralRadius`,
  `spectralRadius_lt_one_of_isStrictlyAccretive_left`,
  `spectralRadius_lt_one_of_isStrictlyAccretive_right`,
  `norm_eigenvalue_eq_ppsM2_of_skewHermitian_right`,
  `norm_eigenvalue_eq_ppsM1_of_skewHermitian_right`,
  `spectralRadius_eq_sSup_ppsM2_of_skewHermitian_right`,
  `spectralRadius_eq_sSup_ppsM1_of_skewHermitian_right`, and
  `spectralRadius_le_sSup_of_skewHermitian_right_of_isStarNormal`: Theorem 3.1 and its
  specializations (stated directly on `TauCeti`'s canonical `Matrix.eigenvectors`).
- `test1W`, `test1N`, `test1F`, `test1Omega`, `test1A`, `test1P1`, `test1P2`,
  `test1_isPPSplitting`, `test1P1_isStrictlyAccretive`, and `test1_720_80_summary`: Example `test1`
  matrices (from an earlier preprint draft, omitted in `NMTA0134.tex`), positive definiteness of
  $W$, $N$, $\mathcal{A}$, and $\mathcal{P}_1$, skew-Hermiticity of $\mathcal{P}_2$, and
  convergence $\rho(\Gamma_{\mathrm{PPS}}) < 1$.

## Source correspondence

- `NMTA0134.tex` (`arXiv:2503.02361v2`):
  - Section 3, Equation (11) and Remark 3.1: `CayleyNormAndLemmaNormp`.
  - Section 3, Theorem 3.1, Equations (12)–(16), and specializations:
    `BoundPPSAndSpecializations`.
- Earlier preprint draft (omitted in `NMTA0134.tex`):
  - Section 3, Example `test1`: `ExampleTest1`.
-/

public section

noncomputable section

open Filter Topology
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder InnerProductSpace Matrix NNReal ENNReal

namespace Papers.arxiv_2503_02361

section CoreHelpers

variable {ι : Type*} [Fintype ι]

/-- Squared Euclidean `ℓ₂` norm of `x : ι → ℂ` equals `Re (x^* x)`. -/
theorem norm_sq_toLp_eq_re_dotProduct (x : ι → ℂ) :
    ‖WithLp.toLp 2 x‖ ^ 2 = (star x ⬝ᵥ x).re := by
  rw [EuclideanSpace.norm_sq_eq, Matrix.star_dotProduct_self_eq_ofReal_complexNormSq,
    Complex.ofReal_re, Matrix.complexNormSq_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [WithLp.ofLp_toLp, Complex.normSq_eq_norm_sq]

/-- Euclidean `ℓ₂` norm of `WithLp.toLp 2 x` is zero iff `x = 0`. -/
theorem norm_toLp_eq_zero_iff (x : ι → ℂ) :
    ‖WithLp.toLp 2 x‖ = 0 ↔ x = 0 := by
  rw [norm_eq_zero]
  exact ⟨fun h ↦ funext fun i ↦ congr_fun (congrArg WithLp.ofLp h) i,
    fun h ↦ by subst h; rfl⟩

/-- `0 < Re (x^* x)` iff `x ≠ 0`. -/
theorem re_dotProduct_self_pos_iff (x : ι → ℂ) :
    0 < (star x ⬝ᵥ x).re ↔ x ≠ 0 := by
  rw [← norm_sq_toLp_eq_re_dotProduct, sq_pos_iff, norm_ne_zero_iff]
  exact ⟨fun h hx ↦ h (by subst hx; rfl),
    fun h hx ↦ h ((norm_toLp_eq_zero_iff x).mp (by simp [hx]))⟩

-- `0 ≤ Re (x^* x)`.
private lemma re_dotProduct_self_nonneg (x : ι → ℂ) : 0 ≤ (star x ⬝ᵥ x).re := by
  rw [← norm_sq_toLp_eq_re_dotProduct]; exact sq_nonneg _

-- Adjoint identity `x^* (Aᴴ y) = (A x)^* y`.
private lemma dotProduct_conjTranspose_mulVec (A : Matrix ι ι ℂ) (x y : ι → ℂ) :
    star x ⬝ᵥ (Aᴴ *ᵥ y) = star (A *ᵥ x) ⬝ᵥ y := by
  rw [Matrix.dotProduct_mulVec, Matrix.star_mulVec]

/-- Quadratic form of a Hermitian matrix equals its real part cast to `ℂ`. -/
theorem dotProduct_hermitian_re_eq (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (x : ι → ℂ) :
    ((star x ⬝ᵥ H *ᵥ x).re : ℂ) = star x ⬝ᵥ H *ᵥ x := by
  have hconj : (starRingEnd ℂ) (star x ⬝ᵥ H *ᵥ x) = star x ⬝ᵥ H *ᵥ x := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, map_sum, map_mul,
      starRingEnd_self_apply, Matrix.mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hij := congr_fun (congr_fun hH.eq j) i
    simp only [Matrix.conjTranspose_apply, Complex.star_def] at hij
    rw [← hij, starRingEnd_self_apply]; ring
  exact Complex.conj_eq_iff_re.mp hconj

/-- Real part identity `Re (x^* (P + Pᴴ) x) = 2 * Re (x^* P x)`. -/
theorem re_dotProduct_hermitianPart_eq (P : Matrix ι ι ℂ) (x : ι → ℂ) :
    (star x ⬝ᵥ (P + Pᴴ) *ᵥ x).re = 2 * (star x ⬝ᵥ P *ᵥ x).re := by
  have h1 : star x ⬝ᵥ Pᴴ *ᵥ x = (starRingEnd ℂ) (star x ⬝ᵥ P *ᵥ x) := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, map_sum, map_mul,
      starRingEnd_self_apply, Matrix.mulVec, Matrix.conjTranspose_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [Matrix.add_mulVec, dotProduct_add, h1, Complex.add_re, Complex.conj_re]
  ring

-- Real part linearity `Re (x^* (A + B) x) = Re (x^* A x) + Re (x^* B x)`.
private lemma re_dotProduct_add_matrix (A B : Matrix ι ι ℂ) (x : ι → ℂ) :
    (star x ⬝ᵥ (A + B) *ᵥ x).re = (star x ⬝ᵥ A *ᵥ x).re + (star x ⬝ᵥ B *ᵥ x).re := by
  rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re]

-- Real part linearity `Re (x^* (A - B) x) = Re (x^* A x) - Re (x^* B x)`.
private lemma re_dotProduct_sub_matrix (A B : Matrix ι ι ℂ) (x : ι → ℂ) :
    (star x ⬝ᵥ (A - B) *ᵥ x).re = (star x ⬝ᵥ A *ᵥ x).re - (star x ⬝ᵥ B *ᵥ x).re := by
  rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]

omit [Fintype ι] in
/-- Hermitian part `P + Pᴴ` is Hermitian. -/
theorem isHermitian_add_conjTranspose (P : Matrix ι ι ℂ) : (P + Pᴴ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]

variable [DecidableEq ι]

/-- `ℓ₂` operator norm bound on matrix-vector multiplication. -/
theorem norm_toLp_mulVec_le (A : Matrix ι ι ℂ) (x : ι → ℂ) :
    ‖WithLp.toLp 2 (A *ᵥ x)‖ ≤ ‖A‖ * ‖WithLp.toLp 2 x‖ := by
  have h := (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A).le_opNorm (WithLp.toLp 2 x)
  simpa only [Matrix.toEuclideanCLM_toLp, Matrix.l2_opNorm_toEuclideanCLM] using h

/-- Unitary matrices preserve the Euclidean `ℓ₂` norm. -/
theorem norm_toLp_mulVec_eq_of_mem_unitary {U : Matrix ι ι ℂ}
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) (x : ι → ℂ) :
    ‖WithLp.toLp 2 (U *ᵥ x)‖ = ‖WithLp.toLp 2 x‖ := by
  have h1 : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have hsq : ‖WithLp.toLp 2 (U *ᵥ x)‖ ^ 2 = ‖WithLp.toLp 2 x‖ ^ 2 := by
    rw [norm_sq_toLp_eq_re_dotProduct, norm_sq_toLp_eq_re_dotProduct,
      ← dotProduct_conjTranspose_mulVec, Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Similarity pullback `(Σ^{1/2} x)^* P̃ (Σ^{1/2} x) = x^* P x`. -/
theorem dotProduct_mulVec_tildeMat_cfcSqrt {Sigma : Matrix ι ι ℂ} (hSigma : Sigma.PosDef)
    (P : Matrix ι ι ℂ) (x : ι → ℂ) :
    star (CFC.sqrt Sigma *ᵥ x) ⬝ᵥ (tildeMat Sigma P) *ᵥ (CFC.sqrt Sigma *ᵥ x) =
      star x ⬝ᵥ P *ᵥ x := by
  have hH : (CFC.sqrt Sigma).IsHermitian :=
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Sigma)).isHermitian
  have hdet : IsUnit (CFC.sqrt Sigma).det :=
    (CFC.sqrt Sigma).isUnit_iff_isUnit_det.mp (hSigma.isStrictlyPositive.isUnit_cfcSqrt Sigma)
  rw [tildeMat_def, ← dotProduct_conjTranspose_mulVec, hH.eq, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]

/-- For an accretive matrix `P`, `Re (xᴴ (P + Pᴴ) x) = 0` iff `(P + Pᴴ) *ᵥ x = 0`. -/
theorem re_dotProduct_eq_zero_iff_hermitianPart_mulVec_eq_zero {P : Matrix ι ι ℂ}
    (hP : P.IsAccretive) (x : ι → ℂ) :
    (star x ⬝ᵥ (P + Pᴴ) *ᵥ x).re = 0 ↔ (P + Pᴴ) *ᵥ x = 0 := by
  have hpsd : (P + Pᴴ).PosSemidef :=
    Matrix.isAccretive_iff_posSemidef_add_conjTranspose.mp hP
  rw [← hpsd.dotProduct_mulVec_zero_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  rw [← dotProduct_hermitian_re_eq (P + Pᴴ) hpsd.isHermitian x, h, Complex.ofReal_zero]

end CoreHelpers

section CayleyNormAndLemmaNormp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Cayley norm function `f(P) := ‖(1 + P)⁻¹ * (1 - P)‖` in the Euclidean `ℓ₂` operator norm. -/
noncomputable def ppsCayleyNorm (P : Matrix ι ι ℂ) : ℝ :=
  ‖(1 + P)⁻¹ * (1 - P)‖

/-- Definitional formula for `ppsCayleyNorm`. -/
theorem ppsCayleyNorm_def (P : Matrix ι ι ℂ) :
    ppsCayleyNorm P = ‖(1 + P)⁻¹ * (1 - P)‖ := by rfl

/-- `ppsCayleyNorm P` coincides with `‖P.accretiveCayley‖`. -/
theorem ppsCayleyNorm_eq_norm_accretiveCayley (P : Matrix ι ι ℂ) :
    ppsCayleyNorm P = ‖P.accretiveCayley‖ := by
  rw [ppsCayleyNorm_def, Matrix.accretiveCayley_def, Matrix.one_sub_mul_inv_one_add]

/-- `ppsCayleyNorm P` is nonnegative. -/
theorem ppsCayleyNorm_nonneg (P : Matrix ι ι ℂ) : 0 ≤ ppsCayleyNorm P :=
  norm_nonneg _

/-- `-1 ∉ spectrum ℂ P ↔ IsUnit (1 + P)`. -/
theorem isUnit_one_add_iff_neg_one_not_mem_spectrum (P : Matrix ι ι ℂ) :
    IsUnit (1 + P) ↔ (-1 : ℂ) ∉ spectrum ℂ P := by
  rw [spectrum.mem_iff, not_not, Algebra.algebraMap_eq_smul_one, neg_smul, one_smul,
    show -(1 : Matrix ι ι ℂ) - P = -(1 + P) by abel]
  exact ⟨fun h ↦ h.neg, fun h ↦ by simpa using h.neg⟩

/-- On a nonempty index type, `ppsCayleyNorm 0 = 1`. -/
theorem ppsCayleyNorm_zero [Nonempty ι] : ppsCayleyNorm (0 : Matrix ι ι ℂ) = 1 := by
  rw [ppsCayleyNorm_eq_norm_accretiveCayley, Matrix.accretiveCayley_zero, ← Matrix.diagonal_one,
    Matrix.l2_opNorm_diagonal]
  simp

/-- Quadratic expansion `‖(1 - P) *ᵥ x‖² = Re (x^* (1 + Pᴴ P - (P + Pᴴ)) x)`. -/
theorem norm_sq_toLp_one_sub_mulVec (P : Matrix ι ι ℂ) (x : ι → ℂ) :
    ‖WithLp.toLp 2 ((1 - P) *ᵥ x)‖ ^ 2 =
      (star x ⬝ᵥ (1 + Pᴴ * P - (P + Pᴴ)) *ᵥ x).re := by
  have hid : (1 - P)ᴴ * (1 - P) = 1 + Pᴴ * P - (P + Pᴴ) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]
    abel
  rw [norm_sq_toLp_eq_re_dotProduct, ← dotProduct_conjTranspose_mulVec, Matrix.mulVec_mulVec, hid]

/-- Quadratic expansion `‖(1 + P) *ᵥ x‖² = Re (x^* (1 + Pᴴ P + (P + Pᴴ)) x)`. -/
theorem norm_sq_toLp_one_add_mulVec (P : Matrix ι ι ℂ) (x : ι → ℂ) :
    ‖WithLp.toLp 2 ((1 + P) *ᵥ x)‖ ^ 2 =
      (star x ⬝ᵥ (1 + Pᴴ * P + (P + Pᴴ)) *ᵥ x).re := by
  have hid : (1 + P)ᴴ * (1 + P) = 1 + Pᴴ * P + (P + Pᴴ) := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]
    abel
  rw [norm_sq_toLp_eq_re_dotProduct, ← dotProduct_conjTranspose_mulVec, Matrix.mulVec_mulVec, hid]

/-- Pointwise Cayley-ratio upper bound `‖(1 - P) *ᵥ x‖ / ‖(1 + P) *ᵥ x‖ ≤ ppsCayleyNorm P`. -/
theorem norm_toLp_one_sub_div_one_add_le_ppsCayleyNorm {P : Matrix ι ι ℂ} (hU : IsUnit (1 + P))
    (x : ι → ℂ) :
    ‖WithLp.toLp 2 ((1 - P) *ᵥ x)‖ / ‖WithLp.toLp 2 ((1 + P) *ᵥ x)‖ ≤ ppsCayleyNorm P := by
  have hdet : IsUnit (1 + P).det := (1 + P).isUnit_iff_isUnit_det.mp hU
  have hmul : (1 - P) *ᵥ x = P.accretiveCayley *ᵥ ((1 + P) *ᵥ x) := by
    rw [Matrix.accretiveCayley_def, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul (1 + P) hdet, Matrix.mul_one]
  rw [hmul, ppsCayleyNorm_eq_norm_accretiveCayley]
  exact div_le_of_le_mul₀ (norm_nonneg _) (norm_nonneg _) (norm_toLp_mulVec_le _ _)

/-- Variational Rayleigh-quotient formula for `ppsCayleyNorm P` on a nonempty index type. -/
theorem ppsCayleyNorm_eq_sSup_quotient [Nonempty ι] {P : Matrix ι ι ℂ} (hU : IsUnit (1 + P)) :
    ppsCayleyNorm P = sSup {r : ℝ | ∃ x : ι → ℂ, x ≠ 0 ∧
      r = ‖WithLp.toLp 2 ((1 - P) *ᵥ x)‖ / ‖WithLp.toLp 2 ((1 + P) *ᵥ x)‖} := by
  have hdet : IsUnit (1 + P).det := (1 + P).isUnit_iff_isUnit_det.mp hU
  obtain ⟨v, hv_unit, -, hv_norm⟩ :=
    P.accretiveCayley.exists_unit_eigenvector_conjTranspose_mul_self
  let x : ι → ℂ := (1 + P)⁻¹ *ᵥ v.ofLp
  have hx_add : (1 + P) *ᵥ x = v.ofLp := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv (1 + P) hdet, Matrix.one_mulVec]
  have hx_ne : x ≠ 0 := fun h0 ↦ by
    have h1 : v = 0 := WithLp.ofLp_injective 2 (by rw [← hx_add, h0, Matrix.mulVec_zero]; rfl)
    rw [h1, norm_zero] at hv_unit
    exact zero_ne_one hv_unit
  have hx_sub : (1 - P) *ᵥ x = (P.accretiveCayley.toEuclideanLin v).ofLp := by
    change (1 - P) *ᵥ x = P.accretiveCayley *ᵥ v.ofLp
    conv_rhs =>
      rw [← hx_add, Matrix.accretiveCayley_def, Matrix.mulVec_mulVec, Matrix.mul_assoc,
        Matrix.nonsing_inv_mul (1 + P) hdet, Matrix.mul_one]
  have hmem : ppsCayleyNorm P ∈ {r : ℝ | ∃ y : ι → ℂ, y ≠ 0 ∧
      r = ‖WithLp.toLp 2 ((1 - P) *ᵥ y)‖ / ‖WithLp.toLp 2 ((1 + P) *ᵥ y)‖} := by
    refine ⟨x, hx_ne, ?_⟩
    rw [hx_sub, hx_add, WithLp.toLp_ofLp, WithLp.toLp_ofLp, hv_norm, hv_unit, div_one,
      ppsCayleyNorm_eq_norm_accretiveCayley]
  refine le_antisymm (le_csSup ⟨ppsCayleyNorm P, fun r ⟨y, _, hr⟩ ↦
    hr ▸ norm_toLp_one_sub_div_one_add_le_ppsCayleyNorm hU y⟩ hmem) ?_
  exact csSup_le ⟨_, hmem⟩ fun r ⟨y, _, hr⟩ ↦
    hr ▸ norm_toLp_one_sub_div_one_add_le_ppsCayleyNorm hU y

/-- **Lemma `normp`, part 1**: if `P` is skew-Hermitian on a nonempty index type, then
`ppsCayleyNorm P = 1`. -/
theorem ppsCayleyNorm_of_skewHermitian [Nonempty ι] {P : Matrix ι ι ℂ} (hP : Pᴴ = -P) :
    ppsCayleyNorm P = 1 := by
  rw [ppsCayleyNorm_eq_norm_accretiveCayley]
  exact CStarRing.norm_of_mem_unitary (accretiveCayley_mem_unitaryGroup_of_skewHermitian hP)

/-- **Lemma `normp`, part 2 (maximum attainment form)**: if `P` is normal on a nonempty index
type with `IsUnit (1 + P)`, then `ppsCayleyNorm P` is the greatest value of `‖(1 - μ) / (1 + μ)‖`
over `μ ∈ spectrum ℂ P`. -/
theorem isGreatest_ppsCayleyNorm_of_isStarNormal [Nonempty ι] (P : Matrix ι ι ℂ)
    [IsStarNormal P] (hU : IsUnit (1 + P)) :
    IsGreatest {r : ℝ | ∃ μ ∈ spectrum ℂ P, r = ‖(1 - μ) / (1 + μ)‖} (ppsCayleyNorm P) := by
  obtain ⟨U, hUmem, d, hd⟩ := Matrix.exists_mem_unitaryGroup_star_mul_mul_eq_diagonal P
  rw [Matrix.star_eq_conjTranspose] at hd
  have hU1 : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hUmem
  have hU2 : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hUmem
  have hU_unit : IsUnit U := IsUnit.of_mul_eq_one Uᴴ hU2
  have hUh_unit : IsUnit Uᴴ := isUnit_iff_exists_inv.mpr ⟨U, hU1⟩
  have hP_eq : P = U * Matrix.diagonal d * Uᴴ := by
    calc P = (U * Uᴴ) * P * (U * Uᴴ) := by rw [hU2, Matrix.one_mul, Matrix.mul_one]
      _ = U * (Uᴴ * P * U) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal d * Uᴴ := by rw [hd]
  have h1add : 1 + P = U * Matrix.diagonal (fun i ↦ 1 + d i) * Uᴴ := by
    rw [hP_eq, show (1 : Matrix ι ι ℂ) = U * Matrix.diagonal (fun _ ↦ 1) * Uᴴ by
      rw [Matrix.diagonal_one, Matrix.mul_one, hU2]]
    simp only [← Matrix.mul_add, ← Matrix.add_mul, ← Matrix.diagonal_add]
  have h1sub : 1 - P = U * Matrix.diagonal (fun i ↦ 1 - d i) * Uᴴ := by
    rw [hP_eq, show (1 : Matrix ι ι ℂ) = U * Matrix.diagonal (fun _ ↦ 1) * Uᴴ by
      rw [Matrix.diagonal_one, Matrix.mul_one, hU2]]
    simp only [← Matrix.mul_sub, ← Matrix.sub_mul, ← Matrix.diagonal_sub]
  have hdiag_unit : IsUnit (Matrix.diagonal fun i ↦ 1 + d i) := by
    have hinv : Matrix.diagonal (fun i ↦ 1 + d i) = Uᴴ * (1 + P) * U := by
      rw [h1add]; simp only [← Matrix.mul_assoc, hU1, Matrix.one_mul]
      simp only [Matrix.mul_assoc, hU1, Matrix.mul_one]
    rw [hinv]
    exact (hUh_unit.mul hU).mul hU_unit
  have hd_ne : ∀ i : ι, 1 + d i ≠ 0 := by
    have hdet : IsUnit (Matrix.diagonal fun i ↦ 1 + d i).det :=
      (Matrix.diagonal fun i ↦ 1 + d i).isUnit_iff_isUnit_det.mp hdiag_unit
    rw [Matrix.det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff] at hdet
    exact fun i ↦ hdet i (Finset.mem_univ i)
  have hinv_add : (1 + P)⁻¹ = U * Matrix.diagonal (fun i ↦ (1 + d i)⁻¹) * Uᴴ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [h1add]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hU1, Matrix.one_mul, ← Matrix.mul_assoc (Matrix.diagonal _)
      (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
    have h1d : Matrix.diagonal (fun i ↦ (1 + d i) * (1 + d i)⁻¹) = 1 := by
      rw [← Matrix.diagonal_one]; congr 1; ext i; exact mul_inv_cancel₀ (hd_ne i)
    rw [h1d, Matrix.one_mul, hU2]
  have hC_eq : (1 + P)⁻¹ * (1 - P) = U * Matrix.diagonal (fun i ↦ (1 - d i) / (1 + d i)) * Uᴴ := by
    rw [hinv_add, h1sub]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hU1, Matrix.one_mul, ← Matrix.mul_assoc (Matrix.diagonal _)
      (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
    simp only [div_eq_mul_inv, mul_comm]
  have hnorm_eq : ppsCayleyNorm P = ‖fun i ↦ (1 - d i) / (1 + d i)‖ := by
    let D : Matrix ι ι ℂ := Matrix.diagonal fun i ↦ (1 - d i) / (1 + d i)
    have hUnorm : ‖U‖ = 1 := CStarRing.norm_of_mem_unitary hUmem
    have hUhnorm : ‖Uᴴ‖ = 1 := by rw [Matrix.l2_opNorm_conjTranspose, hUnorm]
    have hD_le : ‖U * D * Uᴴ‖ ≤ ‖D‖ := by
      calc ‖U * D * Uᴴ‖ ≤ ‖U * D‖ * ‖Uᴴ‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ ‖U‖ * ‖D‖ * ‖Uᴴ‖ := by grw [Matrix.l2_opNorm_mul]
        _ = ‖D‖ := by rw [hUnorm, hUhnorm, one_mul, mul_one]
    have hD_ge : ‖D‖ ≤ ‖U * D * Uᴴ‖ := by
      have hrec : D = Uᴴ * (U * D * Uᴴ) * U := by
        calc D = 1 * D * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
          _ = (Uᴴ * U) * D * (Uᴴ * U) := by rw [hU1]
          _ = Uᴴ * (U * D * Uᴴ) * U := by simp only [Matrix.mul_assoc]
      calc ‖D‖ = ‖Uᴴ * (U * D * Uᴴ) * U‖ := congrArg norm hrec
        _ ≤ ‖Uᴴ * (U * D * Uᴴ)‖ * ‖U‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ ‖Uᴴ‖ * ‖U * D * Uᴴ‖ * ‖U‖ := by grw [Matrix.l2_opNorm_mul]
        _ = ‖U * D * Uᴴ‖ := by rw [hUnorm, hUhnorm, one_mul, mul_one]
    rw [ppsCayleyNorm_def, hC_eq]
    exact (le_antisymm hD_le hD_ge).trans (Matrix.l2_opNorm_diagonal _)
  have hspec : spectrum ℂ P = Set.range d := by
    let u : (Matrix ι ι ℂ)ˣ := hU_unit.unit
    have hu : (u : Matrix ι ι ℂ) = U := rfl
    have hu_inv : (↑u⁻¹ : Matrix ι ι ℂ) = Uᴴ := by
      rw [Matrix.coe_units_inv, hu]
      exact Matrix.inv_eq_right_inv hU2
    rw [hP_eq, ← hu_inv, ← hu, spectrum.units_conjugate]
    ext μ
    simp only [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_diagonal,
      Polynomial.IsRoot.def, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, Set.mem_range]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, (sub_eq_zero.mp hi).symm⟩, fun ⟨i, hi⟩ ↦ ⟨i, by rw [hi, sub_self]⟩⟩
  have hset : {r : ℝ | ∃ μ ∈ spectrum ℂ P, r = ‖(1 - μ) / (1 + μ)‖} =
      Set.range (fun i ↦ ‖(1 - d i) / (1 + d i)‖) := by
    ext r; rw [hspec]; simp only [Set.mem_ofPred_eq, Set.mem_range, exists_exists_eq_and]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩, fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩⟩
  rw [hset, hnorm_eq]
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max (fun i ↦ ‖(1 - d i) / (1 + d i)‖)
  have hnorm_i₀ : ‖fun i ↦ (1 - d i) / (1 + d i)‖ = ‖(1 - d i₀) / (1 + d i₀)‖ :=
    le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr hi₀)
      (norm_le_pi_norm (fun i ↦ (1 - d i) / (1 + d i)) i₀)
  exact ⟨⟨i₀, hnorm_i₀.symm⟩, by rintro _ ⟨i, rfl⟩; exact hnorm_i₀ ▸ hi₀ i⟩

/-- **Lemma `normp`, part 2 (`sSup` form)**: for normal `P` on a nonempty index type with
`IsUnit (1 + P)`, `ppsCayleyNorm P = sSup {r | ∃ μ ∈ spectrum ℂ P, r = ‖(1 - μ) / (1 + μ)‖}`. -/
theorem ppsCayleyNorm_eq_sSup_of_isStarNormal [Nonempty ι] (P : Matrix ι ι ℂ)
    [IsStarNormal P] (hU : IsUnit (1 + P)) :
    ppsCayleyNorm P = sSup {r : ℝ | ∃ μ ∈ spectrum ℂ P, r = ‖(1 - μ) / (1 + μ)‖} :=
  (isGreatest_ppsCayleyNorm_of_isStarNormal P hU).csSup_eq.symm

/-- **Lemma `normp`, part 3**: `P` is accretive (PSD) iff `IsUnit (1 + P)` and
`ppsCayleyNorm P ≤ 1`. -/
theorem isAccretive_iff_isUnit_and_ppsCayleyNorm_le_one (P : Matrix ι ι ℂ) :
    P.IsAccretive ↔ IsUnit (1 + P) ∧ ppsCayleyNorm P ≤ 1 := by
  rw [ppsCayleyNorm_eq_norm_accretiveCayley]
  exact Matrix.isAccretive_iff_isUnit_one_add_and_l2_opNorm_accretiveCayley_le_one

/-- **Lemma `normp`, part 4**: on a nonempty index type, `P` is strictly accretive (PD) iff
`IsUnit (1 + P)` and `ppsCayleyNorm P < 1`. -/
theorem isStrictlyAccretive_iff_isUnit_and_ppsCayleyNorm_lt_one [Nonempty ι]
    (P : Matrix ι ι ℂ) : P.IsStrictlyAccretive ↔ IsUnit (1 + P) ∧ ppsCayleyNorm P < 1 := by
  rw [ppsCayleyNorm_eq_norm_accretiveCayley]
  exact Matrix.isStrictlyAccretive_iff_isUnit_one_add_and_l2_opNorm_accretiveCayley_lt_one

end CayleyNormAndLemmaNormp

section BoundPPSAndSpecializations

variable {ι : Type*} [Fintype ι]

private lemma eigenvectors_nonempty [Nonempty ι] (T : Matrix ι ι ℂ) :
    T.eigenvectors.Nonempty := by
  classical
  have hdeg : T.charpoly.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree (Matrix.charpoly_monic T).ne_zero,
      Matrix.charpoly_natDegree_eq_dim]
    exact Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  obtain ⟨μ, hμ⟩ := (IsAlgClosed.splits T.charpoly).exists_eval_eq_zero hdeg
  obtain ⟨x, hx, hTx⟩ :=
    Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp
      (Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hμ)
  exact ⟨x, Matrix.mem_eigenvectors.mpr ⟨hx, μ, hTx⟩⟩

variable [DecidableEq ι]

/-- Normalized ratio factor
`√((x^* (I + Pᴴ P) x - x^* (P + Pᴴ) x) / (x^* (I + Pᴴ P) x + x^* (P + Pᴴ) x))`. -/
noncomputable def ppsFactorRatio (P : Matrix ι ι ℂ) (x : ι → ℂ) : ℝ :=
  Real.sqrt
    (((star x ⬝ᵥ (1 + Pᴴ * P) *ᵥ x).re - (star x ⬝ᵥ (P + Pᴴ) *ᵥ x).re) /
      ((star x ⬝ᵥ (1 + Pᴴ * P) *ᵥ x).re + (star x ⬝ᵥ (P + Pᴴ) *ᵥ x).re))

/-- Definitional formula for `ppsFactorRatio`. -/
theorem ppsFactorRatio_def (P : Matrix ι ι ℂ) (x : ι → ℂ) :
    ppsFactorRatio P x = Real.sqrt
      (((star x ⬝ᵥ (1 + Pᴴ * P) *ᵥ x).re - (star x ⬝ᵥ (P + Pᴴ) *ᵥ x).re) /
        ((star x ⬝ᵥ (1 + Pᴴ * P) *ᵥ x).re + (star x ⬝ᵥ (P + Pᴴ) *ᵥ x).re)) := by rfl

/-- Exact equality `ppsFactorRatio P x = ‖(1 - P) *ᵥ x‖ / ‖(1 + P) *ᵥ x‖`. -/
theorem ppsFactorRatio_eq_norm_div (P : Matrix ι ι ℂ) (x : ι → ℂ) :
    ppsFactorRatio P x =
      ‖WithLp.toLp 2 ((1 - P) *ᵥ x)‖ / ‖WithLp.toLp 2 ((1 + P) *ᵥ x)‖ := by
  have hsub : (star x ⬝ᵥ (1 + Pᴴ * P) *ᵥ x).re - (star x ⬝ᵥ (P + Pᴴ) *ᵥ x).re =
      ‖WithLp.toLp 2 ((1 - P) *ᵥ x)‖ ^ 2 := by
    rw [norm_sq_toLp_one_sub_mulVec]; conv_rhs => rw [re_dotProduct_sub_matrix]
  have hadd : (star x ⬝ᵥ (1 + Pᴴ * P) *ᵥ x).re + (star x ⬝ᵥ (P + Pᴴ) *ᵥ x).re =
      ‖WithLp.toLp 2 ((1 + P) *ᵥ x)‖ ^ 2 := by
    rw [norm_sq_toLp_one_add_mulVec]; conv_rhs => rw [re_dotProduct_add_matrix]
  rw [ppsFactorRatio_def, hsub, hadd, ← div_pow, Real.sqrt_sq (div_nonneg (norm_nonneg _)
    (norm_nonneg _))]

/-- `ppsFactorRatio P x` is nonnegative. -/
theorem ppsFactorRatio_nonneg (P : Matrix ι ι ℂ) (x : ι → ℂ) : 0 ≤ ppsFactorRatio P x :=
  Real.sqrt_nonneg _

/-- `ppsFactorRatio P 0 = 0`. -/
@[simp, grind =] theorem ppsFactorRatio_zero (P : Matrix ι ι ℂ) : ppsFactorRatio P 0 = 0 := by
  simp [ppsFactorRatio_eq_norm_div]

/-- `ppsFactorRatio P (c • x) = ppsFactorRatio P x` for `c ≠ 0`. -/
theorem ppsFactorRatio_smul (P : Matrix ι ι ℂ) {c : ℂ} (hc : c ≠ 0) (x : ι → ℂ) :
    ppsFactorRatio P (c • x) = ppsFactorRatio P x := by
  have hnorm (M : Matrix ι ι ℂ) :
      ‖WithLp.toLp 2 (M *ᵥ (c • x))‖ = ‖c‖ * ‖WithLp.toLp 2 (M *ᵥ x)‖ := by
    rw [Matrix.mulVec_smul, show WithLp.toLp 2 (c • (M *ᵥ x)) = c • WithLp.toLp 2 (M *ᵥ x) by rfl,
      norm_smul]
  rw [ppsFactorRatio_eq_norm_div, ppsFactorRatio_eq_norm_div, hnorm (1 - P), hnorm (1 + P),
    mul_div_mul_left _ _ (norm_ne_zero_iff.mpr hc)]

/-- For accretive `P`, `ppsFactorRatio P x ≤ 1`. -/
theorem ppsFactorRatio_le_one {P : Matrix ι ι ℂ} (hP : P.IsAccretive) (x : ι → ℂ) :
    ppsFactorRatio P x ≤ 1 := by
  rw [ppsFactorRatio_eq_norm_div]
  refine div_le_one_of_le₀ ?_ (norm_nonneg _)
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_toLp_one_sub_mulVec, norm_sq_toLp_one_add_mulVec]
  conv_lhs => rw [re_dotProduct_sub_matrix]
  conv_rhs => rw [re_dotProduct_add_matrix]
  have hre : 0 ≤ (star x ⬝ᵥ (P + Pᴴ) *ᵥ x).re := by
    rw [re_dotProduct_hermitianPart_eq]
    exact mul_nonneg zero_le_two (Matrix.isAccretive_iff_dotProduct.mp hP x)
  linarith

/-- For accretive `P`, `0 < (star x ⬝ᵥ (P + Pᴴ) *ᵥ x).re` implies `ppsFactorRatio P x < 1`. -/
theorem ppsFactorRatio_lt_one_of_re_pos {P : Matrix ι ι ℂ} {x : ι → ℂ}
    (hx_pos : 0 < (star x ⬝ᵥ (P + Pᴴ) *ᵥ x).re) : ppsFactorRatio P x < 1 := by
  have hgram : 0 ≤ (star x ⬝ᵥ (1 + Pᴴ * P) *ᵥ x).re := by
    have h1 : 0 ≤ (star x ⬝ᵥ x).re := re_dotProduct_self_nonneg x
    have h2 : 0 ≤ (star x ⬝ᵥ (Pᴴ * P) *ᵥ x).re := by
      rw [← Matrix.mulVec_mulVec, dotProduct_conjTranspose_mulVec]
      exact re_dotProduct_self_nonneg (P *ᵥ x)
    rw [re_dotProduct_add_matrix, Matrix.one_mulVec]
    exact add_nonneg h1 h2
  have hsq : ‖WithLp.toLp 2 ((1 + P) *ᵥ x)‖ ^ 2 =
      (star x ⬝ᵥ (1 + Pᴴ * P) *ᵥ x).re + (star x ⬝ᵥ (P + Pᴴ) *ᵥ x).re := by
    rw [norm_sq_toLp_one_add_mulVec]; conv_lhs => rw [re_dotProduct_add_matrix]
  have hden_pos : 0 < ‖WithLp.toLp 2 ((1 + P) *ᵥ x)‖ :=
    lt_of_le_of_ne (norm_nonneg _) fun h0 ↦ by
      have h0' : ‖WithLp.toLp 2 ((1 + P) *ᵥ x)‖ = 0 := h0.symm
      rw [h0', zero_pow two_ne_zero] at hsq; linarith
  have hlt_sq : ‖WithLp.toLp 2 ((1 - P) *ᵥ x)‖ ^ 2 < ‖WithLp.toLp 2 ((1 + P) *ᵥ x)‖ ^ 2 := by
    rw [norm_sq_toLp_one_sub_mulVec, norm_sq_toLp_one_add_mulVec]
    conv_lhs => rw [re_dotProduct_sub_matrix]
    conv_rhs => rw [re_dotProduct_add_matrix]
    linarith
  have hlt : ‖WithLp.toLp 2 ((1 - P) *ᵥ x)‖ < ‖WithLp.toLp 2 ((1 + P) *ᵥ x)‖ :=
    (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hlt_sq
  rw [ppsFactorRatio_eq_norm_div]
  exact (div_lt_one hden_pos).mpr hlt

/-- `ppsFactorRatio P x ≤ ppsCayleyNorm P` whenever `IsUnit (1 + P)`. -/
theorem ppsFactorRatio_le_ppsCayleyNorm {P : Matrix ι ι ℂ} (hU : IsUnit (1 + P)) (x : ι → ℂ) :
    ppsFactorRatio P x ≤ ppsCayleyNorm P := by
  rw [ppsFactorRatio_eq_norm_div]
  exact norm_toLp_one_sub_div_one_add_le_ppsCayleyNorm hU x

/-- First upper-bound function `m₁(x) := f(P̃₁) * ppsFactorRatio P̃₂ x`. -/
noncomputable def ppsM1 (Sigma P₁ P₂ : Matrix ι ι ℂ) (x : ι → ℂ) : ℝ :=
  ppsCayleyNorm (tildeMat Sigma P₁) * ppsFactorRatio (tildeMat Sigma P₂) x

/-- Second upper-bound function `m₂(y) := f(P̃₂) * ppsFactorRatio P̃₁ y`. -/
noncomputable def ppsM2 (Sigma P₁ P₂ : Matrix ι ι ℂ) (y : ι → ℂ) : ℝ :=
  ppsCayleyNorm (tildeMat Sigma P₂) * ppsFactorRatio (tildeMat Sigma P₁) y

/-- Definitional formula for `ppsM1`. -/
theorem ppsM1_def (Sigma P₁ P₂ : Matrix ι ι ℂ) (x : ι → ℂ) :
    ppsM1 Sigma P₁ P₂ x =
      ppsCayleyNorm (tildeMat Sigma P₁) * ppsFactorRatio (tildeMat Sigma P₂) x := by rfl

/-- Definitional formula for `ppsM2`. -/
theorem ppsM2_def (Sigma P₁ P₂ : Matrix ι ι ℂ) (y : ι → ℂ) :
    ppsM2 Sigma P₁ P₂ y =
      ppsCayleyNorm (tildeMat Sigma P₂) * ppsFactorRatio (tildeMat Sigma P₁) y := by rfl

/-- Symmetry `ppsM2 Sigma P₁ P₂ y = ppsM1 Sigma P₂ P₁ y`. -/
theorem ppsM2_eq_ppsM1_swap (Sigma P₁ P₂ : Matrix ι ι ℂ) (y : ι → ℂ) :
    ppsM2 Sigma P₁ P₂ y = ppsM1 Sigma P₂ P₁ y := by rfl

/-- `0 ≤ ppsM1 Sigma P₁ P₂ x`. -/
theorem ppsM1_nonneg (Sigma P₁ P₂ : Matrix ι ι ℂ) (x : ι → ℂ) : 0 ≤ ppsM1 Sigma P₁ P₂ x :=
  mul_nonneg (ppsCayleyNorm_nonneg _) (ppsFactorRatio_nonneg _ _)

/-- `0 ≤ ppsM2 Sigma P₁ P₂ y`. -/
theorem ppsM2_nonneg (Sigma P₁ P₂ : Matrix ι ι ℂ) (y : ι → ℂ) : 0 ≤ ppsM2 Sigma P₁ P₂ y :=
  mul_nonneg (ppsCayleyNorm_nonneg _) (ppsFactorRatio_nonneg _ _)

/-- `ppsM1` vanishes at `0`. -/
@[simp, grind =] theorem ppsM1_zero (Sigma P₁ P₂ : Matrix ι ι ℂ) : ppsM1 Sigma P₁ P₂ 0 = 0 := by
  simp [ppsM1_def]

/-- `ppsM2` vanishes at `0`. -/
@[simp, grind =] theorem ppsM2_zero (Sigma P₁ P₂ : Matrix ι ι ℂ) : ppsM2 Sigma P₁ P₂ 0 = 0 := by
  simp [ppsM2_def]

/-- Scaling invariance `ppsM1 Sigma P₁ P₂ (c • x) = ppsM1 Sigma P₁ P₂ x` for `c ≠ 0`. -/
theorem ppsM1_smul (Sigma P₁ P₂ : Matrix ι ι ℂ) {c : ℂ} (hc : c ≠ 0) (x : ι → ℂ) :
    ppsM1 Sigma P₁ P₂ (c • x) = ppsM1 Sigma P₁ P₂ x := by
  simp [ppsM1_def, ppsFactorRatio_smul _ hc]

/-- Scaling invariance `ppsM2 Sigma P₁ P₂ (c • y) = ppsM2 Sigma P₁ P₂ y` for `c ≠ 0`. -/
theorem ppsM2_smul (Sigma P₁ P₂ : Matrix ι ι ℂ) {c : ℂ} (hc : c ≠ 0) (y : ι → ℂ) :
    ppsM2 Sigma P₁ P₂ (c • y) = ppsM2 Sigma P₁ P₂ y := by
  simp [ppsM2_def, ppsFactorRatio_smul _ hc]

/-- For HPD `Sigma` and accretive `P₁, P₂`, `ppsM1 Sigma P₁ P₂ x ≤ 1`. -/
theorem ppsM1_le_one {Sigma P₁ P₂ : Matrix ι ι ℂ} (hSigma : Sigma.PosDef)
    (hP₁ : P₁.IsAccretive) (hP₂ : P₂.IsAccretive) (x : ι → ℂ) :
    ppsM1 Sigma P₁ P₂ x ≤ 1 := by
  have h1 : ppsCayleyNorm (tildeMat Sigma P₁) ≤ 1 :=
    ((isAccretive_iff_isUnit_and_ppsCayleyNorm_le_one (tildeMat Sigma P₁)).mp
      ((isAccretive_tildeMat_iff hSigma P₁).mpr hP₁)).2
  have h2 : ppsFactorRatio (tildeMat Sigma P₂) x ≤ 1 :=
    ppsFactorRatio_le_one ((isAccretive_tildeMat_iff hSigma P₂).mpr hP₂) x
  exact (mul_le_of_le_one_left (ppsFactorRatio_nonneg _ _) h1).trans h2

/-- For HPD `Sigma` and accretive `P₁, P₂`, `ppsM2 Sigma P₁ P₂ y ≤ 1`. -/
theorem ppsM2_le_one {Sigma P₁ P₂ : Matrix ι ι ℂ} (hSigma : Sigma.PosDef)
    (hP₁ : P₁.IsAccretive) (hP₂ : P₂.IsAccretive) (y : ι → ℂ) :
    ppsM2 Sigma P₁ P₂ y ≤ 1 :=
  ppsM1_le_one hSigma hP₂ hP₁ y

/-- Bound `ppsM1 Sigma P₁ P₂ x ≤ ppsCayleyNorm P̃₁ * ppsCayleyNorm P̃₂`. -/
theorem ppsM1_le_mul_ppsCayleyNorm {Sigma P₁ P₂ : Matrix ι ι ℂ} (hSigma : Sigma.PosDef)
    (hP₂ : P₂.IsAccretive) (x : ι → ℂ) :
    ppsM1 Sigma P₁ P₂ x ≤
      ppsCayleyNorm (tildeMat Sigma P₁) * ppsCayleyNorm (tildeMat Sigma P₂) := by
  rw [ppsM1_def]
  exact mul_le_mul_of_nonneg_left
    (ppsFactorRatio_le_ppsCayleyNorm (isUnit_one_add_tildeMat hSigma hP₂) x)
    (ppsCayleyNorm_nonneg _)

/-- Bound `ppsM2 Sigma P₁ P₂ y ≤ ppsCayleyNorm P̃₁ * ppsCayleyNorm P̃₂`. -/
theorem ppsM2_le_mul_ppsCayleyNorm {Sigma P₁ P₂ : Matrix ι ι ℂ} (hSigma : Sigma.PosDef)
    (hP₁ : P₁.IsAccretive) (y : ι → ℂ) :
    ppsM2 Sigma P₁ P₂ y ≤
      ppsCayleyNorm (tildeMat Sigma P₁) * ppsCayleyNorm (tildeMat Sigma P₂) := by
  rw [ppsM2_def, mul_comm]
  exact mul_le_mul_of_nonneg_right
    (ppsFactorRatio_le_ppsCayleyNorm (isUnit_one_add_tildeMat hSigma hP₁) y)
    (ppsCayleyNorm_nonneg _)

/-- Strict contraction Eq. (16): when one of `P₁, P₂` is PD and both are PSD on a nonempty
index type, `ppsCayleyNorm P̃₁ * ppsCayleyNorm P̃₂ < 1` and `ppsM1, ppsM2 < 1`. -/
theorem ppsCayleyNorm_mul_lt_one [Nonempty ι] {Sigma P₁ P₂ : Matrix ι ι ℂ} (hSigma : Sigma.PosDef)
    (hP₁ : P₁.IsAccretive) (hP₂ : P₂.IsAccretive)
    (hpd : P₁.IsStrictlyAccretive ∨ P₂.IsStrictlyAccretive) :
    ppsCayleyNorm (tildeMat Sigma P₁) * ppsCayleyNorm (tildeMat Sigma P₂) < 1 := by
  have hle₁ := ((isAccretive_iff_isUnit_and_ppsCayleyNorm_le_one _).mp
    ((isAccretive_tildeMat_iff hSigma P₁).mpr hP₁)).2
  have hle₂ := ((isAccretive_iff_isUnit_and_ppsCayleyNorm_le_one _).mp
    ((isAccretive_tildeMat_iff hSigma P₂).mpr hP₂)).2
  rcases hpd with hpd₁ | hpd₂
  · have hlt₁ := ((isStrictlyAccretive_iff_isUnit_and_ppsCayleyNorm_lt_one _).mp
      ((isStrictlyAccretive_tildeMat_iff hSigma P₁).mpr hpd₁)).2
    exact (mul_le_of_le_one_right (ppsCayleyNorm_nonneg _) hle₂).trans_lt hlt₁
  · have hlt₂ := ((isStrictlyAccretive_iff_isUnit_and_ppsCayleyNorm_lt_one _).mp
      ((isStrictlyAccretive_tildeMat_iff hSigma P₂).mpr hpd₂)).2
    exact (mul_le_of_le_one_left (ppsCayleyNorm_nonneg _) hle₁).trans_lt hlt₂

/-- Strict bound `ppsM1 Sigma P₁ P₂ x < 1` when `P₁` or `P₂` is strictly accretive. -/
theorem ppsM1_lt_one_of_isStrictlyAccretive [Nonempty ι] {Sigma P₁ P₂ : Matrix ι ι ℂ}
    (hSigma : Sigma.PosDef) (hP₁ : P₁.IsAccretive) (hP₂ : P₂.IsAccretive)
    (hpd : P₁.IsStrictlyAccretive ∨ P₂.IsStrictlyAccretive) (x : ι → ℂ) :
    ppsM1 Sigma P₁ P₂ x < 1 :=
  (ppsM1_le_mul_ppsCayleyNorm hSigma hP₂ x).trans_lt (ppsCayleyNorm_mul_lt_one hSigma hP₁ hP₂ hpd)

/-- Strict bound `ppsM2 Sigma P₁ P₂ y < 1` when `P₁` or `P₂` is strictly accretive. -/
theorem ppsM2_lt_one_of_isStrictlyAccretive [Nonempty ι] {Sigma P₁ P₂ : Matrix ι ι ℂ}
    (hSigma : Sigma.PosDef) (hP₁ : P₁.IsAccretive) (hP₂ : P₂.IsAccretive)
    (hpd : P₁.IsStrictlyAccretive ∨ P₂.IsStrictlyAccretive) (y : ι → ℂ) :
    ppsM2 Sigma P₁ P₂ y < 1 :=
  (ppsM2_le_mul_ppsCayleyNorm hSigma hP₁ y).trans_lt (ppsCayleyNorm_mul_lt_one hSigma hP₁ hP₂ hpd)

/-- Upper bound `‖μ‖ ≤ ppsM1 Sigma P₁ P₂ x` on an eigenpair `(μ, x)` of
`tildePlus⁻¹ * tildeMinus`. -/
theorem norm_eigenvalue_le_ppsM1_of_eigenvector {Sigma P₁ P₂ : Matrix ι ι ℂ}
    (hSigma : Sigma.PosDef) (hP₁ : P₁.IsAccretive) (hP₂ : P₂.IsAccretive)
    {x : ι → ℂ} {μ : ℂ} (hx : x ≠ 0)
    (hTx : ((tildePlus Sigma P₁ P₂)⁻¹ * tildeMinus Sigma P₁ P₂) *ᵥ x = μ • x) :
    ‖μ‖ ≤ ppsM1 Sigma P₁ P₂ x := by
  let P₁t := tildeMat Sigma P₁
  let P₂t := tildeMat Sigma P₂
  have hU₁ : IsUnit (1 + P₁t) := isUnit_one_add_tildeMat hSigma hP₁
  have hU₂ : IsUnit (1 + P₂t) := isUnit_one_add_tildeMat hSigma hP₂
  have hdet₁ : IsUnit (1 + P₁t).det := (1 + P₁t).isUnit_iff_isUnit_det.mp hU₁
  have hdet_plus : IsUnit (tildePlus Sigma P₁ P₂).det :=
    (tildePlus Sigma P₁ P₂).isUnit_iff_isUnit_det.mp (isUnit_tildePlus hSigma hP₁ hP₂)
  have heq_mul : tildeMinus Sigma P₁ P₂ *ᵥ x = μ • (tildePlus Sigma P₁ P₂ *ᵥ x) := by
    have h := congrArg (tildePlus Sigma P₁ P₂ *ᵥ ·) hTx
    rwa [Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv (tildePlus Sigma P₁ P₂) hdet_plus, Matrix.one_mul,
      Matrix.mulVec_smul] at h
  have heq_step : (1 + P₁t)⁻¹ *ᵥ ((1 - P₁t) *ᵥ ((1 - P₂t) *ᵥ x)) =
      μ • ((1 + P₂t) *ᵥ x) := by
    have h := congrArg ((1 + P₁t)⁻¹ *ᵥ ·) heq_mul
    rw [tildeMinus_def, tildePlus_def, Matrix.mulVec_smul] at h
    change (1 + P₁t)⁻¹ *ᵥ (((1 - P₁t) * (1 - P₂t)) *ᵥ x) =
      μ • ((1 + P₁t)⁻¹ *ᵥ (((1 + P₁t) * (1 + P₂t)) *ᵥ x)) at h
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc (1 + P₁t)⁻¹ (1 + P₁t),
      Matrix.nonsing_inv_mul (1 + P₁t) hdet₁, Matrix.one_mul] at h
    simpa only [← Matrix.mulVec_mulVec] using h
  have hnorm_rhs : ‖WithLp.toLp 2 (μ • ((1 + P₂t) *ᵥ x))‖ =
      ‖μ‖ * ‖WithLp.toLp 2 ((1 + P₂t) *ᵥ x)‖ := by
    rw [show WithLp.toLp 2 (μ • ((1 + P₂t) *ᵥ x)) = μ • WithLp.toLp 2 ((1 + P₂t) *ᵥ x) by rfl,
      norm_smul]
  have hnorm_lhs : ‖WithLp.toLp 2 ((1 + P₁t)⁻¹ *ᵥ ((1 - P₁t) *ᵥ ((1 - P₂t) *ᵥ x)))‖ ≤
      ppsCayleyNorm P₁t * ‖WithLp.toLp 2 ((1 - P₂t) *ᵥ x)‖ := by
    rw [Matrix.mulVec_mulVec, ppsCayleyNorm_def]
    exact norm_toLp_mulVec_le ((1 + P₁t)⁻¹ * (1 - P₁t)) ((1 - P₂t) *ᵥ x)
  have hmul_le : ‖μ‖ * ‖WithLp.toLp 2 ((1 + P₂t) *ᵥ x)‖ ≤
      ppsCayleyNorm P₁t * ‖WithLp.toLp 2 ((1 - P₂t) *ᵥ x)‖ := by
    rwa [heq_step, hnorm_rhs] at hnorm_lhs
  have hden_ne : (1 + P₂t) *ᵥ x ≠ 0 := fun h0 ↦
    hx (Matrix.mulVec_injective_of_isUnit hU₂ (h0.trans (Matrix.mulVec_zero _).symm))
  have hden_pos : 0 < ‖WithLp.toLp 2 ((1 + P₂t) *ᵥ x)‖ :=
    norm_pos_iff.mpr fun h0 ↦ hden_ne ((norm_toLp_eq_zero_iff _).mp (by simp [h0]))
  rw [ppsM1_def, ppsFactorRatio_eq_norm_div, mul_div_assoc']
  exact (le_div_iff₀ hden_pos).mpr hmul_le

private lemma norm_eigenvalue_le_ppsM2_of_eigenvector {Sigma P₁ P₂ : Matrix ι ι ℂ}
    (hSigma : Sigma.PosDef) (hP₁ : P₁.IsAccretive)
    {x : ι → ℂ} {μ : ℂ} (hx : x ≠ 0)
    (hTx : ((tildePlus Sigma P₁ P₂)⁻¹ * tildeMinus Sigma P₁ P₂) *ᵥ x = μ • x) :
    ‖μ‖ ≤ ppsM2 Sigma P₁ P₂ ((1 + tildeMat Sigma P₁)⁻¹ *ᵥ ((1 - tildeMat Sigma P₂) *ᵥ x)) := by
  let P₁t := tildeMat Sigma P₁
  let P₂t := tildeMat Sigma P₂
  let y : ι → ℂ := (1 + P₁t)⁻¹ *ᵥ ((1 - P₂t) *ᵥ x)
  by_cases hsub : (1 - P₂t) *ᵥ x = 0
  · have hμ0 : μ = 0 := by
      have hminus : tildeMinus Sigma P₁ P₂ *ᵥ x = 0 := by
        rw [tildeMinus_def, ← Matrix.mulVec_mulVec]
        change (1 - P₁t) *ᵥ ((1 - P₂t) *ᵥ x) = 0
        rw [hsub, Matrix.mulVec_zero]
      have hsmul : μ • x = 0 := by
        rw [← hTx, ← Matrix.mulVec_mulVec, hminus, Matrix.mulVec_zero]
      exact (smul_eq_zero.mp hsmul).resolve_right hx
    rw [hμ0, norm_zero]
    exact ppsM2_nonneg _ _ _ _
  · have hU₁ : IsUnit (1 + P₁t) := isUnit_one_add_tildeMat hSigma hP₁
    have hdet₁ : IsUnit (1 + P₁t).det := (1 + P₁t).isUnit_iff_isUnit_det.mp hU₁
    have hy_add : (1 + P₁t) *ᵥ y = (1 - P₂t) *ᵥ x := by
      dsimp only [y]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv (1 + P₁t) hdet₁, Matrix.one_mulVec]
    have hstep1 : (1 + P₂t)⁻¹ *ᵥ ((1 + P₁t)⁻¹ *ᵥ ((1 - P₁t) *ᵥ ((1 - P₂t) *ᵥ x))) = μ • x := by
      rw [inv_tildePlus_eq, tildeMinus_def] at hTx
      change ((1 + P₂t)⁻¹ * (1 + P₁t)⁻¹ * ((1 - P₁t) * (1 - P₂t))) *ᵥ x = μ • x at hTx
      simpa only [← Matrix.mulVec_mulVec] using hTx
    have hstep2 : (1 - P₂t) *ᵥ ((1 + P₂t)⁻¹ *ᵥ ((1 - P₁t) *ᵥ y)) = μ • ((1 + P₁t) *ᵥ y) := by
      have h := congrArg ((1 - P₂t) *ᵥ ·) hstep1
      rw [Matrix.mulVec_smul, ← hy_add] at h
      have hcomm : (1 + P₁t)⁻¹ *ᵥ ((1 - P₁t) *ᵥ ((1 + P₁t) *ᵥ y)) = (1 - P₁t) *ᵥ y := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.one_sub_mul_inv_one_add P₁t,
          Matrix.mul_assoc, Matrix.nonsing_inv_mul (1 + P₁t) hdet₁, Matrix.mul_one]
      have h' : (1 - P₂t) *ᵥ ((1 + P₂t)⁻¹ *ᵥ
          ((1 + P₁t)⁻¹ *ᵥ ((1 - P₁t) *ᵥ ((1 + P₁t) *ᵥ y)))) = μ • ((1 + P₁t) *ᵥ y) := h
      rwa [hcomm] at h'
    have hnorm_rhs : ‖WithLp.toLp 2 (μ • ((1 + P₁t) *ᵥ y))‖ =
        ‖μ‖ * ‖WithLp.toLp 2 ((1 + P₁t) *ᵥ y)‖ := by
      rw [show WithLp.toLp 2 (μ • ((1 + P₁t) *ᵥ y)) = μ • WithLp.toLp 2 ((1 + P₁t) *ᵥ y) by rfl,
        norm_smul]
    have hnorm_lhs : ‖WithLp.toLp 2 ((1 - P₂t) *ᵥ ((1 + P₂t)⁻¹ *ᵥ ((1 - P₁t) *ᵥ y)))‖ ≤
        ppsCayleyNorm P₂t * ‖WithLp.toLp 2 ((1 - P₁t) *ᵥ y)‖ := by
      rw [Matrix.mulVec_mulVec, ppsCayleyNorm_def, ← Matrix.one_sub_mul_inv_one_add]
      exact norm_toLp_mulVec_le ((1 - P₂t) * (1 + P₂t)⁻¹) ((1 - P₁t) *ᵥ y)
    have hmul_le : ‖μ‖ * ‖WithLp.toLp 2 ((1 + P₁t) *ᵥ y)‖ ≤
        ppsCayleyNorm P₂t * ‖WithLp.toLp 2 ((1 - P₁t) *ᵥ y)‖ := by
      rwa [hstep2, hnorm_rhs] at hnorm_lhs
    have hden_ne : (1 + P₁t) *ᵥ y ≠ 0 := by rw [hy_add]; exact hsub
    have hden_pos : 0 < ‖WithLp.toLp 2 ((1 + P₁t) *ᵥ y)‖ :=
      norm_pos_iff.mpr fun h0 ↦ hden_ne ((norm_toLp_eq_zero_iff _).mp (by simp [h0]))
    rw [ppsM2_def, ppsFactorRatio_eq_norm_div, mul_div_assoc']
    exact (le_div_iff₀ hden_pos).mpr hmul_le

/-- **Theorem `boundPPS` (eigenvalue bound, Eq. (12))**: for every eigenvalue
`μ ∈ spectrum ℂ (ppsIterMatrix Sigma P₁ P₂)`, there exists a nonzero eigenvector
`x ∈ ((tildePlus Sigma P₁ P₂)⁻¹ * tildeMinus Sigma P₁ P₂).eigenvectors` for `μ` such that
`‖μ‖ ≤ min (ppsM1 Sigma P₁ P₂ x) (ppsM2 Sigma P₁ P₂ ((1 + P̃₁)⁻¹ *ᵥ ((1 - P̃₂) *ᵥ x)))`. -/
theorem boundPPS_eigenvalue {A P₁ P₂ Sigma : Matrix ι ι ℂ} (h : IsPPSplitting A P₁ P₂)
    (hSigma : Sigma.PosDef) {μ : ℂ} (hμ : μ ∈ spectrum ℂ (ppsIterMatrix Sigma P₁ P₂)) :
    ∃ x ∈ ((tildePlus Sigma P₁ P₂)⁻¹ * tildeMinus Sigma P₁ P₂).eigenvectors,
      ((tildePlus Sigma P₁ P₂)⁻¹ * tildeMinus Sigma P₁ P₂) *ᵥ x = μ • x ∧
      ‖μ‖ ≤ min (ppsM1 Sigma P₁ P₂ x)
        (ppsM2 Sigma P₁ P₂ ((1 + tildeMat Sigma P₁)⁻¹ *ᵥ ((1 - tildeMat Sigma P₂) *ᵥ x))) := by
  rw [spectrum_ppsIterMatrix_eq_spectrum_tilde hSigma h.isAccretive_left h.isAccretive_right,
    Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at hμ
  obtain ⟨x, hx, hTx⟩ := hμ
  refine ⟨x, Matrix.mem_eigenvectors.mpr ⟨hx, μ, hTx⟩, hTx, le_min ?_ ?_⟩
  · exact norm_eigenvalue_le_ppsM1_of_eigenvector hSigma h.isAccretive_left h.isAccretive_right
      hx hTx
  · exact norm_eigenvalue_le_ppsM2_of_eigenvector hSigma h.isAccretive_left hx hTx

/-- **Theorem `boundPPS` (spectral-radius bound, Eq. (14))**: on a nonempty index type,
`spectralRadius ℂ (ppsIterMatrix Sigma P₁ P₂)` is bounded above by the supremum of
`min (m₁ x) (m₂ y)` over `T.eigenvectors` and is at most `1`. -/
theorem boundPPS_spectralRadius [Nonempty ι] {A P₁ P₂ Sigma : Matrix ι ι ℂ}
    (h : IsPPSplitting A P₁ P₂) (hSigma : Sigma.PosDef) :
    let T := (tildePlus Sigma P₁ P₂)⁻¹ * tildeMinus Sigma P₁ P₂
    let S : Set ℝ := {r | ∃ x ∈ T.eigenvectors, r = min (ppsM1 Sigma P₁ P₂ x)
      (ppsM2 Sigma P₁ P₂ ((1 + tildeMat Sigma P₁)⁻¹ *ᵥ ((1 - tildeMat Sigma P₂) *ᵥ x)))}
    spectralRadius ℂ (ppsIterMatrix Sigma P₁ P₂) ≤ ENNReal.ofReal (sSup S) ∧ sSup S ≤ 1 := by
  intro T S
  obtain ⟨x₀, hx₀⟩ := eigenvectors_nonempty T
  have hne : S.Nonempty := ⟨_, x₀, hx₀, rfl⟩
  have hle1 : ∀ r ∈ S, r ≤ 1 := by
    rintro r ⟨x, _, rfl⟩
    exact (min_le_left _ _).trans (ppsM1_le_one hSigma h.isAccretive_left h.isAccretive_right x)
  have hS_bdd : BddAbove S := ⟨1, hle1⟩
  have hS_sup_le : sSup S ≤ 1 := csSup_le hne hle1
  refine ⟨?_, hS_sup_le⟩
  rw [spectralRadius_eq_of_unital, iSup₂_le_iff]
  intro μ hμ
  obtain ⟨x, hx, -, hle⟩ := boundPPS_eigenvalue h hSigma hμ
  have hmem : min (ppsM1 Sigma P₁ P₂ x)
      (ppsM2 Sigma P₁ P₂ ((1 + tildeMat Sigma P₁)⁻¹ *ᵥ ((1 - tildeMat Sigma P₂) *ᵥ x))) ∈ S :=
    ⟨x, hx, rfl⟩
  have hle_sup : ‖μ‖ ≤ sSup S := hle.trans (le_csSup hS_bdd hmem)
  calc (‖μ‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖μ‖ := (ENNReal.ofReal_eq_coe_nnreal (norm_nonneg μ)).symm
    _ ≤ ENNReal.ofReal (sSup S) := ENNReal.ofReal_le_ofReal hle_sup

/-- `toReal` form of Theorem `boundPPS`. -/
theorem toReal_spectralRadius_le_boundPPS [Nonempty ι] {A P₁ P₂ Sigma : Matrix ι ι ℂ}
    (h : IsPPSplitting A P₁ P₂) (hSigma : Sigma.PosDef) :
    let T := (tildePlus Sigma P₁ P₂)⁻¹ * tildeMinus Sigma P₁ P₂
    (spectralRadius ℂ (ppsIterMatrix Sigma P₁ P₂)).toReal ≤
      sSup {r | ∃ x ∈ T.eigenvectors, r = min (ppsM1 Sigma P₁ P₂ x)
        (ppsM2 Sigma P₁ P₂ ((1 + tildeMat Sigma P₁)⁻¹ *ᵥ ((1 - tildeMat Sigma P₂) *ᵥ x)))} := by
  intro T
  have ⟨hspec, _⟩ := boundPPS_spectralRadius h hSigma
  obtain ⟨x₀, hx₀⟩ := eigenvectors_nonempty T
  let S : Set ℝ := {r | ∃ x ∈ T.eigenvectors, r = min (ppsM1 Sigma P₁ P₂ x)
    (ppsM2 Sigma P₁ P₂ ((1 + tildeMat Sigma P₁)⁻¹ *ᵥ ((1 - tildeMat Sigma P₂) *ᵥ x)))}
  have hbdd : BddAbove S := ⟨1, by
    rintro r ⟨x, _, rfl⟩
    exact (min_le_left _ _).trans (ppsM1_le_one hSigma h.isAccretive_left h.isAccretive_right x)⟩
  have hnonneg : 0 ≤ sSup S :=
    le_csSup_of_le hbdd ⟨x₀, hx₀, rfl⟩
      (le_min (ppsM1_nonneg _ _ _ _) (ppsM2_nonneg _ _ _ _))
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hspec).trans (ENNReal.toReal_ofReal hnonneg).le

/-- When `P₁` is PD (strictly accretive) and `P₂` is PSD (accretive), `ρ(Γ_PPS) < 1`. -/
theorem spectralRadius_lt_one_of_isStrictlyAccretive_left {A P₁ P₂ Sigma : Matrix ι ι ℂ}
    (h : IsPPSplitting A P₁ P₂) (hSigma : Sigma.PosDef) (hP₁ : P₁.IsStrictlyAccretive) :
    spectralRadius ℂ (ppsIterMatrix Sigma P₁ P₂) < 1 := by
  rw [Matrix.spectralRadius_lt_one_iff_forall_eigenvalue_norm_lt_one]
  intro μ v hv hTv
  have hμ : μ ∈ spectrum ℂ (ppsIterMatrix Sigma P₁ P₂) :=
    Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv, hTv⟩
  obtain ⟨x, -, -, hle⟩ := boundPPS_eigenvalue h hSigma hμ
  have : Nonempty ι := Nonempty.intro (Function.ne_iff.mp hv).choose
  exact hle.trans_lt ((min_le_left _ _).trans_lt (ppsM1_lt_one_of_isStrictlyAccretive
    hSigma h.isAccretive_left h.isAccretive_right (Or.inl hP₁) x))

/-- When `P₂` is PD (strictly accretive) and `P₁` is PSD (accretive), `ρ(Γ_PPS) < 1`. -/
theorem spectralRadius_lt_one_of_isStrictlyAccretive_right {A P₁ P₂ Sigma : Matrix ι ι ℂ}
    (h : IsPPSplitting A P₁ P₂) (hSigma : Sigma.PosDef) (hP₂ : P₂.IsStrictlyAccretive) :
    spectralRadius ℂ (ppsIterMatrix Sigma P₁ P₂) < 1 := by
  rw [Matrix.spectralRadius_lt_one_iff_forall_eigenvalue_norm_lt_one]
  intro μ v hv hTv
  have hμ : μ ∈ spectrum ℂ (ppsIterMatrix Sigma P₁ P₂) :=
    Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv, hTv⟩
  obtain ⟨x, -, -, hle⟩ := boundPPS_eigenvalue h hSigma hμ
  have : Nonempty ι := Nonempty.intro (Function.ne_iff.mp hv).choose
  exact hle.trans_lt ((min_le_left _ _).trans_lt (ppsM1_lt_one_of_isStrictlyAccretive
    hSigma h.isAccretive_left h.isAccretive_right (Or.inr hP₂) x))

/-- When `P₂` is skew-Hermitian (in particular `P₂ = 0`), for every eigenpair `(μ, x)` of
`tildePlus⁻¹ * tildeMinus` with `y := (1 + P̃₁)⁻¹ *ᵥ ((1 - P̃₂) *ᵥ x)`, we have
`‖μ‖ = m₂(y) = ppsFactorRatio (tildeMat Sigma P₁) y = min (m₁(x)) (m₂(y))`. -/
theorem norm_eigenvalue_eq_ppsM2_of_skewHermitian_right [Nonempty ι]
    {Sigma P₁ P₂ : Matrix ι ι ℂ} (hSigma : Sigma.PosDef) (hP₁ : P₁.IsAccretive)
    (hP₂ : P₂ᴴ = -P₂) {x : ι → ℂ} {μ : ℂ} (hx : x ≠ 0)
    (hTx : ((tildePlus Sigma P₁ P₂)⁻¹ * tildeMinus Sigma P₁ P₂) *ᵥ x = μ • x) :
    let y := (1 + tildeMat Sigma P₁)⁻¹ *ᵥ ((1 - tildeMat Sigma P₂) *ᵥ x)
    ‖μ‖ = ppsM2 Sigma P₁ P₂ y ∧
      ppsM2 Sigma P₁ P₂ y = ppsFactorRatio (tildeMat Sigma P₁) y ∧
      min (ppsM1 Sigma P₁ P₂ x) (ppsM2 Sigma P₁ P₂ y) = ppsM2 Sigma P₁ P₂ y := by
  let P₁t := tildeMat Sigma P₁
  let P₂t := tildeMat Sigma P₂
  let y := (1 + P₁t)⁻¹ *ᵥ ((1 - P₂t) *ᵥ x)
  change ‖μ‖ = ppsM2 Sigma P₁ P₂ y ∧
    ppsM2 Sigma P₁ P₂ y = ppsFactorRatio P₁t y ∧
    min (ppsM1 Sigma P₁ P₂ x) (ppsM2 Sigma P₁ P₂ y) = ppsM2 Sigma P₁ P₂ y
  have hP₂t : P₂tᴴ = -P₂t := (skewHermitian_tildeMat_iff hSigma P₂).mpr hP₂
  have hP₂_acc : P₂.IsAccretive := isAccretive_of_skewHermitian hP₂
  have hf₂ : ppsCayleyNorm P₂t = 1 := ppsCayleyNorm_of_skewHermitian hP₂t
  have hm2_eq : ppsM2 Sigma P₁ P₂ y = ppsFactorRatio P₁t y := by
    rw [ppsM2_def, hf₂, one_mul]
  have hU₁ : IsUnit (1 + P₁t) := isUnit_one_add_tildeMat hSigma hP₁
  have hdet₁ : IsUnit (1 + P₁t).det := (1 + P₁t).isUnit_iff_isUnit_det.mp hU₁
  have hU_sub2 : IsUnit (1 - P₂t) := by
    have hneg : (-P₂t)ᴴ = -(-P₂t) := by rw [Matrix.conjTranspose_neg, hP₂t]
    simpa [sub_eq_add_neg] using (isAccretive_of_skewHermitian hneg).isUnit_one_add
  have hsub2_ne : (1 - P₂t) *ᵥ x ≠ 0 := fun h0 ↦
    hx (Matrix.mulVec_injective_of_isUnit hU_sub2 (h0.trans (Matrix.mulVec_zero _).symm))
  have hy_add : (1 + P₁t) *ᵥ y = (1 - P₂t) *ᵥ x := by
    dsimp only [y]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv (1 + P₁t) hdet₁, Matrix.one_mulVec]
  have hstep1 : (1 + P₂t)⁻¹ *ᵥ ((1 + P₁t)⁻¹ *ᵥ ((1 - P₁t) *ᵥ ((1 - P₂t) *ᵥ x))) = μ • x := by
    rw [inv_tildePlus_eq, tildeMinus_def] at hTx
    change ((1 + P₂t)⁻¹ * (1 + P₁t)⁻¹ * ((1 - P₁t) * (1 - P₂t))) *ᵥ x = μ • x at hTx
    simpa only [← Matrix.mulVec_mulVec] using hTx
  have heq_step : (1 - P₂t) *ᵥ ((1 + P₂t)⁻¹ *ᵥ ((1 - P₁t) *ᵥ y)) = μ • ((1 + P₁t) *ᵥ y) := by
    have h := congrArg ((1 - P₂t) *ᵥ ·) hstep1
    rw [Matrix.mulVec_smul, ← hy_add] at h
    have hcomm : (1 + P₁t)⁻¹ *ᵥ ((1 - P₁t) *ᵥ ((1 + P₁t) *ᵥ y)) = (1 - P₁t) *ᵥ y := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.one_sub_mul_inv_one_add P₁t,
        Matrix.mul_assoc, Matrix.nonsing_inv_mul (1 + P₁t) hdet₁, Matrix.mul_one]
    have h' : (1 - P₂t) *ᵥ ((1 + P₂t)⁻¹ *ᵥ
        ((1 + P₁t)⁻¹ *ᵥ ((1 - P₁t) *ᵥ ((1 + P₁t) *ᵥ y)))) = μ • ((1 + P₁t) *ᵥ y) := h
    rwa [hcomm] at h'
  have hUmem : P₂t.accretiveCayley ∈ Matrix.unitaryGroup ι ℂ :=
    accretiveCayley_mem_unitaryGroup_of_skewHermitian hP₂t
  have hnorm_lhs : ‖WithLp.toLp 2 ((1 - P₂t) *ᵥ ((1 + P₂t)⁻¹ *ᵥ ((1 - P₁t) *ᵥ y)))‖ =
      ‖WithLp.toLp 2 ((1 - P₁t) *ᵥ y)‖ := by
    rw [Matrix.mulVec_mulVec, ← Matrix.accretiveCayley_def]
    exact norm_toLp_mulVec_eq_of_mem_unitary hUmem ((1 - P₁t) *ᵥ y)
  have hnorm_rhs : ‖WithLp.toLp 2 (μ • ((1 + P₁t) *ᵥ y))‖ =
      ‖μ‖ * ‖WithLp.toLp 2 ((1 + P₁t) *ᵥ y)‖ := by
    rw [show WithLp.toLp 2 (μ • ((1 + P₁t) *ᵥ y)) = μ • WithLp.toLp 2 ((1 + P₁t) *ᵥ y) by rfl,
      norm_smul]
  have hden_ne : (1 + P₁t) *ᵥ y ≠ 0 := by rw [hy_add]; exact hsub2_ne
  have hden_pos : 0 < ‖WithLp.toLp 2 ((1 + P₁t) *ᵥ y)‖ :=
    norm_pos_iff.mpr fun h0 ↦ hden_ne ((norm_toLp_eq_zero_iff _).mp (by simp [h0]))
  have hμ_eq : ‖μ‖ = ppsM2 Sigma P₁ P₂ y := by
    have heq := congrArg (fun v : ι → ℂ ↦ ‖WithLp.toLp 2 v‖) heq_step
    rw [hnorm_lhs, hnorm_rhs] at heq
    rw [hm2_eq, ppsFactorRatio_eq_norm_div]
    exact (eq_div_iff hden_pos.ne').mpr heq.symm
  have hmin : min (ppsM1 Sigma P₁ P₂ x) (ppsM2 Sigma P₁ P₂ y) = ppsM2 Sigma P₁ P₂ y := by
    have hP₂t_sym : P₂t + P₂tᴴ = 0 := by rw [hP₂t, add_neg_cancel]
    have hratio_1 : ppsFactorRatio P₂t x = 1 := by
      have hden : 0 < (star x ⬝ᵥ (1 + P₂tᴴ * P₂t) *ᵥ x).re := by
        rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, Complex.add_re]
        have h1 := (re_dotProduct_self_pos_iff x).mpr hx
        have h2 : 0 ≤ (star x ⬝ᵥ (P₂tᴴ * P₂t) *ᵥ x).re := by
          rw [← Matrix.mulVec_mulVec, dotProduct_conjTranspose_mulVec]
          exact re_dotProduct_self_nonneg _
        linarith
      rw [ppsFactorRatio_def, hP₂t_sym, Matrix.zero_mulVec, dotProduct_zero, Complex.zero_re,
        sub_zero, add_zero, div_self hden.ne', Real.sqrt_one]
    have hm1_ge : ppsM2 Sigma P₁ P₂ y ≤ ppsM1 Sigma P₁ P₂ x := by
      rw [ppsM1_def, hratio_1, mul_one, hm2_eq]
      exact ppsFactorRatio_le_ppsCayleyNorm hU₁ y
    exact min_eq_right hm1_ge
  exact ⟨hμ_eq, hm2_eq, hmin⟩

/-- When `P₂` is skew-Hermitian (in particular `P₂ = 0`), `spectralRadius ℂ (ppsIterMatrix ...)`
equals the supremum of `ppsFactorRatio (tildeMat Sigma P₁) ((1 + P̃₁)⁻¹ *ᵥ ((1 - P̃₂) *ᵥ x))`
over `x ∈ T.eigenvectors`. -/
theorem spectralRadius_eq_sSup_ppsM2_of_skewHermitian_right [Nonempty ι]
    {Sigma P₁ P₂ : Matrix ι ι ℂ} (hSigma : Sigma.PosDef) (hP₁ : P₁.IsAccretive)
    (hP₂ : P₂ᴴ = -P₂) :
    let T := (tildePlus Sigma P₁ P₂)⁻¹ * tildeMinus Sigma P₁ P₂
    spectralRadius ℂ (ppsIterMatrix Sigma P₁ P₂) =
      ENNReal.ofReal (sSup {r | ∃ x ∈ T.eigenvectors,
        r = ppsFactorRatio (tildeMat Sigma P₁)
          ((1 + tildeMat Sigma P₁)⁻¹ *ᵥ ((1 - tildeMat Sigma P₂) *ᵥ x))}) := by
  intro T
  have hP₂_acc : P₂.IsAccretive := isAccretive_of_skewHermitian hP₂
  let S : Set ℝ := {r | ∃ x ∈ T.eigenvectors,
    r = ppsFactorRatio (tildeMat Sigma P₁)
      ((1 + tildeMat Sigma P₁)⁻¹ *ᵥ ((1 - tildeMat Sigma P₂) *ᵥ x))}
  obtain ⟨x₀, hx₀⟩ := eigenvectors_nonempty T
  have hne : S.Nonempty := ⟨_, x₀, hx₀, rfl⟩
  have hbdd : BddAbove S := ⟨1, by
    rintro _ ⟨x, _, rfl⟩
    exact ppsFactorRatio_le_one ((isAccretive_tildeMat_iff hSigma P₁).mpr hP₁) _⟩
  rw [spectralRadius_eq_of_unital, spectrum_ppsIterMatrix_eq_spectrum_tilde hSigma hP₁ hP₂_acc]
  have hspec_ne : (spectrum ℂ T).Nonempty := by
    obtain ⟨hx₀0, μ₀, hTx₀⟩ := Matrix.mem_eigenvectors.mp hx₀
    exact ⟨μ₀, Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨x₀, hx₀0, hTx₀⟩⟩
  refine le_antisymm ?_ ?_
  · rw [iSup₂_le_iff]
    intro μ hμ
    obtain ⟨x, hx, hTx⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
    have heq := norm_eigenvalue_eq_ppsM2_of_skewHermitian_right hSigma hP₁ hP₂ hx hTx
    have hmem : ppsFactorRatio (tildeMat Sigma P₁)
        ((1 + tildeMat Sigma P₁)⁻¹ *ᵥ ((1 - tildeMat Sigma P₂) *ᵥ x)) ∈ S :=
      ⟨x, Matrix.mem_eigenvectors.mpr ⟨hx, μ, hTx⟩, rfl⟩
    have hle : ‖μ‖ ≤ sSup S := by rw [heq.1, heq.2.1]; exact le_csSup hbdd hmem
    calc (‖μ‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖μ‖ := (ENNReal.ofReal_eq_coe_nnreal (norm_nonneg μ)).symm
      _ ≤ ENNReal.ofReal (sSup S) := ENNReal.ofReal_le_ofReal hle
  · obtain ⟨μ₀, -, hμ₀⟩ := spectrum.exists_nnNorm_eq_spectralRadius_of_nonempty hspec_ne
    rw [← spectralRadius_eq_of_unital, ← hμ₀]
    have hsup_le : sSup S ≤ ‖μ₀‖ := by
      refine csSup_le hne fun r hr ↦ ?_
      rcases hr with ⟨x, hx_eig, rfl⟩
      obtain ⟨hx0, μ, hTx⟩ := Matrix.mem_eigenvectors.mp hx_eig
      have heq := norm_eigenvalue_eq_ppsM2_of_skewHermitian_right hSigma hP₁ hP₂ hx0 hTx
      rw [← heq.2.1, ← heq.1]
      have hμ_mem : μ ∈ spectrum ℂ T :=
        Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨x, hx0, hTx⟩
      have hle_spec : (‖μ‖₊ : ℝ≥0∞) ≤ (‖μ₀‖₊ : ℝ≥0∞) := by
        rw [hμ₀, spectralRadius_eq_of_unital]
        exact le_iSup₂ (f := fun ν (_ : ν ∈ spectrum ℂ T) ↦ (‖ν‖₊ : ℝ≥0∞)) μ hμ_mem
      exact_mod_cast hle_spec
    calc ENNReal.ofReal (sSup S) ≤ ENNReal.ofReal ‖μ₀‖ := ENNReal.ofReal_le_ofReal hsup_le
      _ = (‖μ₀‖₊ : ℝ≥0∞) := ENNReal.ofReal_eq_coe_nnreal (norm_nonneg μ₀)

/-- Swapped `ppsM1` form of `norm_eigenvalue_eq_ppsM2_of_skewHermitian_right`: when `P₂` is
skew-Hermitian, every eigenpair `(μ, x)` of `tildePlus⁻¹ * tildeMinus` with
`y := (1 + P̃₁)⁻¹ *ᵥ ((1 - P̃₂) *ᵥ x)` satisfies `‖μ‖ = ppsM1 Sigma P₂ P₁ y =
ppsFactorRatio (tildeMat Sigma P₁) y = min (ppsM1 Sigma P₁ P₂ x) (ppsM1 Sigma P₂ P₁ y)`. -/
theorem norm_eigenvalue_eq_ppsM1_of_skewHermitian_right [Nonempty ι]
    {Sigma P₁ P₂ : Matrix ι ι ℂ} (hSigma : Sigma.PosDef) (hP₁ : P₁.IsAccretive)
    (hP₂ : P₂ᴴ = -P₂) {x : ι → ℂ} {μ : ℂ} (hx : x ≠ 0)
    (hTx : ((tildePlus Sigma P₁ P₂)⁻¹ * tildeMinus Sigma P₁ P₂) *ᵥ x = μ • x) :
    let y := (1 + tildeMat Sigma P₁)⁻¹ *ᵥ ((1 - tildeMat Sigma P₂) *ᵥ x)
    ‖μ‖ = ppsM1 Sigma P₂ P₁ y ∧
      ppsM1 Sigma P₂ P₁ y = ppsFactorRatio (tildeMat Sigma P₁) y ∧
      min (ppsM1 Sigma P₁ P₂ x) (ppsM1 Sigma P₂ P₁ y) = ppsM1 Sigma P₂ P₁ y := by
  simpa only [ppsM2_eq_ppsM1_swap] using
    norm_eigenvalue_eq_ppsM2_of_skewHermitian_right hSigma hP₁ hP₂ hx hTx

/-- Swapped `ppsM1` form of `spectralRadius_eq_sSup_ppsM2_of_skewHermitian_right`: when `P₂` is
skew-Hermitian, `spectralRadius ℂ (ppsIterMatrix Sigma P₁ P₂)` equals the supremum of
`ppsM1 Sigma P₂ P₁ ((1 + P̃₁)⁻¹ *ᵥ ((1 - P̃₂) *ᵥ x))` over `x ∈ T.eigenvectors`. -/
theorem spectralRadius_eq_sSup_ppsM1_of_skewHermitian_right [Nonempty ι]
    {Sigma P₁ P₂ : Matrix ι ι ℂ} (hSigma : Sigma.PosDef) (hP₁ : P₁.IsAccretive)
    (hP₂ : P₂ᴴ = -P₂) :
    let T := (tildePlus Sigma P₁ P₂)⁻¹ * tildeMinus Sigma P₁ P₂
    spectralRadius ℂ (ppsIterMatrix Sigma P₁ P₂) =
      ENNReal.ofReal (sSup {r | ∃ x ∈ T.eigenvectors,
        r = ppsM1 Sigma P₂ P₁
          ((1 + tildeMat Sigma P₁)⁻¹ *ᵥ ((1 - tildeMat Sigma P₂) *ᵥ x))}) := by
  intro T
  have hf₂ : ppsCayleyNorm (tildeMat Sigma P₂) = 1 :=
    ppsCayleyNorm_of_skewHermitian ((skewHermitian_tildeMat_iff hSigma P₂).mpr hP₂)
  simpa [ppsM1_def, hf₂] using
    spectralRadius_eq_sSup_ppsM2_of_skewHermitian_right hSigma hP₁ hP₂

/-- When `P₂` is skew-Hermitian and `tildeMat Sigma P₁` is normal on a nonempty index type,
`spectralRadius ℂ (ppsIterMatrix Sigma P₁ P₂)` is bounded by `max_{μ ∈ σ(P̃₁)} |(1 - μ)/(1 + μ)|`
(via the unitary diagonalization `Uᴴ * P̃₁ * U = diagonal d`), and is `< 1` if `P₁` is PD. -/
theorem spectralRadius_le_sSup_of_skewHermitian_right_of_isStarNormal [Nonempty ι]
    {A Sigma P₁ P₂ : Matrix ι ι ℂ} (h : IsPPSplitting A P₁ P₂) (hSigma : Sigma.PosDef)
    (hP₂ : P₂ᴴ = -P₂) [IsStarNormal (tildeMat Sigma P₁)] :
    spectralRadius ℂ (ppsIterMatrix Sigma P₁ P₂) ≤
      ENNReal.ofReal (sSup {r : ℝ | ∃ μ ∈ spectrum ℂ (tildeMat Sigma P₁),
        r = ‖(1 - μ) / (1 + μ)‖}) ∧
    (P₁.IsStrictlyAccretive → spectralRadius ℂ (ppsIterMatrix Sigma P₁ P₂) < 1) := by
  let P₁t := tildeMat Sigma P₁
  have hU₁ : IsUnit (1 + P₁t) := isUnit_one_add_tildeMat hSigma h.isAccretive_left
  refine ⟨?_, fun hpd ↦ spectralRadius_lt_one_of_isStrictlyAccretive_left h hSigma hpd⟩
  rw [spectralRadius_eq_sSup_ppsM2_of_skewHermitian_right hSigma h.isAccretive_left hP₂,
    ← ppsCayleyNorm_eq_sSup_of_isStarNormal P₁t hU₁]
  obtain ⟨x₀, hx₀⟩ := eigenvectors_nonempty ((tildePlus Sigma P₁ P₂)⁻¹ * tildeMinus Sigma P₁ P₂)
  refine ENNReal.ofReal_le_ofReal (csSup_le ⟨_, x₀, hx₀, rfl⟩ ?_)
  rintro _ ⟨x, -, rfl⟩
  exact ppsFactorRatio_le_ppsCayleyNorm hU₁ _

end BoundPPSAndSpecializations

section ExampleTest1

private lemma posDef_map_ofReal {ι : Type*} [Finite ι] {M : Matrix ι ι ℝ}
    (hM : M.PosDef) : (M.map (Complex.ofReal : ℝ → ℂ)).PosDef := by
  classical
  have := Fintype.ofFinite ι
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def, Complex.conj_ofReal]
    simpa using congrArg Complex.ofReal (hM.isHermitian.apply j i).symm
  · let xr : ι → ℝ := fun i ↦ (v i).re
    let xi : ι → ℝ := fun i ↦ (v i).im
    have hre : (star v ⬝ᵥ (M.map Complex.ofReal) *ᵥ v).re =
        xr ⬝ᵥ (M *ᵥ xr) + xi ⬝ᵥ (M *ᵥ xi) := by
      simp only [dotProduct, Pi.star_apply, Complex.star_def, Matrix.mulVec, Matrix.map_apply,
        Complex.re_sum, Finset.mul_sum, Complex.mul_re, Complex.mul_im, Complex.conj_re,
        Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
      trans ∑ i : ι, ((∑ j : ι, xr i * (M i j * xr j)) + ∑ j : ι, xi i * (M i j * xi j))
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [xr, xi]; ring
      · exact Finset.sum_add_distrib
    have hxor : xr ≠ 0 ∨ xi ≠ 0 := by
      by_contra hboth
      push Not at hboth
      apply hv; ext i
      exact Complex.ext (congr_fun hboth.1 i) (congr_fun hboth.2 i)
    have hpos : 0 < (star v ⬝ᵥ (M.map Complex.ofReal) *ᵥ v).re := by
      rw [hre]
      rcases hxor with hr | hi
      · have h1 := hM.dotProduct_mulVec_pos hr
        have h2 := hM.posSemidef.dotProduct_mulVec_nonneg xi
        simpa [star_trivial] using add_pos_of_pos_of_nonneg h1 h2
      · have h1 := hM.posSemidef.dotProduct_mulVec_nonneg xr
        have h2 := hM.dotProduct_mulVec_pos hi
        simpa [star_trivial] using add_pos_of_nonneg_of_pos h1 h2
    have him : (star v ⬝ᵥ (M.map Complex.ofReal) *ᵥ v).im = 0 := by
      have hH : (M.map (Complex.ofReal : ℝ → ℂ)).IsHermitian := by
        ext i j
        simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def,
          Complex.conj_ofReal]
        simpa using congrArg Complex.ofReal (hM.isHermitian.apply j i).symm
      have hre_eq := dotProduct_hermitian_re_eq (M.map Complex.ofReal) hH v
      simpa using congrArg Complex.im hre_eq.symm
    exact Complex.pos_iff.mpr ⟨hpos, him.symm⟩

/-- Tridiagonal block `W = tridiag(1, 2..q+1, 1)` of size `q × q`. -/
def test1W (q : ℕ) : Matrix (Fin q) (Fin q) ℝ :=
  Matrix.symTridiag q (fun i ↦ (i.1 : ℝ) + 2) (fun _ ↦ 1)

/-- Tridiagonal block `N = tridiag(1, 2..m+1, 1)` of size `m × m`. -/
def test1N (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.symTridiag m (fun i ↦ (i.1 : ℝ) + 2) (fun _ ↦ 1)

/-- Rectangular coupling matrix `F = [0; diag(1..m)]` of size `q × m`. -/
def test1F (q m : ℕ) : Matrix (Fin q) (Fin m) ℝ :=
  Matrix.of fun i j ↦ if i.1 + m = j.1 + q then ((j.1 : ℝ) + 1) else 0

/-- Diagonal scaling matrix `Ω = diag(1, 1/2, ..., 1/m)` of size `m × m`. -/
def test1Omega (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal fun j : Fin m ↦ ((j.1 : ℝ) + 1)⁻¹

/-- Real saddle-point coefficient matrix `A = [W, F Ω; -Fᵀ, N]` for Example `test1`. -/
def test1AReal (q m : ℕ) : Matrix (Fin q ⊕ Fin m) (Fin q ⊕ Fin m) ℝ :=
  Matrix.fromBlocks (test1W q) (test1F q m * test1Omega m) (-(test1F q m)ᵀ) (test1N m)

/-- Real skew-symmetric factor `P₂ = [0, F Ω; -(F Ω)ᵀ, 0]` for Example `test1`. -/
def test1P2Real (q m : ℕ) : Matrix (Fin q ⊕ Fin m) (Fin q ⊕ Fin m) ℝ :=
  Matrix.fromBlocks 0 (test1F q m * test1Omega m) (-((test1F q m * test1Omega m)ᵀ)) 0

/-- Real remainder factor `P₁ = A - P₂ = [W, 0; Fᵀ((Ω)ᵀ - I), N]` for Example `test1`. -/
def test1P1Real (q m : ℕ) : Matrix (Fin q ⊕ Fin m) (Fin q ⊕ Fin m) ℝ :=
  test1AReal q m - test1P2Real q m

/-- Complex Example `test1` system matrix `A`. -/
def test1A (q m : ℕ) : Matrix (Fin q ⊕ Fin m) (Fin q ⊕ Fin m) ℂ :=
  (test1AReal q m).map Complex.ofReal

/-- Complex Example `test1` splitting factor `P₁`. -/
def test1P1 (q m : ℕ) : Matrix (Fin q ⊕ Fin m) (Fin q ⊕ Fin m) ℂ :=
  (test1P1Real q m).map Complex.ofReal

/-- Complex Example `test1` splitting factor `P₂`. -/
def test1P2 (q m : ℕ) : Matrix (Fin q ⊕ Fin m) (Fin q ⊕ Fin m) ℂ :=
  (test1P2Real q m).map Complex.ofReal

/-- `test1W q` is symmetric positive definite for `1 ≤ q`. -/
theorem test1W_posDef {q : ℕ} (hq : 1 ≤ q) : (test1W q).PosDef := by
  refine Matrix.posDef_symTridiag_of_four_mul_sq_lt hq (fun i ↦ by positivity) fun i ↦ ?_
  dsimp only; push_cast
  have hi : (0 : ℝ) ≤ i.1 := Nat.cast_nonneg _
  nlinarith

/-- `test1N m` is symmetric positive definite for `1 ≤ m`. -/
theorem test1N_posDef {m : ℕ} (hm : 1 ≤ m) : (test1N m).PosDef := by
  refine Matrix.posDef_symTridiag_of_four_mul_sq_lt hm (fun i ↦ by positivity) fun i ↦ ?_
  dsimp only; push_cast
  have hi : (0 : ℝ) ≤ i.1 := Nat.cast_nonneg _
  nlinarith

private lemma test1_symTridiag_two_smul_sub_diag (N : ℕ) (a : Fin N → ℝ) (b : Fin (N - 1) → ℝ)
    (d : Fin N → ℝ) :
    (2 : ℝ) • Matrix.symTridiag N a b - Matrix.diagonal d =
      Matrix.symTridiag N (fun i ↦ 2 * a i - d i) (fun k ↦ 2 * b k) := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.symTridiag_def, Matrix.of_apply,
    Matrix.diagonal_apply, smul_eq_mul]
  split_ifs <;> ring

private lemma test1_fromBlocks_dotProduct {q m : ℕ} (W : Matrix (Fin q) (Fin q) ℝ)
    (C : Matrix (Fin q) (Fin m) ℝ) (N : Matrix (Fin m) (Fin m) ℝ) (v : Fin q ⊕ Fin m → ℝ) :
    v ⬝ᵥ (Matrix.fromBlocks W C Cᵀ N) *ᵥ v =
      (v ∘ Sum.inl) ⬝ᵥ (W *ᵥ (v ∘ Sum.inl)) + (v ∘ Sum.inr) ⬝ᵥ (N *ᵥ (v ∘ Sum.inr)) +
        2 * ((v ∘ Sum.inl) ⬝ᵥ (C *ᵥ (v ∘ Sum.inr))) := by
  let x : Fin q → ℝ := v ∘ Sum.inl
  let y : Fin m → ℝ := v ∘ Sum.inr
  have hx : v = Sum.elim x y := by ext i; cases i <;> rfl
  have helim (a₁ a₂ : Fin q → ℝ) (b₁ b₂ : Fin m → ℝ) :
      Sum.elim a₁ b₁ ⬝ᵥ Sum.elim a₂ b₂ = a₁ ⬝ᵥ a₂ + b₁ ⬝ᵥ b₂ := by
    simp [dotProduct, Fintype.sum_sum_type]
  have h1 : (Sum.elim x y) ∘ Sum.inl = x := rfl
  have h2 : (Sum.elim x y) ∘ Sum.inr = y := rfl
  have hxy : y ⬝ᵥ (Cᵀ *ᵥ x) = x ⬝ᵥ (C *ᵥ y) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, _root_.dotProduct_comm]
  conv_lhs => rw [hx, Matrix.fromBlocks_mulVec, h1, h2, helim]
  simp only [dotProduct_add, hxy]
  change x ⬝ᵥ W *ᵥ x + x ⬝ᵥ C *ᵥ y + (x ⬝ᵥ C *ᵥ y + y ⬝ᵥ N *ᵥ y) =
    x ⬝ᵥ W *ᵥ x + y ⬝ᵥ N *ᵥ y + 2 * (x ⬝ᵥ C *ᵥ y)
  ring

/-- `test1AReal q m + (test1AReal q m)ᵀ` is symmetric positive definite whenever `1 ≤ m ≤ q`. -/
theorem test1AReal_add_transpose_posDef {q m : ℕ} (hm : 1 ≤ m) (hmq : m ≤ q) :
    (test1AReal q m + (test1AReal q m)ᵀ).PosDef := by
  have hq : 1 ≤ q := hm.trans hmq
  let C : Matrix (Fin q) (Fin m) ℝ := test1F q m * (test1Omega m - 1)
  have hW_sym : (test1W q)ᵀ = test1W q := (test1W_posDef hq).isHermitian.eq
  have hN_sym : (test1N m)ᵀ = test1N m := (test1N_posDef hm).isHermitian.eq
  have hOm_sym : (test1Omega m)ᵀ = test1Omega m := Matrix.diagonal_transpose _
  have hsum_eq : test1AReal q m + (test1AReal q m)ᵀ =
      Matrix.fromBlocks ((2 : ℝ) • test1W q) C Cᵀ ((2 : ℝ) • test1N m) := by
    rw [test1AReal, Matrix.fromBlocks_transpose, Matrix.fromBlocks_add, hW_sym, hN_sym,
      Matrix.transpose_neg, Matrix.transpose_transpose, Matrix.transpose_mul, hOm_sym,
      two_smul, two_smul]
    congr 1
    · rw [← sub_eq_add_neg]; dsimp only [C]; rw [Matrix.mul_sub, Matrix.mul_one]
    · dsimp only [C]
      rw [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one,
        hOm_sym, Matrix.sub_mul, Matrix.one_mul]
      abel
  have hH : (test1AReal q m + (test1AReal q m)ᵀ).IsHermitian := by
    ext i j; simp [Matrix.conjTranspose_apply, add_comm]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hH fun v hv ↦ ?_
  rw [star_trivial, hsum_eq, test1_fromBlocks_dotProduct]
  let x : Fin q → ℝ := v ∘ Sum.inl
  let y : Fin m → ℝ := v ∘ Sum.inr
  let dW : Fin q → ℝ := fun i ↦ if q - m ≤ i.1 then ((i.1 - (q - m) : ℕ) : ℝ) else 0
  let dN : Fin m → ℝ := fun j ↦ (j.1 : ℝ)
  have hC_eval : ∀ i : Fin q, ∀ j : Fin m,
      C i j = if i.1 + m = j.1 + q then -(j.1 : ℝ) else 0 := by
    intro i j
    simp only [C, Matrix.mul_apply, test1Omega, test1F, Matrix.of_apply, Matrix.sub_apply,
      Matrix.diagonal_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte]
      split_ifs with h1
      · have hj : ((j.1 : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hj]; ring
      · simp
    · intro k _ hk
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk,
        ite_eq_right_iff.mpr fun h ↦ absurd h hk, sub_self, mul_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hcross : x ⬝ᵥ (C *ᵥ y) = -∑ j : Fin m, (j.1 : ℝ) * x ⟨j.1 + (q - m), by omega⟩ * y j := by
    simp only [dotProduct, Matrix.mulVec, hC_eval, Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    let i₀ : Fin q := ⟨j.1 + (q - m), by omega⟩
    rw [Finset.sum_eq_single i₀]
    · have heq : i₀.1 + m = j.1 + q := by dsimp [i₀]; omega
      rw [ite_eq_left_iff.mpr fun h ↦ absurd heq h]; ring
    · intro i _ hi
      have hi' : i.1 ≠ i₀.1 := Fin.val_ne_of_ne hi
      dsimp only [i₀] at hi'
      have hne : ¬ i.1 + m = j.1 + q := fun heq ↦ hi' (by omega)
      simp [hne]
    · intro hi; exact absurd (Finset.mem_univ i₀) hi
  have hdW_quad : x ⬝ᵥ (Matrix.diagonal dW *ᵥ x) =
      ∑ j : Fin m, (j.1 : ℝ) * x ⟨j.1 + (q - m), by omega⟩ ^ 2 := by
    simp only [dotProduct, Matrix.mulVec_diagonal]
    have hsplit : ∀ i : Fin q,
        x i * (dW i * x i) = ∑ j : Fin m, if i.1 + m = j.1 + q then (j.1 : ℝ) * x i ^ 2 else 0 := by
      intro i
      by_cases hi : q - m ≤ i.1
      · let j₀ : Fin m := ⟨i.1 - (q - m), by omega⟩
        rw [Finset.sum_eq_single j₀]
        · have heq : i.1 + m = j₀.1 + q := by dsimp [j₀]; omega
          dsimp only [dW, j₀]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h,
            ite_eq_left_iff.mpr fun h ↦ absurd heq h]
          ring
        · intro j _ hj
          have hj' : j.1 ≠ j₀.1 := Fin.val_ne_of_ne hj
          dsimp only [j₀] at hj'
          have hne : ¬ i.1 + m = j.1 + q := fun heq ↦ hj' (by omega)
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
        · intro hj; exact absurd (Finset.mem_univ j₀) hj
      · have hzero : ∀ j : Fin m, ¬ i.1 + m = j.1 + q := fun j heq ↦ hi (by omega)
        dsimp only [dW]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi, zero_mul, mul_zero]
        symm
        exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (hzero j)
    simp_rw [hsplit]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    let i₀ : Fin q := ⟨j.1 + (q - m), by omega⟩
    rw [Finset.sum_eq_single i₀]
    · have heq : i₀.1 + m = j.1 + q := by dsimp [i₀]; omega
      rw [ite_eq_left_iff.mpr fun h ↦ absurd heq h]
    · intro i _ hi
      have hi' : i.1 ≠ i₀.1 := Fin.val_ne_of_ne hi
      dsimp only [i₀] at hi'
      have hne : ¬ i.1 + m = j.1 + q := fun heq ↦ hi' (by omega)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
    · intro hi; exact absurd (Finset.mem_univ i₀) hi
  have hdN_quad : y ⬝ᵥ (Matrix.diagonal dN *ᵥ y) = ∑ j : Fin m, (j.1 : ℝ) * y j ^ 2 := by
    simp only [dotProduct, Matrix.mulVec_diagonal, dN]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hW_rem_pd : ((2 : ℝ) • test1W q - Matrix.diagonal dW).PosDef := by
    rw [test1W, test1_symTridiag_two_smul_sub_diag]
    refine Matrix.posDef_symTridiag_of_four_mul_sq_lt hq (fun i ↦ ?_) fun i ↦ ?_
    · have hi1 : (i.1 - (q - m) : ℕ) ≤ i.1 := Nat.sub_le _ _
      have hi1r : ((i.1 - (q - m) : ℕ) : ℝ) ≤ (i.1 : ℝ) := Nat.cast_le.mpr hi1
      have hi0 : (0 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_nonneg _
      dsimp only [dW]
      split_ifs <;> linarith
    · have ha (k : Fin q) : (k.1 : ℝ) + 4 ≤ 2 * ((k.1 : ℝ) + 2) - dW k := by
        have hk1 : ((k.1 - (q - m) : ℕ) : ℝ) ≤ (k.1 : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
        dsimp only [dW]
        split_ifs <;> linarith
      have hk0 : (0 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_nonneg _
      have hL := ha ⟨i.1, by omega⟩
      have hR := ha ⟨i.1 + 1, by omega⟩
      dsimp only at hL hR ⊢
      push_cast at hL hR ⊢
      have hprod : 4 * ((2 : ℝ) * 1) ^ 2 < ((i.1 : ℝ) + 4) * ((i.1 : ℝ) + 1 + 4) := by nlinarith
      have hR_nn : (0 : ℝ) ≤ (i.1 : ℝ) + 1 + 4 := by linarith
      have hL_nn : (0 : ℝ) ≤ 2 * ((i.1 : ℝ) + 2) - dW ⟨i.1, by omega⟩ := by linarith
      exact hprod.trans_le (mul_le_mul hL hR hR_nn hL_nn)
  have hN_rem_pd : ((2 : ℝ) • test1N m - Matrix.diagonal dN).PosDef := by
    rw [test1N, test1_symTridiag_two_smul_sub_diag]
    refine Matrix.posDef_symTridiag_of_four_mul_sq_lt hm (fun j ↦ ?_) fun j ↦ ?_
    · have hj : (0 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_nonneg _
      dsimp only [dN]; linarith
    · have hj : (0 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_nonneg _
      dsimp only [dN]; push_cast; nlinarith
  have hsq_sum : 0 ≤ x ⬝ᵥ (Matrix.diagonal dW *ᵥ x) + y ⬝ᵥ (Matrix.diagonal dN *ᵥ y) +
      2 * (x ⬝ᵥ (C *ᵥ y)) := by
    rw [hdW_quad, hdN_quad, hcross, mul_neg, ← sub_eq_add_neg, ← Finset.sum_add_distrib,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun j _ ↦ ?_
    have hj : (0 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_nonneg _
    have hid : (j.1 : ℝ) * x ⟨j.1 + (q - m), by omega⟩ ^ 2 + (j.1 : ℝ) * y j ^ 2 -
        2 * ((j.1 : ℝ) * x ⟨j.1 + (q - m), by omega⟩ * y j) =
        (j.1 : ℝ) * (x ⟨j.1 + (q - m), by omega⟩ - y j) ^ 2 := by ring
    rw [hid]
    exact mul_nonneg hj (sq_nonneg _)
  have hdecomp : x ⬝ᵥ ((2 : ℝ) • test1W q) *ᵥ x + y ⬝ᵥ ((2 : ℝ) • test1N m) *ᵥ y +
      2 * (x ⬝ᵥ (C *ᵥ y)) =
      (x ⬝ᵥ (((2 : ℝ) • test1W q - Matrix.diagonal dW) *ᵥ x) +
        y ⬝ᵥ (((2 : ℝ) • test1N m - Matrix.diagonal dN) *ᵥ y)) +
      (x ⬝ᵥ (Matrix.diagonal dW *ᵥ x) + y ⬝ᵥ (Matrix.diagonal dN *ᵥ y) + 2 * (x ⬝ᵥ (C *ᵥ y))) := by
    simp only [Matrix.sub_mulVec, dotProduct_sub]
    ring
  rw [hdecomp]
  have hxor : x ≠ 0 ∨ y ≠ 0 := by
    by_contra hboth
    push Not at hboth
    apply hv; ext i
    cases i with
    | inl i => exact congr_fun hboth.1 i
    | inr i => exact congr_fun hboth.2 i
  rcases hxor with hx0 | hy0
  · have h1 : 0 < x ⬝ᵥ (((2 : ℝ) • test1W q - Matrix.diagonal dW) *ᵥ x) := by
      simpa [star_trivial] using hW_rem_pd.dotProduct_mulVec_pos hx0
    have h2 : 0 ≤ y ⬝ᵥ (((2 : ℝ) • test1N m - Matrix.diagonal dN) *ᵥ y) := by
      simpa [star_trivial] using hN_rem_pd.posSemidef.dotProduct_mulVec_nonneg y
    linarith
  · have h1 : 0 ≤ x ⬝ᵥ (((2 : ℝ) • test1W q - Matrix.diagonal dW) *ᵥ x) := by
      simpa [star_trivial] using hW_rem_pd.posSemidef.dotProduct_mulVec_nonneg x
    have h2 : 0 < y ⬝ᵥ (((2 : ℝ) • test1N m - Matrix.diagonal dN) *ᵥ y) := by
      simpa [star_trivial] using hN_rem_pd.dotProduct_mulVec_pos hy0
    linarith

/-- `test1A q m` is strictly accretive (PD) for `1 ≤ m ≤ q`. -/
theorem test1A_isStrictlyAccretive {q m : ℕ} (hm : 1 ≤ m) (hmq : m ≤ q) :
    (test1A q m).IsStrictlyAccretive := by
  rw [Matrix.isStrictlyAccretive_iff_posDef_add_conjTranspose]
  have hmap : test1A q m + (test1A q m)ᴴ =
      (test1AReal q m + (test1AReal q m)ᵀ).map Complex.ofReal := by
    ext i j; simp [test1A, Matrix.conjTranspose_apply]
  rw [hmap]
  exact posDef_map_ofReal (test1AReal_add_transpose_posDef hm hmq)

/-- `test1A q m` is non-Hermitian whenever `1 ≤ m ≤ q`. -/
theorem test1A_not_isHermitian {q m : ℕ} (hm : 1 ≤ m) (hmq : m ≤ q) :
    ¬ (test1A q m).IsHermitian := by
  intro hH
  let i₀ : Fin q := ⟨q - m, by omega⟩
  let j₀ : Fin m := ⟨0, hm⟩
  have hij := congr_fun (congr_fun hH (Sum.inr j₀)) (Sum.inl i₀)
  simp only [Matrix.conjTranspose_apply, test1A, Matrix.map_apply, test1AReal,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₁₂, Matrix.neg_apply,
    Matrix.transpose_apply, Matrix.mul_apply, test1F, test1Omega, Matrix.of_apply,
    Matrix.diagonal_apply] at hij
  rw [Finset.sum_eq_single j₀] at hij
  · simp only [i₀, j₀, Nat.sub_add_cancel hmq, zero_add, CharP.cast_eq_zero,
      inv_one, Complex.ofReal_neg] at hij
    norm_num at hij
  · intro k _ hk; simp [hk]
  · intro hj; exact absurd (Finset.mem_univ j₀) hj

/-- `test1P2 q m` is skew-Hermitian for all `q, m`. -/
theorem test1P2_skewHermitian (q m : ℕ) : (test1P2 q m)ᴴ = -(test1P2 q m) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp only [test1P2, test1P2Real, Matrix.conjTranspose_apply, Matrix.map_apply,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.neg_apply, Matrix.transpose_apply,
      Complex.star_def, star_zero, star_neg, Complex.conj_ofReal, Complex.ofReal_neg,
      Complex.ofReal_zero, neg_zero, neg_neg]

/-- `test1P1 q m` is strictly accretive (PD) for `1 ≤ m ≤ q`. -/
theorem test1P1_isStrictlyAccretive {q m : ℕ} (hm : 1 ≤ m) (hmq : m ≤ q) :
    (test1P1 q m).IsStrictlyAccretive := by
  have hP₂ := test1P2_skewHermitian q m
  have h12 : test1P1 q m + test1P2 q m = test1A q m := by
    ext i j
    simp only [test1P1, test1P2, test1A, test1P1Real, Matrix.add_apply, Matrix.map_apply,
      Matrix.sub_apply]
    exact (Complex.ofReal_add _ _).symm.trans (congrArg Complex.ofReal (sub_add_cancel _ _))
  rw [Matrix.isStrictlyAccretive_iff_posDef_add_conjTranspose]
  have hsum : test1P1 q m + (test1P1 q m)ᴴ = test1A q m + (test1A q m)ᴴ := by
    calc test1P1 q m + (test1P1 q m)ᴴ
        = (test1P1 q m + test1P2 q m) + (test1P1 q m + test1P2 q m)ᴴ := by
            rw [Matrix.conjTranspose_add, hP₂]; abel
      _ = test1A q m + (test1A q m)ᴴ := by rw [h12]
  rw [hsum]
  exact Matrix.isStrictlyAccretive_iff_posDef_add_conjTranspose.mp
    (test1A_isStrictlyAccretive hm hmq)

/-- `(test1A q m, test1P1 q m, test1P2 q m)` is a valid PPS splitting whenever `1 ≤ m ≤ q`. -/
theorem test1_isPPSplitting {q m : ℕ} (hm : 1 ≤ m) (hmq : m ≤ q) :
    IsPPSplitting (test1A q m) (test1P1 q m) (test1P2 q m) := by
  refine isPPSplitting_iff.mpr ⟨?_, (test1P1_isStrictlyAccretive hm hmq).isAccretive,
    isAccretive_of_skewHermitian (test1P2_skewHermitian q m)⟩
  ext i j
  simp only [test1P1, test1P2, test1A, test1P1Real, Matrix.add_apply, Matrix.map_apply,
    Matrix.sub_apply]
  exact (congrArg Complex.ofReal (sub_add_cancel _ _).symm).trans (Complex.ofReal_add _ _)

/-- Specialization of Example `test1` to `q = 720`, `m = 80` (`n = 800`, `q = 0.9 * n`) with
`Sigma = I`: `W` and `N` are SPD, `A` is non-Hermitian PD, `P₂` is skew-Hermitian, `P₁` is PD,
`ppsCayleyNorm P₁ < 1`, `ρ(Γ_PPS) < 1`, and the PPS iteration converges globally. -/
theorem test1_720_80_summary :
    Fintype.card (Fin 720 ⊕ Fin 80) = 800 ∧
      (test1W 720).PosDef ∧ (test1N 80).PosDef ∧
      (test1A 720 80).IsStrictlyAccretive ∧ ¬ (test1A 720 80).IsHermitian ∧
      (test1P2 720 80)ᴴ = -(test1P2 720 80) ∧ (test1P1 720 80).IsStrictlyAccretive ∧
      IsPPSplitting (test1A 720 80) (test1P1 720 80) (test1P2 720 80) ∧
      ppsCayleyNorm (test1P1 720 80) < 1 ∧
      spectralRadius ℂ (ppsIterMatrix 1 (test1P1 720 80) (test1P2 720 80)) < 1 ∧
      ∀ (b u₀ : Fin 720 ⊕ Fin 80 → ℂ),
        Tendsto (fun k : ℕ ↦ (ppsStep 1 (test1P1 720 80) (test1P2 720 80) b)^[k] u₀)
          atTop (𝓝 ((test1A 720 80)⁻¹ *ᵥ b)) := by
  have hm : (1 : ℕ) ≤ 80 := by omega
  have hmq : (80 : ℕ) ≤ 720 := by omega
  have hq : (1 : ℕ) ≤ 720 := by omega
  have hsplit := test1_isPPSplitting hm hmq
  have hP1 := test1P1_isStrictlyAccretive hm hmq
  have hA := test1A_isStrictlyAccretive hm hmq
  have hAunit : IsUnit (test1A 720 80) := hA.isUnit
  have hSigma : (1 : Matrix (Fin 720 ⊕ Fin 80) (Fin 720 ⊕ Fin 80) ℂ).PosDef := Matrix.PosDef.one
  have hrho : spectralRadius ℂ (ppsIterMatrix 1 (test1P1 720 80) (test1P2 720 80)) < 1 :=
    spectralRadius_lt_one_of_isStrictlyAccretive_left hsplit hSigma hP1
  refine ⟨by simp, test1W_posDef hq, test1N_posDef hm, hA, test1A_not_isHermitian hm hmq,
    test1P2_skewHermitian 720 80, hP1, hsplit,
    ((isStrictlyAccretive_iff_isUnit_and_ppsCayleyNorm_lt_one _).mp hP1).2, hrho, ?_⟩
  exact (forall_tendsto_ppsStep_iff_spectralRadius_lt_one hsplit hAunit hSigma).mpr hrho

end ExampleTest1

end Papers.arxiv_2503_02361

end
