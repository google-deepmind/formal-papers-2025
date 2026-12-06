module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathias Dufresne-Piché, Siva Nadarajah,
   "Linearly Stable Generalizations of ESFR Schemes", arXiv:2510.15043,
   https://arxiv.org/abs/2510.15043. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Papers.arxiv_2510_15043.LegendreOperators
public import Papers.arxiv_2510_15043.ReferenceElement

import Mathlib.Algebra.Polynomial.Splits
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Von Neumann Dispersion-Dissipation and CFL Stability Analysis

Formalizes Sections 4 and 5.1 (Equations (38)–(47)) of Dufresne-Piché and Nadarajah
(`arXiv:2510.15043v1`):

* Complex Bloch wave spatial discretization operators $\mathbf{H}_{FDG}(\theta^h)$ and
  $\mathbf{H}_{FR}(\theta^h)$ for linear advection and the numerical temporal frequency
  eigenvalue problem $I \omega^h \hat{\mathbf{v}} = 2 \mathbf{H} \hat{\mathbf{v}}$
  (Eqs. (38)–(40)).
* Basis invariance of $\mathbf{H}_{FDG}(\theta^h)$ and $\mathbf{H}_{FR}(\theta^h)$ under
  invertible polynomial basis transformations $\tilde{\bm{\chi}} = \mathbf{T}\bm{\chi}$,
  preserving numerical frequencies and spectra.
* Exact Hermitian dissipation identity and pure dissipativity $\mathrm{Im}(\omega^h) \le 0$ for
  all $\mathbf{M} + \mathbf{K} \succ 0$ (FDG/SSDG) and $\mathbf{M} + \mathbf{Q} \succ 0$ with
  skew-symmetric $\mathbf{Q}\mathbf{D}$ (FR/EESFR) when $\alpha \le 1$ (Section 5.1).
* Combined spectral error $E_T(\theta^h)$ and spectral order of accuracy $A_T$ (Eqs. (41)–(42)).
* Explicit Runge–Kutta amplification polynomials and operators $\mathbf{R}_{RK33}$,
  $\mathbf{R}_{RK44}$, $\mathbf{R}_{RK45}$ together with spectral mapping for CFL stability
  (Eqs. (43)–(47)).

## Main declarations

* `realMatToComplex`, `realVecToComplex`, `fdgBlochOp`, `frBlochOp`, `IsNumericalFreq`.
* `fdgBlochOp_transform`, `frBlochOp_transform`, `hasEigenvalue_fdgBlochOp_transform`,
  `hasEigenvalue_frBlochOp_transform`.
* `re_star_mulVec_fdgBlochOp`, `fdgBlochOp_purely_dissipative`, `re_star_mulVec_frBlochOp`,
  `frBlochOp_purely_dissipative`.
* `spectralError`, `spectralOrderOfAccuracy`, `spectralOrderOfAccuracy_eq_of_power_law`.
* `rk33Poly`, `rk44Poly`, `rk45Poly`, `rkAmpMatrix`, `rk33AmpMatrix`, `rk44AmpMatrix`,
  `rk45AmpMatrix`, `eigenvalue_rkAmpMatrix_of_eigenvalue`, `rkAmpMatrix_eigenvalues_norm_lt_one`.

## Source correspondence

* `paper.tex` (`sec:VonNeumann`, `sec:lin_prop`, Eqs. (38)–(47)).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators Matrix Polynomial

namespace Papers.arxiv_2510_15043

/-! ## Real-to-Complex Matrix and Vector Lifting -/

/-- Lift a real matrix to a complex matrix entrywise via `Complex.ofReal`. -/
@[expose, nolint defsWithUnderscore]
def realMatToComplex {n : Type*} (A : Matrix n n ℝ) : Matrix n n ℂ :=
  A.map Complex.ofReal

lemma realMatToComplex_def {n : Type*} (A : Matrix n n ℝ) :
    realMatToComplex A = A.map Complex.ofReal := rfl

@[simp]
lemma realMatToComplex_apply {n : Type*} (A : Matrix n n ℝ) (i j : n) :
    realMatToComplex A i j = (A i j : ℂ) := rfl

/-- Lift a real vector to a complex vector entrywise via `Complex.ofReal`. -/
@[expose, nolint defsWithUnderscore]
def realVecToComplex {n : Type*} (v : n → ℝ) : n → ℂ :=
  fun i => (v i : ℂ)

lemma realVecToComplex_def {n : Type*} (v : n → ℝ) :
    realVecToComplex v = fun i => (v i : ℂ) := rfl

@[simp]
lemma realVecToComplex_apply {n : Type*} (v : n → ℝ) (i : n) :
    realVecToComplex v i = (v i : ℂ) := rfl

private lemma realMatToComplex_one {n : Type*} [DecidableEq n] :
    realMatToComplex (1 : Matrix n n ℝ) = 1 := by
  ext i j
  simp only [realMatToComplex_apply, Matrix.one_apply]
  split_ifs <;> simp

private lemma realMatToComplex_add {n : Type*} (A B : Matrix n n ℝ) :
    realMatToComplex (A + B) = realMatToComplex A + realMatToComplex B := by
  ext i j
  simp

private lemma realMatToComplex_sub {n : Type*} (A B : Matrix n n ℝ) :
    realMatToComplex (A - B) = realMatToComplex A - realMatToComplex B := by
  ext i j
  simp

private lemma realMatToComplex_mul {n : Type*} [Fintype n] (A B : Matrix n n ℝ) :
    realMatToComplex (A * B) = realMatToComplex A * realMatToComplex B := by
  ext i j
  simp [Matrix.mul_apply]

private lemma realMatToComplex_transpose {n : Type*} (A : Matrix n n ℝ) :
    realMatToComplex Aᵀ = (realMatToComplex A)ᵀ := by
  ext i j
  simp

private lemma realMatToComplex_det {n : Type*} [DecidableEq n] [Fintype n]
    (A : Matrix n n ℝ) :
    (realMatToComplex A).det = (A.det : ℂ) := by
  have hmap : realMatToComplex A = A.map Complex.ofRealHom := rfl
  rw [hmap]
  exact (RingHom.map_det Complex.ofRealHom A).symm

private lemma realMatToComplex_isUnit_det {n : Type*} [DecidableEq n] [Fintype n]
    {A : Matrix n n ℝ} (hA : IsUnit A.det) :
    IsUnit (realMatToComplex A).det := by
  rw [realMatToComplex_det]
  exact hA.map Complex.ofRealHom

private lemma realMatToComplex_inv {n : Type*} [DecidableEq n] [Fintype n]
    {A : Matrix n n ℝ} (hA : IsUnit A.det) :
    (realMatToComplex A)⁻¹ = realMatToComplex A⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [← realMatToComplex_mul, Matrix.mul_nonsing_inv _ hA, realMatToComplex_one]

private lemma inv_transpose_eq_transpose_inv {n : Type*} [DecidableEq n] [Fintype n]
    {S : Matrix n n ℂ} (hS : IsUnit S.det) :
    S⁻¹ᵀ = Sᵀ⁻¹ := by
  symm
  apply Matrix.inv_eq_right_inv
  rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hS, Matrix.transpose_one]

private lemma realMatToComplex_mulVec {n : Type*} [Fintype n]
    (A : Matrix n n ℝ) (v : n → ℝ) :
    (realMatToComplex A).mulVec (realVecToComplex v) = realVecToComplex (A.mulVec v) := by
  ext i
  simp [Matrix.mulVec, dotProduct]

private lemma realVecToComplex_vecMulVec {n : Type*} (u v : n → ℝ) :
    Matrix.vecMulVec (realVecToComplex u) (realVecToComplex v) =
      realMatToComplex (Matrix.vecMulVec u v) := by
  ext i j
  simp [Matrix.vecMulVec_apply]

private lemma vecMulVec_mulVec_left_right {n : Type*} [Fintype n]
    (S : Matrix n n ℂ) (u v : n → ℂ) :
    Matrix.vecMulVec (S.mulVec u) (S.mulVec v) = S * Matrix.vecMulVec u v * Sᵀ := by
  ext i j
  simp only [Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
    Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring

private lemma star_dotProduct_vecMulVec_real {n : Type*} [Fintype n]
    (u w : n → ℝ) (v : n → ℂ) :
    star v ⬝ᵥ (Matrix.vecMulVec (realVecToComplex u) (realVecToComplex w)).mulVec v =
      star (realVecToComplex u ⬝ᵥ v) * (realVecToComplex w ⬝ᵥ v) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, realVecToComplex_apply,
    Pi.star_apply, Complex.star_def, map_sum, map_mul, Complex.conj_ofReal, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma two_mul_re_star_mulVec_realMatToComplex {n : Type*} [Fintype n]
    (B : Matrix n n ℝ) (v : n → ℂ) :
    2 * (star v ⬝ᵥ (realMatToComplex B).mulVec v).re =
      (star v ⬝ᵥ (realMatToComplex (B + Bᵀ)).mulVec v).re := by
  have h1 :
      (star v ⬝ᵥ (realMatToComplex B).mulVec v).re =
        ∑ i, ∑ j, B i j * (star (v i) * v j).re := by
    simp only [dotProduct, Matrix.mulVec, realMatToComplex_apply, Pi.star_apply, Finset.mul_sum,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hassoc : star (v i) * ((B i j : ℂ) * v j) = (B i j : ℂ) * (star (v i) * v j) := by ring
    rw [hassoc, Complex.re_ofReal_mul]
  have h2 :
      (star v ⬝ᵥ (realMatToComplex Bᵀ).mulVec v).re =
        ∑ i, ∑ j, B j i * (star (v i) * v j).re := by
    simp only [dotProduct, Matrix.mulVec, realMatToComplex_apply, Matrix.transpose_apply,
      Pi.star_apply, Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hassoc : star (v i) * ((B j i : ℂ) * v j) = (B j i : ℂ) * (star (v i) * v j) := by ring
    rw [hassoc, Complex.re_ofReal_mul]
  have hswap :
      (∑ i, ∑ j, B j i * (star (v i) * v j).re) =
        ∑ i, ∑ j, B i j * (star (v i) * v j).re := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hconj : (star (v j) * v i).re = (star (v i) * v j).re := by
      have hstar : star (star (v i) * v j) = star (v j) * v i := by
        simp [mul_comm]
      rw [← hstar, Complex.star_def, Complex.conj_re]
    rw [hconj]
  rw [realMatToComplex_add, Matrix.add_mulVec, dotProduct_add, Complex.add_re, h1, h2, hswap]
  ring

private lemma star_mulVec_realMatToComplex_isSymm_im {n : Type*} [Fintype n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) (v : n → ℂ) :
    (star v ⬝ᵥ (realMatToComplex A).mulVec v).im = 0 := by
  have hconj : star (star v ⬝ᵥ (realMatToComplex A).mulVec v) =
      star v ⬝ᵥ (realMatToComplex A).mulVec v := by
    simp only [dotProduct, Matrix.mulVec, realMatToComplex_apply, Pi.star_apply, map_sum, map_mul,
      Complex.star_def, Complex.conj_ofReal, starRingEnd_self_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hij : A j i = A i j := congr_fun (congr_fun hA i) j
    rw [hij]
    ring
  have him := congr_arg Complex.im hconj
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

private lemma star_mulVec_realMatToComplex_posDef_re_pos {n : Type*} [Fintype n]
    {A : Matrix n n ℝ} (hA : A.PosDef) {v : n → ℂ} (hv : v ≠ 0) :
    0 < (star v ⬝ᵥ (realMatToComplex A).mulVec v).re := by
  let x : n → ℝ := fun i => (v i).re
  let y : n → ℝ := fun i => (v i).im
  have hdecomp :
      (star v ⬝ᵥ (realMatToComplex A).mulVec v).re =
        (star x ⬝ᵥ A.mulVec x : ℝ) + (star y ⬝ᵥ A.mulVec y : ℝ) := by
    simp only [dotProduct, Matrix.mulVec, realMatToComplex_apply, Pi.star_apply, star_trivial,
      Finset.mul_sum, Complex.re_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [x, y, Complex.mul_re, Complex.mul_im]
  rw [hdecomp]
  rw [Matrix.posDef_iff_dotProduct_mulVec] at hA
  rcases hA with ⟨_, hpos⟩
  have hxy : x ≠ 0 ∨ y ≠ 0 := by
    by_contra! h0
    apply hv
    ext i
    apply Complex.ext
    · exact congr_fun h0.1 i
    · exact congr_fun h0.2 i
  rcases hxy with hx | hy
  · have hxpos : 0 < star x ⬝ᵥ A.mulVec x := hpos hx
    have hynonneg : 0 ≤ star y ⬝ᵥ A.mulVec y := by
      by_cases hy0 : y = 0
      · rw [hy0]; simp
      · exact (hpos hy0).le
    linarith
  · have hypos : 0 < star y ⬝ᵥ A.mulVec y := hpos hy
    have hxnonneg : 0 ≤ star x ⬝ᵥ A.mulVec x := by
      by_cases hx0 : x = 0
      · rw [hx0]; simp
      · exact (hpos hx0).le
    linarith

/-! ## Bloch Wave Operators and Numerical Frequencies (Equations (38)–(40)) -/

/-- Spatial Bloch wave operator $\mathbf{H}_{FDG}(\theta^h)$ for Flux-based Discontinuous
Galerkin (FDG/SSDG) schemes on unit-length elements (Eq. 38):
$$\mathbf{H}_{FDG} = (\mathbf{M}+\mathbf{K})^{-1}\mathbf{M}\mathbf{D}
  - \frac{\alpha}{2}(\mathbf{M}+\mathbf{K})^{-1}\mathbf{r}\mathbf{r}^T
  + \frac{2-\alpha}{2}(\mathbf{M}+\mathbf{K})^{-1}\mathbf{l}\mathbf{l}^T
  + \frac{\alpha}{2}e^{i\theta}(\mathbf{M}+\mathbf{K})^{-1}\mathbf{r}\mathbf{l}^T
  - \frac{2-\alpha}{2}e^{-i\theta}(\mathbf{M}+\mathbf{K})^{-1}\mathbf{l}\mathbf{r}^T.$$ -/
@[expose, nolint defsWithUnderscore]
def fdgBlochOp {p : ℕ} (B : PolyBasis p) (K : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ)
    (α θ : ℝ) : Matrix (Fin (p + 1)) (Fin (p + 1)) ℂ :=
  let MK := (realMatToComplex (B.massMatrix + K))⁻¹
  let MC := realMatToComplex B.massMatrix
  let DC := realMatToComplex B.derivMatrix
  let rC := realVecToComplex B.rightVec
  let lC := realVecToComplex B.leftVec
  MK * MC * DC
    - ((α / 2 : ℝ) : ℂ) • (MK * Matrix.vecMulVec rC rC)
    + (((2 - α) / 2 : ℝ) : ℂ) • (MK * Matrix.vecMulVec lC lC)
    + (((α / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) • (MK * Matrix.vecMulVec rC lC)
    - ((((2 - α) / 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))) •
        (MK * Matrix.vecMulVec lC rC)

lemma fdgBlochOp_def {p : ℕ} (B : PolyBasis p) (K : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ)
    (α θ : ℝ) :
    fdgBlochOp B K α θ =
      let MK := (realMatToComplex (B.massMatrix + K))⁻¹
      let MC := realMatToComplex B.massMatrix
      let DC := realMatToComplex B.derivMatrix
      let rC := realVecToComplex B.rightVec
      let lC := realVecToComplex B.leftVec
      MK * MC * DC
        - ((α / 2 : ℝ) : ℂ) • (MK * Matrix.vecMulVec rC rC)
        + (((2 - α) / 2 : ℝ) : ℂ) • (MK * Matrix.vecMulVec lC lC)
        + (((α / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) •
            (MK * Matrix.vecMulVec rC lC)
        - ((((2 - α) / 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))) •
            (MK * Matrix.vecMulVec lC rC) := rfl

/-- Spatial Bloch wave operator $\mathbf{H}_{FR}(\theta^h)$ for Flux Reconstruction (FR/EESFR)
schemes on unit-length elements (Eq. 39):
$$\mathbf{H}_{FR} = \mathbf{D}
  - \frac{\alpha}{2}(\mathbf{M}+\mathbf{Q})^{-1}\mathbf{r}\mathbf{r}^T
  + \frac{2-\alpha}{2}(\mathbf{M}+\mathbf{Q})^{-1}\mathbf{l}\mathbf{l}^T
  + \frac{\alpha}{2}e^{i\theta}(\mathbf{M}+\mathbf{Q})^{-1}\mathbf{r}\mathbf{l}^T
  - \frac{2-\alpha}{2}e^{-i\theta}(\mathbf{M}+\mathbf{Q})^{-1}\mathbf{l}\mathbf{r}^T.$$ -/
@[expose, nolint defsWithUnderscore]
def frBlochOp {p : ℕ} (B : PolyBasis p) (Q : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ)
    (α θ : ℝ) : Matrix (Fin (p + 1)) (Fin (p + 1)) ℂ :=
  let MQ := (realMatToComplex (B.massMatrix + Q))⁻¹
  let DC := realMatToComplex B.derivMatrix
  let rC := realVecToComplex B.rightVec
  let lC := realVecToComplex B.leftVec
  DC
    - ((α / 2 : ℝ) : ℂ) • (MQ * Matrix.vecMulVec rC rC)
    + (((2 - α) / 2 : ℝ) : ℂ) • (MQ * Matrix.vecMulVec lC lC)
    + (((α / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) • (MQ * Matrix.vecMulVec rC lC)
    - ((((2 - α) / 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))) •
        (MQ * Matrix.vecMulVec lC rC)

lemma frBlochOp_def {p : ℕ} (B : PolyBasis p) (Q : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ)
    (α θ : ℝ) :
    frBlochOp B Q α θ =
      let MQ := (realMatToComplex (B.massMatrix + Q))⁻¹
      let DC := realMatToComplex B.derivMatrix
      let rC := realVecToComplex B.rightVec
      let lC := realVecToComplex B.leftVec
      DC
        - ((α / 2 : ℝ) : ℂ) • (MQ * Matrix.vecMulVec rC rC)
        + (((2 - α) / 2 : ℝ) : ℂ) • (MQ * Matrix.vecMulVec lC lC)
        + (((α / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) •
            (MQ * Matrix.vecMulVec rC lC)
        - ((((2 - α) / 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))) •
            (MQ * Matrix.vecMulVec lC rC) := rfl

/-- Numerical temporal frequency relation
$I \omega^h \hat{\mathbf{v}} = 2 \mathbf{H} \hat{\mathbf{v}}$ (Eq. 40), formulated as
$I \omega^h$ being an eigenvalue of $2 \mathbf{H}$. -/
@[expose, nolint defsWithUnderscore]
def IsNumericalFreq {p : ℕ} (H : Matrix (Fin (p + 1)) (Fin (p + 1)) ℂ) (ω : ℂ) : Prop :=
  Module.End.HasEigenvalue (Matrix.toLin' ((2 : ℂ) • H)) (Complex.I * ω)

lemma isNumericalFreq_def {p : ℕ} (H : Matrix (Fin (p + 1)) (Fin (p + 1)) ℂ) (ω : ℂ) :
    IsNumericalFreq H ω ↔
      Module.End.HasEigenvalue (Matrix.toLin' ((2 : ℂ) • H)) (Complex.I * ω) := Iff.rfl

theorem isNumericalFreq_iff {p : ℕ} (H : Matrix (Fin (p + 1)) (Fin (p + 1)) ℂ) (ω : ℂ) :
    IsNumericalFreq H ω ↔
      ∃ v : Fin (p + 1) → ℂ, v ≠ 0 ∧ (2 : ℂ) • H.mulVec v = (Complex.I * ω) • v := by
  rw [isNumericalFreq_def]
  constructor
  · intro h
    rcases h.exists_hasEigenvector with ⟨v, hv_eq, hv_ne⟩
    refine ⟨v, hv_ne, ?_⟩
    simpa [Matrix.toLin'_apply, Matrix.smul_mulVec] using hv_eq
  · rintro ⟨v, hv_ne, hv_eq⟩
    refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, hv_ne⟩
    simpa [Matrix.toLin'_apply, Matrix.smul_mulVec] using hv_eq

/-! ## Basis Invariance of the Bloch Operators (Section 4) -/

private lemma inv_conj_transpose_of_isUnit_det {n : Type*} [DecidableEq n] [Fintype n]
    {S A : Matrix n n ℂ} (hS : IsUnit S.det) (hA : IsUnit A.det) :
    (S * A * Sᵀ)⁻¹ = Sᵀ⁻¹ * A⁻¹ * S⁻¹ := by
  have hST : IsUnit Sᵀ.det := by simpa [Matrix.det_transpose] using hS
  apply Matrix.inv_eq_right_inv
  calc (S * A * Sᵀ) * (Sᵀ⁻¹ * A⁻¹ * S⁻¹)
      = S * A * (Sᵀ * Sᵀ⁻¹) * A⁻¹ * S⁻¹ := by simp only [Matrix.mul_assoc]
    _ = S * (A * A⁻¹) * S⁻¹ := by
        rw [Matrix.mul_nonsing_inv _ hST, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = S * S⁻¹ := by rw [Matrix.mul_nonsing_inv _ hA, Matrix.mul_one]
    _ = 1 := Matrix.mul_nonsing_inv _ hS

/-- Basis transformation law for $\mathbf{H}_{FDG}$: under $\tilde{\bm{\chi}} = \mathbf{T}\bm{\chi}$
and $\tilde{\mathbf{K}} = \mathbf{T}\mathbf{K}\mathbf{T}^T$, $\tilde{\mathbf{H}}_{FDG} =
\mathbf{T}^{-T} \mathbf{H}_{FDG} \mathbf{T}^T$. -/
theorem fdgBlochOp_transform {p : ℕ} (B : PolyBasis p)
    (T K : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ)
    (hT : IsUnit T.det) (hMK : IsUnit (B.massMatrix + K).det) (α θ : ℝ) :
    fdgBlochOp (B.transform T hT) (T * K * Tᵀ) α θ =
      (realMatToComplex T)ᵀ⁻¹ * fdgBlochOp B K α θ * (realMatToComplex T)ᵀ := by
  let S := realMatToComplex T
  let MK := (realMatToComplex (B.massMatrix + K))⁻¹
  let MC := realMatToComplex B.massMatrix
  let DC := realMatToComplex B.derivMatrix
  let rC := realVecToComplex B.rightVec
  let lC := realVecToComplex B.leftVec
  have hS : IsUnit S.det := realMatToComplex_isUnit_det hT
  have hST : IsUnit Sᵀ.det := by simpa [Matrix.det_transpose] using hS
  have hMK_C : IsUnit (realMatToComplex (B.massMatrix + K)).det :=
    realMatToComplex_isUnit_det hMK
  have hMK_tilde :
      (realMatToComplex ((B.transform T hT).massMatrix + T * K * Tᵀ))⁻¹ =
        Sᵀ⁻¹ * MK * S⁻¹ := by
    have hsum :
        (B.transform T hT).massMatrix + T * K * Tᵀ = T * (B.massMatrix + K) * Tᵀ := by
      rw [B.transform_massMatrix]
      simp only [Matrix.mul_add, Matrix.add_mul]
    rw [hsum, realMatToComplex_mul, realMatToComplex_mul, realMatToComplex_transpose]
    exact inv_conj_transpose_of_isUnit_det hS hMK_C
  have hMC_tilde : realMatToComplex (B.transform T hT).massMatrix = S * MC * Sᵀ := by
    rw [B.transform_massMatrix, realMatToComplex_mul, realMatToComplex_mul,
      realMatToComplex_transpose]
  have hDC_tilde : realMatToComplex (B.transform T hT).derivMatrix = Sᵀ⁻¹ * DC * Sᵀ := by
    rw [B.transform_derivMatrix, realMatToComplex_mul, realMatToComplex_mul,
      realMatToComplex_transpose, realMatToComplex_transpose,
      ← realMatToComplex_inv (A := T) hT, inv_transpose_eq_transpose_inv hS]
  have hr_tilde : realVecToComplex (B.transform T hT).rightVec = S.mulVec rC := by
    rw [B.transform_rightVec, ← realMatToComplex_mulVec]
  have hl_tilde : realVecToComplex (B.transform T hT).leftVec = S.mulVec lC := by
    rw [B.transform_leftVec, ← realMatToComplex_mulVec]
  have hterm_vol :
      (Sᵀ⁻¹ * MK * S⁻¹) * (S * MC * Sᵀ) * (Sᵀ⁻¹ * DC * Sᵀ) =
        Sᵀ⁻¹ * (MK * MC * DC) * Sᵀ := by
    calc (Sᵀ⁻¹ * MK * S⁻¹) * (S * MC * Sᵀ) * (Sᵀ⁻¹ * DC * Sᵀ)
        = Sᵀ⁻¹ * MK * (S⁻¹ * S) * MC * (Sᵀ * Sᵀ⁻¹) * DC * Sᵀ := by
            simp only [Matrix.mul_assoc]
      _ = Sᵀ⁻¹ * (MK * MC * DC) * Sᵀ := by
            rw [Matrix.nonsing_inv_mul _ hS, Matrix.mul_one,
              Matrix.mul_nonsing_inv _ hST, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
  have hterm_bdry : ∀ u v : Fin (p + 1) → ℂ,
      (Sᵀ⁻¹ * MK * S⁻¹) * Matrix.vecMulVec (S.mulVec u) (S.mulVec v) =
        Sᵀ⁻¹ * (MK * Matrix.vecMulVec u v) * Sᵀ := by
    intro u v
    rw [vecMulVec_mulVec_left_right]
    calc (Sᵀ⁻¹ * MK * S⁻¹) * (S * Matrix.vecMulVec u v * Sᵀ)
        = Sᵀ⁻¹ * MK * (S⁻¹ * S) * Matrix.vecMulVec u v * Sᵀ := by
            simp only [Matrix.mul_assoc]
      _ = Sᵀ⁻¹ * (MK * Matrix.vecMulVec u v) * Sᵀ := by
            rw [Matrix.nonsing_inv_mul _ hS, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
  rw [fdgBlochOp_def, fdgBlochOp_def]
  dsimp only
  rw [hMK_tilde, hMC_tilde, hDC_tilde, hr_tilde, hl_tilde, hterm_vol,
    hterm_bdry rC rC, hterm_bdry lC lC, hterm_bdry rC lC, hterm_bdry lC rC]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul]
  rfl

/-- Basis transformation law for $\mathbf{H}_{FR}$: under $\tilde{\bm{\chi}} = \mathbf{T}\bm{\chi}$
and $\tilde{\mathbf{Q}} = \mathbf{T}\mathbf{Q}\mathbf{T}^T$, $\tilde{\mathbf{H}}_{FR} =
\mathbf{T}^{-T} \mathbf{H}_{FR} \mathbf{T}^T$. -/
theorem frBlochOp_transform {p : ℕ} (B : PolyBasis p)
    (T Q : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ)
    (hT : IsUnit T.det) (hMQ : IsUnit (B.massMatrix + Q).det) (α θ : ℝ) :
    frBlochOp (B.transform T hT) (T * Q * Tᵀ) α θ =
      (realMatToComplex T)ᵀ⁻¹ * frBlochOp B Q α θ * (realMatToComplex T)ᵀ := by
  let S := realMatToComplex T
  let MQ := (realMatToComplex (B.massMatrix + Q))⁻¹
  let DC := realMatToComplex B.derivMatrix
  let rC := realVecToComplex B.rightVec
  let lC := realVecToComplex B.leftVec
  have hS : IsUnit S.det := realMatToComplex_isUnit_det hT
  have hMQ_C : IsUnit (realMatToComplex (B.massMatrix + Q)).det :=
    realMatToComplex_isUnit_det hMQ
  have hMQ_tilde :
      (realMatToComplex ((B.transform T hT).massMatrix + T * Q * Tᵀ))⁻¹ =
        Sᵀ⁻¹ * MQ * S⁻¹ := by
    have hsum :
        (B.transform T hT).massMatrix + T * Q * Tᵀ = T * (B.massMatrix + Q) * Tᵀ := by
      rw [B.transform_massMatrix]
      simp only [Matrix.mul_add, Matrix.add_mul]
    rw [hsum, realMatToComplex_mul, realMatToComplex_mul, realMatToComplex_transpose]
    exact inv_conj_transpose_of_isUnit_det hS hMQ_C
  have hDC_tilde : realMatToComplex (B.transform T hT).derivMatrix = Sᵀ⁻¹ * DC * Sᵀ := by
    rw [B.transform_derivMatrix, realMatToComplex_mul, realMatToComplex_mul,
      realMatToComplex_transpose, realMatToComplex_transpose,
      ← realMatToComplex_inv (A := T) hT, inv_transpose_eq_transpose_inv hS]
  have hr_tilde : realVecToComplex (B.transform T hT).rightVec = S.mulVec rC := by
    rw [B.transform_rightVec, ← realMatToComplex_mulVec]
  have hl_tilde : realVecToComplex (B.transform T hT).leftVec = S.mulVec lC := by
    rw [B.transform_leftVec, ← realMatToComplex_mulVec]
  have hterm_bdry : ∀ u v : Fin (p + 1) → ℂ,
      (Sᵀ⁻¹ * MQ * S⁻¹) * Matrix.vecMulVec (S.mulVec u) (S.mulVec v) =
        Sᵀ⁻¹ * (MQ * Matrix.vecMulVec u v) * Sᵀ := by
    intro u v
    rw [vecMulVec_mulVec_left_right]
    calc (Sᵀ⁻¹ * MQ * S⁻¹) * (S * Matrix.vecMulVec u v * Sᵀ)
        = Sᵀ⁻¹ * MQ * (S⁻¹ * S) * Matrix.vecMulVec u v * Sᵀ := by
            simp only [Matrix.mul_assoc]
      _ = Sᵀ⁻¹ * (MQ * Matrix.vecMulVec u v) * Sᵀ := by
            rw [Matrix.nonsing_inv_mul _ hS, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
  rw [frBlochOp_def, frBlochOp_def]
  dsimp only
  rw [hMQ_tilde, hDC_tilde, hr_tilde, hl_tilde,
    hterm_bdry rC rC, hterm_bdry lC lC, hterm_bdry rC lC, hterm_bdry lC rC]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul]
  rfl

private lemma hasEigenvalue_toLin'_iff {n : Type*} [DecidableEq n] [Fintype n]
    (H : Matrix n n ℂ) (μ : ℂ) :
    Module.End.HasEigenvalue (Matrix.toLin' H) μ ↔
      ∃ v : n → ℂ, v ≠ 0 ∧ H.mulVec v = μ • v := by
  constructor
  · intro h
    rcases h.exists_hasEigenvector with ⟨v, hv_eq, hv_ne⟩
    refine ⟨v, hv_ne, ?_⟩
    simpa [Matrix.toLin'_apply] using hv_eq
  · rintro ⟨v, hv_ne, hv_eq⟩
    refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, hv_ne⟩
    simpa [Matrix.toLin'_apply] using hv_eq

private theorem hasEigenvalue_inv_mul_mul_iff {n : Type*} [DecidableEq n] [Fintype n]
    {P H : Matrix n n ℂ} (hP : IsUnit P.det) (μ : ℂ) :
    Module.End.HasEigenvalue (Matrix.toLin' (P⁻¹ * H * P)) μ ↔
      Module.End.HasEigenvalue (Matrix.toLin' H) μ := by
  rw [hasEigenvalue_toLin'_iff, hasEigenvalue_toLin'_iff]
  constructor
  · rintro ⟨w, hw_ne, hmul⟩
    have hv_ne : P.mulVec w ≠ 0 := by
      intro h0
      apply hw_ne
      have h1 := congr_arg P⁻¹.mulVec h0
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hP, Matrix.one_mulVec,
        Matrix.mulVec_zero] at h1
      exact h1
    have hv_eq : H.mulVec (P.mulVec w) = μ • P.mulVec w := by
      calc H.mulVec (P.mulVec w)
          = (1 * H * P).mulVec w := by rw [Matrix.one_mul, Matrix.mulVec_mulVec]
        _ = ((P * P⁻¹) * H * P).mulVec w := by rw [Matrix.mul_nonsing_inv _ hP]
        _ = P.mulVec ((P⁻¹ * H * P).mulVec w) := by
              simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
        _ = P.mulVec (μ • w) := by rw [hmul]
        _ = μ • P.mulVec w := Matrix.mulVec_smul P μ w
    exact ⟨P.mulVec w, hv_ne, hv_eq⟩
  · rintro ⟨v, hv_ne, hmul⟩
    have hw_ne : P⁻¹.mulVec v ≠ 0 := by
      intro h0
      apply hv_ne
      have h1 := congr_arg P.mulVec h0
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hP, Matrix.one_mulVec,
        Matrix.mulVec_zero] at h1
      exact h1
    have hw_eq : (P⁻¹ * H * P).mulVec (P⁻¹.mulVec v) = μ • P⁻¹.mulVec v := by
      calc (P⁻¹ * H * P).mulVec (P⁻¹.mulVec v)
          = (P⁻¹ * H * (P * P⁻¹)).mulVec v := by
              simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
        _ = (P⁻¹ * H * 1).mulVec v := by rw [Matrix.mul_nonsing_inv _ hP]
        _ = P⁻¹.mulVec (H.mulVec v) := by rw [Matrix.mul_one, ← Matrix.mulVec_mulVec]
        _ = P⁻¹.mulVec (μ • v) := by rw [hmul]
        _ = μ • P⁻¹.mulVec v := Matrix.mulVec_smul P⁻¹ μ v
    exact ⟨P⁻¹.mulVec v, hw_ne, hw_eq⟩

/-- Eigenvalues of $\mathbf{H}_{FDG}(\theta^h)$ are invariant under invertible basis
transformations $\tilde{\bm{\chi}} = \mathbf{T}\bm{\chi}$. -/
theorem hasEigenvalue_fdgBlochOp_transform {p : ℕ} (B : PolyBasis p)
    (T K : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ)
    (hT : IsUnit T.det) (hMK : IsUnit (B.massMatrix + K).det) (α θ : ℝ) (μ : ℂ) :
    Module.End.HasEigenvalue
        (Matrix.toLin' (fdgBlochOp (B.transform T hT) (T * K * Tᵀ) α θ)) μ ↔
      Module.End.HasEigenvalue (Matrix.toLin' (fdgBlochOp B K α θ)) μ := by
  have hST : IsUnit (realMatToComplex T)ᵀ.det := by
    simpa [Matrix.det_transpose] using realMatToComplex_isUnit_det hT
  rw [fdgBlochOp_transform B T K hT hMK α θ]
  exact hasEigenvalue_inv_mul_mul_iff hST μ

/-- Eigenvalues of $\mathbf{H}_{FR}(\theta^h)$ are invariant under invertible basis
transformations $\tilde{\bm{\chi}} = \mathbf{T}\bm{\chi}$. -/
theorem hasEigenvalue_frBlochOp_transform {p : ℕ} (B : PolyBasis p)
    (T Q : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ)
    (hT : IsUnit T.det) (hMQ : IsUnit (B.massMatrix + Q).det) (α θ : ℝ) (μ : ℂ) :
    Module.End.HasEigenvalue
        (Matrix.toLin' (frBlochOp (B.transform T hT) (T * Q * Tᵀ) α θ)) μ ↔
      Module.End.HasEigenvalue (Matrix.toLin' (frBlochOp B Q α θ)) μ := by
  have hST : IsUnit (realMatToComplex T)ᵀ.det := by
    simpa [Matrix.det_transpose] using realMatToComplex_isUnit_det hT
  rw [frBlochOp_transform B T Q hT hMQ α θ]
  exact hasEigenvalue_inv_mul_mul_iff hST μ

/-! ## Pure Dissipativity ($\mathrm{Im}(\omega^h) \le 0$, Section 5.1) -/

private lemma boundary_dissipation_algebra (zR zL : ℂ) (α θ : ℝ) :
    ((star zR * zR).re - (star zL * zL).re) / 2
      - (α / 2) * (star zR * zR).re
      + ((2 - α) / 2) * (star zL * zL).re
      + (((α / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) * (star zR * zL)).re
      - ((((2 - α) / 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)) * (star zL * zR)).re =
    ((1 - α) / 2) * ‖zR - Complex.exp (Complex.I * (θ : ℂ)) * zL‖ ^ 2 := by
  set e : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have he_norm : ‖e‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  have he_inv : Complex.exp (-Complex.I * (θ : ℂ)) = star e := by
    have hconj : star e = Complex.exp (star (Complex.I * (θ : ℂ))) :=
      (Complex.exp_conj (Complex.I * (θ : ℂ))).symm
    rw [hconj]
    congr 1
    simp
  have hcross1 :
      (((α / 2 : ℝ) : ℂ) * e * (star zR * zL)).re =
        (α / 2) * (star zR * (e * zL)).re := by
    have hmul : ((α / 2 : ℝ) : ℂ) * e * (star zR * zL) =
        ((α / 2 : ℝ) : ℂ) * (star zR * (e * zL)) := by ring
    rw [hmul, Complex.re_ofReal_mul]
  have hcross2 :
      ((((2 - α) / 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)) * (star zL * zR)).re =
        ((2 - α) / 2) * (star zR * (e * zL)).re := by
    have hmul : (((2 - α) / 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)) * (star zL * zR) =
        (((2 - α) / 2 : ℝ) : ℂ) * (star (star zR * (e * zL))) := by
      rw [he_inv]
      simp only [star_mul, star_star]
      ring
    rw [hmul, Complex.re_ofReal_mul, Complex.star_def, Complex.conj_re]
  have hnorm_zR : (star zR * zR).re = ‖zR‖ ^ 2 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hnorm_zL : (star zL * zL).re = ‖zL‖ ^ 2 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hnorm_ezL : ‖e * zL‖ ^ 2 = ‖zL‖ ^ 2 := by
    rw [norm_mul, he_norm, one_mul]
  have hnorm_sub :
      ‖zR - e * zL‖ ^ 2 = ‖zR‖ ^ 2 + ‖e * zL‖ ^ 2 - 2 * (star zR * (e * zL)).re := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im, Complex.mul_re]
    ring
  rw [hcross1, hcross2, hnorm_zR, hnorm_zL, hnorm_sub, hnorm_ezL]
  ring

/-- Exact Hermitian dissipation identity for $\mathbf{H}_{FDG}(\theta^h)$:
$$\mathrm{Re}(\mathbf{v}^* (\mathbf{M} + \mathbf{K}) \mathbf{H}_{FDG}(\theta^h) \mathbf{v})
  = \frac{1 - \alpha}{2} \left\| \mathbf{r} \cdot \mathbf{v} -
    e^{i\theta^h} \mathbf{l} \cdot \mathbf{v} \right\|^2.$$ -/
theorem re_star_mulVec_fdgBlochOp {p : ℕ} (B : PolyBasis p)
    (K : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ)
    (hMK : (B.massMatrix + K).PosDef) (α θ : ℝ) (v : Fin (p + 1) → ℂ) :
    (star v ⬝ᵥ (realMatToComplex (B.massMatrix + K)).mulVec
      ((fdgBlochOp B K α θ).mulVec v)).re =
      ((1 - α) / 2) *
        ‖realVecToComplex B.rightVec ⬝ᵥ v -
          Complex.exp (Complex.I * (θ : ℂ)) * (realVecToComplex B.leftVec ⬝ᵥ v)‖ ^ 2 := by
  have hMK_unit : IsUnit (realMatToComplex (B.massMatrix + K)).det :=
    realMatToComplex_isUnit_det hMK.det_pos.ne'.isUnit
  have hA_mul_H :
      realMatToComplex (B.massMatrix + K) * fdgBlochOp B K α θ =
        realMatToComplex B.massMatrix * realMatToComplex B.derivMatrix
          - ((α / 2 : ℝ) : ℂ) •
              Matrix.vecMulVec (realVecToComplex B.rightVec) (realVecToComplex B.rightVec)
          + (((2 - α) / 2 : ℝ) : ℂ) •
              Matrix.vecMulVec (realVecToComplex B.leftVec) (realVecToComplex B.leftVec)
          + (((α / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) •
              Matrix.vecMulVec (realVecToComplex B.rightVec) (realVecToComplex B.leftVec)
          - ((((2 - α) / 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))) •
              Matrix.vecMulVec (realVecToComplex B.leftVec) (realVecToComplex B.rightVec) := by
    rw [fdgBlochOp_def]
    dsimp only
    simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hMK_unit, Matrix.one_mul]
  rw [Matrix.mulVec_mulVec, hA_mul_H]
  simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
    dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul,
    Complex.sub_re, Complex.add_re]
  have hsbp :
      (star v ⬝ᵥ (realMatToComplex B.massMatrix * realMatToComplex B.derivMatrix).mulVec v).re =
        ((star (realVecToComplex B.rightVec ⬝ᵥ v) * (realVecToComplex B.rightVec ⬝ᵥ v)).re -
          (star (realVecToComplex B.leftVec ⬝ᵥ v) *
            (realVecToComplex B.leftVec ⬝ᵥ v)).re) / 2 := by
    have h2 := two_mul_re_star_mulVec_realMatToComplex (B.massMatrix * B.derivMatrix) v
    rw [B.massMatrix_mul_derivMatrix_sbp, realMatToComplex_sub,
      ← realVecToComplex_vecMulVec, ← realVecToComplex_vecMulVec,
      Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re,
      star_dotProduct_vecMulVec_real, star_dotProduct_vecMulVec_real] at h2
    rw [← realMatToComplex_mul]
    linarith
  rw [hsbp,
    star_dotProduct_vecMulVec_real, star_dotProduct_vecMulVec_real,
    star_dotProduct_vecMulVec_real, star_dotProduct_vecMulVec_real,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  exact boundary_dissipation_algebra
    (realVecToComplex B.rightVec ⬝ᵥ v) (realVecToComplex B.leftVec ⬝ᵥ v) α θ

/-- Pure dissipativity of FDG/SSDG schemes (Section 5.1): if $\mathbf{M} + \mathbf{K} \succ 0$
and $\alpha \le 1$, then every numerical frequency $\omega^h$ of $\mathbf{H}_{FDG}(\theta^h)$
satisfies $\mathrm{Im}(\omega^h) \le 0$. -/
theorem fdgBlochOp_purely_dissipative {p : ℕ} (B : PolyBasis p)
    (K : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ)
    (hMK : (B.massMatrix + K).PosDef) {α : ℝ} (hα : α ≤ 1) (θ : ℝ) {ω : ℂ}
    (hω : IsNumericalFreq (fdgBlochOp B K α θ) ω) :
    ω.im ≤ 0 := by
  rcases (isNumericalFreq_iff (fdgBlochOp B K α θ) ω).mp hω with ⟨v, hv_ne, hv_eq⟩
  have hmul : (fdgBlochOp B K α θ).mulVec v = ((Complex.I * ω) / 2) • v := by
    have h1 := congr_arg (fun u : Fin (p + 1) → ℂ => ((1 / 2 : ℝ) : ℂ) • u) hv_eq
    rw [smul_smul, smul_smul] at h1
    have hc1 : ((1 / 2 : ℝ) : ℂ) * 2 = 1 := by norm_num
    have hc2 : ((1 / 2 : ℝ) : ℂ) * (Complex.I * ω) = (Complex.I * ω) / 2 := by
      push_cast; ring
    rw [hc1, one_smul, hc2] at h1
    exact h1
  set A := realMatToComplex (B.massMatrix + K)
  set q : ℂ := star v ⬝ᵥ A.mulVec v
  have hq_im : q.im = 0 := star_mulVec_realMatToComplex_isSymm_im hMK.1 v
  have hq_re_pos : 0 < q.re := star_mulVec_realMatToComplex_posDef_re_pos hMK hv_ne
  have hlhs :
      (star v ⬝ᵥ A.mulVec ((fdgBlochOp B K α θ).mulVec v)).re = (-ω.im / 2) * q.re := by
    rw [hmul, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, Complex.mul_re]
    change (((Complex.I * ω) / 2).re * q.re - ((Complex.I * ω) / 2).im * q.im) = (-ω.im / 2) * q.re
    rw [hq_im]
    simp [div_eq_mul_inv]
  have hrhs_nonneg :
      0 ≤ ((1 - α) / 2) *
        ‖realVecToComplex B.rightVec ⬝ᵥ v -
          Complex.exp (Complex.I * (θ : ℂ)) * (realVecToComplex B.leftVec ⬝ᵥ v)‖ ^ 2 := by
    have h1α : 0 ≤ (1 - α) / 2 := by linarith
    exact mul_nonneg h1α (sq_nonneg _)
  have hcomb : 0 ≤ (-ω.im / 2) * q.re := by
    rw [← hlhs, re_star_mulVec_fdgBlochOp B K hMK α θ v]
    exact hrhs_nonneg
  nlinarith

/-- Exact Hermitian dissipation identity for $\mathbf{H}_{FR}(\theta^h)$ when $\mathbf{Q}\mathbf{D}$
is skew-symmetric ($\mathbf{Q}\mathbf{D} + (\mathbf{Q}\mathbf{D})^T = 0$):
$$\mathrm{Re}(\mathbf{v}^* (\mathbf{M} + \mathbf{Q}) \mathbf{H}_{FR}(\theta^h) \mathbf{v})
  = \frac{1 - \alpha}{2} \left\| \mathbf{r} \cdot \mathbf{v} -
    e^{i\theta^h} \mathbf{l} \cdot \mathbf{v} \right\|^2.$$ -/
theorem re_star_mulVec_frBlochOp {p : ℕ} (B : PolyBasis p)
    (Q : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ)
    (hMQ : (B.massMatrix + Q).PosDef)
    (hQD : Q * B.derivMatrix + B.derivMatrixᵀ * Qᵀ = 0)
    (α θ : ℝ) (v : Fin (p + 1) → ℂ) :
    (star v ⬝ᵥ (realMatToComplex (B.massMatrix + Q)).mulVec
      ((frBlochOp B Q α θ).mulVec v)).re =
      ((1 - α) / 2) *
        ‖realVecToComplex B.rightVec ⬝ᵥ v -
          Complex.exp (Complex.I * (θ : ℂ)) * (realVecToComplex B.leftVec ⬝ᵥ v)‖ ^ 2 := by
  have hMQ_unit : IsUnit (realMatToComplex (B.massMatrix + Q)).det :=
    realMatToComplex_isUnit_det hMQ.det_pos.ne'.isUnit
  have hA_mul_H :
      realMatToComplex (B.massMatrix + Q) * frBlochOp B Q α θ =
        realMatToComplex B.massMatrix * realMatToComplex B.derivMatrix
          + realMatToComplex Q * realMatToComplex B.derivMatrix
          - ((α / 2 : ℝ) : ℂ) •
              Matrix.vecMulVec (realVecToComplex B.rightVec) (realVecToComplex B.rightVec)
          + (((2 - α) / 2 : ℝ) : ℂ) •
              Matrix.vecMulVec (realVecToComplex B.leftVec) (realVecToComplex B.leftVec)
          + (((α / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) •
              Matrix.vecMulVec (realVecToComplex B.rightVec) (realVecToComplex B.leftVec)
          - ((((2 - α) / 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))) •
              Matrix.vecMulVec (realVecToComplex B.leftVec) (realVecToComplex B.rightVec) := by
    rw [frBlochOp_def]
    dsimp only
    have hsplit :
        realMatToComplex (B.massMatrix + Q) * realMatToComplex B.derivMatrix =
          realMatToComplex B.massMatrix * realMatToComplex B.derivMatrix +
            realMatToComplex Q * realMatToComplex B.derivMatrix := by
      rw [realMatToComplex_add, Matrix.add_mul]
    simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hMQ_unit, Matrix.one_mul, hsplit]
  rw [Matrix.mulVec_mulVec, hA_mul_H]
  simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
    dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul,
    Complex.sub_re, Complex.add_re]
  have hQD_zero :
      (star v ⬝ᵥ (realMatToComplex Q * realMatToComplex B.derivMatrix).mulVec v).re = 0 := by
    rw [← realMatToComplex_mul]
    have h2 := two_mul_re_star_mulVec_realMatToComplex (Q * B.derivMatrix) v
    rw [Matrix.transpose_mul, hQD] at h2
    have hzero_mat : realMatToComplex (0 : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) = 0 := by
      ext i j; simp
    rw [hzero_mat, Matrix.zero_mulVec, dotProduct_zero, Complex.zero_re] at h2
    linarith
  have hsbp :
      (star v ⬝ᵥ (realMatToComplex B.massMatrix * realMatToComplex B.derivMatrix).mulVec v).re =
        ((star (realVecToComplex B.rightVec ⬝ᵥ v) * (realVecToComplex B.rightVec ⬝ᵥ v)).re -
          (star (realVecToComplex B.leftVec ⬝ᵥ v) *
            (realVecToComplex B.leftVec ⬝ᵥ v)).re) / 2 := by
    have h2 := two_mul_re_star_mulVec_realMatToComplex (B.massMatrix * B.derivMatrix) v
    rw [B.massMatrix_mul_derivMatrix_sbp, realMatToComplex_sub,
      ← realVecToComplex_vecMulVec, ← realVecToComplex_vecMulVec,
      Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re,
      star_dotProduct_vecMulVec_real, star_dotProduct_vecMulVec_real] at h2
    rw [← realMatToComplex_mul]
    linarith
  rw [hsbp, hQD_zero, add_zero,
    star_dotProduct_vecMulVec_real, star_dotProduct_vecMulVec_real,
    star_dotProduct_vecMulVec_real, star_dotProduct_vecMulVec_real,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  exact boundary_dissipation_algebra
    (realVecToComplex B.rightVec ⬝ᵥ v) (realVecToComplex B.leftVec ⬝ᵥ v) α θ

/-- Pure dissipativity of FR/EESFR schemes (Section 5.1): if $\mathbf{M} + \mathbf{Q} \succ 0$,
$\mathbf{Q}\mathbf{D} + (\mathbf{Q}\mathbf{D})^T = 0$, and $\alpha \le 1$, then every numerical
frequency $\omega^h$ of $\mathbf{H}_{FR}(\theta^h)$ satisfies $\mathrm{Im}(\omega^h) \le 0$. -/
theorem frBlochOp_purely_dissipative {p : ℕ} (B : PolyBasis p)
    (Q : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ)
    (hMQ : (B.massMatrix + Q).PosDef)
    (hQD : Q * B.derivMatrix + B.derivMatrixᵀ * Qᵀ = 0)
    {α : ℝ} (hα : α ≤ 1) (θ : ℝ) {ω : ℂ}
    (hω : IsNumericalFreq (frBlochOp B Q α θ) ω) :
    ω.im ≤ 0 := by
  rcases (isNumericalFreq_iff (frBlochOp B Q α θ) ω).mp hω with ⟨v, hv_ne, hv_eq⟩
  have hmul : (frBlochOp B Q α θ).mulVec v = ((Complex.I * ω) / 2) • v := by
    have h1 := congr_arg (fun u : Fin (p + 1) → ℂ => ((1 / 2 : ℝ) : ℂ) • u) hv_eq
    rw [smul_smul, smul_smul] at h1
    have hc1 : ((1 / 2 : ℝ) : ℂ) * 2 = 1 := by norm_num
    have hc2 : ((1 / 2 : ℝ) : ℂ) * (Complex.I * ω) = (Complex.I * ω) / 2 := by
      push_cast; ring
    rw [hc1, one_smul, hc2] at h1
    exact h1
  set A := realMatToComplex (B.massMatrix + Q)
  set q : ℂ := star v ⬝ᵥ A.mulVec v
  have hq_im : q.im = 0 := star_mulVec_realMatToComplex_isSymm_im hMQ.1 v
  have hq_re_pos : 0 < q.re := star_mulVec_realMatToComplex_posDef_re_pos hMQ hv_ne
  have hlhs :
      (star v ⬝ᵥ A.mulVec ((frBlochOp B Q α θ).mulVec v)).re = (-ω.im / 2) * q.re := by
    rw [hmul, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, Complex.mul_re]
    change (((Complex.I * ω) / 2).re * q.re - ((Complex.I * ω) / 2).im * q.im) = (-ω.im / 2) * q.re
    rw [hq_im]
    simp [div_eq_mul_inv]
  have hrhs_nonneg :
      0 ≤ ((1 - α) / 2) *
        ‖realVecToComplex B.rightVec ⬝ᵥ v -
          Complex.exp (Complex.I * (θ : ℂ)) * (realVecToComplex B.leftVec ⬝ᵥ v)‖ ^ 2 := by
    have h1α : 0 ≤ (1 - α) / 2 := by linarith
    exact mul_nonneg h1α (sq_nonneg _)
  have hcomb : 0 ≤ (-ω.im / 2) * q.re := by
    rw [← hlhs, re_star_mulVec_frBlochOp B Q hMQ hQD α θ v]
    exact hrhs_nonneg
  nlinarith

/-! ## Spectral Error and Spectral Order of Accuracy (Equations (41)–(42)) -/

/-- Combined spectral error $E_T(\theta^h) := |\omega^h(\theta^h) - \theta^h|$ comparing the
numerical frequency $\omega^h$ against the exact advection frequency $\omega(\theta) = \theta$
(Eq. 41). -/
@[expose, nolint defsWithUnderscore]
def spectralError (ω_num : ℝ → ℂ) (θ : ℝ) : ℝ :=
  ‖ω_num θ - (θ : ℂ)‖

lemma spectralError_def (ω_num : ℝ → ℂ) (θ : ℝ) :
    spectralError ω_num θ = ‖ω_num θ - (θ : ℂ)‖ := rfl

lemma spectralError_nonneg (ω_num : ℝ → ℂ) (θ : ℝ) :
    0 ≤ spectralError ω_num θ :=
  norm_nonneg _

/-- Spectral order of accuracy
$A_T := \frac{\ln E_T(\theta_R^h) - \ln E_T(\theta_R^h / 2)}{\ln 2} - 1$
at a well-resolved reference wavenumber $\theta_R^h$ (Eq. 42). -/
@[expose, nolint defsWithUnderscore]
def spectralOrderOfAccuracy (ω_num : ℝ → ℂ) (θ_R : ℝ) : ℝ :=
  (Real.log (spectralError ω_num θ_R) - Real.log (spectralError ω_num (θ_R / 2))) / Real.log 2 - 1

lemma spectralOrderOfAccuracy_def (ω_num : ℝ → ℂ) (θ_R : ℝ) :
    spectralOrderOfAccuracy ω_num θ_R =
      (Real.log (spectralError ω_num θ_R) - Real.log (spectralError ω_num (θ_R / 2))) /
        Real.log 2 - 1 := rfl

/-- Scaling consistency of the spectral order of accuracy: if $E_T(\theta) = C |\theta|^{q + 1}$
for all $\theta > 0$ with $C > 0$, then $A_T(\theta_R) = q$ for every $\theta_R > 0$. -/
theorem spectralOrderOfAccuracy_eq_of_power_law (ω_num : ℝ → ℂ) {C q θ_R : ℝ}
    (hC : 0 < C) (hθ : 0 < θ_R)
    (hpow : ∀ θ : ℝ, 0 < θ → spectralError ω_num θ = C * |θ| ^ (q + 1)) :
    spectralOrderOfAccuracy ω_num θ_R = q := by
  have hθ2 : 0 < θ_R / 2 := half_pos hθ
  have h1 : spectralError ω_num θ_R = C * θ_R ^ (q + 1) := by
    rw [hpow θ_R hθ, abs_of_pos hθ]
  have h2 : spectralError ω_num (θ_R / 2) = C * (θ_R / 2) ^ (q + 1) := by
    rw [hpow (θ_R / 2) hθ2, abs_of_pos hθ2]
  have hlog2 : Real.log 2 ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  rw [spectralOrderOfAccuracy_def, h1, h2,
    Real.log_mul hC.ne' (Real.rpow_pos_of_pos hθ _).ne',
    Real.log_mul hC.ne' (Real.rpow_pos_of_pos hθ2 _).ne',
    Real.log_rpow hθ, Real.log_rpow hθ2, Real.log_div hθ.ne' (by norm_num)]
  field_simp [hlog2]
  ring

/-! ## Runge–Kutta Amplification Matrices and CFL Stability (Equations (43)–(47)) -/

/-- Stability polynomial $P_{RK33}(z) = 1 + z + \frac{1}{2!} z^2 + \frac{1}{3!} z^3$ of the
three-stage third-order Runge–Kutta scheme (Eq. 45). -/
@[expose, nolint defsWithUnderscore]
def rk33Poly : Polynomial ℂ :=
  1 + Polynomial.X + Polynomial.C (1 / 2 : ℂ) * Polynomial.X ^ 2 +
    Polynomial.C (1 / 6 : ℂ) * Polynomial.X ^ 3

lemma rk33Poly_def :
    rk33Poly = 1 + Polynomial.X + Polynomial.C (1 / 2 : ℂ) * Polynomial.X ^ 2 +
      Polynomial.C (1 / 6 : ℂ) * Polynomial.X ^ 3 := rfl

@[simp]
lemma rk33Poly_eval (z : ℂ) :
    rk33Poly.eval z = 1 + z + (1 / 2 : ℂ) * z ^ 2 + (1 / 6 : ℂ) * z ^ 3 := by
  simp [rk33Poly]

/-- Stability polynomial $P_{RK44}(z) = 1 + z + \frac{1}{2!} z^2 + \frac{1}{3!} z^3 +
\frac{1}{4!} z^4$ of the four-stage fourth-order Runge–Kutta scheme (Eq. 46). -/
@[expose, nolint defsWithUnderscore]
def rk44Poly : Polynomial ℂ :=
  1 + Polynomial.X + Polynomial.C (1 / 2 : ℂ) * Polynomial.X ^ 2 +
    Polynomial.C (1 / 6 : ℂ) * Polynomial.X ^ 3 + Polynomial.C (1 / 24 : ℂ) * Polynomial.X ^ 4

lemma rk44Poly_def :
    rk44Poly = 1 + Polynomial.X + Polynomial.C (1 / 2 : ℂ) * Polynomial.X ^ 2 +
      Polynomial.C (1 / 6 : ℂ) * Polynomial.X ^ 3 +
      Polynomial.C (1 / 24 : ℂ) * Polynomial.X ^ 4 := rfl

@[simp]
lemma rk44Poly_eval (z : ℂ) :
    rk44Poly.eval z =
      1 + z + (1 / 2 : ℂ) * z ^ 2 + (1 / 6 : ℂ) * z ^ 3 + (1 / 24 : ℂ) * z ^ 4 := by
  simp [rk44Poly]

/-- Stability polynomial $P_{RK45}(z) = 1 + z + \frac{1}{2!} z^2 + \frac{1}{3!} z^3 +
\frac{1}{4!} z^4 + \frac{1}{200} z^5$ of the five-stage fourth-order low-storage Runge–Kutta
scheme (Eq. 47). -/
@[expose, nolint defsWithUnderscore]
def rk45Poly : Polynomial ℂ :=
  1 + Polynomial.X + Polynomial.C (1 / 2 : ℂ) * Polynomial.X ^ 2 +
    Polynomial.C (1 / 6 : ℂ) * Polynomial.X ^ 3 + Polynomial.C (1 / 24 : ℂ) * Polynomial.X ^ 4 +
    Polynomial.C (1 / 200 : ℂ) * Polynomial.X ^ 5

lemma rk45Poly_def :
    rk45Poly = 1 + Polynomial.X + Polynomial.C (1 / 2 : ℂ) * Polynomial.X ^ 2 +
      Polynomial.C (1 / 6 : ℂ) * Polynomial.X ^ 3 +
      Polynomial.C (1 / 24 : ℂ) * Polynomial.X ^ 4 +
      Polynomial.C (1 / 200 : ℂ) * Polynomial.X ^ 5 := rfl

@[simp]
lemma rk45Poly_eval (z : ℂ) :
    rk45Poly.eval z =
      1 + z + (1 / 2 : ℂ) * z ^ 2 + (1 / 6 : ℂ) * z ^ 3 + (1 / 24 : ℂ) * z ^ 4 +
        (1 / 200 : ℂ) * z ^ 5 := by
  simp [rk45Poly]

/-- General Runge–Kutta amplification matrix $\mathbf{R}(\tau, \mathbf{H}) = P(-2\tau\mathbf{H})$
for the semi-discrete Bloch wave ODE
$\frac{d\hat{\mathbf{u}}_k^h}{dt} = -2\mathbf{H}\hat{\mathbf{u}}_k^h$ (Eqs. 43–44). -/
@[expose, nolint defsWithUnderscore]
def rkAmpMatrix {p : ℕ} (P : Polynomial ℂ) (τ : ℝ)
    (H : Matrix (Fin (p + 1)) (Fin (p + 1)) ℂ) :
    Matrix (Fin (p + 1)) (Fin (p + 1)) ℂ :=
  Polynomial.aeval ((-2 * (τ : ℂ)) • H) P

lemma rkAmpMatrix_def {p : ℕ} (P : Polynomial ℂ) (τ : ℝ)
    (H : Matrix (Fin (p + 1)) (Fin (p + 1)) ℂ) :
    rkAmpMatrix P τ H = Polynomial.aeval ((-2 * (τ : ℂ)) • H) P := rfl

/-- Three-stage third-order RK amplification matrix $\mathbf{R}_{RK33}$ (Eq. 45). -/
@[expose, nolint defsWithUnderscore]
def rk33AmpMatrix {p : ℕ} (τ : ℝ) (H : Matrix (Fin (p + 1)) (Fin (p + 1)) ℂ) :
    Matrix (Fin (p + 1)) (Fin (p + 1)) ℂ :=
  rkAmpMatrix rk33Poly τ H

lemma rk33AmpMatrix_def {p : ℕ} (τ : ℝ) (H : Matrix (Fin (p + 1)) (Fin (p + 1)) ℂ) :
    rk33AmpMatrix τ H = rkAmpMatrix rk33Poly τ H := rfl

/-- Four-stage fourth-order RK amplification matrix $\mathbf{R}_{RK44}$ (Eq. 46). -/
@[expose, nolint defsWithUnderscore]
def rk44AmpMatrix {p : ℕ} (τ : ℝ) (H : Matrix (Fin (p + 1)) (Fin (p + 1)) ℂ) :
    Matrix (Fin (p + 1)) (Fin (p + 1)) ℂ :=
  rkAmpMatrix rk44Poly τ H

lemma rk44AmpMatrix_def {p : ℕ} (τ : ℝ) (H : Matrix (Fin (p + 1)) (Fin (p + 1)) ℂ) :
    rk44AmpMatrix τ H = rkAmpMatrix rk44Poly τ H := rfl

/-- Five-stage fourth-order low-storage RK amplification matrix $\mathbf{R}_{RK45}$ (Eq. 47). -/
@[expose, nolint defsWithUnderscore]
def rk45AmpMatrix {p : ℕ} (τ : ℝ) (H : Matrix (Fin (p + 1)) (Fin (p + 1)) ℂ) :
    Matrix (Fin (p + 1)) (Fin (p + 1)) ℂ :=
  rkAmpMatrix rk45Poly τ H

lemma rk45AmpMatrix_def {p : ℕ} (τ : ℝ) (H : Matrix (Fin (p + 1)) (Fin (p + 1)) ℂ) :
    rk45AmpMatrix τ H = rkAmpMatrix rk45Poly τ H := rfl

private lemma aeval_pow_mulVec_of_mulVec {n : Type*} [DecidableEq n] [Fintype n]
    {A : Matrix n n ℂ} {v : n → ℂ} {a : ℂ} (hv : A.mulVec v = a • v) (k : ℕ) :
    (A ^ k).mulVec v = a ^ k • v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hv, smul_smul, mul_comm,
      pow_succ']

private lemma aeval_mulVec_of_mulVec {n : Type*} [DecidableEq n] [Fintype n]
    (P : Polynomial ℂ) {A : Matrix n n ℂ} {v : n → ℂ} {a : ℂ} (hv : A.mulVec v = a • v) :
    (Polynomial.aeval A P).mulVec v = P.eval a • v := by
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    rw [map_add, Matrix.add_mulVec, ihP, ihQ, Polynomial.eval_add, add_smul]
  | monomial k c =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      Matrix.smul_mulVec, aeval_pow_mulVec_of_mulVec hv k, smul_smul, Polynomial.eval_monomial]

/-- Eigenvector action of $\mathbf{R}(\tau, \mathbf{H})$: if $\mathbf{H}\mathbf{v} = \mu\mathbf{v}$,
then $\mathbf{R}(\tau, \mathbf{H})\mathbf{v} = P(-2\tau\mu)\mathbf{v}$. -/
theorem rkAmpMatrix_mulVec_of_mulVec {p : ℕ} (P : Polynomial ℂ) (τ : ℝ)
    {H : Matrix (Fin (p + 1)) (Fin (p + 1)) ℂ} {v : Fin (p + 1) → ℂ} {μ : ℂ}
    (hv : H.mulVec v = μ • v) :
    (rkAmpMatrix P τ H).mulVec v = P.eval (-2 * (τ : ℂ) * μ) • v := by
  rw [rkAmpMatrix_def]
  apply aeval_mulVec_of_mulVec
  rw [Matrix.smul_mulVec, hv, smul_smul]

/-- Forward spectral mapping for $\mathbf{R}(\tau, \mathbf{H})$: if $\mu$ is an eigenvalue of
$\mathbf{H}$, then $P(-2\tau\mu)$ is an eigenvalue of $\mathbf{R}(\tau, \mathbf{H})$. -/
theorem eigenvalue_rkAmpMatrix_of_eigenvalue {p : ℕ} (P : Polynomial ℂ) (τ : ℝ)
    {H : Matrix (Fin (p + 1)) (Fin (p + 1)) ℂ} {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' H) μ) :
    Module.End.HasEigenvalue (Matrix.toLin' (rkAmpMatrix P τ H)) (P.eval (-2 * (τ : ℂ) * μ)) := by
  rcases (hasEigenvalue_toLin'_iff H μ).mp hμ with ⟨v, hv_ne, hv_eq⟩
  exact (hasEigenvalue_toLin'_iff (rkAmpMatrix P τ H) _).mpr
    ⟨v, hv_ne, rkAmpMatrix_mulVec_of_mulVec P τ hv_eq⟩

private lemma aeval_list_prod_sub_C {p : ℕ}
    (A : Matrix (Fin (p + 1)) (Fin (p + 1)) ℂ) (l : List ℂ) :
    Polynomial.aeval A (l.map (fun r : ℂ => Polynomial.X - Polynomial.C r)).prod =
      (l.map (fun r : ℂ => A - r • 1)).prod := by
  induction l with
  | nil => simp
  | cons r l ih =>
    simp only [List.map_cons, List.prod_cons, map_mul, ih, map_sub,
      Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]

private lemma exists_root_list_mulVec_sub_eq_zero {p : ℕ}
    (A : Matrix (Fin (p + 1)) (Fin (p + 1)) ℂ) (l : List ℂ)
    {v : Fin (p + 1) → ℂ} (hv : v ≠ 0)
    (hprod : (l.map (fun r : ℂ => A - r • 1)).prod.mulVec v = 0) :
    ∃ r ∈ l, ∃ w : Fin (p + 1) → ℂ, w ≠ 0 ∧ A.mulVec w = r • w := by
  induction l generalizing v with
  | nil =>
    simp only [List.map_nil, List.prod_nil, Matrix.one_mulVec] at hprod
    exact absurd hprod hv
  | cons r l ih =>
    rw [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec] at hprod
    set w := (l.map (fun r' : ℂ => A - r' • 1)).prod.mulVec v
    by_cases hw : w = 0
    · rcases ih hv hw with ⟨r', hr', u, hu_ne, hu_eq⟩
      exact ⟨r', List.mem_cons_of_mem r hr', u, hu_ne, hu_eq⟩
    · refine ⟨r, List.mem_cons_self, w, hw, ?_⟩
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hprod
      exact hprod

/-- Surjectivity of polynomial spectral mapping over $\mathbb{C}$: every eigenvalue $\lambda_R$
of $\mathbf{R}(\tau, \mathbf{H})$ has the form $\lambda_R = P(-2\tau\mu)$ for some eigenvalue
$\mu$ of $\mathbf{H}$. -/
theorem exists_eigenvalue_of_eigenvalue_rkAmpMatrix {p : ℕ} (P : Polynomial ℂ) (τ : ℝ)
    (H : Matrix (Fin (p + 1)) (Fin (p + 1)) ℂ) {lam : ℂ}
    (hlam : Module.End.HasEigenvalue (Matrix.toLin' (rkAmpMatrix P τ H)) lam) :
    ∃ μ : ℂ, Module.End.HasEigenvalue (Matrix.toLin' H) μ ∧
      lam = P.eval (-2 * (τ : ℂ) * μ) := by
  have hex_H : ∃ μ : ℂ, Module.End.HasEigenvalue (Matrix.toLin' H) μ :=
    Module.End.exists_eigenvalue (Matrix.toLin' H)
  let Q : Polynomial ℂ := P - Polynomial.C lam
  by_cases hQ : Q = 0
  · have hP : P = Polynomial.C lam := sub_eq_zero.mp hQ
    rcases hex_H with ⟨μ, hμ⟩
    refine ⟨μ, hμ, ?_⟩
    simp [hP]
  · rcases (hasEigenvalue_toLin'_iff (rkAmpMatrix P τ H) lam).mp hlam with ⟨v, hv_ne, hmul⟩
    set A : Matrix (Fin (p + 1)) (Fin (p + 1)) ℂ := (-2 * (τ : ℂ)) • H
    have haevalQ : (Polynomial.aeval A Q).mulVec v = 0 := by
      simp only [Q, map_sub, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
        Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      rw [← rkAmpMatrix_def, hmul, sub_self]
    have hsplits : Q.Splits := IsAlgClosed.splits Q
    have hroots_eq := hsplits.eq_prod_roots
    obtain ⟨l, hl⟩ := Quotient.exists_rep Q.roots
    have hroots_coe : (l : Multiset ℂ) = Q.roots := hl
    have hprod_eq :
        Polynomial.aeval A Q =
          Q.leadingCoeff • (l.map (fun r : ℂ => A - r • 1)).prod := by
      conv_lhs => rw [hroots_eq, ← hroots_coe]
      rw [Multiset.map_coe, Multiset.prod_coe, map_mul, Polynomial.aeval_C,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, aeval_list_prod_sub_C]
    rw [hprod_eq, Matrix.smul_mulVec, smul_eq_zero] at haevalQ
    have hlead : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ
    have hprod_zero : (l.map (fun r : ℂ => A - r • 1)).prod.mulVec v = 0 :=
      haevalQ.resolve_left hlead
    rcases exists_root_list_mulVec_sub_eq_zero A l hv_ne hprod_zero with
      ⟨r, hr_mem, w, hw_ne, hw_eq⟩
    have hr_roots : r ∈ Q.roots := by
      rw [← hroots_coe]
      exact Multiset.mem_coe.mpr hr_mem
    have hQr : Q.eval r = 0 := (Polynomial.mem_roots hQ).mp hr_roots
    have hPr : P.eval r = lam := by
      have h1 : P.eval r - lam = 0 := by simpa [Q] using hQr
      exact sub_eq_zero.mp h1
    by_cases hτ : τ = 0
    · rcases hex_H with ⟨μ, hμ⟩
      have hr0 : r = 0 := by
        have hw0 : (0 : ℂ) • w = r • w := by
          simpa [A, hτ] using hw_eq
        rw [zero_smul] at hw0
        exact (smul_eq_zero.mp hw0.symm).resolve_right hw_ne
      refine ⟨μ, hμ, ?_⟩
      rw [hr0] at hPr
      rw [hτ]
      simp [hPr]
    · have hc_ne : (-2 * (τ : ℂ)) ≠ 0 := by
        have hτc : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ
        exact mul_ne_zero (by norm_num) hτc
      let μ : ℂ := r / (-2 * (τ : ℂ))
      have hH_w : H.mulVec w = μ • w := by
        have h1 : (-2 * (τ : ℂ)) • H.mulVec w = r • w := by
          rw [← Matrix.smul_mulVec]
          exact hw_eq
        have h2 := congr_arg (fun u : Fin (p + 1) → ℂ => (-2 * (τ : ℂ))⁻¹ • u) h1
        rw [smul_smul, inv_mul_cancel₀ hc_ne, one_smul, smul_smul, inv_mul_eq_div] at h2
        exact h2
      have hμ : Module.End.HasEigenvalue (Matrix.toLin' H) μ :=
        (hasEigenvalue_toLin'_iff H μ).mpr ⟨w, hw_ne, hH_w⟩
      refine ⟨μ, hμ, ?_⟩
      have hmul_μ : -2 * (τ : ℂ) * μ = r := mul_div_cancel₀ r hc_ne
      rw [hmul_μ, hPr]

/-- CFL eigenvalue stability criterion (Section 4.2): if for all wavenumbers
$\theta \in [-\pi, \pi]$ and all eigenvalues $\mu$ of $\mathbf{H}(\theta)$,
$\|P(-2\tau\mu)\| < 1$, then every eigenvalue $\lambda_R$ of $\mathbf{R}(\tau, \mathbf{H}(\theta))$
satisfies $\|\lambda_R\| < 1$. -/
theorem rkAmpMatrix_eigenvalues_norm_lt_one {p : ℕ} (P : Polynomial ℂ) (τ : ℝ)
    (H : ℝ → Matrix (Fin (p + 1)) (Fin (p + 1)) ℂ)
    (hstab : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi,
      ∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toLin' (H θ)) μ →
        ‖P.eval (-2 * (τ : ℂ) * μ)‖ < 1)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (-Real.pi) Real.pi)
    {lam : ℂ} (hlam : Module.End.HasEigenvalue (Matrix.toLin' (rkAmpMatrix P τ (H θ))) lam) :
    ‖lam‖ < 1 := by
  rcases exists_eigenvalue_of_eigenvalue_rkAmpMatrix P τ (H θ) hlam with ⟨μ, hμ, rfl⟩
  exact hstab θ hθ μ hμ

end Papers.arxiv_2510_15043
