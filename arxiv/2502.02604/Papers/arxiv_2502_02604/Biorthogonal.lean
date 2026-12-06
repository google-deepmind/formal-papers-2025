module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arindam Chakraborty, "A novel construction
   of Jacobi's elliptic functions from deformed Lie algebra", arXiv:2502.02604 (v1),
   https://arxiv.org/abs/2502.02604v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.LinearAlgebra.Matrix.Hermitian

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Auerbach Bi-Orthogonal Systems in $\mathbb{C}^2$

Formalization of the bi-orthogonal vector systems in $\mathbb{C}^2$ and the explicit trigonometric
Hermitian transformation constructing the two-dimensional bi-orthogonal frame in Section 2 of
`arXiv:2502.02604v1` (`main.tex`).

## Main declarations

- `Papers.arxiv_2502_02604.IsBiorthogonalPair`: bi-orthogonality
  $\langle \phi_j \mid \chi_k \rangle = \delta_{jk}$ of two pairs of vectors in $\mathbb{C}^2$.
- `Papers.arxiv_2502_02604.biorthogonalPair_of_isHermitian`: construction of a bi-orthogonal
  pair $\{\phi_j = T v_j\}$, $\{\chi_j = (T^{-1})^\dagger v_j\}$ from an orthonormal pair
  $\{v_1, v_2\}$ and an invertible Hermitian operator $T$.
- `Papers.arxiv_2502_02604.not_isBiorthogonalPair_of_all_inner_eq_zero`: counterexample showing
  that orthogonality $\langle v_j \mid v_k \rangle = 0$ without unit normalization does not yield
  bi-orthogonality.
- `Papers.arxiv_2502_02604.auerbachTransform`, `Papers.arxiv_2502_02604.auerbachPhi`,
  `Papers.arxiv_2502_02604.auerbachChi`: the explicit Hermitian transformation
  $T(\vartheta, \varphi)$ and the resulting vectors $\lvert \phi_j \rangle, \lvert \chi_j \rangle$
  satisfying $\langle \phi_j \mid \chi_k \rangle = \cos\vartheta\,\delta_{jk}$.

## Source correspondence

- `main.tex` lines 115–117: `IsBiorthogonalPair`.
- `main.tex` lines 124–129: `biorthogonalPair_of_isHermitian`.
- `main.tex` lines 132–152:
  `pauliSigma1`, `pauliSigma2`, `auerbachTransform`, `auerbachBaseVec`, `auerbachPhi`,
  `auerbachChi`, `inner_auerbachPhi_auerbachChi`.

## Formalization Notes

- In `main.tex` lines 124–127, the statement writes
  $\langle v_j \mid v_k \rangle = 0$ where orthonormality
  $\langle v_j \mid v_k \rangle = \delta_{jk}$ is required (and used in lines 141–144);
  `not_isBiorthogonalPair_of_all_inner_eq_zero` witnesses failure when all inner products vanish.
- In `main.tex` lines 133–152,
  $T(\vartheta, \varphi) \lvert v_j \rangle = \lvert \phi_j \rangle$ holds at $\varphi = -\pi$
  (proved in `auerbachTransform_mulVec_baseVec_at_neg_pi`), while
  $(T^{-1})^\dagger \lvert v_j \rangle = (\cos\vartheta)^{-1} \lvert \chi_j \rangle$ for
  $\cos\vartheta \neq 0$, so $\langle \phi_j \mid \chi_k \rangle = \cos\vartheta\,\delta_{jk}$.
-/

public section

namespace Papers.arxiv_2502_02604

open Complex Matrix
open scoped InnerProductSpace Matrix

/-- Two pairs of vectors $\{\phi_1, \phi_2\}$ and $\{\chi_1, \chi_2\}$ in $\mathbb{C}^2$ form a
bi-orthogonal set relative to the standard Hermitian inner product if
$\langle \phi_j \mid \chi_k \rangle = \delta_{jk}$ for all $j, k \in \{0, 1\}$. -/
@[nolint defsWithUnderscore]
def IsBiorthogonalPair (φ χ : Fin 2 → EuclideanSpace ℂ (Fin 2)) : Prop :=
  ∀ j k : Fin 2, ⟪φ j, χ k⟫_ℂ = if j = k then 1 else 0

theorem isBiorthogonalPair_iff (φ χ : Fin 2 → EuclideanSpace ℂ (Fin 2)) :
    IsBiorthogonalPair φ χ ↔ ∀ j k : Fin 2, ⟪φ j, χ k⟫_ℂ = if j = k then 1 else 0 :=
  Iff.rfl

private lemma toEuclideanLin_apply' (A : Matrix (Fin 2) (Fin 2) ℂ)
    (u : EuclideanSpace ℂ (Fin 2)) :
    Matrix.toEuclideanLin A u = WithLp.toLp 2 (A *ᵥ WithLp.ofLp u) := rfl

private lemma inner_toEuclideanLin_left (A : Matrix (Fin 2) (Fin 2) ℂ)
    (u v : EuclideanSpace ℂ (Fin 2)) :
    ⟪Matrix.toEuclideanLin A u, v⟫_ℂ = ⟪u, Matrix.toEuclideanLin Aᴴ v⟫_ℂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    toEuclideanLin_apply', toEuclideanLin_apply']
  simp only [Matrix.star_mulVec]
  rw [dotProduct_comm (Aᴴ *ᵥ WithLp.ofLp v) (star (WithLp.ofLp u)), Matrix.dotProduct_mulVec]
  exact dotProduct_comm (WithLp.ofLp v) (star (WithLp.ofLp u) ᵥ* Aᴴ)

/-- Given an orthonormal pair of vectors $\{v_1, v_2\}$ in $\mathbb{C}^2$ and an invertible
Hermitian matrix $T \in M_2(\mathbb{C})$, the transformed vectors $\phi_j = T v_j$ and
$\chi_j = (T^{-1})^\dagger v_j$ form a bi-orthogonal pair. -/
theorem biorthogonalPair_of_isHermitian {v : Fin 2 → EuclideanSpace ℂ (Fin 2)}
    (hv : ∀ j k : Fin 2, ⟪v j, v k⟫_ℂ = if j = k then 1 else 0)
    {T : Matrix (Fin 2) (Fin 2) ℂ} (hHerm : T.IsHermitian) (hUnit : IsUnit T.det) :
    IsBiorthogonalPair (fun j ↦ Matrix.toEuclideanLin T (v j))
      (fun j ↦ Matrix.toEuclideanLin (T⁻¹)ᴴ (v j)) := by
  intro j k
  dsimp only
  rw [inner_toEuclideanLin_left, hHerm.eq, hHerm.inv.eq]
  have hmul : T * T⁻¹ = 1 := Matrix.mul_nonsing_inv T hUnit
  have hcomp : Matrix.toEuclideanLin T (Matrix.toEuclideanLin T⁻¹ (v k)) = v k := by
    ext i
    rw [toEuclideanLin_apply', toEuclideanLin_apply', WithLp.ofLp_toLp, WithLp.ofLp_toLp,
      Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
  rw [hcomp, hv j k]

/-- If $\langle v_j \mid v_k \rangle = 0$ for all $j, k \in \{0, 1\}$ (without unit
normalization), then $\{\phi_j = T v_j\}$ and $\{\chi_j = (T^{-1})^\dagger v_j\}$ fail to be
bi-orthogonal, witnessed by $v_1 = v_2 = 0$ and $T = I_2$. -/
theorem not_isBiorthogonalPair_of_all_inner_eq_zero :
    ∃ (v : Fin 2 → EuclideanSpace ℂ (Fin 2)) (T : Matrix (Fin 2) (Fin 2) ℂ),
      (∀ j k : Fin 2, ⟪v j, v k⟫_ℂ = 0) ∧
      T.IsHermitian ∧ IsUnit T.det ∧
      ¬ IsBiorthogonalPair (fun j ↦ Matrix.toEuclideanLin T (v j))
        (fun j ↦ Matrix.toEuclideanLin (T⁻¹)ᴴ (v j)) := by
  refine ⟨fun _ ↦ 0, 1, ?_, Matrix.isHermitian_one, ?_, ?_⟩
  · intro j k
    simp
  · simp
  · intro h
    have h00 := h 0 0
    simp at h00

/-- Spin-$1/2$ Pauli matrix
$\sigma_1 = \frac{1}{2}\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def pauliSigma1 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 0
    | 0, 1 => 1 / 2
    | 1, 0 => 1 / 2
    | 1, 1 => 0

/-- Spin-$1/2$ Pauli matrix
$\sigma_2 = \frac{1}{2}\begin{pmatrix} 0 & -i \\ i & 0 \end{pmatrix}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def pauliSigma2 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 0
    | 0, 1 => -I / 2
    | 1, 0 => I / 2
    | 1, 1 => 0

/-- The Hermitian transformation matrix
$T(\vartheta, \varphi) = \cos\frac{\vartheta}{2} I_2 +
2\cos\frac{\varphi}{2}\sin\frac{\vartheta}{2}\sigma_1 -
2\sin\frac{\varphi}{2}\sin\frac{\vartheta}{2}\sigma_2$ in $M_2(\mathbb{C})$. -/
@[nolint defsWithUnderscore]
noncomputable def auerbachTransform (θ φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Complex.cos (θ / 2)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
    (2 * Complex.cos (φ / 2) * Complex.sin (θ / 2)) • pauliSigma1 -
    (2 * Complex.sin (φ / 2) * Complex.sin (θ / 2)) • pauliSigma2

/-- Explicit entrywise form of $T(\vartheta, \varphi)$ in terms of $e^{\pm i\varphi/2}$. -/
theorem auerbachTransform_eq_matrix (θ φ : ℝ) :
    auerbachTransform θ φ = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => Complex.cos (θ / 2)
      | 0, 1 => Complex.sin (θ / 2) * Complex.exp (I * (φ / 2))
      | 1, 0 => Complex.sin (θ / 2) * Complex.exp (-I * (φ / 2))
      | 1, 1 => Complex.cos (θ / 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [auerbachTransform, pauliSigma1, pauliSigma2, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, ↓reduceIte, Fin.zero_eta, Fin.mk_one,
      zero_ne_one, one_ne_zero, smul_eq_mul, mul_one, mul_zero, add_zero, sub_zero]
  · have harg : I * (↑φ / 2) = (↑φ / 2) * I := mul_comm _ _
    rw [harg, Complex.exp_mul_I]
    ring
  · have harg : -I * (↑φ / 2) = -(↑φ / 2) * I := by ring
    rw [harg, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    ring

/-- For real parameters $\vartheta, \varphi \in \mathbb{R}$, the transformation matrix
$T(\vartheta, \varphi)$ is Hermitian. -/
theorem auerbachTransform_isHermitian (θ φ : ℝ) : (auerbachTransform θ φ).IsHermitian := by
  rw [auerbachTransform_eq_matrix]
  ext i j
  have hcos_star : star (Complex.cos ((θ : ℂ) / 2)) = Complex.cos ((θ : ℂ) / 2) := by
    have hreal : ((θ : ℂ) / 2) = ↑(θ / 2) := by push_cast; ring
    rw [hreal, ← Complex.ofReal_cos, star_def, Complex.conj_ofReal]
  have hsin_star : star (Complex.sin ((θ : ℂ) / 2)) = Complex.sin ((θ : ℂ) / 2) := by
    have hreal : ((θ : ℂ) / 2) = ↑(θ / 2) := by push_cast; ring
    rw [hreal, ← Complex.ofReal_sin, star_def, Complex.conj_ofReal]
  have hphi_star : star ((φ : ℂ) / 2) = (φ : ℂ) / 2 := by
    have hreal : ((φ : ℂ) / 2) = ↑(φ / 2) := by push_cast; ring
    rw [hreal, star_def, Complex.conj_ofReal]
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_mul', hcos_star, hsin_star]
  · rw [star_def, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_I, neg_neg,
      ← star_def, hphi_star]
  · rw [star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, ← star_def, hphi_star]

/-- The determinant of $T(\vartheta, \varphi)$ equals $\cos\vartheta$. -/
theorem det_auerbachTransform (θ φ : ℝ) : (auerbachTransform θ φ).det = Complex.cos θ := by
  rw [auerbachTransform_eq_matrix, Matrix.det_fin_two]
  simp only [Matrix.of_apply]
  have hexp : Complex.exp (I * (↑φ / 2)) * Complex.exp (-I * (↑φ / 2)) = 1 := by
    rw [← Complex.exp_add]
    simp
  have hcos : Complex.cos (↑θ : ℂ) =
      Complex.cos (↑θ / 2) ^ 2 - Complex.sin (↑θ / 2) ^ 2 := by
    have h2 : (↑θ : ℂ) = 2 * (↑θ / 2) := by ring
    conv_lhs => rw [h2, Complex.cos_two_mul]
    rw [Complex.sin_sq]
    ring
  calc
    Complex.cos (↑θ / 2) * Complex.cos (↑θ / 2) -
        Complex.sin (↑θ / 2) * Complex.exp (I * (↑φ / 2)) *
          (Complex.sin (↑θ / 2) * Complex.exp (-I * (↑φ / 2)))
      = Complex.cos (↑θ / 2) ^ 2 -
          Complex.sin (↑θ / 2) ^ 2 *
            (Complex.exp (I * (↑φ / 2)) * Complex.exp (-I * (↑φ / 2))) := by ring
    _ = Complex.cos (↑θ / 2) ^ 2 - Complex.sin (↑θ / 2) ^ 2 := by rw [hexp, mul_one]
    _ = Complex.cos θ := hcos.symm

/-- The orthonormal basis vectors
$\lvert v_j \rangle = 2^{-1/2} (1, (-1)^j)^T$ in $\mathbb{C}^2$ ($j \in \{0, 1\}$, indexing
$1, 2$ in the source). -/
@[expose, nolint defsWithUnderscore]
noncomputable def auerbachBaseVec (j : Fin 2) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 fun i ↦
    match i with
    | 0 => ((Real.sqrt 2 : ℂ))⁻¹
    | 1 => ((Real.sqrt 2 : ℂ))⁻¹ * ((-1 : ℂ) ^ (j : ℕ))

/-- The vectors $\lvert v_0 \rangle, \lvert v_1 \rangle$ form an orthonormal basis of
$\mathbb{C}^2$. -/
theorem inner_auerbachBaseVec (j k : Fin 2) :
    ⟪auerbachBaseVec j, auerbachBaseVec k⟫_ℂ = if j = k then 1 else 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  have hsqrt : ((Real.sqrt 2 : ℂ))⁻¹ * star ((Real.sqrt 2 : ℂ))⁻¹ = (1 / 2 : ℂ) := by
    simp only [star_def, map_inv₀, Complex.conj_ofReal]
    rw [← mul_inv]
    norm_cast
    rw [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  fin_cases j <;> fin_cases k <;>
    simp only [auerbachBaseVec, WithLp.ofLp_toLp, dotProduct, Fin.sum_univ_two, Fin.isValue,
      Pi.star_apply, pow_zero, pow_one, mul_one, mul_neg, star_neg, ↓reduceIte,
      Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero]
  · calc
      (Real.sqrt 2 : ℂ)⁻¹ * star (Real.sqrt 2 : ℂ)⁻¹ +
          (Real.sqrt 2 : ℂ)⁻¹ * star (Real.sqrt 2 : ℂ)⁻¹
        = 1 / 2 + 1 / 2 := by rw [hsqrt]
      _ = 1 := by norm_num
  · ring
  · ring
  · calc
      (Real.sqrt 2 : ℂ)⁻¹ * star (Real.sqrt 2 : ℂ)⁻¹ +
          -(-(Real.sqrt 2 : ℂ)⁻¹ * star (Real.sqrt 2 : ℂ)⁻¹)
        = (Real.sqrt 2 : ℂ)⁻¹ * star (Real.sqrt 2 : ℂ)⁻¹ +
            (Real.sqrt 2 : ℂ)⁻¹ * star (Real.sqrt 2 : ℂ)⁻¹ := by ring
      _ = 1 / 2 + 1 / 2 := by rw [hsqrt]
      _ = 1 := by norm_num

/-- The first family of vectors
$\lvert \phi_j \rangle = \frac{1}{\sqrt{2}}
(e^{-i(\frac{1}{2} - j)\vartheta}, (-1)^j e^{i(\frac{1}{2} - j)\vartheta})^T$
in $\mathbb{C}^2$ ($j \in \{0, 1\}$, indexing $\frac{3}{2} - (j+1) = \frac{1}{2} - j$). -/
@[expose, nolint defsWithUnderscore]
noncomputable def auerbachPhi (θ : ℝ) (j : Fin 2) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 fun i ↦
    match i with
    | 0 => ((Real.sqrt 2 : ℂ))⁻¹ * Complex.exp (-I * ((1 / 2 - (j : ℂ)) * θ))
    | 1 => ((Real.sqrt 2 : ℂ))⁻¹ * ((-1 : ℂ) ^ (j : ℕ)) *
        Complex.exp (I * ((1 / 2 - (j : ℂ)) * θ))

/-- The dual family of vectors
$\lvert \chi_j \rangle = \frac{1}{\sqrt{2}}
(e^{i(\frac{1}{2} - j)\vartheta}, (-1)^j e^{-i(\frac{1}{2} - j)\vartheta})^T$
in $\mathbb{C}^2$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def auerbachChi (θ : ℝ) (j : Fin 2) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 fun i ↦
    match i with
    | 0 => ((Real.sqrt 2 : ℂ))⁻¹ * Complex.exp (I * ((1 / 2 - (j : ℂ)) * θ))
    | 1 => ((Real.sqrt 2 : ℂ))⁻¹ * ((-1 : ℂ) ^ (j : ℕ)) *
        Complex.exp (-I * ((1 / 2 - (j : ℂ)) * θ))

/-- Component evaluation of $\lvert \phi_j \rangle$. -/
@[simp] theorem auerbachPhi_apply (θ : ℝ) (j i : Fin 2) :
    (auerbachPhi θ j).ofLp i =
      match i with
      | 0 => ((Real.sqrt 2 : ℂ))⁻¹ * Complex.exp (-I * ((1 / 2 - (j : ℂ)) * θ))
      | 1 => ((Real.sqrt 2 : ℂ))⁻¹ * ((-1 : ℂ) ^ (j : ℕ)) *
          Complex.exp (I * ((1 / 2 - (j : ℂ)) * θ)) := rfl

/-- Component evaluation of $\lvert \chi_j \rangle$. -/
@[simp] theorem auerbachChi_apply (θ : ℝ) (j i : Fin 2) :
    (auerbachChi θ j).ofLp i =
      match i with
      | 0 => ((Real.sqrt 2 : ℂ))⁻¹ * Complex.exp (I * ((1 / 2 - (j : ℂ)) * θ))
      | 1 => ((Real.sqrt 2 : ℂ))⁻¹ * ((-1 : ℂ) ^ (j : ℕ)) *
          Complex.exp (-I * ((1 / 2 - (j : ℂ)) * θ)) := rfl

private lemma exp_neg_pi_div_two_mul_I : Complex.exp (I * (↑(-Real.pi) / 2)) = -I := by
  have h : I * (↑(-Real.pi) / 2) = -(↑Real.pi / 2 * I) := by
    push_cast
    ring
  rw [h, Complex.exp_neg, Complex.exp_pi_div_two_mul_I]
  simp

private lemma exp_pos_pi_div_two_mul_I : Complex.exp (-I * (↑(-Real.pi) / 2)) = I := by
  have h : -I * (↑(-Real.pi) / 2) = ↑Real.pi / 2 * I := by
    push_cast
    ring
  rw [h, Complex.exp_pi_div_two_mul_I]

/-- At $\varphi = -\pi$, the Hermitian transformation $T(\vartheta, -\pi)$ maps the orthonormal
vectors $\lvert v_j \rangle$ directly to $\lvert \phi_j \rangle$. -/
theorem auerbachTransform_mulVec_baseVec_at_neg_pi (θ : ℝ) (j : Fin 2) :
    Matrix.toEuclideanLin (auerbachTransform θ (-Real.pi)) (auerbachBaseVec j) =
      auerbachPhi θ j := by
  ext i
  rw [toEuclideanLin_apply', WithLp.ofLp_toLp, auerbachTransform_eq_matrix]
  fin_cases j <;> fin_cases i <;>
    simp only [auerbachBaseVec, auerbachPhi, WithLp.ofLp_toLp, Matrix.mulVec, Matrix.of_apply,
      dotProduct, Fin.sum_univ_two, Fin.isValue, Nat.cast_zero, Nat.cast_one, pow_zero, pow_one,
      mul_one, mul_neg, exp_neg_pi_div_two_mul_I, exp_pos_pi_div_two_mul_I]
  · have hexp : Complex.exp (-I * ((1 / 2 - 0) * ↑θ)) =
        Complex.cos (↑θ / 2) - I * Complex.sin (↑θ / 2) := by
      have harg : -I * ((1 / 2 - (0 : ℂ)) * ↑θ) = -(↑θ / 2) * I := by ring
      rw [harg, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
      ring
    rw [hexp]
    ring
  · have hexp : Complex.exp (I * ((1 / 2 - 0) * ↑θ)) =
        Complex.cos (↑θ / 2) + I * Complex.sin (↑θ / 2) := by
      have harg : I * ((1 / 2 - (0 : ℂ)) * ↑θ) = (↑θ / 2) * I := by ring
      rw [harg, Complex.exp_mul_I]
      ring
    rw [hexp]
    ring
  · have hexp : Complex.exp (-I * ((1 / 2 - 1) * ↑θ)) =
        Complex.cos (↑θ / 2) + I * Complex.sin (↑θ / 2) := by
      have harg : -I * ((1 / 2 - (1 : ℂ)) * ↑θ) = (↑θ / 2) * I := by ring
      rw [harg, Complex.exp_mul_I]
      ring
    rw [hexp]
    ring
  · have hexp : Complex.exp (I * ((1 / 2 - 1) * ↑θ)) =
        Complex.cos (↑θ / 2) - I * Complex.sin (↑θ / 2) := by
      have harg : I * ((1 / 2 - (1 : ℂ)) * ↑θ) = -(↑θ / 2) * I := by ring
      rw [harg, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
      ring
    rw [hexp]
    ring

/-- The vectors $\lvert \phi_j \rangle$ and $\lvert \chi_k \rangle$ satisfy the scaled
bi-orthogonality relation $\langle \phi_j \mid \chi_k \rangle = \omega\,\delta_{jk}$ with
$\omega = \cos\vartheta$. -/
theorem inner_auerbachPhi_auerbachChi (θ : ℝ) (j k : Fin 2) :
    ⟪auerbachPhi θ j, auerbachChi θ k⟫_ℂ = if j = k then Complex.cos θ else 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  have hsqrt : ((Real.sqrt 2 : ℂ))⁻¹ * star ((Real.sqrt 2 : ℂ))⁻¹ = (1 / 2 : ℂ) := by
    simp only [star_def, map_inv₀, Complex.conj_ofReal]
    rw [← mul_inv]
    norm_cast
    rw [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hcos_euler : (Complex.exp (I * ↑θ) + Complex.exp (-I * ↑θ)) / 2 = Complex.cos ↑θ := by
    have h1 : I * (↑θ : ℂ) = ↑θ * I := mul_comm _ _
    have h2 : -I * (↑θ : ℂ) = (-↑θ) * I := by ring
    rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    ring
  have hθ_star : star (↑θ : ℂ) = ↑θ := by
    rw [star_def, Complex.conj_ofReal]
  fin_cases j <;> fin_cases k <;>
    simp only [auerbachPhi, auerbachChi, WithLp.ofLp_toLp, dotProduct, Fin.sum_univ_two,
      Pi.star_apply, Nat.cast_zero, Nat.cast_one, pow_zero, pow_one, mul_one,
      mul_neg, star_mul', star_neg, ↓reduceIte, Fin.zero_eta, Fin.mk_one,
      zero_ne_one, one_ne_zero]
  all_goals
    simp only [star_def, ← Complex.exp_conj, map_mul, map_sub, map_neg, map_div₀, map_one,
      map_ofNat, Complex.conj_I, neg_neg]
    simp only [← star_def, star_zero, hθ_star]
  · have he1 : Complex.exp (I * ((1 / 2 - 0) * ↑θ)) * Complex.exp (I * ((1 / 2 - 0) * ↑θ)) =
        Complex.exp (I * ↑θ) := by
      rw [← Complex.exp_add]; congr 1; ring
    have he2 : Complex.exp (-I * ((1 / 2 - 0) * ↑θ)) * Complex.exp (-I * ((1 / 2 - 0) * ↑θ)) =
        Complex.exp (-I * ↑θ) := by
      rw [← Complex.exp_add]; congr 1; ring
    calc
      (Real.sqrt 2 : ℂ)⁻¹ * Complex.exp (I * ((1 / 2 - 0) * ↑θ)) *
            (star (Real.sqrt 2 : ℂ)⁻¹ * Complex.exp (I * ((1 / 2 - 0) * ↑θ))) +
          (Real.sqrt 2 : ℂ)⁻¹ * Complex.exp (-I * ((1 / 2 - 0) * ↑θ)) *
            (star (Real.sqrt 2 : ℂ)⁻¹ * Complex.exp (-I * ((1 / 2 - 0) * ↑θ)))
        = ((Real.sqrt 2 : ℂ)⁻¹ * star (Real.sqrt 2 : ℂ)⁻¹) *
            (Complex.exp (I * ((1 / 2 - 0) * ↑θ)) * Complex.exp (I * ((1 / 2 - 0) * ↑θ)) +
              Complex.exp (-I * ((1 / 2 - 0) * ↑θ)) * Complex.exp (-I * ((1 / 2 - 0) * ↑θ))) := by
            ring
      _ = (1 / 2 : ℂ) * (Complex.exp (I * ↑θ) + Complex.exp (-I * ↑θ)) := by
            rw [hsqrt, he1, he2]
      _ = (Complex.exp (I * ↑θ) + Complex.exp (-I * ↑θ)) / 2 := by ring
      _ = Complex.cos ↑θ := hcos_euler
  · have he1 : Complex.exp (I * ((1 / 2 - 1) * ↑θ)) * Complex.exp (I * ((1 / 2 - 0) * ↑θ)) =
        1 := by
      rw [← Complex.exp_add]
      have harg : I * ((1 / 2 - 1) * (↑θ : ℂ)) + I * ((1 / 2 - 0) * ↑θ) = 0 := by ring
      rw [harg, Complex.exp_zero]
    have he2 : Complex.exp (-I * ((1 / 2 - 1) * ↑θ)) * Complex.exp (-I * ((1 / 2 - 0) * ↑θ)) =
        1 := by
      rw [← Complex.exp_add]
      have harg : -I * ((1 / 2 - 1) * (↑θ : ℂ)) + -I * ((1 / 2 - 0) * ↑θ) = 0 := by ring
      rw [harg, Complex.exp_zero]
    calc
      _ = ((Real.sqrt 2 : ℂ)⁻¹ * star (Real.sqrt 2 : ℂ)⁻¹) *
            (Complex.exp (I * ((1 / 2 - 1) * ↑θ)) * Complex.exp (I * ((1 / 2 - 0) * ↑θ)) -
              Complex.exp (-I * ((1 / 2 - 1) * ↑θ)) * Complex.exp (-I * ((1 / 2 - 0) * ↑θ))) := by
            ring
      _ = 0 := by rw [he1, he2]; ring
  · have he1 : Complex.exp (I * ((1 / 2 - 0) * ↑θ)) * Complex.exp (I * ((1 / 2 - 1) * ↑θ)) =
        1 := by
      rw [← Complex.exp_add]
      have harg : I * ((1 / 2 - 0) * (↑θ : ℂ)) + I * ((1 / 2 - 1) * ↑θ) = 0 := by ring
      rw [harg, Complex.exp_zero]
    have he2 : Complex.exp (-I * ((1 / 2 - 0) * ↑θ)) * Complex.exp (-I * ((1 / 2 - 1) * ↑θ)) =
        1 := by
      rw [← Complex.exp_add]
      have harg : -I * ((1 / 2 - 0) * (↑θ : ℂ)) + -I * ((1 / 2 - 1) * ↑θ) = 0 := by ring
      rw [harg, Complex.exp_zero]
    calc
      _ = ((Real.sqrt 2 : ℂ)⁻¹ * star (Real.sqrt 2 : ℂ)⁻¹) *
            (Complex.exp (I * ((1 / 2 - 0) * ↑θ)) * Complex.exp (I * ((1 / 2 - 1) * ↑θ)) -
              Complex.exp (-I * ((1 / 2 - 0) * ↑θ)) * Complex.exp (-I * ((1 / 2 - 1) * ↑θ))) := by
            ring
      _ = 0 := by rw [he1, he2]; ring
  · have he1 : Complex.exp (I * ((1 / 2 - 1) * ↑θ)) * Complex.exp (I * ((1 / 2 - 1) * ↑θ)) =
        Complex.exp (-I * ↑θ) := by
      rw [← Complex.exp_add]; congr 1; ring
    have he2 : Complex.exp (-I * ((1 / 2 - 1) * ↑θ)) * Complex.exp (-I * ((1 / 2 - 1) * ↑θ)) =
        Complex.exp (I * ↑θ) := by
      rw [← Complex.exp_add]; congr 1; ring
    calc
      _ = ((Real.sqrt 2 : ℂ)⁻¹ * star (Real.sqrt 2 : ℂ)⁻¹) *
            (Complex.exp (I * ((1 / 2 - 1) * ↑θ)) * Complex.exp (I * ((1 / 2 - 1) * ↑θ)) +
              Complex.exp (-I * ((1 / 2 - 1) * ↑θ)) * Complex.exp (-I * ((1 / 2 - 1) * ↑θ))) := by
            ring
      _ = (1 / 2 : ℂ) * (Complex.exp (-I * ↑θ) + Complex.exp (I * ↑θ)) := by
            rw [hsqrt, he1, he2]
      _ = (Complex.exp (I * ↑θ) + Complex.exp (-I * ↑θ)) / 2 := by ring
      _ = Complex.cos ↑θ := hcos_euler

/-- When $\omega = \cos\vartheta \neq 0$ (equivalently $|\gamma| = |\sin\vartheta| \neq 1$),
normalizing $\lvert \chi_k \rangle$ by $\omega^{-1}$ yields an exact bi-orthogonal pair in the
sense of `IsBiorthogonalPair`. -/
theorem isBiorthogonalPair_auerbach_scaled {θ : ℝ} (hω : Real.cos θ ≠ 0) :
    IsBiorthogonalPair (auerbachPhi θ)
      (fun k ↦ ((Real.cos θ : ℂ)⁻¹) • auerbachChi θ k) := by
  intro j k
  rw [inner_smul_right, inner_auerbachPhi_auerbachChi]
  split_ifs with hjk
  · have hωC : (Complex.cos θ) ≠ 0 := by exact_mod_cast hω
    rw [Complex.ofReal_cos]
    exact inv_mul_cancel₀ hωC
  · simp

end Papers.arxiv_2502_02604
