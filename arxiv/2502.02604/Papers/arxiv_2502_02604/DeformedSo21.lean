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

public import Mathlib.Algebra.Lie.Killing
public import Mathlib.Algebra.Lie.Matrix
public import Mathlib.Algebra.Lie.Semisimple.Defs
public import Mathlib.Algebra.Lie.Solvable
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

import Papers.arxiv_2502_02604.Biorthogonal
import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Algebra.Lie.Semisimple.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Deformed $\mathfrak{so}(2, 1)$ Matrix Algebra from Bi-Orthogonal Frames

Formalization of the deformed $\mathfrak{so}(2, 1)$ generators $T^{(\gamma)}_1, T^{(\gamma)}_2,
T^{(\gamma)}_3 \in M_2(\mathbb{C})$ constructed from the two-dimensional bi-orthogonal system
$\{\lvert \phi_j \rangle\}, \{\lvert \chi_k \rangle\}$, their deformed commutation relations, the
matrix Casimir element, and the loss of Lie-algebraic semi-simplicity at $|\gamma| = 1$ in
Sections 2 and 3 of `arXiv:2502.02604v1` (`main.tex`).

## Main declarations

- `Papers.arxiv_2502_02604.outerBraKet`: rank-one operator
  $\lvert \phi \rangle \langle \chi \rvert$ in $M_2(\mathbb{C})$.
- `Papers.arxiv_2502_02604.deformedGeneratorFromBiorthogonal`: Eq. (4) defining
  $T^{(\gamma)}_m$ from the bi-orthogonal vectors $\lvert \phi_j \rangle, \lvert \chi_k \rangle$.
- `Papers.arxiv_2502_02604.deformedGenerator`: explicit $2 \times 2$ complex matrix generators
  $T^{(\gamma)}_1, T^{(\gamma)}_2, T^{(\gamma)}_3$.
- `Papers.arxiv_2502_02604.deformedGeneratorFromBiorthogonal_eq`: equality between the
  bi-orthogonal outer-product definition and the explicit $2 \times 2$ matrices for
  $\gamma = \sin\vartheta$ whenever $\cos\vartheta \neq 0$.
- `Papers.arxiv_2502_02604.lieBracket_deformedGenerator` and
  `Papers.arxiv_2502_02604.lieBracket_deformedGenerator_leviCivita`: the deformed
  $\mathfrak{so}(2, 1)$ commutation relations $[T^{(\gamma)}_j, T^{(\gamma)}_k] =
  (-1)^{\delta_{l1}}(1 - \gamma^2 \delta_{l3}) \epsilon_{jkl} T^{(\gamma)}_l$.
- `Papers.arxiv_2502_02604.deformedCasimirMatrix`: the quadratic Casimir operator
  $\mathcal{C}_T = (T^{(\gamma)}_1)^2 - (T^{(\gamma)}_2)^2 - (1 - \gamma^2)(T^{(\gamma)}_3)^2$,
  evaluating to $-\frac{3(1 - \gamma^2)}{4} I_2$ and vanishing at $\gamma^2 = 1$.
- `Papers.arxiv_2502_02604.deformedLieSubalgebra`,
  `Papers.arxiv_2502_02604.deformedLieSubalgebra_not_isSemisimple_of_sq_eq_one`, and
  `Papers.arxiv_2502_02604.deformedLieSubalgebra_isSemisimple_iff`: Lie-algebraic proof of
  Remark 1 showing that the deformed Lie subalgebra spanned by $\{T^{(\gamma)}_m\}$ is
  solvable, has a nonzero abelian ideal and degenerate Killing form, and loses semi-simplicity
  precisely at $\gamma^2 = 1$ (and is Killing/semi-simple whenever $\gamma^2 \neq 1$).

## Source correspondence

- `main.tex` lines 154–172: `alphaCoeff`, `outerBraKet`,
  `deformedGeneratorFromBiorthogonal`, `deformedGenerator`,
  `deformedGeneratorFromBiorthogonal_eq`.
- `main.tex` lines 174–177:
  `leviCivita3`, `lieBracket_deformedGenerator`, `lieBracket_deformedGenerator_leviCivita`.
- `main.tex` lines 198, 200–202:
  `deformedCasimirMatrix`, `deformedCasimirMatrix_eq_smul_one`,
  `deformedCasimirMatrix_of_sq_eq_one`, `deformedLieSubalgebra`,
  `deformedLieSubalgebra_isSolvable_of_sq_eq_one`,
  `killingForm_deformedLieSubalgebra_degenerate_of_sq_eq_one`,
  `deformedLieSubalgebra_isSemisimple_iff`.

## Formalization Notes

- None for this module; see `README.md#formalization-notes` for Sections 2 and 3.
-/

public section

namespace Papers.arxiv_2502_02604

open Complex Matrix
open scoped InnerProductSpace Matrix

/-- The rank-one operator $\lvert \phi \rangle \langle \chi \rvert \in M_2(\mathbb{C})$ with
$(a, b)$-entry $\phi_a \overline{\chi_b}$. -/
@[expose, nolint defsWithUnderscore] def outerBraKet (φ χ : EuclideanSpace ℂ (Fin 2)) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun a b ↦ φ a * star (χ b)

@[simp]
theorem outerBraKet_apply (φ χ : EuclideanSpace ℂ (Fin 2)) (a b : Fin 2) :
    outerBraKet φ χ a b = φ a * star (χ b) := rfl

private lemma toEuclideanLin_apply_vec (A : Matrix (Fin 2) (Fin 2) ℂ)
    (u : EuclideanSpace ℂ (Fin 2)) :
    Matrix.toEuclideanLin A u = WithLp.toLp 2 (A *ᵥ WithLp.ofLp u) := rfl

/-- Action of $\lvert \phi \rangle \langle \chi \rvert$ on a vector $\lvert v \rangle \in
\mathbb{C}^2$ equals $\langle \chi \mid v \rangle \lvert \phi \rangle$. -/
theorem outerBraKet_toEuclideanLin_apply (φ χ v : EuclideanSpace ℂ (Fin 2)) :
    Matrix.toEuclideanLin (outerBraKet φ χ) v = ⟪χ, v⟫_ℂ • φ := by
  ext a
  rw [toEuclideanLin_apply_vec, WithLp.ofLp_toLp, PiLp.smul_apply, smul_eq_mul,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp only [outerBraKet, Matrix.mulVec, Matrix.of_apply, dotProduct, Fin.sum_univ_two,
    Pi.star_apply]
  ring

/-- Structure coefficients $\alpha^{(m)}_{jk}$ for $m \in \{0, 1, 2\}$ and $j, k \in \{0, 1\}$:
$\alpha^{(1)}_{jk} = -i(1 - \delta_{jk})$, $\alpha^{(2)}_{jk} = (-1)^j \delta_{jk}$, and
$\alpha^{(3)}_{jk} = i(-1)^j(1 - \delta_{jk})$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def alphaCoeff (m : Fin 3) (j k : Fin 2) : ℂ :=
  match m with
  | 0 => (-I) * if j = k then 0 else 1
  | 1 => ((-1 : ℂ) ^ (j : ℕ)) * if j = k then 1 else 0
  | 2 => I * ((-1 : ℂ) ^ (j : ℕ)) * if j = k then 0 else 1

/-- Generator $T^{(\gamma)}_m$ defined from the bi-orthogonal vectors $\lvert \phi_j \rangle,
\lvert \chi_k \rangle$ by
$T^{(\gamma)}_m = \frac{1}{2} \sum_{j,k=1}^2 \frac{\alpha^{(m)}_{jk}}{\omega^{\delta_{m3}}}
\lvert \phi_j \rangle \langle \chi_k \rvert$
with $\omega = \cos\vartheta$. -/
@[nolint defsWithUnderscore]
noncomputable def deformedGeneratorFromBiorthogonal (θ : ℝ) (m : Fin 3) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / 2 : ℂ) / (if m = 2 then Complex.cos θ else 1)) •
    ∑ j : Fin 2, ∑ k : Fin 2, alphaCoeff m j k • outerBraKet (auerbachPhi θ j) (auerbachChi θ k)

/-- Explicit $2 \times 2$ complex matrix generators of the deformed $\mathfrak{so}(2, 1)$ algebra
parametrized by $\gamma \in \mathbb{C}$:
$T^{(\gamma)}_1 = \frac{1}{2}\begin{pmatrix} -i & \gamma \\ \gamma & i \end{pmatrix}$,
$T^{(\gamma)}_2 = \frac{1}{2}\begin{pmatrix} -i\gamma & 1 \\ 1 & i\gamma \end{pmatrix}$,
$T^{(\gamma)}_3 = \frac{1}{2}\begin{pmatrix} 0 & -i \\ i & 0 \end{pmatrix}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def deformedGenerator (γ : ℂ) (m : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  match m with
  | 0 => Matrix.of fun a b ↦
      match a, b with
      | 0, 0 => -I / 2
      | 0, 1 => γ / 2
      | 1, 0 => γ / 2
      | 1, 1 => I / 2
  | 1 => Matrix.of fun a b ↦
      match a, b with
      | 0, 0 => -I * γ / 2
      | 0, 1 => 1 / 2
      | 1, 0 => 1 / 2
      | 1, 1 => I * γ / 2
  | 2 => Matrix.of fun a b ↦
      match a, b with
      | 0, 0 => 0
      | 0, 1 => -I / 2
      | 1, 0 => I / 2
      | 1, 1 => 0

private lemma inv_sqrt_two_mul_star_inv_sqrt_two :
    ((Real.sqrt 2 : ℂ))⁻¹ * star ((Real.sqrt 2 : ℂ))⁻¹ = (1 / 2 : ℂ) := by
  simp only [star_def, map_inv₀, Complex.conj_ofReal]
  rw [← mul_inv]
  norm_cast
  rw [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private lemma exp_sub_exp_neg_eq_two_mul_I_sin (θ : ℝ) :
    Complex.exp (I * ↑θ) - Complex.exp (-I * ↑θ) = 2 * I * Complex.sin ↑θ := by
  have h1 : I * (↑θ : ℂ) = ↑θ * I := mul_comm _ _
  have h2 : -I * (↑θ : ℂ) = (-↑θ) * I := by ring
  rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  ring

private lemma exp_add_exp_neg_eq_two_mul_cos (θ : ℝ) :
    Complex.exp (I * ↑θ) + Complex.exp (-I * ↑θ) = 2 * Complex.cos ↑θ := by
  have h1 : I * (↑θ : ℂ) = ↑θ * I := mul_comm _ _
  have h2 : -I * (↑θ : ℂ) = (-↑θ) * I := by ring
  rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  ring

/-- Whenever $\omega = \cos\vartheta \neq 0$, the outer-product generators built from
$\lvert \phi_j \rangle, \lvert \chi_k \rangle$ coincide entrywise with the explicit matrices
$T^{(\gamma)}_m$ at $\gamma = \sin\vartheta$. -/
theorem deformedGeneratorFromBiorthogonal_eq {θ : ℝ} (hω : Real.cos θ ≠ 0) (m : Fin 3) :
    deformedGeneratorFromBiorthogonal θ m = deformedGenerator (Complex.sin θ) m := by
  have hωC : (Complex.cos θ) ≠ 0 := by exact_mod_cast hω
  have hhalf := inv_sqrt_two_mul_star_inv_sqrt_two
  have hsin := exp_sub_exp_neg_eq_two_mul_I_sin θ
  have hcos := exp_add_exp_neg_eq_two_mul_cos θ
  have hI : I * I = -1 := Complex.I_mul_I
  have hθ_star : star (↑θ : ℂ) = ↑θ := by
    rw [star_def, Complex.conj_ofReal]
  have hzero_star : star (0 : ℂ) = 0 := star_zero ℂ
  have he_pos : Complex.exp (I * (↑θ * (1 / 2))) ^ 2 = Complex.exp (I * ↑θ) := by
    rw [sq, ← Complex.exp_add]; congr 1; ring
  have he_neg : Complex.exp (I * (↑θ * (-1 / 2))) ^ 2 = Complex.exp (-I * ↑θ) := by
    rw [sq, ← Complex.exp_add]; congr 1; ring
  have he_one : Complex.exp (I * (↑θ * (1 / 2))) * Complex.exp (I * (↑θ * (-1 / 2))) = 1 := by
    rw [← Complex.exp_add]
    have h0 : I * (↑θ * (1 / 2)) + I * (↑θ * (-1 / 2)) = 0 := by ring
    rw [h0, Complex.exp_zero]
  have he_one' : Complex.exp (I * (↑θ * (-1 / 2))) * Complex.exp (I * (↑θ * (1 / 2))) = 1 := by
    rw [mul_comm]
    exact he_one
  have hif : ∀ h : 2 < 3,
      (if (⟨2, h⟩ : Fin 3) = 2 then Complex.cos ↑θ else 1) = Complex.cos ↑θ := fun _ ↦ rfl
  ext a b
  fin_cases m <;> fin_cases a <;> fin_cases b <;>
    simp only [deformedGeneratorFromBiorthogonal, deformedGenerator, alphaCoeff, outerBraKet,
      auerbachPhi_apply, auerbachChi_apply, Fin.sum_univ_two, Fin.isValue,
      Matrix.smul_apply, Matrix.add_apply, Matrix.of_apply, ↓reduceIte,
      Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, Fin.reduceEq,
      smul_eq_mul, mul_zero, mul_one, div_one, star_mul']
  all_goals
    simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, pow_zero, pow_one,
      star_one, star_neg]
    simp only [star_def, ← Complex.exp_conj, map_mul, map_sub, map_neg, map_div₀, map_one,
      map_ofNat, Complex.conj_I, neg_neg]
    simp only [← star_def, hθ_star, hzero_star]
    ring_nf
  all_goals
    simp only [hhalf, mul_assoc, mul_left_comm ((Real.sqrt 2 : ℂ)⁻¹)]
  · calc
      _ = -(I * (1 / 2) *
          (Complex.exp (I * (↑θ * (-1 / 2))) * Complex.exp (I * (↑θ * (1 / 2))))) := by ring
      _ = I * (-1 / 2) := by rw [he_one']; ring
  · rw [he_pos, he_neg]
    calc
      _ = (-I / 4) * (Complex.exp (I * ↑θ) - Complex.exp (-I * ↑θ)) := by ring
      _ = (-I / 4) * (2 * I * Complex.sin ↑θ) := by rw [hsin]
      _ = -(I * I) * (Complex.sin ↑θ * (1 / 2)) := by ring
      _ = Complex.sin ↑θ * (1 / 2) := by rw [hI]; ring
  · rw [he_pos, he_neg]
    calc
      _ = (-I / 4) * (Complex.exp (I * ↑θ) - Complex.exp (-I * ↑θ)) := by ring
      _ = (-I / 4) * (2 * I * Complex.sin ↑θ) := by rw [hsin]
      _ = -(I * I) * (Complex.sin ↑θ * (1 / 2)) := by ring
      _ = Complex.sin ↑θ * (1 / 2) := by rw [hI]; ring
  · calc
      _ = I * (1 / 2) *
          (Complex.exp (I * (↑θ * (1 / 2))) * Complex.exp (I * (↑θ * (-1 / 2)))) := by ring
      _ = I * (1 / 2) := by rw [he_one]; ring
  · rw [he_pos, he_neg]
    calc
      _ = (-1 / 4 : ℂ) * (Complex.exp (I * ↑θ) - Complex.exp (-I * ↑θ)) := by ring
      _ = (-1 / 4 : ℂ) * (2 * I * Complex.sin ↑θ) := by rw [hsin]
      _ = I * (Complex.sin ↑θ * (-1 / 2)) := by ring
  · calc
      _ = (1 / 2 : ℂ) *
          (Complex.exp (I * (↑θ * (-1 / 2))) * Complex.exp (I * (↑θ * (1 / 2)))) := by ring
      _ = 1 / 2 := by rw [he_one']; ring
  · calc
      _ = (1 / 2 : ℂ) *
          (Complex.exp (I * (↑θ * (1 / 2))) * Complex.exp (I * (↑θ * (-1 / 2)))) := by ring
      _ = 1 / 2 := by rw [he_one]; ring
  · rw [he_pos, he_neg]
    calc
      _ = (1 / 4 : ℂ) * (Complex.exp (I * ↑θ) - Complex.exp (-I * ↑θ)) := by ring
      _ = (1 / 4 : ℂ) * (2 * I * Complex.sin ↑θ) := by rw [hsin]
      _ = I * (Complex.sin ↑θ * (1 / 2)) := by ring
  · rw [he_pos, he_neg, hif]
    calc
      _ = (-I / 4) * (Complex.exp (I * ↑θ) + Complex.exp (-I * ↑θ)) / Complex.cos ↑θ := by ring
      _ = (-I / 4) * (2 * Complex.cos ↑θ) / Complex.cos ↑θ := by rw [hcos]
      _ = I * (-1 / 2) := by field_simp [hωC]; ring
  · rw [he_pos, he_neg, hif]
    calc
      _ = (I / 4) * (Complex.exp (I * ↑θ) + Complex.exp (-I * ↑θ)) / Complex.cos ↑θ := by ring
      _ = (I / 4) * (2 * Complex.cos ↑θ) / Complex.cos ↑θ := by rw [hcos]
      _ = I * (1 / 2) := by field_simp [hωC]; ring

/-- Totally antisymmetric Levi-Civita symbol $\epsilon_{jkl}$ on $\mathrm{Fin}\,3$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def leviCivita3 (j k l : Fin 3) : ℂ :=
  if (j = 0 ∧ k = 1 ∧ l = 2) ∨ (j = 1 ∧ k = 2 ∧ l = 0) ∨ (j = 2 ∧ k = 0 ∧ l = 1) then 1
  else if (j = 0 ∧ k = 2 ∧ l = 1) ∨ (j = 2 ∧ k = 1 ∧ l = 0) ∨ (j = 1 ∧ k = 0 ∧ l = 2) then -1
  else 0

/-- Componentwise deformed $\mathfrak{so}(2, 1)$ Lie brackets of $T^{(\gamma)}_1, T^{(\gamma)}_2,
T^{(\gamma)}_3$:
$[T^{(\gamma)}_1, T^{(\gamma)}_2] = (1 - \gamma^2) T^{(\gamma)}_3$,
$[T^{(\gamma)}_2, T^{(\gamma)}_3] = -T^{(\gamma)}_1$, and
$[T^{(\gamma)}_3, T^{(\gamma)}_1] = T^{(\gamma)}_2$. -/
theorem lieBracket_deformedGenerator (γ : ℂ) :
    ⁅deformedGenerator γ 0, deformedGenerator γ 1⁆ = (1 - γ ^ 2) • deformedGenerator γ 2 ∧
    ⁅deformedGenerator γ 1, deformedGenerator γ 2⁆ = -deformedGenerator γ 0 ∧
    ⁅deformedGenerator γ 2, deformedGenerator γ 0⁆ = deformedGenerator γ 1 := by
  have hI : I * I = -1 := Complex.I_mul_I
  refine ⟨?_, ?_, ?_⟩
  · ext a b
    fin_cases a <;> fin_cases b <;>
      simp only [Ring.lie_def, deformedGenerator, Matrix.sub_apply, Matrix.mul_apply,
        Matrix.smul_apply, Matrix.of_apply, Fin.sum_univ_two, smul_eq_mul]
    · ring
    · ring
    · ring
    · ring
  · ext a b
    fin_cases a <;> fin_cases b <;>
      simp only [Ring.lie_def, deformedGenerator, Matrix.sub_apply, Matrix.neg_apply,
        Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two]
    · ring
    · calc
        _ = (1 / 2 : ℂ) * (I * I) * γ := by ring
        _ = -(γ / 2) := by rw [hI]; ring
    · calc
        _ = (1 / 2 : ℂ) * (I * I) * γ := by ring
        _ = -(γ / 2) := by rw [hI]; ring
    · ring
  · ext a b
    fin_cases a <;> fin_cases b <;>
      simp only [Ring.lie_def, deformedGenerator, Matrix.sub_apply, Matrix.mul_apply,
        Matrix.of_apply, Fin.sum_univ_two]
    · ring
    · calc
        _ = -(1 / 2 : ℂ) * (I * I) := by ring
        _ = 1 / 2 := by rw [hI]; ring
    · calc
        _ = -(1 / 2 : ℂ) * (I * I) := by ring
        _ = 1 / 2 := by rw [hI]; ring
    · ring

/-- Unified Levi-Civita form of the deformed $\mathfrak{so}(2, 1)$ commutation relations:
$[T^{(\gamma)}_j, T^{(\gamma)}_k] = \sum_{l=1}^3 (-1)^{\delta_{l1}}(1 - \gamma^2 \delta_{l3})
\epsilon_{jkl} T^{(\gamma)}_l$
for all $j, k \in \{0, 1, 2\}$. -/
theorem lieBracket_deformedGenerator_leviCivita (γ : ℂ) (j k : Fin 3) :
    ⁅deformedGenerator γ j, deformedGenerator γ k⁆ =
      ∑ l : Fin 3,
        (((-1 : ℂ) ^ (if l = 0 then 1 else 0)) *
          (1 - γ ^ 2 * (if l = 2 then 1 else 0)) *
          leviCivita3 j k l) • deformedGenerator γ l := by
  obtain ⟨h01, h12, h20⟩ := lieBracket_deformedGenerator γ
  fin_cases j <;> fin_cases k <;>
    simp only [Fin.sum_univ_three, leviCivita3, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, Fin.reduceEq, and_false, false_and,
      and_self, true_or, or_true, or_self, pow_zero, pow_one, mul_zero, mul_one, sub_zero,
      zero_smul, one_smul, neg_one_smul, add_zero, zero_add]
  · exact sub_self _
  · rw [h01]; module
  · rw [Ring.lie_def, ← neg_sub, ← Ring.lie_def, h20]; module
  · rw [Ring.lie_def, ← neg_sub, ← Ring.lie_def, h01]; module
  · exact sub_self _
  · exact h12
  · exact h20
  · rw [Ring.lie_def, ← neg_sub, ← Ring.lie_def, h12]; module
  · exact sub_self _

/-- Quadratic Casimir element of the deformed $\mathfrak{so}(2, 1)$ matrix representation:
$\mathcal{C}_T = (T^{(\gamma)}_1)^2 - (T^{(\gamma)}_2)^2 - (1 - \gamma^2)(T^{(\gamma)}_3)^2$. -/
@[nolint defsWithUnderscore]
noncomputable def deformedCasimirMatrix (γ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  deformedGenerator γ 0 ^ 2 - deformedGenerator γ 1 ^ 2 -
    (1 - γ ^ 2) • deformedGenerator γ 2 ^ 2

/-- In the $2 \times 2$ matrix representation, the Casimir element evaluates to the scalar matrix
$-\frac{3(1 - \gamma^2)}{4} I_2$. -/
theorem deformedCasimirMatrix_eq_smul_one (γ : ℂ) :
    deformedCasimirMatrix γ =
      (-(3 * (1 - γ ^ 2) / 4)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hI : I ^ 2 = -1 := Complex.I_sq
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp only [deformedCasimirMatrix, deformedGenerator, sq, Matrix.sub_apply, Matrix.mul_apply,
      Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, Fin.sum_univ_two, Fin.isValue,
      ↓reduceIte, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, smul_eq_mul]
  · ring_nf
    rw [hI]
    ring
  · ring
  · ring
  · ring_nf
    rw [hI]
    ring

/-- The Casimir element $\mathcal{C}_T$ commutes with every generator $T^{(\gamma)}_m$. -/
theorem commute_deformedCasimirMatrix (γ : ℂ) (m : Fin 3) :
    Commute (deformedCasimirMatrix γ) (deformedGenerator γ m) := by
  rw [deformedCasimirMatrix_eq_smul_one]
  exact (Commute.one_left _).smul_left _

/-- At $|\gamma| = 1$ ($\gamma^2 = 1$), the Casimir element $\mathcal{C}_T$ vanishes
identically; see `deformedLieSubalgebra_not_isSemisimple_of_sq_eq_one` for the corresponding
loss of Lie-algebraic semi-simplicity (`main.tex` line 201). -/
theorem deformedCasimirMatrix_of_sq_eq_one {γ : ℂ} (hγ : γ ^ 2 = 1) :
    deformedCasimirMatrix γ = 0 := by
  rw [deformedCasimirMatrix_eq_smul_one, hγ]
  simp

section

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

private lemma deformedGenerator_lie_mem (γ : ℂ) (i j : Fin 3) :
    ⁅deformedGenerator γ i, deformedGenerator γ j⁆ ∈
      Submodule.span ℂ (Set.range (deformedGenerator γ)) := by
  obtain ⟨h01, h12, h20⟩ := lieBracket_deformedGenerator γ
  have hmem : ∀ m : Fin 3, deformedGenerator γ m ∈
      Submodule.span ℂ (Set.range (deformedGenerator γ)) :=
    fun m ↦ Submodule.subset_span ⟨m, rfl⟩
  have h10 : ⁅deformedGenerator γ 1, deformedGenerator γ 0⁆ =
      -(1 - γ ^ 2) • deformedGenerator γ 2 := by
    rw [← lie_skew, h01, neg_smul]
  have h21 : ⁅deformedGenerator γ 2, deformedGenerator γ 1⁆ =
      deformedGenerator γ 0 := by
    rw [← lie_skew, h12, neg_neg]
  have h02 : ⁅deformedGenerator γ 0, deformedGenerator γ 2⁆ =
      -deformedGenerator γ 1 := by
    rw [← lie_skew, h20]
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · rw [lie_self]; exact Submodule.zero_mem _
  · rw [h01]; exact Submodule.smul_mem _ _ (hmem 2)
  · rw [h02]; exact Submodule.neg_mem _ (hmem 1)
  · rw [h10]; exact Submodule.smul_mem _ _ (hmem 2)
  · rw [lie_self]; exact Submodule.zero_mem _
  · rw [h12]; exact Submodule.neg_mem _ (hmem 0)
  · rw [h20]; exact hmem 1
  · rw [h21]; exact hmem 0
  · rw [lie_self]; exact Submodule.zero_mem _

/-- The complex matrix Lie subalgebra of $M_2(\mathbb{C})$ spanned by the deformed generators
$\{T^{(\gamma)}_1, T^{(\gamma)}_2, T^{(\gamma)}_3\}$. -/
@[nolint defsWithUnderscore]
noncomputable def deformedLieSubalgebra (γ : ℂ) :
    LieSubalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ) where
  toSubmodule := Submodule.span ℂ (Set.range (deformedGenerator γ))
  lie_mem' := by
    intro x y hx hy
    change x ∈ Submodule.span ℂ (Set.range (deformedGenerator γ)) at hx
    change y ∈ Submodule.span ℂ (Set.range (deformedGenerator γ)) at hy
    rw [Submodule.mem_span_range_iff_exists_fun] at hx hy
    obtain ⟨c, rfl⟩ := hx
    obtain ⟨d, rfl⟩ := hy
    change ⁅∑ i : Fin 3, c i • deformedGenerator γ i,
        ∑ j : Fin 3, d j • deformedGenerator γ j⁆ ∈
      Submodule.span ℂ (Set.range (deformedGenerator γ))
    simp only [Fin.sum_univ_three, add_lie, lie_add, smul_lie, lie_smul]
    refine Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (deformedGenerator_lie_mem γ 0 0))
        (Submodule.smul_mem _ _ (deformedGenerator_lie_mem γ 1 0)))
        (Submodule.smul_mem _ _ (deformedGenerator_lie_mem γ 2 0))))
      (Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (deformedGenerator_lie_mem γ 0 1))
        (Submodule.smul_mem _ _ (deformedGenerator_lie_mem γ 1 1)))
        (Submodule.smul_mem _ _ (deformedGenerator_lie_mem γ 2 1)))))
      (Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (deformedGenerator_lie_mem γ 0 2))
        (Submodule.smul_mem _ _ (deformedGenerator_lie_mem γ 1 2)))
        (Submodule.smul_mem _ _ (deformedGenerator_lie_mem γ 2 2))))

/-- Each generator $T^{(\gamma)}_m$ belongs to `deformedLieSubalgebra γ`. -/
theorem deformedGenerator_mem_deformedLieSubalgebra (γ : ℂ) (m : Fin 3) :
    deformedGenerator γ m ∈ deformedLieSubalgebra γ :=
  Submodule.subset_span ⟨m, rfl⟩

private noncomputable def deformedGenSub (γ : ℂ) (m : Fin 3) : deformedLieSubalgebra γ :=
  ⟨deformedGenerator γ m, deformedGenerator_mem_deformedLieSubalgebra γ m⟩

private lemma deformedGenSub_bracket (γ : ℂ) :
    ⁅deformedGenSub γ 0, deformedGenSub γ 1⁆ = (1 - γ ^ 2) • deformedGenSub γ 2 ∧
    ⁅deformedGenSub γ 1, deformedGenSub γ 2⁆ = -deformedGenSub γ 0 ∧
    ⁅deformedGenSub γ 2, deformedGenSub γ 0⁆ = deformedGenSub γ 1 := by
  obtain ⟨h01, h12, h20⟩ := lieBracket_deformedGenerator γ
  refine ⟨Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_⟩ <;> simpa [deformedGenSub]

private lemma deformedGenerator_one_eq_smul_zero {γ : ℂ} (hγ : γ ^ 2 = 1) :
    deformedGenerator γ 1 = γ • deformedGenerator γ 0 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp only [deformedGenerator, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  · ring
  · calc (1 / 2 : ℂ) = (γ ^ 2) * (1 / 2) := by rw [hγ, one_mul]
      _ = γ * (γ / 2) := by ring
  · calc (1 / 2 : ℂ) = (γ ^ 2) * (1 / 2) := by rw [hγ, one_mul]
      _ = γ * (γ / 2) := by ring
  · ring

private lemma deformedGenSub_zero_ne_zero (γ : ℂ) : deformedGenSub γ 0 ≠ 0 := by
  intro h
  have h00 : (deformedGenerator γ 0) 0 0 = 0 := by
    have hv := congrArg (fun x : deformedLieSubalgebra γ ↦ (x : Matrix (Fin 2) (Fin 2) ℂ) 0 0) h
    simpa [deformedGenSub] using hv
  simp only [deformedGenerator, Matrix.of_apply] at h00
  apply Complex.I_ne_zero
  calc I = -(-I / 2 * 2) := by ring
    _ = -(0 * 2) := by rw [h00]
    _ = 0 := by ring

private lemma mem_deformedLieSubalgebra_of_sq_eq_one {γ : ℂ} (hγ : γ ^ 2 = 1)
    (x : deformedLieSubalgebra γ) :
    ∃ a b : ℂ, x = a • deformedGenSub γ 0 + b • deformedGenSub γ 2 := by
  have hx : (x : Matrix (Fin 2) (Fin 2) ℂ) ∈
      Submodule.span ℂ (Set.range (deformedGenerator γ)) := x.2
  rw [Submodule.mem_span_range_iff_exists_fun] at hx
  obtain ⟨c, hc⟩ := hx
  refine ⟨c 0 + c 1 * γ, c 2, Subtype.ext ?_⟩
  change (x : Matrix (Fin 2) (Fin 2) ℂ) =
    (c 0 + c 1 * γ) • deformedGenerator γ 0 + c 2 • deformedGenerator γ 2
  rw [← hc, Fin.sum_univ_three, deformedGenerator_one_eq_smul_zero hγ, smul_smul, add_smul]

private noncomputable def singularAbelianIdeal {γ : ℂ} (hγ : γ ^ 2 = 1) :
    LieIdeal ℂ (deformedLieSubalgebra γ) where
  toSubmodule := Submodule.span ℂ {deformedGenSub γ 0}
  lie_mem := by
    intro x y hy
    change y ∈ Submodule.span ℂ {deformedGenSub γ 0} at hy
    rw [Submodule.mem_span_singleton] at hy
    obtain ⟨c, rfl⟩ := hy
    obtain ⟨a, b, rfl⟩ := mem_deformedLieSubalgebra_of_sq_eq_one hγ x
    obtain ⟨_, _, h20⟩ := deformedGenSub_bracket γ
    have h20' : ⁅deformedGenSub γ 2, deformedGenSub γ 0⁆ = γ • deformedGenSub γ 0 := by
      rw [h20]
      exact Subtype.ext (deformedGenerator_one_eq_smul_zero hγ)
    change ⁅a • deformedGenSub γ 0 + b • deformedGenSub γ 2, c • deformedGenSub γ 0⁆ ∈
      Submodule.span ℂ {deformedGenSub γ 0}
    rw [add_lie, smul_lie, smul_lie, lie_smul, lie_smul, lie_self, smul_zero, smul_zero,
      zero_add, h20', smul_smul, smul_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

private lemma singularAbelianIdeal_ne_bot {γ : ℂ} (hγ : γ ^ 2 = 1) :
    singularAbelianIdeal hγ ≠ ⊥ := by
  intro hbot
  have hmem : deformedGenSub γ 0 ∈ singularAbelianIdeal hγ :=
    Submodule.subset_span (Set.mem_singleton _)
  rw [hbot] at hmem
  exact deformedGenSub_zero_ne_zero γ ((LieSubmodule.mem_bot _).mp hmem)

private lemma singularAbelianIdeal_isLieAbelian {γ : ℂ} (hγ : γ ^ 2 = 1) :
    IsLieAbelian (singularAbelianIdeal hγ) := by
  constructor
  intro ⟨x, hx⟩ ⟨y, hy⟩
  change x ∈ Submodule.span ℂ {deformedGenSub γ 0} at hx
  change y ∈ Submodule.span ℂ {deformedGenSub γ 0} at hy
  rw [Submodule.mem_span_singleton] at hx hy
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  ext1
  simp [smul_lie, lie_smul, lie_self]

/-- At $|\gamma| = 1$ ($\gamma^2 = 1$), the deformed matrix Lie algebra
`deformedLieSubalgebra γ` contains a nonzero abelian ideal (`main.tex` line 201). -/
theorem exists_nonzero_abelian_ideal_deformedLieSubalgebra_of_sq_eq_one {γ : ℂ}
    (hγ : γ ^ 2 = 1) :
    ∃ I : LieIdeal ℂ (deformedLieSubalgebra γ), I ≠ ⊥ ∧ IsLieAbelian I :=
  ⟨singularAbelianIdeal hγ, singularAbelianIdeal_ne_bot hγ, singularAbelianIdeal_isLieAbelian hγ⟩

/-- At $|\gamma| = 1$ ($\gamma^2 = 1$), the deformed matrix Lie algebra
`deformedLieSubalgebra γ` is solvable (`main.tex` line 201). -/
theorem deformedLieSubalgebra_isSolvable_of_sq_eq_one {γ : ℂ} (hγ : γ ^ 2 = 1) :
    LieAlgebra.IsSolvable (deformedLieSubalgebra γ) := by
  rw [LieAlgebra.isSolvable_iff ℂ]
  refine ⟨2, ?_⟩
  have h1 : LieAlgebra.derivedSeriesOfIdeal ℂ (deformedLieSubalgebra γ) 1 ⊤ ≤
      singularAbelianIdeal hγ := by
    rw [LieAlgebra.derivedSeriesOfIdeal_succ, LieAlgebra.derivedSeriesOfIdeal_zero,
      LieSubmodule.lie_le_iff]
    intro x _ y _
    obtain ⟨a, b, rfl⟩ := mem_deformedLieSubalgebra_of_sq_eq_one hγ x
    obtain ⟨c, d, rfl⟩ := mem_deformedLieSubalgebra_of_sq_eq_one hγ y
    obtain ⟨_, _, h20⟩ := deformedGenSub_bracket γ
    have h20' : ⁅deformedGenSub γ 2, deformedGenSub γ 0⁆ = γ • deformedGenSub γ 0 := by
      rw [h20]
      exact Subtype.ext (deformedGenerator_one_eq_smul_zero hγ)
    have h02' : ⁅deformedGenSub γ 0, deformedGenSub γ 2⁆ = -(γ • deformedGenSub γ 0) := by
      rw [← lie_skew, h20']
    change ⁅a • deformedGenSub γ 0 + b • deformedGenSub γ 2,
        c • deformedGenSub γ 0 + d • deformedGenSub γ 2⁆ ∈
      Submodule.span ℂ {deformedGenSub γ 0}
    simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, smul_zero, add_zero, zero_add,
      h02', h20', smul_neg, smul_smul]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))
      (Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))))
  rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ, eq_bot_iff,
    LieSubmodule.lie_le_iff]
  intro x hx y hy
  have hx' : x ∈ singularAbelianIdeal hγ := h1 hx
  have hy' : y ∈ singularAbelianIdeal hγ := h1 hy
  change x ∈ Submodule.span ℂ {deformedGenSub γ 0} at hx'
  change y ∈ Submodule.span ℂ {deformedGenSub γ 0} at hy'
  rw [Submodule.mem_span_singleton] at hx' hy'
  obtain ⟨a, rfl⟩ := hx'
  obtain ⟨b, rfl⟩ := hy'
  simp [smul_lie, lie_smul, lie_self]

/-- At $|\gamma| = 1$ ($\gamma^2 = 1$), the Killing form of `deformedLieSubalgebra γ` has
nontrivial kernel (containing $T^{(\gamma)}_1$), hence is degenerate (`main.tex` line 201). -/
theorem killingForm_deformedLieSubalgebra_degenerate_of_sq_eq_one {γ : ℂ} (hγ : γ ^ 2 = 1) :
    LinearMap.ker (killingForm ℂ (deformedLieSubalgebra γ)) ≠ ⊥ ∧
      ¬ LieAlgebra.IsKilling ℂ (deformedLieSubalgebra γ) := by
  have hker : deformedGenSub γ 0 ∈
      LinearMap.ker (killingForm ℂ (deformedLieSubalgebra γ)) := by
    rw [LinearMap.mem_ker]
    ext y
    rw [LinearMap.zero_apply, killingForm_apply_apply]
    have hcomp : LieAlgebra.ad ℂ (deformedLieSubalgebra γ) (deformedGenSub γ 0) ∘ₗ
        LieAlgebra.ad ℂ (deformedLieSubalgebra γ) y = 0 := by
      ext z
      simp only [LinearMap.comp_apply, LieAlgebra.ad_apply, LinearMap.zero_apply]
      obtain ⟨c, d, hcd⟩ := mem_deformedLieSubalgebra_of_sq_eq_one hγ y
      obtain ⟨a, b, hab⟩ := mem_deformedLieSubalgebra_of_sq_eq_one hγ z
      obtain ⟨_, _, h20⟩ := deformedGenSub_bracket γ
      have h20' : ⁅deformedGenSub γ 2, deformedGenSub γ 0⁆ = γ • deformedGenSub γ 0 := by
        rw [h20]
        exact Subtype.ext (deformedGenerator_one_eq_smul_zero hγ)
      have h02' : ⁅deformedGenSub γ 0, deformedGenSub γ 2⁆ = -(γ • deformedGenSub γ 0) := by
        rw [← lie_skew, h20']
      rw [hcd, hab]
      simp [add_lie, lie_add, smul_lie, lie_smul, lie_self, h02', h20']
    rw [hcomp, map_zero]
  have hne_bot : LinearMap.ker (killingForm ℂ (deformedLieSubalgebra γ)) ≠ ⊥ := by
    intro hbot
    rw [hbot] at hker
    exact deformedGenSub_zero_ne_zero γ ((Submodule.mem_bot ℂ).mp hker)
  refine ⟨hne_bot, fun hk ↦ ?_⟩
  exact hne_bot hk.ker_killingForm_eq_bot

/-- At $|\gamma| = 1$ ($\gamma^2 = 1$), the deformed matrix Lie algebra
`deformedLieSubalgebra γ` is not semi-simple (`main.tex` line 201). -/
theorem deformedLieSubalgebra_not_isSemisimple_of_sq_eq_one {γ : ℂ} (hγ : γ ^ 2 = 1) :
    ¬ LieAlgebra.IsSemisimple ℂ (deformedLieSubalgebra γ) := by
  intro hss
  have htriv : LieAlgebra.HasTrivialRadical ℂ (deformedLieSubalgebra γ) := inferInstance
  rw [LieAlgebra.hasTrivialRadical_iff_no_abelian_ideals] at htriv
  obtain ⟨I, hI_ne, hI_ab⟩ := exists_nonzero_abelian_ideal_deformedLieSubalgebra_of_sq_eq_one hγ
  exact hI_ne (htriv I hI_ab)

private lemma deformedLieSubalgebra_linearIndependent {γ : ℂ} (hγ : γ ^ 2 ≠ 1) :
    LinearIndependent ℂ (deformedGenSub γ) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hmat : ∑ m : Fin 3, c m • deformedGenerator γ m = 0 := by
    have := congrArg Subtype.val hc
    simpa [deformedGenSub] using this
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) hmat
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) hmat
  have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 0) hmat
  simp only [Fin.sum_univ_three, Fin.isValue, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.zero_apply, deformedGenerator, Matrix.of_apply, smul_eq_mul, mul_zero,
    add_zero] at h00 h01 h10
  have h1_sub_ne : 1 - γ ^ 2 ≠ 0 := sub_ne_zero.mpr hγ.symm
  have hc2 : c 2 = 0 := by
    have : -I * c 2 = 0 := by linear_combination h01 - h10
    exact (mul_eq_zero.mp this).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)
  have hc01_a : c 0 + γ * c 1 = 0 := by
    have : (-I / 2) * (c 0 + γ * c 1) = 0 := by linear_combination h00
    exact (mul_eq_zero.mp this).resolve_left (by simp [Complex.I_ne_zero])
  have hc01_b : γ * c 0 + c 1 = 0 := by
    have : (1 / 2 : ℂ) * (γ * c 0 + c 1) = 0 := by
      rw [hc2] at h01; linear_combination h01
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  have hc1 : c 1 = 0 := by
    have : (1 - γ ^ 2) * c 1 = 0 := by linear_combination hc01_b - γ * hc01_a
    exact (mul_eq_zero.mp this).resolve_left h1_sub_ne
  have hc0 : c 0 = 0 := by linear_combination hc01_a - γ * hc1
  intro i
  fin_cases i <;> assumption

private lemma deformedGenSub_span_top (γ : ℂ) :
    Submodule.span ℂ (Set.range (deformedGenSub γ)) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx : (x : Matrix (Fin 2) (Fin 2) ℂ) ∈
      Submodule.span ℂ (Set.range (deformedGenerator γ)) := x.2
  rw [Submodule.mem_span_range_iff_exists_fun] at hx ⊢
  obtain ⟨c, hc⟩ := hx
  refine ⟨c, Subtype.ext ?_⟩
  simpa [deformedGenSub] using hc

private noncomputable def deformedLieSubalgebraBasis {γ : ℂ} (hγ : γ ^ 2 ≠ 1) :
    Module.Basis (Fin 3) ℂ (deformedLieSubalgebra γ) :=
  (Module.Basis.span (deformedLieSubalgebra_linearIndependent hγ)).map
    (LinearEquiv.ofTop _ (deformedGenSub_span_top γ))

private lemma deformedLieSubalgebraBasis_apply {γ : ℂ} (hγ : γ ^ 2 ≠ 1) (m : Fin 3) :
    deformedLieSubalgebraBasis hγ m = deformedGenSub γ m := by
  simp [deformedLieSubalgebraBasis]

private lemma killingForm_deformedLieSubalgebraBasis {γ : ℂ} (hγ : γ ^ 2 ≠ 1) (i j : Fin 3) :
    killingForm ℂ (deformedLieSubalgebra γ)
        (deformedLieSubalgebraBasis hγ i) (deformedLieSubalgebraBasis hγ j) =
      if i = j then (match i with | 0 => -2 * (1 - γ ^ 2) | 1 => 2 * (1 - γ ^ 2) | 2 => 2)
      else 0 := by
  let b := deformedLieSubalgebraBasis hγ
  rw [killingForm_apply_apply, LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  simp only [LinearMap.toMatrix_apply, LinearMap.comp_apply, LieAlgebra.ad_apply, Matrix.diag,
    Fin.sum_univ_three]
  dsimp [b]
  simp only [deformedLieSubalgebraBasis_apply hγ]
  obtain ⟨h01, h12, h20⟩ := deformedGenSub_bracket γ
  have h10 : ⁅deformedGenSub γ 1, deformedGenSub γ 0⁆ = -(1 - γ ^ 2) • deformedGenSub γ 2 := by
    rw [← lie_skew, h01, neg_smul]
  have h21 : ⁅deformedGenSub γ 2, deformedGenSub γ 1⁆ = deformedGenSub γ 0 := by
    rw [← lie_skew, h12, neg_neg]
  have h02 : ⁅deformedGenSub γ 0, deformedGenSub γ 2⁆ = -deformedGenSub γ 1 := by
    rw [← lie_skew, h20]
  have hr : ∀ m k : Fin 3,
      (deformedLieSubalgebraBasis hγ).repr (deformedGenSub γ m) k = if m = k then 1 else 0 := by
    intro m k
    rw [← deformedLieSubalgebraBasis_apply hγ m, Module.Basis.repr_self, Finsupp.single_apply]
  fin_cases i <;> fin_cases j <;>
    simp only [lie_self, lie_zero, lie_smul, lie_neg, h01, h10, h12, h21,
      h20, h02, map_zero, map_neg, map_smul, Finsupp.coe_zero, Finsupp.coe_neg,
      Finsupp.coe_smul, Pi.zero_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, hr,
      Fin.isValue, ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      zero_ne_one, one_ne_zero, Fin.reduceEq] <;>
    ring

/-- Whenever $\gamma^2 \neq 1$, the Killing form of `deformedLieSubalgebra γ` is
nondegenerate (`LieAlgebra.IsKilling`). -/
theorem deformedLieSubalgebra_isKilling_of_sq_ne_one {γ : ℂ} (hγ : γ ^ 2 ≠ 1) :
    LieAlgebra.IsKilling ℂ (deformedLieSubalgebra γ) := by
  refine ⟨?_⟩
  rw [eq_bot_iff]
  intro x hx
  rw [LieIdeal.mem_killingCompl] at hx
  let b := deformedLieSubalgebraBasis hγ
  have hpair : ∀ j : Fin 3, killingForm ℂ (deformedLieSubalgebra γ) x (b j) = 0 := by
    intro j
    have hy := hx (b j) trivial
    rw [killingForm_apply_apply] at hy ⊢
    change LinearMap.trace ℂ (deformedLieSubalgebra γ)
      (LieAlgebra.ad ℂ (deformedLieSubalgebra γ) (b j) *
        LieAlgebra.ad ℂ (deformedLieSubalgebra γ) x) = 0 at hy
    rw [LinearMap.trace_mul_comm] at hy
    exact hy
  have hrepr : ∀ j : Fin 3,
      killingForm ℂ (deformedLieSubalgebra γ) x (b j) =
        ∑ i : Fin 3, b.repr x i * killingForm ℂ (deformedLieSubalgebra γ) (b i) (b j) := by
    intro j
    conv_lhs => rw [← b.sum_repr x]
    simp only [map_sum, map_smul, LinearMap.coe_sum, LinearMap.coe_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have h1_sub_ne : 1 - γ ^ 2 ≠ 0 := sub_ne_zero.mpr hγ.symm
  have hc0 : b.repr x 0 = 0 := by
    have h0 := hpair 0
    rw [hrepr 0, Fin.sum_univ_three] at h0
    dsimp [b] at h0
    rw [killingForm_deformedLieSubalgebraBasis hγ 0 0,
      killingForm_deformedLieSubalgebraBasis hγ 1 0,
      killingForm_deformedLieSubalgebraBasis hγ 2 0] at h0
    simp only [↓reduceIte, Fin.reduceEq, mul_zero, add_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_right (mul_ne_zero (by norm_num) h1_sub_ne)
  have hc1 : b.repr x 1 = 0 := by
    have h1 := hpair 1
    rw [hrepr 1, Fin.sum_univ_three] at h1
    dsimp [b] at h1
    rw [killingForm_deformedLieSubalgebraBasis hγ 0 1,
      killingForm_deformedLieSubalgebraBasis hγ 1 1,
      killingForm_deformedLieSubalgebraBasis hγ 2 1] at h1
    simp only [↓reduceIte, Fin.reduceEq, mul_zero, zero_add, add_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_right (mul_ne_zero (by norm_num) h1_sub_ne)
  have hc2 : b.repr x 2 = 0 := by
    have h2 := hpair 2
    rw [hrepr 2, Fin.sum_univ_three] at h2
    dsimp [b] at h2
    rw [killingForm_deformedLieSubalgebraBasis hγ 0 2,
      killingForm_deformedLieSubalgebraBasis hγ 1 2,
      killingForm_deformedLieSubalgebraBasis hγ 2 2] at h2
    simp only [↓reduceIte, Fin.reduceEq, mul_zero, zero_add] at h2
    exact (mul_eq_zero.mp h2).resolve_right (by norm_num)
  rw [LieSubmodule.mem_bot, ← b.sum_repr x, Fin.sum_univ_three, hc0, hc1, hc2]
  simp

/-- Whenever $\gamma^2 \neq 1$, `deformedLieSubalgebra γ` is semi-simple. -/
theorem deformedLieSubalgebra_isSemisimple_of_sq_ne_one {γ : ℂ} (hγ : γ ^ 2 ≠ 1) :
    LieAlgebra.IsSemisimple ℂ (deformedLieSubalgebra γ) := by
  have : LieAlgebra.IsKilling ℂ (deformedLieSubalgebra γ) :=
    deformedLieSubalgebra_isKilling_of_sq_ne_one hγ
  have : Module.Finite ℂ (deformedLieSubalgebra γ) :=
    Module.Finite.of_basis (deformedLieSubalgebraBasis hγ)
  exact inferInstance

/-- Exact characterization of semi-simplicity for the deformed matrix Lie algebra (`main.tex`
line 201): `deformedLieSubalgebra γ` is semi-simple if and only if $\gamma^2 \neq 1$. -/
theorem deformedLieSubalgebra_isSemisimple_iff (γ : ℂ) :
    LieAlgebra.IsSemisimple ℂ (deformedLieSubalgebra γ) ↔ γ ^ 2 ≠ 1 := by
  constructor
  · intro hss hsq
    exact deformedLieSubalgebra_not_isSemisimple_of_sq_eq_one hsq hss
  · exact deformedLieSubalgebra_isSemisimple_of_sq_ne_one

/-- For real deformation parameter $\gamma \in \mathbb{R}$, when $|\gamma| = 1$ the deformed
matrix Lie algebra `deformedLieSubalgebra γ` loses semi-simplicity (`main.tex` line 201). -/
theorem deformedLieSubalgebra_not_isSemisimple_of_abs_eq_one {γ : ℝ} (hγ : |γ| = 1) :
    ¬ LieAlgebra.IsSemisimple ℂ (deformedLieSubalgebra (γ : ℂ)) := by
  have hsqR : γ ^ 2 = 1 := by
    calc γ ^ 2 = |γ| ^ 2 := (sq_abs γ).symm
      _ = 1 := by rw [hγ]; norm_num
  have hsqC : (γ : ℂ) ^ 2 = 1 := by exact_mod_cast hsqR
  exact deformedLieSubalgebra_not_isSemisimple_of_sq_eq_one hsqC

end

end Papers.arxiv_2502_02604
