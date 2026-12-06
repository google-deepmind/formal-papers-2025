module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. A. Hosseini, I. V. Karlin, "Linear
   stability of lattice Boltzmann models with non-ideal equation of state",
   arXiv:2503.07646 (v1), https://arxiv.org/abs/2503.07646v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2503_07646.Equilibrium
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Discrete $\mathrm{D}1\mathrm{Q}3$ Schur--Cohn Stability Analysis for Arbitrary Knudsen Numbers

This module formalizes under standard Lean axioms the all-wavenumber discrete linear stability
analysis of the one-dimensional three-velocity lattice Bhatnagar--Gross--Krook
($\mathrm{D}1\mathrm{Q}3$ LBGK) kinetic scheme from S. A. Hosseini and I. V. Karlin, *Linear
stability of lattice Boltzmann models with non-ideal equation of state* (`arXiv:2503.07646v1`),
covering complex quadratic/cubic Schur--Cohn unit-disk criteria, conservative-variable equilibrium
directional derivatives, exact amplification characteristic-polynomial factorizations, wavenumber
contour reduction onto $k \in \{0, \pi\}$, and the all-Knudsen stability square.

## Main declarations

* `complexQuad_forall_norm_lt_one_iff`, `complexCubic_forall_norm_lt_one_iff`,
  `complexCubic_schur_nonneg_of_forall_norm_le_one`, `complexCubic_forall_norm_le_one_of_tendsto`:
  elementary Schur--Cohn criteria for complex monic quadratic and cubic polynomials on the open and
  closed unit disks (under `Papers.arxiv_2503_07646`).
* `d1q3ConsEquilibrium`, `d1q3EqJacobian`, `hasDerivAt_d1q3ConsEquilibrium_of_eos`,
  `hasDerivAt_d1q3ConsEquilibrium`, `d1q3CollisionMatrix`, `d1q3StreamingDiag`,
  `d1q3AmplificationMatrix`: conservative $\mathrm{D}1\mathrm{Q}3$ equilibrium map, linearized
  equilibrium Jacobian, directional derivative bridges, and discrete Fourier amplification matrix.
* `IsD1Q3SchurCond1`, `IsD1Q3SchurCond2`, `IsD1Q3SchurCond3`, `IsD1Q3DiscreteStrictStableAt`,
  `IsD1Q3DiscreteStableAt`, `IsD1Q3DiscreteStable`: discrete Schur--Cohn stability inequalities
  and spectral stability predicates.
* `isD1Q3DiscreteStrictStableAt_iff`, `isD1Q3SchurCond3_forall_iff`,
  `not_isD1Q3SchurCond3_all_of_zero_and_pi_div_two`, `isD1Q3SchurCond2_and_forall_cond3_iff`,
  `isD1Q3DiscreteStable_of_schurConds`, `isD1Q3DiscreteStable_iff_schurConds`,
  `isD1Q3DiscreteStable_iff_box`: exact Schur--Cohn minor factorizations, contour reduction, square
  characterization, and all-Knudsen discrete linear stability theorems.

## Source correspondence

* Section III.B, Eqs. (29)--(31), Figs. 5--6, and Section V Eqs. (53)--(55).

## Formalization Notes

* In the captions of Figs. 5 and 6 in `arXiv:2503.07646v1`, $\cos^2(k / 2)$ has half-period
  $[0, \pi]$ reaching $0$ at $k = \pi$ rather than $k = \pi / 2$ (where $\cos^2(\pi / 4) = 1 / 2$).
  Condition (31) alone over $k \in [0, 2\pi]$ is the intersection of the $k = 0$ and $k = \pi$
  contours (`isD1Q3SchurCond3_forall_iff`) rather than $k = 0$ and $k = \pi / 2$
  (`not_isD1Q3SchurCond3_all_of_zero_and_pi_div_two`); intersecting with Condition (30) leaves the
  final stability square $0 \le c^+ \le 1$, $-1 \le c^- \le 0$ unchanged.
-/

public section

namespace Papers.arxiv_2503_07646

/-! ### 1. Elementary complex quadratic and cubic Schur--Cohn criteria -/

private theorem mul_lt_mul_of_nonneg_lt {a b c d : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hab : a < b) (hcd : c < d) : a * c < b * d := by nlinarith

private theorem complex_quad_split (B₁ B₀ : ℂ) :
    ∃ z₁ z₂ : ℂ, B₁ = -(z₁ + z₂) ∧ B₀ = z₁ * z₂ ∧
      ∀ z : ℂ, z ^ 2 + B₁ * z + B₀ = (z - z₁) * (z - z₂) := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (B₁ ^ 2 - 4 * B₀) (by norm_num : 0 < 2)
  refine ⟨(-B₁ + s) / 2, (-B₁ - s) / 2, by ring, ?_, fun z ↦ ?_⟩
  · calc B₀ = (B₁ ^ 2 - (B₁ ^ 2 - 4 * B₀)) / 4 := by ring
      _ = (B₁ ^ 2 - s ^ 2) / 4 := by rw [hs]
      _ = ((-B₁ + s) / 2) * ((-B₁ - s) / 2) := by ring
  · calc z ^ 2 + B₁ * z + B₀ = (z + B₁ / 2) ^ 2 - (B₁ ^ 2 - 4 * B₀) / 4 := by ring
      _ = (z + B₁ / 2) ^ 2 - s ^ 2 / 4 := by rw [hs]
      _ = (z - (-B₁ + s) / 2) * (z - (-B₁ - s) / 2) := by ring

private theorem complex_quad_bezout_identity (z₁ z₂ : ℂ) :
    let B₁ : ℂ := -(z₁ + z₂)
    let B₀ : ℂ := z₁ * z₂
    (1 - ‖B₀‖ ^ 2) ^ 2 - ‖B₁ - B₀ * star B₁‖ ^ 2 =
      (1 - ‖z₁‖ ^ 2) * (1 - ‖z₂‖ ^ 2) * ‖1 - z₁ * star z₂‖ ^ 2 := by
  dsimp only
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im]
  ring

private theorem complex_mobius_norm_sq_identity (z r : ℂ) :
    ‖z - r‖ ^ 2 - ‖1 - star r * z‖ ^ 2 = (‖z‖ ^ 2 - 1) * (1 - ‖r‖ ^ 2) := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.one_re, Complex.one_im]
  ring

private theorem complex_schur_diff_norm_sq (u v c : ℂ) :
    ‖u - c * v‖ ^ 2 - ‖v - star c * u‖ ^ 2 = (1 - ‖c‖ ^ 2) * (‖u‖ ^ 2 - ‖v‖ ^ 2) := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-- Schur--Cohn criterion for a monic complex quadratic polynomial $z^2 + B_1 z + B_0$: all complex
roots lie strictly inside the open unit disk $\{z \in \mathbb{C} : \|z\| < 1\}$ if and only if
$\|B_0\| < 1$ and $\|B_1 - B_0 \overline{B_1}\| < 1 - \|B_0\|^2$. -/
theorem complexQuad_forall_norm_lt_one_iff (B₁ B₀ : ℂ) :
    (∀ z : ℂ, z ^ 2 + B₁ * z + B₀ = 0 → ‖z‖ < 1) ↔
      ‖B₀‖ < 1 ∧ ‖B₁ - B₀ * star B₁‖ < 1 - ‖B₀‖ ^ 2 := by
  obtain ⟨z₁, z₂, hB₁, hB₂, hfac⟩ := complex_quad_split B₁ B₀
  have hroots : (∀ z : ℂ, z ^ 2 + B₁ * z + B₀ = 0 → ‖z‖ < 1) ↔ ‖z₁‖ < 1 ∧ ‖z₂‖ < 1 :=
    ⟨fun h ↦ ⟨h z₁ (by rw [hfac]; ring), h z₂ (by rw [hfac]; ring)⟩,
     fun ⟨hz₁, hz₂⟩ z hz ↦ by
       rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero] at hz
       rcases hz with rfl | rfl <;> assumption⟩
  rw [hroots]
  have hbez := complex_quad_bezout_identity z₁ z₂
  rw [← hB₁, ← hB₂] at hbez
  constructor
  · rintro ⟨hz₁, hz₂⟩
    have hB₀_lt : ‖B₀‖ < 1 := by rw [hB₂, norm_mul]; nlinarith [norm_nonneg z₁, norm_nonneg z₂]
    refine ⟨hB₀_lt, ?_⟩
    have h1 : 0 < 1 - ‖z₁‖ ^ 2 := by nlinarith [norm_nonneg z₁]
    have h2 : 0 < 1 - ‖z₂‖ ^ 2 := by nlinarith [norm_nonneg z₂]
    have hne : 1 - z₁ * star z₂ ≠ 0 := fun heq ↦ by
      have hnorm : ‖z₁ * star z₂‖ = 1 := by rw [← sub_eq_zero.mp heq, norm_one]
      rw [norm_mul, norm_star] at hnorm
      nlinarith [norm_nonneg z₁, norm_nonneg z₂]
    have h3 : 0 < ‖1 - z₁ * star z₂‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
    have hpos : 0 < (1 - ‖B₀‖ ^ 2) ^ 2 - ‖B₁ - B₀ * star B₁‖ ^ 2 := by rw [hbez]; positivity
    have hB₀_sq : 0 < 1 - ‖B₀‖ ^ 2 := by nlinarith [norm_nonneg B₀]
    nlinarith [norm_nonneg (B₁ - B₀ * star B₁)]
  · rintro ⟨hB₀_lt, hschur⟩
    have hpos : 0 < (1 - ‖z₁‖ ^ 2) * (1 - ‖z₂‖ ^ 2) * ‖1 - z₁ * star z₂‖ ^ 2 := by
      rw [← hbez]; nlinarith [norm_nonneg (B₁ - B₀ * star B₁)]
    have hprod_pos : 0 < (1 - ‖z₁‖ ^ 2) * (1 - ‖z₂‖ ^ 2) := by
      by_contra hle; push Not at hle
      linarith [mul_nonpos_of_nonpos_of_nonneg hle (sq_nonneg ‖1 - z₁ * star z₂‖)]
    have hz₁_sq : 0 < 1 - ‖z₁‖ ^ 2 := by
      by_contra hle; push Not at hle
      have hz₁_neg : 1 - ‖z₁‖ ^ 2 < 0 := by
        rcases eq_or_lt_of_le hle with heq | hlt
        · rw [heq, zero_mul] at hprod_pos; exact False.elim (lt_irrefl 0 hprod_pos)
        · exact hlt
      have hz₂_neg : 1 - ‖z₂‖ ^ 2 < 0 := by nlinarith
      have hz₁_gt : 1 < ‖z₁‖ := by nlinarith [norm_nonneg z₁]
      have hz₂_gt : 1 < ‖z₂‖ := by nlinarith [norm_nonneg z₂]
      have hB₀_gt : 1 < ‖B₀‖ := by rw [hB₂, norm_mul]; nlinarith
      linarith
    have hz₂_sq : 0 < 1 - ‖z₂‖ ^ 2 := by nlinarith
    exact ⟨by nlinarith [norm_nonneg z₁], by nlinarith [norm_nonneg z₂]⟩

private theorem complex_cubic_split (a₂ a₁ a₀ : ℂ) :
    ∃ r₁ r₂ r₃ : ℂ, a₂ = -(r₁ + r₂ + r₃) ∧ a₁ = r₁ * r₂ + r₁ * r₃ + r₂ * r₃ ∧
      a₀ = -(r₁ * r₂ * r₃) ∧
      ∀ z : ℂ, z ^ 3 + a₂ * z ^ 2 + a₁ * z + a₀ = (z - r₁) * (z - r₂) * (z - r₃) := by
  let P : Polynomial ℂ :=
    Polynomial.X ^ 3 + Polynomial.C a₂ * Polynomial.X ^ 2 +
      Polynomial.C a₁ * Polynomial.X + Polynomial.C a₀
  have hdeg : P.degree = 3 := by dsimp [P]; compute_degree!
  obtain ⟨r₁, hr₁⟩ := IsAlgClosed.exists_root P (by rw [hdeg]; decide)
  have hr₁_eval : r₁ ^ 3 + a₂ * r₁ ^ 2 + a₁ * r₁ + a₀ = 0 := by
    simpa [P, Polynomial.IsRoot] using hr₁
  obtain ⟨r₂, r₃, hB₁, hB₀, hqfac⟩ := complex_quad_split (a₂ + r₁) (a₁ + a₂ * r₁ + r₁ ^ 2)
  refine ⟨r₁, r₂, r₃, by linear_combination hB₁, by linear_combination hB₀ - r₁ * hB₁,
    by linear_combination hr₁_eval - r₁ * hB₀, fun z ↦ ?_⟩
  calc z ^ 3 + a₂ * z ^ 2 + a₁ * z + a₀
      = (z - r₁) * (z ^ 2 + (a₂ + r₁) * z + (a₁ + a₂ * r₁ + r₁ ^ 2)) +
          (r₁ ^ 3 + a₂ * r₁ ^ 2 + a₁ * r₁ + a₀) := by ring
    _ = (z - r₁) * ((z - r₂) * (z - r₃)) + 0 := by rw [hqfac z, hr₁_eval]
    _ = (z - r₁) * (z - r₂) * (z - r₃) := by ring

/-- First Schur--Cohn reduction coefficient $b_2 = 1 - \|a_0\|^2$ of a monic cubic. -/
noncomputable def complexCubicSchurB2 (a₀ : ℂ) : ℝ := 1 - ‖a₀‖ ^ 2

theorem complexCubicSchurB2_def (a₀ : ℂ) : complexCubicSchurB2 a₀ = 1 - ‖a₀‖ ^ 2 := by rfl

/-- Linear Schur--Cohn reduction coefficient $b_1 = a_2 - a_0 \overline{a_1}$ of a monic cubic. -/
noncomputable def complexCubicSchurB1 (a₂ a₁ a₀ : ℂ) : ℂ := a₂ - a₀ * star a₁

theorem complexCubicSchurB1_def (a₂ a₁ a₀ : ℂ) :
    complexCubicSchurB1 a₂ a₁ a₀ = a₂ - a₀ * star a₁ := by rfl

/-- Constant Schur--Cohn reduction coefficient $b_0 = a_1 - a_0 \overline{a_2}$ of a monic cubic. -/
noncomputable def complexCubicSchurB0 (a₂ a₁ a₀ : ℂ) : ℂ := a₁ - a₀ * star a₂

theorem complexCubicSchurB0_def (a₂ a₁ a₀ : ℂ) :
    complexCubicSchurB0 a₂ a₁ a₀ = a₁ - a₀ * star a₂ := by rfl

private theorem star_complex_ofReal (x : ℝ) : star (x : ℂ) = (x : ℂ) := by simp

private theorem norm_lt_of_mobius {z r : ℂ} (hz : 1 < ‖z‖) (hr : ‖r‖ < 1) :
    ‖1 - star r * z‖ < ‖z - r‖ := by
  have hid := complex_mobius_norm_sq_identity z r
  have hz_sq : 0 < ‖z‖ ^ 2 - 1 := by nlinarith [norm_nonneg z]
  have hr_sq : 0 < 1 - ‖r‖ ^ 2 := by nlinarith [norm_nonneg r]
  have hpos : 0 < ‖z - r‖ ^ 2 - ‖1 - star r * z‖ ^ 2 := by rw [hid]; positivity
  nlinarith [norm_nonneg (z - r), norm_nonneg (1 - star r * z)]

/-- Schur--Cohn criterion for a monic complex cubic polynomial $z^3 + a_2 z^2 + a_1 z + a_0$: all
complex roots lie strictly inside the open unit disk $\{z \in \mathbb{C} : \|z\| < 1\}$ if and only
if $b_2 > 0$, $\|b_0\| < b_2$, and $\|b_2 b_1 - b_0 \overline{b_1}\| < b_2^2 - \|b_0\|^2$, where
$b_2 = 1 - \|a_0\|^2$, $b_1 = a_2 - a_0 \overline{a_1}$, and $b_0 = a_1 - a_0 \overline{a_2}$. -/
theorem complexCubic_forall_norm_lt_one_iff (a₂ a₁ a₀ : ℂ) :
    let b₂ := complexCubicSchurB2 a₀
    let b₁ := complexCubicSchurB1 a₂ a₁ a₀
    let b₀ := complexCubicSchurB0 a₂ a₁ a₀
    (∀ z : ℂ, z ^ 3 + a₂ * z ^ 2 + a₁ * z + a₀ = 0 → ‖z‖ < 1) ↔
      0 < b₂ ∧ ‖b₀‖ < b₂ ∧ ‖(b₂ : ℂ) * b₁ - b₀ * star b₁‖ < b₂ ^ 2 - ‖b₀‖ ^ 2 := by
  intro b₂ b₁ b₀
  let p : ℂ → ℂ := fun z ↦ z ^ 3 + a₂ * z ^ 2 + a₁ * z + a₀
  let pStar : ℂ → ℂ := fun z ↦ 1 + star a₂ * z + star a₁ * z ^ 2 + star a₀ * z ^ 3
  let q : ℂ → ℂ := fun z ↦ (b₂ : ℂ) * z ^ 2 + b₁ * z + b₀
  let qStar : ℂ → ℂ := fun z ↦ (b₂ : ℂ) + star b₁ * z + star b₀ * z ^ 2
  have ha₀_conj : a₀ * star a₀ = (‖a₀‖ : ℂ) ^ 2 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  have hb₂_eq : (b₂ : ℂ) = 1 - a₀ * star a₀ := by
    change ((1 - ‖a₀‖ ^ 2 : ℝ) : ℂ) = 1 - a₀ * star a₀; rw [ha₀_conj]; push_cast; ring
  have hpq : ∀ z : ℂ, p z - a₀ * pStar z = z * q z := fun z ↦ by
    change (z ^ 3 + a₂ * z ^ 2 + a₁ * z + a₀) -
        a₀ * (1 + star a₂ * z + star a₁ * z ^ 2 + star a₀ * z ^ 3) =
      z * ((b₂ : ℂ) * z ^ 2 + (a₂ - a₀ * star a₁) * z + (a₁ - a₀ * star a₂))
    rw [hb₂_eq]; ring
  have hpqStar : ∀ z : ℂ, pStar z - star a₀ * p z = qStar z := fun z ↦ by
    change (1 + star a₂ * z + star a₁ * z ^ 2 + star a₀ * z ^ 3) -
        star a₀ * (z ^ 3 + a₂ * z ^ 2 + a₁ * z + a₀) =
      (b₂ : ℂ) + star (a₂ - a₀ * star a₁) * z + star (a₁ - a₀ * star a₂) * z ^ 2
    simp only [star_sub, star_mul, star_star]; rw [hb₂_eq]; ring
  have hcd : ∀ z : ℂ, b₂ * (‖p z‖ ^ 2 - ‖pStar z‖ ^ 2) = ‖z‖ ^ 2 * ‖q z‖ ^ 2 - ‖qStar z‖ ^ 2 :=
    fun z ↦ by
      have h := complex_schur_diff_norm_sq (p z) (pStar z) a₀
      rw [hpq z, hpqStar z, norm_mul, mul_pow] at h; exact h.symm
  have hquad_equiv : ∀ hb₂ : 0 < b₂, (∀ w : ℂ, q w = 0 → ‖w‖ < 1) ↔
      ‖b₀‖ < b₂ ∧ ‖(b₂ : ℂ) * b₁ - b₀ * star b₁‖ < b₂ ^ 2 - ‖b₀‖ ^ 2 := by
    intro hb₂
    have hb₂_ne : (b₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb₂.ne'
    have hnorm_b₂ : ‖(b₂ : ℂ)‖ = b₂ := by rw [Complex.norm_real, Real.norm_of_nonneg hb₂.le]
    have hq_iff : (∀ w : ℂ, q w = 0 → ‖w‖ < 1) ↔
        ∀ w : ℂ, w ^ 2 + (b₁ / (b₂ : ℂ)) * w + (b₀ / (b₂ : ℂ)) = 0 → ‖w‖ < 1 := by
      constructor
      · intro h w hw; apply h w
        change (b₂ : ℂ) * w ^ 2 + b₁ * w + b₀ = 0
        calc (b₂ : ℂ) * w ^ 2 + b₁ * w + b₀
            = (b₂ : ℂ) * (w ^ 2 + b₁ / ↑b₂ * w + b₀ / ↑b₂) := by field_simp
          _ = 0 := by rw [hw, mul_zero]
      · intro h w hw; apply h w
        change (b₂ : ℂ) * w ^ 2 + b₁ * w + b₀ = 0 at hw
        calc w ^ 2 + b₁ / ↑b₂ * w + b₀ / ↑b₂
            = ((b₂ : ℂ) * w ^ 2 + b₁ * w + b₀) / (b₂ : ℂ) := by field_simp
          _ = 0 := by rw [hw, zero_div]
    rw [hq_iff, complexQuad_forall_norm_lt_one_iff]
    have h1 : ‖b₀ / (b₂ : ℂ)‖ < 1 ↔ ‖b₀‖ < b₂ := by rw [norm_div, hnorm_b₂, div_lt_one hb₂]
    have hstar : star (b₁ / (b₂ : ℂ)) = star b₁ / (b₂ : ℂ) := by
      rw [star_div₀, star_complex_ofReal]
    have hlhs : b₁ / (b₂ : ℂ) - b₀ / (b₂ : ℂ) * star (b₁ / (b₂ : ℂ)) =
        ((b₂ : ℂ) * b₁ - b₀ * star b₁) / (b₂ : ℂ) ^ 2 := by rw [hstar]; field_simp
    have h2 : ‖b₁ / (b₂ : ℂ) - b₀ / (b₂ : ℂ) * star (b₁ / (b₂ : ℂ))‖ <
        1 - ‖b₀ / (b₂ : ℂ)‖ ^ 2 ↔ ‖(b₂ : ℂ) * b₁ - b₀ * star b₁‖ < b₂ ^ 2 - ‖b₀‖ ^ 2 := by
      rw [hlhs, norm_div, norm_pow, norm_div, hnorm_b₂, div_pow,
        show 1 - ‖b₀‖ ^ 2 / b₂ ^ 2 = (b₂ ^ 2 - ‖b₀‖ ^ 2) / b₂ ^ 2 by field_simp,
        div_lt_div_iff_of_pos_right (sq_pos_of_pos hb₂)]
    rw [h1, h2]
  constructor
  · intro hp
    obtain ⟨r₁, r₂, r₃, ha₂, ha₁, ha₀, hpfac⟩ := complex_cubic_split a₂ a₁ a₀
    have hr₁ : ‖r₁‖ < 1 := hp r₁ (by rw [hpfac]; ring)
    have hr₂ : ‖r₂‖ < 1 := hp r₂ (by rw [hpfac]; ring)
    have hr₃ : ‖r₃‖ < 1 := hp r₃ (by rw [hpfac]; ring)
    have ha₀_lt : ‖a₀‖ < 1 := by
      rw [ha₀, norm_neg, norm_mul, norm_mul]
      have h12 : ‖r₁‖ * ‖r₂‖ < 1 := by nlinarith [norm_nonneg r₁, norm_nonneg r₂]
      nlinarith [mul_nonneg (norm_nonneg r₁) (norm_nonneg r₂), norm_nonneg r₃]
    have hb₂_pos : 0 < b₂ := by change 0 < 1 - ‖a₀‖ ^ 2; nlinarith [norm_nonneg a₀]
    refine ⟨hb₂_pos, (hquad_equiv hb₂_pos).mp fun w hw ↦ ?_⟩
    by_contra hw_ge; push Not at hw_ge
    rcases eq_or_lt_of_le hw_ge with hw_eq | hw_gt
    · have hw_conj : w * star w = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← hw_eq]; norm_num
      have hrel : qStar w = w ^ 2 * star (q w) := by
        change (b₂ : ℂ) + star b₁ * w + star b₀ * w ^ 2 =
          w ^ 2 * star ((b₂ : ℂ) * w ^ 2 + b₁ * w + b₀)
        simp only [star_add, star_mul, star_pow, star_complex_ofReal]
        linear_combination ((b₂ : ℂ) * (1 + w * star w) + star b₁ * w) * hw_conj.symm
      have hp1 : p w - a₀ * pStar w = 0 := by rw [hpq w, hw, mul_zero]
      have hp2 : pStar w - star a₀ * p w = 0 := by rw [hpqStar w, hrel, hw, star_zero, mul_zero]
      have hbp : (b₂ : ℂ) * p w = 0 := by rw [hb₂_eq]; linear_combination hp1 + a₀ * hp2
      linarith [hp w ((mul_eq_zero.mp hbp).resolve_left (Complex.ofReal_ne_zero.mpr hb₂_pos.ne'))]
    · have hpStar_fac :
          pStar w = (1 - star r₁ * w) * (1 - star r₂ * w) * (1 - star r₃ * w) := by
        change 1 + star a₂ * w + star a₁ * w ^ 2 + star a₀ * w ^ 3 = _
        rw [ha₂, ha₁, ha₀]; simp only [star_neg, star_add, star_mul]; ring
      have hm12 := mul_lt_mul_of_nonneg_lt (norm_nonneg _) (norm_nonneg _)
        (norm_lt_of_mobius hw_gt hr₁) (norm_lt_of_mobius hw_gt hr₂)
      have hm123 := mul_lt_mul_of_nonneg_lt
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _) hm12
        (norm_lt_of_mobius hw_gt hr₃)
      have hp_gt : ‖pStar w‖ < ‖p w‖ := by
        have hpf : p w = (w - r₁) * (w - r₂) * (w - r₃) := hpfac w
        rw [hpStar_fac, hpf, norm_mul, norm_mul, norm_mul, norm_mul]; exact hm123
      have hlhs_pos : 0 < b₂ * (‖p w‖ ^ 2 - ‖pStar w‖ ^ 2) :=
        mul_pos hb₂_pos (by nlinarith [norm_nonneg (pStar w)])
      have hrhs_nonpos : ‖w‖ ^ 2 * ‖q w‖ ^ 2 - ‖qStar w‖ ^ 2 ≤ 0 := by
        rw [hw, norm_zero]; nlinarith [sq_nonneg ‖qStar w‖]
      linarith [hcd w]
  · rintro ⟨hb₂_pos, hq_conds⟩
    have hq_roots : ∀ w : ℂ, q w = 0 → ‖w‖ < 1 := (hquad_equiv hb₂_pos).mpr hq_conds
    obtain ⟨w₁, w₂, hw_sum, hw_prod, hq_split⟩ :=
      complex_quad_split (b₁ / (b₂ : ℂ)) (b₀ / (b₂ : ℂ))
    have hb₂_ne : (b₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb₂_pos.ne'
    have hq_fac : ∀ z : ℂ, q z = (b₂ : ℂ) * (z - w₁) * (z - w₂) := fun z ↦ by
      change (b₂ : ℂ) * z ^ 2 + b₁ * z + b₀ = (b₂ : ℂ) * (z - w₁) * (z - w₂)
      calc (b₂ : ℂ) * z ^ 2 + b₁ * z + b₀
          = (b₂ : ℂ) * (z ^ 2 + (b₁ / (b₂ : ℂ)) * z + (b₀ / (b₂ : ℂ))) := by field_simp
        _ = (b₂ : ℂ) * ((z - w₁) * (z - w₂)) := by rw [hq_split z]
        _ = (b₂ : ℂ) * (z - w₁) * (z - w₂) := by ring
    have hw₁ : ‖w₁‖ < 1 := hq_roots w₁ (by rw [hq_fac]; ring)
    have hw₂ : ‖w₂‖ < 1 := hq_roots w₂ (by rw [hq_fac]; ring)
    intro z hz; change p z = 0 at hz
    by_contra hz_ge; push Not at hz_ge
    rcases eq_or_lt_of_le hz_ge with hz_eq | hz_gt
    · have hz_conj : z * star z = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← hz_eq]; norm_num
      have hrel : pStar z = z ^ 3 * star (p z) := by
        change 1 + star a₂ * z + star a₁ * z ^ 2 + star a₀ * z ^ 3 =
          z ^ 3 * star (z ^ 3 + a₂ * z ^ 2 + a₁ * z + a₀)
        simp only [star_add, star_mul, star_pow]
        linear_combination
          (1 + z * star z + (z * star z) ^ 2 + star a₂ * z * (1 + z * star z) +
            star a₁ * z ^ 2) * hz_conj.symm
      have hzq : z * q z = 0 := by
        rw [← hpq z, hz, hrel, hz, star_zero, mul_zero, mul_zero, sub_zero]
      have hz_ne : z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hz_eq; norm_num at hz_eq
      linarith [hq_roots z ((mul_eq_zero.mp hzq).resolve_left hz_ne)]
    · have hb₁_eq : b₁ = -(b₂ : ℂ) * (w₁ + w₂) := by
        calc b₁ = (b₂ : ℂ) * (b₁ / (b₂ : ℂ)) := by field_simp
          _ = -(b₂ : ℂ) * (w₁ + w₂) := by rw [hw_sum]; ring
      have hb₀_eq : b₀ = (b₂ : ℂ) * (w₁ * w₂) := by
        calc b₀ = (b₂ : ℂ) * (b₀ / (b₂ : ℂ)) := by field_simp
          _ = (b₂ : ℂ) * (w₁ * w₂) := by rw [hw_prod]
      have hqStar_fac : qStar z = (b₂ : ℂ) * (1 - star w₁ * z) * (1 - star w₂ * z) := by
        change (b₂ : ℂ) + star b₁ * z + star b₀ * z ^ 2 = _
        rw [hb₁_eq, hb₀_eq]; simp only [star_neg, star_add, star_mul, star_complex_ofReal]; ring
      have hm12 := mul_lt_mul_of_nonneg_lt (norm_nonneg _) (norm_nonneg _)
        (norm_lt_of_mobius hz_gt hw₁) (norm_lt_of_mobius hz_gt hw₂)
      have hnorm_b₂ : ‖(b₂ : ℂ)‖ = b₂ := by rw [Complex.norm_real, Real.norm_of_nonneg hb₂_pos.le]
      have hq_gt : ‖qStar z‖ < ‖q z‖ := by
        rw [hqStar_fac, hq_fac z, norm_mul, norm_mul, norm_mul, norm_mul, hnorm_b₂, mul_assoc,
          mul_assoc]
        exact mul_lt_mul_of_pos_left hm12 hb₂_pos
      have hrhs_pos : 0 < ‖z‖ ^ 2 * ‖q z‖ ^ 2 - ‖qStar z‖ ^ 2 := by
        have hqz_pos : 0 < ‖q z‖ := lt_of_le_of_lt (norm_nonneg _) hq_gt
        have hz_sq : 1 < ‖z‖ ^ 2 := by nlinarith
        have hq_sq : ‖qStar z‖ ^ 2 < ‖q z‖ ^ 2 := by nlinarith [norm_nonneg (qStar z)]
        nlinarith [sq_pos_of_pos hqz_pos]
      have hlhs_nonpos : b₂ * (‖p z‖ ^ 2 - ‖pStar z‖ ^ 2) ≤ 0 := by
        rw [hz, norm_zero]; nlinarith [sq_nonneg ‖pStar z‖]
      linarith [hcd z]

/-- Closed-disk Schur--Cohn necessity for a monic complex cubic polynomial: if every root of
$z^3 + a_2 z^2 + a_1 z + a_0$ satisfies $\|z\| \le 1$, then $b_2 \ge 0$, $\|b_0\| \le b_2$, and
$\|b_2 b_1 - b_0 \overline{b_1}\| \le b_2^2 - \|b_0\|^2$. -/
theorem complexCubic_schur_nonneg_of_forall_norm_le_one {a₂ a₁ a₀ : ℂ}
    (h : ∀ z : ℂ, z ^ 3 + a₂ * z ^ 2 + a₁ * z + a₀ = 0 → ‖z‖ ≤ 1) :
    let b₂ := complexCubicSchurB2 a₀
    let b₁ := complexCubicSchurB1 a₂ a₁ a₀
    let b₀ := complexCubicSchurB0 a₂ a₁ a₀
    0 ≤ b₂ ∧ ‖b₀‖ ≤ b₂ ∧ ‖(b₂ : ℂ) * b₁ - b₀ * star b₁‖ ≤ b₂ ^ 2 - ‖b₀‖ ^ 2 := by
  intro b₂ b₁ b₀
  let R : ℕ → ℝ := fun n ↦ 1 + 1 / ((n : ℝ) + 1)
  have hR_gt : ∀ n : ℕ, 1 < R n := fun n ↦ by
    change 1 < 1 + 1 / ((n : ℝ) + 1); linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
  have hR_pos : ∀ n : ℕ, 0 < R n := fun n ↦ lt_trans zero_lt_one (hR_gt n)
  have hRc_tendsto : Filter.Tendsto (fun n ↦ (R n : ℂ)) Filter.atTop (nhds 1) := by
    have hR_lim : Filter.Tendsto R Filter.atTop (nhds 1) := by
      simpa [R] using (tendsto_const_nhds (x := (1 : ℝ))).add
        tendsto_one_div_add_atTop_nhds_zero_nat
    exact (Complex.continuous_ofReal.tendsto 1).comp hR_lim
  let a₂n : ℕ → ℂ := fun n ↦ a₂ / (R n : ℂ)
  let a₁n : ℕ → ℂ := fun n ↦ a₁ / (R n : ℂ) ^ 2
  let a₀n : ℕ → ℂ := fun n ↦ a₀ / (R n : ℂ) ^ 3
  have ha₂_lim : Filter.Tendsto a₂n Filter.atTop (nhds a₂) := by
    have hd := Filter.Tendsto.div (tendsto_const_nhds (x := a₂)) hRc_tendsto one_ne_zero
    rwa [div_one] at hd
  have ha₁_lim : Filter.Tendsto a₁n Filter.atTop (nhds a₁) := by
    have hd := Filter.Tendsto.div (tendsto_const_nhds (x := a₁)) (hRc_tendsto.pow 2) (by norm_num)
    rwa [one_pow, div_one] at hd
  have ha₀_lim : Filter.Tendsto a₀n Filter.atTop (nhds a₀) := by
    have hd := Filter.Tendsto.div (tendsto_const_nhds (x := a₀)) (hRc_tendsto.pow 3) (by norm_num)
    rwa [one_pow, div_one] at hd
  have hn_strict : ∀ n : ℕ, 0 < complexCubicSchurB2 (a₀n n) ∧
      ‖complexCubicSchurB0 (a₂n n) (a₁n n) (a₀n n)‖ < complexCubicSchurB2 (a₀n n) ∧
      ‖(complexCubicSchurB2 (a₀n n) : ℂ) * complexCubicSchurB1 (a₂n n) (a₁n n) (a₀n n) -
        complexCubicSchurB0 (a₂n n) (a₁n n) (a₀n n) *
          star (complexCubicSchurB1 (a₂n n) (a₁n n) (a₀n n))‖ <
        complexCubicSchurB2 (a₀n n) ^ 2 - ‖complexCubicSchurB0 (a₂n n) (a₁n n) (a₀n n)‖ ^ 2 := by
    intro n
    apply (complexCubic_forall_norm_lt_one_iff (a₂n n) (a₁n n) (a₀n n)).mp
    intro ζ hζ
    have hRn_ne : (R n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hR_pos n).ne'
    have hscaled :
        ((R n : ℂ) * ζ) ^ 3 + a₂ * ((R n : ℂ) * ζ) ^ 2 + a₁ * ((R n : ℂ) * ζ) + a₀ = 0 := by
      change ζ ^ 3 + a₂ / (R n : ℂ) * ζ ^ 2 + a₁ / (R n : ℂ) ^ 2 * ζ + a₀ / (R n : ℂ) ^ 3 = 0
        at hζ
      calc ((R n : ℂ) * ζ) ^ 3 + a₂ * ((R n : ℂ) * ζ) ^ 2 + a₁ * ((R n : ℂ) * ζ) + a₀
          = (R n : ℂ) ^ 3 * (ζ ^ 3 + a₂ / (R n : ℂ) * ζ ^ 2 + a₁ / (R n : ℂ) ^ 2 * ζ +
              a₀ / (R n : ℂ) ^ 3) := by field_simp
        _ = 0 := by rw [hζ, mul_zero]
    have hle : ‖(R n : ℂ) * ζ‖ ≤ 1 := h ((R n : ℂ) * ζ) hscaled
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hR_pos n).le] at hle
    exact lt_of_mul_lt_mul_left (by nlinarith [hR_gt n, norm_nonneg ζ] : R n * ‖ζ‖ < R n * 1)
      (hR_pos n).le
  have hb₂_lim : Filter.Tendsto (fun n ↦ complexCubicSchurB2 (a₀n n)) Filter.atTop (nhds b₂) :=
    (tendsto_const_nhds (x := (1 : ℝ))).sub (ha₀_lim.norm.pow 2)
  have hb₁_lim : Filter.Tendsto (fun n ↦ complexCubicSchurB1 (a₂n n) (a₁n n) (a₀n n))
      Filter.atTop (nhds b₁) := ha₂_lim.sub (ha₀_lim.mul ha₁_lim.star)
  have hb₀_lim : Filter.Tendsto (fun n ↦ complexCubicSchurB0 (a₂n n) (a₁n n) (a₀n n))
      Filter.atTop (nhds b₀) := ha₁_lim.sub (ha₀_lim.mul ha₂_lim.star)
  refine ⟨ge_of_tendsto hb₂_lim (Filter.Eventually.of_forall fun n ↦ (hn_strict n).1.le),
    le_of_tendsto_of_tendsto hb₀_lim.norm hb₂_lim
      (Filter.Eventually.of_forall fun n ↦ (hn_strict n).2.1.le), ?_⟩
  have hb₂c := (Complex.continuous_ofReal.tendsto b₂).comp hb₂_lim
  exact le_of_tendsto_of_tendsto
    (((hb₂c.mul hb₁_lim).sub (hb₀_lim.mul hb₁_lim.star)).norm)
    ((hb₂_lim.pow 2).sub (hb₀_lim.norm.pow 2))
    (Filter.Eventually.of_forall fun n ↦ (hn_strict n).2.2.le)

/-- Closed-disk root bound by coefficient approximation: if a sequence of monic complex cubics
$z^3 + a_{2,n} z^2 + a_{1,n} z + a_{0,n}$ has all roots inside the open unit disk $\|r\| < 1$ and
$(a_{2,n}, a_{1,n}, a_{0,n}) \to (a_2, a_1, a_0)$, then every root of
$z^3 + a_2 z^2 + a_1 z + a_0$ lies in the closed unit disk $\|z\| \le 1$. -/
theorem complexCubic_forall_norm_le_one_of_tendsto
    {a₂n a₁n a₀n : ℕ → ℂ} {a₂ a₁ a₀ : ℂ}
    (ha₂ : Filter.Tendsto a₂n Filter.atTop (nhds a₂))
    (ha₁ : Filter.Tendsto a₁n Filter.atTop (nhds a₁))
    (ha₀ : Filter.Tendsto a₀n Filter.atTop (nhds a₀))
    (hroots : ∀ n : ℕ, ∀ r : ℂ, r ^ 3 + a₂n n * r ^ 2 + a₁n n * r + a₀n n = 0 → ‖r‖ < 1) :
    ∀ z : ℂ, z ^ 3 + a₂ * z ^ 2 + a₁ * z + a₀ = 0 → ‖z‖ ≤ 1 := by
  intro z₀ hz₀
  by_contra hz_gt; push Not at hz_gt
  have hd_pos : 0 < ‖z₀‖ - 1 := sub_pos.mpr hz_gt
  have hbound : ∀ n : ℕ, (‖z₀‖ - 1) ^ 3 ≤ ‖z₀ ^ 3 + a₂n n * z₀ ^ 2 + a₁n n * z₀ + a₀n n‖ := by
    intro n
    obtain ⟨r₁, r₂, r₃, -, -, -, hfac⟩ := complex_cubic_split (a₂n n) (a₁n n) (a₀n n)
    have hb1 : ‖z₀‖ - 1 ≤ ‖z₀ - r₁‖ := by
      linarith [norm_sub_norm_le z₀ r₁, hroots n r₁ (by rw [hfac]; ring)]
    have hb2 : ‖z₀‖ - 1 ≤ ‖z₀ - r₂‖ := by
      linarith [norm_sub_norm_le z₀ r₂, hroots n r₂ (by rw [hfac]; ring)]
    have hb3 : ‖z₀‖ - 1 ≤ ‖z₀ - r₃‖ := by
      linarith [norm_sub_norm_le z₀ r₃, hroots n r₃ (by rw [hfac]; ring)]
    rw [hfac z₀, norm_mul, norm_mul]
    have hb12 := mul_le_mul hb1 hb2 hd_pos.le (norm_nonneg _)
    simpa [pow_three, mul_assoc] using
      mul_le_mul hb12 hb3 hd_pos.le (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hpoly : Filter.Tendsto (fun n ↦ z₀ ^ 3 + a₂n n * z₀ ^ 2 + a₁n n * z₀ + a₀n n)
      Filter.atTop (nhds (z₀ ^ 3 + a₂ * z₀ ^ 2 + a₁ * z₀ + a₀)) :=
    (((tendsto_const_nhds.add (ha₂.mul tendsto_const_nhds)).add
      (ha₁.mul tendsto_const_nhds)).add ha₀)
  rw [hz₀] at hpoly
  have hval_lim : Filter.Tendsto (fun n ↦ ‖z₀ ^ 3 + a₂n n * z₀ ^ 2 + a₁n n * z₀ + a₀n n‖)
      Filter.atTop (nhds 0) := by simpa using hpoly.norm
  linarith [le_of_tendsto_of_tendsto tendsto_const_nhds hval_lim
    (Filter.Eventually.of_forall hbound), pow_pos hd_pos 3]

/-! ### 2. Linearized $\mathrm{D}1\mathrm{Q}3$ equilibrium Jacobian and amplification matrix -/

/-- Conservative-variable $\mathrm{D}1\mathrm{Q}3$ equilibrium population
$f_\sigma^{\mathrm{eq}}(\rho, j) = f_\sigma^{\mathrm{eq}}(\pi^*(\rho, j / \rho), \rho, j / \rho)$
for general density- and velocity-dependent reduced pressure $\pi^*(\rho, u)$. -/
noncomputable def d1q3ConsEquilibrium (piStar : ℝ → ℝ → ℝ) (ρ j : ℝ) (σ : Vel1D) : ℝ :=
  equilibriumPop1D (piStar ρ (j / ρ)) ρ (j / ρ) σ

theorem d1q3ConsEquilibrium_def (piStar : ℝ → ℝ → ℝ) (ρ j : ℝ) (σ : Vel1D) :
    d1q3ConsEquilibrium piStar ρ j σ = equilibriumPop1D (piStar ρ (j / ρ)) ρ (j / ρ) σ := by rfl

@[simp]
theorem d1q3ConsEquilibrium_apply (piStar : ℝ → ℝ → ℝ) (ρ j : ℝ) (σ : Vel1D) :
    d1q3ConsEquilibrium piStar ρ j σ = equilibriumPop1D (piStar ρ (j / ρ)) ρ (j / ρ) σ := by rfl

/-- Density-sensitivity column $\partial_\rho f_\sigma^{\mathrm{eq}}$ of the linearized
$\mathrm{D}1\mathrm{Q}3$ equilibrium in terms of characteristic speeds $c^+, c^-$. -/
noncomputable def d1q3EqJacobianRhoCoeff (cPlus cMinus : ℝ) : Vel1D → ℝ
  | .neg => -(cPlus * cMinus) / 2
  | .zero => 1 + cPlus * cMinus
  | .pos => -(cPlus * cMinus) / 2

theorem d1q3EqJacobianRhoCoeff_def (cPlus cMinus : ℝ) (σ : Vel1D) :
    d1q3EqJacobianRhoCoeff cPlus cMinus σ =
      match σ with
      | .neg => -(cPlus * cMinus) / 2
      | .zero => 1 + cPlus * cMinus
      | .pos => -(cPlus * cMinus) / 2 := by rfl

/-- Momentum-sensitivity column $\partial_j f_\sigma^{\mathrm{eq}}$ of the linearized
$\mathrm{D}1\mathrm{Q}3$ equilibrium in terms of characteristic speeds $c^+, c^-$. -/
noncomputable def d1q3EqJacobianMomCoeff (cPlus cMinus : ℝ) : Vel1D → ℝ
  | .neg => (cPlus + cMinus - 1) / 2
  | .zero => -(cPlus + cMinus)
  | .pos => (cPlus + cMinus + 1) / 2

theorem d1q3EqJacobianMomCoeff_def (cPlus cMinus : ℝ) (σ : Vel1D) :
    d1q3EqJacobianMomCoeff cPlus cMinus σ =
      match σ with
      | .neg => (cPlus + cMinus - 1) / 2
      | .zero => -(cPlus + cMinus)
      | .pos => (cPlus + cMinus + 1) / 2 := by rfl

/-- The $3 \times 3$ linearized $\mathrm{D}1\mathrm{Q}3$ equilibrium Jacobian matrix on population
space `Vel1D → ℝ` parameterized by characteristic propagation speeds $c^+, c^-$. -/
noncomputable def d1q3EqJacobian (cPlus cMinus : ℝ) : Matrix Vel1D Vel1D ℝ :=
  Matrix.of fun σ τ ↦
    d1q3EqJacobianRhoCoeff cPlus cMinus σ + d1q3EqJacobianMomCoeff cPlus cMinus σ * vel1DVal τ

theorem d1q3EqJacobian_def (cPlus cMinus : ℝ) :
    d1q3EqJacobian cPlus cMinus = Matrix.of fun σ τ ↦
      d1q3EqJacobianRhoCoeff cPlus cMinus σ +
        d1q3EqJacobianMomCoeff cPlus cMinus σ * vel1DVal τ := by rfl

@[simp]
theorem d1q3EqJacobian_apply (cPlus cMinus : ℝ) (σ τ : Vel1D) :
    d1q3EqJacobian cPlus cMinus σ τ =
      d1q3EqJacobianRhoCoeff cPlus cMinus σ +
        d1q3EqJacobianMomCoeff cPlus cMinus σ * vel1DVal τ := by rfl

/-- Applying `d1q3EqJacobian` to any population perturbation $\delta f$ decomposes into its
macroscopic density and momentum perturbations. -/
theorem d1q3EqJacobian_mulVec_apply (cPlus cMinus : ℝ) (df : Vel1D → ℝ) (σ : Vel1D) :
    (d1q3EqJacobian cPlus cMinus).mulVec df σ =
      d1q3EqJacobianRhoCoeff cPlus cMinus σ * macroDensity1D df +
        d1q3EqJacobianMomCoeff cPlus cMinus σ * macroMomentum1D df := by
  change (∑ τ : Vel1D, d1q3EqJacobian cPlus cMinus σ τ * df τ) = _
  rw [macroDensity1D_eq, macroMomentum1D_eq, sum_vel1D]
  simp only [d1q3EqJacobian_apply, vel1DVal_neg, vel1DVal_zero, vel1DVal_pos]; ring

/-- The linearized equilibrium Jacobian `d1q3EqJacobian` is an idempotent projection ($J^2 = J$). -/
theorem d1q3EqJacobian_mul_self (cPlus cMinus : ℝ) :
    d1q3EqJacobian cPlus cMinus * d1q3EqJacobian cPlus cMinus = d1q3EqJacobian cPlus cMinus := by
  ext σ τ; rw [Matrix.mul_apply, sum_vel1D]
  cases σ <;> cases τ <;>
    simp only [d1q3EqJacobian_apply, d1q3EqJacobianRhoCoeff_def, d1q3EqJacobianMomCoeff_def,
      vel1DVal_neg, vel1DVal_zero, vel1DVal_pos] <;> ring

private theorem hasDerivAt_affine_zero (a b : ℝ) :
    HasDerivAt (fun ε : ℝ ↦ a + ε * b) b 0 := by
  have h : HasDerivAt ((fun _ : ℝ ↦ a) + fun ε : ℝ ↦ ε * b) (0 + 1 * b) 0 :=
    (hasDerivAt_const (0 : ℝ) a).add ((hasDerivAt_id' 0).mul_const b)
  exact h.congr_deriv (by ring)

private theorem hasDerivAt_consEq_core
    {piStar : ℝ → ℝ → ℝ} {ρ u dpRho dpJ cPlus cMinus : ℝ} {df : Vel1D → ℝ}
    (hρ : ρ ≠ 0)
    (hP : HasDerivAt (fun ε : ℝ ↦
        (ρ + ε * macroDensity1D df) *
          piStar (ρ + ε * macroDensity1D df)
            ((ρ * u + ε * macroMomentum1D df) / (ρ + ε * macroDensity1D df)))
      (dpRho * macroDensity1D df + dpJ * macroMomentum1D df) 0)
    (hsum : cPlus + cMinus = 2 * u + dpJ)
    (hprod : cPlus * cMinus = u ^ 2 - dpRho)
    (σ : Vel1D) :
    HasDerivAt (fun ε : ℝ ↦
        d1q3ConsEquilibrium piStar
          (ρ + ε * macroDensity1D df) (ρ * u + ε * macroMomentum1D df) σ)
      ((d1q3EqJacobian cPlus cMinus).mulVec df σ) 0 := by
  set drho := macroDensity1D df
  set dj := macroMomentum1D df
  have hr_deriv := hasDerivAt_affine_zero ρ drho
  have hm_deriv := hasDerivAt_affine_zero (ρ * u) dj
  have hm2_deriv : HasDerivAt (fun ε : ℝ ↦ (ρ * u + ε * dj) * (ρ * u + ε * dj))
      (2 * (ρ * u) * dj) 0 := (hm_deriv.mul hm_deriv).congr_deriv (by ring)
  have hconv_deriv :
      HasDerivAt (fun ε : ℝ ↦ ((ρ * u + ε * dj) * (ρ * u + ε * dj)) / (ρ + ε * drho))
        (2 * u * dj - u ^ 2 * drho) 0 := by
    refine (hm2_deriv.div hr_deriv (by simpa using hρ)).congr_deriv ?_
    rw [show ρ + 0 * drho = ρ by ring]; field_simp; ring
  have hS_deriv : HasDerivAt (fun ε : ℝ ↦
        (ρ + ε * drho) * piStar (ρ + ε * drho) ((ρ * u + ε * dj) / (ρ + ε * drho)) +
          ((ρ * u + ε * dj) * (ρ * u + ε * dj)) / (ρ + ε * drho))
      (-(cPlus * cMinus) * drho + (cPlus + cMinus) * dj) 0 :=
    (hP.add hconv_deriv).congr_deriv (by linear_combination drho * hprod - dj * hsum)
  have hopen : IsOpen {ε : ℝ | ρ + ε * drho ≠ 0} :=
    isOpen_ne.preimage (continuous_const.add (continuous_id'.mul continuous_const))
  have hev_r : ∀ᶠ ε in nhds (0 : ℝ), ρ + ε * drho ≠ 0 :=
    Filter.eventually_of_mem (hopen.mem_nhds (by simpa using hρ)) fun ε hε ↦ hε
  rw [d1q3EqJacobian_mulVec_apply]
  cases σ
  · refine (((hm_deriv.neg.add hS_deriv).const_mul (1 / 2)).congr_deriv ?_).congr_of_eventuallyEq
      (hev_r.mono fun ε hε ↦ ?_)
    · change 1 / 2 * (-dj + (-(cPlus * cMinus) * drho + (cPlus + cMinus) * dj)) =
        -(cPlus * cMinus) / 2 * drho + (cPlus + cMinus - 1) / 2 * dj; ring
    · simp only [Pi.add_apply, Pi.neg_apply]
      rw [d1q3ConsEquilibrium_apply, equilibriumPop1D_def, psiTriplet_neg, eqDiagPressure_def]
      field_simp
  · refine ((hr_deriv.sub hS_deriv).congr_deriv ?_).congr_of_eventuallyEq
      (hev_r.mono fun ε hε ↦ ?_)
    · change drho - (-(cPlus * cMinus) * drho + (cPlus + cMinus) * dj) =
        (1 + cPlus * cMinus) * drho + -(cPlus + cMinus) * dj; ring
    · simp only [Pi.sub_apply]
      rw [d1q3ConsEquilibrium_apply, equilibriumPop1D_def, psiTriplet_zero, eqDiagPressure_def]
      field_simp
  · refine (((hm_deriv.add hS_deriv).const_mul (1 / 2)).congr_deriv ?_).congr_of_eventuallyEq
      (hev_r.mono fun ε hε ↦ ?_)
    · change 1 / 2 * (dj + (-(cPlus * cMinus) * drho + (cPlus + cMinus) * dj)) =
        -(cPlus * cMinus) / 2 * drho + (cPlus + cMinus + 1) / 2 * dj; ring
    · simp only [Pi.add_apply]
      rw [d1q3ConsEquilibrium_apply, equilibriumPop1D_def, psiTriplet_pos, eqDiagPressure_def]
      field_simp

/-- Directional derivative bridge for density-dependent equations of state $\pi^*(\rho)$: for any
background state $(\rho, u)$ with $\rho \neq 0$ and $\partial_\rho(\rho \pi^*)(\rho) = d_P$, if
$c^+ + c^- = 2 u$ and $c^+ c^- = u^2 - d_P$, then the directional derivative of
`d1q3ConsEquilibrium` along any population perturbation $\delta f$ equals
`(d1q3EqJacobian cPlus cMinus).mulVec df`. -/
theorem hasDerivAt_d1q3ConsEquilibrium_of_eos
    {piStar : ℝ → ℝ} {ρ u dPdrho cPlus cMinus : ℝ}
    (hρ : ρ ≠ 0) (hdP : HasDerivAt (thermoPressure piStar) dPdrho ρ)
    (hsum : cPlus + cMinus = 2 * u) (hprod : cPlus * cMinus = u ^ 2 - dPdrho)
    (df : Vel1D → ℝ) (σ : Vel1D) :
    HasDerivAt (fun ε : ℝ ↦
        d1q3ConsEquilibrium (fun r _ ↦ piStar r)
          (ρ + ε * macroDensity1D df) (ρ * u + ε * macroMomentum1D df) σ)
      ((d1q3EqJacobian cPlus cMinus).mulVec df σ) 0 := by
  have hr_deriv := hasDerivAt_affine_zero ρ (macroDensity1D df)
  have hdP0 : HasDerivAt (thermoPressure piStar) dPdrho (ρ + 0 * macroDensity1D df) := by
    simpa using hdP
  have hcomp := (hdP0.comp (0 : ℝ) hr_deriv).congr_deriv
    (show dPdrho * macroDensity1D df = dPdrho * macroDensity1D df + 0 * macroMomentum1D df by ring)
  simp only [Function.comp_def, thermoPressure_def] at hcomp
  exact hasDerivAt_consEq_core hρ hcomp (by linarith) hprod σ

/-- Directional derivative bridge for general velocity-dependent reduced pressures $\pi^*(\rho, u)$:
if $(r, v) \mapsto \pi^*(r, v)$ has Fréchet derivative $L$ at $(\rho, u)$ with $\rho \neq 0$, and
$c^+, c^-$ satisfy $c^+ + c^- = 2 u + \partial_u \pi^*$ and
$c^+ c^- = u^2 + u \partial_u \pi^* - (\pi^* + \rho \partial_\rho \pi^*)$, then the directional
derivative of `d1q3ConsEquilibrium` along any population perturbation $\delta f$ equals
`(d1q3EqJacobian cPlus cMinus).mulVec df`. -/
theorem hasDerivAt_d1q3ConsEquilibrium
    {piStar : ℝ → ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {ρ u cPlus cMinus : ℝ}
    (hρ : ρ ≠ 0) (hpi : HasFDerivAt (Function.uncurry piStar) L (ρ, u))
    (hsum : cPlus + cMinus = 2 * u + L (0, 1))
    (hprod : cPlus * cMinus = u ^ 2 + u * L (0, 1) - (piStar ρ u + ρ * L (1, 0)))
    (df : Vel1D → ℝ) (σ : Vel1D) :
    HasDerivAt (fun ε : ℝ ↦
        d1q3ConsEquilibrium piStar
          (ρ + ε * macroDensity1D df) (ρ * u + ε * macroMomentum1D df) σ)
      ((d1q3EqJacobian cPlus cMinus).mulVec df σ) 0 := by
  set drho := macroDensity1D df
  set dj := macroMomentum1D df
  have hr_deriv := hasDerivAt_affine_zero ρ drho
  have hm_deriv := hasDerivAt_affine_zero (ρ * u) dj
  have hv_deriv :
      HasDerivAt (fun ε : ℝ ↦ (ρ * u + ε * dj) / (ρ + ε * drho)) ((dj - u * drho) / ρ) 0 := by
    refine (hm_deriv.div hr_deriv (by simpa using hρ)).congr_deriv ?_
    rw [show ρ + 0 * drho = ρ by ring, show ρ * u + 0 * dj = ρ * u by ring]; field_simp
  have hpair_fderiv := hr_deriv.hasFDerivAt.prodMk hv_deriv.hasFDerivAt
  have hpi0 : HasFDerivAt (Function.uncurry piStar) L
      (ρ + 0 * drho, (ρ * u + 0 * dj) / (ρ + 0 * drho)) := by
    have hpt : (ρ + 0 * drho, (ρ * u + 0 * dj) / (ρ + 0 * drho)) = (ρ, u) := by
      ext <;> simp [mul_div_cancel_left₀ u hρ]
    rwa [hpt]
  have hpi_comp : HasDerivAt
      (fun ε : ℝ ↦ piStar (ρ + ε * drho) ((ρ * u + ε * dj) / (ρ + ε * drho)))
      (drho * L (1, 0) + ((dj - u * drho) / ρ) * L (0, 1)) 0 := by
    refine (hpi0.comp (0 : ℝ) hpair_fderiv).hasDerivAt.congr_deriv ?_
    have hp : (drho, (dj - u * drho) / ρ) =
        drho • ((1 : ℝ), (0 : ℝ)) + ((dj - u * drho) / ρ) • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul]
    rw [hp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hrpi_deriv : HasDerivAt
      (fun ε : ℝ ↦ (ρ + ε * drho) * piStar (ρ + ε * drho) ((ρ * u + ε * dj) / (ρ + ε * drho)))
      ((piStar ρ u + ρ * L (1, 0) - u * L (0, 1)) * drho + L (0, 1) * dj) 0 := by
    refine (hr_deriv.mul hpi_comp).congr_deriv ?_
    have hρ0 : ρ + 0 * drho = ρ := by ring
    have hv0 : (ρ * u + 0 * dj) / (ρ + 0 * drho) = u := by
      rw [hρ0]; simp [mul_div_cancel_left₀ u hρ]
    change drho * piStar (ρ + 0 * drho) ((ρ * u + 0 * dj) / (ρ + 0 * drho)) +
        (ρ + 0 * drho) * (drho * L (1, 0) + (dj - u * drho) / ρ * L (0, 1)) = _
    rw [hv0, hρ0]; field_simp; ring
  exact hasDerivAt_consEq_core hρ hrpi_deriv hsum (by linarith) σ

/-- Linearized $\mathrm{D}1\mathrm{Q}3$ LBGK collision operator
$C = (1 - 2\beta) I + 2\beta J^{\mathrm{eq}}(c^+, c^-)$. -/
noncomputable def d1q3CollisionMatrix (β cPlus cMinus : ℝ) : Matrix Vel1D Vel1D ℝ :=
  (1 - 2 * β) • (1 : Matrix Vel1D Vel1D ℝ) + (2 * β) • d1q3EqJacobian cPlus cMinus

theorem d1q3CollisionMatrix_def (β cPlus cMinus : ℝ) :
    d1q3CollisionMatrix β cPlus cMinus =
      (1 - 2 * β) • (1 : Matrix Vel1D Vel1D ℝ) + (2 * β) • d1q3EqJacobian cPlus cMinus := by rfl

/-- Fourier streaming diagonal matrix $S(k) = \mathrm{diag}(e^{-\mathrm{i} k c_\sigma})$. -/
noncomputable def d1q3StreamingDiag (k : ℝ) : Matrix Vel1D Vel1D ℂ :=
  Matrix.diagonal fun σ : Vel1D ↦ Complex.exp (-Complex.I * (k * vel1DVal σ : ℝ))

theorem d1q3StreamingDiag_def (k : ℝ) :
    d1q3StreamingDiag k =
      Matrix.diagonal fun σ : Vel1D ↦ Complex.exp (-Complex.I * (k * vel1DVal σ : ℝ)) := by rfl

/-- Discrete Fourier amplification matrix $G(\beta, c^+, c^-, k) = S(k) C(\beta, c^+, c^-)$. -/
noncomputable def d1q3AmplificationMatrix (β cPlus cMinus k : ℝ) : Matrix Vel1D Vel1D ℂ :=
  d1q3StreamingDiag k * (d1q3CollisionMatrix β cPlus cMinus).map (algebraMap ℝ ℂ)

theorem d1q3AmplificationMatrix_def (β cPlus cMinus k : ℝ) :
    d1q3AmplificationMatrix β cPlus cMinus k =
      d1q3StreamingDiag k * (d1q3CollisionMatrix β cPlus cMinus).map (algebraMap ℝ ℂ) := by rfl

/-! ### 3. Characteristic polynomial and exact Schur--Cohn minor factorizations -/

/-- Quadratic coefficient $a_2 = -\mathrm{tr}(G)$ of `charpoly G`. -/
noncomputable def d1q3AmpCharpolyA2 (β cPlus cMinus k : ℝ) : ℂ :=
  -(((1 + 2 * β * (cPlus * cMinus) +
        2 * (1 - β - β * (cPlus * cMinus)) * Real.cos k : ℝ) : ℂ)) +
    Complex.I * ((2 * β * (cPlus + cMinus) * Real.sin k : ℝ) : ℂ)

theorem d1q3AmpCharpolyA2_def (β cPlus cMinus k : ℝ) :
    d1q3AmpCharpolyA2 β cPlus cMinus k =
      -(((1 + 2 * β * (cPlus * cMinus) +
            2 * (1 - β - β * (cPlus * cMinus)) * Real.cos k : ℝ) : ℂ)) +
        Complex.I * ((2 * β * (cPlus + cMinus) * Real.sin k : ℝ) : ℂ) := by rfl

/-- Linear coefficient $a_1$ (principal $2 \times 2$ minor sum) of `charpoly G`. -/
noncomputable def d1q3AmpCharpolyA1 (β cPlus cMinus k : ℝ) : ℂ :=
  ((1 - 2 * β - 2 * β * (cPlus * cMinus) +
      2 * (1 - β + β * (cPlus * cMinus)) * Real.cos k : ℝ) : ℂ) -
    Complex.I * ((2 * β * (cPlus + cMinus) * Real.sin k : ℝ) : ℂ)

theorem d1q3AmpCharpolyA1_def (β cPlus cMinus k : ℝ) :
    d1q3AmpCharpolyA1 β cPlus cMinus k =
      ((1 - 2 * β - 2 * β * (cPlus * cMinus) +
          2 * (1 - β + β * (cPlus * cMinus)) * Real.cos k : ℝ) : ℂ) -
        Complex.I * ((2 * β * (cPlus + cMinus) * Real.sin k : ℝ) : ℂ) := by rfl

/-- Constant coefficient $a_0 = -\det(G) = 2\beta - 1$ of `charpoly G`. -/
noncomputable def d1q3AmpCharpolyA0 (β : ℝ) : ℂ := ((2 * β - 1 : ℝ) : ℂ)

theorem d1q3AmpCharpolyA0_def (β : ℝ) : d1q3AmpCharpolyA0 β = ((2 * β - 1 : ℝ) : ℂ) := by rfl

private def vel1DEquivFin3 : Vel1D ≃ Fin 3 where
  toFun | .neg => 0 | .zero => 1 | .pos => 2
  invFun | ⟨0, _⟩ => .neg | ⟨1, _⟩ => .zero | ⟨2, _⟩ => .pos
  left_inv σ := by cases σ <;> rfl
  right_inv | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl

private theorem exp_streaming_neg (k : ℝ) :
    Complex.exp (-Complex.I * ((k * vel1DVal .neg : ℝ) : ℂ)) =
      (Real.cos k : ℂ) + Complex.I * (Real.sin k : ℂ) := by
  rw [vel1DVal_neg, show -Complex.I * ((k * (-1) : ℝ) : ℂ) = (k : ℂ) * Complex.I by
    push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring

private theorem exp_streaming_zero (k : ℝ) :
    Complex.exp (-Complex.I * ((k * vel1DVal .zero : ℝ) : ℂ)) = 1 := by
  rw [vel1DVal_zero]; simp

private theorem exp_streaming_pos (k : ℝ) :
    Complex.exp (-Complex.I * ((k * vel1DVal .pos : ℝ) : ℂ)) =
      (Real.cos k : ℂ) - Complex.I * (Real.sin k : ℂ) := by
  rw [vel1DVal_pos, show -Complex.I * ((k * 1 : ℝ) : ℂ) = ((-k : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg]; push_cast; ring

/-- Explicit cubic expansion of the characteristic polynomial of `d1q3AmplificationMatrix`. -/
theorem d1q3AmplificationMatrix_charpoly (β cPlus cMinus k : ℝ) :
    (d1q3AmplificationMatrix β cPlus cMinus k).charpoly =
      Polynomial.X ^ 3 +
        Polynomial.C (d1q3AmpCharpolyA2 β cPlus cMinus k) * Polynomial.X ^ 2 +
        Polynomial.C (d1q3AmpCharpolyA1 β cPlus cMinus k) * Polynomial.X +
        Polynomial.C (d1q3AmpCharpolyA0 β) := by
  set G := d1q3AmplificationMatrix β cPlus cMinus k
  rw [← Matrix.charpoly_reindex vel1DEquivFin3 G, Matrix.charpoly, Matrix.det_fin_three,
    Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_eq,
    Matrix.charmatrix_apply_ne _ _ _ (by decide), Matrix.charmatrix_apply_ne _ _ _ (by decide),
    Matrix.charmatrix_apply_ne _ _ _ (by decide), Matrix.charmatrix_apply_ne _ _ _ (by decide),
    Matrix.charmatrix_apply_ne _ _ _ (by decide), Matrix.charmatrix_apply_ne _ _ _ (by decide)]
  apply Polynomial.funext; intro z
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_neg,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Matrix.reindex_apply,
    Matrix.submatrix_apply, show vel1DEquivFin3.symm 0 = .neg from rfl,
    show vel1DEquivFin3.symm 1 = .zero from rfl, show vel1DEquivFin3.symm 2 = .pos from rfl]
  have hG : ∀ σ τ : Vel1D, G σ τ = Complex.exp (-Complex.I * ((k * vel1DVal σ : ℝ) : ℂ)) *
      ((d1q3CollisionMatrix β cPlus cMinus σ τ : ℝ) : ℂ) := fun σ τ ↦ by
    simp only [G, d1q3AmplificationMatrix_def, d1q3StreamingDiag_def, Matrix.diagonal_mul,
      Matrix.map_apply]; rfl
  simp only [hG, exp_streaming_neg, exp_streaming_zero, exp_streaming_pos]
  simp only [d1q3CollisionMatrix_def, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, d1q3EqJacobian_apply, d1q3EqJacobianRhoCoeff_def, d1q3EqJacobianMomCoeff_def,
    vel1DVal_neg, vel1DVal_zero, vel1DVal_pos, d1q3AmpCharpolyA2_def, d1q3AmpCharpolyA1_def,
    d1q3AmpCharpolyA0_def]
  simp only [show (Vel1D.neg = Vel1D.zero) = False by decide,
    show (Vel1D.neg = Vel1D.pos) = False by decide,
    show (Vel1D.zero = Vel1D.neg) = False by decide,
    show (Vel1D.zero = Vel1D.pos) = False by decide,
    show (Vel1D.pos = Vel1D.neg) = False by decide,
    show (Vel1D.pos = Vel1D.zero) = False by decide, ↓reduceIte]
  have hpyth : Real.sin k ^ 2 = 1 - Real.cos k ^ 2 := Real.sin_sq k
  apply Complex.ext
  · simp only [pow_two, pow_three, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.neg_re,
      Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.neg_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im]
    linear_combination ((1 - 2 * β - 2 * β * cPlus * cMinus) * z.re - (1 - 2 * β)) * hpyth
  · simp only [pow_two, pow_three, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.neg_im,
      Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im]
    linear_combination ((1 - 2 * β - 2 * β * cPlus * cMinus) * z.im) * hpyth

/-- Left-hand side $\beta(\beta - 1)$ of the first discrete Schur--Cohn stability inequality. -/
def d1q3SchurCond1LHS (β : ℝ) : ℝ := β * (β - 1)
theorem d1q3SchurCond1LHS_def (β : ℝ) : d1q3SchurCond1LHS β = β * (β - 1) := by rfl

/-- First discrete Schur--Cohn stability condition $\beta(\beta - 1) \le 0$. -/
def IsD1Q3SchurCond1 (β : ℝ) : Prop := d1q3SchurCond1LHS β ≤ 0
theorem isD1Q3SchurCond1_def (β : ℝ) : IsD1Q3SchurCond1 β = (d1q3SchurCond1LHS β ≤ 0) := by rfl

theorem isD1Q3SchurCond1_iff (β : ℝ) : IsD1Q3SchurCond1 β ↔ 0 ≤ β ∧ β ≤ 1 := by
  rw [isD1Q3SchurCond1_def, d1q3SchurCond1LHS_def]
  exact ⟨fun h ↦ ⟨by by_contra h0; push Not at h0; nlinarith,
    by by_contra h1; push Not at h1; nlinarith⟩, fun ⟨h0, h1⟩ ↦ by nlinarith⟩

/-- Left-hand side $c^+ c^- ((c^+)^2 - 1) ((c^-)^2 - 1)$ of the second Schur--Cohn inequality. -/
def d1q3SchurCond2LHS (cPlus cMinus : ℝ) : ℝ :=
  cPlus * cMinus * (cPlus ^ 2 - 1) * (cMinus ^ 2 - 1)
theorem d1q3SchurCond2LHS_def (cPlus cMinus : ℝ) :
    d1q3SchurCond2LHS cPlus cMinus = cPlus * cMinus * (cPlus ^ 2 - 1) * (cMinus ^ 2 - 1) := by rfl

/-- Second discrete Schur--Cohn stability condition $c^+ c^- ((c^+)^2 - 1) ((c^-)^2 - 1) \le 0$. -/
def IsD1Q3SchurCond2 (cPlus cMinus : ℝ) : Prop := d1q3SchurCond2LHS cPlus cMinus ≤ 0
theorem isD1Q3SchurCond2_def (cPlus cMinus : ℝ) :
    IsD1Q3SchurCond2 cPlus cMinus = (d1q3SchurCond2LHS cPlus cMinus ≤ 0) := by rfl

@[simp]
theorem isD1Q3SchurCond2_iff (cPlus cMinus : ℝ) :
    IsD1Q3SchurCond2 cPlus cMinus ↔ d1q3SchurCond2LHS cPlus cMinus ≤ 0 := Iff.rfl

/-- Left-hand side
$c^+ c^- - \cos^2(k/2) + ((c^-)^2 + (c^+)^2)\cos^2(k/2) + (c^-)^2(c^+)^2(1 - \cos^2(k/2))$
of the third discrete Schur--Cohn stability inequality. -/
noncomputable def d1q3SchurCond3LHS (cPlus cMinus k : ℝ) : ℝ :=
  cPlus * cMinus - Real.cos (k / 2) ^ 2 + (cMinus ^ 2 + cPlus ^ 2) * Real.cos (k / 2) ^ 2 +
    cMinus ^ 2 * cPlus ^ 2 * (1 - Real.cos (k / 2) ^ 2)
theorem d1q3SchurCond3LHS_def (cPlus cMinus k : ℝ) :
    d1q3SchurCond3LHS cPlus cMinus k =
      cPlus * cMinus - Real.cos (k / 2) ^ 2 + (cMinus ^ 2 + cPlus ^ 2) * Real.cos (k / 2) ^ 2 +
        cMinus ^ 2 * cPlus ^ 2 * (1 - Real.cos (k / 2) ^ 2) := by rfl

/-- Third discrete Schur--Cohn stability condition `d1q3SchurCond3LHS cPlus cMinus k ≤ 0`. -/
def IsD1Q3SchurCond3 (cPlus cMinus k : ℝ) : Prop := d1q3SchurCond3LHS cPlus cMinus k ≤ 0
theorem isD1Q3SchurCond3_def (cPlus cMinus k : ℝ) :
    IsD1Q3SchurCond3 cPlus cMinus k = (d1q3SchurCond3LHS cPlus cMinus k ≤ 0) := by rfl

@[simp]
theorem isD1Q3SchurCond3_iff (cPlus cMinus k : ℝ) :
    IsD1Q3SchurCond3 cPlus cMinus k ↔ d1q3SchurCond3LHS cPlus cMinus k ≤ 0 := Iff.rfl

/-- First algebraic Schur--Cohn identity: $b_2 = 1 - \|a_0\|^2 = -4 \beta(\beta - 1)$. -/
theorem d1q3Amp_schurB2_eq (β : ℝ) :
    complexCubicSchurB2 (d1q3AmpCharpolyA0 β) = -4 * d1q3SchurCond1LHS β := by
  rw [complexCubicSchurB2_def, d1q3AmpCharpolyA0_def, d1q3SchurCond1LHS_def,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_ofReal]; ring

private theorem d1q3Amp_schurB0_factored (β cPlus cMinus k : ℝ) :
    complexCubicSchurB0 (d1q3AmpCharpolyA2 β cPlus cMinus k)
        (d1q3AmpCharpolyA1 β cPlus cMinus k) (d1q3AmpCharpolyA0 β) =
      ((4 * β * (1 - β) : ℝ) : ℂ) *
        (((-cPlus * cMinus + (1 + cPlus * cMinus) * Real.cos k : ℝ) : ℂ) -
          Complex.I * (((cPlus + cMinus) * Real.sin k : ℝ) : ℂ)) := by
  rw [complexCubicSchurB0_def, d1q3AmpCharpolyA2_def, d1q3AmpCharpolyA1_def, d1q3AmpCharpolyA0_def]
  apply Complex.ext <;> simp <;> ring

private theorem d1q3Amp_schurB1_factored (β cPlus cMinus k : ℝ) :
    complexCubicSchurB1 (d1q3AmpCharpolyA2 β cPlus cMinus k)
        (d1q3AmpCharpolyA1 β cPlus cMinus k) (d1q3AmpCharpolyA0 β) =
      ((4 * β * (1 - β) : ℝ) : ℂ) *
        (((-(1 + cPlus * cMinus) - (1 - cPlus * cMinus) * Real.cos k : ℝ) : ℂ) +
          Complex.I * (((cPlus + cMinus) * Real.sin k : ℝ) : ℂ)) := by
  rw [complexCubicSchurB1_def, d1q3AmpCharpolyA2_def, d1q3AmpCharpolyA1_def, d1q3AmpCharpolyA0_def]
  apply Complex.ext <;> simp <;> ring

/-- Second algebraic Schur--Cohn identity for `d1q3AmplificationMatrix`:
$b_2^2 - \|b_0\|^2 = -64 \beta^2 (1 - \beta)^2 \sin^2(k / 2)\, \mathrm{LHS}_3(c^+, c^-, k)$. -/
theorem d1q3Amp_schurMinor2_eq (β cPlus cMinus k : ℝ) :
    let b₂ := complexCubicSchurB2 (d1q3AmpCharpolyA0 β)
    let b₀ := complexCubicSchurB0 (d1q3AmpCharpolyA2 β cPlus cMinus k)
      (d1q3AmpCharpolyA1 β cPlus cMinus k) (d1q3AmpCharpolyA0 β)
    b₂ ^ 2 - ‖b₀‖ ^ 2 =
      -64 * β ^ 2 * (1 - β) ^ 2 * Real.sin (k / 2) ^ 2 * d1q3SchurCond3LHS cPlus cMinus k := by
  dsimp only
  rw [d1q3Amp_schurB2_eq, d1q3Amp_schurB0_factored, d1q3SchurCond1LHS_def,
    d1q3SchurCond3LHS_def, ← Complex.normSq_eq_norm_sq, map_mul, Complex.normSq_ofReal]
  have hcos : Real.cos k = 2 * Real.cos (k / 2) ^ 2 - 1 := by
    conv_lhs => rw [show k = 2 * (k / 2) by ring, Real.cos_two_mul]
  have hsin : Real.sin k = 2 * Real.sin (k / 2) * Real.cos (k / 2) := by
    conv_lhs => rw [show k = 2 * (k / 2) by ring, Real.sin_two_mul]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, hcos, hsin]
  have hss : Real.sin (k / 2) * Real.sin (k / 2) = 1 - Real.cos (k / 2) ^ 2 := by
    rw [← sq, Real.sin_sq]
  rw [Real.sin_sq]
  linear_combination
    (-64 * β ^ 2 * (1 - β) ^ 2 * (cPlus + cMinus) ^ 2 * Real.cos (k / 2) ^ 2) * hss

/-- Third algebraic Schur--Cohn identity for `d1q3AmplificationMatrix`:
$(b_2^2 - \|b_0\|^2)^2 - \|b_2 b_1 - b_0 \overline{b_1}\|^2 =
-16384 \beta^4 (1 - \beta)^4 \sin^6(k / 2) \cos^2(k / 2)\, \mathrm{LHS}_2(c^+, c^-)$. -/
theorem d1q3Amp_schurMinor3_eq (β cPlus cMinus k : ℝ) :
    let b₂ := complexCubicSchurB2 (d1q3AmpCharpolyA0 β)
    let b₁ := complexCubicSchurB1 (d1q3AmpCharpolyA2 β cPlus cMinus k)
      (d1q3AmpCharpolyA1 β cPlus cMinus k) (d1q3AmpCharpolyA0 β)
    let b₀ := complexCubicSchurB0 (d1q3AmpCharpolyA2 β cPlus cMinus k)
      (d1q3AmpCharpolyA1 β cPlus cMinus k) (d1q3AmpCharpolyA0 β)
    (b₂ ^ 2 - ‖b₀‖ ^ 2) ^ 2 - ‖(b₂ : ℂ) * b₁ - b₀ * star b₁‖ ^ 2 =
      -16384 * β ^ 4 * (1 - β) ^ 4 * Real.sin (k / 2) ^ 6 * Real.cos (k / 2) ^ 2 *
        d1q3SchurCond2LHS cPlus cMinus := by
  dsimp only
  rw [d1q3Amp_schurMinor2_eq, d1q3Amp_schurB2_eq, d1q3Amp_schurB1_factored,
    d1q3Amp_schurB0_factored, d1q3SchurCond1LHS_def, d1q3SchurCond2LHS_def, d1q3SchurCond3LHS_def]
  have hcos : Real.cos k = 2 * Real.cos (k / 2) ^ 2 - 1 := by
    conv_lhs => rw [show k = 2 * (k / 2) by ring, Real.cos_two_mul]
  have hsin : Real.sin k = 2 * Real.sin (k / 2) * Real.cos (k / 2) := by
    conv_lhs => rw [show k = 2 * (k / 2) by ring, Real.sin_two_mul]
  have hpyth : Real.sin (k / 2) ^ 2 = 1 - Real.cos (k / 2) ^ 2 := Real.sin_sq (k / 2)
  rw [hcos, hsin]
  generalize Real.cos (k / 2) = c, Real.sin (k / 2) = s at hpyth ⊢
  let β₀ : ℂ := (((-cPlus * cMinus + (1 + cPlus * cMinus) * (2 * c ^ 2 - 1) : ℝ) : ℂ) -
    Complex.I * (((cPlus + cMinus) * (2 * s * c) : ℝ) : ℂ))
  let β₁ : ℂ := (((-(1 + cPlus * cMinus) - (1 - cPlus * cMinus) * (2 * c ^ 2 - 1) : ℝ) : ℂ) +
    Complex.I * (((cPlus + cMinus) * (2 * s * c) : ℝ) : ℂ))
  have hfac : ((-4 * (β * (β - 1)) : ℝ) : ℂ) * (((4 * β * (1 - β) : ℝ) : ℂ) * β₁) -
      (((4 * β * (1 - β) : ℝ) : ℂ) * β₀) * star (((4 * β * (1 - β) : ℝ) : ℂ) * β₁) =
      ((16 * β ^ 2 * (1 - β) ^ 2 : ℝ) : ℂ) * (β₁ - β₀ * star β₁) := by
    simp only [star_mul, star_complex_ofReal]; push_cast; ring
  change (-64 * β ^ 2 * (1 - β) ^ 2 * s ^ 2 *
        (cPlus * cMinus - c ^ 2 + (cMinus ^ 2 + cPlus ^ 2) * c ^ 2 +
          cMinus ^ 2 * cPlus ^ 2 * (1 - c ^ 2))) ^ 2 -
      ‖((-4 * (β * (β - 1)) : ℝ) : ℂ) * (((4 * β * (1 - β) : ℝ) : ℂ) * β₁) -
        (((4 * β * (1 - β) : ℝ) : ℂ) * β₀) * star (((4 * β * (1 - β) : ℝ) : ℂ) * β₁)‖ ^ 2 = _
  rw [hfac, ← Complex.normSq_eq_norm_sq, map_mul, Complex.normSq_ofReal, Complex.normSq_apply]
  have hre : (β₁ - β₀ * star β₁).re =
      (-(1 + cPlus * cMinus) - (1 - cPlus * cMinus) * (2 * c ^ 2 - 1)) -
        ((-cPlus * cMinus + (1 + cPlus * cMinus) * (2 * c ^ 2 - 1)) *
            (-(1 + cPlus * cMinus) - (1 - cPlus * cMinus) * (2 * c ^ 2 - 1)) -
          4 * (cPlus + cMinus) ^ 2 * (1 - c ^ 2) * c ^ 2) := by
    dsimp [β₀, β₁]
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    linear_combination (4 * (cPlus + cMinus) ^ 2 * c ^ 2) * hpyth
  have him2 : (β₁ - β₀ * star β₁).im * (β₁ - β₀ * star β₁).im =
      4 * (1 - c ^ 2) * c ^ 2 * ((cPlus + cMinus) *
        (1 + (-cPlus * cMinus + (1 + cPlus * cMinus) * (2 * c ^ 2 - 1)) +
          (-(1 + cPlus * cMinus) - (1 - cPlus * cMinus) * (2 * c ^ 2 - 1)))) ^ 2 := by
    have him : (β₁ - β₀ * star β₁).im =
        2 * s * c * (cPlus + cMinus) *
          (1 + (-cPlus * cMinus + (1 + cPlus * cMinus) * (2 * c ^ 2 - 1)) +
            (-(1 + cPlus * cMinus) - (1 - cPlus * cMinus) * (2 * c ^ 2 - 1))) := by
      dsimp [β₀, β₁]
      simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    rw [him]
    linear_combination (4 * c ^ 2 * ((cPlus + cMinus) *
      (1 + (-cPlus * cMinus + (1 + cPlus * cMinus) * (2 * c ^ 2 - 1)) +
        (-(1 + cPlus * cMinus) - (1 - cPlus * cMinus) * (2 * c ^ 2 - 1)))) ^ 2) * hpyth
  rw [hre, him2, show s ^ 6 = (s ^ 2) ^ 3 by ring, hpyth]; ring

/-! ### 4. Contour reduction, stability square, and all-Knudsen discrete stability -/

/-- Strict single-wavenumber discrete spectral stability of the $\mathrm{D}1\mathrm{Q}3$ LBGK
system: every eigenvalue of `d1q3AmplificationMatrix` satisfies $\|z\| < 1$. -/
def IsD1Q3DiscreteStrictStableAt (β cPlus cMinus k : ℝ) : Prop :=
  ∀ z : ℂ, Polynomial.aeval z (d1q3AmplificationMatrix β cPlus cMinus k).charpoly = 0 → ‖z‖ < 1

theorem isD1Q3DiscreteStrictStableAt_def (β cPlus cMinus k : ℝ) :
    IsD1Q3DiscreteStrictStableAt β cPlus cMinus k =
      ∀ z : ℂ,
        Polynomial.aeval z (d1q3AmplificationMatrix β cPlus cMinus k).charpoly = 0 → ‖z‖ < 1 :=
  by rfl

/-- Closed-disk single-wavenumber discrete spectral stability of the $\mathrm{D}1\mathrm{Q}3$ LBGK
system at wavenumber $k$: every eigenvalue of `d1q3AmplificationMatrix` satisfies $\|z\| \le 1$. -/
def IsD1Q3DiscreteStableAt (β cPlus cMinus k : ℝ) : Prop :=
  ∀ z : ℂ, Polynomial.aeval z (d1q3AmplificationMatrix β cPlus cMinus k).charpoly = 0 → ‖z‖ ≤ 1

theorem isD1Q3DiscreteStableAt_def (β cPlus cMinus k : ℝ) :
    IsD1Q3DiscreteStableAt β cPlus cMinus k =
      ∀ z : ℂ,
        Polynomial.aeval z (d1q3AmplificationMatrix β cPlus cMinus k).charpoly = 0 → ‖z‖ ≤ 1 :=
  by rfl

/-- All-Knudsen (arbitrary-wavenumber) discrete spectral stability of the $\mathrm{D}1\mathrm{Q}3$
LBGK system across all wavenumbers $k \in \mathbb{R}$. -/
def IsD1Q3DiscreteStable (β cPlus cMinus : ℝ) : Prop :=
  ∀ k : ℝ, IsD1Q3DiscreteStableAt β cPlus cMinus k

theorem isD1Q3DiscreteStable_def (β cPlus cMinus : ℝ) :
    IsD1Q3DiscreteStable β cPlus cMinus = ∀ k : ℝ, IsD1Q3DiscreteStableAt β cPlus cMinus k := by rfl

theorem isD1Q3DiscreteStable_iff (β cPlus cMinus : ℝ) :
    IsD1Q3DiscreteStable β cPlus cMinus ↔ ∀ k : ℝ, IsD1Q3DiscreteStableAt β cPlus cMinus k :=
  Iff.rfl

private theorem aeval_d1q3AmplificationMatrix_charpoly (β cPlus cMinus k : ℝ) (z : ℂ) :
    Polynomial.aeval z (d1q3AmplificationMatrix β cPlus cMinus k).charpoly =
      z ^ 3 + d1q3AmpCharpolyA2 β cPlus cMinus k * z ^ 2 +
        d1q3AmpCharpolyA1 β cPlus cMinus k * z + d1q3AmpCharpolyA0 β := by
  rw [d1q3AmplificationMatrix_charpoly]; simp

private theorem neg_mul_pos_iff_neg {c x : ℝ} (hc : 0 < c) : 0 < -c * x ↔ x < 0 :=
  ⟨fun h ↦ by by_contra hx; push Not at hx; linarith [mul_nonneg hc.le hx],
   fun h ↦ by linarith [mul_neg_of_pos_of_neg hc h]⟩

/-- Single-wavenumber strict Schur--Cohn stability equivalence: at any generic wavenumber $k$ with
$\sin(k / 2) \neq 0$ and $\cos(k / 2) \neq 0$, all amplification eigenvalues satisfy $\|z\| < 1$ if
and only if all three Schur--Cohn quantities are strictly negative. -/
theorem isD1Q3DiscreteStrictStableAt_iff {β cPlus cMinus k : ℝ}
    (hsin : Real.sin (k / 2) ≠ 0) (hcos : Real.cos (k / 2) ≠ 0) :
    IsD1Q3DiscreteStrictStableAt β cPlus cMinus k ↔
      d1q3SchurCond1LHS β < 0 ∧ d1q3SchurCond2LHS cPlus cMinus < 0 ∧
      d1q3SchurCond3LHS cPlus cMinus k < 0 := by
  rw [isD1Q3DiscreteStrictStableAt_def]; simp_rw [aeval_d1q3AmplificationMatrix_charpoly]
  refine (complexCubic_forall_norm_lt_one_iff (d1q3AmpCharpolyA2 β cPlus cMinus k)
    (d1q3AmpCharpolyA1 β cPlus cMinus k) (d1q3AmpCharpolyA0 β)).trans ?_
  set b₂ := complexCubicSchurB2 (d1q3AmpCharpolyA0 β)
  set b₁ := complexCubicSchurB1 (d1q3AmpCharpolyA2 β cPlus cMinus k)
    (d1q3AmpCharpolyA1 β cPlus cMinus k) (d1q3AmpCharpolyA0 β)
  set b₀ := complexCubicSchurB0 (d1q3AmpCharpolyA2 β cPlus cMinus k)
    (d1q3AmpCharpolyA1 β cPlus cMinus k) (d1q3AmpCharpolyA0 β)
  have hb₂ := d1q3Amp_schurB2_eq β
  have hm2 := d1q3Amp_schurMinor2_eq β cPlus cMinus k
  have hm3 := d1q3Amp_schurMinor3_eq β cPlus cMinus k
  have hβ_bounds : ∀ hc1 : d1q3SchurCond1LHS β < 0, 0 < β ∧ 0 < 1 - β := fun hc1 ↦ by
    rw [d1q3SchurCond1LHS_def] at hc1
    exact ⟨by by_contra hle; push Not at hle; nlinarith,
      by by_contra hle; push Not at hle; nlinarith⟩
  constructor
  · rintro ⟨hb₂_pos, hb₀_lt, hb₁_lt⟩
    have hc1 : d1q3SchurCond1LHS β < 0 := by linarith
    obtain ⟨hβ0, hβ1⟩ := hβ_bounds hc1
    have hc3 : d1q3SchurCond3LHS cPlus cMinus k < 0 :=
      (neg_mul_pos_iff_neg (c := 64 * β ^ 2 * (1 - β) ^ 2 * Real.sin (k / 2) ^ 2)
        (by positivity)).mp (by nlinarith [norm_nonneg b₀])
    have hc2 : d1q3SchurCond2LHS cPlus cMinus < 0 :=
      (neg_mul_pos_iff_neg
        (c := 16384 * β ^ 4 * (1 - β) ^ 4 * Real.sin (k / 2) ^ 6 * Real.cos (k / 2) ^ 2)
        (by positivity)).mp (by nlinarith [norm_nonneg ((b₂ : ℂ) * b₁ - b₀ * star b₁)])
    exact ⟨hc1, hc2, hc3⟩
  · rintro ⟨hc1, hc2, hc3⟩
    obtain ⟨hβ0, hβ1⟩ := hβ_bounds hc1
    have hb₂_pos : 0 < b₂ := by linarith
    have hm2_pos : 0 < b₂ ^ 2 - ‖b₀‖ ^ 2 := by
      linarith [(neg_mul_pos_iff_neg (c := 64 * β ^ 2 * (1 - β) ^ 2 * Real.sin (k / 2) ^ 2)
        (by positivity)).mpr hc3]
    have hm3_pos : 0 < (b₂ ^ 2 - ‖b₀‖ ^ 2) ^ 2 - ‖(b₂ : ℂ) * b₁ - b₀ * star b₁‖ ^ 2 := by
      linarith [(neg_mul_pos_iff_neg
        (c := 16384 * β ^ 4 * (1 - β) ^ 4 * Real.sin (k / 2) ^ 6 * Real.cos (k / 2) ^ 2)
        (by positivity)).mpr hc2]
    exact ⟨hb₂_pos, by nlinarith [norm_nonneg b₀],
      by nlinarith [norm_nonneg ((b₂ : ℂ) * b₁ - b₀ * star b₁)]⟩

/-- Convex-combination decomposition of `d1q3SchurCond3LHS` between $k = 0$ and $k = \pi$. -/
theorem d1q3SchurCond3LHS_eq_convex_comb (cPlus cMinus k : ℝ) :
    d1q3SchurCond3LHS cPlus cMinus k =
      (1 - Real.cos (k / 2) ^ 2) * d1q3SchurCond3LHS cPlus cMinus Real.pi +
        Real.cos (k / 2) ^ 2 * d1q3SchurCond3LHS cPlus cMinus 0 := by
  simp only [d1q3SchurCond3LHS_def, zero_div, Real.cos_zero, Real.cos_pi_div_two]; ring

/-- Wavenumber contour reduction of the third Schur--Cohn inequality: `IsD1Q3SchurCond3` holds for
all $k \in \mathbb{R}$ iff it holds at the boundary contours $k = 0$ and $k = \pi$. -/
theorem isD1Q3SchurCond3_forall_iff (cPlus cMinus : ℝ) :
    (∀ k : ℝ, IsD1Q3SchurCond3 cPlus cMinus k) ↔
      IsD1Q3SchurCond3 cPlus cMinus 0 ∧ IsD1Q3SchurCond3 cPlus cMinus Real.pi := by
  refine ⟨fun h ↦ ⟨h 0, h Real.pi⟩, fun ⟨h0, hπ⟩ k ↦ ?_⟩
  rw [isD1Q3SchurCond3_iff] at h0 hπ ⊢; rw [d1q3SchurCond3LHS_eq_convex_comb]
  have hc0 : 0 ≤ Real.cos (k / 2) ^ 2 := sq_nonneg _
  have hc1 : 0 ≤ 1 - Real.cos (k / 2) ^ 2 := by rw [← Real.sin_sq]; exact sq_nonneg _
  nlinarith

/-- Explicit algebraic form of the all-$k$ third Schur--Cohn condition:
$(c^+)^2 + c^+ c^- + (c^-)^2 \le 1$ and $-1 \le c^+ c^- \le 0$. -/
theorem isD1Q3SchurCond3_zero_and_pi_iff (cPlus cMinus : ℝ) :
    (IsD1Q3SchurCond3 cPlus cMinus 0 ∧ IsD1Q3SchurCond3 cPlus cMinus Real.pi) ↔
      cPlus ^ 2 + cPlus * cMinus + cMinus ^ 2 ≤ 1 ∧ -1 ≤ cPlus * cMinus ∧ cPlus * cMinus ≤ 0 := by
  simp only [isD1Q3SchurCond3_iff, d1q3SchurCond3LHS_def, zero_div, Real.cos_zero,
    Real.cos_pi_div_two]
  refine ⟨fun ⟨h0, hπ⟩ ↦ ⟨by linarith, by by_contra hlt; push Not at hlt; nlinarith,
    by by_contra hgt; push Not at hgt; nlinarith⟩, fun ⟨h0, hp1, hp2⟩ ↦ ⟨by linarith, by nlinarith⟩⟩

/-- Genuine shallow-water counterexample demonstrating that restricting the third Schur--Cohn
inequality to $k \in [0, \pi / 2]$ (or intersecting only the $k = 0$ and $k = \pi / 2$ contours) is
strictly weaker than imposing it over $k \in [0, 2\pi]$: for $g = 2 / 3$, $\rho = 3 / 200$, and
$u = 3 / 10$, `IsD1Q3SchurCond3` holds on all of $[0, \pi / 2]$ yet fails at
$k = \pi \in [0, 2\pi]$. -/
theorem not_isD1Q3SchurCond3_all_of_zero_and_pi_div_two :
    let g : ℝ := 2 / 3
    let ρ : ℝ := 3 / 200
    let u : ℝ := 3 / 10
    let cPlus : ℝ := u + eosSoundSpeed (shallowWaterPiStar g) ρ
    let cMinus : ℝ := u - eosSoundSpeed (shallowWaterPiStar g) ρ
    0 < g ∧ 0 < ρ ∧ IsHyperbolicEOSAt (shallowWaterPiStar g) ρ ∧
      (∀ k ∈ Set.Icc (0 : ℝ) (Real.pi / 2), IsD1Q3SchurCond3 cPlus cMinus k) ∧
      Real.pi ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ∧
      ¬ IsD1Q3SchurCond3 cPlus cMinus Real.pi := by
  dsimp only
  have hcs : eosSoundSpeed (shallowWaterPiStar (2 / 3)) (3 / 200) = 1 / 10 := by
    rw [eosSoundSpeed_shallowWater, show (2 / 3 : ℝ) * (3 / 200) = (1 / 10 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  refine ⟨by norm_num, by norm_num, isHyperbolicEOSAt_shallowWater (by norm_num), ?_,
    ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩, ?_⟩
  · rintro k ⟨hk0, hk1⟩
    rw [isD1Q3SchurCond3_iff, d1q3SchurCond3LHS_eq_convex_comb, hcs]
    have hcos_ge : Real.cos (Real.pi / 4) ≤ Real.cos (k / 2) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]) (by linarith)
    have hcos_pi4 : 0 ≤ Real.cos (Real.pi / 4) := by rw [Real.cos_pi_div_four]; positivity
    have hsq : Real.cos (Real.pi / 4) ^ 2 = 1 / 2 := by
      rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hsq_ge : 1 / 2 ≤ Real.cos (k / 2) ^ 2 := by nlinarith
    simp only [d1q3SchurCond3LHS_def, zero_div, Real.cos_zero, Real.cos_pi_div_two]; linarith
  · rw [isD1Q3SchurCond3_iff, hcs, d1q3SchurCond3LHS_def, Real.cos_pi_div_two]; norm_num

/-- Exact square characterization of the simultaneous second and all-$k$ third Schur--Cohn
inequalities: they hold if and only if $(c^+, c^-)$ lies in $[0, 1] \times [-1, 0]$ or
$[-1, 0] \times [0, 1]$. -/
theorem isD1Q3SchurCond2_and_forall_cond3_iff (cPlus cMinus : ℝ) :
    (IsD1Q3SchurCond2 cPlus cMinus ∧ ∀ k : ℝ, IsD1Q3SchurCond3 cPlus cMinus k) ↔
      (0 ≤ cPlus ∧ cPlus ≤ 1 ∧ -1 ≤ cMinus ∧ cMinus ≤ 0) ∨
        (-1 ≤ cPlus ∧ cPlus ≤ 0 ∧ 0 ≤ cMinus ∧ cMinus ≤ 1) := by
  rw [isD1Q3SchurCond3_forall_iff, isD1Q3SchurCond3_zero_and_pi_iff, isD1Q3SchurCond2_iff,
    d1q3SchurCond2LHS_def]
  constructor
  · rintro ⟨hc2, hc0, hp_lo, hp_hi⟩
    rcases eq_or_lt_of_le hp_hi with hp_eq | hp_neg
    · rcases mul_eq_zero.mp hp_eq with rfl | rfl
      · have hm_sq : cMinus ^ 2 ≤ 1 := by linarith
        rcases le_total cMinus 0 with hm0 | hm0
        · exact Or.inl ⟨le_rfl, zero_le_one, by nlinarith, hm0⟩
        · exact Or.inr ⟨by norm_num, le_rfl, hm0, by nlinarith⟩
      · have hp_sq : cPlus ^ 2 ≤ 1 := by linarith
        rcases le_total 0 cPlus with hp0 | hp0
        · exact Or.inl ⟨hp0, by nlinarith, by norm_num, le_rfl⟩
        · exact Or.inr ⟨by nlinarith, hp0, le_rfl, zero_le_one⟩
    · have hprod_sq_nn : 0 ≤ (cPlus ^ 2 - 1) * (cMinus ^ 2 - 1) := by
        by_contra hlt; push Not at hlt; linarith [mul_pos_of_neg_of_neg hp_neg hlt]
      have hsq_le : ∀ {x y : ℝ}, x ^ 2 + x * y + y ^ 2 ≤ 1 → 0 ≤ (x ^ 2 - 1) * (y ^ 2 - 1) →
          x ^ 2 ≤ 1 := by
        intro x y hx0 hxy; by_contra hgt; push Not at hgt
        have hy_sq : 1 ≤ y ^ 2 := by nlinarith
        nlinarith [sq_nonneg (x + y),
          show 2 * (x ^ 2 + x * y + y ^ 2) = x ^ 2 + y ^ 2 + (x + y) ^ 2 by ring]
      have hcp_sq := hsq_le hc0 hprod_sq_nn
      have hcm_sq := hsq_le (by linarith : cMinus ^ 2 + cMinus * cPlus + cPlus ^ 2 ≤ 1)
        (by linarith : 0 ≤ (cMinus ^ 2 - 1) * (cPlus ^ 2 - 1))
      rcases lt_or_ge 0 cPlus with hcp_pos | hcp_nonpos
      · have hcm_neg : cMinus < 0 := by
          by_contra hge; push Not at hge; linarith [mul_nonneg hcp_pos.le hge]
        exact Or.inl ⟨hcp_pos.le, by nlinarith, by nlinarith, hcm_neg.le⟩
      · have hcm_pos : 0 < cMinus := by
          by_contra hle; push Not at hle; linarith [mul_nonneg_of_nonpos_of_nonpos hcp_nonpos hle]
        exact Or.inr ⟨by nlinarith, hcp_nonpos, hcm_pos.le, by nlinarith⟩
  · have hquad_box : ∀ {x y : ℝ}, 0 ≤ x → x ≤ 1 → -1 ≤ y → y ≤ 0 →
        x * y * (x ^ 2 - 1) * (y ^ 2 - 1) ≤ 0 ∧
          (x ^ 2 + x * y + y ^ 2 ≤ 1 ∧ -1 ≤ x * y ∧ x * y ≤ 0) := by
      intro x y hx0 hx1 hy0 hy1
      have hxy_np : x * y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hx0 hy1
      have hsq_nn : 0 ≤ (x ^ 2 - 1) * (y ^ 2 - 1) :=
        mul_nonneg_of_nonpos_of_nonpos (by nlinarith) (by nlinarith)
      exact ⟨by linarith [mul_nonpos_of_nonpos_of_nonneg hxy_np hsq_nn],
        by rcases le_total x (-y) with hle | hle <;> nlinarith, by nlinarith, hxy_np⟩
    rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
    · exact hquad_box h1 h2 h3 h4
    · obtain ⟨hc2, hc0, hp1, hp2⟩ := hquad_box h3 h4 h1 h2
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Under the positive-square-root ordering $c^- \le c^+$, the simultaneous second and all-$k$
third Schur--Cohn inequalities are equivalent to $0 \le c^+ \le 1$ and $-1 \le c^- \le 0$. -/
theorem isD1Q3SchurCond2_and_forall_cond3_iff_of_le {cPlus cMinus : ℝ} (hord : cMinus ≤ cPlus) :
    (IsD1Q3SchurCond2 cPlus cMinus ∧ ∀ k : ℝ, IsD1Q3SchurCond3 cPlus cMinus k) ↔
      0 ≤ cPlus ∧ cPlus ≤ 1 ∧ -1 ≤ cMinus ∧ cMinus ≤ 0 := by
  rw [isD1Q3SchurCond2_and_forall_cond3_iff]; refine ⟨?_, Or.inl⟩
  rintro (h | ⟨_, hcp0, hcm0, _⟩)
  · exact h
  · obtain rfl : cPlus = 0 := by linarith
    obtain rfl : cMinus = 0 := by linarith
    exact ⟨le_rfl, zero_le_one, by norm_num, le_rfl⟩

private theorem tendsto_inv_add_two :
    Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun n : ℕ ↦ 1 / (((n + 1 : ℕ) : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 1)
  simpa [Nat.cast_add, add_assoc, one_add_one_eq_two] using h1

private theorem exists_perturbed_wavenumber_seq (k : ℝ) :
    ∃ kn : ℕ → ℝ, Filter.Tendsto kn Filter.atTop (nhds k) ∧
      ∀ n : ℕ, Real.sin (kn n / 2) ≠ 0 ∧ Real.cos (kn n / 2) ≠ 0 := by
  by_cases hk : Real.sin (k / 2) ≠ 0 ∧ Real.cos (k / 2) ≠ 0
  · exact ⟨fun _ ↦ k, tendsto_const_nhds, fun _ ↦ hk⟩
  · refine ⟨fun n ↦ k + 1 / ((n : ℝ) + 2),
      by simpa using (tendsto_const_nhds (x := k)).add tendsto_inv_add_two, fun n ↦ ?_⟩
    set δ : ℝ := 1 / ((n : ℝ) + 2)
    have hδ_pos : 0 < δ := by positivity
    have hδ_le : δ ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hδ_half_lt_pi2 : δ / 2 < Real.pi / 2 := by linarith [Real.two_le_pi]
    have hsin_δ : 0 < Real.sin (δ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (half_pos hδ_pos) (by linarith [Real.pi_pos])
    have hcos_δ : 0 < Real.cos (δ / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hδ_half_lt_pi2⟩
    rw [show (k + δ) / 2 = k / 2 + δ / 2 by ring, Real.sin_add, Real.cos_add]
    have hpyth := Real.sin_sq_add_cos_sq (k / 2)
    by_cases hs0 : Real.sin (k / 2) = 0
    · have hc_ne : Real.cos (k / 2) ≠ 0 := fun hc0 ↦ by rw [hs0, hc0] at hpyth; norm_num at hpyth
      rw [hs0]; simp only [zero_mul, zero_add, sub_zero]
      exact ⟨mul_ne_zero hc_ne hsin_δ.ne', mul_ne_zero hc_ne hcos_δ.ne'⟩
    · have hc0 : Real.cos (k / 2) = 0 := by by_contra hc_ne; exact hk ⟨hs0, hc_ne⟩
      rw [hc0]; simp only [zero_mul, add_zero, zero_sub, neg_ne_zero]
      exact ⟨mul_ne_zero hs0 hcos_δ.ne', mul_ne_zero hs0 hsin_δ.ne'⟩

private theorem tendsto_convex_step (x c : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ (1 - 1 / ((n : ℝ) + 2)) * x + (1 / ((n : ℝ) + 2)) * c)
      Filter.atTop (nhds x) := by
  simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_add_two).mul
    (tendsto_const_nhds (x := x))).add (tendsto_inv_add_two.mul (tendsto_const_nhds (x := c)))

/-- All-Knudsen discrete stability sufficiency: whenever the three Schur--Cohn inequalities
`IsD1Q3SchurCond1 β`, `IsD1Q3SchurCond2 cPlus cMinus`, and `∀ k, IsD1Q3SchurCond3 cPlus cMinus k`
hold (for any $\beta \in [0, 1]$, including $\beta = 0, 1$), `d1q3AmplificationMatrix` has all
eigenvalues in the closed unit disk for every wavenumber $k$. -/
theorem isD1Q3DiscreteStable_of_schurConds {β cPlus cMinus : ℝ}
    (h1 : IsD1Q3SchurCond1 β) (h2 : IsD1Q3SchurCond2 cPlus cMinus)
    (h3 : ∀ k : ℝ, IsD1Q3SchurCond3 cPlus cMinus k) :
    IsD1Q3DiscreteStable β cPlus cMinus := by
  rcases (isD1Q3SchurCond1_iff β).mp h1 with ⟨hβ0, hβ1⟩
  have hbox := (isD1Q3SchurCond2_and_forall_cond3_iff cPlus cMinus).mp ⟨h2, h3⟩
  let t : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
  have ht_pos : ∀ n : ℕ, 0 < t n := fun n ↦ by dsimp [t]; positivity
  have ht_lt : ∀ n : ℕ, t n < 1 := fun n ↦ by
    dsimp [t]; rw [div_lt_one (by linarith [Nat.cast_nonneg (α := ℝ) n])]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  let βn : ℕ → ℝ := fun n ↦ (1 - t n) * β + t n * (1 / 2)
  have hβn_lim : Filter.Tendsto βn Filter.atTop (nhds β) := tendsto_convex_step β (1 / 2)
  have hβn_c1 : ∀ n : ℕ, d1q3SchurCond1LHS (βn n) < 0 := fun n ↦ by
    have htp := ht_pos n; have htl := ht_lt n
    have hlo : 0 < βn n := by dsimp [βn]; nlinarith
    have hhi : βn n < 1 := by dsimp [βn]; nlinarith
    rw [d1q3SchurCond1LHS_def]; nlinarith
  have hstrict_box : ∀ {x y : ℝ}, 0 < x → x < 1 → -1 < y → y < 0 →
      d1q3SchurCond2LHS x y < 0 ∧ ∀ k' : ℝ, d1q3SchurCond3LHS x y k' < 0 := by
    intro x y hx0 hx1 hy0 hy1
    have hxy_neg : x * y < 0 := mul_neg_of_pos_of_neg hx0 hy1
    have hxy_gt : -1 < x * y := by nlinarith
    have hc2 : d1q3SchurCond2LHS x y < 0 := by
      rw [d1q3SchurCond2LHS_def]
      linarith [mul_neg_of_neg_of_pos hxy_neg
        (mul_pos_of_neg_of_neg (by nlinarith : x ^ 2 - 1 < 0) (by nlinarith : y ^ 2 - 1 < 0))]
    have hc0 : d1q3SchurCond3LHS x y 0 < 0 := by
      simp only [d1q3SchurCond3LHS_def, zero_div, Real.cos_zero]
      rcases le_total x (-y) with hle | hle <;> nlinarith
    have hcπ : d1q3SchurCond3LHS x y Real.pi < 0 := by
      simp only [d1q3SchurCond3LHS_def, Real.cos_pi_div_two]
      linarith [mul_neg_of_neg_of_pos hxy_neg (by linarith : 0 < 1 + x * y),
        show x * y - 0 ^ 2 + (y ^ 2 + x ^ 2) * 0 ^ 2 + y ^ 2 * x ^ 2 * (1 - 0 ^ 2) =
          x * y * (1 + x * y) by ring]
    refine ⟨hc2, fun k' ↦ ?_⟩; rw [d1q3SchurCond3LHS_eq_convex_comb]
    have hg0 : 0 ≤ Real.cos (k' / 2) ^ 2 := sq_nonneg _
    have hg1 : 0 ≤ 1 - Real.cos (k' / 2) ^ 2 := by rw [← Real.sin_sq]; exact sq_nonneg _
    rcases eq_or_lt_of_le hg0 with hg0_eq | hg0_pos
    · rw [← hg0_eq]; linarith
    · linarith [mul_neg_of_pos_of_neg hg0_pos hc0, mul_nonpos_of_nonneg_of_nonpos hg1 hcπ.le]
  have hex_seq : ∃ cpn cmn : ℕ → ℝ, Filter.Tendsto cpn Filter.atTop (nhds cPlus) ∧
      Filter.Tendsto cmn Filter.atTop (nhds cMinus) ∧
      ∀ n : ℕ, d1q3SchurCond2LHS (cpn n) (cmn n) < 0 ∧
        ∀ k' : ℝ, d1q3SchurCond3LHS (cpn n) (cmn n) k' < 0 := by
    rcases hbox with ⟨hcp0, hcp1, hcm0, hcm1⟩ | ⟨hcp0, hcp1, hcm0, hcm1⟩
    · refine ⟨fun n ↦ (1 - t n) * cPlus + t n * (1 / 2),
        fun n ↦ (1 - t n) * cMinus + t n * (-1 / 2),
        tendsto_convex_step cPlus (1 / 2), tendsto_convex_step cMinus (-1 / 2), fun n ↦ ?_⟩
      have htp := ht_pos n; have htl := ht_lt n
      exact hstrict_box (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)
    · refine ⟨fun n ↦ (1 - t n) * cPlus + t n * (-1 / 2),
        fun n ↦ (1 - t n) * cMinus + t n * (1 / 2),
        tendsto_convex_step cPlus (-1 / 2), tendsto_convex_step cMinus (1 / 2), fun n ↦ ?_⟩
      have htp := ht_pos n; have htl := ht_lt n
      obtain ⟨hc2, hc3⟩ := hstrict_box (x := (1 - t n) * cMinus + t n * (1 / 2))
        (y := (1 - t n) * cPlus + t n * (-1 / 2))
        (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)
      exact ⟨by rw [d1q3SchurCond2LHS_def] at hc2 ⊢; linarith,
        fun k' ↦ by have hk' := hc3 k'; rw [d1q3SchurCond3LHS_def] at hk' ⊢; linarith⟩
  obtain ⟨cpn, cmn, hcp_lim, hcm_lim, hstrict⟩ := hex_seq
  intro k; rw [isD1Q3DiscreteStableAt_def]; simp_rw [aeval_d1q3AmplificationMatrix_charpoly]
  obtain ⟨kn, hkn_lim, hkn_gen⟩ := exists_perturbed_wavenumber_seq k
  have hcos_lim : Filter.Tendsto (fun n ↦ Real.cos (kn n)) Filter.atTop (nhds (Real.cos k)) :=
    (Real.continuous_cos.tendsto k).comp hkn_lim
  have hsin_lim : Filter.Tendsto (fun n ↦ Real.sin (kn n)) Filter.atTop (nhds (Real.sin k)) :=
    (Real.continuous_sin.tendsto k).comp hkn_lim
  have hp_lim : Filter.Tendsto (fun n ↦ cpn n * cmn n) Filter.atTop (nhds (cPlus * cMinus)) :=
    hcp_lim.mul hcm_lim
  have him_lim : Filter.Tendsto (fun n ↦ 2 * βn n * (cpn n + cmn n) * Real.sin (kn n))
      Filter.atTop (nhds (2 * β * (cPlus + cMinus) * Real.sin k)) :=
    (((tendsto_const_nhds (x := (2 : ℝ))).mul hβn_lim).mul (hcp_lim.add hcm_lim)).mul hsin_lim
  have ha₂_lim : Filter.Tendsto (fun n ↦ d1q3AmpCharpolyA2 (βn n) (cpn n) (cmn n) (kn n))
      Filter.atTop (nhds (d1q3AmpCharpolyA2 β cPlus cMinus k)) := by
    simp only [d1q3AmpCharpolyA2_def]
    have hre := ((tendsto_const_nhds (x := (1 : ℝ))).add
      (((tendsto_const_nhds (x := (2 : ℝ))).mul hβn_lim).mul hp_lim)).add
      (((tendsto_const_nhds (x := (2 : ℝ))).mul
        (((tendsto_const_nhds (x := (1 : ℝ))).sub hβn_lim).sub (hβn_lim.mul hp_lim))).mul hcos_lim)
    exact ((Complex.continuous_ofReal.tendsto _).comp hre).neg.add
      ((tendsto_const_nhds (x := Complex.I)).mul
        ((Complex.continuous_ofReal.tendsto _).comp him_lim))
  have ha₁_lim : Filter.Tendsto (fun n ↦ d1q3AmpCharpolyA1 (βn n) (cpn n) (cmn n) (kn n))
      Filter.atTop (nhds (d1q3AmpCharpolyA1 β cPlus cMinus k)) := by
    simp only [d1q3AmpCharpolyA1_def]
    have hre := ((((tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (2 : ℝ))).mul hβn_lim)).sub
      (((tendsto_const_nhds (x := (2 : ℝ))).mul hβn_lim).mul hp_lim)).add
      (((tendsto_const_nhds (x := (2 : ℝ))).mul
        (((tendsto_const_nhds (x := (1 : ℝ))).sub hβn_lim).add (hβn_lim.mul hp_lim))).mul hcos_lim))
    exact ((Complex.continuous_ofReal.tendsto _).comp hre).sub
      ((tendsto_const_nhds (x := Complex.I)).mul
        ((Complex.continuous_ofReal.tendsto _).comp him_lim))
  have ha₀_lim : Filter.Tendsto (fun n ↦ d1q3AmpCharpolyA0 (βn n))
      Filter.atTop (nhds (d1q3AmpCharpolyA0 β)) :=
    (Complex.continuous_ofReal.tendsto _).comp
      (((tendsto_const_nhds (x := (2 : ℝ))).mul hβn_lim).sub (tendsto_const_nhds (x := (1 : ℝ))))
  refine complexCubic_forall_norm_le_one_of_tendsto ha₂_lim ha₁_lim ha₀_lim fun n ↦ ?_
  have hst := (isD1Q3DiscreteStrictStableAt_iff (hkn_gen n).1 (hkn_gen n).2).mpr
    ⟨hβn_c1 n, (hstrict n).1, (hstrict n).2 (kn n)⟩
  rw [isD1Q3DiscreteStrictStableAt_def] at hst
  simpa only [aeval_d1q3AmplificationMatrix_charpoly] using hst

/-- Relaxation-parameter necessity: discrete stability of `d1q3AmplificationMatrix` across all
wavenumbers implies `IsD1Q3SchurCond1 β` ($\beta \in [0, 1]$). -/
theorem isD1Q3SchurCond1_of_isD1Q3DiscreteStable {β cPlus cMinus : ℝ}
    (h : IsD1Q3DiscreteStable β cPlus cMinus) : IsD1Q3SchurCond1 β := by
  have h0 := h 0; rw [isD1Q3DiscreteStableAt_def] at h0
  simp_rw [aeval_d1q3AmplificationMatrix_charpoly] at h0
  obtain ⟨hb₂_nn, -, -⟩ := complexCubic_schur_nonneg_of_forall_norm_le_one h0
  rw [d1q3Amp_schurB2_eq] at hb₂_nn; rw [isD1Q3SchurCond1_def]; linarith

/-- All-Knudsen discrete stability equivalence in the dissipative LBGK regime $0 < \beta < 1$:
`IsD1Q3DiscreteStable β cPlus cMinus` holds if and only if both `IsD1Q3SchurCond2 cPlus cMinus` and
`∀ k, IsD1Q3SchurCond3 cPlus cMinus k` hold. -/
theorem isD1Q3DiscreteStable_iff_schurConds {β cPlus cMinus : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) :
    IsD1Q3DiscreteStable β cPlus cMinus ↔
      IsD1Q3SchurCond2 cPlus cMinus ∧ ∀ k : ℝ, IsD1Q3SchurCond3 cPlus cMinus k := by
  refine ⟨fun h ↦ ?_, fun ⟨hc2, hc3⟩ ↦
    isD1Q3DiscreteStable_of_schurConds ((isD1Q3SchurCond1_iff β).mpr ⟨hβ0.le, hβ1.le⟩) hc2 hc3⟩
  have h1_sub : 0 < 1 - β := sub_pos.mpr hβ1
  have hminor_at : ∀ k : ℝ,
      0 ≤ -64 * β ^ 2 * (1 - β) ^ 2 * Real.sin (k / 2) ^ 2 * d1q3SchurCond3LHS cPlus cMinus k ∧
      0 ≤ -16384 * β ^ 4 * (1 - β) ^ 4 * Real.sin (k / 2) ^ 6 * Real.cos (k / 2) ^ 2 *
          d1q3SchurCond2LHS cPlus cMinus := fun k ↦ by
    have hk := h k; rw [isD1Q3DiscreteStableAt_def] at hk
    simp_rw [aeval_d1q3AmplificationMatrix_charpoly] at hk
    obtain ⟨_, hb₀_le, hb₁_le⟩ := complexCubic_schur_nonneg_of_forall_norm_le_one hk
    let b₂ := complexCubicSchurB2 (d1q3AmpCharpolyA0 β)
    let b₁ := complexCubicSchurB1 (d1q3AmpCharpolyA2 β cPlus cMinus k)
      (d1q3AmpCharpolyA1 β cPlus cMinus k) (d1q3AmpCharpolyA0 β)
    let b₀ := complexCubicSchurB0 (d1q3AmpCharpolyA2 β cPlus cMinus k)
      (d1q3AmpCharpolyA1 β cPlus cMinus k) (d1q3AmpCharpolyA0 β)
    have hm2_nn : 0 ≤ b₂ ^ 2 - ‖b₀‖ ^ 2 := by nlinarith [norm_nonneg b₀]
    have hm3_nn : 0 ≤ (b₂ ^ 2 - ‖b₀‖ ^ 2) ^ 2 - ‖(b₂ : ℂ) * b₁ - b₀ * star b₁‖ ^ 2 := by
      nlinarith [norm_nonneg ((b₂ : ℂ) * b₁ - b₀ * star b₁)]
    exact ⟨(d1q3Amp_schurMinor2_eq β cPlus cMinus k).symm ▸ hm2_nn,
      (d1q3Amp_schurMinor3_eq β cPlus cMinus k).symm ▸ hm3_nn⟩
  have hc2 : IsD1Q3SchurCond2 cPlus cMinus := by
    have hpi2 := (hminor_at (Real.pi / 2)).2
    rw [show (Real.pi / 2) / 2 = Real.pi / 4 by ring, Real.sin_pi_div_four,
      Real.cos_pi_div_four] at hpi2
    have hp : 0 < 16384 * β ^ 4 * (1 - β) ^ 4 * (Real.sqrt 2 / 2) ^ 6 * (Real.sqrt 2 / 2) ^ 2 := by
      positivity
    rw [isD1Q3SchurCond2_iff]; by_contra hgt; push Not at hgt; linarith [mul_pos hp hgt]
  have hc3_of_sin_ne : ∀ k : ℝ, Real.sin (k / 2) ≠ 0 → d1q3SchurCond3LHS cPlus cMinus k ≤ 0 :=
    fun k hsin ↦ by
      have hk2 := (hminor_at k).1
      have hp : 0 < 64 * β ^ 2 * (1 - β) ^ 2 * Real.sin (k / 2) ^ 2 := by positivity
      by_contra hgt; push Not at hgt; linarith [mul_pos hp hgt]
  have hc3_pi : IsD1Q3SchurCond3 cPlus cMinus Real.pi := by
    rw [isD1Q3SchurCond3_iff]
    exact hc3_of_sin_ne Real.pi (by rw [Real.sin_pi_div_two]; exact one_ne_zero)
  have hc3_zero : IsD1Q3SchurCond3 cPlus cMinus 0 := by
    rw [isD1Q3SchurCond3_iff]
    obtain ⟨kn, hkn_lim, hkn_gen⟩ := exists_perturbed_wavenumber_seq 0
    have hcos_half : Filter.Tendsto (fun n ↦ Real.cos (kn n / 2) ^ 2) Filter.atTop
        (nhds (Real.cos (0 / 2) ^ 2)) :=
      ((Real.continuous_cos.tendsto (0 / 2)).comp (hkn_lim.div_const 2)).pow 2
    have hf_lim : Filter.Tendsto (fun n ↦ d1q3SchurCond3LHS cPlus cMinus (kn n))
        Filter.atTop (nhds (d1q3SchurCond3LHS cPlus cMinus 0)) := by
      simp only [d1q3SchurCond3LHS_def]
      exact (((tendsto_const_nhds (x := cPlus * cMinus)).sub hcos_half).add
        ((tendsto_const_nhds (x := cMinus ^ 2 + cPlus ^ 2)).mul hcos_half)).add
        ((tendsto_const_nhds (x := cMinus ^ 2 * cPlus ^ 2)).mul
          ((tendsto_const_nhds (x := (1 : ℝ))).sub hcos_half))
    exact le_of_tendsto hf_lim
      (Filter.Eventually.of_forall fun n ↦ hc3_of_sin_ne (kn n) (hkn_gen n).1)
  exact ⟨hc2, (isD1Q3SchurCond3_forall_iff cPlus cMinus).mpr ⟨hc3_zero, hc3_pi⟩⟩

/-- Main all-Knudsen $\mathrm{D}1\mathrm{Q}3$ discrete linear stability theorem: for any dissipative
relaxation parameter $0 < \beta < 1$ and ordered characteristic propagation speeds $c^- \le c^+$,
the full discrete $\mathrm{D}1\mathrm{Q}3$ LBGK system is linearly stable for all wavenumbers
$k \in \mathbb{R}$ if and only if $0 \le c^+ \le 1$ and $-1 \le c^- \le 0$. -/
theorem isD1Q3DiscreteStable_iff_box {β cPlus cMinus : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hord : cMinus ≤ cPlus) :
    IsD1Q3DiscreteStable β cPlus cMinus ↔
      0 ≤ cPlus ∧ cPlus ≤ 1 ∧ -1 ≤ cMinus ∧ cMinus ≤ 0 := by
  rw [isD1Q3DiscreteStable_iff_schurConds hβ0 hβ1,
    isD1Q3SchurCond2_and_forall_cond3_iff_of_le hord]

end Papers.arxiv_2503_07646
