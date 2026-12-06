module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahadi Ddamulira, "Tribonacci-Lucas numbers
   that are palindromic concatenations of two distinct repdigits", arXiv:2509.05984,
   https://arxiv.org/abs/2509.05984. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Height.NumberField
public import Papers.arxiv_2509_05984.TribonacciLucas

import TauCeti.NumberTheory.Height.Absolute

/-!
# Characteristic Polynomial, Binet Formula, Galois Structure, and Weil Height

Characteristic cubic polynomial, Cardano radicals (`tribonacciW₁_def`, `tribonacciW₂_def`,
`\label{Trib1}`–`\label{Trib2}`), bridges to `PaperLib.Real.tribonacciConstant`,
`PaperLib.Complex.tribonacciConj`, and `PaperLib.Polynomial.tribonacciPoly`, Vieta relations,
Binet-like formula, enclosures, error bound, Lemma `\label{lem1}`, $\mathbb{Q}(\alpha)$,
splitting field $\mathbb{K} = \mathbb{Q}(\alpha, \beta)$ with
$\mathrm{Gal}(\mathbb{K}/\mathbb{Q}) \cong S_3$, Galois non-rationality of $\alpha^n$, and
Weil height (`arXiv:2509.05984v1`, Section 2.1 lines 57–110 and Section 3.2 lines 308–312, 327).
All proofs use standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2509_05984

open PaperLib

/-! ### 1. Characteristic Polynomial, Radical Roots, Binet Formula, and Power Bounds -/

/-- The characteristic polynomial $\Psi(X) = X^3 - X^2 - X - 1 \in \mathbb{Q}[X]$ of the
Tribonacci-Lucas recurrence. -/
noncomputable def tribonacciCharPoly : Polynomial ℚ :=
  Polynomial.X ^ 3 - Polynomial.X ^ 2 - Polynomial.X - 1
theorem tribonacciCharPoly_def :
    tribonacciCharPoly = Polynomial.X ^ 3 - Polynomial.X ^ 2 - Polynomial.X - 1 := by rfl

/-- Identification of `tribonacciCharPoly` with the rational cast of `Polynomial.tribonacciPoly`. -/
theorem tribonacciCharPoly_eq_map_tribonacciPoly :
    tribonacciCharPoly = Polynomial.tribonacciPoly.map (Int.castRingHom ℚ) := by
  rw [tribonacciCharPoly_def, Polynomial.tribonacciPoly_def]; simp

/-- The characteristic polynomial $\Psi$ has degree $3$. -/
@[simp] theorem natDegree_tribonacciCharPoly : tribonacciCharPoly.natDegree = 3 := by
  rw [tribonacciCharPoly_eq_map_tribonacciPoly,
    Polynomial.monic_tribonacciPoly.natDegree_map _, Polynomial.natDegree_tribonacciPoly]

/-- The characteristic polynomial $\Psi$ is monic. -/
theorem monic_tribonacciCharPoly : tribonacciCharPoly.Monic :=
  tribonacciCharPoly_eq_map_tribonacciPoly ▸ Polynomial.monic_tribonacciPoly.map _

/-- The characteristic polynomial $\Psi(X) = X^3 - X^2 - X - 1$ is irreducible over $\mathbb{Q}$. -/
theorem irreducible_tribonacciCharPoly : Irreducible tribonacciCharPoly :=
  tribonacciCharPoly_eq_map_tribonacciPoly ▸ Polynomial.irreducible_tribonacciPoly_rat

/-- The positive Cardano radical $w_1 = \sqrt[3]{19 + 3\sqrt{33}}$. -/
noncomputable def tribonacciW₁ : ℝ := (19 + 3 * Real.sqrt 33) ^ ((1 : ℝ) / 3)
theorem tribonacciW₁_def : tribonacciW₁ = (19 + 3 * Real.sqrt 33) ^ ((1 : ℝ) / 3) := by rfl

/-- The positive Cardano radical $w_2 = \sqrt[3]{19 - 3\sqrt{33}}$. -/
noncomputable def tribonacciW₂ : ℝ := (19 - 3 * Real.sqrt 33) ^ ((1 : ℝ) / 3)
theorem tribonacciW₂_def : tribonacciW₂ = (19 - 3 * Real.sqrt 33) ^ ((1 : ℝ) / 3) := by rfl

/-- The dominant real root $\alpha = \frac{1 + (w_1 + w_2)}{3}$ of $\Psi$. -/
noncomputable def tribonacciAlpha : ℝ := (1 + (tribonacciW₁ + tribonacciW₂)) / 3
theorem tribonacciAlpha_def : tribonacciAlpha = (1 + (tribonacciW₁ + tribonacciW₂)) / 3 := by rfl

/-- The complex non-real root $\beta = \frac{2 - (w_1 + w_2) + i\sqrt{3}(w_1 - w_2)}{6}$ of
$\Psi$. -/
noncomputable def tribonacciBeta : ℂ :=
  (2 - ((tribonacciW₁ : ℂ) + tribonacciW₂) +
    Complex.I * (Real.sqrt 3 : ℂ) * ((tribonacciW₁ : ℂ) - tribonacciW₂)) / 6
theorem tribonacciBeta_def :
    tribonacciBeta =
      (2 - ((tribonacciW₁ : ℂ) + tribonacciW₂) +
        Complex.I * (Real.sqrt 3 : ℂ) * ((tribonacciW₁ : ℂ) - tribonacciW₂)) / 6 := by rfl

/-- The complex conjugate root $\gamma = \overline{\beta}$ of $\Psi$. -/
noncomputable def tribonacciGamma : ℂ := starRingEnd ℂ tribonacciBeta
theorem tribonacciGamma_def : tribonacciGamma = starRingEnd ℂ tribonacciBeta := by rfl

/-- The Binet error term $\xi(n) = S_n - \alpha^n$. -/
noncomputable def tribonacciXi (n : ℕ) : ℝ := (tribonacciLucas n : ℝ) - tribonacciAlpha ^ n
theorem tribonacciXi_def (n : ℕ) :
    tribonacciXi n = (tribonacciLucas n : ℝ) - tribonacciAlpha ^ n := by rfl

private lemma radicand_pos_and_prod :
    0 < 19 + 3 * Real.sqrt 33 ∧ 0 < 19 - 3 * Real.sqrt 33 ∧
      (19 + 3 * Real.sqrt 33) * (19 - 3 * Real.sqrt 33) = 64 := by
  have hsq : (3 * Real.sqrt 33) ^ 2 = 297 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have : 0 ≤ 3 * Real.sqrt 33 := by positivity
  have : 3 * Real.sqrt 33 < 19 := by nlinarith
  exact ⟨by linarith, by linarith, by nlinarith⟩

private lemma rpow_one_third_cubed {x : ℝ} (hx : 0 ≤ x) : (x ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

/-- Product identity $w_1 w_2 = 4$ for the Cardano radicals. -/
theorem tribonacciW₁_mul_tribonacciW₂ : tribonacciW₁ * tribonacciW₂ = 4 := by
  obtain ⟨h1, h2, hprod⟩ := radicand_pos_and_prod
  rw [tribonacciW₁_def, tribonacciW₂_def, ← Real.mul_rpow h1.le h2.le, hprod,
    show (64 : ℝ) = (4 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
    ← Real.rpow_mul (by norm_num)]; norm_num

/-- Sum-of-cubes identity $w_1^3 + w_2^3 = 38$ for the Cardano radicals. -/
theorem tribonacciW₁_cubed_add_tribonacciW₂_cubed : tribonacciW₁ ^ 3 + tribonacciW₂ ^ 3 = 38 := by
  obtain ⟨h1, h2, -⟩ := radicand_pos_and_prod
  rw [tribonacciW₁_def, tribonacciW₂_def, rpow_one_third_cubed h1.le,
    rpow_one_third_cubed h2.le]; ring

private lemma tribonacciW₂_lt_tribonacciW₁ : 0 < tribonacciW₂ ∧ tribonacciW₂ < tribonacciW₁ := by
  obtain ⟨_, h2, -⟩ := radicand_pos_and_prod
  have : 0 < Real.sqrt 33 := Real.sqrt_pos.mpr (by norm_num)
  rw [tribonacciW₁_def, tribonacciW₂_def]
  exact ⟨Real.rpow_pos_of_pos h2 _, Real.rpow_lt_rpow h2.le (by linarith) (by norm_num)⟩

/-- Cubic identity $\alpha^3 = \alpha^2 + \alpha + 1$ for `tribonacciAlpha`. -/
theorem tribonacciAlpha_pow_three :
    tribonacciAlpha ^ 3 = tribonacciAlpha ^ 2 + tribonacciAlpha + 1 := by
  rw [tribonacciAlpha_def]
  linear_combination (1 / 27 : ℝ) * tribonacciW₁_cubed_add_tribonacciW₂_cubed +
    (1 / 9 : ℝ) * (tribonacciW₁ + tribonacciW₂) * tribonacciW₁_mul_tribonacciW₂

/-- Identification `tribonacciAlpha = Real.tribonacciConstant`. -/
theorem tribonacciAlpha_eq_tribonacciConstant : tribonacciAlpha = Real.tribonacciConstant :=
  Real.pow_three_eq_sq_add_self_add_one_iff.mp tribonacciAlpha_pow_three

/-- `tribonacciAlpha` is a root of `tribonacciCharPoly`. -/
@[simp] theorem aeval_tribonacciAlpha :
    Polynomial.aeval tribonacciAlpha tribonacciCharPoly = 0 := by
  rw [tribonacciCharPoly_def]; simp only [map_sub, map_pow, Polynomial.aeval_X, map_one]
  linarith [tribonacciAlpha_pow_three]

/-- The minimal polynomial of `tribonacciAlpha` over $\mathbb{Q}$ is `tribonacciCharPoly`. -/
theorem minpoly_tribonacciAlpha : minpoly ℚ tribonacciAlpha = tribonacciCharPoly := by
  rw [tribonacciAlpha_eq_tribonacciConstant, Real.minpoly_rat_tribonacciConstant,
    tribonacciCharPoly_eq_map_tribonacciPoly]

/-- For $x \ge 1$, if $x^3 - x^2 - x - 1 < 0$ then $x < \alpha$. -/
theorem lt_tribonacciAlpha_of_eval_neg {x : ℝ} (_hx : 1 ≤ x)
    (heval : x ^ 3 - x ^ 2 - x - 1 < 0) : x < tribonacciAlpha := by
  rw [tribonacciAlpha_eq_tribonacciConstant, Real.lt_tribonacciConstant_iff]; linarith

/-- For $x \ge 1$, if $0 < x^3 - x^2 - x - 1$ then $\alpha < x$. -/
theorem tribonacciAlpha_lt_of_eval_pos {x : ℝ} (_hx : 1 ≤ x)
    (heval : 0 < x ^ 3 - x ^ 2 - x - 1) : tribonacciAlpha < x := by
  rw [tribonacciAlpha_eq_tribonacciConstant, Real.tribonacciConstant_lt_iff]; linarith

private lemma tribonacciBeta_pow_three :
    tribonacciBeta ^ 3 = tribonacciBeta ^ 2 + tribonacciBeta + 1 := by
  let ω₁ : ℂ := (-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2
  let ω₂ : ℂ := (-1 - Complex.I * (Real.sqrt 3 : ℂ)) / 2
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have hs3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hω12 : ω₁ * ω₂ = 1 := by dsimp only [ω₁, ω₂]; ring_nf; rw [hI, hs3]; ring
  have hω₁ : ω₁ ^ 3 = 1 := by
    rw [pow_succ', show ω₁ ^ 2 = ω₂ by dsimp only [ω₁, ω₂]; ring_nf; rw [hI, hs3]; ring, hω12]
  have hω₂ : ω₂ ^ 3 = 1 := by
    rw [pow_succ, show ω₂ ^ 2 = ω₁ by dsimp only [ω₁, ω₂]; ring_nf; rw [hI, hs3]; ring, hω12]
  have hW_sum : (tribonacciW₁ : ℂ) ^ 3 + (tribonacciW₂ : ℂ) ^ 3 = 38 := by
    exact_mod_cast tribonacciW₁_cubed_add_tribonacciW₂_cubed
  have hW_prod : (tribonacciW₁ : ℂ) * tribonacciW₂ = 4 := by
    exact_mod_cast tribonacciW₁_mul_tribonacciW₂
  have hsum' : (ω₁ * tribonacciW₁) ^ 3 + (ω₂ * tribonacciW₂) ^ 3 = 38 := by
    linear_combination (tribonacciW₁ : ℂ) ^ 3 * hω₁ + (tribonacciW₂ : ℂ) ^ 3 * hω₂ + hW_sum
  have hprod' : (ω₁ * tribonacciW₁) * (ω₂ * tribonacciW₂) = 4 := by
    linear_combination (tribonacciW₁ : ℂ) * tribonacciW₂ * hω12 + hW_prod
  rw [show tribonacciBeta = (1 + (ω₁ * tribonacciW₁ + ω₂ * tribonacciW₂)) / 3 by
    rw [tribonacciBeta_def]; dsimp only [ω₁, ω₂]; ring]
  linear_combination (1 / 27 : ℂ) * hsum' +
    (1 / 9 : ℂ) * (ω₁ * tribonacciW₁ + ω₂ * tribonacciW₂) * hprod'

private lemma tribonacciBeta_im_pos : 0 < tribonacciBeta.im := by
  obtain ⟨_, hlt⟩ := tribonacciW₂_lt_tribonacciW₁
  rw [tribonacciBeta_def]
  simp only [Complex.div_ofNat_im, Complex.add_im, Complex.sub_im, Complex.ofReal_im,
    Complex.mul_im, Complex.mul_re, Complex.sub_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.im_ofNat]
  linarith [mul_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)) (sub_pos.mpr hlt)]

/-- Identification `tribonacciBeta = Complex.tribonacciConj`. -/
theorem tribonacciBeta_eq_tribonacciConj : tribonacciBeta = Complex.tribonacciConj := by
  have hmem :
      tribonacciBeta ∈ (Polynomial.tribonacciPoly.map (Int.castRingHom ℂ)).rootSet ℂ := by
    rw [Polynomial.mem_rootSet_of_ne
        (Polynomial.monic_tribonacciPoly.map (Int.castRingHom ℂ)).ne_zero,
      Polynomial.tribonacciPoly_def]
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
      map_sub, map_pow, Polynomial.aeval_X, map_one]
    linear_combination tribonacciBeta_pow_three
  rw [Polynomial.rootSet_tribonacciPoly_complex] at hmem
  rcases hmem with h | h | h
  · have him := congrArg Complex.im h
    rw [Complex.ofReal_im] at him; linarith [tribonacciBeta_im_pos]
  · exact h
  · have him := congrArg Complex.im h; rw [Complex.conj_im] at him
    linarith [tribonacciBeta_im_pos, Complex.tribonacciConj_im_pos]

/-- `tribonacciBeta` is a root of `tribonacciCharPoly`. -/
@[simp] theorem aeval_tribonacciBeta : Polynomial.aeval tribonacciBeta tribonacciCharPoly = 0 := by
  rw [tribonacciCharPoly_def]; simp only [map_sub, map_pow, Polynomial.aeval_X, map_one]
  linear_combination tribonacciBeta_pow_three

private lemma tribonacciGamma_pow_three :
    tribonacciGamma ^ 3 = tribonacciGamma ^ 2 + tribonacciGamma + 1 := by
  rw [tribonacciGamma_def]
  simpa only [map_pow, map_add, map_one] using congrArg (starRingEnd ℂ) tribonacciBeta_pow_three

/-- `tribonacciGamma` is a root of `tribonacciCharPoly`. -/
@[simp] theorem aeval_tribonacciGamma :
    Polynomial.aeval tribonacciGamma tribonacciCharPoly = 0 := by
  rw [tribonacciCharPoly_def]; simp only [map_sub, map_pow, Polynomial.aeval_X, map_one]
  linear_combination tribonacciGamma_pow_three

/-- The real root `tribonacciAlpha` and complex root `tribonacciBeta` are distinct. -/
theorem tribonacciAlpha_ne_tribonacciBeta : (tribonacciAlpha : ℂ) ≠ tribonacciBeta := by
  rw [tribonacciAlpha_eq_tribonacciConstant, tribonacciBeta_eq_tribonacciConj]
  exact (Complex.tribonacciConj_ne_ofReal _).symm

/-- The real root `tribonacciAlpha` and complex root `tribonacciGamma` are distinct. -/
theorem tribonacciAlpha_ne_tribonacciGamma : (tribonacciAlpha : ℂ) ≠ tribonacciGamma := by
  intro h; have him := congrArg Complex.im h
  rw [Complex.ofReal_im, tribonacciGamma_def, Complex.conj_im] at him
  linarith [tribonacciBeta_im_pos]

/-- The complex conjugate roots `tribonacciBeta` and `tribonacciGamma` are distinct. -/
theorem tribonacciBeta_ne_tribonacciGamma : tribonacciBeta ≠ tribonacciGamma := by
  rw [tribonacciGamma_def, tribonacciBeta_eq_tribonacciConj]
  exact Complex.tribonacciConj_ne_conj

/-- First Vieta relation $\alpha + \beta + \gamma = 1$. -/
theorem tribonacci_roots_sum : (tribonacciAlpha : ℂ) + tribonacciBeta + tribonacciGamma = 1 := by
  rw [tribonacciAlpha_eq_tribonacciConstant, tribonacciGamma_def, tribonacciBeta_eq_tribonacciConj,
    add_assoc, Complex.tribonacciConj_add_conj]
  push_cast; ring

/-- Second Vieta relation $\alpha\beta + \beta\gamma + \gamma\alpha = -1$. -/
theorem tribonacci_roots_esymm_two :
    (tribonacciAlpha : ℂ) * tribonacciBeta + tribonacciBeta * tribonacciGamma +
      tribonacciGamma * (tribonacciAlpha : ℂ) = -1 := by
  have hsum := Complex.tribonacciConj_add_conj
  have hprod := Complex.tribonacciConj_mul_conj
  have hsq : ((Real.tribonacciConstant ^ 2 - Real.tribonacciConstant - 1 : ℝ) : ℂ) =
      ((Real.tribonacciConstant⁻¹ : ℝ) : ℂ) := by
    exact_mod_cast Real.tribonacciConstant_sq_sub_self_sub_one
  rw [tribonacciAlpha_eq_tribonacciConstant, tribonacciGamma_def, tribonacciBeta_eq_tribonacciConj]
  push_cast at hsum hprod hsq ⊢
  linear_combination (Real.tribonacciConstant : ℂ) * hsum + hprod - hsq

/-- Third Vieta relation $\alpha\beta\gamma = 1$. -/
theorem tribonacci_roots_prod :
    (tribonacciAlpha : ℂ) * tribonacciBeta * tribonacciGamma = 1 := by
  rw [tribonacciAlpha_eq_tribonacciConstant, tribonacciGamma_def, tribonacciBeta_eq_tribonacciConj,
    mul_assoc, Complex.tribonacciConj_mul_conj, ← Complex.ofReal_mul,
    mul_inv_cancel₀ Real.tribonacciConstant_ne_zero, Complex.ofReal_one]

/-- Binet-like formula $S_n = \alpha^n + \beta^n + \gamma^n$ in $\mathbb{C}$ for all $n \ge 0$. -/
theorem tribonacciLucas_eq_binet_complex (n : ℕ) :
    (tribonacciLucas n : ℂ) =
      (tribonacciAlpha : ℂ) ^ n + tribonacciBeta ^ n + tribonacciGamma ^ n := by
  induction n using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => simp; norm_num
    | 1 => simpa using tribonacci_roots_sum.symm
    | 2 =>
      rw [tribonacciLucas_two]; push_cast
      linear_combination -((tribonacciAlpha : ℂ) + tribonacciBeta + tribonacciGamma + 1) *
        tribonacci_roots_sum + 2 * tribonacci_roots_esymm_two
    | m + 3 =>
      rw [tribonacciLucas_add_three]; push_cast
      rw [ih (m + 2) (by omega), ih (m + 1) (by omega), ih m (by omega)]
      have hαC : (tribonacciAlpha : ℂ) ^ 3 =
          (tribonacciAlpha : ℂ) ^ 2 + (tribonacciAlpha : ℂ) + 1 := by
        exact_mod_cast tribonacciAlpha_pow_three
      linear_combination -(tribonacciAlpha : ℂ) ^ m * hαC -
        tribonacciBeta ^ m * tribonacciBeta_pow_three -
        tribonacciGamma ^ m * tribonacciGamma_pow_three

/-- In $\mathbb{C}$, the Binet error $\xi(n) = S_n - \alpha^n$ equals $\beta^n + \gamma^n$. -/
theorem tribonacciXi_coe_complex (n : ℕ) :
    (tribonacciXi n : ℂ) = tribonacciBeta ^ n + tribonacciGamma ^ n := by
  rw [tribonacciXi_def]; push_cast; rw [tribonacciLucas_eq_binet_complex]; ring

/-- Numerical lower bound $1.83 < \alpha$. -/
theorem tribonacciAlpha_gt_183 : (1.83 : ℝ) < tribonacciAlpha := by
  rw [tribonacciAlpha_eq_tribonacciConstant]; linarith [Real.eleven_sixths_lt_tribonacciConstant]

/-- Numerical upper bound $\alpha < 1.84$. -/
theorem tribonacciAlpha_lt_184 : tribonacciAlpha < 1.84 :=
  tribonacciAlpha_lt_of_eval_pos (by norm_num) (by norm_num)

/-- `tribonacciAlpha` is strictly greater than $1$. -/
theorem one_lt_tribonacciAlpha : 1 < tribonacciAlpha :=
  tribonacciAlpha_eq_tribonacciConstant ▸ Real.one_lt_tribonacciConstant

/-- `tribonacciAlpha` is strictly positive. -/
theorem tribonacciAlpha_pos : 0 < tribonacciAlpha :=
  tribonacciAlpha_eq_tribonacciConstant ▸ Real.tribonacciConstant_pos

/-- Conjugate roots $\beta$ and $\gamma$ have equal complex norm $|\beta| = |\gamma|$. -/
theorem norm_tribonacciBeta_eq_norm_tribonacciGamma : ‖tribonacciBeta‖ = ‖tribonacciGamma‖ := by
  rw [tribonacciGamma_def, Complex.norm_conj]

private lemma norm_sq_tribonacciBeta : ‖tribonacciBeta‖ ^ 2 = tribonacciAlpha⁻¹ := by
  rw [tribonacciBeta_eq_tribonacciConj, tribonacciAlpha_eq_tribonacciConstant,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_tribonacciConj]

/-- Exact modulus relation $|\beta| = \alpha^{-1/2}$. -/
theorem norm_tribonacciBeta_eq_rpow : ‖tribonacciBeta‖ = tribonacciAlpha ^ (-(1 / 2 : ℝ)) := by
  rw [tribonacciBeta_eq_tribonacciConj, tribonacciAlpha_eq_tribonacciConstant,
    Complex.norm_tribonacciConj, one_div, Real.sqrt_eq_rpow,
    Real.rpow_neg Real.tribonacciConstant_pos.le]

/-- Numerical lower bound $0.73 < |\beta|$. -/
theorem norm_tribonacciBeta_gt_073 : (0.73 : ℝ) < ‖tribonacciBeta‖ := by
  have h2 : (0.73 : ℝ) ^ 2 < ‖tribonacciBeta‖ ^ 2 := by
    rw [norm_sq_tribonacciBeta, lt_inv_comm₀ (by positivity) tribonacciAlpha_pos]
    nlinarith [tribonacciAlpha_lt_184]
  nlinarith [norm_nonneg tribonacciBeta]

/-- Numerical upper bound $|\beta| < 0.74$. -/
theorem norm_tribonacciBeta_lt_074 : ‖tribonacciBeta‖ < 0.74 := by
  have h2 : ‖tribonacciBeta‖ ^ 2 < (0.74 : ℝ) ^ 2 := by
    rw [norm_sq_tribonacciBeta, inv_lt_comm₀ tribonacciAlpha_pos (by positivity)]
    nlinarith [tribonacciAlpha_gt_183]
  nlinarith [norm_nonneg tribonacciBeta]

/-- Error bound $|\xi(n)| \le 2 / \alpha^{n/2}$ for all $n \ge 1$. -/
theorem abs_tribonacciXi_le {n : ℕ} (hn : 1 ≤ n) :
    |tribonacciXi n| ≤ 2 / tribonacciAlpha ^ ((n : ℝ) / 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.mpr hn
  have hnorm : |tribonacciXi (k + 1)| = ‖(tribonacciXi (k + 1) : ℂ)‖ := (Complex.norm_real _).symm
  rw [hnorm, tribonacciXi_coe_complex]
  have htri : ‖tribonacciBeta ^ (k + 1) + tribonacciGamma ^ (k + 1)‖ ≤
      2 * ‖tribonacciBeta‖ ^ (k + 1) := by
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_pow, norm_pow, ← norm_tribonacciBeta_eq_norm_tribonacciGamma]; ring
  have hpow : ‖tribonacciBeta‖ ^ (k + 1) =
      (tribonacciAlpha ^ ((((k + 1 : ℕ) : ℝ)) / 2))⁻¹ := by
    have hα_pos := tribonacciAlpha_pos
    rw [norm_tribonacciBeta_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hα_pos.le,
      show -(1 / 2 : ℝ) * ((k + 1 : ℕ) : ℝ) = -(((k + 1 : ℕ) : ℝ) / 2) by ring,
      Real.rpow_neg hα_pos.le]
  rw [div_eq_mul_inv]; linarith

/-- Power sandwich $\alpha^{m-1} \le S_m < \alpha^{m+1}$ for every positive integer $m \ge 1$. -/
theorem tribonacciAlpha_pow_le_and_lt {m : ℕ} (hm : 1 ≤ m) :
    tribonacciAlpha ^ (m - 1) ≤ (tribonacciLucas m : ℝ) ∧
      (tribonacciLucas m : ℝ) < tribonacciAlpha ^ (m + 1) := by
  induction m using Nat.strongRecOn with
  | ind k ih =>
    have hα_gt := tribonacciAlpha_gt_183; have hα_lt := tribonacciAlpha_lt_184
    have hsq : (1.83 : ℝ) ^ 2 < tribonacciAlpha ^ 2 := by nlinarith
    match k with
    | 0 => omega
    | 1 =>
      simp only [Nat.sub_self, pow_zero, tribonacciLucas_one, Nat.cast_one, le_refl, true_and]
      change (1 : ℝ) < tribonacciAlpha ^ 2; nlinarith
    | 2 =>
      rw [tribonacciLucas_two]; push_cast
      exact ⟨by simpa using by linarith, by change (3 : ℝ) < tribonacciAlpha ^ 3; nlinarith⟩
    | 3 =>
      rw [show (tribonacciLucas 3 : ℝ) = 7 by exact_mod_cast (by decide : tribonacciLucas 3 = 7)]
      exact ⟨by change tribonacciAlpha ^ 2 ≤ 7; nlinarith,
        by change (7 : ℝ) < tribonacciAlpha ^ 4; nlinarith⟩
    | j + 4 =>
      obtain ⟨hle1, hlt1⟩ := ih (j + 1) (by omega) (by omega)
      obtain ⟨hle2, hlt2⟩ := ih (j + 2) (by omega) (by omega)
      obtain ⟨hle3, hlt3⟩ := ih (j + 3) (by omega) (by omega)
      rw [show (tribonacciLucas (j + 4) : ℝ) = (tribonacciLucas (j + 3) : ℝ) +
        (tribonacciLucas (j + 2) : ℝ) + (tribonacciLucas (j + 1) : ℝ) by
          exact_mod_cast tribonacciLucas_add_three (j + 1)]
      rw [Nat.add_sub_cancel] at hle1; rw [show j + 2 - 1 = j + 1 by omega] at hle2
      rw [show j + 3 - 1 = j + 2 by omega] at hle3; rw [show j + 4 - 1 = j + 3 by omega]
      have hlow : tribonacciAlpha ^ (j + 3) =
          tribonacciAlpha ^ (j + 2) + tribonacciAlpha ^ (j + 1) + tribonacciAlpha ^ j := by
        linear_combination tribonacciAlpha ^ j * tribonacciAlpha_pow_three
      have hhigh : tribonacciAlpha ^ (j + 4 + 1) = tribonacciAlpha ^ (j + 3 + 1) +
          tribonacciAlpha ^ (j + 2 + 1) + tribonacciAlpha ^ (j + 1 + 1) := by
        linear_combination tribonacciAlpha ^ (j + 2) * tribonacciAlpha_pow_three
      exact ⟨by linarith, by linarith⟩

/-! ### 2. Cubic Field, Galois Splitting Field $S_3$, Non-Rationality, and Weil Height -/

private lemma isIntegral_rat_tribonacciAlpha : IsIntegral ℚ tribonacciAlpha :=
  ⟨tribonacciCharPoly, monic_tribonacciCharPoly, aeval_tribonacciAlpha⟩

/-- The real cubic number field $\mathbb{Q}(\alpha) \subseteq \mathbb{R}$. -/
noncomputable def tribonacciRealField : IntermediateField ℚ ℝ :=
  IntermediateField.adjoin ℚ {tribonacciAlpha}
theorem tribonacciRealField_def :
    tribonacciRealField = IntermediateField.adjoin ℚ {tribonacciAlpha} := by rfl

/-- $\mathbb{Q}(\alpha)$ is finite-dimensional over $\mathbb{Q}$. -/
instance instFiniteDimensionalTribonacciRealField : FiniteDimensional ℚ tribonacciRealField :=
  IntermediateField.adjoin.finiteDimensional isIntegral_rat_tribonacciAlpha

/-- The cubic extension $\mathbb{Q}(\alpha) / \mathbb{Q}$ has degree $3$. -/
theorem finrank_tribonacciRealField : Module.finrank ℚ tribonacciRealField = 3 := by
  rw [tribonacciRealField_def, IntermediateField.adjoin.finrank isIntegral_rat_tribonacciAlpha,
    minpoly_tribonacciAlpha, natDegree_tribonacciCharPoly]

/-- The generator $\alpha$ viewed as an element of `tribonacciRealField`. -/
noncomputable def tribonacciAlphaElem : tribonacciRealField :=
  ⟨tribonacciAlpha, IntermediateField.mem_adjoin_simple_self ℚ tribonacciAlpha⟩
theorem tribonacciAlphaElem_def :
    tribonacciAlphaElem = ⟨tribonacciAlpha, by
      rw [tribonacciRealField_def]; exact IntermediateField.mem_adjoin_simple_self _ _⟩ := by
  rfl
@[simp, grind =] theorem coe_tribonacciAlphaElem :
    (tribonacciAlphaElem : ℝ) = tribonacciAlpha := by rfl

/-- The complex splitting field $\mathbb{K} = \mathbb{Q}(\alpha, \beta) \subseteq \mathbb{C}$ of
`tribonacciCharPoly`. -/
noncomputable def tribonacciSplittingField : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ {(tribonacciAlpha : ℂ), tribonacciBeta}
theorem tribonacciSplittingField_def :
    tribonacciSplittingField =
      IntermediateField.adjoin ℚ {(tribonacciAlpha : ℂ), tribonacciBeta} := by rfl

private lemma aeval_complex_tribonacciAlpha :
    Polynomial.aeval (tribonacciAlpha : ℂ) tribonacciCharPoly = 0 := by
  rw [tribonacciCharPoly_def]; simp only [map_sub, map_pow, Polynomial.aeval_X, map_one]
  linear_combination (by exact_mod_cast tribonacciAlpha_pow_three :
    (tribonacciAlpha : ℂ) ^ 3 = (tribonacciAlpha : ℂ) ^ 2 + (tribonacciAlpha : ℂ) + 1)

private lemma isIntegral_complex_tribonacciAlpha : IsIntegral ℚ (tribonacciAlpha : ℂ) :=
  ⟨tribonacciCharPoly, monic_tribonacciCharPoly, aeval_complex_tribonacciAlpha⟩

/-- $\mathbb{K} = \mathbb{Q}(\alpha, \beta)$ is finite-dimensional over $\mathbb{Q}$. -/
instance instFiniteDimensionalTribonacciSplittingField :
    FiniteDimensional ℚ tribonacciSplittingField :=
  IntermediateField.finiteDimensional_adjoin_pair isIntegral_complex_tribonacciAlpha
    ⟨tribonacciCharPoly, monic_tribonacciCharPoly, aeval_tribonacciBeta⟩

/-- The root $\alpha$ inside `tribonacciSplittingField`. -/
noncomputable def tribonacciAlphaSplitElem : tribonacciSplittingField :=
  ⟨(tribonacciAlpha : ℂ), IntermediateField.subset_adjoin ℚ _ (Set.mem_insert _ _)⟩

/-- The root $\beta$ inside `tribonacciSplittingField`. -/
noncomputable def tribonacciBetaSplitElem : tribonacciSplittingField :=
  ⟨tribonacciBeta,
    IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩

/-- The root $\gamma = 1 - \alpha - \beta$ inside `tribonacciSplittingField`. -/
noncomputable def tribonacciGammaSplitElem : tribonacciSplittingField :=
  1 - tribonacciAlphaSplitElem - tribonacciBetaSplitElem

@[simp, grind =] theorem coe_tribonacciAlphaSplitElem :
    (tribonacciAlphaSplitElem : ℂ) = (tribonacciAlpha : ℂ) := by rfl
@[simp, grind =] theorem coe_tribonacciBetaSplitElem :
    (tribonacciBetaSplitElem : ℂ) = tribonacciBeta := by rfl
@[simp, grind =] theorem coe_tribonacciGammaSplitElem :
    (tribonacciGammaSplitElem : ℂ) = tribonacciGamma := by
  change (1 : ℂ) - (tribonacciAlpha : ℂ) - tribonacciBeta = tribonacciGamma
  linear_combination -tribonacci_roots_sum

private lemma map_tribonacciCharPoly_complex :
    tribonacciCharPoly.map (algebraMap ℚ ℂ) =
      (Polynomial.X - Polynomial.C (tribonacciAlpha : ℂ)) *
        (Polynomial.X - Polynomial.C tribonacciBeta) *
        (Polynomial.X - Polynomial.C tribonacciGamma) := by
  rw [tribonacciCharPoly_eq_map_tribonacciPoly, Polynomial.map_map,
    show (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ from
      RingHom.ext_int _ _,
    Polynomial.tribonacciPoly_map_complex_eq_mul_linear,
    ← tribonacciAlpha_eq_tribonacciConstant, ← tribonacciBeta_eq_tribonacciConj,
    tribonacciGamma_def]

private lemma map_tribonacciCharPoly_splittingField :
    tribonacciCharPoly.map (algebraMap ℚ tribonacciSplittingField) =
      (Polynomial.X - Polynomial.C tribonacciAlphaSplitElem) *
        (Polynomial.X - Polynomial.C tribonacciBetaSplitElem) *
        (Polynomial.X - Polynomial.C tribonacciGammaSplitElem) := by
  apply Polynomial.map_injective (algebraMap tribonacciSplittingField ℂ)
    (algebraMap tribonacciSplittingField ℂ).injective
  rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, map_tribonacciCharPoly_complex]
  simp [IntermediateField.algebraMap_apply]

private lemma splits_tribonacciCharPoly_splittingField :
    (tribonacciCharPoly.map (algebraMap ℚ tribonacciSplittingField)).Splits := by
  rw [map_tribonacciCharPoly_splittingField]
  exact ((Polynomial.Splits.X_sub_C _).mul (Polynomial.Splits.X_sub_C _)).mul
    (Polynomial.Splits.X_sub_C _)

private lemma isSplittingField_tribonacciSplittingField :
    Polynomial.IsSplittingField ℚ tribonacciSplittingField tribonacciCharPoly := by
  have hrootC : tribonacciCharPoly.rootSet ℂ =
      {(tribonacciAlpha : ℂ), tribonacciBeta, tribonacciGamma} := by
    ext z; rw [Polynomial.mem_rootSet_of_ne irreducible_tribonacciCharPoly.ne_zero,
      ← Polynomial.eval_map_algebraMap, map_tribonacciCharPoly_complex]
    simp [sub_eq_zero, or_assoc]
  rw [IntermediateField.isSplittingField_iff]
  refine ⟨splits_tribonacciCharPoly_splittingField, ?_⟩
  rw [hrootC, tribonacciSplittingField_def]
  apply le_antisymm <;> rw [IntermediateField.adjoin_le_iff]
  · rintro x (rfl | rfl) <;> exact IntermediateField.subset_adjoin ℚ _ (by simp)
  · rintro x (rfl | rfl | rfl) <;> [exact tribonacciAlphaSplitElem.2;
      exact tribonacciBetaSplitElem.2;
      exact coe_tribonacciGammaSplitElem ▸ tribonacciGammaSplitElem.2]

/-- The splitting field $\mathbb{K} = \mathbb{Q}(\alpha, \beta)$ is a Galois extension of
$\mathbb{Q}$. -/
instance instIsGaloisTribonacciSplittingField : IsGalois ℚ tribonacciSplittingField :=
  have := isSplittingField_tribonacciSplittingField
  IsGalois.of_separable_splitting_field irreducible_tribonacciCharPoly.separable

private lemma rootSet_tribonacciCharPoly_splittingField :
    tribonacciCharPoly.rootSet tribonacciSplittingField =
      {tribonacciAlphaSplitElem, tribonacciBetaSplitElem, tribonacciGammaSplitElem} := by
  ext z; rw [Polynomial.mem_rootSet_of_ne irreducible_tribonacciCharPoly.ne_zero,
    ← Polynomial.eval_map_algebraMap, map_tribonacciCharPoly_splittingField]
  simp [sub_eq_zero, or_assoc]

private noncomputable def tribonacciRootMap :
    Fin 3 → tribonacciCharPoly.rootSet tribonacciSplittingField
  | 0 => ⟨tribonacciAlphaSplitElem, by rw [rootSet_tribonacciCharPoly_splittingField]; simp⟩
  | 1 => ⟨tribonacciBetaSplitElem, by rw [rootSet_tribonacciCharPoly_splittingField]; simp⟩
  | 2 => ⟨tribonacciGammaSplitElem, by rw [rootSet_tribonacciCharPoly_splittingField]; simp⟩

private noncomputable def tribonacciRootEquivFin3 :
    tribonacciCharPoly.rootSet tribonacciSplittingField ≃ Fin 3 := by
  refine (Equiv.ofBijective tribonacciRootMap ⟨fun i j hij ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩).symm
  · have hval := congrArg
      (fun x : tribonacciCharPoly.rootSet tribonacciSplittingField ↦ ((x : _) : ℂ)) hij
    fin_cases i <;> fin_cases j <;> simp [tribonacciRootMap, tribonacciAlpha_ne_tribonacciBeta,
      tribonacciAlpha_ne_tribonacciBeta.symm, tribonacciAlpha_ne_tribonacciGamma,
      tribonacciAlpha_ne_tribonacciGamma.symm, tribonacciBeta_ne_tribonacciGamma,
      tribonacciBeta_ne_tribonacciGamma.symm] at hval ⊢
  · rw [rootSet_tribonacciCharPoly_splittingField] at hz
    rcases hz with rfl | rfl | rfl <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩]

private noncomputable def tribonacciGalToPermRootSet :
    (tribonacciSplittingField ≃ₐ[ℚ] tribonacciSplittingField) →*
      Equiv.Perm (tribonacciCharPoly.rootSet tribonacciSplittingField) where
  toFun σ :=
    { toFun := Set.MapsTo.restrict σ _ _ (Polynomial.rootSet_mapsTo σ.toAlgHom)
      invFun := Set.MapsTo.restrict σ.symm _ _ (Polynomial.rootSet_mapsTo σ.symm.toAlgHom)
      left_inv := fun x ↦ Subtype.ext (σ.symm_apply_apply x.1)
      right_inv := fun x ↦ Subtype.ext (σ.apply_symm_apply x.1) }
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

private noncomputable def tribonacciGalHomPerm3 :
    (tribonacciSplittingField ≃ₐ[ℚ] tribonacciSplittingField) →* Equiv.Perm (Fin 3) :=
  tribonacciRootEquivFin3.permCongrHom.toMonoidHom.comp tribonacciGalToPermRootSet

private lemma tribonacciGalHomPerm3_injective : Function.Injective tribonacciGalHomPerm3 := by
  refine tribonacciRootEquivFin3.permCongrHom.injective.comp fun σ τ hστ ↦ ?_
  have := isSplittingField_tribonacciSplittingField
  apply AlgEquiv.ext; intro x; refine (AlgHom.mem_equalizer σ.toAlgHom τ.toAlgHom x).mp ?_
  have hle : (⊤ : Subalgebra ℚ tribonacciSplittingField) ≤
      AlgHom.equalizer σ.toAlgHom τ.toAlgHom := by
    rw [← Polynomial.IsSplittingField.adjoin_rootSet tribonacciSplittingField tribonacciCharPoly,
      Algebra.adjoin_le_iff]
    exact fun r hr ↦ Subtype.ext_iff.mp (Equiv.Perm.ext_iff.mp hστ ⟨r, hr⟩)
  exact hle Algebra.mem_top

/-- The splitting field $\mathbb{K} = \mathbb{Q}(\alpha, \beta)$ has degree $6$ over
$\mathbb{Q}$. -/
theorem finrank_tribonacciSplittingField : Module.finrank ℚ tribonacciSplittingField = 6 := by
  have hdvd : 3 ∣ Module.finrank ℚ tribonacciSplittingField := by
    simpa using Polynomial.Irreducible.natDegree_dvd_finrank irreducible_tribonacciCharPoly
      splits_tribonacciCharPoly_splittingField
  have hle6 : Module.finrank ℚ tribonacciSplittingField ≤ 6 := by
    rw [← IsGalois.card_aut_eq_finrank]
    have := Nat.card_le_card_of_injective tribonacciGalHomPerm3 tribonacciGalHomPerm3_injective
    have : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide
    omega
  set F₁ : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {(tribonacciAlpha : ℂ)}
  have hfinF₁ : Module.finrank ℚ F₁ = 3 := by
    rw [IntermediateField.adjoin.finrank isIntegral_complex_tribonacciAlpha,
      (minpoly.eq_of_irreducible_of_monic irreducible_tribonacciCharPoly
        aeval_complex_tribonacciAlpha monic_tribonacciCharPoly).symm, natDegree_tribonacciCharPoly]
  have hF₁_le : F₁ ≤ tribonacciSplittingField := by
    rw [IntermediateField.adjoin_le_iff]; rintro x rfl; exact tribonacciAlphaSplitElem.2
  have hF₁_ne : F₁ ≠ tribonacciSplittingField := fun heq ↦ by
    have hreal_sub : F₁ ≤ (Complex.ofRealHom.toRatAlgHom).fieldRange := by
      rw [IntermediateField.adjoin_le_iff]; rintro z rfl; exact ⟨tribonacciAlpha, rfl⟩
    obtain ⟨r, hr⟩ := hreal_sub (by rw [heq]; exact tribonacciBetaSplitElem.2)
    have hr' : (r : ℂ) = tribonacciBeta := hr
    have him : tribonacciBeta.im = 0 := by rw [← hr', Complex.ofReal_im]
    linarith [tribonacciBeta_im_pos]
  have hsub_lt :
      F₁.toSubalgebra.toSubmodule < tribonacciSplittingField.toSubalgebra.toSubmodule :=
    lt_of_le_of_ne (fun _ hx ↦ hF₁_le hx) fun h ↦
      hF₁_ne (SetLike.ext fun x ↦ SetLike.ext_iff.mp h x)
  have : FiniteDimensional ℚ tribonacciSplittingField.toSubalgebra.toSubmodule :=
    inferInstanceAs (FiniteDimensional ℚ tribonacciSplittingField)
  have : 3 < Module.finrank ℚ tribonacciSplittingField :=
    hfinF₁ ▸ Submodule.finrank_lt_finrank_of_lt hsub_lt
  omega

/-- Explicit group isomorphism $\mathrm{Gal}(\mathbb{K}/\mathbb{Q}) \simeq^* S_3$ identifying
automorphisms with permutations of $(\alpha, \beta, \gamma)$. -/
noncomputable def tribonacciGalEquivPerm3 :
    (tribonacciSplittingField ≃ₐ[ℚ] tribonacciSplittingField) ≃* Equiv.Perm (Fin 3) := by
  refine MulEquiv.ofBijective tribonacciGalHomPerm3 ?_
  rw [Fintype.bijective_iff_injective_and_card]; refine ⟨tribonacciGalHomPerm3_injective, ?_⟩
  rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, finrank_tribonacciSplittingField,
    Fintype.card_perm, Fintype.card_fin]; decide

/-- The Galois group of `tribonacciSplittingField` over $\mathbb{Q}$ is isomorphic to $S_3$. -/
theorem nonempty_tribonacciSplittingField_gal_mulEquiv_perm3 :
    Nonempty ((tribonacciSplittingField ≃ₐ[ℚ] tribonacciSplittingField) ≃* Equiv.Perm (Fin 3)) :=
  ⟨tribonacciGalEquivPerm3⟩

/-- Existence of a Galois automorphism $\sigma \in \mathrm{Gal}(\mathbb{K}/\mathbb{Q})$ sending
$\alpha \mapsto \beta$. -/
theorem exists_aut_tribonacciAlpha_eq_tribonacciBeta :
    ∃ σ : tribonacciSplittingField ≃ₐ[ℚ] tribonacciSplittingField,
      σ tribonacciAlphaSplitElem = tribonacciBetaSplitElem := by
  classical
  let σ := tribonacciGalEquivPerm3.symm (Equiv.swap 0 1)
  have hperm : tribonacciGalHomPerm3 σ = Equiv.swap 0 1 :=
    tribonacciGalEquivPerm3.apply_symm_apply (Equiv.swap 0 1)
  have h0 := Equiv.Perm.ext_iff.mp hperm 0
  rw [show (Equiv.swap (0 : Fin 3) 1) 0 = 1 by decide] at h0
  dsimp only [tribonacciGalHomPerm3, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom] at h0
  rw [Equiv.permCongrHom_coe, Equiv.permCongr_apply] at h0
  exact ⟨σ, Subtype.ext_iff.mp (by simpa using congrArg tribonacciRootEquivFin3.symm h0)⟩

/-- For every $n \ge 1$ and $q \in \mathbb{Q}$ with $|q| \ge 1$, $\alpha^n \ne q$: applying the
Galois automorphism $\sigma : \alpha \mapsto \beta$ maps $\alpha^n = q$ to $\beta^n = q$, which
contradicts $|\beta|^n < 1 \le |q|$. -/
theorem tribonacciAlpha_pow_ne_rat_of_one_le_abs {n : ℕ} (hn : 1 ≤ n) {q : ℚ}
    (hq : 1 ≤ |(q : ℝ)|) : tribonacciAlpha ^ n ≠ (q : ℝ) := by
  intro heq; obtain ⟨σ, hσ⟩ := exists_aut_tribonacciAlpha_eq_tribonacciBeta
  have heq_split : tribonacciAlphaSplitElem ^ n = algebraMap ℚ tribonacciSplittingField q := by
    apply Subtype.ext; rw [SubmonoidClass.coe_pow, coe_tribonacciAlphaSplitElem]
    change (tribonacciAlpha : ℂ) ^ n = (q : ℂ); exact_mod_cast heq
  have himg := congrArg σ heq_split; rw [map_pow, hσ, σ.commutes] at himg
  have hC : tribonacciBeta ^ n = (q : ℂ) := by
    simpa [IntermediateField.algebraMap_apply] using
      congrArg (algebraMap tribonacciSplittingField ℂ) himg
  have hnorm_eq := congrArg Norm.norm hC
  rw [norm_pow, show (q : ℂ) = ((q : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
    Real.norm_eq_abs] at hnorm_eq
  have hlt1 : ‖tribonacciBeta‖ ^ n < 1 := pow_lt_one₀ (norm_nonneg _)
    (lt_trans norm_tribonacciBeta_lt_074 (by norm_num)) (Nat.one_le_iff_ne_zero.mp hn)
  linarith

/-- The absolute logarithmic Weil height of `tribonacciAlpha` is $\frac{1}{3} \log \alpha$. -/
theorem absLogHeight₁_tribonacciAlpha :
    NumberField.absLogHeight₁ tribonacciAlpha = (1 / 3 : ℝ) * Real.log tribonacciAlpha := by
  have hlog := TauCeti.log_mahlerMeasure_eq_mul_absLogHeight₁ tribonacciAlpha
  rw [minpoly_tribonacciAlpha, natDegree_tribonacciCharPoly] at hlog
  have hint_Z : IsIntegral ℤ tribonacciAlpha :=
    tribonacciAlpha_eq_tribonacciConstant.symm ▸ Real.isIntegral_tribonacciConstant
  have hlc : (TauCeti.primitiveMinpoly tribonacciAlpha).leadingCoeff = 1 := by
    rw [TauCeti.primitiveMinpoly_eq_minpoly_int hint_Z]; exact (minpoly.monic hint_Z).leadingCoeff
  have haroots : (tribonacciCharPoly.aroots ℂ) =
      {(tribonacciAlpha : ℂ), tribonacciBeta, tribonacciGamma} := by
    rw [Polynomial.aroots_def, map_tribonacciCharPoly_complex,
      Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
        (Polynomial.X_sub_C_ne_zero _)) (Polynomial.X_sub_C_ne_zero _)),
      Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
        (Polynomial.X_sub_C_ne_zero _)),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]; rfl
  have hmahler : TauCeti.mahlerMeasure tribonacciAlpha = tribonacciAlpha := by
    rw [TauCeti.mahlerMeasure_eq_leadingCoeff_mul_prod, hlc, minpoly_tribonacciAlpha, haroots]
    have hα_norm : ‖(tribonacciAlpha : ℂ)‖ = tribonacciAlpha := by
      rw [Complex.norm_real, Real.norm_of_nonneg tribonacciAlpha_pos.le]
    have hβ_le1 : ‖tribonacciBeta‖ ≤ 1 := by linarith [norm_tribonacciBeta_lt_074]
    have hγ_le1 : ‖tribonacciGamma‖ ≤ 1 := by rwa [← norm_tribonacciBeta_eq_norm_tribonacciGamma]
    simp only [Int.cast_one, one_mul, Multiset.insert_eq_cons, Multiset.map_cons,
      Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton, hα_norm,
      max_eq_right one_lt_tribonacciAlpha.le, max_eq_left hβ_le1, max_eq_left hγ_le1, mul_one]
  rw [hmahler] at hlog; push_cast at hlog; linarith

end Papers.arxiv_2509_05984
