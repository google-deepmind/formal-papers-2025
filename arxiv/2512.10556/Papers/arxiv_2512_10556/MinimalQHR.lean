module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minoru Wakimoto, "A note on modular
   properties of non-principal and non-coprincipal admissible $C^{(1)}_2$-modules of integer
   level", arXiv:2512.10556, https://arxiv.org/abs/2512.10556. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2512_10556.AdmissibleCharacter
public import Papers.arxiv_2512_10556.GeneralQHRDenominator
public import Papers.arxiv_2512_10556.MinimalQHRNumerator

import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Minimal Quantum Hamiltonian Reduction Characters and $\Gamma_0(2)$-Invariance

This module formalizes Proposition 5.5 (`paper:prop:2025-1105c`) and the second main theorem
(full $\Gamma_0(2)$-invariance of the minimal quantum Hamiltonian reduction characters of
admissible $C_2^{(1)}$-modules at odd integer level $K \ge -1$) from Minoru Wakimoto
(`arXiv:2512.10556`):
1. Covariant minimal QHR characters `c2MinQHRCharPlus`, `c2MinQHRCharMinus` (weight $\ell = 0$,
   quadratic form $Q(z) = 2 z^2 = |z \alpha_2|^2$, level factor $e^{2\pi i (K + 1/2) t}$),
   together with the printed time-rescaled variants `c2MinPrintedQHRCharPlus`,
   `c2MinPrintedQHRCharMinus` (level factor $e^{4\pi i (K + 2) t}$) and their exact rescaling
   identities.
2. Proposition 5.5(1): explicit $f$-combination quotient formulas for both covariant and
   printed minimal QHR characters (including the exact overall sign).
3. Proposition 5.5(2)–(3): exact $ST^2S$- and $T$-transformation laws of `c2MinQHRCharPlus`
   and `c2MinQHRCharMinus` under `kacSlash 0 (fun w : ℂ ↦ 2 * w ^ 2)` for odd $K \ge -1$,
   odd $n_1$, and even $n_2$.
4. Main Theorem 2: finite-dimensionality and full $\Gamma_0(2)$-invariance of the combined
   span `c2MinQHRCharSpan K`, together with an explicit non-vacuity witness at $K = -1$,
   $(n_1, n_2) = (1, 2)$, and $(\tau, z, t) = (i, 1/4, 0)$.

All theorems in this file are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public noncomputable section

namespace Papers.arxiv_2512_10556

open Complex Real
open UpperHalfPlane hiding I
open ModularForm hiding eta
open scoped ModularForm MatrixGroups

/-! ### 1. Minimal QHR Character Definitions and Basic Properties -/

/-- The $C_2$-covariant minimal QHR Neveu–Schwarz character
$\overset{w}{\mathrm{ch}}{}^{(+)}_{H(\Lambda^{[K]}_{n_1,n_2})}(\tau, z \alpha_2, t)$ at weight
$\ell = 0$ and quadratic form $Q(z) = 2 z^2$. -/
def c2MinQHRCharPlus (K : ℤ) (n₁ n₂ : ℕ) (τ : ℍ) (z t : ℂ) : ℂ :=
  c2MinQHRNumPlus K n₁ n₂ τ z t / c2MinQHRDenomPlus τ z t

/-- Definitional expansion of `c2MinQHRCharPlus`. -/
theorem c2MinQHRCharPlus_def (K : ℤ) (n₁ n₂ : ℕ) :
    c2MinQHRCharPlus K n₁ n₂ = fun (τ : ℍ) z t ↦
      c2MinQHRNumPlus K n₁ n₂ τ z t / c2MinQHRDenomPlus τ z t := by rfl

/-- Pointwise evaluation of `c2MinQHRCharPlus`. -/
@[simp] theorem c2MinQHRCharPlus_apply (K : ℤ) (n₁ n₂ : ℕ) (τ : ℍ) (z t : ℂ) :
    c2MinQHRCharPlus K n₁ n₂ τ z t =
      c2MinQHRNumPlus K n₁ n₂ τ z t / c2MinQHRDenomPlus τ z t := by rfl

/-- The $C_2$-covariant minimal QHR twisted character
$\overset{w}{\mathrm{ch}}{}^{(-)}_{H(\Lambda^{[K]}_{n_1,n_2})}(\tau, z \alpha_2, t)$ at weight
$\ell = 0$ and quadratic form $Q(z) = 2 z^2$. -/
def c2MinQHRCharMinus (K : ℤ) (n₁ n₂ : ℕ) (τ : ℍ) (z t : ℂ) : ℂ :=
  c2MinQHRNumMinus K n₁ n₂ τ z t / c2MinQHRDenomMinus τ z t

/-- Definitional expansion of `c2MinQHRCharMinus`. -/
theorem c2MinQHRCharMinus_def (K : ℤ) (n₁ n₂ : ℕ) :
    c2MinQHRCharMinus K n₁ n₂ = fun (τ : ℍ) z t ↦
      c2MinQHRNumMinus K n₁ n₂ τ z t / c2MinQHRDenomMinus τ z t := by rfl

/-- Pointwise evaluation of `c2MinQHRCharMinus`. -/
@[simp] theorem c2MinQHRCharMinus_apply (K : ℤ) (n₁ n₂ : ℕ) (τ : ℍ) (z t : ℂ) :
    c2MinQHRCharMinus K n₁ n₂ τ z t =
      c2MinQHRNumMinus K n₁ n₂ τ z t / c2MinQHRDenomMinus τ z t := by rfl

/-- The printed time-rescaled minimal QHR `+`-character (`2t`-numerator over `4πit`-denominator),
kept for direct comparison in errata. -/
def c2MinPrintedQHRCharPlus (K : ℤ) (n₁ n₂ : ℕ) (τ : ℍ) (z t : ℂ) : ℂ :=
  c2MinPrintedQHRNumPlus K n₁ n₂ τ z t / c2MinPrintedQHRDenomPlus τ z t

/-- Definitional expansion of `c2MinPrintedQHRCharPlus`. -/
theorem c2MinPrintedQHRCharPlus_def (K : ℤ) (n₁ n₂ : ℕ) :
    c2MinPrintedQHRCharPlus K n₁ n₂ = fun (τ : ℍ) z t ↦
      c2MinPrintedQHRNumPlus K n₁ n₂ τ z t / c2MinPrintedQHRDenomPlus τ z t := by rfl

/-- Pointwise evaluation of `c2MinPrintedQHRCharPlus`. -/
@[simp] theorem c2MinPrintedQHRCharPlus_apply (K : ℤ) (n₁ n₂ : ℕ) (τ : ℍ) (z t : ℂ) :
    c2MinPrintedQHRCharPlus K n₁ n₂ τ z t =
      c2MinPrintedQHRNumPlus K n₁ n₂ τ z t / c2MinPrintedQHRDenomPlus τ z t := by rfl

/-- The printed time-rescaled minimal QHR `-`-character (`2t`-numerator over `4πit`-denominator),
kept for direct comparison in errata. -/
def c2MinPrintedQHRCharMinus (K : ℤ) (n₁ n₂ : ℕ) (τ : ℍ) (z t : ℂ) : ℂ :=
  c2MinPrintedQHRNumMinus K n₁ n₂ τ z t / c2MinPrintedQHRDenomMinus τ z t

/-- Definitional expansion of `c2MinPrintedQHRCharMinus`. -/
theorem c2MinPrintedQHRCharMinus_def (K : ℤ) (n₁ n₂ : ℕ) :
    c2MinPrintedQHRCharMinus K n₁ n₂ = fun (τ : ℍ) z t ↦
      c2MinPrintedQHRNumMinus K n₁ n₂ τ z t / c2MinPrintedQHRDenomMinus τ z t := by rfl

/-- Pointwise evaluation of `c2MinPrintedQHRCharMinus`. -/
@[simp] theorem c2MinPrintedQHRCharMinus_apply (K : ℤ) (n₁ n₂ : ℕ) (τ : ℍ) (z t : ℂ) :
    c2MinPrintedQHRCharMinus K n₁ n₂ τ z t =
      c2MinPrintedQHRNumMinus K n₁ n₂ τ z t / c2MinPrintedQHRDenomMinus τ z t := by rfl

/-- Multiplying `c2MinQHRCharPlus` by its nonvanishing denominator recovers `c2MinQHRNumPlus`. -/
theorem c2MinQHRCharPlus_mul_denom (K : ℤ) (n₁ n₂ : ℕ) (τ : ℍ) (z t : ℂ)
    (h : c2MinQHRDenomPlus τ z t ≠ 0) :
    c2MinQHRDenomPlus τ z t * c2MinQHRCharPlus K n₁ n₂ τ z t =
      c2MinQHRNumPlus K n₁ n₂ τ z t := by
  rw [c2MinQHRCharPlus_apply, mul_div_cancel₀ _ h]

/-- Multiplying `c2MinQHRCharMinus` by its nonvanishing denominator recovers `c2MinQHRNumMinus`. -/
theorem c2MinQHRCharMinus_mul_denom (K : ℤ) (n₁ n₂ : ℕ) (τ : ℍ) (z t : ℂ)
    (h : c2MinQHRDenomMinus τ z t ≠ 0) :
    c2MinQHRDenomMinus τ z t * c2MinQHRCharMinus K n₁ n₂ τ z t =
      c2MinQHRNumMinus K n₁ n₂ τ z t := by
  rw [c2MinQHRCharMinus_apply, mul_div_cancel₀ _ h]

private lemma c2WeylNumerator_t_add {K : ℤ} (hK : -1 ≤ K) (n₁ n₂ : ℕ) (τ : ℍ)
    (w : Fin 2 → ℂ) (t₁ t₂ : ℂ) :
    c2WeylNumerator K n₁ n₂ τ w (t₁ + t₂) =
      cexp (2 * π * I * ((K : ℂ) + 3) * t₁) * c2WeylNumerator K n₁ n₂ τ w t₂ := by
  rw [c2WeylNumerator_eq_kacTheta hK, c2WeylNumerator_eq_kacTheta hK,
    show 2 * π * I * ((K : ℂ) + 3) * (t₁ + t₂) =
      2 * π * I * ((K : ℂ) + 3) * t₁ + 2 * π * I * ((K : ℂ) + 3) * t₂ by ring,
    Complex.exp_add]
  ring

private lemma c2MinQHRNumPlus_t_eq {K : ℤ} (hK : -1 ≤ K) (n₁ n₂ : ℕ) (τ : ℍ) (z t : ℂ) :
    c2MinQHRNumPlus K n₁ n₂ τ z t =
      cexp (2 * π * I * ((K : ℂ) + 3) * t) * c2MinQHRNumPlus K n₁ n₂ τ z 0 := by
  rw [c2MinQHRNumPlus_apply, c2MinQHRNumPlus_apply, zero_add,
    c2WeylNumerator_t_add hK]

private lemma c2MinQHRNumMinus_t_eq {K : ℤ} (hK : -1 ≤ K) (n₁ n₂ : ℕ) (τ : ℍ) (z t : ℂ) :
    c2MinQHRNumMinus K n₁ n₂ τ z t =
      cexp (2 * π * I * ((K : ℂ) + 3) * t) * c2MinQHRNumMinus K n₁ n₂ τ z 0 := by
  rw [c2MinQHRNumMinus_apply, c2MinQHRNumMinus_apply, zero_add,
    c2WeylNumerator_t_add hK]

private lemma c2MinQHRDenomPlus_t_eq (τ : ℍ) (z t : ℂ) :
    c2MinQHRDenomPlus τ z t = cexp (5 * π * I * t) * c2MinQHRDenomPlus τ z 0 := by
  rw [c2MinQHRDenomPlus_eq, c2MinQHRDenomPlus_eq, mul_zero, Complex.exp_zero, one_mul]; ring

private lemma c2MinQHRDenomMinus_t_eq (τ : ℍ) (z t : ℂ) :
    c2MinQHRDenomMinus τ z t = cexp (5 * π * I * t) * c2MinQHRDenomMinus τ z 0 := by
  rw [c2MinQHRDenomMinus_eq, c2MinQHRDenomMinus_eq, mul_zero, Complex.exp_zero, one_mul]; ring

private lemma c2MinPrintedQHRDenomPlus_t_eq (τ : ℍ) (z t : ℂ) :
    c2MinPrintedQHRDenomPlus τ z t =
      cexp (4 * π * I * t) * c2MinPrintedQHRDenomPlus τ z 0 := by
  rw [c2MinPrintedQHRDenomPlus_eq, c2MinPrintedQHRDenomPlus_eq, mul_zero, Complex.exp_zero,
    one_mul]; ring

private lemma c2MinPrintedQHRDenomMinus_t_eq (τ : ℍ) (z t : ℂ) :
    c2MinPrintedQHRDenomMinus τ z t =
      cexp (4 * π * I * t) * c2MinPrintedQHRDenomMinus τ z 0 := by
  rw [c2MinPrintedQHRDenomMinus_eq, c2MinPrintedQHRDenomMinus_eq, mul_zero, Complex.exp_zero,
    one_mul]; ring

/-- Explicit $t$-dependence of `c2MinQHRCharPlus`: it carries the level factor
$e^{2\pi i (K + 1/2) t}$. -/
theorem c2MinQHRCharPlus_t_eq {K : ℤ} (hK : -1 ≤ K) (n₁ n₂ : ℕ) (τ : ℍ) (z t : ℂ) :
    c2MinQHRCharPlus K n₁ n₂ τ z t =
      cexp (2 * π * I * ((K : ℂ) + 1 / 2) * t) * c2MinQHRCharPlus K n₁ n₂ τ z 0 := by
  rw [c2MinQHRCharPlus_apply, c2MinQHRCharPlus_apply, c2MinQHRNumPlus_t_eq hK,
    c2MinQHRDenomPlus_t_eq, mul_div_mul_comm, ← Complex.exp_sub]
  congr 2; ring

/-- Explicit $t$-dependence of `c2MinQHRCharMinus`: it carries the level factor
$e^{2\pi i (K + 1/2) t}$. -/
theorem c2MinQHRCharMinus_t_eq {K : ℤ} (hK : -1 ≤ K) (n₁ n₂ : ℕ) (τ : ℍ) (z t : ℂ) :
    c2MinQHRCharMinus K n₁ n₂ τ z t =
      cexp (2 * π * I * ((K : ℂ) + 1 / 2) * t) * c2MinQHRCharMinus K n₁ n₂ τ z 0 := by
  rw [c2MinQHRCharMinus_apply, c2MinQHRCharMinus_apply, c2MinQHRNumMinus_t_eq hK,
    c2MinQHRDenomMinus_t_eq, mul_div_mul_comm, ← Complex.exp_sub]
  congr 2; ring

/-- Explicit $t$-dependence of `c2MinPrintedQHRCharPlus`: it carries the level factor
$e^{4\pi i (K + 2) t}$. -/
theorem c2MinPrintedQHRCharPlus_t_eq {K : ℤ} (hK : -1 ≤ K) (n₁ n₂ : ℕ) (τ : ℍ) (z t : ℂ) :
    c2MinPrintedQHRCharPlus K n₁ n₂ τ z t =
      cexp (4 * π * I * ((K : ℂ) + 2) * t) * c2MinPrintedQHRCharPlus K n₁ n₂ τ z 0 := by
  rw [c2MinPrintedQHRCharPlus_apply, c2MinPrintedQHRCharPlus_apply,
    c2MinPrintedQHRNumPlus_eq_cov, c2MinPrintedQHRNumPlus_eq_cov, mul_zero,
    c2MinQHRNumPlus_t_eq hK, c2MinPrintedQHRDenomPlus_t_eq, mul_div_mul_comm, ← Complex.exp_sub]
  congr 2; ring

/-- Explicit $t$-dependence of `c2MinPrintedQHRCharMinus`: it carries the level factor
$e^{4\pi i (K + 2) t}$. -/
theorem c2MinPrintedQHRCharMinus_t_eq {K : ℤ} (hK : -1 ≤ K) (n₁ n₂ : ℕ) (τ : ℍ) (z t : ℂ) :
    c2MinPrintedQHRCharMinus K n₁ n₂ τ z t =
      cexp (4 * π * I * ((K : ℂ) + 2) * t) * c2MinPrintedQHRCharMinus K n₁ n₂ τ z 0 := by
  rw [c2MinPrintedQHRCharMinus_apply, c2MinPrintedQHRCharMinus_apply,
    c2MinPrintedQHRNumMinus_eq_cov, c2MinPrintedQHRNumMinus_eq_cov, mul_zero,
    c2MinQHRNumMinus_t_eq hK, c2MinPrintedQHRDenomMinus_t_eq, mul_div_mul_comm, ← Complex.exp_sub]
  congr 2; ring

/-- Exact comparison between `c2MinPrintedQHRCharPlus` (carrying $e^{4\pi i(K+2)t}$) and the
covariant character `c2MinQHRCharPlus` (carrying $e^{2\pi i(K+1/2)t}$). -/
theorem c2MinPrintedQHRCharPlus_eq_cexp_mul {K : ℤ} (hK : -1 ≤ K) (n₁ n₂ : ℕ) (τ : ℍ)
    (z t : ℂ) :
    c2MinPrintedQHRCharPlus K n₁ n₂ τ z t =
      cexp (2 * π * I * ((K : ℂ) + 7 / 2) * t) * c2MinQHRCharPlus K n₁ n₂ τ z t := by
  have h0 : c2MinPrintedQHRCharPlus K n₁ n₂ τ z 0 = c2MinQHRCharPlus K n₁ n₂ τ z 0 := by
    rw [c2MinPrintedQHRCharPlus_apply, c2MinQHRCharPlus_apply, c2MinPrintedQHRNumPlus_eq_cov,
      mul_zero, c2MinPrintedQHRDenomPlus_eq, c2MinQHRDenomPlus_eq, mul_zero, mul_zero]
  rw [c2MinPrintedQHRCharPlus_t_eq hK, c2MinQHRCharPlus_t_eq hK, h0, ← mul_assoc,
    ← Complex.exp_add]
  congr 2; ring

/-- Exact comparison between `c2MinPrintedQHRCharMinus` (carrying $e^{4\pi i(K+2)t}$) and the
covariant character `c2MinQHRCharMinus` (carrying $e^{2\pi i(K+1/2)t}$). -/
theorem c2MinPrintedQHRCharMinus_eq_cexp_mul {K : ℤ} (hK : -1 ≤ K) (n₁ n₂ : ℕ) (τ : ℍ)
    (z t : ℂ) :
    c2MinPrintedQHRCharMinus K n₁ n₂ τ z t =
      cexp (2 * π * I * ((K : ℂ) + 7 / 2) * t) * c2MinQHRCharMinus K n₁ n₂ τ z t := by
  have h0 : c2MinPrintedQHRCharMinus K n₁ n₂ τ z 0 = c2MinQHRCharMinus K n₁ n₂ τ z 0 := by
    rw [c2MinPrintedQHRCharMinus_apply, c2MinQHRCharMinus_apply, c2MinPrintedQHRNumMinus_eq_cov,
      mul_zero, c2MinPrintedQHRDenomMinus_eq, c2MinQHRDenomMinus_eq, mul_zero, mul_zero]
  rw [c2MinPrintedQHRCharMinus_t_eq hK, c2MinQHRCharMinus_t_eq hK, h0, ← mul_assoc,
    ← Complex.exp_add]
  congr 2; ring

/-! ### 2. Proposition 5.5(1): Explicit $f$-Combination Quotient Formulas -/

/-- Proposition 5.5(1)(i) (`paper:prop:2025-1105c`): explicit $f$-combination quotient formula for
the covariant minimal QHR `+`-character `c2MinQHRCharPlus`. -/
theorem c2MinQHRCharPlus_eq_funcCombo {K : ℤ} (hK : -1 ≤ K) (n₁ n₂ : ℕ) (τ : ℍ) (z t : ℂ) :
    c2MinQHRCharPlus K n₁ n₂ τ z t =
      -(funcComboEvenPlus K (-(n₁ : ℤ) + (K + 3)) τ z (t / 2) *
          funcComboEvenMinus K (-(n₂ : ℤ) + (K + 3)) τ z (t / 2)) /
        (4 * c2MinQHRDenomPlus τ z t) := by
  rw [c2MinQHRCharPlus_apply,
    ← mul_div_mul_left _ _ (by norm_num : (4 : ℂ) ≠ 0),
    four_mul_c2MinQHRNumPlus_eq hK]

/-- Proposition 5.5(1)(ii) (`paper:prop:2025-1105c`): explicit $f$-combination quotient formula for
the covariant minimal QHR `-`-character `c2MinQHRCharMinus` when `n₁` is odd and `n₂` is even. -/
theorem c2MinQHRCharMinus_eq_funcCombo {K : ℤ} (hK : -1 ≤ K) {n₁ n₂ : ℕ}
    (hn₁odd : Odd n₁) (hn₂even : Even n₂) (τ : ℍ) (z t : ℂ) :
    c2MinQHRCharMinus K n₁ n₂ τ z t =
      -cexp (π * I / 2 * ((n₁ : ℂ) - (n₂ : ℂ))) *
        funcComboOddPlus K (-(n₁ : ℤ) + (K + 3)) τ z (t / 2) *
        funcComboEvenMinus K (-(n₂ : ℤ) + (K + 3)) τ z (t / 2) /
        (4 * c2MinQHRDenomMinus τ z t) := by
  rw [c2MinQHRCharMinus_apply,
    ← mul_div_mul_left _ _ (by norm_num : (4 : ℂ) ≠ 0),
    four_mul_c2MinQHRNumMinus_eq hK hn₁odd hn₂even]

/-- Proposition 5.5(1)(i) (`paper:prop:2025-1105c`) in printed extended-theta form (exhibiting the
exact leading minus sign relative to the printed expression). -/
theorem c2MinPrintedQHRCharPlus_eq_funcCombo_extended {K : ℤ} (hK : -1 ≤ K) (n₁ n₂ : ℕ)
    (τ : ℍ) (z t : ℂ) :
    c2MinPrintedQHRCharPlus K n₁ n₂ τ z t =
      -(funcComboEvenPlus K (-(n₁ : ℤ) + (K + 3)) τ z t *
          funcComboEvenMinus K (-(n₂ : ℤ) + (K + 3)) τ z t) /
        (4 * extendedMumfordTheta 1 1 τ (2 * z) t * extendedMumfordTheta 0 1 τ z t) := by
  rw [c2MinPrintedQHRCharPlus_apply, c2MinPrintedQHRNumPlus_eq_cov,
    c2MinPrintedQHRDenomPlus_eq_extended,
    ← mul_div_mul_left _ _ (by norm_num : (4 : ℂ) ≠ 0),
    four_mul_c2MinQHRNumPlus_eq hK,
    show 2 * t / 2 = t by ring, mul_assoc]

/-- Proposition 5.5(1)(ii) (`paper:prop:2025-1105c`) in printed extended-theta form (exhibiting the
exact leading minus sign relative to the printed expression). -/
theorem c2MinPrintedQHRCharMinus_eq_funcCombo_extended {K : ℤ} (hK : -1 ≤ K) {n₁ n₂ : ℕ}
    (hn₁odd : Odd n₁) (hn₂even : Even n₂) (τ : ℍ) (z t : ℂ) :
    c2MinPrintedQHRCharMinus K n₁ n₂ τ z t =
      -cexp (π * I / 2 * ((n₁ : ℂ) - (n₂ : ℂ))) *
        funcComboOddPlus K (-(n₁ : ℤ) + (K + 3)) τ z t *
        funcComboEvenMinus K (-(n₂ : ℤ) + (K + 3)) τ z t /
        (4 * extendedMumfordTheta 1 1 τ (2 * z) t * extendedMumfordTheta 0 0 τ z t) := by
  rw [c2MinPrintedQHRCharMinus_apply, c2MinPrintedQHRNumMinus_eq_cov,
    c2MinPrintedQHRDenomMinus_eq_extended,
    ← mul_div_mul_left _ _ (by norm_num : (4 : ℂ) ≠ 0),
    four_mul_c2MinQHRNumMinus_eq hK hn₁odd hn₂even,
    show 2 * t / 2 = t by ring]; ring

/-! ### 3. Proposition 5.5(2)–(3): Modular Transformations of Minimal QHR Characters -/

private lemma c2MinQHRCharPlus_kacSlash_zero (K : ℤ) (n₁ n₂ : ℕ) (A : SL(2, ℤ))
    (τ : ℍ) (z t : ℂ) :
    kacSlash 0 (fun w : ℂ ↦ 2 * w ^ 2) A (c2MinQHRCharPlus K n₁ n₂) τ z t =
      kacSlash 2 (fun w : ℂ ↦ 2 * w ^ 2) A (c2MinQHRNumPlus K n₁ n₂) τ z t /
        kacSlash 2 (fun w : ℂ ↦ 2 * w ^ 2) A c2MinQHRDenomPlus τ z t := by
  have hdiv := kacSlash_div 2 2 (fun w : ℂ ↦ 2 * w ^ 2) A
    (c2MinQHRNumPlus K n₁ n₂) c2MinQHRDenomPlus
  rw [sub_self] at hdiv
  have hfun : c2MinQHRCharPlus K n₁ n₂ = c2MinQHRNumPlus K n₁ n₂ / c2MinQHRDenomPlus := by
    ext τ' z' t'; exact c2MinQHRCharPlus_apply K n₁ n₂ τ' z' t'
  rw [hfun, hdiv]; rfl

private lemma c2MinQHRCharMinus_kacSlash_zero (K : ℤ) (n₁ n₂ : ℕ) (A : SL(2, ℤ))
    (τ : ℍ) (z t : ℂ) :
    kacSlash 0 (fun w : ℂ ↦ 2 * w ^ 2) A (c2MinQHRCharMinus K n₁ n₂) τ z t =
      kacSlash 2 (fun w : ℂ ↦ 2 * w ^ 2) A (c2MinQHRNumMinus K n₁ n₂) τ z t /
        kacSlash 2 (fun w : ℂ ↦ 2 * w ^ 2) A c2MinQHRDenomMinus τ z t := by
  have hdiv := kacSlash_div 2 2 (fun w : ℂ ↦ 2 * w ^ 2) A
    (c2MinQHRNumMinus K n₁ n₂) c2MinQHRDenomMinus
  rw [sub_self] at hdiv
  have hfun : c2MinQHRCharMinus K n₁ n₂ = c2MinQHRNumMinus K n₁ n₂ / c2MinQHRDenomMinus := by
    ext τ' z' t'; exact c2MinQHRCharMinus_apply K n₁ n₂ τ' z' t'
  rw [hfun, hdiv]; rfl

/-- Proposition 5.5(2)(i) (`paper:prop:2025-1105c`): $ST^2S$-transformation of `c2MinQHRCharPlus`
at weight $\ell = 0$ and $Q(z) = 2 z^2$ for odd $K \ge -1$, odd $n_1$, and even $n_2$. -/
theorem c2MinQHRCharPlus_kacSlash_ST2S {K : ℤ} (hK : -1 ≤ K) (hKodd : Odd K)
    {n₁ n₂ : ℕ} (hn₁odd : Odd n₁) (hn₂even : Even n₂) (τ : ℍ) (z t : ℂ) :
    kacSlash 0 (fun w : ℂ ↦ 2 * w ^ 2) ModularGroup.ST2S (c2MinQHRCharPlus K n₁ n₂) τ z t =
      (kacGaussSum (2 * (K + 3).toNat) / (4 * ((K : ℂ) + 3))) ^ 2 *
        ∑ k₁ ∈ (Finset.Ioo 0 (2 * (K + 3).toNat)).filter (fun k : ℕ ↦ Odd k),
          ∑ k₂ ∈ (Finset.Ioo 0 (2 * (K + 3).toNat)).filter (fun k : ℕ ↦ Even k),
            (-1 : ℂ) ^ (((n₁ : ℤ) + (n₂ : ℤ) + (k₁ : ℤ) + (k₂ : ℤ)) / 2) *
              (cexp (-π * I * ((n₁ : ℂ) + (k₁ : ℂ)) ^ 2 / (8 * ((K : ℂ) + 3))) +
                cexp (-π * I * ((n₁ : ℂ) - (k₁ : ℂ)) ^ 2 / (8 * ((K : ℂ) + 3)))) *
              (cexp (-π * I * ((n₂ : ℂ) + (k₂ : ℂ)) ^ 2 / (8 * ((K : ℂ) + 3))) -
                cexp (-π * I * ((n₂ : ℂ) - (k₂ : ℂ)) ^ 2 / (8 * ((K : ℂ) + 3)))) *
              c2MinQHRCharPlus K k₁ k₂ τ z t := by
  rw [c2MinQHRCharPlus_kacSlash_zero,
    c2MinQHRNumPlus_kacSlash_ST2S hK hKodd hn₁odd hn₂even,
    c2MinQHRDenomPlus_kacSlash_ST2S, neg_mul, neg_div_neg_eq, mul_div_assoc]
  congr 1
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
  rw [mul_div_assoc, c2MinQHRCharPlus_apply]

/-- Proposition 5.5(2)(ii) (`paper:prop:2025-1105c`): $ST^2S$-transformation of `c2MinQHRCharMinus`
at weight $\ell = 0$ and $Q(z) = 2 z^2$ for odd $K \ge -1$, odd $n_1$, and even $n_2$ (with the
exact minus sign in the $(n_1, k_1)$ exponential difference). -/
theorem c2MinQHRCharMinus_kacSlash_ST2S {K : ℤ} (hK : -1 ≤ K) (hKodd : Odd K)
    {n₁ n₂ : ℕ} (hn₁odd : Odd n₁) (hn₂even : Even n₂) (τ : ℍ) (z t : ℂ) :
    kacSlash 0 (fun w : ℂ ↦ 2 * w ^ 2) ModularGroup.ST2S (c2MinQHRCharMinus K n₁ n₂) τ z t =
      -I * (kacGaussSum (2 * (K + 3).toNat) / (4 * ((K : ℂ) + 3))) ^ 2 *
        ∑ k₁ ∈ (Finset.Ioo 0 (2 * (K + 3).toNat)).filter (fun k : ℕ ↦ Odd k),
          ∑ k₂ ∈ (Finset.Ioo 0 (2 * (K + 3).toNat)).filter (fun k : ℕ ↦ Even k),
            (cexp (-π * I * ((n₁ : ℂ) + (k₁ : ℂ)) ^ 2 / (8 * ((K : ℂ) + 3))) -
              cexp (-π * I * ((n₁ : ℂ) - (k₁ : ℂ)) ^ 2 / (8 * ((K : ℂ) + 3)))) *
            (cexp (-π * I * ((n₂ : ℂ) + (k₂ : ℂ)) ^ 2 / (8 * ((K : ℂ) + 3))) -
              cexp (-π * I * ((n₂ : ℂ) - (k₂ : ℂ)) ^ 2 / (8 * ((K : ℂ) + 3)))) *
            c2MinQHRCharMinus K k₁ k₂ τ z t := by
  rw [c2MinQHRCharMinus_kacSlash_zero,
    c2MinQHRNumMinus_kacSlash_ST2S hK hKodd hn₁odd hn₂even,
    c2MinQHRDenomMinus_kacSlash_ST2S, mul_div_mul_comm]
  have hdivI :
      (kacGaussSum (2 * (K + 3).toNat) / (4 * ((K : ℂ) + 3))) ^ 2 / I =
        -I * (kacGaussSum (2 * (K + 3).toNat) / (4 * ((K : ℂ) + 3))) ^ 2 := by
    rw [div_I]; ring
  rw [hdivI]
  congr 1
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
  rw [mul_div_assoc, c2MinQHRCharMinus_apply]

/-- Proposition 5.5(3)(i) (`paper:prop:2025-1105c`): $T$-transformation of `c2MinQHRCharPlus` at
weight $\ell = 0$ and $Q(z) = 2 z^2$ for odd $K \ge -1$, odd $n_1$, and even $n_2$. -/
theorem c2MinQHRCharPlus_kacSlash_T {K : ℤ} (hK : -1 ≤ K) (hKodd : Odd K)
    {n₁ n₂ : ℕ} (hn₁odd : Odd n₁) (hn₂even : Even n₂) (τ : ℍ) (z t : ℂ) :
    kacSlash 0 (fun w : ℂ ↦ 2 * w ^ 2) ModularGroup.T (c2MinQHRCharPlus K n₁ n₂) τ z t =
      -cexp (-π * I / 4) * (-1 : ℂ) ^ ((K + 3) / 2) *
        cexp (π * I * ((n₁ : ℂ) ^ 2 + (n₂ : ℂ) ^ 2) / (4 * ((K : ℂ) + 3))) *
        c2MinQHRCharMinus K n₁ n₂ τ z t := by
  rw [c2MinQHRCharPlus_kacSlash_zero,
    c2MinQHRNumPlus_kacSlash_T hK hKodd hn₁odd hn₂even,
    c2MinQHRDenomPlus_kacSlash_T, mul_div_mul_comm, ← c2MinQHRCharMinus_apply]
  congr 1
  have hinv : (1 : ℂ) / cexp (π * I / 4) = cexp (-π * I / 4) := by
    rw [one_div, ← Complex.exp_neg]; congr 1; ring
  rw [div_eq_mul_one_div, hinv]; ring

/-- Proposition 5.5(3)(ii) (`paper:prop:2025-1105c`): $T$-transformation of `c2MinQHRCharMinus` at
weight $\ell = 0$ and $Q(z) = 2 z^2$ for odd $K \ge -1$, odd $n_1$, and even $n_2$. -/
theorem c2MinQHRCharMinus_kacSlash_T {K : ℤ} (hK : -1 ≤ K) (hKodd : Odd K)
    {n₁ n₂ : ℕ} (hn₁odd : Odd n₁) (hn₂even : Even n₂) (τ : ℍ) (z t : ℂ) :
    kacSlash 0 (fun w : ℂ ↦ 2 * w ^ 2) ModularGroup.T (c2MinQHRCharMinus K n₁ n₂) τ z t =
      cexp (-π * I / 4) * (-1 : ℂ) ^ ((K + 3) / 2) *
        cexp (π * I * ((n₁ : ℂ) ^ 2 + (n₂ : ℂ) ^ 2) / (4 * ((K : ℂ) + 3))) *
        c2MinQHRCharPlus K n₁ n₂ τ z t := by
  rw [c2MinQHRCharMinus_kacSlash_zero,
    c2MinQHRNumMinus_kacSlash_T hK hKodd hn₁odd hn₂even,
    c2MinQHRDenomMinus_kacSlash_T, mul_div_mul_comm, ← c2MinQHRCharPlus_apply]
  congr 1
  have hinv : (1 : ℂ) / cexp (π * I / 4) = cexp (-π * I / 4) := by
    rw [one_div, ← Complex.exp_neg]; congr 1; ring
  rw [div_eq_mul_one_div, hinv]; ring

/-! ### 4. Main Theorem 2: $\Gamma_0(2)$-Invariance of the Minimal QHR Character Space -/

/-- The finite index set of pairs `(n₁, n₂)` with `n₁` odd and `n₂` even parametrizing the
admissible $C_2^{(1)}$-weights in $P_K^+(S_{(1)}^\vee)$ appearing in Proposition 5.5. -/
abbrev OddEvenAdmissibleIndex (K : ℤ) : Type :=
  {p : ℕ × ℕ // 0 < p.1 ∧ 0 < p.2 ∧ p.1 < 2 * (K + 3).toNat ∧
    p.2 < 2 * (K + 3).toNat ∧ Odd p.1 ∧ Even p.2}

/-- Finiteness of `OddEvenAdmissibleIndex K`, witnessed by injection into
`Fin (2 * (K + 3).toNat) × Fin (2 * (K + 3).toNat)`. -/
local instance instFiniteOddEvenAdmissibleIndex (K : ℤ) : Finite (OddEvenAdmissibleIndex K) := by
  let f : OddEvenAdmissibleIndex K → Fin (2 * (K + 3).toNat) × Fin (2 * (K + 3).toNat) :=
    fun p ↦ (⟨p.1.1, p.2.2.2.1⟩, ⟨p.1.2, p.2.2.2.2.1⟩)
  refine Finite.of_injective f ?_
  intro p q h
  have h1 : p.1.1 = q.1.1 := congrArg (fun x ↦ x.1.val) h
  have h2 : p.1.2 = q.1.2 := congrArg (fun x ↦ x.2.val) h
  exact Subtype.ext (Prod.ext h1 h2)

/-- The $\mathbb{C}$-linear span of the minimal QHR characters `c2MinQHRCharPlus` and
`c2MinQHRCharMinus` over admissible weights $\Lambda^{[K]}_{n_1,n_2} \in P_K^+(S_{(1)}^\vee)$ with
`n₁` odd and `n₂` even. -/
def c2MinQHRCharSpan (K : ℤ) : Submodule ℂ (ℍ → ℂ → ℂ → ℂ) :=
  Submodule.span ℂ {F | ∃ n₁ n₂ : ℕ,
    admissibleWeight (K : ℚ) n₁ n₂ ∈ admissibleWeightSet 1 (K : ℚ) ∧
      Odd n₁ ∧ Even n₂ ∧
      (F = c2MinQHRCharPlus K n₁ n₂ ∨ F = c2MinQHRCharMinus K n₁ n₂)}

/-- Definitional expansion of `c2MinQHRCharSpan`. -/
theorem c2MinQHRCharSpan_def (K : ℤ) :
    c2MinQHRCharSpan K =
      Submodule.span ℂ {F | ∃ n₁ n₂ : ℕ,
        admissibleWeight (K : ℚ) n₁ n₂ ∈ admissibleWeightSet 1 (K : ℚ) ∧
          Odd n₁ ∧ Even n₂ ∧
          (F = c2MinQHRCharPlus K n₁ n₂ ∨ F = c2MinQHRCharMinus K n₁ n₂)} := by rfl

/-- Any `+`-character `c2MinQHRCharPlus K n₁ n₂` with admissible weight and `n₁` odd, `n₂` even
belongs to `c2MinQHRCharSpan K`. -/
theorem c2MinQHRCharPlus_mem_span {K : ℤ} {n₁ n₂ : ℕ}
    (h : admissibleWeight (K : ℚ) n₁ n₂ ∈ admissibleWeightSet 1 (K : ℚ))
    (hn₁odd : Odd n₁) (hn₂even : Even n₂) :
    c2MinQHRCharPlus K n₁ n₂ ∈ c2MinQHRCharSpan K :=
  Submodule.subset_span ⟨n₁, n₂, h, hn₁odd, hn₂even, Or.inl rfl⟩

/-- Any `-`-character `c2MinQHRCharMinus K n₁ n₂` with admissible weight and `n₁` odd, `n₂` even
belongs to `c2MinQHRCharSpan K`. -/
theorem c2MinQHRCharMinus_mem_span {K : ℤ} {n₁ n₂ : ℕ}
    (h : admissibleWeight (K : ℚ) n₁ n₂ ∈ admissibleWeightSet 1 (K : ℚ))
    (hn₁odd : Odd n₁) (hn₂even : Even n₂) :
    c2MinQHRCharMinus K n₁ n₂ ∈ c2MinQHRCharSpan K :=
  Submodule.subset_span ⟨n₁, n₂, h, hn₁odd, hn₂even, Or.inr rfl⟩

private def minQHRGen (K : ℤ) (q : OddEvenAdmissibleIndex K × Bool) : ℍ → ℂ → ℂ → ℂ :=
  if q.2 then c2MinQHRCharPlus K q.1.1.1 q.1.1.2 else c2MinQHRCharMinus K q.1.1.1 q.1.1.2

private lemma c2MinQHRCharSpan_eq_range {K : ℤ} (hK : -1 ≤ K) :
    c2MinQHRCharSpan K = Submodule.span ℂ (Set.range (minQHRGen K)) := by
  rw [c2MinQHRCharSpan_def]
  congr 1
  ext F
  simp only [Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · rintro ⟨n₁, n₂, hmem, hn₁odd, hn₂even, rfl | rfl⟩
    · rw [mem_admissibleWeightSet_one_iff hK] at hmem
      obtain ⟨m₁, m₂, hm₁, hm₂, hlt₁, hlt₂, _, heq⟩ := hmem
      obtain ⟨rfl, rfl⟩ := admissibleWeight_injective (K : ℚ) heq
      exact ⟨(⟨(n₁, n₂), hm₁, hm₂, hlt₁, hlt₂, hn₁odd, hn₂even⟩, true), rfl⟩
    · rw [mem_admissibleWeightSet_one_iff hK] at hmem
      obtain ⟨m₁, m₂, hm₁, hm₂, hlt₁, hlt₂, _, heq⟩ := hmem
      obtain ⟨rfl, rfl⟩ := admissibleWeight_injective (K : ℚ) heq
      exact ⟨(⟨(n₁, n₂), hm₁, hm₂, hlt₁, hlt₂, hn₁odd, hn₂even⟩, false), rfl⟩
  · rintro ⟨⟨⟨⟨n₁, n₂⟩, hn₁, hn₂, hlt₁, hlt₂, hn₁odd, hn₂even⟩, b⟩, rfl⟩
    have hpar : n₁ % 2 ≠ n₂ % 2 := by
      have h1 : n₁ % 2 = 1 := Nat.odd_iff.mp hn₁odd
      have h2 : n₂ % 2 = 0 := Nat.even_iff.mp hn₂even
      omega
    have hmem : admissibleWeight (K : ℚ) n₁ n₂ ∈ admissibleWeightSet 1 (K : ℚ) := by
      rw [mem_admissibleWeightSet_one_iff hK]
      exact ⟨n₁, n₂, hn₁, hn₂, hlt₁, hlt₂, hpar, rfl⟩
    cases b
    · exact ⟨n₁, n₂, hmem, hn₁odd, hn₂even, Or.inr rfl⟩
    · exact ⟨n₁, n₂, hmem, hn₁odd, hn₂even, Or.inl rfl⟩

/-- Finite-dimensionality of `c2MinQHRCharSpan K` for integer level $K \ge -1$. -/
theorem finiteDimensional_c2MinQHRCharSpan {K : ℤ} (hK : -1 ≤ K) :
    FiniteDimensional ℂ (c2MinQHRCharSpan K) := by
  rw [c2MinQHRCharSpan_eq_range hK]
  exact FiniteDimensional.span_of_finite ℂ (Set.finite_range _)

private lemma two_mul_sq_smul (c w : ℂ) : 2 * (c • w) ^ 2 = c ^ 2 * (2 * w ^ 2) := by
  simp only [smul_eq_mul]; ring

/-- Main Theorem 2 (Proposition 5.5): For odd integer level $K \ge -1$, the finite-dimensional
space `c2MinQHRCharSpan K` spanned by the minimal QHR characters
$\overset{w}{\mathrm{ch}}{}^{(\pm)}_{H(\Lambda^{[K]}_{n_1,n_2})}$ ($n_1$ odd, $n_2$ even) is
invariant under the full congruence subgroup $\Gamma_0(2)$ via the weight-$0$ Kac slash action
with quadratic form $Q(z) = 2 z^2$. -/
theorem c2MinQHRCharSpan_gamma0Two_invariant {K : ℤ} (hK : -1 ≤ K) (hKodd : Odd K)
    {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 2)
    {F : ℍ → ℂ → ℂ → ℂ} (hF : F ∈ c2MinQHRCharSpan K) :
    kacSlash 0 (fun w : ℂ ↦ 2 * w ^ 2) γ F ∈ c2MinQHRCharSpan K := by
  rw [c2MinQHRCharSpan_eq_range hK] at hF ⊢
  refine kacSlash_zero_gamma0Two_invariant_of_span two_mul_sq_smul (minQHRGen K) ?_ ?_ hγ hF
  · rintro ⟨p, b⟩
    have hn₁odd : Odd p.1.1 := p.2.2.2.2.2.1
    have hn₂even : Even p.1.2 := p.2.2.2.2.2.2
    cases b
    · have hEq : kacSlash 0 (fun w : ℂ ↦ 2 * w ^ 2) ModularGroup.T (minQHRGen K (p, false)) =
          (cexp (-π * I / 4) * (-1 : ℂ) ^ ((K + 3) / 2) *
            cexp (π * I * ((p.1.1 : ℂ) ^ 2 + (p.1.2 : ℂ) ^ 2) / (4 * ((K : ℂ) + 3)))) •
            minQHRGen K (p, true) := by
        ext τ z t
        simpa [minQHRGen, Pi.smul_apply, smul_eq_mul] using
          c2MinQHRCharMinus_kacSlash_T hK hKodd hn₁odd hn₂even τ z t
      rw [hEq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(p, true), rfl⟩)
    · have hEq : kacSlash 0 (fun w : ℂ ↦ 2 * w ^ 2) ModularGroup.T (minQHRGen K (p, true)) =
          (-cexp (-π * I / 4) * (-1 : ℂ) ^ ((K + 3) / 2) *
            cexp (π * I * ((p.1.1 : ℂ) ^ 2 + (p.1.2 : ℂ) ^ 2) / (4 * ((K : ℂ) + 3)))) •
            minQHRGen K (p, false) := by
        ext τ z t
        simpa [minQHRGen, Pi.smul_apply, smul_eq_mul] using
          c2MinQHRCharPlus_kacSlash_T hK hKodd hn₁odd hn₂even τ z t
      rw [hEq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(p, false), rfl⟩)
  · rintro ⟨p, b⟩
    have hn₁odd : Odd p.1.1 := p.2.2.2.2.2.1
    have hn₂even : Even p.1.2 := p.2.2.2.2.2.2
    set m : ℕ := 2 * (K + 3).toNat
    set S₁ := (Finset.Ioo 0 m).filter (fun k : ℕ ↦ Odd k)
    set S₂ := (Finset.Ioo 0 m).filter (fun k : ℕ ↦ Even k)
    cases b
    · have hEq :
          kacSlash 0 (fun w : ℂ ↦ 2 * w ^ 2) ModularGroup.ST2S (minQHRGen K (p, false)) =
            (-I * (kacGaussSum m / (4 * ((K : ℂ) + 3))) ^ 2) •
              ∑ k₁ ∈ S₁, ∑ k₂ ∈ S₂,
                ((cexp (-π * I * ((p.1.1 : ℂ) + (k₁ : ℂ)) ^ 2 / (8 * ((K : ℂ) + 3))) -
                    cexp (-π * I * ((p.1.1 : ℂ) - (k₁ : ℂ)) ^ 2 / (8 * ((K : ℂ) + 3)))) *
                  (cexp (-π * I * ((p.1.2 : ℂ) + (k₂ : ℂ)) ^ 2 / (8 * ((K : ℂ) + 3))) -
                    cexp (-π * I * ((p.1.2 : ℂ) - (k₂ : ℂ)) ^ 2 / (8 * ((K : ℂ) + 3))))) •
                  c2MinQHRCharMinus K k₁ k₂ := by
        ext τ z t
        simpa [minQHRGen, S₁, S₂, m, Pi.smul_apply, smul_eq_mul, Finset.sum_apply] using
          c2MinQHRCharMinus_kacSlash_ST2S hK hKodd hn₁odd hn₂even τ z t
      rw [hEq]
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k₁ hk₁ ↦
        Submodule.sum_mem _ fun k₂ hk₂ ↦ Submodule.smul_mem _ _ ?_)
      simp only [S₁, S₂, Finset.mem_filter, Finset.mem_Ioo] at hk₁ hk₂
      exact Submodule.subset_span
        ⟨(⟨(k₁, k₂), hk₁.1.1, hk₂.1.1, hk₁.1.2, hk₂.1.2, hk₁.2, hk₂.2⟩, false), rfl⟩
    · have hEq :
          kacSlash 0 (fun w : ℂ ↦ 2 * w ^ 2) ModularGroup.ST2S (minQHRGen K (p, true)) =
            ((kacGaussSum m / (4 * ((K : ℂ) + 3))) ^ 2) •
              ∑ k₁ ∈ S₁, ∑ k₂ ∈ S₂,
                ((-1 : ℂ) ^ (((p.1.1 : ℤ) + (p.1.2 : ℤ) + (k₁ : ℤ) + (k₂ : ℤ)) / 2) *
                  (cexp (-π * I * ((p.1.1 : ℂ) + (k₁ : ℂ)) ^ 2 / (8 * ((K : ℂ) + 3))) +
                    cexp (-π * I * ((p.1.1 : ℂ) - (k₁ : ℂ)) ^ 2 / (8 * ((K : ℂ) + 3)))) *
                  (cexp (-π * I * ((p.1.2 : ℂ) + (k₂ : ℂ)) ^ 2 / (8 * ((K : ℂ) + 3))) -
                    cexp (-π * I * ((p.1.2 : ℂ) - (k₂ : ℂ)) ^ 2 / (8 * ((K : ℂ) + 3))))) •
                  c2MinQHRCharPlus K k₁ k₂ := by
        ext τ z t
        simpa [minQHRGen, S₁, S₂, m, Pi.smul_apply, smul_eq_mul, Finset.sum_apply] using
          c2MinQHRCharPlus_kacSlash_ST2S hK hKodd hn₁odd hn₂even τ z t
      rw [hEq]
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k₁ hk₁ ↦
        Submodule.sum_mem _ fun k₂ hk₂ ↦ Submodule.smul_mem _ _ ?_)
      simp only [S₁, S₂, Finset.mem_filter, Finset.mem_Ioo] at hk₁ hk₂
      exact Submodule.subset_span
        ⟨(⟨(k₁, k₂), hk₁.1.1, hk₂.1.1, hk₁.1.2, hk₂.1.2, hk₁.2, hk₂.2⟩, true), rfl⟩

/-- Non-vacuity and joint-satisfiability witness for Proposition 5.5 and Main Theorem 2:
at $K = -1$, $(n_1, n_2) = (1, 2)$, and $(\tau, z, t) = (i, 1/4, 0)$, all hypotheses hold
simultaneously and both minimal QHR denominators are nonzero. -/
theorem c2MinQHR_nonvacuity_witness :
    (-1 : ℤ) ≤ -1 ∧ Odd (-1 : ℤ) ∧
      admissibleWeight (-1 : ℚ) 1 2 ∈ admissibleWeightSet 1 (-1 : ℚ) ∧
      Odd (1 : ℕ) ∧ Even (2 : ℕ) ∧
      c2MinQHRDenomPlus UpperHalfPlane.I (1 / 4) 0 ≠ 0 ∧
      c2MinQHRDenomMinus UpperHalfPlane.I (1 / 4) 0 ≠ 0 := by
  refine ⟨le_refl _, ⟨-1, by norm_num⟩, ?_, odd_one, ⟨1, by norm_num⟩,
    c2MinQHRDenomPlus_ne_zero_witness, c2MinQHRDenomMinus_ne_zero_witness⟩
  have hmem := (mem_admissibleWeightSet_one_iff (K := -1) (le_refl _)
    (admissibleWeight (-1 : ℚ) 1 2)).mpr
  refine hmem ⟨1, 2, by omega, by omega, by decide, by decide, by decide, ?_⟩
  norm_num

end Papers.arxiv_2512_10556

end
