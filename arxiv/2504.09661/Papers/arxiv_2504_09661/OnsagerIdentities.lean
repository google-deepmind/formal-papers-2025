module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oğuz Alp Ağırbaş, Anıl Ata, Eren Demirci,
   Ilmar Gahramanov, Tuğba Hırlı, R. Semih Kanber, Ahmet Berk Kavruk, Mustafa Mullahasanoğlu,
   Zehra Özcan, Cansu Özdemir, Irmak Özgüç, Sinan Ulaş Öztürk, Uveys Turhan, Ali Mert T. Yetkin,
   Yunus Emre Yıldırım, Reyhan Yumuşak, "Ising 100: review of solutions", arXiv:2504.09661 (v1),
   https://arxiv.org/abs/2504.09661. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Kramers–Wannier Duality, Onsager Free Energy, and Hyperbolic–Trigonometric Products

Shared analytic and algebraic identities used across multiple solution methods of
"Ising 100: review of solutions" (`arXiv:2504.09661v1`).

## Main declarations
- `dualCoupling`, `tanh_pos_of_pos`, `abs_tanh_lt_one`, `dualCoupling_pos`,
  `exp_neg_two_dualCoupling`, `tanh_dualCoupling`, `dualCoupling_involutive`,
  `sinh_two_mul_dualCoupling`, `cosh_two_eq_tanh`, `sinh_two_eq_tanh`,
  `cosh_two_mul_dualCoupling_eq`, `sinh_two_mul_dualCoupling_eq`:
  Kramers–Wannier duality relations and hyperbolic/$\tanh$ identities.
- `criticalCoupling`, `sinh_two_criticalCoupling`, `dualCoupling_criticalCoupling`,
  `tanh_criticalCoupling`:
  exact isotropic critical point $\sinh(2H_c) = 1 \iff \tanh H_c = \sqrt{2} - 1$.
- `onsagerIntegrandTanh`, `onsagerIntegrandHyp`, `onsagerIntegrandHyp_eq_tanh`,
  `onsagerIntegrandHyp_nonneg`, `onsagerIntegrandHyp_pos_of_ne_critical`,
  `onsagerFreeEnergy`, `onsagerFreeEnergy_eq_tanh`:
  Onsager 2D Ising free-energy kernel and equivalence of hyperbolic and $\tanh$ forms.
- `prod_cosh_sub_cos_even`, `prod_cosh_sub_cos_odd`, `cosh_mul_eq_prod`:
  hyperbolic–trigonometric product factorizations used in Kac–Ward, Potts–Ward, and Kaufman.

## Source correspondence
- Section 2 (`chapter:2`, eqs. 268–284, 298, 600), Section 3 (`chapter:3`, eqs. 2077–2088),
  Section 6 (`chapter:6.5`, eqs. 3849, 4614), Section 8 (`chapter:7`, eqs. 5810, 6354–6377)
  of `arXiv:2504.09661v1`.

## Formalization notes
None in this module; section-specific discrepancies are documented in
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2504_09661

open Real Complex

/-! ### 1. Kramers–Wannier Duality & Critical Coupling -/

/-- The Kramers–Wannier dual coupling $K^* = -\frac{1}{2} \ln(\tanh K)$ for $K > 0$, satisfying
$e^{-2K} = \tanh K^*$ and $\sinh(2K) \sinh(2K^*) = 1$. -/
noncomputable def dualCoupling (K : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * Real.log (Real.tanh K)

/-- Definitional formula for `dualCoupling`. -/
theorem dualCoupling_def (K : ℝ) :
    dualCoupling K = -(1 / 2 : ℝ) * Real.log (Real.tanh K) := by
  rfl

/-- For $K > 0$, $\tanh K > 0$. -/
theorem tanh_pos_of_pos {K : ℝ} (hK : 0 < K) : 0 < Real.tanh K := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr hK) (Real.cosh_pos K)

/-- For all $K \in \mathbb{R}$, $|\tanh K| < 1$. -/
theorem abs_tanh_lt_one (K : ℝ) : |Real.tanh K| < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos K),
    div_lt_one (Real.cosh_pos K), abs_lt]
  have hc := Real.cosh_pos K
  have hsq := Real.cosh_sq_sub_sinh_sq K
  constructor <;> nlinarith

/-- For $K > 0$, the dual coupling is positive. -/
theorem dualCoupling_pos {K : ℝ} (hK : 0 < K) : 0 < dualCoupling K := by
  rw [dualCoupling_def]
  have ht0 : 0 < Real.tanh K := tanh_pos_of_pos hK
  have ht1 : Real.tanh K < 1 := (abs_lt.mp (abs_tanh_lt_one K)).2
  have hlog : Real.log (Real.tanh K) < 0 := Real.log_neg ht0 ht1
  linarith

/-- For $K > 0$, $\exp(-2 K^*) = \tanh K$. -/
theorem exp_neg_two_dualCoupling {K : ℝ} (hK : 0 < K) :
    Real.exp (-2 * dualCoupling K) = Real.tanh K := by
  rw [dualCoupling_def]
  have h1 : -2 * (-(1 / 2 : ℝ) * Real.log (Real.tanh K)) = Real.log (Real.tanh K) := by ring
  rw [h1, Real.exp_log (tanh_pos_of_pos hK)]

/-- For $K > 0$, $\tanh K^* = \exp(-2K)$. -/
theorem tanh_dualCoupling {K : ℝ} (hK : 0 < K) :
    Real.tanh (dualCoupling K) = Real.exp (-2 * K) := by
  have he : Real.exp (2 * dualCoupling K) = (Real.tanh K)⁻¹ := by
    rw [show 2 * dualCoupling K = -(-2 * dualCoupling K) by ring, Real.exp_neg,
      exp_neg_two_dualCoupling hK]
  have hte : ∀ x : ℝ, Real.tanh x = (Real.exp (2 * x) - 1) / (Real.exp (2 * x) + 1) := by
    intro x
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have hpos : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
    have h2 : Real.exp (2 * x) = Real.exp x * Real.exp x := by rw [two_mul, Real.exp_add]
    rw [h2, Real.exp_neg]
    field_simp [hpos]
  rw [hte (dualCoupling K), he, hte K]
  have h1 : Real.exp (2 * K) - 1 ≠ 0 := by
    have : 1 < Real.exp (2 * K) := Real.one_lt_exp_iff.mpr (by linarith)
    linarith
  have h2 : Real.exp (2 * K) + 1 ≠ 0 := by positivity
  rw [show -2 * K = -(2 * K) by ring, Real.exp_neg]
  field_simp [h1, h2]
  ring

/-- Kramers–Wannier duality is an involution on $(0, \infty)$. -/
theorem dualCoupling_involutive {K : ℝ} (hK : 0 < K) :
    dualCoupling (dualCoupling K) = K := by
  rw [dualCoupling_def, tanh_dualCoupling hK, Real.log_exp]
  ring

/-- For $K > 0$, $\sinh(2K) \sinh(2K^*) = 1$. -/
theorem sinh_two_mul_dualCoupling {K : ℝ} (hK : 0 < K) :
    Real.sinh (2 * K) * Real.sinh (2 * dualCoupling K) = 1 := by
  have he : Real.exp (2 * dualCoupling K) = (Real.tanh K)⁻¹ := by
    rw [show 2 * dualCoupling K = -(-2 * dualCoupling K) by ring, Real.exp_neg,
      exp_neg_two_dualCoupling hK]
  rw [Real.sinh_eq (2 * dualCoupling K), show -(2 * dualCoupling K) = -2 * dualCoupling K by ring,
    exp_neg_two_dualCoupling hK, he, Real.sinh_two_mul, Real.tanh_eq_sinh_div_cosh]
  have hs : Real.sinh K ≠ 0 := (Real.sinh_pos_iff.mpr hK).ne'
  have hc : Real.cosh K ≠ 0 := (Real.cosh_pos K).ne'
  field_simp [hs, hc]
  nlinarith [Real.cosh_sq_sub_sinh_sq K]

/-- Hyperbolic double-angle formula $\cosh(2K) = \frac{1 + \tanh^2 K}{1 - \tanh^2 K}$. -/
theorem cosh_two_eq_tanh (K : ℝ) :
    Real.cosh (2 * K) = (1 + Real.tanh K ^ 2) / (1 - Real.tanh K ^ 2) := by
  have hc : Real.cosh K ≠ 0 := (Real.cosh_pos K).ne'
  have hsub : 1 - Real.tanh K ^ 2 ≠ 0 := by
    have hlt := abs_lt.mp (abs_tanh_lt_one K)
    nlinarith
  rw [Real.cosh_two_mul, Real.tanh_eq_sinh_div_cosh]
  field_simp [hc, hsub]
  nlinarith [Real.cosh_sq_sub_sinh_sq K]

/-- Hyperbolic double-angle formula $\sinh(2K) = \frac{2 \tanh K}{1 - \tanh^2 K}$. -/
theorem sinh_two_eq_tanh (K : ℝ) :
    Real.sinh (2 * K) = 2 * Real.tanh K / (1 - Real.tanh K ^ 2) := by
  have hc : Real.cosh K ≠ 0 := (Real.cosh_pos K).ne'
  have hsub : 1 - Real.tanh K ^ 2 ≠ 0 := by
    have hlt := abs_lt.mp (abs_tanh_lt_one K)
    nlinarith
  rw [Real.sinh_two_mul, Real.tanh_eq_sinh_div_cosh]
  field_simp [hc, hsub]
  have h1 : Real.cosh K ^ 2 = Real.sinh K ^ 2 + 1 := by
    linarith [Real.cosh_sq_sub_sinh_sq K]
  rw [h1]
  ring

/-- Dual-coupling formula $\cosh(2K^*) = \frac{1 + \tanh^2 K}{2 \tanh K}$ for $K > 0$. -/
theorem cosh_two_mul_dualCoupling_eq {K : ℝ} (hK : 0 < K) :
    Real.cosh (2 * dualCoupling K) = (1 + Real.tanh K ^ 2) / (2 * Real.tanh K) := by
  have ht : Real.tanh K ≠ 0 := (tanh_pos_of_pos hK).ne'
  have he : Real.exp (2 * dualCoupling K) = (Real.tanh K)⁻¹ := by
    rw [show 2 * dualCoupling K = -(-2 * dualCoupling K) by ring, Real.exp_neg,
      exp_neg_two_dualCoupling hK]
  rw [Real.cosh_eq, show -(2 * dualCoupling K) = -2 * dualCoupling K by ring,
    exp_neg_two_dualCoupling hK, he]
  field_simp [ht]

/-- Dual-coupling formula $\sinh(2K^*) = \frac{1 - \tanh^2 K}{2 \tanh K}$ for $K > 0$. -/
theorem sinh_two_mul_dualCoupling_eq {K : ℝ} (hK : 0 < K) :
    Real.sinh (2 * dualCoupling K) = (1 - Real.tanh K ^ 2) / (2 * Real.tanh K) := by
  have ht : Real.tanh K ≠ 0 := (tanh_pos_of_pos hK).ne'
  have he : Real.exp (2 * dualCoupling K) = (Real.tanh K)⁻¹ := by
    rw [show 2 * dualCoupling K = -(-2 * dualCoupling K) by ring, Real.exp_neg,
      exp_neg_two_dualCoupling hK]
  rw [Real.sinh_eq, show -(2 * dualCoupling K) = -2 * dualCoupling K by ring,
    exp_neg_two_dualCoupling hK, he]
  field_simp [ht]

/-- The Onsager critical coupling $H_c = \frac{1}{2} \ln(1 + \sqrt{2})$ of the isotropic 2D square
lattice Ising model. -/
noncomputable def criticalCoupling : ℝ :=
  (1 / 2 : ℝ) * Real.log (1 + Real.sqrt 2)

/-- Definitional formula for `criticalCoupling`. -/
theorem criticalCoupling_def : criticalCoupling = (1 / 2 : ℝ) * Real.log (1 + Real.sqrt 2) := by
  rfl

/-- Positivity of the critical coupling $H_c > 0$. -/
theorem criticalCoupling_pos : 0 < criticalCoupling := by
  rw [criticalCoupling_def]
  have h1 : (1 : ℝ) < 1 + Real.sqrt 2 := by
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  linarith [Real.log_pos h1]

/-- Onsager's critical-point equation $\sinh(2 H_c) = 1$. -/
theorem sinh_two_criticalCoupling : Real.sinh (2 * criticalCoupling) = 1 := by
  rw [criticalCoupling_def, show 2 * ((1 / 2 : ℝ) * Real.log (1 + Real.sqrt 2)) =
    Real.log (1 + Real.sqrt 2) by ring]
  have hpos : 0 < 1 + Real.sqrt 2 := by positivity
  rw [Real.sinh_eq, Real.exp_neg, Real.exp_log hpos]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp [hpos.ne']
  nlinarith

/-- Self-duality of the critical coupling: $H_c^* = H_c$. -/
theorem dualCoupling_criticalCoupling : dualCoupling criticalCoupling = criticalCoupling := by
  have h1 := sinh_two_mul_dualCoupling criticalCoupling_pos
  rw [sinh_two_criticalCoupling, one_mul] at h1
  have h2 : Real.sinh (2 * dualCoupling criticalCoupling) = Real.sinh (2 * criticalCoupling) := by
    rw [h1, sinh_two_criticalCoupling]
  linarith [Real.sinh_strictMono.injective h2]

/-- Equivalence of the critical temperature condition $\tanh H_c = \sqrt{2} - 1$. -/
theorem tanh_criticalCoupling : Real.tanh criticalCoupling = Real.sqrt 2 - 1 := by
  have h1 := tanh_dualCoupling criticalCoupling_pos
  rw [dualCoupling_criticalCoupling] at h1
  rw [h1, criticalCoupling_def,
    show -2 * ((1 / 2 : ℝ) * Real.log (1 + Real.sqrt 2)) = -Real.log (1 + Real.sqrt 2) by ring,
    Real.exp_neg, Real.exp_log (by positivity)]
  have hpos : (1 + Real.sqrt 2 : ℝ) ≠ 0 := by positivity
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp [hpos]
  nlinarith

/-! ### 2. Onsager 2D Free-Energy Integrand & Equivalence of Forms -/

/-- The $\tanh$-parameterized Onsager kernel
$(1 + z_1^2)(1 + z_2^2) - 2 z_1(1 - z_2^2)\cos w_1 - 2 z_2(1 - z_1^2)\cos w_2$. -/
noncomputable def onsagerIntegrandTanh (z₁ z₂ w₁ w₂ : ℝ) : ℝ :=
  (1 + z₁ ^ 2) * (1 + z₂ ^ 2) - 2 * z₁ * (1 - z₂ ^ 2) * Real.cos w₁ -
    2 * z₂ * (1 - z₁ ^ 2) * Real.cos w₂

/-- Definitional formula for `onsagerIntegrandTanh`. -/
theorem onsagerIntegrandTanh_def (z₁ z₂ w₁ w₂ : ℝ) :
    onsagerIntegrandTanh z₁ z₂ w₁ w₂ =
      (1 + z₁ ^ 2) * (1 + z₂ ^ 2) - 2 * z₁ * (1 - z₂ ^ 2) * Real.cos w₁ -
        2 * z₂ * (1 - z₁ ^ 2) * Real.cos w₂ := by
  rfl

/-- The hyperbolic Onsager kernel
$\cosh(2 K_1)\cosh(2 K_2) - \sinh(2 K_1)\cos w_1 - \sinh(2 K_2)\cos w_2$. -/
noncomputable def onsagerIntegrandHyp (K₁ K₂ w₁ w₂ : ℝ) : ℝ :=
  Real.cosh (2 * K₁) * Real.cosh (2 * K₂) - Real.sinh (2 * K₁) * Real.cos w₁ -
    Real.sinh (2 * K₂) * Real.cos w₂

/-- Definitional formula for `onsagerIntegrandHyp`. -/
theorem onsagerIntegrandHyp_def (K₁ K₂ w₁ w₂ : ℝ) :
    onsagerIntegrandHyp K₁ K₂ w₁ w₂ =
      Real.cosh (2 * K₁) * Real.cosh (2 * K₂) - Real.sinh (2 * K₁) * Real.cos w₁ -
        Real.sinh (2 * K₂) * Real.cos w₂ := by
  rfl

/-- Exact algebraic bridge between the hyperbolic and $\tanh$ Onsager kernels:
$(\cosh K_1 \cosh K_2)^2 \cdot \mathrm{onsagerIntegrandTanh}(\tanh K_1, \tanh K_2, w_1, w_2) =
\mathrm{onsagerIntegrandHyp}(K_1, K_2, w_1, w_2)$. -/
theorem onsagerIntegrandHyp_eq_tanh (K₁ K₂ w₁ w₂ : ℝ) :
    (Real.cosh K₁ * Real.cosh K₂) ^ 2 *
        onsagerIntegrandTanh (Real.tanh K₁) (Real.tanh K₂) w₁ w₂ =
      onsagerIntegrandHyp K₁ K₂ w₁ w₂ := by
  rw [onsagerIntegrandTanh_def, onsagerIntegrandHyp_def,
    cosh_two_eq_tanh K₁, cosh_two_eq_tanh K₂, sinh_two_eq_tanh K₁, sinh_two_eq_tanh K₂]
  have hc1 : Real.cosh K₁ ≠ 0 := (Real.cosh_pos K₁).ne'
  have hc2 : Real.cosh K₂ ≠ 0 := (Real.cosh_pos K₂).ne'
  have h1 : 1 - Real.tanh K₁ ^ 2 = (Real.cosh K₁ ^ 2)⁻¹ := by
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [hc1]
    nlinarith [Real.cosh_sq_sub_sinh_sq K₁]
  have h2 : 1 - Real.tanh K₂ ^ 2 = (Real.cosh K₂ ^ 2)⁻¹ := by
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [hc2]
    nlinarith [Real.cosh_sq_sub_sinh_sq K₂]
  rw [h1, h2]
  field_simp [hc1, hc2]

/-- Non-negativity of the hyperbolic Onsager kernel for all real $K_1, K_2, w_1, w_2$. -/
theorem onsagerIntegrandHyp_nonneg (K₁ K₂ w₁ w₂ : ℝ) :
    0 ≤ onsagerIntegrandHyp K₁ K₂ w₁ w₂ := by
  rw [onsagerIntegrandHyp_def]
  have hle1 : Real.sinh (2 * K₁) * Real.cos w₁ ≤ |Real.sinh (2 * K₁)| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one w₁)
  have hle2 : Real.sinh (2 * K₂) * Real.cos w₂ ≤ |Real.sinh (2 * K₂)| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one w₂)
  have hsq : (|Real.sinh (2 * K₁)| + |Real.sinh (2 * K₂)|) ^ 2 ≤
      (Real.cosh (2 * K₁) * Real.cosh (2 * K₂)) ^ 2 := by
    have hc1 := Real.cosh_sq_sub_sinh_sq (2 * K₁)
    have hc2 := Real.cosh_sq_sub_sinh_sq (2 * K₂)
    have hprod : (|Real.sinh (2 * K₁)| * |Real.sinh (2 * K₂)| - 1) ^ 2 ≥ 0 := sq_nonneg _
    nlinarith [sq_abs (Real.sinh (2 * K₁)), sq_abs (Real.sinh (2 * K₂))]
  have hcs : |Real.sinh (2 * K₁)| + |Real.sinh (2 * K₂)| ≤
      Real.cosh (2 * K₁) * Real.cosh (2 * K₂) := by
    have hpos : 0 < Real.cosh (2 * K₁) * Real.cosh (2 * K₂) :=
      mul_pos (Real.cosh_pos _) (Real.cosh_pos _)
    have hnn : 0 ≤ |Real.sinh (2 * K₁)| + |Real.sinh (2 * K₂)| :=
      add_nonneg (abs_nonneg _) (abs_nonneg _)
    nlinarith
  linarith

/-- Strict positivity of the hyperbolic Onsager kernel away from the critical curve
$|\sinh(2K_1)\sinh(2K_2)| = 1$. -/
theorem onsagerIntegrandHyp_pos_of_ne_critical {K₁ K₂ : ℝ}
    (hcrit : |Real.sinh (2 * K₁)| * |Real.sinh (2 * K₂)| ≠ 1) (w₁ w₂ : ℝ) :
    0 < onsagerIntegrandHyp K₁ K₂ w₁ w₂ := by
  rw [onsagerIntegrandHyp_def]
  have hle1 : Real.sinh (2 * K₁) * Real.cos w₁ ≤ |Real.sinh (2 * K₁)| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one w₁)
  have hle2 : Real.sinh (2 * K₂) * Real.cos w₂ ≤ |Real.sinh (2 * K₂)| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one w₂)
  have hsq : (|Real.sinh (2 * K₁)| + |Real.sinh (2 * K₂)|) ^ 2 <
      (Real.cosh (2 * K₁) * Real.cosh (2 * K₂)) ^ 2 := by
    have hc1 := Real.cosh_sq_sub_sinh_sq (2 * K₁)
    have hc2 := Real.cosh_sq_sub_sinh_sq (2 * K₂)
    have hprod : 0 < (|Real.sinh (2 * K₁)| * |Real.sinh (2 * K₂)| - 1) ^ 2 :=
      sq_pos_of_ne_zero (sub_ne_zero.mpr hcrit)
    nlinarith [sq_abs (Real.sinh (2 * K₁)), sq_abs (Real.sinh (2 * K₂))]
  have hlt : |Real.sinh (2 * K₁)| + |Real.sinh (2 * K₂)| <
      Real.cosh (2 * K₁) * Real.cosh (2 * K₂) := by
    have hpos : 0 < Real.cosh (2 * K₁) * Real.cosh (2 * K₂) :=
      mul_pos (Real.cosh_pos _) (Real.cosh_pos _)
    have hnn : 0 ≤ |Real.sinh (2 * K₁)| + |Real.sinh (2 * K₂)| :=
      add_nonneg (abs_nonneg _) (abs_nonneg _)
    nlinarith
  linarith

/-- Onsager's exact dimensionless free energy $-\beta f(K_1, K_2)$ of the 2D Ising model on the
square lattice:
$$-\beta f = \ln 2 + \frac{1}{8\pi^2} \int_0^{2\pi}\!\!\int_0^{2\pi}
  \ln\bigl(\cosh 2K_1 \cosh 2K_2 - \sinh 2K_1 \cos w_1 - \sinh 2K_2 \cos w_2\bigr)\,dw_2\,dw_1.$$ -/
noncomputable def onsagerFreeEnergy (K₁ K₂ : ℝ) : ℝ :=
  Real.log 2 + (1 / (8 * Real.pi ^ 2)) *
    ∫ w₁ in (0 : ℝ)..(2 * Real.pi), ∫ w₂ in (0 : ℝ)..(2 * Real.pi),
      Real.log (onsagerIntegrandHyp K₁ K₂ w₁ w₂)

/-- Definitional formula for `onsagerFreeEnergy`. -/
theorem onsagerFreeEnergy_def (K₁ K₂ : ℝ) :
    onsagerFreeEnergy K₁ K₂ =
      Real.log 2 + (1 / (8 * Real.pi ^ 2)) *
        ∫ w₁ in (0 : ℝ)..(2 * Real.pi), ∫ w₂ in (0 : ℝ)..(2 * Real.pi),
          Real.log (onsagerIntegrandHyp K₁ K₂ w₁ w₂) := by
  rfl

/-- Equivalence of the hyperbolic and $\tanh$ integral representations of Onsager's exact free
energy away from the critical curve $|\sinh(2K_1)\sinh(2K_2)| = 1$. -/
theorem onsagerFreeEnergy_eq_tanh {K₁ K₂ : ℝ}
    (hcrit : |Real.sinh (2 * K₁)| * |Real.sinh (2 * K₂)| ≠ 1) :
    onsagerFreeEnergy K₁ K₂ =
      Real.log (2 * Real.cosh K₁ * Real.cosh K₂) + (1 / (8 * Real.pi ^ 2)) *
        ∫ w₁ in (0 : ℝ)..(2 * Real.pi), ∫ w₂ in (0 : ℝ)..(2 * Real.pi),
          Real.log (onsagerIntegrandTanh (Real.tanh K₁) (Real.tanh K₂) w₁ w₂) := by
  rw [onsagerFreeEnergy_def]
  have hc1 : 0 < Real.cosh K₁ := Real.cosh_pos K₁
  have hc2 : 0 < Real.cosh K₂ := Real.cosh_pos K₂
  have hc12 : 0 < (Real.cosh K₁ * Real.cosh K₂) ^ 2 := by positivity
  have hpt : ∀ w₁ w₂,
      Real.log (onsagerIntegrandHyp K₁ K₂ w₁ w₂) =
        2 * Real.log (Real.cosh K₁ * Real.cosh K₂) +
          Real.log (onsagerIntegrandTanh (Real.tanh K₁) (Real.tanh K₂) w₁ w₂) := by
    intro w₁ w₂
    have hposH : 0 < onsagerIntegrandHyp K₁ K₂ w₁ w₂ :=
      onsagerIntegrandHyp_pos_of_ne_critical hcrit w₁ w₂
    have hposT : 0 < onsagerIntegrandTanh (Real.tanh K₁) (Real.tanh K₂) w₁ w₂ := by
      have hmul := onsagerIntegrandHyp_eq_tanh K₁ K₂ w₁ w₂
      nlinarith
    rw [← onsagerIntegrandHyp_eq_tanh, Real.log_mul hc12.ne' hposT.ne', Real.log_pow]
    norm_cast
  simp_rw [hpt]
  have hcontT : ∀ w₁, Continuous fun w₂ ↦
      Real.log (onsagerIntegrandTanh (Real.tanh K₁) (Real.tanh K₂) w₁ w₂) := by
    intro w₁
    refine Continuous.log ?_ fun w₂ ↦ ?_
    · unfold onsagerIntegrandTanh; fun_prop
    · have hposH := onsagerIntegrandHyp_pos_of_ne_critical hcrit w₁ w₂
      have hmul := onsagerIntegrandHyp_eq_tanh K₁ K₂ w₁ w₂
      exact (by nlinarith : 0 < onsagerIntegrandTanh (Real.tanh K₁) (Real.tanh K₂) w₁ w₂).ne'
  have hinner : ∀ w₁,
      ∫ w₂ in (0 : ℝ)..(2 * Real.pi),
        (2 * Real.log (Real.cosh K₁ * Real.cosh K₂) +
          Real.log (onsagerIntegrandTanh (Real.tanh K₁) (Real.tanh K₂) w₁ w₂)) =
      2 * Real.pi * (2 * Real.log (Real.cosh K₁ * Real.cosh K₂)) +
        ∫ w₂ in (0 : ℝ)..(2 * Real.pi),
          Real.log (onsagerIntegrandTanh (Real.tanh K₁) (Real.tanh K₂) w₁ w₂) := by
    intro w₁
    rw [intervalIntegral.integral_add intervalIntegrable_const ((hcontT w₁).intervalIntegrable _ _)]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  simp_rw [hinner]
  have hcontOuter : Continuous fun w₁ ↦
      ∫ w₂ in (0 : ℝ)..(2 * Real.pi),
        Real.log (onsagerIntegrandTanh (Real.tanh K₁) (Real.tanh K₂) w₁ w₂) := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _
    refine Continuous.log ?_ fun p ↦ ?_
    · unfold onsagerIntegrandTanh; fun_prop
    · have hposH := onsagerIntegrandHyp_pos_of_ne_critical hcrit p.1 p.2
      have hmul := onsagerIntegrandHyp_eq_tanh K₁ K₂ p.1 p.2
      exact (by nlinarith : 0 < onsagerIntegrandTanh (Real.tanh K₁) (Real.tanh K₂) p.1 p.2).ne'
  rw [intervalIntegral.integral_add intervalIntegrable_const (hcontOuter.intervalIntegrable _ _)]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  rw [show 2 * Real.cosh K₁ * Real.cosh K₂ = 2 * (Real.cosh K₁ * Real.cosh K₂) by ring,
    Real.log_mul (by norm_num) (mul_pos hc1 hc2).ne']
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  ring

/-! ### 3. Trigonometric–Hyperbolic Product Identities -/

private lemma complex_sub_one_eq_prod (m : ℕ) (hm : 1 ≤ m) (z : ℂ) :
    z ^ m - 1 = ∏ k ∈ Finset.range m, (z - Complex.exp (2 * Real.pi * Complex.I * k / m)) := by
  have hm0 : m ≠ 0 := by omega
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / m)
  have hprim : IsPrimitiveRoot ω m := Complex.isPrimitiveRoot_exp m hm0
  let p : Polynomial ℂ := Polynomial.X ^ m - 1
  have hmonic : p.Monic := Polynomial.monic_X_pow_sub_C (1 : ℂ) hm0
  have hdeg : p.natDegree = m := by
    simpa [p] using Polynomial.natDegree_X_pow_sub_C (n := m) (1 : ℂ)
  have hne : p ≠ 0 := hmonic.ne_zero
  let S : Finset ℂ := (Finset.range m).image fun k ↦ ω ^ k
  have hinj : Set.InjOn (fun k : ℕ ↦ ω ^ k) (Finset.range m : Set ℕ) :=
    hprim.injOn_pow
  have hScard : S.card = m := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hSsub : S.val ≤ p.roots := by
    rw [Multiset.le_iff_subset S.nodup]
    intro r hr
    rw [Finset.mem_val, Finset.mem_image] at hr
    rcases hr with ⟨k, _, rfl⟩
    rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def]
    simp only [p, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    rw [← pow_mul, mul_comm k m, pow_mul, hprim.pow_eq_one, one_pow, sub_self]
  have hroots_eq : p.roots = S.val := by
    apply (Multiset.eq_of_le_of_card_le hSsub ?_).symm
    calc p.roots.card ≤ p.natDegree := Polynomial.card_roots' p
      _ = m := hdeg
      _ = S.val.card := hScard.symm
  have hpoly : (p.roots.map fun a ↦ Polynomial.X - Polynomial.C a).prod = p :=
    Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmonic
      (by rw [hroots_eq, hdeg]; exact hScard)
  rw [hroots_eq] at hpoly
  have heval := congrArg (Polynomial.eval z) hpoly
  simp only [p, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_multiset_prod, Multiset.map_map, Function.comp_def, Polynomial.eval_C] at heval
  rw [← heval]
  change ∏ r ∈ S, (z - r) = _
  rw [Finset.prod_image (fun a ha b hb hab ↦ hinj ha hb hab)]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  congr 1
  simp only [ω, ← Complex.exp_nat_mul]
  congr 1; ring

private lemma complex_add_one_eq_prod (m : ℕ) (hm : 1 ≤ m) (z : ℂ) :
    z ^ m + 1 =
      ∏ k ∈ Finset.range m,
        (z - Complex.exp ((2 * (k : ℂ) + 1) * Real.pi * Complex.I / m)) := by
  let ζ : ℂ := Complex.exp (Real.pi * Complex.I / m)
  have hζm : ζ ^ m = -1 := by
    simp only [ζ, ← Complex.exp_nat_mul]
    have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [show (m : ℂ) * (Real.pi * Complex.I / m) = Real.pi * Complex.I by field_simp [hmC]]
    exact Complex.exp_pi_mul_I
  have hζne : ζ ≠ 0 := Complex.exp_ne_zero _
  have hfac := complex_sub_one_eq_prod m hm (z * ζ⁻¹)
  have hpow : (z * ζ⁻¹) ^ m = -(z ^ m) := by
    rw [mul_pow, inv_pow, hζm]; simp
  rw [hpow] at hfac
  have hzeta_prod : ζ ^ m = ∏ _k ∈ Finset.range m, ζ := by simp
  calc
    z ^ m + 1 = ζ ^ m * (-(z ^ m) - 1) := by rw [hζm]; ring
    _ = (∏ _k ∈ Finset.range m, ζ) *
          ∏ k ∈ Finset.range m,
            (z * ζ⁻¹ - Complex.exp (2 * Real.pi * Complex.I * k / m)) := by rw [hzeta_prod, hfac]
    _ = ∏ k ∈ Finset.range m,
          (ζ * (z * ζ⁻¹ - Complex.exp (2 * Real.pi * Complex.I * k / m))) := by
        rw [Finset.prod_mul_distrib]
    _ = ∏ k ∈ Finset.range m,
          (z - Complex.exp ((2 * (k : ℂ) + 1) * Real.pi * Complex.I / m)) := by
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        rw [mul_sub, mul_left_comm, mul_inv_cancel₀ hζne, mul_one]
        congr 1
        simp only [ζ, ← Complex.exp_add]
        congr 1; ring

private lemma two_mul_cosh_sub_cos_complex (γ θ : ℝ) :
    (2 * (Real.cosh γ - Real.cos θ) : ℂ) =
      Complex.exp (-γ) * (Complex.exp γ - Complex.exp (θ * Complex.I)) *
        (Complex.exp γ - Complex.exp (-(θ * Complex.I))) := by
  have hcos : (Real.cos θ : ℂ) =
      (Complex.exp (θ * Complex.I) + Complex.exp (-(θ * Complex.I))) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos, neg_mul]
  have hcosh : (Real.cosh γ : ℂ) = (Complex.exp γ + Complex.exp (-γ)) / 2 := by
    rw [Complex.ofReal_cosh, Complex.cosh]
  have he1 : Complex.exp (-γ) * Complex.exp γ = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have he2 : Complex.exp (θ * Complex.I) * Complex.exp (-(θ * Complex.I)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hexp :
      Complex.exp (-γ) * (Complex.exp γ - Complex.exp (θ * Complex.I)) *
        (Complex.exp γ - Complex.exp (-(θ * Complex.I))) =
      Complex.exp γ + Complex.exp (-γ) -
        (Complex.exp (θ * Complex.I) + Complex.exp (-(θ * Complex.I))) := by
    calc
      Complex.exp (-γ) * (Complex.exp γ - Complex.exp (θ * Complex.I)) *
          (Complex.exp γ - Complex.exp (-(θ * Complex.I)))
          = (Complex.exp (-γ) * Complex.exp γ) * Complex.exp γ -
              (Complex.exp (-γ) * Complex.exp γ) * Complex.exp (-(θ * Complex.I)) -
              (Complex.exp (-γ) * Complex.exp γ) * Complex.exp (θ * Complex.I) +
              Complex.exp (-γ) *
                (Complex.exp (θ * Complex.I) * Complex.exp (-(θ * Complex.I))) := by ring
      _ = Complex.exp γ + Complex.exp (-γ) -
            (Complex.exp (θ * Complex.I) + Complex.exp (-(θ * Complex.I))) := by
            rw [he1, he2]; ring
  rw [hexp, hcosh, hcos]
  ring

/-- Even-sector hyperbolic-trigonometric product identity:
$$2^m \prod_{k=0}^{m-1} \left(\cosh \gamma - \cos \frac{2\pi k}{m}\right) =
  4 \sinh^2\!\left(\frac{m\gamma}{2}\right) \qquad (m \ge 1).$$ -/
theorem prod_cosh_sub_cos_even (m : ℕ) (hm : 1 ≤ m) (γ : ℝ) :
    (2 : ℝ) ^ m * ∏ k ∈ Finset.range m, (Real.cosh γ - Real.cos (2 * Real.pi * k / m)) =
      4 * Real.sinh (m * γ / 2) ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_prod,
    Complex.ofReal_sub]
  have h2m : (2 : ℂ) ^ m = ∏ _k ∈ Finset.range m, (2 : ℂ) := by simp
  rw [h2m, ← Finset.prod_mul_distrib]
  have hterm : ∀ k ∈ Finset.range m,
      (2 : ℂ) * ((Real.cosh γ : ℂ) - (Real.cos (2 * Real.pi * k / m) : ℂ)) =
      Complex.exp (-γ) *
        (Complex.exp γ - Complex.exp (2 * Real.pi * Complex.I * k / m)) *
        (Complex.exp γ - Complex.exp (-(2 * Real.pi * Complex.I * k / m))) := by
    intro k _
    have h := two_mul_cosh_sub_cos_complex γ (2 * Real.pi * k / m)
    rw [h]
    congr 2 <;> congr 1 <;> congr 1 <;> push_cast <;> ring
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  have h1 : ∏ k ∈ Finset.range m,
      (Complex.exp γ - Complex.exp (2 * Real.pi * Complex.I * k / m)) =
      Complex.exp γ ^ m - 1 := (complex_sub_one_eq_prod m hm (Complex.exp γ)).symm
  have h2 : ∏ k ∈ Finset.range m,
      (Complex.exp γ - Complex.exp (-(2 * Real.pi * Complex.I * k / m))) =
      Complex.exp γ ^ m - 1 := by
    have hconj := congrArg (starRingEnd ℂ) (complex_sub_one_eq_prod m hm (Complex.exp γ))
    simp only [map_sub, map_pow, map_one, map_prod, ← Complex.exp_conj,
      Complex.conj_ofReal] at hconj
    rw [hconj]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    congr 2
    simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_natCast, map_ofNat]
    ring
  rw [h1, h2, Finset.prod_const, Finset.card_range]
  have hpow : Complex.exp γ ^ m = Complex.exp (m * γ) := by rw [← Complex.exp_nat_mul]
  have hpowneg : Complex.exp (-γ) ^ m = Complex.exp (-(m * γ)) := by
    rw [← Complex.exp_nat_mul]; congr 1; ring
  rw [hpow, hpowneg]
  have hsinh : (Real.sinh (m * γ / 2) : ℂ) =
      (Complex.exp (m * γ / 2) - Complex.exp (-(m * γ / 2))) / 2 := by
    rw [Complex.ofReal_sinh, Complex.sinh]; push_cast; ring_nf
  rw [hsinh]
  have hsq : Complex.exp (m * γ / 2) * Complex.exp (m * γ / 2) = Complex.exp (m * γ) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hsqneg : Complex.exp (-(m * γ / 2)) * Complex.exp (-(m * γ / 2)) =
      Complex.exp (-(m * γ)) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hcan : Complex.exp (m * γ / 2) * Complex.exp (-(m * γ / 2)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hcan2 : Complex.exp (-(m * γ)) * Complex.exp (m * γ) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  calc
    Complex.exp (-(m * γ)) * (Complex.exp (m * γ) - 1) * (Complex.exp (m * γ) - 1)
        = (Complex.exp (-(m * γ)) * Complex.exp (m * γ)) * Complex.exp (m * γ) -
            2 * (Complex.exp (-(m * γ)) * Complex.exp (m * γ)) + Complex.exp (-(m * γ)) := by ring
    _ = Complex.exp (m * γ) - 2 + Complex.exp (-(m * γ)) := by rw [hcan2]; ring
    _ = Complex.exp (m * γ / 2) * Complex.exp (m * γ / 2) -
          2 * (Complex.exp (m * γ / 2) * Complex.exp (-(m * γ / 2))) +
          Complex.exp (-(m * γ / 2)) * Complex.exp (-(m * γ / 2)) := by
            rw [hsq, hsqneg, hcan]; ring
    _ = 4 * ((Complex.exp (m * γ / 2) - Complex.exp (-(m * γ / 2))) / 2) ^ 2 := by ring

/-- Odd-sector hyperbolic-trigonometric product identity:
$$2^m \prod_{k=0}^{m-1} \left(\cosh \gamma - \cos \frac{(2k+1)\pi}{m}\right) =
  4 \cosh^2\!\left(\frac{m\gamma}{2}\right) \qquad (m \ge 1).$$ -/
theorem prod_cosh_sub_cos_odd (m : ℕ) (hm : 1 ≤ m) (γ : ℝ) :
    (2 : ℝ) ^ m * ∏ k ∈ Finset.range m, (Real.cosh γ - Real.cos ((2 * k + 1) * Real.pi / m)) =
      4 * Real.cosh (m * γ / 2) ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_prod,
    Complex.ofReal_sub]
  have h2m : (2 : ℂ) ^ m = ∏ _k ∈ Finset.range m, (2 : ℂ) := by simp
  rw [h2m, ← Finset.prod_mul_distrib]
  have hterm : ∀ k ∈ Finset.range m,
      (2 : ℂ) * ((Real.cosh γ : ℂ) - (Real.cos ((2 * k + 1) * Real.pi / m) : ℂ)) =
      Complex.exp (-γ) *
        (Complex.exp γ - Complex.exp ((2 * (k : ℂ) + 1) * Real.pi * Complex.I / m)) *
        (Complex.exp γ - Complex.exp (-((2 * (k : ℂ) + 1) * Real.pi * Complex.I / m))) := by
    intro k _
    have h := two_mul_cosh_sub_cos_complex γ ((2 * k + 1) * Real.pi / m)
    rw [h]
    congr 2 <;> congr 1 <;> congr 1 <;> push_cast <;> ring
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  have h1 : ∏ k ∈ Finset.range m,
      (Complex.exp γ - Complex.exp ((2 * (k : ℂ) + 1) * Real.pi * Complex.I / m)) =
      Complex.exp γ ^ m + 1 := (complex_add_one_eq_prod m hm (Complex.exp γ)).symm
  have h2 : ∏ k ∈ Finset.range m,
      (Complex.exp γ - Complex.exp (-((2 * (k : ℂ) + 1) * Real.pi * Complex.I / m))) =
      Complex.exp γ ^ m + 1 := by
    have hconj := congrArg (starRingEnd ℂ) (complex_add_one_eq_prod m hm (Complex.exp γ))
    simp only [map_add, map_sub, map_pow, map_one, map_prod, ← Complex.exp_conj,
      Complex.conj_ofReal] at hconj
    rw [hconj]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    congr 2
    simp only [map_div₀, map_mul, map_add, Complex.conj_ofReal, Complex.conj_I, map_natCast,
      map_ofNat, map_one]
    ring
  rw [h1, h2, Finset.prod_const, Finset.card_range]
  have hpow : Complex.exp γ ^ m = Complex.exp (m * γ) := by rw [← Complex.exp_nat_mul]
  have hpowneg : Complex.exp (-γ) ^ m = Complex.exp (-(m * γ)) := by
    rw [← Complex.exp_nat_mul]; congr 1; ring
  rw [hpow, hpowneg]
  have hcosh : (Real.cosh (m * γ / 2) : ℂ) =
      (Complex.exp (m * γ / 2) + Complex.exp (-(m * γ / 2))) / 2 := by
    rw [Complex.ofReal_cosh, Complex.cosh]; push_cast; ring_nf
  rw [hcosh]
  have hsq : Complex.exp (m * γ / 2) * Complex.exp (m * γ / 2) = Complex.exp (m * γ) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hsqneg : Complex.exp (-(m * γ / 2)) * Complex.exp (-(m * γ / 2)) =
      Complex.exp (-(m * γ)) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hcan : Complex.exp (m * γ / 2) * Complex.exp (-(m * γ / 2)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hcan2 : Complex.exp (-(m * γ)) * Complex.exp (m * γ) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  calc
    Complex.exp (-(m * γ)) * (Complex.exp (m * γ) + 1) * (Complex.exp (m * γ) + 1)
        = (Complex.exp (-(m * γ)) * Complex.exp (m * γ)) * Complex.exp (m * γ) +
            2 * (Complex.exp (-(m * γ)) * Complex.exp (m * γ)) + Complex.exp (-(m * γ)) := by ring
    _ = Complex.exp (m * γ) + 2 + Complex.exp (-(m * γ)) := by rw [hcan2]; ring
    _ = Complex.exp (m * γ / 2) * Complex.exp (m * γ / 2) +
          2 * (Complex.exp (m * γ / 2) * Complex.exp (-(m * γ / 2))) +
          Complex.exp (-(m * γ / 2)) * Complex.exp (-(m * γ / 2)) := by
            rw [hsq, hsqneg, hcan]; ring
    _ = 4 * ((Complex.exp (m * γ / 2) + Complex.exp (-(m * γ / 2))) / 2) ^ 2 := by ring

/-- Hyperbolic Chebyshev factorization (Section 2, eq. `eq:cos`):
$$\cosh(l \theta) = 2^{l-1} \prod_{s=0}^{l-1}
  \left(\cosh \theta - \cos \frac{(2s+1)\pi}{2l}\right) \qquad (l \ge 1).$$ -/
theorem cosh_mul_eq_prod (l : ℕ) (hl : 1 ≤ l) (θ : ℝ) :
    Real.cosh (l * θ) =
      (2 : ℝ) ^ (l - 1) *
        ∏ s ∈ Finset.range l, (Real.cosh θ - Real.cos ((2 * s + 1) * Real.pi / (2 * l))) := by
  have h2l : 1 ≤ 2 * l := by omega
  have hodd := prod_cosh_sub_cos_odd (2 * l) h2l θ
  have hl2 : ((2 * l : ℕ) : ℝ) * θ / 2 = l * θ := by push_cast; ring
  rw [hl2] at hodd
  have hsplit :
      ∏ k ∈ Finset.range (2 * l), (Real.cosh θ - Real.cos ((2 * k + 1) * Real.pi / (2 * l))) =
      (∏ s ∈ Finset.range l, (Real.cosh θ - Real.cos ((2 * s + 1) * Real.pi / (2 * l)))) ^ 2 := by
    rw [show 2 * l = l + l by omega, Finset.prod_range_add, sq]
    congr 1
    rw [← Finset.prod_range_reflect]
    refine Finset.prod_congr rfl fun s hs ↦ ?_
    have hsl : s < l := Finset.mem_range.mp hs
    have hcos_eq :
        Real.cos ((2 * ((l + (l - 1 - s) : ℕ) : ℝ) + 1) * Real.pi / (2 * l)) =
        Real.cos ((2 * (s : ℝ) + 1) * Real.pi / (2 * l)) := by
      have hcast : ((l + (l - 1 - s) : ℕ) : ℝ) = 2 * (l : ℝ) - 1 - s := by
        have h1 : l - 1 - s + s + 1 = l := by omega
        have h2 : ((l - 1 - s : ℕ) : ℝ) = (l : ℝ) - 1 - s := by
          have := congrArg (Nat.cast (R := ℝ)) h1
          push_cast at this; linarith
        push_cast; linarith
      rw [hcast]
      have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hang : (2 * (2 * (l : ℝ) - 1 - s) + 1) * Real.pi / (2 * l) =
          2 * Real.pi - (2 * (s : ℝ) + 1) * Real.pi / (2 * l) := by
        field_simp [hl0]; ring
      rw [hang, Real.cos_two_pi_sub]
    rw [hcos_eq]
  have hpos_prod :
      0 ≤ ∏ s ∈ Finset.range l, (Real.cosh θ - Real.cos ((2 * s + 1) * Real.pi / (2 * l))) := by
    refine Finset.prod_nonneg fun s _ ↦ ?_
    have h1 : (1 : ℝ) ≤ Real.cosh θ := Real.one_le_cosh θ
    have h2 : Real.cos ((2 * s + 1) * Real.pi / (2 * l)) ≤ 1 := Real.cos_le_one _
    linarith
  have hsq_eq :
      ((2 : ℝ) ^ (l - 1) *
        ∏ s ∈ Finset.range l, (Real.cosh θ - Real.cos ((2 * s + 1) * Real.pi / (2 * l)))) ^ 2 =
      Real.cosh (l * θ) ^ 2 := by
    have hpow2 : ((2 : ℝ) ^ (l - 1)) ^ 2 * 4 = (2 : ℝ) ^ (2 * l) := by
      rw [← pow_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add]
      congr 1; omega
    have hodd' : (2 : ℝ) ^ (2 * l) *
        (∏ s ∈ Finset.range l, (Real.cosh θ - Real.cos ((2 * s + 1) * Real.pi / (2 * l)))) ^ 2 =
        4 * Real.cosh (l * θ) ^ 2 := by
      simpa [hsplit, Nat.cast_mul, Nat.cast_ofNat] using hodd
    nlinarith [hpow2]
  have hnonnegL : 0 ≤ Real.cosh (l * θ) := (Real.cosh_pos _).le
  have hnonnegR : 0 ≤ (2 : ℝ) ^ (l - 1) *
      ∏ s ∈ Finset.range l, (Real.cosh θ - Real.cos ((2 * s + 1) * Real.pi / (2 * l))) :=
    mul_nonneg (by positivity) hpos_prod
  nlinarith

end Papers.arxiv_2504_09661
