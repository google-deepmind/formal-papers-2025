module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramūnas Garunkštis, Athanasios Sourmelidis,
   Jörn Steuding, "The Lindelöf Hypothesis for Zeta Zero Ordinates", arXiv:2505.14228 (v1),
   https://arxiv.org/abs/2505.14228, DOI: https://doi.org/10.1007/s11139-025-01208-1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2505_14228.PerronFormula

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaMellinKernel
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.Complex.PhragmenLindelof.VerticalStrip

/-!
# Growth Equivalence and Section 6 Contour Shift for the Secondary Zeta Function

Formalization of Theorem 3 and Section 6 (`arXiv:2505.14228v1`, lines 505–537)
under standard Lean axioms: Phragmén–Lindelöf strip convexity for $G(s)$, the double-pole Cauchy
residue shift of the truncated Perron integral, quantitative and every-$\varepsilon > 0$ forms of
$ii) \Rightarrow i)$, Theorem 3 equivalence for $A \in [0, 1/2]$, `LH(γ)` at $A = 0$, unconditional
joint instantiation at $A = 1/2$, and disproof of the Section 6 $T = \tau^2$ vertical estimate.

## Main declarations

* `Papers.arxiv_2505_14228.exists_norm_secondaryZeta_strip_le_of_half_bound`: strip bound on
  $1/2 \le \mathrm{Re} w \le 1 + \delta$ ($0 < \delta \le 1$, $|\mathrm{Im} w| \ge 2$).
* `Papers.arxiv_2505_14228.hasDerivAt_secondaryZetaReg_one`,
  `Papers.arxiv_2505_14228.deriv_secondaryZetaReg_one`,
  `Papers.arxiv_2505_14228.perron_integral_secondaryZeta_eq_mainTerm_add_contour`:
  derivative of $(s - 1)^2 G(s)$ at $s = 1$ and double-pole Cauchy residue identity.
* `Papers.arxiv_2505_14228.exists_norm_zetaZeroOrdError_le_of_secondaryZeta_half_bound`,
  `Papers.arxiv_2505_14228.zetaZeroOrdError_bound_of_secondaryZeta_half_bound`:
  quantitative and every-$\varepsilon > 0$ forms of $ii) \Rightarrow i)$ via $T = 2|\tau|$ and
  $c = 1 + \min(\varepsilon / 4, 1)$.
* `Papers.arxiv_2505_14228.theorem3_order_equivalence`,
  `Papers.arxiv_2505_14228.zetaZeroOrdinateLindelofHypothesis_iff_secondaryZeta_half_bound`,
  `Papers.arxiv_2505_14228.exists_joint_order_equivalence_witness`:
  Theorem 3 equivalence ($A \in [0, 1/2]$), `LH(γ)` equivalence ($A = 0$), and $A = 1/2$ witness.
* `Papers.arxiv_2505_14228.im_add_tau_sq_attainment`,
  `Papers.arxiv_2505_14228.not_im_add_tau_le_on_tau_sq`,
  `Papers.arxiv_2505_14228.not_section6_tau_sq_bound`:
  Section 6 $T = \tau^2$ vertical-bound disproof.

## Source correspondence

- `arXiv_version.tex` (`arXiv:2505.14228v1`):
  Theorem 3 (lines 178–185) and Section 6 (Eqs. (24)–(25), lines 505–537).
-/

public section

namespace Papers.arxiv_2505_14228

open Complex Filter MeasureTheory Real Set Topology
open scoped BigOperators Interval

/-! ### 1. Phragmén–Lindelöf Strip Bound for `secondaryZeta` -/

private lemma norm_cpow_ofReal_of_re_pos {z : ℂ} (hz : 0 < z.re) (r : ℝ) :
    ‖z ^ (r : ℂ)‖ = ‖z‖ ^ r := by
  have hz0 : z ≠ 0 := fun h ↦ by rw [h, zero_re] at hz; exact lt_irrefl 0 hz
  simp [Complex.norm_cpow_of_ne_zero hz0]

private lemma norm_sub_one_sq_le_add_one_sq {w : ℂ} (hw : 0 ≤ w.re) :
    ‖w - 1‖ ^ 2 ≤ ‖w + 1‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, sub_re, one_re, sub_im, one_im,
    add_re, add_im, sub_zero, add_zero]
  nlinarith

private lemma exists_norm_secondaryZeta_half_small_im_le :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, |u| ≤ 2 →
      ‖secondaryZeta ((1 / 2 : ℂ) + (u : ℂ) * I)‖ ≤ C := by
  obtain ⟨C_reg, hC_reg_pos, hC_reg⟩ := exists_norm_secondaryZetaReg_le_of_half_le_re
  refine ⟨68 * C_reg, by positivity, fun u hu ↦ ?_⟩
  set w : ℂ := (1 / 2 : ℂ) + (u : ℂ) * I
  have hw1 : w ≠ 1 := fun h ↦ by have := congrArg Complex.re h; norm_num [w] at this
  have hnw : ‖w‖ ≤ 5 / 2 := (norm_add_le (1 / 2 : ℂ) ((u : ℂ) * I)).trans (by simp; linarith)
  have hsm1 : (1 / 2 : ℝ) ≤ ‖w - 1‖ := by
    have := Complex.abs_re_le_norm (w - 1); simp [w] at this; linarith
  have hreg := hC_reg w (by simp [w])
  rw [secondaryZetaReg_eq_mul_of_ne_one hw1, norm_mul, norm_pow] at hreg
  have hsq : (1 / 4 : ℝ) ≤ ‖w - 1‖ ^ 2 := by nlinarith
  have hcube : ‖w‖ ^ 3 ≤ (5 / 2 : ℝ) ^ 3 := pow_le_pow_left₀ (norm_nonneg w) hnw 3
  nlinarith [norm_nonneg (secondaryZeta w)]

/-- Phragmén–Lindelöf strip convexity for `secondaryZeta`: a vertical bound
`‖secondaryZeta (1/2 + t * I)‖ ≤ C₀ * |t| ^ α` (`α ≥ 0`, `1 ≤ |t|`) extends uniformly across the
strip `1 / 2 ≤ w.re ≤ 1 + δ` (`0 < δ ≤ 1`, `2 ≤ |w.im|`) with the same exponent `α`. -/
theorem exists_norm_secondaryZeta_strip_le_of_half_bound {α C₀ δ : ℝ}
    (hα : 0 ≤ α) (hC₀ : 0 < C₀) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hhalf : ∀ t : ℝ, 1 ≤ |t| →
      ‖secondaryZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤ C₀ * |t| ^ α) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ℂ, 1 / 2 ≤ w.re → w.re ≤ 1 + δ → 2 ≤ |w.im| →
      ‖secondaryZeta w‖ ≤ C * |w.im| ^ α := by
  obtain ⟨C_reg, hC_reg_pos, hC_reg⟩ := exists_norm_secondaryZetaReg_le_of_half_le_re
  obtain ⟨C_ser, hC_ser_pos, hC_ser⟩ := exists_norm_secondaryZeta_le_inv_sub_one_sq
  set C_bd : ℝ := max (max C₀ (5 * C_reg)) (C_ser / δ ^ 2)
  have hC_bd_pos : 0 < C_bd := lt_max_of_lt_left (lt_max_of_lt_left hC₀)
  let F : ℂ → ℂ := fun w ↦ secondaryZetaReg w * (w + 1) ^ (-((2 + α : ℝ) : ℂ))
  have hS_sub : re ⁻¹' Icc (1 / 2 : ℝ) (1 + δ) ⊆ {w : ℂ | 0 < w.re} := fun w hw ↦ by
    change (1 / 2 : ℝ) ≤ w.re ∧ w.re ≤ 1 + δ at hw; change 0 < w.re; linarith
  have hcl_sub : closure (re ⁻¹' Ioo (1 / 2 : ℝ) (1 + δ)) ⊆ re ⁻¹' Icc (1 / 2 : ℝ) (1 + δ) :=
    (isClosed_Icc.preimage Complex.continuous_re).closure_subset_iff.mpr
      (preimage_mono Ioo_subset_Icc_self)
  have hF_diff : DifferentiableOn ℂ F {w : ℂ | 0 < w.re} :=
    differentiableOn_secondaryZetaReg.mul fun w hw ↦
      (DifferentiableAt.cpow (differentiableAt_id.add (differentiableAt_const 1))
        (differentiableAt_const _) (Complex.mem_slitPlane_iff.mpr
          (Or.inl (by simp; linarith [hw.out])))).differentiableWithinAt
  have hF_dc : DiffContOnCl ℂ F (re ⁻¹' Ioo (1 / 2 : ℝ) (1 + δ)) :=
    ⟨hF_diff.mono ((preimage_mono Ioo_subset_Icc_self).trans hS_sub),
      hF_diff.continuousOn.mono (hcl_sub.trans hS_sub)⟩
  have h_one_le_norm : ∀ {w : ℂ}, 1 / 2 ≤ w.re → 1 ≤ ‖w + 1‖ := fun {w} hw ↦
    (by simp; linarith : (1 : ℝ) ≤ (w + 1).re).trans
      (by simpa using (Complex.abs_re_le_norm (w + 1)).trans' (le_abs_self _))
  have h_pow_le_one : ∀ {w : ℂ}, 1 / 2 ≤ w.re →
      ‖(w + 1) ^ (-((2 + α : ℝ) : ℂ))‖ ≤ 1 := fun {w} hw ↦ by
    rw [← ofReal_neg, norm_cpow_ofReal_of_re_pos (by simp; linarith) (-(2 + α))]
    exact Real.rpow_le_one_of_one_le_of_nonpos (h_one_le_norm hw) (by linarith)
  have hratio : ∀ {w : ℂ}, 1 / 2 ≤ w.re → ‖w - 1‖ ^ 2 * ‖w + 1‖ ^ (-2 : ℝ) ≤ 1 := fun {w} hw ↦ by
    rw [Real.rpow_neg (norm_nonneg _), Real.rpow_two,
      mul_inv_le_iff₀ (sq_pos_of_pos (zero_lt_one.trans_le (h_one_le_norm hw))), one_mul]
    exact norm_sub_one_sq_le_add_one_sq (by linarith)
  have hF_growth : ∃ A B : ℝ,
      F =O[Bornology.cobounded ℂ ⊓ 𝓟 (re ⁻¹' Ioo (1 / 2 : ℝ) (1 + δ))]
        (fun w : ℂ ↦ Real.exp (B * ‖w‖ ^ A)) := by
    refine ⟨1, 1, Asymptotics.IsBigO.of_bound (7 * C_reg) ?_⟩
    filter_upwards [(eventually_mem_principal _).filter_mono inf_le_right] with w hw
    have h3 : ‖w‖ ^ 3 / 6 ≤ Real.exp ‖w‖ := by
      simpa [Nat.factorial] using Real.pow_div_factorial_le_exp ‖w‖ (norm_nonneg w) 3
    have hpoly : 1 + ‖w‖ ^ 3 ≤ 7 * Real.exp ‖w‖ := by linarith [Real.one_le_exp (norm_nonneg w)]
    rw [Real.rpow_one, one_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    dsimp [F]; rw [norm_mul]
    exact (mul_le_mul (hC_reg w hw.1.le) (h_pow_le_one hw.1.le) (norm_nonneg _)
      (by positivity)).trans (by nlinarith)
  have hF_left : ∀ w : ℂ, w.re = 1 / 2 → ‖F w‖ ≤ C_bd := fun w hw ↦ by
    have hw_half : 1 / 2 ≤ w.re := hw.ge
    by_cases him : 1 ≤ |w.im|
    · have hw1 : w ≠ 1 := fun h ↦ by rw [h, one_re] at hw; norm_num at hw
      have hsec : ‖secondaryZeta w‖ ≤ C₀ * |w.im| ^ α := by
        conv_lhs => rw [show w = (1 / 2 : ℂ) + (w.im : ℂ) * I by apply Complex.ext <;> simp [hw] ]
        exact hhalf w.im him
      have hpow_neg_le : ‖w + 1‖ ^ (-α) ≤ |w.im| ^ (-α) := by
        rw [Real.rpow_neg (norm_nonneg _), Real.rpow_neg (abs_nonneg _)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith) α)
          (Real.rpow_le_rpow (by linarith) (by simpa using Complex.abs_im_le_norm (w + 1)) hα)
      have hpow_split : ‖w + 1‖ ^ (-(2 + α)) = ‖w + 1‖ ^ (-2 : ℝ) * ‖w + 1‖ ^ (-α) := by
        rw [← Real.rpow_add (zero_lt_one.trans_le (h_one_le_norm hw_half))]; congr 1; ring
      dsimp [F]
      rw [secondaryZetaReg_eq_mul_of_ne_one hw1, norm_mul, norm_mul, norm_pow, ← ofReal_neg,
        norm_cpow_ofReal_of_re_pos (by simp [hw]; norm_num) (-(2 + α)), hpow_split]
      calc ‖w - 1‖ ^ 2 * ‖secondaryZeta w‖ * (‖w + 1‖ ^ (-2 : ℝ) * ‖w + 1‖ ^ (-α))
          = (‖w - 1‖ ^ 2 * ‖w + 1‖ ^ (-2 : ℝ)) * (‖secondaryZeta w‖ * ‖w + 1‖ ^ (-α)) := by ring
        _ ≤ 1 * ((C₀ * |w.im| ^ α) * |w.im| ^ (-α)) :=
            mul_le_mul (hratio hw_half) (mul_le_mul hsec hpow_neg_le (by positivity)
              (by positivity)) (by positivity) zero_le_one
        _ = C₀ := by
            rw [one_mul, mul_assoc, ← Real.rpow_add (by linarith : 0 < |w.im|), add_neg_cancel,
              Real.rpow_zero, mul_one]
        _ ≤ C_bd := (le_max_left _ _).trans (le_max_left _ _)
    · push Not at him
      have hnw : ‖w‖ ≤ 3 / 2 := (norm_le_abs_re_add_abs_im w).trans
        (by rw [hw, abs_of_pos (by norm_num)]; linarith)
      have hcube : 1 + ‖w‖ ^ 3 ≤ 5 := by linarith [pow_le_pow_left₀ (norm_nonneg w) hnw 3]
      dsimp [F]; rw [norm_mul]
      exact ((mul_le_mul (hC_reg w hw_half) (h_pow_le_one hw_half) (norm_nonneg _)
        (by positivity)).trans (by nlinarith)).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hF_right : ∀ w : ℂ, w.re = 1 + δ → ‖F w‖ ≤ C_bd := fun w hw ↦ by
    have hw_half : 1 / 2 ≤ w.re := by linarith
    have hw1 : w ≠ 1 := fun h ↦ by rw [h, one_re] at hw; linarith
    have hsec : ‖secondaryZeta w‖ ≤ C_ser / δ ^ 2 := by
      have h := hC_ser (1 + δ) (by linarith) (by linarith) w.im
      rwa [show (1 + δ : ℝ) - 1 = δ by ring,
        ← show w = ((1 + δ : ℝ) : ℂ) + (w.im : ℂ) * I by apply Complex.ext <;> simp [hw] ] at h
    have hpow_le : ‖w + 1‖ ^ (-(2 + α)) ≤ ‖w + 1‖ ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (h_one_le_norm hw_half) (by linarith)
    dsimp [F]
    rw [secondaryZetaReg_eq_mul_of_ne_one hw1, norm_mul, norm_mul, norm_pow, ← ofReal_neg,
      norm_cpow_ofReal_of_re_pos (by simp [hw]; linarith) (-(2 + α))]
    calc ‖w - 1‖ ^ 2 * ‖secondaryZeta w‖ * ‖w + 1‖ ^ (-(2 + α))
        ≤ (‖w - 1‖ ^ 2 * ‖w + 1‖ ^ (-2 : ℝ)) * (C_ser / δ ^ 2) :=
          (mul_le_mul (mul_le_mul_of_nonneg_left hsec (sq_nonneg _)) hpow_le
            (by positivity) (by positivity)).trans_eq (by ring)
      _ ≤ C_bd := ((mul_le_mul_of_nonneg_right (hratio hw_half) (by positivity)).trans_eq
          (one_mul _)).trans (le_max_right _ _)
  refine ⟨9 * 3 ^ α * C_bd, by positivity, fun w hw_lo hw_hi him ↦ ?_⟩
  have hw1 : w ≠ 1 := fun h ↦ by rw [h, one_im, abs_zero] at him; linarith
  have hF_w : ‖F w‖ ≤ C_bd :=
    TauCeti.PhragmenLindelof.vertical_strip_of_isBigO_exp_rpow (by linarith : (1 / 2 : ℝ) < 1 + δ)
      hF_dc hF_growth hF_left hF_right ⟨hw_lo, hw_hi⟩
  have hwp1_pos : 0 < ‖w + 1‖ := zero_lt_one.trans_le (h_one_le_norm hw_lo)
  have hwm1_ge : |w.im| ≤ ‖w - 1‖ := by simpa using Complex.abs_im_le_norm (w - 1)
  have hwm1_pos : 0 < ‖w - 1‖ := lt_of_lt_of_le (by linarith) hwm1_ge
  have hwp1_le : ‖w + 1‖ ≤ 3 * |w.im| := by
    have hre_le : |(w + 1).re| ≤ 3 := by
      simp only [add_re, one_re]; rw [abs_of_pos (by linarith)]; linarith
    exact (norm_le_abs_re_add_abs_im (w + 1)).trans
      (by simp only [add_im, one_im, add_zero]; linarith)
  have hratio_up : ‖w + 1‖ ^ 2 / ‖w - 1‖ ^ 2 ≤ 9 := by
    rw [div_le_iff₀ (sq_pos_of_pos hwm1_pos)]
    have hle : ‖w + 1‖ ≤ 3 * ‖w - 1‖ := hwp1_le.trans (by linarith)
    nlinarith [norm_nonneg (w + 1), norm_nonneg (w - 1)]
  have hF_eq : ‖F w‖ = ‖w - 1‖ ^ 2 * ‖secondaryZeta w‖ / ‖w + 1‖ ^ (2 + α) := by
    dsimp [F]
    rw [secondaryZetaReg_eq_mul_of_ne_one hw1, norm_mul, norm_mul, norm_pow, ← ofReal_neg,
      norm_cpow_ofReal_of_re_pos (by simp; linarith) (-(2 + α)), Real.rpow_neg hwp1_pos.le,
      ← div_eq_mul_inv]
  have hsec_eq : ‖secondaryZeta w‖ = ‖F w‖ * (‖w + 1‖ ^ 2 / ‖w - 1‖ ^ 2) * ‖w + 1‖ ^ α := by
    rw [hF_eq, Real.rpow_add hwp1_pos, Real.rpow_two]; field_simp [hwm1_pos.ne', hwp1_pos.ne']
  rw [hsec_eq]
  exact (mul_le_mul (mul_le_mul hF_w hratio_up (by positivity) hC_bd_pos.le)
    ((Real.rpow_le_rpow (norm_nonneg _) hwp1_le hα).trans_eq
      (Real.mul_rpow (by norm_num) (abs_nonneg _))) (by positivity) (by positivity)).trans_eq
    (by ring)

/-! ### 2. Double-Pole Cauchy Residue Identity for the Perron Integral -/

private lemma boundary_rect_inv_sq_sub_eq_zero {z w p : ℂ}
    (hp : p ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im) :
    ((∫ u : ℝ in z.re..w.re, (((u : ℂ) + (z.im : ℂ) * I - p) ^ 2)⁻¹) -
      ∫ u : ℝ in z.re..w.re, (((u : ℂ) + (w.im : ℂ) * I - p) ^ 2)⁻¹) +
      I * (∫ y : ℝ in z.im..w.im, (((w.re : ℂ) + (y : ℂ) * I - p) ^ 2)⁻¹) -
      I * (∫ y : ℝ in z.im..w.im, (((z.re : ℂ) + (y : ℂ) * I - p) ^ 2)⁻¹) = 0 := by
  have hhoriz : ∀ (y₀ : ℝ), (y₀ = z.im ∨ y₀ = w.im) →
      ∫ u : ℝ in z.re..w.re, (((u : ℂ) + (y₀ : ℂ) * I - p) ^ 2)⁻¹ =
        -((w.re : ℂ) + (y₀ : ℂ) * I - p)⁻¹ + ((z.re : ℂ) + (y₀ : ℂ) * I - p)⁻¹ := fun y₀ hy₀ ↦ by
    have hne : ∀ u : ℝ, (u : ℂ) + (y₀ : ℂ) * I - p ≠ 0 := fun u h0 ↦ by
      have him := congrArg Complex.im h0
      simp only [add_im, ofReal_re, ofReal_im, mul_im, I_re, mul_zero, I_im, mul_one,
        add_zero, zero_add, sub_im, zero_im] at him
      rcases hy₀ with rfl | rfl <;> linarith [hp.2.1, hp.2.2]
    have hderiv : ∀ u ∈ Set.uIcc z.re w.re,
        HasDerivAt (fun x : ℝ ↦ -(((x : ℂ) + (y₀ : ℂ) * I - p)⁻¹))
          ((((u : ℂ) + (y₀ : ℂ) * I - p) ^ 2)⁻¹) u := fun u _ ↦
      (((by simpa using ((hasDerivAt_id u).ofReal_comp.add_const ((y₀ : ℂ) * I)).sub_const p :
        HasDerivAt (fun x : ℝ ↦ (x : ℂ) + (y₀ : ℂ) * I - p) 1 u)).inv (hne u)).neg.congr_deriv
        (by ring)
    have hcont : ContinuousOn (fun u : ℝ ↦ (((u : ℂ) + (y₀ : ℂ) * I - p) ^ 2)⁻¹)
        (Set.uIcc z.re w.re) :=
      (((Complex.continuous_ofReal.add continuous_const).sub continuous_const).pow
        2).continuousOn.inv₀ fun u _ ↦ pow_ne_zero 2 (hne u)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]; ring
  have hvert : ∀ (x₀ : ℝ), (x₀ = z.re ∨ x₀ = w.re) →
      I * (∫ y : ℝ in z.im..w.im, (((x₀ : ℂ) + (y : ℂ) * I - p) ^ 2)⁻¹) =
        -((x₀ : ℂ) + (w.im : ℂ) * I - p)⁻¹ + ((x₀ : ℂ) + (z.im : ℂ) * I - p)⁻¹ := fun x₀ hx₀ ↦ by
    have hne : ∀ y : ℝ, (x₀ : ℂ) + (y : ℂ) * I - p ≠ 0 := fun y h0 ↦ by
      have hre := congrArg Complex.re h0
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero, sub_re, zero_re] at hre
      rcases hx₀ with rfl | rfl <;> linarith [hp.1.1, hp.1.2]
    have hderiv : ∀ y ∈ Set.uIcc z.im w.im,
        HasDerivAt (fun t : ℝ ↦ -(((x₀ : ℂ) + (t : ℂ) * I - p)⁻¹))
          (I * (((x₀ : ℂ) + (y : ℂ) * I - p) ^ 2)⁻¹) y := fun y _ ↦
      (((by simpa using (((hasDerivAt_id y).ofReal_comp.mul_const I).const_add
          (x₀ : ℂ)).sub_const p :
        HasDerivAt (fun t : ℝ ↦ (x₀ : ℂ) + (t : ℂ) * I - p) I y)).inv (hne y)).neg.congr_deriv
        (by ring)
    have hcont : ContinuousOn (fun y : ℝ ↦ I * (((x₀ : ℂ) + (y : ℂ) * I - p) ^ 2)⁻¹)
        (Set.uIcc z.im w.im) :=
      continuousOn_const.mul (((continuous_const.add
        (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const).pow
        2 |>.continuousOn.inv₀ fun y _ ↦ pow_ne_zero 2 (hne y))
    rw [← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]; ring
  rw [hhoriz z.im (Or.inl rfl), hhoriz w.im (Or.inr rfl), hvert w.re (Or.inr rfl),
    hvert z.re (Or.inl rfl)]
  ring

/-- Derivative of the regularized secondary zeta function `secondaryZetaReg` at `s = 1`. -/
theorem hasDerivAt_secondaryZetaReg_one :
    HasDerivAt secondaryZetaReg (-(Real.log (2 * Real.pi) : ℂ) / (2 * (Real.pi : ℂ))) 1 := by
  let I_fn : ℂ → ℂ := fun s ↦ ∫ u in Set.Ioi (1 : ℝ), (rvmRemainder u : ℂ) * (u : ℂ) ^ (-s - 1)
  have hI_diff : DifferentiableAt ℂ I_fn 1 :=
    differentiableOn_secondaryZeta_integral.differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp : (0 : ℝ) < (1 : ℂ).re))
  have hQ_diff : DifferentiableAt ℂ (fun s ↦ secondaryZetaConst + s * I_fn s) 1 :=
    (differentiableAt_const _).add (differentiableAt_id.mul hI_diff)
  have h_sq : HasDerivAt (fun s : ℂ ↦ (s - 1) ^ 2) 0 1 :=
    (((hasDerivAt_id (1 : ℂ)).sub_const 1).pow 2).congr_deriv (by norm_num)
  have h_sq_Q : HasDerivAt (fun s : ℂ ↦ (s - 1) ^ 2 * (secondaryZetaConst + s * I_fn s)) 0 1 :=
    (h_sq.mul hQ_diff.hasDerivAt).congr_deriv (by norm_num)
  have h_lin : HasDerivAt
      (fun s : ℂ ↦
        1 / (2 * (Real.pi : ℂ)) - ((Real.log (2 * Real.pi) : ℂ) / (2 * (Real.pi : ℂ))) * (s - 1))
      (-(Real.log (2 * Real.pi) : ℂ) / (2 * (Real.pi : ℂ))) 1 :=
    ((hasDerivAt_const (1 : ℂ) _).sub
      (((hasDerivAt_id (1 : ℂ)).sub_const 1).const_mul _)).congr_deriv (by ring)
  simpa using (show HasDerivAt secondaryZetaReg
      (-(Real.log (2 * Real.pi) : ℂ) / (2 * (Real.pi : ℂ)) + 0) 1 from by
    rw [funext secondaryZetaReg_def]; exact h_lin.add h_sq_Q)

/-- Exact derivative value `deriv secondaryZetaReg 1 = -log (2π) / (2π)`. -/
theorem deriv_secondaryZetaReg_one :
    deriv secondaryZetaReg 1 = -(Real.log (2 * Real.pi) : ℂ) / (2 * (Real.pi : ℂ)) :=
  hasDerivAt_secondaryZetaReg_one.deriv

/-- Double-pole Cauchy residue identity for the shifted Perron integral of `secondaryZeta`:
for `0 < x`, `1 < c`, and `|τ| < T`, shifting the vertical line `Re s = c` left to `Re s = 1/2`
picks up the residue `zetaZeroOrdMainTerm x τ` at the double pole `ω = 1 - τ * I`. -/
theorem perron_integral_secondaryZeta_eq_mainTerm_add_contour {x c T τ : ℝ}
    (hx : 0 < x) (hc : 1 < c) (hτT : |τ| < T) :
    (1 / (2 * (Real.pi : ℂ))) *
        ∫ t in -T..T,
          secondaryZeta ((c : ℂ) + ((t + τ : ℝ) : ℂ) * I) *
            ((x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I)) =
      zetaZeroOrdMainTerm x τ +
        (1 / (2 * (Real.pi : ℂ) * I)) *
          ((∫ u in (1 / 2 : ℝ)..c,
              secondaryZeta ((u : ℂ) + ((T + τ : ℝ) : ℂ) * I) *
                ((x : ℂ) ^ ((u : ℂ) + (T : ℂ) * I) / ((u : ℂ) + (T : ℂ) * I))) -
            (∫ u in (1 / 2 : ℝ)..c,
              secondaryZeta ((u : ℂ) + ((-T + τ : ℝ) : ℂ) * I) *
                ((x : ℂ) ^ ((u : ℂ) + (-T : ℂ) * I) / ((u : ℂ) + (-T : ℂ) * I))) +
            I * ∫ t in -T..T,
              secondaryZeta ((1 / 2 : ℂ) + ((t + τ : ℝ) : ℂ) * I) *
                ((x : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) / ((1 / 2 : ℂ) + (t : ℂ) * I))) := by
  have hT_pos : 0 < T := lt_of_le_of_lt (abs_nonneg τ) hτT
  set z : ℂ := (1 / 2 : ℂ) + (-T : ℂ) * I
  set w : ℂ := (c : ℂ) + (T : ℂ) * I
  set ω : ℂ := (1 : ℂ) - (τ : ℂ) * I
  have hzre : z.re = 1 / 2 := by simp [z]
  have hzim : z.im = -T := by simp [z]
  have hwre : w.re = c := by simp [w]
  have hwim : w.im = T := by simp [w]
  have hω_in : ω ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im := by
    have hτ := abs_lt.mp hτT
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp [z, w, ω] <;> linarith
  have hω0 : ω ≠ 0 := fun h ↦ by have := congrArg Complex.re h; norm_num [ω] at this
  have hpi0 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  let f : ℂ → ℂ := fun s ↦ secondaryZeta (s + (τ : ℂ) * I) * ((x : ℂ) ^ s / s)
  let g : ℂ → ℂ := fun s ↦ secondaryZetaReg (s + (τ : ℂ) * I) * ((x : ℂ) ^ s / s)
  let g₁ : ℂ → ℂ := dslope g ω
  let g₂ : ℂ → ℂ := dslope g₁ ω
  have hU_mem : ({s : ℂ | 0 < s.re} : Set ℂ) ∈ 𝓝 ω :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp [ω])
  have hg_diff : DifferentiableOn ℂ g {s : ℂ | 0 < s.re} := by
    intro s hs
    have hreg : DifferentiableAt ℂ (fun u ↦ secondaryZetaReg (u + (τ : ℂ) * I)) s :=
      (differentiableOn_secondaryZetaReg.differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
          (by simpa using hs.out))).comp s (differentiableAt_id.add (differentiableAt_const _))
    have hpow : DifferentiableAt ℂ (fun u : ℂ ↦ (x : ℂ) ^ u) s := by
      rw [show (fun u : ℂ ↦ (x : ℂ) ^ u) = fun u ↦ Complex.exp ((Real.log x : ℂ) * u) by
        ext u; rw [cpow_def_of_ne_zero hx0, ofReal_log hx.le] ]
      exact ((differentiableAt_const _).mul differentiableAt_id).cexp
    have hs0 : s ≠ 0 := fun h ↦ by
      change 0 < s.re at hs; rw [h, zero_re] at hs; exact lt_irrefl 0 hs
    exact (hreg.mul (hpow.div differentiableAt_id hs0)).differentiableWithinAt
  have hg₂_diff : DifferentiableOn ℂ g₂ {s : ℂ | 0 < s.re} :=
    (Complex.differentiableOn_dslope hU_mem).mpr
      ((Complex.differentiableOn_dslope hU_mem).mpr hg_diff)
  have hrect_sub : Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im ⊆ {s : ℂ | 0 < s.re} := fun s hs ↦ by
    have h1 := hs.1
    rw [hzre, hwre, Set.uIcc_of_le (by linarith)] at h1
    change 0 < s.re; linarith [h1.1]
  have hg₂_rect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g₂ z w
    (hg₂_diff.mono hrect_sub)
  have hf_decomp : ∀ s : ℂ, s ≠ ω →
      f s = g ω * ((s - ω) ^ 2)⁻¹ + g₁ ω * (s - ω)⁻¹ + g₂ s := fun s hsω ↦ by
    have hsub_ne : s - ω ≠ 0 := sub_ne_zero.mpr hsω
    have hs1 : s + (τ : ℂ) * I ≠ 1 := fun h ↦ hsω (by dsimp [ω]; linear_combination h)
    have hg_d1 : g s - g ω = (s - ω) * g₁ s := by
      simpa [smul_eq_mul] using (sub_smul_dslope g ω s).symm
    have hg_d2 : g₁ s - g₁ ω = (s - ω) * g₂ s := by
      simpa [smul_eq_mul] using (sub_smul_dslope g₁ ω s).symm
    have hg_poly : g s = g ω + g₁ ω * (s - ω) + (s - ω) ^ 2 * g₂ s := by
      linear_combination hg_d1 + (s - ω) * hg_d2
    have hgf : g s = (s - ω) ^ 2 * f s := by
      dsimp [g, f]
      rw [secondaryZetaReg_eq_mul_of_ne_one hs1,
        show s + (τ : ℂ) * I - 1 = s - ω by dsimp [ω]; ring]
      ring
    exact mul_left_cancel₀ (pow_ne_zero 2 hsub_ne) (by
      rw [← hgf, hg_poly]; field_simp [hsub_ne])
  have hf_rect :
      ((∫ u : ℝ in z.re..w.re, f ((u : ℂ) + (z.im : ℂ) * I)) -
        ∫ u : ℝ in z.re..w.re, f ((u : ℂ) + (w.im : ℂ) * I)) +
        I * (∫ y : ℝ in z.im..w.im, f ((w.re : ℂ) + (y : ℂ) * I)) -
        I * (∫ y : ℝ in z.im..w.im, f ((z.re : ℂ) + (y : ℂ) * I)) =
        2 * (Real.pi : ℂ) * I * g₁ ω := by
    have h_edge : ∀ {γ : ℝ → ℂ} {a b : ℝ},
        MapsTo γ (Set.uIcc a b) {s : ℂ | 0 < s.re} → (∀ t ∈ Set.uIcc a b, γ t ≠ ω) →
        ContinuousOn γ (Set.uIcc a b) →
        ∫ t in a..b, f (γ t) = g ω * (∫ t in a..b, ((γ t - ω) ^ 2)⁻¹) +
          g₁ ω * (∫ t in a..b, (γ t - ω)⁻¹) + ∫ t in a..b, g₂ (γ t) := by
      intro γ a b hmap hne hγ_cont
      have hsub_ne : ∀ t ∈ Set.uIcc a b, γ t - ω ≠ 0 := fun t ht ↦ sub_ne_zero.mpr (hne t ht)
      have hi1 : IntervalIntegrable (fun t ↦ g ω * ((γ t - ω) ^ 2)⁻¹) volume a b :=
        (continuousOn_const.mul (((hγ_cont.sub continuousOn_const).pow 2).inv₀
          fun t ht ↦ pow_ne_zero 2 (hsub_ne t ht))).intervalIntegrable
      have hi2 : IntervalIntegrable (fun t ↦ g₁ ω * (γ t - ω)⁻¹) volume a b :=
        (continuousOn_const.mul ((hγ_cont.sub continuousOn_const).inv₀ hsub_ne)).intervalIntegrable
      have hi3 : IntervalIntegrable (fun t ↦ g₂ (γ t)) volume a b :=
        (hg₂_diff.continuousOn.comp hγ_cont hmap).intervalIntegrable
      rw [intervalIntegral.integral_congr (fun t ht ↦ hf_decomp (γ t) (hne t ht)),
        intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have h_horiz_edge : ∀ y₀ : ℝ, y₀ = z.im ∨ y₀ = w.im →
        ∫ u in z.re..w.re, f ((u : ℂ) + (y₀ : ℂ) * I) =
          g ω * (∫ u in z.re..w.re, (((u : ℂ) + (y₀ : ℂ) * I - ω) ^ 2)⁻¹) +
            g₁ ω * (∫ u in z.re..w.re, ((u : ℂ) + (y₀ : ℂ) * I - ω)⁻¹) +
            ∫ u in z.re..w.re, g₂ ((u : ℂ) + (y₀ : ℂ) * I) := fun y₀ hy₀ ↦
      h_edge (fun u hu ↦ by
          rw [hzre, hwre, Set.uIcc_of_le (by linarith)] at hu
          change 0 < ((u : ℂ) + (y₀ : ℂ) * I).re; simp; linarith [hu.1])
        (fun u _ h ↦ by
          have := congrArg Complex.im h
          simp only [add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im, mul_one,
            add_zero, zero_add] at this
          rcases hy₀ with rfl | rfl
          · simp [z, ω] at this; linarith [abs_lt.mp hτT]
          · simp [w, ω] at this; linarith [abs_lt.mp hτT])
        (Complex.continuous_ofReal.add continuous_const).continuousOn
    have h_vert_edge : ∀ x₀ : ℝ, x₀ = z.re ∨ x₀ = w.re →
        ∫ y in z.im..w.im, f ((x₀ : ℂ) + (y : ℂ) * I) =
          g ω * (∫ y in z.im..w.im, (((x₀ : ℂ) + (y : ℂ) * I - ω) ^ 2)⁻¹) +
            g₁ ω * (∫ y in z.im..w.im, ((x₀ : ℂ) + (y : ℂ) * I - ω)⁻¹) +
            ∫ y in z.im..w.im, g₂ ((x₀ : ℂ) + (y : ℂ) * I) := fun x₀ hx₀ ↦
      h_edge (fun _ _ ↦ by
          change 0 < ((x₀ : ℂ) + _).re
          rcases hx₀ with rfl | rfl
          · simp [hzre]
          · simp [hwre]; linarith)
        (fun y _ h ↦ by
          have := congrArg Complex.re h
          simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
            sub_self, add_zero] at this
          rcases hx₀ with rfl | rfl
          · simp [z, ω] at this
          · simp [w, ω] at this; linarith)
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
    rw [h_horiz_edge z.im (Or.inl rfl), h_horiz_edge w.im (Or.inr rfl),
      h_vert_edge w.re (Or.inr rfl), h_vert_edge z.re (Or.inl rfl)]
    simp only [smul_eq_mul] at hg₂_rect
    linear_combination g ω * boundary_rect_inv_sq_sub_eq_zero hω_in +
      g₁ ω * ExplicitPrimeAbundancy.integral_boundary_rect_inv_sub hω_in + hg₂_rect
  have hg₁_val : g₁ ω = zetaZeroOrdMainTerm x τ := by
    have hd1 : HasDerivAt (fun s : ℂ ↦ secondaryZetaReg (s + (τ : ℂ) * I))
        (-(Real.log (2 * Real.pi) : ℂ) / (2 * (Real.pi : ℂ))) ω := by
      have hreg1 := hasDerivAt_secondaryZetaReg_one
      rw [← show ω + (τ : ℂ) * I = 1 by dsimp [ω]; ring] at hreg1
      exact (hreg1.comp ω ((hasDerivAt_id ω).add_const ((τ : ℂ) * I))).congr_deriv (mul_one _)
    have hpow_d : HasDerivAt (fun s : ℂ ↦ (x : ℂ) ^ s) ((x : ℂ) ^ ω * (Real.log x : ℂ)) ω := by
      rw [show (fun s : ℂ ↦ (x : ℂ) ^ s) = fun s ↦ Complex.exp ((Real.log x : ℂ) * s) by
        ext s; rw [cpow_def_of_ne_zero hx0, ofReal_log hx.le] ]
      exact (((hasDerivAt_id ω).const_mul (Real.log x : ℂ)).cexp).congr_deriv (by
        rw [cpow_def_of_ne_zero hx0, ofReal_log hx.le]; dsimp; ring)
    have hprod : HasDerivAt g
        (-(Real.log (2 * Real.pi) : ℂ) / (2 * (Real.pi : ℂ)) * ((x : ℂ) ^ ω / ω) +
          secondaryZetaReg (ω + (τ : ℂ) * I) *
            (((x : ℂ) ^ ω * (Real.log x : ℂ) * ω - (x : ℂ) ^ ω * 1) / ω ^ 2)) ω :=
      hd1.mul (hpow_d.div (hasDerivAt_id ω) hω0)
    rw [show ω + (τ : ℂ) * I = 1 by dsimp [ω]; ring, secondaryZetaReg_one] at hprod
    have hderiv_eq : deriv g ω = zetaZeroOrdMainTerm x τ := by
      rw [hprod.deriv, zetaZeroOrdMainTerm_def]
      change _ = ((x : ℂ) ^ ω / (2 * (Real.pi : ℂ) * ω)) *
        ((Real.log (x / (2 * Real.pi)) : ℂ) - 1 / ω)
      rw [Real.log_div hx.ne' (by positivity), ofReal_sub]
      field_simp [hω0, hpi0]; ring
    rw [show g₁ ω = dslope g ω ω from rfl, dslope_same, hderiv_eq]
  have hrewrite : ∀ a : ℝ, (fun u : ℝ ↦ f ((u : ℂ) + (a : ℂ) * I)) = fun u : ℝ ↦
      secondaryZeta ((u : ℂ) + ((a + τ : ℝ) : ℂ) * I) *
        ((x : ℂ) ^ ((u : ℂ) + (a : ℂ) * I) / ((u : ℂ) + (a : ℂ) * I)) := fun a ↦ by
    ext u; dsimp [f]; congr 2; push_cast; ring
  have hrewrite_v : ∀ a : ℝ, (fun t : ℝ ↦ f ((a : ℂ) + (t : ℂ) * I)) = fun t : ℝ ↦
      secondaryZeta ((a : ℂ) + ((t + τ : ℝ) : ℂ) * I) *
        ((x : ℂ) ^ ((a : ℂ) + (t : ℂ) * I) / ((a : ℂ) + (t : ℂ) * I)) := fun a ↦ by
    ext t; dsimp [f]; congr 2; push_cast; ring
  rw [hzre, hzim, hwre, hwim, hg₁_val, hrewrite (-T), hrewrite T, hrewrite_v c,
    hrewrite_v (1 / 2)] at hf_rect
  simp only [ofReal_neg, ofReal_div, ofReal_one, ofReal_ofNat] at hf_rect
  have hsolved := congrArg (fun u : ℂ ↦ (1 / (2 * (Real.pi : ℂ) * I)) * u) hf_rect
  have hlhs : (1 / (2 * (Real.pi : ℂ) * I)) *
      (I * ∫ t in -T..T, secondaryZeta ((c : ℂ) + ((t + τ : ℝ) : ℂ) * I) *
        ((x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I))) =
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ t in -T..T, secondaryZeta ((c : ℂ) + ((t + τ : ℝ) : ℂ) * I) *
          ((x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I)) := by
    field_simp [hpi0, I_ne_zero]
  rw [show (1 / (2 * (Real.pi : ℂ) * I)) * (2 * (Real.pi : ℂ) * I * zetaZeroOrdMainTerm x τ) =
    zetaZeroOrdMainTerm x τ by field_simp [hpi0, I_ne_zero] ] at hsolved
  linear_combination hsolved - hlhs

/-! ### 3. Quantitative `ii) ⇒ i)` and Theorem 3 Equivalence -/

private lemma integral_inv_one_add_abs_eq {T : ℝ} (hT : 0 ≤ T) :
    ∫ t in -T..T, (1 + |t|)⁻¹ = 2 * Real.log (1 + T) := by
  have hcont : Continuous (fun t : ℝ ↦ (1 + |t|)⁻¹) :=
    (continuous_const.add continuous_abs).inv₀ fun t ↦ by dsimp; linarith [abs_nonneg t]
  have hright : ∫ t in (0 : ℝ)..T, (1 + |t|)⁻¹ = Real.log (1 + T) := by
    have hcongr : EqOn (fun t : ℝ ↦ (1 + |t|)⁻¹) (fun t : ℝ ↦ (1 + t)⁻¹) (Set.uIcc 0 T) :=
      fun t ht ↦ by rw [Set.uIcc_of_le hT] at ht; dsimp; rw [abs_of_nonneg ht.1]
    have hderiv : ∀ t ∈ Set.uIcc 0 T, HasDerivAt (fun y : ℝ ↦ Real.log (1 + y)) (1 + t)⁻¹ t :=
      fun t ht ↦ by
        rw [Set.uIcc_of_le hT] at ht
        exact ((Real.hasDerivAt_log (by linarith [ht.1] : 1 + t ≠ 0)).comp t
          ((hasDerivAt_id t).const_add 1)).congr_deriv (by ring)
    have hcr : ContinuousOn (fun t : ℝ ↦ (1 + t)⁻¹) (Set.uIcc 0 T) :=
      (continuous_const.add continuous_id).continuousOn.inv₀ fun t ht ↦ by
        rw [Set.uIcc_of_le hT] at ht; dsimp; linarith [ht.1]
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcr.intervalIntegrable]
    simp
  have hleft : ∫ t in -T..0, (1 + |t|)⁻¹ = Real.log (1 + T) := by
    have hcongr : EqOn (fun t : ℝ ↦ (1 + |t|)⁻¹) (fun t : ℝ ↦ (1 - t)⁻¹) (Set.uIcc (-T) 0) :=
      fun t ht ↦ by
        rw [Set.uIcc_of_le (by linarith)] at ht; dsimp; rw [abs_of_nonpos ht.2]; ring_nf
    have hderiv : ∀ t ∈ Set.uIcc (-T) 0, HasDerivAt (fun y : ℝ ↦ -Real.log (1 - y)) (1 - t)⁻¹ t :=
      fun t ht ↦ by
        rw [Set.uIcc_of_le (by linarith)] at ht
        exact (((Real.hasDerivAt_log (by linarith [ht.2] : 1 - t ≠ 0)).comp t
          ((hasDerivAt_id t).const_sub 1)).neg).congr_deriv (by ring)
    have hcl : ContinuousOn (fun t : ℝ ↦ (1 - t)⁻¹) (Set.uIcc (-T) 0) :=
      (continuous_const.sub continuous_id).continuousOn.inv₀ fun t ht ↦ by
        rw [Set.uIcc_of_le (by linarith)] at ht; dsimp; linarith [ht.2]
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcl.intervalIntegrable]
    simp only [sub_zero, Real.log_one, neg_zero, sub_neg_eq_add, zero_add]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (-T) 0) (hcont.intervalIntegrable 0 T), hleft, hright]; ring

private lemma norm_inv_half_add_mul_I_le (t : ℝ) :
    ‖(1 / 2 : ℂ) + (t : ℂ) * I‖⁻¹ ≤ 3 * (1 + |t|)⁻¹ := by
  have h8 : 0 ≤ 8 * (|t| - 1 / 8) ^ 2 + 9 / 8 := by positivity
  have hsq : (1 + |t|) ^ 2 ≤ (3 * ‖(1 / 2 : ℂ) + (t : ℂ) * I‖) ^ 2 := by
    rw [mul_pow, Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith [sq_abs t, h8]
  have hle : 1 + |t| ≤ 3 * ‖(1 / 2 : ℂ) + (t : ℂ) * I‖ := by
    nlinarith [abs_nonneg t, norm_nonneg ((1 / 2 : ℂ) + (t : ℂ) * I)]
  have hpos : 0 < ‖(1 / 2 : ℂ) + (t : ℂ) * I‖ := by
    have h0 : (1 / 2 : ℝ) ≤ ‖(1 / 2 : ℂ) + (t : ℂ) * I‖ := by
      simpa using Complex.abs_re_le_norm ((1 / 2 : ℂ) + (t : ℂ) * I)
    linarith
  have heq : ((1 + |t|) / 3)⁻¹ = 3 * (1 + |t|)⁻¹ := by rw [inv_div, div_eq_mul_inv]
  exact (inv_anti₀ (by positivity : 0 < (1 + |t|) / 3) (by linarith)).trans_eq heq

/-- Quantitative `ii) ⇒ i)` transfer: a critical-line bound
`‖secondaryZeta (1 / 2 + t * I)‖ ≤ C₀ * |t| ^ α` (`0 ≤ α`, `1 ≤ |t|`) yields for every `ε > 0`
a constant `C > 0` such that `‖zetaZeroOrdError x τ‖ ≤ C * |τ| ^ (α + ε) * x ^ (1 / 2)` for all
`2 ≤ x ≤ τ ^ 2`, shifting the Perron line to `c = 1 + min (ε / 4) 1` and truncating at
`T = 2 * |τ|`. -/
theorem exists_norm_zetaZeroOrdError_le_of_secondaryZeta_half_bound {α C₀ ε : ℝ}
    (hα : 0 ≤ α) (hC₀ : 0 < C₀) (hε : 0 < ε)
    (hhalf : ∀ t : ℝ, 1 ≤ |t| →
      ‖secondaryZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤ C₀ * |t| ^ α) :
    ∃ C : ℝ, 0 < C ∧ ∀ x τ : ℝ, 2 ≤ x → x ≤ τ ^ 2 →
      ‖zetaZeroOrdError x τ‖ ≤ C * |τ| ^ (α + ε) * x ^ (1 / 2 : ℝ) := by
  set δ : ℝ := min (ε / 4) 1
  have hδ0 : 0 < δ := lt_min (by linarith) one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδε : δ ≤ ε / 4 := min_le_left _ _
  set c : ℝ := 1 + δ
  have hc1 : 1 < c := by dsimp [c]; linarith
  have hc3 : c ≤ 3 := by dsimp [c]; linarith
  obtain ⟨C_PL, hC_PL_pos, hC_PL⟩ :=
    exists_norm_secondaryZeta_strip_le_of_half_bound hα hC₀ hδ0 hδ1 hhalf
  obtain ⟨C_sm, hC_sm_pos, hC_sm⟩ := exists_norm_secondaryZeta_half_small_im_le
  obtain ⟨C_per, hC_per_pos, hC_per⟩ := exists_norm_zetaZeroOrdExpSum_sub_perron_integral_le_general
  obtain ⟨C_main, hC_main_pos, hC_main⟩ := exists_norm_zetaZeroOrdMainIntegral_sub_mainTerm_le
  set K_small : ℝ := 50 * 4 * Real.log 4 + 1
  set K_per : ℝ := C_per * (1 / (2 * δ ^ 2) + 24 / ε ^ 2)
  set K_hor : ℝ := 3 * C_PL * 3 ^ α
  set K_vert : ℝ := 18 * max (C₀ * 3 ^ α) C_sm / ε
  set C_out : ℝ := max K_small (K_per + K_hor + K_vert + C_main)
  refine ⟨C_out, lt_max_of_lt_left (by positivity [Real.log_pos (by norm_num : (1 : ℝ) < 4)]),
    fun x τ hx hsq ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hsq_abs : x ≤ |τ| ^ 2 := by simpa [sq_abs] using hsq
  have hτ1 : 1 < |τ| := by
    by_contra hle; push Not at hle
    have h1 : |τ| ^ 2 ≤ 1 := by nlinarith [abs_nonneg τ]
    linarith
  have hτ0 : 0 < |τ| := zero_lt_one.trans hτ1
  have h_one_le_rhs : 1 ≤ |τ| ^ (α + ε) * x ^ (1 / 2 : ℝ) :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hτ1.le (by linarith))
      (Real.one_le_rpow hx1 (by norm_num))
  have hx_sqrt_pos : 0 < x ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hx0 _
  by_cases hτ2 : |τ| < 2
  · have hx4 : x ≤ 4 := hsq_abs.trans (by nlinarith [abs_nonneg τ])
    have htriv : ‖zetaZeroOrdError x τ‖ ≤ K_small := by
      have h1 := norm_zetaZeroOrdError_le_mul_x_log hx τ
      have h3 : 50 * x * Real.log x ≤ 50 * 4 * Real.log 4 :=
        mul_le_mul (by linarith) (Real.log_le_log hx0 hx4) (Real.log_nonneg hx1) (by norm_num)
      dsimp [K_small]; linarith
    exact htriv.trans ((((mul_one K_small).symm.trans_le (mul_le_mul_of_nonneg_left
      h_one_le_rhs (by positivity))).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (by positivity))).trans_eq (by ring))
  · push Not at hτ2
    set T : ℝ := 2 * |τ|
    have hT2 : 2 ≤ T := by dsimp [T]; linarith
    have hT0 : 0 < T := by linarith
    have hτT : |τ| < T := by dsimp [T]; linarith
    have hτ_le_sq : x ^ (1 / 2 : ℝ) ≤ |τ| :=
      (Real.rpow_le_rpow hx0.le (hsq_abs.trans_eq (Real.rpow_two |τ|).symm) (by norm_num)).trans_eq
        (by rw [← Real.rpow_mul (abs_nonneg τ), show (2 : ℝ) * (1 / 2) = 1 by norm_num,
          Real.rpow_one])
    have hxc_div_T : x ^ c / |τ| ≤ |τ| ^ (2 * δ) * x ^ (1 / 2 : ℝ) := by
      have hx_split : x ^ c = x ^ (1 / 2 : ℝ) * x ^ (1 / 2 + δ) := by
        rw [← Real.rpow_add hx0]; congr 1; dsimp [c]; ring
      have hxp : x ^ (1 / 2 + δ) ≤ |τ| ^ (1 + 2 * δ) :=
        (Real.rpow_le_rpow hx0.le (hsq_abs.trans_eq (Real.rpow_two |τ|).symm)
          (by linarith)).trans_eq (by rw [← Real.rpow_mul hτ0.le]; congr 1; ring)
      have hτ_split : |τ| ^ (1 + 2 * δ) = |τ| * |τ| ^ (2 * δ) := by
        rw [← Real.rpow_one_add' hτ0.le (by linarith : (1 : ℝ) + 2 * δ ≠ 0)]
      rw [hx_split, div_le_iff₀ hτ0]
      exact (mul_le_mul_of_nonneg_left hxp hx_sqrt_pos.le).trans_eq (by rw [hτ_split]; ring)
    have hτ_2δ : |τ| ^ (2 * δ) ≤ |τ| ^ (α + ε) :=
      Real.rpow_le_rpow_of_exponent_le hτ1.le (by linarith)
    let P : ℂ := (1 / (2 * (Real.pi : ℂ))) * ∫ t in -T..T,
      secondaryZeta ((c : ℂ) + ((t + τ : ℝ) : ℂ) * I) *
        ((x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I))
    let horInt : ℝ → ℂ := fun y₀ ↦ ∫ u in (1 / 2 : ℝ)..c,
      secondaryZeta ((u : ℂ) + ((y₀ + τ : ℝ) : ℂ) * I) *
        ((x : ℂ) ^ ((u : ℂ) + (y₀ : ℂ) * I) / ((u : ℂ) + (y₀ : ℂ) * I))
    let vertInt : ℂ := ∫ t in -T..T,
      secondaryZeta ((1 / 2 : ℂ) + ((t + τ : ℝ) : ℂ) * I) *
        ((x : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) / ((1 / 2 : ℂ) + (t : ℂ) * I))
    have h_per_bd : ‖zetaZeroOrdExpSum x τ - P‖ ≤ K_per * |τ| ^ (α + ε) * x ^ (1 / 2 : ℝ) := by
      have hterm1 : x ^ c / ((c - 1) ^ 2 * T) ≤
          (1 / (2 * δ ^ 2)) * |τ| ^ (α + ε) * x ^ (1 / 2 : ℝ) := by
        rw [show (c - 1 : ℝ) = δ by dsimp [c]; ring,
          show x ^ c / (δ ^ 2 * T) = (1 / (2 * δ ^ 2)) * (x ^ c / |τ|) by
            dsimp [T]; field_simp [hδ0.ne', hτ0.ne'] ]
        exact (mul_le_mul_of_nonneg_left (hxc_div_T.trans
          (mul_le_mul_of_nonneg_right hτ_2δ hx_sqrt_pos.le)) (by positivity)).trans_eq (by ring)
      have hlogx : Real.log x ≤ 2 * Real.log |τ| := by
        have h := Real.log_le_log hx0 hsq_abs
        rwa [← Real.rpow_natCast, Real.log_rpow hτ0, Nat.cast_ofNat] at h
      have hlogT : Real.log T ≤ 2 * Real.log |τ| := by
        dsimp [T]; rw [Real.log_mul two_ne_zero hτ0.ne']
        linarith [Real.log_le_log two_pos hτ2]
      have hlogτ_sq : (Real.log |τ|) ^ 2 ≤ (4 / ε ^ 2) * |τ| ^ (α + ε) := by
        have h1 : Real.log |τ| ≤ (2 / ε) * |τ| ^ (ε / 2) :=
          (log_le_rpow_div hτ1.le (half_pos hε)).trans_eq (by ring)
        calc (Real.log |τ|) ^ 2 ≤ ((2 / ε) * |τ| ^ (ε / 2)) ^ 2 :=
              pow_le_pow_left₀ (Real.log_pos hτ1).le h1 2
          _ = (4 / ε ^ 2) * |τ| ^ ε := by
              rw [mul_pow, ← Real.rpow_natCast (|τ| ^ (ε / 2)) 2, Nat.cast_ofNat,
                ← Real.rpow_mul hτ0.le]; ring_nf
          _ ≤ (4 / ε ^ 2) * |τ| ^ (α + ε) := mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hτ1.le (by linarith)) (by positivity)
      have hxT1 : x / T + 1 ≤ (3 / 2) * x ^ (1 / 2 : ℝ) := by
        have h1 : x / T ≤ (1 / 2) * x ^ (1 / 2 : ℝ) := by
          rw [div_le_iff₀ (by positivity)]
          exact ((mul_le_mul_of_nonneg_left hτ_le_sq hx_sqrt_pos.le).trans_eq'
            (by rw [← Real.rpow_add hx0]; norm_num)).trans_eq (by dsimp [T]; ring)
        linarith [Real.one_le_rpow hx1 (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have hterm2 : (x / T + 1) * Real.log x * Real.log T ≤
          (24 / ε ^ 2) * |τ| ^ (α + ε) * x ^ (1 / 2 : ℝ) := by
        calc (x / T + 1) * Real.log x * Real.log T
            ≤ ((3 / 2) * x ^ (1 / 2 : ℝ)) * (2 * Real.log |τ|) * (2 * Real.log |τ|) :=
              mul_le_mul (mul_le_mul hxT1 hlogx (Real.log_nonneg hx1) (by positivity))
                hlogT (Real.log_nonneg (by linarith [hT2]))
                (mul_nonneg (by positivity) (mul_nonneg zero_le_two (Real.log_nonneg hτ1.le)))
          _ = 6 * (Real.log |τ|) ^ 2 * x ^ (1 / 2 : ℝ) := by ring
          _ ≤ (24 / ε ^ 2) * |τ| ^ (α + ε) * x ^ (1 / 2 : ℝ) :=
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlogτ_sq (by norm_num))
                hx_sqrt_pos.le).trans_eq (by ring)
      exact (hC_per x T c τ hx hT2 hc1 hc3).trans (by dsimp [K_per]; nlinarith [hC_per_pos.le])
    have h_hor_bd : ∀ y₀ : ℝ, (y₀ = T ∨ y₀ = -T) →
        ‖horInt y₀‖ ≤ ((3 / 4) * C_PL * 3 ^ α) * |τ| ^ (α + ε) * x ^ (1 / 2 : ℝ) := fun y₀ hy₀ ↦ by
      dsimp only [horInt]
      have hy_abs : |y₀| = T := by rcases hy₀ with rfl | rfl <;> simp [abs_of_pos hT0]
      have hyτ_lo : 2 ≤ |y₀ + τ| := by
        have h1 : |y₀| - |τ| ≤ |y₀ + τ| := by
          linarith [abs_sub_abs_le_abs_add y₀ τ, le_abs_self (|y₀| - |τ|)]
        rw [hy_abs] at h1; dsimp [T] at h1; linarith
      have hyτ_hi : |y₀ + τ| ≤ 3 * |τ| :=
        (abs_add_le y₀ τ).trans_eq (by rw [hy_abs]; dsimp [T]; ring)
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
          (C := (C_PL * 3 ^ α) * |τ| ^ α * x ^ c / (2 * |τ|)) fun u hu ↦ ?_).trans ?_
      · rw [Set.uIoc_of_le (by linarith : (1 / 2 : ℝ) ≤ c)] at hu
        set w : ℂ := (u : ℂ) + ((y₀ + τ : ℝ) : ℂ) * I
        have hw_re : w.re = u := by simp [w]
        have hw_im : w.im = y₀ + τ := by simp [w]
        have hwim_hi : |w.im| ≤ 3 * |τ| := by rw [hw_im]; exact hyτ_hi
        have hmul_rp : C_PL * (3 * |τ|) ^ α = C_PL * 3 ^ α * |τ| ^ α := by
          rw [Real.mul_rpow (by norm_num) (abs_nonneg _)]; ring
        have hsec : ‖secondaryZeta w‖ ≤ C_PL * 3 ^ α * |τ| ^ α :=
          (hC_PL w (by linarith [hu.1, hw_re]) (by linarith [hu.2, hw_re])
              (by rw [hw_im]; exact hyτ_lo)).trans
            ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hwim_hi hα)
              hC_PL_pos.le).trans_eq hmul_rp)
        have hxp : ‖(x : ℂ) ^ ((u : ℂ) + (y₀ : ℂ) * I)‖ ≤ x ^ c := by
          rw [norm_cpow_eq_rpow_re_of_pos hx0, show ((u : ℂ) + (y₀ : ℂ) * I).re = u by simp]
          exact Real.rpow_le_rpow_of_exponent_le hx1 hu.2
        have hden : 2 * |τ| ≤ ‖(u : ℂ) + (y₀ : ℂ) * I‖ := by
          have := Complex.abs_im_le_norm ((u : ℂ) + (y₀ : ℂ) * I)
          simp only [add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im, mul_one,
            add_zero, zero_add] at this
          linarith [hy_abs]
        rw [norm_mul, norm_div]
        exact (mul_le_mul hsec (div_le_div₀ (by positivity) hxp (by positivity) hden)
          (by positivity) (by positivity)).trans_eq (by ring)
      · have hlen : |c - (1 / 2 : ℝ)| ≤ 3 / 2 := by
          rw [abs_of_pos (by linarith)]; dsimp [c]; linarith
        have hexp : |τ| ^ (α + 2 * δ) ≤ |τ| ^ (α + ε) :=
          Real.rpow_le_rpow_of_exponent_le hτ1.le (by linarith)
        calc (C_PL * 3 ^ α) * |τ| ^ α * x ^ c / (2 * |τ|) * |c - (1 / 2 : ℝ)|
            ≤ ((3 / 4) * C_PL * 3 ^ α) * (|τ| ^ α * (x ^ c / |τ|)) :=
              (mul_le_mul_of_nonneg_left hlen (by positivity)).trans_eq (by ring)
          _ ≤ ((3 / 4) * C_PL * 3 ^ α) * (|τ| ^ (α + 2 * δ) * x ^ (1 / 2 : ℝ)) :=
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hxc_div_T (by positivity))
                (by positivity)).trans_eq (by rw [Real.rpow_add hτ0]; ring)
          _ ≤ ((3 / 4) * C_PL * 3 ^ α) * |τ| ^ (α + ε) * x ^ (1 / 2 : ℝ) :=
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp hx_sqrt_pos.le)
                (by positivity)).trans_eq (by ring)
    have h_vert_bd : ‖vertInt‖ ≤ K_vert * |τ| ^ (α + ε) * x ^ (1 / 2 : ℝ) := by
      dsimp only [vertInt]
      set M_v : ℝ := max (C₀ * 3 ^ α) C_sm
      have hM_v_pos : 0 < M_v := lt_max_of_lt_left (by positivity)
      have hint_g : IntervalIntegrable (fun t : ℝ ↦ (M_v * |τ| ^ α * x ^ (1 / 2 : ℝ)) *
          (3 * (1 + |t|)⁻¹)) volume (-T) T :=
        (continuous_const.mul (continuous_const.mul ((continuous_const.add continuous_abs).inv₀
          fun t ↦ by dsimp; linarith [abs_nonneg t]))).intervalIntegrable (-T) T
      refine (intervalIntegral.norm_integral_le_of_norm_le (by linarith)
          (Eventually.of_forall fun t ht ↦ ?_) hint_g).trans ?_
      · have ht_le : |t| ≤ T := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
        have htτ_le : |t + τ| ≤ 3 * |τ| :=
          (abs_add_le t τ).trans (by dsimp [T] at ht_le; linarith)
        have hsec : ‖secondaryZeta ((1 / 2 : ℂ) + ((t + τ : ℝ) : ℂ) * I)‖ ≤ M_v * |τ| ^ α := by
          by_cases h1 : 1 ≤ |t + τ|
          · exact (hhalf (t + τ) h1).trans (((mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (abs_nonneg _) htτ_le hα) hC₀.le).trans_eq
                (by rw [Real.mul_rpow (by norm_num) (abs_nonneg _)]; ring)).trans
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
          · push Not at h1
            have hcsm : C_sm ≤ C_sm * |τ| ^ α := (mul_one C_sm).symm.trans_le
              (mul_le_mul_of_nonneg_left (Real.one_le_rpow hτ1.le hα) hC_sm_pos.le)
            exact (hC_sm (t + τ) (h1.le.trans (by norm_num))).trans
              (hcsm.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
        have hxp : ‖(x : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ = x ^ (1 / 2 : ℝ) := by
          rw [norm_cpow_eq_rpow_re_of_pos hx0]; simp
        rw [norm_mul, norm_div, hxp]
        exact (mul_le_mul hsec (mul_le_mul_of_nonneg_left (norm_inv_half_add_mul_I_le t)
          hx_sqrt_pos.le) (by positivity) (by positivity)).trans_eq (by ring)
      · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          integral_inv_one_add_abs_eq hT0.le]
        have hlog3 : Real.log 3 ≤ 2 * Real.log |τ| :=
          ((Real.log_le_log (by norm_num) (by norm_num : (3 : ℝ) ≤ 2 ^ (2 : ℕ))).trans_eq
            (by rw [Real.log_pow, Nat.cast_ofNat])).trans
            (by linarith [Real.log_le_log two_pos hτ2])
        have hlog_τ : Real.log (1 + T) ≤ 3 * Real.log |τ| :=
          ((Real.log_le_log (by positivity) (by dsimp [T]; linarith : 1 + T ≤ 3 * |τ|)).trans_eq
            (Real.log_mul (by norm_num) hτ0.ne')).trans (by linarith)
        have hlog_pow : Real.log |τ| ≤ (1 / ε) * |τ| ^ ε :=
          (log_le_rpow_div hτ1.le hε).trans_eq (by ring)
        have hlog1T : Real.log (1 + T) ≤ (3 / ε) * |τ| ^ ε :=
          (hlog_τ.trans (mul_le_mul_of_nonneg_left hlog_pow (by norm_num))).trans_eq (by ring)
        calc (M_v * |τ| ^ α * x ^ (1 / 2 : ℝ)) * (3 * (2 * Real.log (1 + T)))
            ≤ (M_v * |τ| ^ α * x ^ (1 / 2 : ℝ)) * (6 * ((3 / ε) * |τ| ^ ε)) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = K_vert * |τ| ^ (α + ε) * x ^ (1 / 2 : ℝ) := by
              rw [show (M_v * |τ| ^ α * x ^ (1 / 2 : ℝ)) * (6 * ((3 / ε) * |τ| ^ ε)) =
                (18 * M_v / ε) * (|τ| ^ α * |τ| ^ ε) * x ^ (1 / 2 : ℝ) by ring,
                ← Real.rpow_add hτ0]
    have h_res_diff : ‖P - zetaZeroOrdMainTerm x τ‖ ≤
        (K_hor + K_vert) * |τ| ^ (α + ε) * x ^ (1 / 2 : ℝ) := by
      have hsub : P - zetaZeroOrdMainTerm x τ =
          (1 / (2 * (Real.pi : ℂ) * I)) * (horInt T - horInt (-T) + I * vertInt) := by
        dsimp only [P, horInt, vertInt]
        rw [perron_integral_secondaryZeta_eq_mainTerm_add_contour hx0 hc1 hτT]
        simp only [ofReal_neg]; ring
      have hfac1 : ‖1 / (2 * (Real.pi : ℂ) * I)‖ ≤ 1 := by
        rw [norm_div, norm_one, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
        exact (div_le_one (by positivity)).mpr (by linarith [Real.two_le_pi])
      have htri : ‖horInt T - horInt (-T) + I * vertInt‖ ≤
          ‖horInt T‖ + ‖horInt (-T)‖ + ‖vertInt‖ := by
        have h1 := norm_add_le (horInt T - horInt (-T)) (I * vertInt)
        rw [norm_mul, Complex.norm_I, one_mul] at h1
        linarith [norm_sub_le (horInt T) (horInt (-T))]
      have hinner : ‖horInt T - horInt (-T) + I * vertInt‖ ≤
          (K_hor + K_vert) * |τ| ^ (α + ε) * x ^ (1 / 2 : ℝ) := by
        refine (htri.trans (add_le_add (add_le_add (h_hor_bd T (Or.inl rfl))
          (h_hor_bd (-T) (Or.inr rfl))) h_vert_bd)).trans ?_
        rw [show ((3 / 4) * C_PL * 3 ^ α) * |τ| ^ (α + ε) * x ^ (1 / 2 : ℝ) +
          ((3 / 4) * C_PL * 3 ^ α) * |τ| ^ (α + ε) * x ^ (1 / 2 : ℝ) +
          K_vert * |τ| ^ (α + ε) * x ^ (1 / 2 : ℝ) =
          ((3 / 2) * C_PL * 3 ^ α + K_vert) * |τ| ^ (α + ε) * x ^ (1 / 2 : ℝ) by ring]
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
          hx_sqrt_pos.le
        dsimp [K_hor]; linarith [show 0 ≤ C_PL * 3 ^ α by positivity]
      rw [hsub, norm_mul]
      exact (mul_le_mul hfac1 hinner (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    have h_main_bd : ‖zetaZeroOrdMainTerm x τ - zetaZeroOrdMainIntegral x τ‖ ≤
        C_main * |τ| ^ (α + ε) * x ^ (1 / 2 : ℝ) := by
      rw [norm_sub_rev]
      exact (hC_main x τ hx0).trans ((((mul_one C_main).symm.trans_le
        (mul_le_mul_of_nonneg_left h_one_le_rhs hC_main_pos.le))).trans_eq (by ring))
    rw [show zetaZeroOrdError x τ = (zetaZeroOrdExpSum x τ - P) + (P - zetaZeroOrdMainTerm x τ) +
        (zetaZeroOrdMainTerm x τ - zetaZeroOrdMainIntegral x τ) by rw [zetaZeroOrdError_def]; ring]
    have hsum_eq : K_per * |τ| ^ (α + ε) * x ^ (1 / 2 : ℝ) +
        (K_hor + K_vert) * |τ| ^ (α + ε) * x ^ (1 / 2 : ℝ) +
        C_main * |τ| ^ (α + ε) * x ^ (1 / 2 : ℝ) =
        (K_per + K_hor + K_vert + C_main) * |τ| ^ (α + ε) * x ^ (1 / 2 : ℝ) := by ring
    exact ((((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
      (add_le_add (add_le_add h_per_bd h_res_diff) h_main_bd)).trans_eq hsum_eq).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
        hx_sqrt_pos.le)

/-- Every-`ε > 0` transfer (`ii) ⇒ i)`): if for every `ε > 0` one has
`‖secondaryZeta (1 / 2 + t * I)‖ ≤ C * |t| ^ (A + ε)` on `1 ≤ |t|` (`A ≥ 0`), then for every
`ε > 0` one has `‖zetaZeroOrdError x τ‖ ≤ C * |τ| ^ (A + ε) * x ^ (1 / 2)` on
`2 ≤ x ≤ τ ^ 2`. -/
theorem zetaZeroOrdError_bound_of_secondaryZeta_half_bound {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
      1 ≤ |t| → ‖secondaryZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤ C * |t| ^ (A + ε)) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ x τ : ℝ,
      2 ≤ x → x ≤ τ ^ 2 → ‖zetaZeroOrdError x τ‖ ≤ C * |τ| ^ (A + ε) * x ^ (1 / 2 : ℝ) := by
  intro ε hε
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := h (ε / 2) (half_pos hε)
  obtain ⟨C, hC_pos, hC⟩ := exists_norm_zetaZeroOrdError_le_of_secondaryZeta_half_bound
    (by linarith : 0 ≤ A + ε / 2) hC₀_pos (half_pos hε) hC₀
  refine ⟨C, hC_pos, fun x τ hx hsq ↦ ?_⟩
  simpa only [show A + ε / 2 + ε / 2 = A + ε by ring] using hC x τ hx hsq

/-- Theorem 3: for every `A ∈ [0, 1/2]`, the error bound
`‖zetaZeroOrdError x τ‖ ≪ |τ| ^ (A + ε) * x ^ (1 / 2)` on `2 ≤ x ≤ τ ^ 2` (for all `ε > 0`) is
equivalent to the critical-line growth bound `‖secondaryZeta (1 / 2 + t * I)‖ ≪ |t| ^ (A + ε)` on
`1 ≤ |t|` (for all `ε > 0`). -/
theorem theorem3_order_equivalence {A : ℝ} (hA : A ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ x τ : ℝ,
      2 ≤ x → x ≤ τ ^ 2 → ‖zetaZeroOrdError x τ‖ ≤ C * |τ| ^ (A + ε) * x ^ (1 / 2 : ℝ)) ↔
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
      1 ≤ |t| → ‖secondaryZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤ C * |t| ^ (A + ε)) :=
  ⟨secondaryZeta_half_bound_of_zetaZeroOrdError_bound hA.1,
    zetaZeroOrdError_bound_of_secondaryZeta_half_bound hA.1⟩

/-- Specialization of Theorem 3 at `A = 0`: `ZetaZeroOrdinateLindelofHypothesis` (`LH(γ)`) is
equivalent to `‖secondaryZeta (1 / 2 + t * I)‖ ≪ |t| ^ ε` (`∀ ε > 0`, `1 ≤ |t|`). -/
theorem zetaZeroOrdinateLindelofHypothesis_iff_secondaryZeta_half_bound :
    ZetaZeroOrdinateLindelofHypothesis ↔
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
        1 ≤ |t| → ‖secondaryZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤ C * |t| ^ ε := by
  rw [zetaZeroOrdinateLindelofHypothesis_iff_le_sq]
  simpa using theorem3_order_equivalence (A := 0) ⟨le_rfl, by norm_num⟩

/-- Unconditional joint instantiation of both sides of Theorem 3 at `A = 1 / 2`. -/
theorem exists_joint_order_equivalence_witness :
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ x τ : ℝ,
      2 ≤ x → x ≤ τ ^ 2 → ‖zetaZeroOrdError x τ‖ ≤ C * |τ| ^ (1 / 2 + ε) * x ^ (1 / 2 : ℝ)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
      1 ≤ |t| → ‖secondaryZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤ C * |t| ^ (1 / 2 + ε)) := by
  refine ⟨exists_norm_zetaZeroOrdError_le_half_add, fun ε hε ↦ ?_⟩
  obtain ⟨C_half, hC_half_pos, hC_half⟩ := exists_norm_secondaryZeta_half_le
  obtain ⟨C_sm, hC_sm_pos, hC_sm⟩ := exists_norm_secondaryZeta_half_small_im_le
  refine ⟨max (C_half / ε) C_sm, lt_max_of_lt_left (div_pos hC_half_pos hε), fun t ht1 ↦ ?_⟩
  have ht0 : 0 < |t| := zero_lt_one.trans_le ht1
  by_cases ht2 : 2 ≤ |t|
  · have hlog : Real.log |t| ≤ (1 / ε) * |t| ^ ε := (log_le_rpow_div ht1 hε).trans_eq (by ring)
    exact (hC_half t ht2).trans ((mul_le_mul_of_nonneg_left hlog (by positivity)).trans_eq
      (by rw [show C_half * |t| ^ (1 / 2 : ℝ) * ((1 / ε) * |t| ^ ε) =
        (C_half / ε) * (|t| ^ (1 / 2 : ℝ) * |t| ^ ε) by ring, ← Real.rpow_add ht0]) |>.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  · push Not at ht2
    have hcsm : C_sm ≤ C_sm * |t| ^ (1 / 2 + ε) := (mul_one C_sm).symm.trans_le
      (mul_le_mul_of_nonneg_left (Real.one_le_rpow ht1 (by linarith)) hC_sm_pos.le)
    exact (hC_sm t ht2.le).trans
      (hcsm.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))

/-! ### 4. Section 6 `T = τ²` Vertical-Bound Disproof -/

/-- For every `|τ| ≥ 1`, the shifted ordinate `|t + τ| ^ A` attains `|τ| ^ (2 * A)` on
`t ∈ [-τ², τ²]` (at `t = τ² - τ` for `τ ≥ 1`, and `t = -τ² - τ` for `τ ≤ -1`). -/
theorem im_add_tau_sq_attainment {A τ : ℝ} (hτ : 1 ≤ |τ|) :
    ∃ t ∈ Set.Icc (-(τ ^ 2)) (τ ^ 2), |t + τ| ^ A = |τ| ^ (2 * A) := by
  rcases le_or_gt 0 τ with hnonneg | hneg
  · have hτ1 : 1 ≤ τ := by rwa [abs_of_nonneg hnonneg] at hτ
    refine ⟨τ ^ 2 - τ, ⟨by nlinarith, by nlinarith⟩, ?_⟩
    rw [show τ ^ 2 - τ + τ = τ ^ 2 by ring, abs_of_nonneg (sq_nonneg τ), abs_of_nonneg hnonneg,
      ← Real.rpow_natCast τ 2, Nat.cast_ofNat, ← Real.rpow_mul hnonneg, mul_comm]
  · have hτ1 : τ ≤ -1 := by linarith [abs_of_neg hneg]
    refine ⟨-(τ ^ 2) - τ, ⟨by nlinarith, by nlinarith⟩, ?_⟩
    rw [show -(τ ^ 2) - τ + τ = -(τ ^ 2) by ring, abs_neg, abs_of_nonneg (sq_nonneg τ),
      ← sq_abs τ, ← Real.rpow_natCast |τ| 2, Nat.cast_ofNat, ← Real.rpow_mul (abs_nonneg τ),
      mul_comm]

private lemma not_rpow_im_add_tau_le_on_tau_sq {β γ : ℝ} (hβγ : γ < 2 * β) :
    ¬ ∃ C : ℝ, ∀ τ : ℝ, 1 ≤ |τ| → ∀ t ∈ Set.Icc (-(τ ^ 2)) (τ ^ 2),
      |t + τ| ^ β ≤ C * |τ| ^ γ := by
  rintro ⟨C, hC⟩
  have hev := ((tendsto_rpow_atTop (sub_pos.mpr hβγ)).eventually_gt_atTop C).and
    (eventually_ge_atTop (1 : ℝ))
  obtain ⟨τ, hC_lt, hτ1⟩ := hev.exists
  have hτ0 : 0 < τ := zero_lt_one.trans_le hτ1
  have hbd := hC τ (by rwa [abs_of_pos hτ0]) (τ ^ 2 - τ) ⟨by nlinarith, by nlinarith⟩
  rw [show τ ^ 2 - τ + τ = τ ^ 2 by ring, abs_of_nonneg (sq_nonneg τ), abs_of_pos hτ0,
    ← Real.rpow_natCast τ 2, Nat.cast_ofNat, ← Real.rpow_mul hτ0.le] at hbd
  have hmul := mul_le_mul_of_nonneg_right hbd (Real.rpow_nonneg hτ0.le (-γ))
  rw [← Real.rpow_add hτ0, mul_assoc, ← Real.rpow_add hτ0, add_neg_cancel, Real.rpow_zero,
    mul_one, show (2 : ℝ) * β + -γ = 2 * β - γ by ring] at hmul
  linarith

/-- Disproof of the uniform `O(|τ| ^ (A + ε))` bound on `|t + τ| ^ A` across `[-τ², τ²]` when
`ε < A`: because `|t + τ| ^ A` reaches `|τ| ^ (2 * A)` at `t = τ² - τ`, no constant `C` can
bound `|t + τ| ^ A ≤ C * |τ| ^ (A + ε)` uniformly on `|τ| ≥ 1` and `t ∈ [-τ², τ²]`. -/
theorem not_im_add_tau_le_on_tau_sq {A ε : ℝ} (hεA : ε < A) :
    ¬ ∃ C : ℝ, ∀ τ : ℝ, 1 ≤ |τ| → ∀ t ∈ Set.Icc (-(τ ^ 2)) (τ ^ 2),
      |t + τ| ^ A ≤ C * |τ| ^ (A + ε) :=
  not_rpow_im_add_tau_le_on_tau_sq (by linarith)

/-- Disproof of the Section 6 `T = τ²` vertical estimate (`arXiv_version.tex`, line 529):
for any `A ≥ 0` and `ε > 0`, no constant `C` can bound `|t + τ| ^ (A + ε) ≤ C * |τ| ^ (A + ε)`
uniformly across `|τ| ≥ 1` and `t ∈ [-τ², τ²]`. -/
theorem not_section6_tau_sq_bound {A ε : ℝ} (hA : 0 ≤ A) (hε : 0 < ε) :
    ¬ ∃ C : ℝ, ∀ τ : ℝ, 1 ≤ |τ| → ∀ t ∈ Set.Icc (-(τ ^ 2)) (τ ^ 2),
      |t + τ| ^ (A + ε) ≤ C * |τ| ^ (A + ε) :=
  not_rpow_im_add_tau_le_on_tau_sq (by linarith)

end Papers.arxiv_2505_14228
