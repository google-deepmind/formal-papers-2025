module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yusuf Fayziev, Shakhnoza Jumaeva, "On the
   Cauchy problem for the Langevin-type fractional equation", arXiv:2505.08252v1,
   https://arxiv.org/abs/2505.08252v1, DOI: https://doi.org/10.29229/uzmj.2025-2-10. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FractionalCalculus.ComplexRLDifferintegral
public import PaperLib.Analysis.SpecialFunctions.CaputoLimit
public import PaperLib.Analysis.SpecialFunctions.MittagLeffler

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import PaperLib.Analysis.FractionalCalculus.PrabhakarKernel
import PaperLib.Analysis.SpecialFunctions.MittagLefflerSectorial
import TauCeti.Analysis.Complex.SectorBounds

/-!
# Mittag-Leffler Estimates and Fractional Calculus Identities

Develops uniform negative-axis decay bounds, power-weighted decay estimates, fractional
power-kernel derivatives and Riemann–Liouville integrals, and Caputo/Riemann–Liouville
differentiation identities for Mittag-Leffler functions.

## Main declarations

- `Papers.arxiv_2505_08252.Complex.exists_norm_mittagLeffler_neg_uniform_le`,
  `Papers.arxiv_2505_08252.Complex.exists_norm_mittagLeffler_neg_le`,
  `Papers.arxiv_2505_08252.Real.exists_abs_mittagLeffler_neg_uniform_le`,
  `Papers.arxiv_2505_08252.Real.exists_abs_mittagLeffler_neg_le`:
  uniform negative-axis decay $\|E_{\alpha, \mu}(-t)\| \le C / (1 + t)$ independent of both
  $t \ge 0$ and $\alpha \in (0, 1)$, with fixed-$\alpha$ specializations.
- `Papers.arxiv_2505_08252.Complex.exists_norm_rpow_mul_mittagLeffler_neg_le_of_nonneg`,
  `Papers.arxiv_2505_08252.Complex.exists_norm_rpow_mul_mittagLeffler_neg_le`,
  `Papers.arxiv_2505_08252.Real.exists_abs_rpow_mul_mittagLeffler_neg_le_of_nonneg`,
  `Papers.arxiv_2505_08252.Real.exists_abs_rpow_mul_mittagLeffler_neg_le`: power-weighted decay
  bounds $\|t^{\alpha - 1} E_{\alpha, \mu}(-\lambda t^\alpha)\| \le C \lambda^{\varepsilon - 1}
  t^{\varepsilon \alpha - 1}$ for $\alpha, \varepsilon \in (0, 1)$, $\lambda > 0$, and $t \ge 0$.
- `Papers.arxiv_2505_08252.Real.hasDerivAt_rpow_mul_mittagLeffler`,
  `Papers.arxiv_2505_08252.Complex.hasDerivAt_ofReal_cpow_mul_mittagLeffler`,
  `Papers.arxiv_2505_08252.Complex.hasDerivAt_ofReal_rpow_mul_mittagLeffler`: fractional
  power-kernel derivatives on $(0, \infty)$.
- `Papers.arxiv_2505_08252.MeasureTheory.riemannLiouvilleIntegral_ofReal_rpow_mul_mittagLeffler`,
  `Papers.arxiv_2505_08252.MeasureTheory.riemannLiouvilleIntegral_cpow_mul_mittagLeffler`,
  `Papers.arxiv_2505_08252.MeasureTheory.riemannLiouvilleIntegral_rpow_mul_mittagLeffler`:
  Riemann–Liouville fractional integral action on
  $s^{\beta - 1} E_{\alpha, \beta}(\lambda s^\alpha)$.
- `Papers.arxiv_2505_08252.MeasureTheory.caputoDeriv_ofReal_mittagLefflerOne_rpow`,
  `Papers.arxiv_2505_08252.MeasureTheory.caputoDeriv_cpow_mittagLefflerOne_rpow`,
  `Papers.arxiv_2505_08252.MeasureTheory.caputoDeriv_mittagLefflerOne_rpow`,
  `Papers.arxiv_2505_08252.MeasureTheory.iteratedDeriv_ofReal_mittagLefflerOne_rpow_nat`,
  `Papers.arxiv_2505_08252.MeasureTheory.iteratedDeriv_mittagLefflerOne_rpow_nat`,
  `Papers.arxiv_2505_08252.MeasureTheory.caputoDerivOrder_ofReal_mittagLefflerOne_rpow`,
  `Papers.arxiv_2505_08252.MeasureTheory.caputoDerivOrder_cpow_mittagLefflerOne_rpow`,
  `Papers.arxiv_2505_08252.MeasureTheory.caputoDerivOrder_mittagLefflerOne_rpow`,
  `Papers.arxiv_2505_08252.MeasureTheory.caputoDerivOrder_ofReal_mittagLefflerOne_rpow_pos`,
  `Papers.arxiv_2505_08252.MeasureTheory.caputoDerivOrder_mittagLefflerOne_rpow_pos`: Caputo
  eigenfunction identities for $E_\alpha(\lambda t^\alpha)$ across $0 < \alpha < 1$ and
  $\alpha > 0$.
- `Papers.arxiv_2505_08252.MeasureTheory.riemannLiouvilleDeriv_ofReal_rpow_mul_mittagLeffler`,
  `Papers.arxiv_2505_08252.MeasureTheory.riemannLiouvilleDeriv_cpow_mul_mittagLeffler`,
  `Papers.arxiv_2505_08252.MeasureTheory.riemannLiouvilleDeriv_rpow_mul_mittagLeffler`,
  `Papers.arxiv_2505_08252.MeasureTheory.riemannLiouvilleDeriv_cpow_mul_mittagLeffler_complex`,
  `Papers.arxiv_2505_08252.MeasureTheory.complexRLDifferintegral_cpow_mul_mittagLeffler`,
  `Papers.arxiv_2505_08252.MeasureTheory.caputoDeriv_ofReal_rpow_mul_mittagLeffler_of_one_lt`,
  `Papers.arxiv_2505_08252.MeasureTheory.caputoDeriv_cpow_mul_mittagLeffler_of_one_lt`,
  `Papers.arxiv_2505_08252.MeasureTheory.caputoDeriv_rpow_mul_mittagLeffler_of_one_lt`,
  `Papers.arxiv_2505_08252.MeasureTheory.caputoDeriv_cpow_mul_mittagLeffler_of_one_lt_re`,
  `Papers.arxiv_2505_08252.MeasureTheory.caputoDerivOrder_cpow_mul_mittagLeffler_of_lt_re`,
  `Papers.arxiv_2505_08252.MeasureTheory.complexCaputoDeriv_cpow_mul_mittagLeffler_of_lt_re`,
  `Papers.arxiv_2505_08252.MeasureTheory.complexCaputoDeriv_cpow_mul_mittagLeffler_of_one_lt_re`,
  `MeasureTheory.caputoDeriv_mittagLefflerOne_ne_riemannLiouvilleDeriv_witness`:
  Riemann–Liouville and Caputo fractional differentiation of
  $t^{\beta - 1} E_{\alpha, \beta}(\lambda t^\alpha)$ (including full complex orders $\gamma$
  and $\beta$), with a $\beta = 1$ boundary-defect separation witness.

## Source correspondence

* `main.tex`: Lemma 2.1 (`exists_norm_mittagLeffler_neg*`,
  `exists_abs_mittagLeffler_neg*`), Lemma 2.2 (`exists_norm_rpow_mul_mittagLeffler_neg*`,
  `exists_abs_rpow_mul_mittagLeffler_neg*`), Lemma 2.3 (`caputoDeriv*_mittagLefflerOne*`,
  `iteratedDeriv*_mittagLefflerOne*`), Lemma 2.4 (`riemannLiouvilleDeriv_*mittagLeffler*`,
  `complexRLDifferintegral_cpow_mul_mittagLeffler`,
  `caputoDeriv_*rpow_mul_mittagLeffler*`, `complexCaputoDeriv_cpow_mul_mittagLeffler_*`).
-/

public section

namespace Papers.arxiv_2505_08252

open Filter MeasureTheory Set
open scoped Real Topology

section
open _root_.Complex
namespace Complex

/-! ### Uniform Negative-Axis Decay (Lemma 2.1) -/

private lemma tendsto_kappa_exp_add_mul_atBot {κ : ℝ} (hκ : κ < 0) (M C : ℝ) :
    Tendsto (fun u : ℝ ↦ κ * Real.exp u + M * u + C) atTop atBot := by
  have h1 : Tendsto (fun u : ℝ ↦ M * (u / Real.exp u)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := M)).mul
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).congr fun u ↦ by
        simp [Real.exp_neg, div_eq_mul_inv])
  have h2 : Tendsto (fun u : ℝ ↦ C / Real.exp u) atTop (𝓝 0) := by
    simpa [Real.exp_neg, div_eq_mul_inv] using
      (tendsto_const_nhds (x := C)).mul Real.tendsto_exp_neg_atTop_nhds_zero
  have hfac : Tendsto (fun u : ℝ ↦ κ + (M * (u / Real.exp u) + C / Real.exp u)) atTop (𝓝 κ) := by
    simpa using tendsto_const_nhds.add (h1.add h2)
  refine (Tendsto.atTop_mul_neg hκ Real.tendsto_exp_atTop hfac).congr fun u ↦ ?_
  have hexp : Real.exp u ≠ 0 := (Real.exp_pos u).ne'
  field_simp [hexp]; ring

private lemma integrableOn_exp_superexp_Ioi {κ : ℝ} (hκ : κ < 0) (M C : ℝ) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (κ * Real.exp u + M * u + C)) (Set.Ioi 0) := by
  have hdom : ∀ᶠ u : ℝ in atTop, Real.exp (κ * Real.exp u + M * u + C) ≤ Real.exp (-u) := by
    filter_upwards [(tendsto_kappa_exp_add_mul_atBot hκ (M + 1) C).eventually_le_atBot 0] with u hu
    exact Real.exp_le_exp.mpr (by linarith)
  obtain ⟨R, hR⟩ := eventually_atTop.mp hdom
  let b : ℝ := max 0 R
  have h1 : IntegrableOn (fun u : ℝ ↦ Real.exp (κ * Real.exp u + M * u + C)) (Set.Ioc 0 b) :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h2 : IntegrableOn (fun u : ℝ ↦ Real.exp (κ * Real.exp u + M * u + C)) (Set.Ioi b) := by
    refine (integrableOn_exp_mul_Ioi (a := -1) (by norm_num) b).mono'
      (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    simpa [neg_one_mul] using hR u (le_trans (le_max_right 0 R) (le_of_lt hu))
  rw [(Set.Ioc_union_Ioi_eq_Ioi (le_max_left 0 R)).symm]
  exact h1.union h2

private lemma norm_exp_alpha_mul_add_nonneg_ge {α : ℝ} (hα : α ∈ Set.Ioo 0 1) {w : ℂ}
    (hw_re : 0 ≤ w.re) (hw_im : |w.im| ≤ 3 * π / 4) {t : ℝ} (ht : 0 ≤ t) :
    ((1 - Real.cos (π / 4)) / 2) * (1 + t) ≤ ‖Complex.exp ((α : ℂ) * w) - (-t : ℂ)‖ := by
  let s : ℂ := Complex.exp ((α : ℂ) * w)
  have hsub : Complex.exp ((α : ℂ) * w) - (-t : ℂ) = s + (t : ℂ) := by dsimp only [s]; ring
  have hs_split :
      s = ((Real.exp (α * w.re) : ℝ) : ℂ) * Complex.exp (((α * w.im : ℝ) : ℂ) * I) := by
    dsimp only [s]; rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  have harg_exp : (Complex.exp (((α * w.im : ℝ) : ℂ) * I)).arg = α * w.im := by
    rw [Complex.arg_exp_mul_I, toIocMod_eq_self]
    have hbd : |α * w.im| ≤ 3 * π / 4 := by
      rw [abs_mul, abs_of_pos hα.1]; nlinarith [hα.2, hw_im, abs_nonneg w.im]
    rcases abs_le.mp hbd with ⟨hlo, hhi⟩
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hs_arg : |s.arg| ≤ π - π / 4 := by
    rw [hs_split, mul_comm ((Real.exp (α * w.re) : ℝ) : ℂ),
      Complex.arg_mul_real (Real.exp_pos (α * w.re)), harg_exp, abs_mul, abs_of_pos hα.1]
    nlinarith [hα.2, hw_im, abs_nonneg w.im]
  have hs_norm : 1 ≤ ‖s‖ := by
    dsimp only [s]
    rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact Real.one_le_exp (mul_nonneg hα.1.le hw_re)
  have hc_nn : 0 ≤ (1 - Real.cos (π / 4)) / 2 := by linarith [Real.cos_le_one (π / 4)]
  rw [hsub]
  calc ((1 - Real.cos (π / 4)) / 2) * (1 + t)
      ≤ ((1 - Real.cos (π / 4)) / 2) * (‖s‖ + t) := mul_le_mul_of_nonneg_left (by linarith) hc_nn
    _ ≤ ‖s + (t : ℂ)‖ :=
        Complex.mul_norm_add_le_norm_add_ofReal_of_abs_arg_le (δ := π / 4) (by positivity) hs_arg ht

private lemma norm_hankel_num_eq (α : ℝ) (μ : ℂ) (u θ : ℝ) :
    ‖Complex.exp (Complex.exp ((u : ℂ) + (θ : ℂ) * I) +
        (1 + (α : ℂ) - μ) * ((u : ℂ) + (θ : ℂ) * I))‖ =
      Real.exp (Real.cos θ * Real.exp u + (1 + α - μ.re) * u + μ.im * θ) := by
  rw [Complex.norm_exp, Complex.add_re, Complex.exp_add, Complex.mul_re,
    ← Complex.ofReal_exp, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re]
  simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
    Complex.add_im, Complex.sub_im, Complex.one_im, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero, zero_sub, zero_add]
  congr 1; ring

private lemma norm_hankel_ray_integral_le {α σ t m : ℝ} (hα : α ∈ Set.Ioo 0 1)
    (hm : 0 < m) (μ : ℂ)
    (hdenom : ∀ u ∈ Set.Ioi (0 : ℝ),
      m ≤ ‖Complex.exp ((α : ℂ) * ((u : ℂ) + (σ : ℂ) * I)) - (-t : ℂ)‖)
    {U : ℝ → ℝ} (hU_int : IntegrableOn U (Set.Ioi 0))
    (hU_eq : U = fun u ↦ Real.exp (Real.cos σ * Real.exp u + (2 - μ.re) * u + μ.im * σ)) :
    ‖∫ u in Set.Ioi (0 : ℝ),
        Complex.exp (Complex.exp ((u : ℂ) + (σ : ℂ) * I) +
          (1 + (α : ℂ) - μ) * ((u : ℂ) + (σ : ℂ) * I)) /
          (Complex.exp ((α : ℂ) * ((u : ℂ) + (σ : ℂ) * I)) - (-t : ℂ))‖ ≤
      (∫ u in Set.Ioi (0 : ℝ), U u) / m := by
  let F : ℝ → ℂ := fun u ↦
    Complex.exp (Complex.exp ((u : ℂ) + (σ : ℂ) * I) +
      (1 + (α : ℂ) - μ) * ((u : ℂ) + (σ : ℂ) * I)) /
      (Complex.exp ((α : ℂ) * ((u : ℂ) + (σ : ℂ) * I)) - (-t : ℂ))
  have hcont : ContinuousOn F (Set.Ioi 0) := fun u hu ↦ by
    have hne : Complex.exp ((α : ℂ) * ((u : ℂ) + (σ : ℂ) * I)) - (-t : ℂ) ≠ 0 :=
      norm_pos_iff.mp (lt_of_lt_of_le hm (hdenom u hu))
    exact ((by fun_prop : Continuous fun x : ℝ ↦
        Complex.exp (Complex.exp ((x : ℂ) + (σ : ℂ) * I) +
          (1 + (α : ℂ) - μ) * ((x : ℂ) + (σ : ℂ) * I))).continuousAt.div
      (by fun_prop : Continuous fun x : ℝ ↦
        Complex.exp ((α : ℂ) * ((x : ℂ) + (σ : ℂ) * I)) - (-t : ℂ)).continuousAt
      hne).continuousWithinAt
  have hle_pt : ∀ u ∈ Set.Ioi (0 : ℝ), ‖F u‖ ≤ U u / m := fun u hu ↦ by
    dsimp only [F]; rw [norm_div, norm_hankel_num_eq, hU_eq]
    refine div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr ?_) hm (hdenom u hu)
    have hu0 : 0 < u := mem_Ioi.mp hu
    nlinarith [hα.2]
  have hint : IntegrableOn F (Set.Ioi 0) := by
    refine (hU_int.div_const m).mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu; exact hle_pt u hu
  calc ‖∫ u in Set.Ioi (0 : ℝ), F u‖
      ≤ ∫ u in Set.Ioi (0 : ℝ), ‖F u‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ u in Set.Ioi (0 : ℝ), U u / m :=
        setIntegral_mono_on hint.norm (hU_int.div_const m) measurableSet_Ioi hle_pt
    _ = (∫ u in Set.Ioi (0 : ℝ), U u) / m := integral_div _ _

/-- **Uniform negative-axis decay of $E_{\alpha, \mu}(-t)$** (Lemma 2.1): for every
$\mu \in \mathbb{C}$, there exists $C > 0$ independent of both $\alpha \in (0, 1)$ and $t \ge 0$
such that $\|E_{\alpha, \mu}(-t)\| \le C / (1 + t)$. -/
theorem exists_norm_mittagLeffler_neg_uniform_le (μ : ℂ) :
    ∃ C > 0, ∀ {α : ℝ}, α ∈ Set.Ioo 0 1 → ∀ {t : ℝ}, 0 ≤ t →
      ‖mittagLeffler (α : ℂ) μ (-t : ℂ)‖ ≤ C / (1 + t) := by
  let φ : ℝ := 3 * π / 4
  have hφ₁ : π / 2 < φ := by dsimp only [φ]; linarith [Real.pi_pos]
  have hφ₂ : φ < π := by dsimp only [φ]; linarith [Real.pi_pos]
  have hφ_pos : 0 < φ := by dsimp only [φ]; linarith [Real.pi_pos]
  have hcos_neg : Real.cos φ < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt hφ₁ (by linarith)
  have hcos_lt : Real.cos (π / 4) < 1 := by
    simpa only [Real.cos_zero] using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ (by positivity)
  let c : ℝ := (1 - Real.cos (π / 4)) / 2
  have hc : 0 < c := by dsimp only [c]; linarith
  let Upos : ℝ → ℝ := fun u ↦ Real.exp (Real.cos φ * Real.exp u + (2 - μ.re) * u + μ.im * φ)
  let Uneg : ℝ → ℝ :=
    fun u ↦ Real.exp (Real.cos (-φ) * Real.exp u + (2 - μ.re) * u + μ.im * (-φ))
  have hUpos_int : IntegrableOn Upos (Set.Ioi 0) :=
    integrableOn_exp_superexp_Ioi hcos_neg (2 - μ.re) (μ.im * φ)
  have hUneg_int : IntegrableOn Uneg (Set.Ioi 0) := by
    simpa only [Uneg, Real.cos_neg, mul_neg] using
      integrableOn_exp_superexp_Ioi hcos_neg (2 - μ.re) (-(μ.im * φ))
  let Ipos : ℝ := ∫ u in Set.Ioi (0 : ℝ), Upos u
  let Ineg : ℝ := ∫ u in Set.Ioi (0 : ℝ), Uneg u
  let Iarc : ℝ := (2 * φ) * Real.exp (1 + |μ.im| * φ)
  let C₁ : ℝ := (2 * π * c)⁻¹ * (Ipos + Ineg + Iarc)
  let C : ℝ := max (‖(Complex.Gamma μ)⁻¹‖ + 1) (C₁ + 1)
  refine ⟨C, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun {α} hα {t} ht ↦ ?_⟩
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp only [neg_zero, Complex.ofReal_zero, mittagLeffler_zero, add_zero, div_one]
    exact le_trans (by linarith) (le_max_left _ _)
  · have hαφ : α * φ < π := by
      have h1 : α * φ < 1 * φ := mul_lt_mul_of_pos_right hα.2 hφ_pos; linarith
    have harg : |(-t : ℂ).arg| = π := by
      rw [show (-t : ℂ) = ((-t : ℝ) : ℂ) by push_cast; rfl,
        Complex.arg_ofReal_of_neg (neg_lt_zero.mpr ht_pos), abs_of_pos Real.pi_pos]
    have hhz : ‖(-t : ℂ)‖ < 1 ∨ α * φ < |(-t : ℂ).arg| := Or.inr (by rw [harg]; exact hαφ)
    rw [mittagLeffler_eq_hankelLogPolarIntegral hα.1 hφ₁ hφ₂ hαφ μ hhz,
      hankelLogPolarIntegral_def, norm_mul, norm_inv]
    have h2pi_norm : ‖(2 : ℂ) * (π : ℂ) * I‖ = 2 * π := by simp [abs_of_pos Real.pi_pos]
    rw [h2pi_norm]
    let m : ℝ := c * (1 + t)
    have hm : 0 < m := mul_pos hc (by linarith)
    let F : ℂ → ℂ := fun w ↦
      Complex.exp (Complex.exp w + (1 + (α : ℂ) - μ) * w) / (Complex.exp ((α : ℂ) * w) - (-t : ℂ))
    have hray_pos : ‖∫ u in Set.Ioi (0 : ℝ), F ((u : ℂ) + (φ : ℂ) * I)‖ ≤ Ipos / m :=
      norm_hankel_ray_integral_le hα hm μ
        (fun u hu ↦ norm_exp_alpha_mul_add_nonneg_ge hα (by simpa using (mem_Ioi.mp hu).le)
          (by simp [φ, abs_of_pos hφ_pos]) ht_pos.le) hUpos_int rfl
    have hray_neg : ‖∫ u in Set.Ioi (0 : ℝ), F ((u : ℂ) - (φ : ℂ) * I)‖ ≤ Ineg / m := by
      rw [show (∫ u in Set.Ioi (0 : ℝ), F ((u : ℂ) - (φ : ℂ) * I)) =
          ∫ u in Set.Ioi (0 : ℝ), F ((u : ℂ) + ((-φ : ℝ) : ℂ) * I) from
        setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by congr 1; push_cast; ring]
      exact norm_hankel_ray_integral_le hα hm μ
        (fun u hu ↦ norm_exp_alpha_mul_add_nonneg_ge hα (by simpa using (mem_Ioi.mp hu).le)
          (by simp [φ, abs_of_pos hφ_pos]) ht_pos.le) hUneg_int rfl
    have harc : ‖I * ∫ θ in -φ..φ, F ((0 : ℝ) + (θ : ℂ) * I)‖ ≤ Iarc / m := by
      rw [norm_mul, Complex.norm_I, one_mul]
      have hle_arc := intervalIntegral.norm_integral_le_of_norm_le_const (a := -φ) (b := φ)
        (C := Real.exp (1 + |μ.im| * φ) / m) (f := fun θ : ℝ ↦ F ((0 : ℝ) + (θ : ℂ) * I))
        fun θ hθ ↦ by
          rw [Set.uIoc_of_le (by linarith : -φ ≤ φ)] at hθ
          have hθ_mem : θ ∈ Set.Icc (-φ) φ := ⟨hθ.1.le, hθ.2⟩
          dsimp only [F]; rw [norm_div, norm_hankel_num_eq]
          refine div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr ?_) hm
            (norm_exp_alpha_mul_add_nonneg_ge hα (by simp)
              (by simpa [φ] using abs_le.mpr hθ_mem) ht_pos.le)
          have h1 : Real.cos θ * Real.exp 0 ≤ 1 := by simpa using Real.cos_le_one θ
          have h2 : μ.im * θ ≤ |μ.im| * φ := (le_abs_self _).trans
            (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_le.mpr hθ_mem) (abs_nonneg _))
          linarith
      rw [show |φ - -φ| = 2 * φ by rw [sub_neg_eq_add, abs_of_pos (by positivity)]; ring] at hle_arc
      exact hle_arc.trans_eq (by dsimp only [Iarc]; ring)
    have htri : ‖(∫ u in Set.Ioi (0 : ℝ), F ((u : ℂ) + (φ : ℂ) * I)) -
          (∫ u in Set.Ioi (0 : ℝ), F ((u : ℂ) - (φ : ℂ) * I)) +
          I * ∫ θ in -φ..φ, F ((0 : ℝ) + (θ : ℂ) * I)‖ ≤ (Ipos + Ineg + Iarc) / m := by
      have h1 := norm_add_le ((∫ u in Set.Ioi (0 : ℝ), F ((u : ℂ) + (φ : ℂ) * I)) -
          (∫ u in Set.Ioi (0 : ℝ), F ((u : ℂ) - (φ : ℂ) * I)))
        (I * ∫ θ in -φ..φ, F ((0 : ℝ) + (θ : ℂ) * I))
      have h2 := norm_sub_le (∫ u in Set.Ioi (0 : ℝ), F ((u : ℂ) + (φ : ℂ) * I))
        (∫ u in Set.Ioi (0 : ℝ), F ((u : ℂ) - (φ : ℂ) * I))
      linarith [add_div Ipos Ineg m, add_div (Ipos + Ineg) Iarc m]
    have hfinal : (2 * π)⁻¹ * ((Ipos + Ineg + Iarc) / m) = C₁ / (1 + t) := by
      dsimp only [C₁, m]
      field_simp [(by positivity : 2 * π ≠ 0), hc.ne', (by positivity : 1 + t ≠ 0)]
    exact ((mul_le_mul_of_nonneg_left htri (by positivity : 0 ≤ (2 * π)⁻¹)).trans_eq hfinal).trans
      (div_le_div_of_nonneg_right (le_trans (by linarith) (le_max_right _ _)) (by positivity))

/-- Fixed-$\alpha$ negative-axis decay of `Complex.mittagLeffler` for $\alpha \in (0, 1)$,
$\mu \in \mathbb{C}$, and $t \ge 0$. -/
theorem exists_norm_mittagLeffler_neg_le {α : ℝ} (hα : α ∈ Set.Ioo 0 1) (μ : ℂ) :
    ∃ C > 0, ∀ {t : ℝ}, 0 ≤ t → ‖mittagLeffler (α : ℂ) μ (-t : ℂ)‖ ≤ C / (1 + t) := by
  obtain ⟨C, hC, hbd⟩ := exists_norm_mittagLeffler_neg_uniform_le μ
  exact ⟨C, hC, fun ht ↦ hbd hα ht⟩

end Complex
end

section
namespace Real
open _root_.Real

/-- **Uniform real negative-axis decay of $E_{\alpha, \mu}(-t)$** (Lemma 2.1): for every
$\mu \in \mathbb{R}$, there exists $C > 0$ independent of $\alpha \in (0, 1)$ and $t \ge 0$ such
that $|E_{\alpha, \mu}(-t)| \le C / (1 + t)$. -/
theorem exists_abs_mittagLeffler_neg_uniform_le (μ : ℝ) :
    ∃ C > 0, ∀ {α : ℝ}, α ∈ Set.Ioo 0 1 → ∀ {t : ℝ}, 0 ≤ t →
      |mittagLeffler α μ (-t)| ≤ C / (1 + t) := by
  obtain ⟨C, hC, hbd⟩ := Complex.exists_norm_mittagLeffler_neg_uniform_le (μ : ℂ)
  refine ⟨C, hC, fun {α} hα {t} ht ↦ ?_⟩
  have hcoe : ‖Complex.mittagLeffler (α : ℂ) (μ : ℂ) (-t : ℂ)‖ = |mittagLeffler α μ (-t)| := by
    rw [show (-t : ℂ) = ((-t : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_mittagLeffler,
      Complex.norm_real, Real.norm_eq_abs]
  rw [← hcoe]; exact hbd hα ht

/-- Fixed-$\alpha$ real negative-axis decay of `Real.mittagLeffler` for $\alpha \in (0, 1)$,
$\mu \in \mathbb{R}$, and $t \ge 0$. -/
theorem exists_abs_mittagLeffler_neg_le {α : ℝ} (hα : α ∈ Set.Ioo 0 1) (μ : ℝ) :
    ∃ C > 0, ∀ {t : ℝ}, 0 ≤ t → |mittagLeffler α μ (-t)| ≤ C / (1 + t) := by
  obtain ⟨C, hC, hbd⟩ := exists_abs_mittagLeffler_neg_uniform_le μ
  exact ⟨C, hC, fun ht ↦ hbd hα ht⟩

end Real
end

/-! ### Power-Weighted Mittag-Leffler Decay (Lemma 2.2) -/

private lemma inv_one_add_le_rpow_sub_one {x ε : ℝ} (hx : 0 < x) (hε : ε ∈ Set.Ioo 0 1) :
    (1 + x)⁻¹ ≤ x ^ (ε - 1) := by
  have h1 : x ^ (1 - ε) ≤ 1 + x := by
    rcases le_or_gt x 1 with hx1 | hx1
    · exact (Real.rpow_le_rpow hx.le hx1 (sub_pos.mpr hε.2).le).trans
        (by rw [Real.one_rpow]; linarith)
    · exact ((Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith [hε.1]) :
        x ^ (1 - ε) ≤ x ^ (1 : ℝ))).trans (by rw [Real.rpow_one]; linarith)
  rw [show ε - 1 = -(1 - ε) by ring, Real.rpow_neg hx.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hx (1 - ε)) h1

section
namespace Complex
open _root_.Complex

/-- **Power-weighted Mittag-Leffler decay on $[0, \infty)$** (Lemma 2.2): for
$\alpha, \varepsilon \in (0, 1)$, $\mu \in \mathbb{C}$, $\lambda > 0$, and $t \ge 0$,
$\|t^{\alpha - 1} E_{\alpha, \mu}(-\lambda t^\alpha)\| \le C \lambda^{\varepsilon - 1}
t^{\varepsilon \alpha - 1}$. -/
theorem exists_norm_rpow_mul_mittagLeffler_neg_le_of_nonneg
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1) (μ : ℂ) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    ∃ C > 0, ∀ {lam t : ℝ}, 0 < lam → 0 ≤ t →
      ‖((t ^ (α - 1) : ℝ) : ℂ) * mittagLeffler (α : ℂ) μ (-((lam * t ^ α : ℝ) : ℂ))‖ ≤
        C * lam ^ (ε - 1) * t ^ (ε * α - 1) := by
  obtain ⟨C, hC, hbd⟩ := exists_norm_mittagLeffler_neg_uniform_le μ
  refine ⟨C, hC, fun {lam t} hlam ht ↦ ?_⟩
  rcases ht.eq_or_lt with rfl | ht_pos
  · have hα_ne : α - 1 ≠ 0 := by linarith [hα.2]
    have hεα_ne : ε * α - 1 ≠ 0 := by nlinarith [hα.1, hα.2, hε.1, hε.2]
    simp [Real.zero_rpow hα_ne, Real.zero_rpow hεα_ne]
  · have harg_pos : 0 < lam * t ^ α := mul_pos hlam (Real.rpow_pos_of_pos ht_pos α)
    have hml := hbd hα harg_pos.le
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht_pos.le _)]
    have hinv : (1 + lam * t ^ α)⁻¹ ≤ (lam * t ^ α) ^ (ε - 1) :=
      inv_one_add_le_rpow_sub_one harg_pos hε
    have hpow : (lam * t ^ α) ^ (ε - 1) = lam ^ (ε - 1) * t ^ (ε * α - α) := by
      rw [Real.mul_rpow hlam.le (Real.rpow_nonneg ht_pos.le _), ← Real.rpow_mul ht_pos.le]
      congr 2; ring
    have htexp : t ^ (α - 1) * t ^ (ε * α - α) = t ^ (ε * α - 1) := by
      rw [← Real.rpow_add ht_pos]; congr 1; ring
    calc t ^ (α - 1) * ‖mittagLeffler (α : ℂ) μ (-((lam * t ^ α : ℝ) : ℂ))‖
        ≤ t ^ (α - 1) * (C / (1 + lam * t ^ α)) :=
          mul_le_mul_of_nonneg_left hml (Real.rpow_nonneg ht_pos.le _)
      _ ≤ t ^ (α - 1) * (C * (lam ^ (ε - 1) * t ^ (ε * α - α))) := by
          rw [div_eq_mul_inv]; gcongr; exact hinv.trans_eq hpow
      _ = C * lam ^ (ε - 1) * t ^ (ε * α - 1) := by rw [← htexp]; ring

/-- **Power-weighted Mittag-Leffler decay on $(0, \infty)$** (Lemma 2.2). -/
theorem exists_norm_rpow_mul_mittagLeffler_neg_le
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1) (μ : ℂ) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    ∃ C > 0, ∀ {lam t : ℝ}, 0 < lam → 0 < t →
      ‖((t ^ (α - 1) : ℝ) : ℂ) * mittagLeffler (α : ℂ) μ (-((lam * t ^ α : ℝ) : ℂ))‖ ≤
        C * lam ^ (ε - 1) * t ^ (ε * α - 1) := by
  obtain ⟨C, hC, hbd⟩ := exists_norm_rpow_mul_mittagLeffler_neg_le_of_nonneg hα μ hε
  exact ⟨C, hC, fun hlam ht ↦ hbd hlam ht.le⟩

end Complex
end

section
namespace Real
open _root_.Real

/-- **Real power-weighted Mittag-Leffler decay on $[0, \infty)$** (Lemma 2.2): for
$\alpha, \varepsilon \in (0, 1)$, $\mu \in \mathbb{R}$, $\lambda > 0$, and $t \ge 0$,
$|t^{\alpha - 1} E_{\alpha, \mu}(-\lambda t^\alpha)| \le C \lambda^{\varepsilon - 1}
t^{\varepsilon \alpha - 1}$. -/
theorem exists_abs_rpow_mul_mittagLeffler_neg_le_of_nonneg
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1) (μ : ℝ) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    ∃ C > 0, ∀ {lam t : ℝ}, 0 < lam → 0 ≤ t →
      |t ^ (α - 1) * mittagLeffler α μ (-(lam * t ^ α))| ≤
        C * lam ^ (ε - 1) * t ^ (ε * α - 1) := by
  obtain ⟨C, hC, hbd⟩ := Complex.exists_norm_rpow_mul_mittagLeffler_neg_le_of_nonneg hα (μ : ℂ) hε
  refine ⟨C, hC, fun {lam t} hlam ht ↦ ?_⟩
  have hcoe : ‖((t ^ (α - 1) : ℝ) : ℂ) *
        Complex.mittagLeffler (α : ℂ) (μ : ℂ) (-((lam * t ^ α : ℝ) : ℂ))‖ =
      |t ^ (α - 1) * mittagLeffler α μ (-(lam * t ^ α))| := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_mittagLeffler, ← Complex.ofReal_mul,
      Complex.norm_real, Real.norm_eq_abs]
  rw [← hcoe]; exact hbd hlam ht

/-- **Real power-weighted Mittag-Leffler decay on $(0, \infty)$** (Lemma 2.2). -/
theorem exists_abs_rpow_mul_mittagLeffler_neg_le
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1) (μ : ℝ) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    ∃ C > 0, ∀ {lam t : ℝ}, 0 < lam → 0 < t →
      |t ^ (α - 1) * mittagLeffler α μ (-(lam * t ^ α))| ≤
        C * lam ^ (ε - 1) * t ^ (ε * α - 1) := by
  obtain ⟨C, hC, hbd⟩ := exists_abs_rpow_mul_mittagLeffler_neg_le_of_nonneg hα μ hε
  exact ⟨C, hC, fun hlam ht ↦ hbd hlam ht.le⟩

end Real
end

/-! ### Power-Kernel Derivatives and Riemann–Liouville Integrals -/

private lemma ofReal_rpow_sub_one_eq_cpow {s : ℝ} (hs : 0 ≤ s) (r : ℝ) :
    ((s ^ (r - 1) : ℝ) : ℂ) = (s : ℂ) ^ ((r : ℂ) - 1) := by
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_cpow hs]

private lemma ofReal_iteratedDeriv (n : ℕ) (f : ℝ → ℝ) (t : ℝ) :
    ((iteratedDeriv n f t : ℝ) : ℂ) = iteratedDeriv n (fun s : ℝ ↦ (f s : ℂ)) t := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    have hd : (fun s : ℝ ↦ ((deriv f s : ℝ) : ℂ)) = deriv (fun s : ℝ ↦ (f s : ℂ)) := by
      ext s
      by_cases hf : DifferentiableAt ℝ f s
      · exact ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hf.hasDerivAt).deriv).symm
      · have hnc : ¬ DifferentiableAt ℝ (fun u : ℝ ↦ (f u : ℂ)) s := fun hc ↦
          hf (Complex.reCLM.differentiableAt.comp s hc)
        rw [deriv_zero_of_not_differentiableAt hf, deriv_zero_of_not_differentiableAt hnc,
          Complex.ofReal_zero]
    rw [← hd]; exact ih (deriv f)

section
namespace Real
open _root_.Real

/-- Fractional power-kernel derivative on $(0, \infty)$ for `Real.mittagLeffler`. -/
theorem hasDerivAt_rpow_mul_mittagLeffler {α t : ℝ} (hα : 0 < α) (β w : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ s ^ (β - 1) * mittagLeffler α β (w * s ^ α))
      (t ^ (β - 2) * mittagLeffler α (β - 1) (w * t ^ α)) t := by
  simpa only [prabhakar_one_gamma] using hasDerivAt_rpow_mul_prabhakar hα β 1 w ht

end Real
end

section
namespace Complex
open _root_.Complex

/-- Fractional power-kernel derivative on $(0, \infty)$ for `Complex.mittagLeffler` with complex
powers `(s : ℂ) ^ (β - 1)` and `(s : ℂ) ^ α`. -/
theorem hasDerivAt_ofReal_cpow_mul_mittagLeffler {α : ℂ} (hα : 0 < α.re) (β w : ℂ) {t : ℝ}
    (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ (β - 1) * mittagLeffler α β (w * (s : ℂ) ^ α))
      ((t : ℂ) ^ (β - 2) * mittagLeffler α (β - 1) (w * (t : ℂ) ^ α)) t := by
  have hd := hasDerivAt_prabhakarKernel_of_pos hα β w 1 ht
  have hfun : prabhakarKernel α β w 1 =
      fun s : ℝ ↦ (s : ℂ) ^ (β - 1) * mittagLeffler α β (w * (s : ℂ) ^ α) :=
    funext fun s ↦ by rw [prabhakarKernel_def, prabhakar_one_gamma]
  have hval : prabhakarKernel α (β - 1) w 1 t =
      (t : ℂ) ^ (β - 2) * mittagLeffler α (β - 1) (w * (t : ℂ) ^ α) := by
    rw [prabhakarKernel_def, prabhakar_one_gamma, show β - 1 - 1 = β - 2 by ring]
  rw [hfun, hval] at hd; exact hd

/-- Fractional power-kernel derivative on $(0, \infty)$ for `Complex.mittagLeffler` with coerced
real powers. -/
theorem hasDerivAt_ofReal_rpow_mul_mittagLeffler {α t : ℝ} (hα : 0 < α) (β : ℝ) (w : ℂ)
    (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ ((s ^ (β - 1) : ℝ) : ℂ) *
        mittagLeffler (α : ℂ) (β : ℂ) (w * ((s ^ α : ℝ) : ℂ)))
      (((t ^ (β - 2) : ℝ) : ℂ) *
        mittagLeffler (α : ℂ) ((β - 1 : ℝ) : ℂ) (w * ((t ^ α : ℝ) : ℂ))) t := by
  have hd := hasDerivAt_ofReal_cpow_mul_mittagLeffler (α := (α : ℂ)) (by simpa using hα)
    (β : ℂ) w ht
  have hev : (fun s : ℝ ↦ (s : ℂ) ^ ((β : ℂ) - 1) *
        mittagLeffler (α : ℂ) (β : ℂ) (w * (s : ℂ) ^ (α : ℂ))) =ᶠ[𝓝 t]
      fun s : ℝ ↦ ((s ^ (β - 1) : ℝ) : ℂ) *
        mittagLeffler (α : ℂ) (β : ℂ) (w * ((s ^ α : ℝ) : ℂ)) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    have hs0 : 0 ≤ s := (mem_Ioi.mp hs).le
    rw [ofReal_rpow_sub_one_eq_cpow hs0 β, Complex.ofReal_cpow hs0]
  refine (hd.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  rw [Complex.ofReal_cpow ht.le, Complex.ofReal_cpow ht.le]
  push_cast; ring_nf

end Complex
end

namespace MeasureTheory

private lemma riemannLiouvilleIntegral_complex_const_mul (σ a : ℝ) (c : ℂ) (f : ℝ → ℂ) (x : ℝ) :
    riemannLiouvilleIntegral σ a (fun s ↦ c * f s) x = c * riemannLiouvilleIntegral σ a f x := by
  rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
  rw [Complex.real_smul, Complex.real_smul]; ring

private lemma integrableOn_sub_rpow_mul_rpow_Ioo {σ γ t : ℝ} (hσ : 0 < σ) (hγ : -1 < γ)
    (ht : 0 < t) :
    IntegrableOn (fun s : ℝ ↦ (t - s) ^ (σ - 1) / Real.Gamma σ * s ^ γ) (Ioo 0 t) := by
  have h1 : IntegrableOn (fun s : ℝ ↦ (t - s) ^ (σ - 1) / Real.Gamma σ * s ^ γ)
      (Ioo 0 (t / 2)) := by
    have hc : ContinuousOn (fun s : ℝ ↦ (t - s) ^ (σ - 1) / Real.Gamma σ) (uIcc 0 (t / 2)) := by
      rw [uIcc_of_le (by linarith)]
      exact (ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
        fun s hs ↦ Or.inl (by dsimp; linarith [hs.2])).div_const _
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).mp
      ((intervalIntegral.intervalIntegrable_rpow' hγ).continuousOn_mul hc)
  have h2 : IntegrableOn (fun s : ℝ ↦ (t - s) ^ (σ - 1) / Real.Gamma σ * s ^ γ)
      (Ico (t / 2) t) := by
    have ht_int : IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ (σ - 1)) volume (t / 2) t := by
      simpa only [sub_zero, show t - t / 2 = t / 2 by ring] using
        ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t / 2) (r := σ - 1)
          (by linarith)).comp_sub_left t).symm
    have hc : ContinuousOn (fun s : ℝ ↦ s ^ γ / Real.Gamma σ) (uIcc (t / 2) t) := by
      rw [uIcc_of_le (by linarith)]
      exact (ContinuousOn.rpow_const continuousOn_id
        fun s hs ↦ Or.inl (by dsimp; linarith [hs.1])).div_const _
    exact (((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp
      (ht_int.continuousOn_mul hc)).congr_set_ae Ico_ae_eq_Ioc).congr_fun
      (fun s _ ↦ by dsimp only; ring) measurableSet_Ico
  rw [← Ioo_union_Ico_eq_Ioo (by linarith : 0 < t / 2) (by linarith : t / 2 ≤ t)]
  exact h1.union h2

/-- Riemann–Liouville integrability of power-weighted complex Mittag-Leffler kernels on `(0, t)`. -/
theorem riemannLiouvilleIntegrable_ofReal_rpow_mul_mittagLeffler
    {σ β α t : ℝ} (hσ : 0 < σ) (hβ : 0 < β) (hα : 0 < α) (c w : ℂ) (ht : 0 < t) :
    RiemannLiouvilleIntegrable σ 0
      (fun s : ℝ ↦ c * ((s ^ (β - 1) : ℝ) : ℂ) *
        Complex.mittagLeffler (α : ℂ) (β : ℂ) (w * ((s ^ α : ℝ) : ℂ))) t := by
  have hpow_α : Continuous (fun s : ℝ ↦ (s ^ α : ℝ)) :=
    continuous_id.rpow_const fun _ ↦ Or.inr hα.le
  have hml_cont : Continuous (fun s : ℝ ↦
      Complex.mittagLeffler (α : ℂ) (β : ℂ) (w * ((s ^ α : ℝ) : ℂ))) :=
    (Complex.differentiable_mittagLeffler (by simpa using hα) _).continuous.comp
      (continuous_const.mul (Complex.ofRealCLM.continuous.comp hpow_α))
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image (hml_cont.norm.continuousOn (s := Icc 0 t))
  have hG_pos : 0 < Real.Gamma σ := Real.Gamma_pos_of_pos hσ
  have hdom : IntegrableOn (fun s : ℝ ↦ ((‖c‖ * max M 0 : ℝ)) *
      ((t - s) ^ (σ - 1) / Real.Gamma σ * s ^ (β - 1))) (Ioo 0 t) :=
    (integrableOn_sub_rpow_mul_rpow_Ioo hσ (by linarith : -1 < β - 1) ht).const_mul _
  refine hdom.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    refine ContinuousOn.mul ?_ ?_
    · exact Complex.ofRealCLM.continuous.comp_continuousOn
        (((continuousOn_const.sub continuousOn_id).rpow_const fun _ (hs : _ ∈ Ioo 0 t) ↦
          Or.inl (sub_pos.mpr hs.2).ne').div_const _)
    · exact ((continuousOn_const.mul (Complex.ofRealCLM.continuous.comp_continuousOn
        (continuousOn_id.rpow_const fun _ (hs : _ ∈ Ioo 0 t) ↦
          Or.inl hs.1.ne'))).mul hml_cont.continuousOn)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hts_pos : 0 < t - s := sub_pos.mpr hs.2
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hts_pos.le _) hG_pos.le),
      norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hs.1.le _)]
    have hle : ‖Complex.mittagLeffler (α : ℂ) (β : ℂ) (w * ((s ^ α : ℝ) : ℂ))‖ ≤ max M 0 :=
      (hM ⟨s, Ioo_subset_Icc_self hs, rfl⟩).trans (le_max_left M 0)
    calc ((t - s) ^ (σ - 1) / Real.Gamma σ) *
          (‖c‖ * s ^ (β - 1) *
            ‖Complex.mittagLeffler (α : ℂ) (β : ℂ) (w * ((s ^ α : ℝ) : ℂ))‖)
        ≤ ((t - s) ^ (σ - 1) / Real.Gamma σ) * (‖c‖ * s ^ (β - 1) * max M 0) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle
            (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hs.1.le _)))
            (div_nonneg (Real.rpow_nonneg hts_pos.le _) hG_pos.le)
      _ = (‖c‖ * max M 0) * ((t - s) ^ (σ - 1) / Real.Gamma σ * s ^ (β - 1)) := by ring

/-- Left-sided Riemann–Liouville fractional integral of the complex-valued Mittag-Leffler kernel:
for $\sigma, \beta, \alpha > 0$, $\lambda \in \mathbb{C}$, and $t > 0$,
$(I_{0^+}^\sigma (s \mapsto s^{\beta - 1} E_{\alpha, \beta}(\lambda s^\alpha)))(t) =
t^{\beta + \sigma - 1} E_{\alpha, \beta + \sigma}(\lambda t^\alpha)$. -/
theorem riemannLiouvilleIntegral_ofReal_rpow_mul_mittagLeffler
    {σ β α t : ℝ} (hσ : 0 < σ) (hβ : 0 < β) (hα : 0 < α) (lam : ℂ) (ht : 0 < t) :
    riemannLiouvilleIntegral σ 0
        (fun s : ℝ ↦ ((s ^ (β - 1) : ℝ) : ℂ) *
          Complex.mittagLeffler (α : ℂ) (β : ℂ) (lam * ((s ^ α : ℝ) : ℂ))) t =
      ((t ^ (β + σ - 1) : ℝ) : ℂ) *
        Complex.mittagLeffler (α : ℂ) ((β + σ : ℝ) : ℂ) (lam * ((t ^ α : ℝ) : ℂ)) := by
  let ν : Measure ℝ := volume.restrict (Ioo 0 t)
  let g : ℕ → ℝ → ℂ := fun n s ↦ ((t - s) ^ (σ - 1) / Real.Gamma σ) •
    (((s ^ (β - 1) : ℝ) : ℂ) *
      ((lam * ((s ^ α : ℝ) : ℂ)) ^ n / Complex.Gamma ((α : ℂ) * n + (β : ℂ))))
  have hGamma_eq (n : ℕ) (r : ℝ) :
      Complex.Gamma ((α : ℂ) * n + (r : ℂ)) = (Real.Gamma (α * (n : ℝ) + r) : ℂ) := by
    rw [← Complex.Gamma_ofReal]; push_cast; rfl
  have hγ (n : ℕ) : -1 < α * (n : ℝ) + β - 1 := by
    linarith [mul_nonneg hα.le (Nat.cast_nonneg (α := ℝ) n)]
  have hg_eq (n : ℕ) {s : ℝ} (hs : s ∈ Ioo 0 t) :
      g n s = (lam ^ n / (Real.Gamma (α * (n : ℝ) + β) : ℂ)) *
        (((t - s) ^ (σ - 1) / Real.Gamma σ * s ^ (α * (n : ℝ) + β - 1) : ℝ) : ℂ) := by
    dsimp only [g]
    have hmul : s ^ (β - 1) * s ^ (α * (n : ℝ)) = s ^ (α * (n : ℝ) + β - 1) := by
      rw [← Real.rpow_add hs.1]; congr 1; ring
    rw [Complex.real_smul, mul_pow, ← Complex.ofReal_pow, ← Real.rpow_natCast (s ^ α) n,
      ← Real.rpow_mul hs.1.le, hGamma_eq n β, Complex.ofReal_mul, ← hmul]
    push_cast; ring
  have hg_int (n : ℕ) : Integrable (g n) ν :=
    ((Complex.ofRealCLM.integrable_comp
        (integrableOn_sub_rpow_mul_rpow_Ioo hσ (hγ n) ht)).const_mul _).congr
      (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs; exact (hg_eq n hs).symm)
  have hrl_eq (n : ℕ) :
      (∫ s in Ioo 0 t, (t - s) ^ (σ - 1) / Real.Gamma σ * s ^ (α * (n : ℝ) + β - 1)) =
        Real.Gamma (α * (n : ℝ) + β) / Real.Gamma (α * (n : ℝ) + (β + σ)) *
          (t ^ (β + σ - 1) * (t ^ α) ^ n) := by
    have h := riemannLiouvilleIntegral_sub_rpow hσ (hγ n) ht
    rw [riemannLiouvilleIntegral_def, show α * (n : ℝ) + β - 1 + 1 = α * (n : ℝ) + β by ring,
      show σ + (α * (n : ℝ) + β - 1) + 1 = α * (n : ℝ) + (β + σ) by ring,
      show σ + (α * (n : ℝ) + β - 1) = α * (n : ℝ) + (β + σ) - 1 by ring] at h
    have h' : (∫ s in Ioo 0 t, (t - s) ^ (σ - 1) / Real.Gamma σ * s ^ (α * (n : ℝ) + β - 1)) =
        Real.Gamma (α * (n : ℝ) + β) / Real.Gamma (α * (n : ℝ) + (β + σ)) *
          t ^ (α * (n : ℝ) + (β + σ) - 1) := by simpa only [sub_zero, smul_eq_mul] using h
    rw [h', ← Real.rpow_natCast (t ^ α) n, ← Real.rpow_mul ht.le, ← Real.rpow_add ht]
    congr 1; congr 1; ring
  have hg_eval (n : ℕ) :
      (∫ s, g n s ∂ν) = ((t ^ (β + σ - 1) : ℝ) : ℂ) *
        ((lam * ((t ^ α : ℝ) : ℂ)) ^ n / Complex.Gamma ((α : ℂ) * n + ((β + σ : ℝ) : ℂ))) := by
    have hG_ne : (Real.Gamma (α * (n : ℝ) + β) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (by positivity)).ne'
    calc (∫ s, g n s ∂ν)
        = ∫ s in Ioo 0 t, (lam ^ n / (Real.Gamma (α * (n : ℝ) + β) : ℂ)) *
            (((t - s) ^ (σ - 1) / Real.Gamma σ * s ^ (α * (n : ℝ) + β - 1) : ℝ) : ℂ) :=
          setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ hg_eq n hs
      _ = (lam ^ n / (Real.Gamma (α * (n : ℝ) + β) : ℂ)) *
            ((∫ s in Ioo 0 t, (t - s) ^ (σ - 1) / Real.Gamma σ *
              s ^ (α * (n : ℝ) + β - 1) : ℝ) : ℂ) := by
          rw [integral_const_mul, integral_complex_ofReal]
      _ = _ := by rw [hrl_eq n, hGamma_eq n (β + σ), mul_pow]; push_cast; field_simp [hG_ne]
  have hnorm_eval (n : ℕ) :
      (∫ s, ‖g n s‖ ∂ν) = t ^ (β + σ - 1) *
        ‖((‖lam‖ * t ^ α : ℝ) : ℂ) ^ n / Complex.Gamma ((α : ℂ) * n + ((β + σ : ℝ) : ℂ))‖ := by
    have hG_pos : 0 < Real.Gamma (α * (n : ℝ) + β) := Real.Gamma_pos_of_pos (by positivity)
    have hGσ_pos : 0 < Real.Gamma (α * (n : ℝ) + (β + σ)) :=
      Real.Gamma_pos_of_pos (by positivity)
    have hcongr : (∫ s in Ioo 0 t, ‖g n s‖) =
        (‖lam‖ ^ n / Real.Gamma (α * (n : ℝ) + β)) *
          ∫ s in Ioo 0 t, (t - s) ^ (σ - 1) / Real.Gamma σ * s ^ (α * (n : ℝ) + β - 1) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hnn : 0 ≤ (t - s) ^ (σ - 1) / Real.Gamma σ * s ^ (α * (n : ℝ) + β - 1) :=
        mul_nonneg (div_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
          (Real.Gamma_pos_of_pos hσ).le) (Real.rpow_nonneg hs.1.le _)
      rw [hg_eq n hs, norm_mul, norm_div, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hG_pos.le, Complex.norm_real, Real.norm_of_nonneg hnn]
    have hnorm_rhs :
        ‖((‖lam‖ * t ^ α : ℝ) : ℂ) ^ n / Complex.Gamma ((α : ℂ) * n + ((β + σ : ℝ) : ℂ))‖ =
          (‖lam‖ * t ^ α) ^ n / Real.Gamma (α * (n : ℝ) + (β + σ)) := by
      rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        hGamma_eq n (β + σ), Complex.norm_real, Real.norm_of_nonneg hGσ_pos.le]
    change (∫ s in Ioo 0 t, ‖g n s‖) = _
    rw [hcongr, hrl_eq n, hnorm_rhs, mul_pow]; field_simp [hG_pos.ne', hGσ_pos.ne']
  have hnorm_sum : Summable fun n : ℕ ↦ ∫ s, ‖g n s‖ ∂ν := by
    simp_rw [hnorm_eval]
    exact (Complex.summable_norm_mittagLeffler_term (α := (α : ℂ)) (by simpa using hα)
      ((β + σ : ℝ) : ℂ) ((‖lam‖ * t ^ α : ℝ) : ℂ)).mul_left (t ^ (β + σ - 1))
  have htsum := hasSum_integral_of_summable_integral_norm hg_int hnorm_sum
  have hcongr_lhs : riemannLiouvilleIntegral σ 0
      (fun s : ℝ ↦ ((s ^ (β - 1) : ℝ) : ℂ) *
        Complex.mittagLeffler (α : ℂ) (β : ℂ) (lam * ((s ^ α : ℝ) : ℂ))) t =
      ∫ s, (∑' n : ℕ, g n s) ∂ν := by
    rw [riemannLiouvilleIntegral_def]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    have hser := ((Complex.hasSum_mittagLeffler (α := (α : ℂ)) (by simpa using hα) (β : ℂ)
      (lam * ((s ^ α : ℝ) : ℂ))).mul_left ((s ^ (β - 1) : ℝ) : ℂ)).const_smul
      ((t - s) ^ (σ - 1) / Real.Gamma σ)
    simpa only [g] using hser.tsum_eq.symm
  have hrhs := (Complex.hasSum_mittagLeffler (α := (α : ℂ)) (by simpa using hα)
    ((β + σ : ℝ) : ℂ) (lam * ((t ^ α : ℝ) : ℂ))).mul_left ((t ^ (β + σ - 1) : ℝ) : ℂ)
  rw [funext hg_eval] at htsum; rw [hcongr_lhs, htsum.unique hrhs]

/-- Left-sided Riemann–Liouville fractional integral of the complex-valued Mittag-Leffler kernel
with complex powers `(s : ℂ) ^ ((β : ℂ) - 1)` and `(s : ℂ) ^ (α : ℂ)`. -/
theorem riemannLiouvilleIntegral_cpow_mul_mittagLeffler
    {σ β α t : ℝ} (hσ : 0 < σ) (hβ : 0 < β) (hα : 0 < α) (lam : ℂ) (ht : 0 < t) :
    riemannLiouvilleIntegral σ 0
        (fun s : ℝ ↦ (s : ℂ) ^ ((β : ℂ) - 1) *
          Complex.mittagLeffler (α : ℂ) (β : ℂ) (lam * (s : ℂ) ^ (α : ℂ))) t =
      (t : ℂ) ^ ((β + σ : ℝ) - 1 : ℂ) *
        Complex.mittagLeffler (α : ℂ) ((β + σ : ℝ) : ℂ) (lam * (t : ℂ) ^ (α : ℂ)) := by
  have hcongr : riemannLiouvilleIntegral σ 0
      (fun s : ℝ ↦ (s : ℂ) ^ ((β : ℂ) - 1) *
        Complex.mittagLeffler (α : ℂ) (β : ℂ) (lam * (s : ℂ) ^ (α : ℂ))) t =
      riemannLiouvilleIntegral σ 0
        (fun s : ℝ ↦ ((s ^ (β - 1) : ℝ) : ℂ) *
          Complex.mittagLeffler (α : ℂ) (β : ℂ) (lam * ((s ^ α : ℝ) : ℂ))) t := by
    refine riemannLiouvilleIntegral_congr fun s hs ↦ ?_
    rw [← ofReal_rpow_sub_one_eq_cpow hs.1.le β, ← Complex.ofReal_cpow hs.1.le]
  rw [hcongr, riemannLiouvilleIntegral_ofReal_rpow_mul_mittagLeffler hσ hβ hα lam ht,
    ofReal_rpow_sub_one_eq_cpow ht.le (β + σ), Complex.ofReal_cpow ht.le]

/-- Left-sided Riemann–Liouville fractional integral of the real Mittag-Leffler kernel. -/
theorem riemannLiouvilleIntegral_rpow_mul_mittagLeffler
    {σ β α t : ℝ} (hσ : 0 < σ) (hβ : 0 < β) (hα : 0 < α) (lam : ℝ) (ht : 0 < t) :
    riemannLiouvilleIntegral σ 0
        (fun s : ℝ ↦ s ^ (β - 1) * Real.mittagLeffler α β (lam * s ^ α)) t =
      t ^ (β + σ - 1) * Real.mittagLeffler α (β + σ) (lam * t ^ α) := by
  apply Complex.ofReal_injective
  have hlhs : ((riemannLiouvilleIntegral σ 0
      (fun s : ℝ ↦ s ^ (β - 1) * Real.mittagLeffler α β (lam * s ^ α)) t : ℝ) : ℂ) =
      riemannLiouvilleIntegral σ 0 (fun s : ℝ ↦ ((s ^ (β - 1) : ℝ) : ℂ) *
        Complex.mittagLeffler (α : ℂ) (β : ℂ) ((lam : ℂ) * ((s ^ α : ℝ) : ℂ))) t := by
    rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def, ← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    rw [smul_eq_mul, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_mul,
      Complex.ofReal_mittagLeffler]
    push_cast; rfl
  rw [hlhs, riemannLiouvilleIntegral_ofReal_rpow_mul_mittagLeffler hσ hβ hα (lam : ℂ) ht,
    Complex.ofReal_mul, Complex.ofReal_mittagLeffler]
  push_cast; rfl

/-! ### Caputo Eigenfunction Identity for $E_\alpha(\lambda t^\alpha)$ (Lemma 2.3) -/

private lemma iteratedDeriv_cpow_mittagLefflerOne_eq {α : ℝ} (hα : 0 < α) {m : ℕ} (hm : 1 ≤ m)
    (lam : ℂ) {s : ℝ} (hs : 0 < s) :
    iteratedDeriv m (fun u : ℝ ↦ Complex.mittagLefflerOne (α : ℂ) (lam * (u : ℂ) ^ (α : ℂ))) s =
      lam * ((s : ℂ) ^ (((α + 1 - (m : ℝ) : ℝ) : ℂ) - 1) *
        Complex.mittagLeffler (α : ℂ) ((α + 1 - (m : ℝ) : ℝ) : ℂ)
          (lam * (s : ℂ) ^ (α : ℂ))) := by
  have hev : (fun u : ℝ ↦ Complex.mittagLefflerOne (α : ℂ) (lam * (u : ℂ) ^ (α : ℂ))) =ᶠ[𝓝 s]
      Complex.prabhakarKernel (α : ℂ) 1 lam 1 := by
    filter_upwards [Ioi_mem_nhds hs] with u _
    rw [Complex.prabhakarKernel_def, sub_self, Complex.cpow_zero, one_mul,
      Complex.prabhakar_one_gamma, Complex.mittagLefflerOne_def]
  rw [hev.iteratedDeriv_eq m,
    Complex.iteratedDeriv_prabhakarKernel_of_pos (by simpa using hα) 1 lam 1 m hs,
    Complex.prabhakarKernel_def, Complex.prabhakar_one_gamma]
  have hshift := Complex.mul_mittagLeffler_add_left (α := (α : ℂ)) (by simpa using hα)
    (1 - (m : ℂ)) (lam * (s : ℂ) ^ (α : ℂ))
  have hGam_zero : Complex.Gamma (1 - (m : ℂ)) = 0 := by
    rw [show 1 - (m : ℂ) = -(((m - 1 : ℕ) : ℂ)) by rw [Nat.cast_sub hm, Nat.cast_one]; ring]
    exact Complex.Gamma_neg_nat_eq_zero (m - 1)
  rw [hGam_zero, inv_zero, sub_zero] at hshift
  rw [← hshift]
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hpow : (s : ℂ) ^ (1 - (m : ℂ) - 1) * (s : ℂ) ^ (α : ℂ) =
      (s : ℂ) ^ (((α + 1 - (m : ℝ) : ℝ) : ℂ) - 1) := by
    rw [← Complex.cpow_add _ _ hs_ne]; congr 1; push_cast; ring
  have hpar : (α : ℂ) + (1 - (m : ℂ)) = ((α + 1 - (m : ℝ) : ℝ) : ℂ) := by push_cast; ring
  rw [hpar]
  linear_combination lam * Complex.mittagLeffler (α : ℂ) ((α + 1 - (m : ℝ) : ℝ) : ℂ)
    (lam * (s : ℂ) ^ (α : ℂ)) * hpow

private lemma iteratedDeriv_ofReal_mittagLefflerOne_eq {α : ℝ} (hα : 0 < α) {m : ℕ} (hm : 1 ≤ m)
    (lam : ℂ) {s : ℝ} (hs : 0 < s) :
    iteratedDeriv m
        (fun u : ℝ ↦ Complex.mittagLefflerOne (α : ℂ) (lam * ((u ^ α : ℝ) : ℂ))) s =
      lam * (((s ^ (α - (m : ℝ)) : ℝ) : ℂ) *
        Complex.mittagLeffler (α : ℂ) ((α + 1 - (m : ℝ) : ℝ) : ℂ)
          (lam * ((s ^ α : ℝ) : ℂ))) := by
  have hev : (fun u : ℝ ↦ Complex.mittagLefflerOne (α : ℂ) (lam * ((u ^ α : ℝ) : ℂ))) =ᶠ[𝓝 s]
      fun u : ℝ ↦ Complex.mittagLefflerOne (α : ℂ) (lam * (u : ℂ) ^ (α : ℂ)) := by
    filter_upwards [Ioi_mem_nhds hs] with u hu
    rw [Complex.ofReal_cpow (mem_Ioi.mp hu).le]
  rw [hev.iteratedDeriv_eq m, iteratedDeriv_cpow_mittagLefflerOne_eq hα hm lam hs,
    ← ofReal_rpow_sub_one_eq_cpow hs.le (α + 1 - m), ← Complex.ofReal_cpow hs.le,
    show α + 1 - (m : ℝ) - 1 = α - (m : ℝ) by ring]

/-- Integer-order differentiation identity for $E_m(\lambda t^m)$ (Lemma 2.3 at
$\alpha = m \in \mathbb{N}_{\ge 1}$). -/
theorem iteratedDeriv_ofReal_mittagLefflerOne_rpow_nat {m : ℕ} (hm : 1 ≤ m) (lam : ℂ) {t : ℝ}
    (ht : 0 < t) :
    iteratedDeriv m (fun s : ℝ ↦
        Complex.mittagLefflerOne (m : ℂ) (lam * ((s ^ (m : ℝ) : ℝ) : ℂ))) t =
      lam * Complex.mittagLefflerOne (m : ℂ) (lam * ((t ^ (m : ℝ) : ℝ) : ℂ)) := by
  have heq := iteratedDeriv_ofReal_mittagLefflerOne_eq (by positivity : (0 : ℝ) < m) hm lam ht
  simp only [Complex.ofReal_natCast, sub_self, Real.rpow_zero, Complex.ofReal_one, one_mul,
    show (m : ℝ) + 1 - (m : ℝ) = 1 by ring, ← Complex.mittagLefflerOne_def] at heq
  exact heq

/-- Real integer-order differentiation identity for $E_m(\lambda t^m)$ (Lemma 2.3 at
$\alpha = m \in \mathbb{N}_{\ge 1}$). -/
theorem iteratedDeriv_mittagLefflerOne_rpow_nat {m : ℕ} (hm : 1 ≤ m) (lam : ℝ) {t : ℝ}
    (ht : 0 < t) :
    iteratedDeriv m (fun s : ℝ ↦ Real.mittagLefflerOne (m : ℝ) (lam * s ^ (m : ℝ))) t =
      lam * Real.mittagLefflerOne (m : ℝ) (lam * t ^ (m : ℝ)) := by
  apply Complex.ofReal_injective
  have hev : (fun s : ℝ ↦ ((Real.mittagLefflerOne (m : ℝ) (lam * s ^ (m : ℝ)) : ℝ) : ℂ)) =
      fun s : ℝ ↦ Complex.mittagLefflerOne (m : ℂ) ((lam : ℂ) * ((s ^ (m : ℝ) : ℝ) : ℂ)) := by
    ext s; rw [Complex.ofReal_mittagLefflerOne, Complex.ofReal_mul]; simp
  rw [ofReal_iteratedDeriv, hev, iteratedDeriv_ofReal_mittagLefflerOne_rpow_nat hm (lam : ℂ) ht,
    Complex.ofReal_mul, Complex.ofReal_mittagLefflerOne, Complex.ofReal_mul]
  simp

/-- Higher-order Caputo eigenfunction identity (Lemma 2.3 for $m - 1 < \alpha < m$). -/
theorem caputoDerivOrder_ofReal_mittagLefflerOne_rpow {m : ℕ} (hm : 1 ≤ m) {α : ℝ}
    (hα_lo : (m : ℝ) - 1 < α) (hα_hi : α < m) (lam : ℂ) {t : ℝ} (ht : 0 < t) :
    caputoDerivOrder m α 0 (fun s : ℝ ↦
        Complex.mittagLefflerOne (α : ℂ) (lam * ((s ^ α : ℝ) : ℂ))) t =
      lam * Complex.mittagLefflerOne (α : ℂ) (lam * ((t ^ α : ℝ) : ℂ)) := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hα : 0 < α := by linarith
  rw [caputoDerivOrder_def, riemannLiouvilleIntegral_congr fun s hs ↦ by
    rw [iteratedDeriv_ofReal_mittagLefflerOne_eq hα hm lam hs.1,
      ← show (α + 1 - (m : ℝ)) - 1 = α - (m : ℝ) by ring],
    riemannLiouvilleIntegral_complex_const_mul,
    riemannLiouvilleIntegral_ofReal_rpow_mul_mittagLeffler (by linarith) (by linarith) hα lam ht,
    show α + 1 - (m : ℝ) + ((m : ℝ) - α) = 1 by ring, sub_self, Real.rpow_zero,
    Complex.ofReal_one, one_mul, ← Complex.mittagLefflerOne_def]

/-- Higher-order Caputo eigenfunction identity with complex powers `(s : ℂ) ^ (α : ℂ)`. -/
theorem caputoDerivOrder_cpow_mittagLefflerOne_rpow {m : ℕ} (hm : 1 ≤ m) {α : ℝ}
    (hα_lo : (m : ℝ) - 1 < α) (hα_hi : α < m) (lam : ℂ) {t : ℝ} (ht : 0 < t) :
    caputoDerivOrder m α 0 (fun s : ℝ ↦
        Complex.mittagLefflerOne (α : ℂ) (lam * (s : ℂ) ^ (α : ℂ))) t =
      lam * Complex.mittagLefflerOne (α : ℂ) (lam * (t : ℂ) ^ (α : ℂ)) := by
  have hcongr : caputoDerivOrder m α 0
      (fun s : ℝ ↦ Complex.mittagLefflerOne (α : ℂ) (lam * (s : ℂ) ^ (α : ℂ))) t =
      caputoDerivOrder m α 0
        (fun s : ℝ ↦ Complex.mittagLefflerOne (α : ℂ) (lam * ((s ^ α : ℝ) : ℂ))) t :=
    caputoDerivOrder_congr fun s hs ↦ by rw [Complex.ofReal_cpow hs.1.le]
  rw [hcongr, caputoDerivOrder_ofReal_mittagLefflerOne_rpow hm hα_lo hα_hi lam ht,
    Complex.ofReal_cpow ht.le]

/-- Real higher-order Caputo eigenfunction identity (Lemma 2.3 for $m - 1 < \alpha < m$). -/
theorem caputoDerivOrder_mittagLefflerOne_rpow {m : ℕ} (hm : 1 ≤ m) {α : ℝ}
    (hα_lo : (m : ℝ) - 1 < α) (hα_hi : α < m) (lam : ℝ) {t : ℝ} (ht : 0 < t) :
    caputoDerivOrder m α 0 (fun s : ℝ ↦ Real.mittagLefflerOne α (lam * s ^ α)) t =
      lam * Real.mittagLefflerOne α (lam * t ^ α) := by
  apply Complex.ofReal_injective
  have hev : (fun u : ℝ ↦ ((Real.mittagLefflerOne α (lam * u ^ α) : ℝ) : ℂ)) =
      fun u : ℝ ↦ Complex.mittagLefflerOne (α : ℂ) ((lam : ℂ) * ((u ^ α : ℝ) : ℂ)) := by
    ext u; rw [Complex.ofReal_mittagLefflerOne, Complex.ofReal_mul]
  have hcomm : ((caputoDerivOrder m α 0
      (fun s : ℝ ↦ Real.mittagLefflerOne α (lam * s ^ α)) t : ℝ) : ℂ) =
      caputoDerivOrder m α 0 (fun s : ℝ ↦
        Complex.mittagLefflerOne (α : ℂ) ((lam : ℂ) * ((s ^ α : ℝ) : ℂ))) t := by
    rw [caputoDerivOrder_def, caputoDerivOrder_def, riemannLiouvilleIntegral_def,
      riemannLiouvilleIntegral_def, ← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    rw [smul_eq_mul, Complex.real_smul, Complex.ofReal_mul, ofReal_iteratedDeriv, hev]
  rw [hcomm, caputoDerivOrder_ofReal_mittagLefflerOne_rpow hm hα_lo hα_hi (lam : ℂ) ht,
    Complex.ofReal_mul, Complex.ofReal_mittagLefflerOne, Complex.ofReal_mul]

/-- **Caputo eigenfunction identity for $0 < \alpha < 1$** (Lemma 2.3, complex
$\lambda \in \mathbb{C}$ with real power). -/
theorem caputoDeriv_ofReal_mittagLefflerOne_rpow {α : ℝ} (hα : α ∈ Set.Ioo 0 1) (lam : ℂ)
    {t : ℝ} (ht : 0 < t) :
    caputoDeriv α 0 (fun s : ℝ ↦ Complex.mittagLefflerOne (α : ℂ) (lam * ((s ^ α : ℝ) : ℂ))) t =
      lam * Complex.mittagLefflerOne (α : ℂ) (lam * ((t ^ α : ℝ) : ℂ)) := by
  rw [← caputoDerivOrder_one]
  exact caputoDerivOrder_ofReal_mittagLefflerOne_rpow le_rfl (by simpa using hα.1)
    (by simpa using hα.2) lam ht

/-- **Caputo eigenfunction identity for $0 < \alpha < 1$** (Lemma 2.3, complex
$\lambda \in \mathbb{C}$ with complex power `(s : ℂ) ^ (α : ℂ)`). -/
theorem caputoDeriv_cpow_mittagLefflerOne_rpow {α : ℝ} (hα : α ∈ Set.Ioo 0 1) (lam : ℂ)
    {t : ℝ} (ht : 0 < t) :
    caputoDeriv α 0 (fun s : ℝ ↦ Complex.mittagLefflerOne (α : ℂ) (lam * (s : ℂ) ^ (α : ℂ))) t =
      lam * Complex.mittagLefflerOne (α : ℂ) (lam * (t : ℂ) ^ (α : ℂ)) := by
  rw [← caputoDerivOrder_one]
  exact caputoDerivOrder_cpow_mittagLefflerOne_rpow le_rfl (by simpa using hα.1)
    (by simpa using hα.2) lam ht

/-- **Real Caputo eigenfunction identity for $0 < \alpha < 1$** (Lemma 2.3). -/
theorem caputoDeriv_mittagLefflerOne_rpow {α : ℝ} (hα : α ∈ Set.Ioo 0 1) (lam : ℝ)
    {t : ℝ} (ht : 0 < t) :
    caputoDeriv α 0 (fun s : ℝ ↦ Real.mittagLefflerOne α (lam * s ^ α)) t =
      lam * Real.mittagLefflerOne α (lam * t ^ α) := by
  rw [← caputoDerivOrder_one]
  exact caputoDerivOrder_mittagLefflerOne_rpow le_rfl (by simpa using hα.1)
    (by simpa using hα.2) lam ht

/-- General $\alpha > 0$ Caputo eigenfunction identity (Lemma 2.3, $\lambda \in \mathbb{C}$)
in terms of $m = \lceil \alpha \rceil$: when $\alpha = m$ it holds for `iteratedDeriv m`, and when
$m - 1 < \alpha < m$ it holds for `caputoDerivOrder m α 0`. -/
theorem caputoDerivOrder_ofReal_mittagLefflerOne_rpow_pos {α : ℝ} (hα : 0 < α) (lam : ℂ)
    {t : ℝ} (ht : 0 < t) :
    (α = (Nat.ceil α : ℝ) →
      iteratedDeriv (Nat.ceil α) (fun s : ℝ ↦
        Complex.mittagLefflerOne (α : ℂ) (lam * ((s ^ α : ℝ) : ℂ))) t =
        lam * Complex.mittagLefflerOne (α : ℂ) (lam * ((t ^ α : ℝ) : ℂ))) ∧
    (α < (Nat.ceil α : ℝ) →
      caputoDerivOrder (Nat.ceil α) α 0 (fun s : ℝ ↦
        Complex.mittagLefflerOne (α : ℂ) (lam * ((s ^ α : ℝ) : ℂ))) t =
        lam * Complex.mittagLefflerOne (α : ℂ) (lam * ((t ^ α : ℝ) : ℂ))) := by
  set m : ℕ := Nat.ceil α
  have hm_ge : 1 ≤ m := Nat.ceil_pos.mpr hα
  have hm_lo : (m : ℝ) - 1 < α := by linarith [Nat.ceil_lt_add_one hα.le]
  refine ⟨fun h_eq ↦ ?_, fun h_lt ↦ caputoDerivOrder_ofReal_mittagLefflerOne_rpow hm_ge hm_lo h_lt
    lam ht⟩
  rw [show (fun s : ℝ ↦ Complex.mittagLefflerOne (α : ℂ) (lam * ((s ^ α : ℝ) : ℂ))) =
        fun s : ℝ ↦ Complex.mittagLefflerOne (m : ℂ) (lam * ((s ^ (m : ℝ) : ℝ) : ℂ)) from
      funext fun s ↦ by rw [h_eq]; simp,
    show Complex.mittagLefflerOne (α : ℂ) (lam * ((t ^ α : ℝ) : ℂ)) =
        Complex.mittagLefflerOne (m : ℂ) (lam * ((t ^ (m : ℝ) : ℝ) : ℂ)) from by rw [h_eq]; simp]
  exact iteratedDeriv_ofReal_mittagLefflerOne_rpow_nat hm_ge lam ht

/-- General $\alpha > 0$ real Caputo eigenfunction identity (Lemma 2.3,
$\lambda \in \mathbb{R}$) in terms of $m = \lceil \alpha \rceil$. -/
theorem caputoDerivOrder_mittagLefflerOne_rpow_pos {α : ℝ} (hα : 0 < α) (lam : ℝ)
    {t : ℝ} (ht : 0 < t) :
    (α = (Nat.ceil α : ℝ) →
      iteratedDeriv (Nat.ceil α)
        (fun s : ℝ ↦ Real.mittagLefflerOne α (lam * s ^ α)) t =
        lam * Real.mittagLefflerOne α (lam * t ^ α)) ∧
    (α < (Nat.ceil α : ℝ) →
      caputoDerivOrder (Nat.ceil α) α 0
        (fun s : ℝ ↦ Real.mittagLefflerOne α (lam * s ^ α)) t =
        lam * Real.mittagLefflerOne α (lam * t ^ α)) := by
  set m : ℕ := Nat.ceil α
  have hm_ge : 1 ≤ m := Nat.ceil_pos.mpr hα
  have hm_lo : (m : ℝ) - 1 < α := by linarith [Nat.ceil_lt_add_one hα.le]
  refine ⟨fun h_eq ↦ ?_, fun h_lt ↦ caputoDerivOrder_mittagLefflerOne_rpow hm_ge hm_lo h_lt lam ht⟩
  rw [show (fun s : ℝ ↦ Real.mittagLefflerOne α (lam * s ^ α)) =
        fun s : ℝ ↦ Real.mittagLefflerOne (m : ℝ) (lam * s ^ (m : ℝ)) from
      funext fun s ↦ by rw [h_eq],
    show Real.mittagLefflerOne α (lam * t ^ α) =
        Real.mittagLefflerOne (m : ℝ) (lam * t ^ (m : ℝ)) from by rw [h_eq]]
  exact iteratedDeriv_mittagLefflerOne_rpow_nat hm_ge lam ht

/-! ### Fractional Differentiation of Power-Weighted Mittag-Leffler Kernels (Lemma 2.4) -/

/-- **Riemann–Liouville derivative of power-weighted complex Mittag-Leffler kernels**
(Lemma 2.4): for $\gamma \in (0, 1)$, $\beta > 0$, $\alpha > 0$, $\lambda \in \mathbb{C}$,
and $t > 0$, $(D_{0^+}^\gamma (s \mapsto s^{\beta - 1} E_{\alpha, \beta}(\lambda s^\alpha)))(t) =
t^{\beta - \gamma - 1} E_{\alpha, \beta - \gamma}(\lambda t^\alpha)$. -/
theorem riemannLiouvilleDeriv_ofReal_rpow_mul_mittagLeffler
    {γ β α t : ℝ} (hγ : γ ∈ Set.Ioo 0 1) (hβ : 0 < β) (hα : 0 < α) (lam : ℂ) (ht : 0 < t) :
    riemannLiouvilleDeriv γ 0 (fun s : ℝ ↦ ((s ^ (β - 1) : ℝ) : ℂ) *
        Complex.mittagLeffler (α : ℂ) (β : ℂ) (lam * ((s ^ α : ℝ) : ℂ))) t =
      ((t ^ (β - γ - 1) : ℝ) : ℂ) *
        Complex.mittagLeffler (α : ℂ) ((β - γ : ℝ) : ℂ) (lam * ((t ^ α : ℝ) : ℂ)) := by
  rw [riemannLiouvilleDeriv_def]
  have hev : riemannLiouvilleIntegral (1 - γ) 0 (fun s : ℝ ↦ ((s ^ (β - 1) : ℝ) : ℂ) *
        Complex.mittagLeffler (α : ℂ) (β : ℂ) (lam * ((s ^ α : ℝ) : ℂ))) =ᶠ[𝓝 t]
      fun y : ℝ ↦ ((y ^ (β - γ + 1 - 1) : ℝ) : ℂ) *
        Complex.mittagLeffler (α : ℂ) ((β - γ + 1 : ℝ) : ℂ) (lam * ((y ^ α : ℝ) : ℂ)) := by
    filter_upwards [Ioi_mem_nhds ht] with y hy
    rw [riemannLiouvilleIntegral_ofReal_rpow_mul_mittagLeffler (by linarith [hγ.2]) hβ hα lam hy,
      show β + (1 - γ) = β - γ + 1 by ring]
  rw [((Complex.hasDerivAt_ofReal_rpow_mul_mittagLeffler hα (β - γ + 1) lam
    ht).congr_of_eventuallyEq hev).deriv]
  congr 2 <;> ring_nf

/-- Riemann–Liouville derivative of power-weighted complex Mittag-Leffler kernels with complex
powers `(s : ℂ) ^ ((β : ℂ) - 1)` and `(s : ℂ) ^ (α : ℂ)`. -/
theorem riemannLiouvilleDeriv_cpow_mul_mittagLeffler
    {γ β α t : ℝ} (hγ : γ ∈ Set.Ioo 0 1) (hβ : 0 < β) (hα : 0 < α) (lam : ℂ) (ht : 0 < t) :
    riemannLiouvilleDeriv γ 0 (fun s : ℝ ↦ (s : ℂ) ^ ((β : ℂ) - 1) *
        Complex.mittagLeffler (α : ℂ) (β : ℂ) (lam * (s : ℂ) ^ (α : ℂ))) t =
      (t : ℂ) ^ ((β - γ : ℝ) - 1 : ℂ) *
        Complex.mittagLeffler (α : ℂ) ((β - γ : ℝ) : ℂ) (lam * (t : ℂ) ^ (α : ℂ)) := by
  rw [riemannLiouvilleDeriv_def]
  have hev : riemannLiouvilleIntegral (1 - γ) 0 (fun s : ℝ ↦ (s : ℂ) ^ ((β : ℂ) - 1) *
        Complex.mittagLeffler (α : ℂ) (β : ℂ) (lam * (s : ℂ) ^ (α : ℂ))) =ᶠ[𝓝 t]
      riemannLiouvilleIntegral (1 - γ) 0 (fun s : ℝ ↦ ((s ^ (β - 1) : ℝ) : ℂ) *
        Complex.mittagLeffler (α : ℂ) (β : ℂ) (lam * ((s ^ α : ℝ) : ℂ))) := by
    filter_upwards [Ioi_mem_nhds ht] with y _
    exact riemannLiouvilleIntegral_congr fun s hs ↦ by
      rw [← ofReal_rpow_sub_one_eq_cpow hs.1.le β, ← Complex.ofReal_cpow hs.1.le]
  rw [hev.deriv_eq, ← riemannLiouvilleDeriv_def,
    riemannLiouvilleDeriv_ofReal_rpow_mul_mittagLeffler hγ hβ hα lam ht,
    ofReal_rpow_sub_one_eq_cpow ht.le (β - γ), Complex.ofReal_cpow ht.le]

/-- **Real Riemann–Liouville derivative of power-weighted Mittag-Leffler kernels**
(Lemma 2.4). -/
theorem riemannLiouvilleDeriv_rpow_mul_mittagLeffler
    {γ β α t : ℝ} (hγ : γ ∈ Set.Ioo 0 1) (hβ : 0 < β) (hα : 0 < α) (lam : ℝ) (ht : 0 < t) :
    riemannLiouvilleDeriv γ 0
        (fun s : ℝ ↦ s ^ (β - 1) * Real.mittagLeffler α β (lam * s ^ α)) t =
      t ^ (β - γ - 1) * Real.mittagLeffler α (β - γ) (lam * t ^ α) := by
  rw [riemannLiouvilleDeriv_def]
  have hev : riemannLiouvilleIntegral (1 - γ) 0
      (fun s : ℝ ↦ s ^ (β - 1) * Real.mittagLeffler α β (lam * s ^ α)) =ᶠ[𝓝 t]
      fun y : ℝ ↦ y ^ (β - γ + 1 - 1) * Real.mittagLeffler α (β - γ + 1) (lam * y ^ α) := by
    filter_upwards [Ioi_mem_nhds ht] with y hy
    rw [riemannLiouvilleIntegral_rpow_mul_mittagLeffler (by linarith [hγ.2]) hβ hα lam hy,
      show β + (1 - γ) = β - γ + 1 by ring]
  rw [((Real.hasDerivAt_rpow_mul_mittagLeffler hα (β - γ + 1) lam
    ht).congr_of_eventuallyEq hev).deriv]
  ring_nf

/-- **Caputo derivative of power-weighted complex Mittag-Leffler kernels when $\beta > 1$**
(Lemma 2.4): for $\gamma \in (0, 1)$, $\beta > 1$, $\alpha > 0$, $\lambda \in \mathbb{C}$,
and $t > 0$, $({}^C D_{0^+}^\gamma (s \mapsto s^{\beta - 1}
E_{\alpha, \beta}(\lambda s^\alpha)))(t) = t^{\beta - \gamma - 1}
E_{\alpha, \beta - \gamma}(\lambda t^\alpha)$. -/
theorem caputoDeriv_ofReal_rpow_mul_mittagLeffler_of_one_lt
    {γ β α t : ℝ} (hγ : γ ∈ Set.Ioo 0 1) (hβ : 1 < β) (hα : 0 < α) (lam : ℂ) (ht : 0 < t) :
    caputoDeriv γ 0 (fun s : ℝ ↦ ((s ^ (β - 1) : ℝ) : ℂ) *
        Complex.mittagLeffler (α : ℂ) (β : ℂ) (lam * ((s ^ α : ℝ) : ℂ))) t =
      ((t ^ (β - γ - 1) : ℝ) : ℂ) *
        Complex.mittagLeffler (α : ℂ) ((β - γ : ℝ) : ℂ) (lam * ((t ^ α : ℝ) : ℂ)) := by
  rw [caputoDeriv_def, riemannLiouvilleIntegral_congr fun s hs ↦ by
    rw [(Complex.hasDerivAt_ofReal_rpow_mul_mittagLeffler hα β lam hs.1).deriv,
      show β - 2 = β - 1 - 1 by ring],
    riemannLiouvilleIntegral_ofReal_rpow_mul_mittagLeffler (by linarith [hγ.2])
      (sub_pos.mpr hβ) hα lam ht]
  congr 2 <;> ring_nf

/-- Caputo derivative of power-weighted complex Mittag-Leffler kernels when $\beta > 1$ with
complex powers `(s : ℂ) ^ ((β : ℂ) - 1)` and `(s : ℂ) ^ (α : ℂ)`. -/
theorem caputoDeriv_cpow_mul_mittagLeffler_of_one_lt
    {γ β α t : ℝ} (hγ : γ ∈ Set.Ioo 0 1) (hβ : 1 < β) (hα : 0 < α) (lam : ℂ) (ht : 0 < t) :
    caputoDeriv γ 0 (fun s : ℝ ↦ (s : ℂ) ^ ((β : ℂ) - 1) *
        Complex.mittagLeffler (α : ℂ) (β : ℂ) (lam * (s : ℂ) ^ (α : ℂ))) t =
      (t : ℂ) ^ ((β - γ : ℝ) - 1 : ℂ) *
        Complex.mittagLeffler (α : ℂ) ((β - γ : ℝ) : ℂ) (lam * (t : ℂ) ^ (α : ℂ)) := by
  rw [← caputoDerivOrder_one, caputoDerivOrder_congr fun s hs ↦ by
      rw [← ofReal_rpow_sub_one_eq_cpow hs.1.le β, ← Complex.ofReal_cpow hs.1.le],
    caputoDerivOrder_one, caputoDeriv_ofReal_rpow_mul_mittagLeffler_of_one_lt hγ hβ hα lam ht,
    ofReal_rpow_sub_one_eq_cpow ht.le (β - γ), Complex.ofReal_cpow ht.le]

/-- **Real Caputo derivative of power-weighted Mittag-Leffler kernels when $\beta > 1$**
(Lemma 2.4). -/
theorem caputoDeriv_rpow_mul_mittagLeffler_of_one_lt
    {γ β α t : ℝ} (hγ : γ ∈ Set.Ioo 0 1) (hβ : 1 < β) (hα : 0 < α) (lam : ℝ) (ht : 0 < t) :
    caputoDeriv γ 0 (fun s : ℝ ↦ s ^ (β - 1) * Real.mittagLeffler α β (lam * s ^ α)) t =
      t ^ (β - γ - 1) * Real.mittagLeffler α (β - γ) (lam * t ^ α) := by
  rw [caputoDeriv_def, riemannLiouvilleIntegral_congr fun s hs ↦ by
    rw [(Real.hasDerivAt_rpow_mul_mittagLeffler hα β lam hs.1).deriv,
      show β - 2 = β - 1 - 1 by ring],
    riemannLiouvilleIntegral_rpow_mul_mittagLeffler (by linarith [hγ.2]) (sub_pos.mpr hβ) hα lam
      ht]
  ring_nf

/-- Separation witness at $\beta = 1$: at $\alpha = \gamma = 1/2$, $\lambda = 1$, $t = 1$, the
Caputo derivative of $s \mapsto E_{1/2, 1}(s^{1/2})$ equals $E_{1/2, 1}(1)$ while its
Riemann–Liouville derivative equals $E_{1/2, 1/2}(1)$, differing by $\Gamma(1/2)^{-1} \ne 0$. -/
theorem caputoDeriv_mittagLefflerOne_ne_riemannLiouvilleDeriv_witness :
    let f : ℝ → ℝ :=
      fun s ↦ s ^ ((1 : ℝ) - 1) * Real.mittagLeffler (1 / 2) 1 (1 * s ^ (1 / 2 : ℝ))
    caputoDeriv (1 / 2) 0 f 1 = Real.mittagLeffler (1 / 2) 1 1 ∧
      riemannLiouvilleDeriv (1 / 2) 0 f 1 = Real.mittagLeffler (1 / 2) (1 / 2) 1 ∧
      caputoDeriv (1 / 2) 0 f 1 ≠ riemannLiouvilleDeriv (1 / 2) 0 f 1 := by
  intro f
  have hcap : caputoDeriv (1 / 2) 0 f 1 = Real.mittagLeffler (1 / 2) 1 1 := by
    have hfun : f = fun s : ℝ ↦ Real.mittagLefflerOne (1 / 2) (1 * s ^ (1 / 2 : ℝ)) := by
      ext s; simp [f, Real.mittagLefflerOne_def]
    rw [hfun, caputoDeriv_mittagLefflerOne_rpow (α := 1 / 2) ⟨by norm_num, by norm_num⟩
      (1 : ℝ) zero_lt_one, one_mul, Real.one_rpow, mul_one, Real.mittagLefflerOne_def]
  have hrl : riemannLiouvilleDeriv (1 / 2) 0 f 1 = Real.mittagLeffler (1 / 2) (1 / 2) 1 := by
    have hrl_raw := riemannLiouvilleDeriv_rpow_mul_mittagLeffler (γ := 1 / 2) (β := 1) (α := 1 / 2)
      ⟨by norm_num, by norm_num⟩ zero_lt_one (by norm_num) 1 zero_lt_one
    change riemannLiouvilleDeriv (1 / 2) 0 (fun s : ℝ ↦ s ^ ((1 : ℝ) - 1) *
      Real.mittagLeffler (1 / 2) 1 ((1 : ℝ) * s ^ (1 / 2 : ℝ))) 1 = _
    rw [hrl_raw, show (1 : ℝ) - 1 / 2 - 1 = -(1 / 2 : ℝ) by ring, Real.one_rpow, one_mul,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by ring, Real.one_rpow, mul_one]
  have hdiff := Real.mul_mittagLeffler_add_left (α := 1 / 2) (by norm_num) (1 / 2) 1
  rw [one_mul, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num] at hdiff
  have hG : (Real.Gamma (1 / 2))⁻¹ ≠ 0 := inv_ne_zero (Real.Gamma_pos_of_pos (by norm_num)).ne'
  refine ⟨hcap, hrl, fun heq ↦ hG ?_⟩
  rw [hcap, hrl] at heq
  linarith [hdiff, heq]

private lemma exists_gamma_re_div_norm_gamma_le (α : ℝ) (hα : 0 < α) (β : ℂ) (hβ : 0 < β.re) :
    ∃ C > 0, ∀ n : ℕ,
      Real.Gamma (α * (n : ℝ) + β.re) / ‖Complex.Gamma ((α : ℂ) * n + β)‖ ≤ C := by
  let f : ℝ → ℝ := fun r ↦ Real.Gamma (r + β.re) / ‖Complex.Gamma ((r : ℂ) + β)‖
  have hf_cont : ContinuousOn f (Icc 0 1) := by
    refine ContinuousOn.div (fun r hr ↦ ?_) (ContinuousOn.norm fun r hr ↦ ?_) fun r hr ↦ ?_
    · refine (Real.differentiableAt_Gamma fun m h ↦ ?_).continuousAt.comp
        (continuousAt_id.add continuousAt_const) |>.continuousWithinAt
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith [hr.1, show r + β.re = -(m : ℝ) from h]
    · refine (Complex.continuousAt_Gamma _ fun m h ↦ ?_).comp
        (Complex.continuous_ofReal.continuousAt.add continuousAt_const) |>.continuousWithinAt
      have hre := congrArg Complex.re h
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith [hr.1, show r + β.re = -(m : ℝ) from hre]
    · exact norm_ne_zero_iff.mpr (Complex.Gamma_ne_zero_of_re_pos
        (by simpa [Complex.add_re] using by linarith [hr.1]))
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.bddAbove_image hf_cont
  let C : ℝ := max C₀ 1
  have hf_step (r : ℝ) (hr : 0 ≤ r) : f (r + 1) ≤ f r := by
    have hre_pos : 0 < r + β.re := by linarith
    have hc_ne : (r : ℂ) + β ≠ 0 := fun h ↦ by
      have hre := congrArg Complex.re h
      simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre; linarith
    have hre_le : r + β.re ≤ ‖(r : ℂ) + β‖ := by
      simpa [Complex.add_re, Complex.ofReal_re] using Complex.re_le_norm ((r : ℂ) + β)
    dsimp only [f]
    rw [show r + 1 + β.re = (r + β.re) + 1 by ring, Real.Gamma_add_one hre_pos.ne',
      show ((r + 1 : ℝ) : ℂ) + β = ((r : ℂ) + β) + 1 by push_cast; ring,
      Complex.Gamma_add_one ((r : ℂ) + β) hc_ne, norm_mul]
    calc ((r + β.re) * Real.Gamma (r + β.re)) / (‖(r : ℂ) + β‖ * ‖Complex.Gamma ((r : ℂ) + β)‖)
        = ((r + β.re) / ‖(r : ℂ) + β‖) * f r := by dsimp only [f]; ring
      _ ≤ 1 * f r := mul_le_mul_of_nonneg_right (div_le_one_of_le₀ hre_le (norm_nonneg _))
          (div_nonneg (Real.Gamma_pos_of_pos hre_pos).le (norm_nonneg _))
      _ = f r := one_mul _
  have hf_nat_add (k : ℕ) (r₀ : ℝ) (hr₀ : 0 ≤ r₀) : f ((k : ℝ) + r₀) ≤ f r₀ := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, show ((k : ℝ) + 1) + r₀ = ((k : ℝ) + r₀) + 1 by ring]
      exact (hf_step _ (by positivity)).trans ih
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun n ↦ ?_⟩
  let k : ℕ := Nat.floor (α * (n : ℝ))
  let r₀ : ℝ := α * (n : ℝ) - k
  have hr₀_mem : r₀ ∈ Icc 0 1 := ⟨sub_nonneg.mpr (Nat.floor_le (by positivity)),
    by linarith [Nat.lt_floor_add_one (α * (n : ℝ))]⟩
  have hfn : f (α * (n : ℝ)) ≤ C := by
    calc f (α * (n : ℝ)) = f ((k : ℝ) + r₀) := by rw [show α * (n : ℝ) = (k : ℝ) + r₀ by simp [r₀]]
      _ ≤ f r₀ := hf_nat_add k r₀ hr₀_mem.1
      _ ≤ C₀ := hC₀ ⟨r₀, hr₀_mem, rfl⟩
      _ ≤ C := le_max_left _ _
  simpa [f, show ((α * (n : ℝ) : ℝ) : ℂ) = (α : ℂ) * n by push_cast; rfl] using hfn

/-- **Complex-order Riemann–Liouville integral of power-weighted complex Mittag-Leffler
kernels** for $\mathrm{Re}(\nu) < 0$, $\alpha > 0$, and complex $\beta \in \mathbb{C}$ with
$\mathrm{Re}(\beta) > 0$. -/
theorem complexRLIntegral_cpow_mul_mittagLeffler_complex
    {ν β : ℂ} {α t : ℝ} (hν : ν.re < 0) (hα : 0 < α) (hβ : 0 < β.re) (lam : ℂ) (ht : 0 < t) :
    complexRLIntegral ν 0 t (fun s : ℝ ↦ (s : ℂ) ^ (β - 1) *
        Complex.mittagLeffler (α : ℂ) β (lam * (s : ℂ) ^ (α : ℂ))) =
      (t : ℂ) ^ (β - ν - 1) *
        Complex.mittagLeffler (α : ℂ) (β - ν) (lam * (t : ℂ) ^ (α : ℂ)) := by
  let σ : ℂ := -ν
  have hσ : 0 < σ.re := by simpa [σ] using neg_pos.mpr hν
  let meas : Measure ℝ := volume.restrict (Ioo 0 t)
  let g : ℕ → ℝ → ℂ := fun n s ↦
    (Complex.Gamma σ)⁻¹ * (((t - s : ℝ) : ℂ) ^ (σ - 1) * ((s : ℂ) ^ (β - 1) *
      ((lam * (s : ℂ) ^ (α : ℂ)) ^ n / Complex.Gamma ((α : ℂ) * n + β))))
  have hγ_re_real (n : ℕ) : 0 < α * (n : ℝ) + β.re := by positivity
  have hγ_re (n : ℕ) : 0 < ((α : ℂ) * n + β).re := by
    simpa [Complex.add_re, Complex.mul_re] using hγ_re_real n
  have hcpow_mul_nat : ∀ {r : ℝ}, 0 < r → ∀ n : ℕ,
      (r : ℂ) ^ ((α : ℂ) * n) = ((r : ℂ) ^ (α : ℂ)) ^ n := fun {r} hr n ↦ by
    rw [show (α : ℂ) * n = ((α * (n : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow hr.le, Real.rpow_mul hr.le, Real.rpow_natCast,
      Complex.ofReal_pow, Complex.ofReal_cpow hr.le]
  have hg_eq (n : ℕ) {s : ℝ} (hs : s ∈ Ioo 0 t) :
      g n s = (lam ^ n / (Complex.Gamma σ * Complex.Gamma ((α : ℂ) * n + β))) *
        ((s : ℂ) ^ (((α : ℂ) * n + β) - 1) * ((t : ℂ) - s) ^ (σ - 1)) := by
    have hpow_s' : (s : ℂ) ^ (((α : ℂ) * n + β) - 1) =
        (s : ℂ) ^ (β - 1) * ((s : ℂ) ^ (α : ℂ)) ^ n := by
      rw [← hcpow_mul_nat hs.1 n, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hs.1.ne')]
      congr 1; ring
    dsimp only [g]
    rw [show (t : ℂ) - s = ((t - s : ℝ) : ℂ) by push_cast; rfl, hpow_s', mul_pow]; ring
  have hbeta_int (n : ℕ) :
      IntegrableOn (fun s : ℝ ↦ (s : ℂ) ^ (((α : ℂ) * n + β) - 1) *
        ((t : ℂ) - s) ^ (σ - 1)) (Ioo 0 t) := by
    have hG_pos : 0 < Real.Gamma σ.re := Real.Gamma_pos_of_pos hσ
    have hrpow := (integrableOn_sub_rpow_mul_rpow_Ioo hσ
      (by linarith [hγ_re n] : -1 < ((α : ℂ) * n + β).re - 1) ht).const_mul (Real.Gamma σ.re)
    refine hrpow.norm.mono' (ContinuousOn.aestronglyMeasurable (ContinuousOn.mul
      (Complex.continuous_ofReal.continuousOn.cpow_const fun x hx ↦ Or.inl (by simpa using hx.1))
      ((continuousOn_const.sub Complex.continuous_ofReal.continuousOn).cpow_const
        fun x hx ↦ Or.inl (by simpa using sub_pos.mpr hx.2))) measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hts_pos : 0 < t - s := sub_pos.mpr hs.2
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hs.1,
      show (t : ℂ) - s = ((t - s : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos hts_pos]
    simp only [Complex.sub_re, Complex.one_re]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hG_pos.le (mul_nonneg
      (div_nonneg (Real.rpow_nonneg hts_pos.le _) hG_pos.le) (Real.rpow_nonneg hs.1.le _)))]
    apply le_of_eq; field_simp [hG_pos.ne']
  have hg_int (n : ℕ) : Integrable (g n) meas := ((hbeta_int n).const_mul _).congr
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs; exact (hg_eq n hs).symm)
  have hbeta_eval (n : ℕ) :
      (∫ s in Ioo 0 t, (s : ℂ) ^ (((α : ℂ) * n + β) - 1) * ((t : ℂ) - s) ^ (σ - 1)) =
        (t : ℂ) ^ ((α : ℂ) * n + β + σ - 1) *
          (Complex.Gamma ((α : ℂ) * n + β) * Complex.Gamma σ /
            Complex.Gamma ((α : ℂ) * n + β + σ)) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le,
      Complex.betaIntegral_scaled _ σ ht, Complex.betaIntegral_eq_Gamma_mul_div _ σ (hγ_re n) hσ]
  have hGσ_ne : Complex.Gamma σ ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hσ
  have hg_eval (n : ℕ) :
      (∫ s, g n s ∂meas) = (t : ℂ) ^ (β - ν - 1) *
        ((lam * (t : ℂ) ^ (α : ℂ)) ^ n / Complex.Gamma ((α : ℂ) * n + (β - ν))) := by
    have hGz_ne : Complex.Gamma ((α : ℂ) * n + β) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (hγ_re n)
    have hpow_t : (t : ℂ) ^ ((α : ℂ) * n + β + σ - 1) =
        (t : ℂ) ^ (β - ν - 1) * ((t : ℂ) ^ (α : ℂ)) ^ n := by
      rw [← hcpow_mul_nat ht n, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ht.ne')]
      congr 1; simp only [σ]; ring
    calc (∫ s, g n s ∂meas)
        = ∫ s in Ioo 0 t, (lam ^ n / (Complex.Gamma σ * Complex.Gamma ((α : ℂ) * n + β))) *
            ((s : ℂ) ^ (((α : ℂ) * n + β) - 1) * ((t : ℂ) - s) ^ (σ - 1)) :=
          setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ hg_eq n hs
      _ = (lam ^ n / (Complex.Gamma σ * Complex.Gamma ((α : ℂ) * n + β))) *
            ∫ s in Ioo 0 t, (s : ℂ) ^ (((α : ℂ) * n + β) - 1) * ((t : ℂ) - s) ^ (σ - 1) :=
          integral_const_mul _ _
      _ = _ := by
          rw [hbeta_eval n, hpow_t, mul_pow, show (α : ℂ) * n + β + σ = (α : ℂ) * n + (β - ν) by
            simp only [σ]; ring]
          field_simp [hGσ_ne, hGz_ne]
  obtain ⟨Cγ, _, hCγ⟩ := exists_gamma_re_div_norm_gamma_le α hα β hβ
  let Cσ : ℝ := Real.Gamma σ.re / ‖Complex.Gamma σ‖
  have hCσ_pos : 0 < Cσ := div_pos (Real.Gamma_pos_of_pos hσ) (norm_pos_iff.mpr hGσ_ne)
  have hnorm_eval (n : ℕ) :
      (∫ s, ‖g n s‖ ∂meas) ≤ (Cσ * Cγ) * t ^ (β.re + σ.re - 1) *
        ((‖lam‖ * t ^ α) ^ n / Real.Gamma (α * (n : ℝ) + (β.re + σ.re))) := by
    have hGσ_pos : 0 < Real.Gamma σ.re := Real.Gamma_pos_of_pos hσ
    have hG_reσ_pos : 0 < Real.Gamma (α * (n : ℝ) + (β.re + σ.re)) :=
      Real.Gamma_pos_of_pos (by linarith [hγ_re_real n])
    have hrl_eq :
        (∫ s in Ioo 0 t, (t - s) ^ (σ.re - 1) / Real.Gamma σ.re * s ^ (α * (n : ℝ) + β.re - 1)) =
          Real.Gamma (α * (n : ℝ) + β.re) / Real.Gamma (α * (n : ℝ) + (β.re + σ.re)) *
            (t ^ (β.re + σ.re - 1) * (t ^ α) ^ n) := by
      have h := riemannLiouvilleIntegral_sub_rpow hσ
        (by linarith [hγ_re_real n] : -1 < α * (n : ℝ) + β.re - 1) ht
      rw [riemannLiouvilleIntegral_def,
        show α * (n : ℝ) + β.re - 1 + 1 = α * (n : ℝ) + β.re by ring,
        show σ.re + (α * (n : ℝ) + β.re - 1) + 1 = α * (n : ℝ) + (β.re + σ.re) by ring,
        show σ.re + (α * (n : ℝ) + β.re - 1) = α * (n : ℝ) + (β.re + σ.re) - 1 by ring] at h
      have h' : (∫ s in Ioo 0 t, (t - s) ^ (σ.re - 1) / Real.Gamma σ.re *
            s ^ (α * (n : ℝ) + β.re - 1)) = Real.Gamma (α * (n : ℝ) + β.re) /
            Real.Gamma (α * (n : ℝ) + (β.re + σ.re)) * t ^ (α * (n : ℝ) + (β.re + σ.re) - 1) := by
        simpa only [sub_zero, smul_eq_mul] using h
      rw [h', ← Real.rpow_natCast (t ^ α) n, ← Real.rpow_mul ht.le, ← Real.rpow_add ht]
      congr 1; congr 1; ring
    have hcongr : (∫ s in Ioo 0 t, ‖g n s‖) = Cσ * (‖lam‖ ^ n / ‖Complex.Gamma ((α : ℂ) * n + β)‖) *
          ∫ s in Ioo 0 t, (t - s) ^ (σ.re - 1) / Real.Gamma σ.re *
            s ^ (α * (n : ℝ) + β.re - 1) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      rw [hg_eq n hs, norm_mul, norm_div, norm_pow, norm_mul, norm_mul,
        Complex.norm_cpow_eq_rpow_re_of_pos hs.1,
        show (t : ℂ) - s = ((t - s : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_cpow_eq_rpow_re_of_pos (sub_pos.mpr hs.2)]
      simp only [Cσ, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.natCast_re, Complex.ofReal_im, Complex.natCast_im, mul_zero, sub_zero,
        Complex.one_re]
      field_simp [hGσ_pos.ne']
    change (∫ s in Ioo 0 t, ‖g n s‖) ≤ _
    rw [hcongr, hrl_eq, mul_pow]
    calc Cσ * (‖lam‖ ^ n / ‖Complex.Gamma ((α : ℂ) * n + β)‖) *
          (Real.Gamma (α * (n : ℝ) + β.re) / Real.Gamma (α * (n : ℝ) + (β.re + σ.re)) *
            (t ^ (β.re + σ.re - 1) * (t ^ α) ^ n))
        = Cσ * (Real.Gamma (α * (n : ℝ) + β.re) / ‖Complex.Gamma ((α : ℂ) * n + β)‖) *
            (t ^ (β.re + σ.re - 1) * (‖lam‖ ^ n * (t ^ α) ^ n /
              Real.Gamma (α * (n : ℝ) + (β.re + σ.re)))) := by ring
      _ ≤ Cσ * Cγ * (t ^ (β.re + σ.re - 1) * (‖lam‖ ^ n * (t ^ α) ^ n /
            Real.Gamma (α * (n : ℝ) + (β.re + σ.re)))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hCγ n) hCσ_pos.le)
            (mul_nonneg (Real.rpow_nonneg ht.le _) (div_nonneg (by positivity) hG_reσ_pos.le))
      _ = (Cσ * Cγ) * t ^ (β.re + σ.re - 1) *
            (‖lam‖ ^ n * (t ^ α) ^ n / Real.Gamma (α * (n : ℝ) + (β.re + σ.re))) := by ring
  have hnorm_sum : Summable fun n : ℕ ↦ ∫ s, ‖g n s‖ ∂meas := by
    have hmaj : Summable fun n : ℕ ↦ (Cσ * Cγ) * t ^ (β.re + σ.re - 1) *
        ((‖lam‖ * t ^ α) ^ n / Real.Gamma (α * (n : ℝ) + (β.re + σ.re))) := by
      have hs := (Complex.summable_norm_mittagLeffler_term (α := (α : ℂ)) (by simpa using hα)
        ((β.re + σ.re : ℝ) : ℂ) ((‖lam‖ * t ^ α : ℝ) : ℂ)).mul_left
          ((Cσ * Cγ) * t ^ (β.re + σ.re - 1))
      refine hs.congr fun n ↦ ?_
      have hG_pos : 0 < Real.Gamma (α * (n : ℝ) + (β.re + σ.re)) :=
        Real.Gamma_pos_of_pos (by linarith [hγ_re_real n])
      rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        show (α : ℂ) * n + ((β.re + σ.re : ℝ) : ℂ) =
          ((α * (n : ℝ) + (β.re + σ.re) : ℝ) : ℂ) by push_cast; ring,
        Complex.Gamma_ofReal, Complex.norm_real, Real.norm_of_nonneg hG_pos.le]
    exact hmaj.of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) hnorm_eval
  have htsum := hasSum_integral_of_summable_integral_norm hg_int hnorm_sum
  have hcongr_lhs : complexRLIntegral ν 0 t (fun s : ℝ ↦ (s : ℂ) ^ (β - 1) *
        Complex.mittagLeffler (α : ℂ) β (lam * (s : ℂ) ^ (α : ℂ))) =
      ∫ s, (∑' n : ℕ, g n s) ∂meas := by
    rw [complexRLIntegral_def, intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    have hser := (((Complex.hasSum_mittagLeffler (α := (α : ℂ)) (by simpa using hα) β
      (lam * (s : ℂ) ^ (α : ℂ))).mul_left ((s : ℂ) ^ (β - 1))).mul_left
      (((t - s : ℝ) : ℂ) ^ (σ - 1))).mul_left (Complex.Gamma σ)⁻¹
    simpa only [g, σ, sub_zero, neg_neg] using hser.tsum_eq.symm
  have hrhs := (Complex.hasSum_mittagLeffler (α := (α : ℂ)) (by simpa using hα)
    (β - ν) (lam * (t : ℂ) ^ (α : ℂ))).mul_left ((t : ℂ) ^ (β - ν - 1))
  rw [funext hg_eval] at htsum; rw [hcongr_lhs, htsum.unique hrhs]

/-- **Riemann–Liouville integral of power-weighted complex Mittag-Leffler kernels** for real
$\sigma > 0$, $\alpha > 0$, and complex $\beta \in \mathbb{C}$ with $\mathrm{Re}(\beta) > 0$. -/
theorem riemannLiouvilleIntegral_cpow_mul_mittagLeffler_complex
    {σ α t : ℝ} {β : ℂ} (hσ : 0 < σ) (hα : 0 < α) (hβ : 0 < β.re) (lam : ℂ) (ht : 0 < t) :
    riemannLiouvilleIntegral σ 0 (fun s : ℝ ↦ (s : ℂ) ^ (β - 1) *
        Complex.mittagLeffler (α : ℂ) β (lam * (s : ℂ) ^ (α : ℂ))) t =
      (t : ℂ) ^ (β + (σ : ℂ) - 1) *
        Complex.mittagLeffler (α : ℂ) (β + (σ : ℂ)) (lam * (t : ℂ) ^ (α : ℂ)) := by
  rw [← complexRLIntegral_neg_ofReal_eq_riemannLiouvilleIntegral ht.le,
    complexRLIntegral_cpow_mul_mittagLeffler_complex (by simpa using neg_lt_zero.mpr hσ)
      hα hβ lam ht, sub_neg_eq_add]

/-- **Riemann–Liouville derivative of power-weighted complex Mittag-Leffler kernels**
(Lemma 2.4) for real $\gamma \in (0, 1)$, $\alpha > 0$, and complex $\beta \in \mathbb{C}$
with $\mathrm{Re}(\beta) > 0$. -/
theorem riemannLiouvilleDeriv_cpow_mul_mittagLeffler_complex
    {γ α t : ℝ} {β : ℂ} (hγ : γ ∈ Set.Ioo 0 1) (hα : 0 < α) (hβ : 0 < β.re) (lam : ℂ)
    (ht : 0 < t) :
    riemannLiouvilleDeriv γ 0 (fun s : ℝ ↦ (s : ℂ) ^ (β - 1) *
        Complex.mittagLeffler (α : ℂ) β (lam * (s : ℂ) ^ (α : ℂ))) t =
      (t : ℂ) ^ (β - (γ : ℂ) - 1) *
        Complex.mittagLeffler (α : ℂ) (β - (γ : ℂ)) (lam * (t : ℂ) ^ (α : ℂ)) := by
  rw [riemannLiouvilleDeriv_def]
  have hev : riemannLiouvilleIntegral (1 - γ) 0 (fun s : ℝ ↦ (s : ℂ) ^ (β - 1) *
        Complex.mittagLeffler (α : ℂ) β (lam * (s : ℂ) ^ (α : ℂ))) =ᶠ[𝓝 t]
      fun y : ℝ ↦ (y : ℂ) ^ ((β - (γ : ℂ) + 1) - 1) *
        Complex.mittagLeffler (α : ℂ) (β - (γ : ℂ) + 1) (lam * (y : ℂ) ^ (α : ℂ)) := by
    filter_upwards [Ioi_mem_nhds ht] with y hy
    rw [riemannLiouvilleIntegral_cpow_mul_mittagLeffler_complex (by linarith [hγ.2]) hα hβ lam hy,
      show β + ((1 - γ : ℝ) : ℂ) = β - (γ : ℂ) + 1 by push_cast; ring]
  rw [((Complex.hasDerivAt_ofReal_cpow_mul_mittagLeffler (by simpa using hα) (β - (γ : ℂ) + 1) lam
    ht).congr_of_eventuallyEq hev).deriv]
  congr 2 <;> ring

/-- Integer-order differentiation identity for the complex power-weighted Mittag-Leffler kernel
$s^{\beta - 1} E_{\alpha, \beta}(\lambda s^\alpha)$ on $(0, \infty)$ for $\mathrm{Re}(\alpha) > 0$,
$\beta \in \mathbb{C}$, and $m \in \mathbb{N}$. -/
theorem iteratedDeriv_cpow_mul_mittagLeffler_nat
    (m : ℕ) {α : ℂ} (hα : 0 < α.re) (β lam : ℂ) {t : ℝ} (ht : 0 < t) :
    iteratedDeriv m (fun s : ℝ ↦ (s : ℂ) ^ (β - 1) *
        Complex.mittagLeffler α β (lam * (s : ℂ) ^ α)) t =
      (t : ℂ) ^ (β - (m : ℂ) - 1) *
        Complex.mittagLeffler α (β - (m : ℂ)) (lam * (t : ℂ) ^ α) := by
  have hev : (fun s : ℝ ↦ (s : ℂ) ^ (β - 1) * Complex.mittagLeffler α β (lam * (s : ℂ) ^ α))
      =ᶠ[𝓝 t] Complex.prabhakarKernel α β lam 1 := by
    filter_upwards [Ioi_mem_nhds ht] with s _
    rw [Complex.prabhakarKernel_def, Complex.prabhakar_one_gamma]
  rw [hev.iteratedDeriv_eq m, Complex.iteratedDeriv_prabhakarKernel_of_pos hα β lam 1 m ht,
    Complex.prabhakarKernel_def, Complex.prabhakar_one_gamma]

/-- **Complex-order Riemann–Liouville differintegral of power-weighted complex Mittag-Leffler
kernels** (Lemma 2.4): for any complex order $\gamma \in \mathbb{C}$ (in particular
$\mathrm{Re}(\gamma) > 0$), $\alpha > 0$, complex $\beta \in \mathbb{C}$ with
$\mathrm{Re}(\beta) > 0$, $\lambda \in \mathbb{C}$, and $t > 0$. -/
theorem complexRLDifferintegral_cpow_mul_mittagLeffler
    (γ : ℂ) {α t : ℝ} {β : ℂ} (hα : 0 < α) (hβ : 0 < β.re) (lam : ℂ) (ht : 0 < t) :
    complexRLDifferintegral γ 0 t (fun s : ℝ ↦ (s : ℂ) ^ (β - 1) *
        Complex.mittagLeffler (α : ℂ) β (lam * (s : ℂ) ^ (α : ℂ))) =
      (t : ℂ) ^ (β - γ - 1) *
        Complex.mittagLeffler (α : ℂ) (β - γ) (lam * (t : ℂ) ^ (α : ℂ)) := by
  by_cases hγ : γ.re < 0
  · rw [complexRLDifferintegral_of_re_lt_zero hγ]
    exact complexRLIntegral_cpow_mul_mittagLeffler_complex hγ hα hβ lam ht
  · have hγ_nn : 0 ≤ γ.re := not_lt.mp hγ
    rw [complexRLDifferintegral_of_re_nonneg hγ_nn]
    set m : ℕ := ⌊γ.re⌋₊ + 1
    have hm_re : (γ - (m : ℂ)).re < 0 := by
      rw [Complex.sub_re, Complex.natCast_re]
      simp only [m, Nat.cast_add, Nat.cast_one]
      linarith [Nat.lt_floor_add_one γ.re]
    have hev : (fun y : ℝ ↦ complexRLIntegral (γ - (m : ℂ)) 0 y (fun s : ℝ ↦ (s : ℂ) ^ (β - 1) *
          Complex.mittagLeffler (α : ℂ) β (lam * (s : ℂ) ^ (α : ℂ)))) =ᶠ[𝓝 t]
        fun y : ℝ ↦ (y : ℂ) ^ ((β - γ + (m : ℂ)) - 1) *
          Complex.mittagLeffler (α : ℂ) (β - γ + (m : ℂ)) (lam * (y : ℂ) ^ (α : ℂ)) := by
      filter_upwards [Ioi_mem_nhds ht] with y hy
      rw [complexRLIntegral_cpow_mul_mittagLeffler_complex hm_re hα hβ lam hy,
        show β - (γ - (m : ℂ)) = β - γ + (m : ℂ) by ring]
    rw [hev.iteratedDeriv_eq m,
      iteratedDeriv_cpow_mul_mittagLeffler_nat m (by simpa using hα) (β - γ + (m : ℂ)) lam ht,
      show β - γ + (m : ℂ) - (m : ℂ) = β - γ by ring]

/-- **Caputo derivative of power-weighted complex Mittag-Leffler kernels when
$\mathrm{Re}(\beta) > 1$** (Lemma 2.4): for real $\gamma \in (0, 1)$, $\alpha > 0$, and
complex $\beta \in \mathbb{C}$ with $\mathrm{Re}(\beta) > 1$. -/
theorem caputoDeriv_cpow_mul_mittagLeffler_of_one_lt_re
    {γ α t : ℝ} {β : ℂ} (hγ : γ ∈ Set.Ioo 0 1) (hα : 0 < α) (hβ : 1 < β.re) (lam : ℂ)
    (ht : 0 < t) :
    caputoDeriv γ 0 (fun s : ℝ ↦ (s : ℂ) ^ (β - 1) *
        Complex.mittagLeffler (α : ℂ) β (lam * (s : ℂ) ^ (α : ℂ))) t =
      (t : ℂ) ^ (β - (γ : ℂ) - 1) *
        Complex.mittagLeffler (α : ℂ) (β - (γ : ℂ)) (lam * (t : ℂ) ^ (α : ℂ)) := by
  rw [caputoDeriv_def, riemannLiouvilleIntegral_congr fun s hs ↦ by
    rw [(Complex.hasDerivAt_ofReal_cpow_mul_mittagLeffler (by simpa using hα) β lam hs.1).deriv,
      show β - 2 = (β - 1) - 1 by ring],
    riemannLiouvilleIntegral_cpow_mul_mittagLeffler_complex (by linarith [hγ.2]) hα
      (by simpa using sub_pos.mpr hβ) lam ht,
    show β - 1 + ((1 - γ : ℝ) : ℂ) = β - (γ : ℂ) by push_cast; ring]

/-- **Higher-order Caputo derivative of power-weighted complex Mittag-Leffler kernels**
(Lemma 2.4): for $m \ge 1$, real $\gamma \in (m - 1, m)$, $\alpha > 0$, and complex
$\beta \in \mathbb{C}$ with $\mathrm{Re}(\beta) > m$. -/
theorem caputoDerivOrder_cpow_mul_mittagLeffler_of_lt_re
    {m : ℕ} (hm : 1 ≤ m) {γ α t : ℝ} {β : ℂ} (hγ_lo : (m : ℝ) - 1 < γ) (hγ_hi : γ < m)
    (hα : 0 < α) (hβ : (m : ℝ) < β.re) (lam : ℂ) (ht : 0 < t) :
    caputoDerivOrder m γ 0 (fun s : ℝ ↦ (s : ℂ) ^ (β - 1) *
        Complex.mittagLeffler (α : ℂ) β (lam * (s : ℂ) ^ (α : ℂ))) t =
      (t : ℂ) ^ (β - (γ : ℂ) - 1) *
        Complex.mittagLeffler (α : ℂ) (β - (γ : ℂ)) (lam * (t : ℂ) ^ (α : ℂ)) := by
  have _ := hm
  have _ := hγ_lo
  rw [caputoDerivOrder_def, riemannLiouvilleIntegral_congr fun s hs ↦
    iteratedDeriv_cpow_mul_mittagLeffler_nat m (by simpa using hα) β lam hs.1,
    riemannLiouvilleIntegral_cpow_mul_mittagLeffler_complex (sub_pos.mpr hγ_hi) hα
      (by simpa using sub_pos.mpr hβ) lam ht,
    show β - (m : ℂ) + (((m : ℝ) - γ : ℝ) : ℂ) = β - (γ : ℂ) by push_cast; ring]

/-- **Complex-order Caputo derivative of power-weighted complex Mittag-Leffler kernels**
(Lemma 2.4): for $\gamma \in \mathbb{C}$ with $\mathrm{Re}(\gamma) \ge 0$ (in particular
$\mathrm{Re}(\gamma) > 0$), $\alpha > 0$, $\beta \in \mathbb{C}$ with
$\mathrm{Re}(\beta) > \lfloor \mathrm{Re}(\gamma) \rfloor_+ + 1$, $\lambda \in \mathbb{C}$,
and $t > 0$. -/
theorem complexCaputoDeriv_cpow_mul_mittagLeffler_of_lt_re
    {γ β : ℂ} {α t : ℝ} (_hγ : 0 ≤ γ.re) (hα : 0 < α)
    (hβ : ((⌊γ.re⌋₊ + 1 : ℕ) : ℝ) < β.re) (lam : ℂ) (ht : 0 < t) :
    complexCaputoDeriv γ 0 t (fun s : ℝ ↦ (s : ℂ) ^ (β - 1) *
        Complex.mittagLeffler (α : ℂ) β (lam * (s : ℂ) ^ (α : ℂ))) =
      (t : ℂ) ^ (β - γ - 1) *
        Complex.mittagLeffler (α : ℂ) (β - γ) (lam * (t : ℂ) ^ (α : ℂ)) := by
  rw [complexCaputoDeriv_def]
  set m : ℕ := ⌊γ.re⌋₊ + 1
  have hm_re : (γ - (m : ℂ)).re < 0 := by
    rw [Complex.sub_re, Complex.natCast_re]
    simp only [m, Nat.cast_add, Nat.cast_one]
    linarith [Nat.lt_floor_add_one γ.re]
  have hβm : 0 < (β - (m : ℂ)).re := by
    simpa [m, Complex.sub_re, Complex.natCast_re] using sub_pos.mpr hβ
  rw [complexRLIntegral_congr_Ioo ht.le fun s hs ↦
      iteratedDeriv_cpow_mul_mittagLeffler_nat m (by simpa using hα) β lam hs.1,
    complexRLIntegral_cpow_mul_mittagLeffler_complex hm_re hα hβm lam ht,
    show β - (m : ℂ) - (γ - (m : ℂ)) = β - γ by ring]

/-- **Complex-order Caputo derivative of power-weighted complex Mittag-Leffler kernels when
$\mathrm{Re}(\beta) > 1$** (Lemma 2.4): for $\gamma \in \mathbb{C}$ with
$0 < \mathrm{Re}(\gamma) < 1$, $\alpha > 0$, $\beta \in \mathbb{C}$ with $\mathrm{Re}(\beta) > 1$,
$\lambda \in \mathbb{C}$, and $t > 0$. -/
theorem complexCaputoDeriv_cpow_mul_mittagLeffler_of_one_lt_re
    {γ β : ℂ} {α t : ℝ} (hγ_pos : 0 < γ.re) (hγ_lt : γ.re < 1) (hα : 0 < α)
    (hβ : 1 < β.re) (lam : ℂ) (ht : 0 < t) :
    complexCaputoDeriv γ 0 t (fun s : ℝ ↦ (s : ℂ) ^ (β - 1) *
        Complex.mittagLeffler (α : ℂ) β (lam * (s : ℂ) ^ (α : ℂ))) =
      (t : ℂ) ^ (β - γ - 1) *
        Complex.mittagLeffler (α : ℂ) (β - γ) (lam * (t : ℂ) ^ (α : ℂ)) := by
  have hfl : ⌊γ.re⌋₊ = 0 := Nat.floor_eq_zero.mpr hγ_lt
  exact complexCaputoDeriv_cpow_mul_mittagLeffler_of_lt_re hγ_pos.le hα
    (by simpa [hfl] using hβ) lam ht

/-- **General-order Caputo identity at $\beta = 1$** (Lemma 2.4 boundary case): for
$\gamma \in \mathbb{C}$ with $\mathrm{Re}(\gamma) \ge 0$, $\alpha > \lfloor \mathrm{Re}(\gamma)
\rfloor_+$, $\lambda \in \mathbb{C}$, and $t > 0$,
$D_t^\gamma E_{\alpha, 1}(\lambda t^\alpha) =
\lambda t^{\alpha - \gamma} E_{\alpha, \alpha - \gamma + 1}(\lambda t^\alpha) =
t^{-\gamma} E_{\alpha, 1 - \gamma}(\lambda t^\alpha) - t^{-\gamma} / \Gamma(1 - \gamma)$. -/
theorem complexCaputoDeriv_mittagLefflerOne_cpow
    {γ : ℂ} {α t : ℝ} (_hγ : 0 ≤ γ.re) (hα : (⌊γ.re⌋₊ : ℝ) < α) (lam : ℂ) (ht : 0 < t) :
    complexCaputoDeriv γ 0 t (fun s : ℝ ↦
        Complex.mittagLefflerOne (α : ℂ) (lam * (s : ℂ) ^ (α : ℂ))) =
      lam * (t : ℂ) ^ ((α : ℂ) - γ) *
        Complex.mittagLeffler (α : ℂ) ((α : ℂ) - γ + 1) (lam * (t : ℂ) ^ (α : ℂ)) ∧
    complexCaputoDeriv γ 0 t (fun s : ℝ ↦
        Complex.mittagLefflerOne (α : ℂ) (lam * (s : ℂ) ^ (α : ℂ))) =
      (t : ℂ) ^ (-γ) * Complex.mittagLeffler (α : ℂ) (1 - γ) (lam * (t : ℂ) ^ (α : ℂ)) -
        (t : ℂ) ^ (-γ) / Complex.Gamma (1 - γ) := by
  set m : ℕ := ⌊γ.re⌋₊ + 1
  have hm : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le _)
  have hm_re : (γ - (m : ℂ)).re < 0 := by
    rw [Complex.sub_re, Complex.natCast_re]
    simp only [m, Nat.cast_add, Nat.cast_one]
    linarith [Nat.lt_floor_add_one γ.re]
  have hα_pos : 0 < α := lt_of_le_of_lt (Nat.cast_nonneg _) hα
  have hαm : 0 < (((α + 1 - (m : ℝ) : ℝ) : ℂ)).re := by
    simp only [Complex.ofReal_re, m, Nat.cast_add, Nat.cast_one]; linarith
  have h1 : complexCaputoDeriv γ 0 t (fun s : ℝ ↦
        Complex.mittagLefflerOne (α : ℂ) (lam * (s : ℂ) ^ (α : ℂ))) =
      lam * (t : ℂ) ^ ((α : ℂ) - γ) *
        Complex.mittagLeffler (α : ℂ) ((α : ℂ) - γ + 1) (lam * (t : ℂ) ^ (α : ℂ)) := by
    rw [complexCaputoDeriv_def, complexRLIntegral_congr_Ioo ht.le fun s hs ↦
        iteratedDeriv_cpow_mittagLefflerOne_eq hα_pos hm lam hs.1,
      complexRLIntegral_const_mul,
      complexRLIntegral_cpow_mul_mittagLeffler_complex hm_re hα_pos hαm lam ht]
    have he1 : (((α + 1 - (m : ℝ) : ℝ) : ℂ)) - (γ - (m : ℂ)) - 1 = (α : ℂ) - γ := by
      push_cast; ring
    have he2 : (((α + 1 - (m : ℝ) : ℝ) : ℂ)) - (γ - (m : ℂ)) = (α : ℂ) - γ + 1 := by
      push_cast; ring
    rw [he1, he2]; ring
  refine ⟨h1, ?_⟩
  rw [h1]
  have hshift := Complex.mul_mittagLeffler_add_left (α := (α : ℂ)) (by simpa using hα_pos)
    (1 - γ) (lam * (t : ℂ) ^ (α : ℂ))
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hpow : (t : ℂ) ^ ((α : ℂ) - γ) = (t : ℂ) ^ (-γ) * (t : ℂ) ^ (α : ℂ) := by
    rw [← Complex.cpow_add _ _ ht_ne]; congr 1; ring
  have hpar : (α : ℂ) + (1 - γ) = (α : ℂ) - γ + 1 := by ring
  rw [hpow, ← hpar]
  linear_combination (t : ℂ) ^ (-γ) * hshift

end MeasureTheory

end Papers.arxiv_2505_08252
