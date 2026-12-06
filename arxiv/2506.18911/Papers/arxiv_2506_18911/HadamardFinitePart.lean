module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. V. Anikin,
   "Complexity of Radon transforms", arXiv:2506.18911 (v2),
   https://arxiv.org/abs/2506.18911 (DOI: 10.54546/NaturalSciRev.100501).
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FourierRestriction.SokhotskiPlemelj
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

/-!
# Pole Regularizations, Global Sokhotski--Plemelj, and Hadamard Finite Part (`arXiv:2506.18911v2`)

One-dimensional distributional analytic machinery for the $\varepsilon$-regularized planar Radon
inversion formula in Section 2 of I. V. Anikin, *Complexity of Radon transforms*
(`arXiv:2506.18911v2`, *Natural Sci.Rev.* 2 (2025) 5, 100501):

1. **Pole regularization kernels**: `poleRegKernel` and `lambdaPoleRegKernel`, closed forms
   $-i/(\eta - i\varepsilon)$ and
   $-(\eta - i\varepsilon)^{-2} = \partial_\eta(\eta - i\varepsilon)^{-1}$.
2. **Global Sokhotski--Plemelj**: `hasCauchyPV_div_sub_global` and
   `tendsto_integral_div_sub_I_mul_global` on $\mathbb{R}$.
3. **Hadamard finite part $\mathrm{Pf}(1/\eta^2)$**: `hadamardFpInvSqTrunc`, `HasHadamardFpInvSq`,
   `hadamardFpInvSq`, `(0, \infty)` integral form, Cauchy PV equivalence via IBP, limiting
   absorption, real/imaginary separation, Schwartz specialization, and a Gaussian witness under
   standard Lean axioms.
-/

public section

namespace Papers.arxiv_2506_18911

open Filter MeasureTheory Set Topology
open scoped Real SchwartzMap

section PoleRegularization

private lemma sub_I_mul_ne_zero' (η : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (η : ℂ) - Complex.I * (ε : ℂ) ≠ 0 := by
  intro h; have him := congrArg Complex.im h; simp at him; linarith

private lemma norm_sub_I_mul_ge' (η : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ε ≤ ‖(η : ℂ) - Complex.I * (ε : ℂ)‖ := by
  have him : |((η : ℂ) - Complex.I * (ε : ℂ)).im| = ε := by simp [abs_of_pos hε]
  calc ε = |((η : ℂ) - Complex.I * (ε : ℂ)).im| := him.symm
    _ ≤ ‖(η : ℂ) - Complex.I * (ε : ℂ)‖ := Complex.abs_im_le_norm _

private lemma exp_arg_pole_re (ε η : ℝ) :
    (-Complex.I * ((η : ℂ) - Complex.I * (ε : ℂ))).re = -ε := by simp [Complex.mul_re]

private lemma exp_arg_pole_ne_zero {ε : ℝ} (hε : 0 < ε) (η : ℝ) :
    -Complex.I * ((η : ℂ) - Complex.I * (ε : ℂ)) ≠ 0 := by
  intro h; have hre := congrArg Complex.re h; rw [exp_arg_pole_re, Complex.zero_re] at hre; linarith

/-- Regularized half-line exponential kernel
$\int_0^{+\infty} e^{-i\lambda(\eta - i\varepsilon)}\,d\lambda$. -/
noncomputable def poleRegKernel (ε η : ℝ) : ℂ :=
  ∫ lam in Set.Ioi (0 : ℝ),
    Complex.exp (-Complex.I * (lam : ℂ) * ((η : ℂ) - Complex.I * (ε : ℂ)))

/-- Definitional unfolding of `Papers.«arxiv-2506.18911».poleRegKernel`. -/
lemma poleRegKernel_def (ε η : ℝ) :
    poleRegKernel ε η = ∫ lam in Set.Ioi (0 : ℝ),
      Complex.exp (-Complex.I * (lam : ℂ) * ((η : ℂ) - Complex.I * (ε : ℂ))) := (rfl)

/-- Exact evaluation of `poleRegKernel` for `0 < ε`:
$\int_0^{+\infty} e^{-i\lambda(\eta - i\varepsilon)}\,d\lambda = -i / (\eta - i\varepsilon)$. -/
theorem poleRegKernel_eq {ε : ℝ} (hε : 0 < ε) (η : ℝ) :
    poleRegKernel ε η = -Complex.I / ((η : ℂ) - Complex.I * (ε : ℂ)) := by
  let a : ℂ := -Complex.I * ((η : ℂ) - Complex.I * (ε : ℂ))
  have ha_re : a.re < 0 := by dsimp only [a]; rw [exp_arg_pole_re]; linarith
  have heq : (fun lam : ℝ ↦
      Complex.exp (-Complex.I * (lam : ℂ) * ((η : ℂ) - Complex.I * (ε : ℂ)))) =
      fun lam : ℝ ↦ Complex.exp (a * (lam : ℂ)) :=
    funext fun lam ↦ congrArg Complex.exp (by dsimp only [a]; ring)
  rw [poleRegKernel_def, heq, integral_exp_mul_complex_Ioi ha_re 0, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero]
  have hden := sub_I_mul_ne_zero' η hε
  have ha_ne := exp_arg_pole_ne_zero hε η
  dsimp only [a] at ha_ne ⊢
  field_simp [hden, ha_ne]; simp [Complex.I_sq]

/-- Continuity of `η ↦ poleRegKernel ε η` for `0 < ε`. -/
theorem continuous_poleRegKernel {ε : ℝ} (hε : 0 < ε) : Continuous (poleRegKernel ε) := by
  rw [show poleRegKernel ε = fun η : ℝ ↦ -Complex.I / ((η : ℂ) - Complex.I * (ε : ℂ)) from
    funext (poleRegKernel_eq hε)]
  exact continuous_const.div (Complex.continuous_ofReal.sub continuous_const)
    fun η ↦ sub_I_mul_ne_zero' η hε

/-- Uniform bound `‖poleRegKernel ε η‖ ≤ ε⁻¹` for `0 < ε`. -/
theorem norm_poleRegKernel_le {ε : ℝ} (hε : 0 < ε) (η : ℝ) : ‖poleRegKernel ε η‖ ≤ ε⁻¹ := by
  rw [poleRegKernel_eq hε η, norm_div, norm_neg, Complex.norm_I, one_div]
  exact inv_anti₀ hε (norm_sub_I_mul_ge' η hε)

/-- Regularized half-line dipole kernel
$\int_0^{+\infty} \lambda\,e^{-i\lambda(\eta - i\varepsilon)}\,d\lambda$. -/
noncomputable def lambdaPoleRegKernel (ε η : ℝ) : ℂ :=
  ∫ lam in Set.Ioi (0 : ℝ),
    (lam : ℂ) * Complex.exp (-Complex.I * (lam : ℂ) * ((η : ℂ) - Complex.I * (ε : ℂ)))

/-- Definitional unfolding of `Papers.«arxiv-2506.18911».lambdaPoleRegKernel`. -/
lemma lambdaPoleRegKernel_def (ε η : ℝ) :
    lambdaPoleRegKernel ε η = ∫ lam in Set.Ioi (0 : ℝ),
      (lam : ℂ) * Complex.exp (-Complex.I * (lam : ℂ) * ((η : ℂ) - Complex.I * (ε : ℂ))) := (rfl)

private lemma mul_exp_half_le_exp {ε lam : ℝ} (hε : 0 < ε) :
    lam ≤ (2 / ε) * Real.exp ((ε / 2) * lam) := by
  have hmul : (ε / 2) * lam ≤ Real.exp ((ε / 2) * lam) := by
    linarith [Real.add_one_le_exp ((ε / 2) * lam)]
  calc lam = (2 / ε) * ((ε / 2) * lam) := by field_simp [hε.ne']
    _ ≤ (2 / ε) * Real.exp ((ε / 2) * lam) := mul_le_mul_of_nonneg_left hmul (by positivity)

private lemma integrableOn_mul_exp_pole_Ioi {ε : ℝ} (hε : 0 < ε) (a : ℂ) (ha : a.re = -ε) :
    IntegrableOn (fun lam : ℝ ↦ (lam : ℂ) * Complex.exp (a * (lam : ℂ))) (Set.Ioi 0) volume := by
  have hcont : Continuous fun lam : ℝ ↦ (lam : ℂ) * Complex.exp (a * (lam : ℂ)) := by fun_prop
  refine ((integrableOn_exp_mul_Ioi (by linarith : -(ε / 2) < 0) 0).const_mul (2 / ε)).mono'
    hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam (hlam : 0 < lam)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam, Complex.norm_exp,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, ha]
  calc lam * Real.exp (-ε * lam)
      ≤ ((2 / ε) * Real.exp ((ε / 2) * lam)) * Real.exp (-ε * lam) :=
        mul_le_mul_of_nonneg_right (mul_exp_half_le_exp hε) (Real.exp_pos _).le
    _ = (2 / ε) * Real.exp (-(ε / 2) * lam) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma tendsto_antideriv_mul_exp_atTop {ε : ℝ} (hε : 0 < ε) (a : ℂ) (ha : a.re = -ε) :
    Tendsto (fun lam : ℝ ↦ ((lam : ℂ) / a - 1 / a ^ 2) * Complex.exp (a * (lam : ℂ)))
      atTop (𝓝 0) := by
  let C : ℝ := 2 / (ε * ‖a‖) + 1 / ‖a‖ ^ 2
  have hexp0 : Tendsto (fun lam : ℝ ↦ C * Real.exp (-(ε / 2) * lam)) atTop (𝓝 0) := by
    have hlin := tendsto_const_nhds.neg_mul_atTop (by linarith : -(ε / 2) < 0) tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul C
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hexp0)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with lam hlam
  rw [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero, ha]
  have h1 : 1 ≤ Real.exp ((ε / 2) * lam) := Real.one_le_exp (by positivity)
  have hlin : ‖(lam : ℂ) / a - 1 / a ^ 2‖ ≤ lam / ‖a‖ + 1 / ‖a‖ ^ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_div, norm_div, norm_one, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hlam]
  have hex : Real.exp ((ε / 2) * lam) * Real.exp (-ε * lam) = Real.exp (-(ε / 2) * lam) := by
    rw [← Real.exp_add]; congr 1; ring
  calc ‖(lam : ℂ) / a - 1 / a ^ 2‖ * Real.exp (-ε * lam)
      ≤ (lam / ‖a‖ + 1 / ‖a‖ ^ 2) * Real.exp (-ε * lam) :=
        mul_le_mul_of_nonneg_right hlin (Real.exp_pos _).le
    _ ≤ (((2 / ε) * Real.exp ((ε / 2) * lam)) / ‖a‖ +
          (1 / ‖a‖ ^ 2) * Real.exp ((ε / 2) * lam)) * Real.exp (-ε * lam) := by
        gcongr
        · exact mul_exp_half_le_exp hε
        · exact le_mul_of_one_le_right (by positivity) h1
    _ = C * Real.exp (-(ε / 2) * lam) := by
        dsimp only [C]; linear_combination (2 / (ε * ‖a‖) + 1 / ‖a‖ ^ 2) * hex

/-- Exact evaluation of `lambdaPoleRegKernel` for `0 < ε`:
$\int_0^{+\infty} \lambda\,e^{-i\lambda(\eta - i\varepsilon)}\,d\lambda =
-(\eta - i\varepsilon)^{-2}$. -/
theorem lambdaPoleRegKernel_eq {ε : ℝ} (hε : 0 < ε) (η : ℝ) :
    lambdaPoleRegKernel ε η = -(((η : ℂ) - Complex.I * (ε : ℂ)) ^ 2)⁻¹ := by
  let a : ℂ := -Complex.I * ((η : ℂ) - Complex.I * (ε : ℂ))
  have ha_re : a.re = -ε := exp_arg_pole_re ε η
  have ha_ne : a ≠ 0 := exp_arg_pole_ne_zero hε η
  let F : ℝ → ℂ := fun lam ↦ ((lam : ℂ) / a - 1 / a ^ 2) * Complex.exp (a * (lam : ℂ))
  have hderiv : ∀ lam ∈ Set.Ici (0 : ℝ),
      HasDerivAt F ((lam : ℂ) * Complex.exp (a * (lam : ℂ))) lam := fun lam _ ↦ by
    have h1 : HasDerivAt (fun z : ℂ ↦ z / a - 1 / a ^ 2) (1 / a) (lam : ℂ) := by
      simpa using ((hasDerivAt_id (lam : ℂ)).div_const a).sub_const (1 / a ^ 2)
    have h2 : HasDerivAt (fun z : ℂ ↦ Complex.exp (a * z))
        (Complex.exp (a * (lam : ℂ)) * a) (lam : ℂ) := by
      simpa using ((hasDerivAt_id (lam : ℂ)).const_mul a).cexp
    convert (h1.mul h2).comp_ofReal using 1; field_simp [ha_ne]; ring
  have hint := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (integrableOn_mul_exp_pole_Ioi hε a ha_re) (tendsto_antideriv_mul_exp_atTop hε a ha_re)
  have heq : (fun lam : ℝ ↦
      (lam : ℂ) * Complex.exp (-Complex.I * (lam : ℂ) * ((η : ℂ) - Complex.I * (ε : ℂ)))) =
      fun lam : ℝ ↦ (lam : ℂ) * Complex.exp (a * (lam : ℂ)) :=
    funext fun lam ↦ congrArg ((lam : ℂ) * Complex.exp ·) (by dsimp only [a]; ring)
  rw [lambdaPoleRegKernel_def, heq, hint, zero_sub]
  dsimp only [F]
  rw [Complex.ofReal_zero, zero_div, zero_sub, mul_zero, Complex.exp_zero, mul_one, neg_neg]
  have ha_sq : a ^ 2 = -((η : ℂ) - Complex.I * (ε : ℂ)) ^ 2 := by
    dsimp only [a]; rw [mul_pow, neg_sq, Complex.I_sq]; ring
  rw [ha_sq, one_div, inv_neg]

/-- Derivative representation of `lambdaPoleRegKernel` for `0 < ε`. -/
theorem lambdaPoleRegKernel_eq_deriv {ε : ℝ} (hε : 0 < ε) (η : ℝ) :
    lambdaPoleRegKernel ε η =
      deriv (fun t : ℝ ↦ ((t : ℂ) - Complex.I * (ε : ℂ))⁻¹) η := by
  have hd : HasDerivAt (fun t : ℝ ↦ ((t : ℂ) - Complex.I * (ε : ℂ))⁻¹)
      (-(((η : ℂ) - Complex.I * (ε : ℂ)) ^ 2)⁻¹) η := by
    have hin := (hasDerivAt_id (η : ℂ)).sub_const (Complex.I * (ε : ℂ))
    simpa [div_eq_mul_inv] using (hin.inv (sub_I_mul_ne_zero' η hε)).comp_ofReal
  rw [lambdaPoleRegKernel_eq hε η, hd.deriv]

/-- Continuity of `η ↦ lambdaPoleRegKernel ε η` for `0 < ε`. -/
theorem continuous_lambdaPoleRegKernel {ε : ℝ} (hε : 0 < ε) :
    Continuous (lambdaPoleRegKernel ε) := by
  rw [show lambdaPoleRegKernel ε = fun η : ℝ ↦ -(((η : ℂ) - Complex.I * (ε : ℂ)) ^ 2)⁻¹ from
    funext (lambdaPoleRegKernel_eq hε)]
  exact Continuous.neg (Continuous.inv₀ ((Complex.continuous_ofReal.sub continuous_const).pow 2)
    fun η ↦ pow_ne_zero 2 (sub_I_mul_ne_zero' η hε))

/-- Uniform bound `‖lambdaPoleRegKernel ε η‖ ≤ (ε ^ 2)⁻¹` for `0 < ε`. -/
theorem norm_lambdaPoleRegKernel_le {ε : ℝ} (hε : 0 < ε) (η : ℝ) :
    ‖lambdaPoleRegKernel ε η‖ ≤ (ε ^ 2)⁻¹ := by
  rw [lambdaPoleRegKernel_eq hε η, norm_neg, norm_inv, norm_pow]
  exact inv_anti₀ (sq_pos_of_pos hε) (pow_le_pow_left₀ hε.le (norm_sub_I_mul_ge' η hε) 2)

end PoleRegularization

section GlobalSokhotskiPlemelj

private lemma measurableSet_gt_abs_sub' (lam r : ℝ) :
    MeasurableSet {τ : ℝ | r < |lam - τ|} :=
  (isOpen_lt continuous_const (continuous_abs.comp (continuous_const.sub continuous_id)))
    |>.measurableSet

private lemma compl_Icc_eq_gt_abs_sub (lam : ℝ) :
    (Set.Icc (lam - 1) (lam + 1))ᶜ = {τ : ℝ | 1 < |lam - τ|} := by
  ext τ
  have hiff : τ ∈ Set.Icc (lam - 1) (lam + 1) ↔ |lam - τ| ≤ 1 := by
    rw [Set.mem_Icc, abs_sub_le_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  change ¬(τ ∈ Set.Icc (lam - 1) (lam + 1)) ↔ 1 < |lam - τ|
  rw [hiff, not_le]

private lemma integrableOn_mul_of_bound {f g : ℝ → ℂ} {s : Set ℝ} (hs : MeasurableSet s)
    {M : ℝ} (hf : Integrable f volume) (hg : AEStronglyMeasurable g (volume.restrict s))
    (hbd : ∀ x ∈ s, ‖g x‖ ≤ M) :
    IntegrableOn (fun x : ℝ ↦ f x * g x) s volume := by
  refine Integrable.mul_bdd (c := M) hf.integrableOn hg ?_
  filter_upwards [ae_restrict_mem hs] with x hx
  exact hbd x hx

private lemma measurable_inv_sub (c : ℂ) : Measurable fun τ : ℝ ↦ ((τ : ℂ) - c)⁻¹ :=
  (Complex.continuous_ofReal.sub continuous_const).measurable.inv

private lemma integrableOn_lip_omega (C : ℝ) :
    IntegrableOn (fun t : ℝ ↦ (C * t) / t) (Set.Ioo 0 1) volume :=
  (integrableOn_const (C := C) (hs := measure_Ioo_lt_top.ne)).congr_fun
    (fun _ ht ↦ (mul_div_cancel_right₀ C ht.1.ne').symm) measurableSet_Ioo

/-- Global-$\mathbb{R}$ existence and splitting identity for the symmetric Cauchy principal value
of $\tau \mapsto a(\tau) / (\tau - \lambda)$ when $a \in L^1(\mathbb{R}; \mathbb{C})$ is
locally Lipschitz at $\lambda$. -/
theorem hasCauchyPV_div_sub_global {a : ℝ → ℂ} (lam : ℝ) (ha_int : Integrable a volume)
    (ha_lip : ∃ C ≥ 0, ∀ t ∈ Set.Icc (-1 : ℝ) 1, ‖a (lam + t) - a lam‖ ≤ C * |t|) :
    HasCauchyPV (fun τ : ℝ ↦ a τ / ((τ : ℂ) - lam)) lam
      ((∫ τ in (lam - 1)..(lam + 1), (a τ - a lam) / ((τ : ℂ) - lam)) +
        ∫ τ in {τ : ℝ | 1 < |lam - τ|}, a τ / ((τ : ℂ) - lam)) := by
  obtain ⟨C, _, hC⟩ := ha_lip
  let I : Set ℝ := Set.Icc (lam - 1) (lam + 1)
  let Far : Set ℝ := {τ : ℝ | 1 < |lam - τ|}
  let g : ℝ → ℂ := fun τ ↦ a τ / ((τ : ℂ) - lam)
  have ha_meas : AEStronglyMeasurable a (volume.restrict I) :=
    ha_int.aestronglyMeasurable.mono_measure Measure.restrict_le_self
  have h_loc := MeasureTheory.hasCauchyPV_div_sub_of_modulus (a := a) (ω := fun t ↦ C * t)
    zero_lt_one ha_meas (fun t ht ↦ by simpa [abs_nonneg t] using hC t ht)
    (integrableOn_lip_omega C)
  have h_far_int : Integrable (Far.indicator g) volume := by
    have hmul := integrableOn_mul_of_bound (measurableSet_gt_abs_sub' lam 1) (M := 1) ha_int
      (measurable_inv_sub lam).aestronglyMeasurable.restrict fun τ (hτ : 1 < |lam - τ|) ↦ by
      rw [norm_inv, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
      exact inv_le_one_of_one_le₀ hτ.le
    exact (hmul.congr_fun (fun _ _ ↦ (div_eq_mul_inv _ _).symm)
      (measurableSet_gt_abs_sub' lam 1)).integrable_indicator (measurableSet_gt_abs_sub' lam 1)
  have h_far := HasCauchyPV.of_integrable h_far_int lam
  rw [integral_indicator (measurableSet_gt_abs_sub' lam 1)] at h_far
  have h_loc_int : ∀ᶠ η in 𝓝[>] (0 : ℝ), IntegrableOn (I.indicator g) {τ : ℝ | η < |lam - τ|} := by
    filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
    have hker : Measurable (I.indicator fun τ : ℝ ↦ ((τ : ℂ) - lam)⁻¹) :=
      (measurable_inv_sub lam).indicator measurableSet_Icc
    have hmul := integrableOn_mul_of_bound (measurableSet_gt_abs_sub' lam η) (M := η⁻¹) ha_int
      hker.aestronglyMeasurable.restrict fun τ (hτ : η < |lam - τ|) ↦ by
      by_cases hτI : τ ∈ I
      · rw [Set.indicator_of_mem hτI, norm_inv, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs, abs_sub_comm]
        exact inv_anti₀ hη hτ.le
      · rw [Set.indicator_of_notMem hτI, norm_zero]; positivity
    exact hmul.congr_fun (fun τ _ ↦ by
      by_cases hτI : τ ∈ I <;> simp [I, g, hτI, div_eq_mul_inv]) (measurableSet_gt_abs_sub' lam η)
  refine (h_loc.add h_far h_loc_int
    (Eventually.of_forall fun _ ↦ h_far_int.integrableOn)).congr_ae
    (Eventually.of_forall fun τ ↦ ?_)
  have hcompl : Far = Iᶜ := (compl_Icc_eq_gt_abs_sub lam).symm
  by_cases hτ : τ ∈ I
  · have hτF : τ ∉ Far := by rw [hcompl]; exact notMem_compl_iff.mpr hτ
    simp [I, Far, g, hτ, hτF]
  · have hτF : τ ∈ Far := by rw [hcompl]; exact hτ
    simp [I, Far, g, hτ, hτF]

/-- Global-$\mathbb{R}$ Sokhotski--Plemelj limiting absorption formula for
$a \in L^1(\mathbb{R}; \mathbb{C})$ locally Lipschitz at $\lambda$. -/
theorem tendsto_integral_div_sub_I_mul_global {a : ℝ → ℂ} (lam : ℝ)
    (ha_int : Integrable a volume)
    (ha_lip : ∃ C ≥ 0, ∀ t ∈ Set.Icc (-1 : ℝ) 1, ‖a (lam + t) - a lam‖ ≤ C * |t|)
    {s : ℝ} (hs : s = 1 ∨ s = -1) :
    Tendsto
      (fun ε : ℝ ↦ ∫ τ : ℝ, a τ / ((τ : ℂ) - lam - (s : ℂ) * (ε : ℂ) * Complex.I))
      (𝓝[>] 0)
      (𝓝 (MeasureTheory.cauchyPV (fun τ : ℝ ↦ a τ / ((τ : ℂ) - lam)) lam +
        (s : ℂ) * (Real.pi : ℂ) * Complex.I * a lam)) := by
  obtain ⟨C, _, hC⟩ := ha_lip
  let I : Set ℝ := Set.Icc (lam - 1) (lam + 1)
  let Far : Set ℝ := {τ : ℝ | 1 < |lam - τ|}
  have ha_meas : AEStronglyMeasurable a (volume.restrict I) :=
    ha_int.aestronglyMeasurable.mono_measure Measure.restrict_le_self
  have h_loc := MeasureTheory.tendsto_integral_div_sub_I_mul (a := a) (ω := fun t ↦ C * t)
    zero_lt_one hs ha_meas (fun t ht ↦ by simpa [abs_nonneg t] using hC t ht)
    (integrableOn_lip_omega C)
  have h_loc_pv := MeasureTheory.cauchyPV_div_sub_of_modulus_eq (a := a) (ω := fun t ↦ C * t)
    zero_lt_one ha_meas (fun t ht ↦ by simpa [abs_nonneg t] using hC t ht)
    (integrableOn_lip_omega C)
  have h_global_pv := (hasCauchyPV_div_sub_global lam ha_int ⟨C, ‹_›, hC⟩).cauchyPV_eq
  have h_norm_ge : ∀ {τ ε : ℝ}, 0 < ε →
      ε ≤ ‖(τ : ℂ) - lam - (s : ℂ) * (ε : ℂ) * Complex.I‖ := fun {τ ε} hε ↦ by
    have him : |((τ : ℂ) - lam - (s : ℂ) * (ε : ℂ) * Complex.I).im| = ε := by
      rcases hs with rfl | rfl <;> simp [abs_of_pos hε]
    calc ε = |((τ : ℂ) - lam - (s : ℂ) * (ε : ℂ) * Complex.I).im| := him.symm
      _ ≤ ‖(τ : ℂ) - lam - (s : ℂ) * (ε : ℂ) * Complex.I‖ := Complex.abs_im_le_norm _
  have h_far : Tendsto
        (fun ε : ℝ ↦ ∫ τ in Far, a τ / ((τ : ℂ) - lam - (s : ℂ) * (ε : ℂ) * Complex.I))
        (𝓝[>] 0) (𝓝 (∫ τ in Far, a τ / ((τ : ℂ) - lam))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun τ ↦ ‖a τ‖) ?_ ?_
      ha_int.norm.integrableOn ?_
    · filter_upwards [self_mem_nhdsWithin] with ε _
      exact ((ha_int.aestronglyMeasurable.mul
        (measurable_inv_sub
          (lam + (s : ℂ) * (ε : ℂ) * Complex.I)).aestronglyMeasurable).mono_measure
        Measure.restrict_le_self).congr (Eventually.of_forall fun τ ↦ by
          dsimp only
          change a τ * _ = _
          rw [div_eq_mul_inv, sub_sub])
    · filter_upwards [self_mem_nhdsWithin] with ε _
      filter_upwards [ae_restrict_mem (measurableSet_gt_abs_sub' lam 1)] with τ (hτ : 1 < |lam - τ|)
      have hre : 1 ≤ ‖(τ : ℂ) - lam - (s : ℂ) * (ε : ℂ) * Complex.I‖ := by
        have hre_ge : |((τ : ℂ) - lam - (s : ℂ) * (ε : ℂ) * Complex.I).re| = |lam - τ| := by
          simp [abs_sub_comm]
        calc (1 : ℝ) ≤ |lam - τ| := hτ.le
          _ = |((τ : ℂ) - lam - (s : ℂ) * (ε : ℂ) * Complex.I).re| := hre_ge.symm
          _ ≤ ‖(τ : ℂ) - lam - (s : ℂ) * (ε : ℂ) * Complex.I‖ := Complex.abs_re_le_norm _
      rw [norm_div]; exact div_le_self (norm_nonneg _) hre
    · filter_upwards [ae_restrict_mem (measurableSet_gt_abs_sub' lam 1)] with τ (hτ : 1 < |lam - τ|)
      have hne : (τ : ℂ) - lam ≠ 0 := fun h ↦ by
        have hre := congrArg Complex.re h
        simp only [Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at hre
        rw [abs_sub_comm, hre, abs_zero] at hτ; linarith
      have hc : ContinuousAt
          (fun ε : ℝ ↦ a τ / ((τ : ℂ) - lam - (s : ℂ) * (ε : ℂ) * Complex.I)) 0 := by
        have hden : (τ : ℂ) - lam - (s : ℂ) * ((0 : ℝ) : ℂ) * Complex.I ≠ 0 := by simpa using hne
        fun_prop (disch := exact hden)
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have h_split :
      (fun ε : ℝ ↦ ∫ τ : ℝ, a τ / ((τ : ℂ) - lam - (s : ℂ) * (ε : ℂ) * Complex.I)) =ᶠ[𝓝[>] 0]
        fun ε : ℝ ↦ (∫ τ in (lam - 1)..(lam + 1),
            a τ / ((τ : ℂ) - lam - (s : ℂ) * (ε : ℂ) * Complex.I)) +
            ∫ τ in Far, a τ / ((τ : ℂ) - lam - (s : ℂ) * (ε : ℂ) * Complex.I) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hint_ε : Integrable (fun τ : ℝ ↦ a τ / ((τ : ℂ) - lam - (s : ℂ) * (ε : ℂ) * Complex.I))
        volume := by
      rw [← integrableOn_univ]
      have hmul := integrableOn_mul_of_bound MeasurableSet.univ (M := ε⁻¹) ha_int
        (measurable_inv_sub (lam + (s : ℂ) * (ε : ℂ) * Complex.I)).aestronglyMeasurable
        fun τ _ ↦ by rw [norm_inv, ← sub_sub]; exact inv_anti₀ hε (h_norm_ge hε)
      exact hmul.congr_fun (fun τ _ ↦ by
        dsimp only
        rw [div_eq_mul_inv, sub_sub]) MeasurableSet.univ
    have hsplit := integral_add_compl (measurableSet_Icc : MeasurableSet I) hint_ε
    rw [compl_Icc_eq_gt_abs_sub lam, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith)] at hsplit
    exact hsplit.symm
  have hlim_eq :
      cauchyPV (I.indicator fun τ : ℝ ↦ a τ / ((τ : ℂ) - lam)) lam +
        (s : ℂ) * (Real.pi : ℂ) * Complex.I * a lam +
        ∫ τ in Far, a τ / ((τ : ℂ) - lam) =
      cauchyPV (fun τ : ℝ ↦ a τ / ((τ : ℂ) - lam)) lam +
        (s : ℂ) * (Real.pi : ℂ) * Complex.I * a lam := by
    rw [h_global_pv, ← h_loc_pv]; ring
  have hsum := hlim_eq ▸ (h_loc.add h_far)
  exact hsum.congr' (h_split.mono fun _ h ↦ h.symm)

end GlobalSokhotskiPlemelj

section HadamardFinitePart

/-- Symmetric excised-neighborhood truncation of the Hadamard finite-part functional
$\mathrm{Pf}(1/\eta^2)$:
$\int_{|\eta| > \delta} \frac{\psi(\eta)}{\eta^2}\,d\eta - \frac{2\psi(0)}{\delta}$. -/
noncomputable def hadamardFpInvSqTrunc (ψ : ℝ → ℂ) (δ : ℝ) : ℂ :=
  (∫ η in {η : ℝ | δ < |η|}, ψ η / ((η : ℂ) ^ 2)) - (2 : ℂ) * ψ 0 / (δ : ℂ)

/-- Definitional unfolding of `Papers.«arxiv-2506.18911».hadamardFpInvSqTrunc`. -/
lemma hadamardFpInvSqTrunc_def (ψ : ℝ → ℂ) (δ : ℝ) :
    hadamardFpInvSqTrunc ψ δ =
      (∫ η in {η : ℝ | δ < |η|}, ψ η / ((η : ℂ) ^ 2)) - (2 : ℂ) * ψ 0 / (δ : ℂ) := (rfl)

/-- Predicate `HasHadamardFpInvSq ψ L` asserting that $\mathrm{Pf}(1/\eta^2)[\psi] = L$. -/
def HasHadamardFpInvSq (ψ : ℝ → ℂ) (L : ℂ) : Prop :=
  Tendsto (hadamardFpInvSqTrunc ψ) (𝓝[>] 0) (𝓝 L)

/-- Definitional unfolding of `Papers.«arxiv-2506.18911».HasHadamardFpInvSq`. -/
lemma hasHadamardFpInvSq_def (ψ : ℝ → ℂ) (L : ℂ) :
    HasHadamardFpInvSq ψ L ↔ Tendsto (hadamardFpInvSqTrunc ψ) (𝓝[>] 0) (𝓝 L) := Iff.rfl

/-- Characterization of `HasHadamardFpInvSq ψ L`. -/
theorem hasHadamardFpInvSq_iff (ψ : ℝ → ℂ) (L : ℂ) :
    HasHadamardFpInvSq ψ L ↔ Tendsto (hadamardFpInvSqTrunc ψ) (𝓝[>] 0) (𝓝 L) := Iff.rfl

/-- Hadamard finite-part functional $\mathrm{Pf}(1/\eta^2)[\psi]$. -/
noncomputable def hadamardFpInvSq (ψ : ℝ → ℂ) : ℂ :=
  limUnder (𝓝[>] 0) (hadamardFpInvSqTrunc ψ)

/-- Definitional unfolding of `Papers.«arxiv-2506.18911».hadamardFpInvSq`. -/
lemma hadamardFpInvSq_def (ψ : ℝ → ℂ) :
    hadamardFpInvSq ψ = limUnder (𝓝[>] 0) (hadamardFpInvSqTrunc ψ) := (rfl)

/-- If `HasHadamardFpInvSq ψ L`, then `hadamardFpInvSq ψ = L`. -/
theorem HasHadamardFpInvSq.hadamardFpInvSq_eq {ψ : ℝ → ℂ} {L : ℂ}
    (h : HasHadamardFpInvSq ψ L) : hadamardFpInvSq ψ = L := h.limUnder_eq

/-- Uniqueness of the Hadamard finite part limit. -/
theorem HasHadamardFpInvSq.unique {ψ : ℝ → ℂ} {L₁ L₂ : ℂ}
    (h₁ : HasHadamardFpInvSq ψ L₁) (h₂ : HasHadamardFpInvSq ψ L₂) : L₁ = L₂ :=
  tendsto_nhds_unique h₁ h₂

/-- The Hadamard finite part of the zero function is `0`. -/
theorem HasHadamardFpInvSq.const_zero : HasHadamardFpInvSq (fun _ : ℝ ↦ (0 : ℂ)) 0 := by
  rw [hasHadamardFpInvSq_def]
  exact tendsto_const_nhds.congr fun δ ↦ by simp [hadamardFpInvSqTrunc_def]

@[simp]
theorem hadamardFpInvSq_const_zero : hadamardFpInvSq (fun _ : ℝ ↦ (0 : ℂ)) = 0 :=
  HasHadamardFpInvSq.const_zero.hadamardFpInvSq_eq

/-- Additivity of `HasHadamardFpInvSq` under eventual integrability on `{η | δ < |η|}`. -/
theorem HasHadamardFpInvSq.add {ψ₁ ψ₂ : ℝ → ℂ} {L₁ L₂ : ℂ}
    (h₁ : HasHadamardFpInvSq ψ₁ L₁) (h₂ : HasHadamardFpInvSq ψ₂ L₂)
    (h₁_int : ∀ᶠ δ in 𝓝[>] 0, IntegrableOn (fun η : ℝ ↦ ψ₁ η / ((η : ℂ) ^ 2)) {η : ℝ | δ < |η|})
    (h₂_int : ∀ᶠ δ in 𝓝[>] 0, IntegrableOn (fun η : ℝ ↦ ψ₂ η / ((η : ℂ) ^ 2)) {η : ℝ | δ < |η|}) :
    HasHadamardFpInvSq (fun η ↦ ψ₁ η + ψ₂ η) (L₁ + L₂) := by
  rw [hasHadamardFpInvSq_def] at h₁ h₂ ⊢
  refine (h₁.add h₂).congr' ?_
  filter_upwards [h₁_int, h₂_int] with δ hi₁ hi₂
  simp only [hadamardFpInvSqTrunc_def, add_div]; rw [integral_add hi₁ hi₂]; ring

/-- Complex scalar homogeneity of `HasHadamardFpInvSq`. -/
theorem HasHadamardFpInvSq.const_mul {ψ : ℝ → ℂ} {L : ℂ} (c : ℂ) (h : HasHadamardFpInvSq ψ L) :
    HasHadamardFpInvSq (fun η ↦ c * ψ η) (c * L) := by
  rw [hasHadamardFpInvSq_def] at h ⊢
  refine (h.const_mul c).congr fun δ ↦ ?_
  simp only [hadamardFpInvSqTrunc_def, mul_div_assoc, integral_const_mul]; ring

/-- Congruence of `HasHadamardFpInvSq` under matching value at `0` and a.e. equality. -/
theorem HasHadamardFpInvSq.congr_ae {ψ₁ ψ₂ : ℝ → ℂ} {L : ℂ}
    (h : HasHadamardFpInvSq ψ₁ L) (h0 : ψ₁ 0 = ψ₂ 0) (hae : ψ₁ =ᵐ[volume] ψ₂) :
    HasHadamardFpInvSq ψ₂ L := by
  rw [hasHadamardFpInvSq_def] at h ⊢
  refine h.congr fun δ ↦ ?_
  simp only [hadamardFpInvSqTrunc_def, h0]
  congr 1; exact integral_congr_ae (ae_restrict_of_ae (hae.mono fun η hη ↦ by dsimp only; rw [hη]))

/-- Congruence of `HasHadamardFpInvSq` for functions agreeing at `0` and away from `0`. -/
theorem HasHadamardFpInvSq.congr_of_eq {ψ₁ ψ₂ : ℝ → ℂ} {L : ℂ}
    (h : HasHadamardFpInvSq ψ₁ L) (h0 : ψ₁ 0 = ψ₂ 0) (hne : ∀ η : ℝ, η ≠ 0 → ψ₁ η = ψ₂ η) :
    HasHadamardFpInvSq ψ₂ L :=
  h.congr_ae h0 (by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with η hη
    exact hne η (by simpa using hη))

private lemma measurable_inv_sq : Measurable fun η : ℝ ↦ ((η : ℂ) ^ 2)⁻¹ :=
  (Complex.continuous_ofReal.pow 2).measurable.inv

private lemma integrableOn_div_sq_of_bound {ψ : ℝ → ℂ} {s : Set ℝ} (hs : MeasurableSet s)
    {M : ℝ} (hψ_int : Integrable ψ volume) (hbd : ∀ η ∈ s, ‖((η : ℂ) ^ 2)⁻¹‖ ≤ M) :
    IntegrableOn (fun η : ℝ ↦ ψ η / ((η : ℂ) ^ 2)) s volume :=
  (integrableOn_mul_of_bound hs hψ_int measurable_inv_sq.aestronglyMeasurable.restrict hbd)
    |>.congr_fun (fun _ _ ↦ (div_eq_mul_inv _ _).symm) hs

private lemma exists_symm_diff_bound_of_contDiff {ψ : ℝ → ℂ} (hψ : ContDiff ℝ 2 ψ) :
    ∃ M ≥ 0, ∀ η ∈ Set.Icc (0 : ℝ) 1, ‖ψ η + ψ (-η) - 2 * ψ 0‖ ≤ M * η ^ 2 := by
  have h1 : ContDiff ℝ 1 (deriv ψ) := (contDiff_succ_iff_deriv.mp hψ).2.2
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((h1.continuous_deriv le_rfl).continuousOn (s := Set.Icc (-1 : ℝ) 1))
  let M : ℝ := max M₀ 0
  let g : ℝ → ℂ := fun t ↦ ψ t + ψ (-t) - 2 * ψ 0
  have hψ_diff : Differentiable ℝ ψ := hψ.differentiable (by simp)
  have hψ'_diff : Differentiable ℝ (deriv ψ) := h1.differentiable one_ne_zero
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (deriv ψ t - deriv ψ (-t)) t := fun t ↦ by
    have h_neg : HasDerivAt (fun s : ℝ ↦ ψ (-s)) (-deriv ψ (-t)) t :=
      ((hψ_diff (-t)).hasDerivAt.scomp t (hasDerivAt_neg t)).congr_deriv (neg_one_smul ℝ _)
    simpa [g, sub_eq_add_neg] using ((hψ_diff t).hasDerivAt.add h_neg).sub_const (2 * ψ 0)
  have hg'_deriv : ∀ t : ℝ, HasDerivAt (deriv g) (deriv (deriv ψ) t + deriv (deriv ψ) (-t)) t :=
    fun t ↦ by
      have h_neg : HasDerivAt (fun s : ℝ ↦ deriv ψ (-s)) (-deriv (deriv ψ) (-t)) t :=
        ((hψ'_diff (-t)).hasDerivAt.scomp t (hasDerivAt_neg t)).congr_deriv (neg_one_smul ℝ _)
      have hdiff := (hψ'_diff t).hasDerivAt.sub h_neg
      have heq : deriv g = fun s : ℝ ↦ deriv ψ s - deriv ψ (-s) := funext fun s ↦ (hg_deriv s).deriv
      rw [heq]; convert hdiff using 1; ring
  have hg'_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖deriv g t‖ ≤ (2 * M) * t := fun t ht ↦ by
    have hs_bd : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖deriv (deriv g) s‖ ≤ 2 * M := fun s hs ↦ by
      rw [(hg'_deriv s).deriv]
      have h1_le : ‖deriv (deriv ψ) s‖ ≤ M :=
        (hM₀ s ⟨by linarith [hs.1], hs.2⟩).trans (le_max_left _ _)
      have h2_le : ‖deriv (deriv ψ) (-s)‖ ≤ M :=
        (hM₀ (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).trans (le_max_left _ _)
      calc ‖deriv (deriv ψ) s + deriv (deriv ψ) (-s)‖
          ≤ ‖deriv (deriv ψ) s‖ + ‖deriv (deriv ψ) (-s)‖ := norm_add_le _ _
        _ ≤ M + M := add_le_add h1_le h2_le
        _ = 2 * M := by ring
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.Icc (0 : ℝ) 1) (C := 2 * M)
      (x := 0) (y := t) (fun s _ ↦ (hg'_deriv s).differentiableAt)
      hs_bd (convex_Icc (0 : ℝ) 1) ⟨le_rfl, zero_le_one⟩ ht
    rw [show deriv g 0 = 0 by rw [(hg_deriv 0).deriv]; simp, sub_zero, sub_zero,
      Real.norm_of_nonneg ht.1] at hmvt
    exact hmvt
  refine ⟨2 * M, by positivity, fun η hη ↦ ?_⟩
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.Icc (0 : ℝ) η) (C := (2 * M) * η)
    (x := 0) (y := η) (fun t _ ↦ (hg_deriv t).differentiableAt)
    (fun t ht ↦ (hg'_bound t ⟨ht.1, ht.2.trans hη.2⟩).trans
      (mul_le_mul_of_nonneg_left ht.2 (by positivity)))
    (convex_Icc (0 : ℝ) η) ⟨le_rfl, hη.1⟩ ⟨hη.1, le_rfl⟩
  rw [show g 0 = 0 by dsimp only [g]; rw [neg_zero]; ring, sub_zero, sub_zero,
    Real.norm_of_nonneg hη.1] at hmvt
  exact hmvt.trans_eq (by ring)

private lemma integrableOn_inv_sq_Ioi {δ : ℝ} (hδ : 0 < δ) :
    IntegrableOn (fun η : ℝ ↦ ((η : ℂ) ^ 2)⁻¹) (Set.Ioi δ) volume := by
  have hreal := integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) hδ
  refine IntegrableOn.congr_fun (Complex.ofRealCLM.integrable_comp hreal) (fun η hη ↦ ?_)
    measurableSet_Ioi
  simp only [Complex.ofRealCLM_apply]
  rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hδ.trans hη).le,
    Real.rpow_natCast, Complex.ofReal_inv, Complex.ofReal_pow]

private lemma integral_inv_sq_Ioi {δ : ℝ} (hδ : 0 < δ) :
    ∫ η in Set.Ioi δ, ((η : ℂ) ^ 2)⁻¹ = (δ : ℂ)⁻¹ := by
  have hreal : ∫ η in Set.Ioi δ, η ^ (-2 : ℝ) = δ⁻¹ := by
    rw [integral_Ioi_rpow_of_lt (by norm_num) hδ]; norm_num [Real.rpow_neg_one]
  have hcongr : ∫ η in Set.Ioi δ, ((η : ℂ) ^ 2)⁻¹ =
      ∫ η in Set.Ioi δ, ((η ^ (-2 : ℝ) : ℝ) : ℂ) :=
    setIntegral_congr_fun measurableSet_Ioi fun η hη ↦ by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hδ.trans hη).le,
        Real.rpow_natCast, Complex.ofReal_inv, Complex.ofReal_pow]
  rw [hcongr, integral_complex_ofReal, hreal, Complex.ofReal_inv]

/-- Integrability of `(ψ η + ψ (-η) - 2 ψ 0) / η^2` on `(0, ∞)` for `C^2` integrable `ψ`. -/
theorem integrableOn_Ioi_symm_diff_div_sq {ψ : ℝ → ℂ}
    (hψ_smooth : ContDiff ℝ 2 ψ) (hψ_int : Integrable ψ volume) :
    IntegrableOn (fun η : ℝ ↦ (ψ η + ψ (-η) - 2 * ψ 0) / ((η : ℂ) ^ 2))
      (Set.Ioi 0) volume := by
  let F : ℝ → ℂ := fun η ↦ (ψ η + ψ (-η) - 2 * ψ 0) / ((η : ℂ) ^ 2)
  have hF_meas : AEStronglyMeasurable F (volume.restrict (Set.Ioi 0)) := by
    have hnum : Continuous fun η : ℝ ↦ ψ η + ψ (-η) - 2 * ψ 0 :=
      (hψ_smooth.continuous.add (hψ_smooth.continuous.comp continuous_neg)).sub continuous_const
    exact (hnum.aestronglyMeasurable.mul measurable_inv_sq.aestronglyMeasurable).mono_measure
      Measure.restrict_le_self |>.congr (Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)
  have h_near : IntegrableOn F (Set.Ioc 0 1) volume := by
    obtain ⟨M, _, hbd⟩ := exists_symm_diff_bound_of_contDiff hψ_smooth
    have hfin : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) := ⟨by simp⟩
    refine Integrable.of_bound (hF_meas.mono_set Set.Ioc_subset_Ioi_self) M ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with η hη
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη.1]
    exact (div_le_iff₀ (sq_pos_of_pos hη.1)).mpr (hbd η ⟨hη.1.le, hη.2⟩)
  have h_far : IntegrableOn F (Set.Ioi 1) volume := by
    have hbd : ∀ η ∈ Set.Ioi (1 : ℝ), ‖((η : ℂ) ^ 2)⁻¹‖ ≤ 1 := fun η (hη : 1 < η) ↦ by
      rw [norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ hη.le)
    have h1 := integrableOn_div_sq_of_bound measurableSet_Ioi hψ_int hbd
    have h2 := integrableOn_div_sq_of_bound measurableSet_Ioi hψ_int.comp_neg hbd
    have h3 : IntegrableOn (fun η : ℝ ↦ (2 * ψ 0) / ((η : ℂ) ^ 2)) (Set.Ioi 1) volume :=
      IntegrableOn.congr_fun (Integrable.const_mul (integrableOn_inv_sq_Ioi zero_lt_one) (2 * ψ 0))
        (fun _ _ ↦ (div_eq_mul_inv _ _).symm) measurableSet_Ioi
    exact ((h1.add h2).sub h3).congr_fun (fun η _ ↦ by
      simp only [F, Pi.sub_apply, Pi.add_apply]; ring) measurableSet_Ioi
  rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
  exact h_near.union h_far

private lemma setOf_gt_abs_eq_union (δ : ℝ) :
    {η : ℝ | δ < |η|} = Set.Iio (-δ) ∪ Set.Ioi δ := by
  ext η; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iio, Set.mem_Ioi, lt_abs]
  exact ⟨fun h ↦ h.symm.imp (fun h ↦ by linarith) id, fun h ↦ h.symm.imp id (fun h ↦ by linarith)⟩

private lemma disjoint_Iio_neg_Ioi {δ : ℝ} (hδ : 0 ≤ δ) : Disjoint (Set.Iio (-δ)) (Set.Ioi δ) :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [Set.mem_Iio.mp h1, Set.mem_Ioi.mp h2]

private lemma norm_inv_sq_le_of_Ioi {δ η : ℝ} (hδ : 0 < δ) (hη : δ < η) :
    ‖((η : ℂ) ^ 2)⁻¹‖ ≤ (δ ^ 2)⁻¹ := by
  rw [norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hδ.trans hη)]
  exact inv_anti₀ (sq_pos_of_pos hδ) (pow_le_pow_left₀ hδ.le hη.le 2)

private lemma integrableOn_comp_neg_Iio {f : ℝ → ℂ} {δ : ℝ}
    (hf : IntegrableOn (fun η : ℝ ↦ f (-η)) (Set.Ioi δ) volume) :
    IntegrableOn f (Set.Iio (-δ)) volume := by
  have hpre : Neg.neg ⁻¹' Set.Iio (-δ) = Set.Ioi δ := by
    ext η; simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_Ioi]
    constructor <;> intro h <;> linarith
  exact ((Measure.measurePreserving_neg volume).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding).mp (hpre ▸ hf)

private lemma hadamardFpInvSqTrunc_eq_integral_Ioi {ψ : ℝ → ℂ}
    (hψ_int : Integrable ψ volume) {δ : ℝ} (hδ : 0 < δ) :
    hadamardFpInvSqTrunc ψ δ =
      ∫ η in Set.Ioi δ, (ψ η + ψ (-η) - 2 * ψ 0) / ((η : ℂ) ^ 2) := by
  have hint_pos := integrableOn_div_sq_of_bound measurableSet_Ioi hψ_int
    (fun _ hη ↦ norm_inv_sq_le_of_Ioi hδ hη)
  have hint_neg_Ioi := integrableOn_div_sq_of_bound measurableSet_Ioi hψ_int.comp_neg
    (fun _ hη ↦ norm_inv_sq_le_of_Ioi hδ hη)
  have hint_neg : IntegrableOn (fun η : ℝ ↦ ψ η / ((η : ℂ) ^ 2)) (Set.Iio (-δ)) volume :=
    integrableOn_comp_neg_Iio (hint_neg_Ioi.congr_fun (fun _ _ ↦ by simp) measurableSet_Ioi)
  have hneg_eq : ∫ η in Set.Iio (-δ), ψ η / ((η : ℂ) ^ 2) =
      ∫ η in Set.Ioi δ, ψ (-η) / ((η : ℂ) ^ 2) := by
    rw [Measure.restrict_congr_set Iio_ae_eq_Iic,
      ← integral_comp_neg_Ioi (f := fun η : ℝ ↦ ψ η / ((η : ℂ) ^ 2)) δ]
    simp
  have hint_2 : IntegrableOn (fun η : ℝ ↦ (2 * ψ 0) / ((η : ℂ) ^ 2)) (Set.Ioi δ) volume :=
    IntegrableOn.congr_fun (Integrable.const_mul (integrableOn_inv_sq_Ioi hδ) (2 * ψ 0))
      (fun _ _ ↦ (div_eq_mul_inv _ _).symm) measurableSet_Ioi
  have h2_eq : (2 : ℂ) * ψ 0 / (δ : ℂ) = ∫ η in Set.Ioi δ, (2 * ψ 0) / ((η : ℂ) ^ 2) := by
    simp_rw [div_eq_mul_inv]; rw [integral_const_mul, integral_inv_sq_Ioi hδ]
  have hsub_int :
      (∫ η in Set.Ioi δ,
        (ψ η / ((η : ℂ) ^ 2) + ψ (-η) / ((η : ℂ) ^ 2) - (2 * ψ 0) / ((η : ℂ) ^ 2))) =
      (∫ η in Set.Ioi δ, (ψ η / ((η : ℂ) ^ 2) + ψ (-η) / ((η : ℂ) ^ 2))) -
        ∫ η in Set.Ioi δ, (2 * ψ 0) / ((η : ℂ) ^ 2) :=
    integral_sub (hint_pos.add hint_neg_Ioi) hint_2
  rw [hadamardFpInvSqTrunc_def, setOf_gt_abs_eq_union,
    setIntegral_union (disjoint_Iio_neg_Ioi hδ.le) measurableSet_Ioi hint_neg hint_pos,
    hneg_eq, h2_eq, add_comm, ← integral_add hint_pos hint_neg_Ioi, ← hsub_int]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring

/-- Existence and closed-form `(0, ∞)` integral representation of the Hadamard finite part for
`C^2` integrable functions `ψ : ℝ → ℂ`. -/
theorem hasHadamardFpInvSq_of_contDiff {ψ : ℝ → ℂ}
    (hψ_smooth : ContDiff ℝ 2 ψ) (hψ_int : Integrable ψ volume) :
    HasHadamardFpInvSq ψ
      (∫ η in Set.Ioi (0 : ℝ), (ψ η + ψ (-η) - 2 * ψ 0) / ((η : ℂ) ^ 2)) := by
  let F : ℝ → ℂ := fun η ↦ (ψ η + ψ (-η) - 2 * ψ 0) / ((η : ℂ) ^ 2)
  have hF_int := integrableOn_Ioi_symm_diff_div_sq hψ_smooth hψ_int
  have hrew : Tendsto (fun δ : ℝ ↦ ∫ η in Set.Ioi (0 : ℝ), (Set.Ioi δ).indicator F η)
      (𝓝[>] 0) (𝓝 (∫ η in Set.Ioi (0 : ℝ), F η)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun η ↦ ‖F η‖) ?_ ?_ hF_int.norm ?_
    · filter_upwards [self_mem_nhdsWithin] with δ _
      exact hF_int.aestronglyMeasurable.indicator measurableSet_Ioi
    · refine Eventually.of_forall fun δ ↦ ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with η _
      by_cases hη : η ∈ Set.Ioi δ <;> simp [hη, norm_nonneg]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with η (hη : 0 < η)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hη] with δ hδ
      rw [Set.indicator_of_mem hδ.2]
  rw [hasHadamardFpInvSq_def]
  refine hrew.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
  rw [setIntegral_indicator measurableSet_Ioi, Set.Ioi_inter_Ioi, max_eq_right hδ.le,
    ← hadamardFpInvSqTrunc_eq_integral_Ioi hψ_int hδ]

/-- Closed-form evaluation of `hadamardFpInvSq ψ` on `(0, ∞)` for `C^2` integrable `ψ`. -/
theorem hadamardFpInvSq_eq_integral_Ioi {ψ : ℝ → ℂ}
    (hψ_smooth : ContDiff ℝ 2 ψ) (hψ_int : Integrable ψ volume) :
    hadamardFpInvSq ψ =
      ∫ η in Set.Ioi (0 : ℝ), (ψ η + ψ (-η) - 2 * ψ 0) / ((η : ℂ) ^ 2) :=
  (hasHadamardFpInvSq_of_contDiff hψ_smooth hψ_int).hadamardFpInvSq_eq

private lemma integral_Ioi_div_sq_eq {ψ : ℝ → ℂ}
    (hψ_smooth : ContDiff ℝ 2 ψ) (hψ_int : Integrable ψ volume)
    (hψ'_int : Integrable (deriv ψ) volume) (hψ_top : Tendsto ψ atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    IntegrableOn (fun η : ℝ ↦ ψ η / ((η : ℂ) ^ 2)) (Set.Ioi δ) volume ∧
      IntegrableOn (fun η : ℝ ↦ deriv ψ η / (η : ℂ)) (Set.Ioi δ) volume ∧
      ∫ η in Set.Ioi δ, ψ η / ((η : ℂ) ^ 2) =
        ψ δ / (δ : ℂ) + ∫ η in Set.Ioi δ, deriv ψ η / (η : ℂ) := by
  have hψ_diff : Differentiable ℝ ψ := hψ_smooth.differentiable (by simp)
  have hbd_lin : ∀ η ∈ Set.Ioi δ, ‖((η : ℂ) - 0)⁻¹‖ ≤ δ⁻¹ := fun η hη ↦ by
    rw [sub_zero, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hδ.trans hη)]
    exact inv_anti₀ hδ hη.le
  have h_uv' := integrableOn_mul_of_bound measurableSet_Ioi hψ_int
    measurable_inv_sq.aestronglyMeasurable.restrict (fun _ hη ↦ norm_inv_sq_le_of_Ioi hδ hη)
  have h_div : IntegrableOn (fun η : ℝ ↦ deriv ψ η / (η : ℂ)) (Set.Ioi δ) volume :=
    (integrableOn_mul_of_bound measurableSet_Ioi hψ'_int
      (measurable_inv_sub 0).aestronglyMeasurable.restrict hbd_lin).congr_fun
        (fun _ _ ↦ by simp [div_eq_mul_inv]) measurableSet_Ioi
  have h_u'v : IntegrableOn (fun η : ℝ ↦ deriv ψ η * (-((η : ℂ)⁻¹))) (Set.Ioi δ) volume :=
    h_div.neg.congr_fun (fun _ _ ↦ by simp [div_eq_mul_inv]) measurableSet_Ioi
  have hlim_δ : Tendsto (fun η : ℝ ↦ ψ η * -((η : ℂ)⁻¹)) (𝓝[>] δ) (𝓝 (ψ δ * -((δ : ℂ)⁻¹))) :=
    (hψ_smooth.continuous.continuousAt.mul
      ((Complex.continuous_ofReal.continuousAt.inv₀
        (Complex.ofReal_ne_zero.mpr hδ.ne')).neg)).tendsto.mono_left nhdsWithin_le_nhds
  have hlim_top : Tendsto (fun η : ℝ ↦ ψ η * -((η : ℂ)⁻¹)) atTop (𝓝 0) := by
    simpa using hψ_top.mul
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_inv_atTop_zero).neg)
  have hv : ∀ η ∈ Set.Ioi δ, HasDerivAt (fun t : ℝ ↦ -((t : ℂ)⁻¹)) (((η : ℂ) ^ 2)⁻¹) η :=
    fun η hη ↦ by
      simpa [div_eq_mul_inv] using
        (((hasDerivAt_id (η : ℂ)).inv
          (Complex.ofReal_ne_zero.mpr (hδ.trans hη).ne')).neg).comp_ofReal
  have hibp := MeasureTheory.integral_Ioi_mul_deriv_eq_deriv_mul (a := δ)
    (fun η _ ↦ (hψ_diff η).hasDerivAt) hv h_uv' h_u'v hlim_δ hlim_top
  refine ⟨by simpa only [div_eq_mul_inv] using h_uv', h_div, ?_⟩
  have h_uv'_eq : ∫ η in Set.Ioi δ, ψ η / ((η : ℂ) ^ 2) =
      ∫ η in Set.Ioi δ, ψ η * ((η : ℂ) ^ 2)⁻¹ :=
    setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ div_eq_mul_inv _ _
  have h_u'v_eq : ∫ η in Set.Ioi δ, deriv ψ η * -((η : ℂ)⁻¹) =
      -(∫ η in Set.Ioi δ, deriv ψ η / (η : ℂ)) := by
    rw [← integral_neg]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by simp [div_eq_mul_inv]
  rw [h_uv'_eq, hibp, h_u'v_eq]; simp [div_eq_mul_inv]

private lemma hadamardFpInvSqTrunc_eq_sub_add_cauchyPVTrunc {ψ : ℝ → ℂ}
    (hψ_smooth : ContDiff ℝ 2 ψ) (hψ_int : Integrable ψ volume)
    (hψ'_int : Integrable (deriv ψ) volume)
    (hψ_top : Tendsto ψ atTop (𝓝 0)) (hψ_bot : Tendsto ψ atBot (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    hadamardFpInvSqTrunc ψ δ =
      (ψ δ + ψ (-δ) - 2 * ψ 0) / (δ : ℂ) +
        MeasureTheory.cauchyPVTrunc (fun η : ℝ ↦ deriv ψ η / (η : ℂ)) 0 δ := by
  let g : ℝ → ℂ := fun η ↦ ψ (-η)
  have hψ_diff : Differentiable ℝ ψ := hψ_smooth.differentiable (by simp)
  have hg_smooth : ContDiff ℝ 2 g := hψ_smooth.comp contDiff_neg
  have hg_deriv_eq : ∀ η : ℝ, deriv g η = -deriv ψ (-η) := fun η ↦ by
    have hd : HasDerivAt g (-deriv ψ (-η)) η :=
      ((hψ_diff (-η)).hasDerivAt.scomp η (hasDerivAt_neg η)).congr_deriv (neg_one_smul ℝ _)
    exact hd.deriv
  have hg'_int : Integrable (deriv g) volume := by
    have hcomp : Integrable (fun η : ℝ ↦ -deriv ψ (-η)) volume := hψ'_int.comp_neg.neg
    exact hcomp.congr (Eventually.of_forall fun η ↦ (hg_deriv_eq η).symm)
  have hg_top : Tendsto g atTop (𝓝 0) := hψ_bot.comp tendsto_neg_atTop_atBot
  obtain ⟨hpos_sq, hpos_div, hibp_pos⟩ :=
    integral_Ioi_div_sq_eq hψ_smooth hψ_int hψ'_int hψ_top hδ
  obtain ⟨hneg_sq_Ioi, hneg_div_Ioi, hibp_neg⟩ :=
    integral_Ioi_div_sq_eq hg_smooth hψ_int.comp_neg hg'_int hg_top hδ
  have hneg_sq : IntegrableOn (fun η : ℝ ↦ ψ η / ((η : ℂ) ^ 2)) (Set.Iio (-δ)) volume :=
    integrableOn_comp_neg_Iio (hneg_sq_Ioi.congr_fun (fun _ _ ↦ by simp [g]) measurableSet_Ioi)
  have hneg_div : IntegrableOn (fun η : ℝ ↦ deriv ψ η / (η : ℂ)) (Set.Iio (-δ)) volume :=
    integrableOn_comp_neg_Iio (hneg_div_Ioi.congr_fun (fun η _ ↦ by
      dsimp only
      rw [hg_deriv_eq η, Complex.ofReal_neg, div_neg, neg_div]) measurableSet_Ioi)
  have hneg_sq_eq : ∫ η in Set.Iio (-δ), ψ η / ((η : ℂ) ^ 2) =
      ∫ η in Set.Ioi δ, g η / ((η : ℂ) ^ 2) := by
    rw [Measure.restrict_congr_set Iio_ae_eq_Iic,
      ← integral_comp_neg_Ioi (f := fun η : ℝ ↦ ψ η / ((η : ℂ) ^ 2)) δ]
    simp [g]
  have hneg_div_eq : ∫ η in Set.Iio (-δ), deriv ψ η / (η : ℂ) =
      ∫ η in Set.Ioi δ, deriv g η / (η : ℂ) := by
    rw [Measure.restrict_congr_set Iio_ae_eq_Iic,
      ← integral_comp_neg_Ioi (f := fun η : ℝ ↦ deriv ψ η / (η : ℂ)) δ]
    exact setIntegral_congr_fun measurableSet_Ioi fun η _ ↦ by
      rw [hg_deriv_eq η, Complex.ofReal_neg, div_neg, neg_div]
  rw [hadamardFpInvSqTrunc_def, MeasureTheory.cauchyPVTrunc_def]
  simp_rw [zero_sub, abs_neg]
  rw [setOf_gt_abs_eq_union,
    setIntegral_union (disjoint_Iio_neg_Ioi hδ.le) measurableSet_Ioi hneg_sq hpos_sq,
    setIntegral_union (disjoint_Iio_neg_Ioi hδ.le) measurableSet_Ioi hneg_div hpos_div,
    hneg_sq_eq, hneg_div_eq, hibp_neg, hibp_pos]
  simp only [g]; ring

/-- Equivalence between `HasHadamardFpInvSq ψ L` and the Cauchy principal value
`HasCauchyPV (fun η ↦ deriv ψ η / η) 0 L` via integration by parts. -/
theorem hasHadamardFpInvSq_iff_hasCauchyPV_deriv_div {ψ : ℝ → ℂ}
    (hψ_smooth : ContDiff ℝ 2 ψ) (hψ_int : Integrable ψ volume)
    (hψ'_int : Integrable (deriv ψ) volume)
    (hψ_top : Tendsto ψ atTop (𝓝 0)) (hψ_bot : Tendsto ψ atBot (𝓝 0)) (L : ℂ) :
    HasHadamardFpInvSq ψ L ↔
      MeasureTheory.HasCauchyPV (fun η : ℝ ↦ deriv ψ η / (η : ℂ)) 0 L := by
  obtain ⟨M, _, hbd⟩ := exists_symm_diff_bound_of_contDiff hψ_smooth
  have hrem : Tendsto (fun δ : ℝ ↦ (ψ δ + ψ (-δ) - 2 * ψ 0) / (δ : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (g := fun δ : ℝ ↦ M * δ)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_)
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ.1]
      calc ‖ψ δ + ψ (-δ) - 2 * ψ 0‖ / δ
          ≤ (M * δ ^ 2) / δ := div_le_div_of_nonneg_right (hbd δ ⟨hδ.1.le, hδ.2.le⟩) hδ.1.le
        _ = M * δ := by field_simp [hδ.1.ne']
    · have hcont : Continuous (fun x : ℝ ↦ M * x) := continuous_const.mul continuous_id
      simpa only [mul_zero] using
        (hcont.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hdiff : hadamardFpInvSqTrunc ψ =ᶠ[𝓝[>] 0]
      fun δ ↦ (ψ δ + ψ (-δ) - 2 * ψ 0) / (δ : ℂ) +
        MeasureTheory.cauchyPVTrunc (fun η : ℝ ↦ deriv ψ η / (η : ℂ)) 0 δ := by
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    exact hadamardFpInvSqTrunc_eq_sub_add_cauchyPVTrunc
      hψ_smooth hψ_int hψ'_int hψ_top hψ_bot hδ
  rw [hasHadamardFpInvSq_def, MeasureTheory.hasCauchyPV_def, tendsto_congr' hdiff]
  exact ⟨fun h ↦ by simpa only [add_sub_cancel_left, sub_zero] using h.sub hrem,
    fun h ↦ by simpa only [zero_add] using hrem.add h⟩

/-- Exact equality `hadamardFpInvSq ψ = cauchyPV (fun η ↦ deriv ψ η / η) 0`. -/
theorem hadamardFpInvSq_eq_cauchyPV_deriv_div {ψ : ℝ → ℂ}
    (hψ_smooth : ContDiff ℝ 2 ψ) (hψ_int : Integrable ψ volume)
    (hψ'_int : Integrable (deriv ψ) volume)
    (hψ_top : Tendsto ψ atTop (𝓝 0)) (hψ_bot : Tendsto ψ atBot (𝓝 0)) :
    hadamardFpInvSq ψ = MeasureTheory.cauchyPV (fun η : ℝ ↦ deriv ψ η / (η : ℂ)) 0 := by
  have hfp := hasHadamardFpInvSq_of_contDiff hψ_smooth hψ_int
  have hpv := (hasHadamardFpInvSq_iff_hasCauchyPV_deriv_div hψ_smooth hψ_int hψ'_int hψ_top
    hψ_bot _).mp hfp
  rw [hfp.hadamardFpInvSq_eq, hpv.cauchyPV_eq]

/-- Integration-by-parts identity for the regularized dipole kernel. -/
theorem integral_mul_lambdaPoleRegKernel_eq {ψ : ℝ → ℂ}
    (hψ_smooth : ContDiff ℝ 2 ψ) (hψ_int : Integrable ψ volume)
    (hψ'_int : Integrable (deriv ψ) volume)
    (hψ_top : Tendsto ψ atTop (𝓝 0)) (hψ_bot : Tendsto ψ atBot (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∫ η : ℝ, ψ η * lambdaPoleRegKernel ε η =
      -∫ η : ℝ, deriv ψ η / ((η : ℂ) - Complex.I * (ε : ℂ)) := by
  let v : ℝ → ℂ := fun η ↦ ((η : ℂ) - Complex.I * (ε : ℂ))⁻¹
  have hψ_diff : Differentiable ℝ ψ := hψ_smooth.differentiable (by simp)
  have hv : ∀ η ∈ tsupport ψ, HasDerivAt v (lambdaPoleRegKernel ε η) η := fun η _ ↦ by
    have hin := (hasDerivAt_id (η : ℂ)).sub_const (Complex.I * (ε : ℂ))
    simpa [v, lambdaPoleRegKernel_eq hε η, div_eq_mul_inv] using
      (hin.inv (sub_I_mul_ne_zero' η hε)).comp_ofReal
  have huv' : Integrable (ψ * lambdaPoleRegKernel ε) volume :=
    hψ_int.mul_bdd (continuous_lambdaPoleRegKernel hε).aestronglyMeasurable
      (Eventually.of_forall (norm_lambdaPoleRegKernel_le hε))
  have hv_le : ∀ η : ℝ, ‖v η‖ ≤ ε⁻¹ := fun η ↦ by
    simpa [v, norm_inv] using inv_anti₀ hε (norm_sub_I_mul_ge' η hε)
  have hu'v : Integrable (deriv ψ * v) volume := by
    rw [← integrableOn_univ]
    exact integrableOn_mul_of_bound MeasurableSet.univ hψ'_int
      (measurable_inv_sub (Complex.I * (ε : ℂ))).aestronglyMeasurable.restrict fun η _ ↦ hv_le η
  have hlim_bot : Tendsto (ψ * v) atBot (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun η ↦ by
        calc ‖(ψ * v) η‖ = ‖v η‖ * ‖ψ η‖ := by
              change ‖ψ η * v η‖ = _
              rw [norm_mul, mul_comm]
          _ ≤ ε⁻¹ * ‖ψ η‖ := mul_le_mul_of_nonneg_right (hv_le η) (norm_nonneg _))
      (by simpa using hψ_bot.norm.const_mul ε⁻¹))
  have hlim_top : Tendsto (ψ * v) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun η ↦ by
        calc ‖(ψ * v) η‖ = ‖v η‖ * ‖ψ η‖ := by
              change ‖ψ η * v η‖ = _
              rw [norm_mul, mul_comm]
          _ ≤ ε⁻¹ * ‖ψ η‖ := mul_le_mul_of_nonneg_right (hv_le η) (norm_nonneg _))
      (by simpa using hψ_top.norm.const_mul ε⁻¹))
  have hibp := MeasureTheory.integral_mul_deriv_eq_deriv_mul (fun η _ ↦ (hψ_diff η).hasDerivAt)
    hv huv' hu'v hlim_bot hlim_top
  rw [sub_self, zero_sub] at hibp
  simpa [v, div_eq_mul_inv] using hibp

/-- Limiting absorption for the Hadamard finite-part dipole pairing:
$\int_{\mathbb{R}} \psi(\eta)\,\mathrm{lambdaPoleRegKernel}(\varepsilon, \eta)\,d\eta
\xrightarrow{\varepsilon \to 0^+} -\mathrm{hadamardFpInvSq}(\psi) - i\pi\,\psi'(0)$. -/
theorem tendsto_integral_mul_lambdaPoleRegKernel {ψ : ℝ → ℂ}
    (hψ_smooth : ContDiff ℝ 2 ψ) (hψ_int : Integrable ψ volume)
    (hψ'_int : Integrable (deriv ψ) volume)
    (hψ_top : Tendsto ψ atTop (𝓝 0)) (hψ_bot : Tendsto ψ atBot (𝓝 0)) :
    Tendsto (fun ε : ℝ ↦ ∫ η : ℝ, ψ η * lambdaPoleRegKernel ε η) (𝓝[>] 0)
      (𝓝 (-hadamardFpInvSq ψ - Complex.I * (Real.pi : ℂ) * deriv ψ 0)) := by
  have h1 : ContDiff ℝ 1 (deriv ψ) := (contDiff_succ_iff_deriv.mp hψ_smooth).2.2
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((h1.continuous_deriv le_rfl).continuousOn (s := Set.Icc (-1 : ℝ) 1))
  have hψ'_lip : ∃ C ≥ 0, ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      ‖deriv ψ (0 + t) - deriv ψ 0‖ ≤ C * |t| := ⟨max M₀ 0, le_max_right _ _, fun t ht ↦ by
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (C := max M₀ 0) (x := 0) (y := t)
      (fun s _ ↦ (h1.differentiable one_ne_zero s).hasDerivAt.differentiableAt)
      (fun s hs ↦ (hM₀ s hs).trans (le_max_left _ _))
      (convex_Icc (-1 : ℝ) 1) ⟨by norm_num, by norm_num⟩ ht
    simpa [zero_add, sub_zero, Real.norm_eq_abs] using hmvt⟩
  have hneg := (tendsto_integral_div_sub_I_mul_global 0 hψ'_int hψ'_lip (s := 1) (Or.inl rfl)).neg
  have hlim_eq :
      -(MeasureTheory.cauchyPV (fun τ : ℝ ↦ deriv ψ τ / ((τ : ℂ) - (0 : ℝ))) 0 +
          ((1 : ℝ) : ℂ) * (Real.pi : ℂ) * Complex.I * deriv ψ 0) =
        -hadamardFpInvSq ψ - Complex.I * (Real.pi : ℂ) * deriv ψ 0 := by
    simp only [Complex.ofReal_zero, sub_zero, Complex.ofReal_one, one_mul]
    rw [← hadamardFpInvSq_eq_cauchyPV_deriv_div hψ_smooth hψ_int hψ'_int hψ_top hψ_bot]; ring
  rw [hlim_eq] at hneg
  refine hneg.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [integral_mul_lambdaPoleRegKernel_eq hψ_smooth hψ_int hψ'_int hψ_top hψ_bot hε]
  congr 1; exact integral_congr_ae (Eventually.of_forall fun η ↦ by simp [mul_comm Complex.I])

private lemma hadamardFpInvSqTrunc_clm (L : ℂ →L[ℝ] ℝ) {ψ : ℝ → ℂ} (hψ_int : Integrable ψ volume)
    (hL_div : ∀ (z : ℂ) (r : ℝ), L (z / ((r : ℂ) ^ 2)) = L z / r ^ 2)
    (hL_mul : ∀ (c : ℝ) (z : ℂ), L ((c : ℂ) * z) = c * L z)
    {δ : ℝ} (hδ : 0 < δ) :
    hadamardFpInvSqTrunc (fun η : ℝ ↦ (L (ψ η) : ℂ)) δ =
      ((L (hadamardFpInvSqTrunc ψ δ) : ℝ) : ℂ) := by
  have hm : MeasurableSet {η : ℝ | δ < |η|} :=
    (isOpen_lt continuous_const continuous_abs).measurableSet
  have hint := integrableOn_div_sq_of_bound hm hψ_int fun η (hη : δ < |η|) ↦ by
    rw [norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact inv_anti₀ (sq_pos_of_pos hδ) (pow_le_pow_left₀ hδ.le hη.le 2)
  have hfun : (fun η : ℝ ↦ (L (ψ η) : ℂ) / ((η : ℂ) ^ 2)) =
      fun η : ℝ ↦ (L (ψ η / ((η : ℂ) ^ 2)) : ℂ) := funext fun η ↦ by
    rw [hL_div, ← Complex.ofReal_pow, ← Complex.ofReal_div]
  have hI : ∫ η in {η : ℝ | δ < |η|}, (L (ψ η) : ℂ) / ((η : ℂ) ^ 2) =
      ((L (∫ η in {η : ℝ | δ < |η|}, ψ η / ((η : ℂ) ^ 2)) : ℝ) : ℂ) := by
    rw [hfun, integral_complex_ofReal]; exact congrArg Complex.ofReal (L.integral_comp_comm hint)
  rw [hadamardFpInvSqTrunc_def, hadamardFpInvSqTrunc_def, hI, map_sub]
  have h2 : (2 : ℂ) * (L (ψ 0) : ℂ) / (δ : ℂ) = ((L ((2 : ℂ) * ψ 0 / (δ : ℂ)) : ℝ) : ℂ) := by
    have heq : (2 : ℂ) * ψ 0 / (δ : ℂ) = (((2 / δ : ℝ) : ℂ)) * ψ 0 := by push_cast; ring
    rw [heq, hL_mul]; push_cast; ring
  rw [h2, Complex.ofReal_sub]

/-- Real-part preservation for `HasHadamardFpInvSq`. -/
theorem HasHadamardFpInvSq.re_part {ψ : ℝ → ℂ} {L : ℂ}
    (hψ_int : Integrable ψ volume) (hL : HasHadamardFpInvSq ψ L) :
    HasHadamardFpInvSq (fun η ↦ ((ψ η).re : ℂ)) (L.re : ℂ) := by
  rw [hasHadamardFpInvSq_def] at hL ⊢
  refine (Complex.continuous_ofReal.continuousAt.tendsto.comp
    (Complex.continuous_re.continuousAt.tendsto.comp hL)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
  refine (hadamardFpInvSqTrunc_clm Complex.reCLM hψ_int (fun z r ↦ ?_)
    (fun c z ↦ by simp) hδ).symm
  change (z / ((r : ℝ) : ℂ) ^ 2).re = z.re / r ^ 2
  rw [← Complex.ofReal_pow, Complex.div_ofReal_re]

/-- Imaginary-part extraction for `HasHadamardFpInvSq`. -/
theorem HasHadamardFpInvSq.im_part {ψ : ℝ → ℂ} {L : ℂ}
    (hψ_int : Integrable ψ volume) (hL : HasHadamardFpInvSq ψ L) :
    HasHadamardFpInvSq (fun η ↦ ((ψ η).im : ℂ)) (L.im : ℂ) := by
  rw [hasHadamardFpInvSq_def] at hL ⊢
  refine (Complex.continuous_ofReal.continuousAt.tendsto.comp
    (Complex.continuous_im.continuousAt.tendsto.comp hL)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
  refine (hadamardFpInvSqTrunc_clm Complex.imCLM hψ_int (fun z r ↦ ?_)
    (fun c z ↦ by simp) hδ).symm
  change (z / ((r : ℝ) : ℂ) ^ 2).im = z.im / r ^ 2
  rw [← Complex.ofReal_pow, Complex.div_ofReal_im]

/-- Real part of `hadamardFpInvSq ψ` equals `(hadamardFpInvSq (fun η ↦ (ψ η).re)).re`. -/
theorem re_hadamardFpInvSq {ψ : ℝ → ℂ} {L : ℂ}
    (hψ_int : Integrable ψ volume) (hL : HasHadamardFpInvSq ψ L) :
    (hadamardFpInvSq ψ).re = (hadamardFpInvSq (fun η ↦ ((ψ η).re : ℂ))).re := by
  rw [hL.hadamardFpInvSq_eq, (hL.re_part hψ_int).hadamardFpInvSq_eq, Complex.ofReal_re]

/-- Imaginary part of `hadamardFpInvSq ψ` equals `(hadamardFpInvSq (fun η ↦ (ψ η).im)).re`. -/
theorem im_hadamardFpInvSq {ψ : ℝ → ℂ} {L : ℂ}
    (hψ_int : Integrable ψ volume) (hL : HasHadamardFpInvSq ψ L) :
    (hadamardFpInvSq ψ).im = (hadamardFpInvSq (fun η ↦ ((ψ η).im : ℂ))).re := by
  rw [hL.hadamardFpInvSq_eq, (hL.im_part hψ_int).hadamardFpInvSq_eq, Complex.ofReal_re]

/-- If `ψ` is real-valued (`(ψ η).im = 0`) and has a Hadamard finite part, then
`(hadamardFpInvSq ψ).im = 0`. -/
theorem im_hadamardFpInvSq_of_im_eq_zero {ψ : ℝ → ℂ} {L : ℂ}
    (hψ_int : Integrable ψ volume) (hL : HasHadamardFpInvSq ψ L)
    (him : ∀ η : ℝ, (ψ η).im = 0) :
    (hadamardFpInvSq ψ).im = 0 := by
  rw [im_hadamardFpInvSq hψ_int hL,
    show (fun η : ℝ ↦ ((ψ η).im : ℂ)) = fun _ ↦ (0 : ℂ) by ext η; simp [him η],
    hadamardFpInvSq_const_zero, Complex.zero_re]

private lemma integrable_deriv_schwartz (ψ : 𝓢(ℝ, ℂ)) :
    Integrable (deriv (ψ : ℝ → ℂ)) volume := by
  have h1 := ψ.integrable_pow_mul_iteratedFDeriv volume 0 1
  have hcont : Continuous (deriv (ψ : ℝ → ℂ)) := (ψ.smooth 2).continuous_deriv one_le_two
  refine h1.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun η ↦ ?_)
  rw [pow_zero, one_mul, norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_one]

private lemma tendsto_schwartz_atTop (ψ : 𝓢(ℝ, ℂ)) : Tendsto (ψ : ℝ → ℂ) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := ψ.decay' 1 0
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (by simpa using tendsto_inv_atTop_zero.const_mul C))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with η hη
  have h := hC η
  rw [pow_one, Real.norm_eq_abs, abs_of_pos hη, norm_iteratedFDeriv_zero] at h
  exact (le_div_iff₀' hη).mpr h |>.trans_eq (div_eq_mul_inv C η)

private lemma tendsto_schwartz_atBot (ψ : 𝓢(ℝ, ℂ)) : Tendsto (ψ : ℝ → ℂ) atBot (𝓝 0) := by
  obtain ⟨C, hC⟩ := ψ.decay' 1 0
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (by simpa using tendsto_inv_atBot_zero.neg.const_mul C))
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with η hη
  have h := hC η
  rw [pow_one, Real.norm_eq_abs, abs_of_neg hη, norm_iteratedFDeriv_zero] at h
  exact ((le_div_iff₀' (neg_pos.mpr hη)).mpr h).trans_eq (by rw [div_eq_mul_inv, inv_neg]; ring)

/-- Hadamard finite part of a 1D Schwartz function `ψ : 𝓢(ℝ, ℂ)`. -/
theorem hasHadamardFpInvSq_schwartz (ψ : 𝓢(ℝ, ℂ)) :
    HasHadamardFpInvSq ψ
      (∫ η in Set.Ioi (0 : ℝ), (ψ η + ψ (-η) - 2 * ψ 0) / ((η : ℂ) ^ 2)) :=
  hasHadamardFpInvSq_of_contDiff (ψ.smooth 2) (ψ.integrable)

/-- Limiting absorption convergence for the dipole pole kernel against `ψ : 𝓢(ℝ, ℂ)`. -/
theorem tendsto_integral_schwartz_mul_lambdaPoleRegKernel (ψ : 𝓢(ℝ, ℂ)) :
    Tendsto (fun ε : ℝ ↦ ∫ η : ℝ, ψ η * lambdaPoleRegKernel ε η) (𝓝[>] 0)
      (𝓝 (-hadamardFpInvSq ψ - Complex.I * (Real.pi : ℂ) * deriv ψ 0)) :=
  tendsto_integral_mul_lambdaPoleRegKernel (ψ.smooth 2) (ψ.integrable)
    (integrable_deriv_schwartz ψ) (tendsto_schwartz_atTop ψ) (tendsto_schwartz_atBot ψ)

/-- Non-vacuity witness on the 1D Schwartz Gaussian `ψ(η) = exp(-η²)`:
`hadamardFpInvSq ψ = -2 * √π ≠ 0`. -/
theorem exists_schwartz_hadamardFpInvSq_ne_zero :
    ∃ ψ : 𝓢(ℝ, ℂ), (∀ η : ℝ, ψ η = Complex.exp (-((η : ℂ) ^ 2))) ∧
      hadamardFpInvSq ψ = (-2 * Real.sqrt Real.pi : ℂ) ∧ hadamardFpInvSq ψ ≠ 0 := by
  let ψ : 𝓢(ℝ, ℂ) := SchwartzMap.gaussian (V := ℝ) (b := (1 : ℂ)) (by norm_num)
  have hψ_eval : ∀ η : ℝ, ψ η = Complex.exp (-((η : ℂ) ^ 2)) := fun η ↦ by
    rw [show ψ η = Complex.exp (-1 * ‖η‖ ^ 2) from SchwartzMap.gaussian_apply _ η]
    rw [Real.norm_eq_abs, ← Complex.ofReal_pow, sq_abs]; simp
  have hderiv : ∀ η : ℝ,
      deriv (ψ : ℝ → ℂ) η = -2 * (η : ℂ) * Complex.exp (-((η : ℂ) ^ 2)) := fun η ↦ by
    have hin : HasDerivAt (fun t : ℝ ↦ -((t : ℂ) ^ 2)) (-2 * (η : ℂ)) η := by
      simpa [mul_comm] using ((hasDerivAt_id (η : ℂ)).pow 2).neg.comp_ofReal
    have hd : HasDerivAt (ψ : ℝ → ℂ) (Complex.exp (-((η : ℂ) ^ 2)) * (-2 * (η : ℂ))) η := by
      simpa [hψ_eval] using hin.cexp.congr_of_eventuallyEq (Eventually.of_forall hψ_eval)
    simpa [mul_comm, mul_assoc] using hd.deriv
  have hfp : hadamardFpInvSq ψ = (-2 * Real.sqrt Real.pi : ℂ) := by
    rw [hadamardFpInvSq_eq_cauchyPV_deriv_div (ψ.smooth 2) (ψ.integrable)
      (integrable_deriv_schwartz ψ) (tendsto_schwartz_atTop ψ) (tendsto_schwartz_atBot ψ)]
    have hg_int : Integrable (fun η : ℝ ↦ -2 * Complex.exp (-((η : ℂ) ^ 2))) volume :=
      (ψ.integrable.const_mul (-2)).congr (Eventually.of_forall fun η ↦ by
        dsimp only; rw [hψ_eval])
    have hpv' : MeasureTheory.HasCauchyPV (fun η : ℝ ↦ deriv (ψ : ℝ → ℂ) η / (η : ℂ)) 0
        (∫ η : ℝ, -2 * Complex.exp (-((η : ℂ) ^ 2))) :=
      (MeasureTheory.HasCauchyPV.of_integrable hg_int 0).congr_of_eventuallyEq fun η hη ↦ by
        rw [hderiv η]; field_simp [Complex.ofReal_ne_zero.mpr hη]
    rw [hpv'.cauchyPV_eq, integral_const_mul]
    have hfun : (fun η : ℝ ↦ Complex.exp (-((η : ℂ) ^ 2))) =
        fun η : ℝ ↦ ((Real.exp (-1 * η ^ 2) : ℝ) : ℂ) := funext fun η ↦ by push_cast; simp
    rw [hfun, integral_complex_ofReal, integral_gaussian, div_one]
  refine ⟨ψ, hψ_eval, hfp, ?_⟩
  rw [hfp]; have hpos := Real.sqrt_pos.mpr Real.pi_pos
  intro h0; have hre := congrArg Complex.re h0; simp at hre; linarith

end HadamardFinitePart

end Papers.arxiv_2506_18911
