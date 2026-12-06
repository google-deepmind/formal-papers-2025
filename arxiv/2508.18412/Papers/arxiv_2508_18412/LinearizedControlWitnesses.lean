module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingcheng Lu, Li Wang, Jeff Calder,
   "Controlling instability in the Vlasov-Poisson system through moment-based optimization",
   arXiv:2508.18412, https://arxiv.org/abs/2508.18412v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_18412.LinearizedVP
public import Papers.arxiv_2508_18412.MultiscaleAnalysis
public import Papers.arxiv_2508_18412.LinearizedControl
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2508_18412.LinearizedPerturbationWitnesses

/-!
# Joint Non-Vacuity Witnesses for Linearized Canceling Controls (Proposition 3.3)

This module constructs joint non-vacuity witnesses for `vp_canceling_control_iff` (both on
$\mathbb{R}$ and on the periodic spatial interval $(0, 2\pi]$) and `control_field_diff_bound`
(`main_v1.tex`, lines 203, 640–686, 840 of `arXiv:2508.18412v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2508_18412.exists_joint_linearized_vp_witness`: joint satisfiability witness for
  `vp_linearized_perturb_of_pde` and `vp_canceling_control_iff` on $\mathbb{R}$.
- `Papers.arxiv_2508_18412.exists_joint_periodic_linearized_vp_witness`: periodic joint
  satisfiability witness for `vp_linearized_perturb_of_pde_periodic` and
  `vp_canceling_control_iff` on $I = (0, 2\pi]$ at $(\xi, s) = (1, 1)$.
- `Papers.arxiv_2508_18412.exists_joint_control_field_diff_witness`: joint satisfiability
  witness for `control_field_diff_bound` at $N = k = 1$ on $I = (0, 2\pi]$.

## Source correspondence

- Proposition 3.3 (`0616`, `0618`, `main_v1.tex:667–686`): `exists_joint_linearized_vp_witness`,
  `exists_joint_periodic_linearized_vp_witness`, `exists_joint_control_field_diff_witness`.
-/

public section

namespace Papers.arxiv_2508_18412

open MeasureTheory Filter Topology Real Complex

/-- Joint non-vacuity witness inhabiting both `vp_linearized_perturb_of_pde` and
`vp_canceling_control_iff` (`0616`, `main_v1.tex:641–643, 670`) simultaneously with nonzero
self-field and canceling control ($E + H = 0$) at $(\xi, s) = (1, 1)$. -/
theorem exists_joint_linearized_vp_witness :
    ∃ (δf : ℝ → ℝ → ℝ → ℝ) (δf₀ : ℝ → ℝ → ℝ) (μ : ℝ → ℝ) (E H : ℝ → ℝ → ℝ),
      isLinearizedVPSol δf μ E H ∧
      (∀ x v : ℝ, δf x v 0 = δf₀ x v) ∧
      E 0 0 ≠ 0 ∧ H 0 0 ≠ 0 ∧ (∀ x t : ℝ, E x t + H x t = 0) ∧
      0 < (timeLaplace (fun t ↦ hatUKernel μ 1 t) 1).re ∧
      1 + timeLaplace (fun t ↦ hatUKernel μ 1 t) 1 ≠ 0 ∧
      timeLaplace (fun t ↦ hatUKernel μ 1 t) 1 ≠ 0 ∧
      timeLaplace
          (fun t ↦ spaceFourierOn Set.univ
            (fun x ↦ ((macroDensity (fun v ↦ δf x v t) : ℝ) : ℂ)) 1) 1 =
        timeLaplace
          (fun t ↦ spaceFourierOn Set.univ
            (fun x ↦ ((freeStreamDensity δf₀ x t : ℝ) : ℂ)) 1) 1 -
        (Complex.I * (1 : ℝ) *
            timeLaplace (fun t ↦ spaceFourierOn Set.univ (fun x ↦ (H x t : ℂ)) 1) 1 +
          timeLaplace
            (fun t ↦ spaceFourierOn Set.univ
              (fun x ↦ ((freeStreamDensity δf₀ x t : ℝ) : ℂ)) 1) 1) /
          (1 + timeLaplace (fun t ↦ hatUKernel μ 1 t) 1) *
          timeLaplace (fun t ↦ hatUKernel μ 1 t) 1 ∧
      timeLaplace
          (fun t ↦ spaceFourierOn Set.univ
            (fun x ↦ ((macroDensity (fun v ↦ δf x v t) : ℝ) : ℂ)) 1) 1 =
        timeLaplace
          (fun t ↦ spaceFourierOn Set.univ
            (fun x ↦ ((freeStreamDensity δf₀ x t : ℝ) : ℂ)) 1) 1 ∧
      Complex.I * (1 : ℝ) *
          timeLaplace (fun t ↦ spaceFourierOn Set.univ (fun x ↦ (H x t : ℂ)) 1) 1 =
        -timeLaplace
          (fun t ↦ spaceFourierOn Set.univ
            (fun x ↦ ((freeStreamDensity δf₀ x t : ℝ) : ℂ)) 1) 1 := by
  rcases exists_joint_vp_pde_witness with
    ⟨δf, δf₀, μ, E, H, hsol, hinit, -, -, -, -, -, -, -, -, -, -, -, -,
      hU_re_pos, hden, hU_ne, hE00, hH00, hEH0, hmacro_eq, hvp⟩
  have hvp_on :
      timeLaplace
          (fun t ↦ spaceFourierOn Set.univ
            (fun x ↦ ((macroDensity (fun v ↦ δf x v t) : ℝ) : ℂ)) 1) 1 =
        timeLaplace
          (fun t ↦ spaceFourierOn Set.univ
            (fun x ↦ ((freeStreamDensity δf₀ x t : ℝ) : ℂ)) 1) 1 -
        (Complex.I * (1 : ℝ) *
            timeLaplace (fun t ↦ spaceFourierOn Set.univ (fun x ↦ (H x t : ℂ)) 1) 1 +
          timeLaplace
            (fun t ↦ spaceFourierOn Set.univ
              (fun x ↦ ((freeStreamDensity δf₀ x t : ℝ) : ℂ)) 1) 1) /
          (1 + timeLaplace (fun t ↦ hatUKernel μ 1 t) 1) *
          timeLaplace (fun t ↦ hatUKernel μ 1 t) 1 := by
    simpa only [spaceFourierOn_univ] using hvp
  have hcancel_lhs :
      timeLaplace
          (fun t ↦ spaceFourierOn Set.univ
            (fun x ↦ ((macroDensity (fun v ↦ δf x v t) : ℝ) : ℂ)) 1) 1 =
        timeLaplace
          (fun t ↦ spaceFourierOn Set.univ
            (fun x ↦ ((freeStreamDensity δf₀ x t : ℝ) : ℂ)) 1) 1 := by
    congr 1; ext t; congr 1; ext x; rw [hmacro_eq x t]
  exact ⟨δf, δf₀, μ, E, H, hsol, hinit, hE00, hH00, hEH0, hU_re_pos, hden, hU_ne, hvp_on,
    hcancel_lhs, (vp_canceling_control_iff hvp_on hden hU_ne).mp hcancel_lhs⟩

private lemma integrable_pow_mul_exp_neg_half_sq (d : ℕ) :
    Integrable (fun v : ℝ ↦ v ^ d * Real.exp (-(v ^ 2 / 2))) volume := by
  have hrpow : Integrable (fun v : ℝ ↦ v ^ (d : ℝ) * Real.exp (-(1 / 2) * v ^ 2)) volume :=
    integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
      (by linarith [Nat.cast_nonneg (α := ℝ) d])
  have hIoi : IntegrableOn (fun v : ℝ ↦ v ^ d * Real.exp (-(v ^ 2 / 2))) (Set.Ioi 0) volume := by
    refine hrpow.integrableOn.congr_fun (fun v _ ↦ ?_) measurableSet_Ioi
    dsimp only; rw [Real.rpow_natCast v d]; congr 2; ring
  have hpre : Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by ext v; simp
  have hneg : IntegrableOn ((fun v : ℝ ↦ v ^ d * Real.exp (-(v ^ 2 / 2))) ∘ Neg.neg)
      (Set.Iio 0) volume := by
    rw [← hpre]
    exact ((Measure.measurePreserving_neg volume).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding).2 hIoi
  have hIio : IntegrableOn (fun v : ℝ ↦ v ^ d * Real.exp (-(v ^ 2 / 2))) (Set.Iio 0) volume := by
    refine MeasureTheory.IntegrableOn.congr_fun
      (MeasureTheory.Integrable.const_mul hneg ((-1 : ℝ) ^ d)) (fun v _ ↦ ?_) measurableSet_Iio
    dsimp only [Function.comp_apply]
    have h1 : (-1 : ℝ) ^ d * (-v) ^ d = v ^ d := by rw [← mul_pow]; simp
    rw [show (-v) ^ 2 / 2 = v ^ 2 / 2 by ring, ← mul_assoc, h1]
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact (hIio.congr_set_ae Iio_ae_eq_Iic.symm).union hIoi

private lemma tendsto_pow_mul_exp_neg_half_sq (d : ℕ) :
    Tendsto (fun v : ℝ ↦ v ^ d * Real.exp (-(v ^ 2 / 2))) atTop (𝓝 0) ∧
    Tendsto (fun v : ℝ ↦ v ^ d * Real.exp (-(v ^ 2 / 2))) atBot (𝓝 0) := by
  have hbound : ∀ v : ℝ,
      ‖v ^ d * Real.exp (-(v ^ 2 / 2))‖ ≤ Real.exp (1 / 2) * (|v| ^ d * Real.exp (-|v|)) := by
    intro v
    have hexp : -(v ^ 2 / 2) ≤ 1 / 2 - |v| := by
      have hsq : 0 ≤ (|v| - 1) ^ 2 := sq_nonneg _
      rw [← sq_abs v]; linarith
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
    calc
      |v| ^ d * Real.exp (-(v ^ 2 / 2))
          ≤ |v| ^ d * Real.exp (1 / 2 - |v|) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity)
      _ = Real.exp (1 / 2) * (|v| ^ d * Real.exp (-|v|)) := by
            rw [sub_eq_add_neg, Real.exp_add]; ring
  have hzero := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero d
  refine ⟨tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) hbound
      (by simpa using (hzero.comp tendsto_abs_atTop_atTop).const_mul (Real.exp (1 / 2)))),
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) hbound
      (by simpa using (hzero.comp tendsto_abs_atBot_atTop).const_mul (Real.exp (1 / 2))))⟩

private lemma integral_Ioc_two_pi_trig_prods :
    (∫ x in Set.Ioc (0 : ℝ) (2 * Real.pi), Real.cos x ^ 2 = Real.pi) ∧
    (∫ x in Set.Ioc (0 : ℝ) (2 * Real.pi), Real.sin x ^ 2 = Real.pi) ∧
    (∫ x in Set.Ioc (0 : ℝ) (2 * Real.pi), Real.cos x * Real.sin x = 0) := by
  have hle : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hcos : ∫ x in Set.Ioc (0 : ℝ) (2 * Real.pi), Real.cos x ^ 2 = Real.pi := by
    rw [← intervalIntegral.integral_of_le hle]
    have hd : ∀ x ∈ Set.uIcc 0 (2 * Real.pi),
        HasDerivAt (fun y : ℝ ↦ y / 2 + Real.sin (2 * y) / 4) (Real.cos x ^ 2) x := fun x _ ↦ by
      have hs :=
        ((Real.hasDerivAt_sin (2 * x)).comp x ((hasDerivAt_id x).const_mul 2)).div_const 4
      refine (((hasDerivAt_id x).div_const 2).fun_add hs).congr_deriv ?_
      rw [Real.cos_two_mul]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun x : ℝ ↦ Real.cos x ^ 2).intervalIntegrable _ _)]
    have h4pi : Real.sin (2 * (2 * Real.pi)) = 0 := by
      rw [show 2 * (2 * Real.pi) = ((4 : ℕ) : ℝ) * Real.pi by push_cast; ring,
        Real.sin_nat_mul_pi]
    simp [h4pi]
  have hsin : ∫ x in Set.Ioc (0 : ℝ) (2 * Real.pi), Real.sin x ^ 2 = Real.pi := by
    have h_int : ∀ f : ℝ → ℝ, Continuous f →
        IntegrableOn f (Set.Ioc 0 (2 * Real.pi)) volume := fun f hf ↦
      (hf.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    rw [show (fun x : ℝ ↦ Real.sin x ^ 2) = fun x : ℝ ↦ (1 : ℝ) - Real.cos x ^ 2 from
        funext Real.sin_sq,
      integral_sub (h_int _ continuous_const) (h_int _ (by fun_prop)), setIntegral_const,
      smul_eq_mul, mul_one, Real.volume_real_Ioc, sub_zero, max_eq_left hle, hcos]
    ring
  have hcs : ∫ x in Set.Ioc (0 : ℝ) (2 * Real.pi), Real.cos x * Real.sin x = 0 := by
    rw [← intervalIntegral.integral_of_le hle]
    have hd : ∀ x ∈ Set.uIcc 0 (2 * Real.pi),
        HasDerivAt (fun y : ℝ ↦ Real.sin y ^ 2 / 2) (Real.cos x * Real.sin x) x := fun x _ ↦
      (((hasDerivAt_pow 2 (Real.sin x)).comp x (Real.hasDerivAt_sin x)).div_const 2).congr_deriv
        (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun x : ℝ ↦ Real.cos x * Real.sin x).intervalIntegrable _ _)]
    simp [Real.sin_two_pi]
  exact ⟨hcos, hsin, hcs⟩

private lemma spaceFourierOn_Ioc_two_pi_trig (a b : ℝ) :
    spaceFourierOn (Set.Ioc 0 (2 * Real.pi))
      (fun x ↦ ((a * Real.cos x + b * Real.sin x : ℝ) : ℂ)) 1 =
      (a : ℂ) * Real.pi - Complex.I * (b : ℂ) * Real.pi := by
  let s := Set.Ioc (0 : ℝ) (2 * Real.pi)
  have h_int : ∀ f : ℝ → ℝ, Continuous f → IntegrableOn f s volume := fun f hf ↦
    (hf.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hre_int : IntegrableOn
      (fun x : ℝ ↦ a * Real.cos x ^ 2 + b * (Real.cos x * Real.sin x)) s volume :=
    h_int _ (by fun_prop)
  have him_int : IntegrableOn
      (fun x : ℝ ↦ -b * Real.sin x ^ 2 - a * (Real.cos x * Real.sin x)) s volume :=
    h_int _ (by fun_prop)
  have hsplit : (fun x : ℝ ↦ ((a * Real.cos x + b * Real.sin x : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ↑(1 : ℝ) * ↑x)) =
      fun x : ℝ ↦ Complex.ofRealCLM (a * Real.cos x ^ 2 + b * (Real.cos x * Real.sin x)) +
        Complex.I * Complex.ofRealCLM (-b * Real.sin x ^ 2 - a * (Real.cos x * Real.sin x)) := by
    ext x
    have hexp : Complex.exp (-Complex.I * ↑(1 : ℝ) * ↑x) =
        (Real.cos x : ℂ) - Complex.I * (Real.sin x : ℂ) := by
      rw [show -Complex.I * ↑(1 : ℝ) * (x : ℂ) = ((-x : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I]
      simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
    rw [hexp]; simp only [Complex.ofRealCLM_apply]; push_cast; ring
  have hre_comm := Complex.ofRealCLM.integral_comp_comm hre_int
  have him_comm := Complex.ofRealCLM.integral_comp_comm him_int
  simp only [Complex.ofRealCLM_apply] at hre_comm him_comm
  rw [spaceFourierOn_def, hsplit,
    integral_add (Complex.ofRealCLM.integrable_comp hre_int)
      ((Complex.ofRealCLM.integrable_comp him_int).const_mul Complex.I),
    integral_const_mul]
  simp only [Complex.ofRealCLM_apply]
  rw [hre_comm, him_comm,
    integral_add (h_int _ (by fun_prop)) (h_int _ (by fun_prop)),
    integral_sub (h_int _ (by fun_prop)) (h_int _ (by fun_prop)),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_Ioc_two_pi_trig_prods.1, integral_Ioc_two_pi_trig_prods.2.1,
    integral_Ioc_two_pi_trig_prods.2.2]
  push_cast; ring

private lemma integrableOn_const_mul_cexp_lap (C : ℂ) :
    IntegrableOn
      (fun t : ℝ ↦ C * (Real.exp (-(t ^ 2 / 2)) : ℂ) * Complex.exp (-(1 : ℂ) * t))
      (Set.Ioi 0) volume := by
  have hdom : IntegrableOn (fun t : ℝ ↦ ‖C‖ * Real.exp ((-1 : ℝ) * t)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).const_mul ‖C‖
  refine hdom.mono' (by fun_prop : Continuous fun t : ℝ ↦
      C * (Real.exp (-(t ^ 2 / 2)) : ℂ) *
        Complex.exp (-(1 : ℂ) * t)).aestronglyMeasurable.restrict
    (Filter.Eventually.of_forall fun t ↦ ?_)
  have hexp_re : (-(1 : ℂ) * (t : ℂ)).re = (-1 : ℝ) * t := by simp
  have hle1 : Real.exp (-(t ^ 2 / 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith [sq_nonneg t])
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    Complex.norm_exp, hexp_re]
  exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _) hle1)
    (Real.exp_pos _).le)

private lemma integrable_stdGaussian :
    Integrable (fun v : ℝ ↦ Real.exp (-(v ^ 2 / 2)) / Real.sqrt (2 * Real.pi)) volume :=
  ((integrable_pow_mul_exp_neg_half_sq 0).div_const (Real.sqrt (2 * Real.pi))).congr
    (Filter.Eventually.of_forall fun v ↦ by dsimp only; rw [pow_zero, one_mul])

private lemma integrable_stdGaussian_mul_bounded {g : ℝ → ℝ} (hg : Continuous g)
    (hle : ∀ v : ℝ, |g v| ≤ 1) :
    Integrable (fun v : ℝ ↦ (Real.exp (-(v ^ 2 / 2)) / Real.sqrt (2 * Real.pi)) * g v) volume :=
  integrable_stdGaussian.norm.mono' ((by fun_prop : Continuous _).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun v ↦ by
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (hle v))

private lemma gaussian_trig_moments (t : ℝ) :
    (∫ v : ℝ, (Real.exp (-(v ^ 2 / 2)) / Real.sqrt (2 * Real.pi)) * Real.cos (v * t) =
      Real.exp (-(t ^ 2 / 2))) ∧
    (∫ v : ℝ, (Real.exp (-(v ^ 2 / 2)) / Real.sqrt (2 * Real.pi)) * Real.sin (v * t) = 0) := by
  let μ : ℝ → ℝ := fun v ↦ Real.exp (-(v ^ 2 / 2)) / Real.sqrt (2 * Real.pi)
  let c4 : ℝ := Real.sqrt (Real.sqrt (2 * Real.pi))
  have hc4_sq : c4 * c4 = Real.sqrt (2 * Real.pi) :=
    Real.mul_self_sqrt (Real.sqrt_nonneg (2 * Real.pi))
  have hμ_h0 : ∀ v : ℝ, μ v = c4⁻¹ * hermiteBasisFn 0 v := fun v ↦ by
    rw [hermiteBasisFn_def, normProbHermite_def, probHermite_zero, hermiteNormConst_def]
    simp only [Nat.factorial_zero, Nat.cast_one, one_mul, one_div]
    have hc4_eq : Real.sqrt (Real.sqrt (2 * Real.pi)) = c4 := rfl
    rw [hc4_eq]; dsimp only [μ]; rw [div_eq_mul_inv, ← hc4_sq]; ring
  have hconst : (c4⁻¹ : ℂ) * (2 * Real.pi : ℂ) ^ ((1 : ℂ) / 4) = 1 := by
    have hpos : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    have hc4_eq : c4 = (2 * Real.pi) ^ ((1 : ℝ) / 4) := by
      dsimp only [c4]; rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hpos]; norm_num
    rw [hc4_eq, show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      show ((1 : ℂ) / 4) = ((1 / 4 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow hpos]
    exact inv_mul_cancel₀
      (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by positivity) _).ne')
  have hsf_eval : spaceFourier (fun v : ℝ ↦ (μ v : ℂ)) t =
      ((Real.exp (-(t ^ 2 / 2)) : ℝ) : ℂ) := by
    have hrew : (fun v : ℝ ↦ (μ v : ℂ)) = fun v : ℝ ↦ (c4⁻¹ : ℂ) * (hermiteBasisFn 0 v : ℂ) :=
      funext fun v ↦ by exact_mod_cast hμ_h0 v
    have hpull : (fun v : ℝ ↦ (c4⁻¹ : ℂ) * (hermiteBasisFn 0 v : ℂ) *
          Complex.exp (-Complex.I * t * v)) = fun v : ℝ ↦ (c4⁻¹ : ℂ) *
          ((hermiteBasisFn 0 v : ℂ) * Complex.exp (-Complex.I * t * v)) := funext fun v ↦ by ring
    rw [hrew, spaceFourier_def, hpull, integral_const_mul, ← spaceFourier_def,
      spaceFourier_hermiteBasisFn_zero t, ← mul_assoc, hconst, one_mul, Complex.ofReal_exp]
    congr 1; push_cast; rfl
  have hcos_int := integrable_stdGaussian_mul_bounded (by fun_prop : Continuous fun v ↦
    Real.cos (v * t)) fun v ↦ Real.abs_cos_le_one (v * t)
  have hsin_int := integrable_stdGaussian_mul_bounded (by fun_prop : Continuous fun v ↦
    Real.sin (v * t)) fun v ↦ Real.abs_sin_le_one (v * t)
  have hsplit : (fun v : ℝ ↦ (μ v : ℂ) * Complex.exp (-Complex.I * t * v)) =
      fun v : ℝ ↦ Complex.ofRealCLM (μ v * Real.cos (v * t)) -
        Complex.I * Complex.ofRealCLM (μ v * Real.sin (v * t)) := funext fun v ↦ by
    have hexp : Complex.exp (-Complex.I * ↑t * ↑v) =
        (Real.cos (v * t) : ℂ) - Complex.I * (Real.sin (v * t) : ℂ) := by
      rw [show -Complex.I * ↑t * (v : ℂ) = ((-(v * t) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
    rw [hexp]; simp only [Complex.ofRealCLM_apply]; push_cast; ring
  have hcos_comm := Complex.ofRealCLM.integral_comp_comm hcos_int
  have hsin_comm := Complex.ofRealCLM.integral_comp_comm hsin_int
  simp only [Complex.ofRealCLM_apply] at hcos_comm hsin_comm
  have hsf_split : spaceFourier (fun v : ℝ ↦ (μ v : ℂ)) t =
      ((∫ v : ℝ, μ v * Real.cos (v * t) : ℝ) : ℂ) -
        Complex.I * ((∫ v : ℝ, μ v * Real.sin (v * t) : ℝ) : ℂ) := by
    rw [spaceFourier_def, hsplit,
      integral_sub (Complex.ofRealCLM.integrable_comp hcos_int)
        ((Complex.ofRealCLM.integrable_comp hsin_int).const_mul Complex.I),
      integral_const_mul]
    simp only [Complex.ofRealCLM_apply]; rw [hcos_comm, hsin_comm]
  have heq := hsf_split.symm.trans hsf_eval
  have hre := congrArg Complex.re heq
  have him := congrArg Complex.im heq
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, zero_mul, mul_zero, sub_zero, Complex.sub_im, Complex.mul_im,
    one_mul, zero_add] at hre him
  exact ⟨hre, by linarith⟩

/-- Periodic joint non-vacuity witness inhabiting every hypothesis and conclusion of
`vp_linearized_perturb_of_pde_periodic` and `vp_canceling_control_iff` (`0616`,
`main_v1.tex:203, 641–643, 670, 840`) on $I = (0, 2\pi]$ with nonzero self-field and canceling
control ($E + H = 0$) at $(\xi, s) = (1, 1)$. -/
theorem exists_joint_periodic_linearized_vp_witness :
    ∃ (δf : ℝ → ℝ → ℝ → ℝ) (δf₀ : ℝ → ℝ → ℝ) (μ : ℝ → ℝ) (E H : ℝ → ℝ → ℝ),
      Complex.exp (-Complex.I * (1 : ℝ) * (0 : ℝ)) =
        Complex.exp (-Complex.I * (1 : ℝ) * ((2 * Real.pi : ℝ) : ℂ)) ∧
      isLinearizedVPSol δf μ E H ∧ (∀ x v : ℝ, δf x v 0 = δf₀ x v) ∧
      Integrable μ volume ∧ Integrable (deriv μ) volume ∧
      (∀ v : ℝ, ∀ t ∈ Set.Ici (0 : ℝ), ∀ x : ℝ, δf (x + (2 * Real.pi - 0)) v t = δf x v t) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), Integrable (Function.uncurry fun x v ↦ δf x v t)
          ((volume.restrict (Set.Ioc 0 (2 * Real.pi))).prod volume)) ∧
      (∀ v r : ℝ, IntegrableOn (fun x ↦ δf x v r) (Set.Ioc 0 (2 * Real.pi))) ∧
      (∀ v : ℝ, ∀ t ∈ Set.Ici (0 : ℝ),
        IntervalIntegrable (deriv (fun y ↦ δf y v t)) volume 0 (2 * Real.pi)) ∧
      (∀ v : ℝ, ∀ t ∈ Set.Ici (0 : ℝ),
        IntegrableOn (fun x ↦ deriv (fun s ↦ δf x v s) t) (Set.Ioc 0 (2 * Real.pi))) ∧
      (∀ v : ℝ, ∀ t ∈ Set.Ici (0 : ℝ), ∃ ε > 0, ∃ bound : ℝ → ℝ,
        IntegrableOn bound (Set.Ioc 0 (2 * Real.pi)) ∧
        ∀ x ∈ Set.Ioc 0 (2 * Real.pi), ∀ r ∈ Metric.ball t ε,
          |deriv (fun s ↦ δf x v s) r| ≤ bound x) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), E 0 t = E (2 * Real.pi) t) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), IntegrableOn (fun x ↦ E x t) (Set.Ioc 0 (2 * Real.pi))) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), IntegrableOn (fun x ↦ H x t) (Set.Ioc 0 (2 * Real.pi))) ∧
      (∀ T : ℝ, 0 ≤ T → IntervalIntegrable
        (fun τ ↦ spaceFourierOn (Set.Ioc 0 (2 * Real.pi)) (fun x ↦ (E x τ : ℂ)) 1 +
          spaceFourierOn (Set.Ioc 0 (2 * Real.pi)) (fun x ↦ (H x τ : ℂ)) 1) volume 0 T) ∧
      IntegrableOn (fun t ↦ spaceFourierOn (Set.Ioc 0 (2 * Real.pi))
          (fun x ↦ ((macroDensity (fun v ↦ δf x v t) : ℝ) : ℂ)) 1 *
          Complex.exp (-(1 : ℂ) * t)) (Set.Ioi 0) ∧
      IntegrableOn (fun t ↦ spaceFourierOn (Set.Ioc 0 (2 * Real.pi)) (fun x ↦ (H x t : ℂ)) 1 *
          Complex.exp (-(1 : ℂ) * t)) (Set.Ioi 0) ∧
      E 0 0 ≠ 0 ∧ H 0 0 ≠ 0 ∧ (∀ x t : ℝ, E x t + H x t = 0) ∧
      0 < (timeLaplace (fun t ↦ hatUKernel μ 1 t) 1).re ∧
      1 + timeLaplace (fun t ↦ hatUKernel μ 1 t) 1 ≠ 0 ∧
      timeLaplace (fun t ↦ hatUKernel μ 1 t) 1 ≠ 0 ∧
      timeLaplace (fun t ↦ spaceFourierOn (Set.Ioc 0 (2 * Real.pi))
            (fun x ↦ ((macroDensity (fun v ↦ δf x v t) : ℝ) : ℂ)) 1) 1 =
        timeLaplace (fun t ↦ spaceFourierOn (Set.Ioc 0 (2 * Real.pi))
              (fun x ↦ ((freeStreamDensity δf₀ x t : ℝ) : ℂ)) 1) 1 -
          (Complex.I * (1 : ℝ) * timeLaplace (fun t ↦ spaceFourierOn (Set.Ioc 0 (2 * Real.pi))
                (fun x ↦ (H x t : ℂ)) 1) 1 +
            timeLaplace (fun t ↦ spaceFourierOn (Set.Ioc 0 (2 * Real.pi))
                (fun x ↦ ((freeStreamDensity δf₀ x t : ℝ) : ℂ)) 1) 1) /
            (1 + timeLaplace (fun t ↦ hatUKernel μ 1 t) 1) *
            timeLaplace (fun t ↦ hatUKernel μ 1 t) 1 ∧
      timeLaplace (fun t ↦ spaceFourierOn (Set.Ioc 0 (2 * Real.pi))
            (fun x ↦ ((macroDensity (fun v ↦ δf x v t) : ℝ) : ℂ)) 1) 1 =
        timeLaplace (fun t ↦ spaceFourierOn (Set.Ioc 0 (2 * Real.pi))
            (fun x ↦ ((freeStreamDensity δf₀ x t : ℝ) : ℂ)) 1) 1 ∧
      Complex.I * (1 : ℝ) * timeLaplace (fun t ↦ spaceFourierOn (Set.Ioc 0 (2 * Real.pi))
            (fun x ↦ (H x t : ℂ)) 1) 1 =
        -timeLaplace (fun t ↦ spaceFourierOn (Set.Ioc 0 (2 * Real.pi))
            (fun x ↦ ((freeStreamDensity δf₀ x t : ℝ) : ℂ)) 1) 1 := by
  let I : Set ℝ := Set.Ioc 0 (2 * Real.pi)
  let μ : ℝ → ℝ := fun v ↦ Real.exp (-(v ^ 2 / 2)) / Real.sqrt (2 * Real.pi)
  let δf : ℝ → ℝ → ℝ → ℝ := fun x v t ↦ Real.sin (x - v * t) * μ v
  let δf₀ : ℝ → ℝ → ℝ := fun x v ↦ Real.sin x * μ v
  let E : ℝ → ℝ → ℝ := fun x t ↦ -Real.exp (-(t ^ 2 / 2)) * Real.cos x
  let H : ℝ → ℝ → ℝ := fun x t ↦ -E x t
  have hper_exp : Complex.exp (-Complex.I * (1 : ℝ) * (0 : ℝ)) =
      Complex.exp (-Complex.I * (1 : ℝ) * ((2 * Real.pi : ℝ) : ℂ)) := by
    push_cast; rw [mul_zero, Complex.exp_zero,
      show -Complex.I * 1 * (2 * (Real.pi : ℂ)) = -(2 * (Real.pi : ℂ) * Complex.I) by ring,
      Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
  have hμ_int : Integrable μ volume := integrable_stdGaussian
  have hμ_diff : Differentiable ℝ μ := fun v ↦
    (((((differentiableAt_id.pow 2).div_const 2).neg).exp).div_const _)
  have hμ'_int : Integrable (deriv μ) volume := by
    have hrew : deriv μ = fun v : ℝ ↦ -(Real.sqrt (2 * Real.pi))⁻¹ *
        (v ^ 1 * Real.exp (-(v ^ 2 / 2))) := funext fun v ↦ by
      have hp : HasDerivAt (fun u : ℝ ↦ -(u ^ 2 / 2)) (-v) v := by
        simpa using ((hasDerivAt_pow 2 v).div_const 2).fun_neg
      rw [((HasDerivAt.exp hp).div_const (Real.sqrt (2 * Real.pi))).deriv]
      simp only [pow_one]; ring
    rw [hrew]; exact (integrable_pow_mul_exp_neg_half_sq 1).const_mul _
  have hδf_x_deriv : ∀ x v t : ℝ,
      HasDerivAt (fun y ↦ δf y v t) (Real.cos (x - v * t) * μ v) x := fun x v t ↦ by
    have hs : HasDerivAt (fun y : ℝ ↦ Real.sin (y - v * t)) (Real.cos (x - v * t)) x := by
      convert (Real.hasDerivAt_sin (x - v * t)).comp x ((hasDerivAt_id x).sub_const (v * t)) using 1
      · ext y; simp [sub_eq_add_neg]
      · ring
    exact hs.mul_const (μ v)
  have hδf_t_deriv : ∀ x v r : ℝ,
      HasDerivAt (fun s ↦ δf x v s) (-v * Real.cos (x - v * r) * μ v) r := fun x v r ↦ by
    have hs : HasDerivAt (fun s : ℝ ↦ Real.sin (x - v * s)) (-v * Real.cos (x - v * r)) r := by
      have hlin : HasDerivAt (fun s : ℝ ↦ x - v * s) (-v) r := by
        simpa using (hasDerivAt_const r x).fun_sub ((hasDerivAt_id r).const_mul v)
      convert (Real.hasDerivAt_sin (x - v * r)).comp r hlin using 1
      · rfl
      · ring
    exact (hs.mul_const (μ v)).congr_deriv (by ring)
  have hE_deriv : ∀ x t : ℝ,
      HasDerivAt (fun y ↦ E y t) (Real.exp (-(t ^ 2 / 2)) * Real.sin x) x := fun x t ↦
    ((Real.hasDerivAt_cos x).const_mul (-Real.exp (-(t ^ 2 / 2)))).congr_deriv (by ring)
  have hmacro_val : ∀ x t : ℝ,
      macroDensity (fun v ↦ δf x v t) = Real.exp (-(t ^ 2 / 2)) * Real.sin x := fun x t ↦ by
    have hcos_int := integrable_stdGaussian_mul_bounded (by fun_prop : Continuous fun v ↦
      Real.cos (v * t)) fun v ↦ Real.abs_cos_le_one (v * t)
    have hsin_int := integrable_stdGaussian_mul_bounded (by fun_prop : Continuous fun v ↦
      Real.sin (v * t)) fun v ↦ Real.abs_sin_le_one (v * t)
    have hrew : (fun v : ℝ ↦ δf x v t) = fun v : ℝ ↦
        Real.sin x * (μ v * Real.cos (v * t)) - Real.cos x * (μ v * Real.sin (v * t)) :=
      funext fun v ↦ by dsimp only [δf]; rw [Real.sin_sub]; ring
    rw [macroDensity_def, hrew, integral_sub (hcos_int.const_mul _) (hsin_int.const_mul _),
      integral_const_mul, integral_const_mul,
      (gaussian_trig_moments t).1, (gaussian_trig_moments t).2]; ring
  have hδf_v_int : ∀ x t : ℝ, Integrable (fun v ↦ δf x v t) volume := fun x t ↦ by
    refine hμ_int.norm.mono'
      (by dsimp only [δf, μ]; fun_prop : Continuous fun v ↦ δf x v t).aestronglyMeasurable
      (Filter.Eventually.of_forall fun v ↦ ?_)
    have hμ_nn : 0 ≤ μ v := by dsimp only [μ]; positivity
    dsimp only [δf]
    rw [Real.norm_eq_abs, abs_mul, Real.norm_of_nonneg hμ_nn, abs_of_nonneg hμ_nn]
    exact mul_le_of_le_one_left hμ_nn (Real.abs_sin_le_one _)
  have hsol : isLinearizedVPSol δf μ E H := by
    rw [isLinearizedVPSol_iff]
    refine ⟨fun x v t ↦ (hδf_t_deriv x v t).differentiableAt,
      fun x v t ↦ (hδf_x_deriv x v t).differentiableAt, hμ_diff,
      fun x t ↦ (hE_deriv x t).differentiableAt, hδf_v_int, fun x v t ↦ ?_,
      fun x t ↦ (hE_deriv x t).deriv.trans (hmacro_val x t).symm⟩
    rw [(hδf_t_deriv x v t).deriv, (hδf_x_deriv x v t).deriv]
    have hEH : E x t + H x t = 0 := by dsimp only [H]; ring
    rw [hEH]; ring
  have hinit : ∀ x v : ℝ, δf x v 0 = δf₀ x v := fun x v ↦ by simp [δf, δf₀]
  have hδf_per : ∀ v : ℝ, ∀ t ∈ Set.Ici (0 : ℝ), ∀ x : ℝ,
      δf (x + (2 * Real.pi - 0)) v t = δf x v t := fun v t _ x ↦ by
    dsimp only [δf]
    rw [sub_zero, show x + 2 * Real.pi - v * t = (x - v * t) + 2 * Real.pi by ring,
      Real.sin_add_two_pi]
  have hδf_prod : ∀ t ∈ Set.Ici (0 : ℝ),
      Integrable (Function.uncurry fun x v ↦ δf x v t) ((volume.restrict I).prod volume) := by
    intro t _
    have h_le : ∀ x v : ℝ, ‖Function.uncurry (fun x v ↦ δf x v t) (x, v)‖ ≤ ‖μ v‖ := fun x v ↦ by
      have hμ_nn : 0 ≤ μ v := by dsimp only [μ]; positivity
      simp only [Function.uncurry_apply_pair, δf]
      rw [Real.norm_eq_abs, abs_mul, Real.norm_of_nonneg hμ_nn, abs_of_nonneg hμ_nn]
      exact mul_le_of_le_one_left hμ_nn (Real.abs_sin_le_one _)
    have hmeas : AEStronglyMeasurable (Function.uncurry fun x v ↦ δf x v t)
        ((volume.restrict I).prod volume) :=
      (by dsimp only [Function.uncurry, δf, μ]; fun_prop :
        Continuous (Function.uncurry fun x v ↦ δf x v t)).aestronglyMeasurable
    refine (integrable_prod_iff hmeas).2 ⟨Filter.Eventually.of_forall fun x ↦ ?_, ?_⟩
    · exact hμ_int.norm.mono' (by dsimp only [Function.uncurry, δf, μ]; fun_prop :
          Continuous fun v ↦ Function.uncurry (fun x v ↦ δf x v t) (x, v)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun v ↦ h_le x v)
    · refine ((integrableOn_const (C := ∫ v : ℝ, ‖μ v‖) measure_Ioc_lt_top.ne).integrable).mono'
        hmeas.norm.integral_prod_right' (Filter.Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      refine integral_mono ?_ hμ_int.norm fun v ↦ h_le x v
      exact hμ_int.norm.mono' (by dsimp only [Function.uncurry, δf, μ]; fun_prop :
          Continuous fun v ↦ ‖Function.uncurry (fun x v ↦ δf x v t) (x, v)‖).aestronglyMeasurable
        (Filter.Eventually.of_forall fun v ↦ by rw [norm_norm]; exact h_le x v)
  have h_Ioc_int : ∀ f : ℝ → ℝ, Continuous f → IntegrableOn f I volume := fun f hf ↦
    (hf.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hδf_x_int : ∀ v r : ℝ, IntegrableOn (fun x ↦ δf x v r) I := fun v r ↦
    h_Ioc_int _ (by dsimp only [δf, μ]; fun_prop)
  have hδfx_x_int : ∀ v : ℝ, ∀ t ∈ Set.Ici (0 : ℝ),
      IntervalIntegrable (deriv (fun y ↦ δf y v t)) volume 0 (2 * Real.pi) := fun v t _ ↦ by
    rw [show deriv (fun y ↦ δf y v t) = fun x ↦ Real.cos (x - v * t) * μ v from
      funext fun x ↦ (hδf_x_deriv x v t).deriv]
    exact (by dsimp only [μ]; fun_prop : Continuous _).intervalIntegrable _ _
  have hδft_x_int : ∀ v : ℝ, ∀ t ∈ Set.Ici (0 : ℝ),
      IntegrableOn (fun x ↦ deriv (fun s ↦ δf x v s) t) I := fun v t _ ↦ by
    rw [show (fun x ↦ deriv (fun s ↦ δf x v s) t) = fun x ↦ -v * Real.cos (x - v * t) * μ v from
      funext fun x ↦ (hδf_t_deriv x v t).deriv]
    exact h_Ioc_int _ (by dsimp only [μ]; fun_prop)
  have hδft_dom : ∀ v : ℝ, ∀ t ∈ Set.Ici (0 : ℝ), ∃ ε > 0, ∃ bound : ℝ → ℝ,
      IntegrableOn bound I ∧
      ∀ x ∈ I, ∀ r ∈ Metric.ball t ε, |deriv (fun s ↦ δf x v s) r| ≤ bound x := fun v t _ ↦ by
    refine ⟨1, zero_lt_one, fun _ ↦ |v| * μ v,
      integrableOn_const measure_Ioc_lt_top.ne, fun x _ r _ ↦ ?_⟩
    have hμ_nn : 0 ≤ μ v := by dsimp only [μ]; positivity
    rw [(hδf_t_deriv x v r).deriv, abs_mul, abs_mul, abs_neg, abs_of_nonneg hμ_nn]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg v)) hμ_nn).trans_eq (by ring)
  have hE_per : ∀ t ∈ Set.Ici (0 : ℝ), E 0 t = E (2 * Real.pi) t := fun t _ ↦ by
    dsimp only [E]; rw [Real.cos_zero, Real.cos_two_pi]
  have hE_int : ∀ t ∈ Set.Ici (0 : ℝ), IntegrableOn (fun x ↦ E x t) I := fun t _ ↦
    h_Ioc_int _ (by dsimp only [E]; fun_prop)
  have hH_int : ∀ t ∈ Set.Ici (0 : ℝ), IntegrableOn (fun x ↦ H x t) I := fun t ht ↦
    (hE_int t ht).neg
  have hEH_int : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable
      (fun τ ↦ spaceFourierOn I (fun x ↦ (E x τ : ℂ)) 1 +
        spaceFourierOn I (fun x ↦ (H x τ : ℂ)) 1) volume 0 T := fun T _ ↦ by
    have hzero : (fun τ ↦ spaceFourierOn I (fun x ↦ (E x τ : ℂ)) 1 +
        spaceFourierOn I (fun x ↦ (H x τ : ℂ)) 1) = 0 := funext fun τ ↦ by
      have hH_neg : spaceFourierOn I (fun x ↦ (H x τ : ℂ)) 1 =
          -spaceFourierOn I (fun x ↦ (E x τ : ℂ)) 1 := by
        rw [spaceFourierOn_def, spaceFourierOn_def, ← integral_neg]
        congr 1 with x; dsimp only [H]; push_cast; ring
      rw [hH_neg, add_neg_cancel, Pi.zero_apply]
    rw [hzero]; exact IntervalIntegrable.zero
  have hδρ_lap : IntegrableOn (fun t ↦ spaceFourierOn I
      (fun x ↦ ((macroDensity (fun v ↦ δf x v t) : ℝ) : ℂ)) 1 *
      Complex.exp (-(1 : ℂ) * t)) (Set.Ioi 0) := by
    have hsf : ∀ t : ℝ, spaceFourierOn I
        (fun x ↦ ((macroDensity (fun v ↦ δf x v t) : ℝ) : ℂ)) 1 =
        (-Complex.I * Real.pi) * (Real.exp (-(t ^ 2 / 2)) : ℂ) := fun t ↦ by
      rw [show (fun x ↦ ((macroDensity (fun v ↦ δf x v t) : ℝ) : ℂ)) =
          fun x ↦ ((0 * Real.cos x + Real.exp (-(t ^ 2 / 2)) * Real.sin x : ℝ) : ℂ) from
          funext fun x ↦ by rw [hmacro_val x t, zero_mul, zero_add],
        spaceFourierOn_Ioc_two_pi_trig 0 (Real.exp (-(t ^ 2 / 2)))]; push_cast; ring
    simp_rw [hsf]; exact integrableOn_const_mul_cexp_lap (-Complex.I * Real.pi)
  have hH_lap : IntegrableOn (fun t ↦ spaceFourierOn I (fun x ↦ (H x t : ℂ)) 1 *
      Complex.exp (-(1 : ℂ) * t)) (Set.Ioi 0) := by
    have hsf : ∀ t : ℝ, spaceFourierOn I (fun x ↦ (H x t : ℂ)) 1 =
        (Real.pi : ℂ) * (Real.exp (-(t ^ 2 / 2)) : ℂ) := fun t ↦ by
      rw [show (fun x ↦ (H x t : ℂ)) =
          fun x ↦ ((Real.exp (-(t ^ 2 / 2)) * Real.cos x + 0 * Real.sin x : ℝ) : ℂ) from
          funext fun x ↦ by dsimp only [H, E]; ring_nf,
        spaceFourierOn_Ioc_two_pi_trig (Real.exp (-(t ^ 2 / 2))) 0]; push_cast; ring
    simp_rw [hsf]; exact integrableOn_const_mul_cexp_lap (Real.pi : ℂ)
  have hU_re_pos : 0 < (timeLaplace (fun t ↦ hatUKernel μ 1 t) 1).re :=
    timeLaplace_hatUKernel_gaussian_pos
  have hU_ne : timeLaplace (fun t ↦ hatUKernel μ 1 t) 1 ≠ 0 := fun h0 ↦ by
    rw [h0, Complex.zero_re] at hU_re_pos; exact lt_irrefl 0 hU_re_pos
  have hden : 1 + timeLaplace (fun t ↦ hatUKernel μ 1 t) 1 ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0
    rw [Complex.add_re, Complex.one_re, Complex.zero_re] at hre; linarith
  have hE00 : E 0 0 ≠ 0 := by dsimp only [E]; norm_num
  have hH00 : H 0 0 ≠ 0 := by dsimp only [H, E]; norm_num
  have hEH0 : ∀ x t : ℝ, E x t + H x t = 0 := fun x t ↦ by dsimp only [H]; ring
  have hvp_per := vp_linearized_perturb_of_pde_periodic (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    hper_exp (by simp : (0 : ℝ) < (1 : ℂ).re) hsol hinit hμ_int hμ'_int hδf_per
    hδf_prod hδf_x_int hδfx_x_int hδft_x_int hδft_dom hE_per hE_int
    hH_int hEH_int hδρ_lap hH_lap hden
  have hcancel_lhs :
      timeLaplace
          (fun t ↦ spaceFourierOn I
            (fun x ↦ ((macroDensity (fun v ↦ δf x v t) : ℝ) : ℂ)) 1) 1 =
        timeLaplace
          (fun t ↦ spaceFourierOn I
            (fun x ↦ ((freeStreamDensity δf₀ x t : ℝ) : ℂ)) 1) 1 := by
    have hmacro_eq : ∀ x t : ℝ, macroDensity (fun v ↦ δf x v t) = freeStreamDensity δf₀ x t :=
      fun x t ↦ by simp [macroDensity_def, freeStreamDensity_def, freeStreamDist_def, δf, δf₀]
    congr 1; ext t; congr 1; ext x; rw [hmacro_eq x t]
  exact ⟨δf, δf₀, μ, E, H, hper_exp, hsol, hinit, hμ_int, hμ'_int, hδf_per, hδf_prod,
    hδf_x_int, hδfx_x_int, hδft_x_int, hδft_dom, hE_per, hE_int,
    hH_int, hEH_int, hδρ_lap, hH_lap, hE00, hH00, hEH0, hU_re_pos, hden, hU_ne, hvp_per,
    hcancel_lhs, (vp_canceling_control_iff hvp_per hden hU_ne).mp hcancel_lhs⟩

private lemma timeLaplace_const_mul_exp_neg (A : ℂ) :
    timeLaplace (fun t ↦ A * (Real.exp (-t) : ℂ)) 1 = A * (1 / 2 : ℂ) := by
  rw [timeLaplace_def]
  have hrew : (fun t : ℝ ↦ A * (Real.exp (-t) : ℂ) * Complex.exp (-(1 : ℂ) * t)) =
      fun t : ℝ ↦ A * ((Real.exp ((-2 : ℝ) * t) : ℝ) : ℂ) := by
    ext t
    rw [show (-(1 : ℂ) * (t : ℂ)) = ((-t : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp,
      mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 3; ring
  have hint : IntegrableOn (fun t : ℝ ↦ Real.exp ((-2 : ℝ) * t)) (Set.Ioi 0) volume :=
    integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0
  have hcomm := Complex.ofRealCLM.integral_comp_comm hint
  simp only [Complex.ofRealCLM_apply] at hcomm
  rw [hrew, integral_const_mul, hcomm, integral_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0,
    mul_zero, Real.exp_zero]
  norm_num

private lemma timeLaplace_hermite2_ne_zero :
    timeLaplace (fun t ↦ spaceFourier (fun v ↦ (hermiteBasisFn 2 v : ℂ)) ((1 : ℝ) * t)) 1 ≠
      0 := by
  let C : ℂ := -(2 * Real.pi : ℂ) ^ ((1 : ℂ) / 4) / (Real.sqrt 2 : ℂ)
  have hC_ne : C ≠ 0 := by
    have hpi : (2 * Real.pi : ℂ) ^ ((1 : ℂ) / 4) ≠ 0 := by
      have hpos : (0 : ℝ) < 2 * Real.pi := by positivity
      rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        show ((1 : ℂ) / 4) = ((1 / 4 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow hpos.le,
        Complex.ofReal_ne_zero]
      exact (Real.rpow_pos_of_pos hpos _).ne'
    exact div_ne_zero (neg_ne_zero.mpr hpi)
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne')
  have hrew : (fun t : ℝ ↦
        spaceFourier (fun v ↦ (hermiteBasisFn 2 v : ℂ)) ((1 : ℝ) * t) *
          Complex.exp (-(1 : ℂ) * t)) =
      fun t : ℝ ↦ C * ((t ^ 2 * Real.exp (-(t ^ 2 / 2 + t)) : ℝ) : ℂ) := by
    ext t
    rw [spaceFourier_hermiteBasisFn_eq 2 ((1 : ℝ) * t)]
    simp only [Nat.factorial_two, Nat.cast_ofNat, C]
    push_cast
    rw [mul_assoc, ← Complex.exp_add]
    have hsq : (-Complex.I * (1 * (t : ℂ))) ^ 2 = -(t : ℂ) ^ 2 := by
      rw [mul_pow, neg_sq, Complex.I_sq]; ring
    rw [hsq, show -((1 * (t : ℂ)) ^ 2 / 2) + -(1 : ℂ) * (t : ℂ) = -((t : ℂ) ^ 2 / 2 + t) by ring]
    ring
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ 2 * Real.exp (-(t ^ 2 / 2 + t))) (Set.Ioi 0) := by
    have hcont : Continuous fun t : ℝ ↦ t ^ 2 * Real.exp (-(t ^ 2 / 2 + t)) := by fun_prop
    refine (integrable_pow_mul_exp_neg_half_sq 2).integrableOn.mono'
      hcont.aestronglyMeasurable.restrict ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_)
    have ht0 : 0 ≤ t := le_of_lt ht
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (sq_nonneg t)
  have hpos : 0 < ∫ t in Set.Ioi (0 : ℝ), t ^ 2 * Real.exp (-(t ^ 2 / 2 + t)) := by
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae]
    · have hsub : Set.Ioi (0 : ℝ) ⊆
          Function.support (fun t : ℝ ↦ t ^ 2 * Real.exp (-(t ^ 2 / 2 + t))) ∩ Set.Ioi 0 :=
        fun t ht ↦ ⟨ne_of_gt (mul_pos (sq_pos_of_pos ht) (Real.exp_pos _)), ht⟩
      refine lt_of_lt_of_le ?_ (measure_mono hsub)
      rw [Real.volume_Ioi]; exact ENNReal.zero_lt_top
    · exact (ae_restrict_mem measurableSet_Ioi).mono fun t _ ↦
        mul_nonneg (sq_nonneg t) (Real.exp_pos _).le
    · exact hint
  have hcomm := Complex.ofRealCLM.integral_comp_comm hint
  simp only [Complex.ofRealCLM_apply] at hcomm
  rw [timeLaplace_def, hrew, integral_const_mul, hcomm]
  exact mul_ne_zero hC_ne (Complex.ofReal_ne_zero.mpr hpos.ne')

/-- Joint non-vacuity witness inhabiting every hypothesis and the conclusion of
`control_field_diff_bound` (`0618`, `main_v1.tex:675`) at $N = 1$, $k = 1$, $I = (0, 2\pi]$,
and $(\xi, s) = (1, 1)$, with strictly positive RHS and nonzero control difference
$H_{\mathrm{mom}} - H_{VP}$. -/
theorem exists_joint_control_field_diff_witness :
    ∃ (I : Set ℝ) (c₀ : ℝ) (μ : ℝ → ℝ) (mbar : ℕ → ℝ) (mN : ℕ → ℝ → ℝ → ℝ)
      (δρF HVP Hmom : ℝ → ℝ → ℝ),
      MeasurableSet I ∧ volume I ≠ ⊤ ∧ 0 < c₀ ∧
      (Complex.I * (1 : ℝ) * timeLaplace (fun t ↦ spaceFourierOn I (fun x ↦ (HVP x t : ℂ)) 1) 1 =
        -timeLaplace (fun t ↦ spaceFourierOn I (fun x ↦ (δρF x t : ℂ)) 1) 1) ∧
      (Complex.I * (1 : ℝ) * timeLaplace (fun t ↦ spaceFourierOn I (fun x ↦ (Hmom x t : ℂ)) 1) 1 =
        -timeLaplace (fun t ↦ spaceFourierOn I (fun x ↦ (δρF x t : ℂ)) 1) 1 +
          (Complex.I * (1 : ℝ) * Real.sqrt ((1 : ℕ) + 1) /
            timeLaplace (fun t ↦ hatUKernel (truncatedEquilibrium 1 mbar) 1 t) 1) *
            timeLaplace (fun t ↦ spaceFourierOn I (fun x ↦ (mN 1 x t : ℂ)) 1) 1 *
            timeLaplace
              (fun t ↦ spaceFourier (fun v ↦ (hermiteBasisFn 2 v : ℂ)) ((1 : ℝ) * t)) 1) ∧
      c₀ ≤ ‖timeLaplace (fun t ↦ hatUKernel (truncatedEquilibrium 1 mbar) 1 t) 1‖ ∧
      Integrable (fun v ↦ μ v * normProbHermite 1 v) volume ∧
      mbar 1 = hermiteMoment 1 μ ∧
      (∀ t ∈ Set.Ioi (0 : ℝ), ∀ x ∈ I, ∀ j < (1 : ℕ),
        Differentiable ℝ (iterLadderOp j
          (fun v ↦ truncatedDist 1 μ (fun n y ↦ mN n y t) (fun n _ ↦ mbar n) x v))) ∧
      (∀ t ∈ Set.Ioi (0 : ℝ), ∀ x ∈ I, ∀ j < (1 : ℕ),
        Integrable (fun v ↦ iterLadderOp j
          (fun u ↦ truncatedDist 1 μ (fun n y ↦ mN n y t) (fun n _ ↦ mbar n) x u) v *
            normProbHermite (1 - j) v) volume) ∧
      (∀ t ∈ Set.Ioi (0 : ℝ), ∀ x ∈ I, ∀ j < (1 : ℕ),
        Integrable (fun v ↦ iterLadderOp (j + 1)
          (fun u ↦ truncatedDist 1 μ (fun n y ↦ mN n y t) (fun n _ ↦ mbar n) x u) v *
            normProbHermite (1 - (j + 1)) v) volume) ∧
      (∀ t ∈ Set.Ioi (0 : ℝ), ∀ x ∈ I, ∀ j < (1 : ℕ),
        Tendsto (fun v ↦ iterLadderOp j
          (fun u ↦ truncatedDist 1 μ (fun n y ↦ mN n y t) (fun n _ ↦ mbar n) x u) v *
            normProbHermite (1 - (j + 1)) v) atTop (𝓝 0)) ∧
      (∀ t ∈ Set.Ioi (0 : ℝ), ∀ x ∈ I, ∀ j < (1 : ℕ),
        Tendsto (fun v ↦ iterLadderOp j
          (fun u ↦ truncatedDist 1 μ (fun n y ↦ mN n y t) (fun n _ ↦ mbar n) x u) v *
            normProbHermite (1 - (j + 1)) v) atBot (𝓝 0)) ∧
      (∀ t ∈ Set.Ioi (0 : ℝ), ∀ x ∈ I,
        AEStronglyMeasurable (iterLadderOp 1
          (fun v ↦ truncatedDist 1 μ (fun n y ↦ mN n y t) (fun n _ ↦ mbar n) x v)) volume) ∧
      (∀ t ∈ Set.Ioi (0 : ℝ), ∀ x ∈ I,
        Integrable (fun v ↦ iterLadderOp 1
          (fun u ↦ truncatedDist 1 μ (fun n y ↦ mN n y t) (fun n _ ↦ mbar n) x u) v ^ 2 *
            invGaussianWeight v) volume) ∧
      (∀ t ∈ Set.Ioi (0 : ℝ), AEStronglyMeasurable (fun x ↦ mN 1 x t) (volume.restrict I)) ∧
      (∀ t ∈ Set.Ioi (0 : ℝ), IntegrableOn (fun x ↦ mN 1 x t ^ 2) I) ∧
      (∀ t ∈ Set.Ioi (0 : ℝ), IntegrableOn (fun x ↦ weightedVelNormSq (iterLadderOp 1
        (fun v ↦ truncatedDist 1 μ (fun n y ↦ mN n y t) (fun n _ ↦ mbar n) x v))) I) ∧
      IntegrableOn (fun t ↦ Real.exp (-(1 : ℂ).re * t) *
        weightedSpatialVelNorm I (fun x ↦ iterLadderOp 1
          (fun v ↦ truncatedDist 1 μ (fun n y ↦ mN n y t) (fun n _ ↦ mbar n) x v)))
        (Set.Ioi 0) ∧
      0 < ‖timeLaplace (fun t ↦ spaceFourierOn I (fun x ↦ (Hmom x t : ℂ)) 1) 1 -
          timeLaplace (fun t ↦ spaceFourierOn I (fun x ↦ (HVP x t : ℂ)) 1) 1‖ ∧
      0 < ((2 * Real.pi) ^ ((1 : ℝ) / 4) / (c₀ * (1 : ℂ).re) *
          Real.sqrt (volume.real I) * ((1 : ℕ) : ℝ) ^ (((1 : ℕ) : ℝ) / 2)) *
          (Real.sqrt ((1 : ℕ) + 1) / ((1 : ℕ) : ℝ) ^ (((1 : ℕ) : ℝ) / 2)) *
          ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(1 : ℂ).re * t) *
            weightedSpatialVelNorm I (fun x ↦ iterLadderOp 1
              (fun v ↦ truncatedDist 1 μ (fun n y ↦ mN n y t) (fun n _ ↦ mbar n) x v)) ∧
      ‖timeLaplace (fun t ↦ spaceFourierOn I (fun x ↦ (Hmom x t : ℂ)) 1) 1 -
          timeLaplace (fun t ↦ spaceFourierOn I (fun x ↦ (HVP x t : ℂ)) 1) 1‖ ≤
        ((2 * Real.pi) ^ ((1 : ℝ) / 4) / (c₀ * (1 : ℂ).re) *
            Real.sqrt (volume.real I) * ((1 : ℕ) : ℝ) ^ (((1 : ℕ) : ℝ) / 2)) *
          (Real.sqrt ((1 : ℕ) + 1) / ((1 : ℕ) : ℝ) ^ (((1 : ℕ) : ℝ) / 2)) *
          ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(1 : ℂ).re * t) *
            weightedSpatialVelNorm I (fun x ↦ iterLadderOp 1
              (fun v ↦ truncatedDist 1 μ (fun n y ↦ mN n y t) (fun n _ ↦ mbar n) x v)) := by
  let I : Set ℝ := Set.Ioc 0 (2 * Real.pi)
  let μ : ℝ → ℝ := fun v ↦ Real.exp (-(v ^ 2 / 2)) / Real.sqrt (2 * Real.pi)
  let mbar : ℕ → ℝ := fun n ↦ hermiteMoment n μ
  let c₀ : ℝ := (timeLaplace (fun t ↦ hatUKernel μ 1 t) 1).re
  let mN : ℕ → ℝ → ℝ → ℝ := fun n x t ↦
    if n = 0 then mbar 0 else if n = 1 then Real.exp (-t) * Real.cos x else 0
  let δρF : ℝ → ℝ → ℝ := fun x t ↦ Real.exp (-t) * Real.cos x
  let HVP : ℝ → ℝ → ℝ := fun x t ↦ -Real.exp (-t) * Real.sin x
  let U₀ : ℂ := timeLaplace (fun t ↦ hatUKernel (truncatedEquilibrium 1 mbar) 1 t) 1
  let M₁ : ℂ := timeLaplace (fun t ↦ spaceFourierOn I (fun x ↦ (mN 1 x t : ℂ)) 1) 1
  let H₂ : ℂ :=
    timeLaplace (fun t ↦ spaceFourier (fun v ↦ (hermiteBasisFn 2 v : ℂ)) ((1 : ℝ) * t)) 1
  let W : ℂ := (Real.sqrt 2 / U₀) * M₁ * H₂
  let Hmom : ℝ → ℝ → ℝ := fun x t ↦
    HVP x t + 2 * Real.exp (-t) * ((W.re / Real.pi) * Real.cos x - (W.im / Real.pi) * Real.sin x)
  have hI_meas : MeasurableSet I := measurableSet_Ioc
  have hI_fin : volume I ≠ ⊤ := measure_Ioc_lt_top.ne
  have hc4_sq : Real.sqrt (Real.sqrt (2 * Real.pi)) * Real.sqrt (Real.sqrt (2 * Real.pi)) =
      Real.sqrt (2 * Real.pi) := Real.mul_self_sqrt (Real.sqrt_nonneg _)
  have hμ_h0 : ∀ v : ℝ,
      μ v = (Real.sqrt (Real.sqrt (2 * Real.pi)))⁻¹ * hermiteBasisFn 0 v := fun v ↦ by
    rw [hermiteBasisFn_def, normProbHermite_def, probHermite_zero, hermiteNormConst_def]
    simp only [Nat.factorial_zero, Nat.cast_one, one_mul, one_div]
    dsimp only [μ]
    rw [div_eq_mul_inv, ← hc4_sq]
    simp only [← sq, Real.sqrt_sq (Real.sqrt_nonneg _)]
    ring
  have hmbar_eq : ∀ n : ℕ, mbar n =
      if n = 0 then (Real.sqrt (Real.sqrt (2 * Real.pi)))⁻¹ else 0 := by
    intro n
    dsimp only [mbar]; rw [hermiteMoment_def]
    have hrew : (fun v : ℝ ↦ μ v * normProbHermite n v) = fun v : ℝ ↦
        (Real.sqrt (Real.sqrt (2 * Real.pi)))⁻¹ *
          (normProbHermite 0 v * normProbHermite n v * Real.exp (-(v ^ 2 / 2))) := by
      ext v; rw [hμ_h0 v, hermiteBasisFn_def]; ring
    rw [hrew, integral_const_mul, integral_normProbHermite_mul_gaussian]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [hn, hn.symm]
  have htrunc_eq : truncatedEquilibrium 1 mbar = μ := by
    ext v; rw [truncatedEquilibrium_def, Finset.sum_range_one]; simp [hmbar_eq 0, hμ_h0 v]
  have hc₀_pos : 0 < c₀ := timeLaplace_hatUKernel_gaussian_pos
  have hc₀_le : c₀ ≤ ‖U₀‖ := by
    dsimp only [c₀, U₀]; rw [htrunc_eq]; exact Complex.re_le_norm _
  have hU₀_ne : U₀ ≠ 0 := fun h0 ↦ by have := hc₀_le; rw [h0, norm_zero] at this; linarith
  have hL_δρF : timeLaplace (fun t ↦ spaceFourierOn I (fun x ↦ (δρF x t : ℂ)) 1) 1 =
      (Real.pi / 2 : ℂ) := by
    have hsf : ∀ t : ℝ,
        spaceFourierOn I (fun x ↦ (δρF x t : ℂ)) 1 = (Real.pi : ℂ) * (Real.exp (-t) : ℂ) := by
      intro t
      have h := spaceFourierOn_Ioc_two_pi_trig (Real.exp (-t)) 0
      have hrew : (fun x : ℝ ↦ (δρF x t : ℂ)) =
          fun x : ℝ ↦ ((Real.exp (-t) * Real.cos x + 0 * Real.sin x : ℝ) : ℂ) := by
        ext x; dsimp only [δρF]; ring_nf
      rw [show I = Set.Ioc 0 (2 * Real.pi) from rfl, hrew, h]; push_cast; ring
    simp_rw [hsf]; rw [timeLaplace_const_mul_exp_neg]; ring
  have hL_mN1 : M₁ = (Real.pi / 2 : ℂ) := by
    dsimp only [M₁]; have heq : (fun x t ↦ mN 1 x t) = δρF := by ext x t; simp [mN, δρF]
    simpa only [heq] using hL_δρF
  have hL_HVP : timeLaplace (fun t ↦ spaceFourierOn I (fun x ↦ (HVP x t : ℂ)) 1) 1 =
      Complex.I * (Real.pi / 2 : ℂ) := by
    have hsf : ∀ t : ℝ, spaceFourierOn I (fun x ↦ (HVP x t : ℂ)) 1 =
        (Complex.I * Real.pi) * (Real.exp (-t) : ℂ) := by
      intro t
      have h := spaceFourierOn_Ioc_two_pi_trig 0 (-Real.exp (-t))
      have hrew : (fun x : ℝ ↦ (HVP x t : ℂ)) =
          fun x : ℝ ↦ ((0 * Real.cos x + -Real.exp (-t) * Real.sin x : ℝ) : ℂ) := by
        ext x; dsimp only [HVP]; ring_nf
      rw [show I = Set.Ioc 0 (2 * Real.pi) from rfl, hrew, h]; push_cast; ring
    simp_rw [hsf]; rw [timeLaplace_const_mul_exp_neg]; ring
  have hL_Hmom : timeLaplace (fun t ↦ spaceFourierOn I (fun x ↦ (Hmom x t : ℂ)) 1) 1 =
      Complex.I * (Real.pi / 2 : ℂ) + W := by
    have hsf : ∀ t : ℝ, spaceFourierOn I (fun x ↦ (Hmom x t : ℂ)) 1 =
        (Complex.I * Real.pi + 2 * W) * (Real.exp (-t) : ℂ) := by
      intro t
      have h := spaceFourierOn_Ioc_two_pi_trig
        (2 * Real.exp (-t) * (W.re / Real.pi))
        (-Real.exp (-t) - 2 * Real.exp (-t) * (W.im / Real.pi))
      have hrew : (fun x : ℝ ↦ (Hmom x t : ℂ)) = fun x : ℝ ↦
          ((2 * Real.exp (-t) * (W.re / Real.pi) * Real.cos x +
            (-Real.exp (-t) - 2 * Real.exp (-t) * (W.im / Real.pi)) * Real.sin x : ℝ) : ℂ) := by
        ext x; dsimp only [Hmom, HVP]; push_cast; ring
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      rw [show I = Set.Ioc 0 (2 * Real.pi) from rfl, hrew, h]
      conv_rhs => rw [← Complex.re_add_im W]
      push_cast; field_simp [hpi]; ring
    simp_rw [hsf]; rw [timeLaplace_const_mul_exp_neg]; ring
  have hvp_ctrl :
      Complex.I * (1 : ℝ) * timeLaplace (fun t ↦ spaceFourierOn I (fun x ↦ (HVP x t : ℂ)) 1) 1 =
        -timeLaplace (fun t ↦ spaceFourierOn I (fun x ↦ (δρF x t : ℂ)) 1) 1 := by
    rw [hL_HVP, hL_δρF]; push_cast; rw [mul_one, ← mul_assoc, Complex.I_mul_I]; ring
  have hmom_ctrl :
      Complex.I * (1 : ℝ) * timeLaplace (fun t ↦ spaceFourierOn I (fun x ↦ (Hmom x t : ℂ)) 1) 1 =
        -timeLaplace (fun t ↦ spaceFourierOn I (fun x ↦ (δρF x t : ℂ)) 1) 1 +
          (Complex.I * (1 : ℝ) * Real.sqrt ((1 : ℕ) + 1) / U₀) * M₁ * H₂ := by
    rw [hL_Hmom, hL_δρF, show Complex.I * ((1 : ℝ) : ℂ) = Complex.I by simp, mul_add,
      ← mul_assoc, Complex.I_mul_I]
    dsimp only [W]; push_cast; ring
  have hf_eq : ∀ x t v : ℝ,
      truncatedDist 1 μ (fun n y ↦ mN n y t) (fun n _ ↦ mbar n) x v =
        μ v + mN 1 x t * hermiteBasisFn 1 v := fun x t v ↦ by
    rw [truncatedDist_def, Finset.sum_range_succ, Finset.sum_range_one]; simp [mN, hmbar_eq 1]
  have hμ_int : Integrable (fun v ↦ μ v * normProbHermite 1 v) volume := by
    have hrew : (fun v ↦ μ v * normProbHermite 1 v) = fun v ↦
        (Real.sqrt (2 * Real.pi) * Real.sqrt (hermiteNormConst 1))⁻¹ *
          (v ^ 1 * Real.exp (-(v ^ 2 / 2))) := by
      ext v; rw [normProbHermite_def, probHermite_one]
      dsimp only [μ]; simp only [pow_one]; ring
    rw [hrew]; exact (integrable_pow_mul_exp_neg_half_sq 1).const_mul _
  have hA1 : ∀ x t v : ℝ,
      iterLadderOp 1 (fun u ↦ truncatedDist 1 μ (fun n y ↦ mN n y t) (fun n _ ↦ mbar n) x u) v =
        mN 1 x t * hermiteBasisFn 0 v := fun x t v ↦ by
    have hfn : (fun u ↦ truncatedDist 1 μ (fun n y ↦ mN n y t) (fun n _ ↦ mbar n) x u) =
        fun u ↦ μ u + mN 1 x t * hermiteBasisFn 1 u := funext (hf_eq x t)
    rw [iterLadderOp_succ, iterLadderOp_zero, hfn, ladderOp_def]
    have hμ_d : HasDerivAt μ (-v * μ v) v := by
      have hp : HasDerivAt (fun u : ℝ ↦ -(u ^ 2 / 2)) (-v) v := by
        simpa using ((hasDerivAt_pow 2 v).div_const 2).fun_neg
      exact ((HasDerivAt.exp hp).div_const (Real.sqrt (2 * Real.pi))).congr_deriv
        (by dsimp only [μ]; ring)
    have hcomb := hμ_d.fun_add ((hasDerivAt_hermiteBasisFn 1 v).const_mul (mN 1 x t))
    rw [hcomb.deriv]
    have hmul1 := mul_hermiteBasisFn 1 v
    norm_num at hmul1 ⊢
    calc
      -(v * μ v) + -(mN 1 x t * (Real.sqrt 2 * hermiteBasisFn 2 v)) +
          v * (μ v + mN 1 x t * hermiteBasisFn 1 v)
          = mN 1 x t * (v * hermiteBasisFn 1 v) -
              mN 1 x t * (Real.sqrt 2 * hermiteBasisFn 2 v) := by ring
      _ = mN 1 x t * hermiteBasisFn 0 v := by rw [hmul1]; ring
  have hdiff : ∀ t ∈ Set.Ioi (0 : ℝ), ∀ x ∈ I, ∀ j < (1 : ℕ), Differentiable ℝ (iterLadderOp j
      (fun v ↦ truncatedDist 1 μ (fun n y ↦ mN n y t) (fun n _ ↦ mbar n) x v)) := by
    intro t _ x _ j hj; rw [Nat.lt_one_iff.mp hj, iterLadderOp_zero]
    have hfn : (fun v ↦ truncatedDist 1 μ (fun n y ↦ mN n y t) (fun n _ ↦ mbar n) x v) =
        fun v ↦ μ v + mN 1 x t * hermiteBasisFn 1 v := funext (hf_eq x t)
    rw [hfn]; intro v
    exact (((((differentiableAt_id.pow 2).div_const 2).fun_neg).exp).div_const _).fun_add
      ((differentiable_hermiteBasisFn 1 v).const_mul _)
  have hint₀ : ∀ t ∈ Set.Ioi (0 : ℝ), ∀ x ∈ I, ∀ j < (1 : ℕ), Integrable (fun v ↦ iterLadderOp j
      (fun u ↦ truncatedDist 1 μ (fun n y ↦ mN n y t) (fun n _ ↦ mbar n) x u) v *
        normProbHermite (1 - j) v) volume := by
    intro t _ x _ j hj; rw [Nat.lt_one_iff.mp hj, iterLadderOp_zero, Nat.sub_zero]
    have hrew : (fun v ↦ truncatedDist 1 μ (fun n y ↦ mN n y t) (fun n _ ↦ mbar n) x v *
        normProbHermite 1 v) = fun v ↦
        μ v * normProbHermite 1 v + (mN 1 x t * (Real.sqrt (hermiteNormConst 1))⁻¹ ^ 2) *
          (v ^ 2 * Real.exp (-(v ^ 2 / 2))) := by
      ext v; rw [hf_eq, add_mul, hermiteBasisFn_def, normProbHermite_def, probHermite_one]; ring
    rw [hrew]; exact hμ_int.add ((integrable_pow_mul_exp_neg_half_sq 2).const_mul _)
  have hint₁ : ∀ t ∈ Set.Ioi (0 : ℝ), ∀ x ∈ I, ∀ j < (1 : ℕ),
      Integrable (fun v ↦ iterLadderOp (j + 1)
        (fun u ↦ truncatedDist 1 μ (fun n y ↦ mN n y t) (fun n _ ↦ mbar n) x u) v *
          normProbHermite (1 - (j + 1)) v) volume := by
    intro t _ x _ j hj; rw [Nat.lt_one_iff.mp hj, zero_add, Nat.sub_self]
    have hrew : (fun v ↦ iterLadderOp 1
        (fun u ↦ truncatedDist 1 μ (fun n y ↦ mN n y t) (fun n _ ↦ mbar n) x u) v *
          normProbHermite 0 v) = fun v ↦
        (mN 1 x t / (Real.sqrt (hermiteNormConst 0) * Real.sqrt (hermiteNormConst 0))) *
          (v ^ 0 * Real.exp (-(v ^ 2 / 2))) := by
      ext v; rw [hA1, hermiteBasisFn_def, normProbHermite_def, probHermite_zero]
      simp only [pow_zero, one_mul]; ring
    rw [hrew]; exact (integrable_pow_mul_exp_neg_half_sq 0).const_mul _
  have htb : ∀ t ∈ Set.Ioi (0 : ℝ), ∀ x ∈ I, ∀ j < (1 : ℕ),
      Tendsto (fun v ↦ iterLadderOp j
        (fun u ↦ truncatedDist 1 μ (fun n y ↦ mN n y t) (fun n _ ↦ mbar n) x u) v *
          normProbHermite (1 - (j + 1)) v) atTop (𝓝 0) ∧
      Tendsto (fun v ↦ iterLadderOp j
        (fun u ↦ truncatedDist 1 μ (fun n y ↦ mN n y t) (fun n _ ↦ mbar n) x u) v *
          normProbHermite (1 - (j + 1)) v) atBot (𝓝 0) := by
    intro t _ x _ j hj; rw [Nat.lt_one_iff.mp hj, zero_add, Nat.sub_self, iterLadderOp_zero]
    let a : ℝ := (Real.sqrt (2 * Real.pi) * Real.sqrt (hermiteNormConst 0))⁻¹
    let b : ℝ := mN 1 x t / (Real.sqrt (hermiteNormConst 1) * Real.sqrt (hermiteNormConst 0))
    have hrew : (fun v ↦ truncatedDist 1 μ (fun n y ↦ mN n y t) (fun n _ ↦ mbar n) x v *
        normProbHermite 0 v) = fun v ↦
        a * (v ^ 0 * Real.exp (-(v ^ 2 / 2))) + b * (v ^ 1 * Real.exp (-(v ^ 2 / 2))) := by
      ext v; rw [hf_eq, hermiteBasisFn_def, normProbHermite_def, normProbHermite_def,
        probHermite_zero, probHermite_one]
      dsimp only [μ, a, b]; simp only [pow_zero, pow_one]; ring
    rw [hrew]
    have h0 := tendsto_pow_mul_exp_neg_half_sq 0
    have h1 := tendsto_pow_mul_exp_neg_half_sq 1
    exact ⟨by simpa using (h0.1.const_mul a).add (h1.1.const_mul b),
      by simpa using (h0.2.const_mul a).add (h1.2.const_mul b)⟩
  have hAk_meas : ∀ t ∈ Set.Ioi (0 : ℝ), ∀ x ∈ I, AEStronglyMeasurable (iterLadderOp 1
      (fun v ↦ truncatedDist 1 μ (fun n y ↦ mN n y t) (fun n _ ↦ mbar n) x v)) volume := by
    intro t _ x _
    have hfn : iterLadderOp 1
        (fun v ↦ truncatedDist 1 μ (fun n y ↦ mN n y t) (fun n _ ↦ mbar n) x v) =
        fun v ↦ mN 1 x t * hermiteBasisFn 0 v := funext (hA1 x t)
    rw [hfn]; exact ((integrable_hermiteBasisFn 0).const_mul _).aestronglyMeasurable
  have hAk_int : ∀ t ∈ Set.Ioi (0 : ℝ), ∀ x ∈ I, Integrable (fun v ↦ iterLadderOp 1
      (fun u ↦ truncatedDist 1 μ (fun n y ↦ mN n y t) (fun n _ ↦ mbar n) x u) v ^ 2 *
        invGaussianWeight v) volume := by
    intro t _ x _
    have hrew : (fun v ↦ iterLadderOp 1
        (fun u ↦ truncatedDist 1 μ (fun n y ↦ mN n y t) (fun n _ ↦ mbar n) x u) v ^ 2 *
          invGaussianWeight v) = fun v ↦
        (mN 1 x t ^ 2 / hermiteNormConst 0) * (v ^ 0 * Real.exp (-(v ^ 2 / 2))) := by
      ext v
      rw [hA1, hermiteBasisFn_def, normProbHermite_def, probHermite_zero, invGaussianWeight_def]
      have hexp :
          Real.exp (-(v ^ 2 / 2)) ^ 2 * Real.exp (v ^ 2 / 2) = Real.exp (-(v ^ 2 / 2)) := by
        rw [sq, mul_assoc, ← Real.exp_add]; simp
      calc
        (mN 1 x t * (1 / Real.sqrt (hermiteNormConst 0) * Real.exp (-(v ^ 2 / 2)))) ^ 2 *
            Real.exp (v ^ 2 / 2)
            = mN 1 x t ^ 2 / Real.sqrt (hermiteNormConst 0) ^ 2 *
                (Real.exp (-(v ^ 2 / 2)) ^ 2 * Real.exp (v ^ 2 / 2)) := by ring
        _ = mN 1 x t ^ 2 / hermiteNormConst 0 * (v ^ 0 * Real.exp (-(v ^ 2 / 2))) := by
              rw [Real.sq_sqrt (hermiteNormConst_pos 0).le, hexp, pow_zero, one_mul]
    rw [hrew]; exact (integrable_pow_mul_exp_neg_half_sq 0).const_mul _
  have hmN_x_meas : ∀ t ∈ Set.Ioi (0 : ℝ),
      AEStronglyMeasurable (fun x ↦ mN 1 x t) (volume.restrict I) := fun t _ ↦
    (by dsimp only [mN]; simp only [one_ne_zero, ↓reduceIte]; fun_prop :
      Continuous fun x ↦ mN 1 x t).aestronglyMeasurable
  have hmN_x_sq : ∀ t ∈ Set.Ioi (0 : ℝ), IntegrableOn (fun x ↦ mN 1 x t ^ 2) I := fun t _ ↦
    ((by dsimp only [mN]; simp only [one_ne_zero, ↓reduceIte]; fun_prop :
      Continuous fun x ↦ mN 1 x t ^ 2).continuousOn.integrableOn_Icc).mono_set
      Set.Ioc_subset_Icc_self
  have hwnorm_eq : ∀ x t : ℝ, weightedVelNormSq (iterLadderOp 1
      (fun v ↦ truncatedDist 1 μ (fun n y ↦ mN n y t) (fun n _ ↦ mbar n) x v)) =
      mN 1 x t ^ 2 := by
    intro x t; rw [weightedVelNormSq_def]
    have hrew : (fun v : ℝ ↦ iterLadderOp 1
        (fun u ↦ truncatedDist 1 μ (fun n y ↦ mN n y t) (fun n _ ↦ mbar n) x u) v ^ 2 *
          invGaussianWeight v) = fun v : ℝ ↦
        mN 1 x t ^ 2 * (hermiteBasisFn 0 v * hermiteBasisFn 0 v * invGaussianWeight v) := by
      ext v; rw [hA1]; ring
    rw [hrew, integral_const_mul, integral_hermiteBasisFn_mul_weighted]; simp
  have hAk_x_int : ∀ t ∈ Set.Ioi (0 : ℝ), IntegrableOn (fun x ↦ weightedVelNormSq (iterLadderOp 1
      (fun v ↦ truncatedDist 1 μ (fun n y ↦ mN n y t) (fun n _ ↦ mbar n) x v))) I := by
    intro t ht; simp_rw [hwnorm_eq]; exact hmN_x_sq t ht
  have hw_spatial : ∀ t : ℝ,
      weightedSpatialVelNorm I (fun x ↦ iterLadderOp 1
        (fun v ↦ truncatedDist 1 μ (fun n y ↦ mN n y t) (fun n _ ↦ mbar n) x v)) =
      Real.exp (-t) * Real.sqrt Real.pi := by
    intro t; rw [weightedSpatialVelNorm_def]; simp_rw [hwnorm_eq]
    have hrew : (fun x : ℝ ↦ mN 1 x t ^ 2) = fun x : ℝ ↦ Real.exp (-t) ^ 2 * Real.cos x ^ 2 := by
      ext x; simp [mN]; ring
    rw [hrew, integral_const_mul, integral_Ioc_two_pi_trig_prods.1,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le]
  have hrhs_rew : (fun t : ℝ ↦ Real.exp (-(1 : ℂ).re * t) *
      weightedSpatialVelNorm I (fun x ↦ iterLadderOp 1
        (fun v ↦ truncatedDist 1 μ (fun n y ↦ mN n y t) (fun n _ ↦ mbar n) x v))) =
      fun t : ℝ ↦ Real.sqrt Real.pi * Real.exp ((-2 : ℝ) * t) := by
    ext t; rw [hw_spatial t, Complex.one_re, ← mul_assoc, ← Real.exp_add]; ring_nf
  have hrhs_t_int : IntegrableOn (fun t ↦ Real.exp (-(1 : ℂ).re * t) *
      weightedSpatialVelNorm I (fun x ↦ iterLadderOp 1
        (fun v ↦ truncatedDist 1 μ (fun n y ↦ mN n y t) (fun n _ ↦ mbar n) x v)))
      (Set.Ioi 0) := by
    rw [hrhs_rew]; exact (integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0).const_mul _
  have hdiff_pos : 0 <
      ‖timeLaplace (fun t ↦ spaceFourierOn I (fun x ↦ (Hmom x t : ℂ)) 1) 1 -
        timeLaplace (fun t ↦ spaceFourierOn I (fun x ↦ (HVP x t : ℂ)) 1) 1‖ := by
    rw [hL_Hmom, hL_HVP, add_sub_cancel_left, norm_pos_iff]
    have hM₁_ne : M₁ ≠ 0 := by
      rw [hL_mN1]; exact div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (by norm_num)
    exact mul_ne_zero (mul_ne_zero
      (div_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne') hU₀_ne)
      hM₁_ne) timeLaplace_hermite2_ne_zero
  have hrhs_pos : 0 < ((2 * Real.pi) ^ ((1 : ℝ) / 4) / (c₀ * (1 : ℂ).re) *
      Real.sqrt (volume.real I) * ((1 : ℕ) : ℝ) ^ (((1 : ℕ) : ℝ) / 2)) *
      (Real.sqrt ((1 : ℕ) + 1) / ((1 : ℕ) : ℝ) ^ (((1 : ℕ) : ℝ) / 2)) *
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(1 : ℂ).re * t) *
        weightedSpatialVelNorm I (fun x ↦ iterLadderOp 1
          (fun v ↦ truncatedDist 1 μ (fun n y ↦ mN n y t) (fun n _ ↦ mbar n) x v)) := by
    have hint_val : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(1 : ℂ).re * t) *
        weightedSpatialVelNorm I (fun x ↦ iterLadderOp 1
          (fun v ↦ truncatedDist 1 μ (fun n y ↦ mN n y t) (fun n _ ↦ mbar n) x v)) =
        Real.sqrt Real.pi / 2 := by
      rw [hrhs_rew, integral_const_mul, integral_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0,
        mul_zero, Real.exp_zero]; ring
    have hvol : volume.real I = 2 * Real.pi := by
      dsimp only [I]; rw [Real.volume_real_Ioc, sub_zero, max_eq_left (by positivity)]
    rw [hint_val, hvol, Complex.one_re]; positivity
  have hbound := control_field_diff_bound (N := 1) (k := 1) (le_refl 1) (le_refl 1)
    hI_meas hI_fin one_ne_zero (by simp : (0 : ℝ) < (1 : ℂ).re) hc₀_pos hvp_ctrl hmom_ctrl hc₀_le
    hμ_int rfl hdiff hint₀ hint₁ (fun t ht x hx j hj ↦ (htb t ht x hx j hj).1)
    (fun t ht x hx j hj ↦ (htb t ht x hx j hj).2) hAk_meas hAk_int hmN_x_meas hmN_x_sq
    hAk_x_int hrhs_t_int
  exact ⟨I, c₀, μ, mbar, mN, δρF, HVP, Hmom, hI_meas, hI_fin, hc₀_pos, hvp_ctrl, hmom_ctrl,
    hc₀_le, hμ_int, rfl, hdiff, hint₀, hint₁, (fun t ht x hx j hj ↦ (htb t ht x hx j hj).1),
    (fun t ht x hx j hj ↦ (htb t ht x hx j hj).2), hAk_meas, hAk_int, hmN_x_meas, hmN_x_sq,
    hAk_x_int, hrhs_t_int, hdiff_pos, hrhs_pos, hbound⟩

end Papers.arxiv_2508_18412
