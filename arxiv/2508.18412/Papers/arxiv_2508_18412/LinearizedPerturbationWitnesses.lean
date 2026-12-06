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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2508_18412.LinearizedPerturbation
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Joint Non-Vacuity Witnesses for Linearized Density Perturbation Formulas

This module proves positivity of the Laplace-transformed Gaussian response kernel and constructs
joint non-vacuity witnesses inhabiting every hypothesis and conclusion of
`vp_linearized_perturb_of_pde` and `truncated_kinetic_linearized_perturb_of_pde`
(`main_v1.tex`, lines 640–663 of `arXiv:2508.18412v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2508_18412.timeLaplace_hatUKernel_gaussian_pos`: positivity of the real part
  of the Laplace-transformed response kernel for the standard unit Gaussian equilibrium.
- `Papers.arxiv_2508_18412.exists_joint_vp_pde_witness`: joint satisfiability witness
  inhabiting every hypothesis and the conclusion of `vp_linearized_perturb_of_pde` with nonzero
  self-field and control.
- `Papers.arxiv_2508_18412.exists_joint_truncated_kinetic_pde_witness`: joint satisfiability
  witness inhabiting every hypothesis and the conclusion of
  `truncated_kinetic_linearized_perturb_of_pde` with nonzero moment source, self-field, and
  control.

## Source correspondence

- Linearized Vlasov–Poisson density perturbation (`eq:vp linearized perturb`,
  `main_v1.tex:641–643`): `exists_joint_vp_pde_witness`.
- Linearized truncated kinetic density perturbation (`eq:truncated kinetic linearized perturb`,
  `main_v1.tex:654–659`): `exists_joint_truncated_kinetic_pde_witness`.
-/

public section

namespace Papers.arxiv_2508_18412

open MeasureTheory Filter Topology Real Complex

private lemma integrable_ofReal_mul_fourier_exp {f : ℝ → ℝ} (hf : Integrable f volume) (ξ : ℝ) :
    Integrable (fun x : ℝ ↦ (f x : ℂ) * Complex.exp (-Complex.I * ξ * x)) volume := by
  refine (Complex.ofRealCLM.integrable_comp hf).norm.mono' ?_
    (Filter.Eventually.of_forall fun x ↦ ?_)
  · exact (Complex.ofRealCLM.integrable_comp hf).aestronglyMeasurable.mul
      (by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (-Complex.I * ξ * x)).aestronglyMeasurable
  · have harg : ‖Complex.exp (-Complex.I * ↑ξ * ↑x)‖ = 1 := by rw [Complex.norm_exp]; simp
    rw [norm_mul, harg, mul_one]
    exact le_rfl

private lemma integrable_pow_mul_exp_neg_half_sq (d : ℕ) :
    Integrable (fun v : ℝ ↦ v ^ d * Real.exp (-(v ^ 2 / 2))) volume := by
  have hd_gt : (-1 : ℝ) < (d : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have hrpow : Integrable (fun v : ℝ ↦ v ^ (d : ℝ) * Real.exp (-(1 / 2) * v ^ 2)) volume :=
    integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2) hd_gt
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
      (MeasureTheory.Integrable.const_mul hneg ((-1 : ℝ) ^ d))
      (fun v _ ↦ ?_) measurableSet_Iio
    dsimp only [Function.comp_apply]
    have h1 : (-1 : ℝ) ^ d * (-v) ^ d = v ^ d := by rw [← mul_pow]; simp
    rw [show (-v) ^ 2 / 2 = v ^ 2 / 2 by ring, ← mul_assoc, h1]
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact (hIio.congr_set_ae Iio_ae_eq_Iic.symm).union hIoi

private lemma integrable_shear_mul {φ ψ : ℝ → ℝ} (hφ_cont : Continuous φ)
    (hφ_int : Integrable φ volume) (hψ_cont : Continuous ψ) (hψ_int : Integrable ψ volume)
    (t : ℝ) :
    Integrable (Function.uncurry fun x v : ℝ ↦ φ (x - v * t) * ψ v) (volume.prod volume) := by
  let G : ℝ × ℝ → ℝ := fun q ↦ φ (q.2 - q.1 * t) * ψ q.1
  have hG_meas : AEStronglyMeasurable G (volume.prod volume) :=
    ((hφ_cont.comp (continuous_snd.sub (continuous_fst.mul continuous_const))).mul
      (hψ_cont.comp continuous_fst)).aestronglyMeasurable
  have hG_int : Integrable G (volume.prod volume) := by
    refine (integrable_prod_iff hG_meas).2 ⟨?_, ?_⟩
    · exact Filter.Eventually.of_forall fun v ↦ (hφ_int.comp_sub_right (v * t)).mul_const (ψ v)
    · have hrew : (fun v : ℝ ↦ ∫ x : ℝ, ‖G (v, x)‖) =
          fun v : ℝ ↦ (∫ u : ℝ, ‖φ u‖) * ‖ψ v‖ := by
        ext v
        simp only [G, norm_mul, integral_mul_const]
        rw [integral_sub_right_eq_self (fun u : ℝ ↦ ‖φ u‖) (v * t)]
      rw [hrew]
      exact hψ_int.norm.const_mul _
  have hswap := ((Measure.measurePreserving_swap (μ := volume) (ν := volume)).integrable_comp_emb
    (MeasurableEquiv.prodComm : ℝ × ℝ ≃ᵐ ℝ × ℝ).measurableEmbedding).2 hG_int
  exact hswap.congr (Filter.Eventually.of_forall fun _ ↦ rfl)

private lemma spaceFourier_gaussian_std (ω : ℝ) :
    spaceFourier (fun v : ℝ ↦
        ((Real.exp (-(v ^ 2 / 2)) / Real.sqrt (2 * Real.pi) : ℝ) : ℂ)) ω =
      Complex.exp (-(ω ^ 2 / 2 : ℝ)) := by
  let c4 : ℝ := Real.sqrt (Real.sqrt (2 * Real.pi))
  have hc4_pos : 0 < c4 := by positivity
  have hrew : (fun v : ℝ ↦ ((Real.exp (-(v ^ 2 / 2)) / Real.sqrt (2 * Real.pi) : ℝ) : ℂ)) =
      fun v : ℝ ↦ (c4⁻¹ : ℂ) * (hermiteBasisFn 0 v : ℂ) := by
    ext v
    rw [hermiteBasisFn_def, normProbHermite_def, probHermite_zero, hermiteNormConst_def]
    simp only [Nat.factorial_zero, Nat.cast_one, one_mul, one_div]
    push_cast
    have hc4_sq : (c4 : ℂ) * (c4 : ℂ) = (Real.sqrt (2 * Real.pi) : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (Real.sqrt_nonneg (2 * Real.pi))
    have hne : (Real.sqrt (Real.sqrt (2 * Real.pi)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hc4_pos.ne'
    rw [← hc4_sq]
    dsimp only [c4]
    field_simp [hne]
  have hconst : (c4⁻¹ : ℂ) * (2 * Real.pi : ℂ) ^ ((1 : ℂ) / 4) = 1 := by
    have hpos : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    have hc4_eq : c4 = (2 * Real.pi) ^ ((1 : ℝ) / 4) := by
      dsimp only [c4]
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hpos]
      norm_num
    rw [hc4_eq, show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      show ((1 : ℂ) / 4) = ((1 / 4 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow hpos]
    exact inv_mul_cancel₀
      (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by positivity) _).ne')
  rw [hrew, spaceFourier_def]
  have hpull : (fun v : ℝ ↦ (c4⁻¹ : ℂ) * (hermiteBasisFn 0 v : ℂ) *
        Complex.exp (-Complex.I * ω * v)) =
      fun v : ℝ ↦ (c4⁻¹ : ℂ) * ((hermiteBasisFn 0 v : ℂ) *
        Complex.exp (-Complex.I * ω * v)) := by
    ext v; ring
  rw [hpull, integral_const_mul, ← spaceFourier_def, spaceFourier_hermiteBasisFn_zero ω,
    ← mul_assoc, hconst, one_mul]

private lemma spaceFourier_macroDensity_shear {φ ψ : ℝ → ℝ}
    (hφ_cont : Continuous φ) (hφ_int : Integrable φ volume)
    (hψ_cont : Continuous ψ) (hψ_int : Integrable ψ volume) (ω t : ℝ) :
    spaceFourier (fun x ↦ ((macroDensity (fun v ↦ φ (x - v * t) * ψ v) : ℝ) : ℂ)) ω =
      spaceFourier (fun x ↦ (φ x : ℂ)) ω * spaceFourier (fun v ↦ (ψ v : ℂ)) (t * ω) := by
  rw [spaceFourier_macroDensity_swap (integrable_shear_mul hφ_cont hφ_int hψ_cont hψ_int t) ω]
  have hrew : (fun v : ℝ ↦ spaceFourier (fun x ↦ ((φ (x - v * t) * ψ v : ℝ) : ℂ)) ω) =
      fun v : ℝ ↦ spaceFourier (fun y ↦ (φ y : ℂ)) ω *
        ((ψ v : ℂ) * Complex.exp (-Complex.I * ↑(t * ω) * ↑v)) := by
    ext v
    rw [spaceFourier_def, spaceFourier_def]
    have hrew_x : (fun x : ℝ ↦ ((φ (x - v * t) * ψ v : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ↑ω * ↑x)) =
        fun x : ℝ ↦ ((ψ v : ℂ) * Complex.exp (-Complex.I * ↑(t * ω) * ↑v)) *
          ((φ (x - v * t) : ℂ) * Complex.exp (-Complex.I * ↑ω * ↑(x - v * t))) := by
      ext x
      have hexp : Complex.exp (-Complex.I * ↑(t * ω) * ↑v) *
          Complex.exp (-Complex.I * ↑ω * ↑(x - v * t)) =
          Complex.exp (-Complex.I * ↑ω * ↑x) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      calc
        ((φ (x - v * t) * ψ v : ℝ) : ℂ) * Complex.exp (-Complex.I * ↑ω * ↑x)
            = (ψ v : ℂ) * (φ (x - v * t) : ℂ) *
                (Complex.exp (-Complex.I * ↑(t * ω) * ↑v) *
                  Complex.exp (-Complex.I * ↑ω * ↑(x - v * t))) := by
              rw [hexp]; push_cast; ring
        _ = ((ψ v : ℂ) * Complex.exp (-Complex.I * ↑(t * ω) * ↑v)) *
              ((φ (x - v * t) : ℂ) * Complex.exp (-Complex.I * ↑ω * ↑(x - v * t))) := by ring
    rw [hrew_x, integral_const_mul, integral_sub_right_eq_self
      (fun y : ℝ ↦ (φ y : ℂ) * Complex.exp (-Complex.I * ↑ω * ↑y)) (v * t)]
    ring
  rw [hrew, integral_const_mul, ← spaceFourier_def]

private lemma integrableOn_const_mul_cexp_neg_half_sq_lap (C : ℂ) :
    IntegrableOn
      (fun t : ℝ ↦ C * Complex.exp (-(t ^ 2 / 2 : ℝ)) * Complex.exp (-(1 : ℂ) * t))
      (Set.Ioi 0) volume := by
  have hdom : IntegrableOn (fun t : ℝ ↦ ‖C‖ * Real.exp ((-1 : ℝ) * t)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).const_mul ‖C‖
  refine hdom.mono' (by fun_prop : Continuous fun t : ℝ ↦
      C * Complex.exp (-(t ^ 2 / 2 : ℝ)) * Complex.exp (-(1 : ℂ) * t)).aestronglyMeasurable.restrict
    ?_
  refine Filter.Eventually.of_forall fun t ↦ ?_
  have hexp_re : (-(1 : ℂ) * (t : ℂ)).re = (-1 : ℝ) * t := by simp
  rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re,
    hexp_re]
  have hle1 : Real.exp (-(t ^ 2 / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [sq_nonneg t])
  calc
    ‖C‖ * Real.exp (-(t ^ 2 / 2)) * Real.exp ((-1 : ℝ) * t)
        ≤ ‖C‖ * 1 * Real.exp ((-1 : ℝ) * t) := by gcongr
    _ = ‖C‖ * Real.exp ((-1 : ℝ) * t) := by ring

/-- Positivity of the real part of the Laplace-transformed response kernel for the standard
unit Gaussian equilibrium at $(\xi, s) = (1, 1)$. -/
theorem timeLaplace_hatUKernel_gaussian_pos :
    0 < (timeLaplace (fun t ↦
      hatUKernel (fun v ↦ Real.exp (-(v ^ 2 / 2)) / Real.sqrt (2 * Real.pi)) 1 t) 1).re := by
  let μ : ℝ → ℝ := fun v ↦ Real.exp (-(v ^ 2 / 2)) / Real.sqrt (2 * Real.pi)
  let φ : ℝ → ℝ := fun t ↦ t * Real.exp (-((t ^ 2 / 2) + t))
  have hrew : (fun t : ℝ ↦ hatUKernel μ 1 t * Complex.exp (-(1 : ℂ) * t)) =
      fun t : ℝ ↦ ((φ t : ℝ) : ℂ) := by
    ext t
    rw [hatUKernel_def, mul_one, spaceFourier_gaussian_std t]
    simp only [φ]
    push_cast
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  have hφ_int : IntegrableOn φ (Set.Ioi 0) volume := by
    have hdom : IntegrableOn (fun t : ℝ ↦ 2 * Real.exp (-(1 / 2 : ℝ) * t)) (Set.Ioi 0) :=
      (integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0).const_mul 2
    refine hdom.mono' (by fun_prop : Continuous φ).aestronglyMeasurable.restrict ?_
    refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_
    have ht_pos : 0 < t := ht
    have h1 : t ≤ 2 * Real.exp (t / 2) := by linarith [Real.add_one_le_exp (t / 2)]
    have h2 : Real.exp (-((t ^ 2 / 2) + t)) ≤ Real.exp (-t) :=
      Real.exp_le_exp.mpr (by linarith [sq_nonneg t])
    rw [Real.norm_of_nonneg (mul_nonneg ht_pos.le (Real.exp_pos _).le)]
    calc
      t * Real.exp (-((t ^ 2 / 2) + t))
          ≤ (2 * Real.exp (t / 2)) * Real.exp (-t) :=
            mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
      _ = 2 * Real.exp (-(1 / 2 : ℝ) * t) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hφ_pos : 0 < ∫ t in Set.Ioi (0 : ℝ), φ t := by
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae]
    · have hsub : Set.Ioi (0 : ℝ) ⊆ Function.support φ ∩ Set.Ioi (0 : ℝ) := fun t ht ↦
        ⟨ne_of_gt (mul_pos ht (Real.exp_pos _)), ht⟩
      refine lt_of_lt_of_le ?_ (measure_mono hsub)
      rw [Real.volume_Ioi]
      exact ENNReal.zero_lt_top
    · exact (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦
        mul_nonneg (le_of_lt ht) (Real.exp_pos _).le
    · exact hφ_int
  have hlap_eq : timeLaplace (fun t ↦ hatUKernel μ 1 t) 1 =
      ((∫ t in Set.Ioi (0 : ℝ), φ t : ℝ) : ℂ) := by
    rw [timeLaplace_def, hrew]
    simpa [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hφ_int
  rw [hlap_eq, Complex.ofReal_re]
  exact hφ_pos

/-- Joint non-vacuity witness for `vp_linearized_perturb_of_pde` (`main_v1.tex:641–643`):
unit Maxwellian equilibrium $\mu(v) = (2\pi)^{-1/2} e^{-v^2/2}$, free-stream perturbation
$\delta f(x, v, t) = -(x - vt) e^{-(x - vt)^2/2} \mu(v)$, self-field
$E(x, t) = \int_{\mathbb{R}} e^{-(x - vt)^2/2} \mu(v)\,dv$, and canceling control $H = -E$ at
$(\xi, s) = (1, 1)$. -/
theorem exists_joint_vp_pde_witness :
    ∃ (δf : ℝ → ℝ → ℝ → ℝ) (δf₀ : ℝ → ℝ → ℝ) (μ : ℝ → ℝ) (E H : ℝ → ℝ → ℝ),
      isLinearizedVPSol δf μ E H ∧
      (∀ x v : ℝ, δf x v 0 = δf₀ x v) ∧
      Integrable μ volume ∧ Integrable (deriv μ) volume ∧
      (∀ t ∈ Set.Ici (0 : ℝ),
        Integrable (Function.uncurry fun x v ↦ δf x v t) (volume.prod volume)) ∧
      (∀ v r : ℝ, Integrable (fun x ↦ δf x v r) volume) ∧
      (∀ v : ℝ, ∀ t ∈ Set.Ici (0 : ℝ),
        Integrable (fun x ↦ deriv (fun y ↦ δf y v t) x) volume) ∧
      (∀ v : ℝ, ∀ t ∈ Set.Ici (0 : ℝ),
        Integrable (fun x ↦ deriv (fun s ↦ δf x v s) t) volume) ∧
      (∀ v : ℝ, ∀ t ∈ Set.Ici (0 : ℝ), ∃ ε > 0, ∃ bound : ℝ → ℝ,
        Integrable bound volume ∧
        ∀ x : ℝ, ∀ r ∈ Metric.ball t ε, |deriv (fun s ↦ δf x v s) r| ≤ bound x) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), Integrable (fun x ↦ E x t) volume) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), Integrable (fun x ↦ H x t) volume) ∧
      (∀ T : ℝ, 0 ≤ T → IntervalIntegrable
        (fun τ ↦ spaceFourier (fun x ↦ (E x τ : ℂ)) 1 +
          spaceFourier (fun x ↦ (H x τ : ℂ)) 1) volume 0 T) ∧
      IntegrableOn
        (fun t ↦ spaceFourier (fun x ↦ ((macroDensity (fun v ↦ δf x v t) : ℝ) : ℂ)) 1 *
          Complex.exp (-(1 : ℂ) * t)) (Set.Ioi 0) ∧
      IntegrableOn
        (fun t ↦ spaceFourier (fun x ↦ (H x t : ℂ)) 1 * Complex.exp (-(1 : ℂ) * t))
        (Set.Ioi 0) ∧
      0 < (timeLaplace (fun t ↦ hatUKernel μ 1 t) 1).re ∧
      1 + timeLaplace (fun t ↦ hatUKernel μ 1 t) 1 ≠ 0 ∧
      timeLaplace (fun t ↦ hatUKernel μ 1 t) 1 ≠ 0 ∧
      E 0 0 ≠ 0 ∧ H 0 0 ≠ 0 ∧ (∀ x t : ℝ, E x t + H x t = 0) ∧
      (∀ x t : ℝ, macroDensity (fun v ↦ δf x v t) = freeStreamDensity δf₀ x t) ∧
      timeLaplace
          (fun t ↦ spaceFourier (fun x ↦ ((macroDensity (fun v ↦ δf x v t) : ℝ) : ℂ)) 1) 1 =
        timeLaplace
          (fun t ↦ spaceFourier (fun x ↦ ((freeStreamDensity δf₀ x t : ℝ) : ℂ)) 1) 1 -
        (Complex.I * (1 : ℝ) *
            timeLaplace (fun t ↦ spaceFourier (fun x ↦ (H x t : ℂ)) 1) 1 +
          timeLaplace
            (fun t ↦ spaceFourier (fun x ↦ ((freeStreamDensity δf₀ x t : ℝ) : ℂ)) 1) 1) /
          (1 + timeLaplace (fun t ↦ hatUKernel μ 1 t) 1) *
          timeLaplace (fun t ↦ hatUKernel μ 1 t) 1 := by
  let μ : ℝ → ℝ := fun v ↦ Real.exp (-(v ^ 2 / 2)) / Real.sqrt (2 * Real.pi)
  let φ : ℝ → ℝ := fun u ↦ -u * Real.exp (-(u ^ 2 / 2))
  let δf : ℝ → ℝ → ℝ → ℝ := fun x v t ↦ φ (x - v * t) * μ v
  let δf₀ : ℝ → ℝ → ℝ := fun x v ↦ φ x * μ v
  let E : ℝ → ℝ → ℝ := fun x t ↦ ∫ v : ℝ, Real.exp (-((x - v * t) ^ 2 / 2)) * μ v
  let H : ℝ → ℝ → ℝ := fun x t ↦ -E x t
  have hμ_gauss : μ = ProbabilityTheory.gaussianPDFReal 0 1 := by
    ext v
    dsimp only [μ]
    rw [ProbabilityTheory.gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    rw [show -(v ^ 2 / 2) = -v ^ 2 / 2 by ring, div_eq_inv_mul, mul_comm]
  have hμ_int : Integrable μ volume := by
    rw [hμ_gauss]; exact ProbabilityTheory.integrable_gaussianPDFReal 0 1
  have hμ_cont : Continuous μ := by dsimp only [μ]; fun_prop
  have hμ_diff : Differentiable ℝ μ := fun v ↦
    (((((differentiableAt_id.pow 2).div_const 2).neg).exp).div_const _)
  have hμ'_int : Integrable (deriv μ) volume := by
    have hrew : deriv μ = fun v : ℝ ↦ -(Real.sqrt (2 * Real.pi))⁻¹ *
        (v ^ 1 * Real.exp (-(v ^ 2 / 2))) := by
      ext v
      have hp : HasDerivAt (fun u : ℝ ↦ -(u ^ 2 / 2)) (-v) v := by
        simpa using ((hasDerivAt_pow 2 v).div_const 2).fun_neg
      have hd : HasDerivAt μ ((-v * Real.exp (-(v ^ 2 / 2))) / Real.sqrt (2 * Real.pi)) v := by
        simpa [μ, mul_comm] using (HasDerivAt.exp hp).div_const (Real.sqrt (2 * Real.pi))
      rw [hd.deriv]; simp only [pow_one]; ring
    rw [hrew]
    exact (integrable_pow_mul_exp_neg_half_sq 1).const_mul _
  have hgauss0 : Integrable (fun u : ℝ ↦ Real.exp (-(u ^ 2 / 2))) volume := by
    simpa using integrable_pow_mul_exp_neg_half_sq 0
  have hφ_cont : Continuous φ := by dsimp only [φ]; fun_prop
  have hφ_int : Integrable φ volume := by
    have hrew : φ = fun u : ℝ ↦ (-1 : ℝ) * (u ^ 1 * Real.exp (-(u ^ 2 / 2))) := by
      ext u; dsimp only [φ]; simp only [pow_one]; ring
    rw [hrew]
    exact (integrable_pow_mul_exp_neg_half_sq 1).const_mul _
  have hφ_deriv : ∀ u : ℝ,
      HasDerivAt φ ((u ^ 2 - 1) * Real.exp (-(u ^ 2 / 2))) u := by
    intro u
    have hlin : HasDerivAt (fun r : ℝ ↦ -r) (-1) u := (hasDerivAt_id u).neg
    have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (-(r ^ 2 / 2)))
        (-u * Real.exp (-(u ^ 2 / 2))) u := by
      have hp : HasDerivAt (fun r : ℝ ↦ -(r ^ 2 / 2)) (-u) u := by
        simpa using ((hasDerivAt_pow 2 u).div_const 2).fun_neg
      simpa [mul_comm] using HasDerivAt.exp hp
    exact (hlin.mul hexp).congr_deriv (by ring)
  have hφ'_int : Integrable (fun u : ℝ ↦ (u ^ 2 - 1) * Real.exp (-(u ^ 2 / 2))) volume := by
    have hrew : (fun u : ℝ ↦ (u ^ 2 - 1) * Real.exp (-(u ^ 2 / 2))) =
        fun u : ℝ ↦ u ^ 2 * Real.exp (-(u ^ 2 / 2)) - u ^ 0 * Real.exp (-(u ^ 2 / 2)) := by
      ext u; simp only [pow_zero, one_mul]; ring
    rw [hrew]
    exact (integrable_pow_mul_exp_neg_half_sq 2).sub (integrable_pow_mul_exp_neg_half_sq 0)
  have hδf_x_deriv : ∀ x v t : ℝ, HasDerivAt (fun y ↦ δf y v t)
      (((x - v * t) ^ 2 - 1) * Real.exp (-((x - v * t) ^ 2 / 2)) * μ v) x := by
    intro x v t
    have hsub : HasDerivAt (fun y : ℝ ↦ y - v * t) 1 x := (hasDerivAt_id x).sub_const _
    simpa [δf] using ((hφ_deriv (x - v * t)).comp x hsub).mul_const (μ v)
  have hδf_t_deriv : ∀ x v r : ℝ, HasDerivAt (fun s ↦ δf x v s)
      (-v * (((x - v * r) ^ 2 - 1) * Real.exp (-((x - v * r) ^ 2 / 2))) * μ v) r := by
    intro x v r
    have hsub : HasDerivAt (fun s : ℝ ↦ x - v * s) (-v) r := by
      simpa using (hasDerivAt_const r x).fun_sub ((hasDerivAt_id r).const_mul v)
    refine (((hφ_deriv (x - v * r)).comp r hsub).mul_const (μ v)).congr_deriv ?_
    ring
  have hinit : ∀ x v : ℝ, δf x v 0 = δf₀ x v := fun x v ↦ by simp [δf, δf₀]
  have hδf_prod : ∀ t ∈ Set.Ici (0 : ℝ),
      Integrable (Function.uncurry fun x v ↦ δf x v t) (volume.prod volume) := fun t _ ↦
    integrable_shear_mul hφ_cont hφ_int hμ_cont hμ_int t
  have hδf_x_int : ∀ v r : ℝ, Integrable (fun x ↦ δf x v r) volume := fun v r ↦
    (hφ_int.comp_sub_right (v * r)).mul_const (μ v)
  have hδfx_x_int : ∀ v : ℝ, ∀ t ∈ Set.Ici (0 : ℝ),
      Integrable (fun x ↦ deriv (fun y ↦ δf y v t) x) volume := by
    intro v t _
    have hrew : (fun x ↦ deriv (fun y ↦ δf y v t) x) = fun x ↦
        ((x - v * t) ^ 2 - 1) * Real.exp (-((x - v * t) ^ 2 / 2)) * μ v :=
      funext fun x ↦ (hδf_x_deriv x v t).deriv
    rw [hrew]
    exact (hφ'_int.comp_sub_right (v * t)).mul_const (μ v)
  have hδft_x_int : ∀ v : ℝ, ∀ t ∈ Set.Ici (0 : ℝ),
      Integrable (fun x ↦ deriv (fun s ↦ δf x v s) t) volume := by
    intro v t _
    have hrew : (fun x ↦ deriv (fun s ↦ δf x v s) t) = fun x ↦
        (-v * μ v) * (((x - v * t) ^ 2 - 1) * Real.exp (-((x - v * t) ^ 2 / 2))) :=
      funext fun x ↦ by rw [(hδf_t_deriv x v t).deriv]; ring
    rw [hrew]
    exact (hφ'_int.comp_sub_right (v * t)).const_mul _
  have hδft_dom : ∀ v : ℝ, ∀ t ∈ Set.Ici (0 : ℝ), ∃ ε > 0, ∃ bound : ℝ → ℝ,
      Integrable bound volume ∧
      ∀ x : ℝ, ∀ r ∈ Metric.ball t ε, |deriv (fun s ↦ δf x v s) r| ≤ bound x := by
    intro v t _
    let R : ℝ := |v| * (|t| + 1)
    let C : ℝ := |v| * |μ v| * (4 * Real.exp (R ^ 2 / 4))
    refine ⟨1, zero_lt_one, fun x ↦ C * Real.exp (-(1 / 8 : ℝ) * x ^ 2), ?_, ?_⟩
    · exact (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 8)).const_mul C
    · intro x r hr
      rw [Metric.mem_ball, Real.dist_eq] at hr
      have hr_le : |r| ≤ |t| + 1 := by
        linarith [abs_sub_abs_le_abs_sub r t]
      have hvr_sq : (v * r) ^ 2 ≤ R ^ 2 := by
        rw [← sq_abs (v * r)]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hr_le (abs_nonneg v)) 2
      let u : ℝ := x - v * r
      have hpoly : |u ^ 2 - 1| ≤ 4 * Real.exp (u ^ 2 / 4) := by
        have h1 : |u ^ 2 - 1| ≤ u ^ 2 + 1 := by
          rw [abs_sub_le_iff]; constructor <;> linarith [sq_nonneg u]
        have h2 : u ^ 2 + 1 ≤ 4 * (u ^ 2 / 4 + 1) := by linarith
        exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by norm_num)))
      have hquad : -(u ^ 2 / 4) ≤ -(1 / 8 : ℝ) * x ^ 2 + R ^ 2 / 4 := by
        have hsq : 0 ≤ (x / 2 - v * r) ^ 2 := sq_nonneg _
        dsimp only [u]; nlinarith
      have hexp_u : |u ^ 2 - 1| * Real.exp (-(u ^ 2 / 2)) ≤
          (4 * Real.exp (R ^ 2 / 4)) * Real.exp (-(1 / 8 : ℝ) * x ^ 2) := by
        calc
          |u ^ 2 - 1| * Real.exp (-(u ^ 2 / 2))
              ≤ (4 * Real.exp (u ^ 2 / 4)) * Real.exp (-(u ^ 2 / 2)) :=
                mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
          _ = 4 * Real.exp (-(u ^ 2 / 4)) := by
                rw [mul_assoc, ← Real.exp_add]; congr 2; ring
          _ ≤ 4 * Real.exp (-(1 / 8 : ℝ) * x ^ 2 + R ^ 2 / 4) :=
                mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hquad) (by norm_num)
          _ = (4 * Real.exp (R ^ 2 / 4)) * Real.exp (-(1 / 8 : ℝ) * x ^ 2) := by
                rw [Real.exp_add]; ring
      rw [(hδf_t_deriv x v r).deriv, abs_mul, abs_mul, abs_neg,
        abs_mul, abs_of_pos (Real.exp_pos _)]
      calc
        |v| * (|(x - v * r) ^ 2 - 1| * Real.exp (-((x - v * r) ^ 2 / 2))) * |μ v|
            = (|v| * |μ v|) * (|u ^ 2 - 1| * Real.exp (-(u ^ 2 / 2))) := by ring
        _ ≤ (|v| * |μ v|) * ((4 * Real.exp (R ^ 2 / 4)) * Real.exp (-(1 / 8 : ℝ) * x ^ 2)) :=
              mul_le_mul_of_nonneg_left hexp_u (by positivity)
        _ = C * Real.exp (-(1 / 8 : ℝ) * x ^ 2) := by dsimp only [C]; ring
  have hE_prod_int : ∀ t : ℝ,
      Integrable (Function.uncurry fun x v : ℝ ↦ Real.exp (-((x - v * t) ^ 2 / 2)) * μ v)
        (volume.prod volume) := fun t ↦
    integrable_shear_mul (by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-(u ^ 2 / 2)))
      hgauss0 hμ_cont hμ_int t
  have hE_int : ∀ t ∈ Set.Ici (0 : ℝ), Integrable (fun x ↦ E x t) volume := fun t _ ↦
    (hE_prod_int t).integral_prod_left
  have hE_deriv : ∀ x t : ℝ, HasDerivAt (fun y ↦ E y t) (macroDensity (fun v ↦ δf x v t)) x := by
    intro x t
    let G : ℝ → ℝ → ℝ := fun y v ↦ Real.exp (-((y - v * t) ^ 2 / 2)) * μ v
    let G' : ℝ → ℝ → ℝ := fun y v ↦ -(y - v * t) * Real.exp (-((y - v * t) ^ 2 / 2)) * μ v
    have hG_meas : ∀ᶠ y in nhds x, AEStronglyMeasurable (G y) volume :=
      Filter.Eventually.of_forall fun y ↦
        (by dsimp only [G]; fun_prop : Continuous (G y)).aestronglyMeasurable
    have hG_int : Integrable (G x) volume := by
      refine hμ_int.norm.mono'
        (by dsimp only [G]; fun_prop : Continuous (G x)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun v ↦ ?_)
      have hμ_nn : 0 ≤ μ v := by dsimp only [μ]; positivity
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hμ_nn),
        Real.norm_of_nonneg hμ_nn]
      exact mul_le_of_le_one_left hμ_nn
        (Real.exp_le_one_iff.mpr (by linarith [sq_nonneg (x - v * t)]))
    have hG'_meas : AEStronglyMeasurable (G' x) volume :=
      (by dsimp only [G']; fun_prop : Continuous (G' x)).aestronglyMeasurable
    have h_le : ∀ᵐ v ∂volume, ∀ y ∈ Metric.ball x 1, ‖G' y v‖ ≤ μ v := by
      refine Filter.Eventually.of_forall fun v y _ ↦ ?_
      have hμ_nn : 0 ≤ μ v := by dsimp only [μ]; positivity
      let u : ℝ := y - v * t
      have hu : |u| * Real.exp (-(u ^ 2 / 2)) ≤ 1 := by
        have h1 : |u| ≤ u ^ 2 / 2 + 1 := by
          have hsq : 0 ≤ (|u| - 1) ^ 2 := sq_nonneg _
          rw [← sq_abs u]; nlinarith
        calc
          |u| * Real.exp (-(u ^ 2 / 2))
              ≤ Real.exp (u ^ 2 / 2) * Real.exp (-(u ^ 2 / 2)) :=
                mul_le_mul_of_nonneg_right (h1.trans (Real.add_one_le_exp _)) (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      dsimp only [G']
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _),
        abs_of_nonneg hμ_nn]
      exact mul_le_of_le_one_left hμ_nn hu
    have h_deriv : ∀ᵐ v ∂volume, ∀ y ∈ Metric.ball x 1,
        HasDerivAt (fun r ↦ G r v) (G' y v) y := by
      refine Filter.Eventually.of_forall fun v y _ ↦ ?_
      have hp : HasDerivAt (fun r : ℝ ↦ -((r - v * t) ^ 2 / 2)) (-(y - v * t)) y := by
        have hsub : HasDerivAt (fun r : ℝ ↦ r - v * t) 1 y := (hasDerivAt_id y).sub_const _
        simpa using ((hasDerivAt_pow 2 (y - v * t)).comp y hsub).div_const 2 |>.fun_neg
      exact ((HasDerivAt.exp hp).mul_const (μ v)).congr_deriv (by dsimp only [G']; ring)
    have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds x zero_lt_one) hG_meas hG_int hG'_meas h_le hμ_int h_deriv).2
    simpa only [G, G', macroDensity_def, δf, φ] using hmain
  have hφ_bound : ∀ u : ℝ, |φ u| ≤ 1 := fun u ↦ by
    have h1 : |u| ≤ u ^ 2 / 2 + 1 := by
      have hsq : 0 ≤ (|u| - 1) ^ 2 := sq_nonneg _; rw [← sq_abs u]; nlinarith
    dsimp only [φ]; rw [abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
    calc
      |u| * Real.exp (-(u ^ 2 / 2))
          ≤ Real.exp (u ^ 2 / 2) * Real.exp (-(u ^ 2 / 2)) :=
            mul_le_mul_of_nonneg_right (h1.trans (Real.add_one_le_exp _)) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hδf_v_int : ∀ x t : ℝ, Integrable (fun v ↦ δf x v t) volume := fun x t ↦ by
    refine hμ_int.norm.mono'
      (by dsimp only [δf, φ, μ]; fun_prop : Continuous fun v ↦ δf x v t).aestronglyMeasurable
      (Filter.Eventually.of_forall fun v ↦ ?_)
    have hμ_nn : 0 ≤ μ v := by dsimp only [μ]; positivity
    dsimp only [δf]
    rw [Real.norm_eq_abs, abs_mul, Real.norm_of_nonneg hμ_nn, abs_of_nonneg hμ_nn]
    exact mul_le_of_le_one_left hμ_nn (hφ_bound (x - v * t))
  have hsol : isLinearizedVPSol δf μ E H := by
    rw [isLinearizedVPSol_iff]
    refine ⟨fun x v t ↦ (hδf_t_deriv x v t).differentiableAt,
      fun x v t ↦ (hδf_x_deriv x v t).differentiableAt, hμ_diff,
      fun x t ↦ (hE_deriv x t).differentiableAt, hδf_v_int, fun x v t ↦ ?_,
      fun x t ↦ (hE_deriv x t).deriv⟩
    rw [(hδf_t_deriv x v t).deriv, (hδf_x_deriv x v t).deriv]
    have hEH0 : E x t + H x t = 0 := by dsimp only [H]; ring
    rw [hEH0]; ring
  have hH_int : ∀ t ∈ Set.Ici (0 : ℝ), Integrable (fun x ↦ H x t) volume :=
    fun t ht ↦ (hE_int t ht).neg
  have hEH_int : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable
      (fun τ ↦ spaceFourier (fun x ↦ (E x τ : ℂ)) 1 +
        spaceFourier (fun x ↦ (H x τ : ℂ)) 1) volume 0 T := by
    intro T _
    have hzero : (fun τ ↦ spaceFourier (fun x ↦ (E x τ : ℂ)) 1 +
        spaceFourier (fun x ↦ (H x τ : ℂ)) 1) = 0 := by
      ext τ
      have hH_neg : spaceFourier (fun x ↦ (H x τ : ℂ)) 1 =
          -spaceFourier (fun x ↦ (E x τ : ℂ)) 1 := by
        rw [spaceFourier_def, spaceFourier_def, ← integral_neg]
        congr 1 with x; dsimp only [H]; push_cast; ring
      rw [hH_neg, add_neg_cancel, Pi.zero_apply]
    rw [hzero]
    exact IntervalIntegrable.zero
  have hmacro_eq : ∀ x t : ℝ, macroDensity (fun v ↦ δf x v t) = freeStreamDensity δf₀ x t := by
    intro x t; simp [macroDensity_def, freeStreamDensity_def, freeStreamDist_def, δf, δf₀]
  have hδρ_eq : ∀ t : ℝ,
      spaceFourier (fun x ↦ ((macroDensity (fun v ↦ δf x v t) : ℝ) : ℂ)) 1 =
        spaceFourier (fun x ↦ (φ x : ℂ)) 1 * Complex.exp (-(t ^ 2 / 2 : ℝ)) := by
    intro t
    have h := spaceFourier_macroDensity_shear hφ_cont hφ_int hμ_cont hμ_int 1 t
    dsimp only [μ] at h
    rw [mul_one, spaceFourier_gaussian_std t] at h
    simpa only [δf] using h
  have hδρ_lap : IntegrableOn
      (fun t ↦ spaceFourier (fun x ↦ ((macroDensity (fun v ↦ δf x v t) : ℝ) : ℂ)) 1 *
        Complex.exp (-(1 : ℂ) * t)) (Set.Ioi 0) := by
    simp_rw [hδρ_eq]
    exact integrableOn_const_mul_cexp_neg_half_sq_lap _
  have hH_eq : ∀ t : ℝ,
      spaceFourier (fun x ↦ (H x t : ℂ)) 1 =
        -spaceFourier (fun y ↦ (Real.exp (-(y ^ 2 / 2)) : ℂ)) 1 *
          Complex.exp (-(t ^ 2 / 2 : ℝ)) := by
    intro t
    have hE_C : spaceFourier (fun x ↦ (E x t : ℂ)) 1 =
        spaceFourier (fun y ↦ (Real.exp (-(y ^ 2 / 2)) : ℂ)) 1 *
          Complex.exp (-(t ^ 2 / 2 : ℝ)) := by
      have h := spaceFourier_macroDensity_shear
        (by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-(u ^ 2 / 2)))
        hgauss0 hμ_cont hμ_int 1 t
      dsimp only [μ] at h
      rw [mul_one, spaceFourier_gaussian_std t] at h
      simpa only [E, macroDensity_def] using h
    have hH_neg : spaceFourier (fun x ↦ (H x t : ℂ)) 1 =
        -spaceFourier (fun x ↦ (E x t : ℂ)) 1 := by
      rw [spaceFourier_def, spaceFourier_def, ← integral_neg]
      congr 1 with x; dsimp only [H]; push_cast; ring
    rw [hH_neg, hE_C, neg_mul]
  have hH_lap : IntegrableOn
      (fun t ↦ spaceFourier (fun x ↦ (H x t : ℂ)) 1 * Complex.exp (-(1 : ℂ) * t))
      (Set.Ioi 0) := by
    simp_rw [hH_eq]
    exact integrableOn_const_mul_cexp_neg_half_sq_lap _
  have hU_re_pos : 0 < (timeLaplace (fun t ↦ hatUKernel μ 1 t) 1).re :=
    timeLaplace_hatUKernel_gaussian_pos
  have hU_ne : timeLaplace (fun t ↦ hatUKernel μ 1 t) 1 ≠ 0 := by
    intro h0; rw [h0, Complex.zero_re] at hU_re_pos; exact lt_irrefl 0 hU_re_pos
  have hden : 1 + timeLaplace (fun t ↦ hatUKernel μ 1 t) 1 ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    rw [Complex.add_re, Complex.one_re, Complex.zero_re] at hre
    linarith
  have hE00 : E 0 0 ≠ 0 := by
    have hE1 : E 0 0 = 1 := by
      dsimp only [E]
      simp only [mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_div, neg_zero, Real.exp_zero, one_mul]
      rw [hμ_gauss]
      exact ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 one_ne_zero
    rw [hE1]; exact one_ne_zero
  have hH00 : H 0 0 ≠ 0 := by dsimp only [H]; exact neg_ne_zero.mpr hE00
  have hvp := vp_linearized_perturb_of_pde (by simp : (0 : ℝ) < (1 : ℂ).re)
    hsol hinit hμ_int hμ'_int hδf_prod hδf_x_int hδfx_x_int
    hδft_x_int hδft_dom hE_int hH_int hEH_int hδρ_lap hH_lap hden
  exact ⟨δf, δf₀, μ, E, H, hsol, hinit, hμ_int, hμ'_int, hδf_prod, hδf_x_int,
    hδfx_x_int, hδft_x_int, hδft_dom, hE_int, hH_int,
    hEH_int, hδρ_lap, hH_lap, hU_re_pos, hden, hU_ne, hE00, hH00, fun x t ↦ by dsimp [H]; ring,
    hmacro_eq, hvp⟩

/-! ### 4. Joint Non-Vacuity Witness for Linearized Truncated Kinetic Perturbation -/

private lemma spaceFourier_translate_real (k : ℝ → ℝ) (c : ℝ) :
    spaceFourier (fun x : ℝ ↦ (k (x - c) : ℂ)) 1 =
      Complex.exp (-Complex.I * c) * spaceFourier (fun u : ℝ ↦ (k u : ℂ)) 1 := by
  rw [spaceFourier_def, spaceFourier_def]
  have hrew : (fun x : ℝ ↦ (k (x - c) : ℂ) * Complex.exp (-Complex.I * (1 : ℝ) * x)) =
      fun x : ℝ ↦ Complex.exp (-Complex.I * c) *
        ((k (x - c) : ℂ) * Complex.exp (-Complex.I * (1 : ℝ) * ((x - c : ℝ) : ℂ))) := by
    ext x
    have hexp : Complex.exp (-Complex.I * c) *
        Complex.exp (-Complex.I * (1 : ℝ) * ((x - c : ℝ) : ℂ)) =
        Complex.exp (-Complex.I * (1 : ℝ) * x) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc
      (k (x - c) : ℂ) * Complex.exp (-Complex.I * (1 : ℝ) * x)
          = (k (x - c) : ℂ) * (Complex.exp (-Complex.I * c) *
              Complex.exp (-Complex.I * (1 : ℝ) * ((x - c : ℝ) : ℂ))) := by rw [hexp]
      _ = Complex.exp (-Complex.I * c) *
            ((k (x - c) : ℂ) * Complex.exp (-Complex.I * (1 : ℝ) * ((x - c : ℝ) : ℂ))) := by ring
  rw [hrew, integral_const_mul, integral_sub_right_eq_self
    (fun u : ℝ ↦ (k u : ℂ) * Complex.exp (-Complex.I * (1 : ℝ) * u)) c]

private lemma integrableOn_translate_lap (k : ℝ → ℝ) (C : ℂ) :
    IntegrableOn (fun t : ℝ ↦ C * spaceFourier (fun x : ℝ ↦ (k (x - t) : ℂ)) 1 *
      Complex.exp (-(1 : ℂ) * t)) (Set.Ioi 0) volume := by
  simp_rw [spaceFourier_translate_real k]
  let M : ℝ := ‖C * spaceFourier (fun u : ℝ ↦ (k u : ℂ)) 1‖
  have hdom : IntegrableOn (fun t : ℝ ↦ M * Real.exp (-1 * t)) (Set.Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).const_mul M
  refine hdom.mono' (by fun_prop : Continuous fun t : ℝ ↦
      C * (Complex.exp (-Complex.I * t) * spaceFourier (fun u : ℝ ↦ (k u : ℂ)) 1) *
        Complex.exp (-(1 : ℂ) * t)).aestronglyMeasurable.restrict
    (Filter.Eventually.of_forall fun t ↦ ?_)
  have harg : ‖Complex.exp (-Complex.I * ↑t)‖ = 1 := by rw [Complex.norm_exp]; simp
  rw [norm_mul, show C * (Complex.exp (-Complex.I * ↑t) *
      spaceFourier (fun u : ℝ ↦ (k u : ℂ)) 1) =
      (C * spaceFourier (fun u : ℝ ↦ (k u : ℂ)) 1) * Complex.exp (-Complex.I * ↑t) by ring,
    norm_mul, harg, mul_one, Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re,
    Complex.one_re]

/-- Joint non-vacuity witness for `truncated_kinetic_linearized_perturb_of_pde`
(`main_v1.tex:654–659`): $N = 1$, unit Maxwellian equilibrium $\mu = \mu_0 = \mathcal{M}$,
nonzero traveling moment source $m_1(x, t) = (1 - (x - t)^2) e^{-(x - t)^2/2}$, exact kinetic
perturbation $\delta f_1$, self-consistent electric field $E_1$, and canceling control
$H = -E_1$ at $(\xi, s) = (1, 1)$. -/
theorem exists_joint_truncated_kinetic_pde_witness :
    ∃ (δfN : ℝ → ℝ → ℝ → ℝ) (δf₀ : ℝ → ℝ → ℝ) (mbar : ℕ → ℝ) (mN EN H : ℝ → ℝ → ℝ),
      isLinearizedTruncatedKineticSol 1 δfN mbar mN EN H ∧
      (∀ x v : ℝ, δfN x v 0 = δf₀ x v) ∧
      (∀ t ∈ Set.Ici (0 : ℝ),
        Integrable (Function.uncurry fun x v ↦ δfN x v t) (volume.prod volume)) ∧
      (∀ v r : ℝ, Integrable (fun x ↦ δfN x v r) volume) ∧
      (∀ v : ℝ, ∀ t ∈ Set.Ici (0 : ℝ),
        Integrable (fun x ↦ deriv (fun y ↦ δfN y v t) x) volume) ∧
      (∀ v : ℝ, ∀ t ∈ Set.Ici (0 : ℝ),
        Integrable (fun x ↦ deriv (fun s ↦ δfN x v s) t) volume) ∧
      (∀ v : ℝ, ∀ t ∈ Set.Ici (0 : ℝ), ∃ ε > 0, ∃ bound : ℝ → ℝ,
        Integrable bound volume ∧
        ∀ x : ℝ, ∀ r ∈ Metric.ball t ε, |deriv (fun s ↦ δfN x v s) r| ≤ bound x) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), Integrable (fun x ↦ mN x t) volume) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), Integrable (fun x ↦ deriv (fun y ↦ mN y t) x) volume) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), Integrable (fun x ↦ EN x t) volume) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), Integrable (fun x ↦ H x t) volume) ∧
      (∀ T : ℝ, 0 ≤ T → IntervalIntegrable
        (fun τ ↦ spaceFourier (fun x ↦ (EN x τ : ℂ)) 1 +
          spaceFourier (fun x ↦ (H x τ : ℂ)) 1) volume 0 T) ∧
      (∀ T : ℝ, 0 ≤ T →
        IntervalIntegrable (fun τ ↦ spaceFourier (fun x ↦ (mN x τ : ℂ)) 1) volume 0 T) ∧
      IntegrableOn
        (fun t ↦ spaceFourier (fun x ↦ ((macroDensity (fun v ↦ δfN x v t) : ℝ) : ℂ)) 1 *
          Complex.exp (-(1 : ℂ) * t)) (Set.Ioi 0) ∧
      IntegrableOn
        (fun t ↦ spaceFourier (fun x ↦ (H x t : ℂ)) 1 * Complex.exp (-(1 : ℂ) * t))
        (Set.Ioi 0) ∧
      IntegrableOn
        (fun t ↦ spaceFourier (fun x ↦ (mN x t : ℂ)) 1 * Complex.exp (-(1 : ℂ) * t))
        (Set.Ioi 0) ∧
      0 < (timeLaplace (fun t ↦ hatUKernel (truncatedEquilibrium 1 mbar) 1 t) 1).re ∧
      1 + timeLaplace (fun t ↦ hatUKernel (truncatedEquilibrium 1 mbar) 1 t) 1 ≠ 0 ∧
      timeLaplace (fun t ↦ hatUKernel (truncatedEquilibrium 1 mbar) 1 t) 1 ≠ 0 ∧
      mN 0 0 ≠ 0 ∧ EN 0 0 ≠ 0 ∧ H 0 0 ≠ 0 ∧ (∀ x t : ℝ, EN x t + H x t = 0) ∧
      timeLaplace
          (fun t ↦ spaceFourier (fun x ↦ ((macroDensity (fun v ↦ δfN x v t) : ℝ) : ℂ)) 1) 1 =
        timeLaplace
            (fun t ↦ spaceFourier (fun x ↦ ((freeStreamDensity δf₀ x t : ℝ) : ℂ)) 1) 1 -
          (Complex.I * (1 : ℝ) *
              timeLaplace (fun t ↦ spaceFourier (fun x ↦ (H x t : ℂ)) 1) 1 +
            timeLaplace
              (fun t ↦ spaceFourier (fun x ↦ ((freeStreamDensity δf₀ x t : ℝ) : ℂ)) 1) 1) /
            (1 + timeLaplace (fun t ↦ hatUKernel (truncatedEquilibrium 1 mbar) 1 t) 1) *
            timeLaplace (fun t ↦ hatUKernel (truncatedEquilibrium 1 mbar) 1 t) 1 +
          (Complex.I * (1 : ℝ) * Real.sqrt ((1 : ℕ) + 1) *
            timeLaplace (fun t ↦ spaceFourier (fun x ↦ (mN x t : ℂ)) 1) 1 /
            (1 + timeLaplace (fun t ↦ hatUKernel (truncatedEquilibrium 1 mbar) 1 t) 1)) *
            timeLaplace
              (fun t ↦ spaceFourier (fun v ↦ (hermiteBasisFn (1 + 1) v : ℂ)) (1 * t)) 1 := by
  let μ : ℝ → ℝ := fun v ↦ Real.exp (-(v ^ 2 / 2)) / Real.sqrt (2 * Real.pi)
  let mbar : ℕ → ℝ := fun n ↦ hermiteMoment n μ
  let g : ℝ → ℝ := fun u ↦ Real.exp (-(u ^ 2 / 2))
  let φ : ℝ → ℝ := fun u ↦ -u * Real.exp (-(u ^ 2 / 2))
  let φ' : ℝ → ℝ := fun u ↦ (u ^ 2 - 1) * Real.exp (-(u ^ 2 / 2))
  let p : ℝ → ℝ := fun u ↦ (1 - u ^ 2) * Real.exp (-(u ^ 2 / 2))
  let p' : ℝ → ℝ := fun u ↦ (u ^ 3 - 3 * u) * Real.exp (-(u ^ 2 / 2))
  let w : ℝ → ℝ := fun v ↦
    (v + 1) * Real.exp (-(v ^ 2 / 2)) / Real.sqrt (Real.sqrt (2 * Real.pi))
  let cw : ℝ := ∫ v : ℝ, w v
  let δfN : ℝ → ℝ → ℝ → ℝ := fun x v t ↦ φ (x - v * t) * μ v + p (x - t) * w v
  let δf₀ : ℝ → ℝ → ℝ := fun x v ↦ φ x * μ v + p x * w v
  let mN : ℝ → ℝ → ℝ := fun x t ↦ p (x - t)
  let EN : ℝ → ℝ → ℝ := fun x t ↦ (∫ v : ℝ, g (x - v * t) * μ v) + (-φ (x - t)) * cw
  let H : ℝ → ℝ → ℝ := fun x t ↦ -EN x t
  have hμ_gauss : μ = ProbabilityTheory.gaussianPDFReal 0 1 := by
    ext v; dsimp only [μ]; rw [ProbabilityTheory.gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    rw [show -(v ^ 2 / 2) = -v ^ 2 / 2 by ring, div_eq_inv_mul, mul_comm]
  have htrunc_eq : truncatedEquilibrium 1 mbar = μ := by
    ext v
    rw [truncatedEquilibrium_def, Finset.range_one, Finset.sum_singleton]
    have hm0 : mbar 0 = (Real.sqrt (Real.sqrt (2 * Real.pi)))⁻¹ := by
      dsimp only [mbar]; rw [hermiteMoment_def]
      have hrew : (fun u : ℝ ↦ μ u * normProbHermite 0 u) =
          fun u : ℝ ↦ (Real.sqrt (Real.sqrt (2 * Real.pi)))⁻¹ * μ u := by
        ext u; rw [normProbHermite_def, probHermite_zero, hermiteNormConst_def]
        simp only [Nat.factorial_zero, Nat.cast_one, one_mul]; ring
      rw [hrew, integral_const_mul, hμ_gauss,
        ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 one_ne_zero, mul_one]
    rw [hm0, hermiteBasisFn_def, normProbHermite_def, probHermite_zero, hermiteNormConst_def]
    simp only [Nat.factorial_zero, Nat.cast_one, one_mul, one_div]
    have hsq : Real.sqrt (Real.sqrt (2 * Real.pi)) * Real.sqrt (Real.sqrt (2 * Real.pi)) =
        Real.sqrt (2 * Real.pi) := Real.mul_self_sqrt (Real.sqrt_nonneg (2 * Real.pi))
    dsimp only [μ]
    calc (Real.sqrt (Real.sqrt (2 * Real.pi)))⁻¹ *
          ((Real.sqrt (Real.sqrt (2 * Real.pi)))⁻¹ * Real.exp (-(v ^ 2 / 2)))
        = (Real.sqrt (Real.sqrt (2 * Real.pi)) *
            Real.sqrt (Real.sqrt (2 * Real.pi)))⁻¹ * Real.exp (-(v ^ 2 / 2)) := by ring
      _ = Real.exp (-(v ^ 2 / 2)) / Real.sqrt (2 * Real.pi) := by
            rw [hsq, ← div_eq_inv_mul]
  have hμ_int : Integrable μ volume := by
    rw [hμ_gauss]; exact ProbabilityTheory.integrable_gaussianPDFReal 0 1
  have hμ_cont : Continuous μ := by dsimp only [μ]; fun_prop
  have hg_cont : Continuous g := by dsimp only [g]; fun_prop
  have hg_int : Integrable g volume := by simpa [g] using integrable_pow_mul_exp_neg_half_sq 0
  have hφ_cont : Continuous φ := by dsimp only [φ]; fun_prop
  have hφ_int : Integrable φ volume := by
    have hrew : φ = fun u : ℝ ↦ (-1 : ℝ) * (u ^ 1 * Real.exp (-(u ^ 2 / 2))) := by
      ext u; dsimp only [φ]; simp only [pow_one]; ring
    rw [hrew]; exact (integrable_pow_mul_exp_neg_half_sq 1).const_mul _
  have hφ'_int : Integrable φ' volume := by
    have hrew : φ' = fun u : ℝ ↦
        u ^ 2 * Real.exp (-(u ^ 2 / 2)) - u ^ 0 * Real.exp (-(u ^ 2 / 2)) := by
      ext u; dsimp only [φ']; simp only [pow_zero, one_mul]; ring
    rw [hrew]
    exact (integrable_pow_mul_exp_neg_half_sq 2).sub (integrable_pow_mul_exp_neg_half_sq 0)
  have hp_int : Integrable p volume := by
    have hrew : p = fun u : ℝ ↦
        u ^ 0 * Real.exp (-(u ^ 2 / 2)) - u ^ 2 * Real.exp (-(u ^ 2 / 2)) := by
      ext u; dsimp only [p]; simp only [pow_zero, one_mul]; ring
    rw [hrew]
    exact (integrable_pow_mul_exp_neg_half_sq 0).sub (integrable_pow_mul_exp_neg_half_sq 2)
  have hp'_int : Integrable p' volume := by
    have hrew : p' = fun u : ℝ ↦
        u ^ 3 * Real.exp (-(u ^ 2 / 2)) - 3 * (u ^ 1 * Real.exp (-(u ^ 2 / 2))) := by
      ext u; dsimp only [p']; simp only [pow_one]; ring
    rw [hrew]
    exact (integrable_pow_mul_exp_neg_half_sq 3).sub
      ((integrable_pow_mul_exp_neg_half_sq 1).const_mul 3)
  have hw_int : Integrable w volume := by
    have hrew : w = fun v : ℝ ↦ (Real.sqrt (Real.sqrt (2 * Real.pi)))⁻¹ *
        (v ^ 1 * Real.exp (-(v ^ 2 / 2)) + v ^ 0 * Real.exp (-(v ^ 2 / 2))) := by
      ext v; dsimp only [w]; simp only [pow_one, pow_zero]; ring
    rw [hrew]
    exact ((integrable_pow_mul_exp_neg_half_sq 1).add
      (integrable_pow_mul_exp_neg_half_sq 0)).const_mul _
  have hw_rel : ∀ v : ℝ, (v - 1) * w v = Real.sqrt 2 * hermiteBasisFn 2 v := by
    intro v
    rw [hermiteBasisFn_def, normProbHermite_def, probHermite_two, hermiteNormConst_def]
    simp only [Nat.factorial_two, Nat.cast_ofNat]
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    have hc4 : Real.sqrt (Real.sqrt (2 * Real.pi)) ≠ 0 :=
      (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by positivity))).ne'
    dsimp only [w]; field_simp [hs2, hc4]; ring
  have hg_deriv : ∀ u : ℝ, HasDerivAt g (φ u) u := fun u ↦ by
    have hp : HasDerivAt (fun r : ℝ ↦ -(r ^ 2 / 2)) (-u) u := by
      simpa using ((hasDerivAt_pow 2 u).div_const 2).fun_neg
    simpa [g, φ, mul_comm] using HasDerivAt.exp hp
  have hφ_deriv : ∀ u : ℝ, HasDerivAt φ (φ' u) u := fun u ↦
    ((hasDerivAt_id u).fun_neg.mul (hg_deriv u)).congr_deriv (by dsimp only [g, φ, φ', id]; ring)
  have hp_deriv : ∀ u : ℝ, HasDerivAt p (p' u) u := fun u ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ 1 - r ^ 2) (-2 * u) u := by
      simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_pow 2 u)
    exact (h1.mul (hg_deriv u)).congr_deriv (by dsimp only [g, φ, p, p']; ring)
  have hnegφ_deriv : ∀ u : ℝ, HasDerivAt (fun r ↦ -φ r) (p u) u := fun u ↦
    (hφ_deriv u).fun_neg.congr_deriv (by dsimp only [φ', p]; ring)
  have hφ_bound : ∀ u : ℝ, |φ u| ≤ 1 := fun u ↦ by
    have h1 : |u| ≤ u ^ 2 / 2 + 1 := by
      have hsq : 0 ≤ (|u| - 1) ^ 2 := sq_nonneg _; rw [← sq_abs u]; nlinarith
    dsimp only [φ]; rw [abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
    calc |u| * Real.exp (-(u ^ 2 / 2))
        ≤ Real.exp (u ^ 2 / 2) * Real.exp (-(u ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_right (h1.trans (Real.add_one_le_exp _)) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hδf_x_deriv : ∀ x v t : ℝ, HasDerivAt (fun y ↦ δfN y v t)
      (φ' (x - v * t) * μ v + p' (x - t) * w v) x := fun x v t ↦ by
    dsimp only [δfN]
    exact ((((hφ_deriv (x - v * t)).comp x
      ((hasDerivAt_id x).sub_const _)).congr_deriv (mul_one _)).mul_const (μ v)).add
      ((((hp_deriv (x - t)).comp x
        ((hasDerivAt_id x).sub_const _)).congr_deriv (mul_one _)).mul_const (w v))
  have hδf_t_deriv : ∀ x v r : ℝ, HasDerivAt (fun s ↦ δfN x v s)
      ((-v * φ' (x - v * r)) * μ v + (-p' (x - r)) * w v) r := fun x v r ↦ by
    have hsub1 : HasDerivAt (fun s : ℝ ↦ x - v * s) (-v) r := by
      simpa using (hasDerivAt_const r x).fun_sub ((hasDerivAt_id r).const_mul v)
    have hsub2 : HasDerivAt (fun s : ℝ ↦ x - s) (-1) r := by
      simpa using (hasDerivAt_const r x).fun_sub (hasDerivAt_id r)
    exact ((((hφ_deriv (x - v * r)).comp r hsub1).mul_const (μ v)).congr_deriv
      (by ring)).add ((((hp_deriv (x - r)).comp r hsub2).mul_const (w v)).congr_deriv (by ring))
  have hmN_x_deriv : ∀ x t : ℝ, HasDerivAt (fun y ↦ mN y t) (p' (x - t)) x := fun x t ↦ by
    dsimp only [mN]
    exact ((hp_deriv (x - t)).comp x ((hasDerivAt_id x).sub_const t)).congr_deriv (mul_one _)
  have hE1_deriv : ∀ x t : ℝ,
      HasDerivAt (fun y ↦ ∫ v : ℝ, g (y - v * t) * μ v)
        (∫ v : ℝ, φ (x - v * t) * μ v) x := by
    intro x t
    let G : ℝ → ℝ → ℝ := fun y v ↦ g (y - v * t) * μ v
    let G' : ℝ → ℝ → ℝ := fun y v ↦ φ (y - v * t) * μ v
    have hG_int : Integrable (G x) volume := by
      refine hμ_int.norm.mono'
        (by dsimp only [G]; fun_prop : Continuous (G x)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun v ↦ ?_)
      have hμ_nn : 0 ≤ μ v := by dsimp only [μ]; positivity
      dsimp only [G, g]
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hμ_nn), Real.norm_of_nonneg hμ_nn]
      exact mul_le_of_le_one_left hμ_nn
        (Real.exp_le_one_iff.mpr (by linarith [sq_nonneg (x - v * t)]))
    have h_le : ∀ᵐ v ∂volume, ∀ y ∈ Metric.ball x 1, ‖G' y v‖ ≤ μ v := by
      refine Filter.Eventually.of_forall fun v y _ ↦ ?_
      have hμ_nn : 0 ≤ μ v := by dsimp only [μ]; positivity
      dsimp only [G']; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hμ_nn]
      exact mul_le_of_le_one_left hμ_nn (hφ_bound (y - v * t))
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds x zero_lt_one)
      (Filter.Eventually.of_forall fun y ↦
        (by dsimp only [G]; fun_prop : Continuous (G y)).aestronglyMeasurable)
      hG_int (by dsimp only [G']; fun_prop : Continuous (G' x)).aestronglyMeasurable
      h_le hμ_int (Filter.Eventually.of_forall fun v y _ ↦ by
        simpa [G] using
          ((hg_deriv (y - v * t)).comp y ((hasDerivAt_id y).sub_const _)).mul_const (μ v))).2
  have hφμ_v_int : ∀ x t : ℝ, Integrable (fun v ↦ φ (x - v * t) * μ v) volume := fun x t ↦ by
    refine hμ_int.norm.mono'
      (by fun_prop : Continuous fun v ↦ φ (x - v * t) * μ v).aestronglyMeasurable
      (Filter.Eventually.of_forall fun v ↦ ?_)
    have hμ_nn : 0 ≤ μ v := by dsimp only [μ]; positivity
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hμ_nn, Real.norm_of_nonneg hμ_nn]
    exact mul_le_of_le_one_left hμ_nn (hφ_bound (x - v * t))
  have hEN_deriv : ∀ x t : ℝ,
      HasDerivAt (fun y ↦ EN y t) (macroDensity (fun v ↦ δfN x v t)) x := by
    intro x t
    have h2 : HasDerivAt (fun y ↦ (-φ (y - t)) * cw) (p (x - t) * cw) x := by
      simpa using ((hnegφ_deriv (x - t)).comp x ((hasDerivAt_id x).sub_const t)).mul_const cw
    refine ((hE1_deriv x t).add h2).congr_deriv ?_
    rw [macroDensity_def, integral_add (hφμ_v_int x t) (hw_int.const_mul _), integral_const_mul]
  have hδfN_v_int : ∀ x t : ℝ, Integrable (fun v ↦ δfN x v t) volume := fun x t ↦
    (hφμ_v_int x t).add (hw_int.const_mul _)
  have hsol : isLinearizedTruncatedKineticSol 1 δfN mbar mN EN H := by
    rw [isLinearizedTruncatedKineticSol_iff]
    refine ⟨fun x v t ↦ (hδf_t_deriv x v t).differentiableAt,
      fun x v t ↦ (hδf_x_deriv x v t).differentiableAt,
      fun x t ↦ (hmN_x_deriv x t).differentiableAt,
      fun x t ↦ (hEN_deriv x t).differentiableAt, hδfN_v_int, fun x v t ↦ ?_,
      fun x t ↦ (hEN_deriv x t).deriv⟩
    rw [(hδf_t_deriv x v t).deriv, (hδf_x_deriv x v t).deriv, (hmN_x_deriv x t).deriv]
    have hEH0 : EN x t + H x t = 0 := by dsimp only [H]; ring
    rw [hEH0, zero_mul, add_zero]
    calc (-v * φ' (x - v * t)) * μ v + -p' (x - t) * w v +
          v * (φ' (x - v * t) * μ v + p' (x - t) * w v)
          = p' (x - t) * ((v - 1) * w v) := by ring
      _ = p' (x - t) * (Real.sqrt 2 * hermiteBasisFn 2 v) := by rw [hw_rel v]
      _ = Real.sqrt ((1 : ℕ) + 1) * p' (x - t) * hermiteBasisFn (1 + 1) v := by
        rw [show ((1 : ℕ) : ℝ) + 1 = 2 by norm_num]; ring
  have hinit : ∀ x v : ℝ, δfN x v 0 = δf₀ x v := fun x v ↦ by simp [δfN, δf₀]
  have hδf_prod : ∀ t ∈ Set.Ici (0 : ℝ),
      Integrable (Function.uncurry fun x v ↦ δfN x v t) (volume.prod volume) := fun t _ ↦
    (integrable_shear_mul hφ_cont hφ_int hμ_cont hμ_int t).add
      ((hp_int.comp_sub_right t).mul_prod hw_int)
  have hδf_x_int : ∀ v r : ℝ, Integrable (fun x ↦ δfN x v r) volume := fun v r ↦
    ((hφ_int.comp_sub_right (v * r)).mul_const (μ v)).add
      ((hp_int.comp_sub_right r).mul_const (w v))
  have hδfx_x_int : ∀ v : ℝ, ∀ t ∈ Set.Ici (0 : ℝ),
      Integrable (fun x ↦ deriv (fun y ↦ δfN y v t) x) volume := fun v t _ ↦ by
    have hrew : (fun x ↦ deriv (fun y ↦ δfN y v t) x) = fun x ↦
        φ' (x - v * t) * μ v + p' (x - t) * w v := funext fun x ↦ (hδf_x_deriv x v t).deriv
    rw [hrew]; exact ((hφ'_int.comp_sub_right (v * t)).mul_const (μ v)).add
      ((hp'_int.comp_sub_right t).mul_const (w v))
  have hδft_dom : ∀ v : ℝ, ∀ t ∈ Set.Ici (0 : ℝ), ∃ ε > 0, ∃ bound : ℝ → ℝ,
      Integrable bound volume ∧
      ∀ x : ℝ, ∀ r ∈ Metric.ball t ε, |deriv (fun s ↦ δfN x v s) r| ≤ bound x := by
    intro v t _
    let R₁ : ℝ := |v| * (|t| + 1); let R₂ : ℝ := |t| + 1
    let C₁ : ℝ := |v| * |μ v| * (4 * Real.exp (R₁ ^ 2 / 4))
    let C₂ : ℝ := |w v| * (64 * Real.exp (R₂ ^ 2 / 4))
    refine ⟨1, zero_lt_one, fun x ↦ (C₁ + C₂) * Real.exp (-(1 / 8 : ℝ) * x ^ 2),
      (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 8)).const_mul (C₁ + C₂), ?_⟩
    intro x r hr
    rw [Metric.mem_ball, Real.dist_eq] at hr
    have hr_le : |r| ≤ R₂ := by dsimp only [R₂]; linarith [abs_sub_abs_le_abs_sub r t]
    have hvr_sq : (v * r) ^ 2 ≤ R₁ ^ 2 := by
      rw [← sq_abs (v * r)]; exact pow_le_pow_left₀ (abs_nonneg _)
        (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hr_le (abs_nonneg v)) 2
    have hr_sq : r ^ 2 ≤ R₂ ^ 2 := by
      rw [← sq_abs r]; exact pow_le_pow_left₀ (abs_nonneg _) hr_le 2
    let u₁ : ℝ := x - v * r; let u₂ : ℝ := x - r
    have hpoly1 : |u₁ ^ 2 - 1| ≤ 4 * Real.exp (u₁ ^ 2 / 4) :=
      ((by rw [abs_sub_le_iff]; constructor <;> linarith [sq_nonneg u₁] :
        |u₁ ^ 2 - 1| ≤ u₁ ^ 2 + 1).trans (by linarith)).trans
        (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by norm_num))
    have hquad1 : -(u₁ ^ 2 / 4) ≤ -(1 / 8 : ℝ) * x ^ 2 + R₁ ^ 2 / 4 := by
      have hsq : 0 ≤ (x / 2 - v * r) ^ 2 := sq_nonneg _; dsimp only [u₁]; nlinarith
    have hterm1 : |(-v * φ' (x - v * r)) * μ v| ≤ C₁ * Real.exp (-(1 / 8 : ℝ) * x ^ 2) := by
      dsimp only [φ', u₁]
      rw [abs_mul, abs_mul, abs_neg, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc |v| * (|u₁ ^ 2 - 1| * Real.exp (-(u₁ ^ 2 / 2))) * |μ v|
          = (|v| * |μ v|) * (|u₁ ^ 2 - 1| * Real.exp (-(u₁ ^ 2 / 2))) := by ring
        _ ≤ (|v| * |μ v|) * ((4 * Real.exp (u₁ ^ 2 / 4)) * Real.exp (-(u₁ ^ 2 / 2))) := by gcongr
        _ = (|v| * |μ v|) * (4 * Real.exp (-(u₁ ^ 2 / 4))) := by
              rw [mul_assoc (4 : ℝ), ← Real.exp_add]; congr 3; ring
        _ ≤ (|v| * |μ v|) * (4 * Real.exp (-(1 / 8 : ℝ) * x ^ 2 + R₁ ^ 2 / 4)) := by gcongr
        _ = C₁ * Real.exp (-(1 / 8 : ℝ) * x ^ 2) := by rw [Real.exp_add]; dsimp only [C₁]; ring
    have hpoly2 : |u₂ ^ 3 - 3 * u₂| ≤ 64 * Real.exp (u₂ ^ 2 / 4) := by
      have ha : |u₂| ≤ 8 * (u₂ ^ 2 / 8 + 1) := by
        nlinarith [sq_nonneg (|u₂| - 1), sq_abs u₂]
      have hc : |u₂ ^ 3 - 3 * u₂| ≤ |u₂| * (u₂ ^ 2 + 3) := by
        rw [show u₂ ^ 3 - 3 * u₂ = u₂ * (u₂ ^ 2 - 3) by ring, abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [abs_sub_le_iff]; constructor <;> linarith [sq_nonneg u₂]
      have hd : (u₂ ^ 2 / 8 + 1) ^ 2 ≤ Real.exp (u₂ ^ 2 / 4) :=
        (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) 2).trans_eq
          (by rw [sq, ← Real.exp_add]; congr 1; ring)
      calc |u₂ ^ 3 - 3 * u₂| ≤ |u₂| * (u₂ ^ 2 + 3) := hc
        _ ≤ (8 * (u₂ ^ 2 / 8 + 1)) * (8 * (u₂ ^ 2 / 8 + 1)) :=
              mul_le_mul ha (by linarith) (by positivity) (by positivity)
        _ = 64 * (u₂ ^ 2 / 8 + 1) ^ 2 := by ring
        _ ≤ 64 * Real.exp (u₂ ^ 2 / 4) := by gcongr
    have hquad2 : -(u₂ ^ 2 / 4) ≤ -(1 / 8 : ℝ) * x ^ 2 + R₂ ^ 2 / 4 := by
      have hsq : 0 ≤ (x / 2 - r) ^ 2 := sq_nonneg _; dsimp only [u₂]; nlinarith
    have hterm2 : |(-p' (x - r)) * w v| ≤ C₂ * Real.exp (-(1 / 8 : ℝ) * x ^ 2) := by
      dsimp only [p', u₂]; rw [abs_mul, abs_neg, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc |u₂ ^ 3 - 3 * u₂| * Real.exp (-(u₂ ^ 2 / 2)) * |w v|
          = |w v| * (|u₂ ^ 3 - 3 * u₂| * Real.exp (-(u₂ ^ 2 / 2))) := by ring
        _ ≤ |w v| * ((64 * Real.exp (u₂ ^ 2 / 4)) * Real.exp (-(u₂ ^ 2 / 2))) := by gcongr
        _ = |w v| * (64 * Real.exp (-(u₂ ^ 2 / 4))) := by
              rw [mul_assoc, ← Real.exp_add]; congr 3; ring
        _ ≤ |w v| * (64 * Real.exp (-(1 / 8 : ℝ) * x ^ 2 + R₂ ^ 2 / 4)) := by gcongr
        _ = C₂ * Real.exp (-(1 / 8 : ℝ) * x ^ 2) := by rw [Real.exp_add]; dsimp only [C₂]; ring
    rw [(hδf_t_deriv x v r).deriv]
    exact (abs_add_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq (by ring))
  have hδft_x_int : ∀ v : ℝ, ∀ t ∈ Set.Ici (0 : ℝ),
      Integrable (fun x ↦ deriv (fun s ↦ δfN x v s) t) volume := fun v t _ ↦ by
    have hrew : (fun x ↦ deriv (fun s ↦ δfN x v s) t) = fun x ↦
        (-v * φ' (x - v * t)) * μ v + (-p' (x - t)) * w v :=
          funext fun x ↦ (hδf_t_deriv x v t).deriv
    rw [hrew]; exact ((hφ'_int.comp_sub_right (v * t)).mul_const (-v * μ v) |>.congr
      (Filter.Eventually.of_forall fun x ↦ by ring)).add
      (((hp'_int.comp_sub_right t).neg).mul_const (w v))
  have hmN_int : ∀ t ∈ Set.Ici (0 : ℝ), Integrable (fun x ↦ mN x t) volume := fun t _ ↦
    hp_int.comp_sub_right t
  have hmN'_int : ∀ t ∈ Set.Ici (0 : ℝ),
      Integrable (fun x ↦ deriv (fun y ↦ mN y t) x) volume := fun t _ ↦ by
    have hrew : (fun x ↦ deriv (fun y ↦ mN y t) x) = fun x ↦ p' (x - t) :=
      funext fun x ↦ (hmN_x_deriv x t).deriv
    rw [hrew]; exact hp'_int.comp_sub_right t
  have hEN_int : ∀ t ∈ Set.Ici (0 : ℝ), Integrable (fun x ↦ EN x t) volume := fun t _ ↦
    (integrable_shear_mul hg_cont hg_int hμ_cont hμ_int t).integral_prod_left.add
      ((hφ_int.comp_sub_right t).neg.mul_const cw)
  have hH_int : ∀ t ∈ Set.Ici (0 : ℝ), Integrable (fun x ↦ H x t) volume := fun t ht ↦
    (hEN_int t ht).neg
  have hEH_int : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable
      (fun τ ↦ spaceFourier (fun x ↦ (EN x τ : ℂ)) 1 +
        spaceFourier (fun x ↦ (H x τ : ℂ)) 1) volume 0 T := fun T _ ↦ by
    have hzero : (fun τ ↦ spaceFourier (fun x ↦ (EN x τ : ℂ)) 1 +
        spaceFourier (fun x ↦ (H x τ : ℂ)) 1) = 0 := by
      ext τ
      have hH_neg : spaceFourier (fun x ↦ (H x τ : ℂ)) 1 =
          -spaceFourier (fun x ↦ (EN x τ : ℂ)) 1 := by
        rw [spaceFourier_def, spaceFourier_def, ← integral_neg]
        congr 1 with x; dsimp only [H]; push_cast; ring
      rw [hH_neg, add_neg_cancel, Pi.zero_apply]
    rw [hzero]; exact IntervalIntegrable.zero
  have hmN_t_int : ∀ T : ℝ, 0 ≤ T →
      IntervalIntegrable (fun τ ↦ spaceFourier (fun x ↦ (mN x τ : ℂ)) 1) volume 0 T := fun T _ ↦ by
    have hrew : (fun τ ↦ spaceFourier (fun x ↦ (mN x τ : ℂ)) 1) =
        fun τ : ℝ ↦ Complex.exp (-Complex.I * (τ : ℂ)) *
          spaceFourier (fun u ↦ (p u : ℂ)) 1 :=
      funext fun τ ↦ spaceFourier_translate_real p τ
    rw [hrew]; exact (by fun_prop : Continuous fun τ : ℝ ↦
      Complex.exp (-Complex.I * (τ : ℂ)) *
        spaceFourier (fun u ↦ (p u : ℂ)) 1).intervalIntegrable 0 T
  have hmN_lap : IntegrableOn
      (fun t ↦ spaceFourier (fun x ↦ (mN x t : ℂ)) 1 * Complex.exp (-(1 : ℂ) * t))
      (Set.Ioi 0) :=
    (integrableOn_translate_lap p 1).congr_fun (fun t _ ↦ by dsimp only [mN]; rw [one_mul])
      measurableSet_Ioi
  have hδρ_lap : IntegrableOn
      (fun t ↦ spaceFourier (fun x ↦ ((macroDensity (fun v ↦ δfN x v t) : ℝ) : ℂ)) 1 *
        Complex.exp (-(1 : ℂ) * t)) (Set.Ioi 0) := by
    have h1_lap : IntegrableOn
        (fun t ↦ spaceFourier (fun x ↦ ((macroDensity (fun v ↦ φ (x - v * t) * μ v) : ℝ) : ℂ))
          1 * Complex.exp (-(1 : ℂ) * t)) (Set.Ioi 0) := by
      have hrew : ∀ t : ℝ,
          spaceFourier (fun x ↦ ((macroDensity (fun v ↦ φ (x - v * t) * μ v) : ℝ) : ℂ)) 1 =
            spaceFourier (fun x ↦ (φ x : ℂ)) 1 * Complex.exp (-(t ^ 2 / 2 : ℝ)) := fun t ↦ by
        have h := spaceFourier_macroDensity_shear hφ_cont hφ_int hμ_cont hμ_int 1 t
        dsimp only [μ] at h; rwa [mul_one, spaceFourier_gaussian_std t] at h
      simp_rw [hrew]; exact integrableOn_const_mul_cexp_neg_half_sq_lap _
    have h2_lap := integrableOn_translate_lap p (cw : ℂ)
    refine (h1_lap.add h2_lap).congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    have hsf_eq : spaceFourier (fun x ↦ ((macroDensity (fun v ↦ δfN x v t) : ℝ) : ℂ)) 1 =
        spaceFourier (fun x ↦ ((macroDensity (fun v ↦ φ (x - v * t) * μ v) : ℝ) : ℂ)) 1 +
          (cw : ℂ) * spaceFourier (fun x ↦ (p (x - t) : ℂ)) 1 := by
      have hA : Integrable (fun x ↦ ((macroDensity (fun v ↦ φ (x - v * t) * μ v) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (1 : ℝ) * x)) volume := by
        simpa only [macroDensity_def, Function.uncurry_apply_pair] using
          integrable_ofReal_mul_fourier_exp
            (integrable_shear_mul hφ_cont hφ_int hμ_cont hμ_int t).integral_prod_left 1
      have hB := (integrable_ofReal_mul_fourier_exp (hp_int.comp_sub_right t) 1).const_mul (cw : ℂ)
      have hmacro : ∀ x : ℝ, macroDensity (fun v ↦ δfN x v t) =
          macroDensity (fun v ↦ φ (x - v * t) * μ v) + cw * p (x - t) := fun x ↦ by
        have h1v : Integrable (fun v ↦ φ (x - v * t) * μ v) volume := by
          refine hμ_int.norm.mono'
            (by fun_prop : Continuous fun v ↦ φ (x - v * t) * μ v).aestronglyMeasurable
            (Filter.Eventually.of_forall fun v ↦ ?_)
          have hμ_nn : 0 ≤ μ v := by dsimp only [μ]; positivity
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hμ_nn, Real.norm_of_nonneg hμ_nn]
          exact mul_le_of_le_one_left hμ_nn (hφ_bound (x - v * t))
        rw [macroDensity_def, macroDensity_def, integral_add h1v (hw_int.const_mul _),
          integral_const_mul]
        dsimp only [cw]; ring
      rw [spaceFourier_def, spaceFourier_def, spaceFourier_def, ← integral_const_mul,
        ← integral_add hA hB]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [hmacro x]; push_cast; ring
    simp only [Pi.add_apply, hsf_eq, add_mul]
  have hH_lap : IntegrableOn
      (fun t ↦ spaceFourier (fun x ↦ (H x t : ℂ)) 1 * Complex.exp (-(1 : ℂ) * t))
      (Set.Ioi 0) := by
    have h1_lap : IntegrableOn
        (fun t ↦ spaceFourier (fun x ↦ ((∫ v : ℝ, g (x - v * t) * μ v : ℝ) : ℂ)) 1 *
          Complex.exp (-(1 : ℂ) * t)) (Set.Ioi 0) := by
      have hrew : ∀ t : ℝ,
          spaceFourier (fun x ↦ ((∫ v : ℝ, g (x - v * t) * μ v : ℝ) : ℂ)) 1 =
            spaceFourier (fun x ↦ (g x : ℂ)) 1 * Complex.exp (-(t ^ 2 / 2 : ℝ)) := fun t ↦ by
        have h := spaceFourier_macroDensity_shear hg_cont hg_int hμ_cont hμ_int 1 t
        dsimp only [μ] at h; rw [mul_one, spaceFourier_gaussian_std t] at h
        simpa only [macroDensity_def] using h
      simp_rw [hrew]; exact integrableOn_const_mul_cexp_neg_half_sq_lap _
    have h2_lap := integrableOn_translate_lap φ (-(cw : ℂ))
    refine (h1_lap.add h2_lap).neg.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    have hA : Integrable (fun x ↦ ((∫ v : ℝ, g (x - v * t) * μ v : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (1 : ℝ) * x)) volume :=
      integrable_ofReal_mul_fourier_exp
        (integrable_shear_mul hg_cont hg_int hμ_cont hμ_int t).integral_prod_left 1
    have hB := (integrable_ofReal_mul_fourier_exp (hφ_int.comp_sub_right t) 1).const_mul (-(cw : ℂ))
    have hsf_eq : spaceFourier (fun x ↦ (EN x t : ℂ)) 1 =
        spaceFourier (fun x ↦ ((∫ v : ℝ, g (x - v * t) * μ v : ℝ) : ℂ)) 1 +
          (-(cw : ℂ)) * spaceFourier (fun x ↦ (φ (x - t) : ℂ)) 1 := by
      rw [spaceFourier_def, spaceFourier_def, spaceFourier_def, ← integral_const_mul,
        ← integral_add hA hB]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only [EN]; push_cast; ring
    have hH_neg : spaceFourier (fun x ↦ (H x t : ℂ)) 1 =
      -spaceFourier (fun x ↦ (EN x t : ℂ)) 1 := by
      rw [spaceFourier_def, spaceFourier_def, ← integral_neg]
      congr 1 with x; dsimp only [H]; push_cast; ring
    simp only [Pi.neg_apply, Pi.add_apply, hH_neg, hsf_eq]
    ring
  have hU_re_pos :
      0 < (timeLaplace (fun t ↦ hatUKernel (truncatedEquilibrium 1 mbar) 1 t) 1).re := by
    rw [htrunc_eq]; exact timeLaplace_hatUKernel_gaussian_pos
  have hU_ne : timeLaplace (fun t ↦ hatUKernel (truncatedEquilibrium 1 mbar) 1 t) 1 ≠ 0 := by
    intro h0; rw [h0, Complex.zero_re] at hU_re_pos; exact lt_irrefl 0 hU_re_pos
  have hden : 1 + timeLaplace (fun t ↦ hatUKernel (truncatedEquilibrium 1 mbar) 1 t) 1 ≠ 0 := by
    intro h0; have hre := congrArg Complex.re h0
    rw [Complex.add_re, Complex.one_re, Complex.zero_re] at hre; linarith
  have hmN00 : mN 0 0 ≠ 0 := by simp [mN, p]
  have hEN00 : EN 0 0 ≠ 0 := by
    have hEN1 : EN 0 0 = 1 := by
      dsimp only [EN, g, φ]
      simp only [sub_zero, mul_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, neg_zero,
        Real.exp_zero, mul_one, zero_mul, add_zero]
      simp_rw [one_mul]; rw [hμ_gauss]
      exact ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 one_ne_zero
    rw [hEN1]; exact one_ne_zero
  have hH00 : H 0 0 ≠ 0 := by dsimp only [H]; exact neg_ne_zero.mpr hEN00
  have htk := truncated_kinetic_linearized_perturb_of_pde (by simp : (0 : ℝ) < (1 : ℂ).re)
    hsol hinit hδf_prod hδf_x_int hδfx_x_int hδft_x_int hδft_dom
    hmN_int hmN'_int hEN_int hH_int hEH_int hmN_t_int hδρ_lap hH_lap
    hmN_lap hden
  exact ⟨δfN, δf₀, mbar, mN, EN, H, hsol, hinit, hδf_prod, hδf_x_int, hδfx_x_int,
    hδft_x_int, hδft_dom, hmN_int, hmN'_int, hEN_int, hH_int,
    hEH_int, hmN_t_int, hδρ_lap, hH_lap, hmN_lap, hU_re_pos, hden, hU_ne, hmN00, hEN00, hH00,
    fun x t ↦ by dsimp only [H]; ring, htk⟩

end Papers.arxiv_2508_18412
