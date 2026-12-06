module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fadil Santosa, Tong Shi, "Analysis and
   Simulation of Plasmons in Graphene with Time- and Space-dependent Drude Weight",
   arXiv:2506.11390 (v1), https://arxiv.org/abs/2506.11390v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_11390.CurrentDensityPIDE

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Spatial-Fourier Convolution, Dimensionless Rescaling, and Wavy Drude Regimes

This module formalizes the spatial-Fourier spectral convolution reduction (Section 3.1 Remark),
the dimensionless rescaling equivalence (Section 4.0), and the space- and time-modulated wavy Drude
weight regimes (Section 5) of Fadil Santosa and Tong Shi, *Analysis and Simulation of Plasmons in
Graphene with Time- and Space-dependent Drude Weight*, `arXiv:2506.11390v1`, in Lean with
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2506_11390.spaceFourier_mul_eq_spectral_conv`,
  `Papers.arxiv_2506_11390.spaceFourier_lhs_homogeneousDrude`: spatial-Fourier spectral
  convolution identities from Section 3.1 Remark.
- `Papers.arxiv_2506_11390.satisfiesCurrentPIDE_iff_nondim`: dimensionless rescaling
  equivalence for Section 4.0.
- `Papers.arxiv_2506_11390.wavyDrude`, `wavyDrude_pos`, `deriv_inv_wavyDrude_t`,
  `wavyDrude_sub_mul_bgCurrentReal`, `wavyDrude_copropagating_shift`,
  `wavyDrude_copropagating_product`, `wavyDrude_counterpropagating_product`,
  `resonantDrudeFreq`, `resonantDrudeFreq_sum_eq_electrostatic`: wavy Drude weight regimes and
  mode-coupling identities from Section 5.

## Source correspondence

- Spatial-Fourier spectral convolution remark: `paper2.tex`,
  Section 3.1 Remark (lines 515–545).
- Dimensionless rescaling equivalence: Section 4.0 (`\label{v equanondim}`, lines 630–646).
- Wavy Drude weight and perturbational regimes: Section 5 (`\label{Section 5}`, lines 1039–1081).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal Topology Real ContDiff FourierTransform Interval

namespace Papers.arxiv_2506_11390

/-! ### 1. Spatial-Fourier Spectral Convolution Equation (Section 3.1 Remark) -/

/-- Spectral convolution theorem for spatial Fourier transforms: for `L¹` spatial profiles
`a, b : ℝ → ℂ` whose spectra `ξ ↦ spaceFourier (fun x _ ↦ a x) ξ 0` and
`ξ ↦ spaceFourier (fun x _ ↦ b x) ξ 0` are integrable,
$$\mathcal{F}_x\{a \cdot b\}(\xi) =
\frac{1}{2\pi} \int_{-\infty}^\infty
\widetilde{a}(\xi - \eta)\,\widetilde{b}(\eta)\,\mathrm{d}\eta.$$ -/
theorem spaceFourier_mul_eq_spectral_conv
    {a b : ℝ → ℂ} (ha_cont : Continuous a) (hb_cont : Continuous b)
    (ha_int : Integrable a) (hb_int : Integrable b)
    (hFa_int : Integrable (fun ξ ↦ spaceFourier (fun x _ ↦ a x) ξ 0))
    (hFb_int : Integrable (fun ξ ↦ spaceFourier (fun x _ ↦ b x) ξ 0)) (ξ : ℝ) :
    spaceFourier (fun x _ ↦ a x * b x) ξ 0 =
      (1 / (2 * Real.pi : ℂ)) *
        ∫ η : ℝ, spaceFourier (fun x _ ↦ a x) (ξ - η) 0 *
          spaceFourier (fun x _ ↦ b x) η 0 := by
  let Fa : ℝ → ℂ := fun ζ ↦ spaceFourier (fun x _ ↦ a x) ζ 0
  let Fb : ℝ → ℂ := fun η ↦ spaceFourier (fun x _ ↦ b x) η 0
  have ha_inv : ∀ x : ℝ, a x =
      (1 / (2 * Real.pi : ℂ)) * ∫ ζ : ℝ, Fa ζ * Complex.exp (Complex.I * ζ * x) := fun x ↦ by
    simpa [Fa, invSpaceFourier_def] using
      (invSpaceFourier_spaceFourier_eq (u := fun y _ ↦ a y) ha_cont ha_int hFa_int x).symm
  have hb_inv : ∀ x : ℝ, b x =
      (1 / (2 * Real.pi : ℂ)) * ∫ η : ℝ, Fb η * Complex.exp (Complex.I * η * x) := fun x ↦ by
    simpa [Fb, invSpaceFourier_def] using
      (invSpaceFourier_spaceFourier_eq (u := fun y _ ↦ b y) hb_cont hb_int hFb_int x).symm
  have hprod_eq : (fun x : ℝ ↦ (a x * b x) * Complex.exp (-Complex.I * ξ * x)) =
      fun x : ℝ ↦ a x *
        ((1 / (2 * Real.pi : ℂ)) *
          ∫ η : ℝ, Fb η * Complex.exp (-Complex.I * (ξ - η) * x)) := by
    ext x
    rw [hb_inv x, mul_assoc]
    congr 1
    have hmul1 : (1 / (2 * Real.pi : ℂ) * ∫ η : ℝ, Fb η * Complex.exp (Complex.I * η * x)) *
          Complex.exp (-Complex.I * ξ * x) =
        (1 / (2 * Real.pi : ℂ)) *
          ((∫ η : ℝ, Fb η * Complex.exp (Complex.I * η * x)) *
            Complex.exp (-Complex.I * ξ * x)) := by ring
    rw [hmul1, ← integral_mul_const]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun η ↦ ?_)
    have he_eq : (Fb η * Complex.exp (Complex.I * η * x)) * Complex.exp (-Complex.I * ξ * x) =
        Fb η * Complex.exp (-Complex.I * (ξ - η) * x) := by
      rw [mul_assoc, ← Complex.exp_add]
      congr 2; ring
    exact he_eq
  rw [spaceFourier_def, hprod_eq]
  have ha_mul : (∫ x : ℝ, a x * ((1 / (2 * Real.pi : ℂ)) *
        ∫ η : ℝ, Fb η * Complex.exp (-Complex.I * (ξ - η) * x))) =
      (1 / (2 * Real.pi : ℂ)) *
        ∫ x : ℝ, ∫ η : ℝ, a x * (Fb η * Complex.exp (-Complex.I * (ξ - η) * x)) := by
    have hpull : (fun x : ℝ ↦ a x * ((1 / (2 * Real.pi : ℂ)) *
          ∫ η : ℝ, Fb η * Complex.exp (-Complex.I * (ξ - η) * x))) =
        fun x : ℝ ↦ (1 / (2 * Real.pi : ℂ)) *
          ∫ η : ℝ, a x * (Fb η * Complex.exp (-Complex.I * (ξ - η) * x)) := by
      ext x
      have hin : a x * ((1 / (2 * Real.pi : ℂ)) *
            ∫ η : ℝ, Fb η * Complex.exp (-Complex.I * (ξ - η) * x)) =
          (1 / (2 * Real.pi : ℂ)) *
            (a x * ∫ η : ℝ, Fb η * Complex.exp (-Complex.I * (ξ - η) * x)) := by ring
      rw [hin, ← integral_const_mul]
    rw [hpull, integral_const_mul]
  rw [ha_mul]
  congr 1
  let G : ℝ × ℝ → ℂ := fun p ↦ a p.1 * (Fb p.2 * Complex.exp (-Complex.I * (ξ - p.2) * p.1))
  have hG_meas : AEStronglyMeasurable G (volume.prod volume) := by
    have hFb_cont : Continuous Fb := by
      have hfb : Fb = fun η : ℝ ↦ ∫ x : ℝ, b x * Complex.exp (-Complex.I * (η : ℂ) * (x : ℂ)) := by
        ext η; dsimp [Fb]; rw [spaceFourier_def]
      rw [hfb]
      refine continuous_of_dominated
        (F := fun (η : ℝ) (x : ℝ) ↦ b x * Complex.exp (-Complex.I * (η : ℂ) * (x : ℂ)))
        (bound := fun x ↦ ‖b x‖) ?_ ?_ hb_int.norm ?_
      · intro η; exact (hb_cont.mul (by fun_prop)).aestronglyMeasurable
      · intro η; exact Eventually.of_forall fun x ↦ by
          have hexp : ‖Complex.exp (-Complex.I * (η : ℂ) * (x : ℂ))‖ = 1 := by
            have harg : -Complex.I * (η : ℂ) * (x : ℂ) = ((-η * x : ℝ) : ℂ) * Complex.I := by
              push_cast; ring
            rw [harg, Complex.norm_exp_ofReal_mul_I]
          rw [norm_mul, hexp, mul_one]
      · exact Eventually.of_forall fun x ↦ by fun_prop
    exact ((ha_cont.comp continuous_fst).mul
      ((hFb_cont.comp continuous_snd).mul (by fun_prop))).aestronglyMeasurable
  have hG_int : Integrable G (volume.prod volume) := by
    refine (ha_int.norm.mul_prod hFb_int.norm).mono' hG_meas (Eventually.of_forall fun p ↦ ?_)
    dsimp [G, Fb]
    have hexp_norm : ‖Complex.exp (-Complex.I * ((ξ : ℂ) - (p.2 : ℂ)) * (p.1 : ℂ))‖ = 1 := by
      have harg : -Complex.I * ((ξ : ℂ) - (p.2 : ℂ)) * (p.1 : ℂ) =
          ((-(ξ - p.2) * p.1 : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, norm_mul, hexp_norm, mul_one]
  rw [integral_integral_swap hG_int]
  refine integral_congr_ae (Eventually.of_forall fun η ↦ ?_)
  dsimp [G, Fa, Fb]
  have heq : (∫ x : ℝ, a x * (spaceFourier (fun x' _ ↦ b x') η 0 *
        Complex.exp (-Complex.I * (ξ - η) * x))) =
      spaceFourier (fun x' _ ↦ a x') (ξ - η) 0 * spaceFourier (fun x' _ ↦ b x') η 0 := by
    have hin : (fun x : ℝ ↦ a x * (spaceFourier (fun x' _ ↦ b x') η 0 *
          Complex.exp (-Complex.I * (ξ - η) * x))) =
        fun x : ℝ ↦ (a x * Complex.exp (-Complex.I * (ξ - η) * x)) *
          spaceFourier (fun x' _ ↦ b x') η 0 := by
      ext x; ring
    rw [hin, integral_mul_const, spaceFourier_def, spaceFourier_def, Complex.ofReal_sub]
  exact heq

/-- Spectral simplification when the Drude weight depends only on time ($D(x, t) = D(t)$):
spatial multiplication by $D(t)$ commutes with `spaceFourier`, reducing the spectral convolution
operator in Section 3.1 Remark directly to pointwise multiplication in $\xi$. -/
theorem spaceFourier_lhs_homogeneousDrude
    {μ ε : ℝ} (τ : ℝ≥0∞) (D₀ : ℝ → ℝ) {j : ℝ → ℝ → ℂ} {t : ℝ}
    (hInt1 : Integrable (fun x ↦ deriv (fun t' ↦ j x t') t))
    (hInt2 : Integrable (fun x ↦ j x t))
    (hInt3 : Integrable (fun x ↦
      invSpaceFourier
        (fun ξ t₁ ↦ causalConv (fun τ' ↦ (besselKernelK1 (waveSpeed μ ε) ξ τ' : ℂ))
          (fun τ' ↦ spaceFourier j ξ τ') t₁) x t))
    (ξ : ℝ) :
    spaceFourier (fun x t₁ ↦
      deriv (fun t' ↦ j x t') t₁ +
        ((dampingRate τ + (waveImpedance μ ε / 2) * D₀ t₁ : ℝ) : ℂ) * j x t₁ +
        ((waveImpedance μ ε / 2 * D₀ t₁ : ℝ) : ℂ) *
          invSpaceFourier
            (fun ζ t₂ ↦ causalConv (fun τ' ↦ (besselKernelK1 (waveSpeed μ ε) ζ τ' : ℂ))
              (fun τ' ↦ spaceFourier j ζ τ') t₂) x t₁) ξ t =
      spaceFourier (fun x t₁ ↦ deriv (fun t' ↦ j x t') t₁) ξ t +
        ((dampingRate τ + (waveImpedance μ ε / 2) * D₀ t : ℝ) : ℂ) * spaceFourier j ξ t +
        ((waveImpedance μ ε / 2 * D₀ t : ℝ) : ℂ) *
          spaceFourier (fun x t₁ ↦ invSpaceFourier
            (fun ζ t₂ ↦ causalConv (fun τ' ↦ (besselKernelK1 (waveSpeed μ ε) ζ τ' : ℂ))
              (fun τ' ↦ spaceFourier j ζ τ') t₂) x t₁) ξ t := by
  let e : ℝ → ℂ := fun x ↦ Complex.exp (-Complex.I * ξ * x)
  have he_norm : ∀ x : ℝ, ‖e x‖ = 1 := fun x ↦ by
    dsimp [e]
    have harg : -Complex.I * (ξ : ℂ) * x = ((-ξ * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hi1 : Integrable (fun x ↦ deriv (fun t' ↦ j x t') t * e x) := by
    refine hInt1.norm.mono'
      ((hInt1.aestronglyMeasurable).mul (by fun_prop : Continuous e).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by simp [he_norm])
  have hi2 : Integrable (fun x ↦ ((dampingRate τ + (waveImpedance μ ε / 2) * D₀ t : ℝ) : ℂ) *
      (j x t * e x)) := by
    refine (hInt2.norm.const_mul _).mono'
      (((hInt2.aestronglyMeasurable).mul
        (by fun_prop : Continuous e).aestronglyMeasurable).const_mul _)
      (Eventually.of_forall fun x ↦ by
        simp only [norm_mul, he_norm, mul_one]; exact le_rfl)
  have hi3 : Integrable (fun x ↦ ((waveImpedance μ ε / 2 * D₀ t : ℝ) : ℂ) *
      (invSpaceFourier
        (fun ζ t₂ ↦ causalConv (fun τ' ↦ (besselKernelK1 (waveSpeed μ ε) ζ τ' : ℂ))
          (fun τ' ↦ spaceFourier j ζ τ') t₂) x t * e x)) := by
    refine (hInt3.norm.const_mul _).mono'
      (((hInt3.aestronglyMeasurable).mul
        (by fun_prop : Continuous e).aestronglyMeasurable).const_mul _)
      (Eventually.of_forall fun x ↦ by
        simp only [norm_mul, he_norm, mul_one]; exact le_rfl)
  rw [spaceFourier_def, spaceFourier_def, spaceFourier_def, spaceFourier_def]
  have hcongr : (fun x : ℝ ↦ (deriv (fun t' ↦ j x t') t +
        ((dampingRate τ + (waveImpedance μ ε / 2) * D₀ t : ℝ) : ℂ) * j x t +
        ((waveImpedance μ ε / 2 * D₀ t : ℝ) : ℂ) *
          invSpaceFourier
            (fun ζ t₂ ↦ causalConv (fun τ' ↦ (besselKernelK1 (waveSpeed μ ε) ζ τ' : ℂ))
              (fun τ' ↦ spaceFourier j ζ τ') t₂) x t) * Complex.exp (-Complex.I * ξ * x)) =
      fun x : ℝ ↦ (deriv (fun t' ↦ j x t') t * e x +
        ((dampingRate τ + (waveImpedance μ ε / 2) * D₀ t : ℝ) : ℂ) * (j x t * e x)) +
        ((waveImpedance μ ε / 2 * D₀ t : ℝ) : ℂ) *
          (invSpaceFourier
            (fun ζ t₂ ↦ causalConv (fun τ' ↦ (besselKernelK1 (waveSpeed μ ε) ζ τ' : ℂ))
              (fun τ' ↦ spaceFourier j ζ τ') t₂) x t * e x) := by
    ext x; dsimp [e]; ring
  rw [hcongr]
  have h12 : (∫ x : ℝ, (deriv (fun t' ↦ j x t') t * e x +
        ((dampingRate τ + (waveImpedance μ ε / 2) * D₀ t : ℝ) : ℂ) * (j x t * e x)) +
        ((waveImpedance μ ε / 2 * D₀ t : ℝ) : ℂ) *
          (invSpaceFourier
            (fun ζ t₂ ↦ causalConv (fun τ' ↦ (besselKernelK1 (waveSpeed μ ε) ζ τ' : ℂ))
              (fun τ' ↦ spaceFourier j ζ τ') t₂) x t * e x)) =
      (∫ x : ℝ, deriv (fun t' ↦ j x t') t * e x +
        ((dampingRate τ + (waveImpedance μ ε / 2) * D₀ t : ℝ) : ℂ) * (j x t * e x)) +
      (∫ x : ℝ, ((waveImpedance μ ε / 2 * D₀ t : ℝ) : ℂ) *
        (invSpaceFourier
          (fun ζ t₂ ↦ causalConv (fun τ' ↦ (besselKernelK1 (waveSpeed μ ε) ζ τ' : ℂ))
            (fun τ' ↦ spaceFourier j ζ τ') t₂) x t * e x)) :=
    integral_add (hi1.add hi2) hi3
  rw [h12, integral_add hi1 hi2, integral_const_mul, integral_const_mul]

/-! ### 2. Dimensionless Rescaling Equivalence (Section 4.0) -/

/-- Exact chain-rule and light-cone scaling equivalence between the dimensional current-density
PIDE `SatisfiesCurrentPIDE μ ε τ D ξ₀ s₀ γ₀ v` and its nondimensional reduction
`SatisfiesNondimCurrentPIDE τ* D* ξ₀* s₀* γ₀* v*` under $x = L x^*$, $t = T t^*$ with $T = L / c$,
$\tau^* = \tau / T$, $D^* = T \eta D$, $\xi_0^* = L \xi_0$, $s_0^* = T s_0$, $\gamma_0^* = L
\gamma_0$, and $v^*(x^*, t^*) = v(L x^*, T t^*) / T$ (`\label{v equanondim}`, Section 4.0). -/
theorem satisfiesCurrentPIDE_iff_nondim
    {μ ε L : ℝ} (hμ : 0 < μ) (hε : 0 < ε) (hL : 0 < L)
    (τ : ℝ≥0∞) (D : ℝ → ℝ → ℝ) (ξ₀ : ℝ) (s₀ γ₀ : ℂ) (v : ℝ → ℝ → ℂ)
    (hv_c2x : ∀ _x t : ℝ, ContDiff ℝ 2 (fun y ↦ v y t))
    (hv_diff_t : ∀ x t : ℝ, DifferentiableAt ℝ (fun u ↦ v x u) t)
    (hv_diff_tt : ∀ x t : ℝ, DifferentiableAt ℝ (fun s ↦ deriv (fun u ↦ v x u) s) t) :
    let c := waveSpeed μ ε
    let η := waveImpedance μ ε
    let T := L / c
    let τ_star : ℝ≥0∞ := τ / ENNReal.ofReal T
    let D_star : ℝ → ℝ → ℝ := fun x_s t_s ↦ T * η * D (L * x_s) (T * t_s)
    let ξ₀_star : ℝ := L * ξ₀
    let s₀_star : ℂ := (T : ℂ) * s₀
    let γ₀_star : ℂ := (L : ℂ) * γ₀
    let v_star : ℝ → ℝ → ℂ := fun x_s t_s ↦ v (L * x_s) (T * t_s) / (T : ℂ)
    SatisfiesCurrentPIDE μ ε τ D ξ₀ s₀ γ₀ v ↔
      SatisfiesNondimCurrentPIDE τ_star D_star ξ₀_star s₀_star γ₀_star v_star := by
  intro c η T τ_star D_star ξ₀_star s₀_star γ₀_star v_star
  have hc_pos : 0 < c := waveSpeed_pos hμ hε
  have hT_pos : 0 < T := div_pos hL hc_pos
  have hT_ne : T ≠ 0 := hT_pos.ne'
  have hL_ne : L ≠ 0 := hL.ne'
  have hTC : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT_ne
  have hLC : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL_ne
  have hcT : c * T = L := by dsimp [T]; field_simp [hc_pos.ne']
  have hτ_eq : dampingRate τ_star = T * dampingRate τ := by
    dsimp [τ_star]
    rw [dampingRate_def, dampingRate_def, ENNReal.div_eq_inv_mul,
      ENNReal.mul_inv (by left; exact ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
        (by left; exact ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr hT_pos)), inv_inv]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hT_pos.le]
  have hv_scale_deriv1 : ∀ x_s t_s : ℝ,
      deriv (fun u ↦ v_star x_s u) t_s = deriv (fun u ↦ v (L * x_s) u) (T * t_s) := by
    intro x_s t_s
    have hcomp : HasDerivAt (fun u : ℝ ↦ v (L * x_s) (T * u))
        ((T : ℂ) * deriv (fun u ↦ v (L * x_s) u) (T * t_s)) t_s := by
      have hd_v := (hv_diff_t (L * x_s) (T * t_s)).hasDerivAt
      have hd_lin : HasDerivAt (fun u : ℝ ↦ T * u) T t_s := by
        simpa [mul_one] using (hasDerivAt_id' t_s).const_mul T
      have hsc : HasDerivAt (fun u : ℝ ↦ v (L * x_s) (T * u))
          (T • deriv (fun u ↦ v (L * x_s) u) (T * t_s)) t_s := by
        simpa only [Function.comp_def] using hd_v.scomp t_s hd_lin
      simpa only [Complex.real_smul] using hsc
    have hdiv := hcomp.div_const (T : ℂ)
    have hres : (T : ℂ) * deriv (fun u ↦ v (L * x_s) u) (T * t_s) / (T : ℂ) =
        deriv (fun u ↦ v (L * x_s) u) (T * t_s) := by
      field_simp [hTC]
    rw [hres] at hdiv
    exact hdiv.deriv
  have hv_scale_deriv2 : ∀ x_s t_s : ℝ,
      deriv (fun s ↦ deriv (fun u ↦ v_star x_s u) s) t_s =
        (T : ℂ) * deriv (fun s ↦ deriv (fun u ↦ v (L * x_s) u) s) (T * t_s) := by
    intro x_s t_s
    have hfn : (fun s : ℝ ↦ deriv (fun u ↦ v_star x_s u) s) =
        fun s ↦ deriv (fun u ↦ v (L * x_s) u) (T * s) := funext (hv_scale_deriv1 x_s)
    rw [hfn]
    have hd_v := (hv_diff_tt (L * x_s) (T * t_s)).hasDerivAt
    have hd_lin : HasDerivAt (fun u : ℝ ↦ T * u) T t_s := by
      simpa [mul_one] using (hasDerivAt_id' t_s).const_mul T
    have hsc : HasDerivAt (fun s : ℝ ↦ deriv (fun u ↦ v (L * x_s) u) (T * s))
        (T • deriv (fun s ↦ deriv (fun u ↦ v (L * x_s) u) s) (T * t_s)) t_s := by
      simpa only [Function.comp_def] using hd_v.scomp t_s hd_lin
    simpa only [Complex.real_smul] using hsc.deriv
  have hv_scale_xx : ∀ x_s t_s : ℝ,
      spatialSecondDeriv v_star x_s t_s =
        ((L ^ 2 / T : ℝ) : ℂ) * spatialSecondDeriv v (L * x_s) (T * t_s) := by
    intro x_s t_s
    have h1 : ∀ y_s : ℝ, deriv (fun z_s ↦ v_star z_s t_s) y_s =
        ((L / T : ℝ) : ℂ) * deriv (fun z ↦ v z (T * t_s)) (L * y_s) := fun y_s ↦ by
      have hd_v := ((hv_c2x (L * y_s) (T * t_s)).differentiable (by norm_num) (L * y_s)).hasDerivAt
      have hd_lin : HasDerivAt (fun z_s : ℝ ↦ L * z_s) L y_s := by
        simpa [mul_one] using (hasDerivAt_id' y_s).const_mul L
      have hsc : HasDerivAt (fun z_s : ℝ ↦ v (L * z_s) (T * t_s) / (T : ℂ))
          ((L • deriv (fun z ↦ v z (T * t_s)) (L * y_s)) / (T : ℂ)) y_s := by
        simpa only [Function.comp_def] using (hd_v.scomp y_s hd_lin).div_const (T : ℂ)
      have hres : (L • deriv (fun z ↦ v z (T * t_s)) (L * y_s)) / (T : ℂ) =
          ((L / T : ℝ) : ℂ) * deriv (fun z ↦ v z (T * t_s)) (L * y_s) := by
        rw [Complex.real_smul]; push_cast; ring
      rw [hres] at hsc
      exact hsc.deriv
    rw [spatialSecondDeriv_def]
    simp_rw [h1]
    have hc1 : ContDiff ℝ 1 (deriv (fun w ↦ v w (T * t_s))) :=
      (hv_c2x (L * x_s) (T * t_s)).iterate_deriv' 1 1
    have hd2_v : DifferentiableAt ℝ (deriv (fun w ↦ v w (T * t_s))) (L * x_s) :=
      hc1.differentiable one_ne_zero (L * x_s)
    have hd_lin : HasDerivAt (fun y_s : ℝ ↦ L * y_s) L x_s := by
      simpa [mul_one] using (hasDerivAt_id' x_s).const_mul L
    have hsc : HasDerivAt (fun y_s : ℝ ↦
        ((L / T : ℝ) : ℂ) * deriv (fun w ↦ v w (T * t_s)) (L * y_s))
        (((L / T : ℝ) : ℂ) * (L • deriv (deriv (fun w ↦ v w (T * t_s))) (L * x_s))) x_s := by
      simpa only [Function.comp_def] using
        (hd2_v.hasDerivAt.scomp x_s hd_lin).const_mul ((L / T : ℝ) : ℂ)
    have hres : ((L / T : ℝ) : ℂ) *
        (L • deriv (deriv (fun w ↦ v w (T * t_s))) (L * x_s)) =
        ((L ^ 2 / T : ℝ) : ℂ) * spatialSecondDeriv v (L * x_s) (T * t_s) := by
      rw [Complex.real_smul, spatialSecondDeriv_def]; push_cast; ring
    rw [hres] at hsc
    exact hsc.deriv
  have hLC_scale : ∀ x_s t_s : ℝ,
      lightConeOp 1 v_star x_s t_s = lightConeOp c v (L * x_s) (T * t_s) := by
    intro x_s t_s
    rw [lightConeOp_def, lightConeOp_def]
    have hsub_t : (∫ t' in (0 : ℝ)..(T * t_s), (1 / (t' : ℂ) ^ 2) *
          ∫ x' in (-c * t')..(c * t'),
            (Real.sqrt (c ^ 2 * t' ^ 2 - x' ^ 2) : ℂ) *
              spatialSecondDeriv v (L * x_s - x') (T * t_s - t')) =
        (T : ℂ) * ∫ t'_s in (0 : ℝ)..t_s, (1 / ((T * t'_s : ℝ) : ℂ) ^ 2) *
          ∫ x' in (-c * (T * t'_s))..(c * (T * t'_s)),
            (Real.sqrt (c ^ 2 * (T * t'_s) ^ 2 - x' ^ 2) : ℂ) *
              spatialSecondDeriv v (L * x_s - x') (T * t_s - T * t'_s) := by
      have hc_m := intervalIntegral.integral_comp_mul_left
        (fun t' : ℝ ↦ (1 / (t' : ℂ) ^ 2) *
          ∫ x' in (-c * t')..(c * t'),
            (Real.sqrt (c ^ 2 * t' ^ 2 - x' ^ 2) : ℂ) *
              spatialSecondDeriv v (L * x_s - x') (T * t_s - t'))
        hT_ne (a := 0) (b := t_s)
      rw [mul_zero] at hc_m
      have hc_m' : ∫ t' in (0 : ℝ)..(T * t_s), (1 / (t' : ℂ) ^ 2) *
            ∫ x' in (-c * t')..(c * t'),
              (Real.sqrt (c ^ 2 * t' ^ 2 - x' ^ 2) : ℂ) *
                spatialSecondDeriv v (L * x_s - x') (T * t_s - t') =
          (T : ℂ) * ∫ t'_s in (0 : ℝ)..t_s, (1 / ((T * t'_s : ℝ) : ℂ) ^ 2) *
            ∫ x' in (-c * (T * t'_s))..(c * (T * t'_s)),
              (Real.sqrt (c ^ 2 * (T * t'_s) ^ 2 - x' ^ 2) : ℂ) *
                spatialSecondDeriv v (L * x_s - x') (T * t_s - T * t'_s) := by
        rw [hc_m, Complex.real_smul]
        push_cast
        rw [← mul_assoc, mul_inv_cancel₀ hTC, one_mul]
      exact hc_m'
    rw [hsub_t, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t'_s _ ↦ ?_
    have hsub_x : (∫ x' in (-c * (T * t'_s))..(c * (T * t'_s)),
          (Real.sqrt (c ^ 2 * (T * t'_s) ^ 2 - x' ^ 2) : ℂ) *
            spatialSecondDeriv v (L * x_s - x') (T * t_s - T * t'_s)) =
        (L : ℂ) * ∫ x'_s in (-1 * t'_s)..(1 * t'_s),
          (Real.sqrt ((L * t'_s) ^ 2 - (L * x'_s) ^ 2) : ℂ) *
            spatialSecondDeriv v (L * (x_s - x'_s)) (T * (t_s - t'_s)) := by
      have hc_x := intervalIntegral.integral_comp_mul_left
        (fun x' : ℝ ↦ (Real.sqrt (c ^ 2 * (T * t'_s) ^ 2 - x' ^ 2) : ℂ) *
          spatialSecondDeriv v (L * x_s - x') (T * t_s - T * t'_s))
        hL_ne (a := -1 * t'_s) (b := 1 * t'_s)
      have ha_eq : L * (-1 * t'_s) = -c * (T * t'_s) := by rw [← hcT]; ring
      have hb_eq : L * (1 * t'_s) = c * (T * t'_s) := by rw [← hcT]; ring
      rw [ha_eq, hb_eq] at hc_x
      have hc_x' : (∫ x' in (-c * (T * t'_s))..(c * (T * t'_s)),
            (Real.sqrt (c ^ 2 * (T * t'_s) ^ 2 - x' ^ 2) : ℂ) *
              spatialSecondDeriv v (L * x_s - x') (T * t_s - T * t'_s)) =
          (L : ℂ) * ∫ x'_s in (-1 * t'_s)..(1 * t'_s),
            (Real.sqrt (c ^ 2 * (T * t'_s) ^ 2 - (L * x'_s) ^ 2) : ℂ) *
              spatialSecondDeriv v (L * x_s - L * x'_s) (T * t_s - T * t'_s) := by
        rw [hc_x, Complex.real_smul]
        push_cast
        have hmul_inv : ∀ z : ℂ, (L : ℂ) * ((L : ℂ)⁻¹ * z) = z := fun z ↦ by
          rw [← mul_assoc, mul_inv_cancel₀ hLC, one_mul]
        exact (hmul_inv _).symm
      rw [hc_x']
      congr 1
      refine intervalIntegral.integral_congr fun x'_s _ ↦ ?_
      have hc2 : c ^ 2 * (T * t'_s) ^ 2 = (L * t'_s) ^ 2 := by
        calc c ^ 2 * (T * t'_s) ^ 2 = ((c * T) * t'_s) ^ 2 := by ring
          _ = (L * t'_s) ^ 2 := by rw [hcT]
      rw [hc2]
      congr 2
      · ring
      · ring_nf
    rw [hsub_x]
    have hsqrt_eq : ∀ x'_s : ℝ,
        Real.sqrt ((L * t'_s) ^ 2 - (L * x'_s) ^ 2) = L * Real.sqrt (1 ^ 2 * t'_s ^ 2 - x'_s ^ 2) :=
      fun x'_s ↦ by
        have harg : (L * t'_s) ^ 2 - (L * x'_s) ^ 2 = L ^ 2 * (1 ^ 2 * t'_s ^ 2 - x'_s ^ 2) := by
          ring
        rw [harg, Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL.le]
    have hcongr_inner : (∫ x'_s in (-1 * t'_s)..(1 * t'_s),
          (Real.sqrt ((L * t'_s) ^ 2 - (L * x'_s) ^ 2) : ℂ) *
            spatialSecondDeriv v (L * (x_s - x'_s)) (T * (t_s - t'_s))) =
        (L : ℂ) * ∫ x'_s in (-1 * t'_s)..(1 * t'_s),
          (Real.sqrt (1 ^ 2 * t'_s ^ 2 - x'_s ^ 2) : ℂ) *
            spatialSecondDeriv v (L * (x_s - x'_s)) (T * (t_s - t'_s)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x'_s _ ↦ ?_
      rw [hsqrt_eq]; push_cast; ring
    have hcongr_lhs : (∫ x' in (-1 * t'_s)..(1 * t'_s),
          (Real.sqrt (1 ^ 2 * t'_s ^ 2 - x' ^ 2) : ℂ) *
            spatialSecondDeriv v_star (x_s - x') (t_s - t'_s)) =
        ((L ^ 2 / T : ℝ) : ℂ) * ∫ x'_s in (-1 * t'_s)..(1 * t'_s),
          (Real.sqrt (1 ^ 2 * t'_s ^ 2 - x'_s ^ 2) : ℂ) *
            spatialSecondDeriv v (L * (x_s - x'_s)) (T * (t_s - t'_s)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x'_s _ ↦ ?_
      rw [hv_scale_xx]; ring
    rw [hcongr_lhs, hcongr_inner]
    push_cast
    by_cases ht'_0 : t'_s = 0
    · subst ht'_0; simp
    · have ht'_c : (t'_s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht'_0
      field_simp [hTC, hLC, ht'_c]
  have hk_scale : ∀ t_s : ℝ,
      besselKernelK1 1 ξ₀_star t_s = T * besselKernelK1 c ξ₀ (T * t_s) := fun t_s ↦ by
    rw [besselKernelK1_eq_integral_besselJRadial, besselKernelK1_eq_integral_besselJRadial]
    have hc_m := intervalIntegral.integral_comp_mul_left
      (fun t' : ℝ ↦ (c * ξ₀) ^ 2 * Real.besselJRadial 1 (c * ξ₀ * t')) hT_ne (a := 0) (b := t_s)
    rw [mul_zero, smul_eq_mul] at hc_m
    have h_eq : ∫ t' in (0 : ℝ)..t_s,
          (1 * ξ₀_star) ^ 2 * Real.besselJRadial 1 (1 * ξ₀_star * t') =
        T ^ 2 * ∫ x' in (0 : ℝ)..t_s,
          (c * ξ₀) ^ 2 * Real.besselJRadial 1 (c * ξ₀ * (T * x')) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t'_s _ ↦ ?_
      dsimp [ξ₀_star]
      have h1 : 1 * (L * ξ₀) = T * (c * ξ₀) := by rw [← hcT]; ring
      have h2 : 1 * (L * ξ₀) * t'_s = c * ξ₀ * (T * t'_s) := by rw [← hcT]; ring
      rw [h2, h1]
      ring
    rw [h_eq, hc_m]
    field_simp [hT_ne]
  have hbgJ_scale : ∀ x_s t_s : ℝ,
      bgCurrent ξ₀_star s₀_star x_s t_s = bgCurrent ξ₀ s₀ (L * x_s) (T * t_s) := fun x_s t_s ↦ by
    simp only [bgCurrent_def, ξ₀_star, s₀_star]
    push_cast; ring_nf
  have hbgEx_scale : ∀ x_s t_s : ℝ,
      bgEx 1 ξ₀_star s₀_star γ₀_star x_s 0 t_s =
        (1 / (η : ℂ)) * bgEx ε ξ₀ s₀ γ₀ (L * x_s) 0 (T * t_s) := fun x_s t_s ↦ by
    simp only [bgEx_def, ξ₀_star, s₀_star, γ₀_star, η]
    simp only [abs_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    have hη_eq : (waveImpedance μ ε : ℂ) = (1 / (ε : ℂ)) * (1 / (c : ℂ)) := by
      have h := waveImpedance_eq_inv_eps_mul_inv_waveSpeed hμ hε
      have h' : ((waveImpedance μ ε : ℝ) : ℂ) = (((1 / ε) * (1 / c) : ℝ) : ℂ) := by
        rw [h]
      simpa using h'
    have hc_rel : (L : ℂ) / ((T : ℂ) * s₀) = (c : ℂ) / s₀ := by
      change (L : ℂ) / (((L / c : ℝ) : ℂ) * s₀) = (c : ℂ) / s₀
      have hcc : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
      push_cast; field_simp [hLC, hcc]
    have hε_ne : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
    have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
    have hη_ne : (waveImpedance μ ε : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (waveImpedance_pos hμ hε).ne'
    have hce : (waveImpedance μ ε : ℂ) * (c : ℂ) = (ε : ℂ)⁻¹ := by
      rw [hη_eq]; field_simp [hε_ne, hc_ne]
    calc ((L : ℂ) * γ₀ / ((1 : ℂ) * ((T : ℂ) * s₀))) *
          Complex.exp (Complex.I * ((L * ξ₀ : ℝ) : ℂ) * (x_s : ℂ)) *
          Complex.exp (-((T : ℂ) * s₀) * (t_s : ℂ))
        = (γ₀ * ((c : ℂ) / s₀)) * Complex.exp (Complex.I * (ξ₀ : ℂ) * ((L * x_s : ℝ) : ℂ)) *
            Complex.exp (-s₀ * ((T * t_s : ℝ) : ℂ)) := by
          have harg1 : Complex.I * ((L * ξ₀ : ℝ) : ℂ) * (x_s : ℂ) =
              Complex.I * (ξ₀ : ℂ) * ((L * x_s : ℝ) : ℂ) := by push_cast; ring
          have harg2 : -((T : ℂ) * s₀) * (t_s : ℂ) = -s₀ * ((T * t_s : ℝ) : ℂ) := by
            push_cast; ring
          rw [harg1, harg2, one_mul]
          have hcoef : (L : ℂ) * γ₀ / ((T : ℂ) * s₀) = γ₀ * ((c : ℂ) / s₀) := by
            rw [← hc_rel]; ring
          rw [hcoef]
      _ = (1 / (waveImpedance μ ε : ℂ)) *
            ((γ₀ / ((ε : ℂ) * s₀)) * Complex.exp (Complex.I * (ξ₀ : ℂ) * ((L * x_s : ℝ) : ℂ)) *
              Complex.exp (-s₀ * ((T * t_s : ℝ) : ℂ))) := by
          have hc_eq : (c : ℂ) = (1 / (waveImpedance μ ε : ℂ)) * (1 / (ε : ℂ)) := by
            rw [div_eq_mul_inv, one_mul, one_div, ← hce]
            field_simp [hη_ne]
          rw [hc_eq]; ring
  have hconv_scale : ∀ x_s t_s : ℝ,
      causalConv (fun τ' ↦ (besselKernelK1 1 ξ₀_star τ' : ℂ))
          (fun τ' ↦ bgCurrent ξ₀_star s₀_star x_s τ') t_s =
        causalConv (fun τ' ↦ (besselKernelK1 c ξ₀ τ' : ℂ))
          (fun τ' ↦ bgCurrent ξ₀ s₀ (L * x_s) τ') (T * t_s) := fun x_s t_s ↦ by
    rw [causalConv_def, causalConv_def]
    have hc_m := intervalIntegral.integral_comp_mul_left
      (fun τ' : ℝ ↦ (besselKernelK1 c ξ₀ τ' : ℂ) * bgCurrent ξ₀ s₀ (L * x_s) (T * t_s - τ'))
      hT_ne (a := 0) (b := t_s)
    rw [mul_zero, Complex.real_smul] at hc_m
    have heq_t : ∫ x' in (0 : ℝ)..t_s,
          (besselKernelK1 1 ξ₀_star x' : ℂ) * bgCurrent ξ₀_star s₀_star x_s (t_s - x') =
        (T : ℂ) * ∫ x' in (0 : ℝ)..t_s,
          (besselKernelK1 c ξ₀ (T * x') : ℂ) *
            bgCurrent ξ₀ s₀ (L * x_s) (T * t_s - T * x') := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x' _ ↦ ?_
      rw [hk_scale x', hbgJ_scale x_s (t_s - x')]
      push_cast; ring_nf
    rw [heq_t, hc_m]
    push_cast
    rw [← mul_assoc, mul_inv_cancel₀ hTC, one_mul]
  have hinit0 : (∀ x : ℝ, v x 0 = 0) ↔ (∀ x_s : ℝ, v_star x_s 0 = 0) := by
    constructor
    · intro h x_s; dsimp [v_star]; rw [mul_zero, h (L * x_s), zero_div]
    · intro h x
      have h1 := h (x / L)
      dsimp [v_star] at h1
      rw [mul_div_cancel₀ x hL_ne, mul_zero] at h1
      exact div_eq_zero_iff.mp h1 |>.resolve_right hTC
  have hinit1 : (∀ x : ℝ, deriv (fun t' ↦ v x t') 0 = bgCurrent ξ₀ s₀ x 0) ↔
      (∀ x_s : ℝ, deriv (fun t' ↦ v_star x_s t') 0 = bgCurrent ξ₀_star s₀_star x_s 0) := by
    constructor
    · intro h x_s
      rw [hv_scale_deriv1, mul_zero, h (L * x_s), hbgJ_scale, mul_zero]
    · intro h x
      have h1 := h (x / L)
      rw [hv_scale_deriv1, mul_div_cancel₀ x hL_ne, mul_zero, hbgJ_scale,
        mul_div_cancel₀ x hL_ne, mul_zero] at h1
      exact h1
  have hpde_eq : ∀ x_s t_s : ℝ,
      (deriv (fun s ↦ deriv (fun t' ↦ v_star x_s t') s) t_s +
          ((dampingRate τ_star + (waveImpedance 1 1 / 2) * D_star x_s t_s : ℝ) : ℂ) *
            deriv (fun t' ↦ v_star x_s t') t_s -
          ((waveImpedance 1 1 / (2 * Real.pi) * D_star x_s t_s : ℝ) : ℂ) *
            lightConeOp (waveSpeed 1 1) v_star x_s t_s =
        ((waveImpedance 1 1 / 2 * D_star x_s t_s : ℝ) : ℂ) *
            (bgCurrent ξ₀_star s₀_star x_s t_s +
              causalConv (fun τ' ↦ (besselKernelK1 (waveSpeed 1 1) ξ₀_star τ' : ℂ))
                (fun τ' ↦ bgCurrent ξ₀_star s₀_star x_s τ') t_s) +
          (D_star x_s t_s : ℂ) * bgEx 1 ξ₀_star s₀_star γ₀_star x_s 0 t_s) ↔
      (deriv (fun s ↦ deriv (fun t' ↦ v (L * x_s) t') s) (T * t_s) +
          ((dampingRate τ + (η / 2) * D (L * x_s) (T * t_s) : ℝ) : ℂ) *
            deriv (fun t' ↦ v (L * x_s) t') (T * t_s) -
          ((η / (2 * Real.pi) * D (L * x_s) (T * t_s) : ℝ) : ℂ) *
            lightConeOp c v (L * x_s) (T * t_s) =
        ((η / 2 * D (L * x_s) (T * t_s) : ℝ) : ℂ) *
            (bgCurrent ξ₀ s₀ (L * x_s) (T * t_s) +
              causalConv (fun τ' ↦ (besselKernelK1 c ξ₀ τ' : ℂ))
                (fun τ' ↦ bgCurrent ξ₀ s₀ (L * x_s) τ') (T * t_s)) +
          (D (L * x_s) (T * t_s) : ℂ) * bgEx ε ξ₀ s₀ γ₀ (L * x_s) 0 (T * t_s)) := by
    intro x_s t_s
    simp only [waveSpeed_one_one, waveImpedance_one_one]
    rw [hv_scale_deriv2, hv_scale_deriv1, hLC_scale, hτ_eq, hbgJ_scale, hbgEx_scale,
      hconv_scale]
    dsimp [D_star]
    have hη_ne : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (waveImpedance_pos hμ hε).ne'
    have hL_eq_l :
        ((T : ℂ) * deriv (fun s ↦ deriv (fun t' ↦ v (L * x_s) t') s) (T * t_s) +
            ((T * dampingRate τ + (1 / 2) * (T * η * D (L * x_s) (T * t_s)) : ℝ) : ℂ) *
              deriv (fun t' ↦ v (L * x_s) t') (T * t_s) -
            ((1 / (2 * Real.pi) * (T * η * D (L * x_s) (T * t_s)) : ℝ) : ℂ) *
              lightConeOp c v (L * x_s) (T * t_s)) =
        (T : ℂ) * (deriv (fun s ↦ deriv (fun t' ↦ v (L * x_s) t') s) (T * t_s) +
            ((dampingRate τ + (η / 2) * D (L * x_s) (T * t_s) : ℝ) : ℂ) *
              deriv (fun t' ↦ v (L * x_s) t') (T * t_s) -
            ((η / (2 * Real.pi) * D (L * x_s) (T * t_s) : ℝ) : ℂ) *
              lightConeOp c v (L * x_s) (T * t_s)) := by
      push_cast; ring
    have hR_eq_r :
        (((1 / 2 * (T * η * D (L * x_s) (T * t_s)) : ℝ) : ℂ) *
            (bgCurrent ξ₀ s₀ (L * x_s) (T * t_s) +
              causalConv (fun τ' ↦ (besselKernelK1 c ξ₀ τ' : ℂ))
                (fun τ' ↦ bgCurrent ξ₀ s₀ (L * x_s) τ') (T * t_s)) +
          ((T * η * D (L * x_s) (T * t_s) : ℝ) : ℂ) *
            ((1 / (η : ℂ)) * bgEx ε ξ₀ s₀ γ₀ (L * x_s) 0 (T * t_s))) =
        (T : ℂ) * (((η / 2 * D (L * x_s) (T * t_s) : ℝ) : ℂ) *
            (bgCurrent ξ₀ s₀ (L * x_s) (T * t_s) +
              causalConv (fun τ' ↦ (besselKernelK1 c ξ₀ τ' : ℂ))
                (fun τ' ↦ bgCurrent ξ₀ s₀ (L * x_s) τ') (T * t_s)) +
          (D (L * x_s) (T * t_s) : ℂ) * bgEx ε ξ₀ s₀ γ₀ (L * x_s) 0 (T * t_s)) := by
      push_cast; field_simp [hη_ne]
    rw [hL_eq_l, hR_eq_r]
    exact mul_right_inj' hTC
  constructor
  · intro h
    refine ⟨hinit0.mp h.1, hinit1.mp h.2.1, fun x_s t_s ht_s ↦ ?_⟩
    exact (hpde_eq x_s t_s).mpr (h.2.2 (L * x_s) (T * t_s) (mul_nonneg hT_pos.le ht_s))
  · intro h
    refine ⟨hinit0.mpr h.1, hinit1.mpr h.2.1, fun x t ht ↦ ?_⟩
    have h1 := (hpde_eq (x / L) (t / T)).mp (h.2.2 (x / L) (t / T) (div_nonneg ht hT_pos.le))
    rwa [mul_div_cancel₀ x hL_ne, mul_div_cancel₀ t hT_ne] at h1

/-! ### 3. Wavy Drude Weight & Traveling / Standing / Growing Regimes (Section 5) -/

/-- Space- and time-modulated wavy Drude weight
$D(x, t) = D_0 + \alpha \cos(\xi_1 x - \omega_1 t)$ (`\label{wavyDrude}`, Section 5). -/
def wavyDrude (D₀ α ξ₁ ω₁ x t : ℝ) : ℝ :=
  D₀ + α * Real.cos (ξ₁ * x - ω₁ * t)

theorem wavyDrude_def (D₀ α ξ₁ ω₁ x t : ℝ) :
    wavyDrude D₀ α ξ₁ ω₁ x t = D₀ + α * Real.cos (ξ₁ * x - ω₁ * t) := rfl

@[simp, grind =]
theorem wavyDrude_apply (D₀ α ξ₁ ω₁ x t : ℝ) :
    wavyDrude D₀ α ξ₁ ω₁ x t = D₀ + α * Real.cos (ξ₁ * x - ω₁ * t) := rfl

/-- Strict positivity of `wavyDrude D₀ α ξ₁ ω₁ x t` whenever `|α| < D₀` (in particular for the
Section 5 parameters `D₀ = 0.675`, `α = 0.02`). -/
theorem wavyDrude_pos {D₀ α : ℝ} (hα : |α| < D₀) (ξ₁ ω₁ x t : ℝ) :
    0 < wavyDrude D₀ α ξ₁ ω₁ x t := by
  rw [wavyDrude_def]
  have hcos : |Real.cos (ξ₁ * x - ω₁ * t)| ≤ 1 := Real.abs_cos_le_one _
  have hab : |α * Real.cos (ξ₁ * x - ω₁ * t)| ≤ |α| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg α) hcos
  linarith [(abs_le.mp hab).1]

/-- Exact temporal energy-injection density factor
$\partial_t \bigl(\frac{1}{D(x, t)}\bigr) = -\frac{\alpha \omega_1 \sin(\xi_1 x - \omega_1 t)}
{D(x, t)^2}$ appearing in `\label{Energy Equation}` for `wavyDrude`. -/
theorem deriv_inv_wavyDrude_t {D₀ α : ℝ} (hα : |α| < D₀) (ξ₁ ω₁ x t : ℝ) :
    deriv (fun s ↦ 1 / wavyDrude D₀ α ξ₁ ω₁ x s) t =
      -(α * ω₁ * Real.sin (ξ₁ * x - ω₁ * t)) / (wavyDrude D₀ α ξ₁ ω₁ x t) ^ 2 := by
  have hpos : wavyDrude D₀ α ξ₁ ω₁ x t ≠ 0 := (wavyDrude_pos hα ξ₁ ω₁ x t).ne'
  have hd_inner : HasDerivAt (fun s : ℝ ↦ ξ₁ * x - ω₁ * s) (-ω₁) t := by
    have h1 := ((hasDerivAt_id' t).const_mul ω₁).const_sub (ξ₁ * x)
    simpa [mul_one] using h1
  have hd_cos : HasDerivAt (fun s : ℝ ↦ Real.cos (ξ₁ * x - ω₁ * s))
      ((-Real.sin (ξ₁ * x - ω₁ * t)) * (-ω₁)) t := by
    simpa only [Function.comp_def] using (Real.hasDerivAt_cos (ξ₁ * x - ω₁ * t)).comp t hd_inner
  have hd_D : HasDerivAt (fun s : ℝ ↦ wavyDrude D₀ α ξ₁ ω₁ x s)
      (α * ((-Real.sin (ξ₁ * x - ω₁ * t)) * (-ω₁))) t := by
    simpa only [wavyDrude_def] using (hd_cos.const_mul α).const_add D₀
  have hd_inv : HasDerivAt (fun s : ℝ ↦ (wavyDrude D₀ α ξ₁ ω₁ x s)⁻¹)
      (-(α * (-Real.sin (ξ₁ * x - ω₁ * t) * -ω₁)) / wavyDrude D₀ α ξ₁ ω₁ x t ^ 2) t :=
    hd_D.inv hpos
  have hfn : (fun s : ℝ ↦ 1 / wavyDrude D₀ α ξ₁ ω₁ x s) =
      fun s ↦ (wavyDrude D₀ α ξ₁ ω₁ x s)⁻¹ := by ext s; rw [one_div]
  rw [hfn, hd_inv.deriv]
  ring

/-- Mode-coupling expansion of `(D(x, t) - D₀) * j₀(x, t)` for the wavy Drude weight
(`D = wavyDrude D₀ α ξ₁ ω₁`, `j₀ = bgCurrentReal ξ₀ ω₀`):
$$(D(x, t) - D_0)\,j_0(x, t) =
\alpha\bigl(\cos((\xi_0 + \xi_1) x - (\omega_0 + \omega_1) t) +
  \cos((\xi_0 - \xi_1) x - (\omega_0 - \omega_1) t)\bigr).$$ -/
theorem wavyDrude_sub_mul_bgCurrentReal (D₀ α ξ₁ ω₁ ξ₀ ω₀ x t : ℝ) :
    (wavyDrude D₀ α ξ₁ ω₁ x t - D₀) * bgCurrentReal ξ₀ ω₀ x t =
      α * (Real.cos ((ξ₀ + ξ₁) * x - (ω₀ + ω₁) * t) +
        Real.cos ((ξ₀ - ξ₁) * x - (ω₀ - ω₁) * t)) := by
  rw [wavyDrude_def, bgCurrentReal_def]
  have h1 : (ξ₀ + ξ₁) * x - (ω₀ + ω₁) * t = (ξ₀ * x - ω₀ * t) + (ξ₁ * x - ω₁ * t) := by ring
  have h2 : (ξ₀ - ξ₁) * x - (ω₀ - ω₁) * t = (ξ₀ * x - ω₀ * t) - (ξ₁ * x - ω₁ * t) := by ring
  rw [h1, h2]
  have hsum : Real.cos ((ξ₀ * x - ω₀ * t) + (ξ₁ * x - ω₁ * t)) +
        Real.cos ((ξ₀ * x - ω₀ * t) - (ξ₁ * x - ω₁ * t)) =
      2 * Real.cos (ξ₀ * x - ω₀ * t) * Real.cos (ξ₁ * x - ω₁ * t) := by
    rw [Real.cos_add (ξ₀ * x - ω₀ * t) (ξ₁ * x - ω₁ * t),
      Real.cos_sub (ξ₀ * x - ω₀ * t) (ξ₁ * x - ω₁ * t)]
    ring
  rw [hsum]; ring

/-- Co-propagating shift invariance (`\xi₁ = \xi₀`, `\omega₁ = \omega₀`, Section 5 Experiment 1):
shifting $(x, t)$ along characteristics $x - (\omega_0 / \xi_0) t$ leaves `wavyDrude D₀ α ξ₀ ω₀`
and `bgCurrentReal ξ₀ ω₀` invariant simultaneously, explaining the purely traveling perturbation
with phase speed $\omega_0 / \xi_0$. -/
theorem wavyDrude_copropagating_shift (D₀ α ξ₀ ω₀ x t s : ℝ) (hξ₀ : ξ₀ ≠ 0) :
    wavyDrude D₀ α ξ₀ ω₀ (x + (ω₀ / ξ₀) * s) (t + s) = wavyDrude D₀ α ξ₀ ω₀ x t ∧
      bgCurrentReal ξ₀ ω₀ (x + (ω₀ / ξ₀) * s) (t + s) = bgCurrentReal ξ₀ ω₀ x t := by
  have hphase : ξ₀ * (x + (ω₀ / ξ₀) * s) - ω₀ * (t + s) = ξ₀ * x - ω₀ * t := by
    field_simp [hξ₀]; ring
  simp only [wavyDrude_def, bgCurrentReal_def, hphase, and_self]

/-- Co-propagating product identity (`\xi₁ = \xi₀`, `\omega₁ = \omega₀`, Section 5 Experiment 1):
$$(D(x, t) - D_0)\,j_0(x, t) =
\alpha\bigl(\cos(2(\xi_0 x - \omega_0 t)) + 1\bigr).$$ -/
theorem wavyDrude_copropagating_product (D₀ α ξ₀ ω₀ x t : ℝ) :
    (wavyDrude D₀ α ξ₀ ω₀ x t - D₀) * bgCurrentReal ξ₀ ω₀ x t =
      α * (Real.cos (2 * (ξ₀ * x - ω₀ * t)) + 1) := by
  rw [wavyDrude_sub_mul_bgCurrentReal]
  have h1 : (ξ₀ + ξ₀) * x - (ω₀ + ω₀) * t = 2 * (ξ₀ * x - ω₀ * t) := by ring
  have h2 : (ξ₀ - ξ₀) * x - (ω₀ - ω₀) * t = 0 := by ring
  rw [h1, h2, Real.cos_zero]

/-- Counter-propagating standing-wave product identity (`\xi₁ = \xi₀`, `\omega₁ = -\omega₀`,
Section 5 Experiment 2):
$$(D(x, t) - D_0)\,j_0(x, t) =
\alpha\bigl(\cos(2 \xi_0 x) + \cos(2 \omega_0 t)\bigr),$$
showing the explicit separation into a spatially periodic standing component $\cos(2\xi_0 x)$ and
a spatially homogeneous temporal oscillation $\cos(2\omega_0 t)$. -/
theorem wavyDrude_counterpropagating_product (D₀ α ξ₀ ω₀ x t : ℝ) :
    (wavyDrude D₀ α ξ₀ (-ω₀) x t - D₀) * bgCurrentReal ξ₀ ω₀ x t =
      α * (Real.cos (2 * ξ₀ * x) + Real.cos (2 * ω₀ * t)) := by
  rw [wavyDrude_sub_mul_bgCurrentReal]
  have h1 : (ξ₀ + ξ₀) * x - (ω₀ + -ω₀) * t = 2 * ξ₀ * x := by ring
  have h2 : (ξ₀ - ξ₀) * x - (ω₀ - -ω₀) * t = -(2 * ω₀ * t) := by ring
  rw [h1, h2, Real.cos_neg]

/-- Parametric resonant sum-frequency modulation choice
$\omega_1 = \sqrt{\frac{D_0 (\xi_0 + \xi_1)}{2\varepsilon}} - \omega_0$ from Section 5
Experiment 3 (`l. 1073`). -/
def resonantDrudeFreq (ε D₀ ξ₀ ξ₁ ω₀ : ℝ) : ℝ :=
  Real.sqrt (D₀ * (ξ₀ + ξ₁) / (2 * ε)) - ω₀

theorem resonantDrudeFreq_def (ε D₀ ξ₀ ξ₁ ω₀ : ℝ) :
    resonantDrudeFreq ε D₀ ξ₀ ξ₁ ω₀ = Real.sqrt (D₀ * (ξ₀ + ξ₁) / (2 * ε)) - ω₀ := rfl

@[simp, grind =]
theorem resonantDrudeFreq_apply (ε D₀ ξ₀ ξ₁ ω₀ : ℝ) :
    resonantDrudeFreq ε D₀ ξ₀ ξ₁ ω₀ = Real.sqrt (D₀ * (ξ₀ + ξ₁) / (2 * ε)) - ω₀ := rfl

/-- Under `resonantDrudeFreq`, the sum frequency $\omega_0 + \omega_1$ matches the electrostatic
plasmon dispersion approximation $\sqrt{D_0 (\xi_0 + \xi_1) / (2\varepsilon)}$ at the sum
wavenumber $\xi_0 + \xi_1$. -/
theorem resonantDrudeFreq_sum_eq_electrostatic {ε D₀ ξ₀ ξ₁ ω₀ : ℝ}
    (hε : 0 < ε) (hD₀ : 0 ≤ D₀) (hξ : 0 ≤ ξ₀ + ξ₁) :
    (ω₀ + resonantDrudeFreq ε D₀ ξ₀ ξ₁ ω₀) ^ 2 = D₀ * (ξ₀ + ξ₁) / (2 * ε) := by
  rw [resonantDrudeFreq_def]
  have hsum : ω₀ + (Real.sqrt (D₀ * (ξ₀ + ξ₁) / (2 * ε)) - ω₀) =
      Real.sqrt (D₀ * (ξ₀ + ξ₁) / (2 * ε)) := by ring
  rw [hsum]
  exact Real.sq_sqrt (div_nonneg (mul_nonneg hD₀ hξ) (by positivity))

end Papers.arxiv_2506_11390
