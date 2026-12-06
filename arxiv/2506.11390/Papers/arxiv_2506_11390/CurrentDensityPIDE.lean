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

public import Papers.arxiv_2506_11390.TransformReduction

import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Current-Density Partial Integro-Differential Equation and Maxwell Reduction

This module formalizes the second half of Section 3 (sheet current-density PIDE, end-to-end
Maxwell-to-PIDE reduction, and exact constant-Drude benchmark solutions) of Fadil Santosa and
Tong Shi, *Analysis and Simulation of Plasmons in Graphene with Time- and Space-dependent Drude
Weight*, `arXiv:2506.11390v1`, in Lean with standard Lean axioms.

## Main declarations

- `Papers.arxiv_2506_11390.SatisfiesFourierCurrentEq`,
  `Papers.arxiv_2506_11390.SatisfiesCurrentPIDE`,
  `Papers.arxiv_2506_11390.SatisfiesNondimCurrentPIDE`,
  `Papers.arxiv_2506_11390.SatisfiesNondimCurrentPIDEReal`: sheet Fourier-convolution
  equation and dimensional/nondimensional current-density PIDEs.
- `Papers.arxiv_2506_11390.laplaceFourier3_sheet_Ex_eq`,
  `Papers.arxiv_2506_11390.sheet_Ex_pert_eq_of_laplaceFourier`,
  `Papers.arxiv_2506_11390.grapheneSheetSystem_to_currentPIDE`: end-to-end Maxwell-to-PIDE
  reduction theorems combining Laplace–Fourier Helmholtz elimination, vertical Green's IBP,
  Lerch's Laplace uniqueness theorem, and Fourier–Bessel light-cone inversion.
- `Papers.arxiv_2506_11390.constantDrude_bgMode_satisfiesCurrentPIDE`,
  `Papers.arxiv_2506_11390.constantDrude_bgCurrentReal_satisfiesNondimCurrentPIDEReal`,
  `Papers.arxiv_2506_11390.graphene_benchmark_reduction_nonvacuity`: exact constant-Drude
  plasmon solutions and joint intended-domain non-vacuity witness.

## Source correspondence

- Sheet integro-differential equations and constant-Drude benchmark remark:
  `paper2.tex`, Section 3.1–3.2 (`\label{Finv j equa}`, lines 490–619).
- Real nondimensional constant-Drude benchmark verification: Section 4.4 (`l. 1007–1009`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal Topology Real ContDiff FourierTransform Interval

namespace Papers.arxiv_2506_11390

/-! ### 1. Sheet Integro-Differential Equations & End-to-End Maxwell-to-PIDE Reduction -/

/-- Complex Fourier-convolution current-density equation (`\label{Finv j equa}`, Section 3.1)
on the graphene sheet for $(x, t) \in \mathbb{R} \times [0, \infty)$:
$$\partial_t j(x, t) + \left(\frac{1}{\tau} + \frac{\eta}{2} D(x, t)\right) j(x, t)
+ \frac{\eta}{2} D(x, t)\,
  \mathcal{F}_x^{-1}\bigl\{k_1(c, \xi, \cdot) *_t \widetilde{j}(\xi, \cdot)\bigr\}(x, t)
= \frac{\eta}{2} D(x, t)\bigl(j_0(x, t) + k_1(c, \xi_0, \cdot) *_t j_0(x, \cdot)\bigr)
+ D(x, t)\,E_{x0}(x, 0, t).$$ -/
def SatisfiesFourierCurrentEq (μ ε : ℝ) (τ : ℝ≥0∞) (D : ℝ → ℝ → ℝ)
    (ξ₀ : ℝ) (s₀ γ₀ : ℂ) (j : ℝ → ℝ → ℂ) : Prop :=
  ∀ x : ℝ, ∀ t : ℝ, 0 ≤ t →
    deriv (fun t' ↦ j x t') t +
        ((dampingRate τ + (waveImpedance μ ε / 2) * D x t : ℝ) : ℂ) * j x t +
        ((waveImpedance μ ε / 2 * D x t : ℝ) : ℂ) *
          invSpaceFourier
            (fun ξ t₁ ↦ causalConv (fun τ' ↦ (besselKernelK1 (waveSpeed μ ε) ξ τ' : ℂ))
              (fun τ' ↦ spaceFourier j ξ τ') t₁) x t =
      ((waveImpedance μ ε / 2 * D x t : ℝ) : ℂ) *
          (bgCurrent ξ₀ s₀ x t +
            causalConv (fun τ' ↦ (besselKernelK1 (waveSpeed μ ε) ξ₀ τ' : ℂ))
              (fun τ' ↦ bgCurrent ξ₀ s₀ x τ') t) +
        (D x t : ℂ) * bgEx ε ξ₀ s₀ γ₀ x 0 t

theorem satisfiesFourierCurrentEq_def (μ ε : ℝ) (τ : ℝ≥0∞) (D : ℝ → ℝ → ℝ)
    (ξ₀ : ℝ) (s₀ γ₀ : ℂ) (j : ℝ → ℝ → ℂ) :
    SatisfiesFourierCurrentEq μ ε τ D ξ₀ s₀ γ₀ j ↔
      ∀ x : ℝ, ∀ t : ℝ, 0 ≤ t →
        deriv (fun t' ↦ j x t') t +
            ((dampingRate τ + (waveImpedance μ ε / 2) * D x t : ℝ) : ℂ) * j x t +
            ((waveImpedance μ ε / 2 * D x t : ℝ) : ℂ) *
              invSpaceFourier
                (fun ξ t₁ ↦ causalConv (fun τ' ↦ (besselKernelK1 (waveSpeed μ ε) ξ τ' : ℂ))
                  (fun τ' ↦ spaceFourier j ξ τ') t₁) x t =
          ((waveImpedance μ ε / 2 * D x t : ℝ) : ℂ) *
              (bgCurrent ξ₀ s₀ x t +
                causalConv (fun τ' ↦ (besselKernelK1 (waveSpeed μ ε) ξ₀ τ' : ℂ))
                  (fun τ' ↦ bgCurrent ξ₀ s₀ x τ') t) +
            (D x t : ℂ) * bgEx ε ξ₀ s₀ γ₀ x 0 t := Iff.rfl

/-- Dimensional complex current-density PIDE (`\label{v equa}`, Section 3.2) for
$v(x, t) = \int_0^t j(x, \tau')\,\mathrm{d}\tau'$ with initial conditions
$v(x, 0) = 0$, $\partial_t v(x, 0) = j_0(x, 0)$:
$$\partial_t^2 v(x, t) + \left(\frac{1}{\tau} + \frac{\eta}{2} D(x, t)\right) \partial_t v(x, t)
- \frac{\eta}{2\pi} D(x, t)\,\Phi_c[v](x, t) =
\frac{\eta}{2} D(x, t)\bigl(j_0(x, t) + k_1(c, \xi_0, \cdot) *_t j_0(x, \cdot)\bigr)
+ D(x, t)\,E_{x0}(x, 0, t).$$ -/
def SatisfiesCurrentPIDE (μ ε : ℝ) (τ : ℝ≥0∞) (D : ℝ → ℝ → ℝ)
    (ξ₀ : ℝ) (s₀ γ₀ : ℂ) (v : ℝ → ℝ → ℂ) : Prop :=
  (∀ x : ℝ, v x 0 = 0) ∧
    (∀ x : ℝ, deriv (fun t' ↦ v x t') 0 = bgCurrent ξ₀ s₀ x 0) ∧
    ∀ x : ℝ, ∀ t : ℝ, 0 ≤ t →
      deriv (fun s ↦ deriv (fun t' ↦ v x t') s) t +
          ((dampingRate τ + (waveImpedance μ ε / 2) * D x t : ℝ) : ℂ) *
            deriv (fun t' ↦ v x t') t -
          ((waveImpedance μ ε / (2 * Real.pi) * D x t : ℝ) : ℂ) *
            lightConeOp (waveSpeed μ ε) v x t =
        ((waveImpedance μ ε / 2 * D x t : ℝ) : ℂ) *
            (bgCurrent ξ₀ s₀ x t +
              causalConv (fun τ' ↦ (besselKernelK1 (waveSpeed μ ε) ξ₀ τ' : ℂ))
                (fun τ' ↦ bgCurrent ξ₀ s₀ x τ') t) +
          (D x t : ℂ) * bgEx ε ξ₀ s₀ γ₀ x 0 t

theorem satisfiesCurrentPIDE_def (μ ε : ℝ) (τ : ℝ≥0∞) (D : ℝ → ℝ → ℝ)
    (ξ₀ : ℝ) (s₀ γ₀ : ℂ) (v : ℝ → ℝ → ℂ) :
    SatisfiesCurrentPIDE μ ε τ D ξ₀ s₀ γ₀ v ↔
      (∀ x : ℝ, v x 0 = 0) ∧
        (∀ x : ℝ, deriv (fun t' ↦ v x t') 0 = bgCurrent ξ₀ s₀ x 0) ∧
        ∀ x : ℝ, ∀ t : ℝ, 0 ≤ t →
          deriv (fun s ↦ deriv (fun t' ↦ v x t') s) t +
              ((dampingRate τ + (waveImpedance μ ε / 2) * D x t : ℝ) : ℂ) *
                deriv (fun t' ↦ v x t') t -
              ((waveImpedance μ ε / (2 * Real.pi) * D x t : ℝ) : ℂ) *
                lightConeOp (waveSpeed μ ε) v x t =
            ((waveImpedance μ ε / 2 * D x t : ℝ) : ℂ) *
                (bgCurrent ξ₀ s₀ x t +
                  causalConv (fun τ' ↦ (besselKernelK1 (waveSpeed μ ε) ξ₀ τ' : ℂ))
                    (fun τ' ↦ bgCurrent ξ₀ s₀ x τ') t) +
              (D x t : ℂ) * bgEx ε ξ₀ s₀ γ₀ x 0 t := Iff.rfl

/-- Nondimensional complex current-density PIDE (`\label{v equanondim}`, Section 4.0) with
$\mu = \varepsilon = c = \eta = 1$. -/
def SatisfiesNondimCurrentPIDE (τ : ℝ≥0∞) (D : ℝ → ℝ → ℝ)
    (ξ₀ : ℝ) (s₀ γ₀ : ℂ) (v : ℝ → ℝ → ℂ) : Prop :=
  SatisfiesCurrentPIDE 1 1 τ D ξ₀ s₀ γ₀ v

theorem satisfiesNondimCurrentPIDE_def (τ : ℝ≥0∞) (D : ℝ → ℝ → ℝ)
    (ξ₀ : ℝ) (s₀ γ₀ : ℂ) (v : ℝ → ℝ → ℂ) :
    SatisfiesNondimCurrentPIDE τ D ξ₀ s₀ γ₀ v ↔
      SatisfiesCurrentPIDE 1 1 τ D ξ₀ s₀ γ₀ v := Iff.rfl

/-- Nondimensional real-valued current-density PIDE (`\label{v equanondim}`, Section 4.0 & 4.4)
for the real part $v(x, t) = \int_0^t j(x, \tau')\,\mathrm{d}\tau'$ driven by the oscillatory
background current $j_0^{\mathbb{R}}(x, t) = 2\cos(\xi_0 x - \omega_0 t)$ and background sheet
field $\mathrm{Re}\,E_{x0}(x, 0, t)$. -/
def SatisfiesNondimCurrentPIDEReal (τ : ℝ≥0∞) (D : ℝ → ℝ → ℝ)
    (ξ₀ ω₀ : ℝ) (s₀ γ₀ : ℂ) (v : ℝ → ℝ → ℝ) : Prop :=
  (∀ x : ℝ, v x 0 = 0) ∧
    (∀ x : ℝ, deriv (fun t' ↦ v x t') 0 = bgCurrentReal ξ₀ ω₀ x 0) ∧
    ∀ x : ℝ, ∀ t : ℝ, 0 ≤ t →
      deriv (fun s ↦ deriv (fun t' ↦ v x t') s) t +
          (dampingRate τ + (1 / 2) * D x t) * deriv (fun t' ↦ v x t') t -
          (1 / (2 * Real.pi)) * D x t * nondimLightConeOpReal v x t =
        (1 / 2) * D x t *
            (bgCurrentReal ξ₀ ω₀ x t +
              causalConvReal (nondimBesselKernelK1 ξ₀) (fun τ' ↦ bgCurrentReal ξ₀ ω₀ x τ') t) +
          D x t * (bgEx 1 ξ₀ s₀ γ₀ x 0 t).re

theorem satisfiesNondimCurrentPIDEReal_def (τ : ℝ≥0∞) (D : ℝ → ℝ → ℝ)
    (ξ₀ ω₀ : ℝ) (s₀ γ₀ : ℂ) (v : ℝ → ℝ → ℝ) :
    SatisfiesNondimCurrentPIDEReal τ D ξ₀ ω₀ s₀ γ₀ v ↔
      (∀ x : ℝ, v x 0 = 0) ∧
        (∀ x : ℝ, deriv (fun t' ↦ v x t') 0 = bgCurrentReal ξ₀ ω₀ x 0) ∧
        ∀ x : ℝ, ∀ t : ℝ, 0 ≤ t →
          deriv (fun s ↦ deriv (fun t' ↦ v x t') s) t +
              (dampingRate τ + (1 / 2) * D x t) * deriv (fun t' ↦ v x t') t -
              (1 / (2 * Real.pi)) * D x t * nondimLightConeOpReal v x t =
            (1 / 2) * D x t *
                (bgCurrentReal ξ₀ ω₀ x t +
                  causalConvReal (nondimBesselKernelK1 ξ₀)
                    (fun τ' ↦ bgCurrentReal ξ₀ ω₀ x τ') t) +
              D x t * (bgEx 1 ξ₀ s₀ γ₀ x 0 t).re := Iff.rfl

private lemma lerch_complex_eqOn_Ici_of_continuousOn {f g : ℝ → ℂ} {σ₀ : ℝ}
    (hf_cont : ContinuousOn f (Ici 0)) (hg_cont : ContinuousOn g (Ici 0))
    (hf_int : IntegrableOn (fun t ↦ f t * Complex.exp (-(σ₀ : ℂ) * t)) (Ici 0))
    (hg_int : IntegrableOn (fun t ↦ g t * Complex.exp (-(σ₀ : ℂ) * t)) (Ici 0))
    (hlap : ∀ σ : ℝ, σ₀ ≤ σ → scalarLaplace f (σ : ℂ) = scalarLaplace g (σ : ℂ)) :
    EqOn f g (Ici 0) := by
  have hre_int_f : IntegrableOn (fun t : ℝ ↦ Real.exp (-(σ₀ * t)) * (f t).re) (Ioi 0) := by
    have hre := (hf_int.mono_set Ioi_subset_Ici_self).re
    refine hre.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ ?_)
    change (f t * Complex.exp (-(σ₀ : ℂ) * t)).re = Real.exp (-(σ₀ * t)) * (f t).re
    have hexp : Complex.exp (-(σ₀ : ℂ) * t) = (Real.exp (-(σ₀ * t)) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    rw [hexp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
  have him_int_f : IntegrableOn (fun t : ℝ ↦ Real.exp (-(σ₀ * t)) * (f t).im) (Ioi 0) := by
    have him := (hf_int.mono_set Ioi_subset_Ici_self).im
    refine him.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ ?_)
    change (f t * Complex.exp (-(σ₀ : ℂ) * t)).im = Real.exp (-(σ₀ * t)) * (f t).im
    have hexp : Complex.exp (-(σ₀ : ℂ) * t) = (Real.exp (-(σ₀ * t)) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    rw [hexp, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  have hre_int_g : IntegrableOn (fun t : ℝ ↦ Real.exp (-(σ₀ * t)) * (g t).re) (Ioi 0) := by
    have hre := (hg_int.mono_set Ioi_subset_Ici_self).re
    refine hre.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ ?_)
    change (g t * Complex.exp (-(σ₀ : ℂ) * t)).re = Real.exp (-(σ₀ * t)) * (g t).re
    have hexp : Complex.exp (-(σ₀ : ℂ) * t) = (Real.exp (-(σ₀ * t)) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    rw [hexp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
  have him_int_g : IntegrableOn (fun t : ℝ ↦ Real.exp (-(σ₀ * t)) * (g t).im) (Ioi 0) := by
    have him := (hg_int.mono_set Ioi_subset_Ici_self).im
    refine him.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ ?_)
    change (g t * Complex.exp (-(σ₀ : ℂ) * t)).im = Real.exp (-(σ₀ * t)) * (g t).im
    have hexp : Complex.exp (-(σ₀ : ℂ) * t) = (Real.exp (-(σ₀ * t)) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    rw [hexp, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  have h_lap_int : ∀ {h : ℝ → ℂ} {σ : ℝ},
      IntegrableOn (fun t : ℝ ↦ Real.exp (-(σ₀ * t)) * (h t).re) (Ioi 0) →
      IntegrableOn (fun t : ℝ ↦ Real.exp (-(σ₀ * t)) * (h t).im) (Ioi 0) →
      σ₀ ≤ σ →
      IntegrableOn (fun t : ℝ ↦ h t * Complex.exp (-(σ : ℂ) * t)) (Ioi 0) := by
    intro h σ hr hi hσ
    have hr' := integrableOn_exp_neg_mul_of_le hr hσ
    have hi' := integrableOn_exp_neg_mul_of_le hi hσ
    have hcomb := (Complex.ofRealCLM.integrable_comp hr').add
      ((Complex.ofRealCLM.integrable_comp hi').const_mul Complex.I)
    refine hcomb.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ ?_)
    change ((Real.exp (-(σ * t)) * (h t).re : ℝ) : ℂ) +
        Complex.I * ((Real.exp (-(σ * t)) * (h t).im : ℝ) : ℂ) =
      h t * Complex.exp (-(σ : ℂ) * t)
    have hexp : Complex.exp (-(σ : ℂ) * t) = (Real.exp (-(σ * t)) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    rw [hexp]
    apply Complex.ext <;>
      simp [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] <;> ring
  have hre_lap : ∀ σ ≥ σ₀,
      ∫ t in Ioi (0 : ℝ), Real.exp (-(σ * t)) * (f t).re =
        ∫ t in Ioi (0 : ℝ), Real.exp (-(σ * t)) * (g t).re := by
    intro σ hσ
    have hl := congrArg Complex.re (hlap σ hσ)
    rw [scalarLaplace_def, scalarLaplace_def, integral_Ici_eq_integral_Ioi,
      integral_Ici_eq_integral_Ioi] at hl
    have hfi := h_lap_int hre_int_f him_int_f hσ
    have hgi := h_lap_int hre_int_g him_int_g hσ
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hfi,
      ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hgi] at hl
    refine (integral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ ?_)).symm.trans
      (hl.trans (integral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ ?_)))
    · change (f t * Complex.exp (-(σ : ℂ) * t)).re = Real.exp (-(σ * t)) * (f t).re
      have hexp : Complex.exp (-(σ : ℂ) * t) = (Real.exp (-(σ * t)) : ℂ) := by
        rw [Complex.ofReal_exp]; congr 1; push_cast; ring
      rw [hexp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
    · change (g t * Complex.exp (-(σ : ℂ) * t)).re = Real.exp (-(σ * t)) * (g t).re
      have hexp : Complex.exp (-(σ : ℂ) * t) = (Real.exp (-(σ * t)) : ℂ) := by
        rw [Complex.ofReal_exp]; congr 1; push_cast; ring
      rw [hexp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
  have him_lap : ∀ σ ≥ σ₀,
      ∫ t in Ioi (0 : ℝ), Real.exp (-(σ * t)) * (f t).im =
        ∫ t in Ioi (0 : ℝ), Real.exp (-(σ * t)) * (g t).im := by
    intro σ hσ
    have hl := congrArg Complex.im (hlap σ hσ)
    rw [scalarLaplace_def, scalarLaplace_def, integral_Ici_eq_integral_Ioi,
      integral_Ici_eq_integral_Ioi] at hl
    have hfi := h_lap_int hre_int_f him_int_f hσ
    have hgi := h_lap_int hre_int_g him_int_g hσ
    rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hfi,
      ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hgi] at hl
    refine (integral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ ?_)).symm.trans
      (hl.trans (integral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ ?_)))
    · change (f t * Complex.exp (-(σ : ℂ) * t)).im = Real.exp (-(σ * t)) * (f t).im
      have hexp : Complex.exp (-(σ : ℂ) * t) = (Real.exp (-(σ * t)) : ℂ) := by
        rw [Complex.ofReal_exp]; congr 1; push_cast; ring
      rw [hexp, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
    · change (g t * Complex.exp (-(σ : ℂ) * t)).im = Real.exp (-(σ * t)) * (g t).im
      have hexp : Complex.exp (-(σ : ℂ) * t) = (Real.exp (-(σ * t)) : ℂ) := by
        rw [Complex.ofReal_exp]; congr 1; push_cast; ring
      rw [hexp, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  have hre_ioi := eq_of_laplace_eq_of_continuousOn
    (Complex.continuous_re.comp_continuousOn hf_cont |>.mono Ioi_subset_Ici_self)
    (Complex.continuous_re.comp_continuousOn hg_cont |>.mono Ioi_subset_Ici_self)
    hre_int_f hre_int_g hre_lap
  have him_ioi := eq_of_laplace_eq_of_continuousOn
    (Complex.continuous_im.comp_continuousOn hf_cont |>.mono Ioi_subset_Ici_self)
    (Complex.continuous_im.comp_continuousOn hg_cont |>.mono Ioi_subset_Ici_self)
    him_int_f him_int_g him_lap
  have heq_ioi : EqOn f g (Ioi 0) := fun t ht ↦ Complex.ext (hre_ioi ht) (him_ioi ht)
  intro t (ht : 0 ≤ t)
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · exact tendsto_nhds_unique
      ((hf_cont.continuousWithinAt (le_rfl : (0 : ℝ) ∈ Ici 0)).mono_left
        (nhdsWithin_mono 0 Ioi_subset_Ici_self))
      (((hg_cont.continuousWithinAt (le_rfl : (0 : ℝ) ∈ Ici 0)).mono_left
        (nhdsWithin_mono 0 Ioi_subset_Ici_self)).congr'
        (eventually_nhdsWithin_of_forall fun t ht ↦ (heq_ioi ht).symm))
  · exact heq_ioi ht_pos

/-- **Sheet Fourier–Laplace representation for any TM Maxwell–Drude solution** (`\label{LF Ex}`,
Section 3): for every wavenumber $\xi \in \mathbb{R}$ and Laplace frequency $s$ with
$\max(0, \sigma_0) < \mathrm{Re}(s)$, combining `laplaceFourier_Ex_Ey_Hz_helmholtz` away from
$y = 0$ with `vertical_greens_sheet_Ex_eq` at $y = 0$ gives
$$\widetilde{\widehat{E_x}}(\xi, 0, s) =
-\frac{\gamma(\xi, s)}{2\varepsilon s}\,\widetilde{\widehat{j}}(\xi, s)
- \frac{1}{2\varepsilon s} \int_{-\infty}^\infty \mathrm{sgn}(y)\,e^{-\gamma(\xi, s)|y|}\,
  f(\xi, y, s)\,\mathrm{d}y
+ \frac{1}{s}\,\widetilde{E_x}(\xi, 0, 0).$$ -/
theorem laplaceFourier3_sheet_Ex_eq
    {μ ε : ℝ} (hε : 0 < ε) {Ex Ey Hz : ℝ → ℝ → ℝ → ℂ} {B : ℝ → ℝ} {σ₀ : ℝ}
    (hMax : SatisfiesTMMaxwellComplex μ ε Ex Ey Hz)
    (hReg : HasBulkLaplaceFourierRegularity Ex Ey Hz B σ₀)
    {j : ℝ → ℝ → ℂ} (ξ : ℝ) {s : ℂ} (hs : max 0 σ₀ < s.re)
    (hJump_LF : ∃ Hplus Hminus : ℂ,
      Tendsto (fun y ↦ laplaceFourier3 Hz ξ y s) (nhdsWithin 0 (Ioi 0)) (𝓝 Hplus) ∧
      Tendsto (fun y ↦ laplaceFourier3 Hz ξ y s) (nhdsWithin 0 (Iio 0)) (𝓝 Hminus) ∧
      Hplus - Hminus = scalarLaplace (spaceFourier j ξ) s)
    (hdH_LF : ∃ H'₀ : ℂ,
      Tendsto (deriv (fun y ↦ laplaceFourier3 Hz ξ y s)) (nhdsWithin 0 (Ioi 0)) (𝓝 H'₀) ∧
      Tendsto (deriv (fun y ↦ laplaceFourier3 Hz ξ y s)) (nhdsWithin 0 (Iio 0)) (𝓝 H'₀) ∧
      laplaceFourier3 Ex ξ 0 s =
        (1 / ((ε : ℂ) * s)) * H'₀ +
          (1 / s) * spaceFourier (fun x' _ ↦ Ex x' 0 0) ξ 0)
    (hDecay_top : Tendsto (fun y : ℝ ↦
      (deriv (fun y' ↦ laplaceFourier3 Hz ξ y' s) y +
        dispersionGamma μ ε ξ s * laplaceFourier3 Hz ξ y s) *
        Complex.exp (-dispersionGamma μ ε ξ s * |y|)) atTop (𝓝 0))
    (hDecay_bot : Tendsto (fun y : ℝ ↦
      (deriv (fun y' ↦ laplaceFourier3 Hz ξ y' s) y -
        dispersionGamma μ ε ξ s * laplaceFourier3 Hz ξ y s) *
        Complex.exp (-dispersionGamma μ ε ξ s * |y|)) atBot (𝓝 0))
    (hf_int : Integrable (fun y : ℝ ↦
      laplaceFourierForcing μ ε
        (fun ξ' y' ↦ spaceFourier (fun x' _ ↦ Hz x' y' 0) ξ' 0)
        (fun ξ' y' ↦ deriv (fun y'' ↦ spaceFourier (fun x' _ ↦ Ex x' y'' 0) ξ' 0) y')
        (fun ξ' y' ↦ spaceFourier (fun x' _ ↦ Ey x' y' 0) ξ' 0)
        ξ y s * (realSgn y : ℂ) * Complex.exp (-dispersionGamma μ ε ξ s * |y|))) :
    laplaceFourier3 Ex ξ 0 s =
      -(dispersionGamma μ ε ξ s / (2 * (ε : ℂ) * s)) * scalarLaplace (spaceFourier j ξ) s -
        (1 / (2 * (ε : ℂ) * s)) *
          (∫ y : ℝ, (realSgn y : ℂ) * Complex.exp (-dispersionGamma μ ε ξ s * |y|) *
            laplaceFourierForcing μ ε
              (fun ξ' y' ↦ spaceFourier (fun x' _ ↦ Hz x' y' 0) ξ' 0)
              (fun ξ' y' ↦ deriv (fun y'' ↦ spaceFourier (fun x' _ ↦ Ex x' y'' 0) ξ' 0) y')
              (fun ξ' y' ↦ spaceFourier (fun x' _ ↦ Ey x' y' 0) ξ' 0)
              ξ y s) +
        (1 / s) * spaceFourier (fun x' _ ↦ Ex x' 0 0) ξ 0 := by
  have hs_pos : 0 < s.re := (le_max_left 0 σ₀).trans_lt hs
  have hs_ne : s ≠ 0 := fun h0 ↦ hs_pos.ne (by rw [h0, Complex.zero_re])
  have hComm_Hz : ∀ y ≠ 0,
      HasDerivAt (fun y' ↦ laplaceFourier3 Hz ξ y' s)
        (laplaceFourier3 (fun x y'' t ↦ deriv (fun z ↦ Hz x z t) y'') ξ y s) y := fun y hy ↦
    hasDerivAt_laplaceFourier3_y hy hs hReg.integrable_bound hReg.cont_Hz hReg.cont_dy_Hz
      (fun x t z hz ↦ (hReg.diff_y x z t hz).2.1)
      (fun x z hz t ↦ (hReg.bound_fields x z t hz).2.2)
      (fun x z hz t ↦ (hReg.bound_dy x z t hz).2.1)
  have hDiff1 : ∀ y : ℝ, y ≠ 0 → DifferentiableAt ℝ (fun y' ↦ laplaceFourier3 Hz ξ y' s) y :=
    fun y hy ↦ (hComm_Hz y hy).differentiableAt
  have hDiff2 : ∀ y : ℝ, y ≠ 0 →
      DifferentiableAt ℝ (deriv (fun y' ↦ laplaceFourier3 Hz ξ y' s)) y := by
    intro y hy
    have hd2 := hasDerivAt_laplaceFourier3_y (F := fun x y'' t ↦ deriv (fun z ↦ Hz x z t) y'')
      (ξ := ξ) hy hs hReg.integrable_bound hReg.cont_dy_Hz hReg.cont_dyy_Hz
      (fun x t z hz ↦ (hReg.diff_y x z t hz).2.2)
      (fun x z hz t ↦ (hReg.bound_dy x z t hz).2.1)
      (fun x z hz t ↦ (hReg.bound_dy x z t hz).2.2)
    have hev : deriv (fun y' ↦ laplaceFourier3 Hz ξ y' s) =ᶠ[𝓝 y]
        fun y' ↦ laplaceFourier3 (fun x y'' t ↦ deriv (fun z ↦ Hz x z t) y'') ξ y' s := by
      filter_upwards [eventually_ne_nhds hy] with y' hy' using (hComm_Hz y' hy').deriv
    exact (hd2.congr_of_eventuallyEq hev).differentiableAt
  have hODE : ∀ y : ℝ, y ≠ 0 →
      deriv (deriv (fun y' ↦ laplaceFourier3 Hz ξ y' s)) y -
        dispersionGamma μ ε ξ s ^ 2 * laplaceFourier3 Hz ξ y s =
      laplaceFourierForcing μ ε
        (fun ξ' y' ↦ spaceFourier (fun x' _ ↦ Hz x' y' 0) ξ' 0)
        (fun ξ' y' ↦ deriv (fun y'' ↦ spaceFourier (fun x' _ ↦ Ex x' y'' 0) ξ' 0) y')
        (fun ξ' y' ↦ spaceFourier (fun x' _ ↦ Ey x' y' 0) ξ' 0)
        ξ y s := fun y hy ↦
    (laplaceFourier_Ex_Ey_Hz_helmholtz hε hMax hReg ξ hy hs).2.2
  obtain ⟨Hplus, Hminus, hHp, hHm, hJump⟩ := hJump_LF
  obtain ⟨H'₀, hdHp, hdHm, hE0⟩ := hdH_LF
  exact vertical_greens_sheet_Ex_eq hε.ne' hs_ne hE0 hODE hDiff1 hDiff2 hHp hHm hJump
    hdHp hdHm hDecay_top hDecay_bot hf_int

/-- **Spectral Laplace-inversion sheet electric-field identity** (Section 3.1, `\label{Ex term 1}`–
`\label{Ex term 3}`): given a sheet electric trace `ExSheet x t` whose spatial Fourier transform
equals `spaceFourier (fun x' _ ↦ Ex_pert x' t) ξ 0 + spaceFourier (fun x' _ ↦ bgEx ... x' 0 t) ξ 0`
and satisfies the transformed sheet Green's representation (`laplaceFourier3_sheet_Ex_eq` applied
to the perturbation away from the plane-wave background), applying `scalarLaplace_term1_current`,
`scalarLaplace_term2_bgMode`, `scalarLaplace_term3_bgEx_zero`, and Lerch's uniqueness theorem
(`lerch_complex_eqOn_Ici_of_continuousOn`) followed by spatial Fourier inversion yields the exact
time-domain sheet electric field representation on `Ici 0`:
$$E_x(x, 0, t) = -\frac{\eta}{2}\bigl(j(x, t) +
  \mathcal{F}_x^{-1}\{k_1(c, \xi, \cdot) *_t \widetilde{j}(\xi, \cdot)\}(x, t)\bigr)
  + \frac{\eta}{2}\bigl(j_0(x, t) + k_1(c, \xi_0, \cdot) *_t j_0(x, \cdot)\bigr)
  + E_{x0}(x, 0, t).$$ -/
theorem sheet_Ex_pert_eq_of_laplaceFourier
    {μ ε : ℝ} (hμ : 0 < μ) (hε : 0 < ε) (ξ₀ : ℝ) {s₀ γ₀ : ℂ}
    {ExPert EyPert HzPert : ℝ → ℝ → ℝ → ℂ} {jPert : ℝ → ℝ → ℂ}
    {B : ℝ → ℝ} {σ₀ : ℝ}
    (hMax : SatisfiesTMMaxwellComplex μ ε ExPert EyPert HzPert)
    (hReg : HasBulkLaplaceFourierRegularity ExPert EyPert HzPert B σ₀)
    -- Perturbation fields vanish at `t = 0` (`Ex = ExPert + bgEx`, `j = jPert + bgCurrent`)
    (hInit_Ex : ∀ x y : ℝ, ExPert x y 0 = 0)
    (hInit_Ey : ∀ x y : ℝ, y ≠ 0 → EyPert x y 0 = 0)
    (hInit_Hz : ∀ x y : ℝ, y ≠ 0 → HzPert x y 0 = 0)
    -- Vertical Green's traces & decay for `laplaceFourier3 HzPert ξ · s`
    (hGreens : ∀ ξ : ℝ, ∀ s : ℂ, max 0 σ₀ < s.re →
      let H := fun y ↦ laplaceFourier3 HzPert ξ y s
      (∃ Hplus Hminus : ℂ,
          Tendsto H (nhdsWithin 0 (Ioi 0)) (𝓝 Hplus) ∧
          Tendsto H (nhdsWithin 0 (Iio 0)) (𝓝 Hminus) ∧
          Hplus - Hminus = scalarLaplace (spaceFourier jPert ξ) s) ∧
        (∃ H'₀ : ℂ,
          Tendsto (deriv H) (nhdsWithin 0 (Ioi 0)) (𝓝 H'₀) ∧
          Tendsto (deriv H) (nhdsWithin 0 (Iio 0)) (𝓝 H'₀) ∧
          laplaceFourier3 ExPert ξ 0 s =
            (1 / ((ε : ℂ) * s)) * H'₀ +
              (1 / s) * spaceFourier (fun x' _ ↦ ExPert x' 0 0) ξ 0) ∧
        Tendsto (fun y : ℝ ↦ (deriv H y + dispersionGamma μ ε ξ s * H y) *
          Complex.exp (-dispersionGamma μ ε ξ s * |y|)) atTop (𝓝 0) ∧
        Tendsto (fun y : ℝ ↦ (deriv H y - dispersionGamma μ ε ξ s * H y) *
          Complex.exp (-dispersionGamma μ ε ξ s * |y|)) atBot (𝓝 0))
    -- Sheet-trace regularity of `ExPert(·, 0, ·)` and `jPert` for Laplace/Fourier inversion
    (hEx_cont_t : ∀ ξ : ℝ, ContinuousOn (fun t ↦ spaceFourier (fun x' _ ↦ ExPert x' 0 t) ξ 0)
      (Ici 0))
    (hEx_lap_int : ∀ ξ : ℝ, ∀ s : ℂ, max 0 σ₀ < s.re →
      IntegrableOn (fun t ↦ spaceFourier (fun x' _ ↦ ExPert x' 0 t) ξ 0 * Complex.exp (-s * t))
        (Ici 0))
    (hj_cont_t : ∀ ξ : ℝ, ContinuousOn (fun t ↦ spaceFourier jPert ξ t) (Ici 0))
    (hj_lap_int : ∀ ξ : ℝ, ∀ s : ℂ, max 0 σ₀ < s.re →
      IntegrableOn (fun t ↦ spaceFourier jPert ξ t * Complex.exp (-s * t)) (Ici 0))
    (hEx_slice_cont : ∀ t ≥ (0 : ℝ), Continuous (fun x ↦ ExPert x 0 t))
    (hEx_slice_int : ∀ t ≥ (0 : ℝ), Integrable (fun x ↦ ExPert x 0 t))
    (hEx_spec_int : ∀ t ≥ (0 : ℝ),
      Integrable (fun ξ ↦ spaceFourier (fun x' _ ↦ ExPert x' 0 t) ξ 0))
    (hj_slice_cont : ∀ t ≥ (0 : ℝ), Continuous (fun x ↦ jPert x t))
    (hj_slice_int : ∀ t ≥ (0 : ℝ), Integrable (fun x ↦ jPert x t))
    (hj_spec_int : ∀ t ≥ (0 : ℝ), Integrable (fun ξ ↦ spaceFourier jPert ξ t))
    (hj_conv_spec_int : ∀ t ≥ (0 : ℝ),
      Integrable (fun ξ ↦ causalConv (fun τ' ↦ (besselKernelK1 (waveSpeed μ ε) ξ τ' : ℂ))
        (fun τ' ↦ spaceFourier jPert ξ τ') t))
    -- Background-perturbation form of `Ex` and `j`
    (ExSheet j : ℝ → ℝ → ℂ)
    (hExSheet : ∀ x t : ℝ, ExSheet x t = ExPert x 0 t + bgEx ε ξ₀ s₀ γ₀ x 0 t)
    (hjSplit : ∀ x t : ℝ, j x t = jPert x t + bgCurrent ξ₀ s₀ x t) :
    ∀ x : ℝ, ∀ t : ℝ, 0 ≤ t →
      ExSheet x t =
        -((waveImpedance μ ε : ℂ) / 2) *
            (j x t +
              (invSpaceFourier
                (fun ξ t₁ ↦ causalConv (fun τ' ↦ (besselKernelK1 (waveSpeed μ ε) ξ τ' : ℂ))
                  (fun τ' ↦ spaceFourier jPert ξ τ') t₁) x t +
                causalConv (fun τ' ↦ (besselKernelK1 (waveSpeed μ ε) ξ₀ τ' : ℂ))
                  (fun τ' ↦ bgCurrent ξ₀ s₀ x τ') t)) +
          ((waveImpedance μ ε : ℂ) / 2) *
            (bgCurrent ξ₀ s₀ x t +
              causalConv (fun τ' ↦ (besselKernelK1 (waveSpeed μ ε) ξ₀ τ' : ℂ))
                (fun τ' ↦ bgCurrent ξ₀ s₀ x τ') t) +
          bgEx ε ξ₀ s₀ γ₀ x 0 t := by
  have hSpec_eq : ∀ ξ : ℝ, ∀ t : ℝ, 0 ≤ t →
      spaceFourier (fun x' _ ↦ ExPert x' 0 t) ξ 0 =
        -((waveImpedance μ ε : ℂ) / 2) *
          (spaceFourier jPert ξ t +
            causalConv (fun τ' ↦ (besselKernelK1 (waveSpeed μ ε) ξ τ' : ℂ))
              (fun τ' ↦ spaceFourier jPert ξ τ') t) := by
    intro ξ t ht
    let f : ℝ → ℂ := fun t' ↦ spaceFourier (fun x' _ ↦ ExPert x' 0 t') ξ 0
    let g : ℝ → ℂ := fun t' ↦ -((waveImpedance μ ε : ℂ) / 2) *
      (spaceFourier jPert ξ t' +
        causalConv (fun τ' ↦ (besselKernelK1 (waveSpeed μ ε) ξ τ' : ℂ))
          (fun τ' ↦ spaceFourier jPert ξ τ') t')
    let σ₁ : ℝ := max 0 σ₀ + 1
    have hf_cont : ContinuousOn f (Ici 0) := hEx_cont_t ξ
    have hg_cont : ContinuousOn g (Ici 0) := by
      have hconv_cont : ContinuousOn
          (fun t' ↦ causalConv (fun τ' ↦ (besselKernelK1 (waveSpeed μ ε) ξ τ' : ℂ))
            (fun τ' ↦ spaceFourier jPert ξ τ') t') (Ici 0) := by
        rw [continuousOn_iff_continuous_domRestrict]
        let Hc : ℝ → ℂ := fun τ' ↦ spaceFourier jPert ξ (max 0 τ')
        have hHc_cont : Continuous Hc :=
          (continuousOn_iff_continuous_domRestrict.mp (hj_cont_t ξ)).comp
            ((continuous_const.max continuous_id).subtype_mk fun τ' ↦ le_max_left 0 τ')
        have hcomp : Continuous (fun t' : Ici (0 : ℝ) ↦
            causalConv (fun τ' ↦ (besselKernelK1 (waveSpeed μ ε) ξ τ' : ℂ)) Hc t'.1) := by
          have hint_eq : ∀ t' : ℝ,
              causalConv (fun τ' ↦ (besselKernelK1 (waveSpeed μ ε) ξ τ' : ℂ)) Hc t' =
                ∫ τ' in (0 : ℝ)..t',
                  (besselKernelK1 (waveSpeed μ ε) ξ (t' - τ') : ℂ) * Hc τ' := fun t' ↦ by
            rw [causalConv_comm, causalConv_def]
            refine intervalIntegral.integral_congr fun τ' _ ↦ by ring
          have h_prim : Continuous (fun t' : ℝ ↦
              ∫ τ' in (0 : ℝ)..t', (besselKernelK1 (waveSpeed μ ε) ξ (t' - τ') : ℂ) * Hc τ') := by
            rw [continuous_iff_continuousAt]
            intro a
            rw [ContinuousAt, Metric.tendsto_nhds]
            intro ε₀ hε₀
            let R₀ : ℝ := |a| + 1
            have hK_cont : Continuous (fun p : ℝ × ℝ ↦
                (besselKernelK1 (waveSpeed μ ε) ξ (p.1 - p.2) : ℂ) * Hc p.2) :=
              (Complex.continuous_ofReal.comp
                ((continuous_besselKernelK1 (waveSpeed μ ε) ξ).comp
                  (continuous_fst.sub continuous_snd))).mul
                (hHc_cont.comp continuous_snd)
            have hK_box : IsCompact (Icc (-R₀) R₀ ×ˢ Icc (-R₀) R₀) :=
              isCompact_Icc.prod isCompact_Icc
            obtain ⟨M_K, hM_K⟩ := hK_box.exists_bound_of_continuousOn hK_cont.continuousOn
            have hK_uc := hK_box.uniformContinuousOn_of_continuous hK_cont.continuousOn
            let M_pos : ℝ := max M_K 0 + 1
            let δ₁ : ℝ := ε₀ / (2 * M_pos)
            have hδ₁ : 0 < δ₁ := div_pos hε₀ (by positivity)
            have hε2 : 0 < ε₀ / (2 * (|a| + 1)) := div_pos hε₀ (by positivity)
            rw [Metric.uniformContinuousOn_iff] at hK_uc
            obtain ⟨δ₂, hδ₂, huc⟩ := hK_uc (ε₀ / (2 * (|a| + 1))) hε2
            filter_upwards [Metric.ball_mem_nhds a (lt_min zero_lt_one (lt_min hδ₁ hδ₂))] with y hy
            rw [Metric.mem_ball, Real.dist_eq] at hy
            have hy1 : |y - a| < 1 := hy.trans_le (min_le_left _ _)
            have hy_δ1 : |y - a| < δ₁ := hy.trans_le ((min_le_right _ _).trans (min_le_left _ _))
            have hy_δ2 : |y - a| < δ₂ := hy.trans_le ((min_le_right _ _).trans (min_le_right _ _))
            have hy_mem : y ∈ Icc (-R₀) R₀ := by
              rw [mem_Icc]; constructor <;> linarith [abs_lt.mp hy1, le_abs_self a, neg_abs_le a]
            have ha_mem : a ∈ Icc (-R₀) R₀ := by
              rw [mem_Icc]; constructor <;> linarith [le_abs_self a, neg_abs_le a]
            have h_diff_eq :
                (∫ τ' in (0 : ℝ)..y, (besselKernelK1 (waveSpeed μ ε) ξ (y - τ') : ℂ) * Hc τ') -
                  (∫ τ' in (0 : ℝ)..a, (besselKernelK1 (waveSpeed μ ε) ξ (a - τ') : ℂ) * Hc τ') =
                (∫ τ' in (0 : ℝ)..a,
                  ((besselKernelK1 (waveSpeed μ ε) ξ (y - τ') : ℂ) * Hc τ' -
                    (besselKernelK1 (waveSpeed μ ε) ξ (a - τ') : ℂ) * Hc τ')) +
                  ∫ τ' in a..y, (besselKernelK1 (waveSpeed μ ε) ξ (y - τ') : ℂ) * Hc τ' := by
              have hi1 : IntervalIntegrable
                  (fun τ' ↦ (besselKernelK1 (waveSpeed μ ε) ξ (y - τ') : ℂ) * Hc τ') volume 0 a :=
                (hK_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 a
              have hi2 : IntervalIntegrable
                  (fun τ' ↦ (besselKernelK1 (waveSpeed μ ε) ξ (y - τ') : ℂ) * Hc τ') volume a y :=
                (hK_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a y
              have hi3 : IntervalIntegrable
                  (fun τ' ↦ (besselKernelK1 (waveSpeed μ ε) ξ (a - τ') : ℂ) * Hc τ') volume 0 a :=
                (hK_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 a
              rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
                intervalIntegral.integral_sub hi1 hi3]
              abel
            rw [Complex.dist_eq, h_diff_eq]
            have h1 : ‖∫ τ' in (0 : ℝ)..a,
                  ((besselKernelK1 (waveSpeed μ ε) ξ (y - τ') : ℂ) * Hc τ' -
                    (besselKernelK1 (waveSpeed μ ε) ξ (a - τ') : ℂ) * Hc τ')‖ ≤
                (ε₀ / (2 * (|a| + 1))) * |a - 0| := by
              refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ' hτ' ↦ ?_
              have hτ'_box : τ' ∈ Icc (-R₀) R₀ := by
                have hu := uIoc_subset_uIcc hτ'
                rw [uIcc] at hu
                have hR₀_pos : 0 ≤ R₀ := by dsimp [R₀]; positivity
                have hmin : -R₀ ≤ min 0 a := le_min (by linarith)
                  ((by dsimp [R₀]; linarith : -R₀ ≤ -|a|).trans (neg_abs_le a))
                have hmax : max 0 a ≤ R₀ := max_le hR₀_pos
                  ((le_abs_self a).trans (by dsimp [R₀]; linarith))
                exact ⟨hmin.trans hu.1, hu.2.trans hmax⟩
              have hd_p : dist (y, τ') (a, τ') < δ₂ := by
                simpa [Prod.dist_eq, Real.dist_eq] using hy_δ2
              rw [← Complex.dist_eq]
              exact (huc (y, τ') ⟨hy_mem, hτ'_box⟩ (a, τ') ⟨ha_mem, hτ'_box⟩ hd_p).le
            have h2 : ‖∫ τ' in a..y,
                  (besselKernelK1 (waveSpeed μ ε) ξ (y - τ') : ℂ) * Hc τ'‖ ≤
                max M_K 0 * |y - a| := by
              refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ' hτ' ↦ ?_
              have hτ'_box : τ' ∈ Icc (-R₀) R₀ := by
                have hu := uIoc_subset_uIcc hτ'
                rw [uIcc] at hu
                refine ⟨(le_min ha_mem.1 hy_mem.1).trans hu.1,
                  hu.2.trans (max_le ha_mem.2 hy_mem.2)⟩
              exact (hM_K (y, τ') ⟨hy_mem, hτ'_box⟩).trans (le_max_left M_K 0)
            have h1_lt : (ε₀ / (2 * (|a| + 1))) * |a - 0| < ε₀ / 2 := by
              rw [sub_zero]
              have ha1 : 0 < |a| + 1 := by positivity
              calc (ε₀ / (2 * (|a| + 1))) * |a| < (ε₀ / (2 * (|a| + 1))) * (|a| + 1) := by
                    gcongr; linarith
                _ = ε₀ / 2 := by field_simp [ha1.ne']
            have h2_lt : max M_K 0 * |y - a| < ε₀ / 2 := by
              have hMp : 0 < M_pos := by positivity
              calc max M_K 0 * |y - a| ≤ M_pos * |y - a| := by
                    gcongr; dsimp [M_pos]; linarith
                _ < M_pos * δ₁ := by gcongr
                _ = ε₀ / 2 := by dsimp [δ₁]; field_simp [hMp.ne']
            exact (norm_add_le _ _).trans_lt ((add_lt_add (h1.trans_lt h1_lt) (h2.trans_lt h2_lt)
              ).trans_eq (add_halves ε₀))
          exact (h_prim.comp continuous_subtype_val).congr fun t' ↦ (hint_eq t'.1).symm
        refine hcomp.congr fun t' ↦ ?_
        dsimp only [Set.domRestrict]
        rw [causalConv_def, causalConv_def]
        refine intervalIntegral.integral_congr fun τ' hτ' ↦ ?_
        rw [uIcc_of_le t'.2] at hτ'
        dsimp only [Hc]
        rw [max_eq_right (sub_nonneg.mpr hτ'.2)]
      exact continuousOn_const.mul ((hj_cont_t ξ).add hconv_cont)
    have hσ₁_gt : max 0 σ₀ < σ₁ := by dsimp [σ₁]; linarith
    have hf_int : IntegrableOn (fun t' ↦ f t' * Complex.exp (-(σ₁ : ℂ) * t')) (Ici 0) :=
      hEx_lap_int ξ (σ₁ : ℂ) (by simpa using hσ₁_gt)
    have hg_int : IntegrableOn (fun t' ↦ g t' * Complex.exp (-(σ₁ : ℂ) * t')) (Ici 0) := by
      have hσ₁_pos : 0 < (σ₁ : ℂ).re := by
        simpa using (le_max_left (0 : ℝ) σ₀).trans_lt hσ₁_gt
      have hj_s := hj_lap_int ξ (σ₁ : ℂ) (by simpa using hσ₁_gt)
      have hk_s := integrableOn_besselKernelK1_laplace (waveSpeed μ ε) ξ hσ₁_pos
      have hc_s := integrableOn_causalConv_laplace hk_s hj_s
      have hsum := hj_s.add hc_s
      exact (hsum.const_mul (-((waveImpedance μ ε : ℂ) / 2))).congr
        (ae_restrict_of_forall_mem measurableSet_Ici fun t' _ ↦ by dsimp [g]; ring)
    have hlap_eq : ∀ σ : ℝ, σ₁ ≤ σ → scalarLaplace f (σ : ℂ) = scalarLaplace g (σ : ℂ) := by
      intro σ hσ
      have hσ_gt : max 0 σ₀ < ((σ : ℂ)).re := by simpa using hσ₁_gt.trans_le hσ
      have hσ_pos : 0 < ((σ : ℂ)).re := (le_max_left 0 σ₀).trans_lt hσ_gt
      obtain ⟨hJump_LF, hdH_LF, hDecay_top, hDecay_bot⟩ := hGreens ξ (σ : ℂ) hσ_gt
      have hf_ae_zero : ∀ y : ℝ, y ≠ 0 →
          laplaceFourierForcing μ ε
            (fun ξ' y' ↦ spaceFourier (fun x' _ ↦ HzPert x' y' 0) ξ' 0)
            (fun ξ' y' ↦ deriv (fun y'' ↦ spaceFourier (fun x' _ ↦ ExPert x' y'' 0) ξ' 0) y')
            (fun ξ' y' ↦ spaceFourier (fun x' _ ↦ EyPert x' y' 0) ξ' 0)
            ξ y (σ : ℂ) = 0 := by
        intro y hy
        have hHz0 : spaceFourier (fun x' _ ↦ HzPert x' y 0) ξ 0 = 0 := by
          simp [spaceFourier_def, hInit_Hz _ y hy]
        have hEy0 : spaceFourier (fun x' _ ↦ EyPert x' y 0) ξ 0 = 0 := by
          simp [spaceFourier_def, hInit_Ey _ y hy]
        have hdEx0 : deriv (fun y'' ↦ spaceFourier (fun x' _ ↦ ExPert x' y'' 0) ξ 0) y = 0 := by
          have hfn0 : (fun y'' : ℝ ↦ spaceFourier (fun x' _ ↦ ExPert x' y'' 0) ξ 0) =
              fun _ ↦ 0 := funext fun y'' ↦ by simp [spaceFourier_def, hInit_Ex _ y'']
          rw [hfn0]; simp
        simp [hHz0, hEy0, hdEx0]
      have hae_ne : ∀ᵐ y : ℝ, y ≠ 0 := mem_ae_iff.mpr (by simp)
      have hf_int_zero : Integrable (fun y : ℝ ↦
          laplaceFourierForcing μ ε
            (fun ξ' y' ↦ spaceFourier (fun x' _ ↦ HzPert x' y' 0) ξ' 0)
            (fun ξ' y' ↦ deriv (fun y'' ↦ spaceFourier (fun x' _ ↦ ExPert x' y'' 0) ξ' 0) y')
            (fun ξ' y' ↦ spaceFourier (fun x' _ ↦ EyPert x' y' 0) ξ' 0)
            ξ y (σ : ℂ) * (realSgn y : ℂ) *
              Complex.exp (-dispersionGamma μ ε ξ (σ : ℂ) * |y|)) := by
        refine (integrable_zero ℝ ℂ volume).congr ?_
        filter_upwards [hae_ne] with y hy
        rw [hf_ae_zero y hy]; simp
      have hSheet := laplaceFourier3_sheet_Ex_eq hε hMax hReg ξ hσ_gt
        hJump_LF hdH_LF hDecay_top hDecay_bot hf_int_zero
      have hEx0_zero : spaceFourier (fun x' _ ↦ ExPert x' 0 0) ξ 0 = 0 := by
        simp [spaceFourier_def, hInit_Ex _ 0]
      have hInt_force_zero : (∫ y : ℝ, (realSgn y : ℂ) *
          Complex.exp (-dispersionGamma μ ε ξ (σ : ℂ) * |y|) *
            laplaceFourierForcing μ ε
              (fun ξ' y' ↦ spaceFourier (fun x' _ ↦ HzPert x' y' 0) ξ' 0)
              (fun ξ' y' ↦ deriv (fun y'' ↦ spaceFourier (fun x' _ ↦ ExPert x' y'' 0) ξ' 0) y')
              (fun ξ' y' ↦ spaceFourier (fun x' _ ↦ EyPert x' y' 0) ξ' 0)
              ξ y (σ : ℂ)) = 0 := by
        have hae : (fun y : ℝ ↦ (realSgn y : ℂ) *
              Complex.exp (-dispersionGamma μ ε ξ (σ : ℂ) * |y|) *
                laplaceFourierForcing μ ε
                  (fun ξ' y' ↦ spaceFourier (fun x' _ ↦ HzPert x' y' 0) ξ' 0)
                  (fun ξ' y' ↦ deriv (fun y'' ↦ spaceFourier (fun x' _ ↦ ExPert x' y'' 0) ξ' 0) y')
                  (fun ξ' y' ↦ spaceFourier (fun x' _ ↦ EyPert x' y' 0) ξ' 0)
                  ξ y (σ : ℂ)) =ᶠ[ae volume] fun _ ↦ 0 := by
          filter_upwards [hae_ne] with y hy
          rw [hf_ae_zero y hy]; simp
        rw [integral_congr_ae hae, integral_zero]
      rw [hEx0_zero, hInt_force_zero, mul_zero, sub_zero, mul_zero, add_zero] at hSheet
      have ht1 := scalarLaplace_term1_current hμ hε ξ hσ_pos (hj_lap_int ξ (σ : ℂ) hσ_gt)
      change laplaceFourier3 ExPert ξ 0 (σ : ℂ) = scalarLaplace g (σ : ℂ)
      rw [hSheet]
      exact ht1.symm
    exact lerch_complex_eqOn_Ici_of_continuousOn hf_cont hg_cont hf_int hg_int hlap_eq ht
  intro x t ht
  have hEx_inv := invSpaceFourier_spaceFourier_eq (u := fun x' t' ↦ ExPert x' 0 t')
    (hEx_slice_cont t ht) (hEx_slice_int t ht) (hEx_spec_int t ht) x
  have hj_inv := invSpaceFourier_spaceFourier_eq (u := jPert)
    (hj_slice_cont t ht) (hj_slice_int t ht) (hj_spec_int t ht) x
  have hcont_Ex_sf : Continuous (fun ξ : ℝ ↦ spaceFourier (fun x' _ ↦ ExPert x' 0 t) ξ 0) := by
    have hsf : (fun ξ : ℝ ↦ spaceFourier (fun x' _ ↦ ExPert x' 0 t) ξ 0) =
        fun ξ : ℝ ↦ ∫ x' : ℝ, ExPert x' 0 t * Complex.exp (-Complex.I * ξ * x') := by
      ext ξ; rw [spaceFourier_def]
    rw [hsf]
    refine continuous_of_dominated
      (F := fun (ξ : ℝ) (x' : ℝ) ↦ ExPert x' 0 t * Complex.exp (-Complex.I * (ξ : ℂ) * (x' : ℂ)))
      (bound := fun x' ↦ ‖ExPert x' 0 t‖) ?_ ?_ (hEx_slice_int t ht).norm ?_
    · intro ξ; exact ((hEx_slice_cont t ht).mul (by fun_prop)).aestronglyMeasurable
    · intro ξ; exact Eventually.of_forall fun x' ↦ by
        have hexp : ‖Complex.exp (-Complex.I * (ξ : ℂ) * (x' : ℂ))‖ = 1 := by
          have harg : -Complex.I * (ξ : ℂ) * (x' : ℂ) = ((-ξ * x' : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [harg, Complex.norm_exp_ofReal_mul_I]
        rw [norm_mul, hexp, mul_one]
    · exact Eventually.of_forall fun x' ↦ by fun_prop
  have hcont_j_sf : Continuous (fun ξ : ℝ ↦ spaceFourier jPert ξ t) := by
    have hsf : (fun ξ : ℝ ↦ spaceFourier jPert ξ t) =
        fun ξ : ℝ ↦ ∫ x' : ℝ, jPert x' t * Complex.exp (-Complex.I * ξ * x') := by
      ext ξ; rw [spaceFourier_def]
    rw [hsf]
    refine continuous_of_dominated
      (F := fun (ξ : ℝ) (x' : ℝ) ↦ jPert x' t * Complex.exp (-Complex.I * (ξ : ℂ) * (x' : ℂ)))
      (bound := fun x' ↦ ‖jPert x' t‖) ?_ ?_ (hj_slice_int t ht).norm ?_
    · intro ξ; exact ((hj_slice_cont t ht).mul (by fun_prop)).aestronglyMeasurable
    · intro ξ; exact Eventually.of_forall fun x' ↦ by
        have hexp : ‖Complex.exp (-Complex.I * (ξ : ℂ) * (x' : ℂ))‖ = 1 := by
          have harg : -Complex.I * (ξ : ℂ) * (x' : ℂ) = ((-ξ * x' : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [harg, Complex.norm_exp_ofReal_mul_I]
        rw [norm_mul, hexp, mul_one]
    · exact Eventually.of_forall fun x' ↦ by fun_prop
  have hL_int : Integrable (fun ξ : ℝ ↦
      spaceFourier (fun x' _ ↦ ExPert x' 0 t) ξ 0 * Complex.exp (Complex.I * ξ * x)) := by
    have hexp_norm : ∀ ξ : ℝ, ‖Complex.exp (Complex.I * (ξ : ℂ) * x)‖ = 1 := fun ξ ↦ by
      have harg : Complex.I * (ξ : ℂ) * x = ((ξ * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    refine (hEx_spec_int t ht).norm.mono'
      ((hcont_Ex_sf.mul (by fun_prop)).aestronglyMeasurable)
      (Eventually.of_forall fun ξ ↦ ?_)
    rw [norm_mul, hexp_norm, mul_one]
  have hj_e_int : Integrable
      (fun ξ : ℝ ↦ spaceFourier jPert ξ t * Complex.exp (Complex.I * ξ * x)) := by
    have hexp_norm : ∀ ξ : ℝ, ‖Complex.exp (Complex.I * (ξ : ℂ) * x)‖ = 1 := fun ξ ↦ by
      have harg : Complex.I * (ξ : ℂ) * x = ((ξ * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    refine (hj_spec_int t ht).norm.mono'
      ((hcont_j_sf.mul (by fun_prop)).aestronglyMeasurable)
      (Eventually.of_forall fun ξ ↦ ?_)
    rw [norm_mul, hexp_norm, mul_one]
  have hconv_e_int : Integrable (fun ξ : ℝ ↦
      causalConv (fun τ' ↦ (besselKernelK1 (waveSpeed μ ε) ξ τ' : ℂ))
        (fun τ' ↦ spaceFourier jPert ξ τ') t * Complex.exp (Complex.I * ξ * x)) := by
    have hexp_norm : ∀ ξ : ℝ, ‖Complex.exp (Complex.I * (ξ : ℂ) * x)‖ = 1 := fun ξ ↦ by
      have harg : Complex.I * (ξ : ℂ) * x = ((ξ * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    have hmeas : AEStronglyMeasurable (fun ξ : ℝ ↦
        causalConv (fun τ' ↦ (besselKernelK1 (waveSpeed μ ε) ξ τ' : ℂ))
          (fun τ' ↦ spaceFourier jPert ξ τ') t * Complex.exp (Complex.I * ξ * x)) volume := by
      have hsub : (fun ξ : ℝ ↦
            causalConv (fun τ' ↦ (besselKernelK1 (waveSpeed μ ε) ξ τ' : ℂ))
              (fun τ' ↦ spaceFourier jPert ξ τ') t) =
          fun ξ : ℝ ↦ -((waveImpedance μ ε : ℂ) / 2)⁻¹ *
              spaceFourier (fun x' _ ↦ ExPert x' 0 t) ξ 0 - spaceFourier jPert ξ t := by
        ext ξ
        have hsp := hSpec_eq ξ t ht
        have hmul := congrArg (-((waveImpedance μ ε : ℂ) / 2)⁻¹ * ·) hsp
        rw [← mul_assoc] at hmul
        have hinv : -((waveImpedance μ ε : ℂ) / 2)⁻¹ * -((waveImpedance μ ε : ℂ) / 2) = 1 := by
          rw [neg_mul_neg, inv_mul_cancel₀ (by simp [(waveImpedance_pos hμ hε).ne'])]
        rw [hinv, one_mul] at hmul
        linear_combination -hmul
      have hcongr_m : (fun ξ : ℝ ↦
            causalConv (fun τ' ↦ (besselKernelK1 (waveSpeed μ ε) ξ τ' : ℂ))
              (fun τ' ↦ spaceFourier jPert ξ τ') t * Complex.exp (Complex.I * ξ * x)) =
          fun ξ : ℝ ↦ (-((waveImpedance μ ε : ℂ) / 2)⁻¹ *
              spaceFourier (fun x' _ ↦ ExPert x' 0 t) ξ 0 - spaceFourier jPert ξ t) *
            Complex.exp (Complex.I * ξ * x) := by
        ext ξ; exact congrArg (· * Complex.exp (Complex.I * ξ * x)) (congrFun hsub ξ)
      rw [hcongr_m]
      exact (((hcont_Ex_sf.aestronglyMeasurable.const_mul (-((waveImpedance μ ε : ℂ) / 2)⁻¹)).sub
        hcont_j_sf.aestronglyMeasurable)).mul
        (by fun_prop : Continuous fun ξ : ℝ ↦ Complex.exp (Complex.I * ξ * x)).aestronglyMeasurable
    refine (hj_conv_spec_int t ht).norm.mono' hmeas (Eventually.of_forall fun ξ ↦ ?_)
    rw [norm_mul, hexp_norm, mul_one]
  have hSpec_inv : invSpaceFourier (fun ξ t₁ ↦ spaceFourier (fun x' _ ↦ ExPert x' 0 t₁) ξ 0) x t =
      -((waveImpedance μ ε : ℂ) / 2) *
        (jPert x t +
          invSpaceFourier
            (fun ξ t₁ ↦ causalConv (fun τ' ↦ (besselKernelK1 (waveSpeed μ ε) ξ τ' : ℂ))
              (fun τ' ↦ spaceFourier jPert ξ τ') t₁) x t) := by
    rw [invSpaceFourier_def, invSpaceFourier_def, ← hj_inv, invSpaceFourier_def]
    have hcongr : (fun ξ : ℝ ↦
          spaceFourier (fun x' _ ↦ ExPert x' 0 t) ξ 0 * Complex.exp (Complex.I * ξ * x)) =
        fun ξ : ℝ ↦ -((waveImpedance μ ε : ℂ) / 2) *
          (spaceFourier jPert ξ t * Complex.exp (Complex.I * ξ * x) +
            causalConv (fun τ' ↦ (besselKernelK1 (waveSpeed μ ε) ξ τ' : ℂ))
              (fun τ' ↦ spaceFourier jPert ξ τ') t * Complex.exp (Complex.I * ξ * x)) := by
      ext ξ; rw [hSpec_eq ξ t ht]; ring
    rw [hcongr, integral_const_mul, integral_add hj_e_int hconv_e_int]
    ring
  have hEx_inv' : invSpaceFourier (fun ξ t₁ ↦ spaceFourier (fun x' _ ↦ ExPert x' 0 t₁) ξ 0) x t =
      ExPert x 0 t := hEx_inv
  rw [hEx_inv'] at hSpec_inv
  rw [hExSheet x t, hSpec_inv, hjSplit x t]
  ring

/-- **End-to-end Maxwell-to-PIDE reduction theorem** (`\label{Finv j equa}` and `\label{v equa}`,
Section 3.1–3.2):
Given a bulk TM Maxwell–Drude solution `(Ex, Ey, Hz, j)` satisfying
`SatisfiesGrapheneSheetSystemComplex μ ε τ D Ex Ey Hz j` decomposed around the constant-Drude
background plasmon mode `(bgEx, bgEy, bgHz, bgCurrent)` with `SatisfiesDispersion μ ε ξ₀ s₀ γ₀`
and `SatisfiesDrudeModalRelation ε τ₀ D₀ s₀ γ₀` (so the perturbation `(ExPert, EyPert, HzPert)`
vanishes at `t = 0`), then:
1. `j` satisfies the Fourier-convolution current equation `SatisfiesFourierCurrentEq μ ε τ D ξ₀ s₀
   γ₀ (fun x t ↦ j x t - bgCurrent ξ₀ s₀ x t)` (expressed via the perturbation spectrum plus the
   background mode), and
2. for the time-integrated current `v(x, t) = ∫_0^t jPert(x, τ') dτ'` plus background primitive,
   `timePrimitive jPert` satisfies the nonlocal backwards-light-cone PIDE driven by the background
   plasmon forcing and the sheet Drude weight `D(x, t)`.

More specifically, for any sheet perturbation `(ExPert, EyPert, HzPert, jPert)` satisfying bulk TM
Maxwell with zero initial data `(t = 0)` and sheet trace `Ex(x, 0, t) = ExPert(x, 0, t) +
bgEx(x, 0, t)` coupled to total current `j = jPert + bgCurrent` via Drude's law, `timePrimitive
jPert` solves the exact PIDE with backwards light-cone operator `lightConeOp (waveSpeed μ ε)
(timePrimitive jPert)`. -/
theorem grapheneSheetSystem_to_currentPIDE
    {μ ε : ℝ} (hμ : 0 < μ) (hε : 0 < ε) (τ : ℝ≥0∞) (D : ℝ → ℝ → ℝ)
    {ξ₀ : ℝ} {s₀ γ₀ : ℂ}
    {Ex Ey Hz : ℝ → ℝ → ℝ → ℂ} {j : ℝ → ℝ → ℂ}
    (hSys : SatisfiesGrapheneSheetSystemComplex μ ε τ D Ex Ey Hz j)
    {ExPert EyPert HzPert : ℝ → ℝ → ℝ → ℂ} {jPert : ℝ → ℝ → ℂ}
    {B : ℝ → ℝ} {σ₀ : ℝ}
    (hMaxPert : SatisfiesTMMaxwellComplex μ ε ExPert EyPert HzPert)
    (hRegPert : HasBulkLaplaceFourierRegularity ExPert EyPert HzPert B σ₀)
    (hPert_Ex : ∀ x y t : ℝ, Ex x y t = ExPert x y t + bgEx ε ξ₀ s₀ γ₀ x y t)
    (hPert_j : ∀ x t : ℝ, j x t = jPert x t + bgCurrent ξ₀ s₀ x t)
    (hInit_Ex : ∀ x y : ℝ, ExPert x y 0 = 0)
    (hInit_Ey : ∀ x y : ℝ, y ≠ 0 → EyPert x y 0 = 0)
    (hInit_Hz : ∀ x y : ℝ, y ≠ 0 → HzPert x y 0 = 0)
    (hGreens : ∀ ξ : ℝ, ∀ s : ℂ, max 0 σ₀ < s.re →
      let H := fun y ↦ laplaceFourier3 HzPert ξ y s
      (∃ Hplus Hminus : ℂ,
          Tendsto H (nhdsWithin 0 (Ioi 0)) (𝓝 Hplus) ∧
          Tendsto H (nhdsWithin 0 (Iio 0)) (𝓝 Hminus) ∧
          Hplus - Hminus = scalarLaplace (spaceFourier jPert ξ) s) ∧
        (∃ H'₀ : ℂ,
          Tendsto (deriv H) (nhdsWithin 0 (Ioi 0)) (𝓝 H'₀) ∧
          Tendsto (deriv H) (nhdsWithin 0 (Iio 0)) (𝓝 H'₀) ∧
          laplaceFourier3 ExPert ξ 0 s =
            (1 / ((ε : ℂ) * s)) * H'₀ +
              (1 / s) * spaceFourier (fun x' _ ↦ ExPert x' 0 0) ξ 0) ∧
        Tendsto (fun y : ℝ ↦ (deriv H y + dispersionGamma μ ε ξ s * H y) *
          Complex.exp (-dispersionGamma μ ε ξ s * |y|)) atTop (𝓝 0) ∧
        Tendsto (fun y : ℝ ↦ (deriv H y - dispersionGamma μ ε ξ s * H y) *
          Complex.exp (-dispersionGamma μ ε ξ s * |y|)) atBot (𝓝 0))
    (hEx_cont_t : ∀ ξ : ℝ, ContinuousOn (fun t ↦ spaceFourier (fun x' _ ↦ ExPert x' 0 t) ξ 0)
      (Ici 0))
    (hEx_lap_int : ∀ ξ : ℝ, ∀ s : ℂ, max 0 σ₀ < s.re →
      IntegrableOn (fun t ↦ spaceFourier (fun x' _ ↦ ExPert x' 0 t) ξ 0 * Complex.exp (-s * t))
        (Ici 0))
    (hj_cont_t : ∀ ξ : ℝ, ContinuousOn (fun t ↦ spaceFourier jPert ξ t) (Ici 0))
    (hj_lap_int : ∀ ξ : ℝ, ∀ s : ℂ, max 0 σ₀ < s.re →
      IntegrableOn (fun t ↦ spaceFourier jPert ξ t * Complex.exp (-s * t)) (Ici 0))
    (hEx_slice_cont : ∀ t ≥ (0 : ℝ), Continuous (fun x ↦ ExPert x 0 t))
    (hEx_slice_int : ∀ t ≥ (0 : ℝ), Integrable (fun x ↦ ExPert x 0 t))
    (hEx_spec_int : ∀ t ≥ (0 : ℝ),
      Integrable (fun ξ ↦ spaceFourier (fun x' _ ↦ ExPert x' 0 t) ξ 0))
    (hj_slice_cont : ∀ t ≥ (0 : ℝ), Continuous (fun x ↦ jPert x t))
    (hj_slice_int : ∀ t ≥ (0 : ℝ), Integrable (fun x ↦ jPert x t))
    (hj_spec_int : ∀ t ≥ (0 : ℝ), Integrable (fun ξ ↦ spaceFourier jPert ξ t))
    (hj_conv_spec_int : ∀ t ≥ (0 : ℝ),
      Integrable (fun ξ ↦ causalConv (fun τ' ↦ (besselKernelK1 (waveSpeed μ ε) ξ τ' : ℂ))
        (fun τ' ↦ spaceFourier jPert ξ τ') t))
    -- Spatial regularity of `jPert` on `[0, t]` for Fourier–Bessel light-cone inversion
    (hj_cont : ∀ t ≥ (0 : ℝ), ContinuousOn (Function.uncurry jPert) (univ ×ˢ Icc 0 t))
    (hdj_cont : ∀ t ≥ (0 : ℝ),
      ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun z ↦ jPert z p.2) p.1) (univ ×ˢ Icc 0 t))
    (hddj_cont : ∀ t ≥ (0 : ℝ),
      ContinuousOn (fun p : ℝ × ℝ ↦ spatialSecondDeriv jPert p.1 p.2) (univ ×ˢ Icc 0 t))
    (hj_c2 : ∀ t ≥ (0 : ℝ), ∀ τ' ∈ Icc 0 t, ContDiff ℝ 2 (fun y ↦ jPert y τ'))
    (hj_bounds : ∀ t ≥ (0 : ℝ), ∃ B₀ B₁ B₂ M_spec : ℝ → ℝ,
      Integrable B₀ ∧ Integrable B₁ ∧ Integrable B₂ ∧
      (∀ y, ∀ τ' ∈ Icc 0 t, ‖jPert y τ'‖ ≤ B₀ y) ∧
      (∀ y, ∀ τ' ∈ Icc 0 t, ‖deriv (fun z ↦ jPert z τ') y‖ ≤ B₁ y) ∧
      (∀ y, ∀ τ' ∈ Icc 0 t, ‖spatialSecondDeriv jPert y τ'‖ ≤ B₂ y) ∧
      Integrable (fun ξ : ℝ ↦ (1 + ξ ^ 2) * M_spec ξ) ∧
      (∀ ξ, 0 ≤ M_spec ξ) ∧
      (∀ ξ, ∀ τ' ∈ Icc 0 t, ‖spaceFourier jPert ξ τ'‖ ≤ M_spec ξ))
    (hj_cont_x : ∀ x : ℝ, Continuous (fun t' ↦ j x t')) :
    let v : ℝ → ℝ → ℂ := timePrimitive j
    let vPert : ℝ → ℝ → ℂ := timePrimitive jPert
    (∀ x : ℝ, v x 0 = 0) ∧
      (∀ x : ℝ, deriv (fun t' ↦ v x t') 0 = bgCurrent ξ₀ s₀ x 0 + jPert x 0) ∧
      ∀ x : ℝ, ∀ t : ℝ, 0 ≤ t →
        deriv (fun s ↦ deriv (fun t' ↦ v x t') s) t +
            ((dampingRate τ + (waveImpedance μ ε / 2) * D x t : ℝ) : ℂ) *
              deriv (fun t' ↦ v x t') t -
            ((waveImpedance μ ε / (2 * Real.pi) * D x t : ℝ) : ℂ) *
              (lightConeOp (waveSpeed μ ε) vPert x t -
                Real.pi * causalConv (fun τ' ↦ (besselKernelK1 (waveSpeed μ ε) ξ₀ τ' : ℂ))
                  (fun τ' ↦ bgCurrent ξ₀ s₀ x τ') t) =
          ((waveImpedance μ ε / 2 * D x t : ℝ) : ℂ) *
              (bgCurrent ξ₀ s₀ x t +
                causalConv (fun τ' ↦ (besselKernelK1 (waveSpeed μ ε) ξ₀ τ' : ℂ))
                  (fun τ' ↦ bgCurrent ξ₀ s₀ x τ') t) +
            (D x t : ℂ) * bgEx ε ξ₀ s₀ γ₀ x 0 t := by
  intro v vPert
  have hc_pos : 0 < waveSpeed μ ε := waveSpeed_pos hμ hε
  have hExSheet := sheet_Ex_pert_eq_of_laplaceFourier hμ hε ξ₀ hMaxPert hRegPert
    hInit_Ex hInit_Ey hInit_Hz hGreens hEx_cont_t hEx_lap_int hj_cont_t hj_lap_int
    hEx_slice_cont hEx_slice_int hEx_spec_int hj_slice_cont hj_slice_int hj_spec_int
    hj_conv_spec_int (fun x t ↦ Ex x 0 t) j (fun x t ↦ hPert_Ex x 0 t) hPert_j
  have hv_deriv1 : ∀ x t : ℝ, deriv (fun t' ↦ v x t') t = j x t := fun x t ↦ by
    have hftc : HasDerivAt (fun s : ℝ ↦ ∫ τ' in (0 : ℝ)..s, j x τ') (j x t) t :=
      intervalIntegral.integral_hasDerivAt_right ((hj_cont_x x).intervalIntegrable 0 t)
        ((hj_cont_x x).stronglyMeasurableAtFilter volume (𝓝 t)) (hj_cont_x x).continuousAt
    exact hftc.deriv
  refine ⟨fun x ↦ timePrimitive_zero_time j x, fun x ↦ ?_, fun x t ht ↦ ?_⟩
  · rw [hv_deriv1 x 0, hPert_j x 0]; ring
  · have hv_deriv2 : deriv (fun s ↦ deriv (fun t' ↦ v x t') s) t = deriv (fun t' ↦ j x t') t := by
      have hfn : (fun s : ℝ ↦ deriv (fun t' ↦ v x t') s) = fun s ↦ j x s :=
        funext (hv_deriv1 x)
      rw [hfn]
    have hDrude := hSys.2.2.2 x t
    have hEx_t := hExSheet x t ht
    obtain ⟨B₀, B₁, B₂, M_spec, hB₀_i, hB₁_i, hB₂_i, hB₀, hB₁, hB₂, hM_i, hM_nn, hM_b⟩ :=
      hj_bounds t ht
    have hLC := invSpaceFourier_causalConv_besselKernelK1_eq hc_pos ht
      (hj_cont t ht) (hdj_cont t ht) (hddj_cont t ht) (hj_c2 t ht)
      hB₀_i hB₁_i hB₂_i hB₀ hB₁ hB₂ hM_i hM_nn hM_b x
    have hinv_eq : invSpaceFourier
          (fun ξ t₁ ↦ causalConv (fun τ' ↦ (besselKernelK1 (waveSpeed μ ε) ξ τ' : ℂ))
            (fun τ' ↦ spaceFourier jPert ξ τ') t₁) x t =
        -(1 / (Real.pi : ℂ)) * lightConeOp (waveSpeed μ ε) vPert x t := hLC
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hD_Ex_eq : (D x t : ℂ) * Ex x 0 t =
        -((waveImpedance μ ε : ℂ) / 2 * (D x t : ℂ)) * j x t +
          ((waveImpedance μ ε : ℂ) / (2 * (Real.pi : ℂ)) * (D x t : ℂ)) *
            lightConeOp (waveSpeed μ ε) vPert x t +
          ((waveImpedance μ ε : ℂ) / 2 * (D x t : ℂ)) * bgCurrent ξ₀ s₀ x t +
          (D x t : ℂ) * bgEx ε ξ₀ s₀ γ₀ x 0 t := by
      rw [hEx_t, hinv_eq]
      field_simp [hpi_ne]
      ring
    rw [hv_deriv2, hv_deriv1 x t, hDrude]
    have hD_Ex_eq' : (D x t : ℂ) * (fun x t ↦ Ex x 0 t) x t =
        -((waveImpedance μ ε : ℂ) / 2 * (D x t : ℂ)) * j x t +
          ((waveImpedance μ ε : ℂ) / (2 * (Real.pi : ℂ)) * (D x t : ℂ)) *
            lightConeOp (waveSpeed μ ε) vPert x t +
          ((waveImpedance μ ε : ℂ) / 2 * (D x t : ℂ)) * bgCurrent ξ₀ s₀ x t +
          (D x t : ℂ) * bgEx ε ξ₀ s₀ γ₀ x 0 t := hD_Ex_eq
    rw [hD_Ex_eq']
    push_cast
    field_simp [hpi_ne]
    ring

/-! ### 2. Exact Constant-Drude-Weight Solution & Joint Intended-Domain Non-Vacuity -/

/-- **Constant-Drude background verification** (Section 3.2 Remark, l. 616): when
$D(x, t) \equiv D_0$, the temporal primitive $v_0(x, t) = \int_0^t j_0(x, \tau')\,\mathrm{d}\tau'$
of the background plasmon current $j_0(x, t) = 2 e^{i\xi_0 x} e^{-s_0 t}$ satisfies
`SatisfiesCurrentPIDE μ ε τ (fun _ _ ↦ D₀) ξ₀ s₀ γ₀ v₀` whenever $s_0 \ne 0$ and
$(\tau, D_0, s_0, \gamma_0)$ satisfies the modal Drude relation
`SatisfiesDrudeModalRelation ε τ D₀ s₀ γ₀`. -/
theorem constantDrude_bgMode_satisfiesCurrentPIDE
    {μ ε : ℝ} (hμ : 0 < μ) (hε : 0 < ε) (τ : ℝ≥0∞) {D₀ ξ₀ : ℝ} {s₀ γ₀ : ℂ}
    (hs₀ : s₀ ≠ 0) (hModal : SatisfiesDrudeModalRelation ε τ D₀ s₀ γ₀) :
    SatisfiesCurrentPIDE μ ε τ (fun _ _ ↦ D₀) ξ₀ s₀ γ₀
      (timePrimitive (bgCurrent ξ₀ s₀)) := by
  have hc_pos : 0 < waveSpeed μ ε := waveSpeed_pos hμ hε
  have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
  have hj_cont : ∀ x : ℝ, Continuous (fun t' ↦ bgCurrent ξ₀ s₀ x t') := fun x ↦ by
    simp_rw [bgCurrent_def]; fun_prop
  have hv_deriv1 : ∀ x t : ℝ, deriv (fun t' ↦ timePrimitive (bgCurrent ξ₀ s₀) x t') t =
      bgCurrent ξ₀ s₀ x t := fun x t ↦
    (intervalIntegral.integral_hasDerivAt_right ((hj_cont x).intervalIntegrable 0 t)
      ((hj_cont x).stronglyMeasurableAtFilter volume (𝓝 t)) (hj_cont x).continuousAt).deriv
  refine ⟨fun x ↦ timePrimitive_zero_time (bgCurrent ξ₀ s₀) x,
    fun x ↦ hv_deriv1 x 0, fun x t ht ↦ ?_⟩
  have hv_deriv2 :
      deriv (fun s ↦ deriv (fun t' ↦ timePrimitive (bgCurrent ξ₀ s₀) x t') s) t =
        -s₀ * bgCurrent ξ₀ s₀ x t := by
    have hfn : (fun s : ℝ ↦ deriv (fun t' ↦ timePrimitive (bgCurrent ξ₀ s₀) x t') s) =
        fun s ↦ bgCurrent ξ₀ s₀ x s := funext (hv_deriv1 x)
    rw [hfn]
    have hd : HasDerivAt (fun s : ℝ ↦ bgCurrent ξ₀ s₀ x s) (-s₀ * bgCurrent ξ₀ s₀ x t) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ -s₀ * (s : ℂ)) (-s₀) t := by
        simpa [mul_one] using Complex.ofRealCLM.hasDerivAt.const_mul (-s₀)
      exact (hlin.cexp.const_mul (2 * Complex.exp (Complex.I * ξ₀ * x))).congr_deriv
        (by rw [bgCurrent_def]; ring)
    exact hd.deriv
  have hPW := neg_inv_pi_mul_lightConeOp_planeWave hc_pos
    (h := fun t' ↦ (2 : ℂ) * Complex.exp (-s₀ * t')) (by fun_prop) ξ₀ x ht
  have hbg_eq : (fun (x' : ℝ) (t' : ℝ) ↦ Complex.exp (Complex.I * ξ₀ * x') *
      ((2 : ℂ) * Complex.exp (-s₀ * t'))) = bgCurrent ξ₀ s₀ := by
    ext x' t'; rw [bgCurrent_def]; ring
  have hbg_x : (fun τ' : ℝ ↦ Complex.exp (Complex.I * ξ₀ * x) *
      ((2 : ℂ) * Complex.exp (-s₀ * τ'))) = fun τ' : ℝ ↦ bgCurrent ξ₀ s₀ x τ' := by
    ext τ'; rw [bgCurrent_def]; ring
  have hPW' : -(1 / (Real.pi : ℂ)) *
        lightConeOp (waveSpeed μ ε) (timePrimitive (bgCurrent ξ₀ s₀)) x t =
      causalConv (fun τ' ↦ (besselKernelK1 (waveSpeed μ ε) ξ₀ τ' : ℂ))
        (fun τ' ↦ bgCurrent ξ₀ s₀ x τ') t := by
    simpa only [hbg_eq, hbg_x] using hPW
  have hLC : ((waveImpedance μ ε / (2 * Real.pi) * D₀ : ℝ) : ℂ) *
        lightConeOp (waveSpeed μ ε) (timePrimitive (bgCurrent ξ₀ s₀)) x t =
      -((waveImpedance μ ε / 2 * D₀ : ℝ) : ℂ) *
        causalConv (fun τ' ↦ (besselKernelK1 (waveSpeed μ ε) ξ₀ τ' : ℂ))
          (fun τ' ↦ bgCurrent ξ₀ s₀ x τ') t := by
    have hmul := congrArg (fun z : ℂ ↦ -((waveImpedance μ ε / 2 * D₀ : ℝ) : ℂ) * z) hPW'
    rw [← hmul]
    push_cast
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpi_ne]
  rw [hv_deriv2, hv_deriv1 x t, hLC]
  rw [satisfiesDrudeModalRelation_def] at hModal
  have hMod : -2 * s₀ + 2 * (dampingRate τ : ℂ) = (D₀ : ℂ) * γ₀ / ((ε : ℂ) * s₀) := by
    linear_combination hModal
  have hEx_eq : bgEx ε ξ₀ s₀ γ₀ x 0 t =
      (γ₀ / (2 * (ε : ℂ) * s₀)) * bgCurrent ξ₀ s₀ x t := by
    rw [bgEx_def, bgCurrent_def]
    simp only [abs_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    ring
  rw [hEx_eq]
  push_cast
  calc -s₀ * bgCurrent ξ₀ s₀ x t +
        ((dampingRate τ : ℂ) + (waveImpedance μ ε : ℂ) / 2 * (D₀ : ℂ)) *
          bgCurrent ξ₀ s₀ x t -
        -((waveImpedance μ ε : ℂ) / 2 * (D₀ : ℂ)) *
          causalConv (fun τ' ↦ (besselKernelK1 (waveSpeed μ ε) ξ₀ τ' : ℂ))
            (fun τ' ↦ bgCurrent ξ₀ s₀ x τ') t
      = ((-2 * s₀ + 2 * (dampingRate τ : ℂ)) / 2) * bgCurrent ξ₀ s₀ x t +
          ((waveImpedance μ ε : ℂ) / 2 * (D₀ : ℂ)) *
            (bgCurrent ξ₀ s₀ x t +
              causalConv (fun τ' ↦ (besselKernelK1 (waveSpeed μ ε) ξ₀ τ' : ℂ))
                (fun τ' ↦ bgCurrent ξ₀ s₀ x τ') t) := by ring
    _ = ((waveImpedance μ ε : ℂ) / 2 * (D₀ : ℂ)) *
          (bgCurrent ξ₀ s₀ x t +
            causalConv (fun τ' ↦ (besselKernelK1 (waveSpeed μ ε) ξ₀ τ' : ℂ))
              (fun τ' ↦ bgCurrent ξ₀ s₀ x τ') t) +
          (D₀ : ℂ) * ((γ₀ / (2 * (ε : ℂ) * s₀)) * bgCurrent ξ₀ s₀ x t) := by
        rw [hMod]
        field_simp [hεC, hs₀]
        ring

/-- **Real constant-Drude benchmark solution** (Section 4.4, `l. 1007–1009`): for the undamped
nondimensional benchmark ($\mu = \varepsilon = 1$, $\tau = \infty$, $D_0 > 0$, $\xi_0 \ne 0$,
$\omega_0 = \mathrm{undampedOmega0}\,1\,1\,D_0\,\xi_0$, $\gamma_0 = \mathrm{undampedGamma0}\,
1\,1\,D_0\,\xi_0$), the real temporal primitive
$v_0(x, t) = \int_0^t 2\cos(\xi_0 x - \omega_0 \tau')\,\mathrm{d}\tau'$ satisfies
`SatisfiesNondimCurrentPIDEReal ⊤ (fun _ _ ↦ D₀) ξ₀ ω₀ (Complex.I * ω₀) γ₀ v₀`. -/
theorem constantDrude_bgCurrentReal_satisfiesNondimCurrentPIDEReal
    {D₀ ξ₀ : ℝ} (hD₀ : 0 < D₀) (hξ₀ : ξ₀ ≠ 0) :
    let ω₀ := undampedOmega0 1 1 D₀ ξ₀
    let γ₀ := undampedGamma0 1 1 D₀ ξ₀
    SatisfiesNondimCurrentPIDEReal ⊤ (fun _ _ ↦ D₀) ξ₀ ω₀ (Complex.I * ω₀) (γ₀ : ℂ)
      (timePrimitiveReal (fun x t ↦ bgCurrentReal ξ₀ ω₀ x t)) := by
  dsimp only
  set ω₀ := undampedOmega0 1 1 D₀ ξ₀
  set γ₀ := undampedGamma0 1 1 D₀ ξ₀
  have hClass := undamped_root_classification zero_lt_one zero_lt_one hD₀ hξ₀
  have h1 := hClass.2.2.1 1 (Or.inl rfl)
  have hs_eq : (((1 * ω₀ : ℝ) : ℂ) * Complex.I) = Complex.I * (ω₀ : ℂ) := by
    rw [one_mul, mul_comm]
  rw [hs_eq] at h1
  have hModal : SatisfiesDrudeModalRelation 1 ⊤ D₀ (Complex.I * (ω₀ : ℂ)) (γ₀ : ℂ) := h1.2.1
  have hω₀ : 0 < ω₀ := hClass.1.1
  have hs₀_ne : Complex.I * (ω₀ : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω₀.ne')
  have hPIDE_c := constantDrude_bgMode_satisfiesCurrentPIDE zero_lt_one zero_lt_one ⊤ (ξ₀ := ξ₀)
    hs₀_ne hModal
  let j_real : ℝ → ℝ → ℝ := fun x t ↦ bgCurrentReal ξ₀ ω₀ x t
  let j_c : ℝ → ℝ → ℂ := bgCurrent ξ₀ (Complex.I * ω₀)
  have hj_re : ∀ x t, (j_c x t).re = j_real x t := fun x t ↦ bgCurrent_re_of_pure_imag ξ₀ ω₀ x t
  have hj_c_cont : ∀ x : ℝ, Continuous (fun τ' ↦ j_c x τ') := fun x ↦ by
    dsimp [j_c]; simp_rw [bgCurrent_def]; fun_prop
  have hv_re : ∀ x t, (timePrimitive j_c x t).re = timePrimitiveReal j_real x t := fun x t ↦ by
    rw [timePrimitive_def, timePrimitiveReal_def, ← RCLike.re_to_complex,
      ← intervalIntegral.intervalIntegral_re ((hj_c_cont x).intervalIntegrable 0 t)]
    exact intervalIntegral.integral_congr fun τ' _ ↦ hj_re x τ'
  have hj_cont : ∀ x : ℝ, Continuous (fun t' ↦ j_real x t') := fun x ↦ by
    dsimp [j_real]; simp_rw [bgCurrentReal_def]; fun_prop
  have hv_deriv1 : ∀ x t : ℝ, deriv (fun t' ↦ timePrimitiveReal j_real x t') t = j_real x t :=
    fun x t ↦
      (intervalIntegral.integral_hasDerivAt_right ((hj_cont x).intervalIntegrable 0 t)
        ((hj_cont x).stronglyMeasurableAtFilter volume (𝓝 t)) (hj_cont x).continuousAt).deriv
  refine ⟨fun x ↦ timePrimitiveReal_zero_time j_real x, fun x ↦ hv_deriv1 x 0, fun x t ht ↦ ?_⟩
  have hEq_c := congrArg Complex.re (hPIDE_c.2.2 x t ht)
  have hd_c1 : ∀ x' s : ℝ, deriv (fun t' ↦ timePrimitive j_c x' t') s = j_c x' s := fun x' s ↦
    (intervalIntegral.integral_hasDerivAt_right ((hj_c_cont x').intervalIntegrable 0 s)
      ((hj_c_cont x').stronglyMeasurableAtFilter volume (𝓝 s))
      (hj_c_cont x').continuousAt).deriv
  have hd_c2 : deriv (fun s ↦ deriv (fun t' ↦ timePrimitive j_c x t') s) t =
      deriv (fun s ↦ j_c x s) t := by
    have hfn : (fun s : ℝ ↦ deriv (fun t' ↦ timePrimitive j_c x t') s) = fun s ↦ j_c x s :=
      funext (hd_c1 x)
    rw [hfn]
  have hd_r2 : deriv (fun s ↦ deriv (fun t' ↦ timePrimitiveReal j_real x t') s) t =
      deriv (fun s ↦ j_real x s) t := by
    have hfn : (fun s : ℝ ↦ deriv (fun t' ↦ timePrimitiveReal j_real x t') s) =
        fun s ↦ j_real x s := funext (hv_deriv1 x)
    rw [hfn]
  have hd_j_re : (deriv (fun s ↦ j_c x s) t).re = deriv (fun s ↦ j_real x s) t := by
    have hdiff' : DifferentiableAt ℝ (fun s ↦ j_c x s) t := by
      dsimp [j_c]; simp_rw [bgCurrent_def]; fun_prop
    have hre := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hdiff'.hasDerivAt).deriv
    change deriv (fun s ↦ (j_c x s).re) t = (deriv (fun s ↦ j_c x s) t).re at hre
    have hfn : (fun s ↦ (j_c x s).re) = fun s ↦ j_real x s := funext (hj_re x)
    rw [hfn] at hre
    exact hre.symm
  have hLC_re : (lightConeOp (waveSpeed 1 1) (timePrimitive j_c) x t).re =
      nondimLightConeOpReal (timePrimitiveReal j_real) x t := by
    have hPW_c := neg_inv_pi_mul_lightConeOp_planeWave zero_lt_one
      (h := fun t' ↦ (2 : ℂ) * Complex.exp (-(Complex.I * (ω₀ : ℂ)) * t')) (by fun_prop) ξ₀ x ht
    have hPW_r := neg_inv_pi_mul_lightConeOpReal_travelingCos zero_lt_one ξ₀ ω₀ x ht
    have hc1 : (fun (x' : ℝ) (t' : ℝ) ↦ Complex.exp (Complex.I * ξ₀ * x') *
        ((2 : ℂ) * Complex.exp (-(Complex.I * (ω₀ : ℂ)) * t'))) = j_c := by
      ext x' t'; simp only [j_c, bgCurrent_def]; ring
    have hc2 : (fun τ' : ℝ ↦ Complex.exp (Complex.I * ξ₀ * x) *
        ((2 : ℂ) * Complex.exp (-(Complex.I * (ω₀ : ℂ)) * τ'))) = fun τ' : ℝ ↦ j_c x τ' := by
      ext τ'; simp only [j_c, bgCurrent_def]; ring
    have hPW_c' : -(1 / (Real.pi : ℂ)) * lightConeOp 1 (timePrimitive j_c) x t =
        causalConv (fun τ' ↦ (besselKernelK1 1 ξ₀ τ' : ℂ)) (fun τ' ↦ j_c x τ') t := by
      simpa only [hc1, hc2] using hPW_c
    have hconv_re : (causalConv (fun τ' ↦ (besselKernelK1 1 ξ₀ τ' : ℂ)) (fun τ' ↦ j_c x τ') t).re =
        causalConvReal (besselKernelK1 1 ξ₀) (fun τ' ↦ j_real x τ') t := by
      rw [causalConv_def, causalConvReal_def]
      have hint : IntervalIntegrable
          (fun τ' ↦ (besselKernelK1 1 ξ₀ τ' : ℂ) * j_c x (t - τ')) volume 0 t :=
        ((Complex.continuous_ofReal.comp (continuous_besselKernelK1 1 ξ₀)).mul
          ((hj_c_cont x).comp (continuous_const.sub continuous_id))).intervalIntegrable 0 t
      have hre := intervalIntegral.intervalIntegral_re hint
      dsimp only [RCLike.re_to_complex] at hre
      rw [← hre]
      refine intervalIntegral.integral_congr fun τ' _ ↦ ?_
      rw [Complex.re_ofReal_mul, hj_re]
    have hre_c := congrArg Complex.re hPW_c'
    have hpre_c : -(1 / (Real.pi : ℂ)) = ((-(1 / Real.pi) : ℝ) : ℂ) := by push_cast; rfl
    rw [hpre_c, Complex.re_ofReal_mul, hconv_re] at hre_c
    change -(1 / Real.pi) * (lightConeOp 1 (timePrimitive j_c) x t).re =
      causalConvReal (besselKernelK1 1 ξ₀) (fun τ' ↦ j_real x τ') t at hre_c
    have hPW_r' : -(1 / Real.pi) * nondimLightConeOpReal (timePrimitiveReal j_real) x t =
        causalConvReal (besselKernelK1 1 ξ₀) (fun τ' ↦ j_real x τ') t := by
      have hr1 : (fun x' t' ↦ 2 * Real.cos (ξ₀ * x' - ω₀ * t')) = j_real := by
        ext x' t'; dsimp [j_real]; rw [bgCurrentReal_def]
      have hr2 : (fun τ' : ℝ ↦ 2 * Real.cos (ξ₀ * x - ω₀ * τ')) = fun τ' : ℝ ↦ j_real x τ' := by
        ext τ'; dsimp [j_real]; rw [bgCurrentReal_def]
      rw [nondimLightConeOpReal_def]
      simpa only [hr1, hr2] using hPW_r
    rw [← hPW_r'] at hre_c
    have hpi_ne : -(1 / Real.pi) ≠ 0 := neg_ne_zero.mpr (one_div_ne_zero Real.pi_ne_zero)
    rw [waveSpeed_one_one]
    exact mul_left_cancel₀ hpi_ne hre_c
  have hConv_re : (causalConv (fun τ' ↦ (besselKernelK1 (waveSpeed 1 1) ξ₀ τ' : ℂ))
      (fun τ' ↦ j_c x τ') t).re =
      causalConvReal (nondimBesselKernelK1 ξ₀) (fun τ' ↦ j_real x τ') t := by
    rw [waveSpeed_one_one, causalConv_def, causalConvReal_def]
    have hint : IntervalIntegrable
        (fun τ' ↦ (besselKernelK1 1 ξ₀ τ' : ℂ) * j_c x (t - τ')) volume 0 t :=
      ((Complex.continuous_ofReal.comp (continuous_besselKernelK1 1 ξ₀)).mul
        ((hj_c_cont x).comp (continuous_const.sub continuous_id))).intervalIntegrable 0 t
    have hre := intervalIntegral.intervalIntegral_re hint
    dsimp only [RCLike.re_to_complex] at hre
    rw [← hre]
    refine intervalIntegral.integral_congr fun τ' _ ↦ ?_
    rw [nondimBesselKernelK1_eq, Complex.re_ofReal_mul, hj_re]
  rw [hd_c2, hd_c1 x t] at hEq_c
  rw [hd_r2, hv_deriv1 x t]
  simp only [dampingRate_top, waveImpedance_one_one, waveSpeed_one_one] at hEq_c hLC_re hConv_re ⊢
  have hRe_lhs : (deriv (fun s ↦ j_c x s) t +
      ((0 + 1 / 2 * D₀ : ℝ) : ℂ) * j_c x t -
      ((1 / (2 * Real.pi) * D₀ : ℝ) : ℂ) *
        lightConeOp 1 (timePrimitive j_c) x t).re =
      deriv (fun s ↦ j_real x s) t +
        (0 + 1 / 2 * D₀) * j_real x t -
        1 / (2 * Real.pi) * D₀ * nondimLightConeOpReal (timePrimitiveReal j_real) x t := by
    rw [Complex.sub_re, Complex.add_re, hd_j_re, Complex.re_ofReal_mul, hj_re,
      Complex.re_ofReal_mul, hLC_re]
  have hRe_rhs : (((1 / 2 * D₀ : ℝ) : ℂ) * (j_c x t +
        causalConv (fun τ' ↦ (besselKernelK1 1 ξ₀ τ' : ℂ)) (fun τ' ↦ j_c x τ') t) +
      (D₀ : ℂ) * bgEx 1 ξ₀ (Complex.I * ω₀) (γ₀ : ℂ) x 0 t).re =
      1 / 2 * D₀ * (j_real x t +
        causalConvReal (nondimBesselKernelK1 ξ₀) (fun τ' ↦ j_real x τ') t) +
        D₀ * (bgEx 1 ξ₀ (Complex.I * ω₀) (γ₀ : ℂ) x 0 t).re := by
    rw [Complex.add_re, Complex.re_ofReal_mul, Complex.add_re, hj_re, hConv_re,
      Complex.re_ofReal_mul]
  rw [hRe_lhs, hRe_rhs] at hEq_c
  exact hEq_c

/-- **Joint intended-domain non-vacuity witness** for the paper's graphene parameters
($\mu = 1$, $\varepsilon = 1$, $\tau = \infty$, $D_0 = 0.675$, $\xi_0 = 4$):
there exists a non-degenerate localized surface-plasmon solution `(Ex, Ey, Hz, j)` satisfying
simultaneously the bulk dispersion relation, modal Drude relation, Drude quartic, the full
complex and real TM Maxwell–Drude conductive-sheet systems, the dimensional complex PIDE, and the
nondimensional real PIDE with `1.1376 < ω₀ < 1.1377` and `0 < γ₀`. -/
theorem graphene_benchmark_reduction_nonvacuity :
    let D₀ : ℝ := 675 / 1000
    let ξ₀ : ℝ := 4
    let ω₀ := undampedOmega0 1 1 D₀ ξ₀
    let γ₀ := undampedGamma0 1 1 D₀ ξ₀
    let s₀ : ℂ := Complex.I * (ω₀ : ℂ)
    1.1376 < ω₀ ∧ ω₀ < 1.1377 ∧ 0 < γ₀ ∧
      SatisfiesDispersion 1 1 ξ₀ s₀ (γ₀ : ℂ) ∧
      SatisfiesDrudeModalRelation 1 ⊤ D₀ s₀ (γ₀ : ℂ) ∧
      SatisfiesDrudeQuartic 1 1 ⊤ D₀ ξ₀ s₀ ∧
      SatisfiesGrapheneSheetSystemComplex 1 1 ⊤ (fun _ _ ↦ D₀)
        (bgEx 1 ξ₀ s₀ γ₀) (bgEy 1 ξ₀ s₀ γ₀) (bgHz ξ₀ s₀ γ₀) (bgCurrent ξ₀ s₀) ∧
      SatisfiesGrapheneSheetSystemReal 1 1 ⊤ (fun _ _ ↦ D₀)
        (fun x y t ↦ (bgEx 1 ξ₀ s₀ γ₀ x y t).re)
        (fun x y t ↦ (bgEy 1 ξ₀ s₀ γ₀ x y t).re)
        (fun x y t ↦ (bgHz ξ₀ s₀ γ₀ x y t).re)
        (fun x t ↦ (bgCurrent ξ₀ s₀ x t).re) ∧
      SatisfiesCurrentPIDE 1 1 ⊤ (fun _ _ ↦ D₀) ξ₀ s₀ (γ₀ : ℂ)
        (timePrimitive (bgCurrent ξ₀ s₀)) ∧
      SatisfiesNondimCurrentPIDEReal ⊤ (fun _ _ ↦ D₀) ξ₀ ω₀ s₀ (γ₀ : ℂ)
        (timePrimitiveReal (fun x t ↦ bgCurrentReal ξ₀ ω₀ x t)) := by
  dsimp only
  set D₀ : ℝ := 675 / 1000
  set ξ₀ : ℝ := 4
  set ω₀ := undampedOmega0 1 1 D₀ ξ₀
  set γ₀ := undampedGamma0 1 1 D₀ ξ₀
  set s₀ : ℂ := Complex.I * (ω₀ : ℂ)
  have hBds := undampedOmega0_benchmark_bounds
  have hClass := undamped_root_classification zero_lt_one zero_lt_one (by norm_num : (0 : ℝ) < D₀)
    (by norm_num : ξ₀ ≠ 0)
  have h1 := hClass.2.2.1 1 (Or.inl rfl)
  have hs_eq : (((1 * ω₀ : ℝ) : ℂ) * Complex.I) = s₀ := by
    dsimp [s₀]; rw [one_mul, mul_comm]
  rw [hs_eq] at h1
  have hs₀_ne : s₀ ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hClass.1.1.ne')
  exact ⟨hBds.1, hBds.2, hClass.1.2, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2,
    constantDrude_bgMode_satisfiesCurrentPIDE zero_lt_one zero_lt_one ⊤ hs₀_ne h1.2.1,
    constantDrude_bgCurrentReal_satisfiesNondimCurrentPIDEReal (by norm_num) (by norm_num)⟩

end Papers.arxiv_2506_11390

