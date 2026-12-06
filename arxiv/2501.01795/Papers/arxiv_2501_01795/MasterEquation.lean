module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. O. Mchedlov-Petrosyan, L. N. Davydov,
   "Kinetic Model of the Emergence of Autocatalysis", arXiv:2501.01795 (v1),
   https://arxiv.org/abs/2501.01795. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_01795.Basic
public import Mathlib.MeasureTheory.Integral.Prod

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Master Equation and Exact Fourier-Space Solution (Sections 1 and 2)

Formalization of Sections 1 and 2 (`(1.1)-(1.3)` and `(2.1)-(2.12)`) of P. O. Mchedlov-Petrosyan
and L. N. Davydov (`arXiv:2501.01795v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2501_01795.isMasterEquationSol`,
  `Papers.arxiv_2501_01795.isMasterEquationDiffKernel`: Nonlinear integro-differential master
  equation `(1.1)-(1.3)` and mass conservation.
* `Papers.arxiv_2501_01795.masterFourierExact`: Fourier-transformed master equation `(2.4)`.
* `Papers.arxiv_2501_01795.integratingFactorW`, `Papers.arxiv_2501_01795.uSol`:
  Integrating factor `(2.5)` / `(2.10)` and general solution `(2.7)` of `(2.6)`.
* `Papers.arxiv_2501_01795.masterRho`, `Papers.arxiv_2501_01795.masterFourierSol`:
  Exact Fourier-space solution `(2.9)` / `(2.11)-(2.12)` solving `(2.4)`.

## Source correspondence

* Equations `(1.1)-(1.3)` and `(2.1)-(2.12)` in `main.tex`
  (`arXiv:2501.01795v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_01795

open Real Complex MeasureTheory Filter Set
open scoped Topology

section Helpers

private theorem two_pi_ne_zero_c : (2 * π : ℂ) ≠ 0 :=
  mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)

private theorem integral_ofReal_c (f : ℝ → ℝ) :
    ∫ z : ℝ, (f z : ℂ) = ((∫ z : ℝ, f z : ℝ) : ℂ) := integral_ofReal

private theorem cexp_neg_I_mul_I (a z : ℝ) :
    Complex.exp (-I * (I * (a : ℂ)) * (z : ℂ)) = (Real.exp (a * z) : ℂ) := by
  rw [Complex.ofReal_exp]; congr 1; ring_nf; rw [Complex.I_sq]; push_cast; ring

private theorem I_mul_ofReal_mul (a b : ℝ) : I * ((a * b : ℝ) : ℂ) = I * a * b := by
  push_cast; ring

private theorem hasDerivAt_ofReal_mul_const (a b : ℂ) (s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ a * (x : ℂ) * b) (a * b) s := by
  simpa [mul_assoc] using ((hasDerivAt_id s).ofReal_comp.const_mul a).mul_const b

/-- Nonvanishing of `fourierRep f₀ (I * k * t)` when `∫ exp(k t z) f₀(z) dz ≠ 0`. -/
theorem fourierRep_I_mul_ne_zero {f₀ : ℝ → ℝ} {k t : ℝ}
    (hZ : ∫ z : ℝ, Real.exp (k * t * z) * f₀ z ≠ 0) : fourierRep f₀ (I * k * t) ≠ 0 :=
  fun h0 ↦ hZ <| Complex.ofReal_eq_zero.mp <| by
    have h2 := two_pi_mul_fourierRep_I_mul f₀ (k * t)
    rwa [I_mul_ofReal_mul, h0, mul_zero, eq_comm] at h2

/-- Entire complex differentiability of `fourierRep g` when `g` has all exponential moments. -/
theorem differentiable_fourierRep_real {g : ℝ → ℝ}
    (hg : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * g z)) :
    Differentiable ℂ (fourierRep g) := fun ω ↦ (hasDerivAt_fourierRep g hg ω).differentiableAt

private theorem exp_mul_le_exp_add_exp {a b c z : ℝ} (h1 : a ≤ b) (h2 : b ≤ c) :
    Real.exp (b * z) ≤ Real.exp (c * z) + Real.exp (a * z) := by
  rcases le_total 0 z with hz | hz
  · linarith [Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h2 hz), Real.exp_pos (a * z)]
  · linarith [Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right h1 hz), Real.exp_pos (c * z)]

private theorem exp_mul_ball_le {a b r : ℝ} (h : |b - a| ≤ r) (z : ℝ) :
    Real.exp (b * z) ≤ Real.exp ((a + r) * z) + Real.exp ((a - r) * z) :=
  exp_mul_le_exp_add_exp (by linarith [(abs_sub_le_iff.mp h).2])
    (by linarith [(abs_sub_le_iff.mp h).1])

private theorem integrable_abs_mul_exp_add_exp {w : ℝ → ℝ}
    (hw : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * w z)) (a b : ℝ) :
    Integrable (fun z : ℝ ↦ |w z| * (Real.exp (a * z) + Real.exp (b * z))) :=
  ((integrable_abs_pow_mul_exp_mul_abs w hw 0 a).add
    (integrable_abs_pow_mul_exp_mul_abs w hw 0 b)).congr
    (ae_of_all _ fun _ ↦ by simp only [Pi.add_apply, pow_zero, one_mul]; ring)

private theorem measurePreserving_sub_snd :
    MeasurePreserving (fun p : ℝ × ℝ ↦ (p.1 - p.2, p.2))
      (volume.prod volume) (volume.prod volume) := by
  have hm : Measurable (fun p : ℝ × ℝ ↦ (p.1 - p.2, p.2)) := by fun_prop
  refine ⟨hm, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hm hs, Measure.prod_apply_symm (hm hs), Measure.prod_apply_symm hs]
  exact lintegral_congr fun y ↦ (measurePreserving_sub_right volume y).measure_preimage
    (measurable_prodMk_right hs).nullMeasurableSet

private def shearSubHomeomorph : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
  ⟨⟨fun p ↦ (p.1 - p.2, p.2), fun q ↦ (q.1 + q.2, q.2),
    fun _ ↦ by ext <;> simp, fun _ ↦ by ext <;> simp⟩, by fun_prop, by fun_prop⟩

private theorem integrable_comp_sub_mul {E : Type*} [NormedAddCommGroup E]
    {α β : ℝ → E} (hα : Integrable α) (hβ : Integrable β) (mul : E → E → E)
    (hmul : ∀ a b, ‖mul a b‖ ≤ ‖a‖ * ‖b‖) (hcont : Continuous (fun p : E × E ↦ mul p.1 p.2)) :
    Integrable (fun p : ℝ × ℝ ↦ mul (α (p.1 - p.2)) (β p.2)) (volume.prod volume) :=
  (measurePreserving_sub_snd.integrable_comp_emb shearSubHomeomorph.measurableEmbedding).mpr <|
    (hα.norm.mul_prod hβ.norm).mono' (hcont.comp_aestronglyMeasurable
      ((hα.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst).prodMk
        (hβ.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)))
      (ae_of_all _ fun _ ↦ hmul _ _)

end Helpers

section MasterEquationDef

/-- Master equation `(1.1)-(1.2)`: unit normalization and evolution of `f(x, t)` for `t ∈ T`. -/
@[nolint defsWithUnderscore]
def isMasterEquationSol (k : ℝ) (wCond : ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ) (T : Set ℝ) : Prop :=
  ∀ t ∈ T, (∫ y : ℝ, f y t = 1) ∧ Integrable (fun y : ℝ ↦ y * f y t) ∧ ∀ x : ℝ,
    Integrable (fun x' : ℝ ↦ wCond x x' * f x' t - wCond x' x * f x t) ∧
    HasDerivAt (fun s ↦ f x s) (k * (x - ∫ y : ℝ, y * f y t) * f x t +
      ∫ x' : ℝ, (wCond x x' * f x' t - wCond x' x * f x t)) t

theorem isMasterEquationSol_def (k : ℝ) (wCond : ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ) (T : Set ℝ) :
    isMasterEquationSol k wCond f T ↔
      ∀ t ∈ T, (∫ y : ℝ, f y t = 1) ∧ Integrable (fun y : ℝ ↦ y * f y t) ∧ ∀ x : ℝ,
        Integrable (fun x' : ℝ ↦ wCond x x' * f x' t - wCond x' x * f x t) ∧
        HasDerivAt (fun s ↦ f x s) (k * (x - ∫ y : ℝ, y * f y t) * f x t +
          ∫ x' : ℝ, (wCond x x' * f x' t - wCond x' x * f x t)) t := Iff.rfl

/-- Difference-kernel specialization `(1.3)` of the master equation `w⟨x|x'⟩ = w(x - x')`. -/
@[nolint defsWithUnderscore]
def isMasterEquationDiffKernel (k : ℝ) (w : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (T : Set ℝ) : Prop :=
  isMasterEquationSol k (fun x x' ↦ w (x - x')) f T

@[simp] theorem isMasterEquationDiffKernel_iff (k : ℝ) (w : ℝ → ℝ) (f : ℝ → ℝ → ℝ)
    (T : Set ℝ) : isMasterEquationDiffKernel k w f T ↔
      isMasterEquationSol k (fun x x' ↦ w (x - x')) f T := Iff.rfl

/-- Fubini cancellation of the transition integral in `(1.2)`. -/
theorem integral_transition_eq_zero {wCond : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hint : Integrable (fun p : ℝ × ℝ ↦ wCond p.1 p.2 * g p.2) (volume.prod volume)) :
    ∫ x : ℝ, ∫ x' : ℝ, (wCond x x' * g x' - wCond x' x * g x) = 0 := by
  have hc : (fun x : ℝ ↦ ∫ x' : ℝ, (wCond x x' * g x' - wCond x' x * g x)) =ᵐ[volume]
      fun x : ℝ ↦ (∫ x' : ℝ, wCond x x' * g x') - ∫ x' : ℝ, wCond x' x * g x :=
    hint.prod_right_ae.mp (hint.prod_left_ae.mono fun _ h1 h2 ↦ integral_sub h2 h1)
  rw [integral_congr_ae hc, integral_sub hint.integral_prod_left hint.integral_prod_right,
    integral_integral_swap hint, sub_self]

/-- Derivative of total mass `s ↦ ∫ x, f x s` under the RHS of `(1.2)`. -/
theorem hasDerivAt_integral_masterRHS {k : ℝ} {wCond : ℝ → ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    {t r : ℝ} (hr : 0 < r)
    (hderiv : ∀ s ∈ Metric.ball t r, ∀ x : ℝ, HasDerivAt (fun s' ↦ f x s')
      (k * (x - ∫ y : ℝ, y * f y s) * f x s +
        ∫ x' : ℝ, (wCond x x' * f x' s - wCond x' x * f x s)) s)
    (hf_int : ∀ s ∈ Metric.ball t r, Integrable (fun x : ℝ ↦ f x s))
    (hxf_int : Integrable (fun x : ℝ ↦ x * f x t))
    (hw_int : Integrable (fun p : ℝ × ℝ ↦ wCond p.1 p.2 * f p.2 t) (volume.prod volume))
    {B : ℝ → ℝ} (hB : Integrable B)
    (hbound : ∀ᵐ x ∂volume, ∀ s ∈ Metric.ball t r,
      ‖k * (x - ∫ y : ℝ, y * f y s) * f x s +
        ∫ x' : ℝ, (wCond x x' * f x' s - wCond x' x * f x s)‖ ≤ B x) :
    HasDerivAt (fun s ↦ ∫ x : ℝ, f x s)
      (k * (∫ y : ℝ, y * f y t) * (1 - ∫ x : ℝ, f x t)) t := by
  have h1 := hxf_int.const_mul k
  have h2 := (hf_int t (Metric.mem_ball_self hr)).const_mul (k * ∫ y : ℝ, y * f y t)
  have htr : Integrable (fun x ↦ ∫ x', (wCond x x' * f x' t - wCond x' x * f x t)) :=
    (hw_int.integral_prod_left.sub hw_int.integral_prod_right).congr
      (hw_int.prod_right_ae.mp (hw_int.prod_left_ae.mono fun _ ha hb ↦ (integral_sub hb ha).symm))
  have hsq : (fun x ↦ k * (x - ∫ y, y * f y t) * f x t) =
      fun x ↦ k * (x * f x t) - (k * ∫ y, y * f y t) * f x t := funext fun _ ↦ by ring
  have hsel := (h1.sub h2).congr (ae_of_all _ fun x ↦ (congrFun hsq x).symm)
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t hr)
    (Eventually.mono (Metric.ball_mem_nhds t hr) fun s hs ↦ (hf_int s hs).aestronglyMeasurable)
    (hf_int t (Metric.mem_ball_self hr)) (hsel.add htr).aestronglyMeasurable
    hbound hB (ae_of_all _ fun x s hs ↦ hderiv s hs x)).2
  rw [integral_add hsel htr, integral_transition_eq_zero hw_int, add_zero, hsq,
    integral_sub h1 h2, integral_const_mul, integral_const_mul] at hd
  exact hd.congr_deriv (by ring)

/-- Mass conservation: dominated solutions of `(1.2)` normalized at `t` satisfy
`d/dt ∫ f(x, t) dx = 0`. -/
theorem mass_conservation {k : ℝ} {wCond : ℝ → ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    {t r : ℝ} (hr : 0 < r)
    (hderiv : ∀ s ∈ Metric.ball t r, ∀ x : ℝ, HasDerivAt (fun s' ↦ f x s')
      (k * (x - ∫ y : ℝ, y * f y s) * f x s +
        ∫ x' : ℝ, (wCond x x' * f x' s - wCond x' x * f x s)) s)
    (hf1 : ∫ x : ℝ, f x t = 1)
    (hf_int : ∀ s ∈ Metric.ball t r, Integrable (fun x : ℝ ↦ f x s))
    (hxf_int : Integrable (fun x : ℝ ↦ x * f x t))
    (hw_int : Integrable (fun p : ℝ × ℝ ↦ wCond p.1 p.2 * f p.2 t) (volume.prod volume))
    {B : ℝ → ℝ} (hB : Integrable B)
    (hbound : ∀ᵐ x ∂volume, ∀ s ∈ Metric.ball t r,
      ‖k * (x - ∫ y : ℝ, y * f y s) * f x s +
        ∫ x' : ℝ, (wCond x x' * f x' s - wCond x' x * f x s)‖ ≤ B x) :
    HasDerivAt (fun s ↦ ∫ x : ℝ, f x s) 0 t := by
  have hd := hasDerivAt_integral_masterRHS hr hderiv hf_int hxf_int hw_int hB hbound
  rwa [hf1, sub_self, mul_zero] at hd

end MasterEquationDef

section FourierMasterEquation

/-- Fourier-transformed master equation `(2.4)` for `F(ω, t)`. -/
@[nolint defsWithUnderscore]
def masterFourierExact (k : ℝ) (w : ℝ → ℝ) (F : ℂ → ℝ → ℂ) (T : Set ℝ) : Prop :=
  (∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * w z)) ∧
    ∀ t ∈ T, ∀ ω : ℂ, DifferentiableAt ℂ (fun ω' ↦ F ω' t) ω ∧
      HasDerivAt (fun s ↦ F ω s)
        (k * (I * deriv (fun ω' ↦ F ω' t) ω -
            2 * π * I * F ω t * deriv (fun ω' ↦ F ω' t) 0) +
          2 * π * F ω t * (fourierRep w ω - fourierRep w 0)) t

theorem masterFourierExact_def (k : ℝ) (w : ℝ → ℝ) (F : ℂ → ℝ → ℂ) (T : Set ℝ) :
    masterFourierExact k w F T ↔
      (∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * w z)) ∧
        ∀ t ∈ T, ∀ ω : ℂ, DifferentiableAt ℂ (fun ω' ↦ F ω' t) ω ∧
          HasDerivAt (fun s ↦ F ω s)
            (k * (I * deriv (fun ω' ↦ F ω' t) ω -
                2 * π * I * F ω t * deriv (fun ω' ↦ F ω' t) 0) +
              2 * π * F ω t * (fourierRep w ω - fourierRep w 0)) t := Iff.rfl

/-- Derivation of `(2.4)` from `(1.2)-(1.3)` for densities with all exponential moments. -/
theorem masterFourierExact_of_masterEquation {k : ℝ} {w : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {T : Set ℝ}
    (hw_exp : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * w z))
    (hf_exp : ∀ t ∈ T, ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * f z t))
    (hf_sol : ∀ t ∈ T, ∀ x : ℝ, HasDerivAt (fun s ↦ f x s)
      (k * (x - ∫ y : ℝ, y * f y t) * f x t +
        ∫ x' : ℝ, (w (x - x') * f x' t - w (x' - x) * f x t)) t)
    (h_dom : ∀ t ∈ T, ∀ ω : ℂ, ∃ r > 0, Metric.ball t r ⊆ T ∧ ∃ B : ℝ → ℝ, Integrable B ∧
      ∀ᵐ (x : ℝ) ∂volume, ∀ s ∈ Metric.ball t r,
        ‖Complex.exp (-I * ω * x) * ((k * (x - ∫ y : ℝ, y * f y s) * f x s +
          ∫ x' : ℝ, (w (x - x') * f x' s - w (x' - x) * f x s) : ℝ) : ℂ)‖ ≤ B x) :
    masterFourierExact k w (fun ω t ↦ fourierRep (fun z ↦ f z t) ω) T := by
  rw [masterFourierExact_def]
  refine ⟨hw_exp, fun t ht ω ↦ ⟨differentiable_fourierRep_real (hf_exp t ht) ω, ?_⟩⟩
  obtain ⟨r, hr, hball, B, hB, hbound⟩ := h_dom t ht ω
  let e : ℝ → ℂ := fun x ↦ Complex.exp (-I * ω * x)
  have hF : Integrable (fun x : ℝ ↦ e x * (f x t : ℂ)) := by
    simpa [e] using integrable_pow_mul_cexp_mul (fun z ↦ f z t) (hf_exp t ht) 0 ω
  have hwc : Integrable (fun u : ℝ ↦ e u * (w u : ℂ)) := by
    simpa [e] using integrable_pow_mul_cexp_mul w hw_exp 0 ω
  have h1p : (fun p : ℝ × ℝ ↦ (e (p.1 - p.2) * (w (p.1 - p.2) : ℂ)) * (e p.2 * (f p.2 t : ℂ))) =
      fun p : ℝ × ℝ ↦ e p.1 * ((w (p.1 - p.2) * f p.2 t : ℝ) : ℂ) := funext fun p ↦ by
    dsimp only [e]; rw [mul_mul_mul_comm, ← Complex.exp_add]; push_cast; ring_nf
  have h1m : Integrable (fun p : ℝ × ℝ ↦ e p.1 * ((w (p.1 - p.2) * f p.2 t : ℝ) : ℂ))
      (volume.prod volume) :=
    h1p ▸ integrable_comp_sub_mul hwc hF (· * ·) norm_mul_le continuous_mul
  have h2m : Integrable (fun p : ℝ × ℝ ↦ e p.1 * ((w (p.2 - p.1) * f p.1 t : ℝ) : ℂ))
      (volume.prod volume) :=
    (integrable_comp_sub_mul ((by simpa using hw_exp 0 : Integrable w).ofReal :
      Integrable fun u ↦ (w u : ℂ)) hF (· * ·) norm_mul_le continuous_mul).swap.congr
      (ae_of_all _ fun p ↦ by dsimp only [Function.comp_def, Prod.swap]; push_cast; ring)
  have hteq : (fun x : ℝ ↦ e x * ((∫ x', (w (x - x') * f x' t - w (x' - x) * f x t) : ℝ) : ℂ))
      =ᵐ[volume] fun x : ℝ ↦ (∫ x', e x * ((w (x - x') * f x' t : ℝ) : ℂ)) -
        ∫ x', e x * ((w (x' - x) * f x t : ℝ) : ℂ) := by
    filter_upwards [h1m.prod_right_ae, h2m.prod_right_ae] with x h1 h2
    rw [← integral_ofReal_c, ← integral_const_mul, ← integral_sub h1 h2]
    congr 1; ext; push_cast; ring
  have hti := (h1m.integral_prod_left.sub h2m.integral_prod_left).congr hteq.symm
  have hs1 : Integrable (fun x : ℝ ↦ (k : ℂ) * ((x : ℂ) * e x * (f x t : ℂ))) :=
    ((integrable_pow_mul_cexp_mul (fun z ↦ f z t) (hf_exp t ht) 1 ω).congr
      (ae_of_all _ fun x ↦ by simp only [e, pow_one])).const_mul (k : ℂ)
  have hs2 := hF.const_mul ((k * ∫ y : ℝ, y * f y t : ℝ) : ℂ)
  have hsq : (fun x : ℝ ↦ e x * ((k * (x - ∫ y : ℝ, y * f y t) * f x t : ℝ) : ℂ)) =
      fun x : ℝ ↦ (k : ℂ) * ((x : ℂ) * e x * (f x t : ℂ)) -
        ((k * ∫ y, y * f y t : ℝ) : ℂ) * (e x * (f x t : ℂ)) := funext fun _ ↦ by push_cast; ring
  have hsi := (hs1.sub hs2).congr (ae_of_all _ fun x ↦ (congrFun hsq x).symm)
  have hd := ((hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t hr)
    (Eventually.mono (Metric.ball_mem_nhds t hr) fun s hs ↦
      ((integrable_pow_mul_cexp_mul (fun z ↦ f z s) (hf_exp s (hball hs)) 0 ω).congr
        (ae_of_all _ fun x ↦ by simp [e])).aestronglyMeasurable) hF
    ((hsi.add hti).congr (ae_of_all _ fun _ ↦ by
      simp only [Pi.add_apply]; push_cast; ring)).aestronglyMeasurable
    hbound hB (ae_of_all _ fun (x : ℝ) s hs ↦
      (hf_sol s (hball hs) x).ofReal_comp.const_mul (e x))).2).const_mul (2 * π : ℂ)⁻¹
  rw [show (fun s ↦ (2 * π : ℂ)⁻¹ * ∫ x : ℝ, e x * (f x s : ℂ)) =
    fun s ↦ fourierRep (fun z ↦ f z s) ω from funext fun s ↦ by rw [fourierRep_def]] at hd
  have hid : I * deriv (fun ω' ↦ fourierRep (fun z ↦ f z t) ω') ω =
      (2 * π : ℂ)⁻¹ * ∫ z : ℝ, (z : ℂ) * e z * (f z t : ℂ) := by
    rw [(hasDerivAt_fourierRep _ (hf_exp t ht) ω).deriv,
      show ∫ z : ℝ, (-I * z) * e z * (f z t : ℂ) = (-I) * ∫ z : ℝ, (z : ℂ) * e z * (f z t : ℂ) by
        rw [← integral_const_mul]; congr with z; ring]
    calc _ = -(I * I) * (2 * π : ℂ)⁻¹ * ∫ z : ℝ, (z : ℂ) * e z * (f z t : ℂ) := by ring
      _ = _ := by rw [Complex.I_mul_I]; ring
  have hsv : (2 * π : ℂ)⁻¹ * ∫ x, e x * ((k * (x - ∫ y, y * f y t) * f x t : ℝ) : ℂ) =
      (k : ℂ) * (I * deriv (fun ω' ↦ fourierRep (fun z ↦ f z t) ω') ω - 2 * π * I *
        fourierRep (fun z ↦ f z t) ω * deriv (fun ω' ↦ fourierRep (fun z ↦ f z t) ω') 0) := by
    rw [hsq, integral_sub hs1 hs2, integral_const_mul, integral_const_mul]; push_cast
    rw [hid, ← two_pi_I_mul_deriv_fourierRep_zero _ (hf_exp t ht), fourierRep_def]; ring
  have h1v : ∫ x, ∫ x', e x * ((w (x - x') * f x' t : ℝ) : ℂ) =
      (2 * π : ℂ) * fourierRep w ω * ((2 * π : ℂ) * fourierRep (fun z ↦ f z t) ω) := by
    rw [← integral_prod _ h1m, ← h1p,
      measurePreserving_sub_snd.integral_comp shearSubHomeomorph.measurableEmbedding
        (fun q : ℝ × ℝ ↦ (e q.1 * (w q.1 : ℂ)) * (e q.2 * (f q.2 t : ℂ))),
      integral_prod_mul (μ := volume) (ν := volume) (fun u ↦ e u * (w u : ℂ))
        (fun v ↦ e v * (f v t : ℂ)), fourierRep_def w ω, fourierRep_def (fun z ↦ f z t) ω]
    dsimp only [e]; field_simp [two_pi_ne_zero_c]
  have h2v : ∫ x, ∫ x', e x * ((w (x' - x) * f x t : ℝ) : ℂ) =
      (2 * π : ℂ) * fourierRep w 0 * ((2 * π : ℂ) * fourierRep (fun z ↦ f z t) ω) := by
    simp_rw [show ∀ x x', e x * ((w (x' - x) * f x t : ℝ) : ℂ) =
        (e x * (f x t : ℂ)) * (w (x' - x) : ℂ) from fun _ _ ↦ by push_cast; ring,
      integral_const_mul, integral_sub_right_eq_self (fun u : ℝ ↦ (w u : ℂ)),
      integral_ofReal_c, fourierRep_zero w, integral_mul_const, fourierRep_def (fun z ↦ f z t) ω]
    dsimp only [e]; field_simp [two_pi_ne_zero_c]
  refine hd.congr_deriv ?_
  rw [show (fun x : ℝ ↦ Complex.exp (-I * ω * x) * ((k * (x - ∫ y, y * f y t) * f x t +
        ∫ x', (w (x - x') * f x' t - w (x' - x) * f x t) : ℝ) : ℂ)) =
      fun x ↦ e x * ((k * (x - ∫ y, y * f y t) * f x t : ℝ) : ℂ) +
        e x * ((∫ x', (w (x - x') * f x' t - w (x' - x) * f x t) : ℝ) : ℂ) from
      funext fun _ ↦ by dsimp only [e]; push_cast; ring,
    integral_add hsi hti, mul_add, hsv, integral_congr_ae hteq,
    integral_sub h1m.integral_prod_left h2m.integral_prod_left, h1v, h2v]
  field_simp [two_pi_ne_zero_c]

end FourierMasterEquation

section IntegratingFactorAndReduction

/-- Removable-singularity kernel `(exp(-i ω z) - 1) / z`, extended by `-i ω` at `0`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def remSingExp (ω : ℂ) (z : ℝ) : ℂ :=
  if z = 0 then -I * ω else (Complex.exp (-I * ω * z) - 1) / z

theorem remSingExp_def (ω : ℂ) (z : ℝ) :
    remSingExp ω z = if z = 0 then -I * ω else (Complex.exp (-I * ω * z) - 1) / z := rfl

@[simp] theorem remSingExp_zero_left (z : ℝ) : remSingExp 0 z = 0 := by
  rw [remSingExp_def]; split_ifs <;> simp

@[simp] theorem remSingExp_zero_right (ω : ℂ) : remSingExp ω 0 = -I * ω := by
  rw [remSingExp_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

/-- Integral representation `remSingExp ω z = ∫ s in 0..1, (-I * ω) * exp(-I * s * ω * z)`. -/
theorem remSingExp_eq_intervalIntegral (ω : ℂ) (z : ℝ) :
    remSingExp ω z = ∫ s in (0 : ℝ)..1, (-I * ω) * Complex.exp (-I * (s : ℂ) * ω * z) := by
  rw [remSingExp_def]; by_cases hz : z = 0
  · subst hz; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hz]
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt
        (fun s' : ℝ ↦ Complex.exp (-I * (s' : ℂ) * ω * z) / z)
        ((-I * ω) * Complex.exp (-I * (s : ℂ) * ω * z)) s := fun s _ ↦ by
      convert (by simpa [mul_assoc] using hasDerivAt_ofReal_mul_const (-I) (ω * z) s :
        HasDerivAt (fun s' : ℝ ↦ -I * (s' : ℂ) * ω * z) (-I * ω * z) s).cexp.div_const (z : ℂ)
        using 1; field_simp [Complex.ofReal_ne_zero.mpr hz]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]; simp [sub_div]

/-- Uniform exponential bound on `remSingExp ω z`. -/
theorem norm_remSingExp_le (ω : ℂ) (z : ℝ) :
    ‖remSingExp ω z‖ ≤ ‖ω‖ * (1 + Real.exp (ω.im * z)) := by
  rw [remSingExp_eq_intervalIntegral]
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
    ((intervalIntegral.integral_mono_on zero_le_one
      (Continuous.intervalIntegrable (by fun_prop) 0 1).norm
      (intervalIntegrable_const (c := ‖ω‖ * (1 + Real.exp (ω.im * z)))) fun s hs ↦ ?_).trans
      (by simp))
  rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_exp,
    show (-I * (s : ℂ) * ω * (z : ℂ)).re = s * (ω.im * z) by simp [Complex.mul_re]; ring]
  have hex : Real.exp (s * (ω.im * z)) ≤ 1 + Real.exp (ω.im * z) := by
    simpa [zero_mul, one_mul, Real.exp_zero, add_comm] using
      exp_mul_le_exp_add_exp (a := (0 : ℝ)) (b := s) (c := 1) (z := ω.im * z) hs.1 hs.2
  exact mul_le_mul_of_nonneg_left hex (norm_nonneg _)

/-- Integrability of `z ↦ w z * remSingExp ω z` under all exponential moments of `w`. -/
theorem integrable_mul_remSingExp {w : ℝ → ℝ}
    (hw : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * w z)) (ω : ℂ) :
    Integrable (fun z : ℝ ↦ (w z : ℂ) * remSingExp ω z) := by
  have hr : Measurable (fun z : ℝ ↦ remSingExp ω z) := by
    simp_rw [remSingExp_def]
    exact Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop)
  refine ((integrable_abs_mul_exp_add_exp hw 0 ω.im).const_mul ‖ω‖).mono'
    ((Complex.continuous_ofReal.comp_aestronglyMeasurable
      (by simpa using (hw 0).aestronglyMeasurable)).mul hr.aestronglyMeasurable)
    (ae_of_all _ fun z ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (norm_remSingExp_le ω z) (abs_nonneg _)).trans_eq
    (by simp [Real.exp_zero]; ring)

/-- Pointwise complex derivative of `ω ↦ remSingExp ω z` for every `z : ℝ`. -/
theorem hasDerivAt_remSingExp (ω : ℂ) (z : ℝ) :
    HasDerivAt (fun ω' ↦ remSingExp ω' z) (-I * Complex.exp (-I * ω * z)) ω := by
  simp_rw [remSingExp_def]; by_cases hz : z = 0
  · subst hz; simpa using (hasDerivAt_id ω).const_mul (-I)
  · simp_rw [ite_eq_right_iff.mpr fun h ↦ absurd h hz]
    convert ((by simpa [mul_assoc] using ((hasDerivAt_id ω).const_mul (-I)).mul_const (z : ℂ) :
      HasDerivAt (fun ω' : ℂ ↦ -I * ω' * z) (-I * z) ω).cexp.sub_const 1).div_const (z : ℂ)
      using 1; field_simp [Complex.ofReal_ne_zero.mpr hz]

/-- Integrating factor `(2.5)` / `(2.10)` associated with the transition kernel `w`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def integratingFactorW (k : ℝ) (w : ℝ → ℝ) (ω : ℂ) : ℂ :=
  (∫ z : ℝ, (w z : ℂ) * remSingExp ω z) / k - ((∫ z : ℝ, w z : ℝ) : ℂ) * ω / (I * k)

theorem integratingFactorW_def (k : ℝ) (w : ℝ → ℝ) (ω : ℂ) :
    integratingFactorW k w ω =
      (∫ z : ℝ, (w z : ℂ) * remSingExp ω z) / k - ((∫ z : ℝ, w z : ℝ) : ℂ) * ω / (I * k) := rfl

@[simp] theorem integratingFactorW_zero (k : ℝ) (w : ℝ → ℝ) : integratingFactorW k w 0 = 0 := by
  rw [integratingFactorW_def]; simp

/-- Complex derivative of `integratingFactorW k w` equals `(2π / (i k)) * (W(ω) - W(0))`. -/
theorem hasDerivAt_integratingFactorW {k : ℝ} {w : ℝ → ℝ}
    (hw : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * w z)) (ω : ℂ) :
    HasDerivAt (integratingFactorW k w)
      ((2 * π / (I * k)) * (fourierRep w ω - fourierRep w 0)) ω := by
  have hb : ∀ᵐ (z : ℝ) ∂volume, ∀ ω' ∈ Metric.ball ω 1,
      ‖(w z : ℂ) * (-I * Complex.exp (-I * ω' * z))‖ ≤
        |w z| * (Real.exp ((ω.im + 1) * z) + Real.exp ((ω.im - 1) * z)) :=
    ae_of_all _ fun z ω' hω' ↦ by
      have him : |ω'.im - ω.im| ≤ 1 := by
        simpa [Complex.sub_im] using
          (Complex.abs_im_le_norm (ω' - ω)).trans (mem_ball_iff_norm.mp hω').le
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, Complex.norm_exp,
        show (-I * ω' * (z : ℂ)).re = ω'.im * z by simp [Complex.mul_re]]
      exact mul_le_mul_of_nonneg_left (exp_mul_ball_le him z) (abs_nonneg _)
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds ω one_pos)
    (Eventually.of_forall fun ω' ↦ (integrable_mul_remSingExp hw ω').aestronglyMeasurable)
    (integrable_mul_remSingExp hw ω) ((Complex.continuous_ofReal.comp_aestronglyMeasurable
      (by simpa using (hw 0).aestronglyMeasurable)).mul
      ((Complex.continuous_exp.comp (by fun_prop)).const_mul (-I)).aestronglyMeasurable)
    hb (integrable_abs_mul_exp_add_exp hw (ω.im + 1) (ω.im - 1))
    (ae_of_all _ fun z ω' _ ↦ (hasDerivAt_remSingExp ω' z).const_mul (w z : ℂ))).2
  rw [funext (integratingFactorW_def k w)]
  convert (hd.div_const (k : ℂ)).sub (by simpa using
    ((hasDerivAt_id ω).const_mul ((∫ z : ℝ, w z : ℝ) : ℂ)).div_const (I * k)) using 1
  have hv : ∫ z : ℝ, (w z : ℂ) * (-I * Complex.exp (-I * ω * z)) =
      (-I) * ((2 * π : ℂ) * fourierRep w ω) := by
    rw [fourierRep_def w ω, ← mul_assoc (2 * π : ℂ), mul_inv_cancel₀ two_pi_ne_zero_c, one_mul,
      ← integral_const_mul]; congr with z; ring
  rw [hv, fourierRep_zero w]; by_cases hk : (k : ℂ) = 0
  · simp [hk]
  · field_simp [hk, mul_ne_zero Complex.I_ne_zero hk, two_pi_ne_zero_c]; rw [Complex.I_sq]; ring

/-- Equation `(2.10)`: contour integral of `W(ξ) - W(0)` equals `integratingFactorW`. -/
theorem integratingFactorW_eq_intervalIntegral {w : ℝ → ℝ}
    (hw : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * w z)) (k : ℝ) (y : ℂ) :
    (2 * π / (I * k)) *
        ∫ s in (0 : ℝ)..1, y * (fourierRep w ((s : ℂ) * y) - fourierRep w 0) =
      integratingFactorW k w y := by
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s' : ℝ ↦ integratingFactorW k w ((s' : ℂ) * y))
        ((2 * π / (I * k)) * (y * (fourierRep w ((s : ℂ) * y) - fourierRep w 0))) s := by
    intro s _
    have h1 : HasDerivAt (fun s' : ℝ ↦ (s' : ℂ) * y) y s := by
      simpa using (hasDerivAt_id s).ofReal_comp.mul_const y
    refine ((hasDerivAt_integratingFactorW (k := k) hw ((s : ℂ) * y)).scomp s h1).congr_deriv ?_
    simp only [smul_eq_mul]; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable
    (continuous_const.mul (continuous_const.mul
      (((differentiable_fourierRep_real hw).continuous.comp
        (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const))) 0 1)
  rw [intervalIntegral.integral_const_mul] at hftc
  simpa only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, integratingFactorW_zero,
    sub_zero] using hftc

/-- Reduced first-order PDE `(2.6)` for `u(ω, t)`. -/
@[nolint defsWithUnderscore]
def reducedFourierPDE (k : ℝ) (u : ℂ → ℝ → ℂ) (T : Set ℝ) : Prop :=
  ∀ t ∈ T, ∀ ω : ℂ, DifferentiableAt ℂ (fun ω' ↦ u ω' t) ω ∧
    HasDerivAt (fun s ↦ u ω s)
      (k * I * deriv (fun ω' ↦ u ω' t) ω - 2 * π * I * k * u ω t * deriv (fun ω' ↦ u ω' t) 0) t

theorem reducedFourierPDE_def (k : ℝ) (u : ℂ → ℝ → ℂ) (T : Set ℝ) :
    reducedFourierPDE k u T ↔
      ∀ t ∈ T, ∀ ω : ℂ, DifferentiableAt ℂ (fun ω' ↦ u ω' t) ω ∧
        HasDerivAt (fun s ↦ u ω s)
          (k * I * deriv (fun ω' ↦ u ω' t) ω -
            2 * π * I * k * u ω t * deriv (fun ω' ↦ u ω' t) 0) t := Iff.rfl

/-- Integrating-factor substitution `(2.5)` reduces `(2.4)` to `(2.6)`. -/
theorem masterFourierExact_iff_reducedFourierPDE {k : ℝ} (hk : k ≠ 0) {w : ℝ → ℝ}
    (hw : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * w z))
    {u : ℂ → ℝ → ℂ} {T : Set ℝ} :
    masterFourierExact k w
        (fun ω t ↦ u ω t * Complex.exp (-integratingFactorW k w ω)) T ↔
      reducedFourierPDE k u T := by
  let E : ℂ → ℂ := fun ω ↦ Complex.exp (-integratingFactorW k w ω)
  have hEd : ∀ ω, HasDerivAt E
      (E ω * (-(2 * π / (I * k)) * (fourierRep w ω - fourierRep w 0))) ω := fun ω ↦
    ((hasDerivAt_integratingFactorW (k := k) hw ω).neg.cexp).congr_deriv
      (by simp only [Pi.neg_apply, E]; ring)
  have hkc : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  have hpd : ∀ {u₀ : ℂ → ℂ} {ω : ℂ}, DifferentiableAt ℂ u₀ ω →
      deriv (fun ω' ↦ u₀ ω' * E ω') ω = deriv u₀ ω * E ω +
        u₀ ω * (E ω * (-(2 * π / (I * k)) * (fourierRep w ω - fourierRep w 0))) :=
    fun h ↦ (h.hasDerivAt.mul (hEd _)).deriv
  have hpd0 : ∀ {u₀ : ℂ → ℂ}, DifferentiableAt ℂ u₀ 0 →
      deriv (fun ω' ↦ u₀ ω' * E ω') 0 = deriv u₀ 0 :=
    fun h ↦ ((h.hasDerivAt.mul (hEd 0)).congr_deriv (by simp [E])).deriv
  rw [masterFourierExact_def, reducedFourierPDE_def]
  refine ⟨fun ⟨_, hF⟩ t ht ω ↦ ?_, fun hu ↦ ⟨hw, fun t ht ω ↦ ?_⟩⟩
  · have hE_ne : E ω ≠ 0 := Complex.exp_ne_zero _
    have hu_diff : ∀ ω₀, DifferentiableAt ℂ (fun ω' ↦ u ω' t * E ω') ω₀ →
        DifferentiableAt ℂ (fun ω' ↦ u ω' t) ω₀ := fun ω₀ h ↦ by
      rw [show (fun ω' ↦ u ω' t) = (fun ω' ↦ u ω' t * E ω') * E⁻¹ from funext fun ω' ↦ by
        simp only [Pi.mul_apply, Pi.inv_apply]
        rw [mul_assoc, mul_inv_cancel₀ (Complex.exp_ne_zero (-integratingFactorW k w ω')),
          mul_one]]
      exact h.mul ((hEd ω₀).differentiableAt.inv (Complex.exp_ne_zero _))
    have huω := hu_diff ω (hF t ht ω).1
    have hu0 := hu_diff 0 (hF t ht 0).1
    refine ⟨huω, ?_⟩
    rw [show (fun s ↦ u ω s) = fun s ↦ (u ω s * E ω) * (E ω)⁻¹ from
      funext fun s ↦ by field_simp [hE_ne]]
    convert (hF t ht ω).2.mul_const (E ω)⁻¹ using 1
    rw [hpd huω, hpd0 hu0]; field_simp [hE_ne, hkc, Complex.I_ne_zero]; ring
  · refine ⟨(hu t ht ω).1.mul (hEd ω).differentiableAt, ?_⟩
    convert (hu t ht ω).2.mul_const (E ω) using 1
    rw [hpd (hu t ht ω).1, hpd0 (hu t ht 0).1]; dsimp only [E]
    field_simp [hkc, Complex.I_ne_zero]; ring

/-- General solution `(2.7)` of the reduced PDE `(2.6)` generated by `ρ : ℂ → ℂ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def uSol (ρ : ℂ → ℂ) (k : ℝ) (ω : ℂ) (t : ℝ) : ℂ :=
  ρ (ω + I * k * t) / (1 + 2 * π * (ρ (I * k * t) - ρ 0))

theorem uSol_def (ρ : ℂ → ℂ) (k : ℝ) (ω : ℂ) (t : ℝ) :
    uSol ρ k ω t = ρ (ω + I * k * t) / (1 + 2 * π * (ρ (I * k * t) - ρ 0)) := rfl

@[simp] theorem uSol_zero (ρ : ℂ → ℂ) (k : ℝ) (ω : ℂ) : uSol ρ k ω 0 = ρ ω := by simp [uSol_def]

/-- Theorem `(2.7)`: `uSol ρ k` solves `(2.6)` wherever `ρ` is differentiable and its denominator
is nonzero. -/
theorem reducedFourierPDE_uSol {ρ : ℂ → ℂ} {k : ℝ} {T : Set ℝ}
    (hρ : Differentiable ℂ ρ) (hden : ∀ t ∈ T, 1 + 2 * π * (ρ (I * k * t) - ρ 0) ≠ 0) :
    reducedFourierPDE k (uSol ρ k) T := by
  rw [reducedFourierPDE_def]; intro t ht ω
  let D : ℝ → ℂ := fun s ↦ 1 + 2 * π * (ρ (I * k * s) - ρ 0); have hDt : D t ≠ 0 := hden t ht
  have hωd : ∀ ω₀, HasDerivAt (fun ω' ↦ uSol ρ k ω' t) (deriv ρ (ω₀ + I * k * t) / D t) ω₀ :=
    fun ω₀ ↦ by simp_rw [uSol_def]; simpa using ((hρ (ω₀ + I * k * t)).hasDerivAt.comp ω₀
      ((hasDerivAt_id ω₀).add_const (I * k * t))).div_const (D t)
  refine ⟨(hωd ω).differentiableAt, ?_⟩
  rw [(hωd ω).deriv, (hωd 0).deriv, zero_add]
  have hs_ik : HasDerivAt (fun s : ℝ ↦ I * k * (s : ℂ)) (I * k) t := by
    simpa [mul_assoc] using (hasDerivAt_id t).ofReal_comp.const_mul (I * (k : ℂ))
  have htn : HasDerivAt (fun s : ℝ ↦ ρ (ω + I * k * (s : ℂ)))
      (I * k * deriv ρ (ω + I * k * t)) t :=
    ((hρ (ω + I * k * t)).hasDerivAt.scomp t (hs_ik.const_add ω)).congr_deriv (smul_eq_mul _ _)
  have htd : HasDerivAt D (2 * π * (I * k * deriv ρ (I * k * t))) t := by
    have hr0 := ((hρ (I * k * t)).hasDerivAt.scomp t hs_ik).congr_deriv (smul_eq_mul _ _)
    simpa [D, mul_assoc] using ((hr0.sub_const (ρ 0)).const_mul (2 * π : ℂ)).const_add 1
  simp_rw [uSol_def]; refine (htn.div htd hDt).congr_deriv ?_; dsimp only [D]; field_simp [hDt]

end IntegratingFactorAndReduction

section ExactFourierSolution

/-- Auxiliary function `ρ(y)` from `(2.9)` / `(2.11)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def masterRho (k : ℝ) (w f₀ : ℝ → ℝ) (y : ℂ) : ℂ :=
  fourierRep f₀ y * Complex.exp (integratingFactorW k w y)

theorem masterRho_def (k : ℝ) (w f₀ : ℝ → ℝ) (y : ℂ) :
    masterRho k w f₀ y = fourierRep f₀ y * Complex.exp (integratingFactorW k w y) := rfl

/-- Normalization `(2.11)` at `0`: `ρ(0) = (2π)⁻¹` when `∫ f₀ = 1`. -/
@[simp] theorem masterRho_zero {k : ℝ} {w f₀ : ℝ → ℝ} (hf1 : ∫ z : ℝ, f₀ z = 1) :
    masterRho k w f₀ 0 = (2 * π : ℂ)⁻¹ := by
  simp [masterRho_def, fourierRep_zero, hf1]

/-- Nonvanishing of `masterRho k w f₀ (I * k * t)` when `∫ exp(k t z) f₀(z) dz ≠ 0`. -/
theorem masterRho_I_mul_ne_zero {k : ℝ} {w f₀ : ℝ → ℝ} {t : ℝ}
    (hZ : ∫ z : ℝ, Real.exp (k * t * z) * f₀ z ≠ 0) :
    masterRho k w f₀ (I * k * t) ≠ 0 := by
  rw [masterRho_def]; exact mul_ne_zero (fourierRep_I_mul_ne_zero hZ) (Complex.exp_ne_zero _)

/-- Complex derivative of `masterRho k w f₀` at `y : ℂ`. -/
theorem hasDerivAt_masterRho {k : ℝ} {w f₀ : ℝ → ℝ}
    (hw : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * w z))
    (hf : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * f₀ z)) (y : ℂ) :
    HasDerivAt (masterRho k w f₀)
      ((deriv (fourierRep f₀) y +
          fourierRep f₀ y * ((2 * π / (I * k)) * (fourierRep w y - fourierRep w 0))) *
        Complex.exp (integratingFactorW k w y)) y := by
  have h1 := hasDerivAt_fourierRep f₀ hf y; rw [funext (masterRho_def k w f₀)]
  convert (h1.congr_deriv h1.deriv.symm).mul (hasDerivAt_integratingFactorW (k := k) hw y).cexp
    using 1; ring

/-- Entire complex differentiability of `masterRho k w f₀`. -/
theorem differentiable_masterRho {k : ℝ} {w f₀ : ℝ → ℝ}
    (hw : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * w z))
    (hf : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * f₀ z)) :
    Differentiable ℂ (masterRho k w f₀) := fun y ↦ (hasDerivAt_masterRho hw hf y).differentiableAt

/-- Second complex derivative of `masterRho k w f₀` at `y : ℂ`. -/
theorem hasDerivAt_deriv_masterRho {k : ℝ} {w f₀ : ℝ → ℝ}
    (hw : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * w z))
    (hf : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * f₀ z)) (y : ℂ) :
    HasDerivAt (deriv (masterRho k w f₀))
      ((iteratedDeriv 2 (fourierRep f₀) y +
          2 * deriv (fourierRep f₀) y *
            ((2 * π / (I * k)) * (fourierRep w y - fourierRep w 0)) +
          fourierRep f₀ y * ((2 * π / (I * k)) * deriv (fourierRep w) y +
            ((2 * π / (I * k)) * (fourierRep w y - fourierRep w 0)) ^ 2)) *
        Complex.exp (integratingFactorW k w y)) y := by
  let Φ' : ℂ → ℂ := fun z ↦ (2 * π / (I * k)) * (fourierRep w z - fourierRep w 0)
  rw [show deriv (masterRho k w f₀) = fun z ↦ (deriv (fourierRep f₀) z +
      fourierRep f₀ z * Φ' z) * Complex.exp (integratingFactorW k w z) from
    funext fun z ↦ (hasDerivAt_masterRho hw hf z).deriv]
  have hf1 : HasDerivAt (deriv (fourierRep f₀)) (iteratedDeriv 2 (fourierRep f₀) y) y := by
    have h := hasDerivAt_deriv_fourierRep f₀ hf y
    rwa [iteratedDeriv_succ, iteratedDeriv_one, h.deriv]
  have hf0 := hasDerivAt_fourierRep f₀ hf y; have hwd := hasDerivAt_fourierRep w hw y
  have hΦ' : HasDerivAt Φ' ((2 * π / (I * k)) * deriv (fourierRep w) y) y := by
    simpa [Φ', hwd.deriv] using (hwd.sub_const (fourierRep w 0)).const_mul (2 * π / (I * k))
  convert (hf1.add ((hf0.congr_deriv hf0.deriv.symm).mul hΦ')).mul
    (hasDerivAt_integratingFactorW (k := k) hw y).cexp using 1
  dsimp only [Φ']; simp only [Pi.add_apply, Pi.mul_apply]; ring

/-- Exact Fourier-space solution `(2.12)` of the master equation. -/
@[expose, nolint defsWithUnderscore]
noncomputable def masterFourierSol (k : ℝ) (w f₀ : ℝ → ℝ) (ω : ℂ) (t : ℝ) : ℂ :=
  (masterRho k w f₀ (ω + I * k * t) / (2 * π * masterRho k w f₀ (I * k * t))) *
    Complex.exp (-integratingFactorW k w ω)

theorem masterFourierSol_def (k : ℝ) (w f₀ : ℝ → ℝ) (ω : ℂ) (t : ℝ) :
    masterFourierSol k w f₀ ω t =
      (masterRho k w f₀ (ω + I * k * t) / (2 * π * masterRho k w f₀ (I * k * t))) *
        Complex.exp (-integratingFactorW k w ω) := rfl

/-- Relationship between `masterFourierSol` and the reduced solution `uSol (masterRho k w f₀)`. -/
theorem masterFourierSol_eq_uSol_mul {k : ℝ} {w f₀ : ℝ → ℝ}
    (hf1 : ∫ z : ℝ, f₀ z = 1) (ω : ℂ) (t : ℝ) :
    masterFourierSol k w f₀ ω t =
      uSol (masterRho k w f₀) k ω t * Complex.exp (-integratingFactorW k w ω) := by
  rw [masterFourierSol_def, uSol_def, masterRho_zero hf1,
    show 1 + 2 * π * (masterRho k w f₀ (I * k * t) - (2 * π : ℂ)⁻¹) =
      2 * π * masterRho k w f₀ (I * k * t) by field_simp [two_pi_ne_zero_c]; ring]

@[simp] theorem masterFourierSol_zero_time {k : ℝ} {w f₀ : ℝ → ℝ}
    (hf1 : ∫ z : ℝ, f₀ z = 1) (ω : ℂ) :
    masterFourierSol k w f₀ ω 0 = fourierRep f₀ ω := by
  rw [masterFourierSol_eq_uSol_mul hf1, uSol_zero, masterRho_def, mul_assoc,
    ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]

@[simp] theorem masterFourierSol_zero_freq {k : ℝ} {w f₀ : ℝ → ℝ} {t : ℝ}
    (hZ : ∫ z : ℝ, Real.exp (k * t * z) * f₀ z ≠ 0) :
    masterFourierSol k w f₀ 0 t = (2 * π : ℂ)⁻¹ := by
  have hne := masterRho_I_mul_ne_zero (k := k) (w := w) hZ
  rw [masterFourierSol_def]; simp; field_simp [two_pi_ne_zero_c, hne]

private theorem remSingExp_diff_identity (ω : ℂ) (k t z : ℝ) :
    remSingExp (ω + I * k * t) z - remSingExp (I * k * t) z - remSingExp ω z =
      (((Real.exp (k * t * z) - 1) / z : ℝ) : ℂ) * (Complex.exp (-I * ω * z) - 1) := by
  by_cases hz : z = 0
  · subst hz; simp; ring
  · simp only [remSingExp_def, ite_eq_right_iff.mpr fun h ↦ absurd h hz]
    have hkt : Complex.exp (-I * (I * k * t) * z) = (Real.exp (k * t * z) : ℂ) := by
      simpa [mul_assoc] using cexp_neg_I_mul_I (k * t) z
    rw [show Complex.exp (-I * (ω + I * k * t) * z) = Complex.exp (-I * ω * z) *
      (Real.exp (k * t * z) : ℂ) by rw [← hkt, ← Complex.exp_add]; congr 1; ring, hkt]
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr hz]; ring

/-- Compound-Poisson exponent difference `Ψ(ω, t) = W_int(ω + ikt) - W_int(ikt) - W_int(ω)`. -/
@[nolint defsWithUnderscore]
noncomputable def factorPsi (k : ℝ) (w : ℝ → ℝ) (t : ℝ) (ω : ℂ) : ℂ :=
  integratingFactorW k w (ω + I * k * t) - integratingFactorW k w (I * k * t) -
    integratingFactorW k w ω

/-- Unfolding lemma for `factorPsi`. -/
theorem factorPsi_def (k : ℝ) (w : ℝ → ℝ) (t : ℝ) (ω : ℂ) :
    factorPsi k w t ω = integratingFactorW k w (ω + I * k * t) -
      integratingFactorW k w (I * k * t) - integratingFactorW k w ω := by
  unfold factorPsi; rfl

/-- Integral formula for `factorPsi` isolating the compound-Poisson Lévy–Khintchine exponent. -/
theorem factorPsi_eq_integral {k : ℝ} {w : ℝ → ℝ}
    (hw : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * w z)) (t : ℝ) (ω : ℂ) :
    factorPsi k w t ω = (k : ℂ)⁻¹ * ∫ z : ℝ, (w z : ℂ) *
      (((Real.exp (k * t * z) - 1) / z : ℝ) : ℂ) * (Complex.exp (-I * ω * z) - 1) := by
  have hi1 := integrable_mul_remSingExp hw (ω + I * k * t)
  have hi2 := integrable_mul_remSingExp hw (I * k * t)
  have hi3 := integrable_mul_remSingExp hw ω
  have hi12 : Integrable (fun z : ℝ ↦ (w z : ℂ) * remSingExp (ω + I * k * t) z -
      (w z : ℂ) * remSingExp (I * k * t) z) := hi1.sub hi2
  rw [factorPsi_def, integratingFactorW_def, integratingFactorW_def, integratingFactorW_def,
    show ∀ a b c d e f : ℂ, (a / k - d) - (b / k - e) - (c / k - f) =
      (a - b - c) / k - (d - e - f) from fun _ _ _ _ _ _ ↦ by ring,
    show ((∫ z, w z : ℝ) : ℂ) * (ω + I * k * t) / (I * k) -
      ((∫ z, w z : ℝ) : ℂ) * (I * k * t) / (I * k) -
      ((∫ z, w z : ℝ) : ℂ) * ω / (I * k) = 0 by ring,
    sub_zero, div_eq_inv_mul, ← integral_sub hi1 hi2, ← integral_sub hi12 hi3]
  congr 2; ext z; rw [← mul_sub, ← mul_sub, remSingExp_diff_identity]; ring

/-- Esscher-tilted × compound-Poisson factorization of `masterFourierSol`. -/
theorem masterFourierSol_eq_factorization {k : ℝ} {w f₀ : ℝ → ℝ}
    (hw : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * w z))
    {t : ℝ} (hZ : ∫ z : ℝ, Real.exp (k * t * z) * f₀ z ≠ 0) (ω : ℂ) :
    masterFourierSol k w f₀ ω t = (2 * π : ℂ)⁻¹ *
      ((∫ z : ℝ, Complex.exp (-I * ω * z) * (Real.exp (k * t * z) : ℂ) * (f₀ z : ℂ)) /
        ((∫ z : ℝ, Real.exp (k * t * z) * f₀ z : ℝ) : ℂ)) *
      Complex.exp ((k : ℂ)⁻¹ * ∫ z : ℝ, (w z : ℂ) *
        (((Real.exp (k * t * z) - 1) / z : ℝ) : ℂ) * (Complex.exp (-I * ω * z) - 1)) := by
  have hnum : (2 * π : ℂ) * fourierRep f₀ (ω + I * k * t) =
      ∫ z : ℝ, Complex.exp (-I * ω * z) * (Real.exp (k * t * z) : ℂ) * (f₀ z : ℂ) := by
    rw [fourierRep_def, ← mul_assoc, mul_inv_cancel₀ two_pi_ne_zero_c, one_mul]; congr with z
    rw [show Complex.exp (-I * (ω + I * k * t) * z) = Complex.exp (-I * ω * z) *
      (Real.exp (k * t * z) : ℂ) by
        rw [← cexp_neg_I_mul_I (k * t) z, ← Complex.exp_add]; congr 1; push_cast; ring, mul_assoc]
  have hden := two_pi_mul_fourierRep_I_mul f₀ (k * t); rw [I_mul_ofReal_mul] at hden
  have hf0 := fourierRep_I_mul_ne_zero hZ
  rw [masterFourierSol_def, masterRho_def, masterRho_def, ← factorPsi_eq_integral hw t ω,
    factorPsi_def, show (fourierRep f₀ (ω + I * k * t) *
        Complex.exp (integratingFactorW k w (ω + I * k * t))) /
      (2 * π * (fourierRep f₀ (I * k * t) * Complex.exp (integratingFactorW k w (I * k * t)))) *
      Complex.exp (-integratingFactorW k w ω) =
    (fourierRep f₀ (ω + I * k * t) / (2 * π * fourierRep f₀ (I * k * t))) *
      Complex.exp (integratingFactorW k w (ω + I * k * t) -
        integratingFactorW k w (I * k * t) - integratingFactorW k w ω) by
    rw [Complex.exp_sub, Complex.exp_sub, Complex.exp_neg]
    field_simp [two_pi_ne_zero_c, hf0, Complex.exp_ne_zero _], ← hnum, ← hden]
  field_simp [two_pi_ne_zero_c, hf0]

/-- Entire complex differentiability of `ω ↦ masterFourierSol k w f₀ ω t`. -/
theorem differentiable_masterFourierSol {k : ℝ} {w f₀ : ℝ → ℝ}
    (hw : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * w z))
    (hf : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * f₀ z)) (t : ℝ) :
    Differentiable ℂ (fun ω ↦ masterFourierSol k w f₀ ω t) := fun ω ↦ by
  simp_rw [masterFourierSol_def]
  exact (((differentiable_masterRho (k := k) hw hf).comp
    (differentiable_id.add_const _)).div_const _ ω).mul
    ((hasDerivAt_integratingFactorW (k := k) hw ω).neg.cexp.differentiableAt)

/-- `masterFourierSol` solves `(2.4)` on `T`. -/
theorem masterFourierExact_masterFourierSol {k : ℝ} (hk : k ≠ 0) {w f₀ : ℝ → ℝ}
    (hw : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * w z))
    (hf : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * f₀ z))
    (hf1 : ∫ z : ℝ, f₀ z = 1) {T : Set ℝ}
    (hZ : ∀ t ∈ T, ∫ z : ℝ, Real.exp (k * t * z) * f₀ z ≠ 0) :
    masterFourierExact k w (masterFourierSol k w f₀) T := by
  rw [show masterFourierSol k w f₀ =
    fun ω t ↦ uSol (masterRho k w f₀) k ω t * Complex.exp (-integratingFactorW k w ω) from
      funext fun ω ↦ funext fun t ↦ masterFourierSol_eq_uSol_mul hf1 ω t]
  have hρ := differentiable_masterRho (k := k) hw hf
  have hden : ∀ t ∈ T, 1 + 2 * π * (masterRho k w f₀ (I * k * t) - masterRho k w f₀ 0) ≠ 0 :=
    fun t ht ↦ by
      rw [masterRho_zero hf1, show 1 + 2 * π * (masterRho k w f₀ (I * k * t) - (2 * π : ℂ)⁻¹) =
        2 * π * masterRho k w f₀ (I * k * t) by field_simp [two_pi_ne_zero_c]; ring]
      exact mul_ne_zero two_pi_ne_zero_c (masterRho_I_mul_ne_zero (hZ t ht))
  rw [masterFourierExact_iff_reducedFourierPDE hk hw]; exact reducedFourierPDE_uSol hρ hden

end ExactFourierSolution

end Papers.arxiv_2501_01795
