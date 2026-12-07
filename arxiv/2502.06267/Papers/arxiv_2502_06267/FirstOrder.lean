module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nir Gavish, Guy Katriel, "Optimal
   regulation in a periodic environment: insights from a simple model", arXiv:2502.06267 (v2),
   https://arxiv.org/abs/2502.06267v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_06267.ODEFoundation
public import Papers.arxiv_2502_06267.Existence

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# First-Order Optimality Conditions and Maximum Principle

This module formalizes the first-order optimality conditions and Stieltjes maximum-principle
characterization of the optimal cumulative effort profile for Gavish and Katriel, *"Optimal
regulation in a periodic environment: insights from a simple model"* (`arXiv:2502.06267v2`,
Section 4.1) under standard Lean axioms.

## Main declarations

- `firstOrderH`, `firstOrderPsi`: the first-order switching function $h[\alpha](t)$ and its
  negative primitive $\psi[\alpha](t) = -\int_0^t h[\alpha](s)\,ds$.
- `firstOrderPsi_eq`: explicit bilinear integral formula for $\psi[\alpha](t)$.
- `firstOrderH_periodic`, `firstOrderPsi_period`, `integral_firstOrderH_period`,
  `firstOrderPsi_periodic`, `firstOrderPsi_ac`, `firstOrderPsi_continuous`,
  `firstOrderPsi_integral_from_eq`: periodicity, zero-mean property, and absolute continuity.
- `deriv_costFunctional_effortPath_zero_eq`, `isOptimal_iff_integral_firstOrderH_le`:
  explicit directional derivative of $\Phi$ and integral variational inequality.
- `firstOrderPsiMax`, `integral_firstOrderH_mul_eq_stieltjes`,
  `sSup_integral_stieltjes_firstOrderPsi_eq`, `isOptimal_iff_activeSupport_subset_argmax`:
  Stieltjes integration by parts and support maximum-principle characterization.

## Source correspondence

- `PeriodicControl_preprint.tex`, §4.1 (`\label{eq:dp0}`–`\label{eq:vm}`):
  `firstOrderH`, `firstOrderPsi`, `firstOrderPsi_eq`, `firstOrderH_periodic`,
  `firstOrderPsi_period`, `firstOrderPsi_periodic`, `deriv_costFunctional_effortPath_zero_eq`,
  `isOptimal_iff_integral_firstOrderH_le`, `firstOrderPsiMax`,
  `integral_firstOrderH_mul_eq_stieltjes`, `isOptimal_iff_activeSupport_subset_argmax`.
-/

public section

noncomputable section

open MeasureTheory Set Filter Function intervalIntegral
open scoped Topology ENNReal Interval

namespace Papers.arxiv_2502_06267

/-! ### First-order switching function $h[\alpha]$ and primitive $\psi[\alpha]$ -/

/-- The first-order switching function $h[\alpha](t)$ governing directional variations of the
weighted periodic cost functional. -/
def firstOrderH (T δ ηBar : ℝ) (c w α : ℝ → ℝ) (t : ℝ) : ℝ :=
  w t * Real.exp (-(α t) - δ * t) / (1 - Real.exp (-(ηBar + δ) * T)) *
      forwardStateInt T δ ηBar c α t -
    c t * Real.exp (α t + δ * t) / (1 - Real.exp (-(ηBar + δ) * T)) *
      backwardAdjointInt T δ ηBar w α t

lemma firstOrderH_def (T δ ηBar : ℝ) (c w α : ℝ → ℝ) (t : ℝ) :
    firstOrderH T δ ηBar c w α t =
      w t * Real.exp (-(α t) - δ * t) / (1 - Real.exp (-(ηBar + δ) * T)) *
          forwardStateInt T δ ηBar c α t -
        c t * Real.exp (α t + δ * t) / (1 - Real.exp (-(ηBar + δ) * T)) *
          backwardAdjointInt T δ ηBar w α t := by rfl

/-- Expression for $h[\alpha](t)$ in terms of the periodic state operator $\mathcal{S}[\alpha](t)$
and the backward adjoint integral factor. -/
lemma firstOrderH_eq_stateOp (T δ ηBar : ℝ) (c w α : ℝ → ℝ) (t : ℝ) :
    firstOrderH T δ ηBar c w α t =
      w t * stateOp T δ ηBar c α t -
        c t * Real.exp (α t + δ * t) / (1 - Real.exp (-(ηBar + δ) * T)) *
          backwardAdjointInt T δ ηBar w α t := by
  rw [firstOrderH_def, stateOp_eq_forwardStateInt]; ring

/-- Green's kernel integral representation of $h[\alpha](t)$ for $t \in [0, T]$. -/
lemma firstOrderH_eq_kernel_integral {T δ ηBar : ℝ} (hT : 0 < T) (hδ : 0 < δ) (hη : 0 < ηBar)
    {c w α : ℝ → ℝ}
    (hce : IntervalIntegrable (fun r ↦ c r * Real.exp (α r + δ * r)) volume 0 T)
    (hwe : IntervalIntegrable (fun r ↦ w r * Real.exp (-(α r) - δ * r)) volume 0 T)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    firstOrderH T δ ηBar c w α t =
      w t * Real.exp (-(α t) - δ * t) *
          (∫ r in (0 : ℝ)..T, periodicKernel T δ ηBar t r * (c r * Real.exp (α r + δ * r))) -
        c t * Real.exp (α t + δ * t) *
          (∫ r in (0 : ℝ)..T,
            periodicKernel T δ ηBar r t * (w r * Real.exp (-(α r) - δ * r))) := by
  let D : ℝ := 1 - Real.exp (-(ηBar + δ) * T)
  have hden : D ≠ 0 := sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (by nlinarith)).ne'
  rw [firstOrderH_def, forwardStateInt_eq_kernel_integral hT hδ hη hce ht,
    backwardAdjointInt_eq_kernel_integral hT hδ hη hwe ht]
  change w t * Real.exp (-(α t) - δ * t) / D * (D * _) -
      c t * Real.exp (α t + δ * t) / D * (D * _) = _
  field_simp [hden]

/-- Interval integrability of $h[\alpha]$ on every compact interval under `IsExistenceData`. -/
lemma firstOrderH_intervalIntegrable {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (α : PeriodicStieltjes T) (a b : ℝ) :
    IntervalIntegrable (firstOrderH T δ ηBar c w α) volume a b := by
  have hce := fun u v ↦
    intervalIntegrable_mul_exp_of_monotone δ (h.c_intervalIntegrable u v) α.mono
  have hwe := fun u v ↦
    intervalIntegrable_mul_exp_neg_of_monotone δ (h.w_intervalIntegrable u v) α.mono
  have h1 := ((hwe a b).mul_continuousOn (forwardStateInt_continuous (T := T) (ηBar := ηBar)
    hce).continuousOn).div_const (1 - Real.exp (-(ηBar + δ) * T))
  have h2 := ((hce a b).mul_continuousOn (backwardAdjointInt_continuous (T := T) (ηBar := ηBar)
    hwe).continuousOn).div_const (1 - Real.exp (-(ηBar + δ) * T))
  exact (h1.sub h2).congr fun t _ ↦ by rw [firstOrderH_def]; ring

/-- The negative primitive $\psi[\alpha](t) = -\int_0^t h[\alpha](s)\,ds$ of the first-order
switching function. -/
def firstOrderPsi (T δ ηBar : ℝ) (c w α : ℝ → ℝ) (t : ℝ) : ℝ :=
  -∫ s in (0 : ℝ)..t, firstOrderH T δ ηBar c w α s

lemma firstOrderPsi_def (T δ ηBar : ℝ) (c w α : ℝ → ℝ) (t : ℝ) :
    firstOrderPsi T δ ηBar c w α t = -∫ s in (0 : ℝ)..t, firstOrderH T δ ηBar c w α s := by rfl

@[simp] lemma firstOrderPsi_zero (T δ ηBar : ℝ) (c w α : ℝ → ℝ) :
    firstOrderPsi T δ ηBar c w α 0 = 0 := by
  rw [firstOrderPsi_def, intervalIntegral.integral_same, neg_zero]

private lemma locallyIntegrable_of_all_intervalIntegrable {f : ℝ → ℝ}
    (hf : ∀ a b, IntervalIntegrable f volume a b) : LocallyIntegrable f volume := fun x ↦
  ⟨Ioc (x - 1) (x + 1), mem_nhds_iff.mpr ⟨Ioo (x - 1) (x + 1), Ioo_subset_Ioc_self,
    isOpen_Ioo, ⟨by linarith, by linarith⟩⟩, (hf (x - 1) (x + 1)).1⟩

private lemma ac_primitive_of_all_intervalIntegrable {f : ℝ → ℝ}
    (hf : ∀ u v, IntervalIntegrable f volume u v) (a b : ℝ) :
    AbsolutelyContinuousOnInterval (fun t ↦ ∫ s in (0 : ℝ)..t, f s) a b := by
  let m := min 0 (min a b); let M := max 0 (max a b)
  have hsub : uIcc a b ⊆ uIcc m M := uIcc_subset_uIcc_iff_le.mpr
    ⟨le_trans (min_le_left _ _) (min_le_right _ _),
     le_trans (le_max_right _ _) (le_max_right _ _)⟩
  have h0 : (0 : ℝ) ∈ uIcc m M := by
    rw [uIcc_of_le (le_trans (min_le_left _ _) (le_max_left _ _))]
    exact ⟨min_le_left _ _, le_max_left _ _⟩
  exact ((hf m M).absolutelyContinuousOnInterval_intervalIntegral' h0).mono hsub

private lemma exp_neg_div_one_sub_eq_inv (x : ℝ) :
    Real.exp (-x) / (1 - Real.exp (-x)) = (Real.exp x - 1)⁻¹ := by
  by_cases hx : x = 0
  · subst hx; simp
  · have h1 : Real.exp x - 1 ≠ 0 :=
      sub_ne_zero.mpr fun he ↦ hx (Real.exp_injective (he.trans Real.exp_zero.symm))
    have h2 : 1 - Real.exp (-x) ≠ 0 := sub_ne_zero.mpr fun he ↦
      hx (neg_eq_zero.mp (Real.exp_injective (he.symm.trans Real.exp_zero.symm)))
    have hexp : Real.exp x ≠ 0 := Real.exp_ne_zero x
    rw [Real.exp_neg]; field_simp

/-- Explicit product-of-integrals formula for $\psi[\alpha](t)$. -/
theorem firstOrderPsi_eq {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (α : PeriodicStieltjes T) (t : ℝ) :
    firstOrderPsi T δ ηBar c w α t =
      (1 - Real.exp (-(ηBar + δ) * T))⁻¹ *
          (∫ r in (0 : ℝ)..t, c r * Real.exp (α r + δ * r)) *
          (∫ r in t..T, w r * Real.exp (-(α r) - δ * r)) -
        (Real.exp ((ηBar + δ) * T) - 1)⁻¹ *
          (∫ r in (0 : ℝ)..t, w r * Real.exp (-(α r) - δ * r)) *
          (∫ r in t..T, c r * Real.exp (α r + δ * r)) := by
  let fc : ℝ → ℝ := fun r ↦ c r * Real.exp (α r + δ * r)
  let fw : ℝ → ℝ := fun r ↦ w r * Real.exp (-(α r) - δ * r)
  have hce := fun u v ↦
    intervalIntegrable_mul_exp_of_monotone δ (h.c_intervalIntegrable u v) α.mono
  have hwe := fun u v ↦
    intervalIntegrable_mul_exp_neg_of_monotone δ (h.w_intervalIntegrable u v) α.mono
  let C₁ : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, fc r
  let C₂ : ℝ → ℝ := fun s ↦ ∫ r in s..T, fc r
  let W₁ : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, fw r
  let W₂ : ℝ → ℝ := fun s ↦ ∫ r in s..T, fw r
  have hC₂_eq : ∀ s, C₂ s = C₁ T - C₁ s := fun s ↦
    (intervalIntegral.integral_interval_sub_left (hce 0 T) (hce 0 s)).symm
  have hW₂_eq : ∀ s, W₂ s = W₁ T - W₁ s := fun s ↦
    (intervalIntegral.integral_interval_sub_left (hwe 0 T) (hwe 0 s)).symm
  let A : ℝ := (1 - Real.exp (-(ηBar + δ) * T))⁻¹; let B : ℝ := (Real.exp ((ηBar + δ) * T) - 1)⁻¹
  have hB_eq : B = Real.exp (-(ηBar + δ) * T) * A := by
    dsimp only [A, B]
    rw [← div_eq_mul_inv, show -(ηBar + δ) * T = -((ηBar + δ) * T) by ring,
      exp_neg_div_one_sub_eq_inv]
  let F : ℝ → ℝ := fun s ↦ A * C₁ s * W₂ s - B * W₁ s * C₂ s
  have hC₁_ac := ac_primitive_of_all_intervalIntegrable hce 0 t
  have hW₁_ac := ac_primitive_of_all_intervalIntegrable hwe 0 t
  have hC₂_ac : AbsolutelyContinuousOnInterval C₂ 0 t :=
    (contDiff_const.contDiffOn.absolutelyContinuousOnInterval.sub hC₁_ac).congr
      fun s _ ↦ (hC₂_eq s).symm
  have hW₂_ac : AbsolutelyContinuousOnInterval W₂ 0 t :=
    (contDiff_const.contDiffOn.absolutelyContinuousOnInterval.sub hW₁_ac).congr
      fun s _ ↦ (hW₂_eq s).symm
  have hF_ac : AbsolutelyContinuousOnInterval F 0 t :=
    ((hC₁_ac.const_smul A).fun_mul hW₂_ac).sub ((hW₁_ac.const_smul B).fun_mul hC₂_ac)
  have hF_deriv : ∀ᵐ s, s ∈ uIoc 0 t → HasDerivAt F (-firstOrderH T δ ηBar c w α s) s := by
    filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral
        (locallyIntegrable_of_all_intervalIntegrable hce),
      LocallyIntegrable.ae_hasDerivAt_integral
        (locallyIntegrable_of_all_intervalIntegrable hwe)] with s hcs hws _
    have hdC₁ : HasDerivAt C₁ (fc s) s := hcs 0
    have hdW₁ : HasDerivAt W₁ (fw s) s := hws 0
    have hdC₂ : HasDerivAt C₂ (-fc s) s := by
      rw [show C₂ = fun u ↦ C₁ T - C₁ u from funext hC₂_eq]
      exact ((hasDerivAt_const s (C₁ T)).fun_sub hdC₁).congr_deriv (zero_sub _)
    have hdW₂ : HasDerivAt W₂ (-fw s) s := by
      rw [show W₂ = fun u ↦ W₁ T - W₁ u from funext hW₂_eq]
      exact ((hasDerivAt_const s (W₁ T)).fun_sub hdW₁).congr_deriv (zero_sub _)
    refine (((hdC₁.const_mul A).fun_mul hdW₂).fun_sub
      ((hdW₁.const_mul B).fun_mul hdC₂)).congr_deriv ?_
    rw [firstOrderH_def, forwardStateInt_def, backwardAdjointInt_def, hB_eq]
    dsimp only [A, C₁, C₂, W₁, W₂, fc, fw]; ring
  have hFTC := hF_ac.integral_eq_sub_of_ae_hasDerivAt hF_deriv
  have hF0 : F 0 = 0 := by simp [F, C₁, W₁]
  rw [firstOrderPsi_def, ← intervalIntegral.integral_neg, hFTC, hF0, sub_zero]

/-! ### Periodicity, zero mean, and regularity of $h[\alpha]$ and $\psi[\alpha]$ -/

/-- Periodicity of $h[\alpha]$ under periodic data $c, w$ and quasi-periodic $\alpha$. -/
lemma firstOrderH_periodic_of_periodic {T δ ηBar : ℝ} {c w α : ℝ → ℝ}
    (hc_per : Periodic c T) (hw_per : Periodic w T)
    (hα_per : ∀ t, α (t + T) = α t + T * ηBar)
    (hce_int : ∀ a b, IntervalIntegrable (fun r ↦ c r * Real.exp (α r + δ * r)) volume a b)
    (hwe_int : ∀ a b, IntervalIntegrable (fun r ↦ w r * Real.exp (-(α r) - δ * r)) volume a b) :
    Periodic (firstOrderH T δ ηBar c w α) T := fun t ↦ by
  rw [firstOrderH_eq_stateOp, firstOrderH_eq_stateOp, hw_per t,
    stateOp_periodic hc_per hα_per hce_int t, hc_per t, hα_per t,
    backwardAdjointInt_add_period hw_per hα_per hwe_int t]
  congr 1
  rw [show α t + T * ηBar + δ * (t + T) = (α t + δ * t) + (ηBar + δ) * T by ring, Real.exp_add]
  have hexp : Real.exp ((ηBar + δ) * T) * Real.exp (-(ηBar + δ) * T) = 1 := by
    rw [← Real.exp_add, show (ηBar + δ) * T + -(ηBar + δ) * T = 0 by ring, Real.exp_zero]
  calc c t * (Real.exp (α t + δ * t) * Real.exp ((ηBar + δ) * T)) /
        (1 - Real.exp (-(ηBar + δ) * T)) *
        (Real.exp (-(ηBar + δ) * T) * backwardAdjointInt T δ ηBar w α t)
      = c t * Real.exp (α t + δ * t) / (1 - Real.exp (-(ηBar + δ) * T)) *
          ((Real.exp ((ηBar + δ) * T) * Real.exp (-(ηBar + δ) * T)) *
            backwardAdjointInt T δ ηBar w α t) := by ring
    _ = _ := by rw [hexp, one_mul]

/-- Periodicity of $h[\alpha]$ under `IsExistenceData` for
$\alpha \in \mathcal{M}(T, \bar\eta)$. -/
theorem firstOrderH_periodic {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (α : PeriodicStieltjes T) (hα : α T = T * ηBar) :
    Periodic (firstOrderH T δ ηBar c w α) T :=
  firstOrderH_periodic_of_periodic h.c_periodic h.w_periodic (fun t ↦ by rw [α.add_period, hα])
    (fun a b ↦ intervalIntegrable_mul_exp_of_monotone δ (h.c_intervalIntegrable a b) α.mono)
    (fun a b ↦ intervalIntegrable_mul_exp_neg_of_monotone δ (h.w_intervalIntegrable a b) α.mono)

/-- Vanishing of $\psi[\alpha](T)$ at one full period. -/
theorem firstOrderPsi_period {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (α : PeriodicStieltjes T) :
    firstOrderPsi T δ ηBar c w α T = 0 := by rw [firstOrderPsi_eq h α T]; simp

/-- Zero-mean property $\int_0^T h[\alpha](t)\,dt = 0$ over one period. -/
theorem integral_firstOrderH_period {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (α : PeriodicStieltjes T) :
    ∫ t in (0 : ℝ)..T, firstOrderH T δ ηBar c w α t = 0 := by
  have hp := firstOrderPsi_period (δ := δ) (ηBar := ηBar) h α
  rwa [firstOrderPsi_def, neg_eq_zero] at hp

/-- Periodicity of $\psi[\alpha]$ under `IsExistenceData` for
$\alpha \in \mathcal{M}(T, \bar\eta)$. -/
theorem firstOrderPsi_periodic {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (α : PeriodicStieltjes T) (hα : α T = T * ηBar) :
    Periodic (firstOrderPsi T δ ηBar c w α) T := fun t ↦ by
  have hint := firstOrderH_intervalIntegrable (δ := δ) (ηBar := ηBar) h α
  rw [firstOrderPsi_def, firstOrderPsi_def,
    ← intervalIntegral.integral_add_adjacent_intervals (hint 0 t) (hint t (t + T)),
    (firstOrderH_periodic (δ := δ) h α hα).intervalIntegral_add_eq t 0, zero_add,
    integral_firstOrderH_period h α, add_zero]

/-- Absolute continuity of $\psi[\alpha]$ on every compact interval. -/
theorem firstOrderPsi_ac {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (α : PeriodicStieltjes T) (a b : ℝ) :
    AbsolutelyContinuousOnInterval (firstOrderPsi T δ ηBar c w α) a b :=
  (ac_primitive_of_all_intervalIntegrable
    (firstOrderH_intervalIntegrable (δ := δ) (ηBar := ηBar) h α) a b).neg.congr
    fun t _ ↦ (firstOrderPsi_def T δ ηBar c w α t).symm

/-- Continuity of $\psi[\alpha]$ on $\mathbb{R}$. -/
theorem firstOrderPsi_continuous {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (α : PeriodicStieltjes T) :
    Continuous (firstOrderPsi T δ ηBar c w α) := by
  rw [show firstOrderPsi T δ ηBar c w α =
      fun t ↦ -∫ s in (0 : ℝ)..t, firstOrderH T δ ηBar c w α s from
    funext (firstOrderPsi_def T δ ηBar c w α)]
  exact (intervalIntegral.continuous_primitive (firstOrderH_intervalIntegrable h α) 0).neg

/-- Almost-everywhere derivative $\psi[\alpha]'(t) = -h[\alpha](t)$ on $\mathbb{R}$. -/
theorem firstOrderPsi_hasDerivAt_ae {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (α : PeriodicStieltjes T) :
    ∀ᵐ t, HasDerivAt (firstOrderPsi T δ ηBar c w α) (-firstOrderH T δ ηBar c w α t) t := by
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral
    (locallyIntegrable_of_all_intervalIntegrable
      (firstOrderH_intervalIntegrable (δ := δ) (ηBar := ηBar) h α))] with t ht
  rw [show firstOrderPsi T δ ηBar c w α =
      fun s ↦ -∫ u in (0 : ℝ)..s, firstOrderH T δ ηBar c w α u from
    funext (firstOrderPsi_def T δ ηBar c w α)]
  exact (ht 0).fun_neg

/-- Tail-integral representation $\int_t^T h[\alpha](s)\,ds = \psi[\alpha](t)$. -/
theorem firstOrderPsi_integral_from_eq {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (α : PeriodicStieltjes T) (t : ℝ) :
    ∫ s in t..T, firstOrderH T δ ηBar c w α s = firstOrderPsi T δ ηBar c w α t := by
  have hint := firstOrderH_intervalIntegrable (δ := δ) (ηBar := ηBar) h α
  have hsum := intervalIntegral.integral_add_adjacent_intervals (hint 0 t) (hint t T)
  rw [integral_firstOrderH_period h α] at hsum; rw [firstOrderPsi_def]; linarith

/-! ### First-order optimality condition via directional derivatives -/

private lemma mul_bdd_uIcc_local {f g : ℝ → ℝ} {a b B : ℝ}
    (hf : IntervalIntegrable f volume a b)
    (hg : AEStronglyMeasurable g (volume.restrict (Ι a b)))
    (hbd : ∀ r ∈ Icc (min a b) (max a b), |g r| ≤ B) :
    IntervalIntegrable (fun r ↦ f r * g r) volume a b := by
  rw [intervalIntegrable_iff] at hf ⊢
  exact hf.mul_bdd hg (ae_restrict_of_forall_mem measurableSet_uIoc fun r hr ↦ by
    rw [Real.norm_eq_abs]; exact hbd r (uIoc_subset_uIcc hr))

private lemma intervalIntegrable_mul_stieltjes {T : ℝ} {f : ℝ → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) (β : PeriodicStieltjes T) :
    IntervalIntegrable (fun t ↦ f t * β t) volume a b :=
  mul_bdd_uIcc_local hf β.mono.measurable.aestronglyMeasurable
    (B := max |β (min a b)| |β (max a b)|)
    fun _ hr ↦ abs_le_max_abs_abs (β.mono hr.1) (β.mono hr.2)

/-- Explicit formula for the directional derivative of $\Phi$ at $\varepsilon = 0$ along
`effortPath α β` via Fubini's theorem. -/
theorem deriv_costFunctional_effortPath_zero_eq {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (hδ : 0 < δ) (hη : 0 < ηBar) (α β : PeriodicStieltjes T) :
    ∫ t in (0 : ℝ)..T, w t * stateOpPathDeriv T δ ηBar c α β 0 t =
      ∫ t in (0 : ℝ)..T, firstOrderH T δ ηBar c w α t * (α t - β t) := by
  have hT := h.period_pos; have hpos : 0 < (ηBar + δ) * T := mul_pos (add_pos hη hδ) hT
  have hden : 1 - Real.exp (-(ηBar + δ) * T) ≠ 0 :=
    sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (by nlinarith)).ne'
  let v : ℝ → ℝ := fun x ↦ β x - α x
  let fc : ℝ → ℝ := fun r ↦ c r * Real.exp (α r + δ * r)
  let fw : ℝ → ℝ := fun t ↦ w t * Real.exp (-(α t) - δ * t)
  have hfc := intervalIntegrable_mul_exp_of_monotone δ (h.c_intervalIntegrable 0 T) α.mono
  have hfw := intervalIntegrable_mul_exp_neg_of_monotone δ (h.w_intervalIntegrable 0 T) α.mono
  have hv_m : Measurable v := β.mono.measurable.sub α.mono.measurable
  have hv_bd : ∀ x ∈ Icc (min (0 : ℝ) T) (max (0 : ℝ) T), |v x| ≤ |β T| + |α T| := fun x hx ↦ by
    rw [min_eq_left hT.le, max_eq_right hT.le] at hx
    have hβx : |β x| ≤ |β T| := by
      rw [abs_of_nonneg (β.nonneg_of_nonneg hx.1), abs_of_nonneg (β.nonneg_of_nonneg hT.le)]
      exact β.mono hx.2
    have hαx : |α x| ≤ |α T| := by
      rw [abs_of_nonneg (α.nonneg_of_nonneg hx.1), abs_of_nonneg (α.nonneg_of_nonneg hT.le)]
      exact α.mono hx.2
    exact (abs_sub _ _).trans (add_le_add hβx hαx)
  have hfcv := mul_bdd_uIcc_local hfc hv_m.aestronglyMeasurable hv_bd
  have hfwv := mul_bdd_uIcc_local hfw hv_m.aestronglyMeasurable hv_bd
  have hK_meas : Measurable (uncurry (periodicKernel T δ ηBar)) := by
    rw [show uncurry (periodicKernel T δ ηBar) = fun p : ℝ × ℝ ↦
        if p.2 < p.1 then (1 - Real.exp (-(ηBar + δ) * T))⁻¹
        else (Real.exp ((ηBar + δ) * T) - 1)⁻¹ from funext fun ⟨t, r⟩ ↦
      periodicKernel_def T δ ηBar t r]
    exact Measurable.ite (isOpen_lt continuous_snd continuous_fst).measurableSet
      measurable_const measurable_const
  let F₁ : ℝ → ℝ → ℝ := fun t r ↦ (fw t * (fc r * v r)) * periodicKernel T δ ηBar t r
  let F₂ : ℝ → ℝ → ℝ := fun t r ↦ (fw t * v t) * (periodicKernel T δ ηBar t r * fc r)
  have hF₁_prod_m : Integrable F₁.uncurry
      ((volume.restrict (uIoc 0 T)).prod (volume.restrict (uIoc 0 T))) :=
    ((intervalIntegrable_iff.mp hfw).mul_prod (intervalIntegrable_iff.mp hfcv)).mul_bdd
      hK_meas.aestronglyMeasurable (ae_of_all _ fun p ↦ by
        rw [Real.norm_of_nonneg (periodicKernel_nonneg hpos p.1 p.2)]
        exact periodicKernel_le_upper hpos p.1 p.2)
  have hF₁_prod : IntegrableOn F₁.uncurry (uIoc 0 T ×ˢ uIoc 0 T) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]; exact hF₁_prod_m
  have hK_t : ∀ t, Measurable (periodicKernel T δ ηBar t) := fun t ↦
    hK_meas.comp (measurable_const.prodMk measurable_id)
  have hK_bd : ∀ t r, |periodicKernel T δ ηBar t r| ≤ (1 - Real.exp (-(ηBar + δ) * T))⁻¹ :=
    fun t r ↦ by
      rw [abs_of_nonneg (periodicKernel_nonneg hpos t r)]; exact periodicKernel_le_upper hpos t r
  have hF₁_r : ∀ t, IntervalIntegrable (F₁ t) volume 0 T := fun t ↦
    ((mul_bdd_uIcc_local hfcv (hK_t t).aestronglyMeasurable (fun r _ ↦ hK_bd t r)).const_mul
      (fw t)).congr fun r _ ↦ by dsimp only [F₁]; ring
  have hF₂_r : ∀ t, IntervalIntegrable (F₂ t) volume 0 T := fun t ↦
    ((mul_bdd_uIcc_local hfc (hK_t t).aestronglyMeasurable (fun r _ ↦ hK_bd t r)).const_mul
      (fw t * v t)).congr fun r _ ↦ by dsimp only [F₂]; ring
  have hpt : ∀ t ∈ Icc 0 T, w t * stateOpPathDeriv T δ ηBar c α β 0 t =
      (∫ r in (0 : ℝ)..T, F₁ t r) - ∫ r in (0 : ℝ)..T, F₂ t r := fun t ht ↦ by
    rw [stateOpPathDeriv_eq_kernel_integral h hδ hη α β 0 ht,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub (hF₁_r t) (hF₂_r t)]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    simp only [effortPath_zero, F₁, F₂, fw, fc, v]
    rw [show α r - α t + δ * (r - t) = (-(α t) - δ * t) + (α r + δ * r) by ring, Real.exp_add]
    ring
  have hint_F₂_t : ∀ t ∈ Icc 0 T, ∫ r in (0 : ℝ)..T, F₂ t r =
      (w t * Real.exp (-(α t) - δ * t) / (1 - Real.exp (-(ηBar + δ) * T)) *
        forwardStateInt T δ ηBar c α t) * v t := fun t ht ↦ by
    have hkf' : ∫ r in (0 : ℝ)..T, periodicKernel T δ ηBar t r * fc r =
        forwardStateInt T δ ηBar c α t / (1 - Real.exp (-(ηBar + δ) * T)) := by
      rw [eq_div_iff hden, mul_comm]
      exact (forwardStateInt_eq_kernel_integral hT hδ hη hfc ht).symm
    dsimp only [F₂, fw]; rw [intervalIntegral.integral_const_mul, hkf']; ring
  have hint_F₁_swap : ∀ r ∈ Icc 0 T, ∫ t in (0 : ℝ)..T, F₁ t r =
      (c r * Real.exp (α r + δ * r) / (1 - Real.exp (-(ηBar + δ) * T)) *
        backwardAdjointInt T δ ηBar w α r) * v r := fun r hr ↦ by
    have hkb' : ∫ t in (0 : ℝ)..T, periodicKernel T δ ηBar t r * fw t =
        backwardAdjointInt T δ ηBar w α r / (1 - Real.exp (-(ηBar + δ) * T)) := by
      rw [eq_div_iff hden, mul_comm]
      exact (backwardAdjointInt_eq_kernel_integral hT hδ hη hfw hr).symm
    have hcongr : ∫ t in (0 : ℝ)..T, F₁ t r =
        (fc r * v r) * ∫ t in (0 : ℝ)..T, periodicKernel T δ ηBar t r * fw t := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun t _ ↦ by dsimp only [F₁]; ring
    rw [hcongr, hkb']; dsimp only [fc]; ring
  have hfwd_c := (forwardStateInt_continuous (T := T) (δ := δ) (ηBar := ηBar)
    (fun a b ↦ intervalIntegrable_mul_exp_of_monotone δ (h.c_intervalIntegrable a b)
      α.mono)).div_const (1 - Real.exp (-(ηBar + δ) * T))
  have hbwd_c := (backwardAdjointInt_continuous (T := T) (δ := δ) (ηBar := ηBar)
    (fun a b ↦ intervalIntegrable_mul_exp_neg_of_monotone δ (h.w_intervalIntegrable a b)
      α.mono)).div_const (1 - Real.exp (-(ηBar + δ) * T))
  have hI₂_int : IntervalIntegrable (fun t ↦ ∫ r in (0 : ℝ)..T, F₂ t r) volume 0 T :=
    (hfwv.mul_continuousOn hfwd_c.continuousOn).congr fun t ht ↦ by
      rw [uIoc_of_le hT.le] at ht; rw [hint_F₂_t t (Ioc_subset_Icc_self ht)]; ring
  have hI₁_int : IntervalIntegrable (fun t ↦ ∫ r in (0 : ℝ)..T, F₁ t r) volume 0 T := by
    rw [intervalIntegrable_iff, IntegrableOn, uIoc_of_le hT.le]
    have hp : Integrable F₁.uncurry
        ((volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc 0 T))) := by
      rwa [uIoc_of_le hT.le] at hF₁_prod_m
    exact hp.integral_prod_left.congr (ae_of_all _ fun _ ↦
      (intervalIntegral.integral_of_le hT.le).symm)
  rw [intervalIntegral.integral_congr (fun t ht ↦ hpt t (uIcc_of_le hT.le ▸ ht)),
    intervalIntegral.integral_sub hI₁_int hI₂_int,
    MeasureTheory.intervalIntegral_intervalIntegral_swap hF₁_prod,
    intervalIntegral.integral_congr (fun r hr ↦ hint_F₁_swap r (uIcc_of_le hT.le ▸ hr)),
    intervalIntegral.integral_congr (fun t ht ↦ hint_F₂_t t (uIcc_of_le hT.le ▸ ht)),
    ← intervalIntegral.integral_sub
      ((hfcv.mul_continuousOn hbwd_c.continuousOn).congr fun _ _ ↦ by ring)
      ((hfwv.mul_continuousOn hfwd_c.continuousOn).congr fun _ _ ↦ by ring)]
  exact intervalIntegral.integral_congr fun t _ ↦ by rw [firstOrderH_def]; dsimp only [v]; ring

/-- Derivative of $\varepsilon \mapsto \Phi[\alpha_\varepsilon]$ at $\varepsilon = 0$ expressed in
terms of $h[\alpha]$. -/
theorem hasDerivAt_costFunctional_effortPath_zero {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (hδ : 0 < δ) (hη : 0 < ηBar)
    {α β : PeriodicStieltjes T} (hα : α T = T * ηBar) (hβ : β T = T * ηBar) :
    HasDerivAt (fun ε ↦ costFunctional T δ ηBar c w (effortPath α β ε))
      (∫ t in (0 : ℝ)..T, firstOrderH T δ ηBar c w α t * (α t - β t)) 0 := by
  rw [← deriv_costFunctional_effortPath_zero_eq h hδ hη α β]
  exact hasDerivAt_costFunctional_effortPath h hδ hη hα hβ 0

/-- First-order variational characterization of optimality: $\alpha \in \mathcal{M}(T, \bar\eta)$
is optimal if and only if $\int_0^T h[\alpha](t)\alpha'(t)\,dt \le
\int_0^T h[\alpha](t)\alpha(t)\,dt$ for all $\alpha' \in \mathcal{M}(T, \bar\eta)$. -/
theorem isOptimal_iff_integral_firstOrderH_le {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (hδ : 0 < δ) (hη : 0 < ηBar)
    {α : PeriodicStieltjes T} (hα : α T = T * ηBar) :
    IsOptimal T δ ηBar c w α ↔
      ∀ α' : PeriodicStieltjes T, α' T = T * ηBar →
        ∫ t in (0 : ℝ)..T, firstOrderH T δ ηBar c w α t * α' t ≤
          ∫ t in (0 : ℝ)..T, firstOrderH T δ ηBar c w α t * α t := by
  have hint_mul := fun β : PeriodicStieltjes T ↦
    intervalIntegrable_mul_stieltjes
      (firstOrderH_intervalIntegrable (δ := δ) (ηBar := ηBar) h α 0 T) β
  have hdiff_eq : ∀ β : PeriodicStieltjes T,
      ∫ t in (0 : ℝ)..T, firstOrderH T δ ηBar c w α t * (α t - β t) =
        (∫ t in (0 : ℝ)..T, firstOrderH T δ ηBar c w α t * α t) -
          ∫ t in (0 : ℝ)..T, firstOrderH T δ ηBar c w α t * β t := fun β ↦ by
    rw [← intervalIntegral.integral_sub (hint_mul α) (hint_mul β)]
    exact intervalIntegral.integral_congr fun _ _ ↦ mul_sub _ _ _
  constructor
  · intro hopt α' hα'
    rw [isOptimal_iff] at hopt
    let φ : ℝ → ℝ := fun ε ↦ costFunctional T δ ηBar c w (effortPath α α' ε)
    have hslope :=
      (hasDerivAt_costFunctional_effortPath_zero h hδ hη hα hα').tendsto_slope_zero_right
    have hnn : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ ε⁻¹ • (φ (0 + ε) - φ 0) := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
      have hmin := hopt.2 (PeriodicStieltjes.convexComb ε hε.1.le hε.2.le α α')
        (PeriodicStieltjes.convexComb_apply_period ε hε.1.le hε.2.le hα hα')
      simp only [φ, zero_add, effortPath_zero, effortPath_eq_convexComb α α' hε.1.le hε.2.le,
        smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr hε.1.le) (sub_nonneg.mpr hmin)
    have hge := ge_of_tendsto hslope hnn
    rw [hdiff_eq α'] at hge; linarith
  · intro hvar; rw [isOptimal_iff]; refine ⟨hα, fun α' hα' ↦ ?_⟩
    by_cases hne : α = α'
    · subst hne; exact le_rfl
    · have hderiv0 : 0 ≤ ∫ t in (0 : ℝ)..T, w t * stateOpPathDeriv T δ ηBar c α α' 0 t := by
        rw [deriv_costFunctional_effortPath_zero_eq h hδ hη α α', hdiff_eq α']
        linarith [hvar α' hα']
      exact (costFunctional_effortPath_strictMono_of_deriv_nonneg h hδ hη hα hα' hne hderiv0).le

/-! ### Stieltjes integration by parts and support maximum principle -/

/-- The global maximum $\psi_{\max}[\alpha] = \sup_{t \in [0, T]} \psi[\alpha](t)$ of the
first-order potential $\psi[\alpha]$. -/
def firstOrderPsiMax (T δ ηBar : ℝ) (c w α : ℝ → ℝ) : ℝ :=
  sSup (firstOrderPsi T δ ηBar c w α '' Icc 0 T)

lemma firstOrderPsiMax_def (T δ ηBar : ℝ) (c w α : ℝ → ℝ) :
    firstOrderPsiMax T δ ηBar c w α = sSup (firstOrderPsi T δ ηBar c w α '' Icc 0 T) := by rfl

/-- Upper bound $\psi[\alpha](t) \le \psi_{\max}[\alpha]$ on $[0, T]$. -/
lemma firstOrderPsi_le_max_of_mem_Icc {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (α : PeriodicStieltjes T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    firstOrderPsi T δ ηBar c w α t ≤ firstOrderPsiMax T δ ηBar c w α := by
  rw [firstOrderPsiMax_def]
  exact le_csSup (isCompact_Icc.image (firstOrderPsi_continuous h α)).bddAbove
    (mem_image_of_mem _ ht)

/-- Global upper bound $\psi[\alpha](t) \le \psi_{\max}[\alpha]$ on $\mathbb{R}$ for
$\alpha \in \mathcal{M}(T, \bar\eta)$. -/
theorem firstOrderPsi_le_max {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) {α : PeriodicStieltjes T} (hα : α T = T * ηBar) (t : ℝ) :
    firstOrderPsi T δ ηBar c w α t ≤ firstOrderPsiMax T δ ηBar c w α := by
  obtain ⟨k, hk⟩ := existsUnique_add_zsmul_mem_Ico h.period_pos t 0
  rw [← (firstOrderPsi_periodic (δ := δ) h α hα).zsmul k t]
  exact firstOrderPsi_le_max_of_mem_Icc h α ⟨by simpa using hk.1.1, by simpa using hk.1.2.le⟩

/-- Attainment of $\psi_{\max}[\alpha]$ on the half-open period $[0, T)$. -/
theorem exists_mem_Ico_firstOrderPsi_eq_max {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) {α : PeriodicStieltjes T} (hα : α T = T * ηBar) :
    ∃ tStar ∈ Ico 0 T,
      firstOrderPsi T δ ηBar c w α tStar = firstOrderPsiMax T δ ηBar c w α := by
  have hT := h.period_pos; let ψ := firstOrderPsi T δ ηBar c w α
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT.le)
    (firstOrderPsi_continuous (δ := δ) (ηBar := ηBar) h α).continuousOn
  have heq : ψ t₀ = firstOrderPsiMax T δ ηBar c w α := le_antisymm
    (firstOrderPsi_le_max_of_mem_Icc h α ht₀) (by
      rw [firstOrderPsiMax_def]
      exact csSup_le ((nonempty_Icc.mpr hT.le).image ψ) fun _ ⟨s, hs, hys⟩ ↦ hys ▸ hmax hs)
  rcases eq_or_lt_of_le ht₀.2 with rfl | hlt
  · refine ⟨0, ⟨le_rfl, hT⟩, ?_⟩
    have hper := firstOrderPsi_periodic (δ := δ) h α hα 0
    rw [zero_add] at hper; exact hper.symm.trans heq
  · exact ⟨t₀, ⟨ht₀.1, hlt⟩, heq⟩

/-- Attainment of $\psi_{\max}[\alpha]$ on the half-open period $(0, T]$. -/
theorem exists_mem_Ioc_firstOrderPsi_eq_max {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) {α : PeriodicStieltjes T} (hα : α T = T * ηBar) :
    ∃ tStar ∈ Ioc 0 T,
      firstOrderPsi T δ ηBar c w α tStar = firstOrderPsiMax T δ ηBar c w α := by
  obtain ⟨t₀, ht₀, heq⟩ := exists_mem_Ico_firstOrderPsi_eq_max (δ := δ) h hα
  rcases eq_or_lt_of_le ht₀.1 with rfl | hpos
  · refine ⟨T, ⟨h.period_pos, le_rfl⟩, ?_⟩
    have hper := firstOrderPsi_periodic (δ := δ) h α hα 0
    rw [zero_add] at hper; exact hper.trans heq
  · exact ⟨t₀, ⟨hpos, ht₀.2.le⟩, heq⟩

/-- Equality between $\psi_{\max}[\alpha]$ and the global supremum over $\mathbb{R}$. -/
theorem firstOrderPsiMax_eq_sSup_univ {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) {α : PeriodicStieltjes T} (hα : α T = T * ηBar) :
    firstOrderPsiMax T δ ηBar c w α = sSup (firstOrderPsi T δ ηBar c w α '' univ) := by
  obtain ⟨tStar, _, heq⟩ := exists_mem_Ico_firstOrderPsi_eq_max (δ := δ) h hα
  refine le_antisymm ?_ (csSup_le (univ_nonempty.image _)
    fun _ ⟨t, _, ht⟩ ↦ ht ▸ firstOrderPsi_le_max h hα t)
  rw [← heq]
  exact le_csSup ⟨_, fun _ ⟨t, _, ht⟩ ↦ ht ▸ firstOrderPsi_le_max h hα t⟩
    (mem_image_of_mem _ (mem_univ tStar))

/-- Equality between $\psi_{\max}[\alpha]$ and the supremum over $[0, T)$. -/
theorem firstOrderPsiMax_eq_sSup_Ico {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) {α : PeriodicStieltjes T} (hα : α T = T * ηBar) :
    firstOrderPsiMax T δ ηBar c w α = sSup (firstOrderPsi T δ ηBar c w α '' Ico 0 T) := by
  obtain ⟨tStar, htStar, heq⟩ := exists_mem_Ico_firstOrderPsi_eq_max (δ := δ) h hα
  refine le_antisymm ?_ (csSup_le ((nonempty_Ico.mpr h.period_pos).image _)
    fun _ ⟨t, _, ht⟩ ↦ ht ▸ firstOrderPsi_le_max h hα t)
  rw [← heq]
  exact le_csSup ⟨_, fun _ ⟨t, _, ht⟩ ↦ ht ▸ firstOrderPsi_le_max h hα t⟩
    (mem_image_of_mem _ htStar)

/-- Stieltjes integration-by-parts identity $\int_0^T h[\alpha](t)\beta(t)\,dt =
\int_{(0, T]} \psi[\alpha](s)\,d\mu_\beta(s)$ for any $\beta \in \mathcal{M}(T)$. -/
theorem integral_firstOrderH_mul_eq_stieltjes {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (α β : PeriodicStieltjes T) :
    ∫ t in (0 : ℝ)..T, firstOrderH T δ ηBar c w α t * β t =
      ∫ s in Ioc 0 T, firstOrderPsi T δ ηBar c w α s ∂β.measure := by
  have hT := h.period_pos; let hfn := firstOrderH T δ ηBar c w α
  let μ := volume.restrict (Ioc 0 T); let ν := β.measure.restrict (Ioc 0 T)
  have : Fact (β.measure (Ioc 0 T) < ⊤) :=
    ⟨by rw [β.measure_Ioc_zero_period]; exact ENNReal.ofReal_lt_top⟩
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ p.1}
  let G : ℝ → ℝ → ℝ := fun t s ↦ S.indicator (fun p : ℝ × ℝ ↦ hfn p.1) (t, s)
  have hG_int : Integrable (uncurry G) (μ.prod ν) :=
    ((firstOrderH_intervalIntegrable h α 0 T).1.comp_fst ν).indicator
      (isClosed_le continuous_snd continuous_fst).measurableSet
  have hslice_t : ∀ t ∈ Ioc 0 T, ∫ s, G t s ∂ν = hfn t * β t := fun t ht ↦ by
    have heq_ae : (fun s ↦ G t s) =ᵐ[ν] (Ioc 0 t).indicator (fun _ ↦ hfn t) :=
      ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ by
        by_cases hst : s ≤ t
        · simp [G, show (t, s) ∈ S from hst, show s ∈ Ioc 0 t from ⟨hs.1, hst⟩]
        · simp [G, show (t, s) ∉ S from hst, show s ∉ Ioc 0 t from fun hm ↦ hst hm.2]
    rw [integral_congr_ae heq_ae, MeasureTheory.integral_indicator measurableSet_Ioc,
      setIntegral_const, Measure.real_def, Measure.restrict_apply measurableSet_Ioc,
      inter_eq_self_of_subset_left (Ioc_subset_Ioc_right ht.2), β.measure_Ioc, β.apply_zero,
      sub_zero, ENNReal.toReal_ofReal (β.nonneg_of_nonneg ht.1.le), smul_eq_mul, mul_comm]
  have hslice_s : ∀ s ∈ Ioc 0 T, ∫ t, G t s ∂μ = firstOrderPsi T δ ηBar c w α s := fun s hs ↦ by
    have heq_ae : (fun t ↦ G t s) =ᵐ[μ] (Ioc s T).indicator hfn := by
      filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton s)),
        ae_restrict_mem measurableSet_Ioc] with t hts ht
      by_cases hst : s ≤ t
      · simp [G, show (t, s) ∈ S from hst,
          show t ∈ Ioc s T from ⟨lt_of_le_of_ne hst (fun heq ↦ hts heq.symm), ht.2⟩]
      · simp [G, show (t, s) ∉ S from hst, show t ∉ Ioc s T from fun hm ↦ hst hm.1.le]
    rw [integral_congr_ae heq_ae, MeasureTheory.integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_self_of_subset_left (Ioc_subset_Ioc_left hs.1.le),
      ← intervalIntegral.integral_of_le hs.2]
    exact firstOrderPsi_integral_from_eq h α s
  rw [intervalIntegral.integral_of_le hT.le]
  calc ∫ t, hfn t * β t ∂μ
      = ∫ t, (∫ s, G t s ∂ν) ∂μ :=
        setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ (hslice_t t ht).symm
    _ = ∫ s, (∫ t, G t s ∂μ) ∂ν := MeasureTheory.integral_integral_swap hG_int
    _ = ∫ s, firstOrderPsi T δ ηBar c w α s ∂ν :=
        setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ hslice_s s hs

private lemma measure_preimage_add_zsmul_period {T : ℝ} (β : PeriodicStieltjes T)
    (k : ℤ) {s : Set ℝ} (hs : MeasurableSet s) :
    β.measure ((fun t ↦ t + (k : ℝ) * T) ⁻¹' s) = β.measure s := by
  have hsub : ∀ {u : Set ℝ}, MeasurableSet u →
      β.measure ((fun t ↦ t - T) ⁻¹' u) = β.measure u := fun {u} hu ↦ by
    have hpre := β.measure_preimage_add_period ((measurable_sub_const T) hu)
    rw [show (fun t ↦ t + T) ⁻¹' ((fun t ↦ t - T) ⁻¹' u) = u by ext; simp] at hpre
    exact hpre.symm
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    push_cast at ih ⊢
    rw [show (fun t ↦ t + ((k : ℝ) + 1) * T) ⁻¹' s =
        (fun t ↦ t + T) ⁻¹' ((fun t ↦ t + (k : ℝ) * T) ⁻¹' s) by
      ext t; simp only [mem_preimage]; rw [show t + ((k : ℝ) + 1) * T = (t + T) + k * T by ring],
      β.measure_preimage_add_period ((measurable_add_const _) hs), ih]
  | pred k ih =>
    push_cast at ih ⊢
    rw [show (fun t ↦ t + (-(k : ℝ) - 1) * T) ⁻¹' s =
        (fun t ↦ t - T) ⁻¹' ((fun t ↦ t + (-(k : ℝ)) * T) ⁻¹' s) by
      ext t; simp only [mem_preimage]
      rw [show t + (-(k : ℝ) - 1) * T = (t - T) + -(k : ℝ) * T by ring],
      hsub ((measurable_add_const _) hs), ih]

private lemma setIntegral_const_period {T : ℝ} (hT : 0 < T) (β : PeriodicStieltjes T) (M : ℝ) :
    ∫ _ in Ioc 0 T, M ∂β.measure = M * β T := by
  rw [setIntegral_const, Measure.real_def, β.measure_Ioc_zero_period,
    ENNReal.toReal_ofReal (β.nonneg_of_nonneg hT.le), smul_eq_mul, mul_comm]

/-- Stieltjes upper bound $\int_{(0, T]} \psi[\alpha](s)\,d\mu_\beta(s) \le
\psi_{\max}[\alpha]\,\beta(T)$. -/
theorem integral_stieltjes_firstOrderPsi_le {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) {α : PeriodicStieltjes T} (hα : α T = T * ηBar)
    (β : PeriodicStieltjes T) :
    ∫ s in Ioc 0 T, firstOrderPsi T δ ηBar c w α s ∂β.measure ≤
      firstOrderPsiMax T δ ηBar c w α * β T := by
  rw [← setIntegral_const_period h.period_pos β (firstOrderPsiMax T δ ηBar c w α)]
  exact setIntegral_mono (firstOrderPsi_continuous h α).integrableOn_Ioc
    continuous_const.integrableOn_Ioc fun s ↦ firstOrderPsi_le_max h hα s

/-- Equality in the Stieltjes upper bound holds if and only if $\psi[\alpha](t) =
\psi_{\max}[\alpha]$ on the entire active support $\Omega(\beta)$. -/
theorem integral_stieltjes_firstOrderPsi_eq_iff {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) {α : PeriodicStieltjes T} (hα : α T = T * ηBar)
    (β : PeriodicStieltjes T) :
    ∫ s in Ioc 0 T, firstOrderPsi T δ ηBar c w α s ∂β.measure =
        firstOrderPsiMax T δ ηBar c w α * β T ↔
      ∀ t ∈ β.activeSupport,
        firstOrderPsi T δ ηBar c w α t = firstOrderPsiMax T δ ηBar c w α := by
  have hT := h.period_pos
  let ψ := firstOrderPsi T δ ηBar c w α; let M := firstOrderPsiMax T δ ηBar c w α
  have hψ_cont := firstOrderPsi_continuous (δ := δ) (ηBar := ηBar) h α
  have hψ_per := firstOrderPsi_periodic (δ := δ) h α hα
  have hψ_int : IntegrableOn ψ (Ioc 0 T) β.measure := hψ_cont.integrableOn_Ioc
  have hM_int : IntegrableOn (fun _ ↦ M) (Ioc 0 T) β.measure := continuous_const.integrableOn_Ioc
  have hdiff : M * β T - ∫ s in Ioc 0 T, ψ s ∂β.measure =
      ∫ s in Ioc 0 T, (M - ψ s) ∂β.measure := by
    rw [← setIntegral_const_period hT β M, ← integral_sub hM_int hψ_int]
  have hnn : ∀ s, 0 ≤ M - ψ s := fun s ↦ sub_nonneg.mpr (firstOrderPsi_le_max h hα s)
  constructor
  · intro heq t ht_supp
    have hae : (fun s ↦ M - ψ s) =ᵐ[β.measure.restrict (Ioc 0 T)] 0 :=
      (setIntegral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hnn) (hM_int.sub hψ_int)).mp
        (by linarith [hdiff])
    let E : Set ℝ := {s : ℝ | ψ s ≠ M}
    have hE_open : IsOpen E := isOpen_ne_fun hψ_cont continuous_const
    have hE_ioc : β.measure (Ioc 0 T ∩ E) = 0 := by
      rw [EventuallyEq, ae_iff, Measure.restrict_apply' measurableSet_Ioc] at hae
      simp only [Pi.zero_apply] at hae
      rwa [show {s : ℝ | ¬ M - ψ s = 0} ∩ Ioc 0 T = Ioc 0 T ∩ E by
        ext s; simp only [mem_inter_iff, mem_ofPred_eq, sub_eq_zero, E]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, Ne.symm h1⟩, fun ⟨h1, h2⟩ ↦ ⟨Ne.symm h2, h1⟩⟩] at hae
    have hE_null : β.measure E = 0 := by
      have hsub : E ⊆ ⋃ k : ℤ, (fun s ↦ s + (k : ℝ) * T) ⁻¹' (Ioc 0 T ∩ E) := fun s hs ↦ by
        obtain ⟨k, hk⟩ := existsUnique_add_zsmul_mem_Ioc hT s 0
        have hψ_shift : ψ (s + (k : ℝ) * T) = ψ s := by
          simpa [zsmul_eq_mul] using hψ_per.zsmul k s
        exact mem_iUnion.mpr ⟨k, by simpa [zsmul_eq_mul] using hk.1,
          fun heq_s ↦ hs (hψ_shift ▸ heq_s)⟩
      refine measure_mono_null hsub (measure_iUnion_null fun k ↦ ?_)
      rw [measure_preimage_add_zsmul_period β k (measurableSet_Ioc.inter hE_open.measurableSet),
        hE_ioc]
    by_contra hne
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hE_open t hne
    have hm0 : β.measure (Ioc (t - ε / 2) (t + ε / 2)) = 0 := measure_mono_null (fun s hs ↦
      hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hs.1],
        by linarith [hs.2]⟩)) hE_null
    rw [β.measure_Ioc, ENNReal.ofReal_eq_zero] at hm0
    linarith [(β.mem_activeSupport_iff t).mp ht_supp (ε / 2) (half_pos hε)]
  · intro hsupp
    have hcompl : (β.measure.restrict (Ioc 0 T)) (β.activeSupportᶜ) = 0 := by
      rw [Measure.restrict_apply β.isClosed_activeSupport.isOpen_compl.measurableSet]
      exact measure_mono_null inter_subset_left
        (β.activeSupport_def ▸ Measure.measure_compl_support)
    have hae_supp : ∀ᵐ s ∂(β.measure.restrict (Ioc 0 T)), M - ψ s = 0 := by
      filter_upwards [compl_mem_ae_iff.mpr hcompl] with s hs
      dsimp only [M, ψ]; rw [hsupp s (not_not.mp hs), sub_self]
    linarith [hdiff, integral_eq_zero_of_ae hae_supp]

private lemma exists_stieltjes_firstOrderPsi_eq_max {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (hη : 0 < ηBar)
    {α : PeriodicStieltjes T} (hα : α T = T * ηBar) :
    ∃ βStar : PeriodicStieltjes T, βStar T = T * ηBar ∧
      ∫ s in Ioc 0 T, firstOrderPsi T δ ηBar c w α s ∂βStar.measure =
        firstOrderPsiMax T δ ηBar c w α * (T * ηBar) := by
  have hT := h.period_pos
  obtain ⟨tStar, htStar, hmax⟩ := exists_mem_Ioc_firstOrderPsi_eq_max (δ := δ) h hα
  let βStar := PeriodicStieltjes.atomAt hT tStar htStar (T * ηBar) (mul_pos hT hη).le
  have hβStar_T : βStar T = T * ηBar :=
    PeriodicStieltjes.atomAt_apply_period hT tStar htStar (T * ηBar) (mul_pos hT hη).le
  refine ⟨βStar, hβStar_T, ?_⟩
  rw [← hβStar_T, integral_stieltjes_firstOrderPsi_eq_iff h hα βStar]
  intro t ht_supp
  obtain ⟨k, rfl⟩ := PeriodicStieltjes.activeSupport_atomAt_subset hT tStar htStar
    (T * ηBar) (mul_pos hT hη).le ht_supp
  have hper : firstOrderPsi T δ ηBar c w α (tStar + (k : ℝ) * T) =
      firstOrderPsi T δ ηBar c w α tStar := by
    simpa [zsmul_eq_mul] using (firstOrderPsi_periodic (δ := δ) h α hα).zsmul k tStar
  exact hper.trans hmax

/-- Supremum formula $\sup_{\beta \in \mathcal{M}(T, \bar\eta)}
\int_{(0, T]} \psi[\alpha]\,d\mu_\beta = \psi_{\max}[\alpha]\,T\bar\eta$. -/
theorem sSup_integral_stieltjes_firstOrderPsi_eq {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (hη : 0 < ηBar)
    {α : PeriodicStieltjes T} (hα : α T = T * ηBar) :
    sSup {v : ℝ | ∃ β : PeriodicStieltjes T, β T = T * ηBar ∧
        (∫ s in Ioc 0 T, firstOrderPsi T δ ηBar c w α s ∂β.measure) = v} =
      firstOrderPsiMax T δ ηBar c w α * (T * ηBar) := by
  obtain ⟨βStar, hβStar_T, hβStar_eq⟩ := exists_stieltjes_firstOrderPsi_eq_max (δ := δ) h hη hα
  let V : Set ℝ := {v : ℝ | ∃ β : PeriodicStieltjes T, β T = T * ηBar ∧
    (∫ s in Ioc 0 T, firstOrderPsi T δ ηBar c w α s ∂β.measure) = v}
  have hmem : firstOrderPsiMax T δ ηBar c w α * (T * ηBar) ∈ V := ⟨βStar, hβStar_T, hβStar_eq⟩
  have hbdd : BddAbove V := ⟨_, fun _ ⟨β, hβ, hv⟩ ↦
    hv ▸ hβ ▸ integral_stieltjes_firstOrderPsi_le h hα β⟩
  exact le_antisymm (csSup_le ⟨_, hmem⟩ fun _ ⟨β, hβ, hv⟩ ↦
      hv ▸ hβ ▸ integral_stieltjes_firstOrderPsi_le h hα β)
    (le_csSup hbdd hmem)

/-- Maximum-principle characterization of the optimal profile:
$\alpha \in \mathcal{M}(T, \bar\eta)$ is optimal if and only if
$\psi[\alpha](t) = \psi_{\max}[\alpha]$ at every point $t$ in $\Omega(\alpha)$. -/
theorem isOptimal_iff_activeSupport_subset_argmax {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (hδ : 0 < δ) (hη : 0 < ηBar)
    {α : PeriodicStieltjes T} (hα : α T = T * ηBar) :
    IsOptimal T δ ηBar c w α ↔
      ∀ t ∈ α.activeSupport,
        firstOrderPsi T δ ηBar c w α t = firstOrderPsiMax T δ ηBar c w α := by
  rw [isOptimal_iff_integral_firstOrderH_le h hδ hη hα]
  simp_rw [integral_firstOrderH_mul_eq_stieltjes h α]
  rw [← integral_stieltjes_firstOrderPsi_eq_iff h hα α, hα]
  refine ⟨fun hle ↦ ?_, fun heq α' hα' ↦ heq ▸ hα' ▸ integral_stieltjes_firstOrderPsi_le h hα α'⟩
  obtain ⟨βStar, hβStar_T, hβStar_eq⟩ := exists_stieltjes_firstOrderPsi_eq_max (δ := δ) h hη hα
  have hup := integral_stieltjes_firstOrderPsi_le (δ := δ) h hα α
  rw [hα] at hup; exact le_antisymm hup (hβStar_eq ▸ hle βStar hβStar_T)

/-- Every point of the active support of an optimal profile is a global maximizer of
$\psi[\alpha]$ on $\mathbb{R}$. -/
theorem isMaxOn_univ_firstOrderPsi_of_isOptimal {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (hδ : 0 < δ) (hη : 0 < ηBar)
    {α : PeriodicStieltjes T} (hopt : IsOptimal T δ ηBar c w α)
    {t : ℝ} (ht : t ∈ α.activeSupport) :
    IsMaxOn (firstOrderPsi T δ ηBar c w α) univ t := fun s _ ↦ by
  have hα : α T = T * ηBar := ((isOptimal_iff T δ ηBar c w α).mp hopt).1
  change firstOrderPsi T δ ηBar c w α s ≤ firstOrderPsi T δ ηBar c w α t
  rw [(isOptimal_iff_activeSupport_subset_argmax h hδ hη hα).mp hopt t ht]
  exact firstOrderPsi_le_max h hα s

/-- On the active support $\Omega(\alpha_{\mathrm{opt}})$ of the unique optimizer `optControl`,
the potential $\psi[\alpha_{\mathrm{opt}}]$ equals $\psi_{\max}[\alpha_{\mathrm{opt}}]$. -/
theorem optControl_firstOrderPsi_eq_max {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (hδ : 0 < δ) (hη : 0 < ηBar)
    {t : ℝ} (ht : t ∈ (optControl T δ ηBar c w h hδ hη).activeSupport) :
    firstOrderPsi T δ ηBar c w (optControl T δ ηBar c w h hδ hη) t =
      firstOrderPsiMax T δ ηBar c w (optControl T δ ηBar c w h hδ hη) :=
  (isOptimal_iff_activeSupport_subset_argmax h hδ hη (optControl_apply_period h hδ hη)).mp
    (optControl_isOptimal h hδ hη) t ht

end Papers.arxiv_2502_06267
