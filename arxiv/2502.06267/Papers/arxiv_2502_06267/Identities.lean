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

public import Papers.arxiv_2502_06267.FirstOrder

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Sequences
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Quadratic and Integral Identities, and the Low-Effort Limit

Pointwise quadratic identity, periodic integration-by-parts integral identity, and low-effort
concentration as $\bar\eta \to 0^+$ for Gavish and Katriel, *"Optimal regulation in a periodic
environment: insights from a simple model"* (`arXiv:2502.06267v2`, §§3.5, 4.3, 4.5), formalized
under standard Lean axioms.

## Main declarations

- `quadraticIdentityConst`, `quadraticIdentityConst_pos`, `quadratic_identity_mul_c`,
  `quadratic_identity`, `quadratic_identity_of_isRegularData`,
  `quadratic_identity_ae_of_isPiecewiseRegularData`: positive bilinear constant $M[\alpha]$ and
  pointwise quadratic identities relating $\psi[\alpha]$, $h[\alpha]$, and $\mathcal{S}[\alpha]$.
- `integral_firstOrderPsi_mul_deriv_eq`, `integral_firstOrderH_mul_primitive_eq`,
  `integral_identity_of_ae_ne_zero`, `integral_identity`, `integral_identity_of_isRegularData`,
  `integral_identity_of_primitive`: periodic integration-by-parts identities.
- `lowEffortAuxF`, `lowEffortAuxF_periodic`, `lowEffortAuxF_continuous`, `lowEffortAuxFMax`,
  `lowEffortNearMaxSet`, `tendstoUniformlyOn_rescaled_firstOrderPsi`,
  `tendsto_rescaled_firstOrderPsiMax`, `activeSupport_subset_lowEffortNearMaxSet`,
  `activeSupport_subset_lowEffortNearMaxSet_of_isRegularData`: auxiliary function $f$, maximum
  $f_{\max}$, set $M_\varepsilon$, and concentration of $\Omega(\alpha_{\mathrm{opt}})$.

## Source correspondence

- `PeriodicControl_preprint.tex`, §3.5 and §4.5:
  `lowEffortAuxF`, `lowEffortAuxFMax`, `lowEffortNearMaxSet`,
  `activeSupport_subset_lowEffortNearMaxSet`,
  `activeSupport_subset_lowEffortNearMaxSet_of_isRegularData`.
- `PeriodicControl_preprint.tex`, §4.3: `quadraticIdentityConst`, `quadratic_identity_mul_c`,
  `quadratic_identity`, `integral_identity`, `integral_identity_of_primitive`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter Function intervalIntegral
open scoped Topology ENNReal Interval

namespace Papers.arxiv_2502_06267

/-! ### Key quadratic algebraic identity -/

/-- The positive bilinear constant $M[\alpha]$ appearing in the pointwise quadratic identity
for $\psi[\alpha]$, $h[\alpha]$, and $\mathcal{S}[\alpha]$. -/
def quadraticIdentityConst (T δ ηBar : ℝ) (c w α : ℝ → ℝ) : ℝ :=
  ((Real.exp ((ηBar + δ) * T) - 1) * (1 - Real.exp (-(ηBar + δ) * T)))⁻¹ *
    (∫ r in (0 : ℝ)..T, w r * Real.exp (-(α r) - δ * r)) *
    (∫ r in (0 : ℝ)..T, c r * Real.exp (α r + δ * r))

lemma quadraticIdentityConst_def (T δ ηBar : ℝ) (c w α : ℝ → ℝ) :
    quadraticIdentityConst T δ ηBar c w α =
      ((Real.exp ((ηBar + δ) * T) - 1) * (1 - Real.exp (-(ηBar + δ) * T)))⁻¹ *
        (∫ r in (0 : ℝ)..T, w r * Real.exp (-(α r) - δ * r)) *
        (∫ r in (0 : ℝ)..T, c r * Real.exp (α r + δ * r)) := by rfl

/-- Strict positivity of $M[\alpha]$ under `IsExistenceData` for $\delta > 0$ and
$\bar\eta > 0$. -/
theorem quadraticIdentityConst_pos {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (hδ : 0 < δ) (hη : 0 < ηBar) (α : PeriodicStieltjes T) :
    0 < quadraticIdentityConst T δ ηBar c w α := by
  have hT := h.period_pos; have hx : 0 < (ηBar + δ) * T := mul_pos (add_pos hη hδ) hT
  have hden1 : 0 < Real.exp ((ηBar + δ) * T) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)
  have hden2 : 0 < 1 - Real.exp (-(ηBar + δ) * T) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hce := intervalIntegrable_mul_exp_of_monotone δ (h.c_intervalIntegrable 0 T) α.mono
  have hwe := intervalIntegrable_mul_exp_neg_of_monotone δ (h.w_intervalIntegrable 0 T) α.mono
  have hc_pos : 0 < ∫ r in (0 : ℝ)..T, c r * Real.exp (α r + δ * r) := by
    refine h.integral_c_pos.trans_le
      (intervalIntegral.integral_mono_ae_restrict hT.le h.c_integrable hce ?_)
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [h.c_ae_nonneg] with r hcr hr
    simpa using mul_le_mul_of_nonneg_left
      (Real.one_le_exp (add_nonneg (α.nonneg_of_nonneg hr.1) (mul_nonneg hδ.le hr.1))) hcr
  have hw_pos : 0 < ∫ r in (0 : ℝ)..T, w r * Real.exp (-(α r) - δ * r) := by
    let m₀ := Real.exp (-(α T) - δ * T); have hm₀ : 0 < m₀ := Real.exp_pos _
    refine (mul_pos hm₀ h.integral_w_pos).trans_le ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_ae_restrict hT.le (h.w_integrable.const_mul m₀) hwe ?_
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [h.w_ae_nonneg] with r hwr hr
    have hexp : m₀ ≤ Real.exp (-(α r) - δ * r) := Real.exp_le_exp.mpr
      (by linarith [α.apply_le_of_le_period hr.2, mul_le_mul_of_nonneg_left hr.2 hδ.le])
    simpa [mul_comm m₀] using mul_le_mul_of_nonneg_left hexp hwr
  rw [quadraticIdentityConst_def]
  exact mul_pos (mul_pos (inv_pos.mpr (mul_pos hden1 hden2)) hw_pos) hc_pos

/-- Bilinear factorization identity expressing $\psi[\alpha](t) + M[\alpha]$ as the product of
the backward adjoint factor and the periodic state $\mathcal{S}[\alpha](t)$. -/
lemma firstOrderPsi_add_quadraticIdentityConst {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (hδ : 0 < δ) (hη : 0 < ηBar)
    (α : PeriodicStieltjes T) (t : ℝ) :
    firstOrderPsi T δ ηBar c w α t + quadraticIdentityConst T δ ηBar c w α =
      Real.exp (α t + δ * t) / (1 - Real.exp (-(ηBar + δ) * T)) *
        backwardAdjointInt T δ ηBar w α t * stateOp T δ ηBar c α t := by
  let x : ℝ := (ηBar + δ) * T; have hx : 0 < x := mul_pos (add_pos hη hδ) h.period_pos
  let E : ℝ := Real.exp (-(ηBar + δ) * T)
  have h1E : 1 - E ≠ 0 :=
    sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (show -(ηBar + δ) * T < 0 by linarith)).ne'
  have hex1 : Real.exp x - 1 ≠ 0 := sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr hx).ne'
  have hex_mul : Real.exp x * E = 1 := by
    dsimp only [E, x]
    rw [← Real.exp_add, show (ηBar + δ) * T + -(ηBar + δ) * T = 0 by ring, Real.exp_zero]
  have hinv_x : (Real.exp x - 1)⁻¹ = E / (1 - E) := by
    rw [eq_div_iff h1E, inv_mul_eq_iff_eq_mul₀ hex1]; linear_combination -hex_mul
  have hinv_prod : ((Real.exp x - 1) * (1 - E))⁻¹ = E / (1 - E) ^ 2 := by
    rw [mul_inv, hinv_x]; field_simp [h1E]
  have hexp_t : Real.exp (α t + δ * t) * Real.exp (-(α t) - δ * t) = 1 := by
    rw [← Real.exp_add, show α t + δ * t + (-(α t) - δ * t) = 0 by ring, Real.exp_zero]
  let fc : ℝ → ℝ := fun r ↦ c r * Real.exp (α r + δ * r)
  let fw : ℝ → ℝ := fun r ↦ w r * Real.exp (-(α r) - δ * r)
  have hce := fun a b ↦
    intervalIntegrable_mul_exp_of_monotone δ (h.c_intervalIntegrable a b) α.mono
  have hwe := fun a b ↦
    intervalIntegrable_mul_exp_neg_of_monotone δ (h.w_intervalIntegrable a b) α.mono
  have hc_sp := (intervalIntegral.integral_add_adjacent_intervals (hce 0 t) (hce t T)).symm
  have hw_sp := (intervalIntegral.integral_add_adjacent_intervals (hwe 0 t) (hwe t T)).symm
  rw [firstOrderPsi_eq h α t, quadraticIdentityConst_def, backwardAdjointInt_def, stateOp_def]
  change (1 - E)⁻¹ * (∫ r in (0 : ℝ)..t, fc r) * (∫ r in t..T, fw r) -
      (Real.exp x - 1)⁻¹ * (∫ r in (0 : ℝ)..t, fw r) * (∫ r in t..T, fc r) +
      ((Real.exp x - 1) * (1 - E))⁻¹ * (∫ r in (0 : ℝ)..T, fw r) * (∫ r in (0 : ℝ)..T, fc r) =
    Real.exp (α t + δ * t) / (1 - E) * (E * (∫ r in (0 : ℝ)..t, fw r) + ∫ r in t..T, fw r) *
      (Real.exp (-(α t) - δ * t) / (1 - E) * ((∫ r in (0 : ℝ)..t, fc r) + E * ∫ r in t..T, fc r))
  rw [hinv_x, hinv_prod, hc_sp, hw_sp]; field_simp [h1E]
  linear_combination -((E * (∫ r in (0 : ℝ)..t, fw r) + ∫ r in t..T, fw r) *
    ((∫ r in (0 : ℝ)..t, fc r) + E * ∫ r in t..T, fc r)) * hexp_t

/-- Division-free pointwise quadratic identity holding at every $t \in \mathbb{R}$:
$c(t)\psi[\alpha](t) + h[\alpha](t)\mathcal{S}[\alpha](t) + c(t)M[\alpha] =
w(t)\mathcal{S}[\alpha](t)^2$. -/
theorem quadratic_identity_mul_c {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (hδ : 0 < δ) (hη : 0 < ηBar) (α : PeriodicStieltjes T) (t : ℝ) :
    c t * firstOrderPsi T δ ηBar c w α t +
        firstOrderH T δ ηBar c w α t * stateOp T δ ηBar c α t +
        c t * quadraticIdentityConst T δ ηBar c w α =
      w t * (stateOp T δ ηBar c α t) ^ 2 := by
  have hfac := firstOrderPsi_add_quadraticIdentityConst h hδ hη α t
  rw [firstOrderH_eq_stateOp]; linear_combination (c t) * hfac

/-- Pointwise quadratic identity at points where $c(t) \neq 0$:
$\psi[\alpha](t) + \frac{h[\alpha](t)}{c(t)}\mathcal{S}[\alpha](t) + M[\alpha] =
\frac{w(t)}{c(t)}\mathcal{S}[\alpha](t)^2$. -/
theorem quadratic_identity {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (hδ : 0 < δ) (hη : 0 < ηBar)
    (α : PeriodicStieltjes T) {t : ℝ} (hc : c t ≠ 0) :
    firstOrderPsi T δ ηBar c w α t +
        (firstOrderH T δ ηBar c w α t / c t) * stateOp T δ ηBar c α t +
        quadraticIdentityConst T δ ηBar c w α =
      (w t / c t) * (stateOp T δ ηBar c α t) ^ 2 := by
  have hmul := quadratic_identity_mul_c h hδ hη α t; field_simp [hc]; linear_combination hmul

/-- Pointwise quadratic identity holding for all $t \in \mathbb{R}$ under `IsRegularData`. -/
theorem quadratic_identity_of_isRegularData {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsRegularData T c w) (hδ : 0 < δ) (hη : 0 < ηBar) (α : PeriodicStieltjes T) (t : ℝ) :
    firstOrderPsi T δ ηBar c w α t +
        (firstOrderH T δ ηBar c w α t / c t) * stateOp T δ ηBar c α t +
        quadraticIdentityConst T δ ηBar c w α =
      (w t / c t) * (stateOp T δ ηBar c α t) ^ 2 :=
  quadratic_identity h.toIsExistenceData hδ hη α (h.c_pos t).ne'

/-- Almost-everywhere quadratic identity under `IsPiecewiseRegularData`. -/
theorem quadratic_identity_ae_of_isPiecewiseRegularData {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (hp : IsPiecewiseRegularData T c w) (hδ : 0 < δ) (hη : 0 < ηBar) (α : PeriodicStieltjes T) :
    ∀ᵐ t, firstOrderPsi T δ ηBar c w α t +
        (firstOrderH T δ ηBar c w α t / c t) * stateOp T δ ηBar c α t +
        quadraticIdentityConst T δ ηBar c w α =
      (w t / c t) * (stateOp T δ ηBar c α t) ^ 2 :=
  (hp.countable_jumpDiscontinuitySet.ae_notMem volume).mono fun _ ht ↦
    quadratic_identity hp.toIsExistenceData hδ hη α (hp.pos_of_notMem ht).1.ne'

/-! ### Periodic integration-by-parts and integral identities -/

/-- Integration by parts for $\psi[\alpha]$ against the almost-everywhere derivative of an
absolutely continuous function $u$ on $[0, T]$, using $\psi[\alpha](0) = \psi[\alpha](T) = 0$. -/
theorem integral_firstOrderPsi_mul_eq_of_ae_hasDerivAt {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (α : PeriodicStieltjes T)
    {u u' : ℝ → ℝ} (hu_ac : AbsolutelyContinuousOnInterval u 0 T)
    (hu_deriv : ∀ᵐ t, t ∈ uIoc 0 T → HasDerivAt u (u' t) t) :
    ∫ t in (0 : ℝ)..T, firstOrderPsi T δ ηBar c w α t * u' t =
      ∫ t in (0 : ℝ)..T, firstOrderH T δ ηBar c w α t * u t := by
  have hibp := (firstOrderPsi_ac (δ := δ) (ηBar := ηBar) h α 0 T)
    |>.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hu_ac
      ((firstOrderPsi_hasDerivAt_ae h α).mono fun _ ht _ ↦ ht) hu_deriv
  rw [firstOrderPsi_period h α, firstOrderPsi_zero, zero_mul, zero_mul, sub_self,
    zero_sub] at hibp
  rw [hibp, ← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring

/-- Integration by parts $\int_0^T \psi[\alpha](t) u'(t)\,dt = \int_0^T h[\alpha](t) u(t)\,dt$
for any function $u$ that is absolutely continuous on $[0, T]$. -/
theorem integral_firstOrderPsi_mul_deriv_eq {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (α : PeriodicStieltjes T)
    {u : ℝ → ℝ} (hu_ac : AbsolutelyContinuousOnInterval u 0 T) :
    ∫ t in (0 : ℝ)..T, firstOrderPsi T δ ηBar c w α t * deriv u t =
      ∫ t in (0 : ℝ)..T, firstOrderH T δ ηBar c w α t * u t :=
  integral_firstOrderPsi_mul_eq_of_ae_hasDerivAt h α hu_ac
    (hu_ac.boundedVariationOn.ae_differentiableAt_of_mem_uIcc.mono fun _ ht hm ↦
      (ht (uIoc_subset_uIcc hm)).hasDerivAt)

/-- Integration by parts $\int_0^T h[\alpha](t) (\int_0^t v_0(s)\,ds)\,dt =
\int_0^T \psi[\alpha](t) v_0(t)\,dt$ for any $v_0 \in L^1([0, T])$. -/
theorem integral_firstOrderH_mul_primitive_eq {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (α : PeriodicStieltjes T)
    {v₀ : ℝ → ℝ} (hv₀_int : IntervalIntegrable v₀ volume 0 T) :
    ∫ t in (0 : ℝ)..T, firstOrderH T δ ηBar c w α t * (∫ s in (0 : ℝ)..t, v₀ s) =
      ∫ t in (0 : ℝ)..T, firstOrderPsi T δ ηBar c w α t * v₀ t :=
  (integral_firstOrderPsi_mul_eq_of_ae_hasDerivAt h α
    (hv₀_int.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc)
    (hv₀_int.ae_hasDerivAt_integral.mono fun _ ht hm ↦
      ht (uIoc_subset_uIcc hm) 0 left_mem_uIcc)).symm

/-- General integral identity for an absolutely continuous function $u$ on $[0, T]$ with
$u(T) = u(0)$ and almost-everywhere derivative $u'$, assuming $c \neq 0$ almost everywhere on
$(0, T]$ and integrability of $h[\alpha] \cdot \mathcal{S}[\alpha] \cdot (u' / c)$. -/
theorem integral_identity_of_ae_hasDerivAt {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (hδ : 0 < δ) (hη : 0 < ηBar)
    (α : PeriodicStieltjes T) {u u' : ℝ → ℝ}
    (hu_end : u T = u 0) (hu_ac : AbsolutelyContinuousOnInterval u 0 T)
    (hu_deriv : ∀ᵐ t, t ∈ uIoc 0 T → HasDerivAt u (u' t) t)
    (hc_ne : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), c t ≠ 0)
    (hint_hS : IntervalIntegrable (fun t ↦ firstOrderH T δ ηBar c w α t *
      (stateOp T δ ηBar c α t * (u' t / c t))) volume 0 T) :
    ∫ t in (0 : ℝ)..T, (w t / c t) * (stateOp T δ ηBar c α t) ^ 2 * u' t =
      ∫ t in (0 : ℝ)..T,
        firstOrderH T δ ηBar c w α t * (u t + stateOp T δ ηBar c α t * (u' t / c t)) := by
  have hu'_int := hu_ac.intervalIntegrable_of_ae_hasDerivAt hu_deriv
  let ψ := firstOrderPsi T δ ηBar c w α; let hfn := firstOrderH T δ ηBar c w α
  let S := stateOp T δ ηBar c α; let M := quadraticIdentityConst T δ ηBar c w α
  have hint_ψu' : IntervalIntegrable (fun t ↦ ψ t * u' t) volume 0 T :=
    hu'_int.continuousOn_mul (firstOrderPsi_continuous h α).continuousOn
  have hint_Mu' : IntervalIntegrable (fun t ↦ M * u' t) volume 0 T := hu'_int.const_mul M
  have hint_hu : IntervalIntegrable (fun t ↦ hfn t * u t) volume 0 T :=
    (firstOrderH_intervalIntegrable h α 0 T).mul_continuousOn hu_ac.continuousOn
  have hae_eq : (fun t ↦ (w t / c t) * (S t) ^ 2 * u' t) =ᵐ[volume.restrict (uIoc 0 T)]
      fun t ↦ (ψ t * u' t + hfn t * (S t * (u' t / c t))) + M * u' t := by
    rw [uIoc_of_le h.period_pos.le]; filter_upwards [hc_ne] with t hct
    have hq := quadratic_identity (δ := δ) (ηBar := ηBar) h hδ hη α hct
    dsimp only [ψ, hfn, S, M]; linear_combination -(u' t) * hq
  have hint_Mu'_zero : ∫ t in (0 : ℝ)..T, M * u' t = 0 := by
    rw [intervalIntegral.integral_const_mul, hu_ac.integral_eq_sub_of_ae_hasDerivAt hu_deriv,
      hu_end, sub_self, mul_zero]
  rw [intervalIntegral.integral_congr_ae_restrict hae_eq,
    intervalIntegral.integral_add (hint_ψu'.add hint_hS) hint_Mu',
    intervalIntegral.integral_add hint_ψu' hint_hS, hint_Mu'_zero, add_zero,
    integral_firstOrderPsi_mul_eq_of_ae_hasDerivAt h α hu_ac hu_deriv,
    ← intervalIntegral.integral_add hint_hu hint_hS]
  exact intervalIntegral.integral_congr fun _ _ ↦ (mul_add _ _ _).symm

/-- General integral identity for a $T$-periodic absolutely continuous function $u$ under
`IsExistenceData`, assuming $c \neq 0$ almost everywhere on $(0, T]$ and integrability of
$h[\alpha] \cdot \mathcal{S}[\alpha] \cdot (u' / c)$. -/
theorem integral_identity_of_ae_ne_zero {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (hδ : 0 < δ) (hη : 0 < ηBar)
    (α : PeriodicStieltjes T) {u : ℝ → ℝ}
    (hu_per : Periodic u T) (hu_ac : AbsolutelyContinuousOnInterval u 0 T)
    (hc_ne : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), c t ≠ 0)
    (hint_hS : IntervalIntegrable (fun t ↦ firstOrderH T δ ηBar c w α t *
      (stateOp T δ ηBar c α t * (deriv u t / c t))) volume 0 T) :
    ∫ t in (0 : ℝ)..T, (w t / c t) * (stateOp T δ ηBar c α t) ^ 2 * deriv u t =
      ∫ t in (0 : ℝ)..T,
        firstOrderH T δ ηBar c w α t * (u t + stateOp T δ ηBar c α t * (deriv u t / c t)) :=
  integral_identity_of_ae_hasDerivAt h hδ hη α (by simpa using hu_per 0) hu_ac
    (hu_ac.boundedVariationOn.ae_differentiableAt_of_mem_uIcc.mono fun _ ht hm ↦
      (ht (uIoc_subset_uIcc hm)).hasDerivAt) hc_ne hint_hS

private lemma exists_stateOp_and_firstOrderH_bounds_off_jumps {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (hp : IsPiecewiseRegularData T c w) (hδ : 0 < δ) (hη : 0 < ηBar) (α : PeriodicStieltjes T) :
    ∃ m_c > 0, ∃ M_w > 0, ∃ B_S ≥ 0, ∃ B_H ≥ 0,
      ∀ t ∈ Icc 0 T, t ∉ jumpDiscontinuitySet c w →
        m_c ≤ c t ∧ w t ≤ M_w ∧
          |stateOp T δ ηBar c α t| ≤ B_S ∧ |firstOrderH T δ ηBar c w α t| ≤ B_H := by
  have h := hp.toIsExistenceData; have hT := h.period_pos
  have hden : 0 < 1 - Real.exp (-(ηBar + δ) * T) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  obtain ⟨m_c, hm_c, M_c, hM_c, _, _, M_w, hM_w, hcw_bd⟩ := hp.exists_bounds
  obtain ⟨B_fwd, hBfwd⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (forwardStateInt_continuous (T := T) (ηBar := ηBar) fun a b ↦
      intervalIntegrable_mul_exp_of_monotone δ (h.c_intervalIntegrable a b) α.mono).continuousOn
  obtain ⟨B_bwd, hBbwd⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (backwardAdjointInt_continuous (T := T) (ηBar := ηBar) fun a b ↦
      intervalIntegrable_mul_exp_neg_of_monotone δ (h.w_intervalIntegrable a b)
        α.mono).continuousOn
  let B_S := max B_fwd 0 / (1 - Real.exp (-(ηBar + δ) * T))
  let B_H := M_w * B_S +
    M_c * Real.exp (α T + δ * T) / (1 - Real.exp (-(ηBar + δ) * T)) * max B_bwd 0
  have hBS_nn : 0 ≤ B_S := div_nonneg (le_max_right _ _) hden.le
  have hBH_nn : 0 ≤ B_H := add_nonneg (mul_nonneg hM_w.le hBS_nn)
    (mul_nonneg (div_nonneg (mul_nonneg hM_c.le (Real.exp_pos _).le) hden.le) (le_max_right _ _))
  refine ⟨m_c, hm_c, M_w, hM_w, B_S, hBS_nn, B_H, hBH_nn, fun t ht htD ↦ ?_⟩
  obtain ⟨hc1, hc2, hw1, hw2⟩ := hcw_bd t htD
  have hS_bd : |stateOp T δ ηBar c α t| ≤ B_S := by
    rw [stateOp_eq_forwardStateInt, abs_mul, abs_div, abs_of_pos (Real.exp_pos _),
      abs_of_pos hden]
    have hexp_le : Real.exp (-(α t) - δ * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [α.nonneg_of_nonneg ht.1, mul_nonneg hδ.le ht.1])
    have hfw_le : |forwardStateInt T δ ηBar c α t| ≤ max B_fwd 0 :=
      (Real.norm_eq_abs _ ▸ hBfwd t ht).trans (le_max_left _ _)
    exact (mul_le_mul (div_le_div_of_nonneg_right hexp_le hden.le) hfw_le (abs_nonneg _)
      (div_nonneg zero_le_one hden.le)).trans_eq (by dsimp only [B_S]; ring)
  have hH_bd : |firstOrderH T δ ηBar c w α t| ≤ B_H := by
    rw [firstOrderH_eq_stateOp]; refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos (lt_of_lt_of_le (by positivity) hw1)]
      exact mul_le_mul hw2 hS_bd (abs_nonneg _) hM_w.le
    · rw [abs_mul, abs_div, abs_mul, abs_of_pos (lt_of_lt_of_le hm_c hc1),
        abs_of_pos (Real.exp_pos _), abs_of_pos hden]
      have hexp_le : Real.exp (α t + δ * t) ≤ Real.exp (α T + δ * T) := Real.exp_le_exp.mpr
        (add_le_add (α.apply_le_of_le_period ht.2) (mul_le_mul_of_nonneg_left ht.2 hδ.le))
      have hbw_le : |backwardAdjointInt T δ ηBar w α t| ≤ max B_bwd 0 :=
        (Real.norm_eq_abs _ ▸ hBbwd t ht).trans (le_max_left _ _)
      exact mul_le_mul
        (div_le_div_of_nonneg_right (mul_le_mul hc2 hexp_le (Real.exp_pos _).le hM_c.le) hden.le)
        hbw_le (abs_nonneg _) (div_nonneg (mul_nonneg hM_c.le (Real.exp_pos _).le) hden.le)
  exact ⟨hc1, hw2, hS_bd, hH_bd⟩

private lemma intervalIntegrable_mul_bdd_off_jumps {T B : ℝ} {c w v K : ℝ → ℝ}
    (hp : IsPiecewiseRegularData T c w) (hv : IntervalIntegrable v volume 0 T)
    (hK_m : AEStronglyMeasurable K (volume.restrict (uIoc 0 T)))
    (hK_bd : ∀ t ∈ Icc 0 T, t ∉ jumpDiscontinuitySet c w → |K t| ≤ B) :
    IntervalIntegrable (fun t ↦ v t * K t) volume 0 T := by
  refine intervalIntegrable_iff.mpr ((intervalIntegrable_iff.mp hv).mul_bdd (c := B) hK_m ?_)
  filter_upwards [ae_restrict_mem measurableSet_uIoc,
    ae_restrict_of_ae (hp.countable_jumpDiscontinuitySet.ae_notMem volume)] with t ht htD
  rw [uIoc_of_le hp.period_pos.le] at ht; rw [Real.norm_eq_abs]
  exact hK_bd t (Ioc_subset_Icc_self ht) htD

/-- Under `IsPiecewiseRegularData`, multiplying any integrable function $v \in L^1([0, T])$ by
$h[\alpha](t)\,\mathcal{S}[\alpha](t) / c(t)$ preserves interval integrability on $[0, T]$. -/
lemma intervalIntegrable_firstOrderH_mul_stateOp_div {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (hp : IsPiecewiseRegularData T c w) (hδ : 0 < δ) (hη : 0 < ηBar)
    (α : PeriodicStieltjes T) {v : ℝ → ℝ} (hv : IntervalIntegrable v volume 0 T) :
    IntervalIntegrable (fun t ↦ firstOrderH T δ ηBar c w α t *
      (stateOp T δ ηBar c α t * (v t / c t))) volume 0 T := by
  have h := hp.toIsExistenceData
  obtain ⟨m_c, hm_c, _, _, B_S, hBS_nn, B_H, hBH_nn, hbd⟩ :=
    exists_stateOp_and_firstOrderH_bounds_off_jumps hp hδ hη α
  let K : ℝ → ℝ := fun t ↦ firstOrderH T δ ηBar c w α t * (stateOp T δ ηBar c α t * (c t)⁻¹)
  have hK_m : AEStronglyMeasurable K (volume.restrict (uIoc 0 T)) :=
    (intervalIntegrable_iff.mp (firstOrderH_intervalIntegrable h α 0 T)).aestronglyMeasurable.mul
      (((stateOp_aestronglyMeasurable h.period_pos h.c_periodic h.c_integrable α).mono_measure
        Measure.restrict_le_self).mul
        (intervalIntegrable_iff.mp h.c_integrable).aestronglyMeasurable.inv₀)
  refine (intervalIntegrable_mul_bdd_off_jumps hp hv hK_m (B := B_H * (B_S * m_c⁻¹))
    fun t ht htD ↦ ?_).congr fun _ _ ↦ by dsimp only [K]; ring
  obtain ⟨hc1, _, hS_bd, hH_bd⟩ := hbd t ht htD
  dsimp only [K]; rw [abs_mul, abs_mul, abs_inv, abs_of_pos (lt_of_lt_of_le hm_c hc1)]
  exact mul_le_mul hH_bd
    (mul_le_mul hS_bd (inv_anti₀ hm_c hc1) (inv_nonneg.mpr (hm_c.trans_le hc1).le) hBS_nn)
    (mul_nonneg (abs_nonneg _) (inv_nonneg.mpr (hm_c.trans_le hc1).le)) hBH_nn

/-- Under `IsPiecewiseRegularData`, multiplying any integrable function $v \in L^1([0, T])$ by
$(w(t) / c(t))\,\mathcal{S}[\alpha](t)^2$ preserves interval integrability on $[0, T]$. -/
lemma intervalIntegrable_w_div_c_mul_stateOp_sq {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (hp : IsPiecewiseRegularData T c w) (hδ : 0 < δ) (hη : 0 < ηBar)
    (α : PeriodicStieltjes T) {v : ℝ → ℝ} (hv : IntervalIntegrable v volume 0 T) :
    IntervalIntegrable
      (fun t ↦ (w t / c t) * (stateOp T δ ηBar c α t) ^ 2 * v t) volume 0 T := by
  have h := hp.toIsExistenceData
  obtain ⟨m_c, hm_c, M_w, hM_w, B_S, _, _, _, hbd⟩ :=
    exists_stateOp_and_firstOrderH_bounds_off_jumps hp hδ hη α
  let K : ℝ → ℝ := fun t ↦ (w t * (c t)⁻¹) * (stateOp T δ ηBar c α t) ^ 2
  have hK_m : AEStronglyMeasurable K (volume.restrict (uIoc 0 T)) :=
    ((intervalIntegrable_iff.mp h.w_integrable).aestronglyMeasurable.mul
      (intervalIntegrable_iff.mp h.c_integrable).aestronglyMeasurable.inv₀).mul
      (((stateOp_aestronglyMeasurable h.period_pos h.c_periodic h.c_integrable α).mono_measure
        Measure.restrict_le_self).pow 2)
  refine (intervalIntegrable_mul_bdd_off_jumps hp hv hK_m (B := (M_w * m_c⁻¹) * B_S ^ 2)
    fun t ht htD ↦ ?_).congr fun _ _ ↦ by dsimp only [K]; ring
  obtain ⟨hc1, hw2, hS_bd, _⟩ := hbd t ht htD
  dsimp only [K]; rw [abs_mul, abs_mul, abs_inv, abs_pow, abs_of_pos (hp.pos_of_notMem htD).2,
    abs_of_pos (lt_of_lt_of_le hm_c hc1)]
  exact mul_le_mul
    (mul_le_mul hw2 (inv_anti₀ hm_c hc1) (inv_nonneg.mpr (hm_c.trans_le hc1).le) hM_w.le)
    (pow_le_pow_left₀ (abs_nonneg _) hS_bd 2) (sq_nonneg _)
    (mul_nonneg hM_w.le (inv_nonneg.mpr hm_c.le))

/-- Periodic integral identity under `IsPiecewiseRegularData`: for any $T$-periodic function $u$
that is absolutely continuous on $[0, T]$,
$\int_0^T \frac{w(t)}{c(t)}\mathcal{S}[\alpha](t)^2 u'(t)\,dt =
\int_0^T h[\alpha](t)\,[u(t) + \mathcal{S}[\alpha](t)\frac{u'(t)}{c(t)}]\,dt$. -/
theorem integral_identity {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (hp : IsPiecewiseRegularData T c w) (hδ : 0 < δ) (hη : 0 < ηBar)
    (α : PeriodicStieltjes T) {u : ℝ → ℝ}
    (hu_per : Periodic u T) (hu_ac : AbsolutelyContinuousOnInterval u 0 T) :
    ∫ t in (0 : ℝ)..T, (w t / c t) * (stateOp T δ ηBar c α t) ^ 2 * deriv u t =
      ∫ t in (0 : ℝ)..T,
        firstOrderH T δ ηBar c w α t * (u t + stateOp T δ ηBar c α t * (deriv u t / c t)) :=
  integral_identity_of_ae_ne_zero hp.toIsExistenceData hδ hη α hu_per hu_ac
    ((ae_restrict_of_ae (hp.countable_jumpDiscontinuitySet.ae_notMem volume)).mono
      fun _ htD ↦ (hp.pos_of_notMem htD).1.ne')
    (intervalIntegrable_firstOrderH_mul_stateOp_div hp hδ hη α hu_ac.intervalIntegrable_deriv)

/-- Specialization of `integral_identity` to `IsRegularData`. -/
theorem integral_identity_of_isRegularData {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsRegularData T c w) (hδ : 0 < δ) (hη : 0 < ηBar)
    (α : PeriodicStieltjes T) {u : ℝ → ℝ}
    (hu_per : Periodic u T) (hu_ac : AbsolutelyContinuousOnInterval u 0 T) :
    ∫ t in (0 : ℝ)..T, (w t / c t) * (stateOp T δ ηBar c α t) ^ 2 * deriv u t =
      ∫ t in (0 : ℝ)..T,
        firstOrderH T δ ηBar c w α t * (u t + stateOp T δ ηBar c α t * (deriv u t / c t)) :=
  integral_identity h.toIsPiecewiseRegularData hδ hη α hu_per hu_ac

/-- Primitive form of the periodic integral identity for $u(t) = \int_0^t v_0(s)\,ds$ with
zero mean $\int_0^T v_0(t)\,dt = 0$. -/
theorem integral_identity_of_primitive {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (hp : IsPiecewiseRegularData T c w) (hδ : 0 < δ) (hη : 0 < ηBar)
    (α : PeriodicStieltjes T) {v₀ : ℝ → ℝ}
    (hv₀_int : IntervalIntegrable v₀ volume 0 T) (hv₀_zero : ∫ t in (0 : ℝ)..T, v₀ t = 0) :
    ∫ t in (0 : ℝ)..T, (w t / c t) * (stateOp T δ ηBar c α t) ^ 2 * v₀ t =
      ∫ t in (0 : ℝ)..T,
        firstOrderH T δ ηBar c w α t *
          ((∫ s in (0 : ℝ)..t, v₀ s) + stateOp T δ ηBar c α t * (v₀ t / c t)) :=
  integral_identity_of_ae_hasDerivAt hp.toIsExistenceData hδ hη α
    (by simp [hv₀_zero]) (hv₀_int.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc)
    (hv₀_int.ae_hasDerivAt_integral.mono fun _ ht hm ↦
      ht (uIoc_subset_uIcc hm) 0 left_mem_uIcc)
    ((ae_restrict_of_ae (hp.countable_jumpDiscontinuitySet.ae_notMem volume)).mono
      fun _ htD ↦ (hp.pos_of_notMem htD).1.ne')
    (intervalIntegrable_firstOrderH_mul_stateOp_div hp hδ hη α hv₀_int)

/-! ### Low-effort limit $\bar\eta \to 0^+$ -/

/-- The $T$-periodic low-effort auxiliary function $f(t)$ governing concentration of the
optimal active support in the small-effort regime $\bar\eta \to 0^+$. -/
def lowEffortAuxF (T δ : ℝ) (c w : ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ r in (0 : ℝ)..t, c r * Real.exp (δ * r)) * (∫ r in t..T, w r * Real.exp (-δ * r)) -
    Real.exp (-δ * T) * (∫ r in (0 : ℝ)..t, w r * Real.exp (-δ * r)) *
      (∫ r in t..T, c r * Real.exp (δ * r))

lemma lowEffortAuxF_def (T δ : ℝ) (c w : ℝ → ℝ) (t : ℝ) :
    lowEffortAuxF T δ c w t =
      (∫ r in (0 : ℝ)..t, c r * Real.exp (δ * r)) * (∫ r in t..T, w r * Real.exp (-δ * r)) -
        Real.exp (-δ * T) * (∫ r in (0 : ℝ)..t, w r * Real.exp (-δ * r)) *
          (∫ r in t..T, c r * Real.exp (δ * r)) := by rfl

@[simp] lemma lowEffortAuxF_zero (T δ : ℝ) (c w : ℝ → ℝ) :
    lowEffortAuxF T δ c w 0 = 0 := by simp [lowEffortAuxF_def]

lemma lowEffortAuxF_period (T δ : ℝ) (c w : ℝ → ℝ) :
    lowEffortAuxF T δ c w T = 0 := by simp [lowEffortAuxF_def]

private lemma intervalIntegrable_mul_exp_linear {f : ℝ → ℝ} (κ : ℝ)
    (hf : ∀ a b, IntervalIntegrable f volume a b) (a b : ℝ) :
    IntervalIntegrable (fun r ↦ f r * Real.exp (κ * r)) volume a b :=
  (hf a b).mul_continuousOn
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn

private lemma exp_shift_integrals {T κ : ℝ} {f : ℝ → ℝ} (hper : Periodic f T)
    (hf : ∀ a b, IntervalIntegrable f volume a b) (t : ℝ) :
    (∫ r in (0 : ℝ)..t + T, f r * Real.exp (κ * r) =
      (∫ r in (0 : ℝ)..T, f r * Real.exp (κ * r)) +
        Real.exp (κ * T) * ∫ r in (0 : ℝ)..t, f r * Real.exp (κ * r)) ∧
    (∫ r in t + T..T, f r * Real.exp (κ * r) =
      -Real.exp (κ * T) * ∫ r in (0 : ℝ)..t, f r * Real.exp (κ * r)) := by
  let g : ℝ → ℝ := fun r ↦ f r * Real.exp (κ * r)
  have hg := intervalIntegrable_mul_exp_linear κ hf
  have hsh : ∀ r, g (r + T) = Real.exp (κ * T) * g r := fun r ↦ by
    simp only [g, hper r]; rw [show κ * (r + T) = κ * r + κ * T by ring, Real.exp_add]; ring
  have hcomp : ∫ r in T..t + T, g r = Real.exp (κ * T) * ∫ r in (0 : ℝ)..t, g r := by
    have hc : ∫ r in (0 : ℝ)..t, g (r + T) = ∫ r in T..t + T, g r := by
      simp [zero_add, intervalIntegral.integral_comp_add_right]
    rw [← hc]; simp_rw [hsh, intervalIntegral.integral_const_mul]
  exact ⟨by rw [← intervalIntegral.integral_add_adjacent_intervals (hg 0 T) (hg T (t + T)),
    hcomp], by rw [intervalIntegral.integral_symm T (t + T), hcomp]; ring⟩

/-- Periodicity of `lowEffortAuxF` with period $T$ under `IsExistenceData`. -/
theorem lowEffortAuxF_periodic {T δ : ℝ} {c w : ℝ → ℝ} (h : IsExistenceData T c w) :
    Periodic (lowEffortAuxF T δ c w) T := fun t ↦ by
  have hgc := intervalIntegrable_mul_exp_linear δ h.c_intervalIntegrable
  have hgw := intervalIntegrable_mul_exp_linear (-δ) h.w_intervalIntegrable
  obtain ⟨hc1, hc2⟩ := exp_shift_integrals (κ := δ) h.c_periodic h.c_intervalIntegrable t
  obtain ⟨hw1, hw2⟩ := exp_shift_integrals (κ := -δ) h.w_periodic h.w_intervalIntegrable t
  have hsp_c := (intervalIntegral.integral_add_adjacent_intervals (hgc 0 t) (hgc t T)).symm
  have hsp_w := (intervalIntegral.integral_add_adjacent_intervals (hgw 0 t) (hgw t T)).symm
  have hexp : Real.exp (δ * T) * Real.exp (-δ * T) = 1 := by
    rw [← Real.exp_add, show δ * T + -δ * T = 0 by ring, Real.exp_zero]
  rw [lowEffortAuxF_def, lowEffortAuxF_def, hc1, hw1, hc2, hw2, hsp_c, hsp_w]
  linear_combination ((∫ r in (0 : ℝ)..t, c r * Real.exp (δ * r)) *
    ((∫ r in (0 : ℝ)..t, w r * Real.exp (-δ * r)) + (∫ r in t..T, w r * Real.exp (-δ * r)) +
      (Real.exp (-δ * T) - 1) * ∫ r in (0 : ℝ)..t, w r * Real.exp (-δ * r))) * hexp

/-- Continuity of `lowEffortAuxF` on $\mathbb{R}$ under `IsExistenceData`. -/
theorem lowEffortAuxF_continuous {T δ : ℝ} {c w : ℝ → ℝ} (h : IsExistenceData T c w) :
    Continuous (lowEffortAuxF T δ c w) := by
  have hgc := intervalIntegrable_mul_exp_linear δ h.c_intervalIntegrable
  have hgw := intervalIntegrable_mul_exp_linear (-δ) h.w_intervalIntegrable
  have hc1 := intervalIntegral.continuous_primitive hgc 0
  have hw1 := intervalIntegral.continuous_primitive hgw 0
  have hc2 := (continuous_const.sub hc1).congr fun t ↦
    intervalIntegral.integral_interval_sub_left (hgc 0 T) (hgc 0 t)
  have hw2 := (continuous_const.sub hw1).congr fun t ↦
    intervalIntegral.integral_interval_sub_left (hgw 0 T) (hgw 0 t)
  rw [show lowEffortAuxF T δ c w = _ from funext (lowEffortAuxF_def T δ c w)]
  exact (hc1.mul hw2).sub ((continuous_const.mul hw1).mul hc2)

/-- The global maximum $f_{\max} = \sup_{t \in [0, T]} f(t)$ of `lowEffortAuxF`. -/
def lowEffortAuxFMax (T δ : ℝ) (c w : ℝ → ℝ) : ℝ := sSup (lowEffortAuxF T δ c w '' Icc 0 T)

lemma lowEffortAuxFMax_def (T δ : ℝ) (c w : ℝ → ℝ) :
    lowEffortAuxFMax T δ c w = sSup (lowEffortAuxF T δ c w '' Icc 0 T) := by rfl

/-- Upper bound $f(t) \le f_{\max}$ on $[0, T]$. -/
lemma lowEffortAuxF_le_max_of_mem_Icc {T δ : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) {t : ℝ} (ht : t ∈ Icc 0 T) :
    lowEffortAuxF T δ c w t ≤ lowEffortAuxFMax T δ c w :=
  lowEffortAuxFMax_def T δ c w ▸ le_csSup
    (isCompact_Icc.image (lowEffortAuxF_continuous h)).bddAbove (mem_image_of_mem _ ht)

/-- Global upper bound $f(t) \le f_{\max}$ on $\mathbb{R}$. -/
theorem lowEffortAuxF_le_max {T δ : ℝ} {c w : ℝ → ℝ} (h : IsExistenceData T c w) (t : ℝ) :
    lowEffortAuxF T δ c w t ≤ lowEffortAuxFMax T δ c w := by
  obtain ⟨k, hk⟩ := existsUnique_add_zsmul_mem_Ico h.period_pos t 0
  rw [← (lowEffortAuxF_periodic (δ := δ) h).zsmul k t]
  exact lowEffortAuxF_le_max_of_mem_Icc h ⟨by simpa using hk.1.1, by simpa using hk.1.2.le⟩

/-- Attainment of $f_{\max}$ at a point in the half-open period $[0, T)$. -/
theorem exists_mem_Ico_lowEffortAuxF_eq_max {T δ : ℝ} {c w : ℝ → ℝ} (h : IsExistenceData T c w) :
    ∃ tStar ∈ Ico 0 T, lowEffortAuxF T δ c w tStar = lowEffortAuxFMax T δ c w := by
  have hT := h.period_pos; let f := lowEffortAuxF T δ c w
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT.le)
    (lowEffortAuxF_continuous (δ := δ) h).continuousOn
  have heq : f t₀ = lowEffortAuxFMax T δ c w := le_antisymm
    (lowEffortAuxF_le_max_of_mem_Icc h ht₀) (lowEffortAuxFMax_def T δ c w ▸
      csSup_le ((nonempty_Icc.mpr hT.le).image f) fun _ ⟨s, hs, hys⟩ ↦ hys ▸ hmax hs)
  rcases eq_or_lt_of_le ht₀.2 with rfl | hlt
  · exact ⟨0, ⟨le_rfl, hT⟩, by
      rw [lowEffortAuxF_zero, ← lowEffortAuxF_period t₀ δ c w]; exact heq⟩
  · exact ⟨t₀, ⟨ht₀.1, hlt⟩, heq⟩

/-- Equality between $f_{\max}$ and the global supremum $\sup_{t \in \mathbb{R}} f(t)$. -/
theorem lowEffortAuxFMax_eq_sSup_univ {T δ : ℝ} {c w : ℝ → ℝ} (h : IsExistenceData T c w) :
    lowEffortAuxFMax T δ c w = sSup (lowEffortAuxF T δ c w '' univ) := by
  obtain ⟨tStar, _, heq⟩ := exists_mem_Ico_lowEffortAuxF_eq_max (δ := δ) h
  exact le_antisymm (heq ▸ le_csSup ⟨_, fun _ ⟨t, _, ht⟩ ↦ ht ▸ lowEffortAuxF_le_max h t⟩
    (mem_image_of_mem _ (mem_univ tStar)))
    (csSup_le (univ_nonempty.image _) fun _ ⟨t, _, ht⟩ ↦ ht ▸ lowEffortAuxF_le_max h t)

/-- The near-maximum open superlevel set $M_\varepsilon = \{t \in \mathbb{R} \mid
f(t) > f_{\max} - \varepsilon\}$. -/
def lowEffortNearMaxSet (T δ : ℝ) (c w : ℝ → ℝ) (ε : ℝ) : Set ℝ :=
  {t : ℝ | lowEffortAuxFMax T δ c w - ε < lowEffortAuxF T δ c w t}

lemma lowEffortNearMaxSet_def (T δ : ℝ) (c w : ℝ → ℝ) (ε : ℝ) :
    lowEffortNearMaxSet T δ c w ε =
      {t : ℝ | lowEffortAuxFMax T δ c w - ε < lowEffortAuxF T δ c w t} := by rfl

@[simp] lemma mem_lowEffortNearMaxSet_iff (T δ : ℝ) (c w : ℝ → ℝ) (ε t : ℝ) :
    t ∈ lowEffortNearMaxSet T δ c w ε ↔
      lowEffortAuxFMax T δ c w - ε < lowEffortAuxF T δ c w t := Iff.rfl

lemma isOpen_lowEffortNearMaxSet {T δ : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (ε : ℝ) : IsOpen (lowEffortNearMaxSet T δ c w ε) :=
  lowEffortNearMaxSet_def T δ c w ε ▸ isOpen_lt continuous_const (lowEffortAuxF_continuous h)

lemma add_period_mem_lowEffortNearMaxSet_iff {T δ : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (ε t : ℝ) :
    t + T ∈ lowEffortNearMaxSet T δ c w ε ↔ t ∈ lowEffortNearMaxSet T δ c w ε := by
  simp only [mem_lowEffortNearMaxSet_iff, (lowEffortAuxF_periodic h) t]

lemma add_zsmul_period_mem_lowEffortNearMaxSet_iff {T δ : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (ε t : ℝ) (k : ℤ) :
    t + k * T ∈ lowEffortNearMaxSet T δ c w ε ↔ t ∈ lowEffortNearMaxSet T δ c w ε := by
  have hshift : lowEffortAuxF T δ c w (t + k * T) = lowEffortAuxF T δ c w t := by
    simpa [zsmul_eq_mul] using (lowEffortAuxF_periodic (δ := δ) h).zsmul k t
  simp only [mem_lowEffortNearMaxSet_iff, hshift]

/-- Rescaled bilinear formula for $(1 - e^{-(\bar\eta + \delta) T})\,\psi[\alpha](t)$. -/
lemma one_sub_exp_mul_firstOrderPsi_eq {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (hδ : 0 < δ) (hη : 0 < ηBar)
    (α : PeriodicStieltjes T) (t : ℝ) :
    (1 - Real.exp (-(ηBar + δ) * T)) * firstOrderPsi T δ ηBar c w α t =
      (∫ r in (0 : ℝ)..t, c r * Real.exp (α r + δ * r)) *
          (∫ r in t..T, w r * Real.exp (-(α r) - δ * r)) -
        Real.exp (-(ηBar + δ) * T) * (∫ r in (0 : ℝ)..t, w r * Real.exp (-(α r) - δ * r)) *
          (∫ r in t..T, c r * Real.exp (α r + δ * r)) := by
  have h1E : 1 - Real.exp (-(ηBar + δ) * T) ≠ 0 :=
    sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [h.period_pos])).ne'
  have hex1 : Real.exp ((ηBar + δ) * T) - 1 ≠ 0 :=
    sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr (mul_pos (add_pos hη hδ) h.period_pos)).ne'
  have hratio : (1 - Real.exp (-(ηBar + δ) * T)) * (Real.exp ((ηBar + δ) * T) - 1)⁻¹ =
      Real.exp (-(ηBar + δ) * T) := by
    rw [neg_mul, Real.exp_neg]; have := Real.exp_ne_zero ((ηBar + δ) * T); field_simp
  rw [firstOrderPsi_eq h α t, mul_sub, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ h1E, one_mul,
    ← mul_assoc, ← mul_assoc, hratio]

private lemma abs_integral_le_of_ae_bound {T K : ℝ} (hK : 0 ≤ K) {g F : ℝ → ℝ}
    (hg_int : IntervalIntegrable g volume 0 T) (hg_ab : ∀ u v, IntervalIntegrable g volume u v)
    (hg_nn : ∀ᵐ r, 0 ≤ g r) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    (hF : IntervalIntegrable F volume a b) (hbd : ∀ r ∈ Icc 0 T, 0 ≤ g r → |F r| ≤ K * g r) :
    |∫ r in a..b, F r| ≤ K * ∫ r in (0 : ℝ)..T, g r := by
  have h1 : |∫ r in a..b, F r| ≤ ∫ r in a..b, |F r| := by
    simpa only [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_integral_norm (f := F) hab
  have h2 : ∫ r in a..b, |F r| ≤ K * ∫ r in a..b, g r := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_ae_restrict hab hF.abs ((hg_ab a b).const_mul K) ?_
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hg_nn] with r hgr hr; exact hbd r ⟨ha.trans hr.1, hr.2.trans hb⟩ hgr
  exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left
    (intervalIntegral.integral_mono_interval ha hab hb (ae_restrict_of_ae hg_nn) hg_int) hK))

private lemma abs_mul_sub_mul_le {a₁ a₀ b₁ b₀ da db A₀ B₁ : ℝ}
    (ha : |a₁ - a₀| ≤ da) (hb : |b₁ - b₀| ≤ db) (hA₀ : |a₀| ≤ A₀) (hB₁ : |b₁| ≤ B₁) :
    |a₁ * b₁ - a₀ * b₀| ≤ da * B₁ + A₀ * db := by
  rw [show a₁ * b₁ - a₀ * b₀ = (a₁ - a₀) * b₁ + a₀ * (b₁ - b₀) by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
  · exact mul_le_mul ha hB₁ (abs_nonneg _) ((abs_nonneg _).trans ha)
  · exact mul_le_mul hA₀ hb (abs_nonneg _) ((abs_nonneg _).trans hA₀)

private lemma abs_bilinear_sub_le {c₁ w₂ e w₁ c₂ c₁₀ w₂₀ e₀ w₁₀ c₂₀ p₁ p₂ : ℝ}
    (hp1 : |c₁ * w₂ - c₁₀ * w₂₀| ≤ p₁) (hp2 : |e * (w₁ * c₂) - e₀ * (w₁₀ * c₂₀)| ≤ p₂) :
    |(c₁ * w₂ - e * w₁ * c₂) - (c₁₀ * w₂₀ - e₀ * w₁₀ * c₂₀)| ≤ p₁ + p₂ := by
  rw [show (c₁ * w₂ - e * w₁ * c₂) - (c₁₀ * w₂₀ - e₀ * w₁₀ * c₂₀) =
    (c₁ * w₂ - c₁₀ * w₂₀) - (e * (w₁ * c₂) - e₀ * (w₁₀ * c₂₀)) by ring]
  exact (abs_sub _ _).trans (add_le_add hp1 hp2)

/-- Uniform convergence on $[0, T]$ of the rescaled switching potential
$(1 - e^{-(\bar\eta_k + \delta) T})\,\psi[\alpha_k](t)$ to `lowEffortAuxF` as
$\bar\eta_k \to 0^+$. -/
theorem tendstoUniformlyOn_rescaled_firstOrderPsi {T δ : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (hδ : 0 < δ)
    {ηSeq : ℕ → ℝ} (hη_pos : ∀ k, 0 < ηSeq k) (hη_lim : Tendsto ηSeq atTop (𝓝 0))
    (αSeq : ℕ → PeriodicStieltjes T) (hαSeq : ∀ k, αSeq k T = T * ηSeq k) :
    TendstoUniformlyOn (fun k t ↦
      (1 - Real.exp (-(ηSeq k + δ) * T)) * firstOrderPsi T δ (ηSeq k) c w (αSeq k) t)
      (lowEffortAuxF T δ c w) atTop (Icc 0 T) := by
  let C_tot := ∫ r in (0 : ℝ)..T, c r; let W_tot := ∫ r in (0 : ℝ)..T, w r
  let err : ℝ → ℝ := fun η ↦
    ((Real.exp (T * η) - 1) * Real.exp (δ * T) * C_tot) * W_tot +
      (Real.exp (δ * T) * C_tot) * ((1 - Real.exp (-(T * η))) * W_tot) +
      ((Real.exp (-δ * T) * (1 - Real.exp (-(T * η)))) *
          (W_tot * (Real.exp (T * η + δ * T) * C_tot)) +
        Real.exp (-δ * T) *
          (((1 - Real.exp (-(T * η))) * W_tot) * (Real.exp (T * η + δ * T) * C_tot) +
            W_tot * ((Real.exp (T * η) - 1) * Real.exp (δ * T) * C_tot)))
  have herr_cont : Continuous err := by dsimp only [err]; fun_prop
  have herr_tend : Tendsto (err ∘ ηSeq) atTop (𝓝 0) :=
    (by simp [err] : err 0 = 0) ▸ (herr_cont.tendsto 0).comp hη_lim
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  filter_upwards [herr_tend.eventually (Iio_mem_nhds hε)] with k hk_err t ht
  let α := αSeq k; let η := ηSeq k
  have hTη_pos : 0 < T * η := mul_pos h.period_pos (hη_pos k)
  have hKc_nn : 0 ≤ (Real.exp (T * η) - 1) * Real.exp (δ * T) :=
    mul_nonneg (sub_nonneg.mpr (Real.one_le_exp hTη_pos.le)) (Real.exp_pos _).le
  have hKw_nn : 0 ≤ 1 - Real.exp (-(T * η)) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hTη_pos.le))
  have hc_diff : ∀ a b, 0 ≤ a → a ≤ b → b ≤ T →
      |(∫ r in a..b, c r * Real.exp (α r + δ * r)) - (∫ r in a..b, c r * Real.exp (δ * r))| ≤
        (Real.exp (T * η) - 1) * Real.exp (δ * T) * C_tot := fun a b ha hab hb ↦ by
    have h1 := intervalIntegrable_mul_exp_of_monotone δ (h.c_intervalIntegrable a b) α.mono
    have h0 := intervalIntegrable_mul_exp_linear δ h.c_intervalIntegrable a b
    rw [← intervalIntegral.integral_sub h1 h0]
    exact abs_integral_le_of_ae_bound hKc_nn h.c_integrable h.c_intervalIntegrable
      h.c_ae_nonneg ha hab hb (h1.sub h0) fun r hr hcr ↦ by
        have hα_nn := α.nonneg_of_nonneg hr.1
        have hα_le := (α.apply_le_of_le_period hr.2).trans_eq (hαSeq k)
        have hnn : 0 ≤ c r * Real.exp (α r + δ * r) - c r * Real.exp (δ * r) :=
          sub_nonneg.mpr (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (le_add_of_nonneg_left hα_nn)) hcr)
        rw [abs_of_nonneg hnn, show c r * Real.exp (α r + δ * r) - c r * Real.exp (δ * r) =
          ((Real.exp (α r) - 1) * Real.exp (δ * r)) * c r by rw [Real.exp_add]; ring]
        exact mul_le_mul_of_nonneg_right (mul_le_mul
          (sub_le_sub_right (Real.exp_le_exp.mpr hα_le) 1)
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr.2 hδ.le)) (Real.exp_pos _).le
          (sub_nonneg.mpr (Real.one_le_exp hTη_pos.le))) hcr
  have hw_diff : ∀ a b, 0 ≤ a → a ≤ b → b ≤ T →
      |(∫ r in a..b, w r * Real.exp (-(α r) - δ * r)) -
          (∫ r in a..b, w r * Real.exp (-δ * r))| ≤
        (1 - Real.exp (-(T * η))) * W_tot := fun a b ha hab hb ↦ by
    have h1 := intervalIntegrable_mul_exp_neg_of_monotone δ (h.w_intervalIntegrable a b) α.mono
    have h0 := intervalIntegrable_mul_exp_linear (-δ) h.w_intervalIntegrable a b
    rw [← intervalIntegral.integral_sub h1 h0]
    exact abs_integral_le_of_ae_bound hKw_nn h.w_integrable h.w_intervalIntegrable
      h.w_ae_nonneg ha hab hb (h1.sub h0) fun r hr hwr ↦ by
        have hα_nn := α.nonneg_of_nonneg hr.1
        have hα_le := (α.apply_le_of_le_period hr.2).trans_eq (hαSeq k)
        have hnp : 0 ≤ w r * Real.exp (-δ * r) - w r * Real.exp (-(α r) - δ * r) :=
          sub_nonneg.mpr (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by linarith [hα_nn])) hwr)
        rw [abs_sub_comm, abs_of_nonneg hnp,
          show w r * Real.exp (-δ * r) - w r * Real.exp (-(α r) - δ * r) =
            ((1 - Real.exp (-(α r))) * Real.exp (-δ * r)) * w r by
              rw [show -(α r) - δ * r = -(α r) + -δ * r by ring, Real.exp_add]; ring]
        exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right
          (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hα_nn)))
          (Real.exp_le_one_iff.mpr (by nlinarith [hr.1, hδ]))).trans
          (sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg hα_le)) 1)) hwr
  have hc0_bd : |∫ r in (0 : ℝ)..t, c r * Real.exp (δ * r)| ≤ Real.exp (δ * T) * C_tot :=
    abs_integral_le_of_ae_bound (Real.exp_pos _).le h.c_integrable h.c_intervalIntegrable
      h.c_ae_nonneg le_rfl ht.1 ht.2
      (intervalIntegrable_mul_exp_linear δ h.c_intervalIntegrable 0 t) fun r hr hcr ↦ by
        rw [abs_of_nonneg (mul_nonneg hcr (Real.exp_pos _).le), mul_comm]
        exact mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr.2 hδ.le)) hcr
  have hc2_bd : |∫ r in t..T, c r * Real.exp (α r + δ * r)| ≤ Real.exp (T * η + δ * T) * C_tot :=
    abs_integral_le_of_ae_bound (Real.exp_pos _).le h.c_integrable h.c_intervalIntegrable
      h.c_ae_nonneg ht.1 ht.2 le_rfl
      (intervalIntegrable_mul_exp_of_monotone δ (h.c_intervalIntegrable t T) α.mono)
      fun r hr hcr ↦ by
        rw [abs_of_nonneg (mul_nonneg hcr (Real.exp_pos _).le), mul_comm]
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (add_le_add
          ((α.apply_le_of_le_period hr.2).trans_eq (hαSeq k))
          (mul_le_mul_of_nonneg_left hr.2 hδ.le))) hcr
  have hw0_bd : |∫ r in (0 : ℝ)..t, w r * Real.exp (-δ * r)| ≤ W_tot := by
    simpa only [one_mul] using abs_integral_le_of_ae_bound zero_le_one h.w_integrable
      h.w_intervalIntegrable h.w_ae_nonneg le_rfl ht.1 ht.2
      (intervalIntegrable_mul_exp_linear (-δ) h.w_intervalIntegrable 0 t) fun r hr hwr ↦ by
        rw [abs_of_nonneg (mul_nonneg hwr (Real.exp_pos _).le), one_mul]
        exact mul_le_of_le_one_right hwr (Real.exp_le_one_iff.mpr (by nlinarith [hr.1, hδ]))
  have hw_bd : ∀ a b, 0 ≤ a → a ≤ b → b ≤ T →
      |∫ r in a..b, w r * Real.exp (-(α r) - δ * r)| ≤ W_tot := fun a b ha hab hb ↦ by
    simpa only [one_mul] using abs_integral_le_of_ae_bound zero_le_one h.w_integrable
      h.w_intervalIntegrable h.w_ae_nonneg ha hab hb
      (intervalIntegrable_mul_exp_neg_of_monotone δ (h.w_intervalIntegrable a b) α.mono)
      fun r hr hwr ↦ by
        rw [abs_of_nonneg (mul_nonneg hwr (Real.exp_pos _).le), one_mul]
        exact mul_le_of_le_one_right hwr
          (Real.exp_le_one_iff.mpr (by nlinarith [α.nonneg_of_nonneg hr.1, hr.1, hδ]))
  have hE_diff : |Real.exp (-(η + δ) * T) - Real.exp (-δ * T)| ≤
      Real.exp (-δ * T) * (1 - Real.exp (-(T * η))) := by
    rw [show Real.exp (-(η + δ) * T) - Real.exp (-δ * T) =
      -(Real.exp (-δ * T) * (1 - Real.exp (-(T * η)))) by
        rw [show -(η + δ) * T = -(T * η) + -δ * T by ring, Real.exp_add]; ring,
      abs_neg, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hKw_nn)]
  have hp1 := abs_mul_sub_mul_le (hc_diff 0 t le_rfl ht.1 ht.2) (hw_diff t T ht.1 ht.2 le_rfl)
    hc0_bd (hw_bd t T ht.1 ht.2 le_rfl)
  have hp2 := abs_mul_sub_mul_le hE_diff (abs_mul_sub_mul_le
      (hw_diff 0 t le_rfl ht.1 ht.2) (hc_diff t T ht.1 ht.2 le_rfl) hw0_bd hc2_bd)
    (abs_of_pos (Real.exp_pos (-δ * T))).le
    ((abs_mul _ _).trans_le (mul_le_mul (hw_bd 0 t le_rfl ht.1 ht.2) hc2_bd (abs_nonneg _)
      h.integral_w_pos.le))
  rw [Real.dist_eq, abs_sub_comm,
    one_sub_exp_mul_firstOrderPsi_eq h hδ (hη_pos k) (αSeq k) t, lowEffortAuxF_def]
  exact (abs_bilinear_sub_le hp1 hp2).trans_lt hk_err

/-- Convergence of the rescaled global maxima
$(1 - e^{-(\bar\eta_k + \delta) T})\,\psi_{\max}[\alpha_k] \to f_{\max}$ as
$\bar\eta_k \to 0^+$. -/
theorem tendsto_rescaled_firstOrderPsiMax {T δ : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (hδ : 0 < δ)
    {ηSeq : ℕ → ℝ} (hη_pos : ∀ k, 0 < ηSeq k) (hη_lim : Tendsto ηSeq atTop (𝓝 0))
    (αSeq : ℕ → PeriodicStieltjes T) (hαSeq : ∀ k, αSeq k T = T * ηSeq k) :
    Tendsto (fun k ↦
      (1 - Real.exp (-(ηSeq k + δ) * T)) * firstOrderPsiMax T δ (ηSeq k) c w (αSeq k))
      atTop (𝓝 (lowEffortAuxFMax T δ c w)) := by
  have hunif := Metric.tendstoUniformlyOn_iff.mp
    (tendstoUniformlyOn_rescaled_firstOrderPsi h hδ hη_pos hη_lim αSeq hαSeq)
  obtain ⟨tMax, htMax_Ico, htMax_eq⟩ := exists_mem_Ico_lowEffortAuxF_eq_max (δ := δ) h
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [hunif ε hε] with k hk
  obtain ⟨sMax, hsMax_Ico, hsMax_eq⟩ := exists_mem_Ico_firstOrderPsi_eq_max (δ := δ) h (hαSeq k)
  have hDk : 0 ≤ 1 - Real.exp (-(ηSeq k + δ) * T) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hη_pos k, hδ, h.period_pos]))
  have h1 := hk tMax (Ico_subset_Icc_self htMax_Ico)
  have h2 := hk sMax (Ico_subset_Icc_self hsMax_Ico)
  rw [Real.dist_eq, abs_lt] at h1 h2 ⊢; rw [htMax_eq] at h1; rw [hsMax_eq] at h2
  have hψ := mul_le_mul_of_nonneg_left (firstOrderPsi_le_max (δ := δ) h (hαSeq k) tMax) hDk
  exact ⟨by linarith [h1.2, hψ], by linarith [h2.1, lowEffortAuxF_le_max (δ := δ) h sMax]⟩

/-- Low-effort concentration theorem under `IsExistenceData`: for every $\varepsilon > 0$,
there exists $\eta_0 > 0$ such that for all $\bar\eta \in (0, \eta_0)$, the active support
$\Omega(\alpha_{\mathrm{opt}, \bar\eta})$ is contained in $M_\varepsilon$. -/
theorem activeSupport_subset_lowEffortNearMaxSet {T δ : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (hδ : 0 < δ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η₀ > 0, ∀ (ηBar : ℝ) (hη : 0 < ηBar), ηBar < η₀ →
      (optControl T δ ηBar c w h hδ hη).activeSupport ⊆ lowEffortNearMaxSet T δ c w ε := by
  by_contra hnot; push Not at hnot
  have hseq : ∀ k : ℕ, ∃ (η : ℝ) (hη : 0 < η), η < 1 / ((k : ℝ) + 1) ∧
      ∃ t ∈ Ico 0 T, t ∈ (optControl T δ η c w h hδ hη).activeSupport ∧
        t ∉ lowEffortNearMaxSet T δ c w ε := fun k ↦ by
    obtain ⟨η, hη, hη_lt, hsub⟩ := hnot (1 / ((k : ℝ) + 1)) (by positivity)
    obtain ⟨s, hs_supp, hs_notM⟩ := not_subset.mp hsub
    obtain ⟨m, hm⟩ := existsUnique_add_zsmul_mem_Ico h.period_pos s 0
    refine ⟨η, hη, hη_lt, s + (m : ℝ) * T, by simpa [zsmul_eq_mul] using hm.1,
      ((optControl T δ η c w h hδ hη).add_zsmul_period_mem_activeSupport_iff s m).mpr hs_supp,
      fun hmem ↦ hs_notM ((add_zsmul_period_mem_lowEffortNearMaxSet_iff h ε s m).mp hmem)⟩
  choose ηSeq hη_pos hη_lt tSeq ht_Ico ht_supp ht_notM using hseq
  have hη_lim := squeeze_zero (fun k ↦ (hη_pos k).le) (fun k ↦ (hη_lt k).le)
    tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨tStar, _, φ, hφ, ht_lim⟩ :=
    isCompact_Icc.tendsto_subseq (fun k ↦ Ico_subset_Icc_self (ht_Ico k))
  let ηSub : ℕ → ℝ := fun k ↦ ηSeq (φ k); let tSub : ℕ → ℝ := fun k ↦ tSeq (φ k)
  have hηSub_pos : ∀ k, 0 < ηSub k := fun k ↦ hη_pos (φ k)
  have hηSub_lim : Tendsto ηSub atTop (𝓝 0) := hη_lim.comp hφ.tendsto_atTop
  let αSub : ℕ → PeriodicStieltjes T := fun k ↦ optControl T δ (ηSub k) c w h hδ (hηSub_pos k)
  have hαSub : ∀ k, αSub k T = T * ηSub k := fun k ↦ optControl_apply_period h hδ (hηSub_pos k)
  let f := lowEffortAuxF T δ c w; let fMax := lowEffortAuxFMax T δ c w
  have hf_tSub_lim : Tendsto (fun k ↦ f (tSub k)) atTop (𝓝 (f tStar)) :=
    ((lowEffortAuxF_continuous (δ := δ) h).tendsto tStar).comp ht_lim
  have hf_le : f tStar ≤ fMax - ε := le_of_tendsto hf_tSub_lim (Eventually.of_forall fun k ↦
    not_lt.mp ((mem_lowEffortNearMaxSet_iff T δ c w ε (tSub k)).not.mp (ht_notM (φ k))))
  let g : ℕ → ℝ → ℝ := fun k t ↦
    (1 - Real.exp (-(ηSub k + δ) * T)) * firstOrderPsi T δ (ηSub k) c w (αSub k) t
  have hunif := Metric.tendstoUniformlyOn_iff.mp
    (tendstoUniformlyOn_rescaled_firstOrderPsi h hδ hηSub_pos hηSub_lim αSub hαSub)
  have hg_eval_lim : Tendsto (fun k ↦ g k (tSub k)) atTop (𝓝 fMax) :=
    (tendsto_rescaled_firstOrderPsiMax h hδ hηSub_pos hηSub_lim αSub hαSub).congr fun k ↦ by
      dsimp only [g, αSub]
      rw [optControl_firstOrderPsi_eq_max h hδ (hηSub_pos k) (ht_supp (φ k))]
  have hdiff1 : Tendsto (fun k ↦ f tStar - f (tSub k)) atTop (𝓝 0) := by
    simpa [sub_self] using (tendsto_const_nhds (x := f tStar)).sub hf_tSub_lim
  have hdiff2 : Tendsto (fun k ↦ f (tSub k) - g k (tSub k)) atTop (𝓝 0) :=
    Metric.tendsto_nhds.mpr fun r hr ↦ (hunif r hr).mono fun k hk ↦ by
      have hkt := hk (tSub k) (Ico_subset_Icc_self (ht_Ico (φ k)))
      rwa [Real.dist_eq, sub_zero, ← Real.dist_eq]
  have hsum_lim : Tendsto (fun _ : ℕ ↦ f tStar) atTop (𝓝 fMax) :=
    (by simpa using (hdiff1.add hdiff2).add hg_eval_lim : Tendsto
      (fun k ↦ (f tStar - f (tSub k)) + (f (tSub k) - g k (tSub k)) + g k (tSub k))
      atTop (𝓝 fMax)).congr fun _ ↦ by ring
  linarith [tendsto_nhds_unique tendsto_const_nhds hsum_lim]

/-- Low-effort concentration theorem under `IsRegularData`: for every $\varepsilon > 0$,
there exists $\eta_0 > 0$ such that for all $\bar\eta \in (0, \eta_0)$, the active support
$\Omega(\alpha_{\mathrm{opt}, \bar\eta})$ is contained in $M_\varepsilon$. -/
theorem activeSupport_subset_lowEffortNearMaxSet_of_isRegularData {T δ : ℝ} {c w : ℝ → ℝ}
    (h : IsRegularData T c w) (hδ : 0 < δ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η₀ > 0, ∀ (ηBar : ℝ) (hη : 0 < ηBar), ηBar < η₀ →
      (optControl T δ ηBar c w h.toIsExistenceData hδ hη).activeSupport ⊆
        lowEffortNearMaxSet T δ c w ε :=
  activeSupport_subset_lowEffortNearMaxSet h.toIsExistenceData hδ hε

end Papers.arxiv_2502_06267
