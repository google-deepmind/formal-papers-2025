module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianjun Jin, Huabing Li, "Boundedness and
   norm of certain p-adic Hardy-Littlewood-Pólya-type operators", arXiv:2505.09335 (v7),
   https://arxiv.org/abs/2505.09335. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.LocalField.TateIntegral
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.NumberTheory.Padics.PadicNumbers

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Core Definitions for p-adic Hardy-Littlewood-Pólya-Type Operators

This module sets up the $p$-adic measure-theoretic and operator-theoretic framework for the
paper *Boundedness and norm of certain $p$-adic Hardy-Littlewood-Pólya-type operators*
(`arXiv:2505.09335v7`). Since $\{0\} \subset \mathbb{Q}_p$ has Haar measure zero, integration and
$L^q$ spaces on $\mathbb{Q}_p^* = \mathbb{Q}_p \setminus \{0\}$ agree with those on $\mathbb{Q}_p$
for the normalized additive Haar measure `padicHaar` (`TauCeti.localAddHaar ℚ_[p]`) and its
power-weighted counterparts `weightedPadicMeasure p θ`.

## Main declarations

* `padicHaar`: normalized additive Haar measure on $\mathbb{Q}_p$ giving mass $1$ to $\mathbb{Z}_p$.
* `weightedPadicMeasure`: power-weighted $p$-adic measure $\lvert x \rvert_p^\theta \, dx$ on
  $\mathbb{Q}_p$, mutually absolutely continuous with `padicHaar`.
* `hlpKernel`: the homogeneous kernel
  $k_{\lambda, \mu, \nu}(x, y) = \lvert x \rvert_p^\mu \lvert y \rvert_p^\nu /
  \max\{\lvert x \rvert_p, \lvert y \rvert_p\}^\lambda$ on $\mathbb{Q}_p^* \times \mathbb{Q}_p^*$
  (extended by $0$ when $x = 0$ or $y = 0$).
* `integralOp`, `IsIntegralOpBounded`, `integralOpNorm`: general integral operator with kernel $K$,
  $L^q(\mu_1) \to L^r(\mu_2)$ boundedness (including a.e. fiberwise integrability and $L^r$
  membership), and optimal operator norm.
* `hlpOp`, `IsHlpBounded`, `hlpOpNorm`: the $p$-adic Hardy--Littlewood--Pólya-type operator
  $H_{\lambda, \mu, \nu}$, its $L^q_\alpha \to L^r_\beta$ boundedness, and its operator norm.
* `hlpParamCond`: the arithmetic parameter relations characterizing $L^q_\alpha \to L^r_\beta$
  boundedness for $1 \le q \le r < \infty$.

## Source correspondence

* `HLP-p-adic.tex`, Section 1 (`HLP-p-adic.tex:137-179`: definitions of Haar measure, weighted
  $L^q_\theta$ spaces, $L^\infty$, $H_{\lambda, \mu, \nu}$, and operator norms).
-/

public section

open Filter MeasureTheory Set Topology ValuativeRel
open scoped ENNReal NNReal

namespace Papers.arxiv_2505_09335

/-! ### Normalized p-adic Haar Measure and Weighted Measures -/

section PadicMeasure

variable (p : ℕ) [Fact p.Prime] [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]

/-- The normalized additive Haar measure on $\mathbb{Q}_p$ assigning mass $1$ to $\mathbb{Z}_p$. -/
@[expose] noncomputable def padicHaar : Measure ℚ_[p] := TauCeti.localAddHaar ℚ_[p]

/-- Defining formula for `padicHaar`. -/
theorem padicHaar_def : padicHaar p = TauCeti.localAddHaar ℚ_[p] := rfl

/-- `padicHaar p` is an additive Haar measure on $\mathbb{Q}_p$. -/
instance instIsAddHaarMeasurePadicHaar : (padicHaar p).IsAddHaarMeasure :=
  TauCeti.instIsAddHaarMeasureLocalAddHaar ℚ_[p]

/-- `padicHaar p` is a regular Borel measure on $\mathbb{Q}_p$. -/
instance instRegularPadicHaar : Measure.Regular (padicHaar p) :=
  TauCeti.instRegularLocalAddHaar ℚ_[p]

/-- `padicHaar p` is $\sigma$-finite on $\mathbb{Q}_p$. -/
instance instSigmaFinitePadicHaar : SigmaFinite (padicHaar p) :=
  TauCeti.instSigmaFiniteLocalAddHaar ℚ_[p]

/-- Singletons have `padicHaar p`-measure zero. -/
theorem padicHaar_singleton (x : ℚ_[p]) : padicHaar p {x} = 0 :=
  TauCeti.addHaar_singleton_eq_zero_of_isNonarchimedeanLocalField (padicHaar p) x

/-- `padicHaar p` has no atoms (`NullSingletonClass`). -/
instance instNullSingletonClassPadicHaar : NullSingletonClass (padicHaar p) :=
  ⟨padicHaar_singleton p⟩

/-- `padicHaar p` gives mass $1$ to the valuation ring $\mathcal{O}_{\mathbb{Q}_p}$. -/
@[simp, grind =]
theorem padicHaar_integer : padicHaar p (𝒪[ℚ_[p]] : Set ℚ_[p]) = 1 :=
  TauCeti.localAddHaar_integer ℚ_[p]

/-- `padicHaar p` is a nonzero measure. -/
theorem padicHaar_ne_zero : padicHaar p ≠ 0 := by
  intro h
  have h1 := padicHaar_integer p
  simp [h] at h1

/-- Almost every $x \in \mathbb{Q}_p$ with respect to `padicHaar p` is nonzero. -/
theorem ae_ne_zero_padicHaar : ∀ᵐ x ∂(padicHaar p), x ≠ 0 := by
  rw [ae_iff]
  simp

/-- Restricting `padicHaar p` to $\mathbb{Q}_p^* = \{0\}^c$ recovers `padicHaar p`. -/
theorem padicHaar_restrict_compl_zero :
    (padicHaar p).restrict ({(0 : ℚ_[p])}ᶜ) = padicHaar p :=
  Measure.restrict_eq_self_of_ae_mem (ae_ne_zero_padicHaar p)

/-- The power-weighted $p$-adic measure $\lvert x \rvert_p^\theta \, dx$ on $\mathbb{Q}_p$. -/
@[expose] noncomputable def weightedPadicMeasure (θ : ℝ) : Measure ℚ_[p] :=
  (padicHaar p).withDensity (fun x ↦ ENNReal.ofReal (‖x‖ ^ θ))

/-- Defining formula for `weightedPadicMeasure`. -/
theorem weightedPadicMeasure_def (θ : ℝ) :
    weightedPadicMeasure p θ = (padicHaar p).withDensity (fun x ↦ ENNReal.ofReal (‖x‖ ^ θ)) :=
  rfl

/-- At weight exponent $\theta = 0$, `weightedPadicMeasure p 0` equals `padicHaar p`. -/
@[simp, grind =]
theorem weightedPadicMeasure_zero : weightedPadicMeasure p 0 = padicHaar p := by
  simp [weightedPadicMeasure_def, Real.rpow_zero]

private theorem measurable_norm_rpow (θ : ℝ) : Measurable (fun x : ℚ_[p] ↦ ‖x‖ ^ θ) :=
  continuous_norm.measurable.pow_const θ

private theorem measurable_norm_rpow_ennreal (θ : ℝ) :
    Measurable (fun x : ℚ_[p] ↦ ENNReal.ofReal (‖x‖ ^ θ)) :=
  (measurable_norm_rpow p θ).ennreal_ofReal

/-- `weightedPadicMeasure p θ` is $\sigma$-finite for every $\theta \in \mathbb{R}$. -/
instance instSigmaFiniteWeightedPadicMeasure (θ : ℝ) :
    SigmaFinite (weightedPadicMeasure p θ) := by
  rw [weightedPadicMeasure_def]
  exact SigmaFinite.withDensity_ofReal _

/-- `weightedPadicMeasure p θ` is absolutely continuous with respect to `padicHaar p`. -/
theorem weightedPadicMeasure_absolutelyContinuous (θ : ℝ) :
    weightedPadicMeasure p θ ≪ padicHaar p :=
  withDensity_absolutelyContinuous _ _

/-- `padicHaar p` is absolutely continuous with respect to `weightedPadicMeasure p θ`. -/
theorem padicHaar_absolutelyContinuous_weightedPadicMeasure (θ : ℝ) :
    padicHaar p ≪ weightedPadicMeasure p θ := by
  refine withDensity_absolutelyContinuous' (measurable_norm_rpow_ennreal p θ).aemeasurable ?_
  filter_upwards [ae_ne_zero_padicHaar p] with x hx
  exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (norm_pos_iff.mpr hx) θ)).ne'

/-- Singletons have `weightedPadicMeasure p θ`-measure zero. -/
theorem weightedPadicMeasure_singleton (θ : ℝ) (x : ℚ_[p]) :
    weightedPadicMeasure p θ {x} = 0 :=
  weightedPadicMeasure_absolutelyContinuous p θ (padicHaar_singleton p x)

/-- `weightedPadicMeasure p θ` has no atoms (`NullSingletonClass`). -/
instance instNullSingletonClassWeightedPadicMeasure (θ : ℝ) :
    NullSingletonClass (weightedPadicMeasure p θ) :=
  ⟨weightedPadicMeasure_singleton p θ⟩

/-- `weightedPadicMeasure p θ` is a nonzero measure for every $\theta \in \mathbb{R}$. -/
theorem weightedPadicMeasure_ne_zero (θ : ℝ) : weightedPadicMeasure p θ ≠ 0 := by
  intro h
  have h0 : weightedPadicMeasure p θ (𝒪[ℚ_[p]] : Set ℚ_[p]) = 0 := by simp [h]
  have h1 := padicHaar_absolutelyContinuous_weightedPadicMeasure p θ h0
  rw [padicHaar_integer] at h1
  exact one_ne_zero h1

/-- Almost every $x \in \mathbb{Q}_p$ with respect to `weightedPadicMeasure p θ` is nonzero. -/
theorem ae_ne_zero_weightedPadicMeasure (θ : ℝ) :
    ∀ᵐ x ∂(weightedPadicMeasure p θ), x ≠ 0 :=
  weightedPadicMeasure_absolutelyContinuous p θ (ae_ne_zero_padicHaar p)

/-- Restricting `weightedPadicMeasure p θ` to $\mathbb{Q}_p^*$ recovers
`weightedPadicMeasure p θ`. -/
theorem weightedPadicMeasure_restrict_compl_zero (θ : ℝ) :
    (weightedPadicMeasure p θ).restrict ({(0 : ℚ_[p])}ᶜ) = weightedPadicMeasure p θ :=
  Measure.restrict_eq_self_of_ae_mem (ae_ne_zero_weightedPadicMeasure p θ)

/-- Guarding the weight by $0$ at $x = 0$ defines the exact same measure `weightedPadicMeasure`. -/
theorem weightedPadicMeasure_eq_withDensity_ite (θ : ℝ) :
    weightedPadicMeasure p θ =
      (padicHaar p).withDensity (fun x ↦
        ENNReal.ofReal (by classical exact if x = 0 then 0 else ‖x‖ ^ θ)) := by
  rw [weightedPadicMeasure_def]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_ne_zero_padicHaar p] with x hx
  simp [hx]

/-- Measure of a measurable set under `weightedPadicMeasure p θ`. -/
theorem weightedPadicMeasure_apply (θ : ℝ) {s : Set ℚ_[p]} (hs : MeasurableSet s) :
    weightedPadicMeasure p θ s = ∫⁻ x in s, ENNReal.ofReal (‖x‖ ^ θ) ∂(padicHaar p) :=
  withDensity_apply _ hs

/-- A.e. strong measurability with respect to `weightedPadicMeasure p θ` agrees with
`padicHaar p`. -/
theorem aestronglyMeasurable_weightedPadicMeasure_iff {E : Type*} [TopologicalSpace E]
    (θ : ℝ) {f : ℚ_[p] → E} :
    AEStronglyMeasurable f (weightedPadicMeasure p θ) ↔ AEStronglyMeasurable f (padicHaar p) :=
  ⟨fun h ↦ h.mono_ac (padicHaar_absolutelyContinuous_weightedPadicMeasure p θ),
   fun h ↦ h.mono_ac (weightedPadicMeasure_absolutelyContinuous p θ)⟩

/-- A.e. equivalence for `weightedPadicMeasure p θ` agrees with `padicHaar p`. -/
theorem ae_weightedPadicMeasure_iff (θ : ℝ) {P : ℚ_[p] → Prop} :
    (∀ᵐ x ∂(weightedPadicMeasure p θ), P x) ↔ ∀ᵐ x ∂(padicHaar p), P x :=
  ⟨fun h ↦ padicHaar_absolutelyContinuous_weightedPadicMeasure p θ h,
   fun h ↦ weightedPadicMeasure_absolutelyContinuous p θ h⟩

/-- The $L^\infty$ seminorm with respect to `weightedPadicMeasure p θ` equals that with respect to
`padicHaar p` for all $\theta \in \mathbb{R}$. -/
theorem eLpNorm_top_weightedPadicMeasure (θ : ℝ) {E : Type*} [TopologicalSpace E] [ENorm E]
    {f : ℚ_[p] → E} :
    eLpNorm f ∞ (weightedPadicMeasure p θ) = eLpNorm f ∞ (padicHaar p) := by
  by_cases hf : AEStronglyMeasurable f (padicHaar p)
  · have hfθ : AEStronglyMeasurable f (weightedPadicMeasure p θ) :=
      (aestronglyMeasurable_weightedPadicMeasure_iff p θ).mpr hf
    rw [eLpNorm_exponent_top hfθ, eLpNorm_exponent_top hf,
      eLpNormEssSup_eq_essSup_eNorm, eLpNormEssSup_eq_essSup_eNorm]
    refine le_antisymm ?_ ?_
    · exact essSup_le_of_ae_le _
        (weightedPadicMeasure_absolutelyContinuous p θ (ENNReal.ae_le_essSup _))
    · exact essSup_le_of_ae_le _
        (padicHaar_absolutelyContinuous_weightedPadicMeasure p θ (ENNReal.ae_le_essSup _))
  · have hfθ : ¬ AEStronglyMeasurable f (weightedPadicMeasure p θ) :=
      fun h ↦ hf ((aestronglyMeasurable_weightedPadicMeasure_iff p θ).mp h)
    rw [eLpNorm_of_not_aestronglyMeasurable hfθ, eLpNorm_of_not_aestronglyMeasurable hf]

/-- Membership in $L^\infty$ with respect to `weightedPadicMeasure p θ` agrees with $L^\infty$
with respect to `padicHaar p`. -/
theorem memLp_top_weightedPadicMeasure_iff (θ : ℝ) {E : Type*} [TopologicalSpace E] [ENorm E]
    {f : ℚ_[p] → E} :
    MemLp f ∞ (weightedPadicMeasure p θ) ↔ MemLp f ∞ (padicHaar p) := by
  simp only [memLp_iff, eLpNorm_top_weightedPadicMeasure]

/-- Lebesgue integral with respect to `weightedPadicMeasure p θ`. -/
theorem lintegral_weightedPadicMeasure (θ : ℝ) {g : ℚ_[p] → ℝ≥0∞}
    (hg : AEMeasurable g (padicHaar p)) :
    ∫⁻ x, g x ∂(weightedPadicMeasure p θ) =
      ∫⁻ x, ENNReal.ofReal (‖x‖ ^ θ) * g x ∂(padicHaar p) := by
  rw [weightedPadicMeasure_def]
  exact lintegral_withDensity_eq_lintegral_mul₀
    (measurable_norm_rpow_ennreal p θ).aemeasurable hg

/-- Explicit formula for the $L^q_\theta$ seminorm ($0 < q < \infty$) in terms of `padicHaar p`. -/
theorem eLpNorm_weightedPadicMeasure_eq (θ : ℝ) {q : ℝ≥0∞} (hq0 : q ≠ 0) (hq_top : q ≠ ∞)
    {f : ℚ_[p] → ℝ} (hf : AEStronglyMeasurable f (padicHaar p)) :
    eLpNorm f q (weightedPadicMeasure p θ) =
      (∫⁻ x, ENNReal.ofReal (‖x‖ ^ θ) * ‖f x‖ₑ ^ q.toReal ∂(padicHaar p)) ^ (1 / q.toReal) := by
  have hfθ : AEStronglyMeasurable f (weightedPadicMeasure p θ) :=
    (aestronglyMeasurable_weightedPadicMeasure_iff p θ).mpr hf
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top hfθ,
    lintegral_weightedPadicMeasure p θ (hf.eNorm.pow_const q.toReal)]

/-- Characterization of $f \in L^q_\theta$ for $0 < q < \infty$. -/
theorem memLp_weightedPadicMeasure_iff (θ : ℝ) {q : ℝ≥0∞} (hq0 : q ≠ 0) (hq_top : q ≠ ∞)
    {f : ℚ_[p] → ℝ} :
    MemLp f q (weightedPadicMeasure p θ) ↔
      AEStronglyMeasurable f (padicHaar p) ∧
        ∫⁻ x, ENNReal.ofReal (‖x‖ ^ θ) * ‖f x‖ₑ ^ q.toReal ∂(padicHaar p) < ∞ := by
  constructor
  · intro hf
    have hf_haar : AEStronglyMeasurable f (padicHaar p) :=
      (aestronglyMeasurable_weightedPadicMeasure_iff p θ).mp hf.aestronglyMeasurable
    refine ⟨hf_haar, ?_⟩
    have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
    have hlt := hf.eLpNorm_lt_top
    rw [eLpNorm_weightedPadicMeasure_eq p θ hq0 hq_top hf_haar] at hlt
    have hpow := ENNReal.rpow_lt_top_of_nonneg hq_pos.le hlt.ne
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one] at hpow
  · rintro ⟨hf_haar, hlt⟩
    rw [memLp_iff, eLpNorm_weightedPadicMeasure_eq p θ hq0 hq_top hf_haar]
    exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr ENNReal.toReal_nonneg) hlt.ne

/-- Integrability with respect to `weightedPadicMeasure p θ` in terms of `padicHaar p`. -/
theorem integrable_weightedPadicMeasure_iff (θ : ℝ) {f : ℚ_[p] → ℝ} :
    Integrable f (weightedPadicMeasure p θ) ↔
      Integrable (fun x ↦ ‖x‖ ^ θ * f x) (padicHaar p) := by
  let w : ℚ_[p] → ℝ≥0 := fun x ↦ (‖x‖ ^ θ).toNNReal
  have hw_meas : Measurable w := (measurable_norm_rpow p θ).real_toNNReal
  have hw_eq : (fun x ↦ (w x : ℝ≥0∞)) = fun x ↦ ENNReal.ofReal (‖x‖ ^ θ) := rfl
  have hsmul : (fun x ↦ (w x : ℝ) * f x) = fun x ↦ ‖x‖ ^ θ * f x := by
    ext x
    simp [w, Real.coe_toNNReal _ (Real.rpow_nonneg (norm_nonneg x) θ)]
  rw [weightedPadicMeasure_def, ← hw_eq, integrable_withDensity_iff_integrable_smul hw_meas]
  simp only [NNReal.smul_def, smul_eq_mul, hsmul]

/-- Bochner integral with respect to `weightedPadicMeasure p θ`. -/
theorem integral_weightedPadicMeasure (θ : ℝ) (f : ℚ_[p] → ℝ) :
    ∫ x, f x ∂(weightedPadicMeasure p θ) = ∫ x, ‖x‖ ^ θ * f x ∂(padicHaar p) := by
  let w : ℚ_[p] → ℝ≥0 := fun x ↦ (‖x‖ ^ θ).toNNReal
  have hw_meas : Measurable w := (measurable_norm_rpow p θ).real_toNNReal
  have hw_eq : (fun x ↦ (w x : ℝ≥0∞)) = fun x ↦ ENNReal.ofReal (‖x‖ ^ θ) := rfl
  have hsmul : (fun x ↦ (w x : ℝ) * f x) = fun x ↦ ‖x‖ ^ θ * f x := by
    ext x
    simp [w, Real.coe_toNNReal _ (Real.rpow_nonneg (norm_nonneg x) θ)]
  rw [weightedPadicMeasure_def, ← hw_eq, integral_withDensity_eq_integral_smul hw_meas]
  simp only [NNReal.smul_def, smul_eq_mul, hsmul]

end PadicMeasure

/-! ### The p-adic Hardy-Littlewood-Pólya Kernel -/

section HlpKernel

variable {p : ℕ} [Fact p.Prime]

/-- The $p$-adic Hardy--Littlewood--Pólya-type kernel
$k_{\lambda, \mu, \nu}(x, y) = \lvert x \rvert_p^\mu \lvert y \rvert_p^\nu /
\max\{\lvert x \rvert_p, \lvert y \rvert_p\}^\lambda$ for $x, y \in \mathbb{Q}_p^*$,
guarded by $0$ when $x = 0$ or $y = 0$. -/
@[expose] noncomputable def hlpKernel (lam mu nu : ℝ) (x y : ℚ_[p]) : ℝ :=
  by classical exact if x = 0 ∨ y = 0 then 0 else ‖x‖ ^ mu * ‖y‖ ^ nu / (max ‖x‖ ‖y‖) ^ lam

/-- Defining formula for `hlpKernel`. -/
theorem hlpKernel_def (lam mu nu : ℝ) (x y : ℚ_[p]) :
    hlpKernel (p := p) lam mu nu x y =
      by classical exact
        if x = 0 ∨ y = 0 then 0 else ‖x‖ ^ mu * ‖y‖ ^ nu / (max ‖x‖ ‖y‖) ^ lam :=
  rfl

/-- `hlpKernel` vanishes when its first argument is zero. -/
@[simp, grind =]
theorem hlpKernel_zero_left (lam mu nu : ℝ) (y : ℚ_[p]) :
    hlpKernel (p := p) lam mu nu 0 y = 0 := by
  simp [hlpKernel_def]

/-- `hlpKernel` vanishes when its second argument is zero. -/
@[simp, grind =]
theorem hlpKernel_zero_right (lam mu nu : ℝ) (x : ℚ_[p]) :
    hlpKernel (p := p) lam mu nu x 0 = 0 := by
  simp [hlpKernel_def]

/-- Explicit formula for `hlpKernel` on nonzero $p$-adic numbers $x, y \in \mathbb{Q}_p^*$. -/
theorem hlpKernel_of_ne_zero {lam mu nu : ℝ} {x y : ℚ_[p]} (hx : x ≠ 0) (hy : y ≠ 0) :
    hlpKernel lam mu nu x y = ‖x‖ ^ mu * ‖y‖ ^ nu / (max ‖x‖ ‖y‖) ^ lam := by
  rw [hlpKernel_def]
  simp [hx, hy]

/-- `hlpKernel` is everywhere nonnegative. -/
theorem hlpKernel_nonneg (lam mu nu : ℝ) (x y : ℚ_[p]) :
    0 ≤ hlpKernel (p := p) lam mu nu x y := by
  rw [hlpKernel_def]
  split_ifs
  · exact le_rfl
  · positivity

/-- `hlpKernel` is strictly positive on $\mathbb{Q}_p^* \times \mathbb{Q}_p^*$. -/
theorem hlpKernel_pos {lam mu nu : ℝ} {x y : ℚ_[p]} (hx : x ≠ 0) (hy : y ≠ 0) :
    0 < hlpKernel lam mu nu x y := by
  rw [hlpKernel_of_ne_zero hx hy]
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hy0 : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hmax : 0 < max ‖x‖ ‖y‖ := lt_sup_iff.mpr (Or.inl hx0)
  positivity

/-- Swapping the arguments of `hlpKernel` exchanges $\mu$ and $\nu$. -/
theorem hlpKernel_swap (lam mu nu : ℝ) (x y : ℚ_[p]) :
    hlpKernel (p := p) lam mu nu x y = hlpKernel (p := p) lam nu mu y x := by
  classical
  rw [hlpKernel_def, hlpKernel_def]
  by_cases h : x = 0 ∨ y = 0
  · have h' : y = 0 ∨ x = 0 := h.symm
    simp [h, h']
  · have h' : ¬ (y = 0 ∨ x = 0) := fun h0 ↦ h h0.symm
    simp only [h, h', ↓reduceIte, max_comm ‖x‖ ‖y‖, mul_comm (‖x‖ ^ mu)]

/-- Simplification of `hlpKernel` when $0 < \lvert x \rvert_p \le \lvert y \rvert_p$. -/
theorem hlpKernel_of_norm_le {lam mu nu : ℝ} {x y : ℚ_[p]} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : ‖x‖ ≤ ‖y‖) :
    hlpKernel lam mu nu x y = ‖x‖ ^ mu * ‖y‖ ^ (nu - lam) := by
  have hy0 : 0 < ‖y‖ := norm_pos_iff.mpr hy
  rw [hlpKernel_of_ne_zero hx hy, max_eq_right hxy, div_eq_mul_inv, mul_assoc,
    ← Real.rpow_neg hy0.le, ← Real.rpow_add hy0, sub_eq_add_neg]

/-- Simplification of `hlpKernel` when $0 < \lvert y \rvert_p \le \lvert x \rvert_p$. -/
theorem hlpKernel_of_norm_ge {lam mu nu : ℝ} {x y : ℚ_[p]} (hx : x ≠ 0) (hy : y ≠ 0)
    (hyx : ‖y‖ ≤ ‖x‖) :
    hlpKernel lam mu nu x y = ‖x‖ ^ (mu - lam) * ‖y‖ ^ nu := by
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [hlpKernel_of_ne_zero hx hy, max_eq_left hyx, div_eq_mul_inv, mul_right_comm,
    ← Real.rpow_neg hx0.le, ← Real.rpow_add hx0, sub_eq_add_neg]

/-- Scaling homogeneity of `hlpKernel`: for $a \in \mathbb{Q}_p^*$,
$k_{\lambda, \mu, \nu}(ax, ay) = \lvert a \rvert_p^{\mu + \nu - \lambda}
k_{\lambda, \mu, \nu}(x, y)$. -/
theorem hlpKernel_mul_left {lam mu nu : ℝ} {a x y : ℚ_[p]} (ha : a ≠ 0) :
    hlpKernel lam mu nu (a * x) (a * y) =
      ‖a‖ ^ (mu + nu - lam) * hlpKernel lam mu nu x y := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  have ha0 : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hy0 : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hmax : 0 < max ‖x‖ ‖y‖ := lt_sup_iff.mpr (Or.inl hx0)
  rw [hlpKernel_of_ne_zero (mul_ne_zero ha hx) (mul_ne_zero ha hy), hlpKernel_of_ne_zero hx hy]
  simp only [norm_mul, ← mul_max_of_nonneg _ _ ha0.le,
    Real.mul_rpow ha0.le hx0.le, Real.mul_rpow ha0.le hy0.le, Real.mul_rpow ha0.le hmax.le]
  rw [sub_eq_add_neg, Real.rpow_add ha0, Real.rpow_add ha0, Real.rpow_neg ha0.le]
  have hden : ‖a‖ ^ lam ≠ 0 := (Real.rpow_pos_of_pos ha0 lam).ne'
  field_simp

/-- Raising `hlpKernel` to a positive power $c > 0$ scales the parameters by $c$. -/
theorem hlpKernel_rpow {lam mu nu c : ℝ} (hc : 0 < c) (x y : ℚ_[p]) :
    (hlpKernel (p := p) lam mu nu x y) ^ c =
      hlpKernel (p := p) (c * lam) (c * mu) (c * nu) x y := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Real.zero_rpow hc.ne']
  rcases eq_or_ne y 0 with rfl | hy
  · simp [Real.zero_rpow hc.ne']
  have hx0 : 0 ≤ ‖x‖ := norm_nonneg x
  have hy0 : 0 ≤ ‖y‖ := norm_nonneg y
  have hmax : 0 ≤ max ‖x‖ ‖y‖ := le_max_iff.mpr (Or.inl hx0)
  rw [hlpKernel_of_ne_zero hx hy, hlpKernel_of_ne_zero hx hy,
    Real.div_rpow (mul_nonneg (Real.rpow_nonneg hx0 mu) (Real.rpow_nonneg hy0 nu))
      (Real.rpow_nonneg hmax lam),
    Real.mul_rpow (Real.rpow_nonneg hx0 mu) (Real.rpow_nonneg hy0 nu),
    ← Real.rpow_mul hx0, ← Real.rpow_mul hy0, ← Real.rpow_mul hmax,
    mul_comm mu c, mul_comm nu c, mul_comm lam c]

section Measurability

variable [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]

/-- Joint Borel measurability of `hlpKernel lam mu nu` on $\mathbb{Q}_p \times \mathbb{Q}_p$. -/
theorem measurable_hlpKernel (lam mu nu : ℝ) :
    Measurable (Function.uncurry (hlpKernel (p := p) lam mu nu)) := by
  classical
  have hS : MeasurableSet {z : ℚ_[p] × ℚ_[p] | z.1 = 0 ∨ z.2 = 0} :=
    ((measurableSet_singleton (0 : ℚ_[p])).preimage measurable_fst).union
      ((measurableSet_singleton (0 : ℚ_[p])).preimage measurable_snd)
  have hnum : Measurable (fun z : ℚ_[p] × ℚ_[p] ↦ ‖z.1‖ ^ mu * ‖z.2‖ ^ nu) :=
    ((continuous_norm.measurable.comp measurable_fst).pow_const mu).mul
      ((continuous_norm.measurable.comp measurable_snd).pow_const nu)
  have hden : Measurable (fun z : ℚ_[p] × ℚ_[p] ↦ (max ‖z.1‖ ‖z.2‖) ^ lam) :=
    ((continuous_norm.measurable.comp measurable_fst).max
      (continuous_norm.measurable.comp measurable_snd)).pow_const lam
  have heq : Function.uncurry (hlpKernel (p := p) lam mu nu) =
      fun z : ℚ_[p] × ℚ_[p] ↦
        if z ∈ {z : ℚ_[p] × ℚ_[p] | z.1 = 0 ∨ z.2 = 0} then 0
        else ‖z.1‖ ^ mu * ‖z.2‖ ^ nu / (max ‖z.1‖ ‖z.2‖) ^ lam := by
    ext ⟨x, y⟩
    simp only [Function.uncurry_apply_pair, hlpKernel_def, mem_ofPred_eq]
  rw [heq]
  exact Measurable.ite hS measurable_const (hnum.div hden)

/-- Measurability of `hlpKernel` in its first argument. -/
theorem measurable_hlpKernel_left (lam mu nu : ℝ) (y : ℚ_[p]) :
    Measurable (fun x ↦ hlpKernel (p := p) lam mu nu x y) :=
  (measurable_hlpKernel lam mu nu).comp (measurable_prodMk_right (y := y))

/-- Measurability of `hlpKernel` in its second argument. -/
theorem measurable_hlpKernel_right (lam mu nu : ℝ) (x : ℚ_[p]) :
    Measurable (hlpKernel (p := p) lam mu nu x) :=
  (measurable_hlpKernel lam mu nu).comp (measurable_prodMk_left (x := x))

/-- Joint a.e. strong measurability of `hlpKernel` for any product measure on
$\mathbb{Q}_p \times \mathbb{Q}_p$. -/
theorem aestronglyMeasurable_hlpKernel (lam mu nu : ℝ) (μ₁ μ₂ : Measure ℚ_[p]) :
    AEStronglyMeasurable (Function.uncurry (hlpKernel (p := p) lam mu nu)) (μ₁.prod μ₂) :=
  (measurable_hlpKernel lam mu nu).aestronglyMeasurable

end Measurability

end HlpKernel

/-! ### General p-adic Integral Operators, Boundedness, and Operator Norms -/

section IntegralOperator

variable {p : ℕ} [Fact p.Prime] [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]

/-- General $p$-adic integral operator $T_K f(y) = \int_{\mathbb{Q}_p^*} K(x, y) f(x)\,dx$,
integrated with respect to `padicHaar p`. -/
@[expose] noncomputable def integralOp (K : ℚ_[p] → ℚ_[p] → ℝ) (f : ℚ_[p] → ℝ) (y : ℚ_[p]) : ℝ :=
  ∫ x, K x y * f x ∂(padicHaar p)

/-- Defining formula for `integralOp`. -/
theorem integralOp_def (K : ℚ_[p] → ℚ_[p] → ℝ) (f : ℚ_[p] → ℝ) (y : ℚ_[p]) :
    integralOp K f y = ∫ x, K x y * f x ∂(padicHaar p) :=
  rfl

/-- Scalar homogeneity of `integralOp`. -/
theorem integralOp_const_mul (K : ℚ_[p] → ℚ_[p] → ℝ) (c : ℝ) (f : ℚ_[p] → ℝ) (y : ℚ_[p]) :
    integralOp K (fun x ↦ c * f x) y = c * integralOp K f y := by
  simp only [integralOp_def, mul_left_comm (K _ y) c, integral_const_mul]

/-- A.e. congruence of `integralOp` in the input function $f$. -/
theorem integralOp_congr_ae (K : ℚ_[p] → ℚ_[p] → ℝ) {f g : ℚ_[p] → ℝ}
    (h : f =ᵐ[padicHaar p] g) (y : ℚ_[p]) :
    integralOp K f y = integralOp K g y := by
  refine integral_congr_ae ?_
  filter_upwards [h] with x hx
  rw [hx]

/-- Boundedness of the integral operator `integralOp K` from $L^q(\mu_1)$ to $L^r(\mu_2)$:
every $f \in L^q(\mu_1)$ yields a Haar-integrable kernel slice for $\mu_2$-a.e. $y$, produces
`integralOp K f ∈ L^r(\mu_2)`, and obeys a uniform $L^q(\mu_1) \to L^r(\mu_2)$ estimate. -/
@[expose] def IsIntegralOpBounded (K : ℚ_[p] → ℚ_[p] → ℝ) (q r : ℝ≥0∞)
    (μ₁ μ₂ : Measure ℚ_[p]) : Prop :=
  (∀ f : ℚ_[p] → ℝ, MemLp f q μ₁ →
    (∀ᵐ y ∂μ₂, Integrable (fun x ↦ K x y * f x) (padicHaar p)) ∧
    MemLp (integralOp K f) r μ₂) ∧
  ∃ C : ℝ, 0 ≤ C ∧ ∀ f : ℚ_[p] → ℝ, MemLp f q μ₁ →
    eLpNorm (integralOp K f) r μ₂ ≤ ENNReal.ofReal C * eLpNorm f q μ₁

/-- Defining formula for `IsIntegralOpBounded`. -/
theorem isIntegralOpBounded_def (K : ℚ_[p] → ℚ_[p] → ℝ) (q r : ℝ≥0∞)
    (μ₁ μ₂ : Measure ℚ_[p]) :
    IsIntegralOpBounded K q r μ₁ μ₂ =
      ((∀ f : ℚ_[p] → ℝ, MemLp f q μ₁ →
        (∀ᵐ y ∂μ₂, Integrable (fun x ↦ K x y * f x) (padicHaar p)) ∧
        MemLp (integralOp K f) r μ₂) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ f : ℚ_[p] → ℝ, MemLp f q μ₁ →
        eLpNorm (integralOp K f) r μ₂ ≤ ENNReal.ofReal C * eLpNorm f q μ₁) :=
  rfl

/-- Constructor for `IsIntegralOpBounded` deriving $L^r(\mu_2)$ membership from the uniform
`eLpNorm` bound. -/
theorem IsIntegralOpBounded.mk' {K : ℚ_[p] → ℚ_[p] → ℝ} {q r : ℝ≥0∞} {μ₁ μ₂ : Measure ℚ_[p]}
    {C : ℝ} (hC : 0 ≤ C)
    (hInt : ∀ f : ℚ_[p] → ℝ, MemLp f q μ₁ →
      ∀ᵐ y ∂μ₂, Integrable (fun x ↦ K x y * f x) (padicHaar p))
    (hBound : ∀ f : ℚ_[p] → ℝ, MemLp f q μ₁ →
      eLpNorm (integralOp K f) r μ₂ ≤ ENNReal.ofReal C * eLpNorm f q μ₁) :
    IsIntegralOpBounded K q r μ₁ μ₂ := by
  refine ⟨fun f hf ↦ ⟨hInt f hf, ?_⟩, C, hC, hBound⟩
  rw [memLp_iff]
  exact (hBound f hf).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)

/-- Fiberwise a.e. integrability extracted from `IsIntegralOpBounded`. -/
theorem IsIntegralOpBounded.ae_integrable {K : ℚ_[p] → ℚ_[p] → ℝ} {q r : ℝ≥0∞}
    {μ₁ μ₂ : Measure ℚ_[p]} (hB : IsIntegralOpBounded K q r μ₁ μ₂)
    {f : ℚ_[p] → ℝ} (hf : MemLp f q μ₁) :
    ∀ᵐ y ∂μ₂, Integrable (fun x ↦ K x y * f x) (padicHaar p) :=
  (hB.1 f hf).1

/-- $L^r(\mu_2)$ membership extracted from `IsIntegralOpBounded`. -/
theorem IsIntegralOpBounded.memLp {K : ℚ_[p] → ℚ_[p] → ℝ} {q r : ℝ≥0∞}
    {μ₁ μ₂ : Measure ℚ_[p]} (hB : IsIntegralOpBounded K q r μ₁ μ₂)
    {f : ℚ_[p] → ℝ} (hf : MemLp f q μ₁) :
    MemLp (integralOp K f) r μ₂ :=
  (hB.1 f hf).2

/-- Operator norm of `integralOp K` from $L^q(\mu_1)$ to $L^r(\mu_2)$, defined as the infimum
of all admissible constants $C \ge 0$ in the $L^q(\mu_1) \to L^r(\mu_2)$ bound. -/
@[expose] noncomputable def integralOpNorm (K : ℚ_[p] → ℚ_[p] → ℝ) (q r : ℝ≥0∞)
    (μ₁ μ₂ : Measure ℚ_[p]) : ℝ :=
  sInf {C : ℝ | 0 ≤ C ∧ ∀ f : ℚ_[p] → ℝ, MemLp f q μ₁ →
    eLpNorm (integralOp K f) r μ₂ ≤ ENNReal.ofReal C * eLpNorm f q μ₁}

/-- Defining formula for `integralOpNorm`. -/
theorem integralOpNorm_def (K : ℚ_[p] → ℚ_[p] → ℝ) (q r : ℝ≥0∞)
    (μ₁ μ₂ : Measure ℚ_[p]) :
    integralOpNorm K q r μ₁ μ₂ =
      sInf {C : ℝ | 0 ≤ C ∧ ∀ f : ℚ_[p] → ℝ, MemLp f q μ₁ →
        eLpNorm (integralOp K f) r μ₂ ≤ ENNReal.ofReal C * eLpNorm f q μ₁} :=
  rfl

/-- `integralOpNorm` is always nonnegative. -/
theorem integralOpNorm_nonneg (K : ℚ_[p] → ℚ_[p] → ℝ) (q r : ℝ≥0∞)
    (μ₁ μ₂ : Measure ℚ_[p]) :
    0 ≤ integralOpNorm K q r μ₁ μ₂ :=
  Real.sInf_nonneg fun _ h ↦ h.1

/-- Any admissible bound $C \ge 0$ is an upper bound for `integralOpNorm`. -/
theorem integralOpNorm_le_of_bound {K : ℚ_[p] → ℚ_[p] → ℝ} {q r : ℝ≥0∞}
    {μ₁ μ₂ : Measure ℚ_[p]} {C : ℝ} (hC : 0 ≤ C)
    (hBound : ∀ f : ℚ_[p] → ℝ, MemLp f q μ₁ →
      eLpNorm (integralOp K f) r μ₂ ≤ ENNReal.ofReal C * eLpNorm f q μ₁) :
    integralOpNorm K q r μ₁ μ₂ ≤ C :=
  csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hC, hBound⟩

/-- Optimal norm inequality: when `integralOp K` is bounded from $L^q(\mu_1)$ to $L^r(\mu_2)$,
`integralOpNorm K q r μ₁ μ₂` is itself an admissible constant. -/
theorem eLpNorm_integralOp_le_integralOpNorm {K : ℚ_[p] → ℚ_[p] → ℝ} {q r : ℝ≥0∞}
    {μ₁ μ₂ : Measure ℚ_[p]} (hB : IsIntegralOpBounded K q r μ₁ μ₂)
    {f : ℚ_[p] → ℝ} (hf : MemLp f q μ₁) :
    eLpNorm (integralOp K f) r μ₂ ≤
      ENNReal.ofReal (integralOpNorm K q r μ₁ μ₂) * eLpNorm f q μ₁ := by
  obtain ⟨C₀, hC₀, hBound₀⟩ := hB.2
  rcases eq_or_ne (eLpNorm f q μ₁) 0 with h0 | hne
  · have hle := hBound₀ f hf
    rw [h0, mul_zero, nonpos_iff_eq_zero] at hle
    simp [hle, h0]
  · set N := integralOpNorm K q r μ₁ μ₂
    have hS_ne : ({C : ℝ | 0 ≤ C ∧ ∀ g : ℚ_[p] → ℝ, MemLp g q μ₁ →
        eLpNorm (integralOp K g) r μ₂ ≤ ENNReal.ofReal C * eLpNorm g q μ₁}).Nonempty :=
      ⟨C₀, hC₀, hBound₀⟩
    have hbound_eps : ∀ ε : ℝ, 0 < ε →
        eLpNorm (integralOp K f) r μ₂ ≤ ENNReal.ofReal (N + ε) * eLpNorm f q μ₁ := by
      intro ε hε
      obtain ⟨C, hC, hCN⟩ := exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right N hε)
      refine (hC.2 f hf).trans ?_
      have hof : ENNReal.ofReal C ≤ ENNReal.ofReal (N + ε) := ENNReal.ofReal_le_ofReal hCN.le
      gcongr
    have htend : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal (N + ε) * eLpNorm f q μ₁)
        (𝓝[>] (0 : ℝ)) (𝓝 (ENNReal.ofReal N * eLpNorm f q μ₁)) := by
      refine ENNReal.Tendsto.mul_const ?_ (Or.inr hf.eLpNorm_lt_top.ne)
      have hadd : Tendsto (fun ε : ℝ ↦ N + ε) (𝓝[>] (0 : ℝ)) (𝓝 N) := by
        simpa using (tendsto_const_nhds.add
          (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))).mono_left nhdsWithin_le_nhds
      exact (ENNReal.continuous_ofReal.tendsto N).comp hadd
    exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun _ hε ↦ hbound_eps _ hε)

/-- Lower bound on `integralOpNorm` from a single nonzero test function $f \in L^q(\mu_1)$. -/
theorem le_integralOpNorm_of_witness {K : ℚ_[p] → ℚ_[p] → ℝ} {q r : ℝ≥0∞}
    {μ₁ μ₂ : Measure ℚ_[p]} (hB : IsIntegralOpBounded K q r μ₁ μ₂)
    {f : ℚ_[p] → ℝ} (hf : MemLp f q μ₁) (hf_ne : eLpNorm f q μ₁ ≠ 0) {c : ℝ}
    (hc : ENNReal.ofReal c * eLpNorm f q μ₁ ≤ eLpNorm (integralOp K f) r μ₂) :
    c ≤ integralOpNorm K q r μ₁ μ₂ := by
  obtain ⟨C₀, hC₀, hBound₀⟩ := hB.2
  refine le_csInf ⟨C₀, hC₀, hBound₀⟩ ?_
  rintro C ⟨hC, hBound⟩
  have hmul : ENNReal.ofReal c * eLpNorm f q μ₁ ≤ ENNReal.ofReal C * eLpNorm f q μ₁ :=
    hc.trans (hBound f hf)
  have hofReal : ENNReal.ofReal c ≤ ENNReal.ofReal C :=
    (ENNReal.mul_le_mul_iff_left hf_ne hf.eLpNorm_lt_top.ne).mp hmul
  exact (ENNReal.ofReal_le_ofReal_iff hC).mp hofReal

/-- Lower bound on `integralOpNorm` from an approximating family of test functions. -/
theorem le_integralOpNorm_of_forall_lt {K : ℚ_[p] → ℚ_[p] → ℝ} {q r : ℝ≥0∞}
    {μ₁ μ₂ : Measure ℚ_[p]} (hB : IsIntegralOpBounded K q r μ₁ μ₂) {C : ℝ}
    (h : ∀ c < C, ∃ f : ℚ_[p] → ℝ, MemLp f q μ₁ ∧ eLpNorm f q μ₁ ≠ 0 ∧
      ENNReal.ofReal c * eLpNorm f q μ₁ ≤ eLpNorm (integralOp K f) r μ₂) :
    C ≤ integralOpNorm K q r μ₁ μ₂ := by
  refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
  obtain ⟨f, hf, hf_ne, hle⟩ := h c hc
  exact le_integralOpNorm_of_witness hB hf hf_ne hle

omit [BorelSpace ℚ_[p]] in
private theorem eLpNorm_abs_of_aestronglyMeasurable {q : ℝ≥0∞} {μ : Measure ℚ_[p]}
    {f : ℚ_[p] → ℝ} (hf : AEStronglyMeasurable f μ) :
    eLpNorm (fun x ↦ |f x|) q μ = eLpNorm f q μ := by
  simpa only [Real.norm_eq_abs] using eLpNorm_norm f hf

omit [BorelSpace ℚ_[p]] in
private theorem memLp_abs_of_memLp {q : ℝ≥0∞} {μ : Measure ℚ_[p]}
    {f : ℚ_[p] → ℝ} (hf : MemLp f q μ) :
    MemLp (fun x ↦ |f x|) q μ := by
  rw [memLp_iff, eLpNorm_abs_of_aestronglyMeasurable hf.aestronglyMeasurable]
  exact hf.eLpNorm_lt_top

/-- Reduction of `IsIntegralOpBounded` for a nonnegative measurable kernel to nonnegative
functions $f \ge 0$ in $L^q(\mu_1)$. -/
theorem IsIntegralOpBounded.of_nonneg {K : ℚ_[p] → ℚ_[p] → ℝ} {q r : ℝ≥0∞}
    {μ₁ μ₂ : Measure ℚ_[p]} [SFinite μ₂] (h_ac : padicHaar p ≪ μ₁)
    (hK_meas : AEStronglyMeasurable (Function.uncurry K) ((padicHaar p).prod μ₂))
    (hK_nn : ∀ᵐ z ∂((padicHaar p).prod μ₂), 0 ≤ K z.1 z.2)
    {C : ℝ} (hC : 0 ≤ C)
    (hInt : ∀ f : ℚ_[p] → ℝ, (∀ x, 0 ≤ f x) → MemLp f q μ₁ →
      ∀ᵐ y ∂μ₂, Integrable (fun x ↦ K x y * f x) (padicHaar p))
    (hBound : ∀ f : ℚ_[p] → ℝ, (∀ x, 0 ≤ f x) → MemLp f q μ₁ →
      eLpNorm (integralOp K f) r μ₂ ≤ ENNReal.ofReal C * eLpNorm f q μ₁) :
    IsIntegralOpBounded K q r μ₁ μ₂ := by
  have hK_col_nn : ∀ᵐ y ∂μ₂, ∀ᵐ x ∂(padicHaar p), 0 ≤ K x y := by
    have hswap :=
      (Measure.measurePreserving_swap (μ := μ₂) (ν := padicHaar p)).quasiMeasurePreserving.ae
        hK_nn
    exact Measure.ae_ae_of_ae_prod hswap
  have h_all_int : ∀ f : ℚ_[p] → ℝ, MemLp f q μ₁ →
      ∀ᵐ y ∂μ₂, Integrable (fun x ↦ K x y * f x) (padicHaar p) := by
    intro f hf
    have hf_haar : AEStronglyMeasurable f (padicHaar p) := hf.aestronglyMeasurable.mono_ac h_ac
    have hprod : AEStronglyMeasurable (fun z : ℚ_[p] × ℚ_[p] ↦ K z.1 z.2 * f z.1)
        ((padicHaar p).prod μ₂) := hK_meas.mul hf_haar.comp_fst
    filter_upwards [hInt (fun x ↦ |f x|) (fun _ ↦ abs_nonneg _) (memLp_abs_of_memLp hf),
      hprod.prodMk_right, hK_col_nn] with y hy_int hy_meas hy_nn
    refine hy_int.mono' hy_meas ?_
    filter_upwards [hy_nn] with x hx_nn
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hx_nn]
  have h_all_bound : ∀ f : ℚ_[p] → ℝ, MemLp f q μ₁ →
      eLpNorm (integralOp K f) r μ₂ ≤ ENNReal.ofReal C * eLpNorm f q μ₁ := by
    intro f hf
    have hf_haar : AEStronglyMeasurable f (padicHaar p) := hf.aestronglyMeasurable.mono_ac h_ac
    have hprod : AEStronglyMeasurable (fun z : ℚ_[p] × ℚ_[p] ↦ K z.1 z.2 * f z.1)
        ((padicHaar p).prod μ₂) := hK_meas.mul hf_haar.comp_fst
    have hTf_meas : AEStronglyMeasurable (integralOp K f) μ₂ := hprod.prod_swap.integral_prod_right'
    have hle_abs : eLpNorm (integralOp K f) r μ₂ ≤
        eLpNorm (integralOp K (fun x ↦ |f x|)) r μ₂ := by
      refine eLpNorm_mono_ae hTf_meas ?_
      filter_upwards [hK_col_nn] with y hy_nn
      have h_int_abs : 0 ≤ integralOp K (fun x ↦ |f x|) y := by
        refine integral_nonneg_of_ae (hy_nn.mono fun x hx ↦ mul_nonneg hx (abs_nonneg _))
      calc ‖integralOp K f y‖
          ≤ ∫ x, ‖K x y * f x‖ ∂(padicHaar p) := norm_integral_le_integral_norm _
        _ = ∫ x, K x y * |f x| ∂(padicHaar p) := by
            refine integral_congr_ae (hy_nn.mono fun x hx ↦ ?_)
            dsimp only
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hx]
        _ = ‖integralOp K (fun x ↦ |f x|) y‖ := by
            rw [Real.norm_eq_abs, abs_of_nonneg h_int_abs, integralOp_def]
    calc eLpNorm (integralOp K f) r μ₂
        ≤ eLpNorm (integralOp K (fun x ↦ |f x|)) r μ₂ := hle_abs
      _ ≤ ENNReal.ofReal C * eLpNorm (fun x ↦ |f x|) q μ₁ :=
          hBound _ (fun _ ↦ abs_nonneg _) (memLp_abs_of_memLp hf)
      _ = ENNReal.ofReal C * eLpNorm f q μ₁ := by
          rw [eLpNorm_abs_of_aestronglyMeasurable hf.aestronglyMeasurable]
  exact IsIntegralOpBounded.mk' hC h_all_int h_all_bound

/-- Upper bound on `integralOpNorm` from a nonnegative-function estimate for a nonnegative
measurable kernel. -/
theorem integralOpNorm_le_of_nonneg {K : ℚ_[p] → ℚ_[p] → ℝ} {q r : ℝ≥0∞}
    {μ₁ μ₂ : Measure ℚ_[p]} [SFinite μ₂] (h_ac : padicHaar p ≪ μ₁)
    (hK_meas : AEStronglyMeasurable (Function.uncurry K) ((padicHaar p).prod μ₂))
    (hK_nn : ∀ᵐ z ∂((padicHaar p).prod μ₂), 0 ≤ K z.1 z.2)
    {C : ℝ} (hC : 0 ≤ C)
    (hBound : ∀ f : ℚ_[p] → ℝ, (∀ x, 0 ≤ f x) → MemLp f q μ₁ →
      eLpNorm (integralOp K f) r μ₂ ≤ ENNReal.ofReal C * eLpNorm f q μ₁) :
    integralOpNorm K q r μ₁ μ₂ ≤ C := by
  refine integralOpNorm_le_of_bound hC fun f hf ↦ ?_
  have hf_haar : AEStronglyMeasurable f (padicHaar p) := hf.aestronglyMeasurable.mono_ac h_ac
  have hprod : AEStronglyMeasurable (fun z : ℚ_[p] × ℚ_[p] ↦ K z.1 z.2 * f z.1)
      ((padicHaar p).prod μ₂) := hK_meas.mul hf_haar.comp_fst
  have hTf_meas : AEStronglyMeasurable (integralOp K f) μ₂ := hprod.prod_swap.integral_prod_right'
  have hK_col_nn : ∀ᵐ y ∂μ₂, ∀ᵐ x ∂(padicHaar p), 0 ≤ K x y := by
    have hswap :=
      (Measure.measurePreserving_swap (μ := μ₂) (ν := padicHaar p)).quasiMeasurePreserving.ae
        hK_nn
    exact Measure.ae_ae_of_ae_prod hswap
  have hle_abs : eLpNorm (integralOp K f) r μ₂ ≤
      eLpNorm (integralOp K (fun x ↦ |f x|)) r μ₂ := by
    refine eLpNorm_mono_ae hTf_meas ?_
    filter_upwards [hK_col_nn] with y hy_nn
    have h_int_abs : 0 ≤ integralOp K (fun x ↦ |f x|) y :=
      integral_nonneg_of_ae (hy_nn.mono fun x hx ↦ mul_nonneg hx (abs_nonneg _))
    calc ‖integralOp K f y‖
        ≤ ∫ x, ‖K x y * f x‖ ∂(padicHaar p) := norm_integral_le_integral_norm _
      _ = ∫ x, K x y * |f x| ∂(padicHaar p) := by
          refine integral_congr_ae (hy_nn.mono fun x hx ↦ ?_)
          dsimp only
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hx]
      _ = ‖integralOp K (fun x ↦ |f x|) y‖ := by
          rw [Real.norm_eq_abs, abs_of_nonneg h_int_abs, integralOp_def]
  calc eLpNorm (integralOp K f) r μ₂
      ≤ eLpNorm (integralOp K (fun x ↦ |f x|)) r μ₂ := hle_abs
    _ ≤ ENNReal.ofReal C * eLpNorm (fun x ↦ |f x|) q μ₁ :=
        hBound _ (fun _ ↦ abs_nonneg _) (memLp_abs_of_memLp hf)
    _ = ENNReal.ofReal C * eLpNorm f q μ₁ := by
        rw [eLpNorm_abs_of_aestronglyMeasurable hf.aestronglyMeasurable]

end IntegralOperator

/-! ### The p-adic Hardy-Littlewood-Pólya Operator and Parameter Conditions -/

section HlpOperator

variable (p : ℕ) [Fact p.Prime] [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]

/-- The $p$-adic Hardy--Littlewood--Pólya-type integral operator $H_{\lambda, \mu, \nu}$. -/
@[expose] noncomputable def hlpOp (lam mu nu : ℝ) (f : ℚ_[p] → ℝ) (y : ℚ_[p]) : ℝ :=
  integralOp (hlpKernel (p := p) lam mu nu) f y

/-- Defining formula for `hlpOp`. -/
theorem hlpOp_def (lam mu nu : ℝ) (f : ℚ_[p] → ℝ) (y : ℚ_[p]) :
    hlpOp p lam mu nu f y = integralOp (hlpKernel (p := p) lam mu nu) f y :=
  rfl

/-- Explicit integral representation of `hlpOp`. -/
theorem hlpOp_eq_integral (lam mu nu : ℝ) (f : ℚ_[p] → ℝ) (y : ℚ_[p]) :
    hlpOp p lam mu nu f y = ∫ x, hlpKernel (p := p) lam mu nu x y * f x ∂(padicHaar p) :=
  rfl

/-- `hlpOp` evaluates to $0$ at $y = 0$. -/
@[simp, grind =]
theorem hlpOp_zero_at_zero (lam mu nu : ℝ) (f : ℚ_[p] → ℝ) :
    hlpOp p lam mu nu f 0 = 0 := by
  simp [hlpOp_eq_integral]

/-- Nonnegativity of `hlpOp` on nonnegative functions $f \ge 0$. -/
theorem hlpOp_nonneg {lam mu nu : ℝ} {f : ℚ_[p] → ℝ} (hf : ∀ x, 0 ≤ f x) (y : ℚ_[p]) :
    0 ≤ hlpOp p lam mu nu f y :=
  integral_nonneg fun x ↦ mul_nonneg (hlpKernel_nonneg lam mu nu x y) (hf x)

/-- Scalar homogeneity of `hlpOp`. -/
theorem hlpOp_const_mul (lam mu nu c : ℝ) (f : ℚ_[p] → ℝ) (y : ℚ_[p]) :
    hlpOp p lam mu nu (fun x ↦ c * f x) y = c * hlpOp p lam mu nu f y :=
  integralOp_const_mul _ c f y

/-- A.e. congruence of `hlpOp` in the input function $f$. -/
theorem hlpOp_congr_ae (lam mu nu : ℝ) {f g : ℚ_[p] → ℝ} (h : f =ᵐ[padicHaar p] g)
    (y : ℚ_[p]) :
    hlpOp p lam mu nu f y = hlpOp p lam mu nu g y :=
  integralOp_congr_ae _ h y

/-- Boundedness of $H_{\lambda, \mu, \nu}$ from $L^q_\alpha(\mathbb{Q}_p^*)$ to
$L^r_\beta(\mathbb{Q}_p^*)$. -/
@[expose] def IsHlpBounded (lam mu nu : ℝ) (q r : ℝ≥0∞) (α β : ℝ) : Prop :=
  IsIntegralOpBounded (hlpKernel (p := p) lam mu nu) q r
    (weightedPadicMeasure p α) (weightedPadicMeasure p β)

/-- Defining formula for `IsHlpBounded`. -/
theorem isHlpBounded_def (lam mu nu : ℝ) (q r : ℝ≥0∞) (α β : ℝ) :
    IsHlpBounded p lam mu nu q r α β =
      IsIntegralOpBounded (hlpKernel (p := p) lam mu nu) q r
        (weightedPadicMeasure p α) (weightedPadicMeasure p β) :=
  rfl

/-- Operator norm of $H_{\lambda, \mu, \nu}$ from $L^q_\alpha(\mathbb{Q}_p^*)$ to
$L^r_\beta(\mathbb{Q}_p^*)$. -/
@[expose] noncomputable def hlpOpNorm (lam mu nu : ℝ) (q r : ℝ≥0∞) (α β : ℝ) : ℝ :=
  integralOpNorm (hlpKernel (p := p) lam mu nu) q r
    (weightedPadicMeasure p α) (weightedPadicMeasure p β)

/-- Defining formula for `hlpOpNorm`. -/
theorem hlpOpNorm_def (lam mu nu : ℝ) (q r : ℝ≥0∞) (α β : ℝ) :
    hlpOpNorm p lam mu nu q r α β =
      integralOpNorm (hlpKernel (p := p) lam mu nu) q r
        (weightedPadicMeasure p α) (weightedPadicMeasure p β) :=
  rfl

/-- `hlpOpNorm` is always nonnegative. -/
theorem hlpOpNorm_nonneg (lam mu nu : ℝ) (q r : ℝ≥0∞) (α β : ℝ) :
    0 ≤ hlpOpNorm p lam mu nu q r α β :=
  integralOpNorm_nonneg _ _ _ _ _

/-- Any admissible bound $C \ge 0$ is an upper bound for `hlpOpNorm`. -/
theorem hlpOpNorm_le_of_bound {lam mu nu : ℝ} {q r : ℝ≥0∞} {α β C : ℝ} (hC : 0 ≤ C)
    (hBound : ∀ f : ℚ_[p] → ℝ, MemLp f q (weightedPadicMeasure p α) →
      eLpNorm (hlpOp p lam mu nu f) r (weightedPadicMeasure p β) ≤
        ENNReal.ofReal C * eLpNorm f q (weightedPadicMeasure p α)) :
    hlpOpNorm p lam mu nu q r α β ≤ C :=
  integralOpNorm_le_of_bound hC hBound

/-- Optimal $L^q_\alpha \to L^r_\beta$ inequality using `hlpOpNorm`. -/
theorem eLpNorm_hlpOp_le_hlpOpNorm {lam mu nu : ℝ} {q r : ℝ≥0∞} {α β : ℝ}
    (hB : IsHlpBounded p lam mu nu q r α β) {f : ℚ_[p] → ℝ}
    (hf : MemLp f q (weightedPadicMeasure p α)) :
    eLpNorm (hlpOp p lam mu nu f) r (weightedPadicMeasure p β) ≤
      ENNReal.ofReal (hlpOpNorm p lam mu nu q r α β) *
        eLpNorm f q (weightedPadicMeasure p α) :=
  eLpNorm_integralOp_le_integralOpNorm hB hf

/-- Lower bound on `hlpOpNorm` from a single nonzero test function $f \in L^q_\alpha$. -/
theorem le_hlpOpNorm_of_witness {lam mu nu : ℝ} {q r : ℝ≥0∞} {α β c : ℝ}
    (hB : IsHlpBounded p lam mu nu q r α β) {f : ℚ_[p] → ℝ}
    (hf : MemLp f q (weightedPadicMeasure p α))
    (hf_ne : eLpNorm f q (weightedPadicMeasure p α) ≠ 0)
    (hc : ENNReal.ofReal c * eLpNorm f q (weightedPadicMeasure p α) ≤
      eLpNorm (hlpOp p lam mu nu f) r (weightedPadicMeasure p β)) :
    c ≤ hlpOpNorm p lam mu nu q r α β :=
  le_integralOpNorm_of_witness hB hf hf_ne hc

/-- Lower bound on `hlpOpNorm` from an approximating family of test functions. -/
theorem le_hlpOpNorm_of_forall_lt {lam mu nu : ℝ} {q r : ℝ≥0∞} {α β C : ℝ}
    (hB : IsHlpBounded p lam mu nu q r α β)
    (h : ∀ c < C, ∃ f : ℚ_[p] → ℝ, MemLp f q (weightedPadicMeasure p α) ∧
      eLpNorm f q (weightedPadicMeasure p α) ≠ 0 ∧
      ENNReal.ofReal c * eLpNorm f q (weightedPadicMeasure p α) ≤
        eLpNorm (hlpOp p lam mu nu f) r (weightedPadicMeasure p β)) :
    C ≤ hlpOpNorm p lam mu nu q r α β :=
  le_integralOpNorm_of_forall_lt hB h

/-- Reduction of `IsHlpBounded` to nonnegative functions $f \ge 0$ in $L^q_\alpha$. -/
theorem isHlpBounded_of_nonneg {lam mu nu : ℝ} {q r : ℝ≥0∞} {α β C : ℝ} (hC : 0 ≤ C)
    (hInt : ∀ f : ℚ_[p] → ℝ, (∀ x, 0 ≤ f x) → MemLp f q (weightedPadicMeasure p α) →
      ∀ᵐ y ∂(weightedPadicMeasure p β),
        Integrable (fun x ↦ hlpKernel (p := p) lam mu nu x y * f x) (padicHaar p))
    (hBound : ∀ f : ℚ_[p] → ℝ, (∀ x, 0 ≤ f x) → MemLp f q (weightedPadicMeasure p α) →
      eLpNorm (hlpOp p lam mu nu f) r (weightedPadicMeasure p β) ≤
        ENNReal.ofReal C * eLpNorm f q (weightedPadicMeasure p α)) :
    IsHlpBounded p lam mu nu q r α β :=
  IsIntegralOpBounded.of_nonneg (padicHaar_absolutelyContinuous_weightedPadicMeasure p α)
    (aestronglyMeasurable_hlpKernel lam mu nu _ _)
    (.of_forall fun z ↦ hlpKernel_nonneg lam mu nu z.1 z.2)
    hC hInt hBound

/-- Upper bound on `hlpOpNorm` from a nonnegative-function estimate. -/
theorem hlpOpNorm_le_of_nonneg {lam mu nu : ℝ} {q r : ℝ≥0∞} {α β C : ℝ} (hC : 0 ≤ C)
    (hBound : ∀ f : ℚ_[p] → ℝ, (∀ x, 0 ≤ f x) → MemLp f q (weightedPadicMeasure p α) →
      eLpNorm (hlpOp p lam mu nu f) r (weightedPadicMeasure p β) ≤
        ENNReal.ofReal C * eLpNorm f q (weightedPadicMeasure p α)) :
    hlpOpNorm p lam mu nu q r α β ≤ C :=
  integralOpNorm_le_of_nonneg (padicHaar_absolutelyContinuous_weightedPadicMeasure p α)
    (aestronglyMeasurable_hlpKernel lam mu nu _ _)
    (.of_forall fun z ↦ hlpKernel_nonneg lam mu nu z.1 z.2)
    hC hBound

/-- For $r = \infty$, `IsHlpBounded` does not depend on the target weight $\beta$ and reduces to
`padicHaar p` on the target space. -/
theorem isHlpBounded_top_right_iff {lam mu nu : ℝ} {q : ℝ≥0∞} {α β : ℝ} :
    IsHlpBounded p lam mu nu q ∞ α β ↔
      IsIntegralOpBounded (hlpKernel (p := p) lam mu nu) q ∞
        (weightedPadicMeasure p α) (padicHaar p) := by
  simp only [isHlpBounded_def, isIntegralOpBounded_def, ae_weightedPadicMeasure_iff,
    memLp_top_weightedPadicMeasure_iff, eLpNorm_top_weightedPadicMeasure]

/-- For $r = \infty$, `hlpOpNorm` does not depend on the target weight $\beta$. -/
theorem hlpOpNorm_top_right_eq (lam mu nu : ℝ) (q : ℝ≥0∞) (α β : ℝ) :
    hlpOpNorm p lam mu nu q ∞ α β = hlpOpNorm p lam mu nu q ∞ α 0 := by
  simp only [hlpOpNorm_def, integralOpNorm_def, weightedPadicMeasure_zero,
    eLpNorm_top_weightedPadicMeasure]

/-- For $q = \infty$, `IsHlpBounded` does not depend on the source weight $\alpha$. -/
theorem isHlpBounded_top_left_iff {lam mu nu : ℝ} {r : ℝ≥0∞} {α β : ℝ} :
    IsHlpBounded p lam mu nu ∞ r α β ↔
      IsIntegralOpBounded (hlpKernel (p := p) lam mu nu) ∞ r
        (padicHaar p) (weightedPadicMeasure p β) := by
  simp only [isHlpBounded_def, isIntegralOpBounded_def, memLp_top_weightedPadicMeasure_iff,
    eLpNorm_top_weightedPadicMeasure]

/-- For $q = \infty$, `hlpOpNorm` does not depend on the source weight $\alpha$. -/
theorem hlpOpNorm_top_left_eq (lam mu nu : ℝ) (r : ℝ≥0∞) (α β : ℝ) :
    hlpOpNorm p lam mu nu ∞ r α β = hlpOpNorm p lam mu nu ∞ r 0 β := by
  simp only [hlpOpNorm_def, integralOpNorm_def, weightedPadicMeasure_zero,
    memLp_top_weightedPadicMeasure_iff, eLpNorm_top_weightedPadicMeasure]

end HlpOperator

section ParamCond

/-- Parameter condition for $L^q_\alpha \to L^r_\beta$ boundedness of $H_{\lambda, \mu, \nu}$
when $1 \le q \le r < \infty$:
$\lambda = \mu + \nu + 1 + \frac{\beta + 1}{r} - \frac{\alpha + 1}{q}$ and
$-r\nu < \beta + 1 < r(\lambda - \nu)$. -/
@[expose] def hlpParamCond (lam mu nu q r α β : ℝ) : Prop :=
  lam = mu + nu + 1 + (β + 1) / r - (α + 1) / q ∧ -r * nu < β + 1 ∧ β + 1 < r * (lam - nu)

/-- Defining formula for `hlpParamCond`. -/
theorem hlpParamCond_def (lam mu nu q r α β : ℝ) :
    hlpParamCond lam mu nu q r α β =
      (lam = mu + nu + 1 + (β + 1) / r - (α + 1) / q ∧
        -r * nu < β + 1 ∧ β + 1 < r * (lam - nu)) :=
  rfl

/-- Equivalent $\alpha$-form of `hlpParamCond`: for $q > 0$ and $r > 0$,
$-r\nu < \beta + 1 < r(\lambda - \nu)$ is equivalent to
$q(\mu + 1 - \lambda) < \alpha + 1 < q(\mu + 1)$. -/
theorem hlpParamCond_iff_alpha {lam mu nu q r α β : ℝ} (hq : 0 < q) (hr : 0 < r) :
    hlpParamCond lam mu nu q r α β ↔
      lam = mu + nu + 1 + (β + 1) / r - (α + 1) / q ∧
        q * (mu + 1 - lam) < α + 1 ∧ α + 1 < q * (mu + 1) := by
  rw [hlpParamCond_def]
  constructor
  · rintro ⟨hlam, h1, h2⟩
    refine ⟨hlam, ?_, ?_⟩
    · have h1' : -nu < (β + 1) / r := (lt_div_iff₀ hr).mpr (by linarith)
      have hsub : mu + 1 - lam < (α + 1) / q := by linarith
      have hmul := (lt_div_iff₀ hq).mp hsub
      linarith
    · have h2' : (β + 1) / r < lam - nu := (div_lt_iff₀ hr).mpr (by linarith)
      have hsub : (α + 1) / q < mu + 1 := by linarith
      have hmul := (div_lt_iff₀ hq).mp hsub
      linarith
  · rintro ⟨hlam, h1, h2⟩
    refine ⟨hlam, ?_, ?_⟩
    · have h1' : mu + 1 - lam < (α + 1) / q := (lt_div_iff₀ hq).mpr (by linarith)
      have hsub : -nu < (β + 1) / r := by linarith
      have hmul := (lt_div_iff₀ hr).mp hsub
      linarith
    · have h2' : (α + 1) / q < mu + 1 := (div_lt_iff₀ hq).mpr (by linarith)
      have hsub : (β + 1) / r < lam - nu := by linarith
      have hmul := (div_lt_iff₀ hr).mp hsub
      linarith

/-- Specialization of `hlpParamCond` when $q = r > 0$. -/
theorem hlpParamCond_same_exp_iff {lam mu nu q α β : ℝ} (hq : 0 < q) :
    hlpParamCond lam mu nu q q α β ↔
      lam = mu + nu + 1 + (β - α) / q ∧ -q * nu < β + 1 ∧ β + 1 < q * (lam - nu) := by
  rw [hlpParamCond_def]
  have hdiv : (β + 1) / q - (α + 1) / q = (β - α) / q := by
    field_simp [hq.ne']
    ring
  constructor
  · rintro ⟨hlam, h1, h2⟩
    exact ⟨by linarith, h1, h2⟩
  · rintro ⟨hlam, h1, h2⟩
    exact ⟨by linarith, h1, h2⟩

/-- Under `hlpParamCond` with $q > 0$ and $r > 0$, the parameter $\lambda$ is strictly positive. -/
theorem hlpParamCond.lam_pos {lam mu nu q r α β : ℝ} (hq : 0 < q) (hr : 0 < r)
    (h : hlpParamCond lam mu nu q r α β) : 0 < lam := by
  obtain ⟨hlam, h1, h2⟩ := (hlpParamCond_iff_alpha hq hr).mp h
  have h1' := h.2.1
  have ha : 0 < nu + (β + 1) / r := by
    have : -nu < (β + 1) / r := (lt_div_iff₀ hr).mpr (by linarith)
    linarith
  have hb : 0 < mu + 1 - (α + 1) / q := by
    have : (α + 1) / q < mu + 1 := (div_lt_iff₀ hq).mpr (by linarith)
    linarith
  linarith

end ParamCond

end Papers.arxiv_2505_09335
