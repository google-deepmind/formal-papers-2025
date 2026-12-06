module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo López-Rivera, "A uniform rate of
   convergence for the entropic potentials in the quadratic Euclidean setting",
   arXiv:2502.00084, https://arxiv.org/abs/2502.00084. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2502_00084.Preliminaries
public import TauCeti.MeasureTheory.OptimalTransport.Brenier

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Convex.Differentiability

/-!
# Section 2 Proposition 2.4, Potential Uniqueness, and $L^2(\mu)$ Moment Bridges

This module formalizes Proposition 2.4 (Fenchel–Young coercivity and the quadratic cost-gap bound
on $\|\nabla \varphi_\varepsilon - \nabla \varphi_0\|_{L^2(\mu)}^2$), global uniqueness up to
additive constants for Brenier and entropic potentials on Gibbs measures, and $L^2(\mu)$
membership from Hessian bounds and finite moments for Pablo López-Rivera,
*"A uniform rate of convergence for the entropic potentials in the quadratic Euclidean setting"*
(`arXiv:2502.00084`, Section 2).

## Main declarations

* `Papers.arxiv_2502_00084.quadratic_upper_bound_of_lipschitz_gradient`,
  `Papers.arxiv_2502_00084.fenchelConjugate_gradient_eq`,
  `Papers.arxiv_2502_00084.cocoercive_fenchelYoung_of_convex_lipschitz_gradient`: Taylor descent
  bound, Fenchel conjugate evaluation at gradients, and Fenchel–Young coercivity.
* `Papers.arxiv_2502_00084.integral_fenchelYoung_eq_cost_sub`,
  `Papers.arxiv_2502_00084.integral_norm_snd_sub_gradient_sq_le_two_mul_lipschitz_mul_cost_sub`,
  `Papers.arxiv_2502_00084.integral_norm_gradient_sub_sq_le_two_mul_lipschitz_mul_cost_sub`:
  Bregman/Fenchel–Young transport cost identity and Proposition 2.4.
* `Papers.arxiv_2502_00084.gradient_eq_of_isKantorovichOptimalTransportMap`,
  `Papers.arxiv_2502_00084.eq_add_const_of_isKantorovichOptimalTransportMap`: uniqueness of
  smooth Brenier gradients and potentials up to additive constants on full-support Gibbs measures.
* `Papers.arxiv_2502_00084.eq_add_const_of_isEntropicPotentialPair`,
  `Papers.arxiv_2502_00084.gradient_eq_of_isEntropicPotentialPair`: uniqueness of continuous
  entropic potentials and gradients up to additive constants via symmetrized KL cancellation.
* `Papers.arxiv_2502_00084.memLp_two_of_hessian_le`,
  `Papers.arxiv_2502_00084.memLp_two_gradient_of_lipschitz`: automatic $L^2(\mu)$ membership
  from bounded Hessians / Lipschitz gradients and finite moments.

## Source correspondence

* `main.tex`, Section 2:
  * Section 2.2 (uniqueness of Brenier and entropic potentials up to additive constants):
    `gradient_eq_of_isKantorovichOptimalTransportMap`,
    `eq_add_const_of_isKantorovichOptimalTransportMap`,
    `eq_add_const_of_isEntropicPotentialPair`, `gradient_eq_of_isEntropicPotentialPair`.
  * Proposition 2.4: `cocoercive_fenchelYoung_of_convex_lipschitz_gradient`,
    `integral_fenchelYoung_eq_cost_sub`,
    `integral_norm_gradient_sub_sq_le_two_mul_lipschitz_mul_cost_sub`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace

namespace Papers.arxiv_2502_00084

/-! ### 1. Coupling marginal integral helpers and Fenchel–Young coercivity -/

/-- Pullback integrability along the first projection of a coupling `π ∈ Π(μ, ν)`. -/
theorem integrable_fst_of_isCoupling {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {π : Measure (α × β)} {μ : Measure α} {ν : Measure β} (hπ : TauCeti.IsCoupling π μ ν)
    {f : α → ℝ} (hf : Integrable f μ) : Integrable (fun z : α × β ↦ f z.1) π := by
  have hmap : Measure.map Prod.fst π = μ := hπ.fst_eq
  rw [← hmap] at hf; exact hf.comp_aemeasurable measurable_fst.aemeasurable

/-- Pullback integrability along the second projection of a coupling `π ∈ Π(μ, ν)`. -/
theorem integrable_snd_of_isCoupling {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {π : Measure (α × β)} {μ : Measure α} {ν : Measure β} (hπ : TauCeti.IsCoupling π μ ν)
    {g : β → ℝ} (hg : Integrable g ν) : Integrable (fun z : α × β ↦ g z.2) π := by
  have hmap : Measure.map Prod.snd π = ν := hπ.snd_eq
  rw [← hmap] at hg; exact hg.comp_aemeasurable measurable_snd.aemeasurable

/-- Marginal integral identity along the first projection of a coupling `π ∈ Π(μ, ν)`. -/
theorem integral_fst_of_isCoupling {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {π : Measure (α × β)} {μ : Measure α} {ν : Measure β} (hπ : TauCeti.IsCoupling π μ ν)
    {f : α → ℝ} (hf : AEStronglyMeasurable f μ) : ∫ z : α × β, f z.1 ∂π = ∫ x : α, f x ∂μ := by
  have hmap : Measure.map Prod.fst π = μ := hπ.fst_eq
  rw [← hmap] at hf ⊢; exact (integral_map measurable_fst.aemeasurable hf).symm

/-- Marginal integral identity along the second projection of a coupling `π ∈ Π(μ, ν)`. -/
theorem integral_snd_of_isCoupling {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {π : Measure (α × β)} {μ : Measure α} {ν : Measure β} (hπ : TauCeti.IsCoupling π μ ν)
    {g : β → ℝ} (hg : AEStronglyMeasurable g ν) : ∫ z : α × β, g z.2 ∂π = ∫ y : β, g y ∂ν := by
  have hmap : Measure.map Prod.snd π = ν := hπ.snd_eq
  rw [← hmap] at hg ⊢; exact (integral_map measurable_snd.aemeasurable hg).symm

private lemma norm_sub_sq_le_two_mul {E : Type*} [NormedAddCommGroup E] (a b : E) :
    ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h1 : ‖a - b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le a b) 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

/-- Descent lemma: a $C^1$ function $\varphi_0$ with $L$-Lipschitz gradient satisfies
$\varphi_0(w) \le \varphi_0(u) + \langle \nabla\varphi_0(u), w - u \rangle +
\frac{L}{2}\|w - u\|^2$. -/
theorem quadratic_upper_bound_of_lipschitz_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {φ₀ : E → ℝ} (hC1 : ContDiff ℝ 1 φ₀)
    {L : ℝ} (hlip : ∀ u v : E, ‖∇ φ₀ u - ∇ φ₀ v‖ ≤ L * ‖u - v‖) (u w : E) :
    φ₀ w ≤ φ₀ u + ⟪∇ φ₀ u, w - u⟫ + (L / 2) * ‖w - u‖ ^ 2 := by
  have hdiff : Differentiable ℝ φ₀ := hC1.differentiable one_ne_zero
  let d : E := w - u
  let h : ℝ → ℝ := fun t ↦ φ₀ (u + t • d) - φ₀ u - t * ⟪∇ φ₀ u, d⟫ - (L / 2) * t ^ 2 * ‖d‖ ^ 2
  have hderiv : ∀ t : ℝ, HasDerivAt h (⟪∇ φ₀ (u + t • d) - ∇ φ₀ u, d⟫ - L * t * ‖d‖ ^ 2) t := by
    intro t
    have hline : HasDerivAt (fun s : ℝ ↦ u + s • d) d t := by
      simpa using ((hasDerivAt_id t).smul_const d).const_add u
    have h1 : HasDerivAt (fun s : ℝ ↦ φ₀ (u + s • d)) ⟪∇ φ₀ (u + t • d), d⟫ t := by
      simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply, real_inner_comm] using
        ((hdiff (u + t • d)).hasGradientAt.hasFDerivAt).comp_hasDerivAt t hline
    have h2 : HasDerivAt (fun s : ℝ ↦ s * ⟪∇ φ₀ u, d⟫) (⟪∇ φ₀ u, d⟫) t := by
      simpa using (hasDerivAt_id t).mul_const (⟪∇ φ₀ u, d⟫)
    have h3 : HasDerivAt (fun s : ℝ ↦ (L / 2) * s ^ 2 * ‖d‖ ^ 2) (L * t * ‖d‖ ^ 2) t := by
      convert (((hasDerivAt_pow 2 t).const_mul (L / 2)).mul_const (‖d‖ ^ 2)) using 1
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
    convert ((h1.sub_const (φ₀ u)).sub h2).sub h3 using 1; rw [inner_sub_left]
  have hanti : AntitoneOn h (Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht; rw [(hderiv t).deriv]
    have hcs := real_inner_le_norm (∇ φ₀ (u + t • d) - ∇ φ₀ u) d
    have hlip_t : ‖∇ φ₀ (u + t • d) - ∇ φ₀ u‖ ≤ L * (t * ‖d‖) := by
      simpa [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le] using hlip (u + t • d) u
    nlinarith [norm_nonneg d]
  have h10 := hanti (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  have h0_eq : h 0 = 0 := by simp [h]
  have h1_eq : h 1 = φ₀ w - φ₀ u - ⟪∇ φ₀ u, d⟫ - (L / 2) * ‖d‖ ^ 2 := by simp [h, d, add_sub_cancel]
  linarith

/-- Fenchel conjugate of a $C^1$ convex potential $\varphi_0$ evaluated at $\nabla\varphi_0(z)$
equals $\langle z, \nabla\varphi_0(z) \rangle - \varphi_0(z)$. -/
theorem fenchelConjugate_gradient_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {φ₀ : E → ℝ}
    (hconv : ConvexOn ℝ Set.univ φ₀) (hC1 : ContDiff ℝ 1 φ₀) (z : E) :
    TauCeti.fenchelConjugate (innerₗ E) (fun w ↦ (φ₀ w : EReal)) (∇ φ₀ z) =
      ((⟪z, ∇ φ₀ z⟫ - φ₀ z : ℝ) : EReal) := by
  have hdiff : Differentiable ℝ φ₀ := hC1.differentiable one_ne_zero
  refine le_antisymm ?_ ?_
  · refine TauCeti.fenchelConjugate_le (innerₗ E) fun w ↦ ?_
    rw [innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have htan := hconv.inner_gradient_sub_le (hdiff z) w
    rw [inner_sub_right] at htan
    linarith [real_inner_comm (∇ φ₀ z) w, real_inner_comm (∇ φ₀ z) z]
  · simpa [innerₗ_apply_apply, ← EReal.coe_sub] using
      TauCeti.sub_le_fenchelConjugate (innerₗ E) (fun w ↦ (φ₀ w : EReal)) z (∇ φ₀ z)

/-- Coercive Fenchel–Young lower bound for a $C^1$ potential $\varphi_0 : E \to \mathbb{R}$ with
$L$-Lipschitz gradient ($L > 0$):
$$\varphi_0(x) + \varphi_0^*(y) - \langle x, y \rangle \ge
\frac{1}{2L}\|y - \nabla \varphi_0(x)\|^2$$
whenever $\varphi_0^*(y) < +\infty$. -/
theorem cocoercive_fenchelYoung_of_convex_lipschitz_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {φ₀ : E → ℝ} (hC1 : ContDiff ℝ 1 φ₀)
    {L : ℝ} (hL : 0 < L) (hlip : ∀ u v : E, ‖∇ φ₀ u - ∇ φ₀ v‖ ≤ L * ‖u - v‖)
    (x y : E) (hy : TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (φ₀ z : EReal)) y ≠ ⊤) :
    (1 / (2 * L)) * ‖y - ∇ φ₀ x‖ ^ 2 ≤
      (φ₀ x + (TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (φ₀ z : EReal)) y).toReal) -
        ⟪x, y⟫ := by
  let d : E := y - ∇ φ₀ x
  let v : E := x + (1 / L) • d
  have hv_sub : v - x = (1 / L) • d := add_sub_cancel_left x _
  have hv_norm : ‖v - x‖ ^ 2 = (1 / L ^ 2) * ‖d‖ ^ 2 := by
    rw [hv_sub, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]; ring
  have hdesc := quadratic_upper_bound_of_lipschitz_gradient hC1 hlip x v
  rw [hv_norm, hv_sub, inner_smul_right] at hdesc
  have hsub_le := TauCeti.sub_le_fenchelConjugate (innerₗ E) (fun z ↦ (φ₀ z : EReal)) v y
  have hbot : TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (φ₀ z : EReal)) y ≠ ⊥ :=
    TauCeti.fenchelConjugate_ne_bot (innerₗ E) (EReal.coe_ne_top (φ₀ v)) y
  rw [innerₗ_apply_apply, ← EReal.coe_sub, ← EReal.coe_toReal hy hbot, EReal.coe_le_coe_iff]
    at hsub_le
  have hvy : ⟪v, y⟫ = ⟪x, y⟫ + (1 / L) * ⟪d, y⟫ := by
    dsimp only [v]; rw [inner_add_left, inner_smul_left, RCLike.conj_to_real]
  have hd_inner : ⟪d, y⟫ - ⟪∇ φ₀ x, d⟫ = ‖d‖ ^ 2 := by
    have hc : ⟪∇ φ₀ x, d⟫ = ⟪d, ∇ φ₀ x⟫ := real_inner_comm _ _
    rw [hc, ← inner_sub_right]; exact real_inner_self_eq_norm_sq d
  have halg : (L / 2) * ((1 / L ^ 2) * ‖d‖ ^ 2) = (1 / (2 * L)) * ‖d‖ ^ 2 := by field_simp
  have hkey : (1 / L) * (⟪d, y⟫ - ⟪∇ φ₀ x, d⟫) - (L / 2) * ((1 / L ^ 2) * ‖d‖ ^ 2) ≤
      φ₀ x + (TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (φ₀ z : EReal)) y).toReal -
        ⟪x, y⟫ := by linarith
  rw [hd_inner, halg] at hkey
  have h1 : (1 / L) * ‖d‖ ^ 2 - (1 / (2 * L)) * ‖d‖ ^ 2 = (1 / (2 * L)) * ‖d‖ ^ 2 := by ring
  linarith

/-! ### 2. Proposition 2.4: Fenchel–Young transport cost gap and $L^2(\mu)$ gradient bound -/

/-- For any coupling `π ∈ Π(μ, ν)` and $C^1$ convex potential $\varphi_0$ with $L$-Lipschitz
gradient pushing $\mu$ forward along $\nabla \varphi_0$ to $\nu$, the expected Fenchel–Young gap
$\int (\varphi_0(x) + \varphi_0^*(y) - \langle x, y \rangle)\,d\pi$ equals the quadratic
transport cost difference $\int \frac{1}{2}\|x-y\|^2\,d\pi - \int \frac{1}{2}\|x-y\|^2\,d\pi_0$
and every marginal/inner-product term is $\pi$-integrable. -/
theorem integral_fenchelYoung_eq_cost_sub {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ2 : TauCeti.HasFiniteMoment 2 μ) (hν2 : TauCeti.HasFiniteMoment 2 ν)
    {φ₀ : E → ℝ} (hconv : ConvexOn ℝ Set.univ φ₀) (hC1 : ContDiff ℝ 1 φ₀)
    {L : ℝ} (hlip : ∀ u v : E, ‖∇ φ₀ u - ∇ φ₀ v‖ ≤ L * ‖u - v‖)
    (hpush : HasLaw (∇ φ₀) ν μ) {π : Measure (E × E)} (hπ_coup : TauCeti.IsCoupling π μ ν) :
    let ψ₀ : E → ℝ := fun y ↦
      (TauCeti.fenchelConjugate (innerₗ E) (fun w ↦ (φ₀ w : EReal)) y).toReal
    Integrable (fun z : E × E ↦ φ₀ z.1 + ψ₀ z.2 - ⟪z.1, z.2⟫) π ∧
      Integrable (fun z : E × E ↦ ‖z.2 - ∇ φ₀ z.1‖ ^ 2) π ∧
      (∫ z : E × E, (φ₀ z.1 + ψ₀ z.2 - ⟪z.1, z.2⟫) ∂π =
        (∫ z : E × E, ‖z.1 - z.2‖ ^ 2 / 2 ∂π) -
          (∫ z : E × E, ‖z.1 - z.2‖ ^ 2 / 2 ∂(TauCeti.graphPlan (∇ φ₀) μ))) := by
  intro ψ₀
  have hπ_prob : IsProbabilityMeasure π := hπ_coup.isProbabilityMeasure
  let π₀ := TauCeti.graphPlan (∇ φ₀) μ
  have hφ₀_cont : Continuous φ₀ := hC1.continuous
  have hgrad₀_cont : Continuous (∇ φ₀) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hC1.continuous_fderiv one_ne_zero)
  have hμ_sq : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ := by
    simpa using (hμ2.memLp_id.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top)
  have hν_sq : Integrable (fun y : E ↦ ‖y‖ ^ 2) ν := by
    simpa using (hν2.memLp_id.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top)
  have hgrad₀_sq : Integrable (fun x : E ↦ ‖∇ φ₀ x‖ ^ 2) μ := by
    have hmap : Measure.map (∇ φ₀) μ = ν := hpush.map_eq
    have hν' : Integrable (fun y : E ↦ ‖y‖ ^ 2) (Measure.map (∇ φ₀) μ) := hmap ▸ hν_sq
    exact hν'.comp_aemeasurable hpush.aemeasurable
  have hπ_cost_int : Integrable (fun z : E × E ↦ ‖z.1 - z.2‖ ^ 2) π :=
    TauCeti.integrable_norm_sub_sq_of_hasFiniteMoment (hπ_coup.fst_eq ▸ hμ2) (hπ_coup.snd_eq ▸ hν2)
  have hπ_fst_sq := integrable_fst_of_isCoupling hπ_coup hμ_sq
  have hπ_snd_sq := integrable_snd_of_isCoupling hπ_coup hν_sq
  have hφ₀_int : Integrable φ₀ μ := by
    have hx1 : Integrable (fun x : E ↦ ‖x‖) μ := (hμ2.memLp_id.integrable one_le_two).norm
    refine (((integrable_const |φ₀ 0|).add (hx1.const_mul ‖∇ φ₀ 0‖)).add
      (hμ_sq.const_mul (max L 0 / 2))).mono' hφ₀_cont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    have hlow : φ₀ 0 + ⟪∇ φ₀ 0, x⟫ ≤ φ₀ x := by
      have htan := hconv.inner_gradient_sub_le ((hC1.differentiable one_ne_zero) 0) x
      rw [sub_zero] at htan; linarith
    have hlip' : ∀ u v : E, ‖∇ φ₀ u - ∇ φ₀ v‖ ≤ max L 0 * ‖u - v‖ := fun u v ↦
      (hlip u v).trans (mul_le_mul_of_nonneg_right (le_max_left L 0) (norm_nonneg _))
    have hhigh : φ₀ x ≤ φ₀ 0 + ⟪∇ φ₀ 0, x⟫ + (max L 0 / 2) * ‖x‖ ^ 2 := by
      simpa using quadratic_upper_bound_of_lipschitz_gradient hC1 hlip' 0 x
    have hcs : |⟪∇ φ₀ 0, x⟫| ≤ ‖∇ φ₀ 0‖ * ‖x‖ := abs_real_inner_le_norm _ _
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [(abs_le.mp (le_rfl : |φ₀ 0| ≤ |φ₀ 0|)).1, (abs_le.mp hcs).1,
        mul_nonneg (by positivity : 0 ≤ max L 0 / 2) (sq_nonneg ‖x‖)],
      by linarith [(abs_le.mp (le_rfl : |φ₀ 0| ≤ |φ₀ 0|)).2, (abs_le.mp hcs).2]⟩
  have hinner_μ_int : Integrable (fun x : E ↦ ⟪x, ∇ φ₀ x⟫) μ := by
    refine ((hμ_sq.add hgrad₀_sq).div_const 2).mono'
      (continuous_id.inner hgrad₀_cont).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs]
    have h1 : |⟪z, ∇ φ₀ z⟫| ≤ ‖z‖ * ‖∇ φ₀ z‖ := abs_real_inner_le_norm _ _
    nlinarith [sq_nonneg (‖z‖ - ‖∇ φ₀ z‖)]
  have hψ₀_comp : ∀ z : E, ψ₀ (∇ φ₀ z) = ⟪z, ∇ φ₀ z⟫ - φ₀ z := fun z ↦ by
    dsimp only [ψ₀]; rw [fenchelConjugate_gradient_eq hconv hC1 z, EReal.toReal_coe]
  have hψ₀_meas : Measurable ψ₀ :=
    measurable_ereal_toReal.comp (TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ _).measurable
  have hψ₀_int : Integrable ψ₀ ν := by
    have hmap : Measure.map (∇ φ₀) μ = ν := hpush.map_eq
    rw [← hmap, integrable_map_measure hψ₀_meas.aestronglyMeasurable hpush.aemeasurable]
    simp_rw [Function.comp_def, hψ₀_comp]; exact hinner_μ_int.sub hφ₀_int
  have hπ_φ₀ := integrable_fst_of_isCoupling hπ_coup hφ₀_int
  have hπ_ψ₀ := integrable_snd_of_isCoupling hπ_coup hψ₀_int
  have hπ_inner : Integrable (fun z : E × E ↦ ⟪z.1, z.2⟫) π := by
    have heq : (fun z : E × E ↦ ⟪z.1, z.2⟫) =
        fun z : E × E ↦ (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 - ‖z.1 - z.2‖ ^ 2) / 2 := by
      ext z; rw [norm_sub_sq_real]; ring
    rw [heq]; exact ((hπ_fst_sq.add hπ_snd_sq).sub hπ_cost_int).div_const 2
  have hint_diff : Integrable (fun z : E × E ↦ ‖z.2 - ∇ φ₀ z.1‖ ^ 2) π := by
    refine ((hπ_snd_sq.const_mul 2).add
      ((integrable_fst_of_isCoupling hπ_coup hgrad₀_sq).const_mul 2)).mono'
      ((continuous_snd.sub (hgrad₀_cont.comp continuous_fst)).norm.pow 2).aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    simp only [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _)]
    exact norm_sub_sq_le_two_mul z.2 (∇ φ₀ z.1)
  refine ⟨(hπ_φ₀.add hπ_ψ₀).sub hπ_inner, hint_diff, ?_⟩
  have hnorm_half_aesm : AEStronglyMeasurable (fun x : E ↦ ‖x‖ ^ 2 / 2) μ :=
    ((continuous_norm.pow 2).div_const 2).aestronglyMeasurable
  have hnorm_half_aesm_ν : AEStronglyMeasurable (fun y : E ↦ ‖y‖ ^ 2 / 2) ν :=
    ((continuous_norm.pow 2).div_const 2).aestronglyMeasurable
  have h_int_φ₀ : ∫ z : E × E, φ₀ z.1 ∂π = ∫ x : E, φ₀ x ∂μ :=
    integral_fst_of_isCoupling hπ_coup hφ₀_cont.aestronglyMeasurable
  have h_int_ψ₀ : ∫ z : E × E, ψ₀ z.2 ∂π = ∫ x : E, (⟪x, ∇ φ₀ x⟫ - φ₀ x) ∂μ := by
    have hmap : Measure.map (∇ φ₀) μ = ν := hpush.map_eq
    rw [integral_snd_of_isCoupling hπ_coup hψ₀_meas.aestronglyMeasurable, ← hmap,
      integral_map hpush.aemeasurable hψ₀_meas.aestronglyMeasurable]; simp_rw [hψ₀_comp]
  have h_int_inner : ∫ z : E × E, ⟪z.1, z.2⟫ ∂π =
      (∫ x : E, ‖x‖ ^ 2 / 2 ∂μ) + (∫ x : E, ‖∇ φ₀ x‖ ^ 2 / 2 ∂μ) -
        (∫ z : E × E, ‖z.1 - z.2‖ ^ 2 / 2 ∂π) := by
    have heq : (fun z : E × E ↦ ⟪z.1, z.2⟫) =
        fun z : E × E ↦ ‖z.1‖ ^ 2 / 2 + ‖z.2‖ ^ 2 / 2 - ‖z.1 - z.2‖ ^ 2 / 2 := by
      ext z; rw [norm_sub_sq_real]; ring
    have hsum1 : Integrable (fun z : E × E ↦ ‖z.1‖ ^ 2 / 2 + ‖z.2‖ ^ 2 / 2) π :=
      (hπ_fst_sq.div_const 2).add (hπ_snd_sq.div_const 2)
    have hmap : Measure.map (∇ φ₀) μ = ν := hpush.map_eq
    have hnu_int : ∫ y : E, ‖y‖ ^ 2 / 2 ∂ν = ∫ x : E, ‖∇ φ₀ x‖ ^ 2 / 2 ∂μ := by
      rw [← hmap] at hnorm_half_aesm_ν ⊢; exact integral_map hpush.aemeasurable hnorm_half_aesm_ν
    rw [heq, integral_sub hsum1 (hπ_cost_int.div_const 2),
      integral_add (hπ_fst_sq.div_const 2) (hπ_snd_sq.div_const 2),
      integral_fst_of_isCoupling hπ_coup hnorm_half_aesm,
      integral_snd_of_isCoupling hπ_coup hnorm_half_aesm_ν, hnu_int]
  have h_graph : ∫ z : E × E, ‖z.1 - z.2‖ ^ 2 / 2 ∂π₀ =
      (∫ x : E, ‖x‖ ^ 2 / 2 ∂μ) + (∫ x : E, ‖∇ φ₀ x‖ ^ 2 / 2 ∂μ) -
        (∫ x : E, ⟪x, ∇ φ₀ x⟫ ∂μ) := by
    have hcost_aesm : AEStronglyMeasurable (fun z : E × E ↦ ‖z.1 - z.2‖ ^ 2 / 2) π₀ :=
      (((continuous_fst.sub continuous_snd).norm.pow 2).div_const 2).aestronglyMeasurable
    dsimp only [π₀]; rw [TauCeti.integral_graphPlan hpush.aemeasurable hcost_aesm]
    have heq : (fun x : E ↦ ‖x - ∇ φ₀ x‖ ^ 2 / 2) =
        fun x : E ↦ ‖x‖ ^ 2 / 2 + ‖∇ φ₀ x‖ ^ 2 / 2 - ⟪x, ∇ φ₀ x⟫ := by
      ext x; rw [norm_sub_sq_real]; ring
    have hsum2 : Integrable (fun x : E ↦ ‖x‖ ^ 2 / 2 + ‖∇ φ₀ x‖ ^ 2 / 2) μ :=
      (hμ_sq.div_const 2).add (hgrad₀_sq.div_const 2)
    rw [heq, integral_sub hsum2 hinner_μ_int,
      integral_add (hμ_sq.div_const 2) (hgrad₀_sq.div_const 2)]
  have hsum3 : Integrable (fun z : E × E ↦ φ₀ z.1 + ψ₀ z.2) π := hπ_φ₀.add hπ_ψ₀
  rw [integral_sub hsum3 hπ_inner, integral_add hπ_φ₀ hπ_ψ₀,
    h_int_φ₀, h_int_ψ₀, h_int_inner, h_graph, integral_sub hinner_μ_int hφ₀_int]
  ring

private lemma barycentric_projection_sq_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {T S : E → E} (hT_meas : Measurable T) (hS_meas : Measurable S)
    (hS_sq : Integrable (fun x : E ↦ ‖S x‖ ^ 2) μ) (hν_sq : Integrable (fun y : E ↦ ‖y‖ ^ 2) ν)
    {p : E × E → ℝ} (hp_meas : Measurable p) (hp_nonneg : ∀ z : E × E, 0 ≤ p z)
    (hp_int_one : ∀ x : E, ∫ y : E, p (x, y) ∂ν = 1)
    (hπ_coup : TauCeti.IsCoupling ((μ.prod ν).withDensity fun z ↦ ENNReal.ofReal (p z)) μ ν)
    (hbary : ∀ x : E, T x = ∫ y : E, y ∂(ν.withDensity fun y ↦ ENNReal.ofReal (p (x, y)))) :
    ∫ x : E, ‖T x - S x‖ ^ 2 ∂μ ≤
      ∫ z : E × E, ‖z.2 - S z.1‖ ^ 2 ∂((μ.prod ν).withDensity fun z ↦ ENNReal.ofReal (p z)) := by
  let π := (μ.prod ν).withDensity fun z ↦ ENNReal.ofReal (p z)
  have hπ_prob : IsProbabilityMeasure π := hπ_coup.isProbabilityMeasure
  have hp_ofReal_meas : Measurable (fun z : E × E ↦ ENNReal.ofReal (p z)) :=
    ENNReal.measurable_ofReal.comp hp_meas
  have hπ_snd_sq := integrable_snd_of_isCoupling hπ_coup hν_sq
  have hπ_S_sq := integrable_fst_of_isCoupling hπ_coup hS_sq
  have hp_lt_top : ∀ᵐ z ∂(μ.prod ν), ENNReal.ofReal (p z) < ⊤ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have hp_int_prod : Integrable p (μ.prod ν) := by
    have hp_one : Integrable (fun _ : E × E ↦ (1 : ℝ)) π := integrable_const 1
    rw [integrable_withDensity_iff_integrable_smul' hp_ofReal_meas hp_lt_top] at hp_one
    exact hp_one.congr (ae_of_all _ fun z ↦ by simp [ENNReal.toReal_ofReal (hp_nonneg z)])
  have hp_snd_prod : Integrable (fun z : E × E ↦ ‖z.2‖ ^ 2 * p z) (μ.prod ν) := by
    rw [integrable_withDensity_iff_integrable_smul' hp_ofReal_meas hp_lt_top] at hπ_snd_sq
    exact hπ_snd_sq.congr
      (ae_of_all _ fun z ↦ by simp [ENNReal.toReal_ofReal (hp_nonneg z), mul_comm])
  have hp_S_prod : Integrable (fun z : E × E ↦ ‖S z.1‖ ^ 2 * p z) (μ.prod ν) := by
    rw [integrable_withDensity_iff_integrable_smul' hp_ofReal_meas hp_lt_top] at hπ_S_sq
    exact hπ_S_sq.congr
      (ae_of_all _ fun z ↦ by simp [ENNReal.toReal_ofReal (hp_nonneg z), mul_comm])
  have hdom_prod : Integrable (fun z : E × E ↦ ‖z.2 - S z.1‖ ^ 2 * p z) (μ.prod ν) := by
    have haesm : AEStronglyMeasurable (fun z : E × E ↦ ‖z.2 - S z.1‖ ^ 2 * p z) (μ.prod ν) :=
      ((((measurable_snd.sub (hS_meas.comp measurable_fst)).norm.pow_const 2).mul
        hp_meas)).aestronglyMeasurable
    refine ((hp_snd_prod.const_mul 2).add (hp_S_prod.const_mul 2)).mono' haesm
      (ae_of_all _ fun z ↦ ?_)
    simp only [Pi.add_apply, Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hp_nonneg z))]
    have hmul := mul_le_mul_of_nonneg_right (norm_sub_sq_le_two_mul z.2 (S z.1)) (hp_nonneg z)
    linarith
  have hrhs_eq : ∫ z : E × E, ‖z.2 - S z.1‖ ^ 2 ∂π =
      ∫ x : E, ∫ y : E, ‖y - S x‖ ^ 2 * p (x, y) ∂ν ∂μ := by
    rw [integral_withDensity_eq_integral_toReal_smul hp_ofReal_meas hp_lt_top]
    simp_rw [ENNReal.toReal_ofReal (hp_nonneg _), smul_eq_mul]
    rw [integral_prod _ (hdom_prod.congr (ae_of_all _ fun z ↦ mul_comm _ _))]
    congr 1 with x; congr 1 with y; ring
  rw [hrhs_eq]
  have hpt_ae : ∀ᵐ x ∂μ, ‖T x - S x‖ ^ 2 ≤ ∫ y : E, ‖y - S x‖ ^ 2 * p (x, y) ∂ν := by
    filter_upwards [hp_int_prod.prod_right_ae, hp_snd_prod.prod_right_ae] with x hpx hpy2
    have hpx_meas : Measurable (fun y : E ↦ ENNReal.ofReal (p (x, y))) :=
      ENNReal.measurable_ofReal.comp (hp_meas.comp (measurable_const.prodMk measurable_id))
    have hpx_lt : ∀ᵐ y ∂ν, ENNReal.ofReal (p (x, y)) < ⊤ :=
      ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
    have hπx_prob : IsProbabilityMeasure (ν.withDensity fun y ↦ ENNReal.ofReal (p (x, y))) := by
      constructor
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal hpx (ae_of_all _ fun y ↦ hp_nonneg (x, y)),
        hp_int_one x, ENNReal.ofReal_one]
    have hconv_x : ConvexOn ℝ Set.univ (fun y : E ↦ ‖y - S x‖ ^ 2) := by
      have h1 : ConvexOn ℝ Set.univ (fun y : E ↦ ‖y - S x‖) := by
        refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩; dsimp only
        have heq : a • u + b • v - S x = a • (u - S x) + b • (v - S x) := by
          rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, hab, one_smul]
        rw [heq]
        calc ‖a • (u - S x) + b • (v - S x)‖ ≤ ‖a • (u - S x)‖ + ‖b • (v - S x)‖ := norm_add_le _ _
          _ = a * ‖u - S x‖ + b * ‖v - S x‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      exact h1.pow (fun _ _ ↦ norm_nonneg _) 2
    have hy_int : Integrable (fun y : E ↦ y) (ν.withDensity fun y ↦ ENNReal.ofReal (p (x, y))) := by
      rw [integrable_withDensity_iff_integrable_smul' hpx_meas hpx_lt]
      refine (hpy2.add hpx).mono'
        (((ENNReal.measurable_toReal.comp hpx_meas).aestronglyMeasurable).smul
          continuous_id.aestronglyMeasurable) (ae_of_all _ fun y ↦ ?_)
      simp only [Pi.add_apply, ENNReal.toReal_ofReal (hp_nonneg (x, y)), norm_smul,
        Real.norm_of_nonneg (hp_nonneg (x, y))]
      nlinarith [sq_nonneg (‖y‖ - 1), hp_nonneg (x, y)]
    have hysq_int : Integrable (fun y : E ↦ ‖y - S x‖ ^ 2)
        (ν.withDensity fun y ↦ ENNReal.ofReal (p (x, y))) := by
      rw [integrable_withDensity_iff_integrable_smul' hpx_meas hpx_lt]
      refine ((hpy2.const_mul 2).add (hpx.const_mul (2 * ‖S x‖ ^ 2))).mono'
        (((ENNReal.measurable_toReal.comp hpx_meas).aestronglyMeasurable).smul
          ((continuous_id.sub continuous_const).norm.pow 2).aestronglyMeasurable)
        (ae_of_all _ fun y ↦ ?_)
      simp only [Pi.add_apply, smul_eq_mul, ENNReal.toReal_ofReal (hp_nonneg (x, y)),
        Real.norm_of_nonneg (mul_nonneg (hp_nonneg (x, y)) (sq_nonneg _))]
      have hmul := mul_le_mul_of_nonneg_left (norm_sub_sq_le_two_mul y (S x)) (hp_nonneg (x, y))
      linarith
    have hj := hconv_x.map_integral_le (continuous_norm.pow 2 |>.comp
      (continuous_id.sub continuous_const)).continuousOn isClosed_univ
      (ae_of_all _ fun _ ↦ mem_univ _) hy_int hysq_int
    rw [← hbary x, integral_withDensity_eq_integral_toReal_smul hpx_meas hpx_lt] at hj
    refine hj.trans_eq ?_
    congr 1 with y; simp only [ENNReal.toReal_ofReal (hp_nonneg (x, y)), smul_eq_mul, mul_comm]
  exact integral_mono_ae (hdom_prod.integral_prod_left.mono'
      ((hT_meas.sub hS_meas).norm.pow_const 2).aestronglyMeasurable
      (by filter_upwards [hpt_ae] with x hx; rwa [Real.norm_of_nonneg (sq_nonneg _)]))
    hdom_prod.integral_prod_left hpt_ae

/-- Coupling-level Fenchel–Young transport-cost bound: for any coupling `π ∈ Π(μ, ν)` and $C^1$
convex potential $\varphi_0$ with $L$-Lipschitz gradient ($L > 0$) pushing $\mu$ to $\nu$,
$$\int \|y - \nabla\varphi_0(x)\|^2\,d\pi(x, y) \le
2L\left(\int \frac{1}{2}\|x - y\|^2\,d\pi - \int \frac{1}{2}\|x - y\|^2\,d\pi_0\right).$$ -/
theorem integral_norm_snd_sub_gradient_sq_le_two_mul_lipschitz_mul_cost_sub {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ2 : TauCeti.HasFiniteMoment 2 μ) (hν2 : TauCeti.HasFiniteMoment 2 ν)
    {φ₀ : E → ℝ} (hconv : ConvexOn ℝ Set.univ φ₀) (hC1 : ContDiff ℝ 1 φ₀)
    {L : ℝ} (hL : 0 < L) (hlip : ∀ u v : E, ‖∇ φ₀ u - ∇ φ₀ v‖ ≤ L * ‖u - v‖)
    (hpush : HasLaw (∇ φ₀) ν μ) {π : Measure (E × E)} (hπ_coup : TauCeti.IsCoupling π μ ν) :
    ∫ z : E × E, ‖z.2 - ∇ φ₀ z.1‖ ^ 2 ∂π ≤ 2 * L *
      ((∫ z : E × E, ‖z.1 - z.2‖ ^ 2 / 2 ∂π) -
       (∫ z : E × E, ‖z.1 - z.2‖ ^ 2 / 2 ∂(TauCeti.graphPlan (∇ φ₀) μ))) := by
  have hgrad₀_cont : Continuous (∇ φ₀) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hC1.continuous_fderiv one_ne_zero)
  obtain ⟨hfy_int, hint_lhs, h_rhs_id⟩ :=
    integral_fenchelYoung_eq_cost_sub hμ2 hν2 hconv hC1 hlip hpush hπ_coup
  let ψ₀ : E → ℝ := fun y ↦
    (TauCeti.fenchelConjugate (innerₗ E) (fun w ↦ (φ₀ w : EReal)) y).toReal
  have hstep2 : ∫ z : E × E, ‖z.2 - ∇ φ₀ z.1‖ ^ 2 ∂π ≤
      2 * L * ∫ z : E × E, (φ₀ z.1 + ψ₀ z.2 - ⟪z.1, z.2⟫) ∂π := by
    have hrange_meas : MeasurableSet (Set.range (∇ φ₀)) := by
      rw [← Set.image_univ]; obtain ⟨K, hKc, hKu⟩ := isSigmaCompact_univ.image hgrad₀_cont
      rw [← hKu]; exact MeasurableSet.iUnion fun n ↦ (hKc n).isClosed.measurableSet
    have hν_range : ∀ᵐ y ∂ν, y ∈ Set.range (∇ φ₀) := by
      have hmap : Measure.map (∇ φ₀) μ = ν := hpush.map_eq
      rw [← hmap]; exact (ae_map_iff hpush.aemeasurable hrange_meas).mpr
        (ae_of_all _ fun w ↦ Set.mem_range_self w)
    have hπ_range : ∀ᵐ z ∂π, z.2 ∈ Set.range (∇ φ₀) := by
      rw [ae_iff]
      have hpre : {z : E × E | ¬ z.2 ∈ Set.range (∇ φ₀)} = Prod.snd ⁻¹' (Set.range (∇ φ₀))ᶜ := rfl
      have hmap : Measure.map Prod.snd π = ν := hπ_coup.snd_eq
      rw [hpre, ← Measure.map_apply measurable_snd hrange_meas.compl, hmap]
      exact ae_iff.mp hν_range
    have hpt : ∀ᵐ z ∂π, ‖z.2 - ∇ φ₀ z.1‖ ^ 2 ≤ 2 * L * (φ₀ z.1 + ψ₀ z.2 - ⟪z.1, z.2⟫) := by
      filter_upwards [hπ_range] with z ⟨w, hw⟩
      have hy_ne_top : TauCeti.fenchelConjugate (innerₗ E) (fun u ↦ (φ₀ u : EReal)) z.2 ≠ ⊤ := by
        rw [← hw, fenchelConjugate_gradient_eq hconv hC1 w]; exact EReal.coe_ne_top _
      have hco := cocoercive_fenchelYoung_of_convex_lipschitz_gradient hC1 hL hlip z.1 z.2 hy_ne_top
      dsimp only [ψ₀]; have hmul := mul_le_mul_of_nonneg_left hco (by positivity : 0 ≤ 2 * L)
      have hcancel : 2 * L * ((1 / (2 * L)) * ‖z.2 - ∇ φ₀ z.1‖ ^ 2) = ‖z.2 - ∇ φ₀ z.1‖ ^ 2 := by
        field_simp
      linarith
    rw [← integral_const_mul]
    exact integral_mono_ae hint_lhs (hfy_int.const_mul (2 * L)) hpt
  exact hstep2.trans_eq (by rw [h_rhs_id])

/-- **Bregman–transport-cost $L^2(\mu)$ gradient stability.** Suppose $\varphi_0 : E \to \mathbb{R}$
is convex and $C^1$ with $L$-Lipschitz gradient ($L > 0$), $\nabla\varphi_0$ pushes $\mu$ forward
to $\nu$ with graph plan $\pi_0$, and $\pi$ is a coupling of $\mu, \nu$ with density $p \ge 0$
against $\mu \otimes \nu$ whose conditional expectation $\nabla\varphi_\varepsilon(x) =
\int y\,d\pi_x(y)$ satisfies $\int p(x, y)\,d\nu(y) = 1$. Then
$$\|\nabla\varphi_\varepsilon - \nabla\varphi_0\|_{L^2(\mu)}^2 \le
2L\left(\int \frac{1}{2}\|x - y\|^2\,d\pi - \int \frac{1}{2}\|x - y\|^2\,d\pi_0\right).$$ -/
theorem integral_norm_gradient_sub_sq_le_two_mul_lipschitz_mul_cost_sub {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ2 : TauCeti.HasFiniteMoment 2 μ) (hν2 : TauCeti.HasFiniteMoment 2 ν)
    {φ₀ φ_ε : E → ℝ} (hconv : ConvexOn ℝ Set.univ φ₀) (hC1 : ContDiff ℝ 1 φ₀)
    {L : ℝ} (hL : 0 < L) (hlip : ∀ u v : E, ‖∇ φ₀ u - ∇ φ₀ v‖ ≤ L * ‖u - v‖)
    (hpush : HasLaw (∇ φ₀) ν μ)
    {p : E × E → ℝ} (hp_meas : Measurable p) (hp_nonneg : ∀ z : E × E, 0 ≤ p z)
    (hp_int_one : ∀ x : E, ∫ y : E, p (x, y) ∂ν = 1)
    (hπ_coup : TauCeti.IsCoupling ((μ.prod ν).withDensity fun z ↦ ENNReal.ofReal (p z)) μ ν)
    (hbary : ∀ x : E, ∇ φ_ε x =
      ∫ y : E, y ∂(ν.withDensity fun y ↦ ENNReal.ofReal (p (x, y)))) :
    ∫ x : E, ‖∇ φ_ε x - ∇ φ₀ x‖ ^ 2 ∂μ ≤ 2 * L *
      ((∫ z : E × E, ‖z.1 - z.2‖ ^ 2 / 2 ∂((μ.prod ν).withDensity fun z ↦ ENNReal.ofReal (p z))) -
       (∫ z : E × E, ‖z.1 - z.2‖ ^ 2 / 2 ∂(TauCeti.graphPlan (∇ φ₀) μ))) := by
  have hgrad₀_cont : Continuous (∇ φ₀) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hC1.continuous_fderiv one_ne_zero)
  have hgrad₀_meas : Measurable (∇ φ₀) := hgrad₀_cont.measurable
  have hgradε_meas : Measurable (∇ φ_ε) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.measurable.comp (measurable_fderiv ℝ φ_ε)
  have hν_sq : Integrable (fun y : E ↦ ‖y‖ ^ 2) ν := by
    simpa using (hν2.memLp_id.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top)
  have hgrad₀_sq : Integrable (fun x : E ↦ ‖∇ φ₀ x‖ ^ 2) μ := by
    have hmap : Measure.map (∇ φ₀) μ = ν := hpush.map_eq
    have hν' : Integrable (fun y : E ↦ ‖y‖ ^ 2) (Measure.map (∇ φ₀) μ) := hmap ▸ hν_sq
    exact hν'.comp_aemeasurable hpush.aemeasurable
  have hstep1 := barycentric_projection_sq_le hgradε_meas hgrad₀_meas hgrad₀_sq hν_sq
    hp_meas hp_nonneg hp_int_one hπ_coup hbary
  exact hstep1.trans
    (integral_norm_snd_sub_gradient_sq_le_two_mul_lipschitz_mul_cost_sub
      hμ2 hν2 hconv hC1 hL hlip hpush hπ_coup)

/-! ### 3. Potential uniqueness and automatic $L^2(\mu)$ membership -/

/-- On a full-support Gibbs measure $\mu = e^{-V}\,d\mathrm{vol}$ with finite second moment, any
two differentiable Brenier potentials $\varphi_1, \varphi_2$ with continuous gradients pushing
$\mu$ to $\nu$ optimally have identical gradients everywhere. -/
theorem gradient_eq_of_isKantorovichOptimalTransportMap {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {V : E → ℝ} {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ_dens : IsGibbsDensityMeasure V μ) (hV_meas : Measurable V)
    (hμ2 : TauCeti.HasFiniteMoment 2 μ) (hν2 : TauCeti.HasFiniteMoment 2 ν)
    {φ₁ φ₂ : E → ℝ} (hgrad₁_cont : Continuous (∇ φ₁)) (hgrad₂_cont : Continuous (∇ φ₂))
    (hopt₁ : TauCeti.IsKantorovichOptimalTransportMap (quadraticCost E) μ ν (∇ φ₁))
    (hopt₂ : TauCeti.IsKantorovichOptimalTransportMap (quadraticCost E) μ ν (∇ φ₂)) :
    ∇ φ₁ = ∇ φ₂ := by
  have hc_aesm : AEMeasurable (quadraticCost E) (TauCeti.graphPlan (∇ φ₁) μ) :=
    (measurable_quadraticCost E).aemeasurable
  have hc_aesm₂ : AEMeasurable (quadraticCost E) (TauCeti.graphPlan (∇ φ₂) μ) :=
    (measurable_quadraticCost E).aemeasurable
  have hπ₁ := (TauCeti.isKantorovichOptimalTransportMap_iff_isOptimalCoupling_graphPlan
    hopt₁.toHasLaw hc_aesm).1 hopt₁
  have hπ₂ := (TauCeti.isKantorovichOptimalTransportMap_iff_isOptimalCoupling_graphPlan
    hopt₂.toHasLaw hc_aesm₂).1 hopt₂
  have hfin : TauCeti.transportCost (quadraticCost E) μ ν ≠ ⊤ := by
    rw [← hπ₁.lintegral_eq, quadraticCost_def E,
      hπ₁.toIsCoupling.lintegral_norm_sub_sq_div_two hμ2.memLp_id hν2.memLp_id]
    exact ENNReal.ofReal_ne_top
  rw [quadraticCost_def E] at hπ₁ hπ₂ hfin
  have hgp_eq : TauCeti.graphPlan (∇ φ₁) μ = TauCeti.graphPlan (∇ φ₂) μ :=
    hπ₁.unique hμ_dens.absolutelyContinuous hπ₂ hfin
  have hae_μ : ∇ φ₁ =ᵐ[μ] ∇ φ₂ :=
    (TauCeti.graphPlan_eq_graphPlan_iff hopt₁.toHasLaw.aemeasurable
      hopt₂.toHasLaw.aemeasurable).1 hgp_eq
  exact Measure.eq_of_ae_eq ((hμ_dens.ae_volume_iff hV_meas).mp hae_μ) hgrad₁_cont hgrad₂_cont

/-- Consequently, two differentiable Brenier potentials $\varphi_1, \varphi_2$ with continuous
gradients differ globally by an additive constant on $E$. -/
theorem eq_add_const_of_isKantorovichOptimalTransportMap {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {V : E → ℝ} {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ_dens : IsGibbsDensityMeasure V μ) (hV_meas : Measurable V)
    (hμ2 : TauCeti.HasFiniteMoment 2 μ) (hν2 : TauCeti.HasFiniteMoment 2 ν)
    {φ₁ φ₂ : E → ℝ} (hφ₁_diff : Differentiable ℝ φ₁) (hφ₂_diff : Differentiable ℝ φ₂)
    (hgrad₁_cont : Continuous (∇ φ₁)) (hgrad₂_cont : Continuous (∇ φ₂))
    (hopt₁ : TauCeti.IsKantorovichOptimalTransportMap (quadraticCost E) μ ν (∇ φ₁))
    (hopt₂ : TauCeti.IsKantorovichOptimalTransportMap (quadraticCost E) μ ν (∇ φ₂)) :
    ∃ c : ℝ, φ₁ = fun x ↦ φ₂ x + c := by
  have hgrad_eq := gradient_eq_of_isKantorovichOptimalTransportMap hμ_dens hV_meas hμ2 hν2
    hgrad₁_cont hgrad₂_cont hopt₁ hopt₂
  refine ⟨φ₁ 0 - φ₂ 0, funext fun x ↦ ?_⟩
  have hfd0 : ∀ w : E, ‖fderiv ℝ (fun z ↦ φ₁ z - φ₂ z) w‖ ≤ 0 := fun w ↦ by
    have hfd : fderiv ℝ (fun z ↦ φ₁ z - φ₂ z) w = fderiv ℝ φ₁ w - fderiv ℝ φ₂ w :=
      fderiv_sub (hφ₁_diff w) (hφ₂_diff w)
    have h1 : fderiv ℝ φ₁ w = (InnerProductSpace.toDual ℝ E) (∇ φ₁ w) :=
      ((hφ₁_diff w).hasGradientAt.hasFDerivAt).fderiv
    have h2 : fderiv ℝ φ₂ w = (InnerProductSpace.toDual ℝ E) (∇ φ₂ w) :=
      ((hφ₂_diff w).hasGradientAt.hasFDerivAt).fderiv
    rw [hfd, h1, h2, hgrad_eq, sub_self, norm_zero]
  have hmvt := convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun w _ ↦ (hφ₁_diff w).sub (hφ₂_diff w)) (fun w _ ↦ hfd0 w) (mem_univ 0) (mem_univ x)
  rw [zero_mul, Real.norm_eq_abs, abs_nonpos_iff] at hmvt
  change (φ₁ x - φ₂ x) - (φ₁ 0 - φ₂ 0) = 0 at hmvt
  linarith

/-- On a full-support Gibbs measure $\mu = e^{-V}\,d\mathrm{vol}$, any two continuous entropic
potentials $\varphi_1, \varphi_2$ solving `IsEntropicPotentialPair` at temperature $\varepsilon > 0$
differ globally by an additive constant on $E$. -/
theorem eq_add_const_of_isEntropicPotentialPair {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {V : E → ℝ} {μ ν : Measure E} {ε : ℝ}
    (hμ_dens : IsGibbsDensityMeasure V μ) (hV_meas : Measurable V)
    {φ₁ ψ₁ φ₂ ψ₂ : E → ℝ}
    (hpair₁ : IsEntropicPotentialPair ε μ ν φ₁ ψ₁)
    (hpair₂ : IsEntropicPotentialPair ε μ ν φ₂ ψ₂)
    (hφ₁_cont : Continuous φ₁) (hφ₂_cont : Continuous φ₂) :
    ∃ c : ℝ, φ₁ = fun x ↦ φ₂ x + c := by
  obtain ⟨hμ_prob, hν_prob, hε, hφ₁_m, hψ₁_m, hφ₁_i, hψ₁_i, hπ₁⟩ :=
    (isEntropicPotentialPair_iff ε μ ν φ₁ ψ₁).mp hpair₁
  obtain ⟨_, _, _, hφ₂_m, hψ₂_m, hφ₂_i, hψ₂_i, hπ₂⟩ :=
    (isEntropicPotentialPair_iff ε μ ν φ₂ ψ₂).mp hpair₂
  let p₁ : E × E → ℝ := entropicGibbsDensity ε φ₁ ψ₁
  let p₂ : E × E → ℝ := entropicGibbsDensity ε φ₂ ψ₂
  let π₁ := (μ.prod ν).withDensity fun z ↦ ENNReal.ofReal (p₁ z)
  let π₂ := (μ.prod ν).withDensity fun z ↦ ENNReal.ofReal (p₂ z)
  let d : E × E → ℝ := fun z ↦ ((φ₂ z.1 - φ₁ z.1) + (ψ₂ z.2 - ψ₁ z.2)) / ε
  have hp₁_meas : Measurable (fun z : E × E ↦ ENNReal.ofReal (p₁ z)) :=
    ENNReal.measurable_ofReal.comp (measurable_entropicGibbsDensity ε hφ₁_m hψ₁_m)
  have hp₂_meas : Measurable (fun z : E × E ↦ ENNReal.ofReal (p₂ z)) :=
    ENNReal.measurable_ofReal.comp (measurable_entropicGibbsDensity ε hφ₂_m hψ₂_m)
  have hp₁_lt : ∀ᵐ z ∂(μ.prod ν), ENNReal.ofReal (p₁ z) < ⊤ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have hp₂_lt : ∀ᵐ z ∂(μ.prod ν), ENNReal.ofReal (p₂ z) < ⊤ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have hd_eq : d = (fun z : E × E ↦ (φ₂ z.1 - φ₁ z.1) / ε) +
      fun z : E × E ↦ (ψ₂ z.2 - ψ₁ z.2) / ε :=
    funext fun z ↦ by dsimp only [d, Pi.add_apply]; ring
  have hd_π₁ : Integrable d π₁ := by
    rw [hd_eq]
    exact (integrable_fst_of_isCoupling hπ₁ ((hφ₂_i.sub hφ₁_i).div_const ε)).add
      (integrable_snd_of_isCoupling hπ₁ ((hψ₂_i.sub hψ₁_i).div_const ε))
  have hd_π₂ : Integrable d π₂ := by
    rw [hd_eq]
    exact (integrable_fst_of_isCoupling hπ₂ ((hφ₂_i.sub hφ₁_i).div_const ε)).add
      (integrable_snd_of_isCoupling hπ₂ ((hψ₂_i.sub hψ₁_i).div_const ε))
  have hint_eq : ∫ z : E × E, d z ∂π₁ = ∫ z : E × E, d z ∂π₂ := by
    have h₁ : ∫ z : E × E, d z ∂π₁ =
        (∫ x : E, (φ₂ x - φ₁ x) / ε ∂μ) + ∫ y : E, (ψ₂ y - ψ₁ y) / ε ∂ν := by
      have h_add := integral_add
        (integrable_fst_of_isCoupling hπ₁ ((hφ₂_i.sub hφ₁_i).div_const ε))
        (integrable_snd_of_isCoupling hπ₁ ((hψ₂_i.sub hψ₁_i).div_const ε))
      simp only [Pi.sub_apply] at h_add
      have h_eq : d = fun z : E × E ↦ (φ₂ z.1 - φ₁ z.1) / ε + (ψ₂ z.2 - ψ₁ z.2) / ε :=
        funext fun z ↦ by dsimp only [d]; ring
      change ∫ z : E × E, d z ∂((μ.prod ν).withDensity fun z ↦
        ENNReal.ofReal (Real.exp ((⟪z.1, z.2⟫ - φ₁ z.1 - ψ₁ z.2) / ε))) = _
      rw [h_eq, h_add]
      have hf1 := integral_fst_of_isCoupling hπ₁
        ((hφ₂_m.sub hφ₁_m).div_const ε).aestronglyMeasurable
      have hg1 := integral_snd_of_isCoupling hπ₁
        ((hψ₂_m.sub hψ₁_m).div_const ε).aestronglyMeasurable
      simp only [Pi.sub_apply] at hf1 hg1
      rw [hf1, hg1]
    have h₂ : ∫ z : E × E, d z ∂π₂ =
        (∫ x : E, (φ₂ x - φ₁ x) / ε ∂μ) + ∫ y : E, (ψ₂ y - ψ₁ y) / ε ∂ν := by
      have h_add := integral_add
        (integrable_fst_of_isCoupling hπ₂ ((hφ₂_i.sub hφ₁_i).div_const ε))
        (integrable_snd_of_isCoupling hπ₂ ((hψ₂_i.sub hψ₁_i).div_const ε))
      simp only [Pi.sub_apply] at h_add
      have h_eq : d = fun z : E × E ↦ (φ₂ z.1 - φ₁ z.1) / ε + (ψ₂ z.2 - ψ₁ z.2) / ε :=
        funext fun z ↦ by dsimp only [d]; ring
      change ∫ z : E × E, d z ∂((μ.prod ν).withDensity fun z ↦
        ENNReal.ofReal (Real.exp ((⟪z.1, z.2⟫ - φ₂ z.1 - ψ₂ z.2) / ε))) = _
      rw [h_eq, h_add]
      have hf2 := integral_fst_of_isCoupling hπ₂
        ((hφ₂_m.sub hφ₁_m).div_const ε).aestronglyMeasurable
      have hg2 := integral_snd_of_isCoupling hπ₂
        ((hψ₂_m.sub hψ₁_m).div_const ε).aestronglyMeasurable
      simp only [Pi.sub_apply] at hf2 hg2
      rw [hf2, hg2]
    rw [h₁, h₂]
  have hp₁d_int : Integrable (fun z : E × E ↦ p₁ z * d z) (μ.prod ν) := by
    rw [integrable_withDensity_iff_integrable_smul' hp₁_meas hp₁_lt] at hd_π₁
    exact hd_π₁.congr (ae_of_all _ fun z ↦ by
      dsimp only
      rw [smul_eq_mul, ENNReal.toReal_ofReal (entropicGibbsDensity_pos ε φ₁ ψ₁ z).le])
  have hp₂d_int : Integrable (fun z : E × E ↦ p₂ z * d z) (μ.prod ν) := by
    rw [integrable_withDensity_iff_integrable_smul' hp₂_meas hp₂_lt] at hd_π₂
    exact hd_π₂.congr (ae_of_all _ fun z ↦ by
      dsimp only
      rw [smul_eq_mul, ENNReal.toReal_ofReal (entropicGibbsDensity_pos ε φ₂ ψ₂ z).le])
  have hdiff_zero : ∫ z : E × E, (p₁ z - p₂ z) * d z ∂(μ.prod ν) = 0 := by
    have hp₁_int_eq : ∫ z : E × E, p₁ z * d z ∂(μ.prod ν) = ∫ z : E × E, d z ∂π₁ := by
      rw [integral_withDensity_eq_integral_toReal_smul hp₁_meas hp₁_lt]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      dsimp only
      rw [smul_eq_mul, ENNReal.toReal_ofReal (entropicGibbsDensity_pos ε φ₁ ψ₁ z).le]
    have hp₂_int_eq : ∫ z : E × E, p₂ z * d z ∂(μ.prod ν) = ∫ z : E × E, d z ∂π₂ := by
      rw [integral_withDensity_eq_integral_toReal_smul hp₂_meas hp₂_lt]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      dsimp only
      rw [smul_eq_mul, ENNReal.toReal_ofReal (entropicGibbsDensity_pos ε φ₂ ψ₂ z).le]
    simp_rw [sub_mul]
    rw [integral_sub hp₁d_int hp₂d_int, hp₁_int_eq, hp₂_int_eq, hint_eq, sub_self]
  have hnonneg : 0 ≤ (fun z : E × E ↦ (p₁ z - p₂ z) * d z) := fun z ↦ by
    dsimp only [Pi.zero_apply]
    have hrat : p₁ z = p₂ z * Real.exp (d z) := by
      dsimp only [p₁, p₂, d]
      rw [entropicGibbsDensity_apply, entropicGibbsDensity_apply, ← Real.exp_add]; congr 1; ring
    rw [hrat]
    have hexp_nn : 0 ≤ (Real.exp (d z) - 1) * d z := by
      rcases le_or_gt 0 (d z) with hd | hd
      · exact mul_nonneg (sub_nonneg.mpr (Real.one_le_exp hd)) hd
      · exact mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.mpr (Real.exp_lt_one_iff.mpr hd).le) hd.le
    calc (p₂ z * Real.exp (d z) - p₂ z) * d z
        = p₂ z * ((Real.exp (d z) - 1) * d z) := by ring
      _ ≥ 0 := mul_nonneg (entropicGibbsDensity_pos ε φ₂ ψ₂ z).le hexp_nn
  have hsub_int : Integrable (fun z : E × E ↦ (p₁ z - p₂ z) * d z) (μ.prod ν) :=
    (hp₁d_int.sub hp₂d_int).congr (ae_of_all _ fun z ↦ by simp [sub_mul])
  have hae_zero : (fun z : E × E ↦ (p₁ z - p₂ z) * d z) =ᵐ[μ.prod ν] 0 :=
    (integral_eq_zero_iff_of_nonneg hnonneg hsub_int).mp hdiff_zero
  have hae_d0 : ∀ᵐ z ∂(μ.prod ν), d z = 0 := hae_zero.mono fun z hz ↦ by
    have hrat : p₁ z = p₂ z * Real.exp (d z) := by
      dsimp only [p₁, p₂, d]
      rw [entropicGibbsDensity_apply, entropicGibbsDensity_apply, ← Real.exp_add]; congr 1; ring
    by_contra hd0
    have hexp_ne : Real.exp (d z) - 1 ≠ 0 := by
      rcases lt_or_gt_of_ne hd0 with hlt | hgt
      · linarith [Real.exp_lt_one_iff.mpr hlt]
      · linarith [Real.one_lt_exp_iff.mpr hgt]
    have hp_ne : p₁ z - p₂ z ≠ 0 := by
      rw [hrat]; intro h
      have hmul : p₂ z * (Real.exp (d z) - 1) = 0 := by linarith
      rcases mul_eq_zero.mp hmul with h2 | h3
      · exact (entropicGibbsDensity_pos ε φ₂ ψ₂ z).ne' h2
      · exact hexp_ne h3
    exact hp_ne ((mul_eq_zero.mp hz).resolve_right hd0)
  have hae_swap : ∀ᵐ w ∂(ν.prod μ), d w.swap = 0 := by
    rw [← Measure.prod_swap]
    have hd_m : Measurable d :=
      (((hφ₂_m.sub hφ₁_m).comp measurable_fst).add
        ((hψ₂_m.sub hψ₁_m).comp measurable_snd)).div_const ε
    refine (ae_map_iff measurable_swap.aemeasurable
      ((measurableSet_singleton (0 : ℝ)).preimage (hd_m.comp measurable_swap))).mpr ?_
    filter_upwards [hae_d0] with z hz
    simpa using hz
  have hae_y : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, d (x, y) = 0 := Measure.ae_ae_of_ae_prod hae_swap
  obtain ⟨y₀, hy₀⟩ := hae_y.exists
  have hconst_μ : (fun x : E ↦ φ₁ x - φ₂ x) =ᵐ[μ] fun _ ↦ ψ₂ y₀ - ψ₁ y₀ :=
    hy₀.mono fun x hx ↦ by
      have hnum : (φ₂ x - φ₁ x) + (ψ₂ y₀ - ψ₁ y₀) = 0 := by
        dsimp only [d] at hx; exact (div_eq_zero_iff.mp hx).resolve_right hε.ne'
      linarith
  have hconst_vol := (hμ_dens.ae_volume_iff hV_meas).mp hconst_μ
  have hconst_eq : (fun x : E ↦ φ₁ x - φ₂ x) = fun _ ↦ ψ₂ y₀ - ψ₁ y₀ :=
    Measure.eq_of_ae_eq hconst_vol (hφ₁_cont.sub hφ₂_cont) continuous_const
  exact ⟨ψ₂ y₀ - ψ₁ y₀, funext fun x ↦ by
    have hx := congrFun hconst_eq x
    linarith⟩

/-- Consequently, any two continuous entropic potentials solving `IsEntropicPotentialPair` at
temperature $\varepsilon > 0$ on a Gibbs measure $\mu$ have identical gradients everywhere. -/
theorem gradient_eq_of_isEntropicPotentialPair {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {V : E → ℝ} {μ ν : Measure E} {ε : ℝ}
    (hμ_dens : IsGibbsDensityMeasure V μ) (hV_meas : Measurable V)
    {φ₁ ψ₁ φ₂ ψ₂ : E → ℝ}
    (hpair₁ : IsEntropicPotentialPair ε μ ν φ₁ ψ₁)
    (hpair₂ : IsEntropicPotentialPair ε μ ν φ₂ ψ₂)
    (hφ₁_cont : Continuous φ₁) (hφ₂_cont : Continuous φ₂) :
    ∇ φ₁ = ∇ φ₂ := by
  obtain ⟨c, hc⟩ := eq_add_const_of_isEntropicPotentialPair hμ_dens hV_meas
    hpair₁ hpair₂ hφ₁_cont hφ₂_cont
  rw [hc]; ext x; simp [gradient, fderiv_add_const]

/-- Any $C^2$ function $\varphi$ with bounded Hessian $\|D^2 \varphi(x)\| \le L$ ($0 \le L$)
belongs to $L^2(\mu)$ whenever $\mu$ has finite fourth moment (`TauCeti.HasFiniteMoment 4 μ`). -/
theorem memLp_two_of_hessian_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] (hμ4 : TauCeti.HasFiniteMoment 4 μ)
    {φ : E → ℝ} (hφ2 : ContDiff ℝ 2 φ) {L : ℝ} (hL : 0 ≤ L)
    (hhess : ∀ x : E, ‖iteratedFDeriv ℝ 2 φ x‖ ≤ L) : MemLp φ 2 μ := by
  have hlip : ∀ u v : E, ‖∇ φ u - ∇ φ v‖ ≤ L * ‖u - v‖ := by
    intro u v
    have hfd_diff : Differentiable ℝ (∇ φ) :=
      ((InnerProductSpace.toDual ℝ E).symm.contDiff.comp
        (hφ2.fderiv_right (m := 1) (by norm_num))).differentiable one_ne_zero
    refine convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun w _ ↦ hfd_diff w)
      (fun w _ ↦ ContinuousLinearMap.opNorm_le_bound _ hL fun z ↦ ?_) (mem_univ v) (mem_univ u)
    have heq : ∇ φ = (InnerProductSpace.toDual ℝ E).symm ∘ fderiv ℝ φ := by
      ext x; simp [gradient]
    have hcomp : fderiv ℝ (∇ φ) w z =
        (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fderiv ℝ φ) w z) := by
      rw [heq, fderiv_comp _ (InnerProductSpace.toDual ℝ E).symm.differentiableAt
        ((hφ2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero w),
        LinearIsometryEquiv.fderiv, ContinuousLinearMap.comp_apply]
      rfl
    rw [hcomp, LinearIsometryEquiv.norm_map]
    have hnorm2 : ‖fderiv ℝ (fderiv ℝ φ) w‖ = ‖iteratedFDeriv ℝ 2 φ w‖ := by
      rw [← norm_iteratedFDeriv_one (fderiv ℝ φ), norm_iteratedFDeriv_fderiv]
    calc ‖fderiv ℝ (fderiv ℝ φ) w z‖
        ≤ ‖fderiv ℝ (fderiv ℝ φ) w‖ * ‖z‖ := (fderiv ℝ (fderiv ℝ φ) w).le_opNorm z
      _ = ‖iteratedFDeriv ℝ 2 φ w‖ * ‖z‖ := by rw [hnorm2]
      _ ≤ L * ‖z‖ := mul_le_mul_of_nonneg_right (hhess w) (norm_nonneg z)
  have hpt_abs : ∀ x : E, |φ x| ≤ (|φ 0| + ‖∇ φ 0‖) + (‖∇ φ 0‖ + L) * ‖x‖ ^ 2 := fun x ↦ by
    have hmvt := (convex_closedBall (0 : E) ‖x‖).norm_image_sub_le_of_norm_fderiv_le
      (C := ‖∇ φ 0‖ + L * ‖x‖) (fun w _ ↦ hφ2.differentiable two_ne_zero w)
      (fun w hw ↦ by
        rw [← toDual_gradient (𝕜 := ℝ), LinearIsometryEquiv.norm_map]
        have htri : ‖∇ φ w‖ ≤ ‖∇ φ 0‖ + ‖∇ φ w - ∇ φ 0‖ := by
          simpa using norm_add_le (∇ φ 0) (∇ φ w - ∇ φ 0)
        have hw_le : ‖w‖ ≤ ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
        have hwl : ‖∇ φ w - ∇ φ 0‖ ≤ L * ‖w‖ := by simpa using hlip w 0
        have hmul : L * ‖w‖ ≤ L * ‖x‖ := mul_le_mul_of_nonneg_left hw_le hL
        linarith)
      (Metric.mem_closedBall_self (norm_nonneg x))
      (Metric.mem_closedBall.mpr (by rw [dist_zero_right]))
    rw [Real.norm_eq_abs, sub_zero] at hmvt
    have htri : |φ x| ≤ |φ 0| + |φ x - φ 0| := by simpa using abs_add_le (φ 0) (φ x - φ 0)
    have hnorm1 : ‖x‖ ≤ 1 + ‖x‖ ^ 2 := by nlinarith [sq_nonneg (‖x‖ - 1)]
    have h1 : (‖∇ φ 0‖ + L * ‖x‖) * ‖x‖ = ‖∇ φ 0‖ * ‖x‖ + L * ‖x‖ ^ 2 := by ring
    nlinarith [mul_le_mul_of_nonneg_left hnorm1 (norm_nonneg (∇ φ 0))]
  have h4 : Integrable (fun x : E ↦ ‖x‖ ^ 4) μ := by
    have hr : Integrable (fun x : E ↦ ‖x‖ ^ (4 : ℝ)) μ := by
      simpa using hμ4.memLp_id.integrable_norm_rpow (by norm_num) ENNReal.ofNat_ne_top
    simpa [Real.rpow_natCast] using hr
  let A : ℝ := |φ 0| + ‖∇ φ 0‖
  let B : ℝ := ‖∇ φ 0‖ + L
  have hsq_int : Integrable (fun x : E ↦ φ x ^ 2) μ := by
    refine ((integrable_const (2 * A ^ 2)).add (h4.const_mul (2 * B ^ 2))).mono'
      (hφ2.continuous.pow 2).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hab := hpt_abs x
    have hsq1 : φ x ^ 2 ≤ (A + B * ‖x‖ ^ 2) ^ 2 := by
      rw [← sq_abs (φ x)]
      exact pow_le_pow_left₀ (abs_nonneg _) hab 2
    have hsq2 : (A + B * ‖x‖ ^ 2) ^ 2 ≤ 2 * A ^ 2 + 2 * B ^ 2 * ‖x‖ ^ 4 := by
      nlinarith [sq_nonneg (A - B * ‖x‖ ^ 2)]
    exact hsq1.trans hsq2
  exact (memLp_two_iff_integrable_sq hφ2.continuous.aestronglyMeasurable).mpr hsq_int

/-- Any continuous $L$-Lipschitz vector field $T : E \to E$ belongs to $L^2(\mu)$
whenever $\mu$ has finite second moment (`TauCeti.HasFiniteMoment 2 μ`). -/
theorem memLp_two_gradient_of_lipschitz {E : Type*} [NormedAddCommGroup E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] (hμ2 : TauCeti.HasFiniteMoment 2 μ)
    {T : E → E} (hT_cont : Continuous T) {L : ℝ}
    (hlip : ∀ u v : E, ‖T u - T v‖ ≤ L * ‖u - v‖) : MemLp T 2 μ := by
  have hμ_sq : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ := by
    simpa using (hμ2.memLp_id.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top)
  have hsq_int : Integrable (fun x : E ↦ ‖T x‖ ^ 2) μ := by
    refine ((integrable_const (2 * ‖T 0‖ ^ 2)).add (hμ_sq.const_mul (2 * L ^ 2))).mono'
      (hT_cont.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have htri : ‖T x‖ ≤ ‖T 0‖ + L * ‖x‖ := by
      have h1 : ‖T x‖ ≤ ‖T 0‖ + ‖T x - T 0‖ := by simpa using norm_add_le (T 0) (T x - T 0)
      have h2 := hlip x 0
      rw [sub_zero] at h2
      linarith
    have hsq1 : ‖T x‖ ^ 2 ≤ (‖T 0‖ + L * ‖x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hsq2 : (‖T 0‖ + L * ‖x‖) ^ 2 ≤ 2 * ‖T 0‖ ^ 2 + 2 * L ^ 2 * ‖x‖ ^ 2 := by
      nlinarith [sq_nonneg (‖T 0‖ - L * ‖x‖)]
    exact hsq1.trans hsq2
  exact (memLp_two_iff_integrable_sq_norm hT_cont.aestronglyMeasurable).mpr hsq_int

end Papers.arxiv_2502_00084

end

end
