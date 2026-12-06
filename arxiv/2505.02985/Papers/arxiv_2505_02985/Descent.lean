module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Partohaghighi, Roummel Marcia,
   YangQuan Chen, "More Optimal Fractional-Order Stochastic Gradient Descent for Non-Convex
   Optimization Problems", arXiv:2505.02985 (v1), https://arxiv.org/abs/2505.02985. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Papers.arxiv_2505_02985.StepSchedule

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Conditional and Expected One-Step Descent Lemma (Lemma 2)

Formalization of Section IV-B, Lemma 2 (lines 702–809) from
`arXiv:2505.02985v1`, proved under standard Lean axioms:

1. **Pointwise One-Step Smoothness Bound** (Eq. (28)): `descent_onestep_pointwise` on `PiLp 2 H`.
2. **Conditional Expectation Inner-Product Pull-Out** on `EuclideanSpace ℝ (Fin d)`:
   `condExp_inner_eq_norm_sq_of_condExp_eq` and `integral_mul_inner_eq_of_condExp_eq`.
3. **Conditional Expectation Descent Lemma** (`MeasureTheory.condExp`):
   `condExp_descent_onestep`, `condExp_descent_onestep_c1_c2`, and
   `condExp_descent_onestep_layerEuclidean`.
4. **Total-Expectation Descent Lemma for 2SEDFOSGD**:
   `descent_onestep_expected`, `descent_onestep_c1_c2`,
   `descent_onestep_twoSedFosgdMultiLayerStep`, and
   `descent_onestep_twoSedFosgdMultiLayerStep_of_condExp`.
5. **Counterexamples to Literal Eq. (23) Constants**:
   `exists_smooth_bounded_grad_violating_unscaled_descent`,
   `exists_smooth_bounded_grad_violating_unscaled_descent_step` (omitting $L/2$ from $c_2$),
   `exists_smooth_bounded_grad_violating_c1_descent`, and
   `exists_smooth_bounded_grad_violating_c1_descent_step` ($c_1 = c_\Gamma / (2 C_\Delta) > 1$).

## Source correspondence

- `nonconvex-cdc25.tex`, Section IV-B, Lemma 2
  (lines 702–809, Eqs. (23), (28)–(32)).

## Formalization Notes

- Lemma 2 (Eqs. (23) & (32), lines 702–806) sets
  $c_1 = c_\Gamma / (2 C_\Delta)$ and $c_2 = (C_\Delta^2 / c_\Gamma^2)(G^2 + \sigma^2)$ without
  the smoothness factor $L / 2$ in $c_2$ and without requiring $c_1 \le 1$. Both choices admit
  genuine $L$-smooth, bounded-gradient, non-convex counterexamples, including instantiations with
  explicit `effectiveStepSize` schedules satisfying $\mu_t (C_\Delta / c_\Gamma) \le 1 / L$
  (`exists_smooth_bounded_grad_violating_unscaled_descent`,
  `exists_smooth_bounded_grad_violating_unscaled_descent_step`,
  `exists_smooth_bounded_grad_violating_c1_descent`, and
  `exists_smooth_bounded_grad_violating_c1_descent_step`). In the descent theorems here, the
  conditions $c_1 \le 1$ (attained at $c_1 = 1$) and $(L / 2)(G^2 + \sigma^2) \le c_2$ are
  imposed explicitly.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_02985

open Filter Finset MeasureTheory Set
open scoped BigOperators ENNReal RealInnerProductSpace Topology

/-! ### Private Measure-Theoretic and Smoothness Helpers -/

section Helpers

private lemma integrable_finset_sum_real {ι Ω : Type*} [MeasurableSpace Ω] (s : Finset ι)
    {f : ι → Ω → ℝ} {P : Measure Ω} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real {ι Ω : Type*} [MeasurableSpace Ω] (s : Finset ι)
    {f : ι → Ω → ℝ} {P : Measure Ω} (hf : ∀ i ∈ s, Integrable (f i) P) :
    (∫ ω, (∑ i ∈ s, f i ω) ∂P) = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_real s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma condExp_finset_sum_real {ι Ω : Type*} {m m₀ : MeasurableSpace Ω}
    {P : Measure[m₀] Ω} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) P) :
    P[fun ω ↦ ∑ i ∈ s, f i ω | m] =ᵐ[P] fun ω ↦ ∑ i ∈ s, P[f i | m] ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Filter.EventuallyEq.of_eq (condExp_zero (μ := P) (m := m))
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have h1 := condExp_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_real s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) m
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    filter_upwards [h1, h2] with ω hω1 hω2
    change P[fun ω ↦ f a ω + ∑ i ∈ s, f i ω | m] ω =
      P[f a | m] ω + P[fun ω ↦ ∑ i ∈ s, f i ω | m] ω at hω1
    rw [hω1, hω2]

private lemma euclidean_inner_eq_sum {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪x, y⟫ = ∑ i : Fin d, x i * y i := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]

private lemma continuous_of_hasLipschitzGrad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L : ℝ} {f : E → ℝ} {gradF : E → E}
    (hSmooth : TauCeti.HasLipschitzGrad L f gradF) :
    Continuous f ∧ Continuous gradF := by
  refine ⟨continuous_iff_continuousAt.mpr fun x ↦ (hSmooth.hasFDerivAt x).continuousAt,
    Metric.continuous_iff.mpr fun x ε hε ↦ ?_⟩
  have hL1 : 0 < L + 1 := by linarith [hSmooth.nonneg]
  refine ⟨ε / (L + 1), div_pos hε hL1, fun y hy ↦ ?_⟩
  rw [dist_eq_norm] at hy ⊢
  calc ‖gradF y - gradF x‖ ≤ L * ‖y - x‖ := hSmooth.lipschitz y x
    _ ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left hy.le hSmooth.nonneg
    _ < (L + 1) * (ε / (L + 1)) := by nlinarith [div_pos hε hL1]
    _ = ε := mul_div_cancel₀ ε hL1.ne'

private lemma stronglyMeasurable_effectiveStepSize {Ω : Type*} {m : MeasurableSpace Ω}
    {E : Type*} [NormedAddCommGroup E] (μ_t δ : ℝ) (θ_cur θ_prev : Ω → E) (α : Ω → ℝ)
    (hθ_cur : StronglyMeasurable[m] θ_cur) (hθ_prev : StronglyMeasurable[m] θ_prev)
    (hα : StronglyMeasurable[m] α) :
    StronglyMeasurable[m] (fun ω ↦ effectiveStepSize μ_t (α ω) δ ‖θ_cur ω - θ_prev ω‖) := by
  have heq : (fun ω ↦ effectiveStepSize μ_t (α ω) δ ‖θ_cur ω - θ_prev ω‖) =
      fun ω ↦ (μ_t / Real.Gamma (2 - α ω)) * (‖θ_cur ω - θ_prev ω‖ + δ) ^ (1 - α ω) :=
    funext fun ω ↦ effectiveStepSize_def μ_t (α ω) δ ‖θ_cur ω - θ_prev ω‖
  rw [heq]
  have hnorm_m : Measurable[m] (fun ω ↦ ‖θ_cur ω - θ_prev ω‖) :=
    (hθ_cur.sub hθ_prev).norm.measurable
  have hgamma_m : Measurable[m] (fun ω ↦ Real.Gamma (2 - α ω)) :=
    Real.measurable_Gamma.comp (measurable_const.sub hα.measurable)
  have hpow_m : Measurable[m] (fun ω ↦ (‖θ_cur ω - θ_prev ω‖ + δ) ^ (1 - α ω)) :=
    (hnorm_m.add_const δ).pow (measurable_const.sub hα.measurable)
  exact ((measurable_const.div hgamma_m).mul hpow_m).stronglyMeasurable

private lemma hasLipschitzGrad_one_sub_cos_scaled {L : ℝ} (hL : 0 < L) :
    TauCeti.HasLipschitzGrad L (fun θ : ℝ ↦ (1 / L) * (1 - Real.cos (L * θ)))
      (fun θ : ℝ ↦ Real.sin (L * θ)) := by
  refine ⟨hL.le, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hd1 : HasDerivAt (fun u : ℝ ↦ L * u) L x := by
      simpa using (hasDerivAt_id x).const_mul L
    have hd2 : HasDerivAt (fun u : ℝ ↦ Real.cos (L * u)) (-Real.sin (L * x) * L) x :=
      (Real.hasDerivAt_cos (L * x)).comp x hd1
    have hd3 : HasDerivAt (fun u : ℝ ↦ (1 / L) * (1 - Real.cos (L * u)))
        ((1 / L) * (0 - (-Real.sin (L * x) * L))) x :=
      ((hasDerivAt_const x (1 : ℝ)).sub hd2).const_mul (1 / L)
    have heq : (1 / L) * (0 - (-Real.sin (L * x) * L)) = Real.sin (L * x) := by
      field_simp [hL.ne']; ring
    rw [heq] at hd3
    exact hd3.hasFDerivAt.congr_fderiv (by ext; simp)
  · have hsin := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := Real.sin) (f' := Real.cos) (s := Set.univ)
      (fun u _ ↦ (Real.hasDerivAt_sin u).hasDerivWithinAt)
      (fun u _ ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one u)
      convex_univ (Set.mem_univ (L * y)) (Set.mem_univ (L * x))
    rw [one_mul, ← mul_sub, norm_mul, Real.norm_of_nonneg hL.le] at hsin
    exact hsin

private lemma descent_c1_c2_step {ι : Type*} [Fintype ι] {L G σ c₁ c₂ a : ℝ}
    {η w : ι → ℝ} (hη : ∀ j, 0 ≤ η j) (hw : ∀ j, 0 ≤ w j)
    (hc₁ : c₁ ≤ 1) (hc₂ : (L / 2) * (G ^ 2 + σ ^ 2) ≤ c₂) :
    a - (∑ j, η j * w j) + (L / 2) * ∑ j, (η j) ^ 2 * (G ^ 2 + σ ^ 2) ≤
      a - c₁ * (∑ j, η j * w j) + c₂ * ∑ j, (η j) ^ 2 := by
  have h1 : c₁ * (∑ j, η j * w j) ≤ 1 * (∑ j, η j * w j) :=
    mul_le_mul_of_nonneg_right hc₁ (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hη j) (hw j))
  have h2 : (L / 2) * (∑ j, (η j) ^ 2 * (G ^ 2 + σ ^ 2)) ≤ c₂ * ∑ j, (η j) ^ 2 := by
    rw [← Finset.sum_mul]
    calc (L / 2) * ((∑ j, (η j) ^ 2) * (G ^ 2 + σ ^ 2))
        = ((L / 2) * (G ^ 2 + σ ^ 2)) * ∑ j, (η j) ^ 2 := by ring
      _ ≤ c₂ * ∑ j, (η j) ^ 2 :=
          mul_le_mul_of_nonneg_right hc₂ (Finset.sum_nonneg fun j _ ↦ sq_nonneg (η j))
  linarith

end Helpers

/-! ### Pointwise One-Step Smoothness Bound -/

section PointwiseDescent

variable {ι : Type*} [Fintype ι] {H : ι → Type*}
  [∀ j, NormedAddCommGroup (H j)] [∀ j, InnerProductSpace ℝ (H j)]

/-- Pointwise one-step smoothness bound for the multi-layer fractional update
$\theta_{t+1}^j = \theta_t^j - \eta_t^j g_t^j$ on `PiLp 2 H`
(Section IV-B, Lemma 2, Eq. (28), lines 751–757). -/
theorem descent_onestep_pointwise {L : ℝ} {f : PiLp 2 H → ℝ} {gradF : PiLp 2 H → PiLp 2 H}
    (hSmooth : TauCeti.HasLipschitzGrad L f gradF) (θ g : PiLp 2 H) (η : ι → ℝ) :
    let θ_next : PiLp 2 H := WithLp.toLp 2 fun j ↦ θ j - η j • g j
    f θ_next ≤ f θ - (∑ j : ι, η j * ⟪gradF θ j, g j⟫) +
      (L / 2) * ∑ j : ι, (η j) ^ 2 * ‖g j‖ ^ 2 := by
  intro θ_next
  have hle := hSmooth.apply_le_add_inner_add_div_norm_sq θ θ_next
  have hdiff : θ_next - θ = WithLp.toLp 2 fun j ↦ -(η j • g j) := by ext j; simp [θ_next]
  have hinner : ⟪gradF θ, θ_next - θ⟫ = -(∑ j : ι, η j * ⟪gradF θ j, g j⟫) := by
    rw [hdiff, PiLp.inner_apply, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [inner_neg_right, real_inner_smul_right]
  have hnorm : ‖θ_next - θ‖ ^ 2 = ∑ j : ι, (η j) ^ 2 * ‖g j‖ ^ 2 := by
    rw [hdiff, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hinner, hnorm] at hle
  linarith

end PointwiseDescent

/-! ### Conditional Expectation Inner-Product Pull-Out on `EuclideanSpace ℝ (Fin d)` -/

section CondExpInner

/-- Conditional expectation inner-product pull-out on `EuclideanSpace ℝ (Fin d)`: if $v$ is
$m$-strongly measurable and $\mathbb{E}[g \mid m] = v$ almost surely, then
$\mathbb{E}[\langle v, g \rangle \mid m] = \|v\|^2$ almost surely. -/
theorem condExp_inner_eq_norm_sq_of_condExp_eq {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    (P : Measure[m₀] Ω) {d : ℕ}
    (v g : Ω → EuclideanSpace ℝ (Fin d))
    (hv : StronglyMeasurable[m] v) (hg : Integrable g P)
    (hvg : ∀ i : Fin d, Integrable (fun ω ↦ v ω i * g ω i) P)
    (hcond : P[g | m] =ᵐ[P] v) :
    P[fun ω ↦ ⟪v ω, g ω⟫ | m] =ᵐ[P] fun ω ↦ ‖v ω‖ ^ 2 := by
  have hinner_eq : (fun ω ↦ ⟪v ω, g ω⟫) = fun ω ↦ ∑ i : Fin d, v ω i * g ω i :=
    funext fun ω ↦ euclidean_inner_eq_sum (v ω) (g ω)
  rw [hinner_eq]
  have hsum := condExp_finset_sum_real (m := m) (P := P) Finset.univ
    (f := fun i ω ↦ v ω i * g ω i) (fun i _ ↦ hvg i)
  have hcoord : ∀ i : Fin d,
      P[fun ω ↦ v ω i * g ω i | m] =ᵐ[P] fun ω ↦ ‖v ω i‖ ^ 2 := fun i ↦ by
    let π : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj i
    have hv_i : StronglyMeasurable[m] (fun ω ↦ v ω i) := π.continuous.comp_stronglyMeasurable hv
    have hg_i : Integrable (fun ω ↦ g ω i) P := π.integrable_comp hg
    have hmul := condExp_mul_of_stronglyMeasurable_left (μ := P) (m := m) hv_i (hvg i) hg_i
    have hcomm := π.comp_condExp_comm (μ := P) (m := m) hg
    filter_upwards [hmul, hcomm, hcond] with ω hω1 hω2 hω3
    change P[fun ω ↦ v ω i * g ω i | m] ω = v ω i * P[fun ω ↦ g ω i | m] ω at hω1
    change (P[g | m] ω) i = P[fun ω ↦ g ω i | m] ω at hω2
    rw [hω1, ← hω2, hω3, Real.norm_eq_abs, sq_abs, sq]
  filter_upwards [hsum, ae_all_iff.mpr hcoord] with ω hω_sum hω_i
  rw [hω_sum, PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun i _ ↦ hω_i i

/-- Weighted total-expectation inner-product identity derived from conditional unbiasedness
$\mathbb{E}[g \mid m] = v$ on `EuclideanSpace ℝ (Fin d)`: for any $m$-strongly measurable weight
$\eta : \Omega \to \mathbb{R}$,
$\mathbb{E}[\eta \langle v, g \rangle] = \mathbb{E}[\eta \|v\|^2]$. -/
theorem integral_mul_inner_eq_of_condExp_eq {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    (hm : m ≤ m₀) (P : Measure[m₀] Ω) [SigmaFinite (P.trim hm)] {d : ℕ}
    (η : Ω → ℝ) (v g : Ω → EuclideanSpace ℝ (Fin d))
    (hη : StronglyMeasurable[m] η) (hv : StronglyMeasurable[m] v) (hg : Integrable g P)
    (hvg : ∀ i : Fin d, Integrable (fun ω ↦ v ω i * g ω i) P)
    (hηvg : Integrable (fun ω ↦ η ω * ⟪v ω, g ω⟫) P)
    (hcond : P[g | m] =ᵐ[P] v) :
    (∫ ω, η ω * ⟪v ω, g ω⟫ ∂P) = ∫ ω, η ω * ‖v ω‖ ^ 2 ∂P := by
  have hint_inner : Integrable (fun ω ↦ ⟪v ω, g ω⟫) P := by
    rw [show (fun ω ↦ ⟪v ω, g ω⟫) = fun ω ↦ ∑ i : Fin d, v ω i * g ω i from
      funext fun ω ↦ euclidean_inner_eq_sum (v ω) (g ω)]
    exact integrable_finset_sum_real Finset.univ fun i _ ↦ hvg i
  have hmul := condExp_mul_of_stronglyMeasurable_left (μ := P) (m := m) hη hηvg hint_inner
  have hinner := condExp_inner_eq_norm_sq_of_condExp_eq P v g hv hg hvg hcond
  have hae : P[fun ω ↦ η ω * ⟪v ω, g ω⟫ | m] =ᵐ[P] fun ω ↦ η ω * ‖v ω‖ ^ 2 := by
    filter_upwards [hmul, hinner] with ω hω1 hω2
    change P[fun ω ↦ η ω * ⟪v ω, g ω⟫ | m] ω = η ω * P[fun ω ↦ ⟪v ω, g ω⟫ | m] ω at hω1
    rw [hω1, hω2]
  rw [← integral_condExp hm (μ := P) (f := fun ω ↦ η ω * ⟪v ω, g ω⟫)]
  exact integral_congr_ae hae

end CondExpInner

/-! ### Conditional Expectation Lemma 2 (`MeasureTheory.condExp`) -/

section CondExpDescent

variable {ι : Type*} [Fintype ι] {H : ι → Type*}
  [∀ j, NormedAddCommGroup (H j)] [∀ j, InnerProductSpace ℝ (H j)]

/-- **Lemma 2 (Conditional Expectation Descent Bound)** (Section IV-B,
Eqs. (28)–(31), lines 751–793):
$$\mathbb{E}\bigl[f(\theta - \eta \odot g) \mid m\bigr] \le
f(\theta) - \sum_{j \in \iota} \eta^j \|\nabla^j f(\theta)\|^2 +
\frac{L}{2} \sum_{j \in \iota} (\eta^j)^2 (G^2 + \sigma^2) \quad \text{a.s.}$$ -/
theorem condExp_descent_onestep {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    (hm : m ≤ m₀) (P : Measure[m₀] Ω) [SigmaFinite (P.trim hm)]
    {L G σ : ℝ} {f : PiLp 2 H → ℝ} {gradF : PiLp 2 H → PiLp 2 H}
    (hSmooth : TauCeti.HasLipschitzGrad L f gradF)
    (θ g : Ω → PiLp 2 H) (η : Ω → ι → ℝ)
    (hf_meas : StronglyMeasurable[m] (fun ω ↦ f (θ ω)))
    (hη_meas : ∀ j : ι, StronglyMeasurable[m] (fun ω ↦ η ω j))
    (hint_f : Integrable (fun ω ↦ f (θ ω)) P)
    (hint_f_next : Integrable (fun ω ↦ f (WithLp.toLp 2 fun j ↦ θ ω j - η ω j • g ω j)) P)
    (hint_inner : ∀ j : ι, Integrable (fun ω ↦ ⟪gradF (θ ω) j, g ω j⟫) P)
    (hint_η_inner : ∀ j : ι, Integrable (fun ω ↦ η ω j * ⟪gradF (θ ω) j, g ω j⟫) P)
    (hint_sq : ∀ j : ι, Integrable (fun ω ↦ ‖g ω j‖ ^ 2) P)
    (hint_η_sq : ∀ j : ι, Integrable (fun ω ↦ (η ω j) ^ 2 * ‖g ω j‖ ^ 2) P)
    (hcond_inner : ∀ j : ι,
      P[fun ω ↦ ⟪gradF (θ ω) j, g ω j⟫ | m] =ᵐ[P] fun ω ↦ ‖gradF (θ ω) j‖ ^ 2)
    (hcond_sec : ∀ j : ι, P[fun ω ↦ ‖g ω j‖ ^ 2 | m] ≤ᵐ[P] fun _ ↦ G ^ 2 + σ ^ 2) :
    P[fun ω ↦ f (WithLp.toLp 2 fun j ↦ θ ω j - η ω j • g ω j) | m] ≤ᵐ[P]
      fun ω ↦ f (θ ω) - (∑ j : ι, η ω j * ‖gradF (θ ω) j‖ ^ 2) +
        (L / 2) * ∑ j : ι, (η ω j) ^ 2 * (G ^ 2 + σ ^ 2) := by
  have hint1 := integrable_finset_sum_real Finset.univ fun j _ ↦ hint_η_inner j
  have hint2 := integrable_finset_sum_real Finset.univ fun j _ ↦ hint_η_sq j
  have hsub_int := hint_f.sub hint1
  have hquad_int := hint2.const_mul (L / 2)
  have hmono := condExp_mono hint_f_next (hsub_int.add hquad_int) (m := m)
    (Filter.Eventually.of_forall fun ω ↦ descent_onestep_pointwise hSmooth (θ ω) (g ω) (η ω))
  have hadd := condExp_add hsub_int hquad_int m
  have hsub := condExp_sub hint_f hint1 m
  have hf_eq := condExp_of_stronglyMeasurable hm hf_meas hint_f
  have hsmul := condExp_smul (μ := P) (L / 2) (fun ω ↦ ∑ j : ι, (η ω j) ^ 2 * ‖g ω j‖ ^ 2) m
  have hsum1 := condExp_finset_sum_real (m := m) (P := P) Finset.univ
    (f := fun j ω ↦ η ω j * ⟪gradF (θ ω) j, g ω j⟫) (fun j _ ↦ hint_η_inner j)
  have hsum2 := condExp_finset_sum_real (m := m) (P := P) Finset.univ
    (f := fun j ω ↦ (η ω j) ^ 2 * ‖g ω j‖ ^ 2) (fun j _ ↦ hint_η_sq j)
  have hterm1 : ∀ j : ι, P[fun ω ↦ η ω j * ⟪gradF (θ ω) j, g ω j⟫ | m] =ᵐ[P]
      fun ω ↦ η ω j * ‖gradF (θ ω) j‖ ^ 2 := fun j ↦ by
    filter_upwards [condExp_mul_of_stronglyMeasurable_left (μ := P) (m := m)
      (hη_meas j) (hint_η_inner j) (hint_inner j), hcond_inner j] with ω hω1 hω2
    change P[fun ω ↦ η ω j * ⟪gradF (θ ω) j, g ω j⟫ | m] ω =
      η ω j * P[fun ω ↦ ⟪gradF (θ ω) j, g ω j⟫ | m] ω at hω1
    rw [hω1, hω2]
  have hterm2 : ∀ j : ι, P[fun ω ↦ (η ω j) ^ 2 * ‖g ω j‖ ^ 2 | m] ≤ᵐ[P]
      fun ω ↦ (η ω j) ^ 2 * (G ^ 2 + σ ^ 2) := fun j ↦ by
    filter_upwards [condExp_mul_of_stronglyMeasurable_left (μ := P) (m := m)
      ((hη_meas j).pow 2) (hint_η_sq j) (hint_sq j), hcond_sec j] with ω hω1 hω2
    change P[fun ω ↦ (η ω j) ^ 2 * ‖g ω j‖ ^ 2 | m] ω =
      (η ω j) ^ 2 * P[fun ω ↦ ‖g ω j‖ ^ 2 | m] ω at hω1
    rw [hω1]; exact mul_le_mul_of_nonneg_left hω2 (sq_nonneg (η ω j))
  have hL_nn : 0 ≤ L / 2 := div_nonneg hSmooth.nonneg zero_le_two
  filter_upwards [hmono, hadd, hsub, hsmul, hsum1, hsum2, ae_all_iff.mpr hterm1,
    ae_all_iff.mpr hterm2] with ω hω_mono hω_add hω_sub hω_smul hω_sum1 hω_sum2 hω_1 hω_2
  simp only [Pi.add_apply, Pi.sub_apply] at hω_add hω_sub
  change P[fun ω ↦ (L / 2) * ∑ j : ι, (η ω j) ^ 2 * ‖g ω j‖ ^ 2 | m] ω =
    (L / 2) * P[fun ω ↦ ∑ j : ι, (η ω j) ^ 2 * ‖g ω j‖ ^ 2 | m] ω at hω_smul
  have hf_ω : P[fun ω ↦ f (θ ω) | m] ω = f (θ ω) := congrFun hf_eq ω
  have hsum1_eq : (∑ j : ι, P[fun ω ↦ η ω j * ⟪gradF (θ ω) j, g ω j⟫ | m] ω) =
      ∑ j : ι, η ω j * ‖gradF (θ ω) j‖ ^ 2 := Finset.sum_congr rfl fun j _ ↦ hω_1 j
  have hquad_le : (L / 2) * (∑ j : ι, P[fun ω ↦ (η ω j) ^ 2 * ‖g ω j‖ ^ 2 | m] ω) ≤
      (L / 2) * ∑ j : ι, (η ω j) ^ 2 * (G ^ 2 + σ ^ 2) :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hω_2 j) hL_nn
  rw [hω_add, hω_sub, hf_ω, hω_sum1, hsum1_eq, hω_smul, hω_sum2] at hω_mono
  linarith

/-- **Lemma 2 (Conditional Expectation Descent Lemma in $(c_1, c_2)$ Form)**
(Section IV-B, Eqs. (23) & (32), lines 702–806):
for $\eta^j \ge 0$, $c_1 \le 1$, and $\frac{L}{2}(G^2 + \sigma^2) \le c_2$,
$$\mathbb{E}\bigl[f(\theta - \eta \odot g) \mid m\bigr] \le
f(\theta) - c_1 \sum_{j \in \iota} \eta^j \|\nabla^j f(\theta)\|^2 +
c_2 \sum_{j \in \iota} (\eta^j)^2 \quad \text{a.s.}$$ -/
theorem condExp_descent_onestep_c1_c2 {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    (hm : m ≤ m₀) (P : Measure[m₀] Ω) [SigmaFinite (P.trim hm)]
    {L G σ c₁ c₂ : ℝ} {f : PiLp 2 H → ℝ} {gradF : PiLp 2 H → PiLp 2 H}
    (hSmooth : TauCeti.HasLipschitzGrad L f gradF) (θ g : Ω → PiLp 2 H) (η : Ω → ι → ℝ)
    (hη : ∀ ω j, 0 ≤ η ω j) (hc₁ : c₁ ≤ 1) (hc₂ : (L / 2) * (G ^ 2 + σ ^ 2) ≤ c₂)
    (hf_meas : StronglyMeasurable[m] (fun ω ↦ f (θ ω)))
    (hη_meas : ∀ j : ι, StronglyMeasurable[m] (fun ω ↦ η ω j))
    (hint_f : Integrable (fun ω ↦ f (θ ω)) P)
    (hint_f_next : Integrable (fun ω ↦ f (WithLp.toLp 2 fun j ↦ θ ω j - η ω j • g ω j)) P)
    (hint_inner : ∀ j : ι, Integrable (fun ω ↦ ⟪gradF (θ ω) j, g ω j⟫) P)
    (hint_η_inner : ∀ j : ι, Integrable (fun ω ↦ η ω j * ⟪gradF (θ ω) j, g ω j⟫) P)
    (hint_sq : ∀ j : ι, Integrable (fun ω ↦ ‖g ω j‖ ^ 2) P)
    (hint_η_sq : ∀ j : ι, Integrable (fun ω ↦ (η ω j) ^ 2 * ‖g ω j‖ ^ 2) P)
    (hcond_inner : ∀ j : ι,
      P[fun ω ↦ ⟪gradF (θ ω) j, g ω j⟫ | m] =ᵐ[P] fun ω ↦ ‖gradF (θ ω) j‖ ^ 2)
    (hcond_sec : ∀ j : ι, P[fun ω ↦ ‖g ω j‖ ^ 2 | m] ≤ᵐ[P] fun _ ↦ G ^ 2 + σ ^ 2) :
    P[fun ω ↦ f (WithLp.toLp 2 fun j ↦ θ ω j - η ω j • g ω j) | m] ≤ᵐ[P]
      fun ω ↦ f (θ ω) - c₁ * (∑ j : ι, η ω j * ‖gradF (θ ω) j‖ ^ 2) +
        c₂ * ∑ j : ι, (η ω j) ^ 2 := by
  have hbase := condExp_descent_onestep hm P hSmooth θ g η hf_meas hη_meas hint_f hint_f_next
    hint_inner hint_η_inner hint_sq hint_η_sq hcond_inner hcond_sec
  filter_upwards [hbase] with ω hω
  exact hω.trans (descent_c1_c2_step (hη ω) (fun _ ↦ sq_nonneg _) hc₁ hc₂)

/-- **Lemma 2 on `LayerEuclideanSpace d` from Vector-Valued Conditional Unbiasedness**
(Section IV-B, Eqs. (28)–(31), lines 751–793): derives the conditional
descent bound directly from $\mathbb{E}[g^j \mid m] = \nabla^j f(\theta)$ a.s. via
`condExp_inner_eq_norm_sq_of_condExp_eq`. -/
theorem condExp_descent_onestep_layerEuclidean {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    (hm : m ≤ m₀) (P : Measure[m₀] Ω) [SigmaFinite (P.trim hm)]
    {K : ℕ} {d : Fin K → ℕ} {L G σ : ℝ}
    {f : LayerEuclideanSpace d → ℝ} {gradF : LayerEuclideanSpace d → LayerEuclideanSpace d}
    (hSmooth : TauCeti.HasLipschitzGrad L f gradF)
    (θ g : Ω → LayerEuclideanSpace d) (η : Ω → Fin K → ℝ)
    (hθ_meas : StronglyMeasurable[m] θ)
    (hη_meas : ∀ j : Fin K, StronglyMeasurable[m] (fun ω ↦ η ω j))
    (hint_f : Integrable (fun ω ↦ f (θ ω)) P)
    (hint_f_next : Integrable (fun ω ↦ f (WithLp.toLp 2 fun j ↦ θ ω j - η ω j • g ω j)) P)
    (hg_int : ∀ j : Fin K, Integrable (fun ω ↦ g ω j) P)
    (hvg_int : ∀ j : Fin K, ∀ i : Fin (d j),
      Integrable (fun ω ↦ gradF (θ ω) j i * g ω j i) P)
    (hint_η_inner : ∀ j : Fin K, Integrable (fun ω ↦ η ω j * ⟪gradF (θ ω) j, g ω j⟫) P)
    (hint_sq : ∀ j : Fin K, Integrable (fun ω ↦ ‖g ω j‖ ^ 2) P)
    (hint_η_sq : ∀ j : Fin K, Integrable (fun ω ↦ (η ω j) ^ 2 * ‖g ω j‖ ^ 2) P)
    (hcond_g : ∀ j : Fin K, P[fun ω ↦ g ω j | m] =ᵐ[P] fun ω ↦ gradF (θ ω) j)
    (hcond_sec : ∀ j : Fin K, P[fun ω ↦ ‖g ω j‖ ^ 2 | m] ≤ᵐ[P] fun _ ↦ G ^ 2 + σ ^ 2) :
    P[fun ω ↦ f (WithLp.toLp 2 fun j ↦ θ ω j - η ω j • g ω j) | m] ≤ᵐ[P]
      fun ω ↦ f (θ ω) - (∑ j : Fin K, η ω j * ‖gradF (θ ω) j‖ ^ 2) +
        (L / 2) * ∑ j : Fin K, (η ω j) ^ 2 * (G ^ 2 + σ ^ 2) := by
  obtain ⟨hf_cont, hgrad_cont⟩ := continuous_of_hasLipschitzGrad hSmooth
  have hf_meas : StronglyMeasurable[m] (fun ω ↦ f (θ ω)) :=
    hf_cont.comp_stronglyMeasurable hθ_meas
  have hgrad_meas : ∀ j : Fin K, StronglyMeasurable[m] (fun ω ↦ gradF (θ ω) j) := fun j ↦
    ((PiLp.continuous_apply 2 (fun j : Fin K ↦ EuclideanSpace ℝ (Fin (d j))) j).comp
      hgrad_cont).comp_stronglyMeasurable hθ_meas
  have hint_inner : ∀ j : Fin K, Integrable (fun ω ↦ ⟪gradF (θ ω) j, g ω j⟫) P := fun j ↦ by
    rw [show (fun ω ↦ ⟪gradF (θ ω) j, g ω j⟫) =
      fun ω ↦ ∑ i : Fin (d j), gradF (θ ω) j i * g ω j i from
      funext fun ω ↦ euclidean_inner_eq_sum (gradF (θ ω) j) (g ω j)]
    exact integrable_finset_sum_real Finset.univ fun i _ ↦ hvg_int j i
  have hcond_inner : ∀ j : Fin K,
      P[fun ω ↦ ⟪gradF (θ ω) j, g ω j⟫ | m] =ᵐ[P] fun ω ↦ ‖gradF (θ ω) j‖ ^ 2 := fun j ↦
    condExp_inner_eq_norm_sq_of_condExp_eq P (fun ω ↦ gradF (θ ω) j) (fun ω ↦ g ω j)
      (hgrad_meas j) (hg_int j) (hvg_int j) (hcond_g j)
  exact condExp_descent_onestep hm P hSmooth θ g η hf_meas hη_meas hint_f hint_f_next
    hint_inner hint_η_inner hint_sq hint_η_sq hcond_inner hcond_sec

end CondExpDescent

/-! ### Total-Expectation One-Step Descent Theorems -/

section ExpectedDescent

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
  {H : ι → Type*} [∀ j, NormedAddCommGroup (H j)] [∀ j, InnerProductSpace ℝ (H j)]

/-- Expected one-step descent inequality for $L$-smooth $f$ on `PiLp 2 H`
(Section IV-B, Lemma 2, Eqs. (30)–(31), line 775 & line 791). -/
theorem descent_onestep_expected (P : Measure Ω) [IsProbabilityMeasure P]
    {L G σ : ℝ} {f : PiLp 2 H → ℝ} {gradF : PiLp 2 H → PiLp 2 H}
    (hSmooth : TauCeti.HasLipschitzGrad L f gradF) (θ : PiLp 2 H) (g : Ω → PiLp 2 H) (η : ι → ℝ)
    (hint_f : Integrable (fun ω ↦ f (WithLp.toLp 2 fun j ↦ θ j - η j • g ω j)) P)
    (hint_inner : ∀ j : ι, Integrable (fun ω ↦ ⟪gradF θ j, g ω j⟫) P)
    (hint_sq : ∀ j : ι, Integrable (fun ω ↦ ‖g ω j‖ ^ 2) P)
    (hunbiased : ∀ j : ι, (∫ ω, ⟪gradF θ j, g ω j⟫ ∂P) = ‖gradF θ j‖ ^ 2)
    (hsec : ∀ j : ι, (∫ ω, ‖g ω j‖ ^ 2 ∂P) ≤ G ^ 2 + σ ^ 2) :
    (∫ ω, f (WithLp.toLp 2 fun j ↦ θ j - η j • g ω j) ∂P) ≤
      f θ - (∑ j : ι, η j * ‖gradF θ j‖ ^ 2) +
        (L / 2) * ∑ j : ι, (η j) ^ 2 * (G ^ 2 + σ ^ 2) := by
  have hint1 := integrable_finset_sum_real Finset.univ fun j _ ↦ (hint_inner j).const_mul (η j)
  have hint2 := integrable_finset_sum_real Finset.univ fun j _ ↦ (hint_sq j).const_mul ((η j) ^ 2)
  have hsub_int := (integrable_const (f θ)).sub hint1
  have hmul_int := hint2.const_mul (L / 2)
  have hmono := integral_mono hint_f (hsub_int.add hmul_int) fun ω ↦
    descent_onestep_pointwise hSmooth θ (g ω) η
  dsimp only [Pi.add_apply] at hmono
  rw [integral_add hsub_int hmul_int, integral_const_mul] at hmono
  dsimp only [Pi.sub_apply] at hmono
  rw [integral_sub (integrable_const (f θ)) hint1, integral_const, Measure.real, measure_univ,
    ENNReal.toReal_one, one_smul] at hmono
  have hsum1 : (∫ ω, (∑ j : ι, η j * ⟪gradF θ j, g ω j⟫) ∂P) =
      ∑ j : ι, η j * ‖gradF θ j‖ ^ 2 := by
    rw [integral_finset_sum_real Finset.univ fun j _ ↦ (hint_inner j).const_mul (η j)]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul, hunbiased j]
  have hsum2 : (∫ ω, (∑ j : ι, (η j) ^ 2 * ‖g ω j‖ ^ 2) ∂P) ≤
      ∑ j : ι, (η j) ^ 2 * (G ^ 2 + σ ^ 2) := by
    rw [integral_finset_sum_real Finset.univ fun j _ ↦ (hint_sq j).const_mul ((η j) ^ 2)]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hsec j) (sq_nonneg (η j))
  rw [hsum1] at hmono
  linarith [mul_le_mul_of_nonneg_left hsum2 (div_nonneg hSmooth.nonneg zero_le_two)]

/-- **Lemma 2 (Descent Lemma in $(c_1, c_2)$ Form)** (Section IV-B,
Eq. (32), lines 799–806): valid for $\eta_t^j \ge 0$, $c_1 \le 1$, and
$\frac{L}{2}(G^2 + \sigma^2) \le c_2$. -/
theorem descent_onestep_c1_c2 (P : Measure Ω) [IsProbabilityMeasure P]
    {L G σ c₁ c₂ : ℝ} {f : PiLp 2 H → ℝ} {gradF : PiLp 2 H → PiLp 2 H}
    (hSmooth : TauCeti.HasLipschitzGrad L f gradF) (θ : PiLp 2 H) (g : Ω → PiLp 2 H) (η : ι → ℝ)
    (hη : ∀ j : ι, 0 ≤ η j) (hc₁ : c₁ ≤ 1) (hc₂ : (L / 2) * (G ^ 2 + σ ^ 2) ≤ c₂)
    (hint_f : Integrable (fun ω ↦ f (WithLp.toLp 2 fun j ↦ θ j - η j • g ω j)) P)
    (hint_inner : ∀ j : ι, Integrable (fun ω ↦ ⟪gradF θ j, g ω j⟫) P)
    (hint_sq : ∀ j : ι, Integrable (fun ω ↦ ‖g ω j‖ ^ 2) P)
    (hunbiased : ∀ j : ι, (∫ ω, ⟪gradF θ j, g ω j⟫ ∂P) = ‖gradF θ j‖ ^ 2)
    (hsec : ∀ j : ι, (∫ ω, ‖g ω j‖ ^ 2 ∂P) ≤ G ^ 2 + σ ^ 2) :
    (∫ ω, f (WithLp.toLp 2 fun j ↦ θ j - η j • g ω j) ∂P) ≤
      f θ - c₁ * (∑ j : ι, η j * ‖gradF θ j‖ ^ 2) + c₂ * ∑ j : ι, (η j) ^ 2 :=
  (descent_onestep_expected P hSmooth θ g η hint_f hint_inner hint_sq hunbiased hsec).trans
    (descent_c1_c2_step hη (fun _ ↦ sq_nonneg _) hc₁ hc₂)

/-- **Lemma 2 (One-Step 2SEDFOSGD Expected Descent Inequality)**
(Section IV-B, Eqs. (23) & (32), lines 702–806, line 797,
and Section IV-C, Theorem 3, Eqs. (34)–(37), lines 830–878):
$$\mathbb{E}\bigl[f(\theta^{t+1})\bigr] \le
\mathbb{E}\bigl[f(\theta^t)\bigr] -
c_1 \frac{c_\Delta}{C_\Gamma} \mu_t \mathbb{E}\bigl[\|\nabla f(\theta^t)\|^2\bigr] +
c_2 |\iota| \frac{C_\Delta^2}{c_\Gamma^2} \mu_t^2.$$ -/
theorem descent_onestep_twoSedFosgdMultiLayerStep (P : Measure Ω)
    {L G σ c₁ c₂ μ_t δ R_Delta α_min α_max : ℝ} {f : PiLp 2 H → ℝ} {gradF : PiLp 2 H → PiLp 2 H}
    (hSmooth : TauCeti.HasLipschitzGrad L f gradF)
    (hμ : 0 ≤ μ_t) (hδ : 0 < δ) (hα0 : 0 ≤ α_min) (hα1 : α_max ≤ 1)
    (hc₁ : c₁ ≤ 1) (hc₂ : (L / 2) * (G ^ 2 + σ ^ 2) ≤ c₂)
    (θ_cur θ_prev g : Ω → PiLp 2 H) (α : Ω → ι → ℝ)
    (hα_mem : ∀ ω j, α ω j ∈ Set.Icc α_min α_max)
    (hstep_bound : ∀ ω j, ‖θ_cur ω j - θ_prev ω j‖ ≤ R_Delta)
    (hint_f_cur : Integrable (fun ω ↦ f (θ_cur ω)) P)
    (hint_f_next : Integrable (fun ω ↦
      f (twoSedFosgdMultiLayerStep μ_t (α ω) δ (θ_cur ω) (θ_prev ω) (g ω))) P)
    (hint_inner : ∀ j : ι, Integrable (fun ω ↦
      effectiveStepSize μ_t (α ω j) δ ‖θ_cur ω j - θ_prev ω j‖ *
        ⟪gradF (θ_cur ω) j, g ω j⟫) P)
    (hint_grad_eta : ∀ j : ι, Integrable (fun ω ↦
      effectiveStepSize μ_t (α ω j) δ ‖θ_cur ω j - θ_prev ω j‖ *
        ‖gradF (θ_cur ω) j‖ ^ 2) P)
    (hint_grad_layer : ∀ j : ι, Integrable (fun ω ↦ ‖gradF (θ_cur ω) j‖ ^ 2) P)
    (hint_sq : ∀ j : ι, Integrable (fun ω ↦ ‖g ω j‖ ^ 2) P)
    (hunbiased : ∀ j : ι,
      (∫ ω, effectiveStepSize μ_t (α ω j) δ ‖θ_cur ω j - θ_prev ω j‖ *
        ⟪gradF (θ_cur ω) j, g ω j⟫ ∂P) =
        ∫ ω, effectiveStepSize μ_t (α ω j) δ ‖θ_cur ω j - θ_prev ω j‖ *
          ‖gradF (θ_cur ω) j‖ ^ 2 ∂P)
    (hsec : ∀ j : ι, (∫ ω, ‖g ω j‖ ^ 2 ∂P) ≤ G ^ 2 + σ ^ 2) :
    (∫ ω, f (twoSedFosgdMultiLayerStep μ_t (α ω) δ (θ_cur ω) (θ_prev ω) (g ω)) ∂P) ≤
      (∫ ω, f (θ_cur ω) ∂P) -
        (c₁ * (cDelta δ α_min α_max / CGamma)) * μ_t * (∫ ω, ‖gradF (θ_cur ω)‖ ^ 2 ∂P) +
        (c₂ * (Fintype.card ι : ℝ) * (CDelta δ R_Delta α_min α_max ^ 2 / cGamma ^ 2)) *
          μ_t ^ 2 := by
  let η : Ω → ι → ℝ := fun ω j ↦ effectiveStepSize μ_t (α ω j) δ ‖θ_cur ω j - θ_prev ω j‖
  set C_low : ℝ := μ_t * (cDelta δ α_min α_max / CGamma)
  set C_high : ℝ := μ_t * (CDelta δ R_Delta α_min α_max / cGamma)
  have hC_low_nn : 0 ≤ C_low :=
    mul_nonneg hμ (div_nonneg (cDelta_pos hδ α_min α_max).le CGamma_pos.le)
  have hη_mem : ∀ ω j, C_low ≤ η ω j ∧ η ω j ≤ C_high := fun ω j ↦
    effectiveStepSize_mem_Icc hμ hδ (norm_nonneg _) (hstep_bound ω j) hα0
      (hα_mem ω j).1 (hα_mem ω j).2 hα1
  have hL_nn : 0 ≤ L / 2 := div_nonneg hSmooth.nonneg zero_le_two
  have hpoint : ∀ ω,
      f (twoSedFosgdMultiLayerStep μ_t (α ω) δ (θ_cur ω) (θ_prev ω) (g ω)) ≤
        (f (θ_cur ω) - ∑ j : ι, η ω j * ⟪gradF (θ_cur ω) j, g ω j⟫) +
          (L / 2) * ∑ j : ι, C_high ^ 2 * ‖g ω j‖ ^ 2 := fun ω ↦ by
    have hstep_eq : twoSedFosgdMultiLayerStep μ_t (α ω) δ (θ_cur ω) (θ_prev ω) (g ω) =
        WithLp.toLp 2 fun j ↦ θ_cur ω j - η ω j • g ω j := by
      rw [twoSedFosgdMultiLayerStep_def]; congr 1; funext j
      exact twoSedFosgdLayerStep_def μ_t (α ω j) δ (θ_cur ω j) (θ_prev ω j) (g ω j)
    rw [hstep_eq]
    refine (descent_onestep_pointwise hSmooth (θ_cur ω) (g ω) (η ω)).trans ?_
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) hL_nn)
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (hC_low_nn.trans (hη_mem ω j).1) (hη_mem ω j).2 2) (sq_nonneg _)
  have hint1 : Integrable (fun ω ↦ ∑ j : ι, η ω j * ⟪gradF (θ_cur ω) j, g ω j⟫) P :=
    integrable_finset_sum_real Finset.univ fun j _ ↦ hint_inner j
  have hint2 : Integrable (fun ω ↦ ∑ j : ι, C_high ^ 2 * ‖g ω j‖ ^ 2) P :=
    integrable_finset_sum_real Finset.univ fun j _ ↦ (hint_sq j).const_mul (C_high ^ 2)
  have hmono := integral_mono hint_f_next ((hint_f_cur.sub hint1).add (hint2.const_mul (L / 2)))
    hpoint
  dsimp only [Pi.add_apply] at hmono
  rw [integral_add (hint_f_cur.sub hint1) (hint2.const_mul (L / 2))] at hmono
  dsimp only [Pi.sub_apply] at hmono
  rw [integral_sub hint_f_cur hint1, integral_const_mul,
    integral_finset_sum_real Finset.univ (fun j _ ↦ hint_inner j),
    integral_finset_sum_real Finset.univ (fun j _ ↦ (hint_sq j).const_mul (C_high ^ 2))] at hmono
  have hgrad_eq : (∫ ω, ‖gradF (θ_cur ω)‖ ^ 2 ∂P) = ∑ j : ι, ∫ ω, ‖gradF (θ_cur ω) j‖ ^ 2 ∂P := by
    simp_rw [PiLp.norm_sq_eq_of_L2]
    exact integral_finset_sum_real Finset.univ fun j _ ↦ hint_grad_layer j
  have hinner_low : c₁ * (C_low * ∫ ω, ‖gradF (θ_cur ω)‖ ^ 2 ∂P) ≤
      ∑ j : ι, ∫ ω, η ω j * ⟪gradF (θ_cur ω) j, g ω j⟫ ∂P := by
    refine (mul_le_of_le_one_left (mul_nonneg hC_low_nn (integral_nonneg fun _ ↦ sq_nonneg _))
      hc₁).trans ?_
    rw [hgrad_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [hunbiased j, ← integral_const_mul]
    exact integral_mono ((hint_grad_layer j).const_mul C_low) (hint_grad_eta j) fun ω ↦
      mul_le_mul_of_nonneg_right (hη_mem ω j).1 (sq_nonneg _)
  have hsum_sq : (∑ j : ι, ∫ ω, C_high ^ 2 * ‖g ω j‖ ^ 2 ∂P) ≤
      (Fintype.card ι : ℝ) * (C_high ^ 2 * (G ^ 2 + σ ^ 2)) := by
    calc (∑ j : ι, ∫ ω, C_high ^ 2 * ‖g ω j‖ ^ 2 ∂P)
        ≤ ∑ _j : ι, C_high ^ 2 * (G ^ 2 + σ ^ 2) := Finset.sum_le_sum fun j _ ↦ by
            rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (hsec j) (sq_nonneg C_high)
      _ = (Fintype.card ι : ℝ) * (C_high ^ 2 * (G ^ 2 + σ ^ 2)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hquad_high : (L / 2) * (∑ j : ι, ∫ ω, C_high ^ 2 * ‖g ω j‖ ^ 2 ∂P) ≤
      (c₂ * (Fintype.card ι : ℝ) * (CDelta δ R_Delta α_min α_max ^ 2 / cGamma ^ 2)) *
        μ_t ^ 2 := by
    calc (L / 2) * (∑ j : ι, ∫ ω, C_high ^ 2 * ‖g ω j‖ ^ 2 ∂P)
        ≤ ((L / 2) * (G ^ 2 + σ ^ 2)) * ((Fintype.card ι : ℝ) * C_high ^ 2) := by
          linarith [mul_le_mul_of_nonneg_left hsum_sq hL_nn]
      _ ≤ c₂ * ((Fintype.card ι : ℝ) * C_high ^ 2) :=
          mul_le_mul_of_nonneg_right hc₂ (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg C_high))
      _ = (c₂ * (Fintype.card ι : ℝ) * (CDelta δ R_Delta α_min α_max ^ 2 / cGamma ^ 2)) *
            μ_t ^ 2 := by dsimp [C_high]; ring
  have h1 : (c₁ * (cDelta δ α_min α_max / CGamma)) * μ_t * (∫ ω, ‖gradF (θ_cur ω)‖ ^ 2 ∂P) =
      c₁ * (C_low * ∫ ω, ‖gradF (θ_cur ω)‖ ^ 2 ∂P) := by dsimp [C_low]; ring
  linarith

/-- **Lemma 2 (One-Step 2SEDFOSGD Expected Descent from Conditional Unbiasedness)**
(Section IV-B, lines 702–809): on `LayerEuclideanSpace d`, derives the
exact one-step expected descent bound with $c_1 = 1$ and $c_2 = \frac{L}{2}(G^2 + \sigma^2)$
directly from $\mathbb{E}[g^j \mid m] = \nabla^j f(\theta_{\mathrm{cur}})$ a.s. -/
theorem descent_onestep_twoSedFosgdMultiLayerStep_of_condExp {Ω : Type*}
    {m m₀ : MeasurableSpace Ω} (hm : m ≤ m₀) (P : Measure[m₀] Ω) [SigmaFinite (P.trim hm)]
    {K : ℕ} {d : Fin K → ℕ} {L G σ μ_t δ R_Delta α_min α_max : ℝ}
    {f : LayerEuclideanSpace d → ℝ} {gradF : LayerEuclideanSpace d → LayerEuclideanSpace d}
    (hSmooth : TauCeti.HasLipschitzGrad L f gradF)
    (hμ : 0 ≤ μ_t) (hδ : 0 < δ) (hα0 : 0 ≤ α_min) (hα1 : α_max ≤ 1)
    (θ_cur θ_prev g : Ω → LayerEuclideanSpace d) (α : Ω → Fin K → ℝ)
    (hθ_cur_meas : StronglyMeasurable[m] θ_cur) (hθ_prev_meas : StronglyMeasurable[m] θ_prev)
    (hα_meas : ∀ j : Fin K, StronglyMeasurable[m] (fun ω ↦ α ω j))
    (hα_mem : ∀ ω j, α ω j ∈ Set.Icc α_min α_max)
    (hstep_bound : ∀ ω j, ‖θ_cur ω j - θ_prev ω j‖ ≤ R_Delta)
    (hint_f_cur : Integrable (fun ω ↦ f (θ_cur ω)) P)
    (hint_f_next : Integrable (fun ω ↦
      f (twoSedFosgdMultiLayerStep μ_t (α ω) δ (θ_cur ω) (θ_prev ω) (g ω))) P)
    (hg_int : ∀ j : Fin K, Integrable (fun ω ↦ g ω j) P)
    (hvg_int : ∀ j : Fin K, ∀ i : Fin (d j),
      Integrable (fun ω ↦ gradF (θ_cur ω) j i * g ω j i) P)
    (hint_inner : ∀ j : Fin K, Integrable (fun ω ↦
      effectiveStepSize μ_t (α ω j) δ ‖θ_cur ω j - θ_prev ω j‖ *
        ⟪gradF (θ_cur ω) j, g ω j⟫) P)
    (hint_grad_layer : ∀ j : Fin K, Integrable (fun ω ↦ ‖gradF (θ_cur ω) j‖ ^ 2) P)
    (hint_sq : ∀ j : Fin K, Integrable (fun ω ↦ ‖g ω j‖ ^ 2) P)
    (hcond_g : ∀ j : Fin K, P[fun ω ↦ g ω j | m] =ᵐ[P] fun ω ↦ gradF (θ_cur ω) j)
    (hsec : ∀ j : Fin K, (∫ ω, ‖g ω j‖ ^ 2 ∂P) ≤ G ^ 2 + σ ^ 2) :
    (∫ ω, f (twoSedFosgdMultiLayerStep μ_t (α ω) δ (θ_cur ω) (θ_prev ω) (g ω)) ∂P) ≤
      (∫ ω, f (θ_cur ω) ∂P) -
        (cDelta δ α_min α_max / CGamma) * μ_t * (∫ ω, ‖gradF (θ_cur ω)‖ ^ 2 ∂P) +
        ((L / 2) * (G ^ 2 + σ ^ 2) * (K : ℝ) *
          (CDelta δ R_Delta α_min α_max ^ 2 / cGamma ^ 2)) * μ_t ^ 2 := by
  have hgrad_cont : Continuous gradF := (continuous_of_hasLipschitzGrad hSmooth).2
  have hproj_cont : ∀ j : Fin K, Continuous (fun x : LayerEuclideanSpace d ↦ x j) := fun j ↦
    PiLp.continuous_apply 2 (fun j : Fin K ↦ EuclideanSpace ℝ (Fin (d j))) j
  have hη_meas : ∀ j : Fin K,
      StronglyMeasurable[m] (fun ω ↦ effectiveStepSize μ_t (α ω j) δ ‖θ_cur ω j - θ_prev ω j‖) :=
    fun j ↦ stronglyMeasurable_effectiveStepSize μ_t δ (fun ω ↦ θ_cur ω j) (fun ω ↦ θ_prev ω j)
      (fun ω ↦ α ω j) ((hproj_cont j).comp_stronglyMeasurable hθ_cur_meas)
      ((hproj_cont j).comp_stronglyMeasurable hθ_prev_meas) (hα_meas j)
  have hunbiased : ∀ j : Fin K,
      (∫ ω, effectiveStepSize μ_t (α ω j) δ ‖θ_cur ω j - θ_prev ω j‖ *
        ⟪gradF (θ_cur ω) j, g ω j⟫ ∂P) =
        ∫ ω, effectiveStepSize μ_t (α ω j) δ ‖θ_cur ω j - θ_prev ω j‖ *
          ‖gradF (θ_cur ω) j‖ ^ 2 ∂P := fun j ↦
    integral_mul_inner_eq_of_condExp_eq hm P _ _ _ (hη_meas j)
      (((hproj_cont j).comp hgrad_cont).comp_stronglyMeasurable hθ_cur_meas)
      (hg_int j) (hvg_int j) (hint_inner j) (hcond_g j)
  set C_high : ℝ := μ_t * (CDelta δ R_Delta α_min α_max / cGamma)
  have hint_grad_eta : ∀ j : Fin K, Integrable (fun ω ↦
      effectiveStepSize μ_t (α ω j) δ ‖θ_cur ω j - θ_prev ω j‖ *
        ‖gradF (θ_cur ω) j‖ ^ 2) P := fun j ↦ by
    refine ((hint_grad_layer j).const_mul C_high).mono'
      (((hη_meas j).mono hm).aestronglyMeasurable.mul (hint_grad_layer j).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hmem := effectiveStepSize_mem_Icc hμ hδ (norm_nonneg _) (hstep_bound ω j) hα0
      (hα_mem ω j).1 (hα_mem ω j).2 hα1
    have hη_nn : 0 ≤ effectiveStepSize μ_t (α ω j) δ ‖θ_cur ω j - θ_prev ω j‖ :=
      (mul_nonneg hμ (div_nonneg (cDelta_pos hδ α_min α_max).le CGamma_pos.le)).trans hmem.1
    rw [Real.norm_of_nonneg (mul_nonneg hη_nn (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right hmem.2 (sq_nonneg _)
  simpa [Fintype.card_fin] using descent_onestep_twoSedFosgdMultiLayerStep P hSmooth hμ hδ hα0 hα1
    (c₁ := 1) (c₂ := (L / 2) * (G ^ 2 + σ ^ 2)) le_rfl le_rfl θ_cur θ_prev g α
    hα_mem hstep_bound hint_f_cur hint_f_next hint_inner hint_grad_eta hint_grad_layer hint_sq
    hunbiased hsec

end ExpectedDescent

/-! ### Counterexamples to the Literal Eq. (23) Constants in Lemma 2 -/

section Counterexamples

/-- Counterexample on $f(\theta) = \frac{1}{20}(1 - \cos(20\theta))$ showing that omitting
$\frac{L}{2}$ from $c_2 = \frac{C_\Delta^2}{c_\Gamma^2}(G^2 + \sigma^2)$ in Lemma 2 Eq. (23)
fails for large $L$ at $\theta^t = 0$, $\eta_t = 1 / 20 = 1 / L$, $g_\pm = \pm 1$. -/
theorem exists_smooth_bounded_grad_violating_unscaled_descent :
    let G : ℝ := 1; let σ : ℝ := 1; let L : ℝ := 20
    let c_Gamma_val : ℝ := 1; let C_Delta_val : ℝ := 1
    let f : ℝ → ℝ := fun θ ↦ (1 / L) * (1 - Real.cos (L * θ))
    let gradF : ℝ → ℝ := fun θ ↦ Real.sin (L * θ)
    let θ_t : ℝ := 0; let η_t : ℝ := 1 / 20; let g_plus : ℝ := 1; let g_minus : ℝ := -1
    TauCeti.HasLipschitzGrad L f gradF ∧
      (∀ θ : ℝ, |gradF θ| ≤ G) ∧ (∀ θ : ℝ, 0 ≤ f θ) ∧ (0 < η_t ∧ η_t ≤ 1 / L) ∧
      ((1 / 2 : ℝ) * g_plus + (1 / 2) * g_minus = gradF θ_t) ∧
      ((1 / 2 : ℝ) * (g_plus - gradF θ_t) ^ 2 + (1 / 2) * (g_minus - gradF θ_t) ^ 2 ≤ σ ^ 2) ∧
      ¬ ((1 / 2 : ℝ) * f (θ_t - η_t * g_plus) + (1 / 2) * f (θ_t - η_t * g_minus) ≤
          f θ_t - η_t * (c_Gamma_val / (2 * C_Delta_val)) * (gradF θ_t) ^ 2 +
            η_t ^ 2 * (C_Delta_val ^ 2 / c_Gamma_val ^ 2) * (G ^ 2 + σ ^ 2)) := by
  intro G σ L c_Gamma_val C_Delta_val f gradF θ_t η_t g_plus g_minus
  refine ⟨hasLipschitzGrad_one_sub_cos_scaled (by norm_num : (0 : ℝ) < L),
    fun θ ↦ Real.abs_sin_le_one (L * θ),
    fun θ ↦ by dsimp [f, L]; linarith [Real.cos_le_one (20 * θ)],
    ⟨by norm_num, by norm_num⟩, by dsimp [g_plus, g_minus, gradF, θ_t, L]; simp,
    by dsimp [g_plus, g_minus, gradF, θ_t, L, σ]; norm_num, ?_⟩
  dsimp [f, gradF, θ_t, η_t, g_plus, g_minus, L, G, σ, c_Gamma_val, C_Delta_val]
  rw [mul_zero, Real.cos_zero, Real.sin_zero,
    show (20 : ℝ) * (0 - 1 / 20 * 1) = -1 by ring,
    show (20 : ℝ) * (0 - 1 / 20 * -1) = 1 by ring, Real.cos_neg]
  intro hle
  linarith [(abs_le.mp (Real.cos_bound (by norm_num : |(1 : ℝ)| ≤ 1))).2]

/-- Counterexample on the $1$-smooth, $1$-bounded-gradient, nonnegative non-convex objective
$f(\theta) = 1 - \cos \theta$ ($\nabla f(\theta) = \sin \theta$) at $\theta_t = \pi/2$ with
noiseless gradient $g = 1$ ($\sigma = 0, G = 1, L = 1$) and $\eta_t = 1/10 \in (0, 1/L]$ showing
that when $c_1 = \frac{c_\Gamma}{2 C_\Delta} > 1$ ($c_\Gamma = 1, C_\Delta = 1/4, c_1 = 2$), both
literal Eq. (23) and the $\frac{L}{2}$-repaired quadratic bound fail. -/
theorem exists_smooth_bounded_grad_violating_c1_descent :
    let G : ℝ := 1; let σ : ℝ := 0; let L : ℝ := 1
    let c_Gamma_val : ℝ := 1; let C_Delta_val : ℝ := 1 / 4
    let f : ℝ → ℝ := fun θ ↦ 1 - Real.cos θ
    let gradF : ℝ → ℝ := fun θ ↦ Real.sin θ
    let θ_t : ℝ := Real.pi / 2; let η_t : ℝ := 1 / 10; let g : ℝ := gradF θ_t
    TauCeti.HasLipschitzGrad L f gradF ∧
      (∀ θ : ℝ, |gradF θ| ≤ G) ∧ (∀ θ : ℝ, 0 ≤ f θ) ∧ (0 < η_t ∧ η_t ≤ 1 / L) ∧
      (g = gradF θ_t) ∧ ((g - gradF θ_t) ^ 2 ≤ σ ^ 2) ∧
      (1 < c_Gamma_val / (2 * C_Delta_val)) ∧
      ¬ (f (θ_t - η_t * g) ≤
          f θ_t - η_t * (c_Gamma_val / (2 * C_Delta_val)) * (gradF θ_t) ^ 2 +
            η_t ^ 2 * (C_Delta_val ^ 2 / c_Gamma_val ^ 2) * (G ^ 2 + σ ^ 2)) ∧
      ¬ (f (θ_t - η_t * g) ≤
          f θ_t - η_t * (c_Gamma_val / (2 * C_Delta_val)) * (gradF θ_t) ^ 2 +
            (L / 2) * η_t ^ 2 * (G ^ 2 + σ ^ 2)) := by
  intro G σ L c_Gamma_val C_Delta_val f gradF θ_t η_t g
  have hSmooth : TauCeti.HasLipschitzGrad L f gradF := by
    have h1 := hasLipschitzGrad_one_sub_cos_scaled (L := 1) zero_lt_one
    rwa [show (fun θ : ℝ ↦ (1 / (1 : ℝ)) * (1 - Real.cos (1 * θ))) = f from
      funext fun θ ↦ by simp [f],
      show (fun θ : ℝ ↦ Real.sin ((1 : ℝ) * θ)) = gradF from funext fun θ ↦ by simp [gradF]] at h1
  have hsin_le : Real.sin (1 / 10 : ℝ) ≤ 1 / 10 := Real.sin_le (by norm_num)
  have hf_next : f (θ_t - η_t * g) = 1 - Real.sin (1 / 10) := by
    dsimp [f, g, gradF, θ_t, η_t]; rw [Real.sin_pi_div_two, mul_one, Real.cos_pi_div_two_sub]
  have hf_cur : f θ_t = 1 := by dsimp [f, θ_t]; rw [Real.cos_pi_div_two, sub_zero]
  have hgrad_cur : gradF θ_t = 1 := by dsimp [gradF, θ_t]; exact Real.sin_pi_div_two
  refine ⟨hSmooth, fun θ ↦ Real.abs_sin_le_one θ, fun θ ↦ by linarith [Real.cos_le_one θ],
    ⟨by norm_num, by norm_num⟩, rfl, by simp [g, σ], by norm_num, ?_, ?_⟩
  · rw [hf_next, hf_cur, hgrad_cur]; dsimp [η_t, c_Gamma_val, C_Delta_val, G, σ]; linarith
  · rw [hf_next, hf_cur, hgrad_cur]; dsimp [η_t, c_Gamma_val, C_Delta_val, L, G, σ]; linarith

/-- Refinement of `exists_smooth_bounded_grad_violating_unscaled_descent` showing that in the
$L = 20$ counterexample, $\eta_t = 1 / 20$ arises directly from
`effectiveStepSize (1 / 20) 1 1 0` with $C_\Delta = (1 + 0)^{1 - 1} = 1$, $c_\Gamma = 1$, and
$\mu_t (C_\Delta / c_\Gamma) \le 1 / L$. -/
theorem exists_smooth_bounded_grad_violating_unscaled_descent_step :
    let G : ℝ := 1; let σ : ℝ := 1; let L : ℝ := 20
    let μ_t : ℝ := 1 / 20; let δ : ℝ := 1; let R_Delta : ℝ := 0; let α : ℝ := 1
    let c_Gamma_paper : ℝ := 1; let C_Delta_paper : ℝ := (δ + R_Delta) ^ (1 - α)
    let f : ℝ → ℝ := fun θ ↦ (1 / L) * (1 - Real.cos (L * θ))
    let gradF : ℝ → ℝ := fun θ ↦ Real.sin (L * θ)
    let θ_t : ℝ := 0; let η_t : ℝ := effectiveStepSize μ_t α δ 0
    let g_plus : ℝ := 1; let g_minus : ℝ := -1
    0 < μ_t ∧ C_Delta_paper = 1 ∧ η_t = 1 / 20 ∧
      μ_t * (C_Delta_paper / c_Gamma_paper) ≤ 1 / L ∧
      TauCeti.HasLipschitzGrad L f gradF ∧
      (∀ θ : ℝ, |gradF θ| ≤ G) ∧ (∀ θ : ℝ, 0 ≤ f θ) ∧ (0 < η_t ∧ η_t ≤ 1 / L) ∧
      ((1 / 2 : ℝ) * g_plus + (1 / 2) * g_minus = gradF θ_t) ∧
      ((1 / 2 : ℝ) * (g_plus - gradF θ_t) ^ 2 + (1 / 2) * (g_minus - gradF θ_t) ^ 2 ≤ σ ^ 2) ∧
      ¬ ((1 / 2 : ℝ) * f (θ_t - η_t * g_plus) + (1 / 2) * f (θ_t - η_t * g_minus) ≤
          f θ_t - η_t * (c_Gamma_paper / (2 * C_Delta_paper)) * (gradF θ_t) ^ 2 +
            η_t ^ 2 * (C_Delta_paper ^ 2 / c_Gamma_paper ^ 2) * (G ^ 2 + σ ^ 2)) := by
  intro G σ L μ_t δ R_Delta α c_Gamma_paper C_Delta_paper f gradF θ_t η_t g_plus g_minus
  have hC : C_Delta_paper = 1 := by
    dsimp only [C_Delta_paper, δ, R_Delta, α]
    rw [show (1 : ℝ) - 1 = 0 by ring, Real.rpow_zero]
  have hη : η_t = 1 / 20 := by
    dsimp only [η_t, μ_t, α, δ]
    rw [effectiveStepSize_def, show (2 : ℝ) - 1 = 1 by ring, Real.Gamma_one,
      show (1 : ℝ) - 1 = 0 by ring, Real.rpow_zero]
    norm_num
  have hle : μ_t * (C_Delta_paper / c_Gamma_paper) ≤ 1 / L := by
    rw [hC]
    dsimp only [μ_t, c_Gamma_paper, L]
    norm_num
  have hbase := exists_smooth_bounded_grad_violating_unscaled_descent
  dsimp only at hbase
  rcases hbase with ⟨h1, h2, h3, _, h5, h6, h7⟩
  refine ⟨by norm_num [μ_t], hC, hη, hle, h1, h2, h3,
    ⟨by rw [hη]; norm_num, by rw [hη, show L = 20 from rfl]⟩, h5, h6, ?_⟩
  simpa [hC, hη, f, gradF, θ_t, g_plus, g_minus, c_Gamma_paper, L, G, σ] using h7

/-- Refinement of `exists_smooth_bounded_grad_violating_c1_descent` showing that in the $L = 1$,
$c_1 = 2$ counterexample, taking $\mu_t = \frac{2}{5}\Gamma(3/2)$, $\delta = 1/16$, $R_\Delta = 0$,
$\alpha = 1/2$, and $c_\Gamma = 1$ yields $0 < \mu_t$, $C_\Delta = 1/4$,
`effectiveStepSize μ_t α δ 0 = 1 / 10`, and $\mu_t (C_\Delta / c_\Gamma) \le 1 / 1$. -/
theorem exists_smooth_bounded_grad_violating_c1_descent_step :
    let G : ℝ := 1; let σ : ℝ := 0; let L : ℝ := 1
    let μ_t : ℝ := (2 / 5 : ℝ) * Real.Gamma (3 / 2)
    let δ : ℝ := 1 / 16; let R_Delta : ℝ := 0; let α : ℝ := 1 / 2
    let c_Gamma_paper : ℝ := 1; let C_Delta_paper : ℝ := (δ + R_Delta) ^ (1 - α)
    let f : ℝ → ℝ := fun θ ↦ 1 - Real.cos θ
    let gradF : ℝ → ℝ := fun θ ↦ Real.sin θ
    let θ_t : ℝ := Real.pi / 2; let η_t : ℝ := effectiveStepSize μ_t α δ 0
    let g : ℝ := gradF θ_t
    0 < μ_t ∧ C_Delta_paper = 1 / 4 ∧ η_t = 1 / 10 ∧
      μ_t * (C_Delta_paper / c_Gamma_paper) ≤ 1 / L ∧
      TauCeti.HasLipschitzGrad L f gradF ∧
      (∀ θ : ℝ, |gradF θ| ≤ G) ∧ (∀ θ : ℝ, 0 ≤ f θ) ∧ (0 < η_t ∧ η_t ≤ 1 / L) ∧
      (g = gradF θ_t) ∧ ((g - gradF θ_t) ^ 2 ≤ σ ^ 2) ∧
      (1 < c_Gamma_paper / (2 * C_Delta_paper)) ∧
      ¬ (f (θ_t - η_t * g) ≤
          f θ_t - η_t * (c_Gamma_paper / (2 * C_Delta_paper)) * (gradF θ_t) ^ 2 +
            η_t ^ 2 * (C_Delta_paper ^ 2 / c_Gamma_paper ^ 2) * (G ^ 2 + σ ^ 2)) ∧
      ¬ (f (θ_t - η_t * g) ≤
          f θ_t - η_t * (c_Gamma_paper / (2 * C_Delta_paper)) * (gradF θ_t) ^ 2 +
            (L / 2) * η_t ^ 2 * (G ^ 2 + σ ^ 2)) := by
  intro G σ L μ_t δ R_Delta α c_Gamma_paper C_Delta_paper f gradF θ_t η_t g
  have hGamma_pos : 0 < Real.Gamma (3 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  have hGamma_lt : Real.Gamma (3 / 2) < 1 := Real.Gamma_three_div_two_lt_one
  have hμ_pos : 0 < μ_t := by dsimp only [μ_t]; positivity
  have hC : C_Delta_paper = 1 / 4 := by
    dsimp only [C_Delta_paper, δ, R_Delta, α]
    rw [add_zero, show (1 / 16 : ℝ) = (1 / 4 : ℝ) ^ 2 by norm_num,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by ring, ← Real.sqrt_eq_rpow,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  have hη : η_t = 1 / 10 := by
    dsimp only [η_t, μ_t, α, δ]
    rw [effectiveStepSize_def, show (2 : ℝ) - 1 / 2 = 3 / 2 by ring,
      zero_add, show (1 / 16 : ℝ) = (1 / 4 : ℝ) ^ 2 by norm_num,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by ring, ← Real.sqrt_eq_rpow,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    have hne : Real.Gamma (3 / 2) ≠ 0 := hGamma_pos.ne'
    field_simp [hne]
    norm_num
  have hle : μ_t * (C_Delta_paper / c_Gamma_paper) ≤ 1 / L := by
    rw [hC]
    dsimp only [μ_t, c_Gamma_paper, L]
    linarith
  have hbase := exists_smooth_bounded_grad_violating_c1_descent
  dsimp only at hbase
  rcases hbase with ⟨h1, h2, h3, _, h5, h6, _, h8, h9⟩
  refine ⟨hμ_pos, hC, hη, hle, h1, h2, h3,
    ⟨by rw [hη]; norm_num, by rw [hη, show L = 1 from rfl]; norm_num⟩, h5, h6, ?_, ?_, ?_⟩
  · rw [hC]
    norm_num [c_Gamma_paper]
  · simpa [hC, hη, f, gradF, θ_t, g, c_Gamma_paper, G, σ] using h8
  · simpa [hC, hη, f, gradF, θ_t, g, c_Gamma_paper, L, G, σ] using h9

end Counterexamples

end Papers.arxiv_2505_02985

end
