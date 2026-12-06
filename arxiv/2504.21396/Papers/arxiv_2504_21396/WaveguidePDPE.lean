module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Ehrhardt, Jochen Glück, Pavel
   Petrov, Stefan Tappe, "Square Root Operators and the Well-Posedness of Pseudodifferential
   Parabolic Models of Wave Phenomena", arXiv:2504.21396 (v1), https://arxiv.org/abs/2504.21396v1,
   DOI: https://doi.org/10.1016/j.aml.2025.109644. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import PaperLib.Analysis.UnboundedOperator.Multiplication
public import Papers.arxiv_2504_21396.Existence

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Normed.Operator.Resolvent.Characterization
import TauCeti.Analysis.Normed.Operator.Resolvent.Unbounded
import TauCeti.Analysis.Semigroups.CauchyProblem.Uniqueness

/-!
# Absorptive Waveguide Perturbations and Piecewise Range-Dependent PDPEs (`arxiv-2504.21396`)

Application of the operator square root and contractive semigroup generation theory from
Section 3 of `arXiv:2504.21396v1` to self-adjoint differential operators perturbed by absorptive
complex multiplication potentials on `L²`, together with piecewise-constant range-dependent
waveguide propagation across `0 = x_0 ≤ x_1 ≤ ⋯ ≤ x_N = L`:

1. **Example 3.5 (general `(α, μ)` and Euclidean domain `Ω ⊆ ℝⁿ`)**:
   if `L` is self-adjoint on `Lp ℂ 2 μ` and `m : α → ℂ` is bounded and measurable with
   `δ ≤ (m ω).im` almost everywhere for `δ > 0`, then `A := L + MeasureTheory.l2MultOp μ m` has
   domain `D(A) = D(L)`, is closed, and satisfies
   `A.spectrum ∪ _root_.closure (numericalRange A) ⊆ upperStrip δ` via the Neumann-series lower
   half-plane resolvent estimate and connected-component propagation. Consequently `A` admits a
   first-quadrant square root `B` whose `i • B` generates a contractive `C₀`-semigroup.
2. **Wavenumber-squared specialization**: when `m(ω) = k(ω)^2` with positive real and imaginary
   parts bounded away from `0` and bounded norm, `L + m` satisfies the hypotheses of Example 3.5
   with `δ = 2 c_re c_im > 0`.
3. **Unbounded infinite-dimensional `L²(ℝ)` witness**: the genuinely unbounded self-adjoint
   position operator `(y ↦ y)` on `Lp ℂ 2 (volume : Measure ℝ)` perturbed by `1 + i` has
   `A.domain ≠ ⊤`, dense domain, and generates a contractive `C₀`-semigroup via `i A^{1/2}`.
4. **Piecewise-constant range-dependent waveguide (Remark 3.6)**: partitioning `[0, L]` into `N`
   subintervals `[x_{j-1}, x_j]` on which the medium potential equals `m_j(y)`, the Cauchy problem
   is solved stage-by-stage with interface state propagation `piecewiseStageState` and uniform
   contractive stability across all interfaces and subintervals.

## Main declarations

- `Papers.arxiv_2504_21396.l2BoundedMultCLM`: continuous linear multiplication operator on
  `Lp ℂ 2 μ` for an essentially bounded multiplier, bridged to `MeasureTheory.l2MultOp μ m`.
- `Papers.arxiv_2504_21396.selfAdjoint_add_l2MultOp_upperStrip`: Example 3.5 on an arbitrary
  measure space `(α, μ)`.
- `Papers.arxiv_2504_21396.selfAdjoint_add_mult_domain_wellPosed`,
  `Papers.arxiv_2504_21396.selfAdjoint_add_continuousOn_mult_openDomain_wellPosed`,
  `Papers.arxiv_2504_21396.selfAdjoint_add_wavenumberSq_domain_wellPosed`: Euclidean domain
  `Ω ⊆ ℝⁿ` specializations (measurable, continuous on open domain, and `m = k^2`).
- `Papers.arxiv_2504_21396.l2_real_position_plus_absorptive_nonvacuous`: genuinely unbounded
  infinite-dimensional witness on `L²(ℝ)`.
- `Papers.arxiv_2504_21396.WaveguidePartition`, `piecewiseStageState`,
  `piecewiseLocalSolution`, `piecewise_pdpe_subinterval_wellPosed`,
  `piecewise_selfAdjoint_add_mult_waveguide_wellPosed`: piecewise-constant range-dependent
  waveguide propagation (Remark 3.6) on `[0, L]`.

## Source correspondence

- `arXiv_preprint-2.tex` (`arXiv:2504.21396v1`):
  - Section 3 (lines 355–356): `selfAdjoint_add_wavenumberSq_domain_wellPosed`.
  - Section 3, Example 3.5 (`arXiv_preprint-2.tex:358-381`):
    `selfAdjoint_add_l2MultOp_upperStrip`, `selfAdjoint_add_mult_domain_wellPosed`,
    `selfAdjoint_add_continuousOn_mult_openDomain_wellPosed`.
  - Section 3, Remark 3.6 (`arXiv_preprint-2.tex:384-391`): `WaveguidePartition`,
    `piecewiseStageState`, `piecewiseLocalSolution`, `piecewise_pdpe_subinterval_wellPosed`,
    `piecewise_selfAdjoint_add_mult_waveguide_wellPosed`.

## Formalization Notes

None in Example 3.5 or Remark 3.6 (implemented under standard Lean axioms).
-/

public section

namespace Papers.arxiv_2504_21396

open Complex Filter MeasureTheory Metric Set Topology TauCeti.Semigroups
open PaperLib.LinearPMap (numericalRange)
open scoped ComplexConjugate InnerProductSpace LinearPMap

/-! ### Bounded `L²` multiplication operators and `L²` inner-product norm identities -/

section BoundedMultiplication

private theorem integrable_norm_sq_l2 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℂ 2 μ) : Integrable (fun ω ↦ ‖f ω‖ ^ 2) μ := by
  have hint : Integrable (fun ω ↦ (⟪f ω, f ω⟫_ℂ).re) μ :=
    Complex.reCLM.integrable_comp (L2.integrable_inner f f)
  refine hint.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  change RCLike.re ⟪f ω, f ω⟫_ℂ = ‖f ω‖ ^ 2
  exact inner_self_eq_norm_sq (𝕜 := ℂ) (f ω)

private theorem integral_norm_sq_l2 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℂ 2 μ) : ∫ ω, ‖f ω‖ ^ 2 ∂μ = ‖f‖ ^ 2 := by
  have hinner : ⟪f, f⟫_ℂ = ∫ ω, ⟪f ω, f ω⟫_ℂ ∂μ := L2.inner_def f f
  have hre : RCLike.re ⟪f, f⟫_ℂ = (∫ ω, ⟪f ω, f ω⟫_ℂ ∂μ).re := congrArg Complex.re hinner
  rw [inner_self_eq_norm_sq (𝕜 := ℂ) f] at hre
  have hcomm : (∫ ω, ⟪f ω, f ω⟫_ℂ ∂μ).re = ∫ ω, (⟪f ω, f ω⟫_ℂ).re ∂μ :=
    (Complex.reCLM.integral_comp_comm (L2.integrable_inner f f)).symm
  rw [hre, hcomm]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  change ‖f ω‖ ^ 2 = RCLike.re ⟪f ω, f ω⟫_ℂ
  exact (inner_self_eq_norm_sq (𝕜 := ℂ) (f ω)).symm

/-- If `m : α → ℂ` is almost everywhere measurable and almost everywhere bounded in norm, then
the maximal multiplication operator `MeasureTheory.l2MultOp μ m` has full domain `⊤`. -/
theorem l2MultOp_domain_eq_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {m : α → ℂ} (hm_meas : AEMeasurable m μ) {M : ℝ} (hm_bdd : ∀ᵐ ω ∂μ, ‖m ω‖ ≤ M) :
    (MeasureTheory.l2MultOp μ m).domain = ⊤ := by
  ext f
  simp only [MeasureTheory.l2MultOp_domain, Submodule.mem_top, iff_true]
  exact MeasureTheory.mem_l2MultOpDomain_of_ae_norm_le hm_meas hm_bdd f

private noncomputable def l2BoundedMultLM {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (m : α → ℂ) (hm_meas : AEMeasurable m μ) {M : ℝ} (hm_bdd : ∀ᵐ ω ∂μ, ‖m ω‖ ≤ M) :
    Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ where
  toFun f := MeasureTheory.l2MultOp μ m
    ⟨f, MeasureTheory.mem_l2MultOpDomain_of_ae_norm_le hm_meas hm_bdd f⟩
  map_add' f g := (MeasureTheory.l2MultOp μ m).map_add
    ⟨f, MeasureTheory.mem_l2MultOpDomain_of_ae_norm_le hm_meas hm_bdd f⟩
    ⟨g, MeasureTheory.mem_l2MultOpDomain_of_ae_norm_le hm_meas hm_bdd g⟩
  map_smul' c f := (MeasureTheory.l2MultOp μ m).map_smul c
    ⟨f, MeasureTheory.mem_l2MultOpDomain_of_ae_norm_le hm_meas hm_bdd f⟩

private theorem l2BoundedMultLM_norm_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (m : α → ℂ) (hm_meas : AEMeasurable m μ) {M : ℝ} (hM : 0 ≤ M)
    (hm_bdd : ∀ᵐ ω ∂μ, ‖m ω‖ ≤ M) (f : Lp ℂ 2 μ) :
    ‖l2BoundedMultLM μ m hm_meas hm_bdd f‖ ≤ M * ‖f‖ := by
  let g : Lp ℂ 2 μ := l2BoundedMultLM μ m hm_meas hm_bdd f
  have hg_ae : g =ᵐ[μ] fun ω ↦ m ω * f ω :=
    MeasureTheory.l2MultOp_apply_ae μ m
      ⟨f, MeasureTheory.mem_l2MultOpDomain_of_ae_norm_le hm_meas hm_bdd f⟩
  have hsq : ‖g‖ ^ 2 ≤ (M * ‖f‖) ^ 2 := by
    rw [← integral_norm_sq_l2 g, mul_pow, ← integral_norm_sq_l2 f, ← integral_const_mul]
    refine integral_mono_ae (integrable_norm_sq_l2 g)
      ((integrable_norm_sq_l2 f).const_mul (M ^ 2)) ?_
    filter_upwards [hg_ae, hm_bdd] with ω hω hmω
    rw [hω, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hmω 2) (sq_nonneg _)
  have hM_norm : 0 ≤ M * ‖f‖ := mul_nonneg hM (norm_nonneg f)
  nlinarith [norm_nonneg g]

/-- The continuous linear multiplication operator on `Lp ℂ 2 μ` induced by an almost everywhere
measurable multiplier `m : α → ℂ` with essential bound `‖m ω‖ ≤ M` (`0 ≤ M`). -/
@[nolint defsWithUnderscore]
noncomputable def l2BoundedMultCLM {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (m : α → ℂ) (hm_meas : AEMeasurable m μ) {M : ℝ} (hM : 0 ≤ M)
    (hm_bdd : ∀ᵐ ω ∂μ, ‖m ω‖ ≤ M) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  LinearMap.mkContinuous (l2BoundedMultLM μ m hm_meas hm_bdd) M
    (l2BoundedMultLM_norm_le μ m hm_meas hM hm_bdd)

/-- Evaluation of `l2BoundedMultCLM` on `f : Lp ℂ 2 μ` agrees with `MeasureTheory.l2MultOp μ m`. -/
@[simp]
theorem l2BoundedMultCLM_apply {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (m : α → ℂ) (hm_meas : AEMeasurable m μ) {M : ℝ} (hM : 0 ≤ M)
    (hm_bdd : ∀ᵐ ω ∂μ, ‖m ω‖ ≤ M) (f : Lp ℂ 2 μ) :
    l2BoundedMultCLM μ m hm_meas hM hm_bdd f =
      MeasureTheory.l2MultOp μ m
        ⟨f, MeasureTheory.mem_l2MultOpDomain_of_ae_norm_le hm_meas hm_bdd f⟩ := by
  rfl

/-- Almost-everywhere pointwise formula for `l2BoundedMultCLM`. -/
theorem l2BoundedMultCLM_apply_ae {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (m : α → ℂ) (hm_meas : AEMeasurable m μ) {M : ℝ} (hM : 0 ≤ M)
    (hm_bdd : ∀ᵐ ω ∂μ, ‖m ω‖ ≤ M) (f : Lp ℂ 2 μ) :
    (l2BoundedMultCLM μ m hm_meas hM hm_bdd f : Lp ℂ 2 μ) =ᵐ[μ] fun ω ↦ m ω * f ω :=
  MeasureTheory.l2MultOp_apply_ae μ m
    ⟨f, MeasureTheory.mem_l2MultOpDomain_of_ae_norm_le hm_meas hm_bdd f⟩

/-- Operator-norm bound `‖l2BoundedMultCLM μ m ...‖ ≤ M`. -/
theorem norm_l2BoundedMultCLM_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (m : α → ℂ) (hm_meas : AEMeasurable m μ) {M : ℝ} (hM : 0 ≤ M)
    (hm_bdd : ∀ᵐ ω ∂μ, ‖m ω‖ ≤ M) :
    ‖l2BoundedMultCLM μ m hm_meas hM hm_bdd‖ ≤ M :=
  LinearMap.mkContinuous_norm_le _ hM _

/-- Viewing `l2BoundedMultCLM` as a globally defined `LinearPMap` recovers `l2MultOp μ m`. -/
@[simp]
theorem l2BoundedMultCLM_toPMap_top {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (m : α → ℂ) (hm_meas : AEMeasurable m μ) {M : ℝ} (hM : 0 ≤ M)
    (hm_bdd : ∀ᵐ ω ∂μ, ‖m ω‖ ≤ M) :
    (l2BoundedMultCLM μ m hm_meas hM hm_bdd : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ).toPMap ⊤ =
      MeasureTheory.l2MultOp μ m := by
  refine LinearPMap.ext (l2MultOp_domain_eq_top hm_meas hm_bdd).symm fun f hf₁ hf₂ ↦ ?_
  rfl

private theorem im_inner_l2BoundedMultCLM_ge {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {m : α → ℂ} (hm_meas : AEMeasurable m μ) {M δ : ℝ} (hM : 0 ≤ M)
    (hm_bdd : ∀ᵐ ω ∂μ, ‖m ω‖ ≤ M) (hm_im : ∀ᵐ ω ∂μ, δ ≤ (m ω).im) (f : Lp ℂ 2 μ) :
    δ * ‖f‖ ^ 2 ≤ (⟪f, l2BoundedMultCLM μ m hm_meas hM hm_bdd f⟫_ℂ).im := by
  let B := l2BoundedMultCLM μ m hm_meas hM hm_bdd
  have hinner : ⟪f, B f⟫_ℂ = ∫ ω, ⟪f ω, (B f) ω⟫_ℂ ∂μ := L2.inner_def f (B f)
  have him : (⟪f, B f⟫_ℂ).im = ∫ ω, (⟪f ω, (B f) ω⟫_ℂ).im ∂μ := by
    rw [hinner]
    exact (Complex.imCLM.integral_comp_comm (L2.integrable_inner f (B f))).symm
  rw [him, ← integral_norm_sq_l2 f, ← integral_const_mul]
  have hint_rhs : Integrable (fun ω ↦ (⟪f ω, (B f) ω⟫_ℂ).im) μ :=
    Complex.imCLM.integrable_comp (L2.integrable_inner f (B f))
  refine integral_mono_ae ((integrable_norm_sq_l2 f).const_mul δ) hint_rhs ?_
  filter_upwards [l2BoundedMultCLM_apply_ae μ m hm_meas hM hm_bdd f, hm_im] with ω hBf hδm
  change δ * ‖f ω‖ ^ 2 ≤ (⟪f ω, (B f) ω⟫_ℂ).im
  have hinner_pt : ⟪f ω, m ω * f ω⟫_ℂ = m ω * ((‖f ω‖ ^ 2 : ℝ) : ℂ) := by
    rw [← smul_eq_mul (m ω) (f ω), inner_smul_right, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
    push_cast; rfl
  rw [hBf, hinner_pt]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
  exact mul_le_mul_of_nonneg_right hδm (sq_nonneg _)

end BoundedMultiplication

/-! ### Self-adjoint operators perturbed by absorptive multipliers on `L²` -/

section SelfAdjointPlusMult

/-- Let `L` be a self-adjoint linear operator on `Lp ℂ 2 μ` and `m : α → ℂ` be an almost
everywhere measurable multiplier satisfying `‖m ω‖ ≤ M` and `δ ≤ (m ω).im` almost everywhere for
some `δ > 0`. Then `A := L + MeasureTheory.l2MultOp μ m` has domain `L.domain`, is closed, and
satisfies `A.spectrum ∪ _root_.closure (numericalRange A) ⊆ upperStrip δ`. -/
theorem selfAdjoint_add_l2MultOp_upperStrip {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {L : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ} (hL : IsSelfAdjoint L)
    {m : α → ℂ} (hm_meas : AEMeasurable m μ)
    {M δ : ℝ} (hδ : 0 < δ)
    (hm_bdd : ∀ᵐ ω ∂μ, ‖m ω‖ ≤ M)
    (hm_im : ∀ᵐ ω ∂μ, δ ≤ (m ω).im) :
    (L + MeasureTheory.l2MultOp μ m).domain = L.domain ∧
    (L + MeasureTheory.l2MultOp μ m).IsClosed ∧
    numericalRange (L + MeasureTheory.l2MultOp μ m) ⊆ upperStrip δ ∧
    (L + MeasureTheory.l2MultOp μ m).spectrum ∪
      _root_.closure (numericalRange (L + MeasureTheory.l2MultOp μ m)) ⊆ upperStrip δ := by
  let M₀ : ℝ := max M 0
  have hM₀ : 0 ≤ M₀ := le_max_right M 0
  have hm_bdd₀ : ∀ᵐ ω ∂μ, ‖m ω‖ ≤ M₀ :=
    hm_bdd.mono fun ω hω ↦ hω.trans (le_max_left M 0)
  let B : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := l2BoundedMultCLM μ m hm_meas hM₀ hm_bdd₀
  have hB_top : (B : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ).toPMap ⊤ = MeasureTheory.l2MultOp μ m :=
    l2BoundedMultCLM_toPMap_top μ m hm_meas hM₀ hm_bdd₀
  have hA_eq : L + MeasureTheory.l2MultOp μ m =
      L + (B : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ).toPMap ⊤ := by
    rw [hB_top]
  have hdom : (L + MeasureTheory.l2MultOp μ m).domain = L.domain := by
    change L.domain ⊓ (MeasureTheory.l2MultOp μ m).domain = L.domain
    rw [l2MultOp_domain_eq_top hm_meas hm_bdd, inf_top_eq]
  have hL_closed : L.IsClosed :=
    (LinearPMap.mem_resolventSet_iff_isClosed_and_bijective.mp hL.I_mem_resolventSet).1
  have hA_closed : (L + MeasureTheory.l2MultOp μ m).IsClosed := by
    rw [hA_eq, LinearPMap.isClosed_add_toPMap_top_iff]
    exact hL_closed
  have hnum : numericalRange (L + MeasureTheory.l2MultOp μ m) ⊆ upperStrip δ := by
    intro z hz
    rw [PaperLib.LinearPMap.mem_numericalRange_iff] at hz
    obtain ⟨x, hx_norm, rfl⟩ := hz
    rw [mem_upperStrip_iff]
    have hxL : (x : Lp ℂ 2 μ) ∈ L.domain := (Submodule.mem_inf.mp x.2).1
    have happly : (L + MeasureTheory.l2MultOp μ m) x =
        L ⟨(x : Lp ℂ 2 μ), hxL⟩ + B (x : Lp ℂ 2 μ) := rfl
    rw [happly, inner_add_right, Complex.add_im]
    have hL_im : (⟪(x : Lp ℂ 2 μ), L ⟨(x : Lp ℂ 2 μ), hxL⟩⟫_ℂ).im = 0 :=
      hL.isFormalAdjoint.im_inner_self_apply ⟨(x : Lp ℂ 2 μ), hxL⟩
    have hB_im : δ * ‖(x : Lp ℂ 2 μ)‖ ^ 2 ≤ (⟪(x : Lp ℂ 2 μ), B (x : Lp ℂ 2 μ)⟫_ℂ).im :=
      im_inner_l2BoundedMultCLM_ge hm_meas hM₀ hm_bdd₀ hm_im (x : Lp ℂ 2 μ)
    rw [hx_norm, one_pow, mul_one] at hB_im
    linarith
  have hcl_num :
      _root_.closure (numericalRange (L + MeasureTheory.l2MultOp μ m)) ⊆ upperStrip δ :=
    closure_minimal hnum (isClosed_upperStrip δ)
  let R : ℝ := M₀ + 1
  have hR_pos : 0 < R := by positivity
  let z₀ : ℂ := -Complex.I * (R : ℂ)
  have hz₀_im : z₀.im = -R := by simp [z₀]
  have hz₀_im_ne : RCLike.im z₀ ≠ 0 := by change z₀.im ≠ 0; linarith
  have hz₀_compl : z₀ ∈ (upperStrip δ)ᶜ := by
    rw [Set.mem_compl_iff, mem_upperStrip_iff, hz₀_im]; linarith
  have hz₀_L_res : z₀ ∈ L.resolventSet := hL.mem_resolventSet_of_im_ne_zero hz₀_im_ne
  have hres_norm : ‖L.resolvent z₀‖ ≤ R⁻¹ := by
    have habs : |RCLike.im z₀| = R := by
      change |z₀.im| = R; rw [hz₀_im, abs_neg, abs_of_pos hR_pos]
    simpa only [habs] using hL.norm_resolvent_le hz₀_im_ne
  have hBM_lt_one : ‖B * L.resolvent z₀‖ < 1 := by
    calc ‖B * L.resolvent z₀‖
        ≤ ‖B‖ * ‖L.resolvent z₀‖ := ContinuousLinearMap.opNorm_comp_le B (L.resolvent z₀)
      _ ≤ M₀ * R⁻¹ := mul_le_mul (norm_l2BoundedMultCLM_le μ m hm_meas hM₀ hm_bdd₀)
          hres_norm (norm_nonneg _) hM₀
      _ < R * R⁻¹ := mul_lt_mul_of_pos_right (by linarith : M₀ < R) (inv_pos.mpr hR_pos)
      _ = 1 := mul_inv_cancel₀ hR_pos.ne'
  have hz₀_A_res : z₀ ∈ (L + MeasureTheory.l2MultOp μ m).resolventSet := by
    have hmem := (ContinuousLinearMap.isResolventAt_vadd_of_norm_mul_resolvent_lt_one
      B hz₀_L_res hBM_lt_one).mem_resolventSet
    rwa [← LinearPMap.add_toPMap_top_eq_vadd L (B : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ), ← hA_eq] at hmem
  have hcompl_res : (upperStrip δ)ᶜ ⊆ (L + MeasureTheory.l2MultOp μ m).resolventSet :=
    subset_resolventSet_of_isPreconnected_compl_closure_numericalRange
      (L + MeasureTheory.l2MultOp μ m) (compl_subset_compl.mpr hcl_num)
      (compl_upperStrip_isPreconnected δ) ⟨z₀, hz₀_compl, hz₀_A_res⟩
  have hspec : (L + MeasureTheory.l2MultOp μ m).spectrum ⊆ upperStrip δ := fun z hz ↦ by
    by_contra hz_not
    exact (LinearPMap.mem_spectrum_iff (L + MeasureTheory.l2MultOp μ m) z).mp hz
      (hcompl_res hz_not)
  exact ⟨hdom, hA_closed, hnum, union_subset hspec hcl_num⟩

/-- On a measurable subset `Ω ⊆ ℝⁿ`, adding a bounded measurable absorptive multiplier `m` with
`δ ≤ (m ω).im` (`δ > 0`) on `Ω` to a self-adjoint operator `L` on `L²(Ω)` yields an operator
`A = L + m` with `A.spectrum ∪ _root_.closure (numericalRange A) ⊆ upperStrip δ`, an operator
square root `B` in `firstQuadrant`, and a complex-linear contractive `C₀`-semigroup generated by
`Complex.I • B`. -/
theorem selfAdjoint_add_mult_domain_wellPosed {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω)
    {L : Lp ℂ 2 (volume.restrict Ω) →ₗ.[ℂ] Lp ℂ 2 (volume.restrict Ω)}
    (hL : IsSelfAdjoint L)
    {m : EuclideanSpace ℝ (Fin n) → ℂ} (hm_meas : AEMeasurable m (volume.restrict Ω))
    {M δ : ℝ} (hδ : 0 < δ)
    (hm_bdd : ∀ ω ∈ Ω, ‖m ω‖ ≤ M)
    (hm_im : ∀ ω ∈ Ω, δ ≤ (m ω).im) :
    let A := L + MeasureTheory.l2MultOp (volume.restrict Ω) m
    A.domain = L.domain ∧
    A.spectrum ∪ _root_.closure (numericalRange A) ⊆ upperStrip δ ∧
    ∃ B : Lp ℂ 2 (volume.restrict Ω) →ₗ.[ℂ] Lp ℂ 2 (volume.restrict Ω),
      IsOperatorSquareRoot A B ∧
      B.spectrum ⊆ firstQuadrant ∧
      numericalRange B ⊆ firstQuadrant ∧
      ∃ S : ContractionSemigroup (Lp ℂ 2 (volume.restrict Ω)),
        ∃ hS_cl : S.toStronglyContinuousSemigroup.IsComplexLinear,
          S.toStronglyContinuousSemigroup.generator = (Complex.I • B).restrictScalars ℝ ∧
          S.toStronglyContinuousSemigroup.complexGenerator hS_cl = Complex.I • B := by
  have hm_bdd_ae : ∀ᵐ ω ∂volume.restrict Ω, ‖m ω‖ ≤ M :=
    ae_restrict_of_forall_mem hΩ hm_bdd
  have hm_im_ae : ∀ᵐ ω ∂volume.restrict Ω, δ ≤ (m ω).im :=
    ae_restrict_of_forall_mem hΩ hm_im
  obtain ⟨hdom, _, _, hstrip⟩ :=
    selfAdjoint_add_l2MultOp_upperStrip hL hm_meas hδ hm_bdd_ae hm_im_ae
  obtain ⟨B, hB_root, hB_spec, hB_num, _, S, hS_cl, hS_gen, hS_cgen⟩ :=
    exists_contractionSemigroup_I_smul_squareRoot hδ hstrip
  exact ⟨hdom, hstrip, B, hB_root, hB_spec, hB_num, S, hS_cl, hS_gen, hS_cgen⟩

/-- Continuous-multiplier specialization on an open Euclidean domain `Ω ⊆ ℝⁿ`: if `L` is
self-adjoint on `L²(Ω)` and `m : ℝⁿ → ℂ` is continuous and bounded on `Ω` with `δ ≤ (m ω).im`
(`δ > 0`), then `A = L + m` satisfies
`A.spectrum ∪ _root_.closure (numericalRange A) ⊆ upperStrip δ` and `Complex.I • A^{1/2}`
generates a contractive `C₀`-semigroup on `L²(Ω)`. -/
theorem selfAdjoint_add_continuousOn_mult_openDomain_wellPosed {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {L : Lp ℂ 2 (volume.restrict Ω) →ₗ.[ℂ] Lp ℂ 2 (volume.restrict Ω)}
    (hL : IsSelfAdjoint L)
    {m : EuclideanSpace ℝ (Fin n) → ℂ} (hm_cont : ContinuousOn m Ω)
    {M δ : ℝ} (hδ : 0 < δ)
    (hm_bdd : ∀ ω ∈ Ω, ‖m ω‖ ≤ M)
    (hm_im : ∀ ω ∈ Ω, δ ≤ (m ω).im) :
    let A := L + MeasureTheory.l2MultOp (volume.restrict Ω) m
    A.domain = L.domain ∧
    A.spectrum ∪ _root_.closure (numericalRange A) ⊆ upperStrip δ ∧
    ∃ B : Lp ℂ 2 (volume.restrict Ω) →ₗ.[ℂ] Lp ℂ 2 (volume.restrict Ω),
      IsOperatorSquareRoot A B ∧
      B.spectrum ⊆ firstQuadrant ∧
      numericalRange B ⊆ firstQuadrant ∧
      ∃ S : ContractionSemigroup (Lp ℂ 2 (volume.restrict Ω)),
        S.toStronglyContinuousSemigroup.generator = (Complex.I • B).restrictScalars ℝ := by
  have hm_meas : AEMeasurable m (volume.restrict Ω) :=
    (hm_cont.aestronglyMeasurable hΩ.measurableSet).aemeasurable
  obtain ⟨hdom, hstrip, B, hB_root, hB_spec, hB_num, S, _, hS_gen, _⟩ :=
    selfAdjoint_add_mult_domain_wellPosed hΩ.measurableSet hL hm_meas hδ hm_bdd hm_im
  exact ⟨hdom, hstrip, B, hB_root, hB_spec, hB_num, S, hS_gen⟩

/-- Helmholtz wavenumber-squared specialization: if `k : ℝⁿ → ℂ` is measurable on `Ω` with
`c_re ≤ (k ω).re`, `c_im ≤ (k ω).im` (`c_re, c_im > 0`), and `‖k ω‖ ≤ K` on `Ω`, then the squared
wavenumber potential `m(ω) = k(ω)^2` satisfies `2 * c_re * c_im ≤ (m ω).im` and `‖m ω‖ ≤ K^2`,
so `A = L + k^2` admits a first-quadrant square root generating a contractive `C₀`-semigroup. -/
theorem selfAdjoint_add_wavenumberSq_domain_wellPosed {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω)
    {L : Lp ℂ 2 (volume.restrict Ω) →ₗ.[ℂ] Lp ℂ 2 (volume.restrict Ω)}
    (hL : IsSelfAdjoint L)
    {k : EuclideanSpace ℝ (Fin n) → ℂ} (hk_meas : AEMeasurable k (volume.restrict Ω))
    {K c_re c_im : ℝ} (hcre : 0 < c_re) (hcim : 0 < c_im)
    (hk_bdd : ∀ ω ∈ Ω, ‖k ω‖ ≤ K)
    (hk_re : ∀ ω ∈ Ω, c_re ≤ (k ω).re)
    (hk_im : ∀ ω ∈ Ω, c_im ≤ (k ω).im) :
    let A := L + MeasureTheory.l2MultOp (volume.restrict Ω) (fun ω ↦ k ω ^ 2)
    A.spectrum ∪ _root_.closure (numericalRange A) ⊆ upperStrip (2 * c_re * c_im) ∧
    ∃ B : Lp ℂ 2 (volume.restrict Ω) →ₗ.[ℂ] Lp ℂ 2 (volume.restrict Ω),
      IsOperatorSquareRoot A B ∧
      ∃ S : ContractionSemigroup (Lp ℂ 2 (volume.restrict Ω)),
        S.toStronglyContinuousSemigroup.generator = (Complex.I • B).restrictScalars ℝ := by
  have hm_meas : AEMeasurable (fun ω ↦ k ω ^ 2) (volume.restrict Ω) := hk_meas.pow_const 2
  have hδ : 0 < 2 * c_re * c_im := by positivity
  have hm_bdd : ∀ ω ∈ Ω, ‖k ω ^ 2‖ ≤ K ^ 2 := fun ω hω ↦ by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hk_bdd ω hω) 2
  have hm_im : ∀ ω ∈ Ω, 2 * c_re * c_im ≤ (k ω ^ 2).im := fun ω hω ↦ by
    rw [sq, Complex.mul_im]; nlinarith [hk_re ω hω, hk_im ω hω]
  obtain ⟨_, hstrip, B, hB_root, _, _, S, _, hS_gen, _⟩ :=
    selfAdjoint_add_mult_domain_wellPosed hΩ hL hm_meas hδ hm_bdd hm_im
  exact ⟨hstrip, B, hB_root, S, hS_gen⟩

end SelfAdjointPlusMult

/-! ### Unbounded infinite-dimensional `L²(ℝ)` witness -/

section UnboundedWitness

private theorem position_l2MultOp_domain_ne_top :
    (MeasureTheory.l2MultOp (volume : Measure ℝ) (fun y : ℝ ↦ (y : ℂ))).domain ≠ ⊤ := by
  intro htop
  let φ : ℝ → ℂ := (Set.Ioi (1 : ℝ)).indicator (fun y : ℝ ↦ ((y⁻¹ : ℝ) : ℂ))
  have hφ_meas : AEStronglyMeasurable φ (volume : Measure ℝ) :=
    (Complex.continuous_ofReal.measurable.comp measurable_inv).aestronglyMeasurable.indicator
      measurableSet_Ioi
  have hrpow_int : IntegrableOn (fun y : ℝ ↦ y ^ (-2 : ℝ)) (Set.Ioi (1 : ℝ)) volume :=
    (integrableOn_Ioi_rpow_iff (by norm_num : (0 : ℝ) < 1)).mpr (by norm_num)
  have hsq_int : Integrable (fun y : ℝ ↦ ‖φ y‖ ^ 2) (volume : Measure ℝ) := by
    have heq : (fun y : ℝ ↦ ‖φ y‖ ^ 2) =
        (Set.Ioi (1 : ℝ)).indicator (fun y : ℝ ↦ y ^ (-2 : ℝ)) := by
      ext y
      by_cases hy : y ∈ Set.Ioi (1 : ℝ)
      · have hy_pos : 0 < y := lt_trans zero_lt_one hy
        simp only [φ, Set.indicator_of_mem hy, Complex.norm_real, Real.norm_eq_abs,
          abs_inv, abs_of_pos hy_pos]
        rw [Real.rpow_neg hy_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact inv_pow y 2
      · simp [φ, Set.indicator_of_notMem hy]
    rw [heq, integrable_indicator_iff measurableSet_Ioi]
    exact hrpow_int
  have hφ_mem : MemLp φ 2 (volume : Measure ℝ) :=
    (memLp_two_iff_integrable_sq_norm hφ_meas).mpr hsq_int
  let f : Lp ℂ 2 (volume : Measure ℝ) := hφ_mem.toLp φ
  have hf_dom :
      f ∈ (MeasureTheory.l2MultOp (volume : Measure ℝ) (fun y : ℝ ↦ (y : ℂ))).domain := by
    rw [htop]; trivial
  rw [MeasureTheory.l2MultOp_domain, MeasureTheory.mem_l2MultOpDomain_iff] at hf_dom
  have hmul_mem : MemLp (fun y : ℝ ↦ (y : ℂ) * φ y) 2 (volume : Measure ℝ) :=
    hf_dom.ae_eq (hφ_mem.coeFn_toLp.mono fun y hy ↦ by rw [hy])
  have hmul_meas : AEStronglyMeasurable (fun y : ℝ ↦ (y : ℂ) * φ y) (volume : Measure ℝ) :=
    Complex.continuous_ofReal.measurable.aestronglyMeasurable.mul hφ_meas
  have hmul_int : Integrable (fun y : ℝ ↦ ‖(y : ℂ) * φ y‖ ^ 2) (volume : Measure ℝ) :=
    (memLp_two_iff_integrable_sq_norm hmul_meas).mp hmul_mem
  have hmul_eq : (fun y : ℝ ↦ ‖(y : ℂ) * φ y‖ ^ 2) =
      (Set.Ioi (1 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) := by
    ext y
    by_cases hy : y ∈ Set.Ioi (1 : ℝ)
    · have hy_ne : y ≠ 0 := (lt_trans zero_lt_one hy).ne'
      dsimp only [φ]
      rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, ← Complex.ofReal_mul,
        mul_inv_cancel₀ hy_ne, Complex.ofReal_one, norm_one, one_pow]
    · simp [φ, Set.indicator_of_notMem hy]
  rw [hmul_eq, integrable_indicator_iff measurableSet_Ioi] at hmul_int
  rcases integrable_const_iff.mp hmul_int with h10 | hfin
  · norm_num at h10
  · have hlt := hfin.measure_univ_lt_top
    rw [Measure.restrict_apply_univ, Real.volume_Ioi] at hlt
    exact lt_irrefl ⊤ hlt

/-- Non-vacuity witness on the infinite-dimensional Hilbert space `L²(ℝ)`: the unbounded
self-adjoint position operator `(L f)(y) = y f(y)` perturbed by the constant absorptive potential
`m(y) = 1 + i` produces a closed, densely defined, strictly unbounded operator `A` (`A.domain ≠ ⊤`)
satisfying `A.spectrum ∪ _root_.closure (numericalRange A) ⊆ upperStrip 1` whose first-quadrant
square root generates a contractive `C₀`-semigroup on `L²(ℝ)`. -/
theorem l2_real_position_plus_absorptive_nonvacuous :
    ∃ A : Lp ℂ 2 (volume : Measure ℝ) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure ℝ),
      A.IsClosed ∧ Dense (A.domain : Set (Lp ℂ 2 (volume : Measure ℝ))) ∧ A.domain ≠ ⊤ ∧
      A.spectrum ∪ _root_.closure (numericalRange A) ⊆ upperStrip 1 ∧
      ∃ B : Lp ℂ 2 (volume : Measure ℝ) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure ℝ),
        IsOperatorSquareRoot A B ∧
        ∃ S : ContractionSemigroup (Lp ℂ 2 (volume : Measure ℝ)),
          S.toStronglyContinuousSemigroup.generator = (Complex.I • B).restrictScalars ℝ := by
  let L := MeasureTheory.l2MultOp (volume : Measure ℝ) (fun y : ℝ ↦ (y : ℂ))
  let m : ℝ → ℂ := fun _ ↦ (1 : ℂ) + Complex.I
  have hL : IsSelfAdjoint L := MeasureTheory.isSelfAdjoint_l2MultOp_position_real
  have hm_meas : AEMeasurable m (volume : Measure ℝ) := measurable_const.aemeasurable
  have hm_bdd : ∀ᵐ ω ∂(volume : Measure ℝ), ‖m ω‖ ≤ 2 :=
    Filter.Eventually.of_forall fun _ ↦ (norm_add_le (1 : ℂ) Complex.I).trans_eq (by norm_num)
  have hm_im : ∀ᵐ ω ∂(volume : Measure ℝ), (1 : ℝ) ≤ (m ω).im :=
    Filter.Eventually.of_forall fun _ ↦ by simp [m]
  obtain ⟨hdom, hclosed, _, hstrip⟩ :=
    selfAdjoint_add_l2MultOp_upperStrip hL hm_meas zero_lt_one hm_bdd hm_im
  have hdense : Dense ((L + MeasureTheory.l2MultOp (volume : Measure ℝ) m).domain :
      Set (Lp ℂ 2 (volume : Measure ℝ))) := by
    rw [hdom]
    exact MeasureTheory.l2MultOp_denseDomain Complex.continuous_ofReal.measurable.aemeasurable
  have hne_top : (L + MeasureTheory.l2MultOp (volume : Measure ℝ) m).domain ≠ ⊤ := by
    rw [hdom]; exact position_l2MultOp_domain_ne_top
  obtain ⟨B, hB_root, _, _, _, S, _, hS_gen, _⟩ :=
    exists_contractionSemigroup_I_smul_squareRoot zero_lt_one hstrip
  exact ⟨L + MeasureTheory.l2MultOp (volume : Measure ℝ) m,
    hclosed, hdense, hne_top, hstrip, B, hB_root, S, hS_gen⟩

end UnboundedWitness

/-! ### Piecewise-constant range-dependent waveguide PDPE on `[0, L]` -/

section PiecewiseWaveguide

/-- A partition `0 = x_0 ≤ x_1 ≤ ⋯ ≤ x_N = L` subdividing the propagation range `[0, L]` into `N`
contiguous waveguide subintervals `[x_{j-1}, x_j]`. -/
@[ext]
structure WaveguidePartition (N : ℕ) (L : ℝ) where
  /-- Partition nodes `x_0, x_1, …, x_N`. -/
  pts : Fin (N + 1) → ℝ
  /-- Left boundary condition `x_0 = 0`. -/
  pts_zero : pts 0 = 0
  /-- Right boundary condition `x_N = L`. -/
  pts_last : pts (Fin.last N) = L
  /-- Monotonicity `x_i ≤ x_j` for `i ≤ j`. -/
  monotone : Monotone pts

attribute [nolint defsWithUnderscore] WaveguidePartition.pts

/-- Every subinterval `[x_{j-1}, x_j]` of a `WaveguidePartition` has nonnegative length. -/
theorem WaveguidePartition.step_nonneg {N : ℕ} {L : ℝ} (P : WaveguidePartition N L) (j : Fin N) :
    0 ≤ P.pts j.succ - P.pts j.castSucc :=
  sub_nonneg.mpr (P.monotone (Fin.castSucc_le_succ j))

/-- The total waveguide length `L` of any `WaveguidePartition N L` is nonnegative. -/
theorem WaveguidePartition.length_nonneg {N : ℕ} {L : ℝ} (P : WaveguidePartition N L) :
    0 ≤ L := by
  rw [← P.pts_last, ← P.pts_zero]
  exact P.monotone (Fin.zero_le (Fin.last N))

/-- Canonical uniform partition `x_i = i * (L / N)` of `[0, L]` into `N > 0` equal subintervals. -/
@[nolint defsWithUnderscore]
noncomputable def WaveguidePartition.uniform {N : ℕ} (hN : 0 < N) {L : ℝ} (hL : 0 ≤ L) :
    WaveguidePartition N L where
  pts i := (i.1 : ℝ) * (L / (N : ℝ))
  pts_zero := by simp
  pts_last := by
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    simp [Fin.last, mul_div_cancel₀ _ hN_ne]
  monotone i j hij := by
    have hdiv : 0 ≤ L / (N : ℝ) := div_nonneg hL (Nat.cast_nonneg N)
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hdiv

/-- Node formula for `WaveguidePartition.uniform`. -/
@[simp]
theorem WaveguidePartition.uniform_pts {N : ℕ} (hN : 0 < N) {L : ℝ} (hL : 0 ≤ L)
    (i : Fin (N + 1)) :
    (WaveguidePartition.uniform hN hL).pts i = (i.1 : ℝ) * (L / (N : ℝ)) := by
  rfl

/-- Interface states `u(x_0), u(x_1), …, u(x_N)` obtained by marching an initial field `u₀ : H`
across the `N` waveguide stages via the contractive `C₀`-semigroups `S j`. -/
@[nolint defsWithUnderscore]
noncomputable def piecewiseStageState {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {N : ℕ} {L : ℝ} (P : WaveguidePartition N L) (S : Fin N → ContractionSemigroup H)
    (u₀ : H) : Fin (N + 1) → H :=
  Fin.induction u₀ (fun j v ↦
    (S j).toStronglyContinuousSemigroup.realOperator (P.pts j.succ - P.pts j.castSucc) v)

/-- Definitional formula for `piecewiseStageState`. -/
theorem piecewiseStageState_def {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {N : ℕ} {L : ℝ} (P : WaveguidePartition N L) (S : Fin N → ContractionSemigroup H)
    (u₀ : H) :
    piecewiseStageState P S u₀ =
      Fin.induction u₀ (fun j v ↦
        (S j).toStronglyContinuousSemigroup.realOperator
          (P.pts j.succ - P.pts j.castSucc) v) :=
  by rfl

@[simp]
theorem piecewiseStageState_zero {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {N : ℕ} {L : ℝ} (P : WaveguidePartition N L) (S : Fin N → ContractionSemigroup H)
    (u₀ : H) :
    piecewiseStageState P S u₀ 0 = u₀ := by
  rw [piecewiseStageState_def P]; exact Fin.induction_zero _ _

@[simp]
theorem piecewiseStageState_succ {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {N : ℕ} {L : ℝ} (P : WaveguidePartition N L) (S : Fin N → ContractionSemigroup H)
    (u₀ : H) (j : Fin N) :
    piecewiseStageState P S u₀ j.succ =
      (S j).toStronglyContinuousSemigroup.realOperator (P.pts j.succ - P.pts j.castSucc)
        (piecewiseStageState P S u₀ j.castSucc) := by
  rw [piecewiseStageState_def P]; dsimp only; exact Fin.induction_succ _ _ j

/-- Local wavefield `t ↦ T_{j, t} u(x_{j-1})` propagating from the `j`-th interface `x_{j-1}`
under the `j`-th stage semigroup `S j` (`t = x - x_{j-1} ≥ 0`). -/
@[nolint defsWithUnderscore]
noncomputable def piecewiseLocalSolution {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {N : ℕ} {L : ℝ} (P : WaveguidePartition N L) (S : Fin N → ContractionSemigroup H)
    (u₀ : H) (j : Fin N) (t : ℝ) : H :=
  (S j).toStronglyContinuousSemigroup.realOperator t (piecewiseStageState P S u₀ j.castSucc)

/-- Definitional formula for `piecewiseLocalSolution`. -/
theorem piecewiseLocalSolution_def {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {N : ℕ} {L : ℝ} (P : WaveguidePartition N L) (S : Fin N → ContractionSemigroup H)
    (u₀ : H) (j : Fin N) :
    piecewiseLocalSolution P S u₀ j = fun t ↦
      (S j).toStronglyContinuousSemigroup.realOperator t
        (piecewiseStageState P S u₀ j.castSucc) :=
  by rfl

@[simp]
theorem piecewiseLocalSolution_apply {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {N : ℕ} {L : ℝ} (P : WaveguidePartition N L) (S : Fin N → ContractionSemigroup H)
    (u₀ : H) (j : Fin N) (t : ℝ) :
    piecewiseLocalSolution P S u₀ j t =
      (S j).toStronglyContinuousSemigroup.realOperator t
        (piecewiseStageState P S u₀ j.castSucc) :=
  by rfl

/-- At local offset `t = 0`, `piecewiseLocalSolution` reproduces the incoming interface state
`piecewiseStageState P S u₀ j.castSucc`. -/
theorem piecewiseLocalSolution_zero {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {N : ℕ} {L : ℝ} (P : WaveguidePartition N L) (S : Fin N → ContractionSemigroup H)
    (u₀ : H) (j : Fin N) :
    piecewiseLocalSolution P S u₀ j 0 = piecewiseStageState P S u₀ j.castSucc := by
  rw [piecewiseLocalSolution_apply P, StronglyContinuousSemigroup.realOperator_zero_apply]

/-- At the end of the `j`-th subinterval (`t = x_j - x_{j-1}`), `piecewiseLocalSolution` matches
the outgoing interface state `piecewiseStageState P S u₀ j.succ`. -/
theorem piecewiseLocalSolution_step {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {N : ℕ} {L : ℝ} (P : WaveguidePartition N L) (S : Fin N → ContractionSemigroup H)
    (u₀ : H) (j : Fin N) :
    piecewiseLocalSolution P S u₀ j (P.pts j.succ - P.pts j.castSucc) =
      piecewiseStageState P S u₀ j.succ := by
  rw [piecewiseLocalSolution_apply P, piecewiseStageState_succ P]

/-- Contractive norm bound `‖u(x_i)‖ ≤ ‖u₀‖` across all waveguide interfaces `i : Fin (N + 1)`. -/
theorem norm_piecewiseStageState_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {N : ℕ} {L : ℝ} (P : WaveguidePartition N L) (S : Fin N → ContractionSemigroup H)
    (u₀ : H) (i : Fin (N + 1)) :
    ‖piecewiseStageState P S u₀ i‖ ≤ ‖u₀‖ := by
  induction i using Fin.induction with
  | zero => rw [piecewiseStageState_zero]
  | succ j ih =>
    rw [piecewiseStageState_succ]
    calc ‖(S j).toStronglyContinuousSemigroup.realOperator (P.pts j.succ - P.pts j.castSucc)
          (piecewiseStageState P S u₀ j.castSucc)‖
        ≤ ‖(S j).toStronglyContinuousSemigroup.realOperator (P.pts j.succ - P.pts j.castSucc)‖ *
            ‖piecewiseStageState P S u₀ j.castSucc‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖piecewiseStageState P S u₀ j.castSucc‖ :=
          mul_le_mul_of_nonneg_right ((S j).contracting_real _) (norm_nonneg _)
      _ = ‖piecewiseStageState P S u₀ j.castSucc‖ := one_mul _
      _ ≤ ‖u₀‖ := ih

/-- Uniform contractive Lipschitz dependence `‖u(x_i) - v(x_i)‖ ≤ ‖u₀ - v₀‖` on initial data
across all waveguide interfaces `i : Fin (N + 1)`. -/
theorem norm_piecewiseStageState_sub_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {N : ℕ} {L : ℝ} (P : WaveguidePartition N L) (S : Fin N → ContractionSemigroup H)
    (u₀ v₀ : H) (i : Fin (N + 1)) :
    ‖piecewiseStageState P S u₀ i - piecewiseStageState P S v₀ i‖ ≤ ‖u₀ - v₀‖ := by
  induction i using Fin.induction with
  | zero => simp
  | succ j ih =>
    rw [piecewiseStageState_succ, piecewiseStageState_succ, ← map_sub]
    calc ‖(S j).toStronglyContinuousSemigroup.realOperator (P.pts j.succ - P.pts j.castSucc)
          (piecewiseStageState P S u₀ j.castSucc - piecewiseStageState P S v₀ j.castSucc)‖
        ≤ ‖(S j).toStronglyContinuousSemigroup.realOperator (P.pts j.succ - P.pts j.castSucc)‖ *
            ‖piecewiseStageState P S u₀ j.castSucc - piecewiseStageState P S v₀ j.castSucc‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖piecewiseStageState P S u₀ j.castSucc - piecewiseStageState P S v₀ j.castSucc‖ :=
          mul_le_mul_of_nonneg_right ((S j).contracting_real _) (norm_nonneg _)
      _ = ‖piecewiseStageState P S u₀ j.castSucc - piecewiseStageState P S v₀ j.castSucc‖ :=
          one_mul _
      _ ≤ ‖u₀ - v₀‖ := ih

/-- Stagewise Cauchy-problem well-posedness for a piecewise-constant waveguide on `[0, L]`: on each
subinterval `[x_{j-1}, x_j]`, `piecewiseLocalSolution P S u₀ j` is the unique mild solution of
`∂v/∂t = (i B_j) v` with interface initial data `piecewiseStageState P S u₀ j.castSucc` (and the
unique classical solution whenever that interface state lies in `(B j).domain`), matches
`piecewiseStageState P S u₀ j.succ` at `t = x_j - x_{j-1}`, and depends contractively on `u₀`. -/
theorem piecewise_pdpe_subinterval_wellPosed {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {N : ℕ} {L : ℝ}
    (P : WaveguidePartition N L) {B : Fin N → H →ₗ.[ℂ] H}
    {S : Fin N → ContractionSemigroup H}
    (hS_gen : ∀ j : Fin N,
      (S j).toStronglyContinuousSemigroup.generator = (Complex.I • B j).restrictScalars ℝ)
    (u₀ : H) (j : Fin N) :
    IsMildSolution ((Complex.I • B j).restrictScalars ℝ)
      (piecewiseStageState P S u₀ j.castSucc) (piecewiseLocalSolution P S u₀ j) ∧
    (∀ v : ℝ → H,
      IsMildSolution ((Complex.I • B j).restrictScalars ℝ)
        (piecewiseStageState P S u₀ j.castSucc) v →
      ∀ t : ℝ, 0 ≤ t → v t = piecewiseLocalSolution P S u₀ j t) ∧
    (piecewiseStageState P S u₀ j.castSucc ∈ (B j).domain →
      IsClassicalSolution ((Complex.I • B j).restrictScalars ℝ)
        (piecewiseStageState P S u₀ j.castSucc) (piecewiseLocalSolution P S u₀ j)) ∧
    piecewiseLocalSolution P S u₀ j (P.pts j.succ - P.pts j.castSucc) =
      piecewiseStageState P S u₀ j.succ ∧
    (∀ (v₀ : H) (x : ℝ), x ∈ Set.Icc (P.pts j.castSucc) (P.pts j.succ) →
      ‖piecewiseLocalSolution P S u₀ j (x - P.pts j.castSucc) -
        piecewiseLocalSolution P S v₀ j (x - P.pts j.castSucc)‖ ≤ ‖u₀ - v₀‖) := by
  obtain ⟨hmild_ex, hmild_uniq, hmild_lip⟩ := pdpe_mildSolution_wellPosed (hS_gen j)
  obtain ⟨hclass_ex, _, _⟩ := pdpe_classicalSolution_wellPosed (hS_gen j)
  refine ⟨?_, ?_, ?_, piecewiseLocalSolution_step P S u₀ j, ?_⟩
  · rw [piecewiseLocalSolution_def]
    exact hmild_ex (piecewiseStageState P S u₀ j.castSucc)
  · intro v hv t ht
    rw [piecewiseLocalSolution_apply]
    exact hmild_uniq (piecewiseStageState P S u₀ j.castSucc) v hv t ht
  · intro hdom
    rw [piecewiseLocalSolution_def]
    exact hclass_ex (piecewiseStageState P S u₀ j.castSucc) hdom
  · intro v₀ x hx
    have ht : 0 ≤ x - P.pts j.castSucc := sub_nonneg.mpr hx.1
    have hstep := hmild_lip (piecewiseStageState P S u₀ j.castSucc)
      (piecewiseStageState P S v₀ j.castSucc)
      (piecewiseLocalSolution P S u₀ j) (piecewiseLocalSolution P S v₀ j)
      (by rw [piecewiseLocalSolution_def]; exact hmild_ex _)
      (by rw [piecewiseLocalSolution_def]; exact hmild_ex _)
      (x - P.pts j.castSucc) ht
    exact hstep.trans (norm_piecewiseStageState_sub_le P S u₀ v₀ j.castSucc)

/-- End-to-end well-posedness for a piecewise-constant range-dependent absorptive waveguide on
`Ω ⊆ ℝⁿ` over `0 = x_0 ≤ ⋯ ≤ x_N = L`: if `L_op` is self-adjoint on `L²(Ω)` and each stage
potential `m j` is measurable and bounded with `δ ≤ (m j ω).im` (`δ > 0`) on `Ω`, then every stage
operator `A_j = L_op + m_j` admits a first-quadrant square root `B j` whose `Complex.I • B j`
generates a contractive `C₀`-semigroup `S j` solving the Cauchy problem stagewise with uniform
contractive stability across `[0, L]`. -/
theorem piecewise_selfAdjoint_add_mult_waveguide_wellPosed {n N : ℕ} {L : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω)
    (P : WaveguidePartition N L)
    {L_op : Lp ℂ 2 (volume.restrict Ω) →ₗ.[ℂ] Lp ℂ 2 (volume.restrict Ω)}
    (hL : IsSelfAdjoint L_op)
    {m : Fin N → EuclideanSpace ℝ (Fin n) → ℂ}
    (hm_meas : ∀ j : Fin N, AEMeasurable (m j) (volume.restrict Ω))
    {M δ : ℝ} (hδ : 0 < δ)
    (hm_bdd : ∀ (j : Fin N), ∀ ω ∈ Ω, ‖m j ω‖ ≤ M)
    (hm_im : ∀ (j : Fin N), ∀ ω ∈ Ω, δ ≤ (m j ω).im) :
    ∃ (B : Fin N → Lp ℂ 2 (volume.restrict Ω) →ₗ.[ℂ] Lp ℂ 2 (volume.restrict Ω))
      (S : Fin N → ContractionSemigroup (Lp ℂ 2 (volume.restrict Ω))),
      (∀ j : Fin N,
        IsOperatorSquareRoot (L_op + MeasureTheory.l2MultOp (volume.restrict Ω) (m j)) (B j) ∧
        (B j).spectrum ⊆ firstQuadrant ∧
        numericalRange (B j) ⊆ firstQuadrant ∧
        (S j).toStronglyContinuousSemigroup.generator = (Complex.I • B j).restrictScalars ℝ) ∧
      (∀ (u₀ : Lp ℂ 2 (volume.restrict Ω)) (j : Fin N),
        IsMildSolution ((Complex.I • B j).restrictScalars ℝ)
          (piecewiseStageState P S u₀ j.castSucc) (piecewiseLocalSolution P S u₀ j) ∧
        piecewiseLocalSolution P S u₀ j (P.pts j.succ - P.pts j.castSucc) =
          piecewiseStageState P S u₀ j.succ) ∧
      (∀ (u₀ v₀ : Lp ℂ 2 (volume.restrict Ω)) (i : Fin (N + 1)),
        ‖piecewiseStageState P S u₀ i - piecewiseStageState P S v₀ i‖ ≤ ‖u₀ - v₀‖) := by
  have hstage : ∀ j : Fin N,
      ∃ (Bj : Lp ℂ 2 (volume.restrict Ω) →ₗ.[ℂ] Lp ℂ 2 (volume.restrict Ω))
        (Sj : ContractionSemigroup (Lp ℂ 2 (volume.restrict Ω))),
        IsOperatorSquareRoot (L_op + MeasureTheory.l2MultOp (volume.restrict Ω) (m j)) Bj ∧
        Bj.spectrum ⊆ firstQuadrant ∧
        numericalRange Bj ⊆ firstQuadrant ∧
        Sj.toStronglyContinuousSemigroup.generator = (Complex.I • Bj).restrictScalars ℝ := by
    intro j
    obtain ⟨_, _, Bj, hBj_root, hBj_spec, hBj_num, Sj, _, hSj_gen, _⟩ :=
      selfAdjoint_add_mult_domain_wellPosed hΩ hL (hm_meas j) hδ (hm_bdd j) (hm_im j)
    exact ⟨Bj, Sj, hBj_root, hBj_spec, hBj_num, hSj_gen⟩
  choose B S hBS using hstage
  refine ⟨B, S, hBS, fun u₀ j ↦ ?_, fun u₀ v₀ i ↦ norm_piecewiseStageState_sub_le P S u₀ v₀ i⟩
  obtain ⟨hmild, _, _, hstep, _⟩ :=
    piecewise_pdpe_subinterval_wellPosed P (fun k ↦ (hBS k).2.2.2) u₀ j
  exact ⟨hmild, hstep⟩

end PiecewiseWaveguide

end Papers.arxiv_2504_21396
