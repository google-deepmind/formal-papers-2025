module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sheraz Ahmed Khan, Ramon Codina, Hauke
   Gravenkamp, "A variational multiscale approach to goal-oriented error estimation in finite
   element analysis of convection-diffusion-reaction equation problems", arXiv:2505.02946v1,
   https://arxiv.org/abs/2505.02946. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.BilinearQ1.Galerkin
public import PaperLib.NumericalAnalysis.FiniteElement.GoalWeightedResidual
public import Papers.arxiv_2505_02946.GoalErrorEstimation

import TauCeti.Analysis.Sobolev.W1p.Truncation

import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary

/-!
# Effectivity Index, Finite Element Bridges, and Conforming `P_1` Instantiations

Formalization of the goal-oriented effectivity index, finite element bridges, and non-degenerate
conforming finite element instantiations for `arXiv:2505.02946`:

1. **Effectivity index and finite element bridges (Section 5)**: effectivity index
   `\mathcal{I}_{\mathrm{eff}} = |Q(u) - Q(u_h)| / |\eta|`, equality under uniform `\tau`, bridge
   to dual-weighted residual (`ContinuousLinearMap.dwr_linear_error_eq_weakResidual_sub`), and 2D
   bilinear `Q_1` SUPG nonsingularity (`Matrix.q1SUPG2D`).
2. **Genuine 1D conforming `P_1` instantiation in `H^1_0((0, 1))`**: piecewise-linear hat function
   `\min(2x, 2 - 2x)` inside `TauCeti.W1p0 volume unitIntervalOpen 2`, identification with
   `Matrix.hatFun1D`, non-degenerate `IsGalerkinPrimalCDR`, and two-cell differential-operator
   witnesses `exists_nontrivial_osgsGoalError_unitP1` and
   `exists_nontrivial_brokenOSGSGoalError_unitP1` (with `IsElementwiseStrongCDROp` and
   `IsElementwiseAdjointCDROp` proved alongside) satisfying `IsWeakPrimalCDR`, `IsWeakDualCDR`,
   `IsOSGSPrimalSolution`, `IsOSGSDualSolution`, `IsBrokenOSGSPrimalSolution`, and
   `IsBrokenOSGSDualSolution`.

## Main declarations

* `Papers.arxiv_2505_02946.effectivityIndex`, `Papers.arxiv_2505_02946.cdrEffectivityIndex`,
  `Papers.arxiv_2505_02946.cdrEffectivityIndex_eta1_eq_eta2`,
  `Papers.arxiv_2505_02946.cdr_dwr_linear_error_eq_weakResidual_sub`,
  `Papers.arxiv_2505_02946.q1SUPG2D_isUnit_of_divFree`.
* `Papers.arxiv_2505_02946.E1`, `Papers.arxiv_2505_02946.pt1`,
  `Papers.arxiv_2505_02946.unitIntervalOpen`, `Papers.arxiv_2505_02946.unitTwoCellOpen`,
  `Papers.arxiv_2505_02946.unitTwoCell`,
  `Papers.arxiv_2505_02946.isMeasurablePartition_unitTwoCell`,
  `Papers.arxiv_2505_02946.unitP1TentFun`, `Papers.arxiv_2505_02946.unitP1TentW1p0`,
  `Papers.arxiv_2505_02946.unitConstField`, `Papers.arxiv_2505_02946.unitP1FESubspace`,
  `Papers.arxiv_2505_02946.exists_nontrivial_galerkinPrimalCDR_unitP1`,
  `Papers.arxiv_2505_02946.unitConstSubspaceL2`, `Papers.arxiv_2505_02946.unitP1OSGSSubspace`,
  `Papers.arxiv_2505_02946.isBrokenC2On_unitP1TentW1p0`, `Papers.arxiv_2505_02946.unit1DStrongCDRL`,
  `Papers.arxiv_2505_02946.unit1DAdjointCDRL`,
  `Papers.arxiv_2505_02946.exists_nontrivial_osgsGoalError_unitP1`,
  `Papers.arxiv_2505_02946.exists_nontrivial_brokenOSGSGoalError_unitP1`.
* `Papers.arxiv_2505_02946.not_bddAbove_printed_verfurthConvectiveQuotients`,
  `Papers.arxiv_2505_02946.eta2GlobalLp_ne_eta1GlobalLp_of_nonuniform_tau`,
  `Papers.arxiv_2505_02946.section5_1_printed_formula_nonzero_reaction_residual`.

## Source correspondence

* `main.tex`, Section 2.2 & Section 5 (Eq. (44), lines 554–584): `effectivityIndex`,
  `cdrEffectivityIndex`, `cdrEffectivityIndex_eta1_eq_eta2`,
  `exists_nontrivial_galerkinPrimalCDR_unitP1`, `exists_nontrivial_osgsGoalError_unitP1`,
  `exists_nontrivial_brokenOSGSGoalError_unitP1`.

## Formalization notes

See `README.md#formalization-notes` for three counterexamples and repaired formulations:
`not_bddAbove_printed_verfurthConvectiveQuotients` (Section 4.4, display after line 543);
`eta2GlobalLp_ne_eta1GlobalLp_of_nonuniform_tau` (Sections 4.3–4.4, lines 502–512, Eq. (42), lines
523–530); and `section5_1_printed_formula_nonzero_reaction_residual` (Section 5.1, lines 587–594).
-/

public section

noncomputable section

namespace Papers.arxiv_2505_02946

open InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped Gradient InnerProductSpace Topology

/-! ### 1. Effectivity Index and Finite Element Bridges -/

section EffectivityAndBridges

/-- Effectivity index `\mathcal{I}_{\mathrm{eff}} = |Q(u) - Q(u_h)| / |\eta|` for a goal
functional `Q`, exact solution `u`, discrete solution `u_h`, and error estimator `\eta`. -/
@[nolint defsWithUnderscore]
def effectivityIndex {V : Type*} (Q : V → ℝ) (u u_h : V) (η : ℝ) : ℝ := |Q u - Q u_h| / |η|

/-- Definitional unfolding of `effectivityIndex`. -/
theorem effectivityIndex_def {V : Type*} (Q : V → ℝ) (u u_h : V) (η : ℝ) :
    effectivityIndex Q u u_h η = |Q u - Q u_h| / |η| := by rfl

/-- Nonnegativity of `effectivityIndex`. -/
theorem effectivityIndex_nonneg {V : Type*} (Q : V → ℝ) (u u_h : V) (η : ℝ) :
    0 ≤ effectivityIndex Q u u_h η := div_nonneg (abs_nonneg _) (abs_nonneg _)

/-- When `|Q(u) - Q(u_h)| = |\eta|` and `\eta \neq 0`, the effectivity index is `1`. -/
theorem effectivityIndex_eq_one_of_abs_eq {V : Type*} (Q : V → ℝ) (u u_h : V) {η : ℝ}
    (hη : η ≠ 0) (heq : |Q u - Q u_h| = |η|) : effectivityIndex Q u u_h η = 1 := by
  rw [effectivityIndex_def, heq, div_self (abs_ne_zero.mpr hη)]

/-- CDR effectivity index `\mathcal{I}_{\mathrm{eff}} = |Q(u) - Q(u_h)| / |\eta|` for the
`L^2` goal functional `cdrQoI q`. -/
@[nolint defsWithUnderscore]
def cdrEffectivityIndex {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)}
    [mu.IsAddHaarMeasure] {Omega : Opens (EuclideanSpace ℝ ι)}
    (q : Lp ℝ 2 (mu.restrict Omega)) (u u_h : TauCeti.W1p0 mu Omega 2) (η : ℝ) : ℝ :=
  effectivityIndex (cdrQoI q) u u_h η

/-- Definitional unfolding of `cdrEffectivityIndex`. -/
theorem cdrEffectivityIndex_def {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)}
    [mu.IsAddHaarMeasure] {Omega : Opens (EuclideanSpace ℝ ι)}
    (q : Lp ℝ 2 (mu.restrict Omega)) (u u_h : TauCeti.W1p0 mu Omega 2) (η : ℝ) :
    cdrEffectivityIndex q u u_h η = |cdrQoI q u - cdrQoI q u_h| / |η| := by rfl

/-- Under a uniform stabilization parameter `\tau_K = \tau_0` across a measurable partition, the
explicit estimator `\eta_1` and implicit estimator `\eta_2` produce identical global effectivity
indices: `\mathcal{I}_{\mathrm{eff}}(\eta_1) = \mathcal{I}_{\mathrm{eff}}(\eta_2)`. -/
theorem cdrEffectivityIndex_eta1_eq_eta2 {ι : Type*} [Fintype ι]
    {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ ι)} {ιK : Type*} {mesh : Finset ιK}
    {cell : ιK → Set (EuclideanSpace ℝ ι)} (hpart : IsMeasurablePartition mu Omega mesh cell)
    (τ₀ : ℝ) (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (q r Lstar_zh : Lp ℝ 2 (mu.restrict Omega)) (u u_h : TauCeti.W1p0 mu Omega 2) :
    cdrEffectivityIndex q u u_h (eta1GlobalLp mu mesh cell (fun _ ↦ τ₀) W_h q r) =
      cdrEffectivityIndex q u u_h
        (eta2GlobalLp mu mesh cell (fun _ ↦ τ₀) W_h (q - Lstar_zh) r Lstar_zh) := by
  rw [cdrEffectivityIndex_def, cdrEffectivityIndex_def,
    eta2GlobalLp_const_eq_eta1GlobalLp hpart τ₀ W_h q r Lstar_zh]

attribute [local instance 2000] TauCeti.W1p0.instNormedAddCommGroup
  TauCeti.W1p0.instInnerProductSpace
attribute [local instance] TauCeti.PDE.instSeminormedAddCommGroupW1p TauCeti.PDE.instNormedSpaceW1p

/-- Bridge to dual-weighted residual (`ContinuousLinearMap.dwr_linear_error_eq_weakResidual_sub`):
for any weak primal solution `u`, weak dual solution `z`, Galerkin primal solution `u_h \in V_h`,
and arbitrary `z_h \in V_h`, `Q(u) - Q(u_h)` equals the weak residual of `B` evaluated at
`z - z_h`. -/
theorem cdr_dwr_linear_error_eq_weakResidual_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ ι)}
    (V_h : Submodule ℝ (TauCeti.W1p0 mu Omega 2)) (k : ℝ)
    {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (hdiv : IsWeakDivFreeOn mu Omega a)
    {f q : Lp ℝ 2 (mu.restrict Omega)} {u u_h z z_h : TauCeti.W1p0 mu Omega 2}
    (hu : IsWeakPrimalCDR k a s f u) (hz : IsWeakDualCDR k a s q z)
    (hu_h : IsGalerkinPrimalCDR V_h k a s f u_h) (hz_h : z_h ∈ V_h) :
    cdrQoI q u - cdrQoI q u_h =
      ContinuousLinearMap.weakResidual
        (cdrPrimalFormL k (a := a) s ha_meas (beta := beta) ha_bound)
        (cdrForcing f) u_h (z - z_h) := by
  have hB : ∀ v : TauCeti.W1p0 mu Omega 2,
      cdrPrimalFormL k (a := a) s ha_meas (beta := beta) ha_bound u v = cdrForcing f v :=
    fun v ↦ by rw [cdrPrimalFormL_apply]; exact (isWeakPrimalCDR_def k a s f u).mp hu v
  have hBstar : ∀ v : TauCeti.W1p0 mu Omega 2,
      cdrPrimalFormL k (a := a) s ha_meas (beta := beta) ha_bound v z = cdrQoI q v :=
    fun v ↦ by
      rw [cdrPrimalFormL_apply, ← cdrDualForm_eq_cdrPrimalForm k s ha_meas ha_bound hdiv z v]
      exact (isWeakDualCDR_def k a s q z).mp hz v
  have horth : ∀ v_h ∈ V_h,
      cdrPrimalFormL k (a := a) s ha_meas (beta := beta) ha_bound (u - u_h) v_h = 0 :=
    fun v_h hv_h ↦ by
      rw [cdrPrimalFormL_apply, cdrPrimalForm_sub_left k s ha_meas ha_bound u u_h v_h,
        (isWeakPrimalCDR_def _ _ _ _ _).mp hu v_h,
        ((isGalerkinPrimalCDR_def _ _ _ _ _ _).mp hu_h).2 v_h hv_h, sub_self]
  have hdwr := ContinuousLinearMap.dwr_linear_error_eq_weakResidual_sub
    (cdrPrimalFormL k (a := a) s ha_meas (beta := beta) ha_bound) (cdrForcing f) (cdrQoI q)
    V_h hB hBstar horth hz_h
  simpa only [map_sub] using hdwr

/-- Bridge to 2D uniform `Q_1` bilinear finite elements (`Matrix.q1SUPG2D`): for any positive
diffusion `k > 0`, mesh step `h > 0`, stabilization `\tau \ge 0`, and divergence-free velocity
field `vel`, the discrete 2D `Q_1` convection-diffusion-SUPG matrix is invertible. -/
theorem q1SUPG2D_isUnit_of_divFree (m : ℕ) (x₀ h k τ : ℝ) (hh : 0 < h) (hk : 0 < k)
    (hτ : 0 ≤ τ) (vel : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hdiv : Matrix.IsDivFreeVelocity2D m x₀ h vel) :
    IsUnit (Matrix.q1SUPG2D m x₀ h (fun _ ↦ k) (fun _ ↦ τ) vel) :=
  Matrix.isUnit_q1SUPG2D hh continuousOn_const (fun _ _ ↦ hk)
    continuousOn_const (fun _ _ ↦ hτ) hdiv

end EffectivityAndBridges

/-! ### 2. 1D Domain `(0, 1)`, Conforming `P_1` Hat Function, and Non-Degenerate FE Instances -/

section UnitIntervalFiniteElements

/-- One-dimensional Euclidean space `EuclideanSpace ℝ (Fin 1)`. -/
@[nolint defsWithUnderscore] abbrev E1 := EuclideanSpace ℝ (Fin 1)

/-- Canonical embedding `ℝ → E1` sending `t` to the constant `Fin 1` vector `(t)`. -/
@[nolint defsWithUnderscore] def pt1 (t : ℝ) : E1 := WithLp.toLp 2 (fun _ : Fin 1 ↦ t)

@[simp] theorem pt1_apply (t : ℝ) (i : Fin 1) : pt1 t i = t := by rfl

/-- Eta identity `pt1 (x 0) = x` in `E1`. -/
theorem eta_pt1 (x : E1) : pt1 (x 0) = x := by ext i; fin_cases i; rfl

/-- Coordinate projection `E1 →L[ℝ] ℝ` onto index `0`. -/
@[nolint defsWithUnderscore] def e1CoordCLM : E1 →L[ℝ] ℝ where
  toFun x := x 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := PiLp.continuous_apply 2 _ (0 : Fin 1)

@[simp] theorem e1CoordCLM_apply (x : E1) : e1CoordCLM x = x 0 := by rfl

private def e1Equiv : E1 ≃ₜ ℝ where
  toFun x := x 0
  invFun t := pt1 t
  left_inv x := eta_pt1 x
  right_inv _ := rfl
  continuous_toFun := PiLp.continuous_apply 2 _ (0 : Fin 1)
  continuous_invFun := (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp
    (continuous_pi fun _ ↦ continuous_id)

/-- Open unit interval `(0, 1) \subset \mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ 1)`. -/
@[nolint defsWithUnderscore] def unitIntervalOpen : Opens E1 where
  carrier := {x : E1 | x 0 ∈ Ioo (0 : ℝ) 1}
  is_open' := isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ (0 : Fin 1))

theorem mem_unitIntervalOpen_iff (x : E1) :
    x ∈ unitIntervalOpen ↔ 0 < x 0 ∧ x 0 < 1 := by rfl

/-- Closure of `unitIntervalOpen` is `{x : E1 | x 0 \in [0, 1]}`. -/
theorem closure_unitIntervalOpen :
    closure (unitIntervalOpen : Set E1) = {x : E1 | x 0 ∈ Icc (0 : ℝ) 1} := by
  change closure (e1Equiv ⁻¹' Ioo (0 : ℝ) 1) = e1Equiv ⁻¹' Icc (0 : ℝ) 1
  rw [← e1Equiv.preimage_closure, closure_Ioo (zero_ne_one' ℝ)]

/-- Every point on `frontier unitIntervalOpen` has coordinate `0` or `1`. -/
theorem coord_eq_zero_or_one_of_mem_frontier_unitIntervalOpen {x : E1}
    (hx : x ∈ frontier (unitIntervalOpen : Set E1)) : x 0 = 0 ∨ x 0 = 1 := by
  rw [frontier, closure_unitIntervalOpen, interior_eq_iff_isOpen.mpr unitIntervalOpen.isOpen] at hx
  rcases hx with ⟨⟨h0, h1⟩, hnot⟩
  simp only [SetLike.mem_coe, mem_unitIntervalOpen_iff, not_and_or, not_lt] at hnot
  rcases hnot with hle0 | hge1
  · exact Or.inl (le_antisymm hle0 h0)
  · exact Or.inr (le_antisymm h1 hge1)

/-- Boundedness of `unitIntervalOpen` inside `Metric.ball 0 2`. -/
theorem unitIntervalOpen_subset_ball :
    (unitIntervalOpen : Set E1) ⊆ Metric.ball (0 : E1) 2 := by
  intro x hx
  simp only [SetLike.mem_coe, mem_unitIntervalOpen_iff] at hx
  rw [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
    Real.norm_eq_abs, sq_abs, Real.sqrt_sq hx.1.le]
  linarith [hx.2]

/-- Boundedness of `unitIntervalOpen`. -/
theorem isBounded_unitIntervalOpen : Bornology.IsBounded (unitIntervalOpen : Set E1) :=
  Metric.isBounded_ball.subset unitIntervalOpen_subset_ball

/-- Finite measure instance on `unitIntervalOpen`. -/
theorem isFiniteMeasure_unitIntervalOpen :
    IsFiniteMeasure ((volume : Measure E1).restrict unitIntervalOpen) :=
  isFiniteMeasure_restrict.2 isBounded_unitIntervalOpen.measure_lt_top.ne

/-- 1D Poincaré inequality on `TauCeti.W1p0 volume unitIntervalOpen 2` with constant `P = 4`. -/
theorem poincare_unitIntervalOpen (v : TauCeti.W1p0 volume unitIntervalOpen 2) :
    ‖TauCeti.W1p.value (v : TauCeti.W1p volume unitIntervalOpen 2)‖ ≤
      4 * ‖TauCeti.W1p.gradient (v : TauCeti.W1p volume unitIntervalOpen 2)‖ := by
  have hp := TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_ball
    (Omega := unitIntervalOpen) (c := 0) (R := 2) unitIntervalOpen_subset_ball v.2
  linarith

/-- Reduction of a 1D Lebesgue integral over `{x : E1 | x 0 \in (a, b)}` (`a \le b`) to an
interval integral `\int_a^b f(t)\,dt`. -/
theorem setIntegral_Ioo_e1_eq {a b : ℝ} (hab : a ≤ b) (f : E1 → ℝ) :
    ∫ x in {x : E1 | x 0 ∈ Ioo a b}, f x ∂(volume : Measure E1) = ∫ t in a..b, f (pt1 t) := by
  let e := (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have he_mp : MeasurePreserving e (volume : Measure E1) (volume : Measure ℝ) :=
    (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))
  have hpre : e ⁻¹' Ioo a b = {x : E1 | x 0 ∈ Ioo a b} := by ext x; rfl
  have hpush := he_mp.setIntegral_preimage_emb e.measurableEmbedding (fun t : ℝ ↦ f (pt1 t))
    (Ioo a b)
  simp_rw [show ∀ x : E1, pt1 (e x) = x from fun x ↦ eta_pt1 x] at hpush
  rw [hpre] at hpush
  rw [hpush, setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hab]

/-- Reduction of a 1D set integral over `unitIntervalOpen` to `\int_0^1 f(t)\,dt`. -/
theorem setIntegral_unitIntervalOpen_eq (f : E1 → ℝ) :
    ∫ x in unitIntervalOpen, f x ∂(volume : Measure E1) = ∫ t in (0 : ℝ)..1, f (pt1 t) :=
  setIntegral_Ioo_e1_eq zero_le_one f

/-- Piecewise-linear `P_1` interior tent function on `(0, 1)` for `N = 1` (`h = 1 / 2`):
`\phi_1(x) = \min(2x, 2 - 2x)`. -/
@[nolint defsWithUnderscore] def unitP1TentFun (x : E1) : ℝ := min (2 * x 0) (2 - 2 * x 0)

/-- Definitional unfolding of `unitP1TentFun`. -/
theorem unitP1TentFun_def (x : E1) : unitP1TentFun x = min (2 * x 0) (2 - 2 * x 0) := by rfl

/-- Agreement of `unitP1TentFun` on `(0, 1)` with `Matrix.hatFun1D (m := 1) 0 (1 / 2) 0` from
`PaperLib.NumericalAnalysis.FiniteElement.BilinearQ1.Galerkin`. -/
theorem unitP1TentFun_eq_hatFun1D {x : E1} (hx : x ∈ (unitIntervalOpen : Set E1)) :
    unitP1TentFun x = Matrix.hatFun1D (m := 1) 0 (1 / 2) 0 (x 0) := by
  simp only [SetLike.mem_coe, mem_unitIntervalOpen_iff] at hx
  rw [unitP1TentFun_def, Matrix.hatFun1D_def, Matrix.gridNode1D_def]; norm_num
  by_cases hhalf : x 0 ≤ 1 / 2
  · rw [abs_of_nonpos (by linarith), min_eq_left (by linarith),
      max_eq_right (by linarith : 0 ≤ 1 - -(x 0 - 1 / 2) / (1 / 2))]; ring
  · push Not at hhalf
    rw [abs_of_pos (by linarith), min_eq_right (by linarith),
      max_eq_right (by linarith : 0 ≤ 1 - (x 0 - 1 / 2) / (1 / 2))]; ring

end UnitIntervalFiniteElements

section UnitIntervalW1pInstances

private lemma unitIntervalW1pOfBounded_memLp {f : E1 → ℝ} {g : E1 → E1}
    (hf : ContDiffOn ℝ 1 f unitIntervalOpen) (M₁ M₂ : ℝ)
    (hbound₁ : ∀ x ∈ (unitIntervalOpen : Set E1), |f x| ≤ M₁)
    (hgrad : ∀ x : E1, ∇ f x = g x) (hg_meas : Measurable g)
    (hbound₂ : ∀ x ∈ (unitIntervalOpen : Set E1), ‖g x‖ ≤ M₂) :
    MemLp f 2 ((volume : Measure E1).restrict unitIntervalOpen) ∧
      MemLp (∇ f) 2 ((volume : Measure E1).restrict unitIntervalOpen) := by
  have _ := isFiniteMeasure_unitIntervalOpen
  refine ⟨MemLp.of_bound
      (hf.continuousOn.aestronglyMeasurable unitIntervalOpen.isOpen.measurableSet) M₁ ?_, ?_⟩
  · filter_upwards [ae_restrict_mem unitIntervalOpen.isOpen.measurableSet] with x hx
    rw [Real.norm_eq_abs]; exact hbound₁ x hx
  · rw [show ∇ f = g from funext hgrad]
    refine MemLp.of_bound hg_meas.aestronglyMeasurable M₂ ?_
    filter_upwards [ae_restrict_mem unitIntervalOpen.isOpen.measurableSet] with x hx
    exact hbound₂ x hx

/-- Constructor for `TauCeti.W1p (volume : Measure E1) unitIntervalOpen 2` from a `C^1((0, 1))`
function with bounded value and bounded classical gradient. -/
@[nolint defsWithUnderscore] def unitIntervalW1pOfBounded {f : E1 → ℝ} {g : E1 → E1}
    (hf : ContDiffOn ℝ 1 f unitIntervalOpen) (M₁ M₂ : ℝ)
    (hbound₁ : ∀ x ∈ (unitIntervalOpen : Set E1), |f x| ≤ M₁)
    (hgrad : ∀ x : E1, ∇ f x = g x) (hg_meas : Measurable g)
    (hbound₂ : ∀ x ∈ (unitIntervalOpen : Set E1), ‖g x‖ ≤ M₂) :
    TauCeti.W1p (volume : Measure E1) unitIntervalOpen 2 :=
  have hm := unitIntervalW1pOfBounded_memLp hf M₁ M₂ hbound₁ hgrad hg_meas hbound₂
  (TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn hf hm.1 hm.2).choose

/-- A.e. value and gradient characterization of `unitIntervalW1pOfBounded`. -/
theorem unitIntervalW1pOfBounded_spec {f : E1 → ℝ} {g : E1 → E1}
    (hf : ContDiffOn ℝ 1 f unitIntervalOpen) (M₁ M₂ : ℝ)
    (hbound₁ : ∀ x ∈ (unitIntervalOpen : Set E1), |f x| ≤ M₁)
    (hgrad : ∀ x : E1, ∇ f x = g x) (hg_meas : Measurable g)
    (hbound₂ : ∀ x ∈ (unitIntervalOpen : Set E1), ‖g x‖ ≤ M₂) :
    TauCeti.W1p.value (unitIntervalW1pOfBounded hf M₁ M₂ hbound₁ hgrad hg_meas hbound₂) =ᵐ[
        (volume : Measure E1).restrict unitIntervalOpen] f ∧
      TauCeti.W1p.gradient (unitIntervalW1pOfBounded hf M₁ M₂ hbound₁ hgrad hg_meas hbound₂) =ᵐ[
        (volume : Measure E1).restrict unitIntervalOpen] g :=
  have hm := unitIntervalW1pOfBounded_memLp hf M₁ M₂ hbound₁ hgrad hg_meas hbound₂
  have hsp := (TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn hf hm.1 hm.2).choose_spec
  ⟨hsp.1, hsp.2.trans (ae_of_all _ hgrad)⟩

private lemma gradient_e1Linear (c d : ℝ) (x : E1) :
    ∇ (fun y : E1 ↦ c * y 0 + d) x = pt1 c := by
  have hfd : HasFDerivAt (fun y : E1 ↦ c * y 0 + d) (c • e1CoordCLM) x := by
    simpa using (e1CoordCLM.hasFDerivAt.const_mul c).add_const d
  rw [gradient, hfd.fderiv, map_smul]
  ext i; fin_cases i
  have hinner : ⟪(toDual ℝ E1).symm e1CoordCLM, pt1 1⟫_ℝ = e1CoordCLM (pt1 1) :=
    InnerProductSpace.toDual_symm_apply
  rw [EuclideanSpace.inner_eq_star_dotProduct] at hinner
  have hcoord : ((toDual ℝ E1).symm e1CoordCLM) 0 = 1 := by
    simpa [pt1_apply, e1CoordCLM_apply, dotProduct, Finset.univ_unique] using hinner
  change c * ((toDual ℝ E1).symm e1CoordCLM) 0 = (pt1 c) 0
  rw [hcoord, pt1_apply, mul_one]

/-- Affine `W^{1, 2}((0, 1))` auxiliary element `x \mapsto 2x - 1`. -/
@[nolint defsWithUnderscore]
def affineMidW1p : TauCeti.W1p (volume : Measure E1) unitIntervalOpen 2 :=
  unitIntervalW1pOfBounded
    (f := fun y : E1 ↦ 2 * y 0 - 1) (g := fun _ : E1 ↦ pt1 2)
    ((contDiff_const.mul e1CoordCLM.contDiff).sub contDiff_const).contDiffOn
    1 2
    (fun x hx ↦ by
      simp only [SetLike.mem_coe, mem_unitIntervalOpen_iff] at hx
      rw [abs_le]; constructor <;> linarith)
    (fun x ↦ by
      simpa [sub_eq_add_neg] using gradient_e1Linear 2 (-1) x)
    measurable_const
    (fun _ _ ↦ by rw [EuclideanSpace.norm_eq]; simp [pt1_apply])

private lemma value_affineMidW1p_ae :
    TauCeti.W1p.value affineMidW1p =ᵐ[(volume : Measure E1).restrict unitIntervalOpen]
      fun x : E1 ↦ 2 * x 0 - 1 :=
  (unitIntervalW1pOfBounded_spec (f := fun y : E1 ↦ 2 * y 0 - 1) (g := fun _ : E1 ↦ pt1 2)
    _ _ _ _ _ _ _).1

/-- Raw `W^{1, 2}((0, 1))` tent element `1 - (2x - 1)_+ - (1 - 2x)_+` before boundary trace
packaging. -/
@[nolint defsWithUnderscore]
def unitP1TentRaw : TauCeti.W1p (volume : Measure E1) unitIntervalOpen 2 :=
  have _ : IsFiniteMeasure ((volume : Measure E1).restrict unitIntervalOpen) :=
    isFiniteMeasure_unitIntervalOpen
  TauCeti.W1p.const 1 - TauCeti.W1p.posPart (by norm_num) affineMidW1p -
    TauCeti.W1p.posPart (by norm_num) (-affineMidW1p)

private lemma value_unitP1TentRaw_ae :
    TauCeti.W1p.value unitP1TentRaw =ᵐ[(volume : Measure E1).restrict unitIntervalOpen]
      unitP1TentFun := by
  have _ := isFiniteMeasure_unitIntervalOpen
  let w1 : TauCeti.W1p (volume : Measure E1) unitIntervalOpen 2 := TauCeti.W1p.const 1
  let w2 := TauCeti.W1p.posPart (by norm_num) affineMidW1p
  let w3 := TauCeti.W1p.posPart (by norm_num) (-affineMidW1p)
  have hval : TauCeti.W1p.value unitP1TentRaw =
      (TauCeti.W1p.value w1 - TauCeti.W1p.value w2) - TauCeti.W1p.value w3 := by
    simp only [unitP1TentRaw, w1, w2, w3, ← TauCeti.W1p.valueL_apply, map_sub]
  filter_upwards [Lp.coeFn_sub (TauCeti.W1p.value w1 - TauCeti.W1p.value w2) (TauCeti.W1p.value w3),
    Lp.coeFn_sub (TauCeti.W1p.value w1) (TauCeti.W1p.value w2),
    Lp.coeFn_const 2 ((volume : Measure E1).restrict unitIntervalOpen) (1 : ℝ),
    Lp.coeFn_posPart (TauCeti.W1p.value affineMidW1p),
    Lp.coeFn_posPart (TauCeti.W1p.value (-affineMidW1p)),
    TauCeti.W1p.value_neg_ae affineMidW1p, value_affineMidW1p_ae] with
      x hs2 hs1 hc hp1 hp2 hneg haff
  rw [hval, hs2, Pi.sub_apply, hs1, Pi.sub_apply, TauCeti.W1p.value_const, hc,
    Function.const_apply, TauCeti.W1p.value_posPart, TauCeti.W1p.value_posPart, hp1, hp2,
    hneg, Pi.neg_apply, haff, unitP1TentFun_def]
  change 1 - max (2 * x 0 - 1) 0 - max (-(2 * x 0 - 1)) 0 = min (2 * x 0) (2 - 2 * x 0)
  rcases le_total (2 * x 0) 1 with h | h
  · rw [max_eq_right (by linarith), max_eq_left (by linarith), min_eq_left (by linarith)]; ring
  · rw [max_eq_left (by linarith), max_eq_right (by linarith), min_eq_right (by linarith)]; ring

/-- The 1D conforming `P_1` hat function `\phi_1 \in H^1_0((0, 1))` (`TauCeti.W1p0`). -/
@[nolint defsWithUnderscore]
def unitP1TentW1p0 : TauCeti.W1p0 (volume : Measure E1) unitIntervalOpen 2 :=
  ⟨unitP1TentRaw, by
    refine TauCeti.W1p.mem_w1p0Submodule_of_continuousOn_closure (by norm_num)
      isBounded_unitIntervalOpen ?_ (fun x hx ↦ ?_) value_unitP1TentRaw_ae
    · exact ((continuous_const.mul e1CoordCLM.continuous).min
        (continuous_const.sub (continuous_const.mul e1CoordCLM.continuous))).continuousOn
    · rw [unitP1TentFun_def]
      rcases coord_eq_zero_or_one_of_mem_frontier_unitIntervalOpen hx with h0 | h1
      · simp [h0]
      · simp [h1]⟩

/-- A.e. value identification of `unitP1TentW1p0` with `unitP1TentFun`. -/
theorem value_unitP1TentW1p0_ae :
    TauCeti.W1p.value (unitP1TentW1p0 : TauCeti.W1p (volume : Measure E1) unitIntervalOpen 2) =ᵐ[
      (volume : Measure E1).restrict unitIntervalOpen] unitP1TentFun := value_unitP1TentRaw_ae

/-- Exact `L^2((0, 1))` squared norm `\|\phi_1\|_{L^2((0, 1))}^2 = 1 / 3` of the `N = 1`
conforming `P_1` hat function. -/
theorem norm_value_unitP1TentW1p0_sq :
    ‖TauCeti.W1p.value (unitP1TentW1p0 : TauCeti.W1p (volume : Measure E1) unitIntervalOpen 2)‖ ^
        2 = 1 / 3 := by
  have hint_eq :
      ‖TauCeti.W1p.value
          (unitP1TentW1p0 : TauCeti.W1p (volume : Measure E1) unitIntervalOpen 2)‖ ^ 2 =
        ∫ x in unitIntervalOpen, unitP1TentFun x * unitP1TentFun x ∂(volume : Measure E1) := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [value_unitP1TentW1p0_ae] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial]
  rw [hint_eq, setIntegral_unitIntervalOpen_eq]
  have ht : Continuous (fun t : ℝ ↦ unitP1TentFun (pt1 t)) :=
    (continuous_const.mul continuous_id).min (continuous_const.sub (continuous_const.mul
      continuous_id))
  have hsq : Continuous (fun t : ℝ ↦ unitP1TentFun (pt1 t) * unitP1TentFun (pt1 t)) := ht.mul ht
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hsq.intervalIntegrable 0 (1 / 2)) (hsq.intervalIntegrable (1 / 2) 1)]
  have hL : ∫ t in (0 : ℝ)..(1 / 2), unitP1TentFun (pt1 t) * unitP1TentFun (pt1 t) = 1 / 6 := by
    rw [intervalIntegral.integral_congr (g := fun t ↦ 4 * t ^ 2) fun t ht' ↦ by
        rw [uIcc_of_le (by norm_num)] at ht'
        rw [unitP1TentFun_def, pt1_apply, min_eq_left (by linarith [ht'.2])]; ring,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ ↦ (4 / 3) * s ^ 3)
        (fun t _ ↦ by convert (hasDerivAt_pow 3 t).const_mul (4 / 3 : ℝ) using 1; ring)
        (Continuous.intervalIntegrable (by fun_prop) 0 (1 / 2))]; norm_num
  have hR : ∫ t in (1 / 2 : ℝ)..1, unitP1TentFun (pt1 t) * unitP1TentFun (pt1 t) = 1 / 6 := by
    rw [intervalIntegral.integral_congr (g := fun t ↦ 4 * (1 - t) ^ 2) fun t ht' ↦ by
        rw [uIcc_of_le (by norm_num)] at ht'
        rw [unitP1TentFun_def, pt1_apply, min_eq_right (by linarith [ht'.1])]; ring,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ ↦ -(4 / 3) * (1 - s) ^ 3)
        (fun t _ ↦ by
          convert (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).pow 3).const_mul
            (-(4 / 3) : ℝ) using 1; simp only [Pi.sub_apply]; ring)
        (Continuous.intervalIntegrable (by fun_prop) (1 / 2) 1)]; norm_num
  rw [hL, hR]; norm_num

/-- Non-degeneracy of the 1D `P_1` hat function `unitP1TentW1p0 \neq 0`. -/
theorem unitP1TentW1p0_ne_zero : unitP1TentW1p0 ≠ 0 := by
  intro h0
  have hn := norm_value_unitP1TentW1p0_sq
  have hv0 : TauCeti.W1p.value
      (unitP1TentW1p0 : TauCeti.W1p (volume : Measure E1) unitIntervalOpen 2) = 0 := by
    have hzero : ((0 : TauCeti.W1p0 (volume : Measure E1) unitIntervalOpen 2) :
        TauCeti.W1p (volume : Measure E1) unitIntervalOpen 2) = 0 := rfl
    rw [h0, hzero, ← TauCeti.W1p.valueL_apply, map_zero]
  rw [hv0, norm_zero, zero_pow two_ne_zero] at hn; norm_num at hn

/-- Constant `L^2((0, 1))` unit forcing function `f \equiv 1`. -/
@[nolint defsWithUnderscore]
def unitConstOneL2 : Lp ℝ 2 ((volume : Measure E1).restrict unitIntervalOpen) :=
  have _ := isFiniteMeasure_unitIntervalOpen
  MeasureTheory.Lp.const 2 ((volume : Measure E1).restrict unitIntervalOpen) (1 : ℝ)

private lemma unitConstOneL2_ae_eq :
    (unitConstOneL2 : E1 → ℝ) =ᵐ[(volume : Measure E1).restrict unitIntervalOpen]
      fun _ ↦ (1 : ℝ) := by
  have _ := isFiniteMeasure_unitIntervalOpen
  exact Lp.coeFn_const 2 ((volume : Measure E1).restrict unitIntervalOpen) (1 : ℝ)

/-- Inner product of `unitConstOneL2` against the `P_1` hat function `\phi_1` equals `1 / 2`. -/
theorem cdrForcing_unitConstOneL2_tent :
    cdrForcing unitConstOneL2 unitP1TentW1p0 = 1 / 2 := by
  rw [cdrForcing_eq_setIntegral]
  have hint_eq : ∫ x in unitIntervalOpen,
        unitConstOneL2 x * TauCeti.W1p.value (unitP1TentW1p0 :
          TauCeti.W1p (volume : Measure E1) unitIntervalOpen 2) x ∂(volume : Measure E1) =
      ∫ x in unitIntervalOpen, unitP1TentFun x ∂(volume : Measure E1) := by
    refine integral_congr_ae ?_
    filter_upwards [unitConstOneL2_ae_eq, value_unitP1TentW1p0_ae] with x hfx htx
    rw [hfx, one_mul, htx]
  rw [hint_eq, setIntegral_unitIntervalOpen_eq]
  have ht : Continuous (fun t : ℝ ↦ unitP1TentFun (pt1 t)) :=
    (continuous_const.mul continuous_id).min (continuous_const.sub (continuous_const.mul
      continuous_id))
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (ht.intervalIntegrable 0 (1 / 2)) (ht.intervalIntegrable (1 / 2) 1)]
  have hL : ∫ t in (0 : ℝ)..(1 / 2), unitP1TentFun (pt1 t) = 1 / 4 := by
    rw [intervalIntegral.integral_congr (g := fun t ↦ 2 * t) fun t ht' ↦ by
        rw [uIcc_of_le (by norm_num)] at ht'
        rw [unitP1TentFun_def, pt1_apply, min_eq_left (by linarith [ht'.2])],
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ ↦ s ^ 2)
        (fun t _ ↦ by convert hasDerivAt_pow 2 t using 1; ring)
        (Continuous.intervalIntegrable (by fun_prop) 0 (1 / 2))]; norm_num
  have hR : ∫ t in (1 / 2 : ℝ)..1, unitP1TentFun (pt1 t) = 1 / 4 := by
    rw [intervalIntegral.integral_congr (g := fun t ↦ 2 * (1 - t)) fun t ht' ↦ by
        rw [uIcc_of_le (by norm_num)] at ht'
        rw [unitP1TentFun_def, pt1_apply, min_eq_right (by linarith [ht'.1])]; ring,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ ↦ -(1 - s) ^ 2)
        (fun t _ ↦ by
          convert (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).pow 2).neg using 1
          simp only [Pi.sub_apply]; ring)
        (Continuous.intervalIntegrable (by fun_prop) (1 / 2) 1)]; norm_num
  rw [hL, hR]; norm_num

/-- Constant vector field `a(x) = (a_0)` on `E1`. -/
@[nolint defsWithUnderscore] def unitConstField (a₀ : ℝ) : E1 → E1 := fun _ ↦ pt1 a₀

/-- Euclidean norm bound `‖unitConstField a₀ x‖ ≤ |a₀|` on `E1`. -/
theorem norm_unitConstField_le (a₀ : ℝ) (x : E1) : ‖unitConstField a₀ x‖ ≤ |a₀| := by
  rw [EuclideanSpace.norm_eq]
  simp [unitConstField, pt1_apply, Real.sqrt_sq_eq_abs]

private lemma isWeakDivFreeOn_unitConstField (a₀ : ℝ) :
    IsWeakDivFreeOn (volume : Measure E1) unitIntervalOpen (unitConstField a₀) := by
  refine isWeakDivFreeOn_of_contDiffOn contDiffOn_const fun x _ ↦ ?_
  have hf0 : fderiv ℝ (unitConstField a₀) x = 0 := fderiv_const_apply (pt1 a₀)
  simp [hf0]

/-- One-dimensional conforming `P_1` finite element subspace `V_h = \mathrm{span}\{\phi_1\} \le
H^1_0((0, 1))` (`h = 1 / 2`). -/
@[nolint defsWithUnderscore]
def unitP1FESubspace : Submodule ℝ (TauCeti.W1p0 (volume : Measure E1) unitIntervalOpen 2) :=
  Submodule.span ℝ {unitP1TentW1p0}

/-- `unitP1FESubspace` is complete (as a finite-dimensional subspace of `H^1_0((0, 1))`). -/
theorem completeSpace_unitP1FESubspace : CompleteSpace unitP1FESubspace := by
  have _ := FiniteDimensional.span_of_finite ℝ (Set.finite_singleton unitP1TentW1p0)
  exact FiniteDimensional.completeSpace ℝ (Submodule.span ℝ {unitP1TentW1p0})

/-- Non-degenerate conforming `P_1` Galerkin CDR instantiation on `(0, 1)`: for any `k > 0`,
`s \ge 0`, constant convection `a`, and constant forcing `f = 1`, `IsGalerkinPrimalCDR
unitP1FESubspace k a s f u_h` admits a unique solution `u_h` with `u_h \neq 0`. -/
theorem exists_nontrivial_galerkinPrimalCDR_unitP1 {k s a₀ : ℝ} (hk : 0 < k) (hs : 0 ≤ s) :
    ∃! u_h : TauCeti.W1p0 (volume : Measure E1) unitIntervalOpen 2,
      IsGalerkinPrimalCDR unitP1FESubspace k (unitConstField a₀) s unitConstOneL2 u_h ∧
        u_h ≠ 0 := by
  have _ : CompleteSpace unitP1FESubspace := completeSpace_unitP1FESubspace
  have ha_meas : AEStronglyMeasurable (unitConstField a₀)
      ((volume : Measure E1).restrict unitIntervalOpen) := aestronglyMeasurable_const
  have hcoer := isCoercive_cdrPrimalFormL_of_poincare (a := unitConstField a₀) hk hs ha_meas
    (fun x _ ↦ norm_unitConstField_le a₀ x) (isWeakDivFreeOn_unitConstField a₀)
    poincare_unitIntervalOpen
  obtain ⟨u_h, hu_h, hu_uniq⟩ :=
    existsUnique_isGalerkinPrimalCDR hcoer unitP1FESubspace unitConstOneL2
  have hu_ne : u_h ≠ 0 := by
    intro hzero
    have hgal := ((isGalerkinPrimalCDR_def _ _ _ _ _ _).mp hu_h).2 unitP1TentW1p0
      (Submodule.subset_span (Set.mem_singleton unitP1TentW1p0))
    have hzero_left : cdrPrimalForm k (unitConstField a₀) s 0 unitP1TentW1p0 = 0 := by
      have hmap := DFunLike.congr_fun
        ((cdrPrimalFormL k (a := unitConstField a₀) s ha_meas
          (fun x _ ↦ norm_unitConstField_le a₀ x)).map_zero) unitP1TentW1p0
      simpa only [zero_apply, cdrPrimalFormL_apply] using hmap
    rw [hzero, hzero_left, cdrForcing_unitConstOneL2_tent] at hgal; norm_num at hgal
  exact ⟨u_h, ⟨hu_h, hu_ne⟩, fun y ⟨hy, _⟩ ↦ hu_uniq y hy⟩

/-- Constant subspace `W_h = \mathrm{span}\{1\} \le L^2((0, 1))`. -/
@[nolint defsWithUnderscore]
def unitConstSubspaceL2 : Submodule ℝ (Lp ℝ 2 ((volume : Measure E1).restrict unitIntervalOpen)) :=
  Submodule.span ℝ {unitConstOneL2}

/-- `unitConstSubspaceL2` is complete. -/
theorem completeSpace_unitConstSubspaceL2 : CompleteSpace unitConstSubspaceL2 := by
  have _ := FiniteDimensional.span_of_finite ℝ (Set.finite_singleton unitConstOneL2)
  exact FiniteDimensional.completeSpace ℝ (Submodule.span ℝ {unitConstOneL2})

private lemma unitConstOneL2_mem_unitConstSubspaceL2 : unitConstOneL2 ∈ unitConstSubspaceL2 :=
  Submodule.subset_span (Set.mem_singleton unitConstOneL2)

/-- Open two-cell partition `(0, 1/2)` and `(1/2, 1)` of `(0, 1)`. -/
@[nolint defsWithUnderscore] def unitTwoCellOpen : Fin 2 → Opens E1
  | 0 => ⟨{x : E1 | x 0 ∈ Ioo (0 : ℝ) (1 / 2)},
      isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ (0 : Fin 1))⟩
  | 1 => ⟨{x : E1 | x 0 ∈ Ioo (1 / 2 : ℝ) 1},
      isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ (0 : Fin 1))⟩

/-- Two-cell partition `(0, 1/2) ∪ (1/2, 1)` of `(0, 1)` up to the midpoint null set. -/
@[nolint defsWithUnderscore] abbrev unitTwoCell (K : Fin 2) : Set E1 := (unitTwoCellOpen K : Set E1)

/-- `unitTwoCell` is an `IsMeasurablePartition` of `unitIntervalOpen`. -/
theorem isMeasurablePartition_unitTwoCell :
    IsMeasurablePartition (volume : Measure E1) unitIntervalOpen Finset.univ unitTwoCell := by
  refine ⟨fun i _ ↦ (unitTwoCellOpen i).isOpen.measurableSet, fun i _ ↦ ?_, fun i _ j _ hij ↦ ?_,
    ?_⟩
  · fin_cases i <;> intro x hx <;>
      [exact ⟨hx.1, by linarith [hx.2]⟩; exact ⟨by linarith [hx.1], hx.2⟩]
  · fin_cases i <;> fin_cases j <;> simp_all only [ne_eq, not_true_eq_false]
    · exact Disjoint.aedisjoint (Set.disjoint_left.mpr fun x h0 h1 ↦ by
        change 0 < x 0 ∧ x 0 < 1 / 2 at h0; change 1 / 2 < x 0 ∧ x 0 < 1 at h1; linarith)
    · exact Disjoint.aedisjoint (Set.disjoint_left.mpr fun x h1 h0 ↦ by
        change 1 / 2 < x 0 ∧ x 0 < 1 at h1; change 0 < x 0 ∧ x 0 < 1 / 2 at h0; linarith)
  · rw [show (⋃ K ∈ (Finset.univ : Finset (Fin 2)), unitTwoCell K) =
        unitTwoCell 0 ∪ unitTwoCell 1 by ext x; simp [Fin.exists_fin_two], MeasureTheory.ae_eq_set]
    have hnull : (volume : Measure E1) {x : E1 | x 0 = 1 / 2} = 0 := by
      let e := (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
      have he_mp : MeasurePreserving e (volume : Measure E1) (volume : Measure ℝ) :=
        (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).comp
          (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))
      rw [← show e ⁻¹' {1 / 2} = {x : E1 | x 0 = 1 / 2} from rfl,
        he_mp.measure_preimage (measurableSet_singleton _).nullMeasurableSet, Real.volume_singleton]
    refine ⟨measure_mono_null (fun x hx ↦ ?_) hnull, measure_mono_null (fun x hx ↦ ?_) hnull⟩
    · exfalso; apply hx.2; rcases hx.1 with h0 | h1
      · exact ⟨h0.1, by linarith [h0.2]⟩
      · exact ⟨by linarith [h1.1], h1.2⟩
    · have hxO := (mem_unitIntervalOpen_iff x).mp hx.1
      have hnot := hx.2; rw [mem_union, not_or] at hnot
      exact le_antisymm (by by_contra hgt; push Not at hgt; exact hnot.2 ⟨hgt, hxO.2⟩)
        (by by_contra hlt; push Not at hlt; exact hnot.1 ⟨hxO.1, hlt⟩)

private lemma unitP1_weak_solutions_exist {k s a₀ : ℝ} (hk : 0 < k) (hs : 0 ≤ s) :
    ∃ u z : TauCeti.W1p0 (volume : Measure E1) unitIntervalOpen 2,
      (u : TauCeti.W1p (volume : Measure E1) unitIntervalOpen 2) ≠ 0 ∧
      (z : TauCeti.W1p (volume : Measure E1) unitIntervalOpen 2) ≠ 0 ∧
      IsWeakPrimalCDR k (unitConstField a₀) s unitConstOneL2 u ∧
      IsWeakDualCDR k (unitConstField a₀) s unitConstOneL2 z := by
  have ha_meas : AEStronglyMeasurable (unitConstField a₀)
      ((volume : Measure E1).restrict unitIntervalOpen) := aestronglyMeasurable_const
  have hcoerP := isCoercive_cdrPrimalFormL_of_poincare (a := unitConstField a₀) hk hs ha_meas
    (fun x _ ↦ norm_unitConstField_le a₀ x) (isWeakDivFreeOn_unitConstField a₀)
    poincare_unitIntervalOpen
  have hcoerD := isCoercive_cdrDualFormL_of_poincare (a := unitConstField a₀) hk hs ha_meas
    (fun x _ ↦ norm_unitConstField_le a₀ x) (isWeakDivFreeOn_unitConstField a₀)
    poincare_unitIntervalOpen
  let u := weakPrimalCDR hcoerP unitConstOneL2
  let z := weakDualCDR hcoerD unitConstOneL2
  have hu : IsWeakPrimalCDR k (unitConstField a₀) s unitConstOneL2 u :=
    isWeakPrimalCDR_weakPrimalCDR hcoerP unitConstOneL2
  have hz : IsWeakDualCDR k (unitConstField a₀) s unitConstOneL2 z :=
    isWeakDualCDR_weakDualCDR hcoerD unitConstOneL2
  have hu_ne : (u : TauCeti.W1p (volume : Measure E1) unitIntervalOpen 2) ≠ 0 := fun hzero ↦ by
    have hu0 : u = 0 := Subtype.ext hzero
    have ht := (isWeakPrimalCDR_def _ _ _ _ _).mp hu unitP1TentW1p0
    have hzero_left : cdrPrimalForm k (unitConstField a₀) s 0 unitP1TentW1p0 = 0 := by
      have hmap := DFunLike.congr_fun
        ((cdrPrimalFormL k (a := unitConstField a₀) s ha_meas
          (fun x _ ↦ norm_unitConstField_le a₀ x)).map_zero) unitP1TentW1p0
      simpa only [zero_apply, cdrPrimalFormL_apply] using hmap
    rw [hu0, hzero_left, cdrForcing_unitConstOneL2_tent] at ht; norm_num at ht
  have hz_ne : (z : TauCeti.W1p (volume : Measure E1) unitIntervalOpen 2) ≠ 0 := fun hzero ↦ by
    have hz0 : z = 0 := Subtype.ext hzero
    have ht := (isWeakDualCDR_def _ _ _ _ _).mp hz unitP1TentW1p0
    have hzero_left : cdrDualForm k (unitConstField a₀) s 0 unitP1TentW1p0 = 0 := by
      have hmap := DFunLike.congr_fun
        ((cdrDualFormL k (a := unitConstField a₀) s ha_meas
          (fun x _ ↦ norm_unitConstField_le a₀ x)).map_zero) unitP1TentW1p0
      simpa only [zero_apply, cdrDualFormL_apply] using hmap
    rw [hz0, hzero_left, cdrQoI_def, cdrForcing_unitConstOneL2_tent] at ht; norm_num at ht
  exact ⟨u, z, hu_ne, hz_ne, hu, hz⟩

section OSGSInnerProductSection

open Laplacian

attribute [local instance 2000] TauCeti.W1p0.instNormedAddCommGroup
  TauCeti.W1p0.instInnerProductSpace
attribute [local instance] TauCeti.PDE.instSeminormedAddCommGroupW1p TauCeti.PDE.instNormedSpaceW1p

/-- Conforming `P_1` subspace `V_h = \mathrm{span}\{\phi_1\} \le H^1_0((0, 1))` equipped with
the inner-product module structure on `TauCeti.W1p0 volume unitIntervalOpen 2`. -/
@[nolint defsWithUnderscore]
def unitP1OSGSSubspace : Submodule ℝ (TauCeti.W1p0 (volume : Measure E1) unitIntervalOpen 2) :=
  Submodule.span ℝ {unitP1TentW1p0}

private def unitP1CellRep : Fin 2 → E1 → ℝ
  | 0 => fun x ↦ 2 * x 0
  | 1 => fun x ↦ 2 - 2 * x 0

private lemma contDiff_unitP1CellRep (K : Fin 2) : ContDiff ℝ 2 (unitP1CellRep K) := by
  fin_cases K
  · exact contDiff_const.mul e1CoordCLM.contDiff
  · exact contDiff_const.sub (contDiff_const.mul e1CoordCLM.contDiff)

private lemma value_unitP1TentW1p0_ae_cell (K : Fin 2) :
    TauCeti.W1p.value (unitP1TentW1p0 : TauCeti.W1p (volume : Measure E1) unitIntervalOpen 2) =ᵐ[
        (volume : Measure E1).restrict (unitTwoCellOpen K)]
      unitP1CellRep K := by
  have hsub : (unitTwoCellOpen K : Set E1) ⊆ (unitIntervalOpen : Set E1) :=
    isMeasurablePartition_unitTwoCell.subset_domain K (Finset.mem_univ K)
  filter_upwards [value_unitP1TentW1p0_ae.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl)),
    ae_restrict_mem (unitTwoCellOpen K).isOpen.measurableSet] with x hx hxK
  rw [hx, unitP1TentFun_def]
  fin_cases K
  · change 0 < x 0 ∧ x 0 < 1 / 2 at hxK
    exact min_eq_left (by linarith [hxK.2])
  · change 1 / 2 < x 0 ∧ x 0 < 1 at hxK
    exact min_eq_right (by linarith [hxK.1])

private lemma laplacian_e1Linear (c d : ℝ) (x : E1) :
    Δ (fun y : E1 ↦ c * y 0 + d) x = 0 := by
  let L : E1 →L[ℝ] ℝ := c • e1CoordCLM
  have hadd := ((L.contDiff.contDiffAt (x := x)).laplacian_add
    (contDiff_const (c := d)).contDiffAt)
  change Δ (fun y : E1 ↦ L y + d) x = Δ (fun y : E1 ↦ L y) x + Δ (fun _ : E1 ↦ d) x at hadd
  have hL : Δ (⇑L) x = 0 := by
    have hf : fderiv ℝ (⇑L) = fun _ ↦ L := funext fun y ↦ L.fderiv
    have hb : bilinearIteratedFDerivTwo ℝ (⇑L) x = 0 := by
      ext u v; simp [bilinearIteratedFDerivTwo, hf, fderiv_const_apply]
    change (TensorProduct.lift (bilinearIteratedFDerivTwo ℝ (⇑L) x))
      (canonicalCovariantTensor E1) = 0
    rw [hb]
    induction canonicalCovariantTensor E1 using TensorProduct.inductionOn with
    | tmul u v => simp
    | add a b ha hb' => simp [ha, hb']
  have hfun : (fun y : E1 ↦ c * y 0 + d) = fun y : E1 ↦ L y + d := rfl
  rw [hfun, hadd, hL, laplacian_const, Pi.zero_apply, add_zero]

private lemma laplacian_unitP1CellRep (K : Fin 2) (x : E1) : Δ (unitP1CellRep K) x = 0 := by
  rcases K with ⟨_ | k, hlt⟩
  · simpa [unitP1CellRep] using laplacian_e1Linear 2 0 x
  · have hk0 : k = 0 := by omega
    subst hk0
    rw [show (⟨1, hlt⟩ : Fin 2) = 1 from rfl,
      show unitP1CellRep 1 = fun y : E1 ↦ (-2 : ℝ) * y 0 + 2 from
        funext fun y ↦ by simp [unitP1CellRep]; ring]
    exact laplacian_e1Linear (-2) 2 x

/-- The 1D conforming `P_1` hat function `unitP1TentW1p0` is broken-`C^2` on `unitTwoCellOpen`. -/
theorem isBrokenC2On_unitP1TentW1p0 :
    IsBrokenC2On (volume : Measure E1) Finset.univ unitTwoCellOpen unitP1TentW1p0 := by
  intro K _
  refine ⟨unitP1CellRep K, (contDiff_unitP1CellRep K).contDiffOn,
    value_unitP1TentW1p0_ae_cell K, (MemLp.zero (ε := ℝ) (p := 2)
      (μ := (volume : Measure E1).restrict (unitTwoCellOpen K))).ae_eq
    (ae_of_all _ fun x ↦ (laplacian_unitP1CellRep K x).symm)⟩

/-- Every element of `unitP1OSGSSubspace` is broken-`C^2` on `unitTwoCellOpen`. -/
theorem unitP1OSGSSubspace_le_brokenC2Submodule :
    unitP1OSGSSubspace ≤ brokenC2Submodule (volume : Measure E1) unitIntervalOpen Finset.univ
      unitTwoCellOpen isMeasurablePartition_unitTwoCell.subset_domain :=
  Submodule.span_le.mpr (Set.singleton_subset_iff.mpr isBrokenC2On_unitP1TentW1p0)

private def unit1DStrongCDRLAbs (mu : Measure E1) [mu.IsAddHaarMeasure] (a₀ s : ℝ) :
    TauCeti.W1p0 mu unitIntervalOpen 2 →L[ℝ] Lp ℝ 2 (mu.restrict unitIntervalOpen) :=
  ((innerSL ℝ (pt1 a₀)).compLpL 2 (mu.restrict unitIntervalOpen)).comp
      (TauCeti.W1p.gradientL.comp (TauCeti.W1p0 mu unitIntervalOpen 2).subtypeL) +
    s • (TauCeti.W1p.valueL.comp (TauCeti.W1p0 mu unitIntervalOpen 2).subtypeL)

/-- Realized 1D strong CDR differential operator `u \mapsto a_0 u' + s u` on `H^1_0((0, 1))`,
agreeing with `-k \Delta u + a_0 u' + s u` on each linear cell of `unitP1OSGSSubspace`. -/
@[nolint defsWithUnderscore] def unit1DStrongCDRL (a₀ s : ℝ) :
    TauCeti.W1p0 (volume : Measure E1) unitIntervalOpen 2 →L[ℝ]
      Lp ℝ 2 ((volume : Measure E1).restrict unitIntervalOpen) := unit1DStrongCDRLAbs volume a₀ s

/-- Realized 1D formal adjoint CDR differential operator `v \mapsto -a_0 v' + s v` on
`H^1_0((0, 1))`. -/
@[nolint defsWithUnderscore] def unit1DAdjointCDRL (a₀ s : ℝ) :
    TauCeti.W1p0 (volume : Measure E1) unitIntervalOpen 2 →L[ℝ]
      Lp ℝ 2 ((volume : Measure E1).restrict unitIntervalOpen) := unit1DStrongCDRL (-a₀) s

private lemma unit1DAdjointCDRL_eq (a₀ s : ℝ) :
    unit1DAdjointCDRL a₀ s = unit1DStrongCDRL (-a₀) s := by rfl

private lemma unit1DStrongCDRLAbs_ae_eq {mu : Measure E1} [mu.IsAddHaarMeasure] (a₀ s : ℝ)
    (u : TauCeti.W1p0 mu unitIntervalOpen 2) :
    (unit1DStrongCDRLAbs mu a₀ s u : E1 → ℝ) =ᵐ[mu.restrict unitIntervalOpen]
      fun x ↦ ⟪pt1 a₀, TauCeti.W1p.gradient (u : TauCeti.W1p mu unitIntervalOpen 2) x⟫_ℝ +
        s * TauCeti.W1p.value (u : TauCeti.W1p mu unitIntervalOpen 2) x := by
  have heq : unit1DStrongCDRLAbs mu a₀ s u =
      ((innerSL ℝ (pt1 a₀)).compLpL 2 (mu.restrict unitIntervalOpen))
        (TauCeti.W1p.gradient (u : TauCeti.W1p mu unitIntervalOpen 2)) +
      s • TauCeti.W1p.value (u : TauCeti.W1p mu unitIntervalOpen 2) := by
    simp only [unit1DStrongCDRLAbs, add_apply, ContinuousLinearMap.comp_apply,
      FunLike.coe_smul, Pi.smul_apply, TauCeti.W1p.gradientL_apply, TauCeti.W1p.valueL_apply]
    rfl
  rw [heq]
  have h1 := Lp.coeFn_add
    (((innerSL ℝ (pt1 a₀)).compLpL 2 (mu.restrict unitIntervalOpen))
      (TauCeti.W1p.gradient (u : TauCeti.W1p mu unitIntervalOpen 2)))
    (s • TauCeti.W1p.value (u : TauCeti.W1p mu unitIntervalOpen 2))
  have h2 := ContinuousLinearMap.coeFn_compLpL (innerSL ℝ (pt1 a₀))
    (TauCeti.W1p.gradient (u : TauCeti.W1p mu unitIntervalOpen 2))
  have h3 := Lp.coeFn_smul s (TauCeti.W1p.value (u : TauCeti.W1p mu unitIntervalOpen 2))
  filter_upwards [h1, h2, h3] with x hx hx2 hx3
  rw [hx, Pi.add_apply, hx2, hx3, innerSL_apply_apply, Pi.smul_apply, smul_eq_mul]

private lemma unit1DStrongCDRL_ae_eq (a₀ s : ℝ)
    (u : TauCeti.W1p0 (volume : Measure E1) unitIntervalOpen 2) :
    (unit1DStrongCDRL a₀ s u : E1 → ℝ) =ᵐ[(volume : Measure E1).restrict unitIntervalOpen]
      fun x ↦ ⟪pt1 a₀, TauCeti.W1p.gradient (u : TauCeti.W1p (volume : Measure E1)
        unitIntervalOpen 2) x⟫_ℝ + s * TauCeti.W1p.value (u : TauCeti.W1p (volume : Measure E1)
        unitIntervalOpen 2) x := unit1DStrongCDRLAbs_ae_eq a₀ s u

private lemma eqOn_of_continuousOn_ae_eq_e1 {U : Opens E1} {w₁ w₂ : E1 → ℝ}
    (hw₁ : ContinuousOn w₁ U) (hw₂ : ContinuousOn w₂ U)
    (hae : w₁ =ᵐ[(volume : Measure E1).restrict U] w₂) :
    Set.EqOn w₁ w₂ U := by
  intro x hx
  by_contra hne
  have hev : ∀ᶠ y in nhdsWithin x U, (fun y ↦ w₁ y - w₂ y) y ≠ 0 :=
    ((hw₁.sub hw₂).continuousWithinAt hx).eventually_ne (sub_ne_zero.mpr hne)
  rw [nhdsWithin_eq_nhds.mpr (U.isOpen.mem_nhds hx)] at hev
  obtain ⟨V, hV_sub, hV_open, hxV⟩ := _root_.eventually_nhds_iff.mp hev
  have hW_pos : 0 < ((volume : Measure E1).restrict U) (V ∩ U) := by
    rw [Measure.restrict_apply (hV_open.inter U.isOpen).measurableSet,
      Set.inter_eq_self_of_subset_left inter_subset_right]
    exact (hV_open.inter U.isOpen).measure_pos volume ⟨x, hxV, hx⟩
  exact hW_pos.ne' (measure_mono_null (fun _ hy ↦ sub_ne_zero.mp (hV_sub _ hy.1)) (ae_iff.mp hae))

/-- `unit1DStrongCDRL a₀ s` realizes the element-wise strong CDR operator `-k \Delta + a \cdot
\nabla + s` on every element of `unitP1OSGSSubspace` over `unitTwoCellOpen`. -/
theorem isElementwiseStrongCDROp_unit1DStrongCDRL (k a₀ s : ℝ) :
    IsElementwiseStrongCDROp (volume : Measure E1) unitIntervalOpen Finset.univ unitTwoCellOpen k
      (unitConstField a₀) s unitP1OSGSSubspace (unit1DStrongCDRL a₀ s) := by
  intro u hu K _ w hw huw _
  rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
  have hsub : (unitTwoCellOpen K : Set E1) ⊆ (unitIntervalOpen : Set E1) :=
    isMeasurablePartition_unitTwoCell.subset_domain K (Finset.mem_univ K)
  have hc_ae : TauCeti.W1p.value ((c • unitP1TentW1p0 :
        TauCeti.W1p0 (volume : Measure E1) unitIntervalOpen 2) :
        TauCeti.W1p (volume : Measure E1) unitIntervalOpen 2) =ᵐ[
        (volume : Measure E1).restrict (unitTwoCellOpen K)]
      fun x ↦ c * unitP1CellRep K x := by
    have hsm : ((c • unitP1TentW1p0 :
          TauCeti.W1p0 (volume : Measure E1) unitIntervalOpen 2) :
          TauCeti.W1p (volume : Measure E1) unitIntervalOpen 2) =
        c • (unitP1TentW1p0 : TauCeti.W1p (volume : Measure E1) unitIntervalOpen 2) := rfl
    rw [hsm, ← TauCeti.W1p.valueL_apply, map_smul, TauCeti.W1p.valueL_apply]
    filter_upwards [(Lp.coeFn_smul c (TauCeti.W1p.value (unitP1TentW1p0 :
        TauCeti.W1p (volume : Measure E1) unitIntervalOpen 2))).filter_mono
        (ae_mono (Measure.restrict_mono hsub le_rfl)),
      value_unitP1TentW1p0_ae_cell K] with x hxs hxt
    rw [hxs, Pi.smul_apply, smul_eq_mul, hxt]
  have heq : Set.EqOn w (fun x ↦ c * unitP1CellRep K x) (unitTwoCellOpen K) :=
    eqOn_of_continuousOn_ae_eq_e1 hw.continuousOn
      (continuousOn_const.mul (contDiff_unitP1CellRep K).continuous.continuousOn)
      (huw.symm.trans hc_ae)
  have hweak_u := ((TauCeti.W1p.hasWeakFDerivOn ((c • unitP1TentW1p0 :
      TauCeti.W1p0 (volume : Measure E1) unitIntervalOpen 2) :
      TauCeti.W1p (volume : Measure E1) unitIntervalOpen 2)).mono hsub).congr_ae huw
  have hweak_w := TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn (μ := (volume : Measure E1))
    (hw.of_le one_le_two)
  have hg_ae : TauCeti.W1p.gradient ((c • unitP1TentW1p0 :
        TauCeti.W1p0 (volume : Measure E1) unitIntervalOpen 2) :
        TauCeti.W1p (volume : Measure E1) unitIntervalOpen 2) =ᵐ[
        (volume : Measure E1).restrict (unitTwoCellOpen K)]
      ∇ w := by
    filter_upwards [hweak_u.ae_eq hweak_w] with x hx
    exact ext_inner_left ℝ fun y ↦ by
      rw [real_inner_comm]
      simpa [innerSL_apply_apply] using ContinuousLinearMap.ext_iff.mp hx y
  filter_upwards [(unit1DStrongCDRL_ae_eq a₀ s (c • unitP1TentW1p0)).filter_mono
      (ae_mono (Measure.restrict_mono hsub le_rfl)),
    huw, hg_ae, ae_restrict_mem (unitTwoCellOpen K).isOpen.measurableSet] with x hx hvx hgx hxK
  have hev : w =ᶠ[nhds x] fun y ↦ c * unitP1CellRep K y :=
    Filter.eventually_of_mem ((unitTwoCellOpen K).isOpen.mem_nhds hxK) heq
  have hlap0 : Δ w x = 0 := by
    rw [(laplacian_congr_nhds hev).eq_of_nhds,
      show (fun y ↦ c * unitP1CellRep K y) = c • unitP1CellRep K from rfl,
      laplacian_smul c (contDiff_unitP1CellRep K).contDiffAt, smul_eq_mul,
      laplacian_unitP1CellRep K x, mul_zero]
  rw [hx, hvx, hgx, cdrStrongOp_def, hlap0, mul_zero, zero_add, unitConstField]

/-- `unit1DAdjointCDRL a₀ s` realizes the element-wise formal adjoint CDR operator
`\mathcal{L}^*|_K` on every element of `unitP1OSGSSubspace` over `unitTwoCellOpen`. -/
theorem isElementwiseAdjointCDROp_unit1DAdjointCDRL (k a₀ s : ℝ) :
    IsElementwiseAdjointCDROp (volume : Measure E1) unitIntervalOpen Finset.univ unitTwoCellOpen k
      (unitConstField a₀) s unitP1OSGSSubspace (unit1DAdjointCDRL a₀ s) := by
  intro u hu K hK w hw huw hΔw
  refine (isElementwiseStrongCDROp_unit1DStrongCDRL k (-a₀) s u hu K hK w hw huw hΔw).trans ?_
  filter_upwards with x
  have hneg : pt1 (-a₀) = -pt1 a₀ := by ext i; rfl
  rw [cdrAdjointOp_eq_cdrStrongOp_neg, cdrStrongOp_def, cdrStrongOp_def, Pi.neg_apply,
    unitConstField, unitConstField, hneg]

private lemma inner_unitTwoCell_eq_interval
    (f g : Lp ℝ 2 ((volume : Measure E1).restrict unitIntervalOpen)) (F₀ F₁ : ℝ → ℝ)
    (hf₀ : (fun x ↦ f x * g x) =ᵐ[(volume : Measure E1).restrict (unitTwoCell 0)]
      fun x ↦ F₀ (x 0))
    (hf₁ : (fun x ↦ f x * g x) =ᵐ[(volume : Measure E1).restrict (unitTwoCell 1)]
      fun x ↦ F₁ (x 0)) :
    ⟪f, g⟫_ℝ = (∫ t in (0 : ℝ)..(1 / 2), F₀ t) + (∫ t in (1 / 2 : ℝ)..1, F₁ t) := by
  rw [← brokenInner_eq_inner_L2 isMeasurablePartition_unitTwoCell f g, brokenInner_def,
    Fin.sum_univ_two, elemInner_def, elemInner_def, integral_congr_ae hf₀, integral_congr_ae hf₁]
  simp only [unitTwoCell, unitTwoCellOpen, Opens.coe_mk]
  rw [setIntegral_Ioo_e1_eq (by norm_num), setIntegral_Ioo_e1_eq (by norm_num)]
  simp only [pt1_apply]

private lemma norm_unitConstOneL2_sq : ‖unitConstOneL2‖ ^ 2 = 1 := by
  rw [← real_inner_self_eq_norm_sq, inner_unitTwoCell_eq_interval unitConstOneL2 unitConstOneL2
    (fun _ ↦ 1) (fun _ ↦ 1)]
  · norm_num
  · filter_upwards [unitConstOneL2_ae_eq.filter_mono (ae_mono (Measure.restrict_mono
      (isMeasurablePartition_unitTwoCell.subset_domain 0 (Finset.mem_univ 0)) le_rfl))]
      with x hx; rw [hx, mul_one]
  · filter_upwards [unitConstOneL2_ae_eq.filter_mono (ae_mono (Measure.restrict_mono
      (isMeasurablePartition_unitTwoCell.subset_domain 1 (Finset.mem_univ 1)) le_rfl))]
      with x hx; rw [hx, mul_one]

private lemma inner_osgsOrthProj_unitConstSubspaceL2
    (g h : Lp ℝ 2 ((volume : Measure E1).restrict unitIntervalOpen)) :
    have _ : CompleteSpace unitConstSubspaceL2 := completeSpace_unitConstSubspaceL2
    ⟪osgsOrthProj unitConstSubspaceL2 g, h⟫_ℝ =
      ⟪g, h⟫_ℝ - ⟪unitConstOneL2, g⟫_ℝ * ⟪unitConstOneL2, h⟫_ℝ := by
  intro _
  rcases Submodule.mem_span_singleton.mp (osgsProj_mem unitConstSubspaceL2 g) with ⟨c, hc⟩
  have hinner_c : ⟪unitConstOneL2, osgsProj unitConstSubspaceL2 g⟫_ℝ = c := by
    rw [← hc, inner_smul_right, real_inner_self_eq_norm_sq, norm_unitConstOneL2_sq, mul_one]
  have horth : ⟪unitConstOneL2, osgsOrthProj unitConstSubspaceL2 g⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact inner_osgsOrthProj_eq_zero_of_mem unitConstSubspaceL2 g
      unitConstOneL2_mem_unitConstSubspaceL2
  have hc_eq : c = ⟪unitConstOneL2, g⟫_ℝ := by
    have hsplit : osgsProj unitConstSubspaceL2 g + osgsOrthProj unitConstSubspaceL2 g = g := by
      rw [osgsOrthProj_apply]; abel
    have hgi := congrArg (⟪unitConstOneL2, ·⟫_ℝ) hsplit
    rw [inner_add_right, hinner_c, horth, add_zero] at hgi; exact hgi
  rw [osgsOrthProj_apply, inner_sub_left, ← hc, hc_eq, inner_smul_left,
    starRingEnd_apply, star_trivial, real_inner_comm h unitConstOneL2]

private lemma gradient_unitP1TentW1p0_ae_cell (K : Fin 2) :
    TauCeti.W1p.gradient
        (unitP1TentW1p0 : TauCeti.W1p (volume : Measure E1) unitIntervalOpen 2) =ᵐ[
        (volume : Measure E1).restrict (unitTwoCellOpen K)]
      fun _ ↦ pt1 (if K = 0 then 2 else -2) := by
  have hsub := isMeasurablePartition_unitTwoCell.subset_domain K (Finset.mem_univ K)
  have hweak_u := ((TauCeti.W1p.hasWeakFDerivOn (unitP1TentW1p0 :
      TauCeti.W1p (volume : Measure E1) unitIntervalOpen 2)).mono hsub).congr_ae
      (value_unitP1TentW1p0_ae_cell K)
  have hweak_w := TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn (μ := (volume : Measure E1))
    (Ω := unitTwoCellOpen K) ((contDiff_unitP1CellRep K).contDiffOn.of_le one_le_two)
  filter_upwards [hweak_u.ae_eq hweak_w] with x hx
  have hgx : TauCeti.W1p.gradient
      (unitP1TentW1p0 : TauCeti.W1p (volume : Measure E1) unitIntervalOpen 2) x =
      ∇ (unitP1CellRep K) x := ext_inner_left ℝ fun y ↦ by
    rw [real_inner_comm]
    simpa [innerSL_apply_apply] using ContinuousLinearMap.ext_iff.mp hx y
  rw [hgx]
  rcases K with ⟨_ | k, hlt⟩
  · simpa [unitP1CellRep] using gradient_e1Linear 2 0 x
  · have hk0 : k = 0 := by omega
    subst hk0
    rw [show (⟨1, hlt⟩ : Fin 2) = 1 from rfl, show unitP1CellRep 1 = fun y : E1 ↦ (-2 : ℝ) * y 0 + 2
      from funext fun y ↦ by simp [unitP1CellRep]; ring]
    exact gradient_e1Linear (-2) 2 x

private lemma norm_gradient_unitP1TentW1p0_sq :
    ‖TauCeti.W1p.gradient (unitP1TentW1p0 : TauCeti.W1p (volume : Measure E1) unitIntervalOpen 2)‖ ^
      2 = 4 := by
  let g := TauCeti.W1p.gradient
    (unitP1TentW1p0 : TauCeti.W1p (volume : Measure E1) unitIntervalOpen 2)
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have hint : IntegrableOn (fun x ↦ ⟪g x, g x⟫_ℝ) unitIntervalOpen volume := L2.integrable_inner g g
  have hsum := brokenInner_eq_setIntegral isMeasurablePartition_unitTwoCell
    (f := fun x ↦ ⟪g x, g x⟫_ℝ) (g := fun _ ↦ (1 : ℝ)) (by simpa only [mul_one] using hint)
  simp only [mul_one, brokenInner_def, Fin.sum_univ_two, elemInner_def] at hsum
  rw [← hsum]
  have hK : ∀ K : Fin 2, ∫ x in unitTwoCell K, ⟪g x, g x⟫_ℝ ∂volume = 2 := fun K ↦ by
    have hae : (fun x ↦ ⟪g x, g x⟫_ℝ) =ᵐ[(volume : Measure E1).restrict (unitTwoCell K)]
        fun _ ↦ (4 : ℝ) := by
      filter_upwards [gradient_unitP1TentW1p0_ae_cell K] with x hx
      rw [hx, real_inner_self_eq_norm_sq, EuclideanSpace.norm_eq,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      rcases K with ⟨_ | k, hlt⟩ <;> simp [pt1] <;> norm_num
    rw [integral_congr_ae hae]
    rcases K with ⟨_ | k, hlt⟩
    · rw [show (⟨0, hlt⟩ : Fin 2) = 0 from rfl, unitTwoCell, unitTwoCellOpen, Opens.coe_mk,
        setIntegral_Ioo_e1_eq (by norm_num)]; norm_num
    · have hk0 : k = 0 := by omega
      subst hk0
      rw [show (⟨1, hlt⟩ : Fin 2) = 1 from rfl, unitTwoCell, unitTwoCellOpen, Opens.coe_mk,
        setIntegral_Ioo_e1_eq (by norm_num)]; norm_num
  rw [hK 0, hK 1]; norm_num

private lemma cdrPrimalForm_tent_self (k a₀ s : ℝ) :
    cdrPrimalForm k (unitConstField a₀) s unitP1TentW1p0 unitP1TentW1p0 = 4 * k + s / 3 := by
  have ha_meas : AEStronglyMeasurable (unitConstField a₀)
      ((volume : Measure E1).restrict unitIntervalOpen) := aestronglyMeasurable_const
  rw [cdrPrimalForm_self_eq_of_isWeakDivFreeOn k s ha_meas
      (fun x _ ↦ norm_unitConstField_le a₀ x) (isWeakDivFreeOn_unitConstField a₀) unitP1TentW1p0,
    norm_gradient_unitP1TentW1p0_sq, norm_value_unitP1TentW1p0_sq]
  ring

private lemma unit1DStrongCDRL_tent_ae_cell0 (a₀ s : ℝ) :
    (unit1DStrongCDRL a₀ s unitP1TentW1p0 : E1 → ℝ) =ᵐ[
        (volume : Measure E1).restrict (unitTwoCell 0)] fun x ↦ 2 * a₀ + 2 * s * x 0 := by
  have hsub := isMeasurablePartition_unitTwoCell.subset_domain 0 (Finset.mem_univ 0)
  filter_upwards [(unit1DStrongCDRL_ae_eq a₀ s unitP1TentW1p0).filter_mono
      (ae_mono (Measure.restrict_mono hsub le_rfl)),
    gradient_unitP1TentW1p0_ae_cell 0, value_unitP1TentW1p0_ae_cell 0] with x hx hg hv
  rw [hx, hg, hv]
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, unitP1CellRep, pt1]; ring

private lemma unit1DStrongCDRL_tent_ae_cell1 (a₀ s : ℝ) :
    (unit1DStrongCDRL a₀ s unitP1TentW1p0 : E1 → ℝ) =ᵐ[
        (volume : Measure E1).restrict (unitTwoCell 1)] fun x ↦ -2 * a₀ + s * (2 - 2 * x 0) := by
  have hsub := isMeasurablePartition_unitTwoCell.subset_domain 1 (Finset.mem_univ 1)
  filter_upwards [(unit1DStrongCDRL_ae_eq a₀ s unitP1TentW1p0).filter_mono
      (ae_mono (Measure.restrict_mono hsub le_rfl)),
    gradient_unitP1TentW1p0_ae_cell 1, value_unitP1TentW1p0_ae_cell 1] with x hx hg hv
  rw [hx, hg, hv]; simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, unitP1CellRep, pt1]

private lemma inner_unitConstOneL2_unit1DStrongCDRL_tent (a₀ s : ℝ) :
    ⟪unitConstOneL2, unit1DStrongCDRL a₀ s unitP1TentW1p0⟫_ℝ = s / 2 := by
  refine (inner_unitTwoCell_eq_interval unitConstOneL2 (unit1DStrongCDRL a₀ s unitP1TentW1p0)
    (fun t ↦ 2 * a₀ + 2 * s * t) (fun t ↦ -2 * a₀ + s * (2 - 2 * t)) ?_ ?_).trans ?_
  · filter_upwards [unitConstOneL2_ae_eq.filter_mono (ae_mono (Measure.restrict_mono
      (isMeasurablePartition_unitTwoCell.subset_domain 0 (Finset.mem_univ 0)) le_rfl)),
      unit1DStrongCDRL_tent_ae_cell0 a₀ s] with x hx hL; rw [hx, one_mul, hL]
  · filter_upwards [unitConstOneL2_ae_eq.filter_mono (ae_mono (Measure.restrict_mono
      (isMeasurablePartition_unitTwoCell.subset_domain 1 (Finset.mem_univ 1)) le_rfl)),
      unit1DStrongCDRL_tent_ae_cell1 a₀ s] with x hx hL; rw [hx, one_mul, hL]
  · have hd0 : ∀ t ∈ uIcc (0 : ℝ) (1 / 2), HasDerivAt (fun r : ℝ ↦ 2 * a₀ * r + s * r ^ 2)
        (2 * a₀ + 2 * s * t) t := fun t _ ↦ by
      convert ((hasDerivAt_id' t).const_mul (2 * a₀)).add
        ((hasDerivAt_pow 2 t).const_mul s) using 1; ring
    have hd1 : ∀ t ∈ uIcc (1 / 2 : ℝ) 1,
        HasDerivAt (fun r : ℝ ↦ (-2 * a₀ + 2 * s) * r - s * r ^ 2)
          (-2 * a₀ + s * (2 - 2 * t)) t := fun t _ ↦ by
      convert ((hasDerivAt_id' t).const_mul (-2 * a₀ + 2 * s)).sub
        ((hasDerivAt_pow 2 t).const_mul s) using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd0 (Continuous.intervalIntegrable
        (by fun_prop) 0 (1 / 2)),
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd1 (Continuous.intervalIntegrable
        (by fun_prop) (1 / 2) 1)]; ring

private lemma inner_unitTwoCell_tent_pair
    (f g : Lp ℝ 2 ((volume : Measure E1).restrict unitIntervalOpen)) (a₀ s : ℝ)
    (hf₀ : (f : E1 → ℝ) =ᵐ[(volume : Measure E1).restrict (unitTwoCell 0)]
      fun x ↦ 2 * a₀ + 2 * s * x 0)
    (hf₁ : (f : E1 → ℝ) =ᵐ[(volume : Measure E1).restrict (unitTwoCell 1)]
      fun x ↦ -2 * a₀ + s * (2 - 2 * x 0))
    (hg₀ : (g : E1 → ℝ) =ᵐ[(volume : Measure E1).restrict (unitTwoCell 0)]
      fun x ↦ 2 * (-a₀) + 2 * s * x 0)
    (hg₁ : (g : E1 → ℝ) =ᵐ[(volume : Measure E1).restrict (unitTwoCell 1)]
      fun x ↦ -2 * (-a₀) + s * (2 - 2 * x 0)) : ⟪f, g⟫_ℝ = -4 * a₀ ^ 2 + s ^ 2 / 3 := by
  refine (inner_unitTwoCell_eq_interval f g (fun t ↦ 4 * s ^ 2 * t ^ 2 - 4 * a₀ ^ 2)
    (fun t ↦ 4 * s ^ 2 * (1 - t) ^ 2 - 4 * a₀ ^ 2) ?_ ?_).trans ?_
  · filter_upwards [hf₀, hg₀] with x hx1 hx2; rw [hx1, hx2]; ring
  · filter_upwards [hf₁, hg₁] with x hx1 hx2; rw [hx1, hx2]; ring
  · have hd0 : ∀ t ∈ uIcc (0 : ℝ) (1 / 2),
        HasDerivAt (fun r : ℝ ↦ (4 / 3) * s ^ 2 * r ^ 3 - 4 * a₀ ^ 2 * r)
          (4 * s ^ 2 * t ^ 2 - 4 * a₀ ^ 2) t := fun t _ ↦ by
      convert ((hasDerivAt_pow 3 t).const_mul ((4 / 3) * s ^ 2)).sub
        ((hasDerivAt_id' t).const_mul (4 * a₀ ^ 2)) using 1; ring
    have hd1 : ∀ t ∈ uIcc (1 / 2 : ℝ) 1,
        HasDerivAt (fun r : ℝ ↦ -(4 / 3) * s ^ 2 * (1 - r) ^ 3 - 4 * a₀ ^ 2 * r)
          (4 * s ^ 2 * (1 - t) ^ 2 - 4 * a₀ ^ 2) t := fun t _ ↦ by
      convert ((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).pow 3).const_mul
        (-(4 / 3) * s ^ 2)).sub ((hasDerivAt_id' t).const_mul (4 * a₀ ^ 2)) using 1
      simp only [Pi.sub_apply]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd0 (Continuous.intervalIntegrable
        (by fun_prop) 0 (1 / 2)),
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd1 (Continuous.intervalIntegrable
        (by fun_prop) (1 / 2) 1)]; ring

private lemma inner_unit1DStrongCDRL_tent_adjoint (a₀ s : ℝ) :
    ⟪unit1DStrongCDRL a₀ s unitP1TentW1p0, unit1DAdjointCDRL a₀ s unitP1TentW1p0⟫_ℝ =
      -4 * a₀ ^ 2 + s ^ 2 / 3 := by
  rw [unit1DAdjointCDRL_eq]
  exact inner_unitTwoCell_tent_pair (unit1DStrongCDRL a₀ s unitP1TentW1p0)
    (unit1DStrongCDRL (-a₀) s unitP1TentW1p0) a₀ s (unit1DStrongCDRL_tent_ae_cell0 a₀ s)
    (unit1DStrongCDRL_tent_ae_cell1 a₀ s) (unit1DStrongCDRL_tent_ae_cell0 (-a₀) s)
    (unit1DStrongCDRL_tent_ae_cell1 (-a₀) s)

private lemma osgsStabPairing_unitTwoCell_of_pair (τ₀ : ℝ)
    (f g : Lp ℝ 2 ((volume : Measure E1).restrict unitIntervalOpen)) :
    have _ : CompleteSpace unitConstSubspaceL2 := completeSpace_unitConstSubspaceL2
    osgsStabPairing (volume : Measure E1) Finset.univ unitTwoCell (fun _ ↦ τ₀)
        unitConstSubspaceL2 f g =
      τ₀ * (⟪f, g⟫_ℝ - ⟪unitConstOneL2, f⟫_ℝ * ⟪unitConstOneL2, g⟫_ℝ) := by
  intro _
  rw [osgsStabPairing_const_eq_inner_L2 isMeasurablePartition_unitTwoCell,
    inner_osgsOrthProj_unitConstSubspaceL2]

private lemma osgsStabPairing_unitTwoCell_tent (a₀ s τ₀ : ℝ) :
    have _ : CompleteSpace unitConstSubspaceL2 := completeSpace_unitConstSubspaceL2
    osgsStabPairing (volume : Measure E1) Finset.univ unitTwoCell (fun _ ↦ τ₀)
        unitConstSubspaceL2 (unit1DStrongCDRL a₀ s unitP1TentW1p0)
        (unit1DAdjointCDRL a₀ s unitP1TentW1p0) =
      τ₀ * (-4 * a₀ ^ 2 + s ^ 2 / 12) := by
  intro _
  have hf := inner_unitConstOneL2_unit1DStrongCDRL_tent a₀ s
  have hg : ⟪unitConstOneL2, unit1DAdjointCDRL a₀ s unitP1TentW1p0⟫_ℝ = s / 2 := by
    rw [unit1DAdjointCDRL_eq]; exact inner_unitConstOneL2_unit1DStrongCDRL_tent (-a₀) s
  have hfg := inner_unit1DStrongCDRL_tent_adjoint a₀ s
  have h1 := osgsStabPairing_unitTwoCell_of_pair τ₀
    (unit1DStrongCDRL a₀ s unitP1TentW1p0) (unit1DAdjointCDRL a₀ s unitP1TentW1p0)
  have h2 := congrArg (τ₀ * ·) (congrArg₂ (· - ·) hfg (congrArg₂ (· * ·) hf hg))
  exact h1.trans (h2.trans (by ring))

private lemma unitP1_osgs_denom_pos {k s a₀ : ℝ} (hk : 0 < k) (hs : 0 ≤ s) :
    let τ₀ : ℝ := osgsTauLinear k |a₀| (1 / 2) s
    0 < 4 * k + s / 3 + τ₀ * (4 * a₀ ^ 2 - s ^ 2 / 12) := by
  intro τ₀
  have hτ_pos : 0 < τ₀ := osgsTauLinear_pos hk (abs_nonneg a₀) (by norm_num) hs
  have hτs_le : τ₀ * s ≤ 1 := by
    rcases eq_or_lt_of_le hs with rfl | hs_pos
    · simp
    · have hle := osgsTau_le_inv_reaction (by norm_num : (0 : ℝ) ≤ 4) (by norm_num : (0 : ℝ) ≤ 2)
        zero_lt_one hk.le (abs_nonneg a₀) (by norm_num : (0 : ℝ) < 1 / 2) hs_pos
      rw [← osgsTauLinear_def, one_mul] at hle
      exact (mul_le_mul_of_nonneg_right hle hs).trans_eq (inv_mul_cancel₀ hs_pos.ne')
  have hquad : τ₀ * s ^ 2 ≤ s := calc
    τ₀ * s ^ 2 = (τ₀ * s) * s := by ring
    _ ≤ 1 * s := mul_le_mul_of_nonneg_right hτs_le hs
    _ = s := one_mul s
  rw [show 4 * k + s / 3 + τ₀ * (4 * a₀ ^ 2 - s ^ 2 / 12) =
    4 * k + (s / 3 - (τ₀ * s ^ 2) / 12) + 4 * (τ₀ * a₀ ^ 2) by ring]
  linarith [mul_nonneg hτ_pos.le (sq_nonneg a₀)]

private lemma cdrPrimalForm_smul_both {ι : Type*} [Fintype ι] [DecidableEq ι]
    {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure] {Omega : Opens (EuclideanSpace ℝ ι)}
    (k : ℝ) {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bd : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (c₁ c₂ : ℝ) (u v : TauCeti.W1p0 mu Omega 2) :
    cdrPrimalForm k a s (c₁ • u) (c₂ • v) = c₁ * c₂ * cdrPrimalForm k a s u v := by
  let B := cdrPrimalFormL k s ha_meas ha_bd
  have h1 : B (c₁ • u) (c₂ • v) = c₂ * B (c₁ • u) v := by simp [smul_eq_mul]
  have h2 : B (c₁ • u) v = c₁ * B u v := by simp [smul_eq_mul]
  rw [← cdrPrimalFormL_apply k s ha_meas ha_bd]
  change B (c₁ • u) (c₂ • v) = _
  rw [h1, h2, cdrPrimalFormL_apply]; ring

private lemma osgsStabPairing_const_smul_both {ι ιK : Type*}
    {mu : Measure (EuclideanSpace ℝ ι)} {Omega : Opens (EuclideanSpace ℝ ι)}
    {mesh : Finset ιK} {cell : ιK → Set (EuclideanSpace ℝ ι)}
    (hpart : IsMeasurablePartition mu Omega mesh cell) (τ₀ : ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (a' b' : ℝ) (r w : Lp ℝ 2 (mu.restrict Omega)) :
    osgsStabPairing mu mesh cell (fun _ ↦ τ₀) W_h (a' • r) (b' • w) =
      a' * b' * osgsStabPairing mu mesh cell (fun _ ↦ τ₀) W_h r w := by
  simp only [osgsStabPairing_const_eq_inner_L2 hpart, map_smul, inner_smul_left, inner_smul_right,
    starRingEnd_apply, star_trivial]; ring

private lemma unit1D_primal_osgs_of_params {ι : Type*} [Fintype ι] [DecidableEq ι]
    {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure] {Omega : Opens (EuclideanSpace ℝ ι)}
    {V_h : Submodule ℝ (TauCeti.W1p0 mu Omega 2)}
    {tent : TauCeti.W1p0 mu Omega 2} (htent_mem : tent ∈ V_h)
    (hspan : ∀ v ∈ V_h, ∃ c : ℝ, c • tent = v)
    {k : ℝ} {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {a₀ s τ₀ α : ℝ}
    {ιK : Type*} {mesh : Finset ιK} {cell : ιK → Set (EuclideanSpace ℝ ι)}
    (hpart : IsMeasurablePartition mu Omega mesh cell)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (f1 : Lp ℝ 2 (mu.restrict Omega))
    (L₁ L₂ : TauCeti.W1p0 mu Omega 2 →L[ℝ] Lp ℝ 2 (mu.restrict Omega))
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bd : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (hB : cdrPrimalForm k a s tent tent = 4 * k + s / 3) (hF : cdrForcing f1 tent = 1 / 2)
    (hstab_z : ∀ w : Lp ℝ 2 (mu.restrict Omega),
      osgsStabPairing mu mesh cell (fun _ ↦ τ₀) W_h f1 w = 0)
    (hstab_12 : osgsStabPairing mu mesh cell (fun _ ↦ τ₀) W_h (L₁ tent) (L₂ tent) =
      τ₀ * (-4 * a₀ ^ 2 + s ^ 2 / 12))
    (hcalc : ∀ c : ℝ, α * (c * (4 * k + s / 3)) -
      α * c * (τ₀ * (-4 * a₀ ^ 2 + s ^ 2 / 12)) = c * (1 / 2)) :
    IsOSGSPrimalSolution V_h k a s f1 mesh cell (fun _ ↦ τ₀) W_h L₁ L₂ (α • tent) := by
  refine (isOSGSPrimalSolution_def _ _ _ _ _ _ _ _ _ _ _ _).mpr ⟨V_h.smul_mem α htent_mem, ?_⟩
  intro v_h hv_h; rcases hspan v_h hv_h with ⟨c, rfl⟩
  have hB' : cdrPrimalForm k a s (α • tent) (c • tent) = α * (c * (4 * k + s / 3)) := by
    rw [cdrPrimalForm_smul_both k s ha_meas ha_bd α c tent tent, hB]; ring
  have hS : osgsStabPairing mu mesh cell (fun _ ↦ τ₀) W_h (f1 - L₁ (α • tent))
      (L₂ (c • tent)) = -(α * c * (τ₀ * (-4 * a₀ ^ 2 + s ^ 2 / 12))) := by
    rw [osgsStabPairing_sub_left hpart, hstab_z, zero_sub, map_smul, map_smul,
      osgsStabPairing_const_smul_both hpart, hstab_12]
  have hL' : cdrForcing f1 (c • tent) = c * (1 / 2) := by rw [map_smul, smul_eq_mul, hF]
  rw [hB', hS, hL', ← hcalc c]; ring

private noncomputable def unit1D_osgs_from_data {ι : Type*} [Fintype ι] [DecidableEq ι]
    {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure] {Omega : Opens (EuclideanSpace ℝ ι)}
    {V_h : Submodule ℝ (TauCeti.W1p0 mu Omega 2)}
    {tent : TauCeti.W1p0 mu Omega 2} (htent_ne : tent ≠ 0) (htent_mem : tent ∈ V_h)
    (hspan : ∀ v ∈ V_h, ∃ c : ℝ, c • tent = v)
    {k : ℝ} {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {a₀ s τ₀ : ℝ}
    {ιK : Type*} {mesh : Finset ιK} (cell : ιK → Set (EuclideanSpace ℝ ι))
    (hpart : IsMeasurablePartition mu Omega mesh cell)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (f1 : Lp ℝ 2 (mu.restrict Omega))
    (L_h L_h_star : TauCeti.W1p0 mu Omega 2 →L[ℝ] Lp ℝ 2 (mu.restrict Omega))
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bd : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (hBp : cdrPrimalForm k a s tent tent = 4 * k + s / 3)
    (hBd : cdrPrimalForm k (-a) s tent tent = 4 * k + s / 3) (hF : cdrForcing f1 tent = 1 / 2)
    (hstab_z : ∀ w : Lp ℝ 2 (mu.restrict Omega),
      osgsStabPairing mu mesh cell (fun _ ↦ τ₀) W_h f1 w = 0)
    (hstab_t : osgsStabPairing mu mesh cell (fun _ ↦ τ₀) W_h (L_h tent) (L_h_star tent) =
      τ₀ * (-4 * a₀ ^ 2 + s ^ 2 / 12))
    (hτ₀ : 0 < τ₀) (hdenom : 0 < 4 * k + s / 3 + τ₀ * (4 * a₀ ^ 2 - s ^ 2 / 12)) :
    {u_h : TauCeti.W1p0 mu Omega 2 // u_h ≠ 0 ∧
      IsOSGSPrimalSolution V_h k a s f1 mesh cell (fun _ ↦ τ₀) W_h L_h L_h_star u_h ∧
      IsOSGSDualSolution V_h k a s f1 mesh cell (fun _ ↦ τ₀) W_h L_h_star L_h u_h ∧
      (4 * a₀ ^ 2 ≠ s ^ 2 / 12 →
        osgsStabPairing mu mesh cell (fun _ ↦ τ₀) W_h (f1 - L_h u_h) (L_h_star u_h) ≠ 0)} :=
  let denom : ℝ := 4 * k + s / 3 + τ₀ * (4 * a₀ ^ 2 - s ^ 2 / 12)
  let α : ℝ := (1 / 2) / denom
  let u_h : TauCeti.W1p0 mu Omega 2 := α • tent
  have hα : α ≠ 0 := div_ne_zero (by norm_num) hdenom.ne'
  have hmul : α * denom = 1 / 2 := div_mul_cancel₀ (1 / 2) hdenom.ne'
  have hcalc : ∀ c : ℝ, α * (c * (4 * k + s / 3)) -
      α * c * (τ₀ * (-4 * a₀ ^ 2 + s ^ 2 / 12)) = c * (1 / 2) := fun c ↦ by
    rw [← hmul]; dsimp [denom]; ring
  have hprimal := unit1D_primal_osgs_of_params htent_mem hspan hpart W_h f1 L_h L_h_star
    ha_meas ha_bd hBp hF hstab_z hstab_t hcalc
  have hdual_p := unit1D_primal_osgs_of_params htent_mem hspan hpart W_h f1 L_h_star L_h
    ha_meas.neg (fun x hx ↦ by simpa [Pi.neg_apply, norm_neg] using ha_bd x hx) hBd hF hstab_z
    (by rw [osgsStabPairing_const_symm hpart]; exact hstab_t) hcalc
  have hdual : IsOSGSDualSolution V_h k a s f1 mesh cell (fun _ ↦ τ₀) W_h L_h_star L_h u_h := by
    simpa only [isOSGSDualSolution_def, isOSGSPrimalSolution_def, cdrDualForm_def, cdrQoI_def]
      using hdual_p
  have hstab_ne : 4 * a₀ ^ 2 ≠ s ^ 2 / 12 →
      osgsStabPairing mu mesh cell (fun _ ↦ τ₀) W_h (f1 - L_h u_h) (L_h_star u_h) ≠ 0 :=
    fun hne ↦ by
      rw [osgsStabPairing_sub_left hpart, hstab_z, zero_sub]; dsimp [u_h]
      rw [map_smul, map_smul, osgsStabPairing_const_smul_both hpart, hstab_t]
      exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hα hα)
        (mul_ne_zero hτ₀.ne' fun h0 ↦ hne (by linarith)))
  ⟨u_h, smul_ne_zero hα htent_ne, hprimal, hdual, hstab_ne⟩

/-- Measurability of the constant velocity field `unitConstField a₀` on `(0, 1)`. -/
theorem aestronglyMeasurable_unitConstField (a₀ : ℝ) :
    AEStronglyMeasurable (unitConstField a₀) ((volume : Measure E1).restrict unitIntervalOpen) :=
  aestronglyMeasurable_const

private noncomputable def unitP1OSGSSol {k s a₀ : ℝ} (hk : 0 < k) (hs : 0 ≤ s) :
    let _ : CompleteSpace unitConstSubspaceL2 := completeSpace_unitConstSubspaceL2
    let τ₀ : ℝ := osgsTauLinear k |a₀| (1 / 2) s
    {u_h : TauCeti.W1p0 (volume : Measure E1) unitIntervalOpen 2 // u_h ≠ 0 ∧
      IsOSGSPrimalSolution unitP1OSGSSubspace k (unitConstField a₀) s unitConstOneL2
        Finset.univ unitTwoCell (fun _ ↦ τ₀) unitConstSubspaceL2
        (unit1DStrongCDRL a₀ s) (unit1DAdjointCDRL a₀ s) u_h ∧
      IsOSGSDualSolution unitP1OSGSSubspace k (unitConstField a₀) s unitConstOneL2
        Finset.univ unitTwoCell (fun _ ↦ τ₀) unitConstSubspaceL2
        (unit1DAdjointCDRL a₀ s) (unit1DStrongCDRL a₀ s) u_h ∧
      (4 * a₀ ^ 2 ≠ s ^ 2 / 12 →
        osgsStabPairing (volume : Measure E1) Finset.univ unitTwoCell (fun _ ↦ τ₀)
          unitConstSubspaceL2 (unitConstOneL2 - unit1DStrongCDRL a₀ s u_h)
          (unit1DAdjointCDRL a₀ s u_h) ≠ 0)} :=
  let _ : CompleteSpace unitConstSubspaceL2 := completeSpace_unitConstSubspaceL2
  let τ₀ : ℝ := osgsTauLinear k |a₀| (1 / 2) s
  unit1D_osgs_from_data (V_h := unitP1OSGSSubspace) unitP1TentW1p0_ne_zero
    (Submodule.subset_span (Set.mem_singleton unitP1TentW1p0))
    (fun _ hv ↦ Submodule.mem_span_singleton.mp hv)
    (k := k) (a := unitConstField a₀) (a₀ := a₀) (s := s) (τ₀ := τ₀) unitTwoCell
    isMeasurablePartition_unitTwoCell unitConstSubspaceL2 unitConstOneL2
    (unit1DStrongCDRL a₀ s) (unit1DAdjointCDRL a₀ s) (aestronglyMeasurable_unitConstField a₀)
    (fun x _ ↦ norm_unitConstField_le a₀ x) (cdrPrimalForm_tent_self k a₀ s) (by
      have hneg : (-unitConstField a₀ : E1 → E1) = unitConstField (-a₀) := by
        ext x i; simp [unitConstField, pt1]
      rw [hneg]; exact cdrPrimalForm_tent_self k (-a₀) s)
    cdrForcing_unitConstOneL2_tent (fun w ↦ by
      rw [osgsStabPairing_const_eq_inner_L2 isMeasurablePartition_unitTwoCell,
        osgsOrthProj_of_mem unitConstSubspaceL2 unitConstOneL2_mem_unitConstSubspaceL2,
        inner_zero_left, mul_zero])
    (osgsStabPairing_unitTwoCell_tent a₀ s τ₀)
    (osgsTauLinear_pos hk (abs_nonneg a₀) (by norm_num) hs) (unitP1_osgs_denom_pos hk hs)

/-- Differential-operator non-vacuity witness on `(0, 1)` over the two-cell partition
`(0, 1/2) ∪ (1/2, 1)`: with conforming `P_1` space `unitP1OSGSSubspace`, constant `L^2` space
`unitConstSubspaceL2`, uniform Eq. (13) stabilization parameter `\tau_0 = (16k + 4|a_0| + s)^{-1}`,
and realized 1D strong/adjoint CDR differential operators `unit1DStrongCDRL a₀ s` and
`unit1DAdjointCDRL a₀ s` (which satisfy `isElementwiseStrongCDROp_unit1DStrongCDRL` and
`isElementwiseAdjointCDROp_unit1DAdjointCDRL`), there exist nontrivial weak solutions `u, z ≠ 0`
and nontrivial discrete solutions `u_h, z_h ∈ unitP1OSGSSubspace \setminus \{0\}` satisfying
`IsWeakPrimalCDR`, `IsWeakDualCDR`, `IsOSGSPrimalSolution`, and `IsOSGSDualSolution`, with
strictly nonzero stabilization pairing whenever `4 a_0^2 \neq s^2 / 12`. -/
theorem exists_nontrivial_osgsGoalError_unitP1 {k s a₀ : ℝ} (hk : 0 < k) (hs : 0 ≤ s) :
    have _ : CompleteSpace unitConstSubspaceL2 := completeSpace_unitConstSubspaceL2
    let τ₀ : ℝ := osgsTauLinear k |a₀| (1 / 2) s
    let L_h := unit1DStrongCDRL a₀ s
    let L_h_star := unit1DAdjointCDRL a₀ s
    ∃ u z u_h z_h : TauCeti.W1p0 (volume : Measure E1) unitIntervalOpen 2,
      u ≠ 0 ∧ z ≠ 0 ∧ u_h ≠ 0 ∧ z_h ≠ 0 ∧
      IsWeakPrimalCDR k (unitConstField a₀) s unitConstOneL2 u ∧
      IsWeakDualCDR k (unitConstField a₀) s unitConstOneL2 z ∧
      IsOSGSPrimalSolution unitP1OSGSSubspace k (unitConstField a₀) s unitConstOneL2
        Finset.univ unitTwoCell (fun _ ↦ τ₀) unitConstSubspaceL2 L_h L_h_star u_h ∧
      IsOSGSDualSolution unitP1OSGSSubspace k (unitConstField a₀) s unitConstOneL2
        Finset.univ unitTwoCell (fun _ ↦ τ₀) unitConstSubspaceL2 L_h_star L_h z_h ∧
      (4 * a₀ ^ 2 ≠ s ^ 2 / 12 →
        osgsStabPairing (volume : Measure E1) Finset.univ unitTwoCell (fun _ ↦ τ₀)
          unitConstSubspaceL2 (unitConstOneL2 - L_h u_h) (L_h_star z_h) ≠ 0) := by
  intro _ τ₀ L_h L_h_star
  have hweak := unitP1_weak_solutions_exist (a₀ := a₀) hk hs
  let u := hweak.choose
  let z := hweak.choose_spec.choose
  have hz_spec := hweak.choose_spec.choose_spec
  let sol := unitP1OSGSSol (a₀ := a₀) hk hs
  exact ⟨u, z, sol.1, sol.1, fun h ↦ hz_spec.1 (congrArg Subtype.val h),
    fun h ↦ hz_spec.2.1 (congrArg Subtype.val h), sol.2.1, sol.2.1, hz_spec.2.2.1, hz_spec.2.2.2,
    sol.2.2.1, sol.2.2.2.1, sol.2.2.2.2⟩

/-- Broken-`C^2` differential-operator non-vacuity witness on `(0, 1)` over the two-cell
partition `(0, 1/2) ∪ (1/2, 1)`: there exist nontrivial discrete solutions
`u_h, z_h ∈ unitP1OSGSSubspace \setminus \{0\}` simultaneously satisfying
`IsBrokenOSGSPrimalSolution` and `IsBrokenOSGSDualSolution`. -/
theorem exists_nontrivial_brokenOSGSGoalError_unitP1 {k s a₀ : ℝ} (hk : 0 < k) (hs : 0 ≤ s) :
    have _ : CompleteSpace unitConstSubspaceL2 := completeSpace_unitConstSubspaceL2
    let τ₀ : ℝ := osgsTauLinear k |a₀| (1 / 2) s
    ∃ u_h z_h : TauCeti.W1p0 (volume : Measure E1) unitIntervalOpen 2,
      u_h ≠ 0 ∧ z_h ≠ 0 ∧
      IsBrokenOSGSPrimalSolution isMeasurablePartition_unitTwoCell unitP1OSGSSubspace
        unitP1OSGSSubspace_le_brokenC2Submodule k (a := unitConstField a₀) s
        (aestronglyMeasurable_unitConstField a₀) (fun x _ ↦ norm_unitConstField_le a₀ x)
        unitConstOneL2 (fun _ ↦ τ₀) unitConstSubspaceL2 u_h ∧
      IsBrokenOSGSDualSolution isMeasurablePartition_unitTwoCell unitP1OSGSSubspace
        unitP1OSGSSubspace_le_brokenC2Submodule k (a := unitConstField a₀) s
        (aestronglyMeasurable_unitConstField a₀) (fun x _ ↦ norm_unitConstField_le a₀ x)
        unitConstOneL2 (fun _ ↦ τ₀) unitConstSubspaceL2 z_h := by
  intro _ τ₀
  let sol := unitP1OSGSSol (a₀ := a₀) hk hs
  have hL := isElementwiseStrongCDROp_unit1DStrongCDRL k a₀ s
  have hLstar := isElementwiseAdjointCDROp_unit1DAdjointCDRL k a₀ s
  have hb_primal := (isOSGSPrimalSolution_iff_broken isMeasurablePartition_unitTwoCell
    unitP1OSGSSubspace unitP1OSGSSubspace_le_brokenC2Submodule k (a := unitConstField a₀) s
    (aestronglyMeasurable_unitConstField a₀) (fun x _ ↦ norm_unitConstField_le a₀ x)
    unitConstOneL2 (fun _ ↦ τ₀) unitConstSubspaceL2 hL hLstar sol.1).mp sol.2.2.1
  have hb_dual := (isOSGSDualSolution_iff_broken isMeasurablePartition_unitTwoCell
    unitP1OSGSSubspace unitP1OSGSSubspace_le_brokenC2Submodule k (a := unitConstField a₀) s
    (aestronglyMeasurable_unitConstField a₀) (fun x _ ↦ norm_unitConstField_le a₀ x)
    unitConstOneL2 (fun _ ↦ τ₀) unitConstSubspaceL2 hLstar hL sol.1).mp sol.2.2.2.1
  exact ⟨sol.1, sol.1, sol.2.1, sol.2.1, hb_primal, hb_dual⟩
end OSGSInnerProductSection

end UnitIntervalW1pInstances

/-! ### 3. Counterexamples for Source Discrepancies -/

section ErrataCounterexamples

/-- **Counterexample to the printed `\|v\|_{B_2}` denominator in Section 4.4 (`arXiv:2505.02946v1`,
display after line 543)**: when the convective quotient `\langle a \cdot \nabla v, w \rangle /
\|v\|_{B_2}` uses `\|v\|_{B_2}` instead of `\|w\|_{B_2}` in the denominator, the set of quotients
over `w \in H^1_0(\Omega)` is unbounded above whenever `\|v\|_{B_2} > 0` and
`\int_\Omega (a \cdot \nabla v) w_0 d\mu \neq 0` for some `w_0 \in H^1_0(\Omega)`. -/
theorem not_bddAbove_printed_verfurthConvectiveQuotients {ι : Type*} [Fintype ι]
    {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ ι)} {k s : ℝ}
    {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {v w₀ : TauCeti.W1p0 mu Omega 2}
    (hv_pos : 0 < verfurthB2Norm mu Omega k s v)
    (hw₀ : ∫ x in Omega, ⟪a x, TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2) x⟫_ℝ *
      TauCeti.W1p.value (w₀ : TauCeti.W1p mu Omega 2) x ∂mu ≠ 0) :
    ¬ BddAbove {r : ℝ | ∃ w : TauCeti.W1p0 mu Omega 2,
      r = (∫ x in Omega, ⟪a x, TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2) x⟫_ℝ *
        TauCeti.W1p.value (w : TauCeti.W1p mu Omega 2) x ∂mu) /
        verfurthB2Norm mu Omega k s v} := by
  rintro ⟨M, hM⟩
  set D := ∫ x in Omega, ⟪a x, TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2) x⟫_ℝ *
    TauCeti.W1p.value (w₀ : TauCeti.W1p mu Omega 2) x ∂mu
  let c : ℝ := (|M| + 1) * verfurthB2Norm mu Omega k s v / D
  have hc_val : TauCeti.W1p.value ((c • w₀ : TauCeti.W1p0 mu Omega 2) : TauCeti.W1p mu Omega 2) =
      c • TauCeti.W1p.value (w₀ : TauCeti.W1p mu Omega 2) := by
    rw [show ((c • w₀ : TauCeti.W1p0 mu Omega 2) : TauCeti.W1p mu Omega 2) =
        c • (w₀ : TauCeti.W1p mu Omega 2) from rfl,
      ← TauCeti.W1p.valueL_apply, map_smul, TauCeti.W1p.valueL_apply]
  have hcongr : ∫ x in Omega, ⟪a x, TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2) x⟫_ℝ *
        TauCeti.W1p.value ((c • w₀ : TauCeti.W1p0 mu Omega 2) : TauCeti.W1p mu Omega 2) x ∂mu =
      c * D := by
    rw [hc_val, ← integral_const_mul]; refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul c (TauCeti.W1p.value (w₀ : TauCeti.W1p mu Omega 2))] with x hx
    rw [hx, Pi.smul_apply, smul_eq_mul]; ring
  have hint_c : (∫ x in Omega, ⟪a x, TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2) x⟫_ℝ *
        TauCeti.W1p.value ((c • w₀ : TauCeti.W1p0 mu Omega 2) : TauCeti.W1p mu Omega 2) x ∂mu) /
      verfurthB2Norm mu Omega k s v = |M| + 1 := by
    rw [hcongr]; dsimp [c]; field_simp [hv_pos.ne', hw₀]
  have hle := hM ⟨c • w₀, hint_c.symm⟩
  linarith [le_abs_self M]

/-- **Counterexample to global `\eta_2 = \eta_1` under element-dependent `\tau_K` (Section 4.3,
`main.tex` lines 502–512 and Eq. (42), `arXiv:2505.02946v1`)**: on `(0, 1)` partitioned into
`(0, 1/2)` and `(1/2, 1)` with constant subspace `W_h = \mathrm{span}\{1\}`, `q = 1`,
`L^* z_h = 0`, and `r(x) = 2x - 1`, `\eta_2 - \eta_1 = (\tau_1 - \tau_0) / 4 \neq 0` whenever
`\tau_0 \neq \tau_1`. -/
theorem eta2GlobalLp_ne_eta1GlobalLp_of_nonuniform_tau {τ₀ τ₁ : ℝ} (hτ : τ₀ ≠ τ₁) :
    have _ : CompleteSpace unitConstSubspaceL2 := completeSpace_unitConstSubspaceL2
    let r : Lp ℝ 2 ((volume : Measure E1).restrict unitIntervalOpen) :=
      TauCeti.W1p.value affineMidW1p
    let τ : Fin 2 → ℝ := ![τ₀, τ₁]
    eta2GlobalLp (volume : Measure E1) Finset.univ unitTwoCell τ unitConstSubspaceL2
        (unitConstOneL2 - 0) r 0 ≠
      eta1GlobalLp (volume : Measure E1) Finset.univ unitTwoCell τ unitConstSubspaceL2
        unitConstOneL2 r := by
  intro _ r τ
  have _ := isFiniteMeasure_unitIntervalOpen
  have hq_orth := osgsOrthProj_of_mem unitConstSubspaceL2 unitConstOneL2_mem_unitConstSubspaceL2
  have hint2 : ∀ a b : ℝ, ∫ t in a..b, (2 * t - 1) = (b ^ 2 - b) - (a ^ 2 - a) := fun a b ↦
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ ↦ s ^ 2 - s)
      (fun t _ ↦ by convert (hasDerivAt_pow 2 t).sub (hasDerivAt_id' t) using 1; ring)
      (Continuous.intervalIntegrable (by fun_prop) a b)
  have hcell_ae : ∀ K : Fin 2, (fun x ↦ unitConstOneL2 x * r x) =ᵐ[
      (volume : Measure E1).restrict (unitTwoCell K)] fun x ↦ 2 * x 0 - 1 := fun K ↦ by
    have hsub := isMeasurablePartition_unitTwoCell.subset_domain K (Finset.mem_univ K)
    filter_upwards [unitConstOneL2_ae_eq.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl)),
      value_affineMidW1p_ae.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))] with x h1 hr
    rw [h1, one_mul, hr]
  have hr_inner_one : ⟪unitConstOneL2, r⟫_ℝ = 0 := by
    rw [inner_unitTwoCell_eq_interval unitConstOneL2 r (fun t ↦ 2 * t - 1) (fun t ↦ 2 * t - 1)
      (hcell_ae 0) (hcell_ae 1), hint2, hint2]; norm_num
  have hr_orth : osgsOrthProj unitConstSubspaceL2 r = r := by
    refine osgsOrthProj_of_mem_orthogonal unitConstSubspaceL2 ?_
    rw [Submodule.mem_orthogonal]; intro w hw
    rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩
    rw [inner_smul_left, starRingEnd_apply, star_trivial, hr_inner_one, mul_zero]
  have h0_elem : ∀ (K : Fin 2) (g : Lp ℝ 2 ((volume : Measure E1).restrict unitIntervalOpen)),
      elemInner (volume : Measure E1) (unitTwoCell K)
        (0 : Lp ℝ 2 ((volume : Measure E1).restrict unitIntervalOpen)) g = 0 := fun K g ↦ by
    rw [elemInner_def]; refine integral_eq_zero_of_ae ?_
    have hz := Lp.coeFn_zero ℝ 2 ((volume : Measure E1).restrict unitIntervalOpen)
    filter_upwards [hz.filter_mono (ae_mono (Measure.restrict_mono
      (isMeasurablePartition_unitTwoCell.subset_domain K (Finset.mem_univ K)) le_rfl))] with x hx
    rw [hx, Pi.zero_apply, zero_mul]
  have heta2 : eta2GlobalLp (volume : Measure E1) Finset.univ unitTwoCell τ unitConstSubspaceL2
      (unitConstOneL2 - 0) r 0 = 0 := by
    rw [eta2GlobalLp_def, sub_zero]
    exact Finset.sum_eq_zero fun K _ ↦ by
      rw [eta2ElemLp_def, hq_orth, h0_elem K r, h0_elem K _, mul_zero, add_zero]
  have helem : ∀ K : Fin 2, elemInner (volume : Measure E1) (unitTwoCell K) unitConstOneL2 r =
      ∫ t in (if K = 0 then (0 : ℝ) else 1 / 2)..(if K = 0 then (1 / 2 : ℝ) else 1),
        (2 * t - 1) := fun K ↦ by
    rw [elemInner_def, integral_congr_ae (hcell_ae K)]; fin_cases K
    · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, unitTwoCell, unitTwoCellOpen, Opens.coe_mk]
      exact setIntegral_Ioo_e1_eq (by norm_num) (fun x : E1 ↦ 2 * x 0 - 1)
    · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, unitTwoCell, unitTwoCellOpen,
        Opens.coe_mk]
      exact setIntegral_Ioo_e1_eq (by norm_num) (fun x : E1 ↦ 2 * x 0 - 1)
  have heta1 : eta1GlobalLp (volume : Measure E1) Finset.univ unitTwoCell τ
      unitConstSubspaceL2 unitConstOneL2 r = (τ₁ - τ₀) / 4 := by
    rw [eta1GlobalLp_eq_sum, Fin.sum_univ_two, eta1ElemLp_def, eta1ElemLp_def, hr_orth,
      helem 0, helem 1]; simp [hint2, τ]; ring
  rw [heta2, heta1]; intro heq; apply hτ; linarith

/-- **Counterexample to the printed analytical solution formula in Section 5.1
(`arXiv:2505.02946v1`, lines 587–594)**: for `k = 1`, `a = 1000`, `s = 0.1`, and `f = 0`, the
printed profile `u(x) = (1 - e^{-1000(1 - x)}) / (1 - e^{-1000})` satisfies
`-u''(x) + 1000 u'(x) = 0`, so its strong CDR residual `-u''(x) + 1000 u'(x) + 0.1 u(x)` equals
`0.1 u(x) \neq 0` for every `x < 1` (in particular, on `(0, 1)`). -/
theorem section5_1_printed_formula_nonzero_reaction_residual {x : ℝ} (hx1 : x < 1) :
    let u : ℝ → ℝ := fun t ↦ (1 - Real.exp (-1000 * (1 - t))) / (1 - Real.exp (-1000))
    let u' : ℝ → ℝ := fun t ↦ (-1000 * Real.exp (-1000 * (1 - t))) / (1 - Real.exp (-1000))
    let u'' : ℝ → ℝ := fun t ↦ (-(1000 ^ 2) * Real.exp (-1000 * (1 - t))) / (1 - Real.exp (-1000))
    HasDerivAt u (u' x) x ∧ HasDerivAt u' (u'' x) x ∧
      -u'' x + 1000 * u' x + (1 / 10 : ℝ) * u x ≠ 0 := by
  intro u u' u''
  have hexp_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Real.exp (-1000 * (1 - s)))
      (1000 * Real.exp (-1000 * (1 - t))) t := fun t ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ -1000 * (1 - s)) 1000 t := by
      convert ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).const_mul (-1000 : ℝ)
        using 1; ring
    simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_exp (-1000 * (1 - t))).comp t hlin
  refine ⟨?_, ?_, ?_⟩
  · convert (((hasDerivAt_const x (1 : ℝ)).sub (hexp_deriv x)).div_const (1 - Real.exp (-1000)))
      using 1; dsimp [u']; ring
  · convert (((hexp_deriv x).const_mul (-1000 : ℝ)).div_const (1 - Real.exp (-1000))) using 1
    dsimp [u'']; ring
  · rw [show -u'' x + 1000 * u' x = 0 from by dsimp [u', u'']; ring, zero_add]
    have hnum_pos : 0 < 1 - Real.exp (-1000 * (1 - x)) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
    have hden_pos : 0 < 1 - Real.exp (-1000) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
    linarith [div_pos hnum_pos hden_pos]

end ErrataCounterexamples
end Papers.arxiv_2505_02946
end
end
