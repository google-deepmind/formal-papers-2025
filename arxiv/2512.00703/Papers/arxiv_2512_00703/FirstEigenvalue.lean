module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinyue Cheng, Yalu Feng, "Concentration and
   relevant properties of Finsler metric measure manifolds", arXiv:2512.00703,
   https://arxiv.org/abs/2512.00703v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Finsler.ManifoldMetric
public import PaperLib.Geometry.Finsler.SmoothMeasure
public import Papers.arxiv_2512_00703.IrreversibleMetric
public import Papers.arxiv_2512_00703.ObservableDiameter

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Geometry.Manifold.ContMDiff.ChartCutoff
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Poincare
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence

/-!
# First Closed Eigenvalue and Exponential Concentration on Finsler Manifolds

This module formalizes the first half of Section 6 (variational first closed eigenvalue,
Theorem 6.1, and Corollary 6.2) of X. Cheng and Y. Feng, *Concentration and relevant properties
of Finsler metric measure manifolds* (`arXiv:2512.00703v1`), under standard Lean axioms.

## Main declarations and source correspondence

- Metric-measure bridge: `isIrreversibleMetricMeasureSpace_finslerDist`,
  `forwardBall_finslerDist`, `backwardBall_finslerDist`, `forwardThickening_finslerDist`,
  `backwardThickening_finslerDist`.
- Variational eigenvalue `\lambda_1(M)` (`arXiv:2512.00703v1`, §6, L696–699): `finslerVariance`,
  `finslerDirichletEnergy`, `firstClosedEigenvalue`,
  `firstClosedEigenvalue_mul_finslerVariance_le`, `firstClosedEigenvalue_reverseFinsler`,
  `firstClosedEigenvalue_pos`.
- Exponential concentration (`arXiv:2512.00703v1`, §6, Theorem 6.1,
  eq. `\label{lambda-con}`, L703–746): `measureReal_le_of_finslerDist_ge`,
  `one_sub_measureReal_backwardThickening_finslerDist_le_exp`,
  `one_sub_measureReal_forwardThickening_finslerDist_le_exp`,
  `concentrationFunction_finslerDist_le_exp_firstClosedEigenvalue`,
  `hasExponentialConcentrationWith_finslerDist_of_closed`,
  `hasExponentialConcentration_finslerDist_of_closed`.
- Observable diameter bound (`arXiv:2512.00703v1`, §6, Corollary 6.2, L749–754):
  `observableDiam_finslerDist_le_of_closed`.

## Formalization Notes (`arXiv:2512.00703v1`)

Corollary 6.2 (`arXiv:2512.00703v1`, §6, lines 749–754) divides by `√(λ₁(M))` without stating
the dimension restriction `1 ≤ n`. When `n = 0`, every connected `0`-dimensional smooth manifold
is a singleton, so `λ₁(M) = 0` (leaving `1 / √(λ₁(M))` undefined in standard real division).
Accordingly, `hasExponentialConcentration_finslerDist_of_closed` holds for all `n : ℕ` (including
`n = 0`), while `firstClosedEigenvalue_pos`,
`hasExponentialConcentrationWith_finslerDist_of_closed`,
and `observableDiam_finslerDist_le_of_closed` explicitly require `(hn : 1 ≤ n)`. See
`Papers.arxiv_2512_00703.cor_6_2_zero_dim_degeneracy` (`Counterexamples.lean`) and
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2512_00703

open Bundle Filter FinslerGeometry Function MeasureTheory Metric Set Topology
open scoped ContDiff Convolution ENNReal Manifold NNReal Topology

/-! ### 1. Smooth Finsler Probability Manifolds as Irreversible Metric Measure Spaces -/

section MetricMeasureBridge
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- Forward open balls for `finslerDist` coincide with `finslerForwardBall`. -/
theorem forwardBall_finslerDist (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) :
    forwardBall (finslerDist n F) = finslerForwardBall n F := by
  ext x z; rw [forwardBall_def, finslerForwardBall_def]

/-- Backward open balls for `finslerDist` coincide with `finslerBackwardBall`. -/
theorem backwardBall_finslerDist (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) :
    backwardBall (finslerDist n F) = finslerBackwardBall n F := by
  ext x z; rw [backwardBall_def, finslerBackwardBall_def]

/-- Forward open thickenings for `finslerDist` coincide with `finslerForwardThickening`. -/
theorem forwardThickening_finslerDist (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) :
    forwardThickening (finslerDist n F) = finslerForwardThickening n F := by
  ext A r x; rw [forwardThickening_def, finslerForwardThickening_def]

/-- Backward open thickenings for `finslerDist` coincide with `finslerBackwardThickening`. -/
theorem backwardThickening_finslerDist (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) :
    backwardThickening (finslerDist n F) = finslerBackwardThickening n F := by
  ext A r x; rw [backwardThickening_def, finslerBackwardThickening_def]

/-- `finslerDist n F` is an `IsIrreversibleMetric` on a preconnected Hausdorff smooth manifold. -/
theorem isIrreversibleMetric_finslerDist [T2Space M] [PreconnectedSpace M] [IsManifold (𝓡 n) ∞ M]
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F) :
    IsIrreversibleMetric (finslerDist n F) := by
  rw [isIrreversibleMetric_iff]
  exact ⟨finslerDist_nonneg F, fun _ _ ↦ finslerDist_eq_zero_iff hF,
    fun x₁ x₂ x₃ ↦ finslerDist_triangle hF x₁ x₂ x₃⟩

/-- Every preconnected Hausdorff smooth Finsler manifold equipped with a Borel probability measure
is an `IsIrreversibleMetricMeasureSpace`. -/
theorem isIrreversibleMetricMeasureSpace_finslerDist [T2Space M] [PreconnectedSpace M]
    [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M]
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F)
    (𝔪 : Measure M) [IsProbabilityMeasure 𝔪] :
    IsIrreversibleMetricMeasureSpace (finslerDist n F) 𝔪 :=
  ⟨isIrreversibleMetric_finslerDist hF, continuous_finslerDist hF, inferInstance, inferInstance⟩

end MetricMeasureBridge

/-! ### 2. First Positive Closed Eigenvalue `\lambda_1(M)` -/

section FirstClosedEigenvalue
section VarianceDefs
variable {M : Type*} [MeasurableSpace M] (𝔪 : Measure M)

/-- Variational `L²`-oscillation denominator `\inf_{c \in ℝ} \int_M |u - c|^2 d𝔪` for `λ₁(M)`. -/
noncomputable def finslerVariance (u : M → ℝ) : ℝ := ⨅ c : ℝ, ∫ x, |u x - c| ^ 2 ∂𝔪

theorem finslerVariance_def (u : M → ℝ) :
    finslerVariance 𝔪 u = ⨅ c : ℝ, ∫ x, |u x - c| ^ 2 ∂𝔪 := by rfl

/-- `finslerVariance` is nonnegative for every measure `𝔪` and function `u`. -/
theorem finslerVariance_nonneg (u : M → ℝ) : 0 ≤ finslerVariance 𝔪 u := by
  rw [finslerVariance_def]; exact Real.iInf_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _

/-- `finslerVariance 𝔪 u` is bounded above by `\int_M |u - c|^2 d\mathfrak{m}` for every `c`. -/
theorem finslerVariance_le (u : M → ℝ) (c : ℝ) :
    finslerVariance 𝔪 u ≤ ∫ x, |u x - c| ^ 2 ∂𝔪 := by
  rw [finslerVariance_def]
  exact ciInf_le ⟨0, by rintro _ ⟨_, rfl⟩; exact integral_nonneg fun _ ↦ sq_nonneg _⟩ c

/-- Negating `u` leaves `finslerVariance` unchanged. -/
@[simp]
theorem finslerVariance_neg (u : M → ℝ) : finslerVariance 𝔪 (-u) = finslerVariance 𝔪 u := by
  rw [finslerVariance_def, finslerVariance_def]
  refine (Equiv.neg ℝ).iInf_congr fun c ↦ integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [Pi.neg_apply, Equiv.neg_apply, sq_abs]; ring
end VarianceDefs

private theorem mfderiv_real_eq_mvfderiv {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (u : M → ℝ) (x : M) :
    (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) u x : TangentSpace (𝓡 n) x →L[ℝ] ℝ) = mvfderiv (𝓡 n) u x := by
  ext v; exact (mvfderiv_apply_eq_mfderiv_apply u x v).symm

section RayleighDefs
variable (n : ℕ) {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [MeasurableSpace M]

/-- Co-metric Dirichlet energy `\int_M F^*(x, du_x)^2 d\mathfrak{m}` of a scalar function `u`. -/
noncomputable def finslerDirichletEnergy (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) (𝔪 : Measure M)
    (u : M → ℝ) : ℝ := ∫ x, (finslerCoMetric F x (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) u x)) ^ 2 ∂𝔪

theorem finslerDirichletEnergy_def (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) (𝔪 : Measure M)
    (u : M → ℝ) : finslerDirichletEnergy n F 𝔪 u =
      ∫ x, (finslerCoMetric F x (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) u x)) ^ 2 ∂𝔪 := by rfl

/-- `finslerDirichletEnergy` is always nonnegative. -/
theorem finslerDirichletEnergy_nonneg (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) (𝔪 : Measure M)
    (u : M → ℝ) : 0 ≤ finslerDirichletEnergy n F 𝔪 u := by
  rw [finslerDirichletEnergy_def]; exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Under `reverseFinsler F`, the Dirichlet energy of `-u` equals that of `u` under `F`. -/
theorem finslerDirichletEnergy_reverseFinsler_neg (F : Π x : M, TangentSpace (𝓡 n) x → ℝ)
    (𝔪 : Measure M) (u : M → ℝ) :
    finslerDirichletEnergy n (reverseFinsler F) 𝔪 (-u) = finslerDirichletEnergy n F 𝔪 u := by
  rw [finslerDirichletEnergy_def, finslerDirichletEnergy_def]; simp_rw [mfderiv_real_eq_mvfderiv]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); dsimp only
  have hneg : (-u : M → ℝ) = (-1 : ℝ) • u := by ext; simp
  rw [hneg, TauCeti.mvfderiv_const_smul_field, neg_one_smul, finslerCoMetric_reverseFinsler,
    neg_neg]

/-- First positive closed eigenvalue `λ₁(M)` of `(M, F, 𝔪)`, defined as the infimum of
`finslerDirichletEnergy n F 𝔪 u / finslerVariance 𝔪 u` over smooth `u` with positive variance. -/
noncomputable def firstClosedEigenvalue (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) (𝔪 : Measure M) :
    ℝ := sInf ((fun u : M → ℝ ↦ finslerDirichletEnergy n F 𝔪 u / finslerVariance 𝔪 u) ''
    {u : M → ℝ | ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u ∧ 0 < finslerVariance 𝔪 u})

theorem firstClosedEigenvalue_def (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) (𝔪 : Measure M) :
    firstClosedEigenvalue n F 𝔪 =
      sInf ((fun u : M → ℝ ↦ finslerDirichletEnergy n F 𝔪 u / finslerVariance 𝔪 u) ''
        {u : M → ℝ | ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u ∧ 0 < finslerVariance 𝔪 u}) := by rfl

/-- `firstClosedEigenvalue n F 𝔪` is always nonnegative. -/
theorem firstClosedEigenvalue_nonneg (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) (𝔪 : Measure M) :
    0 ≤ firstClosedEigenvalue n F 𝔪 := by
  rw [firstClosedEigenvalue_def]; refine Real.sInf_nonneg ?_; rintro _ ⟨u, ⟨_, hvar⟩, rfl⟩
  exact div_nonneg (finslerDirichletEnergy_nonneg n F 𝔪 u) hvar.le

/-- **Rayleigh Variational Inequality.** For every smooth function `u : M → ℝ`,
`firstClosedEigenvalue n F 𝔪 * finslerVariance 𝔪 u ≤ finslerDirichletEnergy n F 𝔪 u`. -/
theorem firstClosedEigenvalue_mul_finslerVariance_le (F : Π x : M, TangentSpace (𝓡 n) x → ℝ)
    (𝔪 : Measure M) {u : M → ℝ} (hu : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u) :
    firstClosedEigenvalue n F 𝔪 * finslerVariance 𝔪 u ≤ finslerDirichletEnergy n F 𝔪 u := by
  rcases eq_or_lt_of_le (finslerVariance_nonneg 𝔪 u) with h0 | hpos
  · rw [← h0, mul_zero]; exact finslerDirichletEnergy_nonneg n F 𝔪 u
  · rw [← le_div_iff₀ hpos, firstClosedEigenvalue_def]
    refine csInf_le ⟨0, ?_⟩ ⟨u, ⟨hu, hpos⟩, rfl⟩; rintro _ ⟨v, ⟨_, hv⟩, rfl⟩
    exact div_nonneg (finslerDirichletEnergy_nonneg n F 𝔪 v) hv.le

/-- **Reverse-Metric Invariance.** `reverseFinsler F` preserves `firstClosedEigenvalue`. -/
theorem firstClosedEigenvalue_reverseFinsler (F : Π x : M, TangentSpace (𝓡 n) x → ℝ)
    (𝔪 : Measure M) :
    firstClosedEigenvalue n (reverseFinsler F) 𝔪 = firstClosedEigenvalue n F 𝔪 := by
  rw [firstClosedEigenvalue_def, firstClosedEigenvalue_def]; congr 1; ext q; constructor
  · rintro ⟨u, ⟨hu, hvar⟩, rfl⟩; refine ⟨-u, ⟨hu.neg, by rwa [finslerVariance_neg]⟩, ?_⟩
    dsimp only; rw [← finslerDirichletEnergy_reverseFinsler_neg n F 𝔪 (-u), neg_neg,
      finslerVariance_neg]
  · rintro ⟨u, ⟨hu, hvar⟩, rfl⟩; refine ⟨-u, ⟨hu.neg, by rwa [finslerVariance_neg]⟩, ?_⟩
    dsimp only; rw [finslerDirichletEnergy_reverseFinsler_neg n F 𝔪 u, finslerVariance_neg]
end RayleighDefs
private theorem integrable_of_cont {M : Type*} [TopologicalSpace M] [CompactSpace M]
    [MeasurableSpace M] [OpensMeasurableSpace M] {μ : Measure M} [IsFiniteMeasure μ]
    {f : M → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
section Positivity
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
private theorem exists_finsler_le_mul_of_compact [CompactSpace M] [IsManifold (𝓡 n) ∞ M]
    {F₁ F₂ : Π x : M, TangentSpace (𝓡 n) x → ℝ}
    (hF₁ : IsFinslerStructure n F₁) (hF₂ : IsFinslerStructure n F₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : M) (v : TangentSpace (𝓡 n) x), F₁ x v ≤ C * F₂ x v := by
  classical
  have hlocal : ∀ α : M, ∃ U : Set M, IsOpen U ∧ α ∈ U ∧
      ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ x ∈ U, ∀ v : TangentSpace (𝓡 n) x, F₁ x v ≤ C₀ * F₂ x v := fun α ↦ by
    let e := extChartAt (𝓡 n) α
    let triv := trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) α
    obtain ⟨r₀, hr₀, hball⟩ :=
      Metric.isOpen_iff.mp (isOpen_extChartAt_target α) (e α) (mem_extChartAt_target α)
    have hK_sub := (closedBall_subset_ball (half_lt_self hr₀)).trans hball
    obtain ⟨c₁₁, c₁₂, hc₁₁, hc₁_le, hb₁⟩ :=
      hF₁.exists_chartFinsler_norm_bounds_of_isCompact α (isCompact_closedBall _ _) hK_sub
    obtain ⟨c₂₁, _, hc₂₁, _, hb₂⟩ :=
      hF₂.exists_chartFinsler_norm_bounds_of_isCompact α (isCompact_closedBall _ _) hK_sub
    refine ⟨e.source ∩ e ⁻¹' ball (e α) (r₀ / 2),
      (continuousOn_extChartAt α).isOpen_inter_preimage (isOpen_extChartAt_source α) isOpen_ball,
      ⟨mem_extChartAt_source α, mem_ball_self (half_pos hr₀)⟩, c₁₂ / c₂₁,
      div_pos (lt_of_lt_of_le hc₁₁ hc₁_le) hc₂₁, fun x hx v ↦ ?_⟩
    have hx_chart : x ∈ (chartAt (EuclideanSpace ℝ (Fin n)) α).source := by
      have hxe : x ∈ e.source := hx.1; rwa [extChartAt_source] at hxe
    have hxK := ball_subset_closedBall hx.2; rw [← chartFinsler_extChartAt_apply F₁ hx_chart v,
      ← chartFinsler_extChartAt_apply F₂ hx_chart v, div_mul_eq_mul_div, le_div_iff₀' hc₂₁]
    nlinarith [(hb₁ (e x) hxK (triv ⟨x, v⟩).2).2, (hb₂ (e x) hxK (triv ⟨x, v⟩).2).1]
  choose U hU_open hmemU C₀ _ hC₀ using hlocal
  obtain ⟨t, ht_cover⟩ := isCompact_univ.elim_finite_subcover U hU_open
    fun x _ ↦ mem_iUnion.mpr ⟨x, hmemU x⟩
  let S : Finset ℝ := insert 1 (t.image C₀); have hS_ne : S.Nonempty := Finset.insert_nonempty 1 _
  refine ⟨S.max' hS_ne, lt_of_lt_of_le zero_lt_one (S.le_max' 1 (Finset.mem_insert_self 1 _)),
    fun x v ↦ ?_⟩
  obtain ⟨α, hαt, hxU⟩ := mem_iUnion₂.mp (ht_cover (mem_univ x))
  exact (hC₀ α x hxU v).trans (mul_le_mul_of_nonneg_right
    (S.le_max' (C₀ α) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem C₀ hαt)))
    ((hF₂.isTangentMinkowskiNorm x).nonneg v))
private theorem exists_measure_le_smul_of_isSmoothPositiveMeasure [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] {μ₁ μ₂ : Measure M}
    (hμ₁ : IsSmoothPositiveMeasure n μ₁) (hμ₂ : IsSmoothPositiveMeasure n μ₂) :
    ∃ K : ℝ, 0 < K ∧ μ₁ ≤ ENNReal.ofReal K • μ₂ := by
  classical
  have hlocal : ∀ α : M, ∃ U : Set M, IsOpen U ∧ α ∈ U ∧ ∃ K₀ : ℝ, 0 < K₀ ∧
      ∀ ⦃s : Set M⦄, MeasurableSet s → s ⊆ U → μ₁ s ≤ ENNReal.ofReal K₀ * μ₂ s := fun α ↦ by
    let e := chartAt (EuclideanSpace ℝ (Fin n)) α
    have he_eq : ∀ x, extChartAt (𝓡 n) α x = e x := fun _ ↦ rfl
    obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp (isOpen_extChartAt_target α) (e α)
      (by rw [← he_eq α]; exact mem_extChartAt_target α)
    let Kc := closedBall (e α) (r₀ / 2); have hKc_sub : Kc ⊆ (extChartAt (𝓡 n) α).target :=
      (closedBall_subset_ball (half_lt_self hr₀)).trans hball
    have hKc_ne : Kc.Nonempty := ⟨e α, mem_closedBall_self (half_pos hr₀).le⟩
    obtain ⟨u_max, hu_max, hmax⟩ := (isCompact_closedBall _ _).exists_isMaxOn hKc_ne
      ((hμ₁.contDiffOn_chartMeasureDensity α).continuousOn.mono hKc_sub)
    obtain ⟨u_min, hu_min, hmin⟩ := (isCompact_closedBall _ _).exists_isMinOn hKc_ne
      ((hμ₂.contDiffOn_chartMeasureDensity α).continuousOn.mono hKc_sub)
    rw [isMaxOn_iff] at hmax; rw [isMinOn_iff] at hmin
    have hM₁_pos := hμ₁.chartMeasureDensity_pos α (hKc_sub hu_max)
    have hm₂_pos := hμ₂.chartMeasureDensity_pos α (hKc_sub hu_min)
    refine ⟨e.source ∩ e ⁻¹' ball (e α) (r₀ / 2),
      e.continuousOn.isOpen_inter_preimage e.open_source isOpen_ball,
      ⟨mem_chart_source _ α, mem_ball_self (half_pos hr₀)⟩,
      chartMeasureDensity n μ₁ α u_max / chartMeasureDensity n μ₂ α u_min,
      div_pos hM₁_pos hm₂_pos, fun s hs hsub ↦ ?_⟩
    have hs_src : s ⊆ e.source := fun x hx ↦ (hsub hx).1
    rw [hμ₁.measure_apply_eq_setLIntegral_chartMeasureDensity α hs hs_src,
      hμ₂.measure_apply_eq_setLIntegral_chartMeasureDensity α hs hs_src,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    let T := (extChartAt (𝓡 n) α) '' s; have hT_sub : T ⊆ Kc := by
      rintro _ ⟨x, hxs, rfl⟩; rw [he_eq]; exact ball_subset_closedBall (hsub hxs).2
    have hae : ∀ᵐ u ∂volume.restrict T, u ∈ Kc := by
      have h0 : Kcᶜ ∩ T = ∅ := eq_empty_iff_forall_notMem.mpr fun _ ⟨h1, h2⟩ ↦ h1 (hT_sub h2)
      rw [ae_iff, show {u | u ∉ Kc} = Kcᶜ from rfl,
        Measure.restrict_apply isClosed_closedBall.isOpen_compl.measurableSet, h0, measure_empty]
    refine lintegral_mono_ae (hae.mono fun u huKc ↦ ?_)
    rw [← ENNReal.ofReal_mul (div_pos hM₁_pos hm₂_pos).le]; refine ENNReal.ofReal_le_ofReal ?_
    rw [div_mul_eq_mul_div, le_div_iff₀' hm₂_pos]; nlinarith [hmax u huKc, hmin u huKc]
  choose U hU_open hmemU K₀ hK₀_pos hK₀ using hlocal
  obtain ⟨t, ht_cover⟩ := isCompact_univ.elim_finite_subcover U hU_open
    fun x _ ↦ mem_iUnion.mpr ⟨x, hmemU x⟩
  let K : ℝ := 1 + ∑ α ∈ t, K₀ α
  refine ⟨K, add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun α _ ↦ (hK₀_pos α).le),
    Measure.le_iff.mpr fun s hs ↦ ?_⟩
  have hs_sub : s ⊆ ⋃ α ∈ t, s ∩ U α := fun x hx ↦ by
    obtain ⟨α, hαt, hxU⟩ := mem_iUnion₂.mp (ht_cover (mem_univ x))
    exact mem_iUnion₂.mpr ⟨α, hαt, hx, hxU⟩
  refine (measure_mono hs_sub).trans ((measure_biUnion_finset_le t fun α ↦ s ∩ U α).trans ?_)
  refine (Finset.sum_le_sum fun α _ ↦ (hK₀ α (hs.inter (hU_open α).measurableSet)
    inter_subset_right).trans (mul_le_mul_of_nonneg_left (measure_mono inter_subset_left)
      zero_le)).trans ?_; rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right ((ENNReal.ofReal_sum_of_nonneg fun α _ ↦ (hK₀_pos α).le).symm
    |>.trans_le (ENNReal.ofReal_le_ofReal (by dsimp [K]; linarith))) zero_le
private theorem exists_ne_of_one_le_dim (hn : 1 ≤ n) [Nonempty M] : ∃ x₀ x₁ : M, x₀ ≠ x₁ := by
  obtain ⟨x₀⟩ := ‹Nonempty M›; let e := chartAt (EuclideanSpace ℝ (Fin n)) x₀
  obtain ⟨r, hr, hball⟩ :=
    Metric.isOpen_iff.mp e.open_target (e x₀) (e.map_source (mem_chart_source _ x₀))
  let v : EuclideanSpace ℝ (Fin n) := (r / 2) • EuclideanSpace.single ⟨0, hn⟩ 1
  have hv_norm : ‖v‖ = r / 2 := by
    rw [norm_smul, PiLp.norm_single, Real.norm_of_nonneg (half_pos hr).le]; simp
  have hy_mem : e x₀ + v ∈ e.target := hball (by simp [dist_eq_norm, hv_norm, half_lt_self hr])
  refine ⟨x₀, e.symm (e x₀ + v), fun heq ↦ ?_⟩; have h1 := e.right_inv hy_mem; rw [← heq] at h1
  have : ‖v‖ = 0 := by simp [add_eq_left.mp h1.symm]
  linarith [half_pos hr]
private theorem mvfderiv_comp_symm_eq_fderiv [IsManifold (𝓡 n) ∞ M] {u : M → ℝ} {x₀ x : M}
    (hx : x ∈ (chartAt (EuclideanSpace ℝ (Fin n)) x₀).source)
    (hu : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) u x) (w : EuclideanSpace ℝ (Fin n)) :
    mvfderiv (𝓡 n) u x
      ((trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) x₀).symm x w) =
      fderiv ℝ (u ∘ (extChartAt (𝓡 n) x₀).symm) (extChartAt (𝓡 n) x₀ x) w := by
  let e := extChartAt (𝓡 n) x₀; have hxe : x ∈ e.source := by rwa [extChartAt_source]
  obtain ⟨y, hy_tgt, rfl⟩ : ∃ y ∈ e.target, e.symm y = x :=
    ⟨e x, e.map_source hxe, e.left_inv hxe⟩
  let triv := trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) x₀
  have hsymmL : triv.symm (e.symm y) w = mfderiv (𝓡 n) (𝓡 n) e.symm y
      ((NormedSpace.fromTangentSpace y).symm w) := by
    rw [← triv.symmL_apply (R := ℝ) hx, TangentBundle.symmL_trivializationAt hx,
      (𝓡 n).range_eq_univ, mfderivWithin_univ]; dsimp only [e]; rw [e.right_inv hy_tgt]; rfl
  have hmd_symm : MDifferentiableAt (𝓡 n) (𝓡 n) e.symm y :=
    ((contMDiffOn_extChartAt_symm x₀).contMDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds hy_tgt)).mdifferentiableAt one_ne_zero
  have hcomp := mvfderiv_comp_apply y hu hmd_symm ((NormedSpace.fromTangentSpace y).symm w)
  rw [← hsymmL, TauCeti.mvfderiv_eq_fderiv_apply,
    NormedSpace.fromTangentSpace_symm_apply] at hcomp
  dsimp only [e, triv] at hcomp ⊢; rw [(extChartAt (𝓡 n) x₀).right_inv hy_tgt]; exact hcomp.symm

/-- Continuity of `x ↦ finslerCoMetric F x (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) u x)` for `C¹` `u`. -/
theorem continuous_finslerCoMetric_mfderiv [IsManifold (𝓡 n) ∞ M]
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F)
    {u : M → ℝ} (hu : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) 1 u) :
    Continuous (fun x : M ↦ finslerCoMetric F x (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) u x)) := by
  simp_rw [mfderiv_real_eq_mvfderiv]; rw [continuous_iff_continuousAt]; intro x₀
  let E := EuclideanSpace ℝ (Fin n); let e := extChartAt (𝓡 n) x₀
  let triv := trivializationAt E (TangentSpace (𝓡 n)) x₀; obtain ⟨r₀, hr₀, hball₀⟩ :=
    Metric.isOpen_iff.mp (isOpen_extChartAt_target x₀) (e x₀) (mem_extChartAt_target x₀)
  let r := r₀ / 2; have hr : 0 < r := half_pos hr₀; let K : Set E := closedBall (e x₀) r
  have hK_sub : K ⊆ e.target := (closedBall_subset_ball (half_lt_self hr₀)).trans hball₀
  obtain ⟨c₁, _, hc₁, _, hbounds⟩ :=
    hF.exists_chartFinsler_norm_bounds_of_isCompact x₀ (isCompact_closedBall _ _) hK_sub
  let S : Set E := sphere 0 1
  let Φ : E → E → ℝ := fun y w ↦ fderiv ℝ (u ∘ e.symm) y w / chartFinsler n F x₀ y w
  have hcd : ContDiffOn ℝ 1 (u ∘ e.symm) e.target :=
    contMDiffOn_iff_contDiffOn.mp (hu.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀))
  have hdf_cont : ContinuousOn (fderiv ℝ (u ∘ e.symm)) K :=
    (hcd.continuousOn_fderiv_of_isOpen (isOpen_extChartAt_target x₀) le_rfl).mono hK_sub
  have hnum_cont : ContinuousOn (fun p : E × E ↦ fderiv ℝ (u ∘ e.symm) p.1 p.2) (K ×ˢ S) :=
    isBoundedBilinearMap_apply.continuous.comp_continuousOn ((hdf_cont.comp continuousOn_fst
      fun _ (hp : _ ∈ K ×ˢ S) ↦ hp.1).prodMk continuousOn_snd)
  have hKS_sub : K ×ˢ S ⊆ e.target ×ˢ ({(0 : E)}ᶜ : Set E) := by
    rintro ⟨y, w⟩ ⟨hy, hw⟩; refine ⟨hK_sub hy, ?_⟩; rintro rfl; simp [S] at hw
  have hden_ne : ∀ p ∈ K ×ˢ S, chartFinsler n F x₀ p.1 p.2 ≠ 0 := by
    rintro ⟨y, w⟩ ⟨hy, hw⟩; have h1 := (hbounds y hy w).1
    rw [mem_sphere_zero_iff_norm.mp hw, mul_one] at h1; linarith
  have hΦ_cont : ContinuousOn (Function.uncurry Φ) (K ×ˢ S) := hnum_cont.div
    ((hF.isSmoothFinslerMetricOn_chartFinsler x₀).1.continuousOn.mono hKS_sub) hden_ne
  let Φ_sub : K → S → ℝ := fun y w ↦ Φ y.1 w.1; let ψ : E → ℝ := fun y ↦ sSup (Φ y '' S)
  have hψ_contOn : ContinuousOn ψ K := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : K.domRestrict ψ = fun y : K ↦ sSup (Φ_sub y '' univ) :=
      funext fun y ↦ congrArg sSup (by ext; simp [Φ_sub])
    rw [heq]; exact (isCompact_iff_isCompact_univ.mp (isCompact_sphere (0 : E) 1)).continuous_sSup
      (hΦ_cont.comp_continuous (continuous_subtype_val.prodMap continuous_subtype_val)
        fun p ↦ ⟨p.1.2, p.2.2⟩)
  have hev : (fun x : M ↦ finslerCoMetric F x (mvfderiv (𝓡 n) u x)) =ᶠ[𝓝 x₀] ψ ∘ e := by
    filter_upwards [((continuousOn_extChartAt x₀).isOpen_inter_preimage
      (isOpen_extChartAt_source x₀) (isOpen_ball (x := e x₀) (ε := r))).mem_nhds
      ⟨mem_extChartAt_source x₀, mem_ball_self hr⟩] with x hx
    have hx_chart : x ∈ (chartAt E x₀).source := by
      have hxe : x ∈ e.source := hx.1; rwa [extChartAt_source] at hxe
    have hFy : IsMinkowskiNorm (chartFinsler n F x₀ (e x)) :=
      (isMinkowskiNorm_chartFinsler_iff F x₀ (hK_sub (ball_subset_closedBall hx.2))).mpr
        (by rw [e.left_inv hx.1]; exact hF.isTangentMinkowskiNorm x)
    rw [finslerCoMetric_def]; dsimp only [Function.comp_apply, ψ]; congr 1; ext val; constructor
    · rintro ⟨v, hv_ne : v ≠ 0, rfl⟩; set w := (triv ⟨x, v⟩).2
      have hv_eq : triv.symm x w = v := triv.symm_apply_apply_mk hx_chart v
      have hw_ne : w ≠ 0 := fun hw0 ↦ hv_ne (by
        rw [← hv_eq, hw0, ← triv.symmL_apply (R := ℝ) hx_chart, map_zero])
      have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne; refine ⟨‖w‖⁻¹ • w, ?_, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwn.le),
          inv_mul_cancel₀ hwn.ne']
      · dsimp only [Φ]; rw [map_smul, smul_eq_mul, hFy.smul_pos (inv_pos.mpr hwn),
          mul_div_mul_left _ _ (inv_ne_zero hwn.ne'),
          ← mvfderiv_comp_symm_eq_fderiv hx_chart (hu.mdifferentiable one_ne_zero x) w, hv_eq,
          chartFinsler_extChartAt_apply F hx_chart v]
    · rintro ⟨w, hwS, rfl⟩; have hw_ne : w ≠ 0 := by rintro rfl; simp [S] at hwS
      let v := triv.symm x w; have hv_ne : v ≠ 0 := fun hv0 ↦ hw_ne (by
        have := congrArg (fun z ↦ (triv ⟨x, z⟩).2) hv0; dsimp only [v] at this
        rwa [triv.apply_mk_symm hx_chart w, (triv.linear ℝ hx_chart).map_zero] at this)
      refine ⟨v, hv_ne, ?_⟩; dsimp only [Φ, v]
      rw [mvfderiv_comp_symm_eq_fderiv hx_chart (hu.mdifferentiable one_ne_zero x) w,
        ← chartFinsler_extChartAt_apply F hx_chart (triv.symm x w),
        congrArg Prod.snd (triv.apply_mk_symm hx_chart w)]
  exact (continuousAt_congr hev).mpr
    ((hψ_contOn.continuousAt (closedBall_mem_nhds (e x₀) hr)).comp (continuousAt_extChartAt x₀))

/-- **Strict Positivity of `\lambda_1(M)`.** On any compact connected smooth Finsler manifold of
dimension `1 ≤ n` with a smooth positive Borel measure `𝔪`, `0 < firstClosedEigenvalue n F 𝔪`. -/
theorem firstClosedEigenvalue_pos (hn : 1 ≤ n) [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ConnectedSpace M] [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M]
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F)
    {𝔪 : Measure M} (h𝔪 : IsSmoothPositiveMeasure n 𝔪) : 0 < firstClosedEigenvalue n F 𝔪 := by
  obtain ⟨g⟩ := TauCeti.nonempty_contMDiffRiemannianMetric (IB := 𝓡 n) (n := (⊤ : ℕ∞))
    (F := EuclideanSpace ℝ (Fin n)) (E := fun x : M ↦ TangentSpace (𝓡 n) x)
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M ↦ TangentSpace (𝓡 n) x) := instIsContMDiffRiemannianBundle g
  have : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
      (fun x : M ↦ TangentSpace (𝓡 n) x) :=
    instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  set dV := TauCeti.riemannianVolume (𝓡 n) M
  have hdV : IsSmoothPositiveMeasure n dV := isSmoothPositiveMeasure_riemannianVolume
  have := h𝔪.isLocallyFiniteMeasure; have : IsFiniteMeasure 𝔪 := ⟨isCompact_univ.measure_lt_top⟩
  have := h𝔪.isOpenPosMeasure; have := hdV.isLocallyFiniteMeasure
  have : IsFiniteMeasure dV := ⟨isCompact_univ.measure_lt_top⟩
  obtain ⟨C_F, hCF_pos, hCF⟩ := exists_finsler_le_mul_of_compact hF
    (isFinslerStructure_riemannianFinsler (n := n))
  obtain ⟨K₁, hK₁_pos, h𝔪_le⟩ := exists_measure_le_smul_of_isSmoothPositiveMeasure h𝔪 hdV
  obtain ⟨K₂, hK₂_pos, hdV_le⟩ := exists_measure_le_smul_of_isSmoothPositiveMeasure hdV h𝔪
  obtain ⟨C_P, hP⟩ :=
    TauCeti.Manifold.exists_integral_sq_sub_average_le_mul_integral_norm_sq_mgradient
      (I := 𝓡 n) (M := M)
  let C_tot : ℝ := K₁ * ((C_P : ℝ) + 1) * C_F ^ 2 * K₂
  have hC_tot_pos : 0 < C_tot := by positivity
  have hne_set : ((fun u : M → ℝ ↦ finslerDirichletEnergy n F 𝔪 u / finslerVariance 𝔪 u) ''
      {u : M → ℝ | ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u ∧ 0 < finslerVariance 𝔪 u}).Nonempty := by
    obtain ⟨x₀, x₁, hne⟩ := exists_ne_of_one_le_dim hn (M := M)
    obtain ⟨f, hf0, hf1, _⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 n)
      (n := (⊤ : ℕ∞)) isClosed_singleton isClosed_singleton (disjoint_singleton.mpr hne)
    rw [nhdsSet_singleton] at hf0 hf1; obtain ⟨U₀, hU₀_sub, hU₀_open, hx₀U⟩ := mem_nhds_iff.mp hf0
    obtain ⟨U₁, hU₁_sub, hU₁_open, hx₁U⟩ := mem_nhds_iff.mp hf1
    have hm₀ := ENNReal.toReal_pos (hU₀_open.measure_pos 𝔪 ⟨x₀, hx₀U⟩).ne' (measure_ne_top 𝔪 U₀)
    have hm₁ := ENNReal.toReal_pos (hU₁_open.measure_pos 𝔪 ⟨x₁, hx₁U⟩).ne' (measure_ne_top 𝔪 U₁)
    refine ⟨_, f, ⟨f.contMDiff, lt_of_lt_of_le
      (mul_pos (by norm_num : (0 : ℝ) < 1 / 4) (lt_min hm₀ hm₁)) ?_⟩, rfl⟩
    rw [finslerVariance_def]; refine le_ciInf fun c ↦ ?_
    have hf_int : Integrable (fun x : M ↦ |(f : M → ℝ) x - c| ^ 2) 𝔪 :=
      integrable_of_cont (((map_continuous f).sub continuous_const).abs.pow 2)
    have hsub_int : ∀ (U : Set M) (val : ℝ), IsOpen U → (∀ x ∈ U, (f : M → ℝ) x = val) →
        (1 / 4 : ℝ) ≤ (val - c) ^ 2 → (1 / 4 : ℝ) * 𝔪.real U ≤ ∫ x, |(f : M → ℝ) x - c| ^ 2 ∂𝔪 :=
      fun U val hUo hfv hquarter ↦ (by simp [mul_comm] : _ = ∫ _ in U, (1 / 4 : ℝ) ∂𝔪).trans_le
        ((setIntegral_mono_on (integrableOn_const (measure_ne_top 𝔪 U)) hf_int.integrableOn
          hUo.measurableSet fun x hx ↦ by rw [hfv x hx, sq_abs]; linarith).trans
          (setIntegral_le_integral hf_int (Eventually.of_forall fun _ ↦ sq_nonneg _)))
    by_cases hc : c ≤ 1 / 2
    · exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)).trans
        (hsub_int U₁ 1 hU₁_open hU₁_sub (by nlinarith))
    · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)).trans
        (hsub_int U₀ 0 hU₀_open hU₀_sub (by nlinarith))
  rw [firstClosedEigenvalue_def]
  refine lt_of_lt_of_le (inv_pos.mpr hC_tot_pos) (le_csInf hne_set ?_)
  rintro _ ⟨u, ⟨hu, hvar_pos⟩, rfl⟩; dsimp only
  rw [inv_le_iff_one_le_mul₀' hC_tot_pos, mul_div_assoc', le_div_iff₀ hvar_pos, one_mul]
  set avg := ⨍ y, u y ∂dV; have hu1 : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) 1 u := hu.of_le (by simp)
  have hgrad_pt : ∀ x : M, ‖TauCeti.Manifold.mgradient (𝓡 n) u x‖ ≤
      C_F * finslerCoMetric F x (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) u x) := fun x ↦ by
    rw [mfderiv_real_eq_mvfderiv]
    set w := TauCeti.Manifold.mgradient (𝓡 n) u x; set ξ := mvfderiv (𝓡 n) u x
    have hco_nn := finslerCoMetric_nonneg (hF.isTangentMinkowskiNorm x) ξ; by_cases hw : ‖w‖ = 0
    · rw [hw]; positivity
    · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw)
      have h1 := apply_le_finslerCoMetric_mul (hF.isTangentMinkowskiNorm x) ξ w
      have h2 : F x w ≤ C_F * ‖w‖ := by simpa [riemannianFinsler_apply] using hCF x w
      have hsq : ‖w‖ * ‖w‖ = ξ w := by
        rw [← sq, ← real_inner_self_eq_norm_sq, TauCeti.Manifold.inner_mgradient]
      exact le_of_mul_le_mul_right (by nlinarith [mul_le_mul_of_nonneg_left h2 hco_nn]) hw_pos
  have hco_cont : Continuous (fun x : M ↦
      (finslerCoMetric F x (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) u x)) ^ 2) :=
    (continuous_finslerCoMetric_mfderiv hF hu1).pow 2
  have hstep1 : finslerVariance 𝔪 u ≤ K₁ * ∫ x, (u x - avg) ^ 2 ∂dV := by
    refine (finslerVariance_le 𝔪 u avg).trans ?_; simp_rw [sq_abs]
    refine (integral_mono_measure h𝔪_le (Eventually.of_forall fun _ ↦ sq_nonneg _)
      ((integrable_of_cont ((hu.continuous.sub continuous_const).pow 2)).smul_measure
        ENNReal.ofReal_ne_top)).trans_eq ?_
    rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal hK₁_pos.le]; rfl
  have hstep2 : ∫ x, (u x - avg) ^ 2 ∂dV ≤
      ((C_P : ℝ) + 1) * ∫ x, ‖TauCeti.Manifold.mgradient (𝓡 n) u x‖ ^ 2 ∂dV := (hP u hu1).trans
    (mul_le_mul_of_nonneg_right (by linarith) (integral_nonneg fun _ ↦ sq_nonneg _))
  have hstep3 : ∫ x, ‖TauCeti.Manifold.mgradient (𝓡 n) u x‖ ^ 2 ∂dV ≤ C_F ^ 2 *
      ∫ x, (finslerCoMetric F x (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) u x)) ^ 2 ∂dV := by
    rw [← integral_const_mul]; exact integral_mono
      (integrable_of_cont ((TauCeti.Manifold.continuous_norm_mgradient hu1).pow 2))
      ((integrable_of_cont hco_cont).const_mul _) fun x ↦
      (pow_le_pow_left₀ (norm_nonneg _) (hgrad_pt x) 2).trans_eq (by ring)
  have hstep4 : ∫ x, (finslerCoMetric F x (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) u x)) ^ 2 ∂dV ≤
      K₂ * finslerDirichletEnergy n F 𝔪 u := by
    rw [finslerDirichletEnergy_def]
    refine (integral_mono_measure hdV_le (Eventually.of_forall fun _ ↦ sq_nonneg _)
      ((integrable_of_cont hco_cont).smul_measure ENNReal.ofReal_ne_top)).trans_eq ?_
    rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal hK₂_pos.le]
  exact ((hstep1.trans (mul_le_mul_of_nonneg_left hstep2 hK₁_pos.le)).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hstep3.trans
      (mul_le_mul_of_nonneg_left hstep4 (sq_nonneg C_F))) (by positivity)) hK₁_pos.le)).trans_eq
    (by dsimp [C_tot]; ring)
end Positivity
end FirstClosedEigenvalue

/-! ### 3. Lipschitz Smoothing and Exponential Concentration (Theorem 6.1) -/

section LocalHelpers
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
private theorem finslerCoMetric_le_of_forall {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} {x : M}
    (hFx : IsTangentMinkowskiNorm (F x)) {ξ : TangentSpace (𝓡 n) x →L[ℝ] ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v : TangentSpace (𝓡 n) x, ξ v ≤ C * F x v) : finslerCoMetric F x ξ ≤ C := by
  rw [finslerCoMetric_def]; rcases ({(0 : TangentSpace (𝓡 n) x)}ᶜ : Set _).eq_empty_or_nonempty
    with hemp | hne
  · simp [hemp, hC]
  · refine csSup_le (hne.image _) ?_; rintro _ ⟨v, hv, rfl⟩
    exact (div_le_iff₀ (hFx.pos_of_ne_zero hv)).mpr (h v)
private theorem finslerDist_symm_le_of_mem_ball [IsManifold (𝓡 n) ∞ M]
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (α : M) {R B : ℝ} (hB : 0 ≤ B)
    (hsub : closedBall (extChartAt (𝓡 n) α α) R ⊆ (extChartAt (𝓡 n) α).target)
    {p₁ p₂ : EuclideanSpace ℝ (Fin n)} (hp₁ : p₁ ∈ ball (extChartAt (𝓡 n) α α) R)
    (hp₂ : p₂ ∈ ball (extChartAt (𝓡 n) α α) R)
    (hchart : ∀ y ∈ closedBall (extChartAt (𝓡 n) α α) R, chartFinsler n F α y (p₂ - p₁) ≤ B) :
    finslerDist n F ((extChartAt (𝓡 n) α).symm p₁) ((extChartAt (𝓡 n) α).symm p₂) ≤ B := by
  let e := extChartAt (𝓡 n) α; let η := ContinuousAffineMap.lineMap (R := ℝ) p₁ p₂
  let triv := trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) α
  let γ : ℝ → M := e.symm ∘ η; have hη_sm : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) 1 η :=
    contMDiff_iff_contDiff.mpr η.contDiff
  have hη_ball : ∀ t ∈ Icc (0 : ℝ) 1, η t ∈ ball (e α) R := fun t ht ↦ by
    have hseg : ⇑η '' Icc (0 : ℝ) 1 ⊆ ball (e α) R := by
      rw [ContinuousAffineMap.coe_lineMap_eq, ← segment_eq_image_lineMap]
      exact (convex_ball _ _).segment_subset hp₁ hp₂
    exact hseg (mem_image_of_mem _ ht)
  have hη_tgt : MapsTo η (Icc 0 1) e.target :=
    fun t ht ↦ hsub (ball_subset_closedBall (hη_ball t ht))
  have hγ_sm : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) 1 γ (Icc 0 1) :=
    (contMDiffOn_extChartAt_symm α).comp hη_sm.contMDiffOn hη_tgt
  have hγ0 : γ 0 = e.symm p₁ := by simp [γ, η, ContinuousAffineMap.coe_lineMap_eq]
  have hγ1 : γ 1 = e.symm p₂ := by simp [γ, η, ContinuousAffineMap.coe_lineMap_eq]
  have hed : finslerEDist n F (e.symm p₁) (e.symm p₂) ≤ ENNReal.ofReal B := by
    refine (finslerEDist_le_finslerCurveELength hγ_sm hγ0 hγ1).trans ?_
    rw [finslerCurveELength_def, ← restrict_Ioo_eq_restrict_Icc]
    refine (setLIntegral_mono' (g := fun _ ↦ ENNReal.ofReal B) measurableSet_Ioo
      fun t ht ↦ ENNReal.ofReal_le_ofReal ?_).trans
        (by rw [setLIntegral_const, Real.volume_Ioo]; simp)
    have ht_cc : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩; have hηt_tgt := hη_tgt ht_cc
    have hγt_chart : γ t ∈ (chartAt (EuclideanSpace ℝ (Fin n)) α).source := by
      have hs : γ t ∈ e.source := e.map_target hηt_tgt; rwa [extChartAt_source] at hs
    have hmd_symm : MDifferentiableAt (𝓡 n) (𝓡 n) e.symm (η t) :=
      ((contMDiffOn_extChartAt_symm α).contMDiffAt
        ((isOpen_extChartAt_target α).mem_nhds hηt_tgt)).mdifferentiableAt one_ne_zero
    have hcomp_mf : mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1 = mfderiv (𝓡 n) (𝓡 n) e.symm (η t)
        ((NormedSpace.fromTangentSpace (η t)).symm (p₂ - p₁)) := by
      have h1 := mfderiv_comp t hmd_symm (hη_sm.mdifferentiable one_ne_zero t)
      have h2 : mfderiv 𝓘(ℝ, ℝ) (𝓡 n) η t 1 =
          (NormedSpace.fromTangentSpace (η t)).symm (p₂ - p₁) := by
        rw [mfderiv_eq_fderiv]; apply (NormedSpace.fromTangentSpace (η t)).injective
        have h1' : NormedSpace.fromTangentSpace (𝕜 := ℝ) t 1 = 1 := rfl; simp [η, h1']
      simpa [γ, h2] using DFunLike.congr_fun h1 1
    have hsymmL : triv.symm (γ t) (p₂ - p₁) = mfderiv (𝓡 n) (𝓡 n) e.symm (η t)
        ((NormedSpace.fromTangentSpace (η t)).symm (p₂ - p₁)) := by
      rw [← triv.symmL_apply (R := ℝ) hγt_chart, TangentBundle.symmL_trivializationAt hγt_chart,
        (𝓡 n).range_eq_univ, mfderivWithin_univ]
      dsimp only [e, γ, Function.comp_apply]; rw [(extChartAt (𝓡 n) α).right_inv hηt_tgt]; rfl
    rw [show F (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) = chartFinsler n F α (η t) (p₂ - p₁) by
      rw [hcomp_mf, ← hsymmL, chartFinsler_apply]; rfl]
    exact hchart (η t) (ball_subset_closedBall (hη_ball t ht_cc))
  rw [finslerDist_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hed).trans_eq (ENNReal.toReal_ofReal hB)
end LocalHelpers
private theorem exists_local_chartFinsler_freeze {k : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (k + 1))) M] [IsManifold (𝓡 (k + 1)) ∞ M]
    {F : Π x : M, TangentSpace (𝓡 (k + 1)) x → ℝ} (hF : IsFinslerStructure (k + 1) F) (α : M)
    {θ : ℝ} (hθ : 0 < θ) : ∃ r : ℝ, 0 < r ∧
      closedBall (extChartAt (𝓡 (k + 1)) α α) (3 * r) ⊆ (extChartAt (𝓡 (k + 1)) α).target ∧
      ∀ y ∈ closedBall (extChartAt (𝓡 (k + 1)) α α) (3 * r),
        ∀ w : EuclideanSpace ℝ (Fin (k + 1)),
          chartFinsler (k + 1) F α y w ≤
            (1 + θ) * chartFinsler (k + 1) F α (extChartAt (𝓡 (k + 1)) α α) w ∧
          chartFinsler (k + 1) F α (extChartAt (𝓡 (k + 1)) α α) w ≤
            (1 + θ) * chartFinsler (k + 1) F α y w := by
  let E := EuclideanSpace ℝ (Fin (k + 1)); let e := extChartAt (𝓡 (k + 1)) α
  obtain ⟨r₀, hr₀, hball₀⟩ :=
    Metric.isOpen_iff.mp (isOpen_extChartAt_target α) (e α) (mem_extChartAt_target α)
  let K₀ : Set E := closedBall (e α) (r₀ / 2); let S : Set E := sphere 0 1
  have hK₀_sub : K₀ ⊆ e.target := (closedBall_subset_ball (half_lt_self hr₀)).trans hball₀
  obtain ⟨c₁, _, hc₁, _, hbounds⟩ :=
    hF.exists_chartFinsler_norm_bounds_of_isCompact α (isCompact_closedBall _ _) hK₀_sub
  have hKS_sub : K₀ ×ˢ S ⊆ e.target ×ˢ ({(0 : E)}ᶜ : Set E) := by
    rintro ⟨y, w⟩ ⟨hy, hw⟩; refine ⟨hK₀_sub hy, ?_⟩; rintro rfl; simp [S] at hw
  have huc := IsCompact.uniformContinuousOn_of_continuous
    ((isCompact_closedBall _ _).prod (isCompact_sphere (0 : E) 1))
    ((hF.isSmoothFinslerMetricOn_chartFinsler α).1.continuousOn.mono hKS_sub)
  obtain ⟨δ₀, hδ₀, hδ_uc⟩ :=
    Metric.uniformContinuousOn_iff.mp huc (θ * c₁ / (1 + θ)) (by positivity)
  let r := min (r₀ / 8) (δ₀ / 4); have h1θ_pos : 0 < 1 + θ := by linarith
  have h3r_K₀ : closedBall (e α) (3 * r) ⊆ K₀ :=
    closedBall_subset_closedBall (by have : r ≤ r₀ / 8 := min_le_left _ _; linarith)
  refine ⟨r, lt_min (by positivity) (by positivity), h3r_K₀.trans hK₀_sub, fun y hy w ↦ ?_⟩
  have hyK₀ : y ∈ K₀ := h3r_K₀ hy; have hu₀K₀ : e α ∈ K₀ := mem_closedBall_self (half_pos hr₀).le
  have hFy : IsMinkowskiNorm (chartFinsler (k + 1) F α y) :=
    (isMinkowskiNorm_chartFinsler_iff F α (hK₀_sub hyK₀)).mpr (hF.isTangentMinkowskiNorm _)
  have hF0 : IsMinkowskiNorm (chartFinsler (k + 1) F α (e α)) := (isMinkowskiNorm_chartFinsler_iff
    F α (mem_extChartAt_target α)).mpr (hF.isTangentMinkowskiNorm _)
  by_cases hw : w = 0
  · rw [hw, hFy.map_zero, hF0.map_zero, mul_zero]; exact ⟨le_rfl, le_rfl⟩
  · have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw; let w₁ : E := ‖w‖⁻¹ • w
    have hw₁S : w₁ ∈ S := by rw [mem_sphere_zero_iff_norm, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hwn.le), inv_mul_cancel₀ hwn.ne']
    have hy_dist : dist y (e α) ≤ 3 * r := mem_closedBall.mp hy
    have hdist : dist (y, w₁) (e α, w₁) < δ₀ := by
      simpa [Prod.dist_eq] using lt_of_le_of_lt hy_dist
        (by have : r ≤ δ₀ / 4 := min_le_right _ _; linarith)
    have hdiff := abs_lt.mp (Real.dist_eq _ _ ▸
      hδ_uc (y, w₁) ⟨hyK₀, hw₁S⟩ (e α, w₁) ⟨hu₀K₀, hw₁S⟩ hdist)
    dsimp only [Function.uncurry] at hdiff
    have hc₁_le : c₁ ≤ chartFinsler (k + 1) F α (e α) w₁ := by
      have h1 := (hbounds (e α) hu₀K₀ w₁).1; rwa [mem_sphere_zero_iff_norm.mp hw₁S, mul_one] at h1
    have hub₁ : chartFinsler (k + 1) F α y w₁ ≤ (1 + θ) * chartFinsler (k + 1) F α (e α) w₁ := by
      linarith [hdiff.2, (div_le_iff₀ h1θ_pos).mpr ((mul_le_mul_of_nonneg_left hc₁_le hθ.le).trans
        (le_mul_of_one_le_right (mul_nonneg hθ.le (hF0.nonneg w₁)) (by linarith)))]
    have hlb₁ : chartFinsler (k + 1) F α (e α) w₁ ≤ (1 + θ) * chartFinsler (k + 1) F α y w₁ := by
      have hmul_lt := mul_lt_mul_of_pos_left hdiff.1 h1θ_pos
      have hsimp : (1 + θ) * -(θ * c₁ / (1 + θ)) = -(θ * c₁) := by field_simp [h1θ_pos.ne']
      rw [hsimp] at hmul_lt; linarith [mul_le_mul_of_nonneg_left hc₁_le hθ.le]
    have hw_eq : w = ‖w‖ • w₁ := by simp [w₁, smul_smul, hwn.ne']
    rw [hw_eq, hFy.smul_pos hwn, hF0.smul_pos hwn]; exact ⟨by nlinarith, by nlinarith⟩
private theorem measureReal_compl_prob {M : Type*} [MeasurableSpace M] (𝔪 : Measure M)
    [IsProbabilityMeasure 𝔪] {s : Set M} (hs : MeasurableSet s) : 𝔪.real sᶜ = 1 - 𝔪.real s := by
  simp [Measure.real, measure_compl hs (measure_ne_top 𝔪 s),
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top]
section ExponentialConcentration
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
private theorem exists_contMDiff_approx_irrevLipschitz [T2Space M] [CompactSpace M]
    [IsManifold (𝓡 n) ∞ M] {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F)
    {f : M → ℝ} (hf_cont : Continuous f) {L : ℝ} (hL : 0 < L)
    (hf_lip : IsIrrevLipschitz (finslerDist n F) L f) {W U : Bool → Set M}
    (hU_open : ∀ i, IsOpen (U i)) (hcl : ∀ i, closure (W i) ⊆ U i) {c : Bool → ℝ}
    (hf_const : ∀ i, ∀ x ∈ U i, f x = c i) {η : ℝ} (hη : 0 < η) :
    ∃ u : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u ∧ (∀ i, ∀ x ∈ W i, u x = c i) ∧
      ∀ x : M, finslerCoMetric F x (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) u x) ≤ (1 + η) * L + η := by
  classical
  cases n with
  | zero =>
    have hsmooth : ContMDiff (𝓡 0) 𝓘(ℝ, ℝ) ∞ f := fun x₀ ↦ by
      let e := chartAt (EuclideanSpace ℝ (Fin 0)) x₀
      refine (contMDiffAt_const (c := f x₀)).congr_of_eventuallyEq ?_
      filter_upwards [e.open_source.mem_nhds (mem_chart_source _ x₀)] with x hx
      exact congrArg f (e.injOn hx (mem_chart_source _ x₀) (Subsingleton.elim _ _))
    refine ⟨f, hsmooth, fun i x hx ↦ hf_const i x (hcl i (subset_closure hx)), fun x ↦ ?_⟩
    rw [mfderiv_real_eq_mvfderiv]
    refine finslerCoMetric_le_of_forall (hF.isTangentMinkowskiNorm x) (by positivity) fun v ↦ ?_
    have hv0 : v = 0 := (tangentSpaceCastModel (𝓡 0) x).injective (Subsingleton.elim _ _)
    rw [hv0, map_zero, (hF.isTangentMinkowskiNorm x).map_zero, mul_zero]
  | succ k =>
    by_cases hM_empty : IsEmpty M
    · exact ⟨f, fun x ↦ (hM_empty.false x).elim, fun _ x _ ↦ (hM_empty.false x).elim,
        fun x ↦ (hM_empty.false x).elim⟩
    have : Nonempty M := not_isEmpty_iff.mp hM_empty
    let E := EuclideanSpace ℝ (Fin (k + 1)); let θ := min (1 / 3 : ℝ) (η / 3)
    have hθ_pos : 0 < θ := lt_min (by norm_num) (by positivity)
    have hθ_sq : (1 + θ) ^ 2 ≤ 1 + η := by
      nlinarith [min_le_left (1 / 3 : ℝ) (η / 3), min_le_right (1 / 3 : ℝ) (η / 3)]
    choose r hr_pos hr_tgt hr_cmp using fun α : M ↦ exists_local_chartFinsler_freeze hF α hθ_pos
    let ec := fun α : M ↦ extChartAt (𝓡 (k + 1)) α
    have hβ_ex : ∀ α : M, ∃ β : M → ℝ, ContMDiff (𝓡 (k + 1)) 𝓘(ℝ, ℝ) ∞ β ∧ (∀ x, 0 ≤ β x) ∧
        tsupport β ⊆ (ec α).symm '' closedBall (ec α α) (r α) ∧
        ∀ x ∈ (ec α).source ∩ ec α ⁻¹' ball (ec α α) (r α / 2), β x = 1 := fun α ↦ by
      let e := ec α
      let b : ContDiffBump (e α) := ⟨r α / 2, r α, half_pos (hr_pos α), half_lt_self (hr_pos α)⟩
      have hr_sub := (closedBall_subset_closedBall (by linarith [hr_pos α])).trans (hr_tgt α)
      have hts : tsupport (b : E → ℝ) ⊆ e.target := by rw [b.tsupport_eq]; exact hr_sub
      obtain ⟨β, hβ_sm, _, hβ_supp, hβ_eq⟩ :=
        TauCeti.Manifold.exists_contMDiff_comp_extChartAt_symm_eq
          (b.contDiff (n := (⊤ : ℕ∞))) b.hasCompactSupport hts
      rw [b.tsupport_eq] at hβ_supp; refine ⟨β, hβ_sm, fun x ↦ ?_, hβ_supp, fun x hx ↦ ?_⟩
      · by_cases hx : x ∈ tsupport β
        · obtain ⟨y, hy, rfl⟩ := hβ_supp hx; rw [hβ_eq y (hr_sub hy)]; exact b.nonneg
        · rw [image_eq_zero_of_notMem_tsupport hx]
      · have h1 := hβ_eq (e x) (e.map_source hx.1); rw [e.left_inv hx.1] at h1
        exact h1.trans (b.one_of_mem_closedBall (ball_subset_closedBall hx.2))
    choose β hβ_sm hβ_nn hβ_supp hβ_one using hβ_ex
    let V : M → Set M := fun α ↦ (ec α).source ∩ ec α ⁻¹' ball (ec α α) (r α / 2)
    obtain ⟨t, ht_cover⟩ := isCompact_univ.elim_finite_subcover V
      (fun α ↦ (continuousOn_extChartAt α).isOpen_inter_preimage
        (isOpen_extChartAt_source α) isOpen_ball)
      fun α _ ↦ mem_iUnion.mpr ⟨α, mem_extChartAt_source α, mem_ball_self (half_pos (hr_pos α))⟩
    let S_sum : M → ℝ := fun x ↦ ∑ γ ∈ t, β γ x
    have hS_sm : ContMDiff (𝓡 (k + 1)) 𝓘(ℝ, ℝ) ∞ S_sum := ContMDiff.sum fun γ _ ↦ hβ_sm γ
    have hS_ge_one : ∀ x : M, 1 ≤ S_sum x := fun x ↦ by
      obtain ⟨γ, hγt, hxV⟩ := mem_iUnion₂.mp (ht_cover (mem_univ x))
      exact (hβ_one γ x hxV).symm.trans_le (Finset.single_le_sum (fun α _ ↦ hβ_nn α x) hγt)
    let ψ : M → M → ℝ := fun α x ↦ β α x * (S_sum x)⁻¹
    have hψ_sm : ∀ α, ContMDiff (𝓡 (k + 1)) 𝓘(ℝ, ℝ) ∞ (ψ α) := fun α ↦ (hβ_sm α).mul fun x ↦
      ((contDiffAt_inv ℝ (lt_of_lt_of_le zero_lt_one (hS_ge_one x)).ne').contMDiffAt).comp x
        (hS_sm x)
    have hψ_nn : ∀ α x, 0 ≤ ψ α x := fun α x ↦
      mul_nonneg (hβ_nn α x) (inv_nonneg.mpr (zero_le_one.trans (hS_ge_one x)))
    have hψ_sum : ∀ x, ∑ α ∈ t, ψ α x = 1 := fun x ↦ by
      simp only [ψ, ← Finset.sum_mul]
      exact mul_inv_cancel₀ (zero_lt_one.trans_le (hS_ge_one x)).ne'
    have hψ_supp : ∀ α, tsupport (ψ α) ⊆ (ec α).symm '' closedBall (ec α α) (r α) :=
      fun α ↦ tsupport_mul_subset_left.trans (hβ_supp α)
    have hψ_deriv_sum : ∀ (x : M) (v : TangentSpace (𝓡 (k + 1)) x),
        ∑ α ∈ t, mvfderiv (𝓡 (k + 1)) (ψ α) x v = 0 := fun x v ↦ by
      have h1 : mvfderiv (𝓡 (k + 1)) (fun y ↦ ∑ α ∈ t, ψ α y) x =
          ∑ α ∈ t, mvfderiv (𝓡 (k + 1)) (ψ α) x :=
        TauCeti.mvfderiv_fun_sum fun α _ ↦ (hψ_sm α).mdifferentiable (by simp) x
      rw [funext hψ_sum, mvfderiv_const] at h1; simpa using DFunLike.congr_fun h1.symm v
    let Φ_co : M → M → ℝ := fun α x ↦
      max (finslerCoMetric F x (mfderiv (𝓡 (k + 1)) 𝓘(ℝ, ℝ) (ψ α) x))
        (finslerCoMetric F x (mfderiv (𝓡 (k + 1)) 𝓘(ℝ, ℝ) (-ψ α) x))
    have hΦ_cont : ∀ α, Continuous (Φ_co α) := fun α ↦
      (continuous_finslerCoMetric_mfderiv hF ((hψ_sm α).of_le (by simp))).max
        (continuous_finslerCoMetric_mfderiv hF ((hψ_sm α).neg.of_le (by simp)))
    let B_ψ : ℝ := 1 + ∑ α ∈ t, sSup (Φ_co α '' univ)
    have hB_ψ_pos : 0 < B_ψ := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun α _ ↦
      Real.sSup_nonneg (by rintro _ ⟨x, _, rfl⟩; dsimp only [Φ_co]; exact
        (finslerCoMetric_nonneg (hF.isTangentMinkowskiNorm x) _).trans (le_max_left _ _)))
    have hψ_abs_sum : ∀ (x : M) (v : TangentSpace (𝓡 (k + 1)) x),
        ∑ α ∈ t, |mvfderiv (𝓡 (k + 1)) (ψ α) x v| ≤ B_ψ * F x v := fun x v ↦ by
      have hFx_nn := (hF.isTangentMinkowskiNorm x).nonneg v
      have hpt : ∀ α ∈ t, |mvfderiv (𝓡 (k + 1)) (ψ α) x v| ≤ sSup (Φ_co α '' univ) * F x v :=
        fun α _ ↦ by
          have hle : Φ_co α x ≤ sSup (Φ_co α '' univ) :=
            le_csSup (isCompact_univ.bddAbove_image (hΦ_cont α).continuousOn) ⟨x, mem_univ x, rfl⟩
          have hpos : mvfderiv (𝓡 (k + 1)) (ψ α) x v ≤ Φ_co α x * F x v := by
            have h1 := apply_le_finslerCoMetric_mul (hF.isTangentMinkowskiNorm x)
              (mvfderiv (𝓡 (k + 1)) (ψ α) x) v
            rw [← mfderiv_real_eq_mvfderiv] at h1
            exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hFx_nn)
          have hneg : -mvfderiv (𝓡 (k + 1)) (ψ α) x v ≤ Φ_co α x * F x v := by
            have h1 : -mvfderiv (𝓡 (k + 1)) (ψ α) x v ≤
                finslerCoMetric F x (mvfderiv (𝓡 (k + 1)) (-ψ α) x) * F x v := by
              simpa [mvfderiv_neg] using apply_le_finslerCoMetric_mul
                (hF.isTangentMinkowskiNorm x) (mvfderiv (𝓡 (k + 1)) (-ψ α) x) v
            rw [← mfderiv_real_eq_mvfderiv] at h1
            exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hFx_nn)
          exact (abs_le.mpr ⟨by linarith, hpos⟩).trans (mul_le_mul_of_nonneg_right hle hFx_nn)
      exact (Finset.sum_le_sum hpt).trans ((Finset.sum_mul _ _ _).symm.trans_le
        (mul_le_mul_of_nonneg_right (by dsimp [B_ψ]; linarith) hFx_nn))
    have hg_ex : ∀ α : M, ∃ g_hat : M → ℝ, ContMDiff (𝓡 (k + 1)) 𝓘(ℝ, ℝ) ∞ g_hat ∧
        (∀ x ∈ tsupport (ψ α), |g_hat x - f x| ≤ η / (2 * B_ψ)) ∧
        (∀ i, ∀ x ∈ tsupport (ψ α) ∩ closure (W i), g_hat x = c i) ∧
        ∀ x ∈ tsupport (ψ α), ∀ v : TangentSpace (𝓡 (k + 1)) x,
          mvfderiv (𝓡 (k + 1)) g_hat x v ≤ (1 + η) * L * F x v := fun α ↦ by
      let e := ec α; let triv := trivializationAt E (TangentSpace (𝓡 (k + 1))) α
      let N : E → ℝ := chartFinsler (k + 1) F α (e α)
      have hN_mink : IsMinkowskiNorm N := (isMinkowskiNorm_chartFinsler_iff F α
        (mem_extChartAt_target α)).mpr (hF.isTangentMinkowskiNorm _)
      let K₂ : Set E := closedBall (e α) (2 * r α); have hK₂_sub : K₂ ⊆ e.target :=
        (closedBall_subset_closedBall (by linarith [hr_pos α])).trans (hr_tgt α)
      have hf_K₂ : ContinuousOn (f ∘ e.symm) K₂ :=
        hf_cont.comp_continuousOn ((continuousOn_extChartAt_symm α).mono hK₂_sub)
      let h_loc : E → ℝ := K₂.indicator (f ∘ e.symm); have hh_int : Integrable h_loc volume :=
        (integrable_indicator_iff measurableSet_closedBall).mpr
          (hf_K₂.integrableOn_compact (isCompact_closedBall _ _))
      have hh_ball : ∀ y ∈ ball (e α) (2 * r α), h_loc y = f (e.symm y) :=
        fun y hy ↦ Set.indicator_of_mem (ball_subset_closedBall hy) _
      obtain ⟨δ_u, hδ_u, huc_h⟩ := Metric.uniformContinuousOn_iff.mp
        ((isCompact_closedBall (e α) (2 * r α)).uniformContinuousOn_of_continuous hf_K₂)
        (η / (2 * B_ψ)) (by positivity)
      have hthick : ∀ i : Bool, ∃ δ_W : ℝ, 0 < δ_W ∧
          ∀ x ∈ tsupport (ψ α) ∩ closure (W i), ∀ z ∈ ball (e x) δ_W, e.symm z ∈ U i := fun i ↦ by
        let S_W := tsupport (ψ α) ∩ closure (W i)
        have hS_comp : IsCompact S_W := isCompact_univ.of_isClosed_subset
          ((isClosed_tsupport _).inter isClosed_closure) (subset_univ _)
        have hS_src : S_W ⊆ e.source := fun x hx ↦ by
          obtain ⟨y, hy, rfl⟩ := hψ_supp α hx.1
          exact e.map_target ((closedBall_subset_closedBall (by linarith [hr_pos α])).trans
            (hr_tgt α) hy)
        let O_W := e.target ∩ e.symm ⁻¹' U i
        have hOW_open : IsOpen O_W := (continuousOn_extChartAt_symm α).isOpen_inter_preimage
          (isOpen_extChartAt_target α) (hU_open i)
        have hKW_sub : e '' S_W ⊆ O_W := by
          rintro _ ⟨x, hx, rfl⟩; exact ⟨e.map_source (hS_src hx),
            by rw [mem_preimage, e.left_inv (hS_src hx)]; exact hcl i hx.2⟩
        have hK_img := hS_comp.image_of_continuousOn ((continuousOn_extChartAt α).mono hS_src)
        obtain ⟨δ_W, hδ_W, hth⟩ := hK_img.exists_thickening_subset_open hOW_open hKW_sub
        exact ⟨δ_W, hδ_W, fun x hx z hz ↦
          (hth (mem_thickening_iff.mpr ⟨e x, ⟨x, hx, rfl⟩, hz⟩)).2⟩
      choose δ_W hδ_W hth_W using hthick
      let s₀ := min (min (r α / 4) δ_u) (min (δ_W true) (δ_W false)); have hs₀ : 0 < s₀ :=
        lt_min (lt_min (div_pos (hr_pos α) (by norm_num)) hδ_u) (lt_min (hδ_W true) (hδ_W false))
      have hs₀_W : ∀ i : Bool, s₀ ≤ δ_W i := Bool.rec
        ((min_le_right _ _).trans (min_le_right _ _)) ((min_le_right _ _).trans (min_le_left _ _))
      let φ : ContDiffBump (0 : E) := ⟨s₀ / 2, s₀, half_pos hs₀, half_lt_self hs₀⟩
      let g_loc : E → ℝ := (φ.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h_loc
      have hg_cd : ContDiff ℝ ∞ g_loc :=
        φ.hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
          (φ.contDiff_normed (n := (⊤ : ℕ∞))) hh_int.locallyIntegrable
      let χ : ContDiffBump (e α) :=
        ⟨5 * r α / 4, 3 * r α / 2, by linarith [hr_pos α], by linarith [hr_pos α]⟩
      let w_loc : E → ℝ := fun y ↦ χ y * g_loc y; have hw_ts : tsupport w_loc ⊆ e.target := by
        refine (tsupport_mul_subset_left.trans ?_).trans (hr_tgt α); rw [χ.tsupport_eq]
        exact closedBall_subset_closedBall (by dsimp [χ]; linarith [hr_pos α])
      obtain ⟨g_hat, hg_hat_sm, _, _, hg_hat_eq⟩ :=
        TauCeti.Manifold.exists_contMDiff_comp_extChartAt_symm_eq
          ((χ.contDiff (n := (⊤ : ℕ∞))).mul hg_cd) χ.hasCompactSupport.mul_right hw_ts
      have hg_hat_on_r : ∀ x ∈ tsupport (ψ α),
          e x ∈ closedBall (e α) (r α) ∧ x ∈ e.source ∧ g_hat x = g_loc (e x) := fun x hx ↦ by
        obtain ⟨y, hy, rfl⟩ := hψ_supp α hx
        have hy_tgt := (closedBall_subset_closedBall (by linarith [hr_pos α])).trans (hr_tgt α) hy
        have hey : e (e.symm y) = y := e.right_inv hy_tgt
        refine ⟨hey.symm ▸ hy, e.map_target hy_tgt, ?_⟩
        rw [hg_hat_eq y hy_tgt, hey, χ.one_of_mem_closedBall
          (closedBall_subset_closedBall (by dsimp [χ]; linarith [hr_pos α]) hy), one_mul]
      have hz_mem_2r : ∀ {x : M} {z : E}, e x ∈ closedBall (e α) (r α) →
          z ∈ ball (e x) φ.rOut → z ∈ ball (e α) (2 * r α) := fun {x z} hy_r hz ↦
        mem_ball.mpr (by
          have := lt_of_lt_of_le (mem_ball.mp hz) ((min_le_left _ _).trans (min_le_left _ _))
          linarith [dist_triangle z (e x) (e α), mem_closedBall.mp hy_r, hr_pos α])
      refine ⟨g_hat, hg_hat_sm, fun x hx ↦ ?_, fun i x hx ↦ ?_, fun x hx v ↦ ?_⟩
      · obtain ⟨hy_r, hx_src, hgh⟩ := hg_hat_on_r x hx
        have hy_2r : e x ∈ ball (e α) (2 * r α) :=
          lt_of_le_of_lt (mem_closedBall.mp hy_r) (by linarith [hr_pos α])
        rw [hgh, show f x = h_loc (e x) by rw [hh_ball (e x) hy_2r, e.left_inv hx_src],
          ← Real.dist_eq]
        refine φ.dist_normed_convolution_le hh_int.aestronglyMeasurable fun z hz ↦ ?_
        have hz_2r := hz_mem_2r hy_r hz; rw [hh_ball z hz_2r, hh_ball (e x) hy_2r]
        exact (huc_h z (ball_subset_closedBall hz_2r) (e x) (ball_subset_closedBall hy_2r)
          (lt_of_lt_of_le hz ((min_le_left _ _).trans (min_le_right _ _)))).le
      · obtain ⟨hy_r, _, hgh⟩ := hg_hat_on_r x hx.1; rw [hgh]
        have hconst : ∀ z ∈ ball (e x) φ.rOut, h_loc z = c i := fun z hz ↦ by
          rw [hh_ball z (hz_mem_2r hy_r hz),
            hf_const i _ (hth_W i x hx z (ball_subset_ball (hs₀_W i) hz))]
        have hx_c : h_loc (e x) = c i := hconst (e x) (mem_ball_self φ.rOut_pos)
        exact (φ.normed_convolution_eq_right fun z hz ↦ (hconst z hz).trans hx_c.symm).trans hx_c
      · obtain ⟨hy_r, hx_src, _⟩ := hg_hat_on_r x hx
        have hx_chart : x ∈ (chartAt E α).source := by rwa [extChartAt_source] at hx_src
        set w := (triv ⟨x, v⟩).2
        have hmv_eq : mvfderiv (𝓡 (k + 1)) g_hat x v = fderiv ℝ (g_hat ∘ e.symm) (e x) w := by
          rw [← triv.symm_apply_apply_mk hx_chart v, mvfderiv_comp_symm_eq_fderiv hx_chart
            (hg_hat_sm.mdifferentiable (by simp) x) w]
        have hev_g : g_hat ∘ e.symm =ᶠ[𝓝 (e x)] g_loc := by
          filter_upwards [isOpen_ball.mem_nhds
            (lt_of_le_of_lt (mem_closedBall.mp hy_r) (by linarith [hr_pos α]) :
              e x ∈ ball (e α) (5 * r α / 4))] with z hz
          have hzt : z ∈ e.target := hK₂_sub (closedBall_subset_closedBall
            (by linarith [hr_pos α]) (ball_subset_closedBall hz))
          dsimp only [Function.comp_apply]
          rw [hg_hat_eq z hzt, χ.one_of_mem_closedBall (ball_subset_closedBall hz), one_mul]
        rw [hmv_eq, hev_g.fderiv_eq]
        have hfderiv_le : fderiv ℝ g_loc (e x) w ≤ L * (1 + θ) * N w := by
          refine φ.hasCompactSupport_normed.fderiv_convolution_left_apply_le
            (φ.contDiff_normed (n := 1)) φ.nonneg_normed φ.integral_normed
            hh_int.locallyIntegrable ?_
          filter_upwards [nhdsWithin_le_nhds
            ((isOpen_lt (continuous_id.mul continuous_const) continuous_const).mem_nhds
              (by simp [hr_pos α] : (0 : ℝ) * ‖w‖ < r α / 4)), self_mem_nhdsWithin]
            with s hs_norm (hs_pos : 0 < s) z hz_supp
          rw [φ.support_normed_eq] at hz_supp
          have hz_lt : ‖z‖ < r α / 4 := lt_of_lt_of_le (mem_ball_zero_iff.mp hz_supp)
            ((min_le_left _ _).trans (min_le_left _ _))
          have hex_norm : ‖e x - e α‖ ≤ r α := mem_closedBall_iff_norm.mp hy_r
          let p₁ := e x - z; let p₂ := e x - z + s • w
          have htri2 : ‖e x - z - e α‖ ≤ ‖e x - e α‖ + ‖z‖ := by
            simpa [sub_right_comm] using norm_sub_le (e x - e α) z
          have hp₁_ball : p₁ ∈ ball (e α) (2 * r α) :=
            mem_ball_iff_norm.mpr (by dsimp only [p₁]; linarith [hr_pos α])
          have hp₂_ball : p₂ ∈ ball (e α) (2 * r α) := mem_ball_iff_norm.mpr (by
            have hsw : ‖s • w‖ < r α / 4 := by rwa [norm_smul, Real.norm_of_nonneg hs_pos.le]
            have htri1 : ‖e x - z + s • w - e α‖ ≤ ‖e x - z - e α‖ + ‖s • w‖ := by
              simpa [add_sub_right_comm] using norm_add_le (e x - z - e α) (s • w)
            dsimp only [p₂]; linarith [hr_pos α])
          rw [hh_ball p₂ hp₂_ball, hh_ball p₁ hp₁_ball]
          have hdist_le : finslerDist (k + 1) F (e.symm p₁) (e.symm p₂) ≤
              (1 + θ) * (s * N w) := by
            refine finslerDist_symm_le_of_mem_ball α
              (mul_nonneg (by positivity) (mul_nonneg hs_pos.le (hN_mink.nonneg w)))
              hK₂_sub hp₁_ball hp₂_ball fun y' hy' ↦ ?_
            have hy'_3r :=
              closedBall_subset_closedBall (by linarith [hr_pos α] : 2 * r α ≤ 3 * r α) hy'
            rw [show p₂ - p₁ = s • w by simp [p₁, p₂]]
            have hcmp := (hr_cmp α y' hy'_3r (s • w)).1
            dsimp only [N, e, ec] at hN_mink ⊢; rwa [hN_mink.smul_pos hs_pos] at hcmp
          linarith [hf_lip.sub_le (e.symm p₁) (e.symm p₂),
            mul_le_mul_of_nonneg_left hdist_le hL.le]
        have hNw_le : N w ≤ (1 + θ) * F x v := by
          have h1 :=
            (hr_cmp α (e x) (closedBall_subset_closedBall (by linarith [hr_pos α]) hy_r) w).2
          rwa [chartFinsler_extChartAt_apply F hx_chart v] at h1
        exact ((hfderiv_le.trans (mul_le_mul_of_nonneg_left hNw_le (by positivity))).trans_eq
          (by ring : L * (1 + θ) * ((1 + θ) * F x v) = (1 + θ) ^ 2 * L * F x v)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hθ_sq hL.le)
            ((hF.isTangentMinkowskiNorm x).nonneg v))
    choose g_hat hg_hat_sm hg_hat_close hg_hat_const hg_hat_deriv using hg_ex
    let u : M → ℝ := fun x ↦ ∑ α ∈ t, ψ α x * g_hat α x
    have hu_sm : ContMDiff (𝓡 (k + 1)) 𝓘(ℝ, ℝ) ∞ u :=
      ContMDiff.sum fun α _ ↦ (hψ_sm α).mul (hg_hat_sm α)
    refine ⟨u, hu_sm, fun i x hx ↦ ?_, fun x ↦ ?_⟩
    · have hterm : ∀ α ∈ t, ψ α x * g_hat α x = ψ α x * c i := fun α _ ↦ by
        by_cases h0 : ψ α x = 0
        · simp [h0]
        · rw [hg_hat_const α i x ⟨subset_tsupport _ h0, subset_closure hx⟩]
      simp only [u]; rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hψ_sum x, one_mul]
    · rw [mfderiv_real_eq_mvfderiv]
      refine finslerCoMetric_le_of_forall (hF.isTangentMinkowskiNorm x) (by positivity) fun v ↦ ?_
      have hsum_mv : mvfderiv (𝓡 (k + 1)) u x v =
          (∑ α ∈ t, ψ α x * mvfderiv (𝓡 (k + 1)) (g_hat α) x v) +
            ∑ α ∈ t, (g_hat α x - f x) * mvfderiv (𝓡 (k + 1)) (ψ α) x v := by
        have h1 : mvfderiv (𝓡 (k + 1)) u x =
            ∑ α ∈ t, mvfderiv (𝓡 (k + 1)) (fun y ↦ ψ α y * g_hat α y) x :=
          TauCeti.mvfderiv_fun_sum fun α _ ↦
            ((hψ_sm α).mul (hg_hat_sm α)).mdifferentiable (by simp) x
        have h2 := DFunLike.congr_fun h1 v; rw [FunLike.coe_sum, Finset.sum_apply] at h2
        have hprod : ∀ α ∈ t, mvfderiv (𝓡 (k + 1)) (fun y ↦ ψ α y * g_hat α y) x v =
            ψ α x * mvfderiv (𝓡 (k + 1)) (g_hat α) x v +
              g_hat α x * mvfderiv (𝓡 (k + 1)) (ψ α) x v := fun α _ ↦ by
          have hm := DFunLike.congr_fun (mvfderiv_fun_mul ((hψ_sm α).mdifferentiable (by simp) x)
            ((hg_hat_sm α).mdifferentiable (by simp) x)) v
          rwa [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul] at hm
        rw [h2, Finset.sum_congr rfl hprod, Finset.sum_add_distrib]; congr 1
        have hzero : ∑ α ∈ t, f x * mvfderiv (𝓡 (k + 1)) (ψ α) x v = 0 := by
          rw [← Finset.mul_sum, hψ_deriv_sum x v, mul_zero]
        rw [← sub_zero (∑ α ∈ t, g_hat α x * _), ← hzero, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hpart1 : ∑ α ∈ t, ψ α x * mvfderiv (𝓡 (k + 1)) (g_hat α) x v ≤
          (1 + η) * L * F x v := by
        refine (Finset.sum_le_sum fun α _ ↦
          show _ ≤ ψ α x * ((1 + η) * L * F x v) from ?_).trans_eq
          (by rw [← Finset.sum_mul, hψ_sum x, one_mul])
        by_cases h0 : ψ α x = 0
        · exact le_of_eq (by rw [h0, zero_mul, zero_mul])
        · exact mul_le_mul_of_nonneg_left (hg_hat_deriv α x (subset_tsupport _ h0) v) (hψ_nn α x)
      have hpart2 : ∑ α ∈ t, (g_hat α x - f x) * mvfderiv (𝓡 (k + 1)) (ψ α) x v ≤ η * F x v := by
        have hterm : ∀ α ∈ t, (g_hat α x - f x) * mvfderiv (𝓡 (k + 1)) (ψ α) x v ≤
            (η / (2 * B_ψ)) * |mvfderiv (𝓡 (k + 1)) (ψ α) x v| := fun α _ ↦ by
          by_cases hts : x ∈ tsupport (ψ α)
          · exact (le_abs_self _).trans ((abs_mul _ _).trans_le
              (mul_le_mul_of_nonneg_right (hg_hat_close α x hts) (abs_nonneg _)))
          · have hev0 : ψ α =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
              filter_upwards [(isClosed_tsupport (ψ α)).isOpen_compl.mem_nhds hts] with y hy
              exact image_eq_zero_of_notMem_tsupport hy
            rw [hev0.mvfderiv_eq, mvfderiv_const]; simp
        refine (((Finset.sum_le_sum hterm).trans_eq (Finset.mul_sum _ _ _).symm).trans
          (mul_le_mul_of_nonneg_left (hψ_abs_sum x v) (by positivity))).trans ?_
        rw [show (η / (2 * B_ψ)) * (B_ψ * F x v) = (η / 2) * F x v by field_simp [hB_ψ_pos.ne']]
        exact mul_le_mul_of_nonneg_right (by linarith) ((hF.isTangentMinkowskiNorm x).nonneg v)
      rw [hsum_mv]; linarith

variable [MeasurableSpace M]

/-- **Gromov–Milman Two-Set Separation Inequality.** For measurable `A, B ⊆ M` with `0 < ρ` and
`∀ x ∈ B, ∀ y ∈ A, ρ ≤ finslerDist n F x y`,
`𝔪.real B ≤ (1 - 𝔪.real A) / (1 + ρ ^ 2 * firstClosedEigenvalue n F 𝔪 * 𝔪.real A)`. -/
theorem measureReal_le_of_finslerDist_ge [T2Space M] [CompactSpace M] [PreconnectedSpace M]
    [IsManifold (𝓡 n) ∞ M] [BorelSpace M] {F : Π x : M, TangentSpace (𝓡 n) x → ℝ}
    (hF : IsFinslerStructure n F) (𝔪 : Measure M) [IsProbabilityMeasure 𝔪] {A B : Set M}
    (hA : MeasurableSet A) (hB : MeasurableSet B) {ρ : ℝ} (hρ : 0 < ρ)
    (hsep : ∀ x ∈ B, ∀ y ∈ A, ρ ≤ finslerDist n F x y) :
    𝔪.real B ≤ (1 - 𝔪.real A) / (1 + ρ ^ 2 * firstClosedEigenvalue n F 𝔪 * 𝔪.real A) := by
  set a := 𝔪.real A; set b := 𝔪.real B; set lam := firstClosedEigenvalue n F 𝔪
  have hlam_nn : 0 ≤ lam := firstClosedEigenvalue_nonneg n F 𝔪
  have ha_nn : 0 ≤ a := measureReal_nonneg; have hb_nn : 0 ≤ b := measureReal_nonneg
  have ha_le_one : a ≤ 1 := measureReal_le_one
  have hden_pos : 0 < 1 + ρ ^ 2 * lam * a := by positivity
  rcases hb_nn.eq_or_lt with hb0 | hb_pos
  · rw [← hb0]; exact div_nonneg (by linarith) hden_pos.le
  rcases ha_nn.eq_or_lt with ha0 | ha_pos
  · rw [← ha0]; simp only [sub_zero, mul_zero, add_zero, div_one]; exact measureReal_le_one
  have hA_ne : A.Nonempty := nonempty_iff_ne_empty.mpr fun hemp ↦ by simp [a, hemp] at ha_pos
  have hAB_disj : Disjoint A B := disjoint_left.mpr fun x hxA hxB ↦
    by linarith [hsep x hxB x hxA, finslerDist_self hF x]
  have hab_le_one : a + b ≤ 1 := by
    linarith [measureReal_union hAB_disj hB (μ := 𝔪), measureReal_le_one (μ := 𝔪) (s := A ∪ B)]
  have hcompl_real : 𝔪.real ((A ∪ B)ᶜ) = 1 - a - b := by
    rw [measureReal_compl_prob 𝔪 (hA.union hB), measureReal_union hAB_disj hB]; ring
  let h : M → ℝ := fun x ↦ sInf ((fun y ↦ finslerDist n F x y) '' A)
  have hbdd : ∀ x, BddBelow ((fun y ↦ finslerDist n F x y) '' A) := fun x ↦
    ⟨0, by rintro _ ⟨y, _, rfl⟩; exact finslerDist_nonneg F x y⟩
  have hh_sub : ∀ x₁ x₂ : M, h x₁ - h x₂ ≤ finslerDist n F x₁ x₂ := fun x₁ x₂ ↦ by
    suffices h x₁ - finslerDist n F x₁ x₂ ≤ h x₂ by linarith
    refine le_csInf (hA_ne.image _) ?_; rintro _ ⟨y, hy, rfl⟩
    linarith [csInf_le (hbdd x₁) ⟨y, hy, rfl⟩, finslerDist_triangle hF x₁ x₂ y]
  have hh_cont : Continuous h := by
    rw [continuous_iff_continuousAt]; intro x₀; refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    have hc₁ : Continuous fun x ↦ finslerDist n F x x₀ :=
      (continuous_finslerDist hF).comp (continuous_id.prodMk continuous_const)
    have hc₂ : Continuous fun x ↦ finslerDist n F x₀ x :=
      (continuous_finslerDist hF).comp (continuous_const.prodMk continuous_id)
    filter_upwards [(isOpen_lt hc₁ continuous_const).mem_nhds
        (by simpa [finslerDist_self hF] using hε), (isOpen_lt hc₂ continuous_const).mem_nhds
        (by simpa [finslerDist_self hF] using hε)] with x hx₁ hx₂; rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hh_sub x₀ x, hx₂], by linarith [hh_sub x x₀, hx₁]⟩
  have hh_A : ∀ x ∈ A, h x = 0 := fun x hx ↦
    le_antisymm (csInf_le (hbdd x) ⟨x, hx, finslerDist_self hF x⟩)
      (Real.sInf_nonneg <| by rintro _ ⟨y, _, rfl⟩; exact finslerDist_nonneg F x y)
  have hh_B : ∀ x ∈ B, ρ ≤ h x := fun x hx ↦
    le_csInf (hA_ne.image _) <| by rintro _ ⟨y, hy, rfl⟩; exact hsep x hx y hy
  have hδ_step : ∀ δ ∈ Ioo (0 : ℝ) (ρ / 3),
      (ρ - 2 * δ) ^ 2 * lam ≤ (1 / a + 1 / b) * (1 - a - b) := fun δ ⟨hδ_pos, hδ_lt⟩ ↦ by
    have hR_pos : 0 < ρ - 2 * δ := by linarith
    have hsum_ab_pos : 0 < 1 / a + 1 / b := by positivity
    let L_δ := (1 / (ρ - 2 * δ)) * (1 / a + 1 / b); have hL_pos : 0 < L_δ := by positivity
    let g_δ : M → ℝ := fun x ↦ min (max (h x - δ) 0) (ρ - 2 * δ)
    let f_δ : M → ℝ := fun x ↦ 1 / a - L_δ * g_δ x
    have hf_cont : Continuous f_δ := continuous_const.sub (continuous_const.mul
      (((hh_cont.sub continuous_const).max continuous_const).min continuous_const))
    have hf_lip : IsIrrevLipschitz (finslerDist n F) L_δ f_δ := by
      rw [isIrrevLipschitz_iff]; intro x₁ x₂
      have hg_diff : g_δ x₁ - g_δ x₂ ≤ max (h x₁ - h x₂) 0 := by
        simp only [g_δ, min_def, max_def]; split_ifs <;> linarith
      have hmul := mul_le_mul_of_nonneg_left (hg_diff.trans
        (max_le (hh_sub x₁ x₂) (finslerDist_nonneg F x₁ x₂))) hL_pos.le
      dsimp only [f_δ]; linarith
    let W : Bool → Set M | true => {x | h x < 2 * δ / 3} | false => {x | ρ - 2 * δ / 3 < h x}
    let U : Bool → Set M | true => {x | h x < δ} | false => {x | ρ - δ < h x}
    let c_val : Bool → ℝ | true => 1 / a | false => -1 / b
    have hW_open : ∀ i, IsOpen (W i) := Bool.rec (isOpen_lt continuous_const hh_cont)
      (isOpen_lt hh_cont continuous_const)
    have hU_open : ∀ i, IsOpen (U i) := Bool.rec (isOpen_lt continuous_const hh_cont)
      (isOpen_lt hh_cont continuous_const)
    have hcl : ∀ i, closure (W i) ⊆ U i := Bool.rec
      ((closure_minimal (fun _ hx ↦ le_of_lt hx) (isClosed_le continuous_const hh_cont)).trans
        fun _ (hx : ρ - 2 * δ / 3 ≤ h _) ↦ by change ρ - δ < h _; linarith)
      ((closure_minimal (fun _ hx ↦ le_of_lt hx) (isClosed_le hh_cont continuous_const)).trans
        fun _ (hx : h _ ≤ 2 * δ / 3) ↦ by change h _ < δ; linarith)
    have hf_U : ∀ i, ∀ x ∈ U i, f_δ x = c_val i
      | true, x, (hx : h x < δ) => by
        dsimp only [f_δ, g_δ, c_val]
        rw [max_eq_right (by linarith), min_eq_left hR_pos.le, mul_zero, sub_zero]
      | false, x, (hx : ρ - δ < h x) => by
        dsimp only [f_δ, g_δ, L_δ, c_val]
        rw [max_eq_left (by linarith), min_eq_right (by linarith)]
        field_simp [hR_pos.ne', ha_pos.ne', hb_pos.ne']; ring
    have hη_step : ∀ η > (0 : ℝ),
        lam * (1 / a + 1 / b) ≤ ((1 + η) * L_δ + η) ^ 2 * (1 - a - b) := fun η hη ↦ by
      obtain ⟨u, hu, hu_W, hu_co⟩ := exists_contMDiff_approx_irrevLipschitz hF hf_cont
        hL_pos hf_lip hU_open hcl hf_U hη
      have hu_A : ∀ x ∈ A, u x = 1 / a := fun x hx ↦
        hu_W true x (by change h x < 2 * δ / 3; rw [hh_A x hx]; positivity)
      have hu_B : ∀ x ∈ B, u x = -1 / b := fun x hx ↦
        hu_W false x (by change ρ - 2 * δ / 3 < h x; linarith [hh_B x hx])
      have hvar_lb : 1 / a + 1 / b ≤ finslerVariance 𝔪 u := by
        rw [finslerVariance_def]; refine le_ciInf fun c ↦ ?_
        have hu_int : Integrable (fun x ↦ |u x - c| ^ 2) 𝔪 :=
          integrable_of_cont (((hu.continuous.sub continuous_const).abs.pow 2))
        have hAB_le : (1 / a - c) ^ 2 * a + (-1 / b - c) ^ 2 * b ≤ ∫ x, |u x - c| ^ 2 ∂𝔪 := by
          have h1 :=
            (setIntegral_union hAB_disj hB hu_int.integrableOn hu_int.integrableOn).symm.trans_le
              (setIntegral_le_integral hu_int (Eventually.of_forall fun _ ↦ sq_nonneg _))
          rwa [setIntegral_congr_fun hA fun x hx ↦ by rw [hu_A x hx, sq_abs], setIntegral_const,
            setIntegral_congr_fun hB fun x hx ↦ by rw [hu_B x hx, sq_abs], setIntegral_const,
            smul_eq_mul, smul_eq_mul, mul_comm a, mul_comm b] at h1
        have halg : (1 / a - c) ^ 2 * a + (-1 / b - c) ^ 2 * b - (1 / a + 1 / b) =
            (a + b) * c ^ 2 := by field_simp [ha_pos.ne', hb_pos.ne']; ring
        linarith [mul_nonneg (add_nonneg ha_pos.le hb_pos.le) (sq_nonneg c)]
      have henergy_ub : finslerDirichletEnergy n F 𝔪 u ≤
          ((1 + η) * L_δ + η) ^ 2 * (1 - a - b) := by
        let φ_e : M → ℝ := fun x ↦ (finslerCoMetric F x (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) u x)) ^ 2
        have hφ_int : Integrable φ_e 𝔪 :=
          integrable_of_cont ((continuous_finslerCoMetric_mfderiv hF (hu.of_le (by simp))).pow 2)
        have hφ_zero : ∀ x ∈ A ∪ B, φ_e x = 0 := by
          have hzero_on : ∀ (i : Bool), ∀ x ∈ W i, φ_e x = 0 := fun i x hxW ↦ by
            have hev : u =ᶠ[𝓝 x] fun _ ↦ c_val i :=
              eventually_of_mem ((hW_open i).mem_nhds hxW) (hu_W i)
            dsimp only [φ_e]; rw [mfderiv_real_eq_mvfderiv, hev.mvfderiv_eq, mvfderiv_const,
              finslerCoMetric_zero, zero_pow two_ne_zero]
          rintro x (hxA | hxB)
          · exact hzero_on true x (by change h x < 2 * δ / 3; rw [hh_A x hxA]; positivity)
          · exact hzero_on false x (by change ρ - 2 * δ / 3 < h x; linarith [hh_B x hxB])
        rw [finslerDirichletEnergy_def]; change ∫ x, φ_e x ∂𝔪 ≤ _
        rw [← integral_add_compl (hA.union hB) hφ_int,
          setIntegral_eq_zero_of_forall_eq_zero hφ_zero, zero_add]
        refine (setIntegral_mono_on hφ_int.integrableOn (integrableOn_const (measure_ne_top 𝔪 _))
          (hA.union hB).compl fun x _ ↦ pow_le_pow_left₀
            (finslerCoMetric_nonneg (hF.isTangentMinkowskiNorm x) _) (hu_co x) 2).trans_eq ?_
        rw [setIntegral_const, smul_eq_mul, mul_comm, hcompl_real]
      exact (mul_le_mul_of_nonneg_left hvar_lb hlam_nn).trans
        ((firstClosedEigenvalue_mul_finslerVariance_le n F 𝔪 hu).trans henergy_ub)
    have hη_cont : Continuous fun η : ℝ ↦ ((1 + η) * L_δ + η) ^ 2 * (1 - a - b) := by fun_prop
    have hη_lim : Tendsto (fun η : ℝ ↦ ((1 + η) * L_δ + η) ^ 2 * (1 - a - b))
        (𝓝[>] 0) (𝓝 (L_δ ^ 2 * (1 - a - b))) := by
      simpa using (hη_cont.tendsto 0).mono_left nhdsWithin_le_nhds
    have hL_bound := ge_of_tendsto hη_lim (eventually_of_mem self_mem_nhdsWithin hη_step)
    have hmul_R := mul_le_mul_of_nonneg_left hL_bound (sq_nonneg (ρ - 2 * δ))
    have hrhs : (ρ - 2 * δ) ^ 2 * (L_δ ^ 2 * (1 - a - b)) =
        ((1 / a + 1 / b) * (1 - a - b)) * (1 / a + 1 / b) := by
      dsimp only [L_δ]; field_simp [hR_pos.ne']
    rw [hrhs] at hmul_R; exact le_of_mul_le_mul_right (by linarith) hsum_ab_pos
  have hδ_cont : Continuous fun δ : ℝ ↦ (ρ - 2 * δ) ^ 2 * lam := by fun_prop
  have hδ_lim : Tendsto (fun δ : ℝ ↦ (ρ - 2 * δ) ^ 2 * lam) (𝓝[>] 0) (𝓝 (ρ ^ 2 * lam)) := by
    simpa using (hδ_cont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hmain := le_of_tendsto hδ_lim
    (eventually_of_mem (Ioo_mem_nhdsGT (div_pos hρ (by norm_num))) hδ_step)
  rw [le_div_iff₀ hden_pos]
  have hmul_ab := mul_le_mul_of_nonneg_right hmain (mul_pos ha_pos hb_pos).le
  have hrhs_ab : (1 / a + 1 / b) * (1 - a - b) * (a * b) = (a + b) * (1 - a - b) := by
    field_simp [ha_pos.ne', hb_pos.ne']; ring
  rw [hrhs_ab] at hmul_ab
  nlinarith [mul_le_mul_of_nonneg_right hab_le_one (by linarith : 0 ≤ 1 - a - b)]

/-- **Backward-Thickening Exponential Concentration Bound** (Theorem 6.1, `arXiv:2512.00703v1`,
L724–743): for measurable `A ⊆ M` with `1 / 2 ≤ 𝔪.real A` and `0 < r`,
`1 - 𝔪.real (backwardThickening (finslerDist n F) A r) ≤ exp (-r * √(λ₁(M)) * (log 2 / √2))`. -/
theorem one_sub_measureReal_backwardThickening_finslerDist_le_exp [T2Space M] [CompactSpace M]
    [PreconnectedSpace M] [IsManifold (𝓡 n) ∞ M] [BorelSpace M]
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F) (𝔪 : Measure M)
    [IsProbabilityMeasure 𝔪] {A : Set M} (hA : MeasurableSet A) (hμA : (1 / 2 : ℝ) ≤ 𝔪.real A)
    {r : ℝ} (hr : 0 < r) : 1 - 𝔪.real (backwardThickening (finslerDist n F) A r) ≤
      Real.exp (-r * Real.sqrt (firstClosedEigenvalue n F 𝔪) * (Real.log 2 / Real.sqrt 2)) := by
  set d := finslerDist n F; set lam := firstClosedEigenvalue n F 𝔪
  have hd : IsIrreversibleMetric d := isIrreversibleMetric_finslerDist hF
  rcases (firstClosedEigenvalue_nonneg n F 𝔪).eq_or_lt with hlam0 | hlam_pos
  · rw [show lam = 0 from hlam0.symm, Real.sqrt_zero, mul_zero, zero_mul, Real.exp_zero]
    linarith [measureReal_nonneg (μ := 𝔪) (s := backwardThickening d A r)]
  · let ε := Real.sqrt (2 / lam); have hε : 0 < ε := Real.sqrt_pos.mpr (by positivity)
    have hε_sq : ε ^ 2 * lam = 2 := by
      dsimp only [ε]; rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ hlam_pos.ne']
    let seq : ℕ → Set M := fun i ↦ Nat.rec A (fun _ s ↦ backwardThickening d s ε) i
    have hseq_iter : ∀ i : ℕ, MeasurableSet (seq i) ∧ (1 / 2 : ℝ) ≤ 𝔪.real (seq i) ∧
        1 - 𝔪.real (seq i) ≤ (1 / 2 : ℝ) ^ (i + 1) := fun i ↦ by
      induction i with
      | zero => exact ⟨hA, hμA, by simp [seq]; linarith⟩
      | succ i ih =>
        have hmeas' : MeasurableSet (seq (i + 1)) :=
          measurableSet_backwardThickening hd.nonneg (continuous_finslerDist hF) (seq i) ε
        refine ⟨hmeas', ih.2.1.trans (measureReal_mono (subset_backwardThickening hd (seq i) hε)),
          ?_⟩
        have hsep_i : ∀ x ∈ (seq (i + 1))ᶜ, ∀ y ∈ seq i, ε ≤ d x y := fun x hx y hy ↦
          le_of_not_gt fun hlt ↦ hx ((mem_backwardThickening_iff_of_pos hε).mpr ⟨y, hy, hlt⟩)
        have hgm := measureReal_le_of_finslerDist_ge hF 𝔪 ih.1 hmeas'.compl hε hsep_i
        rw [measureReal_compl_prob 𝔪 hmeas'] at hgm; have hnum_nn : 0 ≤ 1 - 𝔪.real (seq i) := by
          linarith [measureReal_le_one (μ := 𝔪) (s := seq i)]
        have hden_ge : 2 ≤ 1 + ε ^ 2 * lam * 𝔪.real (seq i) := by
          linarith [ih.2.1, show ε ^ 2 * lam * 𝔪.real (seq i) = 2 * 𝔪.real (seq i) by rw [hε_sq]]
        exact (hgm.trans (div_le_div_of_nonneg_left hnum_nn zero_lt_two hden_ge)).trans
          ((div_le_div_of_nonneg_right ih.2.2 zero_le_two).trans_eq (by ring))
    have hseq_sub : ∀ m : ℕ, seq (m + 1) ⊆ backwardThickening d A (((m + 1 : ℕ) : ℝ) * ε) := by
      intro m; induction m with
      | zero => simp [seq]
      | succ m ih =>
        intro x hx; obtain ⟨y, hy, hxy⟩ := (mem_backwardThickening_iff_of_pos hε).mp hx
        obtain ⟨z, hzA, hyz⟩ := (mem_backwardThickening_iff_of_pos (by positivity)).mp (ih hy)
        refine (mem_backwardThickening_iff_of_pos (by positivity)).mpr ⟨z, hzA, ?_⟩
        have htri := hd.triangle x y z; push_cast at hyz ⊢; linarith
    set k := ⌊r / ε⌋₊ with hk_def; have hk_sub : seq k ⊆ backwardThickening d A r := by
      rcases k with _ | m
      · exact subset_backwardThickening hd A hr
      · have hle := Nat.floor_le (div_nonneg hr.le hε.le); rw [← hk_def] at hle
        exact (hseq_sub m).trans (backwardThickening_mono_radius A ((le_div_iff₀ hε).mp hle))
    have h1_le : 1 - 𝔪.real (backwardThickening d A r) ≤ (1 / 2 : ℝ) ^ (k + 1) := by
      linarith [measureReal_mono (μ := 𝔪) hk_sub, (hseq_iter k).2.2]
    have hpow_exp : (1 / 2 : ℝ) ^ (k + 1) = Real.exp (-((k : ℝ) + 1) * Real.log 2) := by
      rw [show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by
        rw [Real.exp_neg, Real.exp_log zero_lt_two, one_div], ← Real.exp_nat_mul]
      congr 1; push_cast; ring
    rw [hpow_exp] at h1_le; refine h1_le.trans (Real.exp_le_exp.mpr ?_)
    have hmul_log : (r / ε) * Real.log 2 ≤ ((k : ℝ) + 1) * Real.log 2 :=
      mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one (r / ε)).le (Real.log_pos one_lt_two).le
    have hrew : (r / ε) * Real.log 2 = r * Real.sqrt lam * (Real.log 2 / Real.sqrt 2) := by
      dsimp only [ε]; rw [Real.sqrt_div zero_le_two, div_div_eq_mul_div]; ring
    linarith

/-- **Forward-Thickening Exponential Concentration Bound** (Theorem 6.1, `arXiv:2512.00703v1`,
L745), deduced from backward thickening via `reverseFinsler F`. -/
theorem one_sub_measureReal_forwardThickening_finslerDist_le_exp [T2Space M] [CompactSpace M]
    [PreconnectedSpace M] [IsManifold (𝓡 n) ∞ M] [BorelSpace M]
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F) (𝔪 : Measure M)
    [IsProbabilityMeasure 𝔪] {A : Set M} (hA : MeasurableSet A) (hμA : (1 / 2 : ℝ) ≤ 𝔪.real A)
    {r : ℝ} (hr : 0 < r) : 1 - 𝔪.real (forwardThickening (finslerDist n F) A r) ≤
      Real.exp (-r * Real.sqrt (firstClosedEigenvalue n F 𝔪) * (Real.log 2 / Real.sqrt 2)) := by
  have hrev := one_sub_measureReal_backwardThickening_finslerDist_le_exp hF.reverse 𝔪 hA hμA hr
  have hth_eq : backwardThickening (finslerDist n (reverseFinsler F)) A r =
      forwardThickening (finslerDist n F) A r := by
    ext x; rw [backwardThickening_def, forwardThickening_def]
    simp_rw [finslerDist_reverseFinsler hF]
  rwa [hth_eq, firstClosedEigenvalue_reverseFinsler] at hrev

/-- **Theorem 6.1, Concentration Function Estimate** (`\label{lambda-con}`, eq. (6.1),
`arXiv:2512.00703v1`, L705–707):
`concentrationFunction (finslerDist n F) 𝔪 r ≤ exp (-r * √(λ₁(M)) * (log 2 / √2))` for `r > 0`. -/
theorem concentrationFunction_finslerDist_le_exp_firstClosedEigenvalue [T2Space M]
    [CompactSpace M] [PreconnectedSpace M] [IsManifold (𝓡 n) ∞ M] [BorelSpace M]
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F) (𝔪 : Measure M)
    [IsProbabilityMeasure 𝔪] {r : ℝ} (hr : 0 < r) : concentrationFunction (finslerDist n F) 𝔪 r ≤
      Real.exp (-r * Real.sqrt (firstClosedEigenvalue n F 𝔪) * (Real.log 2 / Real.sqrt 2)) := by
  rw [concentrationFunction_le_iff]; intro A hA hμA
  rcases min_cases (𝔪.real (forwardThickening (finslerDist n F) A r))
      (𝔪.real (backwardThickening (finslerDist n F) A r)) with ⟨hmin, _⟩ | ⟨hmin, _⟩
  · rw [hmin]; exact one_sub_measureReal_forwardThickening_finslerDist_le_exp hF 𝔪 hA hμA hr
  · rw [hmin]; exact one_sub_measureReal_backwardThickening_finslerDist_le_exp hF 𝔪 hA hμA hr

/-- **Theorem 6.1, Quantitative Exponential Concentration** (`\label{con-L}`,
`arXiv:2512.00703v1`, L703–708): every closed connected smooth Finsler probability manifold of
dimension `1 ≤ n` satisfies `HasExponentialConcentrationWith` with `C = 1` and
`c = √(λ₁(M)) (log 2 / √2) > 0`. -/
theorem hasExponentialConcentrationWith_finslerDist_of_closed (hn : 1 ≤ n) [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M] [IsManifold (𝓡 n) ∞ M]
    [BorelSpace M] {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F)
    {𝔪 : Measure M} (h𝔪 : IsSmoothPositiveMeasure n 𝔪) [IsProbabilityMeasure 𝔪] :
    HasExponentialConcentrationWith (finslerDist n F) 𝔪 1
      (Real.sqrt (firstClosedEigenvalue n F 𝔪) * (Real.log 2 / Real.sqrt 2)) := by
  rw [hasExponentialConcentrationWith_iff]
  have := firstClosedEigenvalue_pos hn hF h𝔪; have := Real.log_pos one_lt_two
  refine ⟨zero_lt_one, by positivity, fun r hr ↦ ?_⟩; rw [one_mul]
  refine (concentrationFunction_finslerDist_le_exp_firstClosedEigenvalue hF 𝔪 hr).trans_eq ?_
  congr 1; ring

/-- **Theorem 6.1, Exponential Concentration** (`\label{con-L}`, `arXiv:2512.00703v1`, L703–708):
every closed connected smooth Finsler metric measure probability manifold has exponential
concentration. -/
theorem hasExponentialConcentration_finslerDist_of_closed [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ConnectedSpace M] [IsManifold (𝓡 n) ∞ M] [BorelSpace M]
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F)
    {𝔪 : Measure M} (h𝔪 : IsSmoothPositiveMeasure n 𝔪) [IsProbabilityMeasure 𝔪] :
    HasExponentialConcentration (finslerDist n F) 𝔪 := by
  cases n with
  | zero =>
    rw [hasExponentialConcentration_iff]; refine ⟨1, 1, ?_⟩
    rw [hasExponentialConcentrationWith_iff]; refine ⟨zero_lt_one, zero_lt_one, fun r hr ↦ ?_⟩
    have hsub : ∀ x z : M, x = z := fun x z ↦ by
      let e := chartAt (EuclideanSpace ℝ (Fin 0)) x
      have he_eq : e.source = {x} := Subset.antisymm
        (fun y hy ↦ e.injOn hy (mem_chart_source _ x) (Subsingleton.elim _ _))
        (singleton_subset_iff.mpr (mem_chart_source _ x))
      have hclopen : IsClopen ({x} : Set M) := ⟨isClosed_singleton, he_eq ▸ e.open_source⟩
      exact (mem_singleton_iff.mp
        (isPreconnected_univ.subset_isClopen hclopen ⟨x, mem_univ x, rfl⟩ (mem_univ z))).symm
    rw [concentrationFunction_eq_zero_of_diam_lt (finslerDist_nonneg F) 𝔪
      fun x z ↦ by rw [hsub x z, finslerDist_self hF]; exact hr]; positivity
  | succ k =>
    exact (hasExponentialConcentrationWith_finslerDist_of_closed
      (Nat.succ_le_succ (Nat.zero_le k)) hF h𝔪).hasExponentialConcentration

/-! ### 4. Observable Diameter Upper Bound via `\lambda_1(M)` (Corollary 6.2) -/

/-- **Corollary 6.2** (`arXiv:2512.00703v1`, L749–754): on a closed connected smooth Finsler
metric measure probability manifold `(M, F, 𝔪)` of dimension `1 ≤ n`, for every `0 < ε < 1`,
`observableDiam (finslerDist n F) 𝔪 ε ≤ (2 * √2 / log 2) * log (2 / ε) * (1 / √(λ₁(M)))`. -/
theorem observableDiam_finslerDist_le_of_closed (hn : 1 ≤ n) [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M] [IsManifold (𝓡 n) ∞ M]
    [BorelSpace M] {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F)
    {𝔪 : Measure M} (h𝔪 : IsSmoothPositiveMeasure n 𝔪) [IsProbabilityMeasure 𝔪] {ε : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) : observableDiam (finslerDist n F) 𝔪 ε ≤
      (2 * Real.sqrt 2 / Real.log 2) * Real.log (2 / ε) *
        (1 / Real.sqrt (firstClosedEigenvalue n F 𝔪)) := by
  have hobs := observableDiam_le_of_hasExponentialConcentrationWith_of_half_le
    (isIrreversibleMetricMeasureSpace_finslerDist hF 𝔪)
    (hasExponentialConcentrationWith_finslerDist_of_closed hn hF h𝔪) hε₀ hε₁ (by norm_num)
  refine hobs.trans_eq ?_; have hlam := Real.sqrt_pos.mpr (firstClosedEigenvalue_pos hn hF h𝔪)
  rw [mul_one]
  field_simp [hlam.ne', (Real.log_pos one_lt_two).ne', (Real.sqrt_pos.mpr zero_lt_two).ne']
end ExponentialConcentration
end Papers.arxiv_2512_00703
