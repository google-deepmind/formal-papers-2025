module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Zoen-Git Hiew, Tongseok Lim, Brendan
   Pass, Marcelo Cruz de Souza, "Data denoising with self consistency, variance maximization,
   and the Kantorovich dominance", arXiv:2502.02925 (v2), https://arxiv.org/abs/2502.02925.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.MomentConvergence
public import PaperLib.Probability.ConvexOrder.MultidimStrassen
public import PaperLib.Probability.Control.MeanFieldControl.LionsCalculus
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Kernel.Disintegration.Integral
import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.OptimalTransport.Disintegration

/-!
# Shared Definitions and Basic APIs for `arxiv:2502.02925`

Shared definitions, canonical carrier projections, and `@[simp]` / `_def` API lemmas for
formalizing Joshua Zoen-Git Hiew, Tongseok Lim, Brendan Pass, and Marcelo Cruz de Souza,
*"Data denoising with self consistency, variance maximization, and the Kantorovich dominance"*
(`arXiv:2502.02925v2`).

## Main declarations

* `Papers.arxiv_2502_02925.w2Measure`: underlying Borel probability measure on `ℝ^d` of an element
  of `TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))`.
* `Papers.arxiv_2502_02925.w2Mean`, `Papers.arxiv_2502_02925.w2Variance`,
  `Papers.arxiv_2502_02925.w2SecondMoment`: mean, variance, and second moment on $\mathcal{P}_2$,
  plus centered laws `isCentered` and domain-supported laws `isSupportedIn`.
* `Papers.arxiv_2502_02925.IsMartingaleCoupling`: martingale / self-consistent couplings
  $\mathcal{M}(\mu,\nu)$ via `ProbabilityTheory.IsMartingaleCouplingMeasure`.
* `Papers.arxiv_2502_02925.barycentricMap`, `Papers.arxiv_2502_02925.barycentricMarginal`,
  `Papers.arxiv_2502_02925.barycentricCoupling`: $\pi$-conditional barycentric recentering map,
  first marginal, and coupling (Definition 2.1).
* `Papers.arxiv_2502_02925.convexOrderSublevel`, `Papers.arxiv_2502_02925.kdr`,
  `Papers.arxiv_2502_02925.kdrDiscrepancy`, `Papers.arxiv_2502_02925.kdrSublevel`,
  `Papers.arxiv_2502_02925.kdrSublevelOn`: convex order sublevel $\mathcal{M}_\nu$,
  Kantorovich dominance relation $\mu \preceq_{\mathrm{K}} \nu$, discrepancy $D(\mu,\nu)$,
  and KDR sublevels $\mathcal{M}_\nu^K$, $\mathcal{M}_{\nu,\Omega}^K$.
* `Papers.arxiv_2502_02925.selfConsistOptSet`, `Papers.arxiv_2502_02925.maxVarOptSet`,
  `Papers.arxiv_2502_02925.relaxedOptSet`, `Papers.arxiv_2502_02925.kdrOptSet`:
  optimizer sets for problems `(2)`, `(4)`, `(5)`, and `(12)`.
* `Papers.arxiv_2502_02925.dilationMap`, `Papers.arxiv_2502_02925.translateMap`,
  `Papers.arxiv_2502_02925.dilation`, `Papers.arxiv_2502_02925.translate`:
  dilation $\lambda_\# \mu$ and translation $(T_k)_\# \mu$ on `WassersteinSpace 2`, plus
  domain predicates (`IsClosedUnderContractions`, `IsCone`, `IsTranslationInvariant`,
  `IsApproachableFromInterior`, `IsClosedUnderWeakOptimizers`).

## Source correspondence

Sections 2, 3, and 4 of `KantorovichOrder-SIMODS-ver3.tex`
(`arXiv:2502.02925v2`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2502_02925

section CoreCarriers

/-- Local `Fact (1 ≤ (2 : ℝ≥0∞))` instance enabling `MetricSpace` on `WassersteinSpace 2`. -/
scoped instance instFactOneLeTwo : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨one_le_two⟩

/-- Ambient Euclidean space $\mathbb{R}^d$. -/
abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Canonical $2$-Wasserstein space $\mathcal{P}_2(\mathbb{R}^d)$. -/
abbrev W2Space (d : ℕ) := TauCeti.WassersteinSpace 2 (Euc d)

/-- Underlying Borel probability measure of an element of $\mathcal{P}_2(\mathbb{R}^d)$. -/
def w2Measure {d : ℕ} (μ : W2Space d) : Measure (Euc d) :=
  ((μ : ProbabilityMeasure (Euc d)) : Measure (Euc d))

/-- Definitional unfolding of `w2Measure`. -/
theorem w2Measure_def {d : ℕ} (μ : W2Space d) :
    w2Measure μ = ((μ : ProbabilityMeasure (Euc d)) : Measure (Euc d)) := by rfl

/-- Underlying `ProbabilityMeasure` of an element of $\mathcal{P}_2(\mathbb{R}^d)$. -/
def w2Proba {d : ℕ} (μ : W2Space d) : ProbabilityMeasure (Euc d) :=
  (μ : ProbabilityMeasure (Euc d))

/-- Definitional unfolding of `w2Proba`. -/
theorem w2Proba_def {d : ℕ} (μ : W2Space d) :
    w2Proba μ = (μ : ProbabilityMeasure (Euc d)) := by rfl

@[simp, grind =]
theorem w2Proba_toMeasure {d : ℕ} (μ : W2Space d) :
    (w2Proba μ : Measure (Euc d)) = w2Measure μ := by rfl

instance instIsProbabilityMeasure_w2Measure {d : ℕ} (μ : W2Space d) :
    IsProbabilityMeasure (w2Measure μ) := by
  rw [w2Measure_def]
  infer_instance

theorem w2Measure_hasFiniteMoment {d : ℕ} (μ : W2Space d) :
    TauCeti.HasFiniteMoment 2 (w2Measure μ) :=
  μ.hasFiniteMoment

theorem w2Measure_memLp_id {d : ℕ} (μ : W2Space d) :
    MemLp (id : Euc d → Euc d) 2 (w2Measure μ) :=
  (w2Measure_hasFiniteMoment μ).memLp_id

theorem w2Measure_integrable_id {d : ℕ} (μ : W2Space d) :
    Integrable (id : Euc d → Euc d) (w2Measure μ) :=
  (w2Measure_memLp_id μ).integrable one_le_two

theorem w2Measure_integrable_norm_sq {d : ℕ} (μ : W2Space d) :
    Integrable (fun x : Euc d ↦ ‖x‖ ^ 2) (w2Measure μ) :=
  (w2Measure_memLp_id μ).integrable_norm_pow two_ne_zero

theorem w2Measure_hasFiniteFirstMoment {d : ℕ} (μ : W2Space d) :
    HasFiniteFirstMoment (w2Measure μ) :=
  ProbabilityTheory.hasFiniteFirstMoment_iff.mpr ⟨inferInstance, w2Measure_integrable_id μ⟩

theorem w2Measure_injective {d : ℕ} :
    Function.Injective (w2Measure (d := d)) := fun _ _ h ↦
  TauCeti.WassersteinSpace.ext (ProbabilityMeasure.toMeasure_injective h)

theorem w2_ext {d : ℕ} {μ ν : W2Space d} (h : w2Measure μ = w2Measure ν) : μ = ν :=
  w2Measure_injective h

/-- Construct a `W2Space d` element from a Borel probability measure with finite second moment. -/
def mkW2 {d : ℕ} (μ : Measure (Euc d)) [IsProbabilityMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 2 μ) : W2Space d :=
  TauCeti.WassersteinSpace.mk ⟨μ, inferInstance⟩ hμ

theorem mkW2_def {d : ℕ} (μ : Measure (Euc d)) [IsProbabilityMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 2 μ) :
    mkW2 μ hμ = TauCeti.WassersteinSpace.mk ⟨μ, inferInstance⟩ hμ := by rfl

@[simp, grind =]
theorem w2Measure_mkW2 {d : ℕ} (μ : Measure (Euc d)) [IsProbabilityMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 2 μ) :
    w2Measure (mkW2 μ hμ) = μ := by
  rw [w2Measure_def, mkW2_def]
  exact congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk _ _)

/-- Dirac mass $\delta_x$ in $\mathcal{P}_2(\mathbb{R}^d)$. -/
def diracW2 {d : ℕ} (x : Euc d) : W2Space d :=
  PaperLib.ProbabilityTheory.wassersteinDirac x

theorem diracW2_def {d : ℕ} (x : Euc d) :
    diracW2 x = PaperLib.ProbabilityTheory.wassersteinDirac x := by rfl

@[simp, grind =]
theorem w2Measure_diracW2 {d : ℕ} (x : Euc d) :
    w2Measure (diracW2 x) = Measure.dirac x := by
  rw [w2Measure_def, diracW2_def, PaperLib.ProbabilityTheory.wassersteinDirac_toMeasure]

/-- Squared $2$-Wasserstein distance $\mathcal{W}_2^2(\mu, \nu)$. -/
def w2Sq {d : ℕ} (μ ν : W2Space d) : ℝ :=
  dist μ ν ^ 2

theorem w2Sq_def {d : ℕ} (μ ν : W2Space d) :
    w2Sq μ ν = dist μ ν ^ 2 := by rfl

@[simp, grind =]
theorem w2Sq_apply {d : ℕ} (μ ν : W2Space d) :
    w2Sq μ ν = dist μ ν ^ 2 := by rfl

theorem w2Sq_nonneg {d : ℕ} (μ ν : W2Space d) : 0 ≤ w2Sq μ ν :=
  sq_nonneg _

theorem w2Sq_comm {d : ℕ} (μ ν : W2Space d) : w2Sq μ ν = w2Sq ν μ := by
  rw [w2Sq_apply, w2Sq_apply, dist_comm]

theorem w2Sq_self {d : ℕ} (μ : W2Space d) : w2Sq μ μ = 0 := by
  simp

theorem w2Sq_eq_zero_iff {d : ℕ} {μ ν : W2Space d} : w2Sq μ ν = 0 ↔ μ = ν := by
  rw [w2Sq_apply, sq_eq_zero_iff, dist_eq_zero]

/-- Mean vector $\int x \, d\mu(x)$ of $\mu \in \mathcal{P}_2(\mathbb{R}^d)$. -/
def w2Mean {d : ℕ} (μ : W2Space d) : Euc d :=
  MeasureTheory.measureMean (w2Measure μ)

theorem w2Mean_def {d : ℕ} (μ : W2Space d) :
    w2Mean μ = MeasureTheory.measureMean (w2Measure μ) := by rfl

@[simp, grind =]
theorem w2Mean_apply {d : ℕ} (μ : W2Space d) :
    w2Mean μ = ∫ x, x ∂(w2Measure μ) := by
  rw [w2Mean_def, MeasureTheory.measureMean_def]

theorem w2Mean_diracW2 {d : ℕ} (x : Euc d) :
    w2Mean (diracW2 x) = x := by
  rw [w2Mean_def, w2Measure_diracW2, MeasureTheory.measureMean_dirac]

/-- Centered predicate $\mu \in \mathcal{P}_{2,0}(\mathbb{R}^d)$, i.e., $\int x \, d\mu(x) = 0$. -/
def isCentered {d : ℕ} (μ : W2Space d) : Prop :=
  w2Mean μ = 0

theorem isCentered_def {d : ℕ} (μ : W2Space d) :
    isCentered μ = (w2Mean μ = 0) := by rfl

@[simp, grind =]
theorem isCentered_iff {d : ℕ} {μ : W2Space d} :
    isCentered μ ↔ w2Mean μ = 0 := by rfl

theorem isCentered_diracW2_zero {d : ℕ} :
    isCentered (diracW2 (0 : Euc d)) := by
  simp [isCentered_iff]

/-- Second moment $\int \|x\|^2 \, d\mu(x)$ of $\mu \in \mathcal{P}_2(\mathbb{R}^d)$. -/
def w2SecondMoment {d : ℕ} (μ : W2Space d) : ℝ :=
  ∫ x, ‖x‖ ^ 2 ∂(w2Measure μ)

theorem w2SecondMoment_def {d : ℕ} (μ : W2Space d) :
    w2SecondMoment μ = ∫ x, ‖x‖ ^ 2 ∂(w2Measure μ) := by rfl

@[simp, grind =]
theorem w2SecondMoment_apply {d : ℕ} (μ : W2Space d) :
    w2SecondMoment μ = ∫ x, ‖x‖ ^ 2 ∂(w2Measure μ) := by rfl

theorem w2SecondMoment_nonneg {d : ℕ} (μ : W2Space d) : 0 ≤ w2SecondMoment μ :=
  integral_nonneg fun _ ↦ sq_nonneg _

theorem w2SecondMoment_diracW2 {d : ℕ} (x : Euc d) :
    w2SecondMoment (diracW2 x) = ‖x‖ ^ 2 := by
  rw [w2SecondMoment_apply, w2Measure_diracW2, integral_dirac]

/-- Variance $\mathrm{Var}(\mu) = \int \|x - \int y \, d\mu(y)\|^2 \, d\mu(x)$. -/
def w2Variance {d : ℕ} (μ : W2Space d) : ℝ :=
  MeasureTheory.measureVariance (w2Measure μ)

theorem w2Variance_def {d : ℕ} (μ : W2Space d) :
    w2Variance μ = MeasureTheory.measureVariance (w2Measure μ) := by rfl

@[simp, grind =]
theorem w2Variance_apply {d : ℕ} (μ : W2Space d) :
    w2Variance μ = ∫ x, ‖x - w2Mean μ‖ ^ 2 ∂(w2Measure μ) := by
  rw [w2Variance_def, MeasureTheory.measureVariance_def, w2Mean_def]

theorem w2Variance_nonneg {d : ℕ} (μ : W2Space d) : 0 ≤ w2Variance μ :=
  MeasureTheory.measureVariance_nonneg _

theorem w2Variance_diracW2 {d : ℕ} (x : Euc d) :
    w2Variance (diracW2 x) = 0 := by
  rw [w2Variance_def, w2Measure_diracW2, MeasureTheory.measureVariance_dirac]

theorem w2Variance_eq_secondMoment_sub_norm_mean_sq {d : ℕ} (μ : W2Space d) :
    w2Variance μ = w2SecondMoment μ - ‖w2Mean μ‖ ^ 2 := by
  rw [w2Variance_def, w2SecondMoment_def, w2Mean_def]
  exact MeasureTheory.measureVariance_eq_integral_norm_sq_sub (w2Measure μ) (w2Measure_memLp_id μ)

theorem w2Variance_le_secondMoment {d : ℕ} (μ : W2Space d) :
    w2Variance μ ≤ w2SecondMoment μ := by
  rw [w2Variance_eq_secondMoment_sub_norm_mean_sq]
  linarith [sq_nonneg ‖w2Mean μ‖]

theorem w2Variance_eq_secondMoment_of_centered {d : ℕ} {μ : W2Space d}
    (hμ : isCentered μ) : w2Variance μ = w2SecondMoment μ := by
  rw [w2Variance_eq_secondMoment_sub_norm_mean_sq, isCentered_iff.mp hμ, norm_zero, sq, mul_zero,
    sub_zero]

theorem w2SecondMoment_eq_zero_iff {d : ℕ} {μ : W2Space d} :
    w2SecondMoment μ = 0 ↔ μ = diracW2 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hvar : w2Variance μ = 0 :=
    le_antisymm ((w2Variance_le_secondMoment μ).trans_eq h) (w2Variance_nonneg μ)
  have hm0 : ‖w2Mean μ‖ ^ 2 = 0 := by
    linarith [w2Variance_eq_secondMoment_sub_norm_mean_sq μ]
  have hmean : w2Mean μ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hm0)
  have hdir := (ProbabilityTheory.measureVariance_eq_zero_iff (w2Measure_memLp_id μ)).mp hvar
  rw [← w2Mean_def, hmean] at hdir
  exact w2_ext (by simpa using hdir)

theorem w2Variance_eq_zero_iff {d : ℕ} {μ : W2Space d} :
    w2Variance μ = 0 ↔ μ = diracW2 (w2Mean μ) := by
  rw [w2Variance_def, w2Mean_def,
    ProbabilityTheory.measureVariance_eq_zero_iff (w2Measure_memLp_id μ)]
  refine ⟨fun h ↦ w2_ext (by simpa using h), fun h ↦ ?_⟩
  calc w2Measure μ = w2Measure (diracW2 (w2Mean μ)) := congrArg w2Measure h
    _ = Measure.dirac (measureMean (w2Measure μ)) := by rw [w2Measure_diracW2, w2Mean_def]

/-- Support containment predicate $\mu(\Omega) = 1$, i.e. $\mu \in \mathcal{P}_2(\Omega)$. -/
def isSupportedIn {d : ℕ} (Ω : Set (Euc d)) (μ : W2Space d) : Prop :=
  w2Measure μ Ω = 1

theorem isSupportedIn_def {d : ℕ} (Ω : Set (Euc d)) (μ : W2Space d) :
    isSupportedIn Ω μ = (w2Measure μ Ω = 1) := by rfl

@[simp, grind =]
theorem isSupportedIn_iff {d : ℕ} {Ω : Set (Euc d)} {μ : W2Space d} :
    isSupportedIn Ω μ ↔ w2Measure μ Ω = 1 := by rfl

theorem isSupportedIn_iff_compl_eq_zero {d : ℕ} {Ω : Set (Euc d)} (hΩ : MeasurableSet Ω)
    {μ : W2Space d} :
    isSupportedIn Ω μ ↔ w2Measure μ Ωᶜ = 0 := by
  rw [isSupportedIn_iff, measure_compl hΩ (measure_ne_top _ _), measure_univ]
  constructor
  · intro h
    rw [h, tsub_self]
  · intro h
    have hle : w2Measure μ Ω ≤ 1 := prob_le_one
    exact le_antisymm hle (tsub_eq_zero_iff_le.mp h)

theorem support_subset_of_isSupportedIn {d : ℕ} {Ω : Set (Euc d)} (hΩ : IsClosed Ω)
    {μ : W2Space d} (hμ : isSupportedIn Ω μ) :
    (w2Measure μ).support ⊆ Ω := by
  refine Measure.support_subset_of_isClosed hΩ ?_
  rw [mem_ae_iff]
  exact (isSupportedIn_iff_compl_eq_zero hΩ.measurableSet).mp hμ

theorem isSupportedIn_of_support_subset {d : ℕ} {Ω : Set (Euc d)} (hΩ : MeasurableSet Ω)
    {μ : W2Space d} (hsub : (w2Measure μ).support ⊆ Ω) :
    isSupportedIn Ω μ := by
  rw [isSupportedIn_iff_compl_eq_zero hΩ]
  exact measure_mono_null (Set.compl_subset_compl.mpr hsub) Measure.measure_compl_support

/-- Couplings $\Pi(\mu, \nu)$ between $\mu, \nu \in \mathcal{P}_2(\mathbb{R}^d)$. -/
def isCoupling {d : ℕ} (π : Measure (Euc d × Euc d)) (μ ν : W2Space d) : Prop :=
  TauCeti.IsCoupling π (w2Measure μ) (w2Measure ν)

theorem isCoupling_def {d : ℕ} (π : Measure (Euc d × Euc d)) (μ ν : W2Space d) :
    isCoupling π μ ν = TauCeti.IsCoupling π (w2Measure μ) (w2Measure ν) := by rfl

@[simp, grind =]
theorem isCoupling_iff {d : ℕ} {π : Measure (Euc d × Euc d)} {μ ν : W2Space d} :
    isCoupling π μ ν ↔ TauCeti.IsCoupling π (w2Measure μ) (w2Measure ν) := by rfl

/-- Martingale couplings $\mathcal{M}(\mu, \nu)$ between $\mu, \nu \in \mathcal{P}_2(\mathbb{R}^d)$.
-/
def isMartingaleCoupling {d : ℕ} (π : Measure (Euc d × Euc d)) (μ ν : W2Space d) : Prop :=
  ProbabilityTheory.IsMartingaleCouplingMeasure π (w2Measure μ) (w2Measure ν)

theorem isMartingaleCoupling_def {d : ℕ} (π : Measure (Euc d × Euc d)) (μ ν : W2Space d) :
    isMartingaleCoupling π μ ν =
      ProbabilityTheory.IsMartingaleCouplingMeasure π (w2Measure μ) (w2Measure ν) := by rfl

@[simp, grind =]
theorem isMartingaleCoupling_iff {d : ℕ} {π : Measure (Euc d × Euc d)} {μ ν : W2Space d} :
    isMartingaleCoupling π μ ν ↔
      ProbabilityTheory.IsMartingaleCouplingMeasure π (w2Measure μ) (w2Measure ν) := by rfl

/-- Convex order $\mu \preceq_{\mathrm{C}} \nu$ on $\mathcal{P}_2(\mathbb{R}^d)$. -/
def convexOrder {d : ℕ} (μ ν : W2Space d) : Prop :=
  ProbabilityTheory.ConvexOrder (w2Measure μ) (w2Measure ν)

theorem convexOrder_def {d : ℕ} (μ ν : W2Space d) :
    convexOrder μ ν = ProbabilityTheory.ConvexOrder (w2Measure μ) (w2Measure ν) := by rfl

@[simp, grind =]
theorem convexOrder_iff {d : ℕ} {μ ν : W2Space d} :
    convexOrder μ ν ↔ ProbabilityTheory.ConvexOrder (w2Measure μ) (w2Measure ν) := by rfl

/-- Convex order sublevel
$\mathcal{M}_\nu = \{\mu \in \mathcal{P}_2(\mathbb{R}^d) \mid \mu \preceq_{\mathrm{C}} \nu\}$. -/
def convexOrderSublevel {d : ℕ} (ν : W2Space d) : Set (W2Space d) :=
  {μ | convexOrder μ ν}

theorem convexOrderSublevel_def {d : ℕ} (ν : W2Space d) :
    convexOrderSublevel ν = {μ | convexOrder μ ν} := by rfl

@[simp, grind =]
theorem mem_convexOrderSublevel_iff {d : ℕ} {ν μ : W2Space d} :
    μ ∈ convexOrderSublevel ν ↔ convexOrder μ ν := by rfl

end CoreCarriers

section ContinuityAndCouplingAPIs

/-- Cross inner-product bilinear expectation $\int \langle x, y \rangle \, d\pi(x,y)$. -/
def couplingInnerIntegral {d : ℕ} (π : Measure (Euc d × Euc d)) : ℝ :=
  ∫ z : Euc d × Euc d, ⟪z.1, z.2⟫ ∂π

theorem couplingInnerIntegral_def {d : ℕ} (π : Measure (Euc d × Euc d)) :
    couplingInnerIntegral π = ∫ z : Euc d × Euc d, ⟪z.1, z.2⟫ ∂π := by rfl

@[simp, grind =]
theorem couplingInnerIntegral_apply {d : ℕ} (π : Measure (Euc d × Euc d)) :
    couplingInnerIntegral π = ∫ z : Euc d × Euc d, ⟪z.1, z.2⟫ ∂π := by rfl

theorem integrable_norm_sq_coupling {d : ℕ} {π : Measure (Euc d × Euc d)} {μ ν : W2Space d}
    (hπ : isCoupling π μ ν) :
    Integrable (fun z : Euc d × Euc d ↦ ‖z.1 - z.2‖ ^ 2) π := by
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  exact TauCeti.integrable_norm_sub_sq_of_hasFiniteMoment
    (hπ.fst_eq ▸ w2Measure_hasFiniteMoment μ)
    (hπ.snd_eq ▸ w2Measure_hasFiniteMoment ν)

theorem integrable_inner_coupling {d : ℕ} {π : Measure (Euc d × Euc d)} {μ ν : W2Space d}
    (hπ : isCoupling π μ ν) :
    Integrable (fun z : Euc d × Euc d ↦ ⟪z.1, z.2⟫) π := by
  have h1 : MemLp (fun z : Euc d × Euc d ↦ z.1) 2 π :=
    (w2Measure_memLp_id μ).comp_measurePreserving hπ.measurePreserving_fst
  have h2 : MemLp (fun z : Euc d × Euc d ↦ z.2) 2 π :=
    (w2Measure_memLp_id ν).comp_measurePreserving hπ.measurePreserving_snd
  exact h1.integrable_inner h2

theorem w2Sq_le_integral {d : ℕ} {μ ν : W2Space d} {π : Measure (Euc d × Euc d)}
    (hπ : isCoupling π μ ν) :
    w2Sq μ ν ≤ ∫ z, ‖z.1 - z.2‖ ^ 2 ∂π := by
  rw [w2Sq_apply]
  exact TauCeti.WassersteinSpace.dist_sq_le_integral hπ

theorem exists_optimal_coupling_w2Sq {d : ℕ} (μ ν : W2Space d) :
    ∃ π : Measure (Euc d × Euc d), isCoupling π μ ν ∧ w2Sq μ ν = ∫ z, ‖z.1 - z.2‖ ^ 2 ∂π := by
  have hne : ∃ π, TauCeti.IsCoupling π (w2Measure μ) (w2Measure ν) :=
    ⟨(w2Measure μ).prod (w2Measure ν), TauCeti.isCoupling_prod _ _⟩
  obtain ⟨π, hπc, hval⟩ := TauCeti.exists_isCoupling_eLpNorm_eq_wassersteinEDist
    two_ne_zero ENNReal.ofNat_ne_top (w2Measure μ) (w2Measure ν) hne
  have hopt : TauCeti.IsOptimalCoupling (fun z : Euc d × Euc d ↦ edist z.1 z.2 ^ (2 : ℝ))
      π (w2Measure μ) (w2Measure ν) := by
    simpa only [ENNReal.toReal_ofNat] using
      (TauCeti.isOptimalCoupling_edist_rpow_iff measurable_edist two_ne_zero
        ENNReal.ofNat_ne_top).2 ⟨hπc, hval⟩
  refine ⟨π, hπc, ?_⟩
  rw [w2Sq_apply]
  exact TauCeti.WassersteinSpace.dist_sq_eq_integral hopt

theorem integral_norm_sub_sq_eq_secondMoment_sub_two_inner {d : ℕ}
    {π : Measure (Euc d × Euc d)} {μ ν : W2Space d} (hπ : isCoupling π μ ν) :
    ∫ z, ‖z.1 - z.2‖ ^ 2 ∂π =
      w2SecondMoment μ + w2SecondMoment ν - 2 * couplingInnerIntegral π := by
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have h1sq : Integrable (fun z : Euc d × Euc d ↦ ‖z.1‖ ^ 2) π :=
    hπ.integrable_comp_fst (w2Measure_integrable_norm_sq μ)
  have h2sq : Integrable (fun z : Euc d × Euc d ↦ ‖z.2‖ ^ 2) π :=
    hπ.integrable_comp_snd (w2Measure_integrable_norm_sq ν)
  have h12 : Integrable (fun z : Euc d × Euc d ↦ ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) π := h1sq.add h2sq
  have hcross : Integrable (fun z : Euc d × Euc d ↦ 2 * ⟪z.1, z.2⟫) π :=
    (integrable_inner_coupling hπ).const_mul 2
  have hexp : (fun z : Euc d × Euc d ↦ ‖z.1 - z.2‖ ^ 2) =
      fun z ↦ (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) - 2 * ⟪z.1, z.2⟫ := by
    ext z
    rw [norm_sub_sq_real]
    ring
  rw [hexp, integral_sub h12 hcross, integral_add h1sq h2sq, integral_const_mul,
    hπ.integral_comp_fst (w2Measure_integrable_norm_sq μ).aestronglyMeasurable,
    hπ.integral_comp_snd (w2Measure_integrable_norm_sq ν).aestronglyMeasurable,
    ← w2SecondMoment_def, ← w2SecondMoment_def, ← couplingInnerIntegral_def]

theorem continuous_w2Mean {d : ℕ} : Continuous (w2Mean (d := d)) := by
  rw [continuous_iff_continuousAt]
  intro μ
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hbound : ∀ ν : W2Space d, ‖w2Mean ν - w2Mean μ‖ ≤ dist ν μ := by
    intro ν
    obtain ⟨π, hπc, hπeq⟩ := exists_optimal_coupling_w2Sq ν μ
    have : IsProbabilityMeasure π := hπc.isProbabilityMeasure
    have hdiff : w2Mean ν - w2Mean μ = ∫ z : Euc d × Euc d, z.1 - z.2 ∂π := by
      have h1 : ∫ x : Euc d, x ∂w2Measure ν = ∫ z : Euc d × Euc d, z.1 ∂π :=
        (hπc.integral_comp_fst (w2Measure_integrable_id ν).aestronglyMeasurable).symm
      have h2 : ∫ x : Euc d, x ∂w2Measure μ = ∫ z : Euc d × Euc d, z.2 ∂π :=
        (hπc.integral_comp_snd (w2Measure_integrable_id μ).aestronglyMeasurable).symm
      rw [w2Mean_apply, w2Mean_apply, h1, h2]
      exact (integral_sub (hπc.integrable_comp_fst (w2Measure_integrable_id ν))
        (hπc.integrable_comp_snd (w2Measure_integrable_id μ))).symm
    have hlp1 : MemLp (fun z : Euc d × Euc d ↦ ‖z.1 - z.2‖) 2 π :=
      ((w2Measure_memLp_id ν).comp_measurePreserving hπc.measurePreserving_fst |>.sub
        ((w2Measure_memLp_id μ).comp_measurePreserving hπc.measurePreserving_snd)).norm
    have hjensen : (∫ z : Euc d × Euc d, ‖z.1 - z.2‖ ∂π) ^ 2 ≤
        ∫ z : Euc d × Euc d, ‖z.1 - z.2‖ ^ 2 ∂π := by
      have hconv : ConvexOn ℝ Set.univ (fun t : ℝ ↦ t ^ 2) := (even_two).convexOn_pow
      simpa using hconv.map_integral_le (continuous_pow 2).continuousOn isClosed_univ
        (ae_of_all π fun _ ↦ mem_univ _) (hlp1.integrable one_le_two)
        (integrable_norm_sq_coupling hπc)
    rw [← hπeq, w2Sq_apply] at hjensen
    have hnorm_le : ‖w2Mean ν - w2Mean μ‖ ≤ ∫ z : Euc d × Euc d, ‖z.1 - z.2‖ ∂π := by
      rw [hdiff]
      exact norm_integral_le_integral_norm _
    exact le_of_sq_le_sq (by
      calc ‖w2Mean ν - w2Mean μ‖ ^ 2
          ≤ (∫ z : Euc d × Euc d, ‖z.1 - z.2‖ ∂π) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
        _ ≤ dist ν μ ^ 2 := hjensen) dist_nonneg
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound (tendsto_iff_dist_tendsto_zero.mp tendsto_id)

theorem continuous_w2SecondMoment {d : ℕ} : Continuous (w2SecondMoment (d := d)) := by
  have h : (w2SecondMoment (d := d)) = fun μ ↦
      ∫ x, dist x (0 : Euc d) ^ (2 : ℝ≥0∞).toReal ∂(w2Measure μ) := by
    ext μ
    simp [w2SecondMoment_apply, dist_zero_right, w2Measure_def]
  rw [h]
  exact TauCeti.WassersteinSpace.continuous_integral_dist_rpow (0 : Euc d)

theorem continuous_w2Variance {d : ℕ} : Continuous (w2Variance (d := d)) := by
  have h : (w2Variance (d := d)) = fun μ ↦ w2SecondMoment μ - ‖w2Mean μ‖ ^ 2 :=
    funext w2Variance_eq_secondMoment_sub_norm_mean_sq
  rw [h]
  exact continuous_w2SecondMoment.sub ((continuous_w2Mean.norm).pow 2)

end ContinuityAndCouplingAPIs

section BarycentricAndKDR

/-- $\pi$-conditional barycentric map $c_\pi(x) = \int y \, d\pi_x(y)$ for a coupling $\pi$ of
`μ` and `ν` (Definition `def: centering map`). -/
def barycentricMap {d : ℕ} (π : Measure (Euc d × Euc d)) [IsFiniteMeasure π] (x : Euc d) :
    Euc d :=
  ∫ y, y ∂(π.condKernel x)

theorem barycentricMap_def {d : ℕ} (π : Measure (Euc d × Euc d)) [IsFiniteMeasure π]
    (x : Euc d) :
    barycentricMap π x = ∫ y, y ∂(π.condKernel x) := by rfl

@[simp, grind =]
theorem barycentricMap_apply {d : ℕ} (π : Measure (Euc d × Euc d)) [IsFiniteMeasure π]
    (x : Euc d) :
    barycentricMap π x = ∫ y, y ∂(π.condKernel x) := by rfl

theorem stronglyMeasurable_barycentricMap {d : ℕ} (π : Measure (Euc d × Euc d))
    [IsFiniteMeasure π] :
    StronglyMeasurable (barycentricMap π) := by
  have hsm : StronglyMeasurable fun x : Euc d ↦ ∫ y : Euc d, (fun z : Euc d × Euc d ↦ z.2) (x, y)
      ∂(π.condKernel x) :=
    continuous_snd.stronglyMeasurable.integral_kernel_prod_right'
  exact hsm

theorem measurable_barycentricMap {d : ℕ} (π : Measure (Euc d × Euc d)) [IsFiniteMeasure π] :
    Measurable (barycentricMap π) :=
  (stronglyMeasurable_barycentricMap π).measurable

theorem isCoupling.isProbabilityMeasure {d : ℕ} {π : Measure (Euc d × Euc d)} {μ ν : W2Space d}
    (hπ : isCoupling π μ ν) : IsProbabilityMeasure π :=
  TauCeti.IsCoupling.isProbabilityMeasure (isCoupling_iff.mp hπ)

private lemma memLp_barycentricMap {d : ℕ} {μ ν : W2Space d} {π : Measure (Euc d × Euc d)}
    [IsFiniteMeasure π] (hπ : isCoupling π μ ν) :
    MemLp (barycentricMap π) 2 (w2Measure μ) := by
  have hsnd : MemLp (fun z : Euc d × Euc d ↦ z.2) 2 π :=
    (w2Measure_memLp_id ν).comp_measurePreserving hπ.measurePreserving_snd
  have hint_sq : Integrable (fun z : Euc d × Euc d ↦ ‖z.2‖ ^ 2) π :=
    hsnd.integrable_norm_pow two_ne_zero
  have hjensen_ae : ∀ᵐ x ∂π.fst,
      ‖barycentricMap π x‖ ^ 2 ≤ ∫ y, ‖y‖ ^ 2 ∂(π.condKernel x) := by
    have hint_ae : ∀ᵐ x ∂π.fst, Integrable (fun y : Euc d ↦ ‖y‖ ^ 2) (π.condKernel x) :=
      hint_sq.condKernel_ae
    have hint_id_ae : ∀ᵐ x ∂π.fst, Integrable (fun y : Euc d ↦ y) (π.condKernel x) :=
      (hsnd.integrable one_le_two).condKernel_ae
    filter_upwards [hint_ae, hint_id_ae] with x hxsq hxid
    have hconv : ConvexOn ℝ Set.univ (fun t : ℝ ↦ t ^ 2) := (even_two).convexOn_pow
    have hnorm : Integrable (fun y : Euc d ↦ ‖y‖) (π.condKernel x) := hxid.norm
    calc ‖barycentricMap π x‖ ^ 2
        ≤ (∫ y, ‖y‖ ∂(π.condKernel x)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2
      _ ≤ ∫ y, ‖y‖ ^ 2 ∂(π.condKernel x) := by
          simpa using hconv.map_integral_le (continuous_pow 2).continuousOn isClosed_univ
            (ae_of_all _ fun _ ↦ mem_univ _) hnorm hxsq
  have hint_cond : Integrable (fun x ↦ ∫ y : Euc d, ‖y‖ ^ 2 ∂(π.condKernel x)) π.fst :=
    hint_sq.integral_condKernel
  have hmem_fst : MemLp (barycentricMap π) 2 π.fst := by
    rw [memLp_two_iff_integrable_sq_norm (measurable_barycentricMap π).aestronglyMeasurable]
    exact hint_cond.mono'
      (((measurable_barycentricMap π).norm.pow_const 2).aestronglyMeasurable)
      (hjensen_ae.mono fun x hx ↦ by simpa [Real.norm_of_nonneg (sq_nonneg _)] using hx)
  rwa [hπ.fst_eq] at hmem_fst

/-- Pushforward of `μ` along the $\pi$-conditional barycentric map `barycentricMap π`, i.e.,
${c_\pi}_\# \mu$. -/
def barycentricMarginal {d : ℕ} {μ ν : W2Space d} {π : Measure (Euc d × Euc d)}
    (hπ : isCoupling π μ ν) : W2Space d :=
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have : IsProbabilityMeasure ((w2Measure μ).map (barycentricMap π)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_barycentricMap π).aemeasurable).mpr
      inferInstance
  mkW2 ((w2Measure μ).map (barycentricMap π)) (by
    have hbm := measurable_barycentricMap π
    rw [TauCeti.hasFiniteMoment_map_iff_memLp_edist hbm.aemeasurable 0]
    exact (memLp_congr_eNorm hbm.aestronglyMeasurable
      (measurable_edist_left.comp_aemeasurable hbm.aemeasurable).aestronglyMeasurable
      (.of_forall fun x ↦ by simp [eDist_eq_eNorm_sub])).1 (memLp_barycentricMap hπ))

theorem barycentricMarginal_def {d : ℕ} {μ ν : W2Space d} {π : Measure (Euc d × Euc d)}
    [IsFiniteMeasure π] (hπ : isCoupling π μ ν) :
    w2Measure (barycentricMarginal hπ) = (w2Measure μ).map (barycentricMap π) := by
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have h1 : w2Measure (barycentricMarginal hπ) = (w2Measure μ).map (barycentricMap π) :=
    w2Measure_mkW2 _ _
  convert h1

@[simp, grind =]
theorem w2Measure_barycentricMarginal {d : ℕ} {μ ν : W2Space d} {π : Measure (Euc d × Euc d)}
    [IsFiniteMeasure π] (hπ : isCoupling π μ ν) :
    w2Measure (barycentricMarginal hπ) = (w2Measure μ).map (barycentricMap π) :=
  barycentricMarginal_def hπ

/-- $\pi$-conditional barycentrically recentered coupling
$\mathsf{C}_\# \pi$ with $\mathsf{C}(x, y) = (c_\pi(x), y)$. -/
def barycentricCoupling {d : ℕ} (π : Measure (Euc d × Euc d)) [IsFiniteMeasure π] :
    Measure (Euc d × Euc d) :=
  π.map (fun z : Euc d × Euc d ↦ (barycentricMap π z.1, z.2))

theorem barycentricCoupling_def {d : ℕ} (π : Measure (Euc d × Euc d)) [IsFiniteMeasure π] :
    barycentricCoupling π = π.map (fun z : Euc d × Euc d ↦ (barycentricMap π z.1, z.2)) := by rfl

@[simp, grind =]
theorem barycentricCoupling_apply {d : ℕ} (π : Measure (Euc d × Euc d)) [IsFiniteMeasure π] :
    barycentricCoupling π = π.map (fun z : Euc d × Euc d ↦ (barycentricMap π z.1, z.2)) := by rfl

theorem isCoupling_barycentricCoupling {d : ℕ} {μ ν : W2Space d} {π : Measure (Euc d × Euc d)}
    [IsFiniteMeasure π] (hπ : isCoupling π μ ν) :
    isCoupling (barycentricCoupling π) (barycentricMarginal hπ) ν := by
  rw [isCoupling_iff, barycentricCoupling_apply, w2Measure_barycentricMarginal hπ]
  have hf : Measurable (fun z : Euc d × Euc d ↦ barycentricMap π z.1) :=
    (measurable_barycentricMap π).comp measurable_fst
  constructor
  · rw [Measure.fst_map_prodMk hf measurable_snd]
    have hcomp : (fun z : Euc d × Euc d ↦ barycentricMap π z.1) = barycentricMap π ∘ Prod.fst := rfl
    rw [hcomp, ← Measure.map_map (measurable_barycentricMap π) measurable_fst, ← Measure.fst,
      hπ.fst_eq]
  · rw [Measure.snd_map_prodMk hf measurable_snd, ← Measure.snd, hπ.snd_eq]

theorem isMartingaleCoupling_barycentricCoupling {d : ℕ} {μ ν : W2Space d}
    {π : Measure (Euc d × Euc d)} [IsFiniteMeasure π] (hπ : isCoupling π μ ν) :
    isMartingaleCoupling (barycentricCoupling π) (barycentricMarginal hπ) ν := by
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have hcp := isCoupling_barycentricCoupling hπ
  have hmeas_map : Measurable (fun z : Euc d × Euc d ↦ (barycentricMap π z.1, z.2)) :=
    ((measurable_barycentricMap π).comp measurable_fst).prodMk measurable_snd
  rw [isMartingaleCoupling_iff,
    ProbabilityTheory.isMartingaleCouplingMeasure_iff_forall_setIntegral_eq]
  refine ⟨hcp, inferInstance, w2Measure_integrable_id _, w2Measure_integrable_id _, fun s hs ↦ ?_⟩
  have hpre : (fun z : Euc d × Euc d ↦ (barycentricMap π z.1, z.2)) ⁻¹' (s ×ˢ Set.univ) =
      (barycentricMap π ⁻¹' s) ×ˢ Set.univ := by
    ext z; simp
  have hsnd_int : Integrable (fun z : Euc d × Euc d ↦ z.2) (barycentricCoupling π) :=
    hcp.integrable_comp_snd (w2Measure_integrable_id _)
  have hsnd_π : Integrable (fun z : Euc d × Euc d ↦ z.2) π :=
    hπ.integrable_comp_snd (w2Measure_integrable_id _)
  have hbm_int : Integrable (fun x : Euc d ↦ x) ((w2Measure μ).map (barycentricMap π)) := by
    rw [← w2Measure_barycentricMarginal hπ]
    exact w2Measure_integrable_id _
  rw [barycentricCoupling_apply,
    setIntegral_map (hs.prod MeasurableSet.univ)
      (by simpa [barycentricCoupling_apply] using hsnd_int.aestronglyMeasurable)
      hmeas_map.aemeasurable,
    hpre, ← Measure.setIntegral_condKernel_univ_right ((measurable_barycentricMap π) hs)
      hsnd_π.integrableOn,
    w2Measure_barycentricMarginal hπ,
    setIntegral_map hs hbm_int.aestronglyMeasurable (measurable_barycentricMap π).aemeasurable,
    hπ.fst_eq]
  rfl

theorem barycentricMarginal_convexOrder {d : ℕ} {μ ν : W2Space d} {π : Measure (Euc d × Euc d)}
    (hπ : isCoupling π μ ν) :
    convexOrder (barycentricMarginal hπ) ν := by
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  rw [convexOrder_iff]
  exact (isMartingaleCoupling_barycentricCoupling hπ).convexOrder

theorem integral_barycentricCoupling_norm_sub_sq_le {d : ℕ} {μ ν : W2Space d}
    {π : Measure (Euc d × Euc d)} [IsFiniteMeasure π] (hπ : isCoupling π μ ν) :
    ∫ z, ‖z.1 - z.2‖ ^ 2 ∂(barycentricCoupling π) ≤ ∫ z, ‖z.1 - z.2‖ ^ 2 ∂π := by
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have hcp := isCoupling_barycentricCoupling hπ
  have hmeas_map : Measurable (fun z : Euc d × Euc d ↦ (barycentricMap π z.1, z.2)) :=
    ((measurable_barycentricMap π).comp measurable_fst).prodMk measurable_snd
  have hint_c : Integrable (fun z : Euc d × Euc d ↦ ‖z.1 - z.2‖ ^ 2) (barycentricCoupling π) :=
    integrable_norm_sq_coupling hcp
  rw [barycentricCoupling_apply, integral_map hmeas_map.aemeasurable hint_c.aestronglyMeasurable]
  have h_ae_int : ∀ᵐ x ∂π.fst,
      Integrable (fun y : Euc d ↦ ‖barycentricMap π x - y‖ ^ 2) (π.condKernel x) := by
    have hint_comp : Integrable (fun z : Euc d × Euc d ↦ ‖barycentricMap π z.1 - z.2‖ ^ 2) π :=
      (integrable_map_measure hint_c.aestronglyMeasurable hmeas_map.aemeasurable).mp (by
        simpa [barycentricCoupling_apply] using hint_c)
    exact hint_comp.condKernel_ae
  have h_ae_int2 : ∀ᵐ x ∂π.fst,
      Integrable (fun y : Euc d ↦ ‖x - y‖ ^ 2) (π.condKernel x) :=
    (integrable_norm_sq_coupling hπ).condKernel_ae
  have h_ae_id : ∀ᵐ x ∂π.fst, Integrable (fun y : Euc d ↦ y) (π.condKernel x) :=
    (hπ.integrable_comp_snd (w2Measure_integrable_id ν)).condKernel_ae
  have hcond_le : ∀ᵐ x ∂π.fst,
      ∫ y, ‖barycentricMap π x - y‖ ^ 2 ∂(π.condKernel x) ≤
        ∫ y, ‖x - y‖ ^ 2 ∂(π.condKernel x) := by
    filter_upwards [h_ae_int, h_ae_int2, h_ae_id] with x hx1 hx2 hxid
    have hdiff : ∫ y, ‖x - y‖ ^ 2 ∂(π.condKernel x) -
        ∫ y, ‖barycentricMap π x - y‖ ^ 2 ∂(π.condKernel x) =
        ‖x - barycentricMap π x‖ ^ 2 := by
      have hid1 : ∀ y : Euc d, ‖x - y‖ ^ 2 - ‖barycentricMap π x - y‖ ^ 2 =
          ‖x - barycentricMap π x‖ ^ 2 +
            2 * ⟪x - barycentricMap π x, barycentricMap π x - y⟫ := by
        intro y
        have : x - y = (x - barycentricMap π x) + (barycentricMap π x - y) := by abel
        rw [this, norm_add_sq_real]
        ring
      have hinner_int : Integrable (fun y : Euc d ↦
          ⟪x - barycentricMap π x, barycentricMap π x - y⟫) (π.condKernel x) :=
        ((integrable_const (barycentricMap π x)).sub hxid).const_inner (x - barycentricMap π x)
      rw [← integral_sub hx2 hx1]
      simp_rw [hid1]
      rw [integral_add (integrable_const _) (hinner_int.const_mul 2)]
      have hzero : ∫ y : Euc d, ⟪x - barycentricMap π x, barycentricMap π x - y⟫
          ∂(π.condKernel x) = 0 := by
        have hlin : (fun y : Euc d ↦ ⟪x - barycentricMap π x, barycentricMap π x - y⟫) =
            fun y ↦ ⟪x - barycentricMap π x, barycentricMap π x⟫ -
              ⟪x - barycentricMap π x, y⟫ := by
          ext y; rw [inner_sub_right]
        rw [hlin, integral_sub (integrable_const _) (hxid.const_inner _),
          integral_const, probReal_univ, one_smul,
          integral_inner hxid (x - barycentricMap π x), ← barycentricMap_apply π x, sub_self]
      rw [integral_const_mul, hzero, mul_zero, add_zero, integral_const, probReal_univ, one_smul]
    linarith [sq_nonneg ‖x - barycentricMap π x‖]
  have hint_c_π : Integrable (fun z : Euc d × Euc d ↦ ‖barycentricMap π z.1 - z.2‖ ^ 2) π :=
    (integrable_map_measure hint_c.aestronglyMeasurable hmeas_map.aemeasurable).mp (by
      simpa [barycentricCoupling_apply] using hint_c)
  rw [← Measure.integral_condKernel hint_c_π,
    ← Measure.integral_condKernel (integrable_norm_sq_coupling hπ)]
  exact integral_mono_ae hint_c_π.integral_condKernel
    (integrable_norm_sq_coupling hπ).integral_condKernel hcond_le

/-- Kantorovich dominance relation (KDR) $\mu \preceq_{\mathrm{K}} \nu$: there exists
$\pi \in \Pi(\mu,\nu)$ such that $\int \langle x - b_\nu, y - x \rangle \, d\pi(x,y) = 0$. -/
def kdr {d : ℕ} (μ ν : W2Space d) : Prop :=
  ∃ π : Measure (Euc d × Euc d), isCoupling π μ ν ∧
    ∫ z : Euc d × Euc d, ⟪z.1 - w2Mean ν, z.2 - z.1⟫ ∂π = 0

theorem kdr_def {d : ℕ} (μ ν : W2Space d) :
    kdr μ ν = (∃ π : Measure (Euc d × Euc d), isCoupling π μ ν ∧
      ∫ z : Euc d × Euc d, ⟪z.1 - w2Mean ν, z.2 - z.1⟫ ∂π = 0) := by rfl

@[simp, grind =]
theorem kdr_iff {d : ℕ} {μ ν : W2Space d} :
    kdr μ ν ↔ ∃ π : Measure (Euc d × Euc d), isCoupling π μ ν ∧
      ∫ z : Euc d × Euc d, ⟪z.1 - w2Mean ν, z.2 - z.1⟫ ∂π = 0 := by rfl

theorem kdr_iff_centered {d : ℕ} {μ ν : W2Space d} (hν : isCentered ν) :
    kdr μ ν ↔ ∃ π : Measure (Euc d × Euc d), isCoupling π μ ν ∧
      ∫ z : Euc d × Euc d, ⟪z.1, z.2 - z.1⟫ ∂π = 0 := by
  have hm : w2Mean ν = 0 := isCentered_iff.mp hν
  simp only [kdr_iff, hm, sub_zero]

/-- KDR discrepancy functional
$D(\mu, \nu) = \sup_{\pi \in \Pi(\mu, \nu)} \int \langle x - b_\nu, y - x \rangle \, d\pi(x,y)$.
(For centered $\nu$, $b_\nu = 0$, matching equation `(weakconvexorder3)`.) -/
def kdrDiscrepancy {d : ℕ} (μ ν : W2Space d) : ℝ :=
  sSup {r : ℝ | ∃ π : Measure (Euc d × Euc d), isCoupling π μ ν ∧
    r = ∫ z : Euc d × Euc d, ⟪z.1 - w2Mean ν, z.2 - z.1⟫ ∂π}

theorem kdrDiscrepancy_def {d : ℕ} (μ ν : W2Space d) :
    kdrDiscrepancy μ ν = sSup {r : ℝ | ∃ π : Measure (Euc d × Euc d), isCoupling π μ ν ∧
      r = ∫ z : Euc d × Euc d, ⟪z.1 - w2Mean ν, z.2 - z.1⟫ ∂π} := by rfl

/-- KDR sublevel
$\mathcal{M}_\nu^K = \{\mu \in \mathcal{P}_2(\mathbb{R}^d) \mid \mu \preceq_{\mathrm{K}} \nu\}$. -/
def kdrSublevel {d : ℕ} (ν : W2Space d) : Set (W2Space d) :=
  {μ | kdr μ ν}

theorem kdrSublevel_def {d : ℕ} (ν : W2Space d) :
    kdrSublevel ν = {μ | kdr μ ν} := by rfl

@[simp, grind =]
theorem mem_kdrSublevel_iff {d : ℕ} {ν μ : W2Space d} :
    μ ∈ kdrSublevel ν ↔ kdr μ ν := by rfl

/-- Domain-restricted KDR sublevel
$\mathcal{M}_{\nu, \Omega}^K = \{\mu \in \mathcal{P}_2(\Omega) \mid \mu \preceq_{\mathrm{K}} \nu\}$.
-/
def kdrSublevelOn {d : ℕ} (ν : W2Space d) (Ω : Set (Euc d)) : Set (W2Space d) :=
  {μ | isSupportedIn Ω μ ∧ kdr μ ν}

theorem kdrSublevelOn_def {d : ℕ} (ν : W2Space d) (Ω : Set (Euc d)) :
    kdrSublevelOn ν Ω = {μ | isSupportedIn Ω μ ∧ kdr μ ν} := by rfl

@[simp, grind =]
theorem mem_kdrSublevelOn_iff {d : ℕ} {ν μ : W2Space d} {Ω : Set (Euc d)} :
    μ ∈ kdrSublevelOn ν Ω ↔ isSupportedIn Ω μ ∧ kdr μ ν := by rfl

/-- Optimizer set for the self-consistent denoising problem `(2)`. -/
def selfConsistOptSet {d : ℕ} (D : Set (W2Space d)) (ν : W2Space d) : Set (W2Space d) :=
  {μ ∈ D ∩ convexOrderSublevel ν | ∀ ξ ∈ D, ∀ π, isMartingaleCoupling π ξ ν →
    ∃ π₀, isMartingaleCoupling π₀ μ ν ∧
      ∫ z, ‖z.1 - z.2‖ ^ 2 ∂π₀ ≤ ∫ z, ‖z.1 - z.2‖ ^ 2 ∂π}

theorem selfConsistOptSet_def {d : ℕ} (D : Set (W2Space d)) (ν : W2Space d) :
    selfConsistOptSet D ν =
      {μ ∈ D ∩ convexOrderSublevel ν | ∀ ξ ∈ D, ∀ π, isMartingaleCoupling π ξ ν →
        ∃ π₀, isMartingaleCoupling π₀ μ ν ∧
          ∫ z, ‖z.1 - z.2‖ ^ 2 ∂π₀ ≤ ∫ z, ‖z.1 - z.2‖ ^ 2 ∂π} := by rfl

/-- Optimizer set for the convex-order variance maximization problem `(4)`. -/
def maxVarOptSet {d : ℕ} (D : Set (W2Space d)) (ν : W2Space d) : Set (W2Space d) :=
  {μ ∈ D ∩ convexOrderSublevel ν | ∀ ξ ∈ D ∩ convexOrderSublevel ν,
    w2Variance ξ ≤ w2Variance μ}

theorem maxVarOptSet_def {d : ℕ} (D : Set (W2Space d)) (ν : W2Space d) :
    maxVarOptSet D ν = {μ ∈ D ∩ convexOrderSublevel ν | ∀ ξ ∈ D ∩ convexOrderSublevel ν,
      w2Variance ξ ≤ w2Variance μ} := by rfl

/-- Optimizer set for the relaxed $W_2^2$ projection problem `(5)`. -/
def relaxedOptSet {d : ℕ} (D : Set (W2Space d)) (ν : W2Space d) : Set (W2Space d) :=
  {μ ∈ D | ∀ ξ ∈ D, w2Sq μ ν ≤ w2Sq ξ ν}

theorem relaxedOptSet_def {d : ℕ} (D : Set (W2Space d)) (ν : W2Space d) :
    relaxedOptSet D ν = {μ ∈ D | ∀ ξ ∈ D, w2Sq μ ν ≤ w2Sq ξ ν} := by rfl

/-- Optimizer set for the KDR variance maximization problem `(12)`. -/
def kdrOptSet {d : ℕ} (D : Set (W2Space d)) (ν : W2Space d) (Ω : Set (Euc d)) :
    Set (W2Space d) :=
  {μ ∈ D ∩ kdrSublevelOn ν Ω | ∀ ξ ∈ D ∩ kdrSublevelOn ν Ω,
    w2Variance ξ ≤ w2Variance μ}

theorem kdrOptSet_def {d : ℕ} (D : Set (W2Space d)) (ν : W2Space d) (Ω : Set (Euc d)) :
    kdrOptSet D ν Ω = {μ ∈ D ∩ kdrSublevelOn ν Ω | ∀ ξ ∈ D ∩ kdrSublevelOn ν Ω,
      w2Variance ξ ≤ w2Variance μ} := by rfl

@[simp, grind =]
theorem mem_selfConsistOptSet_iff {d : ℕ} {D : Set (W2Space d)} {ν μ : W2Space d} :
    μ ∈ selfConsistOptSet D ν ↔
      (μ ∈ D ∧ convexOrder μ ν) ∧
        ∀ ξ ∈ D, ∀ π : Measure (Euc d × Euc d), isMartingaleCoupling π ξ ν →
          ∃ π₀ : Measure (Euc d × Euc d), isMartingaleCoupling π₀ μ ν ∧
            ∫ z : Euc d × Euc d, ‖z.1 - z.2‖ ^ 2 ∂π₀ ≤
              ∫ z : Euc d × Euc d, ‖z.1 - z.2‖ ^ 2 ∂π := by
  simp only [selfConsistOptSet, Set.mem_inter_iff, mem_convexOrderSublevel_iff]; rfl

@[simp, grind =]
theorem mem_maxVarOptSet_iff {d : ℕ} {D : Set (W2Space d)} {ν μ : W2Space d} :
    μ ∈ maxVarOptSet D ν ↔ μ ∈ D ∧ convexOrder μ ν ∧
      ∀ ξ ∈ D, convexOrder ξ ν → w2Variance ξ ≤ w2Variance μ := by
  simp only [maxVarOptSet, Set.mem_sep_iff, Set.mem_inter_iff, mem_convexOrderSublevel_iff,
    and_imp, and_assoc]

@[simp, grind =]
theorem mem_relaxedOptSet_iff {d : ℕ} {D : Set (W2Space d)} {ν μ : W2Space d} :
    μ ∈ relaxedOptSet D ν ↔ μ ∈ D ∧ ∀ ξ ∈ D, w2Sq μ ν ≤ w2Sq ξ ν := by
  rfl

@[simp, grind =]
theorem mem_kdrOptSet_iff {d : ℕ} {D : Set (W2Space d)} {ν μ : W2Space d} {Ω : Set (Euc d)} :
    μ ∈ kdrOptSet D ν Ω ↔ μ ∈ D ∧ isSupportedIn Ω μ ∧ kdr μ ν ∧
      ∀ ξ ∈ D, isSupportedIn Ω ξ → kdr ξ ν → w2Variance ξ ≤ w2Variance μ := by
  simp only [kdrOptSet, Set.mem_sep_iff, Set.mem_inter_iff, mem_kdrSublevelOn_iff,
    and_imp, and_assoc]

/-- Dilation map $x \mapsto \lambda x$ on $\mathbb{R}^d$. -/
@[expose] def dilationMap {d : ℕ} (c : ℝ) (x : Euc d) : Euc d := c • x

theorem dilationMap_def {d : ℕ} (c : ℝ) : dilationMap (d := d) c = fun x ↦ c • x := by rfl

@[simp, grind =]
theorem dilationMap_apply {d : ℕ} (c : ℝ) (x : Euc d) : dilationMap c x = c • x := by rfl

/-- Translation map $T_k(x) = x + k$ on $\mathbb{R}^d$. -/
@[expose] def translateMap {d : ℕ} (k x : Euc d) : Euc d := x + k

theorem translateMap_def {d : ℕ} (k : Euc d) : translateMap (d := d) k = fun x ↦ x + k := by rfl

@[simp, grind =]
theorem translateMap_apply {d : ℕ} (k x : Euc d) : translateMap k x = x + k := by rfl

/-- Pushforward dilation $\lambda_\# \mu$ on $\mathcal{P}_2(\mathbb{R}^d)$. -/
def dilation {d : ℕ} (c : ℝ) (μ : W2Space d) : W2Space d :=
  TauCeti.WassersteinSpace.map (fun x : Euc d ↦ c • x) (fun _ ↦ measurable_edist_right)
    (continuous_const_smul c).measurable (lipschitzWith_smul c) μ

theorem dilation_def {d : ℕ} (c : ℝ) (μ : W2Space d) :
    dilation c μ = TauCeti.WassersteinSpace.map (fun x : Euc d ↦ c • x)
      (fun _ ↦ measurable_edist_right) (continuous_const_smul c).measurable
      (lipschitzWith_smul c) μ := by rfl

@[simp, grind =]
theorem w2Measure_dilation {d : ℕ} (c : ℝ) (μ : W2Space d) :
    w2Measure (dilation c μ) = (w2Measure μ).map (fun x : Euc d ↦ c • x) := by
  rw [w2Measure_def, dilation_def]
  have h1 := congrArg ProbabilityMeasure.toMeasure
    (TauCeti.WassersteinSpace.coe_map (p := 2) (fun x : Euc d ↦ c • x)
      (fun _ ↦ measurable_edist_right) (continuous_const_smul c).measurable
      (lipschitzWith_smul c) μ)
  rwa [ProbabilityMeasure.toMeasure_map] at h1

/-- Pushforward translation $(T_k)_\# \mu$ on $\mathcal{P}_2(\mathbb{R}^d)$. -/
def translate {d : ℕ} (k : Euc d) (μ : W2Space d) : W2Space d :=
  TauCeti.WassersteinSpace.map (fun x : Euc d ↦ x + k) (fun _ ↦ measurable_edist_right)
    (continuous_add_const k).measurable (isometry_add_right k).lipschitzWith μ

theorem translate_def {d : ℕ} (k : Euc d) (μ : W2Space d) :
    translate k μ = TauCeti.WassersteinSpace.map (fun x : Euc d ↦ x + k)
      (fun _ ↦ measurable_edist_right) (continuous_add_const k).measurable
      (isometry_add_right k).lipschitzWith μ := by rfl

@[simp, grind =]
theorem w2Measure_translate {d : ℕ} (k : Euc d) (μ : W2Space d) :
    w2Measure (translate k μ) = (w2Measure μ).map (fun x : Euc d ↦ x + k) := by
  rw [w2Measure_def, translate_def]
  have h1 := congrArg ProbabilityMeasure.toMeasure
    (TauCeti.WassersteinSpace.coe_map (p := 2) (fun x : Euc d ↦ x + k)
      (fun _ ↦ measurable_edist_right) (continuous_add_const k).measurable
      (isometry_add_right k).lipschitzWith μ)
  rwa [ProbabilityMeasure.toMeasure_map] at h1

/-- Closure of a domain $\mathcal{D}$ under contractions $\lambda \in (0, 1)$. -/
def IsClosedUnderContractions {d : ℕ} (D : Set (W2Space d)) : Prop :=
  ∀ μ ∈ D, ∀ c : ℝ, 0 < c → c < 1 → dilation c μ ∈ D

theorem isClosedUnderContractions_def {d : ℕ} (D : Set (W2Space d)) :
    IsClosedUnderContractions D = (∀ μ ∈ D, ∀ c : ℝ, 0 < c → c < 1 → dilation c μ ∈ D) := by
  rfl

@[simp, grind =]
theorem isClosedUnderContractions_iff {d : ℕ} {D : Set (W2Space d)} :
    IsClosedUnderContractions D ↔ ∀ μ ∈ D, ∀ c : ℝ, 0 < c → c < 1 → dilation c μ ∈ D := by
  rfl

/-- Cone property of a domain $\mathcal{D}$: closed under dilations $\lambda \ge 0$. -/
def IsCone {d : ℕ} (D : Set (W2Space d)) : Prop :=
  ∀ μ ∈ D, ∀ c : ℝ, 0 ≤ c → dilation c μ ∈ D

theorem isCone_def {d : ℕ} (D : Set (W2Space d)) :
    IsCone D = (∀ μ ∈ D, ∀ c : ℝ, 0 ≤ c → dilation c μ ∈ D) := by rfl

@[simp, grind =]
theorem isCone_iff {d : ℕ} {D : Set (W2Space d)} :
    IsCone D ↔ ∀ μ ∈ D, ∀ c : ℝ, 0 ≤ c → dilation c μ ∈ D := by rfl

/-- Translation invariance of a domain $\mathcal{D}$ under $(T_k)_\#$. -/
def IsTranslationInvariant {d : ℕ} (D : Set (W2Space d)) : Prop :=
  ∀ μ ∈ D, ∀ k : Euc d, translate k μ ∈ D

theorem isTranslationInvariant_def {d : ℕ} (D : Set (W2Space d)) :
    IsTranslationInvariant D = (∀ μ ∈ D, ∀ k : Euc d, translate k μ ∈ D) := by rfl

@[simp, grind =]
theorem isTranslationInvariant_iff {d : ℕ} {D : Set (W2Space d)} :
    IsTranslationInvariant D ↔ ∀ μ ∈ D, ∀ k : Euc d, translate k μ ∈ D := by rfl

/-- Approachability of $\mathcal{D}$ from the interior with respect to $\nu$
(Definition `def: approachability`). -/
def IsApproachableFromInterior {d : ℕ} (D : Set (W2Space d)) (ν : W2Space d) : Prop :=
  ∀ μ ∈ D, μ ≠ diracW2 0 → kdr μ ν →
    ∃ μs : ℕ → W2Space d, (∀ n, μs n ∈ D) ∧ Tendsto μs atTop (𝓝 μ) ∧
      ∀ n, 0 < kdrDiscrepancy (μs n) ν

theorem isApproachableFromInterior_def {d : ℕ} (D : Set (W2Space d)) (ν : W2Space d) :
    IsApproachableFromInterior D ν = (∀ μ ∈ D, μ ≠ diracW2 0 → kdr μ ν →
      ∃ μs : ℕ → W2Space d, (∀ n, μs n ∈ D) ∧ Tendsto μs atTop (𝓝 μ) ∧
        ∀ n, 0 < kdrDiscrepancy (μs n) ν) := by rfl

@[simp, grind =]
theorem isApproachableFromInterior_iff {d : ℕ} {D : Set (W2Space d)} {ν : W2Space d} :
    IsApproachableFromInterior D ν ↔
      ∀ μ ∈ D, μ ≠ diracW2 0 → kdr μ ν →
        ∃ μs : ℕ → W2Space d, (∀ n, μs n ∈ D) ∧ Tendsto μs atTop (𝓝 μ) ∧
          ∀ n, 0 < kdrDiscrepancy (μs n) ν := by rfl

/-- Weak optimizer closedness of $\mathcal{D}$ with respect to $(\nu, \Omega)$
(Definition `recenter`). -/
def IsClosedUnderWeakOptimizers {d : ℕ} (D : Set (W2Space d)) (ν : W2Space d) (Ω : Set (Euc d)) :
    Prop :=
  ∀ μ ∈ kdrOptSet D ν Ω, ∃ π : Measure (Euc d × Euc d),
    ∃ hπ : isCoupling π μ ν,
      w2SecondMoment μ ≤ couplingInnerIntegral π ∧ barycentricMarginal hπ ∈ D

theorem isClosedUnderWeakOptimizers_def {d : ℕ} (D : Set (W2Space d)) (ν : W2Space d)
    (Ω : Set (Euc d)) :
    IsClosedUnderWeakOptimizers D ν Ω =
      (∀ μ ∈ kdrOptSet D ν Ω, ∃ π : Measure (Euc d × Euc d),
        ∃ hπ : isCoupling π μ ν,
          w2SecondMoment μ ≤ couplingInnerIntegral π ∧ barycentricMarginal hπ ∈ D) := by rfl

@[simp, grind =]
theorem isClosedUnderWeakOptimizers_iff {d : ℕ} {D : Set (W2Space d)} {ν : W2Space d}
    {Ω : Set (Euc d)} :
    IsClosedUnderWeakOptimizers D ν Ω ↔
      ∀ μ ∈ kdrOptSet D ν Ω, ∃ π : Measure (Euc d × Euc d),
        ∃ hπ : isCoupling π μ ν,
          w2SecondMoment μ ≤ couplingInnerIntegral π ∧ barycentricMarginal hπ ∈ D := by rfl

end BarycentricAndKDR

end Papers.arxiv_2502_02925
