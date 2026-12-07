module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William De Deyn, Michael Herty, Giovanni
   Samaey, "Mean-Field Model for Two-Layer Neural Networks Trained with Consensus-Based
   Optimization", arXiv:2511.21466 (v3), https://arxiv.org/abs/2511.21466. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling
public import PaperLib.MeasureTheory.OptimalTransport.LocationScatterBarycenter
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.MeasureTheory.OptimalTransport.Monge
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Barycenter.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Barycenter.Uniqueness.Euclidean
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.FrechetMean
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Geodesic.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space

/-!
# Optimal Transport CBO Dynamics and Weighted Fréchet Means

This module formalizes the infinite-width optimal transport CBO framework and Proposition 1 from
Section 5.1 (*The infinite width model ($M \to \infty$)*) of De Deyn, Herty, and Samaey
(`arXiv:2511.21466v3`), proved under standard Lean axioms:

1. **Gibbs weights and weighted quadratic Fréchet functionals** (`Finset.softmax`,
   `otGibbsWeightsNN`, `weightedQuadraticFrechetEnergy`): simplex normalization via `Finset.softmax`
   and specialization to $\mathbb{R}^d$ and $\mathcal{P}_2(\mathbb{R}^d)$.
2. **Weighted Fréchet mean characterization (Proposition 1)**: exact bias-variance decomposition
   and global minimizer characterization in $\mathbb{R}^d$ and $\mathcal{P}_2(\mathbb{R}^d)$
   (`isMinOn_weightedQuadraticFrechetEnergy_iff_eq_sum_smul`,
   `isFrechetBarycenter_euclidean_iff_eq_sum_smul`,
   `isMinOn_weightedQuadraticFrechetEnergy_wasserstein_iff_isFrechetBarycenter`), plus existence
   and Haar-regular uniqueness in $\mathcal{P}_2(\mathbb{R}^d)$.
3. **Optimal transport CBO particle dynamics** (`otCboNextMeasure`, `otCboUpdate`,
   `otCboEnsembleStep`, `otMultiTaskCboStep`): geodesic segment and constant-speed contraction
   along Kantorovich-optimal transport maps (`isGeodesicSegment_otCboUpdate`,
   `dist_otCboUpdate_target`), and Brenier map existence for absolutely continuous particle laws.

The empirical barycenter counterexample to Proposition 2 and its sharp repaired theorems are
formalized in the companion modules `Papers.«arxiv-2511.21466».EmpiricalBarycenterCounterexample`
and `Papers.«arxiv-2511.21466».EmpiricalBarycenterRepairs`.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2511.21466»`:

- `isWeightVec_softmax_gibbs`, `otGibbsWeightsNN`,
- `weightedQuadraticFrechetEnergy`, `weightedQuadraticFrechetEnergy_eq_half_norm_sub_sq_add`,
- `isMinOn_weightedQuadraticFrechetEnergy_iff_eq_sum_smul`,
- `isFrechetBarycenter_euclidean_iff_eq_sum_smul`,
- `isMinOn_weightedQuadraticFrechetEnergy_wasserstein_iff_isFrechetBarycenter`,
- `exists_isMinOn_weightedQuadraticFrechetEnergy_gibbs_wasserstein`,
- `subsingleton_isMinOn_weightedQuadraticFrechetEnergy_gibbs_wasserstein`,
- `isMinOn_weightedQuadraticFrechetEnergy_multiTask_gibbs_wasserstein_iff`,
- `otCboNextMeasure`, `otCboUpdate`, `isGeodesicSegment_otCboUpdate`,
- `dist_source_otCboUpdate`, `dist_otCboUpdate_target`, `dist_otCboUpdate_target_lt`,
- `exists_otCboOptimalMaps_of_absolutelyContinuous`, `otCboEnsembleStep`,
- `otMultiTaskCboStep`, `dist_otMultiTaskCboStep_target`.

## Source correspondence

- `main.tex` (Section 5.1, `\label{limit_M}`):
  - Single-task OT-CBO (`\eqref{sec4:ot_dynamics}`–`\eqref{eq:barycenter}`): `Finset.softmax`,
    `weightedQuadraticFrechetEnergy`, `otCboNextMeasure`, `otCboUpdate`, `otCboEnsembleStep`,
    `isGeodesicSegment_otCboUpdate`, `dist_otCboUpdate_target`.
  - Multi-task OT-CBO (Equations (393)–(401)):
    `isMinOn_weightedQuadraticFrechetEnergy_multiTask_gibbs_wasserstein_iff`, `otMultiTaskCboStep`.
  - Proposition 1 (`\label{Proposition1}`, `\eqref{eq:frechet_mean}`):
    `isMinOn_weightedQuadraticFrechetEnergy_iff_eq_sum_smul`,
    `isFrechetBarycenter_euclidean_iff_eq_sum_smul`,
    `isMinOn_weightedQuadraticFrechetEnergy_wasserstein_iff_isFrechetBarycenter`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2511_21466

/-! ### 1. Gibbs weights and weighted quadratic Fréchet functionals -/

section GibbsAndEnergy

section Gibbs

variable {α_type : Type*} {N : ℕ} (α : ℝ) (R : α_type → ℝ) (z : Fin N → α_type)

/-- For `0 < N`, Gibbs-Boltzmann weights `Finset.univ.softmax (fun m : Fin N ↦ -α * R (z m))`
form a normalized nonnegative weight vector (`MeasureTheory.IsWeightVec`). -/
theorem isWeightVec_softmax_gibbs (hN : 0 < N) :
    MeasureTheory.IsWeightVec (Finset.univ.softmax fun m : Fin N ↦ -α * R (z m)) :=
  ⟨fun n ↦ Finset.softmax_nonneg Finset.univ _ n,
    Finset.sum_softmax ⟨⟨0, hN⟩, Finset.mem_univ _⟩ _⟩

/-- Nonnegative `ℝ≥0`-valued Gibbs weights built from `Finset.univ.softmax`. -/
abbrev otGibbsWeightsNN (n : Fin N) : ℝ≥0 :=
  ⟨Finset.univ.softmax (fun m : Fin N ↦ -α * R (z m)) n,
    Finset.softmax_nonneg Finset.univ _ n⟩

/-- For `0 < N`, `otGibbsWeightsNN` is nonzero at every index. -/
theorem otGibbsWeightsNN_ne_zero (hN : 0 < N) (n : Fin N) : otGibbsWeightsNN α R z n ≠ 0 :=
  fun h ↦ (Finset.softmax_pos ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    (fun m : Fin N ↦ -α * R (z m)) n).ne' (congrArg NNReal.toReal h)

/-- For `0 < N`, the `ℝ≥0` Gibbs weights sum to `1`. -/
theorem sum_otGibbsWeightsNN_eq_one (hN : 0 < N) :
    ∑ n : Fin N, otGibbsWeightsNN α R z n = 1 := by
  apply NNReal.coe_injective
  push_cast
  exact Finset.sum_softmax ⟨⟨0, hN⟩, Finset.mem_univ _⟩ _

end Gibbs

/-- Weighted quadratic Fréchet objective $F(v) = \frac{1}{2} \sum_{n=1}^N w_n d(v, x_n)^2$
on any pseudometric space `X`. -/
def weightedQuadraticFrechetEnergy {X : Type*} [PseudoMetricSpace X] {N : ℕ}
    (w : Fin N → ℝ) (x : Fin N → X) (v : X) : ℝ :=
  (1 / 2 : ℝ) * ∑ n : Fin N, w n * dist v (x n) ^ 2

/-- Definitional equation for `weightedQuadraticFrechetEnergy`. -/
theorem weightedQuadraticFrechetEnergy_def {X : Type*} [PseudoMetricSpace X] {N : ℕ}
    (w : Fin N → ℝ) (x : Fin N → X) (v : X) :
    weightedQuadraticFrechetEnergy w x v =
      (1 / 2 : ℝ) * ∑ n : Fin N, w n * dist v (x n) ^ 2 := rfl

/-- For nonnegative weights, `weightedQuadraticFrechetEnergy` is nonnegative. -/
theorem weightedQuadraticFrechetEnergy_nonneg {X : Type*} [PseudoMetricSpace X] {N : ℕ}
    {w : Fin N → ℝ} (hw : ∀ n, 0 ≤ w n) (x : Fin N → X) (v : X) :
    0 ≤ weightedQuadraticFrechetEnergy w x v :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun n _ ↦ mul_nonneg (hw n) (sq_nonneg _))

/-- On a seminormed group, `weightedQuadraticFrechetEnergy` writes in terms of squared norms. -/
theorem weightedQuadraticFrechetEnergy_normed {E : Type*} [SeminormedAddCommGroup E] {N : ℕ}
    (w : Fin N → ℝ) (θ : Fin N → E) (v : E) :
    weightedQuadraticFrechetEnergy w θ v =
      (1 / 2 : ℝ) * ∑ n : Fin N, w n * ‖v - θ n‖ ^ 2 := by
  simp only [weightedQuadraticFrechetEnergy_def, dist_eq_norm]

/-- `weightedQuadraticFrechetEnergy w x` is continuous on `X`. -/
theorem continuous_weightedQuadraticFrechetEnergy {X : Type*} [PseudoMetricSpace X] {N : ℕ}
    (w : Fin N → ℝ) (x : Fin N → X) : Continuous (weightedQuadraticFrechetEnergy w x) := by
  unfold weightedQuadraticFrechetEnergy; fun_prop

end GibbsAndEnergy

/-! ### 2. Proposition 1: Weighted Fréchet mean in Euclidean and Wasserstein spaces -/

section PropositionOne

/-- Bias-variance decomposition of the weighted quadratic Fréchet objective on a real inner
product space around the weighted average $\bar{v} = \sum_{n=1}^N w_n \theta_n$. -/
theorem weightedQuadraticFrechetEnergy_eq_half_norm_sub_sq_add
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {N : ℕ}
    {w : Fin N → ℝ} (hw : MeasureTheory.IsWeightVec w) (θ : Fin N → E) (v : E) :
    weightedQuadraticFrechetEnergy w θ v =
      (1 / 2 : ℝ) * ‖v - ∑ n : Fin N, w n • θ n‖ ^ 2 +
        weightedQuadraticFrechetEnergy w θ (∑ n : Fin N, w n • θ n) := by
  rw [weightedQuadraticFrechetEnergy_normed, weightedQuadraticFrechetEnergy_normed,
    Finset.univ.sum_mul_norm_sub_sq_eq hw.sum_eq_one v θ]
  ring

/-- **Proposition 1 (Euclidean part)**: for any normalized nonnegative weight vector `w`, a point
`v` minimizes $F(v) = \frac{1}{2}\sum_{n=1}^N w_n \|v - \theta_n\|^2$ over `E` (in particular
`EuclideanSpace ℝ (Fin d)`) if and only if $v = \sum_{n=1}^N w_n \theta_n$. -/
theorem isMinOn_weightedQuadraticFrechetEnergy_iff_eq_sum_smul
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {N : ℕ}
    {w : Fin N → ℝ} (hw : MeasureTheory.IsWeightVec w) (θ : Fin N → E) (v : E) :
    IsMinOn (weightedQuadraticFrechetEnergy w θ) Set.univ v ↔ v = ∑ n : Fin N, w n • θ n := by
  set vBar := ∑ n : Fin N, w n • θ n
  rw [isMinOn_univ_iff]
  refine ⟨fun hmin ↦ ?_, fun hv z ↦ ?_⟩
  · have hle := hmin vBar
    rw [weightedQuadraticFrechetEnergy_eq_half_norm_sub_sq_add hw θ v] at hle
    have hsq : ‖v - vBar‖ ^ 2 ≤ 0 := by linarith
    exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hsq (sq_nonneg _))))
  · rw [hv, weightedQuadraticFrechetEnergy_eq_half_norm_sub_sq_add hw θ z]
    linarith [sq_nonneg ‖z - vBar‖]

/-- **Proposition 1 (Euclidean consensus point specialization)**: with Gibbs weights
`Finset.univ.softmax (fun m : Fin N ↦ -α * R (θ m))`, the unique global minimizer of
`weightedQuadraticFrechetEnergy` is the classical CBO consensus point
$\sum_{n=1}^N \beta_\alpha(\theta_n) \theta_n$. -/
theorem isMinOn_weightedQuadraticFrechetEnergy_gibbs_iff
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {N : ℕ} (hN : 0 < N)
    (α : ℝ) (R : E → ℝ) (θ : Fin N → E) (v : E) :
    IsMinOn (weightedQuadraticFrechetEnergy
      (Finset.univ.softmax fun m : Fin N ↦ -α * R (θ m)) θ) Set.univ v ↔
      v = ∑ n : Fin N, Finset.univ.softmax (fun m : Fin N ↦ -α * R (θ m)) n • θ n :=
  isMinOn_weightedQuadraticFrechetEnergy_iff_eq_sum_smul
    (isWeightVec_softmax_gibbs α R θ hN) θ v

/-- On a normed additive commutative group, `TauCeti.IsFrechetBarycenter 2` of
$\sum_{n=1}^N w_n \delta_{\theta_n}$ coincides with global minimization of
`weightedQuadraticFrechetEnergy`. -/
theorem isFrechetBarycenter_euclidean_iff_isMinOn
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {N : ℕ} (w : Fin N → ℝ≥0) (θ : Fin N → E) (v : E) :
    TauCeti.IsFrechetBarycenter 2 (∑ n : Fin N, w n • Measure.dirac (θ n)) v ↔
      IsMinOn (weightedQuadraticFrechetEnergy (fun n ↦ (w n : ℝ)) θ) Set.univ v := by
  set P : Measure E := ∑ n : Fin N, w n • Measure.dirac (θ n)
  have hm : ∀ z : E, AEMeasurable (fun y : E ↦ edist z y) P := fun z ↦
    (continuous_const.edist continuous_id).measurable.aemeasurable
  have hpow (z : E) :
      TauCeti.frechetPower 2 P z =
        ENNReal.ofReal (∑ n : Fin N, (w n : ℝ) * dist z (θ n) ^ 2) := by
    rw [TauCeti.frechetPower_sum_smul_dirac,
      ENNReal.ofReal_sum_of_nonneg (fun n _ ↦ by positivity)]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [ENNReal.toReal_ofNat, ENNReal.rpow_two, edist_dist,
      ENNReal.ofReal_mul (w n).coe_nonneg, ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_pow dist_nonneg]
    rfl
  have hrad : TauCeti.frechetRadius 2 P v ≠ ∞ := by
    intro htop
    have h := TauCeti.frechetRadius_rpow_eq_frechetPower two_ne_zero ENNReal.ofNat_ne_top (hm v)
    rw [htop, ENNReal.top_rpow_of_pos (by simp), hpow v] at h
    exact ENNReal.ofReal_ne_top h.symm
  rw [TauCeti.isFrechetBarycenter_iff_forall_frechetPower_le two_ne_zero ENNReal.ofNat_ne_top hm,
    and_iff_right hrad, isMinOn_univ_iff]
  refine forall_congr' fun z ↦ ?_
  rw [hpow v, hpow z, ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun n _ ↦ by positivity),
    weightedQuadraticFrechetEnergy_def, weightedQuadraticFrechetEnergy_def]
  constructor <;> intro h <;> linarith

/-- On a real inner product space, `TauCeti.IsFrechetBarycenter 2` of
$\sum_{n=1}^N w_n \delta_{\theta_n}$ holds if and only if $v = \sum_{n=1}^N w_n \theta_n$. -/
theorem isFrechetBarycenter_euclidean_iff_eq_sum_smul
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {N : ℕ} {w : Fin N → ℝ≥0} (hw : ∑ n : Fin N, w n = 1)
    (θ : Fin N → E) (v : E) :
    TauCeti.IsFrechetBarycenter 2 (∑ n : Fin N, w n • Measure.dirac (θ n)) v ↔
      v = ∑ n : Fin N, (w n : ℝ) • θ n := by
  have hw' : MeasureTheory.IsWeightVec (fun n ↦ (w n : ℝ)) :=
    ⟨fun n ↦ (w n).coe_nonneg, by rw [← NNReal.coe_one, ← hw]; push_cast; rfl⟩
  exact (isFrechetBarycenter_euclidean_iff_isMinOn w θ v).trans
    (isMinOn_weightedQuadraticFrechetEnergy_iff_eq_sum_smul hw' θ v)

/-- **Proposition 1 (Wasserstein space part)**: on a Polish metric space `X` (in particular
$\mathbb{R}^d$), a law $\nu \in \mathcal{P}_2(X)$ minimizes the weighted quadratic Wasserstein
energy $\frac{1}{2}\sum_{n=1}^N w_n W_2^2(\nu, \mu_n)$ if and only if $\nu$ is a $2$-Fréchet
barycenter of $\sum_{n=1}^N w_n \delta_{\mu_n}$ in $\mathcal{P}_2(X)$. -/
theorem isMinOn_weightedQuadraticFrechetEnergy_wasserstein_iff_isFrechetBarycenter
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [CompleteSpace X] {N : ℕ} (w : Fin N → ℝ≥0)
    (μ : Fin N → TauCeti.WassersteinSpace 2 X) (ν : TauCeti.WassersteinSpace 2 X) :
    IsMinOn (weightedQuadraticFrechetEnergy (fun n ↦ (w n : ℝ)) μ) Set.univ ν ↔
      TauCeti.IsFrechetBarycenter 2 (∑ n : Fin N, w n • Measure.dirac (μ n)) ν := by
  rw [TauCeti.WassersteinSpace.isFrechetBarycenter_sum_smul_dirac_iff_isMinOn
    ENNReal.ofNat_ne_top μ ν, isMinOn_univ_iff, isMinOn_univ_iff]
  have hsum (z : TauCeti.WassersteinSpace 2 X) :
      ENNReal.ofReal (∑ n : Fin N, (w n : ℝ) * dist z (μ n) ^ 2) =
        ∑ n : Fin N, (w n : ℝ≥0∞) *
          TauCeti.wassersteinEDist 2 ((z : ProbabilityMeasure X) : Measure X)
            ((μ n : ProbabilityMeasure X) : Measure X) ^ (2 : ℝ≥0∞).toReal := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun n _ ↦ by positivity)]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hfin := TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist z (μ n)
    rw [ENNReal.ofReal_mul (w n).coe_nonneg, ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_pow dist_nonneg, TauCeti.WassersteinSpace.dist_def,
      ENNReal.ofReal_toReal hfin, ENNReal.toReal_ofNat, ENNReal.rpow_two]
  refine forall_congr' fun z ↦ ?_
  rw [← hsum ν, ← hsum z,
    ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun n _ ↦ by positivity),
    weightedQuadraticFrechetEnergy_def, weightedQuadraticFrechetEnergy_def]
  constructor <;> intro h <;> linarith

/-- **Proposition 1 (Gibbs-weighted Wasserstein barycenter characterization)**: on
`EuclideanSpace ℝ (Fin d)`, $\nu \in \mathcal{P}_2(\mathbb{R}^d)$ minimizes the OT-CBO barycenter
objective with Gibbs weights `Finset.univ.softmax (fun m : Fin N ↦ -α * R (μ m))` if and only if
$\nu$ is a $2$-Fréchet barycenter of $\sum_{n=1}^N \beta_\alpha(\mu_n) \delta_{\mu_n}$. -/
theorem isMinOn_weightedQuadraticFrechetEnergy_gibbs_wasserstein_iff
    {d N : ℕ} (α : ℝ) (R : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)) → ℝ)
    (μ : Fin N → TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)))
    (ν : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))) :
    IsMinOn (weightedQuadraticFrechetEnergy
      (Finset.univ.softmax fun m : Fin N ↦ -α * R (μ m)) μ) Set.univ ν ↔
      TauCeti.IsFrechetBarycenter 2
        (∑ n : Fin N, otGibbsWeightsNN α R μ n • Measure.dirac (μ n)) ν :=
  isMinOn_weightedQuadraticFrechetEnergy_wasserstein_iff_isFrechetBarycenter
    (otGibbsWeightsNN α R μ) μ ν

/-- Existence of a Gibbs-weighted Wasserstein barycenter in
$\mathcal{P}_2(\mathbb{R}^d)$ for every nonempty ensemble (`0 < N`). -/
theorem exists_isMinOn_weightedQuadraticFrechetEnergy_gibbs_wasserstein
    {d N : ℕ} (hN : 0 < N) (α : ℝ)
    (R : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)) → ℝ)
    (μ : Fin N → TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))) :
    ∃ νBar : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)),
      IsMinOn (weightedQuadraticFrechetEnergy
        (Finset.univ.softmax fun m : Fin N ↦ -α * R (μ m)) μ) Set.univ νBar := by
  obtain ⟨νBar, hνBar⟩ :=
    TauCeti.WassersteinSpace.exists_isFrechetBarycenter_sum_smul_dirac (p := 2)
      ENNReal.ofNat_ne_top (sum_otGibbsWeightsNN_eq_one α R μ hN) μ
  exact ⟨νBar,
    (isMinOn_weightedQuadraticFrechetEnergy_gibbs_wasserstein_iff α R μ νBar).2 hνBar⟩

/-- Uniqueness of the Gibbs-weighted Wasserstein barycenter in $\mathcal{P}_2(\mathbb{R}^d)$
when at least one particle measure $\mu_{n_0}$ is absolutely continuous with respect to Lebesgue
measure `volume`. -/
theorem subsingleton_isMinOn_weightedQuadraticFrechetEnergy_gibbs_wasserstein
    {d N : ℕ} (hN : 0 < N) (α : ℝ)
    (R : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)) → ℝ)
    (μ : Fin N → TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)))
    (n₀ : Fin N)
    (hμ₀ : ((μ n₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
      Measure (EuclideanSpace ℝ (Fin d))) ≪ volume) :
    {νBar | IsMinOn (weightedQuadraticFrechetEnergy
      (Finset.univ.softmax fun m : Fin N ↦ -α * R (μ m)) μ) Set.univ νBar}.Subsingleton := by
  intro ν₁ hν₁ ν₂ hν₂
  have hsub := TauCeti.WassersteinSpace.subsingleton_frechetBarycenters_two_sum_smul_dirac
    (ρ := volume) (w := otGibbsWeightsNN α R μ) (μ := μ) (j := n₀)
    (otGibbsWeightsNN_ne_zero α R μ hN n₀) hμ₀
  exact hsub
    (TauCeti.mem_frechetBarycenters.2
      ((isMinOn_weightedQuadraticFrechetEnergy_gibbs_wasserstein_iff α R μ ν₁).1 hν₁))
    (TauCeti.mem_frechetBarycenters.2
      ((isMinOn_weightedQuadraticFrechetEnergy_gibbs_wasserstein_iff α R μ ν₂).1 hν₂))

/-- Multi-task Gibbs-weighted Wasserstein barycenter characterization (Equation (401)) for
task `task : τ`. -/
theorem isMinOn_weightedQuadraticFrechetEnergy_multiTask_gibbs_wasserstein_iff
    {d N : ℕ} {τ : Type*} (α : ℝ)
    (R : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)) → τ → ℝ)
    (μ : Fin N → TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)))
    (task : τ) (ν : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))) :
    IsMinOn (weightedQuadraticFrechetEnergy
      (Finset.univ.softmax fun m : Fin N ↦ -α * R (μ m) task) μ) Set.univ ν ↔
      TauCeti.IsFrechetBarycenter 2
        (∑ n : Fin N, otGibbsWeightsNN α (fun x ↦ R x task) μ n • Measure.dirac (μ n)) ν :=
  isMinOn_weightedQuadraticFrechetEnergy_gibbs_wasserstein_iff α (fun x ↦ R x task) μ ν

end PropositionOne

/-! ### 3. Optimal transport CBO particle dynamics -/

section OTDynamics

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- Any map `T` with law `μBar` under `μ` (where `μBar ∈ P₂(E)`) belongs to `L²(μ; E)`. -/
theorem memLp_of_hasLaw_wassersteinSpace [SecondCountableTopology E] [OpensMeasurableSpace E]
    (μ μBar : TauCeti.WassersteinSpace 2 E) (T : E → E)
    (hT : HasLaw T ((μBar : ProbabilityMeasure E) : Measure E)
      ((μ : ProbabilityMeasure E) : Measure E)) :
    MemLp T 2 ((μ : ProbabilityMeasure E) : Measure E) :=
  TauCeti.memLp_of_hasFiniteMoment_map hT.aemeasurable (hT.map_eq.symm ▸ μBar.hasFiniteMoment)

variable [NormedSpace ℝ E]

/-- Deterministic OT-CBO pushforward measure
$\mu^{k+1} = ((1 - \Delta t)\mathrm{Id} + \Delta t T)_{\#}\mu^k$ on a normed space `E`. -/
def otCboNextMeasure (Δt : ℝ) (μ : TauCeti.WassersteinSpace 2 E) (T : E → E) : Measure E :=
  ((μ : ProbabilityMeasure E) : Measure E).map (fun x ↦ (1 - Δt) • x + Δt • T x)

/-- Definitional equation for `otCboNextMeasure`. -/
theorem otCboNextMeasure_def (Δt : ℝ) (μ : TauCeti.WassersteinSpace 2 E) (T : E → E) :
    otCboNextMeasure Δt μ T =
      ((μ : ProbabilityMeasure E) : Measure E).map (fun x ↦ (1 - Δt) • x + Δt • T x) := rfl

variable [SecondCountableTopology E] [BorelSpace E]

/-- If `T ∈ L²(μ; E)` for `μ ∈ P₂(E)`, then `(1 - Δt) • Id + Δt • T` belongs to `L²(μ; E)`. -/
theorem memLp_otCboPushforward (Δt : ℝ) (μ : TauCeti.WassersteinSpace 2 E) (T : E → E)
    (hT : MemLp T 2 ((μ : ProbabilityMeasure E) : Measure E)) :
    MemLp (fun x ↦ (1 - Δt) • x + Δt • T x) 2 ((μ : ProbabilityMeasure E) : Measure E) :=
  ((MeasureTheory.memLp_two_id_of_wassersteinSpace μ).const_smul (1 - Δt)).add
    (hT.const_smul Δt)

/-- When `T ∈ L²(μ; E)`, `otCboNextMeasure Δt μ T` has finite second moment. -/
theorem hasFiniteMoment_otCboNextMeasure (Δt : ℝ) (μ : TauCeti.WassersteinSpace 2 E) (T : E → E)
    (hT : MemLp T 2 ((μ : ProbabilityMeasure E) : Measure E)) :
    TauCeti.HasFiniteMoment 2 (otCboNextMeasure Δt μ T) := by
  have hm := memLp_otCboPushforward Δt μ T hT
  have hae := hm.aestronglyMeasurable.aemeasurable
  rw [otCboNextMeasure_def, TauCeti.hasFiniteMoment_map_iff_memLp_edist hae 0]
  exact (memLp_congr_eNorm hm.aestronglyMeasurable
    (measurable_edist_left.comp_aemeasurable hae).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ by simp [eDist_eq_eNorm_sub])).1 hm

/-- `otCboNextMeasure Δt μ T` is a probability measure whenever `T ∈ L²(μ; E)`. -/
theorem isProbabilityMeasure_otCboNextMeasure (Δt : ℝ) (μ : TauCeti.WassersteinSpace 2 E)
    (T : E → E) (hT : MemLp T 2 ((μ : ProbabilityMeasure E) : Measure E)) :
    IsProbabilityMeasure (otCboNextMeasure Δt μ T) := by
  rw [otCboNextMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (memLp_otCboPushforward Δt μ T hT).aemeasurable).2 inferInstance

/-- Deterministic OT-CBO single-particle update lifted to `TauCeti.WassersteinSpace 2 E`. -/
def otCboUpdate (Δt : ℝ) (μ : TauCeti.WassersteinSpace 2 E) (T : E → E)
    (hT : MemLp T 2 ((μ : ProbabilityMeasure E) : Measure E)) :
    TauCeti.WassersteinSpace 2 E :=
  TauCeti.WassersteinSpace.mk
    ⟨otCboNextMeasure Δt μ T, isProbabilityMeasure_otCboNextMeasure Δt μ T hT⟩
    (hasFiniteMoment_otCboNextMeasure Δt μ T hT)

/-- The underlying `Measure E` of `otCboUpdate Δt μ T hT` is `otCboNextMeasure Δt μ T`. -/
@[simp]
theorem otCboUpdate_toMeasure (Δt : ℝ) (μ : TauCeti.WassersteinSpace 2 E) (T : E → E)
    (hT : MemLp T 2 ((μ : ProbabilityMeasure E) : Measure E)) :
    ((otCboUpdate Δt μ T hT : ProbabilityMeasure E) : Measure E) = otCboNextMeasure Δt μ T :=
  congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk _ _)

/-- At step size `Δt = 0`, `otCboUpdate` leaves the particle measure unchanged. -/
@[simp]
theorem otCboUpdate_zero (μ : TauCeti.WassersteinSpace 2 E) (T : E → E)
    (hT : MemLp T 2 ((μ : ProbabilityMeasure E) : Measure E)) :
    otCboUpdate 0 μ T hT = μ := by
  apply TauCeti.WassersteinSpace.ext
  apply ProbabilityMeasure.toMeasure_injective
  rw [otCboUpdate_toMeasure, otCboNextMeasure_def]
  simp

/-- At step size `Δt = 1`, if `T` pushes `μ` to `μBar`, `otCboUpdate` reaches `μBar`. -/
theorem otCboUpdate_one_of_hasLaw (μ μBar : TauCeti.WassersteinSpace 2 E) (T : E → E)
    (hLaw : HasLaw T ((μBar : ProbabilityMeasure E) : Measure E)
      ((μ : ProbabilityMeasure E) : Measure E))
    (hT : MemLp T 2 ((μ : ProbabilityMeasure E) : Measure E)) :
    otCboUpdate 1 μ T hT = μBar := by
  apply TauCeti.WassersteinSpace.ext
  apply ProbabilityMeasure.toMeasure_injective
  rw [otCboUpdate_toMeasure, otCboNextMeasure_def]
  simpa using hLaw.map_eq

/-- Along a quadratic Kantorovich-optimal transport map `T` from `μ` to `μBar`, the OT-CBO
updates `t ↦ otCboUpdate t μ T hT` for `t ∈ [0, 1]` trace a constant-speed Wasserstein geodesic
segment in `P₂(E)` from `μ` to `μBar`. -/
theorem isGeodesicSegment_otCboUpdate [CompleteSpace E]
    (μ μBar : TauCeti.WassersteinSpace 2 E) (T : E → E)
    (hT : TauCeti.IsKantorovichOptimalTransportMap
      (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
      ((μ : ProbabilityMeasure E) : Measure E)
      ((μBar : ProbabilityMeasure E) : Measure E) T) :
    ∃ γ : ℝ → TauCeti.WassersteinSpace 2 E,
      TauCeti.IsGeodesicSegment γ μ μBar ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        γ t = otCboUpdate t μ T (memLp_of_hasLaw_wassersteinSpace μ μBar T hT.toHasLaw) := by
  set μM : Measure E := ((μ : ProbabilityMeasure E) : Measure E)
  set μBarM : Measure E := ((μBar : ProbabilityMeasure E) : Measure E)
  have hc : Continuous (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) :=
    TauCeti.continuous_ofReal_norm_sub_sq_div_two
  have hopt_half : TauCeti.IsOptimalCoupling
      (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
      (TauCeti.graphPlan T μM) μM μBarM :=
    (TauCeti.isKantorovichOptimalTransportMap_iff_isOptimalCoupling_graphPlan hT.toHasLaw
      hc.measurable.aemeasurable).1 hT
  have hopt_edist : TauCeti.IsOptimalCoupling
      (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ))
      (TauCeti.graphPlan T μM) μM μBarM :=
    TauCeti.isOptimalCoupling_edist_rpow_two_of_norm_sub_sq_div_two hopt_half
  obtain ⟨hπc, hπopt⟩ := (TauCeti.isOptimalCoupling_edist_rpow_iff measurable_edist two_ne_zero
    ENNReal.ofNat_ne_top).1 (by simpa only [ENNReal.toReal_ofNat] using hopt_edist)
  obtain ⟨γ, hγ, hγt⟩ :=
    TauCeti.WassersteinSpace.exists_isGeodesicSegment_map_smul_add_smul hπc hπopt
  refine ⟨γ, hγ, fun t ht ↦ ?_⟩
  apply TauCeti.WassersteinSpace.ext
  apply ProbabilityMeasure.toMeasure_injective
  rw [hγt t ht, otCboUpdate_toMeasure, otCboNextMeasure_def, TauCeti.graphPlan_def,
    AEMeasurable.map_map_of_aemeasurable (by fun_prop)
      (TauCeti.aemeasurable_prodMk_self hT.aemeasurable)]
  rfl

/-- Constant-speed distance from the source particle `μ` after an OT-CBO step of size
`Δt ∈ [0, 1]` along an optimal transport map `T` to `μBar`. -/
theorem dist_source_otCboUpdate [CompleteSpace E]
    (μ μBar : TauCeti.WassersteinSpace 2 E) (T : E → E)
    (hT : TauCeti.IsKantorovichOptimalTransportMap
      (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
      ((μ : ProbabilityMeasure E) : Measure E)
      ((μBar : ProbabilityMeasure E) : Measure E) T)
    {Δt : ℝ} (hΔt : Δt ∈ Set.Icc (0 : ℝ) 1) :
    dist μ (otCboUpdate Δt μ T (memLp_of_hasLaw_wassersteinSpace μ μBar T hT.toHasLaw)) =
      Δt * dist μ μBar := by
  obtain ⟨γ, hγ, hγt⟩ := isGeodesicSegment_otCboUpdate μ μBar T hT
  calc
    dist μ (otCboUpdate Δt μ T (memLp_of_hasLaw_wassersteinSpace μ μBar T hT.toHasLaw))
        = dist (γ 0) (γ Δt) := by rw [hγ.source, hγt Δt hΔt]
    _ = |0 - Δt| * dist μ μBar := hγ.dist_eq 0 (left_mem_Icc.2 zero_le_one) Δt hΔt
    _ = Δt * dist μ μBar := by rw [zero_sub, abs_neg, abs_of_nonneg hΔt.1]

/-- Constant-speed distance to the barycenter `μBar` after an OT-CBO step of size
`Δt ∈ [0, 1]` along an optimal transport map `T` to `μBar`. -/
theorem dist_otCboUpdate_target [CompleteSpace E]
    (μ μBar : TauCeti.WassersteinSpace 2 E) (T : E → E)
    (hT : TauCeti.IsKantorovichOptimalTransportMap
      (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
      ((μ : ProbabilityMeasure E) : Measure E)
      ((μBar : ProbabilityMeasure E) : Measure E) T)
    {Δt : ℝ} (hΔt : Δt ∈ Set.Icc (0 : ℝ) 1) :
    dist (otCboUpdate Δt μ T (memLp_of_hasLaw_wassersteinSpace μ μBar T hT.toHasLaw)) μBar =
      (1 - Δt) * dist μ μBar := by
  obtain ⟨γ, hγ, hγt⟩ := isGeodesicSegment_otCboUpdate μ μBar T hT
  calc
    dist (otCboUpdate Δt μ T (memLp_of_hasLaw_wassersteinSpace μ μBar T hT.toHasLaw)) μBar
        = dist (γ Δt) (γ 1) := by rw [hγt Δt hΔt, hγ.target]
    _ = |Δt - 1| * dist μ μBar := hγ.dist_eq Δt hΔt 1 (right_mem_Icc.2 zero_le_one)
    _ = (1 - Δt) * dist μ μBar := by rw [abs_of_nonpos (sub_nonpos.2 hΔt.2), neg_sub]

/-- Strict Wasserstein contraction toward `μBar` for `Δt ∈ (0, 1]` whenever `μ ≠ μBar`. -/
theorem dist_otCboUpdate_target_lt [CompleteSpace E]
    (μ μBar : TauCeti.WassersteinSpace 2 E) (T : E → E)
    (hT : TauCeti.IsKantorovichOptimalTransportMap
      (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
      ((μ : ProbabilityMeasure E) : Measure E)
      ((μBar : ProbabilityMeasure E) : Measure E) T)
    {Δt : ℝ} (hΔt : Δt ∈ Set.Ioc (0 : ℝ) 1) (hne : μ ≠ μBar) :
    dist (otCboUpdate Δt μ T (memLp_of_hasLaw_wassersteinSpace μ μBar T hT.toHasLaw)) μBar <
      dist μ μBar := by
  rw [dist_otCboUpdate_target μ μBar T hT ⟨hΔt.1.le, hΔt.2⟩]
  have hd : 0 < dist μ μBar := dist_pos.2 hne
  nlinarith [hΔt.1]

end OTDynamics

/-! ### 4. Ensemble and multi-task OT-CBO updates -/

section EnsembleOTDynamics

/-- Existence of Brenier quadratic optimal transport maps
$T_n : \mathbb{R}^{d+2} \to \mathbb{R}^{d+2}$ pushing each particle law
$\mu_n \in \mathcal{P}_2(\mathbb{R}^{d+2})$ onto $\bar{\mu}$ whenever $\mu_n$ is absolutely
continuous with respect to Lebesgue measure. -/
theorem exists_otCboOptimalMaps_of_absolutelyContinuous {d N : ℕ}
    (μ : Fin N → TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin (d + 2))))
    (μBar : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin (d + 2))))
    (hμ : ∀ n : Fin N, ((μ n : ProbabilityMeasure (EuclideanSpace ℝ (Fin (d + 2)))) :
      Measure (EuclideanSpace ℝ (Fin (d + 2)))) ≪ volume) :
    ∃ T : Fin N → EuclideanSpace ℝ (Fin (d + 2)) → EuclideanSpace ℝ (Fin (d + 2)),
      ∀ n : Fin N, TauCeti.IsKantorovichOptimalTransportMap
        (fun z : EuclideanSpace ℝ (Fin (d + 2)) × EuclideanSpace ℝ (Fin (d + 2)) ↦
          ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
        ((μ n : ProbabilityMeasure (EuclideanSpace ℝ (Fin (d + 2)))) :
          Measure (EuclideanSpace ℝ (Fin (d + 2))))
        ((μBar : ProbabilityMeasure (EuclideanSpace ℝ (Fin (d + 2)))) :
          Measure (EuclideanSpace ℝ (Fin (d + 2)))) (T n) := by
  choose u _ _ _ _ hT _ _ using fun n : Fin N ↦
    TauCeti.exists_isKantorovichOptimalTransportMap_gradient (ρ := volume) (hμ n)
      (TauCeti.transportCost_norm_sub_sq_div_two_ne_top (μ n) μBar)
  exact ⟨fun n ↦ gradient (fun x ↦ (u n x).toReal), hT⟩

/-- Single-task OT-CBO ensemble update on $\mathcal{P}_2(\mathbb{R}^{d+2})$
(`\eqref{sec4:ot_dynamics}`). -/
abbrev otCboEnsembleStep {d N : ℕ} (Δt : ℝ)
    (μ : Fin N → TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin (d + 2))))
    (T : Fin N → EuclideanSpace ℝ (Fin (d + 2)) → EuclideanSpace ℝ (Fin (d + 2)))
    (hT : ∀ n : Fin N, MemLp (T n) 2
      ((μ n : ProbabilityMeasure (EuclideanSpace ℝ (Fin (d + 2)))) :
        Measure (EuclideanSpace ℝ (Fin (d + 2))))) :
    Fin N → TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin (d + 2))) :=
  fun n ↦ otCboUpdate Δt (μ n) (T n) (hT n)

/-- Multi-task OT-CBO ensemble update (Equations (393)–(401)): updates the $N$ particle measures
along task-specific transport maps while keeping the task ensemble $\mathcal{T}_p^{k+1} =
\mathcal{T}_p^k$ fixed. -/
abbrev otMultiTaskCboStep {d N : ℕ} {τ : Type*} (Δt : ℝ)
    (μ : Fin N → TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin (d + 2))))
    (tasks : Fin N → τ)
    (T : Fin N → EuclideanSpace ℝ (Fin (d + 2)) → EuclideanSpace ℝ (Fin (d + 2)))
    (hT : ∀ n : Fin N, MemLp (T n) 2
      ((μ n : ProbabilityMeasure (EuclideanSpace ℝ (Fin (d + 2)))) :
        Measure (EuclideanSpace ℝ (Fin (d + 2))))) :
    (Fin N → TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin (d + 2)))) × (Fin N → τ) :=
  (otCboEnsembleStep Δt μ T hT, tasks)

/-- In Multi-Task OT-CBO, when each map `T n` is Kantorovich-optimal from `μ n` to the task-`n`
barycenter `μBar n`, each particle `μ n` moves along a geodesic toward `μBar n` at speed
`1 - Δt` while the task configuration remains invariant. -/
theorem dist_otMultiTaskCboStep_target {d N : ℕ} {τ : Type*}
    (μ μBar : Fin N → TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin (d + 2))))
    (tasks : Fin N → τ)
    (T : Fin N → EuclideanSpace ℝ (Fin (d + 2)) → EuclideanSpace ℝ (Fin (d + 2)))
    (hT : ∀ n : Fin N, TauCeti.IsKantorovichOptimalTransportMap
      (fun z : EuclideanSpace ℝ (Fin (d + 2)) × EuclideanSpace ℝ (Fin (d + 2)) ↦
        ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
      ((μ n : ProbabilityMeasure (EuclideanSpace ℝ (Fin (d + 2)))) :
        Measure (EuclideanSpace ℝ (Fin (d + 2))))
      ((μBar n : ProbabilityMeasure (EuclideanSpace ℝ (Fin (d + 2)))) :
        Measure (EuclideanSpace ℝ (Fin (d + 2)))) (T n))
    {Δt : ℝ} (hΔt : Δt ∈ Set.Icc (0 : ℝ) 1) (n : Fin N) :
    (otMultiTaskCboStep Δt μ tasks T
      (fun m ↦ memLp_of_hasLaw_wassersteinSpace
        (μ m) (μBar m) (T m) (hT m).toHasLaw)).2 = tasks ∧
    dist ((otMultiTaskCboStep Δt μ tasks T
      (fun m ↦ memLp_of_hasLaw_wassersteinSpace
        (μ m) (μBar m) (T m) (hT m).toHasLaw)).1 n)
      (μBar n) = (1 - Δt) * dist (μ n) (μBar n) :=
  ⟨rfl, dist_otCboUpdate_target (μ n) (μBar n) (T n) (hT n) hΔt⟩

end EnsembleOTDynamics

end Papers.arxiv_2511_21466
