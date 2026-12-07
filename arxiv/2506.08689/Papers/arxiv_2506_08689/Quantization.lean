module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Figueiredo, Steven Adams, Peyman
   Mohajerin Esfahani, Luca Laurenti, "Efficient Uncertainty Propagation with Guarantees in
   Wasserstein Distance", arXiv:2506.08689 (v2), https://arxiv.org/abs/2506.08689. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling
public import PaperLib.MeasureTheory.OptimalTransport.SemiDiscreteVoronoi
public import PaperLib.Optimization.ChanceConstrained.WassersteinDualNorm
public import Mathlib.Geometry.Convex.ConvexSpace.Barycenter
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.FiniteSupport

/-!
# Wasserstein Distance, Quantization Operators, and Uncertainty Propagation Problem

This module formalizes Sections 3 and 4 (and Appendix A.1) of
*Efficient Uncertainty Propagation with Guarantees in Wasserstein Distance* (`arXiv:2506.08689v2`):

1. **Preliminaries and notation**: `IsSimplexWeight` for the probability simplex $\Pi^N$
   (`MeasureTheory.IsWeightVec` / `Convexity.StdSimplex ℝ (Fin N)`), `discreteProbSet` for
   $\mathcal{D}_N(\mathcal{X})$ (`MeasureTheory.finiteProbMeasure`), `IsPartitionOf` and
   `IsMeasurablePartitionOf` for partitions $\bm{\mathcal{R}}$ of $\mathcal{X}$,
   `IsFiniteMomentProb` for $\mathcal{P}_\rho(\mathcal{X})$, the $\rho$-Wasserstein distance
   `wassersteinDist` (`wassersteinDist_eq_sInf_integral`), the ambiguity ball `ambiguityBall`
   ($\mathbb{B}_\theta(\mathbb{P})$), and the pushforward Wasserstein identity
   (`wassersteinEDist_map_eq_iInf`, `wassersteinDist_map_eq_sInf_integral`).
2. **Quantization operator and quantization error**: `quantizeMap`
   ($\Delta_{\bm{\mathcal{R}}, \bm{\mathcal{C}}}$), `quantizedDist`
   ($\Delta_{\bm{\mathcal{R}}, \bm{\mathcal{C}}} \# \mathbb{P}$), discrete-support membership
   `quantizedDist_mem_discreteProbSet`, the transport coupling `quantizeCoupling` ($\gamma^*$),
   Lemma A.1 (`isCoupling_quantizeCoupling`, `isOptimalCoupling_quantizeCoupling_voronoi`),
   `quantizationError` ($\theta_d$), Proposition 3.1 (`wassersteinDist_quantizedDist_le`,
   `wassersteinDist_quantizedDist_eq_of_voronoi`, `wassersteinDist_quantizedDist_voronoi_eq`,
   `wassersteinDist_quantizedDist_closedVoronoi_eq`), and Remark 1 product-measure and
   finite-support formulas (`quantizationError_piLp_prod_eq`, `quantizationError_discrete_eq`).
3. **Problem formulation**: `worstCasePushforwardEDist`, `worstCasePushforwardDist`, the
   zero-radius reduction (`ambiguityBall_zero_eq_singleton`, `worstCasePushforwardDist_zero_eq`),
   `SolvesMainProblem` (Problem 1), and the worst-case robustness corollary
   (`worstCasePushforwardDist_self_le_of_solvesMainProblem`).

## Main declarations

- `Papers.«arxiv-2506.08689».IsSimplexWeight`,
  `Papers.«arxiv-2506.08689».isSimplexWeight_iff_mem_range_stdSimplex`,
  `Papers.«arxiv-2506.08689».discreteProbSet`,
  `Papers.«arxiv-2506.08689».IsPartitionOf`, `Papers.«arxiv-2506.08689».IsMeasurablePartitionOf`,
  `Papers.«arxiv-2506.08689».IsFiniteMomentProb`.
- `Papers.«arxiv-2506.08689».wassersteinDist`,
  `Papers.«arxiv-2506.08689».wassersteinDist_eq_sInf_integral`,
  `Papers.«arxiv-2506.08689».ambiguityBall`,
  `Papers.«arxiv-2506.08689».ambiguityBall_zero_eq_singleton`,
  `Papers.«arxiv-2506.08689».wassersteinEDist_map_eq_iInf`,
  `Papers.«arxiv-2506.08689».integrable_norm_map_sub_rpow_of_isCoupling`,
  `Papers.«arxiv-2506.08689».wassersteinDist_map_eq_sInf_integral`.
- `Papers.«arxiv-2506.08689».quantizeMap`, `Papers.«arxiv-2506.08689».quantizedDist`,
  `Papers.«arxiv-2506.08689».quantizedDist_mem_discreteProbSet`,
  `Papers.«arxiv-2506.08689».quantizeCoupling`,
  `Papers.«arxiv-2506.08689».isCoupling_quantizeCoupling`,
  `Papers.«arxiv-2506.08689».isOptimalCoupling_quantizeCoupling_voronoi`,
  `Papers.«arxiv-2506.08689».quantizationError`,
  `Papers.«arxiv-2506.08689».wassersteinDist_quantizedDist_le`,
  `Papers.«arxiv-2506.08689».wassersteinDist_quantizedDist_eq_of_voronoi`,
  `Papers.«arxiv-2506.08689».wassersteinDist_quantizedDist_voronoi_eq`,
  `Papers.«arxiv-2506.08689».wassersteinDist_quantizedDist_closedVoronoi_eq`,
  `Papers.«arxiv-2506.08689».quantizationError_piLp_prod_eq`,
  `Papers.«arxiv-2506.08689».quantizationError_discrete_eq`.
- `Papers.«arxiv-2506.08689».worstCasePushforwardEDist`,
  `Papers.«arxiv-2506.08689».worstCasePushforwardDist`,
  `Papers.«arxiv-2506.08689».worstCasePushforwardDist_zero_eq`,
  `Papers.«arxiv-2506.08689».SolvesMainProblem`,
  `Papers.«arxiv-2506.08689».worstCasePushforwardDist_self_le_of_solvesMainProblem`.

## Source correspondence

- `preliminaries.tex`: Section 3.1 simplex $\Pi^N$ and discrete distribution set
  $\mathcal{D}_N(\mathcal{X})$ (line 7), Definition 1 (`\label{def:wasserstein-distance}`, eq. (1)),
  ambiguity ball eq. (2), pushforward identity (`\label{eq:wass-for-pushforward-equivalence}`,
  eq. (3)), Definition 2 (`quantizeMap`, `quantizedDist`, eqs. (4)–(5)), Proposition 3.1
  (`\label{prop:compute-theta-d}`, eq. (7)), and Remark 1 (`\label{remark:theta-d-how-to-compute}`).
- `appendix_proofs.tex`: Lemma A.1 (`\label{lemma:coupling-signature}`).
- `problem_formulation.tex`: Section 4 Problem 1 (`\label{prob:main}`, eqs. (8a)–(8b)), $\theta = 0$
  reduction (line 27), and Footnote 3 (line 43).

## Formalization notes

- In Remark 1 (`preliminaries.tex`, line 96), the product-measure hyperrectangle formula writes
  $\prod_{j \ne m} \mathbb{P}_j(r_k^{(m)})$ rather than $\prod_{j \ne m} \mathbb{P}_j(r_k^{(j)})$;
  `quantizationError_piLp_prod_eq` formalizes the repaired identity.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2506_08689

/-! ### 1. Notation and Probability Preliminaries -/

section Notation

/-- Weight vector belonging to the probability simplex on `Fin N`, abbreviating
`MeasureTheory.IsWeightVec`. -/
abbrev IsSimplexWeight {N : ℕ} (π : Fin N → ℝ) : Prop :=
  MeasureTheory.IsWeightVec π

/-- Definitional characterization of `IsSimplexWeight`. -/
theorem isSimplexWeight_def {N : ℕ} (π : Fin N → ℝ) :
    IsSimplexWeight π ↔ (∀ i, 0 ≤ π i) ∧ ∑ i, π i = 1 :=
  MeasureTheory.isWeightVec_iff π

/-- Equivalence between `IsSimplexWeight` and membership in the weight range of
`Convexity.StdSimplex ℝ (Fin N)`. -/
theorem isSimplexWeight_iff_mem_range_stdSimplex {N : ℕ} (π : Fin N → ℝ) :
    IsSimplexWeight π ↔ π ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin N) ↦ ⇑t.weights) := by
  rw [Convexity.StdSimplex.range_toFun_comp_weights, isSimplexWeight_def]
  simp

/-- Set $\mathcal{D}_N(\mathcal{X})$ of discrete probability distributions on `X` supported on at
most `N` locations in `X` with simplex weights, expressed via `MeasureTheory.finiteProbMeasure`. -/
def discreteProbSet {E : Type*} [MeasurableSpace E] (X : Set E) (N : ℕ) : Set (Measure E) :=
  {ν | ∃ (M : ℕ) (_ : M ≤ N) (π : Fin M → ℝ) (c : Fin M → E),
    IsSimplexWeight π ∧ (∀ i, c i ∈ X) ∧ ν = MeasureTheory.finiteProbMeasure c π}

/-- Definitional equation for `discreteProbSet`. -/
theorem discreteProbSet_def {E : Type*} [MeasurableSpace E] (X : Set E) (N : ℕ) :
    discreteProbSet X N =
      {ν | ∃ (M : ℕ) (_ : M ≤ N) (π : Fin M → ℝ) (c : Fin M → E),
        IsSimplexWeight π ∧ (∀ i, c i ∈ X) ∧ ν = MeasureTheory.finiteProbMeasure c π} :=
  rfl

/-- Membership characterization for `discreteProbSet`. -/
@[simp]
theorem mem_discreteProbSet_iff {E : Type*} [MeasurableSpace E] {X : Set E} {N : ℕ}
    {ν : Measure E} :
    ν ∈ discreteProbSet X N ↔
      ∃ (M : ℕ) (_ : M ≤ N) (π : Fin M → ℝ) (c : Fin M → E),
        IsSimplexWeight π ∧ (∀ i, c i ∈ X) ∧ ν = MeasureTheory.finiteProbMeasure c π :=
  Iff.rfl

/-- Partition of a subset `X` into `N` pairwise disjoint subsets `R i ⊆ X` whose union is `X`. -/
def IsPartitionOf {E : Type*} (X : Set E) {N : ℕ} (R : Fin N → Set E) : Prop :=
  (∀ i, R i ⊆ X) ∧ (⋃ i, R i = X) ∧ Pairwise (Disjoint on R)

/-- Definitional characterization of `IsPartitionOf`. -/
theorem isPartitionOf_def {E : Type*} (X : Set E) {N : ℕ} (R : Fin N → Set E) :
    IsPartitionOf X R ↔ (∀ i, R i ⊆ X) ∧ (⋃ i, R i = X) ∧ Pairwise (Disjoint on R) :=
  Iff.rfl

/-- Measurable partition of a subset `X` into `N` measurable pairwise disjoint subsets covering `X`.
-/
def IsMeasurablePartitionOf {E : Type*} [MeasurableSpace E] (X : Set E) {N : ℕ}
    (R : Fin N → Set E) : Prop :=
  IsPartitionOf X R ∧ ∀ i, MeasurableSet (R i)

/-- Definitional characterization of `IsMeasurablePartitionOf`. -/
theorem isMeasurablePartitionOf_def {E : Type*} [MeasurableSpace E] (X : Set E) {N : ℕ}
    (R : Fin N → Set E) :
    IsMeasurablePartitionOf X R ↔ IsPartitionOf X R ∧ ∀ i, MeasurableSet (R i) :=
  Iff.rfl

/-- A probability measure on `E` concentrated on `X` (`μ Xᶜ = 0`) with finite `ρ`-th moment. -/
def IsFiniteMomentProb {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] (ρ : ℝ) (X : Set E)
    (μ : Measure E) : Prop :=
  IsProbabilityMeasure μ ∧ μ Xᶜ = 0 ∧ TauCeti.HasFiniteMoment (ENNReal.ofReal ρ) μ

/-- Definitional characterization of `IsFiniteMomentProb`. -/
theorem isFiniteMomentProb_def {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] (ρ : ℝ)
    (X : Set E) (μ : Measure E) :
    IsFiniteMomentProb ρ X μ ↔
      IsProbabilityMeasure μ ∧ μ Xᶜ = 0 ∧ TauCeti.HasFiniteMoment (ENNReal.ofReal ρ) μ :=
  Iff.rfl

lemma IsFiniteMomentProb.isProbabilityMeasure {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    {ρ : ℝ} {X : Set E} {μ : Measure E} (hμ : IsFiniteMomentProb ρ X μ) :
    IsProbabilityMeasure μ :=
  hμ.1

lemma IsFiniteMomentProb.compl_eq_zero {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    {ρ : ℝ} {X : Set E} {μ : Measure E} (hμ : IsFiniteMomentProb ρ X μ) : μ Xᶜ = 0 :=
  hμ.2.1

lemma IsFiniteMomentProb.hasFiniteMoment {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    {ρ : ℝ} {X : Set E} {μ : Measure E} (hμ : IsFiniteMomentProb ρ X μ) :
    TauCeti.HasFiniteMoment (ENNReal.ofReal ρ) μ :=
  hμ.2.2

/-- Measure of cell `R i` under `μ` forms a simplex weight vector whenever `R` is a measurable
partition of `X` and `μ` is a probability measure supported on `X`. -/
theorem isSimplexWeight_measure {E : Type*} [MeasurableSpace E] {X : Set E} {N : ℕ}
    {R : Fin N → Set E} (hR : IsMeasurablePartitionOf X R) {μ : Measure E}
    [IsProbabilityMeasure μ] (hμX : μ Xᶜ = 0) :
    IsSimplexWeight fun i ↦ (μ (R i)).toReal := by
  have hcover : μ (⋃ i, R i)ᶜ = 0 := by rwa [hR.1.2.1]
  exact MeasureTheory.isWeightVec_quantizedWeights hR.2 hR.1.2.2 hcover

/-- Any point `x ∈ X` belongs to a unique cell of a partition `R` of `X`. -/
theorem existsUnique_mem_of_isPartitionOf {E : Type*} {X : Set E} {N : ℕ} {R : Fin N → Set E}
    (hR : IsPartitionOf X R) {x : E} (hx : x ∈ X) : ∃! i, x ∈ R i := by
  have hxU : x ∈ ⋃ i, R i := hR.2.1.symm ▸ hx
  obtain ⟨i, hi⟩ := mem_iUnion.1 hxU
  refine ⟨i, hi, fun j hj ↦ ?_⟩
  by_contra hne
  exact (hR.2.2 hne).le_bot ⟨hj, hi⟩

end Notation

/-! ### 2. Wasserstein Distance, Ambiguity Balls, and Pushforward Identity -/

section Wasserstein

/-- Real-valued `ρ`-Wasserstein distance between two measures on a pseudometric space. -/
def wassersteinDist {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] (ρ : ℝ)
    (μ ν : Measure E) : ℝ :=
  (TauCeti.wassersteinEDist (ENNReal.ofReal ρ) μ ν).toReal

/-- Definitional equation for `wassersteinDist`. -/
theorem wassersteinDist_def {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] (ρ : ℝ)
    (μ ν : Measure E) :
    wassersteinDist ρ μ ν = (TauCeti.wassersteinEDist (ENNReal.ofReal ρ) μ ν).toReal :=
  rfl

/-- `wassersteinDist` is always nonnegative. -/
theorem wassersteinDist_nonneg {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] (ρ : ℝ)
    (μ ν : Measure E) : 0 ≤ wassersteinDist ρ μ ν :=
  ENNReal.toReal_nonneg

/-- `ENNReal.ofReal (wassersteinDist ρ μ ν)` recovers `TauCeti.wassersteinEDist` when finite. -/
theorem ofReal_wassersteinDist {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] {ρ : ℝ}
    {μ ν : Measure E} (hfin : TauCeti.wassersteinEDist (ENNReal.ofReal ρ) μ ν ≠ ⊤) :
    ENNReal.ofReal (wassersteinDist ρ μ ν) = TauCeti.wassersteinEDist (ENNReal.ofReal ρ) μ ν :=
  ENNReal.ofReal_toReal hfin

/-- `wassersteinEDist` is finite between probability measures with finite `ρ`-th moments. -/
theorem wassersteinEDist_ne_top_of_hasFiniteMoment {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [SecondCountableTopology E] [OpensMeasurableSpace E] {ρ : ℝ}
    {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment (ENNReal.ofReal ρ) μ)
    (hν : TauCeti.HasFiniteMoment (ENNReal.ofReal ρ) ν) :
    TauCeti.wassersteinEDist (ENNReal.ofReal ρ) μ ν ≠ ⊤ :=
  (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
    measurable_edist hμ).1 hν

/-- Triangle inequality for `wassersteinDist` when `1 ≤ ρ` and the middle measure is a probability
measure with finite `ρ`-th moment. -/
theorem wassersteinDist_triangle {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    [StandardBorelSpace E] [SecondCountableTopology E] [OpensMeasurableSpace E] {ρ : ℝ}
    (hρ : 1 ≤ ρ) {μ ν η : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure η] (hμ : TauCeti.HasFiniteMoment (ENNReal.ofReal ρ) μ)
    (hν : TauCeti.HasFiniteMoment (ENNReal.ofReal ρ) ν)
    (hη : TauCeti.HasFiniteMoment (ENNReal.ofReal ρ) η) :
    wassersteinDist ρ μ η ≤ wassersteinDist ρ μ ν + wassersteinDist ρ ν η := by
  have hp1 : 1 ≤ ENNReal.ofReal ρ := by simpa using ENNReal.ofReal_le_ofReal hρ
  have htri := TauCeti.wassersteinEDist_triangle (X := E) measurable_edist hp1 μ ν η
  have h12 : TauCeti.wassersteinEDist (ENNReal.ofReal ρ) μ ν ≠ ⊤ :=
    wassersteinEDist_ne_top_of_hasFiniteMoment hμ hν
  have h23 : TauCeti.wassersteinEDist (ENNReal.ofReal ρ) ν η ≠ ⊤ :=
    wassersteinEDist_ne_top_of_hasFiniteMoment hν hη
  have htoReal := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h12, h23⟩) htri
  rwa [ENNReal.toReal_add h12 h23] at htoReal

/-- Symmetry of `wassersteinDist` on second-countable Borel pseudometric spaces. -/
theorem wassersteinDist_comm {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    [SecondCountableTopology E] [OpensMeasurableSpace E] (ρ : ℝ) (μ ν : Measure E) :
    wassersteinDist ρ μ ν = wassersteinDist ρ ν μ := by
  rw [wassersteinDist_def, TauCeti.wassersteinEDist_comm measurable_edist, wassersteinDist_def]

/-- `ρ`-Wasserstein ambiguity ball $\mathbb{B}_\theta(\mathbb{P})$ of radius `θ` centered at `μ`
and supported on `X`. -/
def ambiguityBall {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] (ρ : ℝ) (X : Set E)
    (μ : Measure E) (θ : ℝ) : Set (Measure E) :=
  ChanceConstrained.wassersteinAmbiguityBall (ENNReal.ofReal ρ) X μ θ

/-- Definitional equation for `ambiguityBall`. -/
theorem ambiguityBall_def {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] (ρ : ℝ)
    (X : Set E) (μ : Measure E) (θ : ℝ) :
    ambiguityBall ρ X μ θ =
      ChanceConstrained.wassersteinAmbiguityBall (ENNReal.ofReal ρ) X μ θ :=
  rfl

/-- Membership in `ambiguityBall ρ X μ θ` in extended Wasserstein distance. -/
theorem mem_ambiguityBall_iff {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] {ρ : ℝ}
    {X : Set E} {μ : Measure E} {θ : ℝ} {ν : Measure E} :
    ν ∈ ambiguityBall ρ X μ θ ↔
      IsProbabilityMeasure ν ∧ ν Xᶜ = 0 ∧
        TauCeti.wassersteinEDist (ENNReal.ofReal ρ) ν μ ≤ ENNReal.ofReal θ :=
  ChanceConstrained.mem_wassersteinAmbiguityBall_iff

/-- Membership in `ambiguityBall ρ X μ θ` when `μ` has finite `ρ`-th moment and `0 ≤ θ`: every
member automatically has finite `ρ`-th moment (`IsFiniteMomentProb ρ X ν`) and real Wasserstein
distance at most `θ`. -/
theorem mem_ambiguityBall_iff_real {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    [SecondCountableTopology E] [OpensMeasurableSpace E] {ρ : ℝ} {X : Set E} {μ : Measure E}
    [IsProbabilityMeasure μ] (hμ : TauCeti.HasFiniteMoment (ENNReal.ofReal ρ) μ) {θ : ℝ}
    (hθ : 0 ≤ θ) {ν : Measure E} :
    ν ∈ ambiguityBall ρ X μ θ ↔ IsFiniteMomentProb ρ X ν ∧ wassersteinDist ρ μ ν ≤ θ := by
  rw [mem_ambiguityBall_iff, isFiniteMomentProb_def,
    TauCeti.wassersteinEDist_comm measurable_edist]
  constructor
  · rintro ⟨hνP, hνX, hW⟩
    have hW_ne_top : TauCeti.wassersteinEDist (ENNReal.ofReal ρ) μ ν ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hW
    have hνmom : TauCeti.HasFiniteMoment (ENNReal.ofReal ρ) ν :=
      (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
        measurable_edist hμ).2 hW_ne_top
    have hWreal : wassersteinDist ρ μ ν ≤ θ := by
      rw [wassersteinDist_def, ← ENNReal.toReal_ofReal hθ]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hW
    exact ⟨⟨hνP, hνX, hνmom⟩, hWreal⟩
  · rintro ⟨⟨hνP, hνX, hνmom⟩, hWreal⟩
    have hW_ne_top : TauCeti.wassersteinEDist (ENNReal.ofReal ρ) μ ν ≠ ⊤ :=
      wassersteinEDist_ne_top_of_hasFiniteMoment hμ hνmom
    refine ⟨hνP, hνX, ?_⟩
    rw [← ofReal_wassersteinDist hW_ne_top]
    exact ENNReal.ofReal_le_ofReal hWreal

/-- A probability measure concentrated on `X` belongs to `ambiguityBall ρ X μ θ` for any `θ`. -/
theorem self_mem_ambiguityBall {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    [SecondCountableTopology E] [OpensMeasurableSpace E] (ρ : ℝ) (X : Set E) (μ : Measure E)
    [IsProbabilityMeasure μ] (θ : ℝ) (hμX : μ Xᶜ = 0) :
    μ ∈ ambiguityBall ρ X μ θ :=
  ChanceConstrained.self_mem_wassersteinAmbiguityBall (ENNReal.ofReal ρ) X μ θ hμX

/-- At radius `θ = 0` (`0 < ρ`), `ambiguityBall ρ X μ 0` collapses to the singleton `{μ}` for any
probability measure `μ` supported on `X` on a Polish Borel space. -/
theorem ambiguityBall_zero_eq_singleton {E : Type*} [PseudoMetricSpace E] [PolishSpace E]
    [MeasurableSpace E] [BorelSpace E] {ρ : ℝ} (hρ : 0 < ρ) {X : Set E} {μ : Measure E}
    [IsProbabilityMeasure μ] (hμX : μ Xᶜ = 0) :
    ambiguityBall ρ X μ 0 = {μ} :=
  ChanceConstrained.wassersteinAmbiguityBall_zero_eq_singleton (ENNReal.ofReal ρ) X μ
    (ENNReal.ofReal_pos.2 hρ).ne' hμX

/-- Every member of `ambiguityBall ρ X μ θ` has finite `ρ`-th moment when `μ` does. -/
theorem hasFiniteMoment_of_mem_ambiguityBall {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    [SecondCountableTopology E] [OpensMeasurableSpace E] {ρ : ℝ} {X : Set E} {μ ν : Measure E}
    [IsProbabilityMeasure μ] (hμ : TauCeti.HasFiniteMoment (ENNReal.ofReal ρ) μ) {θ : ℝ}
    (hν : ν ∈ ambiguityBall ρ X μ θ) :
    TauCeti.HasFiniteMoment (ENNReal.ofReal ρ) ν := by
  rw [mem_ambiguityBall_iff, TauCeti.wassersteinEDist_comm measurable_edist] at hν
  obtain ⟨_, _, hW⟩ := hν
  exact (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
    measurable_edist hμ).2 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hW)

/-- **Pushforward Wasserstein identity (extended `L^p` form)**: on a standard Borel space `X`,
for any measurable map `f : X → Y` into a space with measurable `edist` and finite measures `μ, ν`,
`W_p(f # μ, f # ν)` equals the infimum of `eLpNorm (fun z ↦ edist (f z.1) (f z.2)) p π` over
all couplings `π` of `μ` and `ν`. -/
theorem wassersteinEDist_map_eq_iInf {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [MeasurableEq Y] [EDist Y]
    (hdY : Measurable fun z : Y × Y ↦ edist z.1 z.2) {f : X → Y} (hf : Measurable f)
    (p : ℝ≥0∞) (μ ν : Measure X) [IsFiniteMeasure μ] :
    TauCeti.wassersteinEDist p (μ.map f) (ν.map f) =
      ⨅ (π : Measure (X × X)) (_ : TauCeti.IsCoupling π μ ν),
        eLpNorm (fun z : X × X ↦ edist (f z.1) (f z.2)) p π := by
  refine le_antisymm ?_ ?_
  · exact le_iInf₂ fun π hπ ↦
      TauCeti.wassersteinEDist_map_le_eLpNorm_of_measurable_edist hπ hdY
        hf.aemeasurable hf.aemeasurable
  · refine TauCeti.le_wassersteinEDist fun σ hσ ↦ ?_
    have hg : Measurable fun x : X ↦ (x, f x) := measurable_id.prodMk hf
    let graphμ : Measure (X × Y) := μ.map fun x ↦ (x, f x)
    let graphν : Measure (X × Y) := ν.map fun x ↦ (x, f x)
    have hgraphμ_fst : graphμ.fst = μ := by
      dsimp only [graphμ]; rw [Measure.fst, Measure.map_map measurable_fst hg]; exact Measure.map_id
    have hgraphν_fst : graphν.fst = ν := by
      dsimp only [graphν]; rw [Measure.fst, Measure.map_map measurable_fst hg]; exact Measure.map_id
    have hgraphμ_snd : graphμ.snd = σ.fst := by
      dsimp only [graphμ]; rw [Measure.snd, Measure.map_map measurable_snd hg]; exact hσ.fst_eq.symm
    have hgraphν_snd : graphν.snd = σ.snd := by
      dsimp only [graphν]; rw [Measure.snd, Measure.map_map measurable_snd hg]; exact hσ.snd_eq.symm
    have hσ_fin : IsFiniteMeasure σ := hσ.isFiniteMeasure
    obtain ⟨γ₁, hγ₁_left, hγ₁_right⟩ :=
      MeasureTheory.Measure.exists_glue_of_standardBorel_left graphμ σ hgraphμ_snd
    let τ : Measure (X × Y) := γ₁.map (Prod.map id Prod.snd)
    have hγ₁_fin : IsFiniteMeasure γ₁ := ⟨by
      rw [← Measure.snd_univ, hγ₁_right]; exact measure_lt_top σ univ⟩
    have hτ_fin : IsFiniteMeasure τ := Measure.isFiniteMeasure_map γ₁ _
    have hτ_snd : τ.snd = (graphν.map Prod.swap).fst := by
      have h1 : τ.snd = γ₁.snd.snd := by
        dsimp only [τ]
        rw [Measure.snd, Measure.map_map measurable_snd (measurable_id.prodMap measurable_snd)]
        change γ₁.map (Prod.snd ∘ Prod.snd) = (γ₁.map Prod.snd).map Prod.snd
        rw [Measure.map_map measurable_snd measurable_snd]
      rw [h1, hγ₁_right, Measure.fst_map_swap, hgraphν_snd]
    obtain ⟨γ₂, hγ₂_left, hγ₂_right⟩ :=
      MeasureTheory.Measure.exists_glue_of_standardBorel_left τ (graphν.map Prod.swap) hτ_snd
    let π : Measure (X × X) := γ₂.map (Prod.map id Prod.snd)
    have hπ_fst : π.fst = μ := by
      have h2 : π.fst = τ.fst := by
        dsimp only [π]
        rw [← hγ₂_left, Measure.fst, Measure.fst,
          Measure.map_map measurable_fst (measurable_id.prodMap measurable_snd),
          Measure.map_map measurable_fst (measurable_id.prodMap measurable_fst)]
        rfl
      have h1 : τ.fst = graphμ.fst := by
        dsimp only [τ]
        rw [← hγ₁_left, Measure.fst, Measure.fst,
          Measure.map_map measurable_fst (measurable_id.prodMap measurable_snd),
          Measure.map_map measurable_fst (measurable_id.prodMap measurable_fst)]
        rfl
      rw [h2, h1, hgraphμ_fst]
    have hπ_snd : π.snd = ν := by
      have h2 : π.snd = γ₂.snd.snd := by
        dsimp only [π]
        rw [Measure.snd, Measure.map_map measurable_snd (measurable_id.prodMap measurable_snd)]
        change γ₂.map (Prod.snd ∘ Prod.snd) = (γ₂.map Prod.snd).map Prod.snd
        rw [Measure.map_map measurable_snd measurable_snd]
      rw [h2, hγ₂_right, Measure.snd_map_swap, hgraphν_fst]
    have hπ_coup : TauCeti.IsCoupling π μ ν := ⟨hπ_fst, hπ_snd⟩
    refine (iInf₂_le π hπ_coup).trans_eq ?_
    have hae₁ : (fun q : X × Y × Y ↦ (f q.1, q.2.2)) =ᵐ[γ₁] Prod.snd := by
      let S₁ : Set (X × Y) := {p : X × Y | p.2 ≠ f p.1}
      have hS₁ : MeasurableSet S₁ :=
        (measurableSet_eq_fun measurable_snd (hf.comp measurable_fst)).compl
      have hμS₁ : graphμ S₁ = 0 := by
        dsimp only [graphμ]; rw [Measure.map_apply hg hS₁]; simp [S₁]
      have hγ₁S₁ : γ₁ (Prod.map id Prod.fst ⁻¹' S₁) = 0 := by
        rw [← Measure.map_apply (measurable_id.prodMap measurable_fst) hS₁, hγ₁_left, hμS₁]
      filter_upwards [compl_mem_ae_iff.2 hγ₁S₁] with q hq
      simp only [mem_compl_iff, mem_preimage, mem_ofPred_eq, not_not, S₁] at hq
      exact Prod.ext hq.symm rfl
    have hτ_map : τ.map (Prod.map f id) = σ := by
      rw [Measure.map_map (hf.prodMap measurable_id) (measurable_id.prodMap measurable_snd)]
      have hcomp : (Prod.map f id : X × Y → Y × Y) ∘ Prod.map id Prod.snd =
          fun q : X × Y × Y ↦ (f q.1, q.2.2) := rfl
      rw [hcomp, Measure.map_congr hae₁, ← Measure.snd, hγ₁_right]
    have hae₂ : (fun q : X × Y × X ↦ (f q.1, f q.2.2)) =ᵐ[γ₂]
        (Prod.map f id : X × Y → Y × Y) ∘ Prod.map id Prod.fst := by
      let S₂ : Set (Y × X) := {p : Y × X | f p.2 ≠ p.1}
      have hS₂ : MeasurableSet S₂ :=
        (measurableSet_eq_fun (hf.comp measurable_snd) measurable_fst).compl
      have hνS₂ : (graphν.map Prod.swap) S₂ = 0 := by
        dsimp only [graphν]
        rw [Measure.map_map measurable_swap hg, Measure.map_apply (measurable_swap.comp hg) hS₂]
        simp [S₂]
      have hγ₂S₂ : γ₂ (Prod.snd ⁻¹' S₂) = 0 := by
        rw [← Measure.map_apply measurable_snd hS₂, ← Measure.snd, hγ₂_right, hνS₂]
      filter_upwards [compl_mem_ae_iff.2 hγ₂S₂] with q hq
      simp only [mem_compl_iff, mem_preimage, mem_ofPred_eq, not_not, S₂] at hq
      exact Prod.ext rfl hq
    have hπ_map : π.map (Prod.map f f) = σ := by
      rw [Measure.map_map (hf.prodMap hf) (measurable_id.prodMap measurable_snd)]
      have hcomp : (Prod.map f f : X × X → Y × Y) ∘ Prod.map id Prod.snd =
          fun q : X × Y × X ↦ (f q.1, f q.2.2) := rfl
      rw [hcomp, Measure.map_congr hae₂,
        ← Measure.map_map (hf.prodMap measurable_id) (measurable_id.prodMap measurable_fst),
        hγ₂_left, hτ_map]
    rw [← hπ_map, eLpNorm_map_measure hdY.aestronglyMeasurable (hf.prodMap hf).aemeasurable]
    rfl

private lemma rpow_add_le_two_rpow_mul {a b ρ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hρ : 0 ≤ ρ) :
    (a + b) ^ ρ ≤ (2 : ℝ) ^ ρ * (a ^ ρ + b ^ ρ) := by
  have hm : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  have h1 : (a + b) ^ ρ ≤ (2 * max a b) ^ ρ := Real.rpow_le_rpow (add_nonneg ha hb) hm hρ
  rw [Real.mul_rpow (by positivity) (le_trans ha (le_max_left a b))] at h1
  have h2 : max a b ^ ρ ≤ a ^ ρ + b ^ ρ := by
    rcases le_total a b with hab | hab
    · rw [max_eq_right hab]; exact le_add_of_nonneg_left (Real.rpow_nonneg ha ρ)
    · rw [max_eq_left hab]; exact le_add_of_nonneg_right (Real.rpow_nonneg hb ρ)
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg zero_le_two ρ))

/-- For any measurable map `f : E → F` whose pushforwards `μ.map f` and `ν.map f` have finite
`ρ`-th moments (`0 ≤ ρ`), `z ↦ ‖f z.1 - f z.2‖ ^ ρ` is integrable against every coupling `π` of
`μ` and `ν`. -/
theorem integrable_norm_map_sub_rpow_of_isCoupling {E F : Type*} [MeasurableSpace E]
    [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    {ρ : ℝ} (hρ : 0 ≤ ρ) {f : E → F} (hf : Measurable f) {μ ν : Measure E} [IsFiniteMeasure μ]
    (hμf : TauCeti.HasFiniteMoment (ENNReal.ofReal ρ) (μ.map f))
    (hνf : TauCeti.HasFiniteMoment (ENNReal.ofReal ρ) (ν.map f)) {π : Measure (E × E)}
    (hπ : TauCeti.IsCoupling π μ ν) :
    Integrable (fun z : E × E ↦ ‖f z.1 - f z.2‖ ^ ρ) π := by
  let _ : IsFiniteMeasure π := hπ.isFiniteMeasure
  have hcoup_map : TauCeti.IsCoupling (π.map (Prod.map f f)) (μ.map f) (ν.map f) := hπ.map hf hf
  let _ : IsFiniteMeasure (μ.map f) := Measure.isFiniteMeasure_map μ f
  let _ : IsFiniteMeasure (ν.map f) := by
    rw [← hcoup_map.snd_eq]; exact Measure.isFiniteMeasure_map _ _
  have hsub_meas : Measurable (fun w : F × F ↦ ‖w.1 - w.2‖ ^ ρ) := by fun_prop
  have hint₁ : Integrable (fun x : F ↦ dist x 0 ^ ρ) (μ.map f) :=
    MeasureTheory.integrable_dist_rpow_of_hasFiniteMoment hμf hρ
      (by simp [ENNReal.toReal_ofReal hρ]) 0
  have hint₂ : Integrable (fun x : F ↦ dist x 0 ^ ρ) (ν.map f) :=
    MeasureTheory.integrable_dist_rpow_of_hasFiniteMoment hνf hρ
      (by simp [ENNReal.toReal_ofReal hρ]) 0
  have hdom : Integrable (fun w : F × F ↦ (2 : ℝ) ^ ρ * (dist w.1 0 ^ ρ + dist w.2 0 ^ ρ))
      (π.map (Prod.map f f)) :=
    (hcoup_map.integrable_add_split hint₁ hint₂).const_mul _
  have hf_sub : Integrable (fun w : F × F ↦ ‖w.1 - w.2‖ ^ ρ) (π.map (Prod.map f f)) := by
    refine hdom.mono' hsub_meas.aestronglyMeasurable (ae_of_all _ fun w ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) ρ)]
    have htri : ‖w.1 - w.2‖ ≤ dist w.1 0 + dist w.2 0 := by
      simpa only [dist_zero_right] using norm_sub_le w.1 w.2
    exact (Real.rpow_le_rpow (norm_nonneg _) htri hρ).trans
      (rpow_add_le_two_rpow_mul dist_nonneg dist_nonneg hρ)
  exact (integrable_map_measure (by fun_prop) (hf.prodMap hf).aemeasurable).1 hf_sub

/-- **Pushforward Wasserstein identity (real integral form)**: for `1 ≤ ρ`, measurable `f : E → F`,
and finite-moment pushforwards `f # μ`, `f # ν`, `W_ρ(f # μ, f # ν)` equals the `1 / ρ` power of
the infimum of `∫ ‖f x - f y‖ ^ ρ dγ(x, y)` over all couplings `γ` of `μ` and `ν`. -/
theorem wassersteinDist_map_eq_sInf_integral {E F : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F] {ρ : ℝ} (hρ : 1 ≤ ρ) {f : E → F} (hf : Measurable f)
    {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμf : TauCeti.HasFiniteMoment (ENNReal.ofReal ρ) (μ.map f))
    (hνf : TauCeti.HasFiniteMoment (ENNReal.ofReal ρ) (ν.map f)) :
    wassersteinDist ρ (μ.map f) (ν.map f) =
      (sInf {v : ℝ | ∃ π : Measure (E × E), TauCeti.IsCoupling π μ ν ∧
        v = ∫ z : E × E, ‖f z.1 - f z.2‖ ^ ρ ∂π}) ^ (1 / ρ) := by
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ
  have hp0 : ENNReal.ofReal ρ ≠ 0 := (ENNReal.ofReal_pos.2 hρ_pos).ne'
  have hp_top : ENNReal.ofReal ρ ≠ ∞ := ENNReal.ofReal_ne_top
  have hW_ne_top : TauCeti.wassersteinEDist (ENNReal.ofReal ρ) (μ.map f) (ν.map f) ≠ ⊤ :=
    wassersteinEDist_ne_top_of_hasFiniteMoment hμf hνf
  let S : Set ℝ := {v : ℝ | ∃ π : Measure (E × E), TauCeti.IsCoupling π μ ν ∧
    v = ∫ z : E × E, ‖f z.1 - f z.2‖ ^ ρ ∂π}
  have hS_bdd : BddBelow S := ⟨0, fun _ ⟨_, _, hv⟩ ↦
    hv ▸ integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) ρ⟩
  have hS_ne : S.Nonempty :=
    ⟨∫ z : E × E, ‖f z.1 - f z.2‖ ^ ρ ∂(μ.prod ν), μ.prod ν, TauCeti.isCoupling_prod μ ν, rfl⟩
  have hpow_eq : wassersteinDist ρ (μ.map f) (ν.map f) ^ ρ = sInf S := by
    refine le_antisymm ?_ ?_
    · refine le_csInf hS_ne ?_
      rintro v ⟨π, hπ, rfl⟩
      have hint := integrable_norm_map_sub_rpow_of_isCoupling hρ_pos.le hf hμf hνf hπ
      have hle := TauCeti.wassersteinEDist_map_le_eLpNorm_of_measurable_edist
        (p := ENNReal.ofReal ρ) hπ (measurable_edist (α := F)) hf.aemeasurable hf.aemeasurable
      have hrpow := ENNReal.rpow_le_rpow hle hρ_pos.le
      have heLp : eLpNorm (fun z : E × E ↦ edist (f z.1) (f z.2)) (ENNReal.ofReal ρ) π ^ ρ =
          ∫⁻ z : E × E, edist (f z.1) (f z.2) ^ ρ ∂π := by
        have h := TauCeti.eLpNorm_rpow_eq_lintegral (α := F × F)
          (f := fun p : F × F ↦ edist p.1 p.2) (μ := π.map (Prod.map f f))
          hp0 hp_top measurable_edist.aemeasurable
        rw [ENNReal.toReal_ofReal hρ_pos.le,
          eLpNorm_map_measure measurable_edist.aestronglyMeasurable
            (hf.prodMap hf).aemeasurable,
          lintegral_map (measurable_edist.pow_const ρ) (hf.prodMap hf)] at h
        exact h
      rw [heLp] at hrpow
      have hlin : ∫⁻ z : E × E, edist (f z.1) (f z.2) ^ ρ ∂π =
          ENNReal.ofReal (∫ z : E × E, ‖f z.1 - f z.2‖ ^ ρ ∂π) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint
          (ae_of_all _ fun z ↦ Real.rpow_nonneg (norm_nonneg _) ρ)]
        refine lintegral_congr fun z ↦ ?_
        rw [edist_dist, dist_eq_norm,
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hρ_pos.le]
      rw [hlin] at hrpow
      have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hrpow
      rwa [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) ρ)] at htoReal
    · by_contra hlt
      push Not at hlt
      have hlt_enn : TauCeti.wassersteinEDist (ENNReal.ofReal ρ) (μ.map f) (ν.map f) ^ ρ <
          ENNReal.ofReal (sInf S) := by
        rw [← ofReal_wassersteinDist hW_ne_top,
          ENNReal.ofReal_rpow_of_nonneg (wassersteinDist_nonneg ρ (μ.map f) (ν.map f)) hρ_pos.le]
        exact (ENNReal.ofReal_lt_ofReal_iff
          ((Real.rpow_nonneg (wassersteinDist_nonneg _ _ _) ρ).trans_lt hlt)).2 hlt
      rw [wassersteinEDist_map_eq_iInf (measurable_edist (α := F)) hf,
        ENNReal.iInf_rpow_of_pos hρ_pos] at hlt_enn
      simp_rw [ENNReal.iInf_rpow_of_pos hρ_pos] at hlt_enn
      simp only [iInf_lt_iff] at hlt_enn
      obtain ⟨π, hπ, hπ_lt⟩ := hlt_enn
      have hint := integrable_norm_map_sub_rpow_of_isCoupling hρ_pos.le hf hμf hνf hπ
      have heLp_lt : ∫⁻ z : E × E, edist (f z.1) (f z.2) ^ ρ ∂π < ENNReal.ofReal (sInf S) := by
        have h := TauCeti.eLpNorm_rpow_eq_lintegral (α := F × F)
          (f := fun p : F × F ↦ edist p.1 p.2) (μ := π.map (Prod.map f f))
          hp0 hp_top measurable_edist.aemeasurable
        rw [ENNReal.toReal_ofReal hρ_pos.le,
          eLpNorm_map_measure measurable_edist.aestronglyMeasurable
            (hf.prodMap hf).aemeasurable,
          lintegral_map (measurable_edist.pow_const ρ) (hf.prodMap hf)] at h
        exact h ▸ hπ_lt
      have hlin : ∫⁻ z : E × E, edist (f z.1) (f z.2) ^ ρ ∂π =
          ENNReal.ofReal (∫ z : E × E, ‖f z.1 - f z.2‖ ^ ρ ∂π) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint
          (ae_of_all _ fun z ↦ Real.rpow_nonneg (norm_nonneg _) ρ)]
        refine lintegral_congr fun z ↦ ?_
        rw [edist_dist, dist_eq_norm,
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hρ_pos.le]
      rw [hlin] at heLp_lt
      have hS_pos : 0 < sInf S :=
        (Real.rpow_nonneg (wassersteinDist_nonneg _ _ _) ρ).trans_lt hlt
      have hval_lt : ∫ z : E × E, ‖f z.1 - f z.2‖ ^ ρ ∂π < sInf S :=
        (ENNReal.ofReal_lt_ofReal_iff hS_pos).1 heLp_lt
      exact not_lt_of_ge (csInf_le hS_bdd ⟨π, hπ, rfl⟩) hval_lt
  rw [← hpow_eq, ← Real.rpow_mul (wassersteinDist_nonneg _ _ _),
    mul_one_div_cancel hρ_pos.ne', Real.rpow_one]

/-- **Kantorovich formulation of the real `ρ`-Wasserstein distance**: for `1 ≤ ρ` and probability
measures `μ, ν` with finite `ρ`-th moments on a standard Borel separable normed group,
`wassersteinDist ρ μ ν` equals the `1 / ρ` power of the infimum of `∫ ‖z.1 - z.2‖ ^ ρ dπ(z)` over
all couplings `π` of `μ` and `ν`. -/
theorem wassersteinDist_eq_sInf_integral {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [StandardBorelSpace E] [SecondCountableTopology E] {ρ : ℝ} (hρ : 1 ≤ ρ)
    {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment (ENNReal.ofReal ρ) μ)
    (hν : TauCeti.HasFiniteMoment (ENNReal.ofReal ρ) ν) :
    wassersteinDist ρ μ ν =
      (sInf {v : ℝ | ∃ π : Measure (E × E), TauCeti.IsCoupling π μ ν ∧
        v = ∫ z : E × E, ‖z.1 - z.2‖ ^ ρ ∂π}) ^ (1 / ρ) := by
  simpa only [Measure.map_id, id_eq] using
    wassersteinDist_map_eq_sInf_integral hρ measurable_id
      (by simpa only [Measure.map_id] using hμ)
      (by simpa only [Measure.map_id] using hν)

end Wasserstein

/-! ### 3. Quantization Operator, Coupling Optimality, and Quantization Error -/

section QuantizationOperator

/-- Quantization operator
$\Delta_{\bm{\mathcal{R}}, \bm{\mathcal{C}}}(x) = \sum_{i=1}^N c_i \mathbf{1}_{\mathcal{R}_i}(x)$.
-/
def quantizeMap {E : Type*} [AddCommMonoid E] {N : ℕ} (R : Fin N → Set E) (c : Fin N → E)
    (x : E) : E :=
  ∑ i : Fin N, (R i).indicator (fun _ ↦ c i) x

/-- Definitional equation for `quantizeMap`. -/
theorem quantizeMap_def {E : Type*} [AddCommMonoid E] {N : ℕ} (R : Fin N → Set E) (c : Fin N → E)
    (x : E) :
    quantizeMap R c x = ∑ i : Fin N, (R i).indicator (fun _ ↦ c i) x :=
  rfl

/-- Evaluation of `quantizeMap R c x` when `x` lies in a unique cell `R i` of a partition. -/
theorem quantizeMap_eq_of_mem {E : Type*} [AddCommMonoid E] {X : Set E} {N : ℕ}
    {R : Fin N → Set E} (hR : IsPartitionOf X R) (c : Fin N → E) {i : Fin N} {x : E}
    (hx : x ∈ R i) :
    quantizeMap R c x = c i := by
  rw [quantizeMap_def, Finset.sum_eq_single i]
  · simp [indicator_of_mem hx]
  · intro j _ hji
    exact indicator_of_notMem (fun hj ↦ (hR.2.2 hji).le_bot ⟨hj, hx⟩) _
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Evaluation of `quantizeMap R c x` outside `X` vanishes. -/
theorem quantizeMap_eq_zero_of_notMem {E : Type*} [AddCommMonoid E] {X : Set E} {N : ℕ}
    {R : Fin N → Set E} (hR : IsPartitionOf X R) (c : Fin N → E) {x : E} (hx : x ∉ X) :
    quantizeMap R c x = 0 := by
  rw [quantizeMap_def]
  exact Finset.sum_eq_zero fun i _ ↦ indicator_of_notMem (fun hi ↦ hx (hR.1 i hi)) _

/-- Measurability of `quantizeMap R c` whenever every cell `R i` is measurable. -/
@[fun_prop]
theorem measurable_quantizeMap {E : Type*} [AddCommMonoid E] [MeasurableSpace E] [MeasurableAdd₂ E]
    {N : ℕ} {R : Fin N → Set E} (hR : ∀ i, MeasurableSet (R i)) (c : Fin N → E) :
    Measurable (quantizeMap R c) :=
  Finset.measurable_fun_sum Finset.univ fun i _ ↦ measurable_const.indicator (hR i)

/-- Quantized probability distribution
$\Delta_{\bm{\mathcal{R}}, \bm{\mathcal{C}}} \# \mathbb{P}$. -/
def quantizedDist {E : Type*} [AddCommMonoid E] [MeasurableSpace E] (μ : Measure E) {N : ℕ}
    (R : Fin N → Set E) (c : Fin N → E) : Measure E :=
  μ.map (quantizeMap R c)

/-- Definitional equation for `quantizedDist`. -/
theorem quantizedDist_def {E : Type*} [AddCommMonoid E] [MeasurableSpace E] (μ : Measure E)
    {N : ℕ} (R : Fin N → Set E) (c : Fin N → E) :
    quantizedDist μ R c = μ.map (quantizeMap R c) :=
  rfl

/-- Identifies `quantizedDist μ R c` with `MeasureTheory.quantizedMeasure μ R c`. -/
theorem quantizedDist_eq_quantizedMeasure {E : Type*} [AddCommMonoid E] [MeasurableSpace E]
    [MeasurableAdd₂ E] {X : Set E} {N : ℕ} {R : Fin N → Set E} (hR : IsMeasurablePartitionOf X R)
    (c : Fin N → E) {μ : Measure E} (hμX : μ Xᶜ = 0) :
    quantizedDist μ R c = MeasureTheory.quantizedMeasure μ R c := by
  rw [quantizedDist_def, MeasureTheory.quantizedMeasure_def]
  refine Measure.ext fun s hs ↦ ?_
  classical
  rw [Measure.map_apply (measurable_quantizeMap hR.2 c) hs]
  simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ hs]
  have hpre : (quantizeMap R c ⁻¹' s) ∩ X = ⋃ i : Fin N, if c i ∈ s then R i else ∅ := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_iUnion]
    constructor
    · rintro ⟨hxs, hxX⟩
      obtain ⟨i, hi, _⟩ := existsUnique_mem_of_isPartitionOf hR.1 hxX
      rw [quantizeMap_eq_of_mem hR.1 c hi] at hxs
      exact ⟨i, by simpa [hxs] using hi⟩
    · rintro ⟨i, hi⟩
      split_ifs at hi with hci
      · exact ⟨(quantizeMap_eq_of_mem hR.1 c hi).symm ▸ hci, hR.1.1 i hi⟩
      · exact False.elim hi
  have hmeas_ite : ∀ i : Fin N, MeasurableSet (if c i ∈ s then R i else ∅) := fun i ↦ by
    split_ifs <;> [exact hR.2 i; exact MeasurableSet.empty]
  have hdisj_ite : Pairwise (Disjoint on fun i : Fin N ↦ if c i ∈ s then R i else ∅) := by
    intro i j hij; dsimp only [Function.onFun]
    by_cases hi : c i ∈ s <;> by_cases hj : c j ∈ s <;> [simpa [hi, hj] using hR.1.2.2 hij;
      simp [hi, hj]; simp [hi, hj]; simp [hi, hj]]
  have hμ_inter : μ ((quantizeMap R c ⁻¹' s) ∩ X) = μ (quantizeMap R c ⁻¹' s) := by
    have hsub : quantizeMap R c ⁻¹' s ⊆ ((quantizeMap R c ⁻¹' s) ∩ X) ∪ Xᶜ := fun x hx ↦
      if hxX : x ∈ X then Or.inl ⟨hx, hxX⟩ else Or.inr hxX
    exact le_antisymm (measure_mono inter_subset_left)
      ((measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [hμX, add_zero])))
  rw [← hμ_inter, hpre, measure_iUnion hdisj_ite hmeas_ite, tsum_fintype]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hci : c i ∈ s <;> simp [hci]

/-- `quantizedDist μ R c` equals the finite Dirac mixture `∑ i, μ (R i) • Measure.dirac (c i)`. -/
theorem quantizedDist_eq_sum_dirac {E : Type*} [AddCommMonoid E] [MeasurableSpace E]
    [MeasurableAdd₂ E] {X : Set E} {N : ℕ} {R : Fin N → Set E} (hR : IsMeasurablePartitionOf X R)
    (c : Fin N → E) {μ : Measure E} (hμX : μ Xᶜ = 0) :
    quantizedDist μ R c = ∑ i : Fin N, μ (R i) • Measure.dirac (c i) := by
  rw [quantizedDist_eq_quantizedMeasure hR c hμX, MeasureTheory.quantizedMeasure_def]

/-- `quantizedDist μ R c` belongs to `discreteProbSet X N` ($\mathcal{D}_N(\mathcal{X})$) whenever
`R` is a measurable partition of `X`, all locations `c i` lie in `X`, and `μ` is a probability
measure supported on `X`. -/
theorem quantizedDist_mem_discreteProbSet {E : Type*} [AddCommMonoid E] [MeasurableSpace E]
    [MeasurableAdd₂ E] {X : Set E} {N : ℕ} {R : Fin N → Set E} (hR : IsMeasurablePartitionOf X R)
    {c : Fin N → E} (hc : ∀ i, c i ∈ X) {μ : Measure E} [IsProbabilityMeasure μ]
    (hμX : μ Xᶜ = 0) :
    quantizedDist μ R c ∈ discreteProbSet X N := by
  refine ⟨N, le_rfl, fun i ↦ (μ (R i)).toReal, c, isSimplexWeight_measure hR hμX, hc, ?_⟩
  rw [quantizedDist_eq_sum_dirac hR c hμX, MeasureTheory.finiteProbMeasure_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ENNReal.ofReal_toReal (measure_ne_top μ (R i))]

/-- `quantizedDist μ R c` is a probability measure when `μ` is a probability measure. -/
theorem isProbabilityMeasure_quantizedDist {E : Type*} [AddCommMonoid E] [MeasurableSpace E]
    [MeasurableAdd₂ E] {N : ℕ} {R : Fin N → Set E} (hR : ∀ i, MeasurableSet (R i))
    (c : Fin N → E) (μ : Measure E) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (quantizedDist μ R c) := by
  refine ⟨?_⟩
  rw [quantizedDist_def, Measure.map_apply (measurable_quantizeMap hR c) MeasurableSet.univ,
    preimage_univ, measure_univ]

/-- `quantizedDist μ R c` is concentrated on `X` when all `c i ∈ X` and `μ Xᶜ = 0`. -/
theorem quantizedDist_compl_eq_zero {E : Type*} [AddCommMonoid E] [MeasurableSpace E]
    [MeasurableAdd₂ E] [MeasurableSingletonClass E] {X : Set E} {N : ℕ} {R : Fin N → Set E}
    (hR : IsMeasurablePartitionOf X R) {c : Fin N → E} (hc : ∀ i, c i ∈ X) {μ : Measure E}
    (hμX : μ Xᶜ = 0) :
    quantizedDist μ R c Xᶜ = 0 := by
  rw [quantizedDist_eq_sum_dirac hR c hμX]
  simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hdir : Measure.dirac (c i) Xᶜ = 0 :=
    measure_mono_null (Set.subset_compl_singleton_iff.2 (Set.notMem_compl_iff.2 (hc i)))
      (by rw [Measure.dirac_apply' _ (measurableSet_singleton (c i)).compl]; simp)
  rw [hdir, mul_zero]

/-- `quantizedDist μ R c` has finite `p`-moment for every `p : ℝ≥0∞`. -/
theorem hasFiniteMoment_quantizedDist {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [MeasurableAdd₂ E] {X : Set E} {N : ℕ} {R : Fin N → Set E}
    (hR : IsMeasurablePartitionOf X R) (c : Fin N → E) (p : ℝ≥0∞) {μ : Measure E}
    [IsFiniteMeasure μ] (hμX : μ Xᶜ = 0) :
    TauCeti.HasFiniteMoment p (quantizedDist μ R c) := by
  rw [quantizedDist_eq_quantizedMeasure hR c hμX]
  exact MeasureTheory.hasFiniteMoment_quantizedMeasure μ p R c

/-- Transport coupling $\gamma^*$ pairing the mass of `μ` on each partition cell `R i` with its
assigned location `c i`. -/
def quantizeCoupling {E : Type*} [MeasurableSpace E] (μ : Measure E) {N : ℕ} (R : Fin N → Set E)
    (c : Fin N → E) : Measure (E × E) :=
  MeasureTheory.quantizationCoupling μ R c

/-- Definitional equation for `quantizeCoupling`. -/
theorem quantizeCoupling_def {E : Type*} [MeasurableSpace E] (μ : Measure E) {N : ℕ}
    (R : Fin N → Set E) (c : Fin N → E) :
    quantizeCoupling μ R c = MeasureTheory.quantizationCoupling μ R c :=
  rfl

/-- `quantizeCoupling μ R c` is a valid coupling between `μ` and `quantizedDist μ R c`. -/
theorem isCoupling_quantizeCoupling {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [MeasurableAdd₂ E] {X : Set E} {N : ℕ} {R : Fin N → Set E}
    (hR : IsMeasurablePartitionOf X R) (c : Fin N → E) {μ : Measure E} [IsFiniteMeasure μ]
    (hμX : μ Xᶜ = 0) :
    TauCeti.IsCoupling (quantizeCoupling μ R c) μ (quantizedDist μ R c) := by
  have hcover : μ (⋃ i, R i)ᶜ = 0 := by rwa [hR.1.2.1]
  rw [quantizeCoupling_def, quantizedDist_eq_quantizedMeasure hR c hμX]
  exact MeasureTheory.isCoupling_quantizationCoupling hR.2 hR.1.2.2 hcover c

/-- When each region `R i` satisfies the Voronoi condition `‖x - c i‖ ≤ ‖x - c j‖` for all `j`,
`quantizeCoupling μ R c` minimizes the `ρ`-th power transport cost over all couplings of `μ` and
`quantizedDist μ R c`. -/
theorem isOptimalCoupling_quantizeCoupling_voronoi {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {ρ : ℝ}
    (hρ : 1 ≤ ρ) {X : Set E} {N : ℕ} {R : Fin N → Set E} (hR : IsMeasurablePartitionOf X R)
    {c : Fin N → E} (hvor : ∀ i, ∀ x ∈ R i, ∀ j, ‖x - c i‖ ≤ ‖x - c j‖)
    {μ : Measure E} [IsFiniteMeasure μ] (hμX : μ Xᶜ = 0) :
    TauCeti.IsOptimalCoupling (fun z : E × E ↦ edist z.1 z.2 ^ ρ) (quantizeCoupling μ R c) μ
      (quantizedDist μ R c) := by
  classical
  have hρ0 : 0 ≤ ρ := zero_le_one.trans hρ
  have hcoup := isCoupling_quantizeCoupling hR c hμX
  have hcost_star :
      ∫⁻ z : E × E, edist z.1 z.2 ^ ρ ∂(quantizeCoupling μ R c) =
        ∑ i : Fin N, ∫⁻ x in R i, edist x (c i) ^ ρ ∂μ := by
    rw [quantizeCoupling_def, MeasureTheory.quantizationCoupling_def, lintegral_finsetSum_measure]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hphi : Measurable fun x : E ↦ (x, c i) := measurable_id.prodMk measurable_const
    rw [lintegral_map (measurable_edist.pow_const ρ) hphi]
  refine TauCeti.isOptimalCoupling_iff.2 ⟨hcoup, fun γ hγ ↦ ?_⟩
  rw [hcost_star]
  let S : Finset E := Finset.univ.image c
  have hq_supp : quantizedDist μ R c (S : Set E)ᶜ = 0 := by
    rw [quantizedDist_eq_quantizedMeasure hR c hμX, MeasureTheory.quantizedMeasure_def]
    simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hmem : c i ∈ S := Finset.mem_image_of_mem c (Finset.mem_univ i)
    rw [Measure.dirac_apply' (c i) S.measurableSet.compl, indicator_of_notMem (by simp [hmem]),
      mul_zero]
  have hae_fst : ∀ᵐ z : E × E ∂γ, z.1 ∈ X :=
    hγ.measurePreserving_fst.quasiMeasurePreserving.ae (mem_ae_iff.2 hμX)
  have hae_snd : ∀ᵐ z : E × E ∂γ, z.2 ∈ S :=
    hγ.measurePreserving_snd.quasiMeasurePreserving.ae (mem_ae_iff.2 hq_supp)
  let g : E → ℝ≥0∞ := fun x ↦ ∑ i : Fin N, (R i).indicator (fun y ↦ edist y (c i) ^ ρ) x
  have hg_meas : Measurable g :=
    Finset.measurable_fun_sum Finset.univ fun i _ ↦
      (measurable_edist_left.pow_const ρ).indicator (hR.2 i)
  have hpt : ∀ᵐ z : E × E ∂γ, g z.1 ≤ edist z.1 z.2 ^ ρ := by
    filter_upwards [hae_fst, hae_snd] with z hzX hzS
    obtain ⟨i, hi, _⟩ := existsUnique_mem_of_isPartitionOf hR.1 hzX
    obtain ⟨j, _, hj⟩ := Finset.mem_image.1 hzS
    have hg_val : g z.1 = edist z.1 (c i) ^ ρ := by
      dsimp only [g]
      rw [Finset.sum_eq_single i]
      · exact indicator_of_mem hi _
      · intro k _ hki
        exact indicator_of_notMem (fun hk ↦ (hR.1.2.2 hki).le_bot ⟨hk, hi⟩) _
      · intro hi'
        exact (hi' (Finset.mem_univ i)).elim
    rw [hg_val, ← hj]
    have hdist : edist z.1 (c i) ≤ edist z.1 (c j) := by
      rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]
      exact ENNReal.ofReal_le_ofReal (hvor i z.1 hi j)
    exact ENNReal.rpow_le_rpow hdist hρ0
  have hint_g : ∫⁻ x : E, g x ∂μ = ∑ i : Fin N, ∫⁻ x in R i, edist x (c i) ^ ρ ∂μ := by
    dsimp only [g]
    have hsum_lin : ∀ s : Finset (Fin N),
        ∫⁻ x : E, (∑ i ∈ s, (R i).indicator (fun y ↦ edist y (c i) ^ ρ) x) ∂μ =
          ∑ i ∈ s, ∫⁻ x in R i, edist x (c i) ^ ρ ∂μ := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        rw [lintegral_add_left ((measurable_edist_left.pow_const ρ).indicator (hR.2 a)),
          lintegral_indicator (hR.2 a), ih]
    exact hsum_lin Finset.univ
  calc
    ∑ i : Fin N, ∫⁻ x in R i, edist x (c i) ^ ρ ∂μ
        = ∫⁻ x : E, g x ∂μ := hint_g.symm
    _ = ∫⁻ z : E × E, g z.1 ∂γ := (hγ.lintegral_comp_fst hg_meas.aemeasurable).symm
    _ ≤ ∫⁻ z : E × E, edist z.1 z.2 ^ ρ ∂γ := lintegral_mono_ae hpt

/-- Real-integral optimality of `quantizeCoupling μ R c` on Voronoi partitions: for every coupling
`γ` of `μ` and `quantizedDist μ R c` with integrable `ρ`-th power distance, `quantizeCoupling`
achieves no larger `ρ`-th power transport integral. -/
theorem integral_quantizeCoupling_le_of_voronoi {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {ρ : ℝ}
    (hρ : 1 ≤ ρ) {X : Set E} {N : ℕ} {R : Fin N → Set E} (hR : IsMeasurablePartitionOf X R)
    {c : Fin N → E} (hvor : ∀ i, ∀ x ∈ R i, ∀ j, ‖x - c i‖ ≤ ‖x - c j‖)
    {μ : Measure E} [IsFiniteMeasure μ] (hμX : μ Xᶜ = 0) {γ : Measure (E × E)}
    (hγ : TauCeti.IsCoupling γ μ (quantizedDist μ R c))
    (hint : Integrable (fun z : E × E ↦ ‖z.1 - z.2‖ ^ ρ) γ) :
    ∫ z : E × E, ‖z.1 - z.2‖ ^ ρ ∂(quantizeCoupling μ R c) ≤
      ∫ z : E × E, ‖z.1 - z.2‖ ^ ρ ∂γ := by
  have hρ0 : 0 ≤ ρ := zero_le_one.trans hρ
  have hopt := isOptimalCoupling_quantizeCoupling_voronoi hρ hR hvor hμX
  have hlin_le := hopt.lintegral_le hγ
  have hlin_γ : ∫⁻ z : E × E, edist z.1 z.2 ^ ρ ∂γ =
      ENNReal.ofReal (∫ z : E × E, ‖z.1 - z.2‖ ^ ρ ∂γ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun z ↦ Real.rpow_nonneg (norm_nonneg _) ρ)]
    refine lintegral_congr fun z ↦ ?_
    rw [edist_dist, dist_eq_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hρ0]
  have hlin_lt : ∫⁻ z : E × E, edist z.1 z.2 ^ ρ ∂(quantizeCoupling μ R c) ≠ ⊤ :=
    ne_top_of_le_ne_top (hlin_γ ▸ ENNReal.ofReal_ne_top) hlin_le
  have hint_star : Integrable (fun z : E × E ↦ ‖z.1 - z.2‖ ^ ρ) (quantizeCoupling μ R c) := by
    refine ⟨(by fun_prop : Measurable fun z : E × E ↦ ‖z.1 - z.2‖ ^ ρ).aestronglyMeasurable, ?_⟩
    have heq : ∫⁻ z : E × E, ‖‖z.1 - z.2‖ ^ ρ‖ₑ ∂(quantizeCoupling μ R c) =
        ∫⁻ z : E × E, edist z.1 z.2 ^ ρ ∂(quantizeCoupling μ R c) :=
      lintegral_congr fun z ↦ by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) ρ),
          edist_dist, dist_eq_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hρ0]
    rw [HasFiniteIntegral, heq]
    exact hlin_lt.lt_top
  have hlin_star : ∫⁻ z : E × E, edist z.1 z.2 ^ ρ ∂(quantizeCoupling μ R c) =
      ENNReal.ofReal (∫ z : E × E, ‖z.1 - z.2‖ ^ ρ ∂(quantizeCoupling μ R c)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_star
      (ae_of_all _ fun z ↦ Real.rpow_nonneg (norm_nonneg _) ρ)]
    refine lintegral_congr fun z ↦ ?_
    rw [edist_dist, dist_eq_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hρ0]
  rw [hlin_star, hlin_γ] at hlin_le
  exact (ENNReal.ofReal_le_ofReal_iff
    (integral_nonneg fun z ↦ Real.rpow_nonneg (norm_nonneg _) ρ)).1 hlin_le

/-- Quantization error functional
$\theta_d =
\left(\sum_{k=1}^N \int_{\mathcal{R}_k} \|x - c_k\|^\rho d\mathbb{P}(x)\right)^{1/\rho}$. -/
def quantizationError {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] (ρ : ℝ)
    (μ : Measure E) {N : ℕ} (R : Fin N → Set E) (c : Fin N → E) : ℝ :=
  (∑ k : Fin N, ∫ x in R k, ‖x - c k‖ ^ ρ ∂μ) ^ (1 / ρ)

/-- Definitional equation for `quantizationError`. -/
theorem quantizationError_def {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] (ρ : ℝ)
    (μ : Measure E) {N : ℕ} (R : Fin N → Set E) (c : Fin N → E) :
    quantizationError ρ μ R c = (∑ k : Fin N, ∫ x in R k, ‖x - c k‖ ^ ρ ∂μ) ^ (1 / ρ) :=
  rfl

/-- `quantizationError ρ μ R c` is nonnegative. -/
theorem quantizationError_nonneg {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] (ρ : ℝ)
    (μ : Measure E) {N : ℕ} (R : Fin N → Set E) (c : Fin N → E) :
    0 ≤ quantizationError ρ μ R c :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) ρ) _

/-- `ρ`-th power of `quantizationError ρ μ R c` for `0 < ρ`. -/
theorem quantizationError_rpow_eq_sum {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    {ρ : ℝ} (hρ : 0 < ρ) (μ : Measure E) {N : ℕ} (R : Fin N → Set E) (c : Fin N → E) :
    quantizationError ρ μ R c ^ ρ = ∑ k : Fin N, ∫ x in R k, ‖x - c k‖ ^ ρ ∂μ := by
  have hsum : 0 ≤ ∑ k : Fin N, ∫ x in R k, ‖x - c k‖ ^ ρ ∂μ :=
    Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) ρ
  rw [quantizationError_def, ← Real.rpow_mul hsum, one_div_mul_cancel hρ.ne', Real.rpow_one]

/-- Integrability of `x ↦ ‖x - c k‖ ^ ρ` against a finite measure with finite `ρ`-th moment. -/
lemma integrable_norm_sub_rpow {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {ρ : ℝ} (hρ : 1 ≤ ρ) {μ : Measure E} [IsFiniteMeasure μ]
    (hμ : TauCeti.HasFiniteMoment (ENNReal.ofReal ρ) μ) (c₀ : E) :
    Integrable (fun x : E ↦ ‖x - c₀‖ ^ ρ) μ := by
  have hρ0 : 0 ≤ ρ := zero_le_one.trans hρ
  simpa only [dist_eq_norm] using
    MeasureTheory.integrable_dist_rpow_of_hasFiniteMoment hμ hρ0
      (by simp [ENNReal.toReal_ofReal hρ0]) c₀

/-- **General quantization error bound**: for any measurable partition `R` of `X` and `1 ≤ ρ`,
`wassersteinDist ρ μ (quantizedDist μ R c) ≤ quantizationError ρ μ R c`. -/
theorem wassersteinDist_quantizedDist_le {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {ρ : ℝ} (hρ : 1 ≤ ρ) {X : Set E} {μ : Measure E}
    (hμ : IsFiniteMomentProb ρ X μ) {N : ℕ} {R : Fin N → Set E}
    (hR : IsMeasurablePartitionOf X R) (c : Fin N → E) :
    wassersteinDist ρ μ (quantizedDist μ R c) ≤ quantizationError ρ μ R c := by
  let _ : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  let _ : IsFiniteMeasure μ := inferInstance
  have hμX : μ Xᶜ = 0 := hμ.compl_eq_zero
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ
  have hp0 : ENNReal.ofReal ρ ≠ 0 := (ENNReal.ofReal_pos.2 hρ_pos).ne'
  have hp_top : ENNReal.ofReal ρ ≠ ∞ := ENNReal.ofReal_ne_top
  have hcover : μ (⋃ i, R i)ᶜ = 0 := by rwa [hR.1.2.1]
  have hle := MeasureTheory.wassersteinEDist_quantizedMeasure_rpow_le hp0 hp_top (μ := μ)
    (Q := R) hR.2 hR.1.2.2 hcover c
  rw [← quantizedDist_eq_quantizedMeasure hR c hμX, ENNReal.toReal_ofReal hρ_pos.le] at hle
  have hlin : ∑ i : Fin N, ∫⁻ x in R i, edist x (c i) ^ ρ ∂μ =
      ENNReal.ofReal (∑ i : Fin N, ∫ x in R i, ‖x - c i‖ ^ ρ ∂μ) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦
      integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg _) ρ]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hint : IntegrableOn (fun x : E ↦ ‖x - c i‖ ^ ρ) (R i) μ :=
      (integrable_norm_sub_rpow hρ hμ.hasFiniteMoment (c i)).integrableOn
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun x ↦ Real.rpow_nonneg (norm_nonneg _) ρ)]
    refine setLIntegral_congr_fun (hR.2 i) fun x _ ↦ ?_
    rw [edist_dist, dist_eq_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hρ_pos.le]
  rw [hlin] at hle
  have hpow_le : wassersteinDist ρ μ (quantizedDist μ R c) ^ ρ ≤
      ∑ i : Fin N, ∫ x in R i, ‖x - c i‖ ^ ρ ∂μ := by
    have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rwa [← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦
        integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) ρ)] at htoReal
  calc
    wassersteinDist ρ μ (quantizedDist μ R c)
        = (wassersteinDist ρ μ (quantizedDist μ R c) ^ ρ) ^ (1 / ρ) := by
          rw [← Real.rpow_mul (wassersteinDist_nonneg _ _ _),
            mul_one_div_cancel hρ_pos.ne', Real.rpow_one]
    _ ≤ (∑ i : Fin N, ∫ x in R i, ‖x - c i‖ ^ ρ ∂μ) ^ (1 / ρ) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (wassersteinDist_nonneg _ _ _) ρ) hpow_le
            (by positivity)

/-- **Voronoi quantization error equality**: for any measurable partition `R` of `X` satisfying
the Voronoi condition `∀ i, ∀ x ∈ R i, ∀ j, ‖x - c i‖ ≤ ‖x - c j‖` and any `1 ≤ ρ`,
`wassersteinDist ρ μ (quantizedDist μ R c) = quantizationError ρ μ R c`. -/
theorem wassersteinDist_quantizedDist_eq_of_voronoi {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {ρ : ℝ} (hρ : 1 ≤ ρ)
    {X : Set E} {μ : Measure E} (hμ : IsFiniteMomentProb ρ X μ) {N : ℕ} {R : Fin N → Set E}
    (hR : IsMeasurablePartitionOf X R) {c : Fin N → E}
    (hvor : ∀ i, ∀ x ∈ R i, ∀ j, ‖x - c i‖ ≤ ‖x - c j‖) :
    wassersteinDist ρ μ (quantizedDist μ R c) = quantizationError ρ μ R c := by
  let _ : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  let _ : IsFiniteMeasure μ := inferInstance
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ
  have hp0 : ENNReal.ofReal ρ ≠ 0 := (ENNReal.ofReal_pos.2 hρ_pos).ne'
  have hp_top : ENNReal.ofReal ρ ≠ ∞ := ENNReal.ofReal_ne_top
  have hopt := isOptimalCoupling_quantizeCoupling_voronoi hρ hR hvor hμ.compl_eq_zero
  have hopt_p : TauCeti.IsOptimalCoupling
      (fun z : E × E ↦ edist z.1 z.2 ^ (ENNReal.ofReal ρ).toReal)
      (quantizeCoupling μ R c) μ (quantizedDist μ R c) := by
    simpa only [ENNReal.toReal_ofReal hρ_pos.le] using hopt
  have hW_eq := hopt_p.lintegral_edist_rpow_eq measurable_edist hp0 hp_top
  rw [ENNReal.toReal_ofReal hρ_pos.le] at hW_eq
  have hcost_star :
      ∫⁻ z : E × E, edist z.1 z.2 ^ ρ ∂(quantizeCoupling μ R c) =
        ENNReal.ofReal (quantizationError ρ μ R c ^ ρ) := by
    rw [quantizationError_rpow_eq_sum hρ_pos μ R c,
      quantizeCoupling_def, MeasureTheory.quantizationCoupling_def, lintegral_finsetSum_measure,
      ENNReal.ofReal_sum_of_nonneg fun i _ ↦
        integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) ρ]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hphi : Measurable fun x : E ↦ (x, c i) := measurable_id.prodMk measurable_const
    rw [lintegral_map (measurable_edist.pow_const ρ) hphi]
    have hint : IntegrableOn (fun x : E ↦ ‖x - c i‖ ^ ρ) (R i) μ :=
      (integrable_norm_sub_rpow hρ hμ.hasFiniteMoment (c i)).integrableOn
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun x ↦ Real.rpow_nonneg (norm_nonneg _) ρ)]
    refine setLIntegral_congr_fun (hR.2 i) fun x _ ↦ ?_
    rw [edist_dist, dist_eq_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hρ_pos.le]
  rw [hcost_star] at hW_eq
  have hroot := congrArg (fun u : ℝ≥0∞ ↦ (u ^ (1 / ρ)).toReal) hW_eq.symm
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hρ_pos.ne', ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg
      (Real.rpow_nonneg (quantizationError_nonneg _ _ _ _) ρ) (by positivity),
    ← Real.rpow_mul (quantizationError_nonneg _ _ _ _), mul_one_div_cancel hρ_pos.ne',
    Real.rpow_one, ENNReal.toReal_ofReal (quantizationError_nonneg _ _ _ _)] at hroot
  exact hroot

/-- **Disjoint Voronoi partition equality**: when `R` is the canonical disjoint Voronoi partition
of `X` with respect to distinct locations `c` (`S` being the finset of locations),
`wassersteinDist ρ μ (quantizedDist μ R c) = quantizationError ρ μ R c`. -/
theorem wassersteinDist_quantizedDist_voronoi_eq {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {ρ : ℝ}
    (hρ : 1 ≤ ρ) {X : Set E} (hX : MeasurableSet X) {μ : Measure E}
    (hμ : IsFiniteMomentProb ρ X μ) {N : ℕ} [NeZero N] {c : Fin N → E}
    (hc : Function.Injective c) {S : Finset E} (hS : ∀ x, x ∈ S ↔ ∃ i, c i = x) :
    let R : Fin N → Set E := fun i ↦ MeasureTheory.disjointVoronoiCellIn X S (c i)
    wassersteinDist ρ μ (quantizedDist μ R c) = quantizationError ρ μ R c := by
  intro R
  have hN_pos : 0 < N := NeZero.pos N
  have hS_ne : S.Nonempty := ⟨c ⟨0, hN_pos⟩, (hS _).2 ⟨⟨0, hN_pos⟩, rfl⟩⟩
  have hR_part : IsMeasurablePartitionOf X R := by
    refine ⟨⟨fun i ↦ MeasureTheory.disjointVoronoiCellIn_subset_ambient X S (c i), ?_, ?_⟩,
      fun i ↦ MeasureTheory.measurableSet_disjointVoronoiCellIn hX S (c i)⟩
    · rw [← MeasureTheory.biUnion_disjointVoronoiCellIn X hS_ne]
      ext x
      simp [hS, R]
    · intro i j hij
      exact MeasureTheory.pairwiseDisjoint_disjointVoronoiCellIn X S
        ((hS _).2 ⟨i, rfl⟩) ((hS _).2 ⟨j, rfl⟩) (hc.ne hij)
  refine wassersteinDist_quantizedDist_eq_of_voronoi hρ hμ hR_part fun i x hx j ↦ ?_
  have hdist := (MeasureTheory.disjointVoronoiCellIn_subset X S (c i) hx).2 (c j)
    ((hS _).2 ⟨j, rfl⟩)
  simpa only [dist_eq_norm] using hdist

/-- **Closed Voronoi quantization equality under null bisectors**: when pairwise bisectors on `X`
have `μ`-measure zero, the `ρ`-Wasserstein distance to `voronoiQuantizedMeasure X S μ` equals the
closed Voronoi quantization error. -/
theorem wassersteinDist_quantizedDist_closedVoronoi_eq {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {ρ : ℝ}
    (hρ : 1 ≤ ρ) {X : Set E} (hX : MeasurableSet X) {μ : Measure E}
    (hμ : IsFiniteMomentProb ρ X μ) {N : ℕ} [NeZero N] {c : Fin N → E}
    (hc : Function.Injective c) {S : Finset E} (hS : ∀ x, x ∈ S ↔ ∃ i, c i = x)
    (hbis : ∀ i j : Fin N, i ≠ j → μ {x ∈ X | dist x (c i) = dist x (c j)} = 0) :
    wassersteinDist ρ μ (MeasureTheory.voronoiQuantizedMeasure X S μ) =
      quantizationError ρ μ (fun i ↦ MeasureTheory.voronoiCellIn X S (c i)) c := by
  classical
  have hS_eq : S = Finset.univ.image c := by
    ext x
    simp [hS]
  subst hS_eq
  let _ : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  let _ : IsFiniteMeasure μ := inferInstance
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ
  have hN_pos : 0 < N := NeZero.pos N
  have hS_ne : (Finset.univ.image c).Nonempty :=
    ⟨c ⟨0, hN_pos⟩, Finset.mem_image_of_mem c (Finset.mem_univ _)⟩
  have hbisS : ∀ z ∈ Finset.univ.image c, ∀ w ∈ Finset.univ.image c,
      w ≠ z → μ {x ∈ X | dist x z = dist x w} = 0 := by
    intro z hz w hw hwz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hw
    exact hbis i j fun hij ↦ hwz (congrArg c hij.symm)
  have heq :=
    MeasureTheory.wassersteinEDist_voronoiQuantizedMeasure_toReal_rpow_eq_sum_voronoiCellIn
      hρ hX hS_ne hμ.hasFiniteMoment hμ.compl_eq_zero hbisS
  rw [← wassersteinDist_def,
    Finset.sum_image (f := fun z ↦
      ∫ x in MeasureTheory.voronoiCellIn X (Finset.univ.image c) z, dist x z ^ ρ ∂μ)
      fun i _ j _ hij ↦ hc hij] at heq
  have hsum_eq :
      ∑ i : Fin N, ∫ x in MeasureTheory.voronoiCellIn X (Finset.univ.image c) (c i),
        dist x (c i) ^ ρ ∂μ =
      ∑ i : Fin N, ∫ x in MeasureTheory.voronoiCellIn X (Finset.univ.image c) (c i),
        ‖x - c i‖ ^ ρ ∂μ := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [dist_eq_norm]
  rw [hsum_eq, ← quantizationError_rpow_eq_sum hρ_pos μ
    (fun i ↦ MeasureTheory.voronoiCellIn X (Finset.univ.image c) (c i)) c] at heq
  calc
    wassersteinDist ρ μ (MeasureTheory.voronoiQuantizedMeasure X (Finset.univ.image c) μ)
        = (wassersteinDist ρ μ
            (MeasureTheory.voronoiQuantizedMeasure X (Finset.univ.image c) μ) ^ ρ) ^ (1 / ρ) := by
          rw [← Real.rpow_mul (wassersteinDist_nonneg _ _ _),
            mul_one_div_cancel hρ_pos.ne', Real.rpow_one]
    _ = (quantizationError ρ μ
          (fun i ↦ MeasureTheory.voronoiCellIn X (Finset.univ.image c) (c i)) c ^ ρ) ^
          (1 / ρ) := by rw [heq]
    _ = quantizationError ρ μ
          (fun i ↦ MeasureTheory.voronoiCellIn X (Finset.univ.image c) (c i)) c := by
          rw [← Real.rpow_mul (quantizationError_nonneg _ _ _ _),
            mul_one_div_cancel hρ_pos.ne', Real.rpow_one]

/-- **Euclidean closed Voronoi quantization equality**: for any measure `μ ≪ volume` on
`EuclideanSpace ℝ (Fin d)` with finite `ρ`-th moment (`1 ≤ ρ`) supported on `X`, closed Voronoi
quantization achieves exact `W_ρ` equality. -/
theorem wassersteinDist_quantizedDist_closedVoronoi_eq_of_absolutelyContinuous {d : ℕ} {ρ : ℝ}
    (hρ : 1 ≤ ρ) {X : Set (EuclideanSpace ℝ (Fin d))} (hX : MeasurableSet X)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : IsFiniteMomentProb ρ X μ)
    (hμ_ac : μ ≪ volume) {N : ℕ} [NeZero N] {c : Fin N → EuclideanSpace ℝ (Fin d)}
    (hc : Function.Injective c) :
    let S : Finset (EuclideanSpace ℝ (Fin d)) := Finset.univ.image c
    wassersteinDist ρ μ (MeasureTheory.voronoiQuantizedMeasure X S μ) =
      quantizationError ρ μ (fun i ↦ MeasureTheory.voronoiCellIn X S (c i)) c := by
  exact wassersteinDist_quantizedDist_closedVoronoi_eq hρ hX hμ hc (by simp) fun i j hij ↦
    hμ_ac (measure_mono_null (fun _ hx ↦ hx.2)
      (MeasureTheory.volume_bisector_euclidean_eq_zero (hc.ne hij)))

/-- **Product-measure hyperrectangle quantization formula**: for a product of probability measures
`μs : Fin d → Measure ℝ` under the `L_ρ` norm (`1 ≤ ρ`) and axis-aligned hyperrectangles
`∏ m, Icc (a k m) (b k m)`, the `ρ`-th power quantization error factorizes into univariate
constrained `ρ`-moments times products of univariate interval probabilities. -/
theorem quantizationError_piLp_prod_eq {d : ℕ} {ρ : ℝ} (hρ : 1 ≤ ρ)
    (μs : Fin d → Measure ℝ) [∀ m, IsProbabilityMeasure (μs m)]
    (hμs : ∀ m, TauCeti.HasFiniteMoment (ENNReal.ofReal ρ) (μs m))
    {N : ℕ} (a b c : Fin N → Fin d → ℝ) :
    let _ : Fact (1 ≤ ENNReal.ofReal ρ) := ⟨by simpa using ENNReal.ofReal_le_ofReal hρ⟩
    let μ : Measure (PiLp (ENNReal.ofReal ρ) (fun _ : Fin d ↦ ℝ)) :=
      (Measure.pi μs).map (WithLp.equiv (ENNReal.ofReal ρ) (Fin d → ℝ)).symm
    let R : Fin N → Set (PiLp (ENNReal.ofReal ρ) (fun _ : Fin d ↦ ℝ)) := fun k ↦
      WithLp.equiv (ENNReal.ofReal ρ) (Fin d → ℝ) ⁻¹'
        Set.univ.pi (fun m ↦ Set.Icc (a k m) (b k m))
    let c' : Fin N → PiLp (ENNReal.ofReal ρ) (fun _ : Fin d ↦ ℝ) := fun k ↦
      WithLp.toLp (ENNReal.ofReal ρ) (c k)
    quantizationError ρ μ R c' ^ ρ =
      ∑ k : Fin N, ∑ m : Fin d,
        (∫ t in Set.Icc (a k m) (b k m), |t - c k m| ^ ρ ∂μs m) *
          ∏ j ∈ Finset.univ.erase m, (μs j (Set.Icc (a k j) (b k j))).toReal := by
  intro _ μ R c'
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ
  rw [quantizationError_rpow_eq_sum hρ_pos μ R c']
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let e : (Fin d → ℝ) ≃ᵐ PiLp (ENNReal.ofReal ρ) (fun _ : Fin d ↦ ℝ) :=
    MeasurableEquiv.toLp (ENNReal.ofReal ρ) (Fin d → ℝ)
  let Q : Set (Fin d → ℝ) := Set.univ.pi fun m ↦ Set.Icc (a k m) (b k m)
  have hQ_meas : MeasurableSet Q := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hR_eq : R k = e '' Q := by
    ext x
    simp only [R, Q, e, Set.mem_preimage, Set.mem_image, MeasurableEquiv.toLp_apply,
      WithLp.equiv_apply]
    exact ⟨fun hx ↦ ⟨x.ofLp, hx, rfl⟩, fun ⟨_, hy, h⟩ ↦ h ▸ hy⟩
  have hint_m : ∀ m : Fin d, IntegrableOn (fun t : ℝ ↦ |t - c k m| ^ ρ)
      (Set.Icc (a k m) (b k m)) (μs m) := fun m ↦ by
    simpa only [Real.dist_eq] using
      (MeasureTheory.integrable_dist_rpow_of_hasFiniteMoment (hμs m) hρ_pos.le
        (by simp [ENNReal.toReal_ofReal hρ_pos.le]) (c k m)).integrableOn
  have hnorm_eq : ∀ x : Fin d → ℝ,
      ‖e x - c' k‖ ^ ρ = ∑ m : Fin d, |x m - c k m| ^ ρ := fun x ↦ by
    have hdiff : e x - c' k = WithLp.toLp (ENNReal.ofReal ρ) (fun m ↦ x m - c k m) := by
      ext m; simp [e, c']
    rw [hdiff, PiLp.norm_eq_sum (by simpa [ENNReal.toReal_ofReal hρ_pos.le] using hρ_pos),
      ENNReal.toReal_ofReal hρ_pos.le,
      ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) ρ),
      one_div_mul_cancel hρ_pos.ne', Real.rpow_one]
    simp [Real.norm_eq_abs]
  have he_mp : MeasurePreserving e (Measure.pi μs) μ := ⟨e.measurable, rfl⟩
  rw [hR_eq, ← he_mp.setIntegral_preimage_emb e.measurableEmbedding (fun x ↦ ‖x - c' k‖ ^ ρ)
    (e '' Q), e.injective.preimage_image Q]
  simp_rw [hnorm_eq]
  have hind_eq : ∀ m : Fin d,
      Q.indicator (fun y ↦ |y m - c k m| ^ ρ) =
      fun x : Fin d → ℝ ↦ ∏ j : Fin d,
        if j = m then (Set.Icc (a k m) (b k m)).indicator (fun t ↦ |t - c k m| ^ ρ) (x j) else
          (Set.Icc (a k j) (b k j)).indicator (fun _ ↦ (1 : ℝ)) (x j) := by
    intro m; ext x
    by_cases hxQ : x ∈ Q
    · have hxIcc : ∀ j, x j ∈ Set.Icc (a k j) (b k j) := fun j ↦ hxQ j trivial
      rw [indicator_of_mem hxQ, Finset.prod_eq_single m]
      · simp [indicator_of_mem (hxIcc m)]
      · intro j _ hjm; simp [hjm, indicator_of_mem (hxIcc j)]
      · intro hm; exact (hm (Finset.mem_univ m)).elim
    · have hnot : ∃ j, x j ∉ Set.Icc (a k j) (b k j) := by
        by_contra hall; push Not at hall; exact hxQ fun j _ ↦ hall j
      obtain ⟨j, hj⟩ := hnot
      rw [indicator_of_notMem hxQ, Finset.prod_eq_zero (Finset.mem_univ j)]
      split_ifs with hjm
      · subst hjm; exact indicator_of_notMem hj _
      · exact indicator_of_notMem hj _
  have hint_term : ∀ m : Fin d, IntegrableOn (fun x : Fin d → ℝ ↦ |x m - c k m| ^ ρ)
      Q (Measure.pi μs) := fun m ↦ by
    rw [← integrable_indicator_iff hQ_meas, hind_eq m]
    refine Integrable.fintype_prod (f := fun (j : Fin d) (t : ℝ) ↦
      if j = m then (Set.Icc (a k m) (b k m)).indicator (fun s ↦ |s - c k m| ^ ρ) t else
        (Set.Icc (a k j) (b k j)).indicator (fun _ ↦ (1 : ℝ)) t) fun j ↦ ?_
    split_ifs with hjm
    · subst hjm; exact (integrable_indicator_iff measurableSet_Icc).2 (hint_m j)
    · exact (integrable_indicator_iff measurableSet_Icc).2 integrableOn_const
  have hsum_int : ∀ s : Finset (Fin d),
      IntegrableOn (fun x : Fin d → ℝ ↦ ∑ m ∈ s, |x m - c k m| ^ ρ) Q (Measure.pi μs) ∧
      (∫ x : Fin d → ℝ in Q, ∑ m ∈ s, |x m - c k m| ^ ρ ∂Measure.pi μs) =
        ∑ m ∈ s, ∫ x : Fin d → ℝ in Q, |x m - c k m| ^ ρ ∂Measure.pi μs := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | insert m s hm ih =>
      simp only [Finset.sum_insert hm]
      exact ⟨(hint_term m).add ih.1, (integral_add (hint_term m) ih.1).trans (by rw [ih.2])⟩
  rw [(hsum_int Finset.univ).2]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hpi := integral_fintype_prod_eq_prod
    (fun (j : Fin d) (t : ℝ) ↦
      if j = m then (Set.Icc (a k m) (b k m)).indicator (fun s ↦ |s - c k m| ^ ρ) t else
        (Set.Icc (a k j) (b k j)).indicator (fun _ ↦ (1 : ℝ)) t) (μ := μs)
  rw [← integral_indicator hQ_meas, hind_eq m, hpi,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m)]
  simp only [↓reduceIte, integral_indicator measurableSet_Icc]
  congr 1
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  simp [Finset.ne_of_mem_erase hj, integral_indicator measurableSet_Icc, Measure.real_def]

/-- **Discrete distribution quantization formula**: for `MeasureTheory.finiteProbMeasure x w`
with `w i ≥ 0`, the `ρ`-th power quantization error reduces to a finite sum over support atoms
using cell indicators. -/
theorem quantizationError_discrete_eq {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {ρ : ℝ} (hρ : 0 < ρ) {M : ℕ} {w : Fin M → ℝ} (hw : ∀ i, 0 ≤ w i)
    (x : Fin M → E) {N : ℕ} {R : Fin N → Set E} (hR : ∀ k, MeasurableSet (R k))
    (c : Fin N → E) :
    quantizationError ρ (MeasureTheory.finiteProbMeasure x w) R c ^ ρ =
      ∑ k : Fin N, ∑ i : Fin M, (R k).indicator (fun z ↦ w i * ‖z - c k‖ ^ ρ) (x i) := by
  let μ : Measure E := MeasureTheory.finiteProbMeasure x w
  rw [quantizationError_rpow_eq_sum hρ μ R c]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← integral_indicator (hR k)]
  have hmeas_g : Measurable ((R k).indicator (fun z : E ↦ ‖z - c k‖ ^ ρ)) :=
    ((continuous_id.sub continuous_const).norm.measurable.pow_const ρ).indicator (hR k)
  have hterm_nonneg : ∀ i : Fin M, 0 ≤ (R k).indicator (fun z ↦ w i * ‖z - c k‖ ^ ρ) (x i) :=
    fun i ↦ indicator_nonneg (fun _ _ ↦ mul_nonneg (hw i) (Real.rpow_nonneg (norm_nonneg _) ρ)) _
  have hlin : ∫⁻ z : E, ENNReal.ofReal ((R k).indicator (fun z ↦ ‖z - c k‖ ^ ρ) z) ∂μ =
      ENNReal.ofReal (∑ i : Fin M, (R k).indicator (fun z ↦ w i * ‖z - c k‖ ^ ρ) (x i)) := by
    rw [show μ = ∑ i : Fin M, ENNReal.ofReal (w i) • Measure.dirac (x i) from
      MeasureTheory.finiteProbMeasure_def x w, lintegral_finsetSum_measure,
      ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hterm_nonneg i]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdir : ∫⁻ z : E, ENNReal.ofReal ((R k).indicator (fun z ↦ ‖z - c k‖ ^ ρ) z)
        ∂Measure.dirac (x i) =
        ENNReal.ofReal ((R k).indicator (fun z ↦ ‖z - c k‖ ^ ρ) (x i)) :=
      lintegral_dirac' (x i) (ENNReal.measurable_ofReal.comp hmeas_g)
    rw [lintegral_smul_measure, hdir, smul_eq_mul]
    by_cases hx : x i ∈ R k
    · rw [indicator_of_mem hx, indicator_of_mem hx, ENNReal.ofReal_mul (hw i)]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, ENNReal.ofReal_zero, mul_zero]
  have hint_g : Integrable ((R k).indicator (fun z : E ↦ ‖z - c k‖ ^ ρ)) μ := by
    refine ⟨hmeas_g.aestronglyMeasurable, ?_⟩
    have hle : ∫⁻ z : E, ‖(R k).indicator (fun z ↦ ‖z - c k‖ ^ ρ) z‖ₑ ∂μ ≤
        ∫⁻ z : E, ENNReal.ofReal ((R k).indicator (fun z ↦ ‖z - c k‖ ^ ρ) z) ∂μ := by
      refine lintegral_mono fun z ↦ ?_
      by_cases hz : z ∈ R k
      · rw [indicator_of_mem hz, Real.eNorm_eq_ofReal_abs,
          abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) ρ)]
      · rw [indicator_of_notMem hz, eNorm_zero, ENNReal.ofReal_zero]
    exact hle.trans_lt (hlin ▸ ENNReal.ofReal_lt_top)
  have hnonneg_g : ∀ z : E, 0 ≤ (R k).indicator (fun z ↦ ‖z - c k‖ ^ ρ) z := fun z ↦
    indicator_nonneg (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) ρ) z
  have hofReal : ENNReal.ofReal (∫ z : E, (R k).indicator (fun z ↦ ‖z - c k‖ ^ ρ) z ∂μ) =
      ENNReal.ofReal (∑ i : Fin M, (R k).indicator (fun z ↦ w i * ‖z - c k‖ ^ ρ) (x i)) :=
    (ofReal_integral_eq_lintegral_ofReal hint_g (ae_of_all _ hnonneg_g)).trans hlin
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hnonneg_g)
    (Finset.sum_nonneg fun i _ ↦ hterm_nonneg i)).1 hofReal

end QuantizationOperator

/-! ### 4. Problem Formulation (Problem 1) -/

section ProblemFormulation

/-- Extended worst-case pushforward Wasserstein distance over the ambiguity ball
`ambiguityBall ρ X μ θ`. -/
def worstCasePushforwardEDist {E F : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    [PseudoMetricSpace F] [MeasurableSpace F] (ρ : ℝ) (X : Set E) (f : E → F)
    (μ ν : Measure E) (θ : ℝ) : ℝ≥0∞ :=
  ⨆ Q ∈ ambiguityBall ρ X μ θ, TauCeti.wassersteinEDist (ENNReal.ofReal ρ) (Q.map f) (ν.map f)

/-- Definitional equation for `worstCasePushforwardEDist`. -/
theorem worstCasePushforwardEDist_def {E F : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    [PseudoMetricSpace F] [MeasurableSpace F] (ρ : ℝ) (X : Set E) (f : E → F)
    (μ ν : Measure E) (θ : ℝ) :
    worstCasePushforwardEDist ρ X f μ ν θ =
      ⨆ Q ∈ ambiguityBall ρ X μ θ,
        TauCeti.wassersteinEDist (ENNReal.ofReal ρ) (Q.map f) (ν.map f) :=
  rfl

/-- Real-valued worst-case pushforward Wasserstein distance over `ambiguityBall ρ X μ θ`. -/
def worstCasePushforwardDist {E F : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    [PseudoMetricSpace F] [MeasurableSpace F] (ρ : ℝ) (X : Set E) (f : E → F)
    (μ ν : Measure E) (θ : ℝ) : ℝ :=
  (worstCasePushforwardEDist ρ X f μ ν θ).toReal

/-- Definitional equation for `worstCasePushforwardDist`. -/
theorem worstCasePushforwardDist_def {E F : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    [PseudoMetricSpace F] [MeasurableSpace F] (ρ : ℝ) (X : Set E) (f : E → F)
    (μ ν : Measure E) (θ : ℝ) :
    worstCasePushforwardDist ρ X f μ ν θ = (worstCasePushforwardEDist ρ X f μ ν θ).toReal :=
  rfl

/-- `worstCasePushforwardDist` is always nonnegative. -/
theorem worstCasePushforwardDist_nonneg {E F : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    [PseudoMetricSpace F] [MeasurableSpace F] (ρ : ℝ) (X : Set E) (f : E → F)
    (μ ν : Measure E) (θ : ℝ) :
    0 ≤ worstCasePushforwardDist ρ X f μ ν θ :=
  ENNReal.toReal_nonneg

/-- At radius `θ = 0` (`0 < ρ`), `worstCasePushforwardEDist ρ X f μ ν 0` reduces to the direct
pushforward extended Wasserstein distance `wassersteinEDist (ENNReal.ofReal ρ) (μ.map f) (ν.map f)`.
-/
theorem worstCasePushforwardEDist_zero_eq {E F : Type*} [PseudoMetricSpace E] [PolishSpace E]
    [MeasurableSpace E] [BorelSpace E] [PseudoMetricSpace F] [MeasurableSpace F] {ρ : ℝ}
    (hρ : 0 < ρ) {X : Set E} (f : E → F) {μ : Measure E} [IsProbabilityMeasure μ]
    (hμX : μ Xᶜ = 0) (ν : Measure E) :
    worstCasePushforwardEDist ρ X f μ ν 0 =
      TauCeti.wassersteinEDist (ENNReal.ofReal ρ) (μ.map f) (ν.map f) := by
  rw [worstCasePushforwardEDist_def, ambiguityBall_zero_eq_singleton hρ hμX, iSup_singleton]

/-- At radius `θ = 0` (`0 < ρ`), `worstCasePushforwardDist ρ X f μ ν 0` reduces to the direct
pushforward Wasserstein distance `wassersteinDist ρ (μ.map f) (ν.map f)`. -/
theorem worstCasePushforwardDist_zero_eq {E F : Type*} [PseudoMetricSpace E] [PolishSpace E]
    [MeasurableSpace E] [BorelSpace E] [PseudoMetricSpace F] [MeasurableSpace F] {ρ : ℝ}
    (hρ : 0 < ρ) {X : Set E} (f : E → F) {μ : Measure E} [IsProbabilityMeasure μ]
    (hμX : μ Xᶜ = 0) (ν : Measure E) :
    worstCasePushforwardDist ρ X f μ ν 0 = wassersteinDist ρ (μ.map f) (ν.map f) := by
  rw [worstCasePushforwardDist_def, worstCasePushforwardEDist_zero_eq hρ f hμX ν,
    wassersteinDist_def]

/-- For every `Q ∈ ambiguityBall ρ X μ θ`, `wassersteinDist ρ (Q.map f) (ν.map f)` is bounded by
`worstCasePushforwardDist ρ X f μ ν θ` whenever the worst-case extended distance is finite. -/
theorem wassersteinDist_map_le_worstCasePushforwardDist {E F : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [PseudoMetricSpace F] [MeasurableSpace F] {ρ : ℝ} {X : Set E}
    {f : E → F} {μ ν : Measure E} {θ : ℝ}
    (hfin : worstCasePushforwardEDist ρ X f μ ν θ ≠ ⊤) {Q : Measure E}
    (hQ : Q ∈ ambiguityBall ρ X μ θ) :
    wassersteinDist ρ (Q.map f) (ν.map f) ≤ worstCasePushforwardDist ρ X f μ ν θ := by
  rw [wassersteinDist_def, worstCasePushforwardDist_def]
  exact ENNReal.toReal_mono hfin (le_iSup₂ (f := fun Q _ ↦
    TauCeti.wassersteinEDist (ENNReal.ofReal ρ) (Q.map f) (ν.map f)) Q hQ)

/-- Equality between `worstCasePushforwardDist` and `sSup` of real Wasserstein distances over
`ambiguityBall ρ X μ θ` when the ambiguity ball is nonempty and the extended supremum is finite. -/
theorem worstCasePushforwardDist_eq_sSup {E F : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    [PseudoMetricSpace F] [MeasurableSpace F] {ρ : ℝ} {X : Set E} {f : E → F}
    {μ ν : Measure E} {θ : ℝ} (hne : (ambiguityBall ρ X μ θ).Nonempty)
    (hfin : worstCasePushforwardEDist ρ X f μ ν θ ≠ ⊤) :
    worstCasePushforwardDist ρ X f μ ν θ =
      sSup {v : ℝ | ∃ Q ∈ ambiguityBall ρ X μ θ, v = wassersteinDist ρ (Q.map f) (ν.map f)} := by
  let S : Set ℝ := {v : ℝ | ∃ Q ∈ ambiguityBall ρ X μ θ,
    v = wassersteinDist ρ (Q.map f) (ν.map f)}
  have hS_ne : S.Nonempty := by
    obtain ⟨Q, hQ⟩ := hne
    exact ⟨_, Q, hQ, rfl⟩
  have hS_bdd : BddAbove S := by
    refine ⟨worstCasePushforwardDist ρ X f μ ν θ, ?_⟩
    rintro v ⟨Q, hQ, rfl⟩
    exact wassersteinDist_map_le_worstCasePushforwardDist hfin hQ
  have h0_le : 0 ≤ sSup S := by
    obtain ⟨w, Q, _, rfl⟩ := hS_ne
    exact (wassersteinDist_nonneg _ _ _).trans (le_csSup hS_bdd ⟨Q, ‹_›, rfl⟩)
  refine le_antisymm ?_ (csSup_le hS_ne fun v ⟨Q, hQ, hv⟩ ↦
    hv ▸ wassersteinDist_map_le_worstCasePushforwardDist hfin hQ)
  rw [worstCasePushforwardDist_def, ← ENNReal.ofReal_le_ofReal_iff h0_le,
    ENNReal.ofReal_toReal hfin, worstCasePushforwardEDist_def]
  refine iSup₂_le fun Q hQ ↦ ?_
  have hQ_ne_top : TauCeti.wassersteinEDist (ENNReal.ofReal ρ) (Q.map f) (ν.map f) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (le_iSup₂ (f := fun Q' _ ↦
      TauCeti.wassersteinEDist (ENNReal.ofReal ρ) (Q'.map f) (ν.map f)) Q hQ)
  rw [← ofReal_wassersteinDist hQ_ne_top]
  exact ENNReal.ofReal_le_ofReal (le_csSup hS_bdd ⟨Q, hQ, rfl⟩)

/-- Specification for a measurable partition `R` of `X`, locations `c` in `X`, and upper bound
`W ≥ 0` achieving `ε`-accuracy (`0 < ε`) for the ambiguity-ball worst-case pushforward Wasserstein
distance when `1 ≤ ρ`, `0 ≤ θ`, `μ ∈ P_ρ(X)`, and both extended worst-case suprema are finite. -/
def SolvesMainProblem {E F : Type*} [AddCommMonoid E] [PseudoMetricSpace E] [MeasurableSpace E]
    [PseudoMetricSpace F] [MeasurableSpace F] (ρ : ℝ) (X : Set E) (f : E → F) (μ : Measure E)
    (θ ε W : ℝ) {N : ℕ} (R : Fin N → Set E) (c : Fin N → E) : Prop :=
  1 ≤ ρ ∧
  IsFiniteMomentProb ρ X μ ∧
  0 ≤ θ ∧
  0 < ε ∧
  IsMeasurablePartitionOf X R ∧
  (∀ i, c i ∈ X) ∧
  0 ≤ W ∧
  worstCasePushforwardEDist ρ X f μ (quantizedDist μ R c) θ ≠ ⊤ ∧
  worstCasePushforwardEDist ρ X f μ μ θ ≠ ⊤ ∧
  |worstCasePushforwardDist ρ X f μ (quantizedDist μ R c) θ -
    worstCasePushforwardDist ρ X f μ μ θ| ≤ ε ∧
  worstCasePushforwardDist ρ X f μ (quantizedDist μ R c) θ ≤ W

/-- Definitional characterization of `SolvesMainProblem`. -/
theorem solvesMainProblem_def {E F : Type*} [AddCommMonoid E] [PseudoMetricSpace E]
    [MeasurableSpace E] [PseudoMetricSpace F] [MeasurableSpace F] (ρ : ℝ) (X : Set E) (f : E → F)
    (μ : Measure E) (θ ε W : ℝ) {N : ℕ} (R : Fin N → Set E) (c : Fin N → E) :
    SolvesMainProblem ρ X f μ θ ε W R c ↔
      1 ≤ ρ ∧
      IsFiniteMomentProb ρ X μ ∧
      0 ≤ θ ∧
      0 < ε ∧
      IsMeasurablePartitionOf X R ∧
      (∀ i, c i ∈ X) ∧
      0 ≤ W ∧
      worstCasePushforwardEDist ρ X f μ (quantizedDist μ R c) θ ≠ ⊤ ∧
      worstCasePushforwardEDist ρ X f μ μ θ ≠ ⊤ ∧
      |worstCasePushforwardDist ρ X f μ (quantizedDist μ R c) θ -
        worstCasePushforwardDist ρ X f μ μ θ| ≤ ε ∧
      worstCasePushforwardDist ρ X f μ (quantizedDist μ R c) θ ≤ W :=
  Iff.rfl

/-- Any triple `(R, c, W)` satisfying `SolvesMainProblem` provides an explicit finite
over-approximation `W + ε` for the distributionally robust uncertainty propagation supremum
$\sup_{\mathbb{Q} \in \mathbb{B}_\theta(\mathbb{P})} \mathbb{W}_\rho(f\#\mathbb{Q}, f\#\mathbb{P})$.
-/
theorem worstCasePushforwardDist_self_le_of_solvesMainProblem {E F : Type*} [AddCommMonoid E]
    [PseudoMetricSpace E] [MeasurableSpace E] [PseudoMetricSpace F] [MeasurableSpace F]
    {ρ : ℝ} {X : Set E} {f : E → F} {μ : Measure E} {θ ε W : ℝ} {N : ℕ}
    {R : Fin N → Set E} {c : Fin N → E} (h : SolvesMainProblem ρ X f μ θ ε W R c) :
    worstCasePushforwardEDist ρ X f μ μ θ ≠ ⊤ ∧
      worstCasePushforwardDist ρ X f μ μ θ ≤ W + ε := by
  rcases h with ⟨_, _, _, _, _, _, _, _, hfin_self, hconv, hbound⟩
  have hsub : worstCasePushforwardDist ρ X f μ μ θ -
      worstCasePushforwardDist ρ X f μ (quantizedDist μ R c) θ ≤ ε := by
    rw [abs_sub_comm] at hconv
    exact (le_abs_self _).trans hconv
  exact ⟨hfin_self, by linarith⟩

end ProblemFormulation

end Papers.arxiv_2506_08689
