module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinghui Chen, Edward Furman, X. Sheldon
   Lin, "Static marginal expected shortfall: Systemic risk measurement under dependence
   uncertainty", arXiv:2504.19953 (v2), https://arxiv.org/abs/2504.19953. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.TailAllocation
public import PaperLib.Probability.Decision.WeightedPricing
public import PaperLib.Probability.ConvexOrder.CompleteMixability

/-!
# Core Definitions for Static Marginal Expected Shortfall Under Dependence Uncertainty

This module defines the risk functionals, quantile rearrangement copies, joint mixability and
$p$-concentration predicates, unconstrained and factor-constrained $\mathrm{MES}$ bounds,
dependence-uncertainty spreads $\delta_{j,p}$, linear-regression constrained bounds
$m_j^l(p), M_j^l(p)$, and Systemic Risk Criticality Indices ($\mathrm{SRCI}$s) $\beta_{j,p}$ and
$\beta_{j,p}^f$ for `arXiv:2504.19953v2`.

## Main declarations

* `Papers.«arxiv-2504.19953».varRisk`, `Papers.«arxiv-2504.19953».esRisk`,
  `Papers.«arxiv-2504.19953».lesRisk`, `Papers.«arxiv-2504.19953».mesRisk`: Value-at-Risk,
  Expected Shortfall, Left Expected Shortfall, and Marginal Expected Shortfall.
* `Papers.«arxiv-2504.19953».aggRisk`, `Papers.«arxiv-2504.19953».comonotoneCoord`,
  `Papers.«arxiv-2504.19953».antimonotoneCoord`, `Papers.«arxiv-2504.19953».comonotoneAgg`,
  `Papers.«arxiv-2504.19953».antimonotoneAgg`, `Papers.«arxiv-2504.19953».condComonotoneCoord`,
  `Papers.«arxiv-2504.19953».condComonotoneAgg`, `Papers.«arxiv-2504.19953».condAntimonotoneAgg`:
  aggregate risks and unconditional/conditional quantile rearrangement copies.
* `Papers.«arxiv-2504.19953».IsJointlyMixableTuple`, `Papers.«arxiv-2504.19953».IsPTailEventFor`,
  `Papers.«arxiv-2504.19953».IsPConcentrated`: joint mixability and $p$-concentration.
* `Papers.«arxiv-2504.19953».unconstrainedLowerBound`,
  `Papers.«arxiv-2504.19953».unconstrainedUpperBound`,
  `Papers.«arxiv-2504.19953».unconstrainedContLowerBound`,
  `Papers.«arxiv-2504.19953».unconstrainedContUpperBound`,
  `Papers.«arxiv-2504.19953».factorLowerBound`, `Papers.«arxiv-2504.19953».factorUpperBound`,
  `Papers.«arxiv-2504.19953».depUncertaintySpread`,
  `Papers.«arxiv-2504.19953».linearCondLowerBound`,
  `Papers.«arxiv-2504.19953».linearCondUpperBound`,
  `Papers.«arxiv-2504.19953».srciUnconstrained`, `Papers.«arxiv-2504.19953».srciConstrained`:
  risk bounds, spread improvement, and Systemic Risk Criticality Indices.

## Source correspondence

* Sections 1, 2.1, 2.2, 3, 4, and 5.4 of `MES_under_dependence_uncertainty_v4.tex`
  (`arXiv:2504.19953v2`).

## Formalization notes

Definitions match the compiled source; theorem-level statement notes and counterexamples are
documented under `## Formalization Notes` in `Papers/arxiv-2504.19953/README.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2504_19953

/-! ### 1. Risk Measures and Aggregate Risks -/

section RiskFunctionals

/-- Value-at-Risk $\mathrm{VaR}_p(X) = F_X^{-1}(p)$ of a real random variable `X` under `P`. -/
def varRisk {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (p : ℝ) (X : Ω → ℝ) : ℝ :=
  rvValueAtRisk P p X

lemma varRisk_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (p : ℝ) (X : Ω → ℝ) :
    varRisk P p X = rvValueAtRisk P p X := rfl

@[simp, grind =]
lemma varRisk_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (p : ℝ) (X : Ω → ℝ) :
    varRisk P p X = (P.map X).quantile p := by
  simp only [varRisk_def, rvValueAtRisk_apply, valueAtRisk_apply]

/-- Expected Shortfall $\mathrm{ES}_p(X)$ of a real random variable `X` under `P`. -/
def esRisk {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (p : ℝ) (X : Ω → ℝ) : ℝ :=
  rvExpectedShortfall P p X

lemma esRisk_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (p : ℝ) (X : Ω → ℝ) :
    esRisk P p X = rvExpectedShortfall P p X := rfl

@[simp, grind =]
lemma esRisk_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (p : ℝ) (X : Ω → ℝ) :
    esRisk P p X = (1 - p)⁻¹ * ∫ u in Set.Ioo p 1, (P.map X).quantile u := by
  simp only [esRisk_def, rvExpectedShortfall_apply, expectedShortfall_apply]

/-- Left Expected Shortfall
$\mathrm{LES}_p(X) = \mathbb{E}[X \mid X \le \mathrm{VaR}_p(X)]$. -/
def lesRisk {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (p : ℝ) (X : Ω → ℝ) : ℝ :=
  leftExpectedShortfall P p X

lemma lesRisk_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (p : ℝ) (X : Ω → ℝ) :
    lesRisk P p X = leftExpectedShortfall P p X := rfl

@[simp, grind =]
lemma lesRisk_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (p : ℝ) (X : Ω → ℝ) :
    lesRisk P p X = ∫ ω, X ω ∂(P[| X ⁻¹' Set.Iic (rvValueAtRisk P p X)]) := by
  simp only [lesRisk_def, leftExpectedShortfall_apply]

/-- Marginal Expected Shortfall
$\mathrm{MES}_p(X, S) = \mathbb{E}[X \mid S > \mathrm{VaR}_p(S)]$. -/
def mesRisk {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (p : ℝ) (X S : Ω → ℝ) : ℝ :=
  marginalExpectedShortfall P p X S

lemma mesRisk_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (p : ℝ) (X S : Ω → ℝ) :
    mesRisk P p X S = marginalExpectedShortfall P p X S := rfl

@[simp, grind =]
lemma mesRisk_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (p : ℝ) (X S : Ω → ℝ) :
    mesRisk P p X S = ∫ ω, X ω ∂(P[| S ⁻¹' Set.Ioi (rvValueAtRisk P p S)]) := by
  simp only [mesRisk_def, marginalExpectedShortfall_apply]

/-- Aggregate portfolio risk $S = \sum_{i=1}^d X_i$ of a `d`-tuple of random variables. -/
def aggRisk {Ω : Type*} {d : ℕ} (X : Fin d → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ i : Fin d, X i ω

lemma aggRisk_def {Ω : Type*} {d : ℕ} (X : Fin d → Ω → ℝ) :
    aggRisk X = fun ω ↦ ∑ i : Fin d, X i ω := rfl

@[simp, grind =]
lemma aggRisk_apply {Ω : Type*} {d : ℕ} (X : Fin d → Ω → ℝ) (ω : Ω) :
    aggRisk X ω = ∑ i : Fin d, X i ω := rfl

@[fun_prop]
lemma measurable_aggRisk {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {X : Fin d → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) : Measurable (aggRisk X) :=
  Finset.measurable_sum Finset.univ fun i _ ↦ hX i

/-- Comonotone quantile copy $X^c = F_X^{-1}(U)$ driven by uniform variable `U`. -/
def comonotoneCoord {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) (U : Ω → ℝ)
    (ω : Ω) : ℝ :=
  comonotoneCopy P X U ω

lemma comonotoneCoord_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ)
    (U : Ω → ℝ) : comonotoneCoord P X U = comonotoneCopy P X U := rfl

@[simp, grind =]
lemma comonotoneCoord_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ)
    (U : Ω → ℝ) (ω : Ω) : comonotoneCoord P X U ω = (P.map X).quantile (U ω) := by
  simp only [comonotoneCoord_def, comonotoneCopy_apply]

/-- Antimonotone quantile copy $X^a = F_X^{-1}(1 - U)$ driven by uniform variable `U`. -/
def antimonotoneCoord {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) (U : Ω → ℝ)
    (ω : Ω) : ℝ :=
  antimonotoneCopy P X U ω

lemma antimonotoneCoord_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ)
    (U : Ω → ℝ) : antimonotoneCoord P X U = antimonotoneCopy P X U := rfl

@[simp, grind =]
lemma antimonotoneCoord_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ)
    (U : Ω → ℝ) (ω : Ω) : antimonotoneCoord P X U ω = (P.map X).quantile (1 - U ω) := by
  simp only [antimonotoneCoord_def, antimonotoneCopy_apply]

/-- Comonotone aggregate rearrangement $S^c = F_S^{-1}(U)$ of an aggregate risk `S`. -/
def comonotoneAgg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (S : Ω → ℝ) (U : Ω → ℝ)
    (ω : Ω) : ℝ :=
  (P.map S).quantile (U ω)

lemma comonotoneAgg_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (S : Ω → ℝ)
    (U : Ω → ℝ) : comonotoneAgg P S U = fun ω ↦ (P.map S).quantile (U ω) := rfl

@[simp, grind =]
lemma comonotoneAgg_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (S : Ω → ℝ)
    (U : Ω → ℝ) (ω : Ω) : comonotoneAgg P S U ω = (P.map S).quantile (U ω) := rfl

/-- Antimonotone aggregate rearrangement $S^a = F_S^{-1}(1 - U)$ of an aggregate risk `S`. -/
def antimonotoneAgg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (S : Ω → ℝ) (U : Ω → ℝ)
    (ω : Ω) : ℝ :=
  (P.map S).quantile (1 - U ω)

lemma antimonotoneAgg_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (S : Ω → ℝ)
    (U : Ω → ℝ) : antimonotoneAgg P S U = fun ω ↦ (P.map S).quantile (1 - U ω) := rfl

@[simp, grind =]
lemma antimonotoneAgg_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (S : Ω → ℝ)
    (U : Ω → ℝ) (ω : Ω) : antimonotoneAgg P S U ω = (P.map S).quantile (1 - U ω) := rfl

end RiskFunctionals

/-! ### 2. Factor-Model Conditional Risks and Rearrangements -/

section FactorRearrangements

/-- Conditional individual risk $X_{i|y}(z) = f_i(y, z)$ for factor realization `y`. -/
def condRisk {ΩY ΩZ : Type*} {d : ℕ} (f : Fin d → ΩY → ΩZ → ℝ) (y : ΩY) (i : Fin d)
    (z : ΩZ) : ℝ :=
  f i y z

lemma condRisk_def {ΩY ΩZ : Type*} {d : ℕ} (f : Fin d → ΩY → ΩZ → ℝ) (y : ΩY) (i : Fin d) :
    condRisk f y i = f i y := rfl

@[simp, grind =]
lemma condRisk_apply {ΩY ΩZ : Type*} {d : ℕ} (f : Fin d → ΩY → ΩZ → ℝ) (y : ΩY) (i : Fin d)
    (z : ΩZ) : condRisk f y i z = f i y z := rfl

/-- Conditional aggregate risk $S_{|y}(z) = \sum_{i=1}^d f_i(y, z)$ given factor `y`. -/
def condAgg {ΩY ΩZ : Type*} {d : ℕ} (f : Fin d → ΩY → ΩZ → ℝ) (y : ΩY) (z : ΩZ) : ℝ :=
  ∑ i : Fin d, f i y z

lemma condAgg_def {ΩY ΩZ : Type*} {d : ℕ} (f : Fin d → ΩY → ΩZ → ℝ) (y : ΩY) :
    condAgg f y = fun z ↦ ∑ i : Fin d, f i y z := rfl

@[simp, grind =]
lemma condAgg_apply {ΩY ΩZ : Type*} {d : ℕ} (f : Fin d → ΩY → ΩZ → ℝ) (y : ΩY) (z : ΩZ) :
    condAgg f y z = ∑ i : Fin d, f i y z := rfl

/-- Conditionally comonotone component $X_{j|Y}^c = F_{j|Y}^{-1}(U)$ on `(ΩY × ΩZ) × ℝ`. -/
def condComonotoneCoord {ΩY ΩZ : Type*} [MeasurableSpace ΩZ] {d : ℕ} (PZ : Measure ΩZ)
    (f : Fin d → ΩY → ΩZ → ℝ) (j : Fin d) (ω : (ΩY × ΩZ) × ℝ) : ℝ :=
  (PZ.map (f j ω.1.1)).quantile ω.2

lemma condComonotoneCoord_def {ΩY ΩZ : Type*} [MeasurableSpace ΩZ] {d : ℕ} (PZ : Measure ΩZ)
    (f : Fin d → ΩY → ΩZ → ℝ) (j : Fin d) :
    condComonotoneCoord PZ f j =
      fun ω : (ΩY × ΩZ) × ℝ ↦ (PZ.map (f j ω.1.1)).quantile ω.2 := rfl

@[simp, grind =]
lemma condComonotoneCoord_apply {ΩY ΩZ : Type*} [MeasurableSpace ΩZ] {d : ℕ} (PZ : Measure ΩZ)
    (f : Fin d → ΩY → ΩZ → ℝ) (j : Fin d) (ω : (ΩY × ΩZ) × ℝ) :
    condComonotoneCoord PZ f j ω = (PZ.map (f j ω.1.1)).quantile ω.2 := rfl

/-- Conditionally comonotone aggregate rearrangement $S_{|Y}^c = F_{S_{|Y}}^{-1}(U)$. -/
def condComonotoneAgg {ΩY ΩZ : Type*} [MeasurableSpace ΩZ] {d : ℕ} (PZ : Measure ΩZ)
    (f : Fin d → ΩY → ΩZ → ℝ) (ω : (ΩY × ΩZ) × ℝ) : ℝ :=
  (PZ.map (condAgg f ω.1.1)).quantile ω.2

lemma condComonotoneAgg_def {ΩY ΩZ : Type*} [MeasurableSpace ΩZ] {d : ℕ} (PZ : Measure ΩZ)
    (f : Fin d → ΩY → ΩZ → ℝ) :
    condComonotoneAgg PZ f =
      fun ω : (ΩY × ΩZ) × ℝ ↦ (PZ.map (condAgg f ω.1.1)).quantile ω.2 := rfl

@[simp, grind =]
lemma condComonotoneAgg_apply {ΩY ΩZ : Type*} [MeasurableSpace ΩZ] {d : ℕ} (PZ : Measure ΩZ)
    (f : Fin d → ΩY → ΩZ → ℝ) (ω : (ΩY × ΩZ) × ℝ) :
    condComonotoneAgg PZ f ω = (PZ.map (condAgg f ω.1.1)).quantile ω.2 := rfl

/-- Conditionally antimonotone aggregate rearrangement $S_{|Y}^a = F_{S_{|Y}}^{-1}(1 - U)$. -/
def condAntimonotoneAgg {ΩY ΩZ : Type*} [MeasurableSpace ΩZ] {d : ℕ} (PZ : Measure ΩZ)
    (f : Fin d → ΩY → ΩZ → ℝ) (ω : (ΩY × ΩZ) × ℝ) : ℝ :=
  (PZ.map (condAgg f ω.1.1)).quantile (1 - ω.2)

lemma condAntimonotoneAgg_def {ΩY ΩZ : Type*} [MeasurableSpace ΩZ] {d : ℕ} (PZ : Measure ΩZ)
    (f : Fin d → ΩY → ΩZ → ℝ) :
    condAntimonotoneAgg PZ f =
      fun ω : (ΩY × ΩZ) × ℝ ↦ (PZ.map (condAgg f ω.1.1)).quantile (1 - ω.2) := rfl

@[simp, grind =]
lemma condAntimonotoneAgg_apply {ΩY ΩZ : Type*} [MeasurableSpace ΩZ] {d : ℕ} (PZ : Measure ΩZ)
    (f : Fin d → ΩY → ΩZ → ℝ) (ω : (ΩY × ΩZ) × ℝ) :
    condAntimonotoneAgg PZ f ω = (PZ.map (condAgg f ω.1.1)).quantile (1 - ω.2) := rfl

/-- Sum of conditionally comonotone components $\sum_{i=1}^d X_{i|Y}^c$ on `(ΩY × ΩZ) × ℝ`. -/
def condComonotoneSum {ΩY ΩZ : Type*} [MeasurableSpace ΩZ] {d : ℕ} (PZ : Measure ΩZ)
    (f : Fin d → ΩY → ΩZ → ℝ) (ω : (ΩY × ΩZ) × ℝ) : ℝ :=
  ∑ i : Fin d, condComonotoneCoord PZ f i ω

lemma condComonotoneSum_def {ΩY ΩZ : Type*} [MeasurableSpace ΩZ] {d : ℕ} (PZ : Measure ΩZ)
    (f : Fin d → ΩY → ΩZ → ℝ) :
    condComonotoneSum PZ f = fun ω ↦ ∑ i : Fin d, condComonotoneCoord PZ f i ω := rfl

@[simp, grind =]
lemma condComonotoneSum_apply {ΩY ΩZ : Type*} [MeasurableSpace ΩZ] {d : ℕ} (PZ : Measure ΩZ)
    (f : Fin d → ΩY → ΩZ → ℝ) (ω : (ΩY × ΩZ) × ℝ) :
    condComonotoneSum PZ f ω = ∑ i : Fin d, (PZ.map (f i ω.1.1)).quantile ω.2 := rfl

end FactorRearrangements

/-! ### 3. Joint Mixability and Risk Concentration -/

section MixabilityAndConcentration

/-- A `d`-tuple of real probability distributions `(F 0, ..., F (d - 1))` is **jointly mixable**
with joint center `c : ℝ` if there exists a probability space supporting measurable random
variables `X i` with `P.map (X i) = F i` such that `∑ i, X i ω = c` `P`-almost surely. -/
def IsJointlyMixableTupleWith {d : ℕ} (F : Fin d → Measure ℝ) (c : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω),
    IsProbabilityMeasure P ∧ ∃ X : Fin d → Ω → ℝ,
      (∀ i, Measurable (X i)) ∧ (∀ i, P.map (X i) = F i) ∧ (∀ᵐ ω ∂P, ∑ i : Fin d, X i ω = c)

lemma isJointlyMixableTupleWith_def {d : ℕ} (F : Fin d → Measure ℝ) (c : ℝ) :
    IsJointlyMixableTupleWith F c =
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω),
        IsProbabilityMeasure P ∧ ∃ X : Fin d → Ω → ℝ,
          (∀ i, Measurable (X i)) ∧ (∀ i, P.map (X i) = F i) ∧
            (∀ᵐ ω ∂P, ∑ i : Fin d, X i ω = c) := rfl

/-- A `d`-tuple of real probability distributions is **jointly mixable** if it is jointly mixable
with some real joint center `c`. -/
def IsJointlyMixableTuple {d : ℕ} (F : Fin d → Measure ℝ) : Prop :=
  ∃ c : ℝ, IsJointlyMixableTupleWith F c

lemma isJointlyMixableTuple_def {d : ℕ} (F : Fin d → Measure ℝ) :
    IsJointlyMixableTuple F = ∃ c : ℝ, IsJointlyMixableTupleWith F c := rfl

@[simp, grind =]
lemma isJointlyMixableTuple_iff {d : ℕ} (F : Fin d → Measure ℝ) :
    IsJointlyMixableTuple F ↔ ∃ c : ℝ, IsJointlyMixableTupleWith F c := Iff.rfl

/-- Every `d`-completely mixable law `ν` with center `c` induces a jointly mixable constant tuple
`fun _ : Fin d ↦ ν` with center `d * c`. -/
theorem isJointlyMixableTupleWith_const_of_isCompletelyMixable {d : ℕ} {ν : Measure ℝ} {c : ℝ}
    (h : IsCompletelyMixable d ν c) :
    IsJointlyMixableTupleWith (fun _ : Fin d ↦ ν) ((d : ℝ) * c) := by
  rcases h with ⟨Ω, mΩ, P, hP, W, hm, hlaw, hsum⟩
  exact ⟨Ω, mΩ, P, hP, W, hm, hlaw, ae_of_all P hsum⟩

/-- A measurable event `A` is a **`p`-tail event** for `X` under `P` if `P.real A = 1 - p`,
`X ≥ VaR_p(X)` `P`-a.e. on `A`, and `X ≤ VaR_p(X)` `P`-a.e. on `Aᶜ`. -/
def IsPTailEventFor {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (p : ℝ)
    (X : Ω → ℝ) (A : Set Ω) : Prop :=
  MeasurableSet A ∧ P.real A = 1 - p ∧
    (∀ᵐ ω ∂P, ω ∈ A → rvValueAtRisk P p X ≤ X ω) ∧
    (∀ᵐ ω ∂P, ω ∉ A → X ω ≤ rvValueAtRisk P p X)

lemma isPTailEventFor_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (p : ℝ)
    (X : Ω → ℝ) (A : Set Ω) :
    IsPTailEventFor P p X A =
      (MeasurableSet A ∧ P.real A = 1 - p ∧
        (∀ᵐ ω ∂P, ω ∈ A → rvValueAtRisk P p X ≤ X ω) ∧
        (∀ᵐ ω ∂P, ω ∉ A → X ω ≤ rvValueAtRisk P p X)) := rfl

@[simp, grind =]
lemma isPTailEventFor_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (p : ℝ)
    (X : Ω → ℝ) (A : Set Ω) :
    IsPTailEventFor P p X A ↔
      MeasurableSet A ∧ P.real A = 1 - p ∧
        (∀ᵐ ω ∂P, ω ∈ A → rvValueAtRisk P p X ≤ X ω) ∧
        (∀ᵐ ω ∂P, ω ∉ A → X ω ≤ rvValueAtRisk P p X) := Iff.rfl

/-- A random vector `X : Fin d → Ω → ℝ` is **`p`-concentrated** under `P` if all coordinates share
a common `p`-tail event `A`. -/
def IsPConcentrated {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (P : Measure Ω) (p : ℝ)
    (X : Fin d → Ω → ℝ) : Prop :=
  ∃ A : Set Ω, ∀ i : Fin d, IsPTailEventFor P p (X i) A

lemma isPConcentrated_def {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (P : Measure Ω) (p : ℝ)
    (X : Fin d → Ω → ℝ) :
    IsPConcentrated P p X = ∃ A : Set Ω, ∀ i : Fin d, IsPTailEventFor P p (X i) A := rfl

@[simp, grind =]
lemma isPConcentrated_iff {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (P : Measure Ω) (p : ℝ)
    (X : Fin d → Ω → ℝ) :
    IsPConcentrated P p X ↔ ∃ A : Set Ω, ∀ i : Fin d, IsPTailEventFor P p (X i) A := Iff.rfl

end MixabilityAndConcentration

/-! ### 4. Unconstrained, Factor-Constrained, and Linear-Regression Bounds and SRCIs -/

section BoundsAndIndices

/-- Feasible set of $\mathrm{MES}_p(X_j, S)$ over all couplings of marginal laws `F` having
positive upper-tail probability `P {S > VaR_p(S)} ≠ 0`. -/
def unconstrainedMesSet {d : ℕ} (F : Fin d → Measure ℝ) (j : Fin d) (p : ℝ) : Set ℝ :=
  {r : ℝ | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω),
    IsProbabilityMeasure P ∧ ∃ X : Fin d → Ω → ℝ,
      (∀ i, Measurable (X i)) ∧ (∀ i, P.map (X i) = F i) ∧
        P (aggRisk X ⁻¹' Set.Ioi (rvValueAtRisk P p (aggRisk X))) ≠ 0 ∧
        r = marginalExpectedShortfall P p (X j) (aggRisk X)}

@[simp, grind =]
lemma mem_unconstrainedMesSet_iff {d : ℕ} {F : Fin d → Measure ℝ} {j : Fin d} {p r : ℝ} :
    r ∈ unconstrainedMesSet F j p ↔
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω),
        IsProbabilityMeasure P ∧ ∃ X : Fin d → Ω → ℝ,
          (∀ i, Measurable (X i)) ∧ (∀ i, P.map (X i) = F i) ∧
            P (aggRisk X ⁻¹' Set.Ioi (rvValueAtRisk P p (aggRisk X))) ≠ 0 ∧
            r = marginalExpectedShortfall P p (X j) (aggRisk X) := Iff.rfl

/-- Feasible set of $\mathrm{MES}_p(X_j, S)$ over couplings of marginal laws `F` whose aggregate
sum satisfies $F_S(\mathrm{VaR}_p(S)) = p$. -/
def unconstrainedContMesSet {d : ℕ} (F : Fin d → Measure ℝ) (j : Fin d) (p : ℝ) : Set ℝ :=
  {r : ℝ | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω),
    IsProbabilityMeasure P ∧ ∃ X : Fin d → Ω → ℝ,
      (∀ i, Measurable (X i)) ∧ (∀ i, P.map (X i) = F i) ∧
        cdf (P.map (aggRisk X)) (rvValueAtRisk P p (aggRisk X)) = p ∧
        r = marginalExpectedShortfall P p (X j) (aggRisk X)}

@[simp, grind =]
lemma mem_unconstrainedContMesSet_iff {d : ℕ} {F : Fin d → Measure ℝ} {j : Fin d} {p r : ℝ} :
    r ∈ unconstrainedContMesSet F j p ↔
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω),
        IsProbabilityMeasure P ∧ ∃ X : Fin d → Ω → ℝ,
          (∀ i, Measurable (X i)) ∧ (∀ i, P.map (X i) = F i) ∧
            cdf (P.map (aggRisk X)) (rvValueAtRisk P p (aggRisk X)) = p ∧
            r = marginalExpectedShortfall P p (X j) (aggRisk X) := Iff.rfl

/-- Unconstrained lower bound $m_j(p)$ on $\mathrm{MES}_p(X_j, S)$. -/
def unconstrainedLowerBound {d : ℕ} (F : Fin d → Measure ℝ) (j : Fin d) (p : ℝ) : ℝ :=
  sInf (unconstrainedMesSet F j p)

lemma unconstrainedLowerBound_def {d : ℕ} (F : Fin d → Measure ℝ) (j : Fin d) (p : ℝ) :
    unconstrainedLowerBound F j p = sInf (unconstrainedMesSet F j p) := rfl

/-- Unconstrained upper bound $M_j(p)$ on $\mathrm{MES}_p(X_j, S)$. -/
def unconstrainedUpperBound {d : ℕ} (F : Fin d → Measure ℝ) (j : Fin d) (p : ℝ) : ℝ :=
  sSup (unconstrainedMesSet F j p)

lemma unconstrainedUpperBound_def {d : ℕ} (F : Fin d → Measure ℝ) (j : Fin d) (p : ℝ) :
    unconstrainedUpperBound F j p = sSup (unconstrainedMesSet F j p) := rfl

/-- Unconstrained lower bound $m_j^{\mathrm{cont}}(p)$ restricted to couplings with
$F_S(\mathrm{VaR}_p(S)) = p$. -/
def unconstrainedContLowerBound {d : ℕ} (F : Fin d → Measure ℝ) (j : Fin d) (p : ℝ) : ℝ :=
  sInf (unconstrainedContMesSet F j p)

lemma unconstrainedContLowerBound_def {d : ℕ} (F : Fin d → Measure ℝ) (j : Fin d) (p : ℝ) :
    unconstrainedContLowerBound F j p = sInf (unconstrainedContMesSet F j p) := rfl

/-- Unconstrained upper bound $M_j^{\mathrm{cont}}(p)$ restricted to couplings with
$F_S(\mathrm{VaR}_p(S)) = p$. -/
def unconstrainedContUpperBound {d : ℕ} (F : Fin d → Measure ℝ) (j : Fin d) (p : ℝ) : ℝ :=
  sSup (unconstrainedContMesSet F j p)

lemma unconstrainedContUpperBound_def {d : ℕ} (F : Fin d → Measure ℝ) (j : Fin d) (p : ℝ) :
    unconstrainedContUpperBound F j p = sSup (unconstrainedContMesSet F j p) := rfl

/-- Feasible set of $\mathrm{MES}_p(X_j, S)$ over couplings with prescribed bivariate joint laws
`H i` of `(X_i, Y)` and positive upper-tail probability `P {S > VaR_p(S)} ≠ 0`. -/
def factorMesSet {d : ℕ} (H : Fin d → Measure (ℝ × ℝ)) (j : Fin d) (p : ℝ) : Set ℝ :=
  {r : ℝ | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω),
    IsProbabilityMeasure P ∧ ∃ (X : Fin d → Ω → ℝ) (Y : Ω → ℝ),
      (∀ i, Measurable (X i)) ∧ Measurable Y ∧
        (∀ i, P.map (fun ω ↦ (X i ω, Y ω)) = H i) ∧
        P (aggRisk X ⁻¹' Set.Ioi (rvValueAtRisk P p (aggRisk X))) ≠ 0 ∧
        r = marginalExpectedShortfall P p (X j) (aggRisk X)}

@[simp, grind =]
lemma mem_factorMesSet_iff {d : ℕ} {H : Fin d → Measure (ℝ × ℝ)} {j : Fin d} {p r : ℝ} :
    r ∈ factorMesSet H j p ↔
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω),
        IsProbabilityMeasure P ∧ ∃ (X : Fin d → Ω → ℝ) (Y : Ω → ℝ),
          (∀ i, Measurable (X i)) ∧ Measurable Y ∧
            (∀ i, P.map (fun ω ↦ (X i ω, Y ω)) = H i) ∧
            P (aggRisk X ⁻¹' Set.Ioi (rvValueAtRisk P p (aggRisk X))) ≠ 0 ∧
            r = marginalExpectedShortfall P p (X j) (aggRisk X) := Iff.rfl

/-- Feasible set of $\mathrm{MES}_p(X_j, S)$ over couplings with prescribed bivariate joint laws
`H i` of `(X_i, Y)` and $F_S(\mathrm{VaR}_p(S)) = p$. -/
def factorContMesSet {d : ℕ} (H : Fin d → Measure (ℝ × ℝ)) (j : Fin d) (p : ℝ) : Set ℝ :=
  {r : ℝ | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω),
    IsProbabilityMeasure P ∧ ∃ (X : Fin d → Ω → ℝ) (Y : Ω → ℝ),
      (∀ i, Measurable (X i)) ∧ Measurable Y ∧
        (∀ i, P.map (fun ω ↦ (X i ω, Y ω)) = H i) ∧
        cdf (P.map (aggRisk X)) (rvValueAtRisk P p (aggRisk X)) = p ∧
        r = marginalExpectedShortfall P p (X j) (aggRisk X)}

@[simp, grind =]
lemma mem_factorContMesSet_iff {d : ℕ} {H : Fin d → Measure (ℝ × ℝ)} {j : Fin d} {p r : ℝ} :
    r ∈ factorContMesSet H j p ↔
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω),
        IsProbabilityMeasure P ∧ ∃ (X : Fin d → Ω → ℝ) (Y : Ω → ℝ),
          (∀ i, Measurable (X i)) ∧ Measurable Y ∧
            (∀ i, P.map (fun ω ↦ (X i ω, Y ω)) = H i) ∧
            cdf (P.map (aggRisk X)) (rvValueAtRisk P p (aggRisk X)) = p ∧
            r = marginalExpectedShortfall P p (X j) (aggRisk X) := Iff.rfl

/-- Factor-constrained lower bound $m_j^f(p)$ on $\mathrm{MES}_p(X_j, S)$. -/
def factorLowerBound {d : ℕ} (H : Fin d → Measure (ℝ × ℝ)) (j : Fin d) (p : ℝ) : ℝ :=
  sInf (factorMesSet H j p)

lemma factorLowerBound_def {d : ℕ} (H : Fin d → Measure (ℝ × ℝ)) (j : Fin d) (p : ℝ) :
    factorLowerBound H j p = sInf (factorMesSet H j p) := rfl

/-- Factor-constrained upper bound $M_j^f(p)$ on $\mathrm{MES}_p(X_j, S)$. -/
def factorUpperBound {d : ℕ} (H : Fin d → Measure (ℝ × ℝ)) (j : Fin d) (p : ℝ) : ℝ :=
  sSup (factorMesSet H j p)

lemma factorUpperBound_def {d : ℕ} (H : Fin d → Measure (ℝ × ℝ)) (j : Fin d) (p : ℝ) :
    factorUpperBound H j p = sSup (factorMesSet H j p) := rfl

/-- Factor-constrained lower bound $m_j^{f,\mathrm{cont}}(p)$ restricted to
$F_S(\mathrm{VaR}_p(S)) = p$. -/
def factorContLowerBound {d : ℕ} (H : Fin d → Measure (ℝ × ℝ)) (j : Fin d) (p : ℝ) : ℝ :=
  sInf (factorContMesSet H j p)

lemma factorContLowerBound_def {d : ℕ} (H : Fin d → Measure (ℝ × ℝ)) (j : Fin d) (p : ℝ) :
    factorContLowerBound H j p = sInf (factorContMesSet H j p) := rfl

/-- Factor-constrained upper bound $M_j^{f,\mathrm{cont}}(p)$ restricted to
$F_S(\mathrm{VaR}_p(S)) = p$. -/
def factorContUpperBound {d : ℕ} (H : Fin d → Measure (ℝ × ℝ)) (j : Fin d) (p : ℝ) : ℝ :=
  sSup (factorContMesSet H j p)

lemma factorContUpperBound_def {d : ℕ} (H : Fin d → Measure (ℝ × ℝ)) (j : Fin d) (p : ℝ) :
    factorContUpperBound H j p = sSup (factorContMesSet H j p) := rfl

/-- Dependence-uncertainty spread reduction $\delta_{j,p} = 1 - \frac{M_j^f - m_j^f}{M_j - m_j}$,
taking the conventional value `1` when `M_j = m_j`. -/
def depUncertaintySpread (m M mF MF : ℝ) : ℝ :=
  if M = m then 1 else 1 - (MF - mF) / (M - m)

lemma depUncertaintySpread_def (m M mF MF : ℝ) :
    depUncertaintySpread m M mF MF = if M = m then 1 else 1 - (MF - mF) / (M - m) := rfl

@[simp, grind =]
lemma depUncertaintySpread_of_eq {m mF MF : ℝ} :
    depUncertaintySpread m m mF MF = 1 := by
  simp [depUncertaintySpread_def]

lemma depUncertaintySpread_of_ne {m M mF MF : ℝ} (h : M ≠ m) :
    depUncertaintySpread m M mF MF = 1 - (MF - mF) / (M - m) := by
  simp [depUncertaintySpread_def, h]

/-- Feasible set of $\mathrm{MES}_p(X_j, S)$ under common affine conditional expectation
$\mathbb{E}[X_i \mid S] = \alpha + \beta S$ and $F_S(\mathrm{VaR}_p(S)) = p$. -/
def linearCondContMesSet {d : ℕ} (F : Fin d → Measure ℝ) (j : Fin d) (p : ℝ) : Set ℝ :=
  {r : ℝ | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω),
    IsProbabilityMeasure P ∧ ∃ X : Fin d → Ω → ℝ,
      (∀ i, Measurable (X i)) ∧ (∀ i, P.map (X i) = F i) ∧
        (∃ α β : ℝ, ∀ i,
          P[X i | MeasurableSpace.comap (aggRisk X) inferInstance] =ᵐ[P]
            fun ω ↦ α + β * aggRisk X ω) ∧
        cdf (P.map (aggRisk X)) (rvValueAtRisk P p (aggRisk X)) = p ∧
        r = marginalExpectedShortfall P p (X j) (aggRisk X)}

@[simp, grind =]
lemma mem_linearCondContMesSet_iff {d : ℕ} {F : Fin d → Measure ℝ} {j : Fin d} {p r : ℝ} :
    r ∈ linearCondContMesSet F j p ↔
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω),
        IsProbabilityMeasure P ∧ ∃ X : Fin d → Ω → ℝ,
          (∀ i, Measurable (X i)) ∧ (∀ i, P.map (X i) = F i) ∧
            (∃ α β : ℝ, ∀ i,
              P[X i | MeasurableSpace.comap (aggRisk X) inferInstance] =ᵐ[P]
                fun ω ↦ α + β * aggRisk X ω) ∧
            cdf (P.map (aggRisk X)) (rvValueAtRisk P p (aggRisk X)) = p ∧
            r = marginalExpectedShortfall P p (X j) (aggRisk X) := Iff.rfl

/-- Linear-regression constrained lower bound $m_j^l(p)$ (with $F_S(\mathrm{VaR}_p(S)) = p$). -/
def linearCondLowerBound {d : ℕ} (F : Fin d → Measure ℝ) (j : Fin d) (p : ℝ) : ℝ :=
  sInf (linearCondContMesSet F j p)

lemma linearCondLowerBound_def {d : ℕ} (F : Fin d → Measure ℝ) (j : Fin d) (p : ℝ) :
    linearCondLowerBound F j p = sInf (linearCondContMesSet F j p) := rfl

/-- Linear-regression constrained upper bound $M_j^l(p)$ (with $F_S(\mathrm{VaR}_p(S)) = p$). -/
def linearCondUpperBound {d : ℕ} (F : Fin d → Measure ℝ) (j : Fin d) (p : ℝ) : ℝ :=
  sSup (linearCondContMesSet F j p)

lemma linearCondUpperBound_def {d : ℕ} (F : Fin d → Measure ℝ) (j : Fin d) (p : ℝ) :
    linearCondUpperBound F j p = sSup (linearCondContMesSet F j p) := rfl

/-- Systemic Risk Criticality Index ($\mathrm{SRCI}$)
$\beta_{j,p} = 1 - \frac{M_j(p) - \mathrm{MES}}{M_j(p) - m_j(p)}$
(equal to `1` when $M_j(p) = m_j(p)$). -/
def srciUnconstrained (m M mes : ℝ) : ℝ :=
  if M = m then 1 else 1 - (M - mes) / (M - m)

lemma srciUnconstrained_def (m M mes : ℝ) :
    srciUnconstrained m M mes = if M = m then 1 else 1 - (M - mes) / (M - m) := rfl

@[simp, grind =]
lemma srciUnconstrained_of_eq {m mes : ℝ} :
    srciUnconstrained m m mes = 1 := by
  simp [srciUnconstrained_def]

lemma srciUnconstrained_of_ne {m M mes : ℝ} (h : M ≠ m) :
    srciUnconstrained m M mes = 1 - (M - mes) / (M - m) := by
  simp [srciUnconstrained_def, h]

/-- Constrained Systemic Risk Criticality Index
$\beta_{j,p}^f = 1 - \frac{M_j^f(p) - \mathrm{MES}}{M_j^f(p) - m_j^f(p)}$
(equal to `1` when $M_j^f(p) = m_j^f(p)$). -/
def srciConstrained (mF MF mes : ℝ) : ℝ :=
  if MF = mF then 1 else 1 - (MF - mes) / (MF - mF)

lemma srciConstrained_def (mF MF mes : ℝ) :
    srciConstrained mF MF mes = if MF = mF then 1 else 1 - (MF - mes) / (MF - mF) := rfl

@[simp, grind =]
lemma srciConstrained_of_eq {mF mes : ℝ} :
    srciConstrained mF mF mes = 1 := by
  simp [srciConstrained_def]

lemma srciConstrained_of_ne {mF MF mes : ℝ} (h : MF ≠ mF) :
    srciConstrained mF MF mes = 1 - (MF - mes) / (MF - mF) := by
  simp [srciConstrained_def, h]

/-- Basic properties of `srciUnconstrained`: boundedness in `[0, 1]` on `[m, M]`. -/
theorem srciUnconstrained_mem_Icc {m M mes : ℝ} (hm : m ≤ mes) (hM : mes ≤ M) :
    srciUnconstrained m M mes ∈ Set.Icc (0 : ℝ) 1 := by
  rcases eq_or_ne M m with rfl | hne
  · simp
  have hpos : 0 < M - m := sub_pos.mpr (lt_of_le_of_ne (hm.trans hM) hne.symm)
  rw [srciUnconstrained_of_ne hne]
  refine ⟨?_, ?_⟩
  · rw [sub_nonneg, div_le_one hpos]; linarith
  · rw [sub_le_self_iff]; exact div_nonneg (sub_nonneg.mpr hM) hpos.le

/-- `srciUnconstrained m M M` equals `1`. -/
theorem srciUnconstrained_eq_one_at_upper {m M : ℝ} :
    srciUnconstrained m M M = 1 := by
  rcases eq_or_ne M m with rfl | hne
  · simp
  · simp [srciUnconstrained_of_ne hne]

/-- `srciUnconstrained m M m` equals `0` whenever `M ≠ m`. -/
theorem srciUnconstrained_eq_zero_at_lower {m M : ℝ} (hne : M ≠ m) :
    srciUnconstrained m M m = 0 := by
  rw [srciUnconstrained_of_ne hne, div_self (sub_ne_zero.mpr hne), sub_self]

/-- Basic properties of `srciConstrained`: boundedness in `[0, 1]` on `[mF, MF]`. -/
theorem srciConstrained_mem_Icc {mF MF mes : ℝ} (hm : mF ≤ mes) (hM : mes ≤ MF) :
    srciConstrained mF MF mes ∈ Set.Icc (0 : ℝ) 1 :=
  srciUnconstrained_mem_Icc hm hM

end BoundsAndIndices

end Papers.arxiv_2504_19953
