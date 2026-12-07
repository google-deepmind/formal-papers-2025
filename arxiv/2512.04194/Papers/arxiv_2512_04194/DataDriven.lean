module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matisse Teuwen, Mathijs Schuurmans,
   Panagiotis Patrinos, "Probabilistic Safety under Arbitrary Disturbance Distributions using
   Piecewise-Affine Control Barrier Functions", arXiv:2512.04194v1,
   https://arxiv.org/abs/2512.04194. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Nonparametric.QuantileConfidence
public import Papers.arxiv_2512_04194.ExitProbability

import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Quantile.Map

/-!
# Data-Driven High-Confidence Probabilistic Safety for Piecewise-Affine CBFs

This module formalizes Section 4 of Teuwen, Schuurmans, and Patrinos (`arXiv:2512.04194v1`),
extending quantile-based piecewise-affine control barrier function (pCBF) verification to unknown
disturbance distributions using finite-sample order-statistic quantile estimators.

## Main results

* `totalFacets`: total facet count `p_bar = ∑ i, p i` across all `d` polyhedra.
* `PiecewiseAffineBarrier.empSample`, `PiecewiseAffineBarrier.empQuantile`: empirical facet
  disturbance samples `Z_t^{ij}(x) = ⟪c_{ij}, g(x, ξ_t)⟫` and their binomial-quantile order
  statistics `Z_{(τ_i)}^{ij}(x)`.
* `dataDriven_quantile_confidence`: joint finite-sample lower confidence bound
  `1 - γ ≤ Pξ^D {∀ i j, Z_{(τ_i)}^{ij}(x) ≤ q_{δ^{(i)}}(⟪c_{ij}, g(x, ξ)⟫)}` whenever
  `D > D_min(γ / p_bar, δ^{(i)})` for all `i`.
* `isHighConfProbCBF_of_dataDriven`: data-driven sufficient condition showing that enforcing the
  empirical-quantile linear constraints on `supp(Pξ^D)` makes `B.barrier` a `(δ, γ)`-pCBF.
* `exitProb_le_of_dataDriven_uniform`, `exitProb_le_of_dataDriven_finite_safeSet`,
  `annealed_exitProb_le_of_indep_datasets`: three sharp finite-horizon data-driven exit
  probability bounds repairing Proposition 4.2 (`prop:dd-guarantee-general`).
* `exitProb_le_of_dataDriven_indep`: improved state-independent disturbance guarantee
  (`g(x, ξ) = ξ`) requiring only confidence level `γ = γ_tilde` without horizon scaling `1 / N`.
* `nonvacuity_dataDriven_1D`: concrete 1D non-Dirac stochastic witness satisfying all hypotheses
  of `exitProb_le_of_dataDriven_indep`.

## Source correspondence

* Equation (17) (`eq:def-Zij`): `PiecewiseAffineBarrier.empSample`.
* Lemma 4.1 (`lem:quantile-bound`): `Statistics.orderStatistic_quantile_confidence` in
  `PaperLib.Statistics.Nonparametric.QuantileConfidence`.
* Proposition 4.1 (`prop:data-driven-ij`): `dataDriven_quantile_confidence`.
* Lemma 4.2 (`cor:conditions-dd`): `isHighConfProbCBF_of_dataDriven`.
* Proposition 4.2 (`prop:dd-guarantee-general`, repaired): `exitProb_le_of_dataDriven_uniform`,
  `exitProb_le_of_dataDriven_finite_safeSet`, and `annealed_exitProb_le_of_indep_datasets`.
* Proposition 4.3 (`prop:data-driven-ij-indep`): `exitProb_le_of_dataDriven_indep`.

## Formalization notes

* In Proposition 4.2 (`prop:dd-guarantee-general`) of `arXiv:2512.04194v1`, the pointwise
  `(δ, γ)`-pCBF guarantee at `γ ≤ γ_tilde / N` is claimed to imply
  `Pξ^D {P_N(x; κ_D) ≤ ε} ≥ 1 - γ_tilde` when a single dataset `D` is reused across all steps on
  an uncountable state space `S`. This fails when the state-dependent disturbance `g(x, ξ)` couples
  visited states `x_k` to `D` (disproved in `erratum_dd_guarantee_general_counterexample`).
  The three sharp repairs (`exitProb_le_of_dataDriven_uniform` for simultaneous uniform events
  on `S`, `exitProb_le_of_dataDriven_finite_safeSet` for finite safe sets satisfying
  `(Sfin.card : ℝ) * γ ≤ γ_tilde`, and `annealed_exitProb_le_of_indep_datasets` for independent
  per-step datasets `D_0, ..., D_{N-1}`) recover valid finite-horizon guarantees.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2512_04194

section DataDrivenQuantiles

variable {n d m nXi D : ℕ} {p : Fin d → ℕ}

/-- Total number of affine facets `p_bar = ∑ i, p i` across all `d` polyhedra. -/
def totalFacets (p : Fin d → ℕ) : ℕ :=
  ∑ i : Fin d, p i

theorem totalFacets_def (p : Fin d → ℕ) :
    totalFacets p = ∑ i : Fin d, p i := by
  rfl

theorem one_le_totalFacets [NeZero d] [∀ i, NeZero (p i)] :
    1 ≤ totalFacets p := by
  rw [totalFacets_def]
  have h0 : (0 : Fin d) ∈ Finset.univ := Finset.mem_univ 0
  calc 1 ≤ p 0 := NeZero.pos (p 0)
    _ ≤ ∑ i : Fin d, p i := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) h0

private lemma div_totalFacets_mem_Ioo [NeZero d] [∀ i, NeZero (p i)]
    {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    γ / totalFacets p ∈ Set.Ioo (0 : ℝ) 1 := by
  have hp_ge1 : (1 : ℝ) ≤ totalFacets p := by exact_mod_cast one_le_totalFacets (p := p)
  have hp_pos : (0 : ℝ) < totalFacets p := lt_of_lt_of_le zero_lt_one hp_ge1
  exact ⟨div_pos hγ.1 hp_pos, (div_lt_one hp_pos).mpr (lt_of_lt_of_le hγ.2 hp_ge1)⟩

/-- Empirical disturbance sample `t ↦ ⟪c_{ij}, g(x, 𝒟 t)⟫` (`Z^{ij}(x)`) from dataset `𝒟`. -/
def PiecewiseAffineBarrier.empSample (B : PiecewiseAffineBarrier n d p)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nXi) → EuclideanSpace ℝ (Fin n))
    (i : Fin d) (j : Fin (p i)) (x : EuclideanSpace ℝ (Fin n))
    (𝒟 : Dataset D nXi) : Fin D → ℝ :=
  fun t ↦ ⟪B.c i j, g x (𝒟 t)⟫_ℝ

theorem PiecewiseAffineBarrier.empSample_def (B : PiecewiseAffineBarrier n d p)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nXi) → EuclideanSpace ℝ (Fin n))
    (i : Fin d) (j : Fin (p i)) (x : EuclideanSpace ℝ (Fin n))
    (𝒟 : Dataset D nXi) :
    B.empSample g i j x 𝒟 = fun t ↦ ⟪B.c i j, g x (𝒟 t)⟫_ℝ := by
  rfl

theorem PiecewiseAffineBarrier.empSample_apply (B : PiecewiseAffineBarrier n d p)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nXi) → EuclideanSpace ℝ (Fin n))
    (i : Fin d) (j : Fin (p i)) (x : EuclideanSpace ℝ (Fin n))
    (𝒟 : Dataset D nXi) (t : Fin D) :
    B.empSample g i j x 𝒟 t = ⟪B.c i j, g x (𝒟 t)⟫_ℝ := by
  rfl

/-- Zero-based order-statistic index bound
`binomialQuantileNat D (δi i) (γ / totalFacets p) - 1 < D` whenever `D` exceeds
`minSampleCount (γ / totalFacets p) (δi i)`. -/
theorem binomialQuantileNat_facet_sub_one_lt [NeZero d] [∀ i, NeZero (p i)]
    {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    {δi : Fin d → ℝ} (hδi : ∀ i, δi i ∈ Set.Ioo (0 : ℝ) 1)
    (hD : ∀ i : Fin d, Statistics.minSampleCount (γ / totalFacets p) (δi i) < (D : ℝ))
    (i : Fin d) :
    Statistics.binomialQuantileNat D (δi i) (γ / totalFacets p) - 1 < D :=
  Statistics.binomialQuantileNat_sub_one_lt D (hδi i)
    (div_totalFacets_mem_Ioo (p := p) hγ) (hD i)

/-- Empirical order-statistic quantile estimator `Z_{(τ_i)}^{ij}(x)` at binomial quantile rank
`τ_i = binomialQuantileNat D (δi i) (γ / totalFacets p)`. -/
def PiecewiseAffineBarrier.empQuantile (B : PiecewiseAffineBarrier n d p)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nXi) → EuclideanSpace ℝ (Fin n))
    (δi : Fin d → ℝ) (γ : ℝ)
    (i : Fin d) (j : Fin (p i)) (x : EuclideanSpace ℝ (Fin n))
    (hτ : Statistics.binomialQuantileNat D (δi i) (γ / totalFacets p) - 1 < D)
    (𝒟 : Dataset D nXi) : ℝ :=
  TauCeti.orderStatistic
    ⟨Statistics.binomialQuantileNat D (δi i) (γ / totalFacets p) - 1, hτ⟩
    (B.empSample g i j x 𝒟)

theorem PiecewiseAffineBarrier.empQuantile_def (B : PiecewiseAffineBarrier n d p)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nXi) → EuclideanSpace ℝ (Fin n))
    (δi : Fin d → ℝ) (γ : ℝ)
    (i : Fin d) (j : Fin (p i)) (x : EuclideanSpace ℝ (Fin n))
    (hτ : Statistics.binomialQuantileNat D (δi i) (γ / totalFacets p) - 1 < D)
    (𝒟 : Dataset D nXi) :
    B.empQuantile g δi γ i j x hτ 𝒟 =
      TauCeti.orderStatistic
        ⟨Statistics.binomialQuantileNat D (δi i) (γ / totalFacets p) - 1, hτ⟩
        (B.empSample g i j x 𝒟) := by
  rfl

private lemma measurable_empQuantile (B : PiecewiseAffineBarrier n d p)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nXi) → EuclideanSpace ℝ (Fin n))
    (δi : Fin d → ℝ) (γ : ℝ)
    (i : Fin d) (j : Fin (p i)) (x : EuclideanSpace ℝ (Fin n))
    (hgx : Measurable (g x))
    (hτ : Statistics.binomialQuantileNat D (δi i) (γ / totalFacets p) - 1 < D) :
    Measurable (B.empQuantile g δi γ i j x hτ) := by
  have hsamp : Measurable (fun 𝒟 : Dataset D nXi ↦ B.empSample g i j x 𝒟) := by
    rw [measurable_pi_iff]
    intro t
    exact (innerSL ℝ (B.c i j)).continuous.measurable.comp (hgx.comp (measurable_pi_apply t))
  exact (TauCeti.measurable_orderStatistic _).comp hsamp

private lemma isProbabilityMeasure_datasetMeasure
    (Pξ : Measure (EuclideanSpace ℝ (Fin nXi))) [IsProbabilityMeasure Pξ] (D : ℕ) :
    IsProbabilityMeasure (datasetMeasure Pξ D) := by
  rw [datasetMeasure_def]
  infer_instance

/-- **Joint finite-sample quantile confidence bound over all facets (`prop:data-driven-ij`).**
For any fixed state `x`, confidence level `γ ∈ (0, 1)`, per-polyhedron levels `δi i ∈ (0, 1)`,
and sample size `D > max_i D_min(γ / p_bar, δi i)`, the binomial quantile ranks lie in
`{1, ..., D}` and simultaneously satisfy `Z_{(τ_i)}^{ij}(x) ≤ q_{δi i}(⟪c_{ij}, g(x, ξ)⟫)`
for all `i, j` with probability at least `1 - γ` under `Pξ^D`. -/
theorem dataDriven_quantile_confidence [NeZero d] [∀ i, NeZero (p i)]
    (Pξ : Measure (EuclideanSpace ℝ (Fin nXi))) [IsProbabilityMeasure Pξ]
    (B : PiecewiseAffineBarrier n d p)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nXi) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (hgx : Measurable (g x))
    {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (δi : Fin d → ℝ) (hδi : ∀ i, δi i ∈ Set.Ioo (0 : ℝ) 1)
    (hD : ∀ i : Fin d, Statistics.minSampleCount (γ / totalFacets p) (δi i) < (D : ℝ)) :
    (∀ i : Fin d,
      1 ≤ Statistics.binomialQuantileNat D (δi i) (γ / totalFacets p) ∧
        Statistics.binomialQuantileNat D (δi i) (γ / totalFacets p) ≤ D) ∧
    1 - γ ≤ (datasetMeasure Pξ D).real
      {𝒟 | ∀ (i : Fin d) (j : Fin (p i)),
        B.empQuantile g δi γ i j x (binomialQuantileNat_facet_sub_one_lt hγ hδi hD i) 𝒟 ≤
          (Pξ.map (fun ξ ↦ ⟪B.c i j, g x ξ⟫_ℝ)).quantile (δi i)} := by
  have hγp : γ / totalFacets p ∈ Set.Ioo (0 : ℝ) 1 := div_totalFacets_mem_Ioo (p := p) hγ
  have hτ : ∀ i : Fin d, Statistics.binomialQuantileNat D (δi i) (γ / totalFacets p) - 1 < D :=
    binomialQuantileNat_facet_sub_one_lt hγ hδi hD
  refine ⟨fun i ↦ ⟨Statistics.one_le_binomialQuantileNat D (hδi i) hγp (hD i),
    Statistics.binomialQuantileNat_le D (hδi i) hγp⟩, ?_⟩
  have : IsProbabilityMeasure (datasetMeasure Pξ D) :=
    isProbabilityMeasure_datasetMeasure Pξ D
  let E : (Σ i : Fin d, Fin (p i)) → Set (Dataset D nXi) := fun idx ↦
    {𝒟 | B.empQuantile g δi γ idx.1 idx.2 x (hτ idx.1) 𝒟 ≤
      (Pξ.map (fun ξ ↦ ⟪B.c idx.1 idx.2, g x ξ⟫_ℝ)).quantile (δi idx.1)}
  have hE_meas : ∀ idx, MeasurableSet (E idx) := fun idx ↦
    measurableSet_le (measurable_empQuantile B g δi γ idx.1 idx.2 x hgx (hτ idx.1))
      measurable_const
  have hE_compl_lt : ∀ idx, (datasetMeasure Pξ D).real (E idx)ᶜ < γ / totalFacets p := by
    intro ⟨i, j⟩
    let φ : EuclideanSpace ℝ (Fin nXi) → ℝ := fun ξ ↦ ⟪B.c i j, g x ξ⟫_ℝ
    have hφ : Measurable φ := (innerSL ℝ (B.c i j)).continuous.measurable.comp hgx
    let Z : Fin D → Dataset D nXi → ℝ := fun t 𝒟 ↦ φ (𝒟 t)
    have hindep : ProbabilityTheory.iIndepFun Z (datasetMeasure Pξ D) := by
      rw [datasetMeasure_def]
      exact (iIndepFun_pi (μ := fun _ : Fin D ↦ Pξ) (fun _ ↦ aemeasurable_id)).comp
        (fun _ ↦ φ) (fun _ ↦ hφ)
    have hlaw : ∀ t : Fin D, ProbabilityTheory.HasLaw (Z t) (Pξ.map φ) (datasetMeasure Pξ D) := by
      intro t
      rw [datasetMeasure_def]
      exact (⟨hφ.aemeasurable, rfl⟩ : HasLaw φ (Pξ.map φ) Pξ).comp
        (measurePreserving_eval (fun _ : Fin D ↦ Pξ) t).hasLaw
    have hlt := Statistics.measureReal_quantile_lt_orderStatistic_lt hindep hlaw hγp (hδi i)
      (hD i) (hτ i)
    have hset_eq : (E ⟨i, j⟩)ᶜ = {𝒟 | (Pξ.map φ).quantile (δi i) <
        TauCeti.orderStatistic
          ⟨Statistics.binomialQuantileNat D (δi i) (γ / totalFacets p) - 1, hτ i⟩
          (fun t ↦ Z t 𝒟)} := by
      ext 𝒟
      simp only [E, Z, φ, B.empQuantile_def, B.empSample_def, Set.mem_compl_iff,
        Set.mem_ofPred_eq, not_le]
    rwa [hset_eq]
  have hgood_eq :
      {𝒟 | ∀ (i : Fin d) (j : Fin (p i)),
        B.empQuantile g δi γ i j x (hτ i) 𝒟 ≤
          (Pξ.map (fun ξ ↦ ⟪B.c i j, g x ξ⟫_ℝ)).quantile (δi i)} =
      (⋃ idx ∈ (Finset.univ : Finset (Σ i : Fin d, Fin (p i))), (E idx)ᶜ)ᶜ := by
    ext 𝒟
    simp only [E, Set.mem_compl_iff, Set.mem_iUnion, Finset.mem_univ, exists_true_left,
      not_exists, not_not, Set.mem_ofPred_eq]
    exact ⟨fun h ⟨i, j⟩ ↦ h i j, fun h i j ↦ h ⟨i, j⟩⟩
  have hunion_meas :
      MeasurableSet (⋃ idx ∈ (Finset.univ : Finset (Σ i : Fin d, Fin (p i))), (E idx)ᶜ) :=
    Finset.measurableSet_biUnion Finset.univ fun idx _ ↦ (hE_meas idx).compl
  have hunion_le :
      (datasetMeasure Pξ D).real
          (⋃ idx ∈ (Finset.univ : Finset (Σ i : Fin d, Fin (p i))), (E idx)ᶜ) ≤
        ∑ idx ∈ (Finset.univ : Finset (Σ i : Fin d, Fin (p i))),
          (datasetMeasure Pξ D).real (E idx)ᶜ :=
    measureReal_biUnion_finset_le Finset.univ (fun idx ↦ (E idx)ᶜ)
  have hsum_le :
      (∑ idx ∈ (Finset.univ : Finset (Σ i : Fin d, Fin (p i))),
        (datasetMeasure Pξ D).real (E idx)ᶜ) ≤ γ := by
    have hterm : ∀ idx ∈ (Finset.univ : Finset (Σ i : Fin d, Fin (p i))),
        (datasetMeasure Pξ D).real (E idx)ᶜ ≤ γ / totalFacets p :=
      fun idx _ ↦ (hE_compl_lt idx).le
    refine (Finset.sum_le_sum hterm).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sigma, Fintype.card_fin,
      nsmul_eq_mul, ← totalFacets_def]
    have hp_ne : (totalFacets p : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (one_le_totalFacets (p := p)))
    exact le_of_eq (mul_div_cancel₀ γ hp_ne)
  rw [hgood_eq, measureReal_compl hunion_meas, probReal_univ]
  linarith

private lemma dataDriven_quantile_confidence_support [NeZero d] [∀ i, NeZero (p i)]
    (Pξ : Measure (EuclideanSpace ℝ (Fin nXi))) [IsProbabilityMeasure Pξ]
    (B : PiecewiseAffineBarrier n d p)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nXi) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (hgx : Measurable (g x))
    {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (δi : Fin d → ℝ) (hδi : ∀ i, δi i ∈ Set.Ioo (0 : ℝ) 1)
    (hD : ∀ i : Fin d, Statistics.minSampleCount (γ / totalFacets p) (δi i) < (D : ℝ)) :
    1 - γ ≤ (datasetMeasure Pξ D).real
      {𝒟 | 𝒟 ∈ datasetSupport Pξ D ∧ ∀ (i : Fin d) (j : Fin (p i)),
        B.empQuantile g δi γ i j x (binomialQuantileNat_facet_sub_one_lt hγ hδi hD i) 𝒟 ≤
          (Pξ.map (fun ξ ↦ ⟪B.c i j, g x ξ⟫_ℝ)).quantile (δi i)} := by
  have : IsProbabilityMeasure (datasetMeasure Pξ D) :=
    isProbabilityMeasure_datasetMeasure Pξ D
  let E : Set (Dataset D nXi) :=
    {𝒟 | ∀ (i : Fin d) (j : Fin (p i)),
      B.empQuantile g δi γ i j x (binomialQuantileNat_facet_sub_one_lt hγ hδi hD i) 𝒟 ≤
        (Pξ.map (fun ξ ↦ ⟪B.c i j, g x ξ⟫_ℝ)).quantile (δi i)}
  have hE := (dataDriven_quantile_confidence Pξ B g x hgx hγ δi hδi hD).2
  have hsub : E \ (datasetSupport Pξ D)ᶜ ⊆
      {𝒟 | 𝒟 ∈ datasetSupport Pξ D ∧ ∀ (i : Fin d) (j : Fin (p i)),
        B.empQuantile g δi γ i j x (binomialQuantileNat_facet_sub_one_lt hγ hδi hD i) 𝒟 ≤
          (Pξ.map (fun ξ ↦ ⟪B.c i j, g x ξ⟫_ℝ)).quantile (δi i)} := by
    rintro 𝒟 ⟨h𝒟E, h𝒟not⟩
    rw [notMem_compl_iff] at h𝒟not
    exact ⟨h𝒟not, h𝒟E⟩
  have hsupp_zero : (datasetMeasure Pξ D) (datasetSupport Pξ D)ᶜ = 0 := by
    rw [datasetSupport_def]
    apply Measure.measure_compl_support
  have hdiff_eq : (datasetMeasure Pξ D) (E \ (datasetSupport Pξ D)ᶜ) = (datasetMeasure Pξ D) E :=
    measure_sdiff_null hsupp_zero
  have hle : (datasetMeasure Pξ D).real E ≤ (datasetMeasure Pξ D).real
      {𝒟 | 𝒟 ∈ datasetSupport Pξ D ∧ ∀ (i : Fin d) (j : Fin (p i)),
        B.empQuantile g δi γ i j x (binomialQuantileNat_facet_sub_one_lt hγ hδi hD i) 𝒟 ≤
          (Pξ.map (fun ξ ↦ ⟪B.c i j, g x ξ⟫_ℝ)).quantile (δi i)} := by
    rw [measureReal_def, ← hdiff_eq, ← measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top (datasetMeasure Pξ D) _) (measure_mono hsub)
  exact hE.trans hle

/-- **Data-driven pCBF sufficient condition (`cor:conditions-dd`).**
If a `𝒟`-measurable control law `κ : Dataset D nXi → ℝ^n → U` satisfies the empirical-quantile
linear constraints for all `𝒟 ∈ supp(Pξ^D)` and all `x ∈ B.safeSet`, with `D` exceeding
`D_min(γ / p_bar, δi i)` and `∑ i, δi i ≤ δ`, then `B.barrier` is a `(δ, γ)`-pCBF. -/
theorem isHighConfProbCBF_of_dataDriven [NeZero d] [∀ i, NeZero (p i)]
    (Pξ : Measure (EuclideanSpace ℝ (Fin nXi))) [IsProbabilityMeasure Pξ]
    (B : PiecewiseAffineBarrier n d p)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nXi) → EuclideanSpace ℝ (Fin n))
    (hg : ∀ x, Measurable (g x))
    (U : Set (EuclideanSpace ℝ (Fin m)))
    {α δ γ : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (δi : Fin d → ℝ) (hδi : ∀ i, δi i ∈ Set.Ioo (0 : ℝ) 1) (hδ_sum : ∑ i : Fin d, δi i ≤ δ)
    (hD : ∀ i : Fin d, Statistics.minSampleCount (γ / totalFacets p) (δi i) < (D : ℝ))
    (κ : Dataset D nXi → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (hκ_meas : ∀ x ∈ B.safeSet, Measurable (fun 𝒟 ↦ κ 𝒟 x))
    (hκ_U : ∀ 𝒟, ∀ x ∈ B.safeSet, κ 𝒟 x ∈ U)
    (hcond : ∀ 𝒟 ∈ datasetSupport Pξ D, ∀ x ∈ B.safeSet, ∀ i : Fin d, ∃ j : Fin (p i),
      -B.empQuantile g δi γ i j x (binomialQuantileNat_facet_sub_one_lt hγ hδi hD i) 𝒟 ≤
        ⟪B.c i j, f x (κ 𝒟 x)⟫_ℝ - B.bTilde α i j x) :
    IsHighConfProbCBF Pξ f g U B.barrier D δ γ := by
  have : IsProbabilityMeasure (datasetMeasure Pξ D) :=
    isProbabilityMeasure_datasetMeasure Pξ D
  rw [IsHighConfProbCBF_def]
  refine ⟨α, hα, fun x hx ↦ ?_⟩
  have hxS : x ∈ B.safeSet := (B.mem_safeSet_iff x).mpr hx
  refine ⟨fun 𝒟 ↦ κ 𝒟 x, hκ_meas x hxS, fun 𝒟 ↦ hκ_U 𝒟 x hxS, ?_⟩
  let E := {𝒟 | 𝒟 ∈ datasetSupport Pξ D ∧ ∀ (i : Fin d) (j : Fin (p i)),
    B.empQuantile g δi γ i j x (binomialQuantileNat_facet_sub_one_lt hγ hδi hD i) 𝒟 ≤
      (Pξ.map (fun ξ ↦ ⟪B.c i j, g x ξ⟫_ℝ)).quantile (δi i)}
  have hE := dataDriven_quantile_confidence_support Pξ B g x (hg x) hγ δi hδi hD
  have hsub : E ⊆
      {𝒟 | 1 - δ ≤ Pξ.real {ξ | α * B.barrier x ≤ B.barrier (f x (κ 𝒟 x) + g x ξ)}} := by
    rintro 𝒟 ⟨h𝒟_supp, h𝒟_q⟩
    have hquant : ∀ i : Fin d, ∃ j : Fin (p i),
        -(Pξ.map (fun ξ ↦ ⟪B.c i j, g x ξ⟫_ℝ)).quantile (δi i) ≤
          ⟪B.c i j, f x (κ 𝒟 x)⟫_ℝ - B.bTilde α i j x := by
      intro i
      obtain ⟨j, hj⟩ := hcond 𝒟 h𝒟_supp x hxS i
      exact ⟨j, by linarith [h𝒟_q i j]⟩
    exact step_prob_ge_of_quantile Pξ B f g α x (κ 𝒟 x) (hg x) δi hδi hδ_sum hquant
  exact hE.trans (ENNReal.toReal_mono (measure_ne_top (datasetMeasure Pξ D) _) (measure_mono hsub))

end DataDrivenQuantiles

section DataDrivenExitBounds

variable {n d m nXi D : ℕ} {p : Fin d → ℕ}

/-- **Uniform-event repair of Proposition 4.2 (`prop:dd-guarantee-general`).**
If there is an event `E ⊆ supp(Pξ^D)` of probability at least `1 - γ_tilde` on which the
empirical quantiles lower-bound the population quantiles simultaneously for all safe states
`x ∈ B.safeSet` and facets `(i, j)`, then `P_N(x₀; κ_𝒟) ≤ ε` holds with probability at least
`1 - γ_tilde` under `Pξ^D` for every `x₀ ∈ B.safeSet`. -/
theorem exitProb_le_of_dataDriven_uniform [NeZero d] [∀ i, NeZero (p i)]
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ)
    {Pξ : Measure (EuclideanSpace ℝ (Fin nXi))} [IsProbabilityMeasure Pξ]
    {ξ : ℕ → Ω → EuclideanSpace ℝ (Fin nXi)}
    (hξ_meas : ∀ k, Measurable[ℱ (k + 1)] (ξ k))
    (hξ_indep : ∀ k, ProbabilityTheory.Indep (MeasurableSpace.comap (ξ k) inferInstance) (ℱ k) P)
    (hξ_law : ∀ k, ProbabilityTheory.HasLaw (ξ k) Pξ P)
    (B : PiecewiseAffineBarrier n d p)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nXi) → EuclideanSpace ℝ (Fin n)}
    (hf : Measurable (Function.uncurry f))
    (hg : Measurable (Function.uncurry g))
    (U : Set (EuclideanSpace ℝ (Fin m)))
    (N : ℕ) {ε γ_tilde γ δ α : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hδ_le : δ ≤ 1 - (1 - ε) ^ ((N : ℝ)⁻¹))
    (δi : Fin d → ℝ) (hδi : ∀ i, δi i ∈ Set.Ioo (0 : ℝ) 1) (hδ_sum : ∑ i : Fin d, δi i ≤ δ)
    (hD : ∀ i : Fin d, Statistics.minSampleCount (γ / totalFacets p) (δi i) < (D : ℝ))
    (κ : Dataset D nXi → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (hκ_meas : ∀ 𝒟 ∈ datasetSupport Pξ D, Measurable (κ 𝒟))
    (hκ_U : ∀ 𝒟 ∈ datasetSupport Pξ D, ∀ x ∈ B.safeSet, κ 𝒟 x ∈ U)
    (hcond : ∀ 𝒟 ∈ datasetSupport Pξ D, ∀ x ∈ B.safeSet, ∀ i : Fin d, ∃ j : Fin (p i),
      -B.empQuantile g δi γ i j x (binomialQuantileNat_facet_sub_one_lt hγ hδi hD i) 𝒟 ≤
        ⟪B.c i j, f x (κ 𝒟 x)⟫_ℝ - B.bTilde α i j x)
    (E : Set (Dataset D nXi))
    (hE_prob : 1 - γ_tilde ≤ (datasetMeasure Pξ D).real E)
    (hE_unif : ∀ 𝒟 ∈ E, 𝒟 ∈ datasetSupport Pξ D ∧
      ∀ x ∈ B.safeSet, ∀ (i : Fin d) (j : Fin (p i)),
        B.empQuantile g δi γ i j x (binomialQuantileNat_facet_sub_one_lt hγ hδi hD i) 𝒟 ≤
          (Pξ.map (fun w ↦ ⟪B.c i j, g x w⟫_ℝ)).quantile (δi i)) :
    ∀ x₀ ∈ B.safeSet,
      1 - γ_tilde ≤
        (datasetMeasure Pξ D).real
          {𝒟 | exitProbConst P f g ξ B.safeSet N x₀ (κ 𝒟) ≤ ε} := by
  have : IsProbabilityMeasure (datasetMeasure Pξ D) :=
    isProbabilityMeasure_datasetMeasure Pξ D
  intro x₀ hx₀
  have hsub : E ⊆ {𝒟 | exitProbConst P f g ξ B.safeSet N x₀ (κ 𝒟) ≤ ε} := by
    intro 𝒟 h𝒟E
    obtain ⟨h𝒟_supp, h𝒟_q⟩ := hE_unif 𝒟 h𝒟E
    have hquant : ∀ k < N, ∀ x ∈ B.safeSet,
        ∃ δi' : Fin d → ℝ, (∀ i, δi' i ∈ Set.Ioo (0 : ℝ) 1) ∧ ∑ i : Fin d, δi' i ≤ δ ∧
          ∀ i : Fin d, ∃ j : Fin (p i),
            -(Pξ.map (fun w ↦ ⟪B.c i j, g x w⟫_ℝ)).quantile (δi' i) ≤
              ⟪B.c i j, f x ((fun _ ↦ κ 𝒟) k x)⟫_ℝ - B.bTilde α i j x := by
      intro _ _ x hx
      refine ⟨δi, hδi, hδ_sum, fun i ↦ ?_⟩
      obtain ⟨j, hj⟩ := hcond 𝒟 h𝒟_supp x hx i
      exact ⟨j, by linarith [h𝒟_q x hx i j]⟩
    have hmain := isProbCBF_and_exitProb_le ℱ hξ_meas hξ_indep hξ_law B hf hg U N
      hε hδ hα hδ_le (fun _ ↦ κ 𝒟) (fun _ ↦ hκ_meas 𝒟 h𝒟_supp)
      (fun _ _ x hx ↦ hκ_U 𝒟 h𝒟_supp x hx) hquant
    rw [Set.mem_ofPred_eq, exitProbConst_def]
    exact hmain.2 x₀ hx₀
  exact hE_prob.trans
    (ENNReal.toReal_mono (measure_ne_top (datasetMeasure Pξ D) _) (measure_mono hsub))

/-- **Finite safe-set repair of Proposition 4.2 (`prop:dd-guarantee-general`).**
When the safe set `B.safeSet` is contained in a finite set `Sfin` with
`(Sfin.card : ℝ) * γ ≤ γ_tilde` (in particular, when `Sfin.card ≤ N` and `γ ≤ γ_tilde / N`),
taking a union bound over `Sfin` guarantees `P_N(x₀; κ_𝒟) ≤ ε` with `Pξ^D`-probability at least
`1 - γ_tilde` for all `x₀ ∈ B.safeSet`. -/
theorem exitProb_le_of_dataDriven_finite_safeSet [NeZero d] [∀ i, NeZero (p i)]
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ)
    {Pξ : Measure (EuclideanSpace ℝ (Fin nXi))} [IsProbabilityMeasure Pξ]
    {ξ : ℕ → Ω → EuclideanSpace ℝ (Fin nXi)}
    (hξ_meas : ∀ k, Measurable[ℱ (k + 1)] (ξ k))
    (hξ_indep : ∀ k, ProbabilityTheory.Indep (MeasurableSpace.comap (ξ k) inferInstance) (ℱ k) P)
    (hξ_law : ∀ k, ProbabilityTheory.HasLaw (ξ k) Pξ P)
    (B : PiecewiseAffineBarrier n d p)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nXi) → EuclideanSpace ℝ (Fin n)}
    (hf : Measurable (Function.uncurry f))
    (hg : Measurable (Function.uncurry g))
    (U : Set (EuclideanSpace ℝ (Fin m)))
    (N : ℕ) {ε γ_tilde γ δ α : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hδ_le : δ ≤ 1 - (1 - ε) ^ ((N : ℝ)⁻¹))
    (δi : Fin d → ℝ) (hδi : ∀ i, δi i ∈ Set.Ioo (0 : ℝ) 1) (hδ_sum : ∑ i : Fin d, δi i ≤ δ)
    (hD : ∀ i : Fin d, Statistics.minSampleCount (γ / totalFacets p) (δi i) < (D : ℝ))
    (Sfin : Finset (EuclideanSpace ℝ (Fin n))) (hSfin : B.safeSet ⊆ (Sfin : Set _))
    (hcard : (Sfin.card : ℝ) * γ ≤ γ_tilde)
    (κ : Dataset D nXi → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (hκ_meas : ∀ 𝒟 ∈ datasetSupport Pξ D, Measurable (κ 𝒟))
    (hκ_U : ∀ 𝒟 ∈ datasetSupport Pξ D, ∀ x ∈ B.safeSet, κ 𝒟 x ∈ U)
    (hcond : ∀ 𝒟 ∈ datasetSupport Pξ D, ∀ x ∈ B.safeSet, ∀ i : Fin d, ∃ j : Fin (p i),
      -B.empQuantile g δi γ i j x (binomialQuantileNat_facet_sub_one_lt hγ hδi hD i) 𝒟 ≤
        ⟪B.c i j, f x (κ 𝒟 x)⟫_ℝ - B.bTilde α i j x) :
    ∀ x₀ ∈ B.safeSet,
      1 - γ_tilde ≤
        (datasetMeasure Pξ D).real
          {𝒟 | exitProbConst P f g ξ B.safeSet N x₀ (κ 𝒟) ≤ ε} := by
  have : IsProbabilityMeasure (datasetMeasure Pξ D) :=
    isProbabilityMeasure_datasetMeasure Pξ D
  let hτ := binomialQuantileNat_facet_sub_one_lt hγ hδi hD
  let Ex : EuclideanSpace ℝ (Fin n) → Set (Dataset D nXi) := fun x ↦
    {𝒟 | ∀ (i : Fin d) (j : Fin (p i)),
      B.empQuantile g δi γ i j x (hτ i) 𝒟 ≤
        (Pξ.map (fun w ↦ ⟪B.c i j, g x w⟫_ℝ)).quantile (δi i)}
  have hEx_meas : ∀ x, MeasurableSet (Ex x) := by
    intro x
    have hEq : Ex x = ⋂ i : Fin d, ⋂ j : Fin (p i),
        {𝒟 | B.empQuantile g δi γ i j x (hτ i) 𝒟 ≤
          (Pξ.map (fun w ↦ ⟪B.c i j, g x w⟫_ℝ)).quantile (δi i)} := by
      ext 𝒟
      simp only [Ex, Set.mem_iInter, Set.mem_ofPred_eq]
    rw [hEq]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
      measurableSet_le
        (measurable_empQuantile B g δi γ i j x
          (hg.comp (measurable_const.prodMk measurable_id)) (hτ i))
        measurable_const
  let E : Set (Dataset D nXi) :=
    datasetSupport Pξ D ∩ ⋂ x ∈ Sfin, Ex x
  have hE_prob : 1 - γ_tilde ≤ (datasetMeasure Pξ D).real E := by
    let Eraw : Set (Dataset D nXi) := ⋂ x ∈ Sfin, Ex x
    have hEraw_eq : Eraw = (⋃ x ∈ Sfin, (Ex x)ᶜ)ᶜ := by
      ext 𝒟
      simp [Eraw]
    have hunion_meas : MeasurableSet (⋃ x ∈ Sfin, (Ex x)ᶜ) :=
      Finset.measurableSet_biUnion Sfin fun x _ ↦ (hEx_meas x).compl
    have hunion_le :
        (datasetMeasure Pξ D).real (⋃ x ∈ Sfin, (Ex x)ᶜ) ≤
          ∑ x ∈ Sfin, (datasetMeasure Pξ D).real (Ex x)ᶜ :=
      measureReal_biUnion_finset_le Sfin (fun x ↦ (Ex x)ᶜ)
    have hterm_le : ∀ x ∈ Sfin, (datasetMeasure Pξ D).real (Ex x)ᶜ ≤ γ := by
      intro x _
      have hgx : Measurable (g x) := hg.comp (measurable_const.prodMk measurable_id)
      have hx := (dataDriven_quantile_confidence Pξ B g x hgx hγ δi hδi hD).2
      have hxc : (datasetMeasure Pξ D).real (Ex x)ᶜ =
          1 - (datasetMeasure Pξ D).real (Ex x) := by
        rw [measureReal_compl (hEx_meas x), probReal_univ]
      linarith
    have hEraw_prob : 1 - γ_tilde ≤ (datasetMeasure Pξ D).real Eraw := by
      rw [hEraw_eq, measureReal_compl hunion_meas, probReal_univ]
      have hsum : (∑ x ∈ Sfin, (datasetMeasure Pξ D).real (Ex x)ᶜ) ≤ γ_tilde := by
        refine (Finset.sum_le_sum hterm_le).trans ?_
        simpa only [Finset.sum_const, nsmul_eq_mul] using hcard
      linarith
    have hsub : Eraw \ (datasetSupport Pξ D)ᶜ ⊆ E := by
      rintro 𝒟 ⟨h1, h2⟩
      rw [notMem_compl_iff] at h2
      exact ⟨h2, h1⟩
    have hdiff : (datasetMeasure Pξ D) (Eraw \ (datasetSupport Pξ D)ᶜ) =
        (datasetMeasure Pξ D) Eraw := by
      rw [datasetSupport_def]
      exact measure_sdiff_null (by apply Measure.measure_compl_support)
    refine hEraw_prob.trans ?_
    rw [measureReal_def, ← hdiff, ← measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top (datasetMeasure Pξ D) _) (measure_mono hsub)
  refine exitProb_le_of_dataDriven_uniform ℱ hξ_meas hξ_indep hξ_law B hf hg U N
    hε hδ hγ hα hδ_le δi hδi hδ_sum hD κ hκ_meas hκ_U hcond E hE_prob ?_
  intro 𝒟 ⟨h𝒟_supp, h𝒟_inter⟩
  refine ⟨h𝒟_supp, fun x hx i j ↦ ?_⟩
  have hmem := (Set.mem_iInter₂.mp h𝒟_inter) x (hSfin hx)
  exact hmem i j

/-- **Independent per-step datasets repair of Proposition 4.2 (`prop:dd-guarantee-general`).**
When fresh independent datasets `𝒟_k ~ Pξ^D` are drawn at each step `k` independently of the
history `ℱ k` and of the step disturbance `ξ_k ~ Pξ`, with `δ ≤ 1 - (1 - ε) ^ (1 / N)` and
`γ ≤ γ_tilde / N`, the joint `N`-step exit probability satisfies
`P {∃ k ∈ {1, ..., N}, X_k ∉ B.safeSet} ≤ 1 - ((1 - δ) * (1 - γ)) ^ N ≤ ε + γ_tilde`. -/
theorem annealed_exitProb_le_of_indep_datasets [NeZero d] [∀ i, NeZero (p i)]
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ)
    {Pξ : Measure (EuclideanSpace ℝ (Fin nXi))} [IsProbabilityMeasure Pξ]
    {𝒟 : ℕ → Ω → Dataset D nXi}
    {ξ : ℕ → Ω → EuclideanSpace ℝ (Fin nXi)}
    (hstep_meas : ∀ k, Measurable[ℱ (k + 1)] (fun ω ↦ (𝒟 k ω, ξ k ω)))
    (hstep_indep : ∀ k,
      ProbabilityTheory.Indep
        (MeasurableSpace.comap (fun ω ↦ (𝒟 k ω, ξ k ω)) inferInstance) (ℱ k) P)
    (hstep_law : ∀ k,
      ProbabilityTheory.HasLaw (fun ω ↦ (𝒟 k ω, ξ k ω)) ((datasetMeasure Pξ D).prod Pξ) P)
    (B : PiecewiseAffineBarrier n d p)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nXi) → EuclideanSpace ℝ (Fin n)}
    (hf : Measurable (Function.uncurry f))
    (hg : Measurable (Function.uncurry g))
    (N : ℕ) {ε γ_tilde γ δ α : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hγ_tilde : γ_tilde ∈ Set.Ioo (0 : ℝ) 1)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hδ_le : δ ≤ 1 - (1 - ε) ^ ((N : ℝ)⁻¹))
    (hγ_le : γ ≤ γ_tilde / N)
    (δi : Fin d → ℝ) (hδi : ∀ i, δi i ∈ Set.Ioo (0 : ℝ) 1) (hδ_sum : ∑ i : Fin d, δi i ≤ δ)
    (hD : ∀ i : Fin d, Statistics.minSampleCount (γ / totalFacets p) (δi i) < (D : ℝ))
    (κ : Dataset D nXi → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (hκ_uncurry : Measurable (Function.uncurry (fun (𝒟₀ : Dataset D nXi) x ↦ κ 𝒟₀ x)))
    (hcond : ∀ 𝒟₀ ∈ datasetSupport Pξ D, ∀ x ∈ B.safeSet, ∀ i : Fin d, ∃ j : Fin (p i),
      -B.empQuantile g δi γ i j x (binomialQuantileNat_facet_sub_one_lt hγ hδi hD i) 𝒟₀ ≤
        ⟪B.c i j, f x (κ 𝒟₀ x)⟫_ℝ - B.bTilde α i j x)
    (x₀ : EuclideanSpace ℝ (Fin n)) (hx₀ : x₀ ∈ B.safeSet) :
    P.real {ω | ∃ k ∈ Finset.Icc 1 N,
      stepTrajectory (fun _ x pair ↦ f x (κ pair.1 x) + g x pair.2)
        x₀ (fun k ω ↦ (𝒟 k ω, ξ k ω)) k ω ∉ B.safeSet} ≤
      1 - ((1 - δ) * (1 - γ)) ^ N ∧
    1 - ((1 - δ) * (1 - γ)) ^ N ≤ ε + γ_tilde := by
  have hN : 0 < N := by
    by_contra hN0
    have hN_eq : N = 0 := Nat.eq_zero_of_not_pos hN0
    subst hN_eq
    simp only [Nat.cast_zero, inv_zero, Real.rpow_zero, sub_self] at hδ_le
    linarith [hδ.1]
  have : IsProbabilityMeasure (datasetMeasure Pξ D) :=
    isProbabilityMeasure_datasetMeasure Pξ D
  let F : ℕ → EuclideanSpace ℝ (Fin n) → (Dataset D nXi × EuclideanSpace ℝ (Fin nXi)) →
      EuclideanSpace ℝ (Fin n) :=
    fun _ x pair ↦ f x (κ pair.1 x) + g x pair.2
  have hF : ∀ k, Measurable (Function.uncurry (F k)) := by
    intro k
    have hκ_pair : Measurable (fun p : EuclideanSpace ℝ (Fin n) ×
        (Dataset D nXi × EuclideanSpace ℝ (Fin nXi)) ↦ κ p.2.1 p.1) :=
      hκ_uncurry.comp ((measurable_fst.comp measurable_snd).prodMk measurable_fst)
    have hf_pair : Measurable (fun p : EuclideanSpace ℝ (Fin n) ×
        (Dataset D nXi × EuclideanSpace ℝ (Fin nXi)) ↦ f p.1 (κ p.2.1 p.1)) :=
      hf.comp (measurable_fst.prodMk hκ_pair)
    have hg_pair : Measurable (fun p : EuclideanSpace ℝ (Fin n) ×
        (Dataset D nXi × EuclideanSpace ℝ (Fin nXi)) ↦ g p.1 p.2.2) :=
      hg.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
    exact hf_pair.add hg_pair
  have hbar_meas : Measurable B.barrier := measurable_barrier B
  have hp0 : 0 ≤ (1 - δ) * (1 - γ) :=
    mul_nonneg (by linarith [hδ.2]) (by linarith [hγ.2])
  have hstep : ∀ k < N, ∀ y, 0 ≤ B.barrier y →
      (1 - δ) * (1 - γ) ≤
        ((datasetMeasure Pξ D).prod Pξ).real
          {pair | α * B.barrier y ≤ B.barrier (F k y pair)} := by
    intro k _ y hy
    have hyS : y ∈ B.safeSet := (B.mem_safeSet_iff y).mpr hy
    have hgy : Measurable (g y) := hg.comp (measurable_const.prodMk measurable_id)
    let C : Set (Dataset D nXi × EuclideanSpace ℝ (Fin nXi)) :=
      {pair | α * B.barrier y ≤ B.barrier (f y (κ pair.1 y) + g y pair.2)}
    have hC_meas : MeasurableSet C := by
      have hκy : Measurable (fun 𝒟₀ : Dataset D nXi ↦ κ 𝒟₀ y) :=
        hκ_uncurry.comp (measurable_id.prodMk measurable_const)
      have hlhs : Measurable (fun _ : Dataset D nXi × EuclideanSpace ℝ (Fin nXi) ↦
          α * B.barrier y) := measurable_const
      have hrhs : Measurable (fun pair : Dataset D nXi × EuclideanSpace ℝ (Fin nXi) ↦
          B.barrier (f y (κ pair.1 y) + g y pair.2)) :=
        hbar_meas.comp ((hf.comp (measurable_const.prodMk (hκy.comp measurable_fst))).add
          (hgy.comp measurable_snd))
      exact measurableSet_le hlhs hrhs
    let Ey : Set (Dataset D nXi) :=
      {𝒟₀ | 𝒟₀ ∈ datasetSupport Pξ D ∧ ∀ (i : Fin d) (j : Fin (p i)),
        B.empQuantile g δi γ i j y (binomialQuantileNat_facet_sub_one_lt hγ hδi hD i) 𝒟₀ ≤
          (Pξ.map (fun w ↦ ⟪B.c i j, g y w⟫_ℝ)).quantile (δi i)}
    have hEy_meas : MeasurableSet Ey := by
      have hEq : Ey = datasetSupport Pξ D ∩ ⋂ i : Fin d, ⋂ j : Fin (p i),
          {𝒟₀ | B.empQuantile g δi γ i j y
              (binomialQuantileNat_facet_sub_one_lt hγ hδi hD i) 𝒟₀ ≤
            (Pξ.map (fun w ↦ ⟪B.c i j, g y w⟫_ℝ)).quantile (δi i)} := by
        ext 𝒟₀
        simp only [Ey, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      rw [hEq, datasetSupport_def]
      exact (Measure.isClosed_support (μ := datasetMeasure Pξ D)).measurableSet.inter
        (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ measurableSet_le
          (measurable_empQuantile B g δi γ i j y hgy _) measurable_const)
    have hEy_prob : 1 - γ ≤ (datasetMeasure Pξ D).real Ey :=
      dataDriven_quantile_confidence_support Pξ B g y hgy hγ δi hδi hD
    have hpt : ∀ 𝒟₀, Ey.indicator (fun _ ↦ ENNReal.ofReal (1 - δ)) 𝒟₀ ≤
        Pξ (Prod.mk 𝒟₀ ⁻¹' C) := by
      intro 𝒟₀
      by_cases h𝒟₀ : 𝒟₀ ∈ Ey
      · rw [Set.indicator_of_mem h𝒟₀]
        obtain ⟨h𝒟_supp, h𝒟_q⟩ := h𝒟₀
        have hquant : ∀ i : Fin d, ∃ j : Fin (p i),
            -(Pξ.map (fun w ↦ ⟪B.c i j, g y w⟫_ℝ)).quantile (δi i) ≤
              ⟪B.c i j, f y (κ 𝒟₀ y)⟫_ℝ - B.bTilde α i j y := by
          intro i
          obtain ⟨j, hj⟩ := hcond 𝒟₀ h𝒟_supp y hyS i
          exact ⟨j, by linarith [h𝒟_q i j]⟩
        have hs := step_prob_ge_of_quantile Pξ B f g α y (κ 𝒟₀ y) hgy δi hδi hδ_sum hquant
        rw [measureReal_def,
          ← ENNReal.ofReal_le_iff_le_toReal (measure_ne_top Pξ _)] at hs
        exact hs
      · rw [Set.indicator_of_notMem h𝒟₀]
        exact bot_le
    have hENN : ENNReal.ofReal (1 - δ) * (datasetMeasure Pξ D) Ey ≤
        ((datasetMeasure Pξ D).prod Pξ) C := by
      rw [Measure.prod_apply hC_meas]
      calc ENNReal.ofReal (1 - δ) * (datasetMeasure Pξ D) Ey
          = ∫⁻ 𝒟₀, Ey.indicator (fun _ ↦ ENNReal.ofReal (1 - δ)) 𝒟₀ ∂(datasetMeasure Pξ D) := by
            rw [lintegral_indicator hEy_meas]
            simp
        _ ≤ ∫⁻ 𝒟₀, Pξ (Prod.mk 𝒟₀ ⁻¹' C) ∂(datasetMeasure Pξ D) := lintegral_mono hpt
    have h1δ_nonneg : 0 ≤ 1 - δ := by linarith [hδ.2]
    have hprod_ge : (1 - δ) * (datasetMeasure Pξ D).real Ey ≤
        ((datasetMeasure Pξ D).prod Pξ).real C := by
      have htoReal := ENNReal.toReal_mono (measure_ne_top ((datasetMeasure Pξ D).prod Pξ) C) hENN
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal h1δ_nonneg] at htoReal
      exact htoReal
    calc (1 - δ) * (1 - γ)
        ≤ (1 - δ) * (datasetMeasure Pξ D).real Ey :=
          mul_le_mul_of_nonneg_left hEy_prob h1δ_nonneg
      _ ≤ ((datasetMeasure Pξ D).prod Pξ).real C := hprod_ge
  have hgen := exitProb_stepTrajectory_le ℱ hstep_meas hstep_indep hstep_law F hF hbar_meas N
    hp0 hα hstep x₀ ((B.mem_safeSet_iff x₀).mp hx₀)
  refine ⟨?_, ?_⟩
  · have hset :
        {ω | ∃ k ∈ Finset.Icc 1 N,
          stepTrajectory (fun _ x pair ↦ f x (κ pair.1 x) + g x pair.2)
            x₀ (fun k ω ↦ (𝒟 k ω, ξ k ω)) k ω ∉ B.safeSet} =
        {ω | ∃ k ∈ Finset.Icc 1 N, ¬ 0 ≤ B.barrier
          (stepTrajectory F x₀ (fun k ω ↦ (𝒟 k ω, ξ k ω)) k ω)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, B.mem_safeSet_iff]
      rfl
    rwa [hset]
  · have h1ε_nonneg : 0 ≤ 1 - ε := by linarith [hε.2]
    have hbase : (1 - ε) ^ ((N : ℝ)⁻¹) ≤ 1 - δ := by linarith
    have hrpow : ((1 - ε) ^ ((N : ℝ)⁻¹)) ^ (N : ℝ) ≤ (1 - δ) ^ (N : ℝ) :=
      Real.rpow_le_rpow (Real.rpow_nonneg h1ε_nonneg _) hbase (Nat.cast_nonneg N)
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    rw [← Real.rpow_mul h1ε_nonneg, inv_mul_cancel₀ hN_ne, Real.rpow_one,
      Real.rpow_natCast] at hrpow
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hNγ : (N : ℝ) * γ ≤ γ_tilde := (le_div_iff₀' hN_pos).mp hγ_le
    have hbern : 1 - γ_tilde ≤ (1 - γ) ^ N := by
      have h1 : 1 + (N : ℝ) * (-γ) ≤ (1 + (-γ)) ^ N :=
        one_add_mul_le_pow (by linarith [hγ.2] : (-2 : ℝ) ≤ -γ) N
      rw [← sub_eq_add_neg, mul_neg, ← sub_eq_add_neg] at h1
      linarith
    have h1γ_nonneg : 0 ≤ 1 - γ_tilde := by linarith [hγ_tilde.2]
    have hmul : (1 - ε) * (1 - γ_tilde) ≤ ((1 - δ) * (1 - γ)) ^ N := by
      rw [mul_pow]
      exact mul_le_mul hrpow hbern h1γ_nonneg (pow_nonneg (by linarith [hδ.2]) N)
    nlinarith [hε.1, hγ_tilde.1]

/-- **Improved data-driven guarantee for state-independent disturbances
(`prop:data-driven-ij-indep`).**
When `g(x, ξ) = ξ` is independent of the state `x`, the empirical quantile estimators
`Z_{(τ_i)}^{ij}` do not depend on `x`, so choosing sample size `D` at confidence level `γ_tilde`
(without `1 / N` horizon scaling) ensures `Pξ^D {P_N(x₀; κ_𝒟) ≤ ε} ≥ 1 - γ_tilde` for all
`x₀ ∈ B.safeSet`. -/
theorem exitProb_le_of_dataDriven_indep [NeZero d] [∀ i, NeZero (p i)]
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ)
    {Pξ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure Pξ]
    {ξ : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hξ_meas : ∀ k, Measurable[ℱ (k + 1)] (ξ k))
    (hξ_indep : ∀ k, ProbabilityTheory.Indep (MeasurableSpace.comap (ξ k) inferInstance) (ℱ k) P)
    (hξ_law : ∀ k, ProbabilityTheory.HasLaw (ξ k) Pξ P)
    (B : PiecewiseAffineBarrier n d p)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (hf : Measurable (Function.uncurry f))
    (U : Set (EuclideanSpace ℝ (Fin m)))
    (N : ℕ) {ε γ_tilde δ α : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hγ_tilde : γ_tilde ∈ Set.Ioo (0 : ℝ) 1)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hδ_le : δ ≤ 1 - (1 - ε) ^ ((N : ℝ)⁻¹))
    (δi : Fin d → ℝ) (hδi : ∀ i, δi i ∈ Set.Ioo (0 : ℝ) 1) (hδ_sum : ∑ i : Fin d, δi i ≤ δ)
    (hD : ∀ i : Fin d,
      Statistics.minSampleCount (γ_tilde / totalFacets p) (δi i) < (D : ℝ))
    (κ : Dataset D n → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (hκ_meas : ∀ 𝒟 ∈ datasetSupport Pξ D, Measurable (κ 𝒟))
    (hκ_U : ∀ 𝒟 ∈ datasetSupport Pξ D, ∀ x ∈ B.safeSet, κ 𝒟 x ∈ U)
    (hcond : ∀ 𝒟 ∈ datasetSupport Pξ D, ∀ x ∈ B.safeSet, ∀ i : Fin d, ∃ j : Fin (p i),
      -B.empQuantile (fun _ w ↦ w) δi γ_tilde i j x
          (binomialQuantileNat_facet_sub_one_lt hγ_tilde hδi hD i) 𝒟 ≤
        ⟪B.c i j, f x (κ 𝒟 x)⟫_ℝ - B.bTilde α i j x) :
    ∀ x₀ ∈ B.safeSet,
      1 - γ_tilde ≤
        (datasetMeasure Pξ D).real
          {𝒟 | exitProbConst P f (fun _ w ↦ w) ξ B.safeSet N x₀ (κ 𝒟) ≤ ε} := by
  let gIndep : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun _ w ↦ w
  have hgIndep : Measurable (Function.uncurry gIndep) := continuous_snd.measurable
  let hτ := binomialQuantileNat_facet_sub_one_lt hγ_tilde hδi hD
  let E0 : Set (Dataset D n) :=
    {𝒟 | 𝒟 ∈ datasetSupport Pξ D ∧ ∀ (i : Fin d) (j : Fin (p i)),
      B.empQuantile gIndep δi γ_tilde i j 0 (hτ i) 𝒟 ≤
        (Pξ.map (fun w ↦ ⟪B.c i j, gIndep 0 w⟫_ℝ)).quantile (δi i)}
  have hE0_prob : 1 - γ_tilde ≤ (datasetMeasure Pξ D).real E0 :=
    dataDriven_quantile_confidence_support Pξ B gIndep 0 measurable_id hγ_tilde δi hδi hD
  refine exitProb_le_of_dataDriven_uniform ℱ hξ_meas hξ_indep hξ_law B hf hgIndep U N
    hε hδ hγ_tilde hα hδ_le δi hδi hδ_sum hD κ hκ_meas hκ_U hcond E0 hE0_prob ?_
  intro 𝒟 ⟨h𝒟_supp, h𝒟_q⟩
  refine ⟨h𝒟_supp, fun x _ i j ↦ ?_⟩
  exact h𝒟_q i j

end DataDrivenExitBounds

section DataDrivenNonVacuity

/-- **Non-vacuity check for `exitProb_le_of_dataDriven_indep` on a 1D non-Dirac system.**
Constructs a 1D half-line barrier `h(x) = x₀ + 1`, non-Dirac symmetric two-point disturbance
distribution `Pξ = (1/2) δ_{1/4} + (1/2) δ_{-1/4}`, `N = 2`, `ε = 1/2`, `γ_tilde = 1/2`,
`δ = 1/4`, `D = 3 > D_min(1/2, 1/4)`, and a measurable data-driven controller `κ` satisfying
every hypothesis of `exitProb_le_of_dataDriven_indep`. -/
theorem nonvacuity_dataDriven_1D :
    ∃ (p : Fin 1 → ℕ) (_ : ∀ i, NeZero (p i)),
      p = ![1] ∧
      ∃ (B : PiecewiseAffineBarrier 1 1 p)
        (Pξ : Measure (EuclideanSpace ℝ (Fin 1)))
        (_ : IsProbabilityMeasure Pξ)
        (f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
        (κ : Dataset 3 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)),
        (0 : EuclideanSpace ℝ (Fin 1)) ∈ B.safeSet ∧
        1 - (1 / 2 : ℝ) ≤
          (datasetMeasure Pξ 3).real
            {𝒟 | exitProbConst (Measure.infinitePi (fun _ : ℕ ↦ Pξ))
              f (fun _ w ↦ w) (fun k (ω : ℕ → _) ↦ ω k)
              B.safeSet 2 0 (κ 𝒟) ≤ 1 / 2} := by
  let p : Fin 1 → ℕ := fun _ ↦ 1
  have hp : ∀ i : Fin 1, NeZero (p i) := fun _ ↦ ⟨by decide⟩
  let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  let B : PiecewiseAffineBarrier 1 1 p :=
    { c := fun _ _ ↦ e0
      b := fun _ _ ↦ -1 }
  let v0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 / 4 : ℝ)
  let Pξ : Measure (EuclideanSpace ℝ (Fin 1)) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac v0 + (1 / 2 : ℝ≥0∞) • Measure.dirac (-v0)
  have hPξ : IsProbabilityMeasure Pξ := by
    refine ⟨?_⟩
    rw [← ENNReal.toReal_eq_one_iff]
    simp only [Pξ, add_apply, smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem,
      Pi.one_apply, smul_eq_mul, mul_one]
    rw [ENNReal.toReal_add (by simp) (by simp)]
    norm_num
  let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun _ u ↦ u
  let Ω := ℕ → EuclideanSpace ℝ (Fin 1)
  let P : Measure Ω := Measure.infinitePi (fun _ : ℕ ↦ Pξ)
  let ξ : ℕ → Ω → EuclideanSpace ℝ (Fin 1) := fun k ω ↦ ω k
  have hξ_sm : ∀ k, StronglyMeasurable (ξ k) := fun k ↦
    (measurable_pi_apply k).stronglyMeasurable
  let ℱnat : Filtration ℕ inferInstance := Filtration.natural ξ hξ_sm
  let ℱ : Filtration ℕ inferInstance :=
    { seq := fun k ↦ match k with
        | 0 => ⊥
        | k + 1 => ℱnat k
      mono' := fun i j hij ↦ by
        cases i with
        | zero => exact bot_le
        | succ i' =>
          cases j with
          | zero => exact absurd hij (Nat.not_succ_le_zero i')
          | succ j' => exact ℱnat.mono (Nat.le_of_succ_le_succ hij)
      le' := fun k ↦ by
        cases k with
        | zero => exact bot_le
        | succ k' => exact ℱnat.le k' }
  have hξ_meas : ∀ k, Measurable[ℱ (k + 1)] (ξ k) := fun k ↦
    (Filtration.stronglyAdapted_natural hξ_sm k).measurable
  have hindep : ProbabilityTheory.iIndepFun ξ P :=
    iIndepFun_infinitePi (X := fun (_ : ℕ) (w : EuclideanSpace ℝ (Fin 1)) ↦ w)
      (fun _ ↦ measurable_id)
  have hξ_indep :
      ∀ k, ProbabilityTheory.Indep (MeasurableSpace.comap (ξ k) inferInstance) (ℱ k) P := by
    intro k
    cases k with
    | zero => exact indep_bot_right _
    | succ k' =>
      exact ProbabilityTheory.iIndepFun.indep_comap_natural_of_lt hξ_sm hindep
        (Nat.lt_succ_self k')
  have hξ_law : ∀ k, ProbabilityTheory.HasLaw (ξ k) Pξ P := fun k ↦
    ⟨(measurable_pi_apply k).aemeasurable, Measure.infinitePi_map_eval (fun _ : ℕ ↦ Pξ) k⟩
  have hf : Measurable (Function.uncurry f) := continuous_snd.measurable
  have hε : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hγ_tilde : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hδ : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hα : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hδ_le : (1 / 4 : ℝ) ≤ 1 - (1 - (1 / 2 : ℝ)) ^ (((2 : ℕ) : ℝ)⁻¹) := by
    have hpow : ((1 / 2 : ℝ) ^ ((2 : ℝ)⁻¹)) < 3 / 4 := by
      have hlt : (1 / 2 : ℝ) ^ ((2 : ℝ)⁻¹) < ((3 / 4 : ℝ) ^ (2 : ℕ)) ^ ((2 : ℝ)⁻¹) :=
        Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
      have hsq : ((3 / 4 : ℝ) ^ (2 : ℕ)) ^ ((2 : ℝ)⁻¹) = 3 / 4 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      linarith
    linarith
  let δi : Fin 1 → ℝ := uniformRiskAlloc 1 (1 / 4)
  have hδi : ∀ i : Fin 1, δi i ∈ Set.Ioo (0 : ℝ) 1 := by
    intro i
    simp only [δi, uniformRiskAlloc_def]
    norm_num
  have hδ_sum : ∑ i : Fin 1, δi i ≤ 1 / 4 := by
    simp only [δi, uniformRiskAlloc_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  have htf : totalFacets p = 1 := by
    simp [totalFacets_def, p]
  have hD : ∀ i : Fin 1,
      Statistics.minSampleCount ((1 / 2 : ℝ) / totalFacets p) (δi i) < ((3 : ℕ) : ℝ) := by
    intro i
    rw [htf]
    simp only [Nat.cast_one, div_one, δi, uniformRiskAlloc_def]
    exact (Statistics.minSampleCount_lt_iff (by norm_num) ⟨by norm_num, by norm_num⟩ 3).mpr
      (by norm_num)
  let hτ := binomialQuantileNat_facet_sub_one_lt hγ_tilde hδi hD
  let κ : Dataset 3 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun 𝒟 x ↦ (-B.empQuantile (fun _ w ↦ w) δi (1 / 2) 0 ⟨0, by decide⟩ x (hτ 0) 𝒟) • e0
  have hκ_meas : ∀ 𝒟 ∈ datasetSupport Pξ 3, Measurable (κ 𝒟) := by
    intro 𝒟 _
    have hsamp : Measurable (fun x : EuclideanSpace ℝ (Fin 1) ↦
        fun t : Fin 3 ↦ ⟪B.c 0 ⟨0, by decide⟩, 𝒟 t⟫_ℝ) :=
      measurable_pi_iff.mpr fun _ ↦ measurable_const
    have hq : Measurable (fun x : EuclideanSpace ℝ (Fin 1) ↦
        B.empQuantile (fun _ w ↦ w) δi (1 / 2) 0 ⟨0, by decide⟩ x (hτ 0) 𝒟) :=
      (TauCeti.measurable_orderStatistic _).comp hsamp
    exact hq.neg.smul_const e0
  have hκ_U : ∀ 𝒟 ∈ datasetSupport Pξ 3,
      ∀ x ∈ B.safeSet, κ 𝒟 x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) :=
    fun _ _ _ _ ↦ Set.mem_univ _
  have hcond : ∀ 𝒟 ∈ datasetSupport Pξ 3, ∀ x ∈ B.safeSet, ∀ i : Fin 1, ∃ j : Fin (p i),
      -B.empQuantile (fun _ w ↦ w) δi (1 / 2) i j x (hτ i) 𝒟 ≤
        ⟪B.c i j, f x (κ 𝒟 x)⟫_ℝ - B.bTilde 0 i j x := by
    intro 𝒟 _ x _ i
    have hi0 : i = 0 := Subsingleton.elim i 0
    subst hi0
    refine ⟨⟨0, by decide⟩, ?_⟩
    have hinner : ⟪B.c 0 ⟨0, by decide⟩, f x (κ 𝒟 x)⟫_ℝ =
        -B.empQuantile (fun _ w ↦ w) δi (1 / 2) 0 ⟨0, by decide⟩ x (hτ 0) 𝒟 := by
      rw [show B.c 0 ⟨0, by decide⟩ = e0 from rfl, show f x (κ 𝒟 x) = κ 𝒟 x from rfl]
      dsimp [κ, e0]
      rw [real_inner_smul_right, EuclideanSpace.inner_single_left]
      simp
    have hb : B.bTilde 0 0 ⟨0, by decide⟩ x = -1 := by
      rw [B.bTilde_def, show B.b 0 ⟨0, by decide⟩ = -1 from rfl, zero_mul, add_zero]
    rw [hinner, hb]
    linarith
  have hmain := exitProb_le_of_dataDriven_indep ℱ hξ_meas hξ_indep hξ_law B hf
    (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) 2
    hε hγ_tilde hδ hα hδ_le δi hδi hδ_sum hD κ hκ_meas hκ_U hcond
  have h0_safe : (0 : EuclideanSpace ℝ (Fin 1)) ∈ B.safeSet := by
    rw [B.mem_safeSet_iff, B.barrier_def, Finset.le_inf'_iff]
    intro i _
    rw [B.polyBarrier_def, Finset.le_sup'_iff]
    refine ⟨⟨0, by decide⟩, Finset.mem_univ _, ?_⟩
    simp [B, PiecewiseAffineBarrier.facetVal_def]
  exact ⟨p, hp, by ext i; fin_cases i; rfl, B, Pξ, hPξ, f, κ, h0_safe, hmain 0 h0_safe⟩

end DataDrivenNonVacuity

end Papers.arxiv_2512_04194

end
