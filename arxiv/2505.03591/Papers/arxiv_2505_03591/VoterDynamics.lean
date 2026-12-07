module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Borgers, Natasa Dragovic, Arkadz
   Kirshtein, "Candidate Voter Dynamics", arXiv:2505.03591 (v2),
   https://arxiv.org/abs/2505.03591v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Papers.arxiv_2505_03591.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Piecewise

/-!
# Candidate Voter Dynamics: Particle and Continuous Voter Models

Formalization of Section 2 (`sec:particle_model`) of Borgers, Dragovic, and Kirshtein
(`arXiv:2505.03591v2`), proving properties of the empirical Dirac opinion distribution,
uniform Riemann-sum weak approximation, discrete Hegselmann–Krause momentum conservation,
Gaussian mollification weak convergence, uniqueness and `C^1` regularity of the cubic Hermite
initial opinion density, and skew-symmetric cancellation in the continuous velocity field.

## Main results

* `isProbabilityMeasure_diracOpinionMeasure`, `diracOpinionProbMeasure`: normalization of
  weighted empirical Dirac opinion measures (`eq:weighted_sum_of_diracs`).
* `gridCell_pairwiseDisjoint`, `iUnion_gridCell`, `riemannGridMass_eq_real`,
  `riemannGrid_tendsto_weak`: partition geometry and weak convergence of uniform Riemann-sum
  Dirac discretizations (`weights`, `dirac_sum`).
* `sum_mul_hkParticleRhs_eq_zero`, `hkParticle_weighted_mean_conserved`: conservation of the
  weighted mean opinion along particle Hegselmann–Krause trajectories (`time_evolution`).
* `integral_gaussianKernel_eq_one`, `integral_smoothOpinionDensity_eq_one`,
  `smoothOpinion_tendsto_dirac_weak`: unit normalization and weak convergence of the
  Gaussian-mollified empirical density as `\sigma \to 0^+` (`smooth`).
* `hermiteCubicPoly_values`, `hermiteCubicPoly_unique`, `initialOpinionDensity_nonneg`,
  `initialOpinionDensity_contDiff`, `integral_initialOpinionDensity_eq_one`: characterization and
  `C^1` probability-density properties of the cubic Hermite initial density
  (`eq:initial_density`).
* `continuousVelocity_integral_weighted_eq_zero`: total momentum cancellation
  `\int_{\mathbb{R}} f(x) c(x)\,dx = 0` for continuous compactly supported densities
  (`eq:velocity`).

## Source correspondence

* `Candidate_voter_arxiv_version.tex` (`arXiv:2505.03591v2`):
  Section 2 (`\label{sec:particle_model}`, lines 188–321).
-/

public section

namespace Papers.arxiv_2505_03591

open scoped BigOperators BoundedContinuousFunction ENNReal NNReal Topology
open Filter MeasureTheory Set

/-! ### Bounded-confidence interaction kernel properties -/

/-- For positive confidence radius `\nu > 0`, the interaction kernel `\eta_\nu` is antitone
(decreasing) on `[0, \infty)`.
Source correspondence: `eq:def_eta` (`Candidate_voter_arxiv_version.tex:228-237`). -/
theorem interactionKernel_antitone {ν : ℝ} (hν : 0 < ν) :
    AntitoneOn (interactionKernel ν) (Ici 0) := by
  intro x _ y _ hxy
  rw [interactionKernel_def, interactionKernel_def]
  exact max_le_max_right 0 (sub_le_sub_left (div_le_div_of_nonneg_right hxy hν.le) 1)

/-- For positive confidence radius `\nu > 0`, the interaction kernel `\eta_\nu(z)` vanishes as
`z \to \infty`.
Source correspondence: `eq:def_eta` (`Candidate_voter_arxiv_version.tex:231-237`). -/
theorem tendsto_interactionKernel_atTop {ν : ℝ} (hν : 0 < ν) :
    Tendsto (interactionKernel ν) atTop (𝓝 0) :=
  tendsto_const_nhds.congr' <|
    (eventually_ge_atTop ν).mono fun _ hz ↦ (interactionKernel_eq_zero_of_le hν hz).symm

/-! ### Empirical Dirac opinion measures -/

/-- When weights are nonnegative and sum to `1`, the weighted empirical Dirac opinion measure
`diracOpinionMeasure w X` is a Borel probability measure on `\mathbb{R}`.
Source correspondence: `eq:weighted_sum_of_diracs` (`Candidate_voter_arxiv_version.tex:193-200`). -/
theorem isProbabilityMeasure_diracOpinionMeasure {n : ℕ} {w : Fin n → ℝ} (X : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) :
    IsProbabilityMeasure (diracOpinionMeasure w X) := by
  refine isProbabilityMeasure_iff.mpr ?_
  rw [diracOpinionMeasure_def]
  suffices h : ∀ s : Finset (Fin n),
      (∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac (X i)) univ =
        ∑ i ∈ s, ENNReal.ofReal (w i) by
    rw [h Finset.univ, ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hw i), hsum, ENNReal.ofReal_one]
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      smul_eq_mul, mul_one, ih]

/-- The weighted empirical Dirac opinion measure bundled as a `ProbabilityMeasure ℝ`.
Source correspondence: `eq:weighted_sum_of_diracs` (`Candidate_voter_arxiv_version.tex:193-200`). -/
noncomputable def diracOpinionProbMeasure {n : ℕ} {w : Fin n → ℝ} (X : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) : ProbabilityMeasure ℝ :=
  ⟨diracOpinionMeasure w X, isProbabilityMeasure_diracOpinionMeasure X hw hsum⟩

/-- Integration of a bounded continuous function against `diracOpinionMeasure w X` reduces to
the weighted finite sum `\sum_i w_i g(X_i)` when weights are nonnegative. -/
theorem integral_diracOpinionMeasure {n : ℕ} {w : Fin n → ℝ} (X : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (g : ℝ →ᵇ ℝ) :
    ∫ x, g x ∂diracOpinionMeasure w X = ∑ i : Fin n, w i * g (X i) := by
  rw [diracOpinionMeasure_def]
  suffices h : ∀ s : Finset (Fin n),
      IsFiniteMeasure (∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac (X i)) ∧
      ∫ x, g x ∂(∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac (X i)) =
        ∑ i ∈ s, w i * g (X i) from
    (h Finset.univ).2
  intro s
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨⟨by simp⟩, by simp⟩
  | @insert a s ha ih =>
    rcases ih with ⟨hfin, hint⟩
    have ha_fin : IsFiniteMeasure (ENNReal.ofReal (w a) • Measure.dirac (X a)) := by
      refine ⟨?_⟩
      simp
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    refine ⟨inferInstance, ?_⟩
    rw [integral_add_measure (g.integrable _) (g.integrable _), hint, integral_smul_measure,
      integral_dirac, ENNReal.toReal_ofReal (hw a), smul_eq_mul]

/-! ### Uniform Riemann-sum grid discretization -/

private theorem gridIndex_eq (n : ℕ) (k : Fin (2 * n - 1)) :
    gridIndex n k = (k : ℤ) - ((n : ℤ) - 1) := rfl

private theorem gridCell_eq (i : ℤ) (dx : ℝ) :
    gridCell i dx = Ico (((i : ℝ) - 1 / 2) * dx) (((i : ℝ) + 1 / 2) * dx) := rfl

private theorem riemannGridMass_eq (μ : ProbabilityMeasure ℝ) (n : ℕ) (dx : ℝ) :
    riemannGridMass μ n dx =
      ∑ k : Fin (2 * n - 1), (μ : Measure ℝ).real (gridCell (gridIndex n k) dx) := rfl

private theorem riemannGridWeights_eq (μ : ProbabilityMeasure ℝ) (n : ℕ) (dx : ℝ)
    (k : Fin (2 * n - 1)) :
    riemannGridWeights μ n dx k =
      (μ : Measure ℝ).real (gridCell (gridIndex n k) dx) / riemannGridMass μ n dx := rfl

private theorem riemannGridMeasure_eq (μ : ProbabilityMeasure ℝ) (n : ℕ) (dx : ℝ) :
    riemannGridMeasure μ n dx =
      diracOpinionMeasure (riemannGridWeights μ n dx) (riemannGridPositions n dx) := rfl

private theorem gridCell_disjoint_of_ne {i j : ℤ} {dx : ℝ} (hdx : 0 < dx) (hij : i ≠ j) :
    Disjoint (gridCell i dx) (gridCell j dx) := by
  wlog hlt : i < j generalizing i j
  · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
  rw [Set.disjoint_left]
  intro x hxi hxj
  have h1 : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
  have h2 : ((i : ℝ) + 1 / 2) * dx ≤ ((j : ℝ) - 1 / 2) * dx := by nlinarith
  linarith [hxi.2, hxj.1]

/-- For `1 ≤ n` and positive grid spacing `dx`, the half-open grid cells
`gridCell (gridIndex n k) dx` are pairwise disjoint across `k : Fin (2 * n - 1)`.
Source correspondence: `weights` (`Candidate_voter_arxiv_version.tex:205-211`). -/
theorem gridCell_pairwiseDisjoint {n : ℕ} {dx : ℝ} (_hn : 1 ≤ n) (hdx : 0 < dx) :
    Pairwise (Function.onFun Disjoint fun k : Fin (2 * n - 1) ↦ gridCell (gridIndex n k) dx) := by
  intro k₁ k₂ hne
  refine gridCell_disjoint_of_ne hdx ?_
  intro heq
  apply hne
  ext
  have hk : (k₁ : ℤ) = (k₂ : ℤ) := by
    have : (k₁ : ℤ) - ((n : ℤ) - 1) = (k₂ : ℤ) - ((n : ℤ) - 1) := heq
    omega
  exact_mod_cast hk

/-- For `n ≥ 1` and `dx > 0`, the union of the `2n - 1` symmetric grid cells equals the
half-open interval `[((-n + 1) - 1/2) dx, ((n - 1) + 1/2) dx)`.
Source correspondence: `weights`, `dirac_sum` (`Candidate_voter_arxiv_version.tex:205-216`). -/
theorem iUnion_gridCell {n : ℕ} {dx : ℝ} (hn : 1 ≤ n) (hdx : 0 < dx) :
    (⋃ k : Fin (2 * n - 1), gridCell (gridIndex n k) dx) =
      Ico (((-(n : ℝ) + 1) - 1 / 2) * dx) ((((n : ℝ) - 1) + 1 / 2) * dx) := by
  ext x
  simp only [mem_iUnion, gridCell_eq, mem_Ico]
  constructor
  · rintro ⟨k, hlo, hhi⟩
    have hk_lt : (k : ℕ) < 2 * n - 1 := k.isLt
    have hk_le : (k : ℝ) ≤ 2 * (n : ℝ) - 2 := by
      have : (k : ℕ) + 2 ≤ 2 * n := by omega
      have : ((k : ℕ) : ℝ) + 2 ≤ 2 * (n : ℝ) := by exact_mod_cast this
      linarith
    have hidx_cast : (gridIndex n k : ℝ) = (k : ℝ) - ((n : ℝ) - 1) := by
      simp [gridIndex_eq]
    have hlo' : (-(n : ℝ) + 1) - 1 / 2 ≤ (gridIndex n k : ℝ) - 1 / 2 := by linarith
    have hhi' : (gridIndex n k : ℝ) + 1 / 2 ≤ ((n : ℝ) - 1) + 1 / 2 := by linarith
    exact ⟨le_trans (mul_le_mul_of_nonneg_right hlo' hdx.le) hlo,
      lt_of_lt_of_le hhi (mul_le_mul_of_nonneg_right hhi' hdx.le)⟩
  · rintro ⟨hlo, hhi⟩
    set m : ℤ := ⌊x / dx + 1 / 2⌋
    have hm_le : (m : ℝ) ≤ x / dx + 1 / 2 := Int.floor_le _
    have hm_gt : x / dx + 1 / 2 < (m : ℝ) + 1 := Int.lt_floor_add_one _
    have hlo_div : (-(n : ℝ) + 1) - 1 / 2 ≤ x / dx := (le_div_iff₀ hdx).mpr hlo
    have hhi_div : x / dx < ((n : ℝ) - 1) + 1 / 2 := (div_lt_iff₀ hdx).mpr hhi
    have hm_lower : -(n : ℤ) + 1 ≤ m := by
      refine Int.le_floor.mpr ?_
      push_cast
      linarith
    have hm_upper : m ≤ (n : ℤ) - 1 := by
      have hm_lt_n : m < (n : ℤ) := by
        refine Int.floor_lt.mpr ?_
        push_cast
        linarith
      omega
    have hk_nonneg : 0 ≤ m + ((n : ℤ) - 1) := by omega
    have hk_lt : (m + ((n : ℤ) - 1)).toNat < 2 * n - 1 := by omega
    refine ⟨⟨(m + ((n : ℤ) - 1)).toNat, hk_lt⟩, ?_, ?_⟩
    · have hidx : (gridIndex n ⟨(m + ((n : ℤ) - 1)).toNat, hk_lt⟩ : ℝ) = (m : ℝ) := by
        have hidx_z : gridIndex n ⟨(m + ((n : ℤ) - 1)).toNat, hk_lt⟩ = m := by
          rw [gridIndex_eq]
          dsimp only
          omega
        exact_mod_cast hidx_z
      rw [hidx]
      have : (m : ℝ) - 1 / 2 ≤ x / dx := by linarith
      exact (le_div_iff₀ hdx).mp this
    · have hidx : (gridIndex n ⟨(m + ((n : ℤ) - 1)).toNat, hk_lt⟩ : ℝ) = (m : ℝ) := by
        have hidx_z : gridIndex n ⟨(m + ((n : ℤ) - 1)).toNat, hk_lt⟩ = m := by
          rw [gridIndex_eq]
          dsimp only
          omega
        exact_mod_cast hidx_z
      rw [hidx]
      have : x / dx < (m : ℝ) + 1 / 2 := by linarith
      exact (div_lt_iff₀ hdx).mp this

/-- The total unnormalized grid mass equals the `μ`-measure of the covered interval
`[((-n + 1) - 1/2) dx, ((n - 1) + 1/2) dx)`.
Source correspondence: `weights` (`Candidate_voter_arxiv_version.tex:208-211`). -/
theorem riemannGridMass_eq_real (μ : ProbabilityMeasure ℝ) {n : ℕ} {dx : ℝ}
    (hn : 1 ≤ n) (hdx : 0 < dx) :
    riemannGridMass μ n dx =
      (μ : Measure ℝ).real
        (Ico (((-(n : ℝ) + 1) - 1 / 2) * dx) ((((n : ℝ) - 1) + 1 / 2) * dx)) := by
  have huniv :
      (⋃ k ∈ (Finset.univ : Finset (Fin (2 * n - 1))), gridCell (gridIndex n k) dx) =
        Ico (((-(n : ℝ) + 1) - 1 / 2) * dx) ((((n : ℝ) - 1) + 1 / 2) * dx) := by
    simp only [Finset.mem_univ, iUnion_true]
    exact iUnion_gridCell hn hdx
  have hmeas :
      (μ : Measure ℝ) (Ico (((-(n : ℝ) + 1) - 1 / 2) * dx) ((((n : ℝ) - 1) + 1 / 2) * dx)) =
        ∑ k : Fin (2 * n - 1), (μ : Measure ℝ) (gridCell (gridIndex n k) dx) := by
    rw [← huniv]
    exact measure_biUnion_finset
      (fun k₁ _ k₂ _ hne ↦ gridCell_pairwiseDisjoint hn hdx hne)
      (fun _ _ ↦ measurableSet_Ico)
  simp only [riemannGridMass_eq, Measure.real]
  rw [hmeas, ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]

/-- When `0 < riemannGridMass μ n dx`, the normalized Riemann-sum Dirac discretization
`riemannGridMeasure μ n dx` is a Borel probability measure on `\mathbb{R}`.
Source correspondence: `weights`, `dirac_sum` (`Candidate_voter_arxiv_version.tex:208-216`). -/
theorem isProbabilityMeasure_riemannGridMeasure (μ : ProbabilityMeasure ℝ) {n : ℕ} {dx : ℝ}
    (hmass : 0 < riemannGridMass μ n dx) :
    IsProbabilityMeasure (riemannGridMeasure μ n dx) := by
  refine isProbabilityMeasure_iff.mpr ?_
  rw [riemannGridMeasure_eq]
  refine (isProbabilityMeasure_iff.mp (isProbabilityMeasure_diracOpinionMeasure _ ?_ ?_))
  · intro k
    exact div_nonneg measureReal_nonneg hmass.le
  · simp only [riemannGridWeights_eq, ← Finset.sum_div]
    exact div_self hmass.ne'

/-- Bundled `ProbabilityMeasure ℝ` sequence corresponding to `riemannGridMeasure μ (n k) (dx k)`
whenever the grid mass is positive (and `μ` at any transient zero-mass indices). -/
noncomputable def riemannGridProbMeasure (μ : ProbabilityMeasure ℝ) (n : ℕ → ℕ) (dx : ℕ → ℝ)
    (k : ℕ) : ProbabilityMeasure ℝ :=
  if h : 0 < riemannGridMass μ (n k) (dx k) then
    ⟨riemannGridMeasure μ (n k) (dx k), isProbabilityMeasure_riemannGridMeasure μ h⟩
  else
    μ

private theorem coe_riemannGridProbMeasure_of_pos (μ : ProbabilityMeasure ℝ)
    (n : ℕ → ℕ) (dx : ℕ → ℝ) {k : ℕ} (h : 0 < riemannGridMass μ (n k) (dx k)) :
    (riemannGridProbMeasure μ n dx k : Measure ℝ) = riemannGridMeasure μ (n k) (dx k) := by
  simp [riemannGridProbMeasure, h]

private theorem probReal_mono_le (μ : ProbabilityMeasure ℝ) {s t : Set ℝ} (hst : s ⊆ t) :
    (μ : Measure ℝ).real s ≤ (μ : Measure ℝ).real t :=
  measureReal_mono hst (measure_ne_top _ _)

private theorem probReal_compl_eq (μ : ProbabilityMeasure ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    (μ : Measure ℝ).real sᶜ = 1 - (μ : Measure ℝ).real s := by
  simp only [Measure.real]
  rw [measure_compl hs (measure_ne_top _ _), measure_univ,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]

private theorem tendsto_real_Icc_symm (μ : ProbabilityMeasure ℝ) :
    Tendsto (fun m : ℕ ↦ (μ : Measure ℝ).real (Icc (-(m : ℝ)) (m : ℝ))) atTop (𝓝 1) := by
  have hunion : (⋃ m : ℕ, Icc (-(m : ℝ)) (m : ℝ)) = univ := by
    ext x
    simp only [mem_iUnion, mem_Icc, mem_univ, iff_true]
    refine ⟨⌈|x|⌉₊, ?_, ?_⟩
    · have h1 : |x| ≤ (⌈|x|⌉₊ : ℝ) := Nat.le_ceil |x|
      have h2 : -(⌈|x|⌉₊ : ℝ) ≤ -|x| := neg_le_neg h1
      linarith [neg_abs_le x]
    · exact le_trans (le_abs_self x) (Nat.le_ceil |x|)
  have hmono : Monotone (fun m : ℕ ↦ Icc (-(m : ℝ)) (m : ℝ)) := by
    intro a b hab
    apply Icc_subset_Icc
    · exact neg_le_neg (Nat.cast_le.mpr hab)
    · exact Nat.cast_le.mpr hab
  have ht : Tendsto (fun m : ℕ ↦ (μ : Measure ℝ) (Icc (-(m : ℝ)) (m : ℝ))) atTop (𝓝 1) := by
    have := tendsto_measure_iUnion_atTop (μ := (μ : Measure ℝ)) hmono
    rwa [hunion, measure_univ] at this
  have hreal : Tendsto (fun m : ℕ ↦ ((μ : Measure ℝ) (Icc (-(m : ℝ)) (m : ℝ))).toReal)
      atTop (𝓝 (1 : ℝ≥0∞).toReal) :=
    (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp ht
  simpa [Measure.real] using hreal

private theorem eventually_Icc_subset_gridInterval {n : ℕ → ℕ} {dx : ℕ → ℝ}
    (hdx_lim : Tendsto dx atTop (𝓝 0))
    (hwidth_lim : Tendsto (fun k ↦ (n k : ℝ) * dx k) atTop atTop) (R : ℝ) :
    ∀ᶠ k in atTop,
      Icc (-R) R ⊆
        Ico (((-(n k : ℝ) + 1) - 1 / 2) * dx k) ((((n k : ℝ) - 1) + 1 / 2) * dx k) := by
  have h1 : ∀ᶠ k in atTop, R + 1 ≤ (n k : ℝ) * dx k :=
    hwidth_lim.eventually (eventually_ge_atTop (R + 1))
  have h2 : ∀ᶠ k in atTop, |dx k| ≤ 1 :=
    ((tendsto_zero_iff_abs_tendsto_zero _).mp hdx_lim).eventually (eventually_le_nhds zero_lt_one)
  filter_upwards [h1, h2] with k hk1 hk2
  have hdx_abs := abs_le.mp hk2
  intro x hx
  simp only [mem_Icc] at hx
  simp only [mem_Ico]
  constructor
  · nlinarith [hx.1]
  · nlinarith [hx.2]

/-- As `n → ∞` and `dx → 0` with `n * dx → ∞`, the total grid mass `riemannGridMass μ (n k) (dx k)`
converges to `1` (and hence is eventually strictly positive).
Source correspondence: `weights`, `dirac_sum` (`Candidate_voter_arxiv_version.tex:208-218`). -/
theorem tendsto_riemannGridMass (μ : ProbabilityMeasure ℝ) {n : ℕ → ℕ} {dx : ℕ → ℝ}
    (hn : ∀ k, 1 ≤ n k) (hdx : ∀ k, 0 < dx k)
    (hdx_lim : Tendsto dx atTop (𝓝 0))
    (hwidth_lim : Tendsto (fun k ↦ (n k : ℝ) * dx k) atTop atTop) :
    Tendsto (fun k ↦ riemannGridMass μ (n k) (dx k)) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp (tendsto_real_Icc_symm μ) (ε / 2) (half_pos hε)
  have hm_bound : 1 - ε / 2 < (μ : Measure ℝ).real (Icc (-(m : ℝ)) (m : ℝ)) := by
    have := hm m le_rfl
    rw [Real.dist_eq, abs_lt] at this
    linarith [this.1]
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (eventually_Icc_subset_gridInterval hdx_lim hwidth_lim (m : ℝ))
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [riemannGridMass_eq_real μ (hn k) (hdx k)]
  set I := Ico (((-(n k : ℝ) + 1) - 1 / 2) * dx k) ((((n k : ℝ) - 1) + 1 / 2) * dx k)
  have hle1 : (μ : Measure ℝ).real I ≤ 1 := by
    simp
  have hge : (μ : Measure ℝ).real (Icc (-(m : ℝ)) (m : ℝ)) ≤ (μ : Measure ℝ).real I :=
    probReal_mono_le μ (hN k hk)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Weak convergence of the uniform Riemann-sum Dirac approximation (`dirac_sum`) to any Borel
probability measure `μ` on `\mathbb{R}` as `n → ∞`, `dx → 0`, and `n * dx → ∞`.
Source correspondence: `weights`, `dirac_sum` (`Candidate_voter_arxiv_version.tex:204-218`). -/
theorem riemannGrid_tendsto_weak (μ : ProbabilityMeasure ℝ) {n : ℕ → ℕ} {dx : ℕ → ℝ}
    (hn : ∀ k, 1 ≤ n k) (hdx : ∀ k, 0 < dx k)
    (hdx_lim : Tendsto dx atTop (𝓝 0))
    (hwidth_lim : Tendsto (fun k ↦ (n k : ℝ) * dx k) atTop atTop) :
    Tendsto (riemannGridProbMeasure μ n dx) atTop (𝓝 μ) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  rw [Metric.tendsto_atTop]
  intro ε hε
  set M : ℝ := ‖f‖
  have hM_nonneg : 0 ≤ M := norm_nonneg f
  have hf_bound : ∀ x : ℝ, |f x| ≤ M := fun x ↦ by
    simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x
  set η : ℝ := ε / (8 * (M + 1))
  have hη_pos : 0 < η := by positivity
  obtain ⟨m₀, hm₀⟩ := Metric.tendsto_atTop.mp (tendsto_real_Icc_symm μ) η hη_pos
  have hm₀_tail : (μ : Measure ℝ).real (Icc (-(m₀ : ℝ)) (m₀ : ℝ))ᶜ < η := by
    have h1 : 1 - η < (μ : Measure ℝ).real (Icc (-(m₀ : ℝ)) (m₀ : ℝ)) := by
      have := hm₀ m₀ le_rfl
      rw [Real.dist_eq, abs_lt] at this
      linarith [this.1]
    rw [probReal_compl_eq μ measurableSet_Icc]
    linarith
  set R : ℝ := (m₀ : ℝ) + 1
  have huc : UniformContinuousOn f (Icc (-R - 1) (R + 1)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous f.continuous.continuousOn
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 4) (by linarith)
  have hmass_lim := tendsto_riemannGridMass μ hn hdx hdx_lim hwidth_lim
  have hinv_lim : Tendsto (fun k ↦ (riemannGridMass μ (n k) (dx k))⁻¹) atTop (𝓝 1) := by
    simpa using hmass_lim.inv₀ one_ne_zero
  have hev_mass_pos : ∀ᶠ k in atTop, 0 < riemannGridMass μ (n k) (dx k) :=
    hmass_lim.eventually (Ioi_mem_nhds zero_lt_one)
  have hev_mass_close : ∀ᶠ k in atTop, 1 - η < riemannGridMass μ (n k) (dx k) :=
    hmass_lim.eventually (lt_mem_nhds (by linarith))
  have hev_inv_close : ∀ᶠ k in atTop,
      |(riemannGridMass μ (n k) (dx k))⁻¹ - 1| * (M + 1) < ε / 4 := by
    have hsub1 : Tendsto (fun k ↦ (riemannGridMass μ (n k) (dx k))⁻¹ - 1) atTop (𝓝 0) := by
      simpa using hinv_lim.sub_const 1
    have hlim0 : Tendsto (fun k ↦ |(riemannGridMass μ (n k) (dx k))⁻¹ - 1| * (M + 1))
        atTop (𝓝 0) := by
      simpa using ((tendsto_zero_iff_abs_tendsto_zero _).mp hsub1).mul_const (M + 1)
    exact hlim0.eventually (gt_mem_nhds (by linarith))
  have hev_dx1 : ∀ᶠ k in atTop, dx k < 1 :=
    hdx_lim.eventually (gt_mem_nhds zero_lt_one)
  have hev_dxδ : ∀ᶠ k in atTop, dx k < δ :=
    hdx_lim.eventually (gt_mem_nhds hδ_pos)
  have hev_sub : ∀ᶠ k in atTop,
      Icc (-R) R ⊆
        Ico (((-(n k : ℝ) + 1) - 1 / 2) * dx k) ((((n k : ℝ) - 1) + 1 / 2) * dx k) :=
    eventually_Icc_subset_gridInterval hdx_lim hwidth_lim R
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hev_mass_pos.and (hev_mass_close.and (hev_inv_close.and
      (hev_dx1.and (hev_dxδ.and hev_sub)))))
  refine ⟨N, fun k hk ↦ ?_⟩
  rcases hN k hk with ⟨hmass_pos, hmass_close, hinv_close, hdx1, hdxδ, hsub⟩
  set Z : ℝ := riemannGridMass μ (n k) (dx k)
  let C : Fin (2 * n k - 1) → Set ℝ := fun j ↦ gridCell (gridIndex (n k) j) (dx k)
  let xj : Fin (2 * n k - 1) → ℝ := riemannGridPositions (n k) (dx k)
  set I : Set ℝ :=
    Ico (((-(n k : ℝ) + 1) - 1 / 2) * dx k) ((((n k : ℝ) - 1) + 1 / 2) * dx k)
  have hprob_eq := coe_riemannGridProbMeasure_of_pos μ n dx hmass_pos
  have hw_nonneg : ∀ j, 0 ≤ riemannGridWeights μ (n k) (dx k) j := fun j ↦
    div_nonneg measureReal_nonneg hmass_pos.le
  have hint_approx :
      ∫ x, f x ∂(riemannGridProbMeasure μ n dx k : Measure ℝ) =
        Z⁻¹ * ∑ j : Fin (2 * n k - 1), (μ : Measure ℝ).real (C j) * f (xj j) := by
    rw [hprob_eq, riemannGridMeasure_eq,
      integral_diracOpinionMeasure (riemannGridPositions (n k) (dx k)) hw_nonneg f]
    simp only [riemannGridWeights_eq, div_eq_inv_mul, mul_assoc, ← Finset.mul_sum]
    rfl
  set S_unnorm : ℝ := ∑ j : Fin (2 * n k - 1), (μ : Measure ℝ).real (C j) * f (xj j)
  have hS_bound : |S_unnorm| ≤ M := by
    calc |S_unnorm|
        ≤ ∑ j : Fin (2 * n k - 1), |(μ : Measure ℝ).real (C j) * f (xj j)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin (2 * n k - 1), (μ : Measure ℝ).real (C j) * M := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul, abs_of_nonneg measureReal_nonneg]
          exact mul_le_mul_of_nonneg_left (hf_bound _) measureReal_nonneg
      _ = Z * M := by rw [← Finset.sum_mul]; rfl
      _ ≤ 1 * M := by
          have hZ1 : riemannGridMass μ (n k) (dx k) ≤ 1 := by
            rw [riemannGridMass_eq_real μ (hn k) (hdx k)]
            simp
          exact mul_le_mul_of_nonneg_right hZ1 hM_nonneg
      _ = M := one_mul M
  have hterm1 : |Z⁻¹ * S_unnorm - S_unnorm| < ε / 4 := by
    have : Z⁻¹ * S_unnorm - S_unnorm = (Z⁻¹ - 1) * S_unnorm := by ring
    rw [this, abs_mul]
    calc |Z⁻¹ - 1| * |S_unnorm|
        ≤ |Z⁻¹ - 1| * (M + 1) :=
          mul_le_mul_of_nonneg_left (by linarith [hS_bound]) (abs_nonneg _)
      _ < ε / 4 := hinv_close
  have hunion_I : (⋃ j ∈ (Finset.univ : Finset (Fin (2 * n k - 1))), C j) = I := by
    simp only [Finset.mem_univ, iUnion_true]
    exact iUnion_gridCell (hn k) (hdx k)
  have hpair_C : Set.Pairwise (↑(Finset.univ : Finset (Fin (2 * n k - 1))))
      (Function.onFun Disjoint C) := by
    intro j₁ _ j₂ _ hne
    exact gridCell_pairwiseDisjoint (hn k) (hdx k) hne
  have hint_I : ∫ x in I, f x ∂(μ : Measure ℝ) =
      ∑ j : Fin (2 * n k - 1), ∫ x in C j, f x ∂(μ : Measure ℝ) := by
    rw [← hunion_I]
    exact integral_biUnion_finset Finset.univ (fun _ _ ↦ measurableSet_Ico)
      hpair_C (fun _ _ ↦ (f.integrable _).integrableOn)
  have hint_split : ∫ x, f x ∂(μ : Measure ℝ) =
      (∫ x in I, f x ∂(μ : Measure ℝ)) + (∫ x in Iᶜ, f x ∂(μ : Measure ℝ)) :=
    (integral_add_compl measurableSet_Ico (f.integrable _)).symm
  have htail_I : |∫ x in Iᶜ, f x ∂(μ : Measure ℝ)| < ε / 8 := by
    have hIc_meas : (μ : Measure ℝ).real Iᶜ < η := by
      rw [probReal_compl_eq μ measurableSet_Ico, ← riemannGridMass_eq_real μ (hn k) (hdx k)]
      linarith
    calc |∫ x in Iᶜ, f x ∂(μ : Measure ℝ)|
        ≤ ∫ x in Iᶜ, |f x| ∂(μ : Measure ℝ) := abs_integral_le_integral_abs
      _ ≤ ∫ _ in Iᶜ, M ∂(μ : Measure ℝ) :=
          setIntegral_mono_on (f.integrable _).abs.integrableOn
            (integrableOn_const (hs := measure_ne_top _ _)) measurableSet_Ico.compl
            (fun x _ ↦ hf_bound x)
      _ = (μ : Measure ℝ).real Iᶜ * M := by simp [Measure.real, smul_eq_mul]
      _ ≤ η * M := mul_le_mul_of_nonneg_right hIc_meas.le hM_nonneg
      _ < ε / 8 := by
          have : η * (M + 1) = ε / 8 := by
            dsimp [η]
            field_simp
          nlinarith [hη_pos]
  let Jin : Finset (Fin (2 * n k - 1)) := Finset.univ.filter (fun j ↦ xj j ∈ Icc (-R) R)
  let Jout : Finset (Fin (2 * n k - 1)) := Finset.univ.filter (fun j ↦ xj j ∉ Icc (-R) R)
  have hsum_split_A : S_unnorm =
      (∑ j ∈ Jin, (μ : Measure ℝ).real (C j) * f (xj j)) +
        (∑ j ∈ Jout, (μ : Measure ℝ).real (C j) * f (xj j)) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hsum_split_B : (∑ j : Fin (2 * n k - 1), ∫ x in C j, f x ∂(μ : Measure ℝ)) =
      (∑ j ∈ Jin, ∫ x in C j, f x ∂(μ : Measure ℝ)) +
        (∑ j ∈ Jout, ∫ x in C j, f x ∂(μ : Measure ℝ)) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hin_err :
      |(∑ j ∈ Jin, (μ : Measure ℝ).real (C j) * f (xj j)) -
        (∑ j ∈ Jin, ∫ x in C j, f x ∂(μ : Measure ℝ))| ≤ ε / 4 := by
    rw [← Finset.sum_sub_distrib]
    calc |∑ j ∈ Jin, ((μ : Measure ℝ).real (C j) * f (xj j) -
          ∫ x in C j, f x ∂(μ : Measure ℝ))|
        ≤ ∑ j ∈ Jin, |(μ : Measure ℝ).real (C j) * f (xj j) -
          ∫ x in C j, f x ∂(μ : Measure ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Jin, (ε / 4) * (μ : Measure ℝ).real (C j) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hxj_mem : xj j ∈ Icc (-R) R := (Finset.mem_filter.mp hj).2
          have hxj_mem' : xj j ∈ Icc (-R - 1) (R + 1) :=
            ⟨by linarith [hxj_mem.1], by linarith [hxj_mem.2]⟩
          have hconst : (μ : Measure ℝ).real (C j) * f (xj j) =
              ∫ _ in C j, f (xj j) ∂(μ : Measure ℝ) := by
            simp [Measure.real, smul_eq_mul]
          rw [hconst, ← integral_sub (integrableOn_const (hs := measure_ne_top _ _))
            (f.integrable _).integrableOn]
          calc |∫ x in C j, (f (xj j) - f x) ∂(μ : Measure ℝ)|
              ≤ ∫ x in C j, |f (xj j) - f x| ∂(μ : Measure ℝ) := abs_integral_le_integral_abs
            _ ≤ ∫ _ in C j, (ε / 4) ∂(μ : Measure ℝ) := by
                refine setIntegral_mono_on
                  ((integrableOn_const (hs := measure_ne_top _ _)).sub
                    (f.integrable _).integrableOn).abs
                  (integrableOn_const (hs := measure_ne_top _ _)) measurableSet_Ico ?_
                intro x hx
                have hdiff : |x - xj j| ≤ (1 / 2) * dx k := by
                  have hlo : ((gridIndex (n k) j : ℝ) - 1 / 2) * dx k ≤ x := hx.1
                  have hhi : x < ((gridIndex (n k) j : ℝ) + 1 / 2) * dx k := hx.2
                  have hxj_def : xj j = (gridIndex (n k) j : ℝ) * dx k := rfl
                  rw [abs_le]
                  constructor <;> linarith
                have hx_mem' : x ∈ Icc (-R - 1) (R + 1) := by
                  have habs := abs_le.mp hdiff
                  refine ⟨by linarith [hxj_mem.1, habs.1, hdx k],
                    by linarith [hxj_mem.2, habs.2, hdx k]⟩
                have hdist : dist (xj j) x < δ := by
                  rw [Real.dist_eq, abs_sub_comm]
                  linarith [hdx k]
                have hfd := hδ (xj j) hxj_mem' x hx_mem' hdist
                rw [Real.dist_eq] at hfd
                exact hfd.le
            _ = (ε / 4) * (μ : Measure ℝ).real (C j) := by
                simp [Measure.real, smul_eq_mul, mul_comm]
      _ = (ε / 4) * ∑ j ∈ Jin, (μ : Measure ℝ).real (C j) := by rw [← Finset.mul_sum]
      _ ≤ (ε / 4) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by linarith)
          calc ∑ j ∈ Jin, (μ : Measure ℝ).real (C j)
              ≤ ∑ j : Fin (2 * n k - 1), (μ : Measure ℝ).real (C j) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  (fun _ _ _ ↦ measureReal_nonneg)
            _ = (μ : Measure ℝ).real I := riemannGridMass_eq_real μ (hn k) (hdx k)
            _ ≤ 1 := by simp
      _ = ε / 4 := mul_one _
  have hJout_sub : (⋃ j ∈ Jout, C j) ⊆ (Icc (-(m₀ : ℝ)) (m₀ : ℝ))ᶜ := by
    intro x hx
    simp only [mem_iUnion, exists_prop] at hx
    rcases hx with ⟨j, hj, hxCj⟩
    have hxj_not : xj j ∉ Icc (-R) R := (Finset.mem_filter.mp hj).2
    intro hxm₀
    simp only [mem_Icc] at hxm₀
    have hdiff : |x - xj j| ≤ (1 / 2) * dx k := by
      have hlo : ((gridIndex (n k) j : ℝ) - 1 / 2) * dx k ≤ x := hxCj.1
      have hhi : x < ((gridIndex (n k) j : ℝ) + 1 / 2) * dx k := hxCj.2
      have hxj_def : xj j = (gridIndex (n k) j : ℝ) * dx k := rfl
      rw [abs_le]
      constructor <;> linarith
    have habs := abs_le.mp hdiff
    apply hxj_not
    dsimp [R]
    refine ⟨by linarith [hxm₀.1, habs.2, hdx k], by linarith [hxm₀.2, habs.1, hdx k]⟩
  have hJout_mass : ∑ j ∈ Jout, (μ : Measure ℝ).real (C j) < η := by
    have hunion_out : (μ : Measure ℝ) (⋃ j ∈ Jout, C j) =
        ∑ j ∈ Jout, (μ : Measure ℝ) (C j) :=
      measure_biUnion_finset
        (fun k₁ _ k₂ _ hne ↦ gridCell_pairwiseDisjoint (hn k) (hdx k) hne)
        (fun _ _ ↦ measurableSet_Ico)
    have hreal_out : ∑ j ∈ Jout, (μ : Measure ℝ).real (C j) =
        (μ : Measure ℝ).real (⋃ j ∈ Jout, C j) := by
      simp only [Measure.real]
      rw [hunion_out, ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
    rw [hreal_out]
    exact lt_of_le_of_lt (probReal_mono_le μ hJout_sub) hm₀_tail
  have hout_A : |∑ j ∈ Jout, (μ : Measure ℝ).real (C j) * f (xj j)| < ε / 8 := by
    calc |∑ j ∈ Jout, (μ : Measure ℝ).real (C j) * f (xj j)|
        ≤ ∑ j ∈ Jout, |(μ : Measure ℝ).real (C j) * f (xj j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Jout, (μ : Measure ℝ).real (C j) * M := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul, abs_of_nonneg measureReal_nonneg]
          exact mul_le_mul_of_nonneg_left (hf_bound _) measureReal_nonneg
      _ = (∑ j ∈ Jout, (μ : Measure ℝ).real (C j)) * M := by rw [← Finset.sum_mul]
      _ ≤ η * M := mul_le_mul_of_nonneg_right hJout_mass.le hM_nonneg
      _ < ε / 8 := by
          have : η * (M + 1) = ε / 8 := by dsimp [η]; field_simp
          nlinarith [hη_pos]
  have hout_B : |∑ j ∈ Jout, ∫ x in C j, f x ∂(μ : Measure ℝ)| < ε / 8 := by
    calc |∑ j ∈ Jout, ∫ x in C j, f x ∂(μ : Measure ℝ)|
        ≤ ∑ j ∈ Jout, |∫ x in C j, f x ∂(μ : Measure ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Jout, (μ : Measure ℝ).real (C j) * M := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          calc |∫ x in C j, f x ∂(μ : Measure ℝ)|
              ≤ ∫ x in C j, |f x| ∂(μ : Measure ℝ) := abs_integral_le_integral_abs
            _ ≤ ∫ _ in C j, M ∂(μ : Measure ℝ) :=
                setIntegral_mono_on (f.integrable _).abs.integrableOn
                  (integrableOn_const (hs := measure_ne_top _ _)) measurableSet_Ico
                  (fun x _ ↦ hf_bound x)
            _ = (μ : Measure ℝ).real (C j) * M := by simp [Measure.real, smul_eq_mul]
      _ = (∑ j ∈ Jout, (μ : Measure ℝ).real (C j)) * M := by rw [← Finset.sum_mul]
      _ ≤ η * M := mul_le_mul_of_nonneg_right hJout_mass.le hM_nonneg
      _ < ε / 8 := by
          have : η * (M + 1) = ε / 8 := by dsimp [η]; field_simp
          nlinarith [hη_pos]
  have hdiff_eq :
      Z⁻¹ * ((∑ j ∈ Jin, (μ : Measure ℝ).real (C j) * f (xj j)) +
          (∑ j ∈ Jout, (μ : Measure ℝ).real (C j) * f (xj j))) -
        (((∑ j ∈ Jin, ∫ x in C j, f x ∂(μ : Measure ℝ)) +
          (∑ j ∈ Jout, ∫ x in C j, f x ∂(μ : Measure ℝ))) +
          ∫ x in Iᶜ, f x ∂(μ : Measure ℝ)) =
      (Z⁻¹ * S_unnorm - S_unnorm) +
        ((∑ j ∈ Jin, (μ : Measure ℝ).real (C j) * f (xj j)) -
          (∑ j ∈ Jin, ∫ x in C j, f x ∂(μ : Measure ℝ))) +
        (∑ j ∈ Jout, (μ : Measure ℝ).real (C j) * f (xj j)) -
        (∑ j ∈ Jout, ∫ x in C j, f x ∂(μ : Measure ℝ)) -
        (∫ x in Iᶜ, f x ∂(μ : Measure ℝ)) := by
    rw [hsum_split_A]
    ring
  rw [Real.dist_eq, hint_approx, hint_split, hint_I, hsum_split_A, hsum_split_B, hdiff_eq]
  have htri := abs_sub
    ((Z⁻¹ * S_unnorm - S_unnorm) +
      ((∑ j ∈ Jin, (μ : Measure ℝ).real (C j) * f (xj j)) -
        (∑ j ∈ Jin, ∫ x in C j, f x ∂(μ : Measure ℝ))) +
      (∑ j ∈ Jout, (μ : Measure ℝ).real (C j) * f (xj j)) -
      (∑ j ∈ Jout, ∫ x in C j, f x ∂(μ : Measure ℝ)))
    (∫ x in Iᶜ, f x ∂(μ : Measure ℝ))
  have htri2 := abs_sub
    ((Z⁻¹ * S_unnorm - S_unnorm) +
      ((∑ j ∈ Jin, (μ : Measure ℝ).real (C j) * f (xj j)) -
        (∑ j ∈ Jin, ∫ x in C j, f x ∂(μ : Measure ℝ))) +
      (∑ j ∈ Jout, (μ : Measure ℝ).real (C j) * f (xj j)))
    (∑ j ∈ Jout, ∫ x in C j, f x ∂(μ : Measure ℝ))
  have htri3 := abs_add_le
    ((Z⁻¹ * S_unnorm - S_unnorm) +
      ((∑ j ∈ Jin, (μ : Measure ℝ).real (C j) * f (xj j)) -
        (∑ j ∈ Jin, ∫ x in C j, f x ∂(μ : Measure ℝ))))
    (∑ j ∈ Jout, (μ : Measure ℝ).real (C j) * f (xj j))
  have htri4 := abs_add_le
    (Z⁻¹ * S_unnorm - S_unnorm)
    ((∑ j ∈ Jin, (μ : Measure ℝ).real (C j) * f (xj j)) -
      (∑ j ∈ Jin, ∫ x in C j, f x ∂(μ : Measure ℝ)))
  linarith

/-! ### Particle Hegselmann–Krause weighted-mean conservation -/

/-- For `0 < \nu`, antisymmetry of pairwise forces gives `\sum_{i=0}^{n-1} w_i \dot{X}_i = 0`.
Source correspondence: `time_evolution` (`Candidate_voter_arxiv_version.tex:223-238`). -/
theorem sum_mul_hkParticleRhs_eq_zero {n : ℕ} {ν : ℝ} (_hν : 0 < ν) (w x : Fin n → ℝ) :
    ∑ i : Fin n, w i * hkParticleRhs ν w x i = 0 := by
  have h1 :
      ∑ i : Fin n, w i * hkParticleRhs ν w x i =
        ∑ i : Fin n, ∑ j : Fin n, w i * (interactionKernel ν |x j - x i| * w j * (x j - x i)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hkParticleRhs_def, Finset.mul_sum]
  have h2 :
      (∑ i : Fin n, ∑ j : Fin n, w i * (interactionKernel ν |x j - x i| * w j * (x j - x i))) =
        -(∑ i : Fin n, ∑ j : Fin n,
          w i * (interactionKernel ν |x j - x i| * w j * (x j - x i))) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [abs_sub_comm]
    ring
  linarith

/-- For `0 < \nu`, along any particle Hegselmann–Krause trajectory, the time derivative of the
weighted mean opinion `\sum_i w_i X_i(t)` vanishes identically.
Source correspondence: `time_evolution` (`Candidate_voter_arxiv_version.tex:223-226`). -/
theorem hkParticle_weighted_mean_hasDerivAt {n : ℕ} {ν : ℝ} (hν : 0 < ν) {w : Fin n → ℝ}
    {X : ℝ → Fin n → ℝ} (hX : IsHkParticleSolution ν w X) (t : ℝ) :
    HasDerivAt (fun s ↦ ∑ i : Fin n, w i * X s i) 0 t := by
  have hsum := HasDerivAt.sum (u := Finset.univ) fun i _ ↦ (hX t i).const_mul (w i)
  have hfun : (∑ i : Fin n, fun s ↦ w i * X s i) = fun s ↦ ∑ i : Fin n, w i * X s i := by
    ext s
    simp
  rw [hfun] at hsum
  rwa [sum_mul_hkParticleRhs_eq_zero hν w (X t)] at hsum

/-- For `0 < \nu`, conservation of the weighted mean opinion
`\sum_i w_i X_i(t) = \sum_i w_i X_i(0)` along any particle Hegselmann–Krause trajectory.
Source correspondence: `time_evolution` (`Candidate_voter_arxiv_version.tex:223-226`). -/
theorem hkParticle_weighted_mean_conserved {n : ℕ} {ν : ℝ} (hν : 0 < ν) {w : Fin n → ℝ}
    {X : ℝ → Fin n → ℝ} (hX : IsHkParticleSolution ν w X) (t : ℝ) :
    ∑ i : Fin n, w i * X t i = ∑ i : Fin n, w i * X 0 i := by
  let g : ℝ → ℝ := fun s ↦ ∑ i : Fin n, w i * X s i
  have hg_deriv : ∀ s : ℝ, deriv g s = 0 := fun s ↦
    (hkParticle_weighted_mean_hasDerivAt hν hX s).deriv
  have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun s ↦
    (hkParticle_weighted_mean_hasDerivAt hν hX s).continuousAt
  have hg_diff : Differentiable ℝ g := fun s ↦
    (hkParticle_weighted_mean_hasDerivAt hν hX s).differentiableAt
  change g t = g 0
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · obtain ⟨c, _, hc⟩ := exists_deriv_eq_slope g hlt hg_cont.continuousOn hg_diff.differentiableOn
    rw [hg_deriv c] at hc
    have hsub : g 0 - g t = 0 := (div_eq_zero_iff.mp hc.symm).resolve_right (by linarith)
    linarith
  · rfl
  · obtain ⟨c, _, hc⟩ := exists_deriv_eq_slope g hgt hg_cont.continuousOn hg_diff.differentiableOn
    rw [hg_deriv c] at hc
    have hsub : g t - g 0 = 0 := (div_eq_zero_iff.mp hc.symm).resolve_right (by linarith)
    linarith

/-- Non-vacuity of `IsHkParticleSolution` on a non-degenerate two-cluster (`n = 2`) system
with distinct opinions `X 0 0 = -1 ≠ 1 = X 0 1`, positive confidence radius `ν = 1`, and unequal
probability weights `w 0 = 1 / 3`, `w 1 = 2 / 3` (`|X_1 - X_0| = 2 ≥ ν`, so the two clusters are
stationary equilibria of `time_evolution`).
Source correspondence: `time_evolution` (`Candidate_voter_arxiv_version.tex:223-226`). -/
theorem exists_isHkParticleSolution_nondegenerate :
    ∃ (ν : ℝ) (w : Fin 2 → ℝ) (X : ℝ → Fin 2 → ℝ),
      0 < ν ∧ (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ X 0 0 ≠ X 0 1 ∧ IsHkParticleSolution ν w X := by
  let ν : ℝ := 1
  let w : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 / 3 else 2 / 3
  let X : ℝ → Fin 2 → ℝ := fun _ i ↦ if i = 0 then -1 else 1
  refine ⟨ν, w, X, zero_lt_one, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [w]
  · simp [Fin.sum_univ_two, w]
    norm_num
  · norm_num [X]
  · intro t i
    have hrhs : hkParticleRhs ν w (X t) i = 0 := by
      rw [hkParticleRhs_def, Fin.sum_univ_two]
      fin_cases i <;>
        simp [ν, w, X, interactionKernel_def] <;>
        norm_num
    rw [hrhs]
    exact hasDerivAt_const t (X t i)

/-! ### Gaussian mollification and weak convergence to Dirac sum -/

/-- Nonnegativity of the Gaussian mollifier `gaussianKernel σ x` for `σ ≠ 0`. -/
theorem gaussianKernel_nonneg {σ : ℝ} (hσ : σ ≠ 0) (x : ℝ) : 0 ≤ gaussianKernel σ x := by
  rw [gaussianKernel_def]
  have hpos : 0 < Real.sqrt (2 * Real.pi * σ ^ 2) :=
    Real.sqrt_pos.mpr (mul_pos (mul_pos two_pos Real.pi_pos) (sq_pos_of_ne_zero hσ))
  exact div_nonneg (Real.exp_pos _).le hpos.le

/-- Continuity of the Gaussian mollifier `x ↦ gaussianKernel σ x` for `σ ≠ 0`. -/
theorem continuous_gaussianKernel {σ : ℝ} (_hσ : σ ≠ 0) : Continuous (gaussianKernel σ) := by
  have heq : gaussianKernel σ =
      fun x ↦ Real.exp (-x ^ 2 / (2 * σ ^ 2)) / Real.sqrt (2 * Real.pi * σ ^ 2) :=
    funext (gaussianKernel_def σ)
  rw [heq]
  fun_prop

/-- Integrability of the Gaussian mollifier `gaussianKernel σ` on `\mathbb{R}` for `σ ≠ 0`. -/
theorem integrable_gaussianKernel {σ : ℝ} (hσ : σ ≠ 0) :
    Integrable (gaussianKernel σ) volume := by
  have hb : 0 < 1 / (2 * σ ^ 2) := by positivity
  have heq : gaussianKernel σ =
      fun x ↦ Real.exp (-(1 / (2 * σ ^ 2)) * x ^ 2) / Real.sqrt (2 * Real.pi * σ ^ 2) := by
    ext x
    rw [gaussianKernel_def]
    ring_nf
  rw [heq]
  exact (integrable_exp_neg_mul_sq hb).div_const _

/-- The Gaussian mollifier `\varphi_\sigma` has unit integral on `\mathbb{R}` for `σ ≠ 0`.
Source correspondence: `smooth` (`Candidate_voter_arxiv_version.tex:248-253`). -/
theorem integral_gaussianKernel_eq_one {σ : ℝ} (hσ : σ ≠ 0) :
    ∫ x : ℝ, gaussianKernel σ x = 1 := by
  have heq : (fun x : ℝ ↦ gaussianKernel σ x) =
      fun x ↦ Real.exp (-(1 / (2 * σ ^ 2)) * x ^ 2) / Real.sqrt (2 * Real.pi * σ ^ 2) := by
    ext x
    rw [gaussianKernel_def]
    ring_nf
  rw [heq, integral_div, integral_gaussian]
  have hpi : Real.pi / (1 / (2 * σ ^ 2)) = 2 * Real.pi * σ ^ 2 := by
    field_simp
  rw [hpi]
  have hpos : 0 < Real.sqrt (2 * Real.pi * σ ^ 2) := by positivity
  exact div_self hpos.ne'

/-- Scaling identity `σ * gaussianKernel σ (σ * z) = gaussianKernel 1 z` for `σ > 0`. -/
private theorem mul_gaussianKernel_mul {σ : ℝ} (hσ : 0 < σ) (z : ℝ) :
    σ * gaussianKernel σ (σ * z) = gaussianKernel 1 z := by
  simp only [gaussianKernel_def]
  have h1 : -(σ * z) ^ 2 / (2 * σ ^ 2) = -z ^ 2 / (2 * 1 ^ 2) := by
    field_simp [hσ.ne']
  have h2 : Real.sqrt (2 * Real.pi * σ ^ 2) = Real.sqrt (2 * Real.pi * 1 ^ 2) * σ := by
    have : 2 * Real.pi * σ ^ 2 = (2 * Real.pi * 1 ^ 2) * σ ^ 2 := by ring
    rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]
  rw [h1, h2]
  have hpos : 0 < Real.sqrt (2 * Real.pi * 1 ^ 2) := by positivity
  field_simp [hσ.ne', hpos.ne']

/-- Nonnegativity of `smoothOpinionDensity w X σ x` when weights are nonnegative and `σ ≠ 0`. -/
theorem smoothOpinionDensity_nonneg {n : ℕ} {w : Fin n → ℝ} (X : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) {σ : ℝ} (hσ : σ ≠ 0) (x : ℝ) :
    0 ≤ smoothOpinionDensity w X σ x := by
  rw [smoothOpinionDensity_def]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (gaussianKernel_nonneg hσ _)

/-- Continuity of `smoothOpinionDensity w X σ` for `σ ≠ 0`. -/
theorem continuous_smoothOpinionDensity {n : ℕ} (w X : Fin n → ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    Continuous (smoothOpinionDensity w X σ) := by
  rw [funext (smoothOpinionDensity_def w X σ)]
  suffices h : ∀ s : Finset (Fin n),
      Continuous fun x ↦ ∑ i ∈ s, w i * gaussianKernel σ (x - X i) from
    h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous fun _ : ℝ ↦ (0 : ℝ))
  | @insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, w i * gaussianKernel σ (x - X i)) =
        fun x ↦ w a * gaussianKernel σ (x - X a) + ∑ i ∈ s, w i * gaussianKernel σ (x - X i) := by
      ext x
      exact Finset.sum_insert ha
    rw [hfun]
    exact (continuous_const.mul ((continuous_gaussianKernel hσ).comp
      (continuous_id.sub continuous_const))).add ih

private theorem integrable_finset_sum_real {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, Integrable (f i) volume) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x
      exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem integral_finset_sum_real {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, Integrable (f i) volume) :
    ∫ x, (∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x
      exact Finset.sum_insert ha
    rw [hfun, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_real s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Integrability of `smoothOpinionDensity w X σ` for `σ ≠ 0`. -/
theorem integrable_smoothOpinionDensity {n : ℕ} (w X : Fin n → ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    Integrable (smoothOpinionDensity w X σ) volume := by
  rw [funext (smoothOpinionDensity_def w X σ)]
  refine integrable_finset_sum_real Finset.univ fun i _ ↦ ?_
  exact ((integrable_gaussianKernel hσ).comp_sub_right (X i)).const_mul (w i)

/-- The Gaussian-mollified empirical opinion density integrates to `1` when `σ ≠ 0` and
`\sum_i w_i = 1`.
Source correspondence: `smooth` (`Candidate_voter_arxiv_version.tex:248-253`). -/
theorem integral_smoothOpinionDensity_eq_one {n : ℕ} {w : Fin n → ℝ} (X : Fin n → ℝ)
    {σ : ℝ} (hσ : σ ≠ 0) (hsum : ∑ i, w i = 1) :
    ∫ x : ℝ, smoothOpinionDensity w X σ x = 1 := by
  simp only [smoothOpinionDensity_def]
  rw [integral_finset_sum_real Finset.univ fun i _ ↦
    ((integrable_gaussianKernel hσ).comp_sub_right (X i)).const_mul (w i)]
  simp only [integral_const_mul, integral_sub_right_eq_self, integral_gaussianKernel_eq_one hσ,
    mul_one]
  exact hsum

/-- Borel measure with Lebesgue density `smoothOpinionDensity w X σ`. -/
noncomputable def smoothOpinionMeasure {n : ℕ} (w X : Fin n → ℝ) (σ : ℝ) : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (smoothOpinionDensity w X σ x))

/-- When `∀ i, 0 ≤ w i`, `∑ i, w i = 1`, and `0 < σ`, `smoothOpinionMeasure w X σ` is a
probability measure on `\mathbb{R}`.
Source correspondence: `smooth` (`Candidate_voter_arxiv_version.tex:247-253`). -/
theorem isProbabilityMeasure_smoothOpinionMeasure {n : ℕ} {w : Fin n → ℝ} (X : Fin n → ℝ)
    {σ : ℝ} (hσ : 0 < σ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) :
    IsProbabilityMeasure (smoothOpinionMeasure w X σ) := by
  refine isProbabilityMeasure_iff_real.mpr ?_
  rw [Measure.real, smoothOpinionMeasure, withDensity_apply _ MeasurableSet.univ,
    setLIntegral_univ]
  have hint := integrable_smoothOpinionDensity w X hσ.ne'
  rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall (smoothOpinionDensity_nonneg X hw hσ.ne')),
    integral_smoothOpinionDensity_eq_one X hσ.ne' hsum, ENNReal.ofReal_one, ENNReal.toReal_one]

/-- The Gaussian-mollified opinion measure bundled as a `ProbabilityMeasure ℝ`.
Source correspondence: `smooth` (`Candidate_voter_arxiv_version.tex:247-253`). -/
noncomputable def smoothOpinionProbMeasure {n : ℕ} {w : Fin n → ℝ} (X : Fin n → ℝ)
    {σ : ℝ} (hσ : 0 < σ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) : ProbabilityMeasure ℝ :=
  ⟨smoothOpinionMeasure w X σ, isProbabilityMeasure_smoothOpinionMeasure X hσ hw hsum⟩

private theorem tendsto_integral_gaussianKernel_mul {σ : ℕ → ℝ} (hσ : ∀ k, 0 < σ k)
    (hσ_lim : Tendsto σ atTop (𝓝 0)) (a : ℝ) (f : ℝ →ᵇ ℝ) :
    Tendsto (fun k ↦ ∫ x : ℝ, gaussianKernel (σ k) (x - a) * f x) atTop (𝓝 (f a)) := by
  have heq : (fun k ↦ ∫ x : ℝ, gaussianKernel (σ k) (x - a) * f x) =
      fun k ↦ ∫ z : ℝ, gaussianKernel 1 z * f (a + σ k * z) := by
    ext k
    have hshift : ∫ x : ℝ, gaussianKernel (σ k) (x - a) * f x =
        ∫ y : ℝ, gaussianKernel (σ k) y * f (a + y) := by
      have := integral_sub_right_eq_self (μ := volume)
        (fun y : ℝ ↦ gaussianKernel (σ k) y * f (a + y)) a
      simpa [sub_add_cancel] using this
    rw [hshift]
    have hscale :
        ∫ z : ℝ, gaussianKernel (σ k) (σ k * z) * f (a + σ k * z) =
          (σ k)⁻¹ * ∫ y : ℝ, gaussianKernel (σ k) y * f (a + y) := by
      rw [Measure.integral_comp_mul_left
        (fun y : ℝ ↦ gaussianKernel (σ k) y * f (a + y)) (σ k),
        abs_inv, abs_of_pos (hσ k), smul_eq_mul]
    have hmul_eq :
        ∫ y : ℝ, gaussianKernel (σ k) y * f (a + y) =
          σ k * ∫ z : ℝ, gaussianKernel (σ k) (σ k * z) * f (a + σ k * z) := by
      rw [hscale, ← mul_assoc, mul_inv_cancel₀ (hσ k).ne', one_mul]
    rw [hmul_eq, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    calc σ k * (gaussianKernel (σ k) (σ k * z) * f (a + σ k * z))
        = (σ k * gaussianKernel (σ k) (σ k * z)) * f (a + σ k * z) := by ring
      _ = gaussianKernel 1 z * f (a + σ k * z) := by rw [mul_gaussianKernel_mul (hσ k) z]
  rw [heq]
  have hlim_int : ∫ z : ℝ, gaussianKernel 1 z * f a = f a := by
    rw [integral_mul_const, integral_gaussianKernel_eq_one one_ne_zero, one_mul]
  rw [← hlim_int]
  refine tendsto_integral_of_dominated_convergence
    (fun z : ℝ ↦ gaussianKernel 1 z * ‖f‖) ?_ ?_ ?_ ?_
  · intro k
    have hcont_f : Continuous fun z : ℝ ↦ f (a + σ k * z) :=
      f.continuous.comp (continuous_const.add (continuous_const.mul continuous_id))
    exact ((continuous_gaussianKernel one_ne_zero).mul hcont_f).aestronglyMeasurable
  · exact (integrable_gaussianKernel one_ne_zero).mul_const _
  · intro k
    refine Eventually.of_forall fun z ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianKernel_nonneg one_ne_zero z)]
    exact mul_le_mul_of_nonneg_left
      (by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm _)
      (gaussianKernel_nonneg one_ne_zero z)
  · refine Eventually.of_forall fun z ↦ ?_
    have hz_lim : Tendsto (fun k ↦ a + σ k * z) atTop (𝓝 a) := by
      simpa using tendsto_const_nhds.add (hσ_lim.mul_const z)
    exact tendsto_const_nhds.mul (f.continuous.continuousAt.tendsto.comp hz_lim)

private theorem tendsto_finset_sum_real {ι : Type*} (s : Finset ι)
    {f : ι → ℕ → ℝ} {g : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun k ↦ ∑ i ∈ s, f i k) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfun : (fun k ↦ ∑ i ∈ insert a s, f i k) = fun k ↦ f a k + ∑ i ∈ s, f i k := by
      ext k
      exact Finset.sum_insert ha
    rw [hfun, Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- As `σ → 0^+`, the Gaussian-mollified probability densities `smoothOpinionDensity w X (σ k)`
converge weakly in `ProbabilityMeasure ℝ` to `diracOpinionProbMeasure X hw hsum`.
Source correspondence: `smooth` (`Candidate_voter_arxiv_version.tex:248-253`). -/
theorem smoothOpinion_tendsto_dirac_weak {n : ℕ} {w : Fin n → ℝ} (X : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    {σ : ℕ → ℝ} (hσ : ∀ k, 0 < σ k) (hσ_lim : Tendsto σ atTop (𝓝 0)) :
    Tendsto (fun k ↦ smoothOpinionProbMeasure X (hσ k) hw hsum) atTop
      (𝓝 (diracOpinionProbMeasure X hw hsum)) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have h_lhs : ∀ k : ℕ,
      ∫ x, f x ∂(smoothOpinionProbMeasure X (hσ k) hw hsum : Measure ℝ) =
        ∑ i : Fin n, w i * ∫ x : ℝ, gaussianKernel (σ k) (x - X i) * f x := by
    intro k
    have hcoe : (smoothOpinionProbMeasure X (hσ k) hw hsum : Measure ℝ) =
        volume.withDensity (fun x ↦ ENNReal.ofReal (smoothOpinionDensity w X (σ k) x)) := rfl
    rw [hcoe]
    have hmeas : Measurable (fun x ↦ ENNReal.ofReal (smoothOpinionDensity w X (σ k) x)) :=
      ((continuous_smoothOpinionDensity w X (hσ k).ne').measurable).ennreal_ofReal
    rw [integral_withDensity_eq_integral_toReal_smul hmeas
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have hcongr :
        (fun x ↦ (ENNReal.ofReal (smoothOpinionDensity w X (σ k) x)).toReal • f x) =
          fun x ↦ ∑ i : Fin n, w i * (gaussianKernel (σ k) (x - X i) * f x) := by
      ext x
      rw [ENNReal.toReal_ofReal (smoothOpinionDensity_nonneg X hw (hσ k).ne' x),
        smoothOpinionDensity_def, smul_eq_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hcongr, integral_finset_sum_real Finset.univ]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_const_mul]
    · intro i _
      have hint_g : Integrable (fun x ↦ gaussianKernel (σ k) (x - X i)) volume :=
        (integrable_gaussianKernel (hσ k).ne').comp_sub_right (X i)
      have hint_fg : Integrable (fun x ↦ f x * gaussianKernel (σ k) (x - X i)) volume :=
        hint_g.bdd_mul f.continuous.aestronglyMeasurable
          (Eventually.of_forall fun x ↦ by
            simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x)
      have hint_gf : Integrable (fun x ↦ gaussianKernel (σ k) (x - X i) * f x) volume := by
        simpa [mul_comm] using hint_fg
      exact hint_gf.const_mul (w i)
  have h_rhs :
      ∫ x, f x ∂(diracOpinionProbMeasure X hw hsum : Measure ℝ) =
        ∑ i : Fin n, w i * f (X i) :=
    integral_diracOpinionMeasure X hw f
  simp_rw [h_lhs]
  rw [h_rhs]
  refine tendsto_finset_sum_real Finset.univ fun i _ ↦ ?_
  exact tendsto_const_nhds.mul (tendsto_integral_gaussianKernel_mul hσ hσ_lim (X i) f)

/-! ### Cubic Hermite polynomial and initial opinion density -/

/-- Endpoint values and derivatives of `hermiteCubicPoly`:
`p(0) = 1`, `p'(0) = 0`, `p(1) = 0`, `p'(1) = 0`.
Source correspondence: `eq:initial_density` (`Candidate_voter_arxiv_version.tex:256-259`). -/
theorem hermiteCubicPoly_values :
    hermiteCubicPoly.eval 0 = 1 ∧
    hermiteCubicPoly.derivative.eval 0 = 0 ∧
    hermiteCubicPoly.eval 1 = 0 ∧
    hermiteCubicPoly.derivative.eval 1 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num
  · rw [hermiteCubicPoly_def]
    simp
  · norm_num
  · rw [hermiteCubicPoly_def]
    simp
    norm_num

/-- Uniqueness of the cubic Hermite interpolant: any polynomial `q` of degree `≤ 3` satisfying
`q(0) = 1`, `q'(0) = 0`, `q(1) = 0`, and `q'(1) = 0` equals `hermiteCubicPoly`.
Source correspondence: `eq:initial_density` (`Candidate_voter_arxiv_version.tex:256-259`). -/
theorem hermiteCubicPoly_unique (q : Polynomial ℝ) (hdeg : q.natDegree ≤ 3)
    (h0 : q.eval 0 = 1) (hd0 : q.derivative.eval 0 = 0)
    (h1 : q.eval 1 = 0) (hd1 : q.derivative.eval 1 = 0) :
    q = hermiteCubicPoly := by
  have hexp : q =
      Polynomial.C (q.coeff 0) + Polynomial.C (q.coeff 1) * Polynomial.X +
        Polynomial.C (q.coeff 2) * Polynomial.X ^ 2 +
        Polynomial.C (q.coeff 3) * Polynomial.X ^ 3 := by
    ext i
    rcases i with _ | _ | _ | _ | i
    · simp
    · simp
    · simp
    · simp
    · have hq0 : q.coeff (i + 4) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hq0]
      simp
  have hderiv : q.derivative =
      Polynomial.C (q.coeff 1) + Polynomial.C (2 * q.coeff 2) * Polynomial.X +
        Polynomial.C (3 * q.coeff 3) * Polynomial.X ^ 2 := by
    conv_lhs => rw [hexp]
    simp only [Polynomial.derivative_add, Polynomial.derivative_C, zero_add,
      Polynomial.derivative_mul, Polynomial.derivative_X, mul_one, Polynomial.derivative_X_pow,
      Nat.cast_ofNat, map_mul, map_ofNat]
    ring
  have ha0 : q.coeff 0 = 1 := by
    have := h0
    rw [hexp] at this
    simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
      mul_zero, add_zero, Polynomial.eval_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] at this
    exact this
  have ha1 : q.coeff 1 = 0 := by
    have := hd0
    rw [hderiv] at this
    simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
      mul_zero, add_zero, Polynomial.eval_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] at this
    exact this
  have hsum1 : q.coeff 0 + q.coeff 1 + q.coeff 2 + q.coeff 3 = 0 := by
    have := h1
    rw [hexp] at this
    simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
      mul_one, Polynomial.eval_pow, one_pow] at this
    exact this
  have hdsum1 : q.coeff 1 + 2 * q.coeff 2 + 3 * q.coeff 3 = 0 := by
    have := hd1
    rw [hderiv] at this
    simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
      mul_one, Polynomial.eval_pow, one_pow] at this
    exact this
  have ha2 : q.coeff 2 = -3 := by linarith
  have ha3 : q.coeff 3 = 2 := by linarith
  rw [hexp, ha0, ha1, ha2, ha3, hermiteCubicPoly_def]
  simp only [map_zero, zero_mul, add_zero, map_neg, map_ofNat, map_one]
  ring

/-- Nonnegativity of `initialOpinionDensity x` for all `x : ℝ`.
Source correspondence: `eq:initial_density` (`Candidate_voter_arxiv_version.tex:260-267`). -/
theorem initialOpinionDensity_nonneg (x : ℝ) : 0 ≤ initialOpinionDensity x := by
  rw [initialOpinionDensity_def]
  split_ifs with hx
  · have h0 : 0 ≤ |x| := abs_nonneg x
    have hsq : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
    have hfac : 2 * x ^ 2 * |x| - 3 * x ^ 2 + 1 = (1 - |x|) ^ 2 * (2 * |x| + 1) := by
      rw [hsq]
      ring
    rw [hfac]
    positivity
  · exact le_rfl

private noncomputable def initialOpinionDensityDeriv (x : ℝ) : ℝ :=
  if |x| ≤ 1 then 6 * x * (|x| - 1) else 0

private theorem initialOpinionDensity_neg (x : ℝ) :
    initialOpinionDensity (-x) = initialOpinionDensity x := by
  simp [initialOpinionDensity_def, abs_neg]

private theorem hasDerivAt_initialOpinionDensity_nonneg {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt initialOpinionDensity (initialOpinionDensityDeriv x) x := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · have hg : initialOpinionDensityDeriv 0 = 0 := by simp [initialOpinionDensityDeriv]
    rw [hg, hasDerivAt_iff_tendsto_slope_zero]
    have h0 : initialOpinionDensity 0 = 1 := by simp [initialOpinionDensity_def]
    have hlim0 : Tendsto (fun t : ℝ ↦ 5 * |t|) (𝓝[≠] 0) (𝓝 0) := by
      have hcont5 : Continuous (fun t : ℝ ↦ 5 * |t|) := by fun_prop
      have h0' : 5 * |(0 : ℝ)| = 0 := by simp
      have ht0 : Tendsto (fun t : ℝ ↦ 5 * |t|) (𝓝 0) (𝓝 0) := by
        simpa [h0'] using hcont5.continuousAt (x := 0) |>.tendsto
      exact ht0.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hlim0
    have hnhds : Ioo (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
    filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with t ht ht0
    simp only [mem_Ioo] at ht
    have ht_le : |t| ≤ 1 := (abs_lt.mpr ht).le
    rw [zero_add, h0, Real.norm_eq_abs, smul_eq_mul, abs_mul, abs_inv,
      initialOpinionDensity_def, ite_eq_left_iff.mpr fun hnot ↦ absurd ht_le hnot]
    have hnum : |2 * t ^ 2 * |t| - 3 * t ^ 2 + 1 - 1| ≤ 5 * |t| * |t| := by
      have h1 : 2 * t ^ 2 * |t| - 3 * t ^ 2 + 1 - 1 = |t| ^ 2 * (2 * |t| - 3) := by
        rw [sq_abs]
        ring
      rw [h1, abs_mul, abs_of_nonneg (sq_nonneg |t|)]
      have h2 : |2 * |t| - 3| ≤ 5 := by
        rw [abs_le]
        constructor <;> linarith [abs_nonneg t]
      nlinarith [abs_nonneg t]
    calc |t|⁻¹ * |2 * t ^ 2 * |t| - 3 * t ^ 2 + 1 - 1|
        ≤ |t|⁻¹ * (5 * |t| * |t|) :=
          mul_le_mul_of_nonneg_left hnum (inv_nonneg.mpr (abs_nonneg t))
      _ = (|t|⁻¹ * |t|) * (5 * |t|) := by ring
      _ = 1 * (5 * |t|) := by rw [inv_mul_cancel₀ (abs_ne_zero.mpr ht0)]
      _ = 5 * |t| := one_mul _
  · rcases lt_trichotomy x 1 with hx_lt | rfl | hx_gt
    · have hev : initialOpinionDensity =ᶠ[𝓝 x] fun y : ℝ ↦ 2 * y ^ 3 - 3 * y ^ 2 + 1 := by
        filter_upwards [Ioo_mem_nhds hx_pos hx_lt] with y hy
        have hy_le : |y| ≤ 1 := abs_le.mpr ⟨by linarith [hy.1], hy.2.le⟩
        rw [initialOpinionDensity_def, ite_eq_left_iff.mpr fun hnot ↦ absurd hy_le hnot,
          abs_of_pos hy.1]
        ring
      have hd_poly : HasDerivAt (fun y : ℝ ↦ 2 * y ^ 3 - 3 * y ^ 2 + 1)
          (6 * x ^ 2 - 6 * x) x := by
        have h3 : HasDerivAt (fun y : ℝ ↦ y ^ 3) (3 * x ^ 2) x := by
          simpa using hasDerivAt_pow 3 x
        have h2 : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
          simpa using hasDerivAt_pow 2 x
        convert ((h3.const_mul 2).sub (h2.const_mul 3)).add_const 1 using 1
        ring
      have hx_le : |x| ≤ 1 := abs_le.mpr ⟨by linarith, hx_lt.le⟩
      have hg : initialOpinionDensityDeriv x = 6 * x ^ 2 - 6 * x := by
        dsimp [initialOpinionDensityDeriv]
        rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hx_le hnot, abs_of_pos hx_pos]
        ring
      rw [hg]
      exact hd_poly.congr_of_eventuallyEq hev
    · have hg : initialOpinionDensityDeriv 1 = 0 := by simp [initialOpinionDensityDeriv]
      rw [hg, hasDerivAt_iff_tendsto_slope_zero]
      have h1 : initialOpinionDensity 1 = 0 := by
        simp only [initialOpinionDensity_def, abs_one, le_refl, ↓reduceIte]
        norm_num
      have hlim0 : Tendsto (fun t : ℝ ↦ 5 * |t|) (𝓝[≠] 0) (𝓝 0) := by
        have hcont5 : Continuous (fun t : ℝ ↦ 5 * |t|) := by fun_prop
        have h0' : 5 * |(0 : ℝ)| = 0 := by simp
        have ht0 : Tendsto (fun t : ℝ ↦ 5 * |t|) (𝓝 0) (𝓝 0) := by
          simpa [h0'] using hcont5.continuousAt (x := 0) |>.tendsto
        exact ht0.mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' ?_ hlim0
      have hnhds : Ioo (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
      filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with t ht ht0
      simp only [mem_Ioo] at ht
      rw [h1, sub_zero, Real.norm_eq_abs, smul_eq_mul, abs_mul, abs_inv]
      have hnum : |initialOpinionDensity (1 + t)| ≤ 5 * |t| * |t| := by
        by_cases htle : t ≤ 0
        · have hy_abs : |1 + t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith⟩
          have hy_nonneg : 0 ≤ 1 + t := by linarith [ht.1]
          rw [initialOpinionDensity_def, ite_eq_left_iff.mpr fun hnot ↦ absurd hy_abs hnot,
            abs_of_nonneg hy_nonneg]
          have hfac : 2 * (1 + t) ^ 2 * (1 + t) - 3 * (1 + t) ^ 2 + 1 =
              |t| ^ 2 * (2 * t + 3) := by
            rw [sq_abs]
            ring
          rw [hfac, abs_mul, abs_of_nonneg (sq_nonneg |t|)]
          have hb : |2 * t + 3| ≤ 5 := abs_le.mpr ⟨by linarith [ht.1], by linarith⟩
          nlinarith [abs_nonneg t]
        · push Not at htle
          have hy_gt : ¬ |1 + t| ≤ 1 := by
            rw [abs_of_pos (by linarith [htle])]
            linarith [htle]
          rw [initialOpinionDensity_def, ite_eq_right_iff.mpr fun hle ↦ absurd hle hy_gt,
            abs_zero]
          positivity
      calc |t|⁻¹ * |initialOpinionDensity (1 + t)|
          ≤ |t|⁻¹ * (5 * |t| * |t|) :=
            mul_le_mul_of_nonneg_left hnum (inv_nonneg.mpr (abs_nonneg t))
        _ = (|t|⁻¹ * |t|) * (5 * |t|) := by ring
        _ = 1 * (5 * |t|) := by rw [inv_mul_cancel₀ (abs_ne_zero.mpr ht0)]
        _ = 5 * |t| := one_mul _
    · have hev : initialOpinionDensity =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hx_gt] with y hy
        simp only [mem_Ioi] at hy
        have hy_gt : ¬ |y| ≤ 1 := by
          rw [abs_of_pos (by linarith)]
          linarith
        rw [initialOpinionDensity_def, ite_eq_right_iff.mpr fun hle ↦ absurd hle hy_gt]
      have hx_not : ¬ |x| ≤ 1 := by
        rw [abs_of_pos hx_pos]
        linarith
      have hg : initialOpinionDensityDeriv x = 0 := by
        dsimp [initialOpinionDensityDeriv]
        rw [ite_eq_right_iff.mpr fun hle ↦ absurd hle hx_not]
      rw [hg]
      exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev

private theorem hasDerivAt_initialOpinionDensity (x : ℝ) :
    HasDerivAt initialOpinionDensity (initialOpinionDensityDeriv x) x := by
  rcases le_or_gt 0 x with hx | hx
  · exact hasDerivAt_initialOpinionDensity_nonneg hx
  · have hcomp : HasDerivAt (fun y : ℝ ↦ initialOpinionDensity (-y))
        (initialOpinionDensityDeriv (-x) * (-1)) x :=
      (hasDerivAt_initialOpinionDensity_nonneg (by linarith)).comp x (hasDerivAt_neg x)
    have hfun : (fun y : ℝ ↦ initialOpinionDensity (-y)) = initialOpinionDensity :=
      funext initialOpinionDensity_neg
    rw [hfun] at hcomp
    have hderiv_eq : initialOpinionDensityDeriv (-x) * (-1) = initialOpinionDensityDeriv x := by
      dsimp [initialOpinionDensityDeriv]
      rw [abs_neg]
      split_ifs <;> ring
    rwa [hderiv_eq] at hcomp

/-- Continuous differentiability (`C^1`) of `initialOpinionDensity` on `\mathbb{R}`.
Source correspondence: `eq:initial_density` (`Candidate_voter_arxiv_version.tex:255-267`). -/
theorem initialOpinionDensity_contDiff : ContDiff ℝ 1 initialOpinionDensity := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_initialOpinionDensity x).differentiableAt, ?_⟩
  have hderiv : deriv initialOpinionDensity = initialOpinionDensityDeriv :=
    funext fun x ↦ (hasDerivAt_initialOpinionDensity x).deriv
  rw [hderiv]
  have hcont_left : Continuous fun x : ℝ ↦ 6 * x * (|x| - 1) := by fun_prop
  exact Continuous.if_le hcont_left continuous_const
    continuous_abs continuous_const (fun x hx ↦ by simp [hx])

/-- The cubic Hermite initial opinion density integrates to `1` over `\mathbb{R}`.
Source correspondence: `eq:initial_density` (`Candidate_voter_arxiv_version.tex:255-267`). -/
theorem integral_initialOpinionDensity_eq_one : ∫ x : ℝ, initialOpinionDensity x = 1 := by
  have hsupp : ∀ x ∉ Ioc (-1 : ℝ) 1, initialOpinionDensity x = 0 := by
    intro x hx
    simp only [mem_Ioc, not_and_or, not_lt, not_le] at hx
    rcases hx with hxle | hxgt
    · rcases eq_or_lt_of_le hxle with rfl | hxlt
      · simp only [initialOpinionDensity_def, abs_neg, abs_one, le_refl, ↓reduceIte]
        norm_num
      · have hx_not : ¬ |x| ≤ 1 := by
          rw [abs_of_neg (by linarith)]
          linarith
        rw [initialOpinionDensity_def, ite_eq_right_iff.mpr fun hle ↦ absurd hle hx_not]
    · have hx_not : ¬ |x| ≤ 1 := by
        rw [abs_of_pos (by linarith)]
        linarith
      rw [initialOpinionDensity_def, ite_eq_right_iff.mpr fun hle ↦ absurd hle hx_not]
  have hfull : ∫ x : ℝ, initialOpinionDensity x = ∫ x in (-1 : ℝ)..1, initialOpinionDensity x := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero hsupp).symm
  have hcont : Continuous initialOpinionDensity := initialOpinionDensity_contDiff.continuous
  rw [hfull, ← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (-1) 0) (hcont.intervalIntegrable 0 1)]
  have hint_left : ∫ x in (-1 : ℝ)..0, initialOpinionDensity x = 1 / 2 := by
    have hcongr : ∫ x in (-1 : ℝ)..0, initialOpinionDensity x =
        ∫ x in (-1 : ℝ)..0, (-2 * x ^ 3 - 3 * x ^ 2 + 1) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hx
      have hx_le : |x| ≤ 1 := abs_le.mpr ⟨hx.1, by linarith [hx.2]⟩
      rw [initialOpinionDensity_def, ite_eq_left_iff.mpr fun hnot ↦ absurd hx_le hnot,
        abs_of_nonpos hx.2]
      ring
    rw [hcongr]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ ↦ -(1 / 2) * x ^ 4 - x ^ 3 + x)
      (f' := fun x : ℝ ↦ -2 * x ^ 3 - 3 * x ^ 2 + 1)
      (a := -1) (b := 0)
      (fun x _ ↦ by
        have h4 : HasDerivAt (fun y : ℝ ↦ y ^ 4) (4 * x ^ 3) x := by
          simpa using hasDerivAt_pow 4 x
        have h3 : HasDerivAt (fun y : ℝ ↦ y ^ 3) (3 * x ^ 2) x := by
          simpa using hasDerivAt_pow 3 x
        have hd : HasDerivAt (fun y : ℝ ↦ -(1 / 2 : ℝ) * y ^ 4 - y ^ 3 + y)
            (-(1 / 2 : ℝ) * (4 * x ^ 3) - 3 * x ^ 2 + 1) x :=
          ((h4.const_mul (-(1 / 2 : ℝ))).sub h3).add (hasDerivAt_id x)
        convert hd using 1
        ring)
      ((by fun_prop : Continuous fun x : ℝ ↦ -2 * x ^ 3 - 3 * x ^ 2 + 1).intervalIntegrable (-1) 0)
    rw [hftc]
    norm_num
  have hint_right : ∫ x in (0 : ℝ)..1, initialOpinionDensity x = 1 / 2 := by
    have hcongr : ∫ x in (0 : ℝ)..1, initialOpinionDensity x =
        ∫ x in (0 : ℝ)..1, (2 * x ^ 3 - 3 * x ^ 2 + 1) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
      have hx_le : |x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
      rw [initialOpinionDensity_def, ite_eq_left_iff.mpr fun hnot ↦ absurd hx_le hnot,
        abs_of_nonneg hx.1]
      ring
    rw [hcongr]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ ↦ (1 / 2) * x ^ 4 - x ^ 3 + x)
      (f' := fun x : ℝ ↦ 2 * x ^ 3 - 3 * x ^ 2 + 1)
      (a := 0) (b := 1)
      (fun x _ ↦ by
        have h4 : HasDerivAt (fun y : ℝ ↦ y ^ 4) (4 * x ^ 3) x := by
          simpa using hasDerivAt_pow 4 x
        have h3 : HasDerivAt (fun y : ℝ ↦ y ^ 3) (3 * x ^ 2) x := by
          simpa using hasDerivAt_pow 3 x
        have hd : HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * y ^ 4 - y ^ 3 + y)
            ((1 / 2 : ℝ) * (4 * x ^ 3) - 3 * x ^ 2 + 1) x :=
          ((h4.const_mul (1 / 2 : ℝ)).sub h3).add (hasDerivAt_id x)
        convert hd using 1
        ring)
      ((by fun_prop : Continuous fun x : ℝ ↦ 2 * x ^ 3 - 3 * x ^ 2 + 1).intervalIntegrable 0 1)
    rw [hftc]
    norm_num
  rw [hint_left, hint_right]
  norm_num

/-! ### Continuous Hegselmann–Krause velocity field -/

/-- For `0 < \nu` and any continuous compactly supported density `f : ℝ → ℝ`, the weighted
velocity integral `\int_{-\infty}^{\infty} f(x) c(x)\,dx` vanishes identically by antisymmetry
of `(x, y) \mapsto \eta_\nu(|y - x|) f(x) f(y) (y - x)`.
Source correspondence: `eq:velocity` (`Candidate_voter_arxiv_version.tex:312-315`). -/
theorem continuousVelocity_integral_weighted_eq_zero {ν : ℝ} (_hν : 0 < ν) {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_supp : HasCompactSupport f) :
    ∫ x : ℝ, f x * continuousVelocity ν f x = 0 := by
  let K : ℝ × ℝ → ℝ := fun p ↦ interactionKernel ν |p.2 - p.1| * f p.1 * f p.2 * (p.2 - p.1)
  have hK_cont : Continuous K := by
    simp only [K, interactionKernel_def]
    fun_prop
  have hK_supp : HasCompactSupport K := by
    have hsub : tsupport K ⊆ tsupport f ×ˢ tsupport f := by
      refine closure_minimal ?_ ((isClosed_tsupport (f := f)).prod (isClosed_tsupport (f := f)))
      intro p hp
      simp only [K, Function.mem_support, ne_eq, mul_eq_zero, not_or] at hp
      exact ⟨subset_tsupport f hp.1.1.2, subset_tsupport f hp.1.2⟩
    exact (hf_supp.isCompact.prod hf_supp.isCompact).of_isClosed_subset isClosed_closure hsub
  have hK_int : Integrable K (volume.prod volume) :=
    hK_cont.integrable_of_hasCompactSupport hK_supp
  have h1 : (∫ x : ℝ, f x * continuousVelocity ν f x) = ∫ x : ℝ, ∫ y : ℝ, K (x, y) := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [continuousVelocity_def, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp [K]
    ring
  have h2 : (∫ x : ℝ, ∫ y : ℝ, K (x, y)) = ∫ y : ℝ, ∫ x : ℝ, K (x, y) :=
    integral_integral_swap (f := fun x y ↦ K (x, y)) hK_int
  have h3 : (∫ y : ℝ, ∫ x : ℝ, K (x, y)) = -(∫ x : ℝ, ∫ y : ℝ, K (x, y)) := by
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp [K]
    rw [abs_sub_comm]
    ring
  linarith

/-- Every uniform opinion density `f(x, t) = c` solves the continuous Hegselmann–Krause
conservation equation for every positive confidence radius `\nu > 0`: the velocity integrand is
continuous with compact support in `[x - \nu, x + \nu]` and odd around `x`, so `c(x, t) = 0`
everywhere.
Source correspondence: `eq:differential_integral_equation`
(`Candidate_voter_arxiv_version.tex:307-315`). -/
theorem isContinuousHkSolution_const {ν : ℝ} (hν : 0 < ν) (c : ℝ) :
    IsContinuousHkSolution ν (fun _ _ ↦ c) := by
  intro x t
  have hint : Integrable (fun y : ℝ ↦ interactionKernel ν |y - x| * c * (y - x)) volume := by
    have hcont : Continuous (fun y : ℝ ↦ interactionKernel ν |y - x| * c * (y - x)) := by
      have hη : Continuous (fun y : ℝ ↦ interactionKernel ν |y - x|) := by
        simp_rw [interactionKernel_def]
        fun_prop
      exact (hη.mul continuous_const).mul (continuous_id.sub continuous_const)
    have hsupp : HasCompactSupport (fun y : ℝ ↦ interactionKernel ν |y - x| * c * (y - x)) := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := x - ν) (b := x + ν))
        fun y hy ↦ ?_
      rw [Function.mem_support] at hy
      by_contra hnot
      have hge : ν ≤ |y - x| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
        rcases hnot with hlt | hgt
        · rw [abs_of_neg (by linarith)]
          linarith
        · rw [abs_of_pos (by linarith)]
          linarith
      have hzero : interactionKernel ν |y - x| = 0 := interactionKernel_eq_zero_of_le hν hge
      exact hy (by simp [hzero])
    exact hcont.integrable_of_hasCompactSupport hsupp
  have hvel : ∀ y : ℝ, continuousVelocity ν (fun _ ↦ c) y = 0 := by
    intro y
    rw [continuousVelocity_def]
    have hshift :
        (∫ z : ℝ, interactionKernel ν |z - y| * c * (z - y)) =
          ∫ u : ℝ, interactionKernel ν |u| * c * u :=
      MeasureTheory.integral_sub_right_eq_self
        (fun u : ℝ ↦ interactionKernel ν |u| * c * u) y
    have hodd :
        (∫ u : ℝ, interactionKernel ν |u| * c * u) =
          -(∫ u : ℝ, interactionKernel ν |u| * c * u) := by
      have hneg :
          (∫ u : ℝ, interactionKernel ν |-u| * c * (-u)) =
            ∫ u : ℝ, interactionKernel ν |u| * c * u :=
        MeasureTheory.integral_neg_eq_self (fun u : ℝ ↦ interactionKernel ν |u| * c * u) volume
      have hrew :
          (fun u : ℝ ↦ interactionKernel ν |-u| * c * (-u)) =
            fun u : ℝ ↦ -(interactionKernel ν |u| * c * u) := by
        ext u
        rw [abs_neg]
        ring
      rw [hrew, integral_neg] at hneg
      linarith
    linarith
  have hflux : (fun y ↦ continuousVelocity ν (fun _ ↦ c) y * c) = fun _ ↦ 0 := by
    ext y
    rw [hvel y, zero_mul]
  refine ⟨hint, 0, ?_, ?_⟩
  · rw [hflux]
    exact hasDerivAt_const x (0 : ℝ)
  · rw [neg_zero]
    exact hasDerivAt_const t c

/-- Non-vacuity of `IsContinuousHkSolution`: there exist a positive confidence radius `\nu > 0`
and a strictly positive smooth opinion density `f(x, t) > 0` solving the continuous
Hegselmann–Krause conservation equation everywhere on `\mathbb{R} \times \mathbb{R}`.
Source correspondence: `eq:differential_integral_equation`
(`Candidate_voter_arxiv_version.tex:307-315`). -/
theorem exists_isContinuousHkSolution_nondegenerate :
    ∃ (ν : ℝ) (f : ℝ → ℝ → ℝ),
      0 < ν ∧ (∀ x t, 0 < f x t) ∧ IsContinuousHkSolution ν f :=
  ⟨1, fun _ _ ↦ 1, zero_lt_one, fun _ _ ↦ zero_lt_one,
    isContinuousHkSolution_const zero_lt_one 1⟩

end Papers.arxiv_2505_03591
