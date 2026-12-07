module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Rubin, Sahil Loomba, Nick S.
   Jones, "Limits of message passing for node classification: How class-bottlenecks restrict
   signal-to-noise ratio", arXiv:2508.17822 (v1), https://arxiv.org/abs/2508.17822. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Poisson.Basic
public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.SparseGeodesic
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.SparseGeodesicCDF
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.WalkExpectation
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.WalkPatternBounds
import PaperLib.Probability.Distributions.PoissonInverseMoments
import Papers.arxiv_2508_17822.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Papers.arxiv_2508_17822.BoundaryLowerBounds
import Papers.arxiv_2508_17822.PoissonAndEnsembleHelpers
import TauCeti.Combinatorics.SimpleGraph.Measurable
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Poisson Moments, Geodesic Ensembles, and SBM Higher-Order Homophily

This module formalizes the random-graph ensemble, shifted Poisson inverse moment, and stochastic
block model (SBM) higher-order homophily analysis of Rubin, Loomba, and Jones, *Limits of message
passing for node classification: How class-bottlenecks restrict signal-to-noise ratio*
(`arXiv:2508.17822v1`), proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Shifted Poisson inverse moments (`theorem:poisson_transformation`,
   `theorem:general_poisson_transformation`)**: `poisson_inv_add_one_eq`, `poisson_inv_add_two_eq`,
   `poisson_inv_sqrt_add_one_bounds`, `poisson_inv_add_one_lt`, `poisson_inv_add_two_eq_sub`,
   `poisson_inv_add_two_nonneg`, `poisson_inv_add_one_pow_le`,
   `poisson_inv_add_one_pow_ge_inv_add_one`, `poisson_inv_add_one_pow_ge`,
   `poisson_inv_add_one_pow_abs_sub_le`, and `poisson_inv_add_one_pow_isBigO`
   from `PaperLib.Probability.Distributions.PoissonInverseMoments`.
2. **Exact geodesic decomposition & sparse-ensemble asymptotics (`eq:underover`,
   `lemma:underreaching`, `lemma:oversquashing`, `theorem:underreaching_oversquashing`)**:
   - `expect_pow_moorePenroseSymmAdj_eq_sum_edist` and
     `expect_pow_moorePenroseSymmAdj_diag_eq_sum_edist` (`eq:underover`),
   - `underreaching_cdf_approx`, `underreaching_cdf_exp_approx` (`lemma:underreaching`),
     `underreaching_exact_edist_approx`,
   - Unconditional restricted-integral boundary & subboundary bounds
     `setIntegral_pow_moorePenroseSymmAdj_boundary_card_inv_le`,
     `setIntegral_pow_moorePenroseSymmAdj_boundary_le`,
     `setIntegral_pow_moorePenroseSymmAdj_boundary_symm_card_inv_le`,
     `setIntegral_pow_moorePenroseSymmAdj_boundary_symm_le`, and
     `setIntegral_pow_moorePenroseSymmAdj_subboundary_le`,
   - Conditional boundary & subboundary bounds `condExp_pow_moorePenroseSymmAdj_boundary_le`
     (`lemma:oversquashing`), `condExp_pow_moorePenroseSymmAdj_boundary_symm_approx`,
     `condExp_pow_moorePenroseSymmAdj_subboundary_isBigO` (`theorem:underreaching_oversquashing`),
     and `expectedAdjMatrix_pow_lb_of_no_bottlenecks`,
   - Unconditional `r = 2` diagonal bound `expect_pow_moorePenroseSymmAdj_two_diag_le`
     (`eq:expect_adj2_lambda0`).

## Source correspondence

`main.tex`:
- `theorem:poisson_transformation`, `theorem:general_poisson_transformation` (`L2118–2207`),
- `eq:underover` (`L621–624`), `lemma:underreaching` (`L1280–1288`),
  `lemma:oversquashing` (`L1293–1300`), `theorem:underreaching_oversquashing` (`L627–641`),
- `eq:expect_adj2_lambda0` (`L1862–1868`).
- `SbmHomophily.lean` continues Section 3 (`theorem:sbm_higher_order_homophily`,
  `lemma:sbm_homophily`, `lemma:planted_partition_connectivity`).

## Formalization notes

See `README.md` (`## Formalization Notes`) for repairs to `eq:expected_l_homophily_approx` and
`lemma:sbm_homophily`.
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory SimpleGraph
open scoped BigOperators NNReal Topology unitInterval

namespace Papers.arxiv_2508_17822

/-! ### 1. Shifted Poisson Inverse Moments (`theorem:poisson_transformation`,
`theorem:general_poisson_transformation`) -/

section PoissonMoments

/-- Proposition `theorem:poisson_transformation` (`eq:poisson_moments_xplus1`): for `λ > 0` and
`X ~ Poisson(λ)`, `E[(X + 1)⁻¹] = (1 - exp (-λ)) / λ`. -/
theorem poisson_inv_add_one_eq {lam : ℝ≥0} (hlam : 0 < lam) :
    ∫ n : ℕ, ((n : ℝ) + 1)⁻¹ ∂poissonMeasure lam = (1 - Real.exp (-(lam : ℝ))) / (lam : ℝ) :=
  ProbabilityTheory.integral_inv_add_one_poissonMeasure hlam

/-- Proposition `theorem:poisson_transformation` (`eq:poisson_moments_xplus2`): for `λ > 0` and
`X ~ Poisson(λ)`, `E[(X + 2)⁻¹] = (λ - 1 + exp (-λ)) / λ ^ 2`. -/
theorem poisson_inv_add_two_eq {lam : ℝ≥0} (hlam : 0 < lam) :
    ∫ n : ℕ, ((n : ℝ) + 2)⁻¹ ∂poissonMeasure lam =
      ((lam : ℝ) - 1 + Real.exp (-(lam : ℝ))) / (lam : ℝ) ^ 2 :=
  ProbabilityTheory.integral_inv_add_two_poissonMeasure hlam

/-- Proposition `theorem:poisson_transformation` (`eq:poisson_moments_sqrtxplus1`): for `λ > 0`,
`√(1/λ - 1/(2λ²)) < E[(√(X + 1))⁻¹] < (√λ)⁻¹`. -/
theorem poisson_inv_sqrt_add_one_bounds {lam : ℝ≥0} (hlam : 0 < lam) :
    Real.sqrt (1 / (lam : ℝ) - 1 / (2 * (lam : ℝ) ^ 2)) <
        ∫ n : ℕ, (Real.sqrt ((n : ℝ) + 1))⁻¹ ∂poissonMeasure lam ∧
      ∫ n : ℕ, (Real.sqrt ((n : ℝ) + 1))⁻¹ ∂poissonMeasure lam < (Real.sqrt (lam : ℝ))⁻¹ :=
  ⟨ProbabilityTheory.sqrt_lt_integral_inv_sqrt_add_one_poissonMeasure hlam,
    ProbabilityTheory.integral_inv_sqrt_add_one_poissonMeasure_lt hlam⟩

/-- Upper bound `E[(X + 1)⁻¹] < λ⁻¹` for `λ > 0`. -/
theorem poisson_inv_add_one_lt {lam : ℝ≥0} (hlam : 0 < lam) :
    ∫ n : ℕ, ((n : ℝ) + 1)⁻¹ ∂poissonMeasure lam < (lam : ℝ)⁻¹ := by
  rw [poisson_inv_add_one_eq hlam, ← one_div]
  exact div_lt_div_of_pos_right (by linarith [Real.exp_pos (-(lam : ℝ))]) hlam

/-- Exact decomposition `E[(X + 2)⁻¹] = λ⁻¹ - λ⁻² (1 - exp (-λ))` used in `lemma:oversquashing`. -/
theorem poisson_inv_add_two_eq_sub {lam : ℝ≥0} (hlam : 0 < lam) :
    ∫ n : ℕ, ((n : ℝ) + 2)⁻¹ ∂poissonMeasure lam =
      (lam : ℝ)⁻¹ - (lam : ℝ)⁻¹ ^ 2 * (1 - Real.exp (-(lam : ℝ))) := by
  rw [poisson_inv_add_two_eq hlam]
  have hne : (lam : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hlam.ne'
  field_simp [hne]
  ring

/-- `0 ≤ E[(X + 2)⁻¹]` for any `lam : ℝ≥0`. -/
theorem poisson_inv_add_two_nonneg (lam : ℝ≥0) :
    0 ≤ ∫ n : ℕ, ((n : ℝ) + 2)⁻¹ ∂poissonMeasure lam :=
  integral_nonneg fun n ↦ by positivity

/-- Proposition `theorem:general_poisson_transformation` (`main.tex:2158–2163`): quantitative upper
bound `E[(X + 1)⁻ᵏ] ≤ λ⁻ᵏ + C λ⁻⁽ᵏ⁺¹⁾` for `lam ≥ Λ`. -/
theorem poisson_inv_add_one_pow_le (k : ℕ) (hk : 1 ≤ k) :
    ∃ C > 0, ∃ Λ > 0, ∀ lam : ℝ≥0, Λ ≤ (lam : ℝ) →
      ∫ n : ℕ, (((n : ℝ) + 1) ^ k)⁻¹ ∂poissonMeasure lam ≤
        (lam : ℝ)⁻¹ ^ k + C * (lam : ℝ)⁻¹ ^ (k + 1) :=
  ProbabilityTheory.exists_integral_inv_add_one_pow_poissonMeasure_le k hk

/-- Jensen lower bound for shifted Poisson inverse powers: `((λ + 1)⁻¹) ^ k ≤ E[(X + 1)⁻ᵏ]`. -/
theorem poisson_inv_add_one_pow_ge_inv_add_one (k : ℕ) (lam : ℝ≥0) :
    ((lam : ℝ) + 1)⁻¹ ^ k ≤ ∫ n : ℕ, (((n : ℝ) + 1) ^ k)⁻¹ ∂poissonMeasure lam := by
  have hnat_memLp : MemLp (fun n : ℕ ↦ (n : ℝ)) 2 (poissonMeasure lam) := by
    have hmap := TauCeti.Probability.memLp_id_map_cast_poissonMeasure lam 2
    exact (memLp_map_measure_iff (μ := poissonMeasure lam) (f := (Nat.cast : ℕ → ℝ))
      (g := id) hmap.aestronglyMeasurable (by fun_prop)).1 hmap
  have hsub_int : Integrable (fun n : ℕ ↦ (n : ℝ) - (lam : ℝ)) (poissonMeasure lam) :=
    (hnat_memLp.integrable one_le_two).sub (integrable_const _)
  let lb : ℕ → ℝ := fun n ↦
    ((1 + (lam : ℝ)) ^ k)⁻¹ - (k : ℝ) * ((1 + (lam : ℝ)) ^ (k + 1))⁻¹ * ((n : ℝ) - lam)
  have hlb_int : Integrable lb (poissonMeasure lam) :=
    (integrable_const _).sub (hsub_int.const_mul _)
  have hrb_int : Integrable (fun n : ℕ ↦ (((n : ℝ) + 1) ^ k)⁻¹) (poissonMeasure lam) :=
    ProbabilityTheory.integrable_inv_add_one_pow_poissonMeasure lam k
  have hpt : ∀ n : ℕ, lb n ≤ (((n : ℝ) + 1) ^ k)⁻¹ := fun n ↦ by
    simpa [lb, add_comm] using inv_add_one_pow_ge_tangent k lam.2 (Nat.cast_nonneg n)
  have hint := integral_mono hlb_int hrb_int hpt
  have hmean : ∫ n : ℕ, ((n : ℝ) - (lam : ℝ)) ∂poissonMeasure lam = 0 := by
    rw [integral_sub (hnat_memLp.integrable one_le_two) (integrable_const _),
      integral_const, probReal_univ, smul_eq_mul, one_mul,
      TauCeti.Probability.integral_natCast_poissonMeasure, sub_self]
  have hlb_eq : ∫ n : ℕ, lb n ∂poissonMeasure lam = ((1 + (lam : ℝ)) ^ k)⁻¹ := by
    dsimp [lb]
    rw [integral_sub (integrable_const _) (hsub_int.const_mul _),
      integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_const_mul, hmean, mul_zero, sub_zero]
  rw [hlb_eq, add_comm (1 : ℝ) (lam : ℝ), ← inv_pow] at hint
  exact hint

/-- Quantitative Jensen lower bound `λ⁻ᵏ - k λ⁻⁽ᵏ⁺¹⁾ ≤ E[(X + 1)⁻ᵏ]` for all `λ > 0`. -/
theorem poisson_inv_add_one_pow_ge (k : ℕ) {lam : ℝ≥0} (hlam : 0 < lam) :
    (lam : ℝ)⁻¹ ^ k - (k : ℝ) * (lam : ℝ)⁻¹ ^ (k + 1) ≤
      ∫ n : ℕ, (((n : ℝ) + 1) ^ k)⁻¹ ∂poissonMeasure lam := by
  have htan : 1 - (k : ℝ) * (lam : ℝ)⁻¹ ≤ ((1 + (lam : ℝ)⁻¹) ^ k)⁻¹ := by
    simpa using inv_add_one_pow_ge_tangent k le_rfl (inv_nonneg.mpr lam.2)
  have hmul := mul_le_mul_of_nonneg_left htan (pow_nonneg (inv_nonneg.mpr lam.2) k)
  have hne : (lam : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hlam.ne'
  calc
    (lam : ℝ)⁻¹ ^ k - (k : ℝ) * (lam : ℝ)⁻¹ ^ (k + 1)
        = (lam : ℝ)⁻¹ ^ k * (1 - (k : ℝ) * (lam : ℝ)⁻¹) := by rw [pow_succ]; ring
    _ ≤ (lam : ℝ)⁻¹ ^ k * ((1 + (lam : ℝ)⁻¹) ^ k)⁻¹ := hmul
    _ = ((lam : ℝ) + 1)⁻¹ ^ k := by
        rw [← inv_pow, ← mul_pow]
        congr 1
        field_simp [hne]
    _ ≤ ∫ n : ℕ, (((n : ℝ) + 1) ^ k)⁻¹ ∂poissonMeasure lam :=
        poisson_inv_add_one_pow_ge_inv_add_one k lam

/-- Two-sided quantitative form of Proposition `theorem:general_poisson_transformation`
(`main.tex:2158–2163`): `|E[(X + 1)⁻ᵏ] - λ⁻ᵏ| ≤ C λ⁻⁽ᵏ⁺¹⁾` for `lam ≥ Λ`. -/
theorem poisson_inv_add_one_pow_abs_sub_le (k : ℕ) (hk : 1 ≤ k) :
    ∃ C > 0, ∃ Λ > 0, ∀ lam : ℝ≥0, Λ ≤ (lam : ℝ) →
      |∫ n : ℕ, (((n : ℝ) + 1) ^ k)⁻¹ ∂poissonMeasure lam - (lam : ℝ)⁻¹ ^ k| ≤
        C * (lam : ℝ)⁻¹ ^ (k + 1) := by
  obtain ⟨C₀, hC₀, Λ₀, hΛ₀, hup⟩ := poisson_inv_add_one_pow_le k hk
  refine ⟨max C₀ k, lt_of_lt_of_le hC₀ (le_max_left _ _), Λ₀, hΛ₀, fun lam hlam ↦ ?_⟩
  have hlam_pos : 0 < lam := NNReal.coe_pos.mp (hΛ₀.trans_le hlam)
  have h1 := hup lam hlam
  have h2 := poisson_inv_add_one_pow_ge k hlam_pos
  have hk_le : (k : ℝ) * (lam : ℝ)⁻¹ ^ (k + 1) ≤ max C₀ k * (lam : ℝ)⁻¹ ^ (k + 1) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hC₀_le : C₀ * (lam : ℝ)⁻¹ ^ (k + 1) ≤ max C₀ k * (lam : ℝ)⁻¹ ^ (k + 1) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  rw [abs_le]
  constructor <;> linarith

/-- Proposition `theorem:general_poisson_transformation` (`main.tex:2158–2163`): two-sided
asymptotic `E[(X + 1)⁻ᵏ] = λ⁻ᵏ + O(λ^{-(k+1)})` as `λ → ∞`. -/
theorem poisson_inv_add_one_pow_isBigO (k : ℕ) (hk : 1 ≤ k) :
    (fun lam : ℝ ↦
        (∫ n : ℕ, (((n : ℝ) + 1) ^ k)⁻¹ ∂poissonMeasure lam.toNNReal) - lam⁻¹ ^ k) =O[atTop]
      fun lam : ℝ ↦ lam⁻¹ ^ (k + 1) := by
  obtain ⟨C, _, Λ, _, hbound⟩ := poisson_inv_add_one_pow_abs_sub_le k hk
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (max Λ 0)] with lam hlam
  have hlam0 : 0 ≤ lam := (le_max_right _ _).trans hlam
  have hcoe : (lam.toNNReal : ℝ) = lam := Real.coe_toNNReal lam hlam0
  have hle := hbound lam.toNNReal (by rw [hcoe]; exact (le_max_left _ _).trans hlam)
  rw [hcoe] at hle
  have hnn : 0 ≤ lam⁻¹ ^ (k + 1) := by positivity
  simpa only [Real.norm_eq_abs, abs_of_nonneg hnn] using hle

end PoissonMoments

/-! ### 2. Geodesic Decomposition, Underreaching, and Oversquashing (`eq:underover`,
`lemma:underreaching`, `lemma:oversquashing`, `theorem:underreaching_oversquashing`) -/

section SparseEnsembles

/-- Equation `eq:underover` (`main.tex:621–624`): exact geodesic-length partition of
`E[(Â_sym ^ r)_{ij}]` for `i ≠ j` under `SimpleGraph.inhomogeneousRandomMeasure V p`. -/
theorem expect_pow_moorePenroseSymmAdj_eq_sum_edist {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) {i j : V} (hij : i ≠ j) (r : ℕ) :
    ∫ G, (G.moorePenroseSymmAdj ^ r) i j ∂(inhomogeneousRandomMeasure V p) =
      ∑ t ∈ Finset.Icc 1 r,
        (inhomogeneousRandomMeasure V p).real {G : SimpleGraph V | G.edist i j = (t : ℕ∞)} *
          ∫ G, (G.moorePenroseSymmAdj ^ r) i j
            ∂((inhomogeneousRandomMeasure V p)[|
              {G : SimpleGraph V | G.edist i j = (t : ℕ∞)}]) :=
  SimpleGraph.integral_pow_moorePenroseSymmAdj_eq_sum_edist p hij r

/-- Diagonal (`i = j`) geodesic-length partition including `t = 0` for
`E[(Â_sym ^ r)_{ii}]`. -/
theorem expect_pow_moorePenroseSymmAdj_diag_eq_sum_edist {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) (i : V) (r : ℕ) :
    ∫ G, (G.moorePenroseSymmAdj ^ r) i i ∂(inhomogeneousRandomMeasure V p) =
      ∑ t ∈ Finset.range (r + 1),
        (inhomogeneousRandomMeasure V p).real {G : SimpleGraph V | G.edist i i = (t : ℕ∞)} *
          ∫ G, (G.moorePenroseSymmAdj ^ r) i i
            ∂((inhomogeneousRandomMeasure V p)[|
              {G : SimpleGraph V | G.edist i i = (t : ℕ∞)}]) :=
  SimpleGraph.integral_pow_moorePenroseSymmAdj_eq_sum_edist_range p i i r

private lemma expectedMeanDegree_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) : 0 ≤ expectedMeanDegree (p) := by
  rw [expectedMeanDegree_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun i _ ↦ expectedDegreeVec_nonneg p i)

private lemma pathExpectedEdgeProd_nonneg {V : Type*} [DecidableEq V]
    (p : Sym2 V → unitInterval) {i j : V} {m : ℕ} (f : Fin m → V) :
    0 ≤ pathExpectedEdgeProd p (i := i) (j := j) f := by
  rw [pathExpectedEdgeProd_def]
  exact Finset.prod_nonneg fun l _ ↦ expectedAdjMatrix_nonneg p _ _

/-- Diagonal damping matrix `D̄⁻¹ - D̄⁻² (I - exp(-D̄))` whose `k`-th diagonal entry equals
`E[(D_k + 2)⁻¹]` whenever `0 < E[d_k]`. -/
noncomputable def dampedInvDegMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) : Matrix V V ℝ :=
  Matrix.diagonal fun k : V ↦
    (expectedDegreeVec p k)⁻¹ -
      (expectedDegreeVec p k)⁻¹ ^ 2 * (1 - Real.exp (-expectedDegreeVec p k))

theorem dampedInvDegMatrix_def {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) :
    dampedInvDegMatrix p =
      Matrix.diagonal fun k : V ↦
        (expectedDegreeVec p k)⁻¹ -
          (expectedDegreeVec p k)⁻¹ ^ 2 * (1 - Real.exp (-expectedDegreeVec p k)) := by
  unfold dampedInvDegMatrix
  rfl

@[simp]
theorem dampedInvDegMatrix_apply_self {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) (k : V) :
    dampedInvDegMatrix p k k =
      (expectedDegreeVec p k)⁻¹ -
        (expectedDegreeVec p k)⁻¹ ^ 2 * (1 - Real.exp (-expectedDegreeVec p k)) := by
  simp [dampedInvDegMatrix_def]

@[simp]
theorem dampedInvDegMatrix_apply_of_ne {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) {u v : V} (h : u ≠ v) :
    dampedInvDegMatrix p u v = 0 := by
  simp [dampedInvDegMatrix_def, h]

theorem dampedInvDegMatrix_apply_eq_poisson {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) {k : V} (hk : 0 < expectedDegreeVec p k) :
    dampedInvDegMatrix p k k =
      ∫ x : ℕ, ((x : ℝ) + 2)⁻¹ ∂poissonMeasure (expectedDegreeVec p k).toNNReal := by
  have hk_nn : 0 < (expectedDegreeVec p k).toNNReal := Real.toNNReal_pos.mpr hk
  have hcoe : ((expectedDegreeVec p k).toNNReal : ℝ) = expectedDegreeVec p k :=
    Real.coe_toNNReal _ hk.le
  rw [dampedInvDegMatrix_apply_self, poisson_inv_add_two_eq_sub hk_nn, hcoe]

theorem dampedInvDegMatrix_diag_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) (k : V) :
    0 ≤ dampedInvDegMatrix p k k := by
  by_cases hk : 0 < expectedDegreeVec p k
  · rw [dampedInvDegMatrix_apply_eq_poisson p hk]
    exact poisson_inv_add_two_nonneg _
  · have h0 : expectedDegreeVec p k = 0 :=
      le_antisymm (not_lt.mp hk) (expectedDegreeVec_nonneg p k)
    simp [dampedInvDegMatrix_apply_self, h0]

theorem dampedInvDegMatrix_diag_le_inv {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) (k : V) :
    dampedInvDegMatrix p k k ≤ (expectedDegreeVec p k)⁻¹ := by
  rw [dampedInvDegMatrix_apply_self]
  have hexp : 0 ≤ 1 - Real.exp (-expectedDegreeVec p k) := by
    have hle : Real.exp (-expectedDegreeVec p k) ≤ Real.exp 0 :=
      Real.exp_le_exp.mpr (neg_nonpos.mpr (expectedDegreeVec_nonneg p k))
    linarith [Real.exp_zero]
  have hsq : 0 ≤ (expectedDegreeVec p k)⁻¹ ^ 2 * (1 - Real.exp (-expectedDegreeVec p k)) :=
    mul_nonneg (sq_nonneg _) hexp
  linarith

private lemma expectedAdj_mul_diagPow_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) (D : Matrix V V ℝ) (hD_diag : ∀ u v : V, u ≠ v → D u v = 0)
    (j : V) :
    ∀ (m : ℕ) (i : V),
      (expectedAdjMatrix p * (D * expectedAdjMatrix p) ^ m) i j =
        ∑ f : Fin m → V,
          (∏ s : Fin m, D (f s) (f s)) * pathExpectedEdgeProd p (i := i) (j := j) f
  | 0, i => by
      simp only [pow_zero, Matrix.mul_one]
      rw [Finset.univ_unique, Finset.sum_singleton]
      simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, pathExpectedEdgeProd_def]
      rw [Fin.prod_univ_one]
      rw [Fin.castSucc_zero, pathVertices_zero]
      have hs : (0 : Fin 1).succ = Fin.last 1 := rfl
      rw [hs, pathVertices_last]
  | m + 1, i => by
      have hsplit :
          (expectedAdjMatrix p * (D * expectedAdjMatrix p) ^ (m + 1)) i j =
            ∑ u : V, expectedAdjMatrix p i u *
              (D u u * (expectedAdjMatrix p * (D * expectedAdjMatrix p) ^ m) u j) := by
        rw [pow_succ', ← Matrix.mul_assoc, ← Matrix.mul_assoc (expectedAdjMatrix p) D
          (expectedAdjMatrix p), Matrix.mul_assoc (expectedAdjMatrix p * D) (expectedAdjMatrix p)
          ((D * expectedAdjMatrix p) ^ m), Matrix.mul_apply]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Matrix.mul_apply (M := expectedAdjMatrix p) (N := D), Finset.sum_eq_single u
          (fun v _ hv ↦ by rw [hD_diag v u hv, mul_zero])
          (fun h ↦ absurd (Finset.mem_univ u) h), mul_assoc]
      rw [hsplit]
      simp_rw [expectedAdj_mul_diagPow_eq_sum p D hD_diag j m]
      calc
        ∑ u : V, expectedAdjMatrix p i u *
            (D u u * ∑ f : Fin m → V, (∏ s : Fin m, D (f s) (f s)) *
              pathExpectedEdgeProd p (i := u) (j := j) f)
            = ∑ u : V, ∑ f : Fin m → V,
                D u u * (∏ s : Fin m, D (f s) (f s)) *
                  (expectedAdjMatrix p i u *
                    pathExpectedEdgeProd p (i := u) (j := j) f) := by
              refine Finset.sum_congr rfl fun u _ ↦ ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun f _ ↦ ?_
              ring
        _ = ∑ q : V × (Fin m → V),
              D q.1 q.1 * (∏ s : Fin m, D (q.2 s) (q.2 s)) *
                (expectedAdjMatrix p i q.1 *
                  pathExpectedEdgeProd p (i := q.1) (j := j) q.2) := by
              rw [Fintype.sum_prod_type]
        _ = ∑ f : Fin (m + 1) → V,
              (∏ s : Fin (m + 1), D (f s) (f s)) *
                pathExpectedEdgeProd p (i := i) (j := j) f := by
              refine Finset.sum_bij (fun (q : V × (Fin m → V)) _ ↦ Fin.cons q.1 q.2)
                (fun _ _ ↦ Finset.mem_univ _)
                (fun q₁ q₂ _ _ h ↦ Prod.ext (by simpa using congrArg (· 0) h)
                  (funext fun s ↦ by simpa using congrArg (· s.succ) h))
                (fun f _ ↦ ⟨(f 0, fun s ↦ f s.succ), Finset.mem_univ _, Fin.cons_self_tail f⟩)
                (fun q _ ↦ ?_)
              congr 1
              · rw [Fin.prod_univ_succ]; simp
              · rw [pathExpectedEdgeProd_def, pathExpectedEdgeProd_def]
                conv_rhs => rw [Fin.prod_univ_succ]
                congr 1
                · change expectedAdjMatrix p i q.1 =
                    expectedAdjMatrix p (pathVertices i j (Fin.cons q.1 q.2) 0)
                      (pathVertices i j (Fin.cons q.1 q.2) (0 : Fin (m + 2)).succ)
                  rw [pathVertices_zero, show (0 : Fin (m + 2)).succ =
                    (0 : Fin (m + 1)).castSucc.succ from rfl, pathVertices_inner, Fin.cons_zero]
                · refine Finset.prod_congr rfl fun l _ ↦ ?_
                  have hpv : ∀ t : Fin (m + 2),
                      pathVertices q.1 j q.2 t = pathVertices i j (Fin.cons q.1 q.2) t.succ := by
                    intro t
                    refine Fin.cases ?_ (fun r ↦ ?_) t
                    · rw [pathVertices_zero,
                        show (0 : Fin (m + 2)).succ = (0 : Fin (m + 1)).castSucc.succ from rfl,
                        pathVertices_inner, Fin.cons_zero]
                    · refine Fin.lastCases ?_ (fun s ↦ ?_) r
                      · rw [show (Fin.last m).succ = Fin.last (m + 1) from rfl,
                          pathVertices_last,
                          show (Fin.last (m + 1)).succ = Fin.last (m + 2) from rfl,
                          pathVertices_last]
                      · rw [pathVertices_inner,
                          show s.castSucc.succ.succ = s.succ.castSucc.succ from rfl,
                          pathVertices_inner, Fin.cons_succ]
                  rw [hpv l.castSucc, hpv l.succ]
                  rfl

private lemma prod_damped_pathExpectedEdgeProd_eq_pow {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) (D : Matrix V V ℝ) (hD_diag : ∀ u v : V, u ≠ v → D u v = 0)
    (i j : V) (m : ℕ) :
    (expectedInvSqrtDegMatrix p * expectedAdjMatrix p *
        (D * expectedAdjMatrix p) ^ m * expectedInvSqrtDegMatrix p) i j =
      (Real.sqrt (expectedDegreeVec p i))⁻¹ * (Real.sqrt (expectedDegreeVec p j))⁻¹ *
        ∑ f : Fin m → V,
          (∏ s : Fin m, D (f s) (f s)) * pathExpectedEdgeProd p (i := i) (j := j) f := by
  have hmul :
      (expectedInvSqrtDegMatrix p * expectedAdjMatrix p *
          (D * expectedAdjMatrix p) ^ m * expectedInvSqrtDegMatrix p) i j =
        (Real.sqrt (expectedDegreeVec p i))⁻¹ * (Real.sqrt (expectedDegreeVec p j))⁻¹ *
          ((expectedAdjMatrix p * (D * expectedAdjMatrix p) ^ m) i j) := by
    rw [Matrix.mul_assoc (expectedInvSqrtDegMatrix p) _ _,
      Matrix.mul_assoc (expectedInvSqrtDegMatrix p) _ _,
      expectedInvSqrtDegMatrix_def, Matrix.diagonal_mul, Matrix.mul_diagonal]
    ring
  rw [hmul, expectedAdj_mul_diagPow_eq_sum p D hD_diag j m i]

private lemma damped_pow_le_symmNorm {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) {i j : V} {r : ℕ} (hr : 1 ≤ r) :
    (expectedInvSqrtDegMatrix p * expectedAdjMatrix p *
        (dampedInvDegMatrix p * expectedAdjMatrix p) ^ (r - 1) *
        expectedInvSqrtDegMatrix p) i j ≤
      (expectedSymmNormAdjMatrix p ^ r) i j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [Nat.add_sub_cancel, ← pow_expectedSymmNormAdjMatrix_eq p (Nat.le_add_left 1 m),
    Nat.add_sub_cancel, prod_damped_pathExpectedEdgeProd_eq_pow p (dampedInvDegMatrix p)
      (fun u v huv ↦ dampedInvDegMatrix_apply_of_ne p huv) i j m,
    prod_damped_pathExpectedEdgeProd_eq_pow p (expectedInvDegMatrix p)
      (fun u v huv ↦ expectedInvDegMatrix_apply_of_ne p huv) i j m]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun f _ ↦ ?_)
    (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (inv_nonneg.mpr (Real.sqrt_nonneg _)))
  refine mul_le_mul_of_nonneg_right ?_ (pathExpectedEdgeProd_nonneg p f)
  exact Finset.prod_le_prod₀ (fun s _ ↦ dampedInvDegMatrix_diag_nonneg p (f s)) fun s _ ↦
    (dampedInvDegMatrix_diag_le_inv p (f s)).trans_eq (expectedInvDegMatrix_apply_self p (f s)).symm

private lemma one_add_pow_le_one_add (k : ℕ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (1 + u) ^ k ≤ 1 + ((2 : ℝ) ^ k - 1) * u := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hsq : u ^ 2 ≤ u := by nlinarith
      have hle : ((2 : ℝ) ^ k - 1) * u ^ 2 ≤ ((2 : ℝ) ^ k - 1) * u :=
        mul_le_mul_of_nonneg_left hsq (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))
      calc
        (1 + u) ^ (k + 1) = (1 + u) ^ k * (1 + u) := pow_succ _ k
        _ ≤ (1 + ((2 : ℝ) ^ k - 1) * u) * (1 + u) := mul_le_mul_of_nonneg_right ih (by linarith)
        _ = 1 + (2 : ℝ) ^ k * u + ((2 : ℝ) ^ k - 1) * u ^ 2 := by ring
        _ ≤ 1 + ((2 : ℝ) ^ (k + 1) - 1) * u := by rw [pow_succ (2 : ℝ) k]; linarith

private lemma inv_one_sub_pow_le (k : ℕ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) :
    ((1 - δ)⁻¹) ^ k ≤ 1 + (2 : ℝ) ^ (k + 1) * δ := by
  have h1δ : 0 < 1 - δ := by linarith
  have hinv : (1 - δ)⁻¹ ≤ 1 + 2 * δ := by rw [inv_le_iff_one_le_mul₀ h1δ]; nlinarith
  have hpow := pow_le_pow_left₀ (inv_nonneg.mpr h1δ.le) hinv k
  have h2 := one_add_pow_le_one_add k (by linarith : 0 ≤ 2 * δ) (by linarith : 2 * δ ≤ 1)
  have hcoeff : ((2 : ℝ) ^ k - 1) * (2 * δ) ≤ (2 : ℝ) ^ (k + 1) * δ := by
    rw [pow_succ]; nlinarith
  linarith

private lemma damped_pow_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) (m : ℕ) (i j : V) :
    0 ≤ (expectedInvSqrtDegMatrix p * expectedAdjMatrix p *
        (dampedInvDegMatrix p * expectedAdjMatrix p) ^ m * expectedInvSqrtDegMatrix p) i j := by
  rw [prod_damped_pathExpectedEdgeProd_eq_pow p (dampedInvDegMatrix p)
    (fun u v huv ↦ dampedInvDegMatrix_apply_of_ne p huv) i j m]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun f _ ↦
    mul_nonneg (Finset.prod_nonneg fun s _ ↦ dampedInvDegMatrix_diag_nonneg p (f s))
      (pathExpectedEdgeProd_nonneg p f))

private lemma tendsto_card_mul_abs_zero_of_isLittleO {V : ℕ → Type*} [∀ n, Fintype (V n)]
    (hcard : Tendsto (fun n ↦ (Fintype.card (V n) : ℝ)) atTop atTop) {η : ℕ → ℝ}
    (hη : η =o[atTop] fun n ↦ (Fintype.card (V n) : ℝ)⁻¹) :
    Tendsto (fun n ↦ (Fintype.card (V n) : ℝ) * |η n|) atTop (𝓝 0) := by
  have hcard_pos : ∀ᶠ n in atTop, (0 : ℝ) < (Fintype.card (V n) : ℝ) :=
    hcard.eventually_gt_atTop 0
  have hmul := (Asymptotics.isBigO_refl (fun n ↦ (Fintype.card (V n) : ℝ)) atTop).mul_isLittleO
    hη.norm_left
  have hinv : (fun n ↦ (Fintype.card (V n) : ℝ) * (Fintype.card (V n) : ℝ)⁻¹) =ᶠ[atTop]
      fun _ ↦ (1 : ℝ) := hcard_pos.mono fun n hn ↦ mul_inv_cancel₀ hn.ne'
  have ho : (fun n ↦ (Fintype.card (V n) : ℝ) * |η n|) =o[atTop] fun _ ↦ (1 : ℝ) :=
    hmul.congr' (Eventually.of_forall fun n ↦ by simp [Real.norm_eq_abs]) hinv
  simpa [Asymptotics.isLittleO_one_iff] using ho

private lemma eventually_pow_le_card_of_isLittleO {V : ℕ → Type*} [∀ n, Fintype (V n)]
    [∀ n, DecidableEq (V n)] {p : ∀ n, Sym2 (V n) → unitInterval} {r : ℕ}
    (hdeg : (fun n ↦ (max 1 (expectedMeanDegree (p n))) ^ (2 * r)) =o[atTop]
      fun n ↦ (Fintype.card (V n) : ℝ)) :
    ∀ᶠ n in atTop, (max 1 (expectedMeanDegree (p n))) ^ (2 * r) ≤ (Fintype.card (V n) : ℝ) :=
  (hdeg.bound zero_lt_one).mono fun n hn ↦ by
    have h0 : 0 ≤ (max 1 (expectedMeanDegree (p n))) ^ (2 * r) :=
      pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _
    simpa [one_mul, Real.norm_of_nonneg h0, Real.norm_of_nonneg (Nat.cast_nonneg _)] using hn

private lemma matrix_pow_apply_le_of_entry_le {V : Type*} [Fintype V] [DecidableEq V]
    {M N : Matrix V V ℝ} {α : ℝ} (hα : 0 ≤ α)
    (hM : ∀ u v, 0 ≤ M u v) (hN : ∀ u v, 0 ≤ N u v) (hle : ∀ u v, M u v ≤ α * N u v) :
    ∀ (k : ℕ) (u v : V),
      0 ≤ (M ^ k) u v ∧ 0 ≤ (N ^ k) u v ∧ (M ^ k) u v ≤ α ^ k * (N ^ k) u v
  | 0, u, v => by by_cases h : u = v <;> simp [h]
  | k + 1, u, v => by
      have ih := fun w ↦ matrix_pow_apply_le_of_entry_le hα hM hN hle k u w
      rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
      refine ⟨Finset.sum_nonneg fun w _ ↦ mul_nonneg (ih w).1 (hM w v),
        Finset.sum_nonneg fun w _ ↦ mul_nonneg (ih w).2.1 (hN w v),
        Finset.sum_le_sum fun w _ ↦ ?_⟩
      exact (mul_le_mul (ih w).2.2 (hle w v) (hM w v)
        (mul_nonneg (pow_nonneg hα k) (ih w).2.1)).trans_eq (by rw [pow_succ]; ring)

private lemma pow_expectedSymmNormAdjMatrix_le_pow_mul {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) {c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    (hdeg : ∀ u : V, c * d ≤ expectedDegreeVec p u) (r : ℕ) (i j : V) :
    0 ≤ (expectedSymmNormAdjMatrix p ^ r) i j ∧
      (expectedSymmNormAdjMatrix p ^ r) i j ≤
        c⁻¹ ^ r * d⁻¹ ^ r * (expectedAdjMatrix p ^ r) i j := by
  have hM : ∀ u v : V, 0 ≤ expectedSymmNormAdjMatrix p u v := fun u v ↦ by
    rw [expectedSymmNormAdjMatrix_apply]
    exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
      (expectedAdjMatrix_nonneg p u v)) (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hle : ∀ u v : V,
      expectedSymmNormAdjMatrix p u v ≤ (c * d)⁻¹ * expectedAdjMatrix p u v := fun u v ↦ by
    rw [expectedSymmNormAdjMatrix_apply]
    have hsqrt : ∀ w : V, (Real.sqrt (expectedDegreeVec p w))⁻¹ ≤ (Real.sqrt (c * d))⁻¹ :=
      fun w ↦ inv_anti₀ (Real.sqrt_pos.mpr (mul_pos hc hd)) (Real.sqrt_le_sqrt (hdeg w))
    have hmul := mul_le_mul (mul_le_mul (hsqrt u) le_rfl (expectedAdjMatrix_nonneg p u v)
      (inv_nonneg.mpr (Real.sqrt_nonneg _))) (hsqrt v) (inv_nonneg.mpr (Real.sqrt_nonneg _))
      (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (expectedAdjMatrix_nonneg p u v))
    refine hmul.trans_eq ?_
    have hinv_sq : (Real.sqrt (c * d))⁻¹ * (Real.sqrt (c * d))⁻¹ = (c * d)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (mul_pos hc hd).le]
    rw [mul_assoc, mul_comm (expectedAdjMatrix p u v), ← mul_assoc, hinv_sq]
  have hpow := matrix_pow_apply_le_of_entry_le (inv_nonneg.mpr (mul_pos hc hd).le) hM
    (expectedAdjMatrix_nonneg p) hle r i j
  exact ⟨hpow.1, hpow.2.2.trans_eq (by rw [mul_inv, mul_pow])⟩

/-- Lemma `lemma:underreaching` & Theorem `theorem:underreaching_oversquashing` (part 1, CDF):
along any sparse ensemble `IsSparseEnsemble V p`, if `(max 1 ⟨d⟩)^{2s} = o(n)` then for every
`1 ≤ s`, `P(λ_{ij} ≤ s)` matches `∑_{t=1}^s [E[A]^t]_{ij}` uniformly up to `o(1 / n)`. -/
theorem underreaching_cdf_approx {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    {p : ∀ n, Sym2 (V n) → unitInterval} {s : ℕ} (hs1 : 1 ≤ s) (hsp : IsSparseEnsemble V p)
    (hdeg : (fun n ↦ (max 1 (expectedMeanDegree (p n))) ^ (2 * s)) =o[atTop]
      fun n ↦ (Fintype.card (V n) : ℝ)) :
    ∃ η : ℕ → ℝ,
      (η =o[atTop] fun n ↦ (Fintype.card (V n) : ℝ)⁻¹) ∧
      ∀ᶠ n in atTop, ∀ i j : V n, i ≠ j →
        |(inhomogeneousRandomMeasure (V n) (p n)).real
            {G : SimpleGraph (V n) | G.edist i j ≤ (s : ℕ∞)} -
          ∑ t ∈ Finset.Icc 1 s, (expectedAdjMatrix (p n) ^ t) i j| ≤ η n :=
  SimpleGraph.sparse_geodesic_cdf_approx hs1 hsp hdeg

/-- Exponential CDF form of `lemma:underreaching` (`main.tex:1751`): along `IsSparseEnsemble V p`
with `(max 1 ⟨d⟩)^{2s} = o(n)`, `P(λ_{ij} ≤ s)` matches
`1 - exp (-∑_{t=1}^s [E[A]^t]_{ij})` uniformly over `i ≠ j` up to `o(1 / n)`. -/
theorem underreaching_cdf_exp_approx {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    {p : ∀ n, Sym2 (V n) → unitInterval} {s : ℕ} (hs1 : 1 ≤ s) (hsp : IsSparseEnsemble V p)
    (hdeg : (fun n ↦ (max 1 (expectedMeanDegree (p n))) ^ (2 * s)) =o[atTop]
      fun n ↦ (Fintype.card (V n) : ℝ)) :
    ∃ η : ℕ → ℝ,
      (η =o[atTop] fun n ↦ (Fintype.card (V n) : ℝ)⁻¹) ∧
      ∀ᶠ n in atTop, ∀ i j : V n, i ≠ j →
        |(inhomogeneousRandomMeasure (V n) (p n)).real
            {G : SimpleGraph (V n) | G.edist i j ≤ (s : ℕ∞)} -
          (1 - Real.exp
            (-(∑ t ∈ Finset.Icc 1 s, (expectedAdjMatrix (p n) ^ t) i j)))| ≤ η n :=
  SimpleGraph.sparse_geodesic_cdf_exp_approx hs1 hsp hdeg

/-- Theorem `theorem:underreaching_oversquashing` (part 1,
`eq:underreachingoversquashing_underreaching`): for `1 ≤ r`, `P(λ_{ij} = r)` matches
`[E[A]^r]_{ij}` uniformly over `i ≠ j` up to `o(1 / n)`. -/
theorem underreaching_exact_edist_approx {V : ℕ → Type*} [∀ n, Fintype (V n)]
    [∀ n, DecidableEq (V n)] {p : ∀ n, Sym2 (V n) → unitInterval} {r : ℕ} (hr : 1 ≤ r)
    (hsp : IsSparseEnsemble V p)
    (hdeg : (fun n ↦ (max 1 (expectedMeanDegree (p n))) ^ (2 * r)) =o[atTop]
      fun n ↦ (Fintype.card (V n) : ℝ)) :
    ∃ η : ℕ → ℝ,
      (η =o[atTop] fun n ↦ (Fintype.card (V n) : ℝ)⁻¹) ∧
      ∀ᶠ n in atTop, ∀ i j : V n, i ≠ j →
        |(inhomogeneousRandomMeasure (V n) (p n)).real
            {G : SimpleGraph (V n) | G.edist i j = (r : ℕ∞)} -
          (expectedAdjMatrix (p n) ^ r) i j| ≤ η n := by
  obtain ⟨ηr, hηr_o, hηr_ev⟩ := underreaching_cdf_approx hr hsp hdeg
  rcases Nat.eq_or_lt_of_le hr with rfl | hgt
  · refine ⟨ηr, hηr_o, hηr_ev.mono fun n hn i j hij ↦ ?_⟩
    have hset : {G : SimpleGraph (V n) | G.edist i j = ((1 : ℕ) : ℕ∞)} =
        {G : SimpleGraph (V n) | G.edist i j ≤ ((1 : ℕ) : ℕ∞)} := by
      ext G
      refine ⟨fun h ↦ h.le, fun h ↦ le_antisymm h (Order.one_le_iff_pos.mpr ?_)⟩
      exact pos_iff_ne_zero.mpr fun h0 ↦ hij (SimpleGraph.edist_eq_zero_iff.mp h0)
    rw [hset]
    simpa using hn i j hij
  · have hdeg_prev : (fun n ↦ (max 1 (expectedMeanDegree (p n))) ^ (2 * (r - 1))) =o[atTop]
        fun n ↦ (Fintype.card (V n) : ℝ) := by
      refine Asymptotics.IsBigO.trans_isLittleO (Asymptotics.IsBigO.of_bound 1
        (Eventually.of_forall fun n ↦ ?_)) hdeg
      rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      exact pow_le_pow_right₀ (le_max_left 1 _) (by omega)
    obtain ⟨ηp, hηp_o, hηp_ev⟩ :=
      underreaching_cdf_approx (by omega : 1 ≤ r - 1) hsp hdeg_prev
    refine ⟨fun n ↦ ηr n + ηp n, hηr_o.add hηp_o, ?_⟩
    filter_upwards [hηr_ev, hηp_ev] with n hnr hnp i j hij
    let μ := inhomogeneousRandomMeasure (V n) (p n)
    let A : Set (SimpleGraph (V n)) := {G | G.edist i j ≤ ((r - 1 : ℕ) : ℕ∞)}
    let B : Set (SimpleGraph (V n)) := {G | G.edist i j = (r : ℕ∞)}
    let C : Set (SimpleGraph (V n)) := {G | G.edist i j ≤ (r : ℕ∞)}
    have hAB_disj : Disjoint A B := Set.disjoint_left.mpr fun G hA hB ↦ by
      simp only [A, B, Set.mem_ofPred_eq] at hA hB
      rw [hB] at hA; exact absurd (Nat.cast_le.mp hA) (by omega)
    have hC_eq : C = A ∪ B := by
      ext G; simp only [Set.mem_ofPred_eq, Set.mem_union, A, B, C]
      refine ⟨fun hle ↦ (eq_or_lt_of_le hle).elim Or.inr fun hlt ↦ Or.inl ?_, ?_⟩
      · have hnt : G.edist i j ≠ ⊤ := ne_top_of_lt hlt
        rw [← ENat.natCast_toNat hnt] at hlt ⊢
        exact Nat.cast_le.mpr (Nat.le_pred_of_lt (Nat.cast_lt.mp hlt))
      · rintro (hA | hB)
        · exact hA.trans (Nat.cast_le.mpr (Nat.sub_le r 1))
        · exact hB.le
    have hmeas_C : μ.real B = μ.real C - μ.real A := by
      have hadd := measureReal_union (μ := μ) hAB_disj (Set.toFinite B).measurableSet
      rw [← hC_eq] at hadd; linarith
    have hIcc : Finset.Icc 1 r = insert r (Finset.Icc 1 (r - 1)) := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hmat : (expectedAdjMatrix (p n) ^ r) i j =
        (∑ t ∈ Finset.Icc 1 r, (expectedAdjMatrix (p n) ^ t) i j) -
          (∑ t ∈ Finset.Icc 1 (r - 1), (expectedAdjMatrix (p n) ^ t) i j) := by
      rw [hIcc, Finset.sum_insert (by simp; omega)]; ring
    have hcomb : μ.real B - (expectedAdjMatrix (p n) ^ r) i j =
        (μ.real C - ∑ t ∈ Finset.Icc 1 r, (expectedAdjMatrix (p n) ^ t) i j) -
          (μ.real A - ∑ t ∈ Finset.Icc 1 (r - 1), (expectedAdjMatrix (p n) ^ t) i j) := by
      rw [hmeas_C, hmat]; ring
    change |μ.real B - (expectedAdjMatrix (p n) ^ r) i j| ≤ ηr n + ηp n
    rw [hcomb]
    exact (abs_sub _ _).trans (add_le_add (hnr i j hij) (hnp i j hij))

private lemma extExpectedDeg_ge_one_sub_mul_of_sparse {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) {C c₁ δ : ℝ} (hC : 0 < C) (hc₁ : 0 < c₁)
    (hcard_pos : 0 < Fintype.card V)
    (hA_le : ∀ u v : V, expectedAdjMatrix p u v ≤ C * expectedMeanDegree p / (Fintype.card V : ℝ))
    (hdeg_lb : ∀ u : V, c₁ * expectedMeanDegree p ≤ expectedDegreeVec p u)
    {M : ℕ} (hδ : δ = (M : ℝ) * C / (c₁ * (Fintype.card V : ℝ)))
    {U : Finset V} (hU : U.card ≤ M) {u : V} (hu : u ∈ U) :
    (1 - δ) * expectedDegreeVec p u ≤ extExpectedDeg p U u := by
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hcard_pos
  have hsum_le : ∑ x ∈ U, expectedAdjMatrix p u x ≤ δ * expectedDegreeVec p u := by
    calc
      ∑ x ∈ U, expectedAdjMatrix p u x
          ≤ ∑ _x ∈ U, (C * expectedMeanDegree p / (Fintype.card V : ℝ)) :=
            Finset.sum_le_sum fun x _ ↦ hA_le u x
      _ = (U.card : ℝ) * (C * expectedMeanDegree p / (Fintype.card V : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (M : ℝ) * (C * expectedMeanDegree p / (Fintype.card V : ℝ)) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hU)
              (div_nonneg (mul_nonneg hC.le (expectedMeanDegree_nonneg p)) hn_pos.le)
      _ = δ * (c₁ * expectedMeanDegree p) := by rw [hδ]; field_simp [hc₁.ne', hn_pos.ne']
      _ ≤ δ * expectedDegreeVec p u :=
        mul_le_mul_of_nonneg_left (hdeg_lb u) (by rw [hδ]; positivity)
  have hdecomp := extExpectedDeg_add_sum_eq_expectedDegreeVec p hu; linarith

private lemma extExpectedDeg_one_sub_exp_div_le {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) {U : Finset V} {u : V} {δ : ℝ} (h1δ : 0 < 1 - δ)
    (hu_pos : 0 < expectedDegreeVec p u)
    (hge : (1 - δ) * expectedDegreeVec p u ≤ extExpectedDeg p U u) :
    0 < extExpectedDeg p U u ∧
      (1 - Real.exp (-extExpectedDeg p U u)) / extExpectedDeg p U u ≤
        (1 - δ)⁻¹ * (expectedDegreeVec p u)⁻¹ := by
  have hμ_pos : 0 < extExpectedDeg p U u := lt_of_lt_of_le (mul_pos h1δ hu_pos) hge
  have h1 : (1 - Real.exp (-extExpectedDeg p U u)) / extExpectedDeg p U u ≤
      (extExpectedDeg p U u)⁻¹ := by
    rw [← one_div]
    exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-extExpectedDeg p U u)]) hμ_pos.le
  refine ⟨hμ_pos, h1.trans ?_⟩
  rw [inv_le_iff_one_le_mul₀ hμ_pos,
    show (1 - δ)⁻¹ * (expectedDegreeVec p u)⁻¹ * extExpectedDeg p U u =
      (1 - δ)⁻¹ * (extExpectedDeg p U u / expectedDegreeVec p u) by ring]
  have hmul := mul_le_mul_of_nonneg_left ((le_div_iff₀ hu_pos).mpr hge) (inv_nonneg.mpr h1δ.le)
  rwa [inv_mul_cancel₀ h1δ.ne'] at hmul

/-- Unconditional geodesic-boundary (`λ_{ij} = r`) restricted-integral `1 + O(1 / n)` upper bound
for `(G.moorePenroseSymmAdj ^ r) i j` under `IsSparseEnsemble V p`. -/
theorem setIntegral_pow_moorePenroseSymmAdj_boundary_card_inv_le {V : ℕ → Type*}
    [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)] {p : ∀ n, Sym2 (V n) → unitInterval}
    {r : ℕ} (hr : 1 ≤ r) (hsp : IsSparseEnsemble V p) :
    ∃ K > (0 : ℝ),
      ∀ᶠ n in atTop, ∀ i j : V n, i ≠ j →
        ∫ G in {G : SimpleGraph (V n) | G.edist i j = (r : ℕ∞)},
            (G.moorePenroseSymmAdj ^ r) i j ∂(inhomogeneousRandomMeasure (V n) (p n)) ≤
          (1 + K * (Fintype.card (V n) : ℝ)⁻¹) *
            ((expectedInvSqrtDegMatrix (p n) * expectedAdjMatrix (p n) *
                (dampedInvDegMatrix (p n) * expectedAdjMatrix (p n)) ^ (r - 1) *
                expectedInvSqrtDegMatrix (p n)) i j) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [Nat.add_sub_cancel]
  rcases (isSparseEnsemble_def V p).mp hsp with
    ⟨hcard, _, hdeg_pos, ⟨C, hC, hA_le⟩, ⟨c₁, _, hc₁, _, hdeg_cmp⟩, _⟩
  let δ : ℕ → ℝ := fun n ↦ ((m + 2 : ℕ) : ℝ) * C / (c₁ * (Fintype.card (V n) : ℝ))
  have hδ_lim : Tendsto δ atTop (𝓝 0) :=
    ((tendsto_const_nhds (x := ((m + 2 : ℕ) : ℝ) * C / c₁)).div_atTop hcard).congr
      fun n ↦ by dsimp [δ]; ring
  let K : ℝ := (2 : ℝ) ^ (m + 2) * (((m + 2 : ℕ) : ℝ) * C / c₁)
  refine ⟨K, by positivity, ?_⟩
  have hcard_pos : ∀ᶠ n in atTop, 0 < Fintype.card (V n) :=
    (hcard.eventually_gt_atTop 0).mono fun n hn ↦ Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hn
  have hδ_small : ∀ᶠ n in atTop, δ n ≤ 1 / 2 :=
    (hδ_lim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ h ↦ h.le
  filter_upwards [hcard_pos, hdeg_pos, hA_le, hdeg_cmp, hδ_small] with
    n hn_pos hpos hnA hncmp hδ_le i j _hij
  let μ := inhomogeneousRandomMeasure (V n) (p n)
  let S : Set (SimpleGraph (V n)) := {G : SimpleGraph (V n) | G.edist i j = ((m + 1 : ℕ) : ℕ∞)}
  have h1δ_pos : 0 < 1 - δ n := by linarith
  have h1δ_inv_nonneg : 0 ≤ (1 - δ n)⁻¹ := inv_nonneg.mpr h1δ_pos.le
  have hpoint : ∀ G : SimpleGraph (V n),
      S.indicator (fun G' ↦ (G'.moorePenroseSymmAdj ^ (m + 1)) i j) G ≤
        ∑ f ∈ Finset.univ.filter (fun f : Fin m → V n ↦ Function.Injective (pathVertices i j f)),
          (pathEdgeEvent (i := i) (j := j) f).indicator
            (fun G' ↦
              (Real.sqrt (((G'.neighborSet i).ncard : ℝ) * (G'.neighborSet j).ncard))⁻¹ *
                ∏ s : Fin m, ((G'.neighborSet (f s)).ncard : ℝ)⁻¹) G := by
    intro G
    by_cases hG : G ∈ S
    · rw [Set.indicator_of_mem hG]
      let _ := Classical.decRel G.Adj
      have hdeg : ∀ u : V n, (G.degree u : ℝ) = ((G.neighborSet u).ncard : ℝ) := fun u ↦ by
        rw [← G.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, G.coe_neighborFinset]
      rw [pow_moorePenroseSymmAdj_eq_sum_inv_degree_of_edist_eq G hG, Finset.mul_sum]
      refine le_of_eq (Finset.sum_congr (M := ℝ) rfl fun f _ ↦ ?_)
      simp_rw [hdeg]
      by_cases hf : G ∈ pathEdgeEvent (i := i) (j := j) f
      · rw [pathEdgeEvent_def] at hf
        rw [Set.indicator_of_mem (pathEdgeEvent_def f ▸ hf),
          Finset.prod_eq_one fun l _ ↦ by simp [hf l], one_mul]
      · have hex : ∃ l : Fin (m + 1),
            ¬ G.Adj (pathVertices i j f l.castSucc) (pathVertices i j f l.succ) := by
          by_contra hall; push Not at hall; exact hf (pathEdgeEvent_def f ▸ hall)
        obtain ⟨l, hl⟩ := hex
        rw [Set.indicator_of_notMem hf,
          Finset.prod_eq_zero (Finset.mem_univ l) (by simp [hl]), zero_mul, mul_zero]
    · rw [Set.indicator_of_notMem hG]
      exact Finset.sum_nonneg fun f _ ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) G
  have hstep1 :
      ∫ G in S, (G.moorePenroseSymmAdj ^ (m + 1)) i j ∂μ ≤
        ∑ f ∈ Finset.univ.filter (fun f : Fin m → V n ↦ Function.Injective (pathVertices i j f)),
          ∫ G in pathEdgeEvent (i := i) (j := j) f,
            (Real.sqrt (((G.neighborSet i).ncard : ℝ) * (G.neighborSet j).ncard))⁻¹ *
              ∏ s : Fin m, ((G.neighborSet (f s)).ncard : ℝ)⁻¹ ∂μ := by
    rw [← integral_indicator (Set.toFinite S).measurableSet]
    refine (integral_mono (μ := μ) Integrable.of_finite Integrable.of_finite hpoint).trans_eq ?_
    rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
    exact Finset.sum_congr rfl fun f _ ↦ integral_indicator (Set.toFinite _).measurableSet
  have hpath_le :
      ∀ f ∈ Finset.univ.filter (fun f : Fin m → V n ↦ Function.Injective (pathVertices i j f)),
        ∫ G in pathEdgeEvent (i := i) (j := j) f,
          (Real.sqrt (((G.neighborSet i).ncard : ℝ) * (G.neighborSet j).ncard))⁻¹ *
            ∏ s : Fin m, ((G.neighborSet (f s)).ncard : ℝ)⁻¹ ∂μ ≤
          ((1 - δ n)⁻¹) ^ (m + 1) *
            ((Real.sqrt (expectedDegreeVec (p n) i))⁻¹ * (Real.sqrt (expectedDegreeVec (p n) j))⁻¹ *
              (∏ s : Fin m, dampedInvDegMatrix (p n) (f s) (f s)) *
              pathExpectedEdgeProd (p n) (i := i) (j := j) f) := by
    intro f hf
    have hinj : Function.Injective (pathVertices i j f) := (Finset.mem_filter.mp hf).2
    let U := walkVertexFinset (pathVertices i j f)
    have hU_card : U.card ≤ m + 2 := by
      dsimp [U]; rw [walkVertexFinset_def]; exact Finset.card_image_le.trans_eq (by simp)
    have hU_ge : ∀ u ∈ U, (1 - δ n) * expectedDegreeVec (p n) u ≤ extExpectedDeg (p n) U u :=
      fun u hu ↦ extExpectedDeg_ge_one_sub_mul_of_sparse (p n) hC hc₁ hn_pos hnA
        (fun w ↦ (hncmp w).1) rfl hU_card hu
    have hU_end : ∀ u ∈ U, 0 < extExpectedDeg (p n) U u ∧
        (1 - Real.exp (-extExpectedDeg (p n) U u)) / extExpectedDeg (p n) U u ≤
          (1 - δ n)⁻¹ * (expectedDegreeVec (p n) u)⁻¹ := fun u hu ↦
      extExpectedDeg_one_sub_exp_div_le (p n) h1δ_pos (hpos u) (hU_ge u hu)
    have hU_pos : ∀ u ∈ U, 0 < extExpectedDeg (p n) U u := fun u hu ↦ (hU_end u hu).1
    have hU_ratio : ∀ u ∈ U, expectedDegreeVec (p n) u / extExpectedDeg (p n) U u ≤ (1 - δ n)⁻¹ :=
      fun u hu ↦ by
        rw [div_le_iff₀ (hU_pos u hu), mul_comm]
        have hmul := mul_le_mul_of_nonneg_left (hU_ge u hu) h1δ_inv_nonneg
        rwa [← mul_assoc, inv_mul_cancel₀ h1δ_pos.ne', one_mul, mul_comm] at hmul
    have hend_prod :
        Real.sqrt ((1 - Real.exp (-extExpectedDeg (p n) U i)) / extExpectedDeg (p n) U i) *
          Real.sqrt ((1 - Real.exp (-extExpectedDeg (p n) U j)) / extExpectedDeg (p n) U j) ≤
          (1 - δ n)⁻¹ *
            ((Real.sqrt (expectedDegreeVec (p n) i))⁻¹ *
              (Real.sqrt (expectedDegreeVec (p n) j))⁻¹) := by
      have hi := Real.sqrt_le_sqrt (hU_end i
        ((mem_walkVertexFinset_iff _).mpr ⟨0, pathVertices_zero i j f⟩)).2
      have hj := Real.sqrt_le_sqrt (hU_end j
        ((mem_walkVertexFinset_iff _).mpr ⟨Fin.last (m + 1), pathVertices_last i j f⟩)).2
      rw [Real.sqrt_mul h1δ_inv_nonneg, Real.sqrt_inv (expectedDegreeVec (p n) i)] at hi
      rw [Real.sqrt_mul h1δ_inv_nonneg, Real.sqrt_inv (expectedDegreeVec (p n) j)] at hj
      refine (mul_le_mul hi hj (Real.sqrt_nonneg _) (by positivity)).trans_eq ?_
      rw [show ∀ a b c : ℝ, (a * b) * (a * c) = (a * a) * (b * c) from fun _ _ _ ↦ by ring,
        Real.mul_self_sqrt h1δ_inv_nonneg]
    have hmid_nn_term : ∀ s : Fin m, 0 ≤ (extExpectedDeg (p n) U (f s))⁻¹ -
        (extExpectedDeg (p n) U (f s))⁻¹ ^ 2 *
          (1 - Real.exp (-extExpectedDeg (p n) U (f s))) := fun s ↦ by
      have hμ := hU_pos (f s)
        ((mem_walkVertexFinset_iff _).mpr ⟨s.castSucc.succ, pathVertices_inner i j f s⟩)
      have hexp : 1 - Real.exp (-extExpectedDeg (p n) U (f s)) ≤
          extExpectedDeg (p n) U (f s) := by
        linarith [Real.add_one_le_exp (-extExpectedDeg (p n) U (f s))]
      exact sub_nonneg.mpr <| (mul_le_mul_of_nonneg_left hexp
        (sq_nonneg (extExpectedDeg (p n) U (f s))⁻¹)).trans_eq (by field_simp [hμ.ne'])
    have hmid_prod :
        ∏ s : Fin m,
            ((extExpectedDeg (p n) U (f s))⁻¹ -
              (extExpectedDeg (p n) U (f s))⁻¹ ^ 2 *
                (1 - Real.exp (-extExpectedDeg (p n) U (f s)))) ≤
          ((1 - δ n)⁻¹) ^ m * ∏ s : Fin m, dampedInvDegMatrix (p n) (f s) (f s) := by
      have hterm : ∀ s ∈ (Finset.univ : Finset (Fin m)),
          ((extExpectedDeg (p n) U (f s))⁻¹ -
            (extExpectedDeg (p n) U (f s))⁻¹ ^ 2 *
              (1 - Real.exp (-extExpectedDeg (p n) U (f s)))) ≤
            (1 - δ n)⁻¹ * dampedInvDegMatrix (p n) (f s) (f s) := fun s _ ↦ by
        have hfU : f s ∈ U :=
          (mem_walkVertexFinset_iff _).mpr ⟨s.castSucc.succ, pathVertices_inner i j f s⟩
        have hmon := SimpleGraph.inv_sub_inv_sq_mul_one_sub_exp_le_ratio_mul
          (hU_pos (f s) hfU) (extExpectedDeg_le_expectedDegreeVec (p n) hfU)
        rw [← dampedInvDegMatrix_apply_self] at hmon
        exact hmon.trans (mul_le_mul_of_nonneg_right (hU_ratio (f s) hfU)
          (dampedInvDegMatrix_diag_nonneg (p n) (f s)))
      have hprod := Finset.prod_le_prod₀ (fun s _ ↦ hmid_nn_term s) hterm
      rwa [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod
    refine (SimpleGraph.integral_path_inv_deg_le (p n) hinj hU_pos).trans ?_
    have hmul := mul_le_mul
      (mul_le_mul_of_nonneg_left hend_prod (pathExpectedEdgeProd_nonneg (p n) (i := i) (j := j) f))
      hmid_prod (Finset.prod_nonneg fun s _ ↦ hmid_nn_term s)
      (mul_nonneg (pathExpectedEdgeProd_nonneg (p n) (i := i) (j := j) f) (by positivity))
    refine hmul.trans_eq ?_; rw [pow_succ']; ring
  have hsum_inj :
      ∑ f ∈ Finset.univ.filter (fun f : Fin m → V n ↦ Function.Injective (pathVertices i j f)),
          ∫ G in pathEdgeEvent (i := i) (j := j) f,
            (Real.sqrt (((G.neighborSet i).ncard : ℝ) * (G.neighborSet j).ncard))⁻¹ *
              ∏ s : Fin m, ((G.neighborSet (f s)).ncard : ℝ)⁻¹ ∂μ ≤
        ((1 - δ n)⁻¹) ^ (m + 1) *
          ((expectedInvSqrtDegMatrix (p n) * expectedAdjMatrix (p n) *
              (dampedInvDegMatrix (p n) * expectedAdjMatrix (p n)) ^ m *
              expectedInvSqrtDegMatrix (p n)) i j) := by
    refine (Finset.sum_le_sum hpath_le).trans
      ((Finset.sum_le_univ_sum_of_nonneg fun f ↦ ?_).trans_eq ?_)
    · exact mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (by positivity)
        (Finset.prod_nonneg fun s _ ↦ dampedInvDegMatrix_diag_nonneg (p n) (f s)))
        (pathExpectedEdgeProd_nonneg (p n) f))
    · rw [prod_damped_pathExpectedEdgeProd_eq_pow (p n) (dampedInvDegMatrix (p n))
        (fun u v huv ↦ dampedInvDegMatrix_apply_of_ne (p n) huv) i j m,
        Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun f _ ↦ by ring
  refine hstep1.trans (hsum_inj.trans ?_)
  exact mul_le_mul_of_nonneg_right
    ((inv_one_sub_pow_le (m + 1) (by dsimp [δ]; positivity) hδ_le).trans_eq
      (by dsimp [K, δ]; ring))
    (damped_pow_nonneg (p n) m i j)

/-- Unconditional geodesic-boundary (`λ_{ij} = r`) restricted-integral upper bound for
`(G.moorePenroseSymmAdj ^ r) i j` under `IsSparseEnsemble V p`. -/
theorem setIntegral_pow_moorePenroseSymmAdj_boundary_le {V : ℕ → Type*} [∀ n, Fintype (V n)]
    [∀ n, DecidableEq (V n)] {p : ∀ n, Sym2 (V n) → unitInterval} {r : ℕ} (hr : 1 ≤ r)
    (hsp : IsSparseEnsemble V p) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ i j : V n, i ≠ j →
        ∫ G in {G : SimpleGraph (V n) | G.edist i j = (r : ℕ∞)},
            (G.moorePenroseSymmAdj ^ r) i j ∂(inhomogeneousRandomMeasure (V n) (p n)) ≤
          (1 + ε n) *
            ((expectedInvSqrtDegMatrix (p n) * expectedAdjMatrix (p n) *
                (dampedInvDegMatrix (p n) * expectedAdjMatrix (p n)) ^ (r - 1) *
                expectedInvSqrtDegMatrix (p n)) i j) := by
  obtain ⟨K, _, hev⟩ := setIntegral_pow_moorePenroseSymmAdj_boundary_card_inv_le hr hsp
  have hcard := ((isSparseEnsemble_def V p).mp hsp).1
  refine ⟨fun n ↦ K * (Fintype.card (V n) : ℝ)⁻¹, ?_, hev⟩
  simpa using (tendsto_inv_atTop_zero.comp hcard).const_mul K

/-- Unconditional geodesic-boundary (`λ_{ij} = r`) restricted-integral `1 + O(1 / n)` upper bound
in terms of `expectedSymmNormAdjMatrix (p n) ^ r`. -/
theorem setIntegral_pow_moorePenroseSymmAdj_boundary_symm_card_inv_le {V : ℕ → Type*}
    [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)] {p : ∀ n, Sym2 (V n) → unitInterval}
    {r : ℕ} (hr : 1 ≤ r) (hsp : IsSparseEnsemble V p) :
    ∃ K > (0 : ℝ),
      ∀ᶠ n in atTop, ∀ i j : V n, i ≠ j →
        ∫ G in {G : SimpleGraph (V n) | G.edist i j = (r : ℕ∞)},
            (G.moorePenroseSymmAdj ^ r) i j ∂(inhomogeneousRandomMeasure (V n) (p n)) ≤
          (1 + K * (Fintype.card (V n) : ℝ)⁻¹) * ((expectedSymmNormAdjMatrix (p n) ^ r) i j) := by
  obtain ⟨K, hK, hev⟩ := setIntegral_pow_moorePenroseSymmAdj_boundary_card_inv_le hr hsp
  refine ⟨K, hK, hev.mono fun n hn i j hij ↦ (hn i j hij).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (damped_pow_le_symmNorm (p n) hr) (by positivity)

/-- Unconditional geodesic-boundary (`λ_{ij} = r`) restricted-integral upper bound in terms of
`expectedSymmNormAdjMatrix (p n) ^ r`. -/
theorem setIntegral_pow_moorePenroseSymmAdj_boundary_symm_le {V : ℕ → Type*} [∀ n, Fintype (V n)]
    [∀ n, DecidableEq (V n)] {p : ∀ n, Sym2 (V n) → unitInterval} {r : ℕ} (hr : 1 ≤ r)
    (hsp : IsSparseEnsemble V p) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ i j : V n, i ≠ j →
        ∫ G in {G : SimpleGraph (V n) | G.edist i j = (r : ℕ∞)},
            (G.moorePenroseSymmAdj ^ r) i j ∂(inhomogeneousRandomMeasure (V n) (p n)) ≤
          (1 + ε n) * ((expectedSymmNormAdjMatrix (p n) ^ r) i j) := by
  obtain ⟨K, _, hev⟩ := setIntegral_pow_moorePenroseSymmAdj_boundary_symm_card_inv_le hr hsp
  have hcard := ((isSparseEnsemble_def V p).mp hsp).1
  refine ⟨fun n ↦ K * (Fintype.card (V n) : ℝ)⁻¹, ?_, hev⟩
  simpa using (tendsto_inv_atTop_zero.comp hcard).const_mul K

/-- Unconditional sub-boundary (`λ_{ij} = t < r`, `i ≠ j`) restricted-integral upper bound for
`(G.moorePenroseSymmAdj ^ r) i j` under `IsSparseEnsemble V p` when `1 ≤ ⟨d_n⟩`. -/
theorem setIntegral_pow_moorePenroseSymmAdj_subboundary_le {V : ℕ → Type*} [∀ n, Fintype (V n)]
    [∀ n, DecidableEq (V n)] {p : ∀ n, Sym2 (V n) → unitInterval} {r t : ℕ}
    (ht : t < r) (hsp : IsSparseEnsemble V p) :
    ∃ K > (0 : ℝ),
      ∀ᶠ n in atTop, 1 ≤ expectedMeanDegree (p n) →
        ∀ i j : V n, i ≠ j →
          ∫ G in {G : SimpleGraph (V n) | G.edist i j = (t : ℕ∞)},
              (G.moorePenroseSymmAdj ^ r) i j ∂(inhomogeneousRandomMeasure (V n) (p n)) ≤
            K * ((expectedMeanDegree (p n)) ^ t / (Fintype.card (V n) : ℝ)) *
              ((expectedMeanDegree (p n))⁻¹ ^ ((r + t + 1) / 2) + (Fintype.card (V n) : ℝ)⁻¹) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht1
  · refine ⟨1, zero_lt_one, Eventually.of_forall fun n _ i j hij ↦ ?_⟩
    have h0 : {G : SimpleGraph (V n) | G.edist i j = ((0 : ℕ) : ℕ∞)} = ∅ := by
      ext G; simp [hij]
    rw [h0, setIntegral_empty]; positivity
  · rcases (isSparseEnsemble_def V p).mp hsp with
      ⟨hcard, _, _, ⟨C, hC, hA_le⟩, ⟨c₁, _, hc₁, _, hdeg_cmp⟩, _⟩
    obtain ⟨K, hK, hbound⟩ :=
      SimpleGraph.exists_integral_edist_pow_moorePenroseSymmAdj_subboundary_le ht1 ht hC
        (half_pos hc₁)
    refine ⟨K, hK, ?_⟩
    have hcard_pos : ∀ᶠ n in atTop, 0 < Fintype.card (V n) :=
      (hcard.eventually_gt_atTop 0).mono fun n hn ↦ Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hn
    let δ : ℕ → ℝ := fun n ↦ ((r + t + 1 : ℕ) : ℝ) * C / (c₁ * (Fintype.card (V n) : ℝ))
    have hδ_lim : Tendsto δ atTop (𝓝 0) :=
      ((tendsto_const_nhds (x := ((r + t + 1 : ℕ) : ℝ) * C / c₁)).div_atTop hcard).congr
        fun n ↦ by dsimp [δ]; ring
    have hδ_small : ∀ᶠ n in atTop, δ n ≤ 1 / 2 :=
      (hδ_lim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ h ↦ h.le
    filter_upwards [hcard_pos, hA_le, hdeg_cmp, hδ_small] with
      n hn_pos hnA hncmp hδ_le hd1 i j hij
    have hdeg_U : ∀ U : Finset (V n), U.card ≤ r + t + 1 → ∀ u ∈ U,
        (c₁ / 2) * expectedMeanDegree (p n) ≤ extExpectedDeg (p n) U u := fun U hU u hu ↦ by
      have hge := extExpectedDeg_ge_one_sub_mul_of_sparse (p n) hC hc₁ hn_pos hnA
        (fun w ↦ (hncmp w).1) rfl hU hu
      have h1 := mul_le_mul_of_nonneg_right (by linarith : (1 / 2 : ℝ) ≤ 1 - δ n)
        (expectedDegreeVec_nonneg (p n) u)
      have h2 := mul_le_mul_of_nonneg_left (hncmp u).1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      linarith
    exact hbound (p n) hd1 hn_pos hnA hdeg_U hij

/-- Lemma `lemma:oversquashing` (`eq:oversquashing`, `main.tex:1293–1300`): along sparse ensembles
with `(max 1 ⟨d⟩)^{2r} = o(n)` and non-vanishing `r`-step expected adjacency, boundary
oversquashing is bounded by the damped expected normalized-adjacency operator normalized by
`[E[A]^r]_{ij}`. -/
theorem condExp_pow_moorePenroseSymmAdj_boundary_le {V : ℕ → Type*} [∀ n, Fintype (V n)]
    [∀ n, DecidableEq (V n)] {p : ∀ n, Sym2 (V n) → unitInterval} {r : ℕ} (hr : 1 ≤ r)
    (hsp : IsSparseEnsemble V p)
    (hdeg : (fun n ↦ (max 1 (expectedMeanDegree (p n))) ^ (2 * r)) =o[atTop]
      fun n ↦ (Fintype.card (V n) : ℝ))
    (hAr_lb : ∃ c₀ > 0, ∀ᶠ n in atTop, ∀ i j : V n, i ≠ j →
      0 < (expectedAdjMatrix (p n) ^ r) i j →
      c₀ * (expectedMeanDegree (p n)) ^ r / (Fintype.card (V n) : ℝ) ≤
        (expectedAdjMatrix (p n) ^ r) i j) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ i j : V n, i ≠ j → 0 < (expectedAdjMatrix (p n) ^ r) i j →
        ∫ G, (G.moorePenroseSymmAdj ^ r) i j
            ∂((inhomogeneousRandomMeasure (V n) (p n))[|
              {G : SimpleGraph (V n) | G.edist i j = (r : ℕ∞)}]) ≤
          (1 + ε n) *
            ((expectedInvSqrtDegMatrix (p n) * expectedAdjMatrix (p n) *
                (dampedInvDegMatrix (p n) * expectedAdjMatrix (p n)) ^ (r - 1) *
                expectedInvSqrtDegMatrix (p n)) i j /
              (expectedAdjMatrix (p n) ^ r) i j) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [Nat.add_sub_cancel]
  obtain ⟨ε₀, hε₀, hset_ev⟩ :=
    setIntegral_pow_moorePenroseSymmAdj_boundary_le (Nat.le_add_left 1 m) hsp
  obtain ⟨η₀, hη₀_o, hη₀_ev⟩ :=
    underreaching_exact_edist_approx (Nat.le_add_left 1 m) hsp hdeg
  rcases hAr_lb with ⟨c₀, hc₀, hAr_ev⟩
  rcases (isSparseEnsemble_def V p).mp hsp with
    ⟨hcard, hmean_pos, hdeg_pos, _, ⟨_, c₂, hc₁, hc₁₂, hdeg_cmp⟩, _⟩
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hc₁₂
  let δ₀ : ℝ := min 1 (min (1 / c₂) (1 / (2 * c₂ * (3 : ℝ) ^ m)))
  have hδ₀_pos : 0 < δ₀ := by dsimp [δ₀]; positivity
  let δ' : ℕ → ℝ := fun n ↦ ((Fintype.card (V n) : ℝ) * |η₀ n|) / (c₀ * δ₀ ^ (m + 1))
  have hcard_pos : ∀ᶠ n in atTop, (0 : ℝ) < (Fintype.card (V n) : ℝ) :=
    hcard.eventually_gt_atTop 0
  have hδ'_lim : Tendsto δ' atTop (𝓝 0) := by
    simpa [δ', zero_div] using
      (tendsto_card_mul_abs_zero_of_isLittleO hcard hη₀_o).div_const (c₀ * δ₀ ^ (m + 1))
  let ε : ℕ → ℝ := fun n ↦ max 0 ((1 + max 0 (ε₀ n)) / (1 - δ' n) - 1)
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    have hnum : Tendsto (fun n ↦ 1 + max 0 (ε₀ n)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add ((tendsto_const_nhds (x := (0 : ℝ))).max hε₀)
    have hden : Tendsto (fun n ↦ 1 - δ' n) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hδ'_lim
    have hq : Tendsto (fun n ↦ (1 + max 0 (ε₀ n)) / (1 - δ' n) - 1) atTop (𝓝 0) := by
      simpa using (hnum.div hden one_ne_zero).sub (tendsto_const_nhds (x := (1 : ℝ)))
    simpa [ε] using (tendsto_const_nhds (x := (0 : ℝ))).max hq
  refine ⟨ε, hε_lim, ?_⟩
  have hδ'_small : ∀ᶠ n in atTop, δ' n ≤ 1 / 2 :=
    (hδ'_lim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ h ↦ h.le
  filter_upwards [hcard_pos, hmean_pos, hdeg_pos, hdeg_cmp, hset_ev, hη₀_ev, hAr_ev, hδ'_small]
    with n hn_pos _ hd_pos hncmp hn_set hn_η hn_Ar hδ'_le i j hij hAr
  let μ := inhomogeneousRandomMeasure (V n) (p n)
  let S : Set (SimpleGraph (V n)) := {G : SimpleGraph (V n) | G.edist i j = ((m + 1 : ℕ) : ℕ∞)}
  let Dr := (expectedInvSqrtDegMatrix (p n) * expectedAdjMatrix (p n) *
    (dampedInvDegMatrix (p n) * expectedAdjMatrix (p n)) ^ m *
    expectedInvSqrtDegMatrix (p n)) i j
  have hDr_nn : 0 ≤ Dr := damped_pow_nonneg (p n) m i j
  have hε_nn : 0 ≤ ε n := le_max_left 0 _
  by_cases hd_small : expectedMeanDegree (p n) ≤ δ₀
  · have hdeg_le1 : ∀ u : V n, expectedDegreeVec (p n) u ≤ 1 := fun u ↦
      (hncmp u).2.trans ((mul_le_mul_of_nonneg_left
        (hd_small.trans ((min_le_right _ _).trans (min_le_left _ _))) hc₂.le).trans_eq
        (mul_one_div_cancel hc₂.ne'))
    have hend_ge : (c₂ * δ₀)⁻¹ ≤
        (Real.sqrt (expectedDegreeVec (p n) i))⁻¹ * (Real.sqrt (expectedDegreeVec (p n) j))⁻¹ := by
      have hprod : expectedDegreeVec (p n) i * expectedDegreeVec (p n) j ≤ (c₂ * δ₀) ^ 2 := by
        rw [sq]
        exact mul_le_mul ((hncmp i).2.trans (mul_le_mul_of_nonneg_left hd_small hc₂.le))
          ((hncmp j).2.trans (mul_le_mul_of_nonneg_left hd_small hc₂.le))
          (hd_pos j).le (mul_nonneg hc₂.le hδ₀_pos.le)
      rw [← mul_inv, ← Real.sqrt_mul (hd_pos i).le]
      exact inv_anti₀ (Real.sqrt_pos.mpr (mul_pos (hd_pos i) (hd_pos j)))
        ((Real.sqrt_le_sqrt hprod).trans_eq (Real.sqrt_sq (mul_nonneg hc₂.le hδ₀_pos.le)))
    have hDr_ge : 2 * (expectedAdjMatrix (p n) ^ (m + 1)) i j ≤ Dr := by
      dsimp [Dr]
      rw [prod_damped_pathExpectedEdgeProd_eq_pow (p n) (dampedInvDegMatrix (p n))
        (fun u v huv ↦ dampedInvDegMatrix_apply_of_ne (p n) huv) i j m,
        pow_succ_eq_sum_pathVertices, Finset.mul_sum, Finset.mul_sum]
      have hscale : (2 : ℝ) ≤ (c₂ * δ₀)⁻¹ * (1 / 3 : ℝ) ^ m := by
        have h1 : c₂ * δ₀ * (3 : ℝ) ^ m ≤ 1 / 2 :=
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            ((min_le_right _ _).trans (min_le_right _ _)) hc₂.le)
            (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) m)).trans_eq (by field_simp [hc₂.ne'])
        have hinv : (2 : ℝ) ≤ (c₂ * δ₀ * (3 : ℝ) ^ m)⁻¹ := by
          rw [le_inv_comm₀ (by norm_num) (by positivity)]; linarith
        refine hinv.trans_eq ?_; rw [mul_inv, ← inv_pow, one_div]
      refine Finset.sum_le_sum fun f _ ↦ ?_
      rw [← pathExpectedEdgeProd_def]
      have hmid : (1 / 3 : ℝ) ^ m ≤ ∏ s : Fin m, dampedInvDegMatrix (p n) (f s) (f s) := by
        have hterm : ∀ s ∈ (Finset.univ : Finset (Fin m)),
            (1 / 3 : ℝ) ≤ dampedInvDegMatrix (p n) (f s) (f s) := fun s _ ↦ by
          rw [dampedInvDegMatrix_apply_self]
          exact damped_diag_ge_one_third_of_le_one (hd_pos (f s)) (hdeg_le1 (f s))
        have h1 := Finset.prod_le_prod₀ (fun _ _ ↦ (by norm_num : (0 : ℝ) ≤ 1 / 3)) hterm
        rwa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
      exact (mul_le_mul_of_nonneg_right (hscale.trans (mul_le_mul hend_ge hmid (by positivity)
        (by positivity))) (pathExpectedEdgeProd_nonneg (p n) f)).trans_eq (by ring)
    have hratio_ge : 1 ≤ Dr / (expectedAdjMatrix (p n) ^ (m + 1)) i j := by
      rw [one_le_div hAr]; linarith
    have hint_le1 : ∫ G, (G.moorePenroseSymmAdj ^ (m + 1)) i j ∂(μ[| S]) ≤ 1 := by
      by_cases h0 : μ S = 0
      · rw [ProbabilityTheory.cond_eq_zero_of_meas_eq_zero h0]; simp
      · have : IsProbabilityMeasure (μ[| S]) := ProbabilityTheory.cond_isProbabilityMeasure h0
        simpa using integral_mono (μ := μ[| S]) Integrable.of_finite (integrable_const (1 : ℝ))
          fun G ↦ pow_moorePenroseSymmAdj_le_one G (m + 1) i j
    exact hint_le1.trans (hratio_ge.trans (le_mul_of_one_le_left (by positivity) (by linarith)))
  · push Not at hd_small
    have hAr_low : c₀ * δ₀ ^ (m + 1) / (Fintype.card (V n) : ℝ) ≤
        (expectedAdjMatrix (p n) ^ (m + 1)) i j :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hδ₀_pos.le hd_small.le (m + 1)) hc₀.le) hn_pos.le).trans
        (hn_Ar i j hij hAr)
    have hη_le : |η₀ n| ≤ δ' n * (expectedAdjMatrix (p n) ^ (m + 1)) i j := by
      have h1 : |η₀ n| = δ' n * (c₀ * δ₀ ^ (m + 1) / (Fintype.card (V n) : ℝ)) := by
        dsimp [δ']; field_simp [hn_pos.ne', hc₀.ne', hδ₀_pos.ne']
      exact h1 ▸ mul_le_mul_of_nonneg_left hAr_low (by dsimp [δ']; positivity)
    have hmeas_ge : (1 - δ' n) * (expectedAdjMatrix (p n) ^ (m + 1)) i j ≤ μ.real S := by
      have h0 := hn_η i j hij; rw [abs_sub_comm] at h0
      linarith [(le_abs_self _).trans h0, le_abs_self (η₀ n)]
    have h1δ'_pos : 0 < 1 - δ' n := by linarith
    have hset_le : ∫ G in S, (G.moorePenroseSymmAdj ^ (m + 1)) i j ∂μ ≤
        (1 + max 0 (ε₀ n)) * Dr :=
      (hn_set i j hij).trans
        (mul_le_mul_of_nonneg_right (by linarith [le_max_right (0 : ℝ) (ε₀ n)]) hDr_nn)
    have hcond_mul := integral_cond_le_of_setIntegral_le μ S
      (fun G ↦ (G.moorePenroseSymmAdj ^ (m + 1)) i j)
      (fun G ↦ pow_moorePenroseSymmAdj_nonneg G (m + 1) i j) hset_le hmeas_ge
    have hden_pos : 0 < (1 - δ' n) * (expectedAdjMatrix (p n) ^ (m + 1)) i j :=
      mul_pos h1δ'_pos hAr
    have hdiv : ∫ G, (G.moorePenroseSymmAdj ^ (m + 1)) i j ∂(μ[| S]) ≤
        ((1 + max 0 (ε₀ n)) / (1 - δ' n)) * (Dr / (expectedAdjMatrix (p n) ^ (m + 1)) i j) :=
      ((mul_le_mul_of_nonneg_left hcond_mul (inv_nonneg.mpr hden_pos.le)).trans_eq
        (by field_simp [h1δ'_pos.ne', hAr.ne'])).trans_eq'
        (by rw [inv_mul_cancel_left₀ hden_pos.ne'])
    have hε_ge : (1 + max 0 (ε₀ n)) / (1 - δ' n) ≤ 1 + ε n := by
      dsimp [ε]; linarith [le_max_right (0 : ℝ) ((1 + max 0 (ε₀ n)) / (1 - δ' n) - 1)]
    exact hdiv.trans (mul_le_mul_of_nonneg_right hε_ge (div_nonneg hDr_nn hAr.le))

/-- Theorem `theorem:underreaching_oversquashing` (part 2,
`eq:underreachingoversquashing_oversquashing`): two-sided asymptotic matching between the
boundary conditional expectation `E[(Ahat^r)_{ij} | λ_{ij} = r]` and
`[(D̄⁻¹/² E[A] D̄⁻¹/²)^r]_{ij} / [E[A]^r]_{ij}` with `O(⟨d⟩^{-(r+1)})` error. -/
theorem condExp_pow_moorePenroseSymmAdj_boundary_symm_approx {V : ℕ → Type*} [∀ n, Fintype (V n)]
    [∀ n, DecidableEq (V n)] {p : ∀ n, Sym2 (V n) → unitInterval} {r : ℕ} (hr : 1 ≤ r)
    (hsp : IsSparseEnsemble V p)
    (hdeg : (fun n ↦ (max 1 (expectedMeanDegree (p n))) ^ (2 * r)) =o[atTop]
      fun n ↦ (Fintype.card (V n) : ℝ))
    (hAr_lb : ∃ c₀ > 0, ∀ᶠ n in atTop, ∀ i j : V n, i ≠ j →
      0 < (expectedAdjMatrix (p n) ^ r) i j →
      c₀ * (expectedMeanDegree (p n)) ^ r / (Fintype.card (V n) : ℝ) ≤
        (expectedAdjMatrix (p n) ^ r) i j) :
    ∃ K > (0 : ℝ),
      ∀ᶠ n in atTop, 1 ≤ expectedMeanDegree (p n) →
        ∀ i j : V n, i ≠ j → 0 < (expectedAdjMatrix (p n) ^ r) i j →
          |∫ G, (G.moorePenroseSymmAdj ^ r) i j
              ∂((inhomogeneousRandomMeasure (V n) (p n))[|
                {G : SimpleGraph (V n) | G.edist i j = (r : ℕ∞)}]) -
            (expectedSymmNormAdjMatrix (p n) ^ r) i j /
              (expectedAdjMatrix (p n) ^ r) i j| ≤
          K * (expectedMeanDegree (p n))⁻¹ ^ (r + 1) := by
  obtain ⟨Ku, hKu, hset_up⟩ :=
    setIntegral_pow_moorePenroseSymmAdj_boundary_symm_card_inv_le hr hsp
  obtain ⟨Kb, hKb, hset_lo⟩ := setIntegral_pow_moorePenroseSymmAdj_boundary_ge hr hsp
  obtain ⟨η₀, hη₀_o, hη₀_ev⟩ := underreaching_exact_edist_approx hr hsp hdeg
  rcases hAr_lb with ⟨c₀, hc₀, hAr_ev⟩
  rcases (isSparseEnsemble_def V p).mp hsp with ⟨hcard, _, _, _, ⟨c₁, _, hc₁, _, hdeg_cmp⟩, _⟩
  let K : ℝ := max ((2 * Ku + 1) * c₁⁻¹ ^ r) ((Kb + 1 / 2) * c₁⁻¹ ^ r + 2 * Kb / c₀)
  refine ⟨K, lt_of_lt_of_le (by positivity) (le_max_left _ _), ?_⟩
  have hcard_pos : ∀ᶠ n in atTop, (0 : ℝ) < (Fintype.card (V n) : ℝ) :=
    hcard.eventually_gt_atTop 0
  have hdeg_card := eventually_pow_le_card_of_isLittleO hdeg
  have hη₀_small : ∀ᶠ n in atTop, (Fintype.card (V n) : ℝ) * |η₀ n| ≤ c₀ / 2 :=
    ((tendsto_card_mul_abs_zero_of_isLittleO hcard hη₀_o).eventually
      (Iio_mem_nhds (half_pos hc₀))).mono fun _ h ↦ h.le
  filter_upwards [hcard_pos, hdeg_card, hdeg_cmp, hset_up, hset_lo, hη₀_ev, hAr_ev, hη₀_small]
    with n hn_pos hdeg_le hncmp hn_up hn_lo hn_η hn_Ar hn_small hd1 i j hij hAr
  let μ := inhomogeneousRandomMeasure (V n) (p n)
  let S : Set (SimpleGraph (V n)) := {G : SimpleGraph (V n) | G.edist i j = (r : ℕ∞)}
  let d : ℝ := expectedMeanDegree (p n)
  let nR : ℝ := (Fintype.card (V n) : ℝ)
  let Ar : ℝ := (expectedAdjMatrix (p n) ^ r) i j
  let Br : ℝ := (expectedSymmNormAdjMatrix (p n) ^ r) i j
  let R : ℝ := Br / Ar
  let E : ℝ := ∫ G, (G.moorePenroseSymmAdj ^ r) i j ∂(μ[| S])
  have hd_pos : 0 < d := zero_lt_one.trans_le hd1
  have hd_inv_le1 : d⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hd1
  have hd_inv_pow_r : d⁻¹ ^ r ≤ d⁻¹ := by
    rw [inv_pow]; exact inv_anti₀ hd_pos (by simpa using pow_le_pow_right₀ hd1 hr)
  rw [max_eq_right hd1] at hdeg_le
  have hn_inv_le_dr : nR⁻¹ ≤ d⁻¹ ^ r := by
    rw [inv_pow]
    exact inv_anti₀ (pow_pos hd_pos r) ((pow_le_pow_right₀ hd1 (by omega : r ≤ 2 * r)).trans
      hdeg_le)
  have hn_inv_le_d : nR⁻¹ ≤ d⁻¹ := hn_inv_le_dr.trans hd_inv_pow_r
  obtain ⟨hBr_nn, hBr_le⟩ :=
    pow_expectedSymmNormAdjMatrix_le_pow_mul (p n) hc₁ hd_pos (fun u ↦ (hncmp u).1) r i j
  have hR_nn : 0 ≤ R := div_nonneg hBr_nn hAr.le
  have hR_le : R ≤ c₁⁻¹ ^ r * d⁻¹ ^ r :=
    (div_le_iff₀ hAr).mpr (by simpa [mul_assoc] using hBr_le)
  have hAr_low : c₀ * d ^ r / nR ≤ Ar := hn_Ar i j hij hAr
  have hη_le : |η₀ n| ≤ (1 / 2) * d⁻¹ * Ar := by
    have h1 : |η₀ n| ≤ (c₀ / 2) / nR := by rw [le_div_iff₀ hn_pos, mul_comm]; exact hn_small
    have h2 : (c₀ / 2) / nR = (1 / 2) * (c₀ * d ^ r / nR) * d⁻¹ ^ r := by
      rw [show (1 / 2) * (c₀ * d ^ r / nR) * d⁻¹ ^ r =
          (1 / 2) * (c₀ * (d ^ r * d⁻¹ ^ r) / nR) by ring,
        ← mul_pow, mul_inv_cancel₀ hd_pos.ne', one_pow]; ring
    have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAr_low
      (by positivity : 0 ≤ (1 / 2 : ℝ))) (by positivity : 0 ≤ d⁻¹ ^ r)
    exact h1.trans (h2 ▸ h3.trans ((mul_le_mul_of_nonneg_left hd_inv_pow_r
      (by positivity : 0 ≤ (1 / 2 : ℝ) * Ar)).trans_eq (by ring)))
  have hS_abs : |μ.real S - Ar| ≤ (1 / 2) * d⁻¹ * Ar :=
    (hn_η i j hij).trans ((le_abs_self (η₀ n)).trans hη_le)
  have hS_lo : (1 - (1 / 2) * d⁻¹) * Ar ≤ μ.real S := by linarith [(abs_le.mp hS_abs).1]
  have hS_hi : μ.real S ≤ (1 + (1 / 2) * d⁻¹) * Ar := by linarith [(abs_le.mp hS_abs).2]
  have h12_pos : 0 < 1 - (1 / 2) * d⁻¹ := by linarith
  have hS_pos : 0 < μ.real S := lt_of_lt_of_le (mul_pos h12_pos hAr) hS_lo
  have hcond_eq : μ.real S * E = ∫ G in S, (G.moorePenroseSymmAdj ^ r) i j ∂μ := by
    dsimp [E]
    rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
      ← measureReal_def, ← mul_assoc, mul_inv_cancel₀ hS_pos.ne', one_mul]
  have hE_nn : 0 ≤ E := integral_nonneg fun G ↦ pow_moorePenroseSymmAdj_nonneg G r i j
  have hE_sub_R : E - R ≤ K * d⁻¹ ^ (r + 1) := by
    have hset_up_d : μ.real S * E ≤ (1 + Ku * d⁻¹) * Br := by
      rw [hcond_eq]; exact (hn_up i j hij).trans (mul_le_mul_of_nonneg_right (by gcongr) hBr_nn)
    have hden : 0 < (1 - (1 / 2) * d⁻¹) * Ar := mul_pos h12_pos hAr
    have h1 := (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hS_lo hE_nn).trans
      hset_up_d) (inv_nonneg.mpr hden.le)).trans_eq' (by rw [inv_mul_cancel_left₀ hden.ne'])
    have hE_up1 : E ≤ (1 - (1 / 2) * d⁻¹)⁻¹ * (1 + Ku * d⁻¹) * R :=
      h1.trans_eq (by dsimp [R, Br, Ar]; field_simp [h12_pos.ne', hAr.ne'])
    have hprod_up := condExp_symm_upper_factor hKu.le (inv_nonneg.mpr hd_pos.le) hd_inv_le1
    have hsub : E - R ≤ (2 * Ku + 1) * d⁻¹ * R := by
      linarith [hE_up1.trans (mul_le_mul_of_nonneg_right hprod_up hR_nn)]
    exact hsub.trans (((mul_le_mul_of_nonneg_left hR_le (by positivity)).trans_eq
      (by rw [pow_succ']; ring)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (by positivity)))
  have hR_sub_E : R - E ≤ K * d⁻¹ ^ (r + 1) := by
    by_cases hKb_ge : 1 ≤ Kb * d⁻¹
    · have h1 : R ≤ (Kb * c₁⁻¹ ^ r) * d⁻¹ ^ (r + 1) := by
        have hmul := mul_le_mul hKb_ge hR_le hR_nn (by positivity)
        rw [one_mul] at hmul; exact hmul.trans_eq (by rw [pow_succ']; ring)
      have h2 : Kb * c₁⁻¹ ^ r ≤ K := le_trans (by
        linarith [show 0 ≤ (1 / 2 : ℝ) * c₁⁻¹ ^ r by positivity,
          show 0 ≤ 2 * Kb / c₀ by positivity]) (le_max_right _ _)
      linarith [mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ d⁻¹ ^ (r + 1))]
    · push Not at hKb_ge
      have hdiv_S : ((1 - Kb * d⁻¹) * Br) / μ.real S -
          (Kb * (d ^ (r - 1) / nR ^ 2)) / μ.real S ≤ E := by
        rw [← sub_div]
        exact (div_le_div_of_nonneg_right ((hn_lo hd1 i j hij).trans_eq hcond_eq.symm)
          hS_pos.le).trans_eq (mul_div_cancel_left₀ E hS_pos.ne')
      have hterm1 : (1 - (Kb + 1 / 2) * d⁻¹) * R ≤ ((1 - Kb * d⁻¹) * Br) / μ.real S := by
        have hq := div_le_div_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hKb_ge.le) hBr_nn)
          hS_pos hS_hi
        have hcoeff := condExp_symm_lower_factor hKb.le (inv_nonneg.mpr hd_pos.le)
        exact ((mul_le_mul_of_nonneg_right hcoeff hR_nn).trans_eq
          (by dsimp [R, Br, Ar]; field_simp [hAr.ne'])).trans hq
      have hS_c0 : (c₀ / 2) * (d ^ r / nR) ≤ μ.real S := by
        have hhalf : (1 / 2 : ℝ) * Ar ≤ (1 - (1 / 2) * d⁻¹) * Ar :=
          mul_le_mul_of_nonneg_right (by linarith) hAr.le
        have hlow : (c₀ / 2) * (d ^ r / nR) ≤ (1 / 2 : ℝ) * Ar :=
          (mul_le_mul_of_nonneg_left hAr_low (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq' (by ring)
        linarith
      have hterm2 : (Kb * (d ^ (r - 1) / nR ^ 2)) / μ.real S ≤ (2 * Kb / c₀) * d⁻¹ ^ (r + 1) := by
        have hq := div_le_div_of_nonneg_left (by positivity : 0 ≤ Kb * (d ^ (r - 1) / nR ^ 2))
          (by positivity : 0 < (c₀ / 2) * (d ^ r / nR)) hS_c0
        have heq : (Kb * (d ^ (r - 1) / nR ^ 2)) / ((c₀ / 2) * (d ^ r / nR)) =
            (2 * Kb / c₀) * d⁻¹ * nR⁻¹ := by
          rw [show d ^ r = d ^ (r - 1) * d from by rw [← pow_succ, Nat.sub_add_cancel hr]]
          field_simp [hc₀.ne', hd_pos.ne', hn_pos.ne']
        exact hq.trans (heq ▸ (mul_le_mul_of_nonneg_left hn_inv_le_dr
          (by positivity : 0 ≤ (2 * Kb / c₀) * d⁻¹)).trans_eq (by rw [pow_succ']; ring))
      have hR_prod : (Kb + 1 / 2) * d⁻¹ * R ≤ ((Kb + 1 / 2) * c₁⁻¹ ^ r) * d⁻¹ ^ (r + 1) :=
        (mul_le_mul_of_nonneg_left hR_le (by positivity)).trans_eq (by rw [pow_succ']; ring)
      exact (show R - E ≤ ((Kb + 1 / 2) * c₁⁻¹ ^ r + 2 * Kb / c₀) * d⁻¹ ^ (r + 1) by linarith).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Theorem `theorem:underreaching_oversquashing` (part 3,
`eq:underreachingoversquashing_residual`): for shortest path length `t < r` (`i ≠ j`) along sparse
ensembles with `⟨d⟩ → ∞`, `(max 1 ⟨d⟩)^{2r} = o(n)`, and non-vanishing `t`-step expected
adjacency, `E[(Ahat^r)_{ij} | λ_{ij} = t]` is `O(⟨d⟩^{-(r+t+1)/2})`. -/
theorem condExp_pow_moorePenroseSymmAdj_subboundary_isBigO {V : ℕ → Type*} [∀ n, Fintype (V n)]
    [∀ n, DecidableEq (V n)] {p : ∀ n, Sym2 (V n) → unitInterval} {r t : ℕ}
    (ht : t < r) (hsp : IsSparseEnsemble V p)
    (hmean_top : Tendsto (fun n ↦ expectedMeanDegree (p n)) atTop atTop)
    (hdeg : (fun n ↦ (max 1 (expectedMeanDegree (p n))) ^ (2 * r)) =o[atTop]
      fun n ↦ (Fintype.card (V n) : ℝ))
    (hAt_lb : ∃ c₀ > 0, ∀ᶠ n in atTop, ∀ i j : V n, i ≠ j →
      0 < (expectedAdjMatrix (p n) ^ t) i j →
      c₀ * (expectedMeanDegree (p n)) ^ t / (Fintype.card (V n) : ℝ) ≤
        (expectedAdjMatrix (p n) ^ t) i j) :
    ∃ K > 0,
      ∀ᶠ n in atTop, ∀ i j : V n, i ≠ j →
        ∫ G, (G.moorePenroseSymmAdj ^ r) i j
            ∂((inhomogeneousRandomMeasure (V n) (p n))[|
              {G : SimpleGraph (V n) | G.edist i j = (t : ℕ∞)}]) ≤
          K * (expectedMeanDegree (p n))⁻¹ ^ ((r + t + 1) / 2) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht1
  · refine ⟨1, zero_lt_one, Eventually.of_forall fun n i j hij ↦ ?_⟩
    have h0 : {G : SimpleGraph (V n) | G.edist i j = ((0 : ℕ) : ℕ∞)} = ∅ := by ext G; simp [hij]
    rw [h0, ProbabilityTheory.cond_empty, integral_zero_measure]
    exact mul_nonneg zero_le_one (pow_nonneg (inv_nonneg.mpr (expectedMeanDegree_nonneg (p n))) _)
  · have hdeg_t : (fun n ↦ (max 1 (expectedMeanDegree (p n))) ^ (2 * t)) =o[atTop]
        fun n ↦ (Fintype.card (V n) : ℝ) := by
      refine Asymptotics.IsBigO.trans_isLittleO (Asymptotics.IsBigO.of_bound 1
        (Eventually.of_forall fun n ↦ ?_)) hdeg
      rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      exact pow_le_pow_right₀ (le_max_left 1 _) (by omega)
    obtain ⟨η₀, hη₀_o, hη₀_ev⟩ := underreaching_exact_edist_approx ht1 hsp hdeg_t
    obtain ⟨K₀, hK₀, hset_ev⟩ := setIntegral_pow_moorePenroseSymmAdj_subboundary_le ht hsp
    rcases hAt_lb with ⟨c₀, hc₀, hAt_ev⟩
    rcases (isSparseEnsemble_def V p).mp hsp with ⟨hcard, _, _, _, _, _⟩
    let K : ℝ := 2 * K₀ / c₀
    let K' : ℝ := 2 * K
    refine ⟨K', by positivity, ?_⟩
    have hcard_pos : ∀ᶠ n in atTop, (0 : ℝ) < (Fintype.card (V n) : ℝ) :=
      hcard.eventually_gt_atTop 0
    have hmean_ge1 : ∀ᶠ n in atTop, 1 ≤ expectedMeanDegree (p n) :=
      hmean_top.eventually_ge_atTop 1
    have hdeg_card := eventually_pow_le_card_of_isLittleO hdeg
    have hη₀_small : ∀ᶠ n in atTop, (Fintype.card (V n) : ℝ) * |η₀ n| ≤ c₀ / 2 :=
      ((tendsto_card_mul_abs_zero_of_isLittleO hcard hη₀_o).eventually
        (Iio_mem_nhds (half_pos hc₀))).mono fun _ h ↦ h.le
    filter_upwards [hcard_pos, hmean_ge1, hdeg_card, hη₀_ev, hset_ev, hAt_ev, hη₀_small] with
      n hn_pos hd1 hdeg_le hn_η hn_set hn_At hn_small i j hij
    let μ := inhomogeneousRandomMeasure (V n) (p n)
    let S : Set (SimpleGraph (V n)) := {G : SimpleGraph (V n) | G.edist i j = (t : ℕ∞)}
    by_cases hAt : 0 < (expectedAdjMatrix (p n) ^ t) i j
    · have hAt_low := hn_At i j hij hAt
      have hη_le : |η₀ n| ≤ (1 / 2) * (expectedAdjMatrix (p n) ^ t) i j := by
        have h1 : |η₀ n| ≤ (c₀ / 2) / (Fintype.card (V n) : ℝ) := by
          rw [le_div_iff₀ hn_pos, mul_comm]; exact hn_small
        have hpow : (1 : ℝ) ≤ (expectedMeanDegree (p n)) ^ t := one_le_pow₀ hd1
        have h2 : (c₀ / 2) / (Fintype.card (V n) : ℝ) ≤
            (1 / 2) * (c₀ * (expectedMeanDegree (p n)) ^ t / (Fintype.card (V n) : ℝ)) := by
          rw [show (c₀ / 2) / (Fintype.card (V n) : ℝ) =
            (1 / 2) * (c₀ * 1 / (Fintype.card (V n) : ℝ)) by ring]; gcongr
        linarith [mul_le_mul_of_nonneg_left hAt_low (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have hmeas_ge :
          (c₀ / 2) * ((expectedMeanDegree (p n)) ^ t / (Fintype.card (V n) : ℝ)) ≤ μ.real S := by
        have h0 := hn_η i j hij; rw [abs_sub_comm] at h0
        have hhalf : (1 / 2) * (expectedAdjMatrix (p n) ^ t) i j ≤ μ.real S := by
          linarith [(le_abs_self _).trans h0, le_abs_self (η₀ n)]
        exact (le_trans (by ring_nf; exact le_rfl)
          (mul_le_mul_of_nonneg_left hAt_low (by norm_num : (0 : ℝ) ≤ 1 / 2))).trans hhalf
      have hcond_mul := integral_cond_le_of_setIntegral_le μ S
        (fun G ↦ (G.moorePenroseSymmAdj ^ r) i j)
        (fun G ↦ pow_moorePenroseSymmAdj_nonneg G r i j) (hn_set hd1 i j hij) hmeas_ge
      have hden_pos :
          0 < (c₀ / 2) * ((expectedMeanDegree (p n)) ^ t / (Fintype.card (V n) : ℝ)) := by
        positivity
      have h1 := (mul_le_mul_of_nonneg_left hcond_mul (inv_nonneg.mpr hden_pos.le)).trans_eq'
        (by rw [inv_mul_cancel_left₀ hden_pos.ne'])
      have hd_pos : 0 < expectedMeanDegree (p n) := lt_of_lt_of_le zero_lt_one hd1
      have hsplit : ∫ G, (G.moorePenroseSymmAdj ^ r) i j ∂(μ[| S]) ≤
          K * (expectedMeanDegree (p n))⁻¹ ^ ((r + t + 1) / 2) +
            K * (Fintype.card (V n) : ℝ)⁻¹ :=
        h1.trans_eq (by dsimp [K]; field_simp [hc₀.ne', hd_pos.ne', hn_pos.ne'])
      rw [max_eq_right hd1] at hdeg_le
      have hinv_le : (Fintype.card (V n) : ℝ)⁻¹ ≤
          (expectedMeanDegree (p n))⁻¹ ^ ((r + t + 1) / 2) := by
        rw [inv_pow]
        exact inv_anti₀ (pow_pos hd_pos _)
          ((pow_le_pow_right₀ hd1 (by omega : (r + t + 1) / 2 ≤ 2 * r)).trans hdeg_le)
      have hK_le := mul_le_mul_of_nonneg_left hinv_le (by positivity : 0 ≤ K)
      refine hsplit.trans ?_; dsimp [K']; linarith
    · have hAt0 : (expectedAdjMatrix (p n) ^ t) i j = 0 :=
        le_antisymm (not_lt.mp hAt) (pow_expectedAdjMatrix_nonneg (p n) t i j)
      have hp0 := SimpleGraph.measureReal_edist_eq_zero_of_pow_expectedAdjMatrix_eq_zero (p n)
        (by simpa [Nat.sub_add_cancel ht1] using hAt0 :
          (expectedAdjMatrix (p n) ^ ((t - 1) + 1)) i j = 0)
      rw [Nat.sub_add_cancel ht1, measureReal_def, ENNReal.toReal_eq_zero_iff] at hp0
      rw [ProbabilityTheory.cond_eq_zero_of_meas_eq_zero (hp0.resolve_right (measure_ne_top μ S))]
      simp only [integral_zero_measure]; positivity

/-- Quantitative bridge from the `lemma:underreaching` (`main.tex:1282`) non-vanishing edge and
no-bottlenecks conditions to the uniform positive-entry lower bound `hAr_lb` used in
`condExp_pow_moorePenroseSymmAdj_boundary_le`,
`condExp_pow_moorePenroseSymmAdj_boundary_symm_approx`, and
`condExp_pow_moorePenroseSymmAdj_subboundary_isBigO`. -/
theorem expectedAdjMatrix_pow_lb_of_no_bottlenecks {V : ℕ → Type*} [∀ n, Fintype (V n)]
    [∀ n, DecidableEq (V n)] {p : ∀ n, Sym2 (V n) → unitInterval}
    {c_e c_nb : ℝ} (hc_e : 0 < c_e) (hc_nb : 0 < c_nb)
    (hcard_pos : ∀ᶠ n in atTop, 0 < Fintype.card (V n))
    (hpos_edge : ∀ᶠ n in atTop, ∀ u v : V n, 0 < expectedAdjMatrix (p n) u v →
      c_e * expectedMeanDegree (p n) / (Fintype.card (V n) : ℝ) ≤ expectedAdjMatrix (p n) u v)
    (hno_bn : ∀ᶠ n in atTop, ∀ u v : V n,
      0 < (expectedAdjMatrix (p n) ^ 2) u v →
      c_nb * (Fintype.card (V n) : ℝ) ≤
        ((Finset.univ.filter fun k : V n ↦
          k ≠ u ∧ k ≠ v ∧ 0 < expectedAdjMatrix (p n) u k ∧
            0 < expectedAdjMatrix (p n) k v).card : ℝ))
    {r : ℕ} (hr : 1 ≤ r) :
    ∃ c₀ > 0, ∀ᶠ n in atTop, ∀ i j : V n, i ≠ j →
      0 < (expectedAdjMatrix (p n) ^ r) i j →
      c₀ * (expectedMeanDegree (p n)) ^ r / (Fintype.card (V n) : ℝ) ≤
        (expectedAdjMatrix (p n) ^ r) i j := by
  obtain ⟨c₀, hc₀, hev⟩ := expectedAdjMatrix_pow_lb_all hc_e hc_nb hcard_pos hpos_edge
    hno_bn r hr
  exact ⟨c₀, hc₀, hev.mono fun n hn i j _ hij ↦ hn i j hij⟩

/-- Lemma `lemma:sbm_homophily` diagonal length-2 ingredient (`eq:expect_adj2_lambda0`):
unconditionally along any sparse ensemble `IsSparseEnsemble V p`,
`E[(Â_sym ^ 2)_{ii}] ≤ (1 + ε n) ∑_{j ≠ i} E[d_i]⁻¹ E[d_j]⁻¹ E[A_{ij}]`. -/
theorem expect_pow_moorePenroseSymmAdj_two_diag_le {V : ℕ → Type*} [∀ n, Fintype (V n)]
    [∀ n, DecidableEq (V n)] {p : ∀ n, Sym2 (V n) → unitInterval}
    (hsp : IsSparseEnsemble V p) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ i : V n,
        ∫ G, (G.moorePenroseSymmAdj ^ 2) i i ∂(inhomogeneousRandomMeasure (V n) (p n)) ≤
          (1 + ε n) *
            (∑ j ∈ Finset.univ.erase i,
              (expectedDegreeVec (p n) i)⁻¹ * (expectedDegreeVec (p n) j)⁻¹ *
                expectedAdjMatrix (p n) i j) := by
  rcases (isSparseEnsemble_def V p).mp hsp with
    ⟨hcard, _, hdeg_pos, ⟨C, hC, hA_le⟩, ⟨c₁, _, hc₁, _, hdeg_cmp⟩, _⟩
  let δ : ℕ → ℝ := fun n ↦ (2 : ℝ) * C / (c₁ * (Fintype.card (V n) : ℝ))
  have hδ_lim : Tendsto δ atTop (𝓝 0) :=
    ((tendsto_const_nhds (x := (2 : ℝ) * C / c₁)).div_atTop hcard).congr
      fun n ↦ by dsimp [δ]; ring
  let ε : ℕ → ℝ := fun n ↦ ((1 - δ n)⁻¹) ^ 2 - 1
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    have hsub : Tendsto (fun n ↦ 1 - δ n) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hδ_lim
    simpa [ε] using ((hsub.inv₀ one_ne_zero).pow 2).sub (tendsto_const_nhds (x := (1 : ℝ)))
  refine ⟨ε, hε_lim, ?_⟩
  have hcard_pos : ∀ᶠ n in atTop, 0 < Fintype.card (V n) :=
    (hcard.eventually_gt_atTop 0).mono fun n hn ↦ Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hn
  have hδ_small : ∀ᶠ n in atTop, δ n ≤ 1 / 2 :=
    (hδ_lim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ h ↦ h.le
  filter_upwards [hcard_pos, hdeg_pos, hA_le, hdeg_cmp, hδ_small] with
    n hn_pos hpos hnA hncmp hδ_le i
  have h1δ_pos : 0 < 1 - δ n := by linarith
  have h1δ_inv_nonneg : 0 ≤ (1 - δ n)⁻¹ := inv_nonneg.mpr h1δ_pos.le
  have hle_pair : ∀ (j : V n) (u : V n), u ∈ ({i, j} : Finset (V n)) →
      0 < extExpectedDeg (p n) {i, j} u ∧
      (1 - Real.exp (-extExpectedDeg (p n) {i, j} u)) / extExpectedDeg (p n) {i, j} u ≤
        (1 - δ n)⁻¹ * (expectedDegreeVec (p n) u)⁻¹ := fun j u hu ↦
    extExpectedDeg_one_sub_exp_div_le (p n) h1δ_pos (hpos u)
      (extExpectedDeg_ge_one_sub_mul_of_sparse (p n) hC hc₁ hn_pos hnA (fun w ↦ (hncmp w).1) rfl
        (Finset.card_insert_le i {j}) hu)
  have hext_pos : ∀ j : V n, j ≠ i →
      0 < extExpectedDeg (p n) {i, j} i ∧ 0 < extExpectedDeg (p n) {i, j} j := fun j _ ↦
    ⟨(hle_pair j i (by simp)).1, (hle_pair j j (by simp)).1⟩
  refine (SimpleGraph.integral_pow_moorePenroseSymmAdj_two_diag_le (p n) i hext_pos).trans ?_
  have hfilt : Finset.univ.filter (· ≠ i) = Finset.univ.erase i := Finset.filter_ne' Finset.univ i
  rw [hfilt, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  obtain ⟨_, hi_le⟩ := hle_pair j i (by simp)
  obtain ⟨hpos_j, hj_le⟩ := hle_pair j j (by simp)
  have hj_num : 0 ≤ 1 - Real.exp (-extExpectedDeg (p n) {i, j} j) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hpos_j.le))
  have hmul := mul_le_mul hi_le hj_le (div_nonneg hj_num hpos_j.le)
    (mul_nonneg h1δ_inv_nonneg (inv_nonneg.mpr (hpos i).le))
  have hprod := mul_le_mul_of_nonneg_left hmul (expectedAdjMatrix_nonneg (p n) i j)
  rw [← mul_assoc] at hprod; refine hprod.trans_eq ?_; dsimp [ε]; ring

end SparseEnsembles

end Papers.arxiv_2508_17822
