module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhun Gou, Nan-Jing Huang, Jian-Hao Kang,
   Jen-Chih Yao, "Nash Equilibria of Noncooperative/Mixed Differential Games with Density
   Constraints in Infinite Dimensions", arXiv:2508.07623 (v2), https://arxiv.org/abs/2508.07623.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpOrder
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Order.ProjIcc

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Function Spaces, Density Constraints, and State Trajectories for Differential Games

This module develops the functional-analytic Hilbert carriers, admissible density constraint sets,
Hilbert metric projections, interval-integration calculus on compact time intervals, and forward
controlled demand trajectories for noncooperative and mixed differential games with density
constraints in infinite dimensions, formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2508_07623.spatialMeasure`, `Papers.arxiv_2508_07623.SpatialL2`,
  `Papers.arxiv_2508_07623.MarketL2`, `Papers.arxiv_2508_07623.constL2`,
  `Papers.arxiv_2508_07623.vecConstL2`, `Papers.arxiv_2508_07623.marketBasisConst`:
  spatial Lebesgue measure on `[a, b]`, Hilbert spaces `L^2([a, b], ℝ)` and `L^2([a, b], ℝ)^n`,
  embedded constant functions, and coordinate constant vectors.
- `Papers.arxiv_2508_07623.admissibleDensitySet`, `Papers.arxiv_2508_07623.admissibleMarketSet`,
  `Papers.arxiv_2508_07623.nonnegMarketCone`, `Papers.arxiv_2508_07623.perturbedMarketSet`,
  `Papers.arxiv_2508_07623.marketProjection`:
  admissible density constraint sets, their nonemptiness, closedness, completeness, and convexity,
  and the Hilbert metric projection onto `U^n`.
- `Papers.arxiv_2508_07623.iccExtend`, `Papers.arxiv_2508_07623.iccIntegral`,
  `Papers.arxiv_2508_07623.clm_iccIntegral_comm`,
  `Papers.arxiv_2508_07623.existsUnique_forward_volterra`:
  interval-integration API and Banach-space Volterra contraction existence and uniqueness on
  compact time intervals `[s, T]`.
- `Papers.arxiv_2508_07623.DifferentialGame`, `Papers.arxiv_2508_07623.stateDriftCurve`,
  `Papers.arxiv_2508_07623.IsStateTrajectory`,
  `Papers.arxiv_2508_07623.existsUnique_stateTrajectory`,
  `Papers.arxiv_2508_07623.stateTrajectory`:
  linear-quadratic differential game data structure, forward demand differential equation
  solutions, equivalence of integral and differential forms, and unique existence.

## Source correspondence

Anchored to `Gou-2025_Cournot_game.tex` (`arXiv:2508.07623v2`):

- Section 1 & Section 2 notations (`H`, `H^n`, `U`, `U^n`, `\overline{U}^n`, Eq. (26)):
  `spatialMeasure`, `SpatialL2`, `MarketL2`, `constL2`, `vecConstL2`, `marketBasisConst`,
  `admissibleDensitySet`, `admissibleMarketSet`, `nonnegMarketCone`, `perturbedMarketSet`,
  `marketProjection`.
- Eq. (2) and Lemma 2.1:
  `iccExtend`, `iccIntegral`, `clm_iccIntegral_comm`, `DifferentialGame`, `stateDriftCurve`,
  `IsStateTrajectory`, `isStateTrajectory_iff_hasDerivWithinAt`, `existsUnique_forward_volterra`,
  `existsUnique_stateTrajectory`, `stateTrajectory`, `stateTrajectory_sub_eq`.
-/

public section

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace RealInnerProductSpace ENNReal NNReal

namespace Papers.arxiv_2508_07623

/-! ### Section 1: Canonical Hilbert Carriers -/

/-- Lebesgue measure restricted to the compact production-quantity interval `[a, b] ⊆ ℝ`. -/
noncomputable abbrev spatialMeasure (a b : ℝ) : Measure ℝ :=
  volume.restrict (Icc a b)

/-- Finite-measure witness for `spatialMeasure a b`. -/
theorem isFiniteMeasure_spatialMeasure (a b : ℝ) : IsFiniteMeasure (spatialMeasure a b) :=
  inferInstance

/-- Real-valued measure of `Set.univ` under `spatialMeasure a b` when `a ≤ b`. -/
theorem spatialMeasure_real_univ {a b : ℝ} (hab : a ≤ b) :
    (spatialMeasure a b).real univ = b - a := by
  simp [spatialMeasure, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

/-- The spatial Hilbert space `L^2([a, b], ℝ)` of square-integrable real functions on `[a, b]`. -/
noncomputable abbrev SpatialL2 (a b : ℝ) : Type :=
  Lp ℝ 2 (spatialMeasure a b)

/-- The product Hilbert space `L^2([a, b], ℝ)^n` across `n` markets. -/
noncomputable abbrev MarketL2 (a b : ℝ) (n : ℕ) : Type :=
  PiLp 2 (fun _ : Fin n ↦ SpatialL2 a b)

/-- Constant function `x ↦ c` embedded in `SpatialL2 a b`. -/
@[expose]
noncomputable def constL2 (a b c : ℝ) : SpatialL2 a b :=
  Lp.const 2 (spatialMeasure a b) c

/-- Definitional unfolding of `constL2`. -/
theorem constL2_def (a b c : ℝ) : constL2 a b c = Lp.const 2 (spatialMeasure a b) c :=
  rfl

/-- Almost-everywhere evaluation of `constL2 a b c` on `[a, b]`. -/
theorem coeFn_constL2 (a b c : ℝ) :
    (constL2 a b c : ℝ → ℝ) =ᵐ[spatialMeasure a b] fun _ ↦ c :=
  Lp.coeFn_const 2 (spatialMeasure a b) c

@[simp, grind =]
theorem constL2_zero (a b : ℝ) : constL2 a b 0 = 0 :=
  map_zero (Lp.const 2 (spatialMeasure a b))

@[simp, grind =]
theorem constL2_add (a b c₁ c₂ : ℝ) :
    constL2 a b (c₁ + c₂) = constL2 a b c₁ + constL2 a b c₂ :=
  map_add (Lp.const 2 (spatialMeasure a b)) c₁ c₂

@[simp, grind =]
theorem constL2_neg (a b c : ℝ) : constL2 a b (-c) = -constL2 a b c :=
  map_neg (Lp.const 2 (spatialMeasure a b)) c

@[simp, grind =]
theorem constL2_sub (a b c₁ c₂ : ℝ) :
    constL2 a b (c₁ - c₂) = constL2 a b c₁ - constL2 a b c₂ :=
  map_sub (Lp.const 2 (spatialMeasure a b)) c₁ c₂

@[simp, grind =]
theorem constL2_smul (a b r c : ℝ) : constL2 a b (r * c) = r • constL2 a b c :=
  (Lp.constₗ 2 (spatialMeasure a b) ℝ).map_smul r c

/-- Monotonicity of `constL2 a b` with respect to the `L^2` partial order. -/
theorem constL2_mono {a b c₁ c₂ : ℝ} (h : c₁ ≤ c₂) : constL2 a b c₁ ≤ constL2 a b c₂ := by
  rw [← Lp.coeFn_le]
  filter_upwards [coeFn_constL2 a b c₁, coeFn_constL2 a b c₂] with x hx₁ hx₂
  rw [hx₁, hx₂]
  exact h

/-- Integrability of any `f : SpatialL2 a b` on `[a, b]`. -/
theorem integrable_spatialL2 (a b : ℝ) (f : SpatialL2 a b) :
    Integrable (f : ℝ → ℝ) (spatialMeasure a b) :=
  memLp_one_iff_integrable.mp ((Lp.memLp f).mono_exponent (by norm_num))

/-- Inner product with `constL2 a b c` on the right equals `c` times the integral over `[a, b]`. -/
theorem inner_constL2_right (a b : ℝ) (f : SpatialL2 a b) (c : ℝ) :
    ⟪f, constL2 a b c⟫ = c * ∫ x in Icc a b, f x := by
  rw [L2.inner_def]
  have hae : (fun x ↦ ⟪(f : ℝ → ℝ) x, (constL2 a b c : ℝ → ℝ) x⟫) =ᵐ[spatialMeasure a b]
      fun x ↦ c * f x := by
    filter_upwards [coeFn_constL2 a b c] with x hx
    simp [hx]
  rw [integral_congr_ae hae, integral_const_mul]

/-- Inner product with `constL2 a b c` on the left equals `c` times the integral over `[a, b]`. -/
theorem inner_constL2_left (a b : ℝ) (c : ℝ) (f : SpatialL2 a b) :
    ⟪constL2 a b c, f⟫ = c * ∫ x in Icc a b, f x := by
  rw [real_inner_comm, inner_constL2_right]

/-- Inner product with the constant `1` function in `SpatialL2 a b` computes the integral. -/
@[simp, grind =]
theorem inner_constL2_one_right (a b : ℝ) (f : SpatialL2 a b) :
    ⟪f, constL2 a b 1⟫ = ∫ x in Icc a b, f x := by
  rw [inner_constL2_right, one_mul]

/-- Inner product with `constL2 a b 1` on the left computes the integral over `[a, b]`. -/
@[simp, grind =]
theorem inner_constL2_one_left (a b : ℝ) (f : SpatialL2 a b) :
    ⟪constL2 a b 1, f⟫ = ∫ x in Icc a b, f x := by
  rw [inner_constL2_left, one_mul]

/-- Squared norm of `constL2 a b c` on `[a, b]` when `a ≤ b`. -/
theorem norm_constL2_sq {a b : ℝ} (hab : a ≤ b) (c : ℝ) :
    ‖constL2 a b c‖ ^ 2 = (b - a) * c ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_constL2_right]
  have hae : (constL2 a b c : ℝ → ℝ) =ᵐ[spatialMeasure a b] fun _ ↦ c := coeFn_constL2 a b c
  change c * ∫ x, (constL2 a b c : ℝ → ℝ) x ∂spatialMeasure a b = (b - a) * c ^ 2
  rw [integral_congr_ae hae, MeasureTheory.integral_const, spatialMeasure_real_univ hab,
    smul_eq_mul]
  ring

/-- Spatial-constant vector in `MarketL2 a b n` induced by `v : EuclideanSpace ℝ (Fin n)`. -/
@[expose]
noncomputable def vecConstL2 (a b : ℝ) {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) : MarketL2 a b n :=
  WithLp.toLp 2 (fun i ↦ constL2 a b (v i))

/-- Definitional unfolding of `vecConstL2`. -/
theorem vecConstL2_def (a b : ℝ) {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    vecConstL2 a b v = WithLp.toLp 2 (fun i ↦ constL2 a b (v i)) :=
  rfl

@[simp, grind =]
theorem vecConstL2_apply (a b : ℝ) {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    vecConstL2 a b v i = constL2 a b (v i) :=
  rfl

@[simp, grind =]
theorem vecConstL2_zero (a b : ℝ) (n : ℕ) :
    vecConstL2 a b (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  ext i
  simp

@[simp, grind =]
theorem vecConstL2_add (a b : ℝ) {n : ℕ} (v₁ v₂ : EuclideanSpace ℝ (Fin n)) :
    vecConstL2 a b (v₁ + v₂) = vecConstL2 a b v₁ + vecConstL2 a b v₂ := by
  ext i
  simp

@[simp, grind =]
theorem vecConstL2_neg (a b : ℝ) {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    vecConstL2 a b (-v) = -vecConstL2 a b v := by
  ext i
  simp

@[simp, grind =]
theorem vecConstL2_sub (a b : ℝ) {n : ℕ} (v₁ v₂ : EuclideanSpace ℝ (Fin n)) :
    vecConstL2 a b (v₁ - v₂) = vecConstL2 a b v₁ - vecConstL2 a b v₂ := by
  ext i
  simp

@[simp, grind =]
theorem vecConstL2_smul (a b : ℝ) {n : ℕ} (r : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    vecConstL2 a b (r • v) = r • vecConstL2 a b v := by
  ext i
  simp

/-- Squared `MarketL2` norm of `vecConstL2 a b v` equals `(b - a) * ‖v‖ ^ 2` when `a ≤ b`. -/
theorem norm_vecConstL2_sq {a b : ℝ} (hab : a ≤ b) {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ‖vecConstL2 a b v‖ ^ 2 = (b - a) * ‖v‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  simp only [vecConstL2_apply, norm_constL2_sq hab, Real.norm_eq_abs, sq_abs, ← Finset.mul_sum]

/-- The `i`-th coordinate constant vector `e_i` in `MarketL2 a b n`, equal to `1` in coordinate
`i` and `0` in all other coordinates. -/
@[expose]
noncomputable def marketBasisConst (a b : ℝ) (n : ℕ) (i : Fin n) : MarketL2 a b n :=
  WithLp.toLp 2 (Pi.single i (constL2 a b 1))

/-- Definitional unfolding of `marketBasisConst`. -/
theorem marketBasisConst_def (a b : ℝ) (n : ℕ) (i : Fin n) :
    marketBasisConst a b n i = WithLp.toLp 2 (Pi.single i (constL2 a b 1)) :=
  rfl

@[simp, grind =]
theorem marketBasisConst_apply (a b : ℝ) (n : ℕ) (i j : Fin n) :
    marketBasisConst a b n i j = (Pi.single i (constL2 a b 1) : Fin n → SpatialL2 a b) j :=
  rfl

/-- Inner product in `MarketL2 a b n` against `marketBasisConst a b n i` extracts the `L^2` inner
product of `u i` with the constant `1` function. -/
@[simp, grind =]
theorem inner_marketBasisConst (a b : ℝ) {n : ℕ} (u : MarketL2 a b n) (i : Fin n) :
    ⟪u, marketBasisConst a b n i⟫ = ⟪u i, constL2 a b 1⟫ := by
  rw [PiLp.inner_apply, Finset.sum_eq_single i]
  · change ⟪u i, marketBasisConst a b n i i⟫ = ⟪u i, constL2 a b 1⟫
    rw [marketBasisConst_apply, Pi.single_eq_same]
  · intro j _ hji
    change ⟪u j, marketBasisConst a b n i j⟫ = 0
    rw [marketBasisConst_apply, Pi.single_eq_of_ne hji, inner_zero_right]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- Nontriviality of `SpatialL2 a b` when `a < b`. -/
theorem nontrivial_spatialL2 {a b : ℝ} (hab : a < b) : Nontrivial (SpatialL2 a b) := by
  refine ⟨⟨constL2 a b 1, 0, fun h ↦ ?_⟩⟩
  have hsq := norm_constL2_sq hab.le 1
  rw [h, norm_zero] at hsq
  linarith

/-- Nontriviality of `MarketL2 a b n` when `a < b` and `n ≠ 0`. -/
theorem nontrivial_marketL2 {a b : ℝ} (hab : a < b) {n : ℕ} [NeZero n] :
    Nontrivial (MarketL2 a b n) := by
  have i0 : Fin n := ⟨0, NeZero.pos n⟩
  refine ⟨⟨marketBasisConst a b n i0, 0, fun h ↦ ?_⟩⟩
  have hi : marketBasisConst a b n i0 i0 = 0 := congrArg (fun v : MarketL2 a b n ↦ v i0) h
  rw [marketBasisConst_apply, Pi.single_eq_same] at hi
  have hsq := norm_constL2_sq hab.le 1
  rw [hi, norm_zero] at hsq
  linarith

/-! ### Section 2: Admissible Density Sets and Hilbert Projection -/

/-- Admissible density set `U = {v ∈ H | ⟪v, 1⟫_H = 1 ∧ v(x) ≥ 0 a.e.}` in `SpatialL2 a b`. -/
@[expose]
def admissibleDensitySet (a b : ℝ) : Set (SpatialL2 a b) :=
  {v | ⟪v, constL2 a b 1⟫ = 1 ∧ ∀ᵐ x ∂spatialMeasure a b, 0 ≤ v x}

/-- Definitional unfolding of `admissibleDensitySet`. -/
theorem admissibleDensitySet_def (a b : ℝ) :
    admissibleDensitySet a b =
      {v | ⟪v, constL2 a b 1⟫ = 1 ∧ ∀ᵐ x ∂spatialMeasure a b, 0 ≤ v x} :=
  rfl

@[simp, grind =]
theorem mem_admissibleDensitySet_iff {a b : ℝ} {v : SpatialL2 a b} :
    v ∈ admissibleDensitySet a b ↔
      ⟪v, constL2 a b 1⟫ = 1 ∧ ∀ᵐ x ∂spatialMeasure a b, 0 ≤ v x :=
  Iff.rfl

/-- Integral identity for any admissible density `v ∈ admissibleDensitySet a b`. -/
theorem admissibleDensitySet_integral_eq_one {a b : ℝ} {v : SpatialL2 a b}
    (hv : v ∈ admissibleDensitySet a b) : ∫ x in Icc a b, v x = 1 := by
  have h := hv.1
  rwa [inner_constL2_one_right] at h

/-- Almost-everywhere nonnegativity for any admissible density `v ∈ admissibleDensitySet a b`. -/
theorem admissibleDensitySet_ae_nonneg {a b : ℝ} {v : SpatialL2 a b}
    (hv : v ∈ admissibleDensitySet a b) : ∀ᵐ x ∂spatialMeasure a b, 0 ≤ v x :=
  hv.2

/-- Product admissible density set `U^n` in `MarketL2 a b n`. -/
@[expose]
def admissibleMarketSet (a b : ℝ) (n : ℕ) : Set (MarketL2 a b n) :=
  {u | ∀ i : Fin n, ⟪u, marketBasisConst a b n i⟫ = 1 ∧ ∀ᵐ x ∂spatialMeasure a b, 0 ≤ u i x}

/-- Definitional unfolding of `admissibleMarketSet`. -/
theorem admissibleMarketSet_def (a b : ℝ) (n : ℕ) :
    admissibleMarketSet a b n =
      {u | ∀ i : Fin n, ⟪u, marketBasisConst a b n i⟫ = 1 ∧
        ∀ᵐ x ∂spatialMeasure a b, 0 ≤ u i x} :=
  rfl

/-- Basis inner-product characterization of `admissibleMarketSet`. -/
theorem mem_admissibleMarketSet_iff_basis {a b : ℝ} {n : ℕ} {u : MarketL2 a b n} :
    u ∈ admissibleMarketSet a b n ↔
      ∀ i : Fin n, ⟪u, marketBasisConst a b n i⟫ = 1 ∧ ∀ᵐ x ∂spatialMeasure a b, 0 ≤ u i x :=
  Iff.rfl

/-- Coordinatewise characterization of `admissibleMarketSet` via `admissibleDensitySet`. -/
@[simp, grind =]
theorem mem_admissibleMarketSet_iff {a b : ℝ} {n : ℕ} {u : MarketL2 a b n} :
    u ∈ admissibleMarketSet a b n ↔ ∀ i : Fin n, u i ∈ admissibleDensitySet a b := by
  rw [mem_admissibleMarketSet_iff_basis]
  refine forall_congr' fun i ↦ ?_
  rw [inner_marketBasisConst, mem_admissibleDensitySet_iff]

/-- Coordinatewise nonnegative cone `\overline{U}^n` in `MarketL2 a b n`. -/
@[expose]
def nonnegMarketCone (a b : ℝ) (n : ℕ) : Set (MarketL2 a b n) :=
  {v | ∀ i : Fin n, ∀ᵐ x ∂spatialMeasure a b, 0 ≤ v i x}

/-- Definitional unfolding of `nonnegMarketCone`. -/
theorem nonnegMarketCone_def (a b : ℝ) (n : ℕ) :
    nonnegMarketCone a b n = {v | ∀ i : Fin n, ∀ᵐ x ∂spatialMeasure a b, 0 ≤ v i x} :=
  rfl

@[simp, grind =]
theorem mem_nonnegMarketCone_iff {a b : ℝ} {n : ℕ} {v : MarketL2 a b n} :
    v ∈ nonnegMarketCone a b n ↔ ∀ i : Fin n, ∀ᵐ x ∂spatialMeasure a b, 0 ≤ v i x :=
  Iff.rfl

/-- Inclusion of `admissibleMarketSet` in `nonnegMarketCone`. -/
theorem admissibleMarketSet_subset_nonnegMarketCone (a b : ℝ) (n : ℕ) :
    admissibleMarketSet a b n ⊆ nonnegMarketCone a b n :=
  fun _ hu i ↦ (mem_admissibleMarketSet_iff.mp hu i).2

/-- Perturbed admissible density set `U_ε^n` in `MarketL2 a b n` with integral target `1 + ε₁` and
coordinatewise lower bounds `ε₂ i`. -/
@[expose]
def perturbedMarketSet (a b : ℝ) {n : ℕ} (ε₁ : ℝ) (ε₂ : EuclideanSpace ℝ (Fin n)) :
    Set (MarketL2 a b n) :=
  {v | ∀ i : Fin n, ⟪v, marketBasisConst a b n i⟫ = 1 + ε₁ ∧
    ∀ᵐ x ∂spatialMeasure a b, ε₂ i ≤ v i x}

/-- Definitional unfolding of `perturbedMarketSet`. -/
theorem perturbedMarketSet_def (a b : ℝ) {n : ℕ} (ε₁ : ℝ) (ε₂ : EuclideanSpace ℝ (Fin n)) :
    perturbedMarketSet a b ε₁ ε₂ =
      {v | ∀ i : Fin n, ⟪v, marketBasisConst a b n i⟫ = 1 + ε₁ ∧
        ∀ᵐ x ∂spatialMeasure a b, ε₂ i ≤ v i x} :=
  rfl

@[simp, grind =]
theorem mem_perturbedMarketSet_iff {a b : ℝ} {n : ℕ} {ε₁ : ℝ} {ε₂ : EuclideanSpace ℝ (Fin n)}
    {v : MarketL2 a b n} :
    v ∈ perturbedMarketSet a b ε₁ ε₂ ↔
      ∀ i : Fin n, ⟪v, marketBasisConst a b n i⟫ = 1 + ε₁ ∧
        ∀ᵐ x ∂spatialMeasure a b, ε₂ i ≤ v i x :=
  Iff.rfl

@[simp]
theorem perturbedMarketSet_zero (a b : ℝ) (n : ℕ) :
    perturbedMarketSet a b 0 (0 : EuclideanSpace ℝ (Fin n)) = admissibleMarketSet a b n := by
  ext v
  simp [perturbedMarketSet_def, admissibleMarketSet_def]

private lemma ae_const_le_iff_le_spatialL2 (a b c : ℝ) (v : SpatialL2 a b) :
    (∀ᵐ x ∂spatialMeasure a b, c ≤ v x) ↔ constL2 a b c ≤ v := by
  rw [← Lp.coeFn_le]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [coeFn_constL2 a b c, h] with x hcx hx
    rw [hcx]
    exact hx
  · filter_upwards [coeFn_constL2 a b c, h] with x hcx hx
    rwa [hcx] at hx

private lemma ae_const_le_comb_spatialL2 {a b c r₁ r₂ : ℝ} {v₁ v₂ : SpatialL2 a b}
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hr : r₁ + r₂ = 1)
    (h₁ : ∀ᵐ x ∂spatialMeasure a b, c ≤ v₁ x) (h₂ : ∀ᵐ x ∂spatialMeasure a b, c ≤ v₂ x) :
    ∀ᵐ x ∂spatialMeasure a b, c ≤ (r₁ • v₁ + r₂ • v₂ : SpatialL2 a b) x := by
  filter_upwards [Lp.coeFn_add (r₁ • v₁) (r₂ • v₂), Lp.coeFn_smul r₁ v₁, Lp.coeFn_smul r₂ v₂,
    h₁, h₂] with x hadd hsm₁ hsm₂ hx₁ hx₂
  rw [hadd, Pi.add_apply, hsm₁, hsm₂, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  calc c = (r₁ + r₂) * c := by rw [hr, one_mul]
    _ = r₁ * c + r₂ * c := add_mul r₁ r₂ c
    _ ≤ r₁ * v₁ x + r₂ * v₂ x :=
        add_le_add (mul_le_mul_of_nonneg_left hx₁ hr₁) (mul_le_mul_of_nonneg_left hx₂ hr₂)

private lemma isClosed_ae_const_le_spatialL2 (a b c : ℝ) :
    IsClosed {v : SpatialL2 a b | ∀ᵐ x ∂spatialMeasure a b, c ≤ v x} := by
  have heq : {v : SpatialL2 a b | ∀ᵐ x ∂spatialMeasure a b, c ≤ v x} = Ici (constL2 a b c) := by
    ext v
    exact ae_const_le_iff_le_spatialL2 a b c v
  rw [heq]
  exact isClosed_Ici

private lemma continuous_marketCoord (a b : ℝ) {n : ℕ} (i : Fin n) :
    Continuous (fun u : MarketL2 a b n ↦ u i) :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ SpatialL2 a b) i).continuous

/-- Uniform density `constL2 a b (b - a)⁻¹` belongs to `admissibleDensitySet a b` when `a < b`. -/
theorem constL2_inv_sub_mem_admissibleDensitySet {a b : ℝ} (hab : a < b) :
    constL2 a b (b - a)⁻¹ ∈ admissibleDensitySet a b := by
  have hsub : 0 < b - a := sub_pos.mpr hab
  rw [mem_admissibleDensitySet_iff, inner_constL2_one_right]
  refine ⟨?_, ?_⟩
  · change ∫ x, (constL2 a b (b - a)⁻¹ : ℝ → ℝ) x ∂spatialMeasure a b = 1
    rw [integral_congr_ae (coeFn_constL2 a b (b - a)⁻¹), MeasureTheory.integral_const,
      spatialMeasure_real_univ hab.le, smul_eq_mul, mul_inv_cancel₀ hsub.ne']
  · filter_upwards [coeFn_constL2 a b (b - a)⁻¹] with x hx
    rw [hx]
    exact inv_nonneg.mpr hsub.le

/-- Nonemptiness of `admissibleDensitySet a b` when `a < b`. -/
theorem nonempty_admissibleDensitySet {a b : ℝ} (hab : a < b) :
    (admissibleDensitySet a b).Nonempty :=
  ⟨constL2 a b (b - a)⁻¹, constL2_inv_sub_mem_admissibleDensitySet hab⟩

/-- Closedness of `admissibleDensitySet a b` in `SpatialL2 a b`. -/
theorem isClosed_admissibleDensitySet (a b : ℝ) : IsClosed (admissibleDensitySet a b) := by
  have heq : admissibleDensitySet a b =
      {v : SpatialL2 a b | ⟪v, constL2 a b 1⟫ = 1} ∩
        {v : SpatialL2 a b | ∀ᵐ x ∂spatialMeasure a b, 0 ≤ v x} := rfl
  rw [heq]
  exact (isClosed_eq (continuous_id.inner continuous_const) continuous_const).inter
    (isClosed_ae_const_le_spatialL2 a b 0)

/-- Completeness of `admissibleDensitySet a b`. -/
theorem isComplete_admissibleDensitySet (a b : ℝ) : IsComplete (admissibleDensitySet a b) :=
  (isClosed_admissibleDensitySet a b).isComplete

/-- Convexity of `admissibleDensitySet a b`. -/
theorem convex_admissibleDensitySet (a b : ℝ) : Convex ℝ (admissibleDensitySet a b) := by
  intro v₁ hv₁ v₂ hv₂ r₁ r₂ hr₁ hr₂ hr
  rw [mem_admissibleDensitySet_iff] at hv₁ hv₂ ⊢
  refine ⟨?_, ae_const_le_comb_spatialL2 hr₁ hr₂ hr hv₁.2 hv₂.2⟩
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hv₁.1, hv₂.1]
  linarith

/-- Nonemptiness of `admissibleMarketSet a b n` when `a < b`. -/
theorem nonempty_admissibleMarketSet {a b : ℝ} (hab : a < b) (n : ℕ) :
    (admissibleMarketSet a b n).Nonempty :=
  ⟨WithLp.toLp 2 (fun _ ↦ constL2 a b (b - a)⁻¹),
    mem_admissibleMarketSet_iff.mpr fun _ ↦ constL2_inv_sub_mem_admissibleDensitySet hab⟩

/-- Closedness of `admissibleMarketSet a b n` in `MarketL2 a b n`. -/
theorem isClosed_admissibleMarketSet (a b : ℝ) (n : ℕ) :
    IsClosed (admissibleMarketSet a b n) := by
  have heq : admissibleMarketSet a b n =
      ⋂ i : Fin n, (fun u : MarketL2 a b n ↦ u i) ⁻¹' admissibleDensitySet a b := by
    ext u
    simp
  rw [heq]
  exact isClosed_iInter fun i ↦
    (isClosed_admissibleDensitySet a b).preimage (continuous_marketCoord a b i)

/-- Completeness of `admissibleMarketSet a b n`. -/
theorem isComplete_admissibleMarketSet (a b : ℝ) (n : ℕ) :
    IsComplete (admissibleMarketSet a b n) :=
  (isClosed_admissibleMarketSet a b n).isComplete

/-- Convexity of `admissibleMarketSet a b n`. -/
theorem convex_admissibleMarketSet (a b : ℝ) (n : ℕ) :
    Convex ℝ (admissibleMarketSet a b n) := by
  intro u₁ hu₁ u₂ hu₂ r₁ r₂ hr₁ hr₂ hr
  rw [mem_admissibleMarketSet_iff] at hu₁ hu₂ ⊢
  intro i
  exact convex_admissibleDensitySet a b (hu₁ i) (hu₂ i) hr₁ hr₂ hr

/-- Nonemptiness of `nonnegMarketCone a b n`. -/
theorem nonempty_nonnegMarketCone (a b : ℝ) (n : ℕ) :
    (nonnegMarketCone a b n).Nonempty := by
  refine ⟨0, mem_nonnegMarketCone_iff.mpr fun i ↦ ?_⟩
  rw [ae_const_le_iff_le_spatialL2, constL2_zero]
  exact le_rfl

/-- Closedness of `nonnegMarketCone a b n`. -/
theorem isClosed_nonnegMarketCone (a b : ℝ) (n : ℕ) :
    IsClosed (nonnegMarketCone a b n) := by
  have heq : nonnegMarketCone a b n =
      ⋂ i : Fin n, (fun v : MarketL2 a b n ↦ v i) ⁻¹'
        {w : SpatialL2 a b | ∀ᵐ x ∂spatialMeasure a b, 0 ≤ w x} := by
    ext v
    simp
  rw [heq]
  exact isClosed_iInter fun i ↦
    (isClosed_ae_const_le_spatialL2 a b 0).preimage (continuous_marketCoord a b i)

/-- Completeness of `nonnegMarketCone a b n`. -/
theorem isComplete_nonnegMarketCone (a b : ℝ) (n : ℕ) :
    IsComplete (nonnegMarketCone a b n) :=
  (isClosed_nonnegMarketCone a b n).isComplete

/-- Convexity of `nonnegMarketCone a b n`. -/
theorem convex_nonnegMarketCone (a b : ℝ) (n : ℕ) :
    Convex ℝ (nonnegMarketCone a b n) := by
  intro u₁ hu₁ u₂ hu₂ r₁ r₂ hr₁ hr₂ hr
  rw [mem_nonnegMarketCone_iff] at hu₁ hu₂ ⊢
  intro i
  exact ae_const_le_comb_spatialL2 hr₁ hr₂ hr (hu₁ i) (hu₂ i)

/-- Closedness of `perturbedMarketSet a b ε₁ ε₂`. -/
theorem isClosed_perturbedMarketSet (a b : ℝ) {n : ℕ} (ε₁ : ℝ) (ε₂ : EuclideanSpace ℝ (Fin n)) :
    IsClosed (perturbedMarketSet a b ε₁ ε₂) := by
  have heq : perturbedMarketSet a b ε₁ ε₂ =
      ⋂ i : Fin n, ({v : MarketL2 a b n | ⟪v, marketBasisConst a b n i⟫ = 1 + ε₁} ∩
        (fun v : MarketL2 a b n ↦ v i) ⁻¹'
          {w : SpatialL2 a b | ∀ᵐ x ∂spatialMeasure a b, ε₂ i ≤ w x}) := by
    ext v
    simp [mem_perturbedMarketSet_iff]
  rw [heq]
  exact isClosed_iInter fun i ↦
    (isClosed_eq (continuous_id.inner continuous_const) continuous_const).inter
      ((isClosed_ae_const_le_spatialL2 a b (ε₂ i)).preimage (continuous_marketCoord a b i))

/-- Completeness of `perturbedMarketSet a b ε₁ ε₂`. -/
theorem isComplete_perturbedMarketSet (a b : ℝ) {n : ℕ} (ε₁ : ℝ) (ε₂ : EuclideanSpace ℝ (Fin n)) :
    IsComplete (perturbedMarketSet a b ε₁ ε₂) :=
  (isClosed_perturbedMarketSet a b ε₁ ε₂).isComplete

/-- Convexity of `perturbedMarketSet a b ε₁ ε₂`. -/
theorem convex_perturbedMarketSet (a b : ℝ) {n : ℕ} (ε₁ : ℝ) (ε₂ : EuclideanSpace ℝ (Fin n)) :
    Convex ℝ (perturbedMarketSet a b ε₁ ε₂) := by
  intro v₁ hv₁ v₂ hv₂ r₁ r₂ hr₁ hr₂ hr
  rw [mem_perturbedMarketSet_iff] at hv₁ hv₂ ⊢
  intro i
  refine ⟨?_, ae_const_le_comb_spatialL2 hr₁ hr₂ hr (hv₁ i).2 (hv₂ i).2⟩
  have h1 := (hv₁ i).1
  have h2 := (hv₂ i).1
  rw [inner_marketBasisConst] at h1 h2 ⊢
  change ⟪r₁ • v₁ i + r₂ • v₂ i, constL2 a b 1⟫ = 1 + ε₁
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, h1, h2, ← add_mul, hr, one_mul]

/-- Exact nonemptiness criterion for `perturbedMarketSet a b ε₁ ε₂` when `a < b`: it is nonempty if
and only if `(b - a) * ε₂ i ≤ 1 + ε₁` for every market `i : Fin n`. -/
theorem nonempty_perturbedMarketSet_iff {a b : ℝ} (hab : a < b) {n : ℕ} (ε₁ : ℝ)
    (ε₂ : EuclideanSpace ℝ (Fin n)) :
    (perturbedMarketSet a b ε₁ ε₂).Nonempty ↔ ∀ i : Fin n, (b - a) * ε₂ i ≤ 1 + ε₁ := by
  have hsub : 0 < b - a := sub_pos.mpr hab
  refine ⟨fun ⟨v, hv⟩ i ↦ ?_, fun hle ↦ ?_⟩
  · obtain ⟨hint, hae⟩ := mem_perturbedMarketSet_iff.mp hv i
    rw [inner_marketBasisConst, inner_constL2_one_right] at hint
    have hconst_int : ∫ x in Icc a b, (ε₂ i : ℝ) = (b - a) * ε₂ i := by
      change ∫ _, ε₂ i ∂spatialMeasure a b = (b - a) * ε₂ i
      rw [MeasureTheory.integral_const, spatialMeasure_real_univ hab.le, smul_eq_mul]
    have hmono : ∫ x in Icc a b, (ε₂ i : ℝ) ≤ ∫ x in Icc a b, v i x :=
      integral_mono_ae (integrable_const (ε₂ i)) (integrable_spatialL2 a b (v i)) hae
    linarith
  · refine ⟨WithLp.toLp 2 (fun _ ↦ constL2 a b ((1 + ε₁) / (b - a))), ?_⟩
    rw [mem_perturbedMarketSet_iff]
    intro i
    rw [inner_marketBasisConst, inner_constL2_one_right]
    refine ⟨?_, ?_⟩
    · change ∫ x, (constL2 a b ((1 + ε₁) / (b - a)) : ℝ → ℝ) x ∂spatialMeasure a b = 1 + ε₁
      rw [integral_congr_ae (coeFn_constL2 a b ((1 + ε₁) / (b - a))),
        MeasureTheory.integral_const, spatialMeasure_real_univ hab.le, smul_eq_mul,
        mul_div_cancel₀ _ hsub.ne']
    · rw [ae_const_le_iff_le_spatialL2]
      exact constL2_mono ((le_div_iff₀' hsub).mpr (hle i))

/-- Hilbert metric projection operator `P_{U^n}` onto `admissibleMarketSet a b n` when `a < b`. -/
@[expose]
noncomputable def marketProjection {a b : ℝ} (hab : a < b) (n : ℕ) :
    MarketL2 a b n → MarketL2 a b n :=
  GameTheory.hilbertProjection (admissibleMarketSet a b n)
    (nonempty_admissibleMarketSet hab n)
    (isComplete_admissibleMarketSet a b n)
    (convex_admissibleMarketSet a b n)

/-- Definitional unfolding of `marketProjection`. -/
theorem marketProjection_def {a b : ℝ} (hab : a < b) (n : ℕ) (z : MarketL2 a b n) :
    marketProjection hab n z =
      GameTheory.hilbertProjection (admissibleMarketSet a b n)
        (nonempty_admissibleMarketSet hab n)
        (isComplete_admissibleMarketSet a b n)
        (convex_admissibleMarketSet a b n) z :=
  rfl

/-- Every projected point `marketProjection hab n z` belongs to `admissibleMarketSet a b n`. -/
theorem marketProjection_mem {a b : ℝ} (hab : a < b) (n : ℕ) (z : MarketL2 a b n) :
    marketProjection hab n z ∈ admissibleMarketSet a b n :=
  GameTheory.hilbertProjection_mem _ _ _ _ z

/-- Variational inequality characterization of `marketProjection hab n z`. -/
theorem eq_marketProjection_iff {a b : ℝ} (hab : a < b) {n : ℕ} {z p : MarketL2 a b n} :
    p = marketProjection hab n z ↔
      p ∈ admissibleMarketSet a b n ∧ ∀ y ∈ admissibleMarketSet a b n, ⟪z - p, y - p⟫ ≤ 0 :=
  GameTheory.eq_hilbertProjection_iff _ _ _

@[simp, grind =]
theorem marketProjection_eq_self {a b : ℝ} (hab : a < b) {n : ℕ} {z : MarketL2 a b n}
    (hz : z ∈ admissibleMarketSet a b n) :
    marketProjection hab n z = z :=
  GameTheory.hilbertProjection_eq_self _ _ _ hz

@[simp, grind =]
theorem marketProjection_idem {a b : ℝ} (hab : a < b) (n : ℕ) (z : MarketL2 a b n) :
    marketProjection hab n (marketProjection hab n z) = marketProjection hab n z :=
  GameTheory.hilbertProjection_idem _ _ _ _ z

/-- `1`-Lipschitz non-expansiveness of `marketProjection hab n`. -/
theorem lipschitzWith_one_marketProjection {a b : ℝ} (hab : a < b) (n : ℕ) :
    LipschitzWith 1 (marketProjection hab n) :=
  GameTheory.lipschitzWith_one_hilbertProjection _ _ _ _

/-- Continuity of `marketProjection hab n`. -/
theorem continuous_marketProjection {a b : ℝ} (hab : a < b) (n : ℕ) :
    Continuous (marketProjection hab n) :=
  GameTheory.continuous_hilbertProjection _ _ _ _

/-! ### Section 3: Interval Integration on `C(Set.Icc s T, E)` and `DifferentialGame` -/

section IccExtend

variable {s T : ℝ} {E : Type*} [TopologicalSpace E]

/-- Continuous extension of `g : C(Icc s T, E)` to all of `ℝ` by clamping via `Set.projIcc`. -/
@[expose]
noncomputable def iccExtend (hsT : s ≤ T) (g : C(Icc s T, E)) : ℝ → E :=
  fun τ ↦ g (projIcc s T hsT τ)

/-- Definitional unfolding of `iccExtend`. -/
theorem iccExtend_def (hsT : s ≤ T) (g : C(Icc s T, E)) (τ : ℝ) :
    iccExtend hsT g τ = g (projIcc s T hsT τ) :=
  rfl

@[simp, grind =]
theorem iccExtend_of_mem (hsT : s ≤ T) (g : C(Icc s T, E)) {τ : ℝ} (hτ : τ ∈ Icc s T) :
    iccExtend hsT g τ = g ⟨τ, hτ⟩ := by
  simp [iccExtend, projIcc_of_mem hsT hτ]

/-- Evaluation of `iccExtend hsT g` on a subtype element `t : Icc s T`. -/
@[grind =]
theorem iccExtend_coe (hsT : s ≤ T) (g : C(Icc s T, E)) (t : Icc s T) :
    iccExtend hsT g t = g t := by
  simp [iccExtend]

/-- Continuity of `iccExtend hsT g` on `ℝ`. -/
theorem continuous_iccExtend (hsT : s ≤ T) (g : C(Icc s T, E)) :
    Continuous (iccExtend hsT g) :=
  g.continuous.comp continuous_projIcc

end IccExtend

section IntervalIntegrationBasic

variable {s T : ℝ} {E : Type*} [NormedAddCommGroup E]

/-- Interval integrability of `iccExtend hsT g` over any `[t₁, t₂]`. -/
theorem intervalIntegrable_iccExtend (hsT : s ≤ T) (g : C(Icc s T, E)) (t₁ t₂ : ℝ) :
    IntervalIntegrable (iccExtend hsT g) volume t₁ t₂ :=
  (continuous_iccExtend hsT g).intervalIntegrable t₁ t₂

section NormedSpace

variable [NormedSpace ℝ E]

/-- Bochner interval integral `∫ τ in t₁..t₂, g(projIcc τ)` for `g : C(Icc s T, E)`. -/
@[expose]
noncomputable def iccIntegral (hsT : s ≤ T) (g : C(Icc s T, E)) (t₁ t₂ : ℝ) : E :=
  ∫ τ in t₁..t₂, iccExtend hsT g τ

/-- Definitional unfolding of `iccIntegral`. -/
theorem iccIntegral_def (hsT : s ≤ T) (g : C(Icc s T, E)) (t₁ t₂ : ℝ) :
    iccIntegral hsT g t₁ t₂ = ∫ τ in t₁..t₂, iccExtend hsT g τ :=
  rfl

@[simp, grind =]
theorem iccIntegral_same (hsT : s ≤ T) (g : C(Icc s T, E)) (t : ℝ) :
    iccIntegral hsT g t t = 0 :=
  intervalIntegral.integral_same

@[simp, grind =]
theorem iccIntegral_zero (hsT : s ≤ T) (t₁ t₂ : ℝ) :
    iccIntegral hsT (0 : C(Icc s T, E)) t₁ t₂ = 0 := by
  simp [iccIntegral, iccExtend]

@[simp, grind =]
theorem iccIntegral_neg (hsT : s ≤ T) (g : C(Icc s T, E)) (t₁ t₂ : ℝ) :
    iccIntegral hsT (-g) t₁ t₂ = -iccIntegral hsT g t₁ t₂ :=
  intervalIntegral.integral_neg

@[simp, grind =]
theorem iccIntegral_smul (hsT : s ≤ T) (r : ℝ) (g : C(Icc s T, E)) (t₁ t₂ : ℝ) :
    iccIntegral hsT (r • g) t₁ t₂ = r • iccIntegral hsT g t₁ t₂ :=
  intervalIntegral.integral_smul r _

/-- Norm bound `‖iccIntegral hsT g t₁ t₂‖ ≤ (t₂ - t₁) * ‖g‖` when `t₁ ≤ t₂`. -/
theorem norm_iccIntegral_le_mul_norm (hsT : s ≤ T) (g : C(Icc s T, E)) {t₁ t₂ : ℝ}
    (ht : t₁ ≤ t₂) :
    ‖iccIntegral hsT g t₁ t₂‖ ≤ (t₂ - t₁) * ‖g‖ := by
  have hcomp : CompactSpace (Icc s T) := isCompact_iff_compactSpace.mp isCompact_Icc
  rw [iccIntegral_def]
  calc ‖∫ τ in t₁..t₂, iccExtend hsT g τ‖
      ≤ ‖g‖ * |t₂ - t₁| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun τ _ ↦
          g.norm_coe_le_norm (projIcc s T hsT τ)
    _ = (t₂ - t₁) * ‖g‖ := by
        rw [abs_of_nonneg (sub_nonneg.mpr ht), mul_comm]

/-- Subinterval norm bound for `iccIntegral` when `s ≤ t₁ ≤ t₂ ≤ T`. -/
theorem norm_iccIntegral_le_of_subinterval (hsT : s ≤ T) (g : C(Icc s T, E)) {t₁ t₂ : ℝ}
    (ht₁ : s ≤ t₁) (ht : t₁ ≤ t₂) (ht₂ : t₂ ≤ T) {C : ℝ}
    (hC : ∀ τ : Icc s T, t₁ ≤ τ → (τ : ℝ) ≤ t₂ → ‖g τ‖ ≤ C) :
    ‖iccIntegral hsT g t₁ t₂‖ ≤ (t₂ - t₁) * C := by
  rw [iccIntegral_def]
  calc ‖∫ τ in t₁..t₂, iccExtend hsT g τ‖
      ≤ C * |t₂ - t₁| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ ?_
        rw [uIoc_of_le ht] at hτ
        have hmem : τ ∈ Icc s T := ⟨le_trans ht₁ hτ.1.le, le_trans hτ.2 ht₂⟩
        rw [iccExtend_of_mem hsT g hmem]
        exact hC ⟨τ, hmem⟩ hτ.1.le hτ.2
    _ = (t₂ - t₁) * C := by
        rw [abs_of_nonneg (sub_nonneg.mpr ht), mul_comm]

/-- Integral norm bound `‖iccIntegral hsT g t₁ t₂‖ ≤ ∫ τ in t₁..t₂, ‖iccExtend hsT g τ‖`
for `t₁ ≤ t₂`. -/
theorem norm_iccIntegral_le_integral_norm (hsT : s ≤ T) (g : C(Icc s T, E)) {t₁ t₂ : ℝ}
    (ht : t₁ ≤ t₂) :
    ‖iccIntegral hsT g t₁ t₂‖ ≤ ∫ τ in t₁..t₂, ‖iccExtend hsT g τ‖ :=
  intervalIntegral.norm_integral_le_integral_norm ht

@[simp, grind =]
theorem iccIntegral_add (hsT : s ≤ T) (g₁ g₂ : C(Icc s T, E)) (t₁ t₂ : ℝ) :
    iccIntegral hsT (g₁ + g₂) t₁ t₂ = iccIntegral hsT g₁ t₁ t₂ + iccIntegral hsT g₂ t₁ t₂ :=
  intervalIntegral.integral_add (intervalIntegrable_iccExtend hsT g₁ t₁ t₂)
    (intervalIntegrable_iccExtend hsT g₂ t₁ t₂)

@[simp, grind =]
theorem iccIntegral_sub (hsT : s ≤ T) (g₁ g₂ : C(Icc s T, E)) (t₁ t₂ : ℝ) :
    iccIntegral hsT (g₁ - g₂) t₁ t₂ = iccIntegral hsT g₁ t₁ t₂ - iccIntegral hsT g₂ t₁ t₂ :=
  intervalIntegral.integral_sub (intervalIntegrable_iccExtend hsT g₁ t₁ t₂)
    (intervalIntegrable_iccExtend hsT g₂ t₁ t₂)

theorem iccIntegral_sum {ι : Type*} (hsT : s ≤ T) (S : Finset ι) (g : ι → C(Icc s T, E))
    (t₁ t₂ : ℝ) :
    iccIntegral hsT (∑ i ∈ S, g i) t₁ t₂ = ∑ i ∈ S, iccIntegral hsT (g i) t₁ t₂ := by
  have heq : iccExtend hsT (∑ i ∈ S, g i) = fun τ ↦ ∑ i ∈ S, iccExtend hsT (g i) τ := by
    ext τ
    simp [iccExtend]
  rw [iccIntegral_def, heq,
    intervalIntegral.integral_finsetSum fun i _ ↦ intervalIntegrable_iccExtend hsT (g i) t₁ t₂]
  rfl

/-- Continuity of the forward primitive `t ↦ iccIntegral hsT g t₀ t` on `ℝ`. -/
theorem continuous_iccIntegral_right (hsT : s ≤ T) (g : C(Icc s T, E)) (t₀ : ℝ) :
    Continuous (fun t ↦ iccIntegral hsT g t₀ t) :=
  intervalIntegral.continuous_primitive (fun a b ↦ intervalIntegrable_iccExtend hsT g a b) t₀

/-- Continuity of the backward primitive `t ↦ iccIntegral hsT g t t₀` on `ℝ`. -/
theorem continuous_iccIntegral_left (hsT : s ≤ T) (g : C(Icc s T, E)) (t₀ : ℝ) :
    Continuous (fun t ↦ iccIntegral hsT g t t₀) := by
  have heq : (fun t ↦ iccIntegral hsT g t t₀) = fun t ↦ -iccIntegral hsT g t₀ t := by
    ext t
    exact intervalIntegral.integral_symm t₀ t
  rw [heq]
  exact (continuous_iccIntegral_right hsT g t₀).neg

end NormedSpace

end IntervalIntegrationBasic

section IntervalIntegrationComplete

variable {s T : ℝ} {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem iccIntegral_const (hsT : s ≤ T) (c : E) (t₁ t₂ : ℝ) :
    iccIntegral hsT (ContinuousMap.const (Icc s T) c) t₁ t₂ = (t₂ - t₁) • c := by
  simp [iccIntegral, iccExtend]

/-- Commutation of continuous linear maps with `iccIntegral`. -/
theorem clm_iccIntegral_comm (hsT : s ≤ T) (L : E →L[ℝ] F) (g : C(Icc s T, E)) (t₁ t₂ : ℝ) :
    L (iccIntegral hsT g t₁ t₂) =
      iccIntegral hsT ⟨fun t ↦ L (g t), L.continuous.comp g.continuous⟩ t₁ t₂ := by
  rw [iccIntegral_def, iccIntegral_def,
    ← L.intervalIntegral_comp_comm (intervalIntegrable_iccExtend hsT g t₁ t₂)]
  rfl

/-- Forward derivative of `u ↦ iccIntegral hsT g s u` within `Icc s T` at `t ∈ Icc s T`. -/
theorem hasDerivWithinAt_iccIntegral_right (hsT : s ≤ T) (g : C(Icc s T, E)) (t : Icc s T) :
    HasDerivWithinAt (fun u ↦ iccIntegral hsT g s u) (g t) (Icc s T) t := by
  have hftc : Fact ((t : ℝ) ∈ Icc s T) := ⟨t.2⟩
  have hd := intervalIntegral.integral_hasDerivWithinAt_right
    (intervalIntegrable_iccExtend hsT g s t)
    (s := Icc s T) (t := Icc s T)
    (continuous_iccExtend hsT g).aestronglyMeasurable.stronglyMeasurableAtFilter
    (continuous_iccExtend hsT g).continuousWithinAt
  rwa [iccExtend_coe hsT g t] at hd

/-- Backward derivative of `u ↦ iccIntegral hsT g u T` within `Icc s T` at `t ∈ Icc s T`. -/
theorem hasDerivWithinAt_iccIntegral_left (hsT : s ≤ T) (g : C(Icc s T, E)) (t : Icc s T) :
    HasDerivWithinAt (fun u ↦ iccIntegral hsT g u T) (-g t) (Icc s T) t := by
  have hftc : Fact ((t : ℝ) ∈ Icc s T) := ⟨t.2⟩
  have hd := intervalIntegral.integral_hasDerivWithinAt_left
    (intervalIntegrable_iccExtend hsT g t T)
    (s := Icc s T) (t := Icc s T)
    (continuous_iccExtend hsT g).aestronglyMeasurable.stronglyMeasurableAtFilter
    (continuous_iccExtend hsT g).continuousWithinAt
  rwa [iccExtend_coe hsT g t] at hd

end IntervalIntegrationComplete

/-- Evaluation of an operator-valued `iccIntegral` at a vector `η : E` commutes with integration. -/
theorem iccIntegral_clm_apply {s T : ℝ} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (hsT : s ≤ T) (G : C(Icc s T, E →L[ℝ] F)) (η : E) (t₁ t₂ : ℝ) :
    iccIntegral hsT G t₁ t₂ η =
      iccIntegral hsT ⟨fun t ↦ G t η, (ContinuousLinearMap.apply ℝ F η).continuous.comp
        G.continuous⟩ t₁ t₂ :=
  clm_iccIntegral_comm hsT (ContinuousLinearMap.apply ℝ F η) G t₁ t₂

/-- Commutation of the real inner product on the left with `iccIntegral`. -/
theorem inner_iccIntegral_right {s T : ℝ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (hsT : s ≤ T) (v : H) (g : C(Icc s T, H)) (t₁ t₂ : ℝ) :
    ⟪v, iccIntegral hsT g t₁ t₂⟫ =
      iccIntegral hsT ⟨fun t ↦ ⟪v, g t⟫, continuous_const.inner g.continuous⟩ t₁ t₂ :=
  clm_iccIntegral_comm hsT (innerSL ℝ v) g t₁ t₂

/-- Commutation of the real inner product on the right with `iccIntegral`. -/
theorem inner_iccIntegral_left {s T : ℝ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (hsT : s ≤ T) (g : C(Icc s T, H)) (v : H) (t₁ t₂ : ℝ) :
    ⟪iccIntegral hsT g t₁ t₂, v⟫ =
      iccIntegral hsT ⟨fun t ↦ ⟪g t, v⟫, g.continuous.inner continuous_const⟩ t₁ t₂ := by
  rw [real_inner_comm, inner_iccIntegral_right]
  congr 1
  ext t
  exact real_inner_comm (g t) v

/-! ### Section 4: Differential Game Structure and Forward State Trajectories -/

/-- Linear-quadratic differential game data across `n` markets on spatial interval `[a, b]` and
time horizon `[s, T]`. -/
@[ext]
structure DifferentialGame (a b s T : ℝ) (n : ℕ) where
  /-- Homogeneous demand dynamics operator `A_i(t) ∈ L(H)` in market `i`. -/
  stateOp : Fin n → C(Icc s T, SpatialL2 a b →L[ℝ] SpatialL2 a b)
  /-- Cross-market control operator `B_{ij}(t) ∈ L(H)` from market `j` to market `i`. -/
  controlOp : Fin n → Fin n → C(Icc s T, SpatialL2 a b →L[ℝ] SpatialL2 a b)
  /-- Exogenous demand drift `f_i(t) ∈ H` in market `i`. -/
  drift : Fin n → C(Icc s T, SpatialL2 a b)
  /-- Initial demand `ξ_i ∈ H` at time `s` in market `i`. -/
  initDemand : Fin n → SpatialL2 a b
  /-- Baseline payoff component `α_i ∈ H` in market `i`. -/
  basePayoff : Fin n → SpatialL2 a b
  /-- Running state payoff operator `E_i(t) ∈ L(H)` in market `i`. -/
  runningStatePayoff : Fin n → C(Icc s T, SpatialL2 a b →L[ℝ] SpatialL2 a b)
  /-- Running control payoff operator `F_i(t) ∈ L(H)` in market `i`. -/
  runningControlPayoff : Fin n → C(Icc s T, SpatialL2 a b →L[ℝ] SpatialL2 a b)
  /-- Terminal state payoff operator `G_i ∈ L(H)` at time `T` in market `i`. -/
  terminalPayoff : Fin n → (SpatialL2 a b →L[ℝ] SpatialL2 a b)

/-- Continuous demand velocity curve `τ ↦ A_i(τ) X(τ) + ∑_j B_{ij}(τ) u_j + f_i(τ)` on `Icc s T`. -/
@[expose]
noncomputable def stateDriftCurve {a b s T : ℝ} {n : ℕ} (G : DifferentialGame a b s T n)
    (u : MarketL2 a b n) (i : Fin n) (X : C(Icc s T, SpatialL2 a b)) :
    C(Icc s T, SpatialL2 a b) :=
  ⟨fun τ ↦ G.stateOp i τ (X τ) + ∑ j : Fin n, G.controlOp i j τ (u j) + G.drift i τ, by
    refine (Continuous.add ?_ ?_).add (G.drift i).continuous
    · exact isBoundedBilinearMap_apply.continuous.comp
        ((G.stateOp i).continuous.prodMk X.continuous)
    · refine continuous_finsetSum _ fun j _ ↦ ?_
      exact (ContinuousLinearMap.apply ℝ (SpatialL2 a b) (u j)).continuous.comp
        (G.controlOp i j).continuous⟩

/-- Definitional unfolding of `stateDriftCurve`. -/
theorem stateDriftCurve_def {a b s T : ℝ} {n : ℕ} (G : DifferentialGame a b s T n)
    (u : MarketL2 a b n) (i : Fin n) (X : C(Icc s T, SpatialL2 a b)) :
    stateDriftCurve G u i X =
      ⟨fun τ ↦ G.stateOp i τ (X τ) + ∑ j : Fin n, G.controlOp i j τ (u j) + G.drift i τ,
        (stateDriftCurve G u i X).2⟩ :=
  rfl

@[simp, grind =]
theorem stateDriftCurve_apply {a b s T : ℝ} {n : ℕ} (G : DifferentialGame a b s T n)
    (u : MarketL2 a b n) (i : Fin n) (X : C(Icc s T, SpatialL2 a b)) (τ : Icc s T) :
    stateDriftCurve G u i X τ =
      G.stateOp i τ (X τ) + ∑ j : Fin n, G.controlOp i j τ (u j) + G.drift i τ :=
  rfl

/-- Integral-form solution predicate for the controlled demand equation in market `i`:
`X(t) = ξ_i + ∫_s^t (A_i(τ) X(τ) + ∑_j B_{ij}(τ) u_j + f_i(τ)) dτ` for all `t ∈ [s, T]`. -/
@[expose]
def IsStateTrajectory {a b s T : ℝ} {n : ℕ} (G : DifferentialGame a b s T n) (hsT : s ≤ T)
    (u : MarketL2 a b n) (i : Fin n) (X : C(Icc s T, SpatialL2 a b)) : Prop :=
  ∀ t : Icc s T, X t = G.initDemand i + iccIntegral hsT (stateDriftCurve G u i X) s t

/-- Definitional unfolding of `IsStateTrajectory`. -/
theorem isStateTrajectory_def {a b s T : ℝ} {n : ℕ} (G : DifferentialGame a b s T n) (hsT : s ≤ T)
    (u : MarketL2 a b n) (i : Fin n) (X : C(Icc s T, SpatialL2 a b)) :
    IsStateTrajectory G hsT u i X =
      (∀ t : Icc s T, X t = G.initDemand i + iccIntegral hsT (stateDriftCurve G u i X) s t) :=
  rfl

@[simp, grind =]
theorem isStateTrajectory_iff {a b s T : ℝ} {n : ℕ} {G : DifferentialGame a b s T n} {hsT : s ≤ T}
    {u : MarketL2 a b n} {i : Fin n} {X : C(Icc s T, SpatialL2 a b)} :
    IsStateTrajectory G hsT u i X ↔
      ∀ t : Icc s T, X t = G.initDemand i + iccIntegral hsT (stateDriftCurve G u i X) s t :=
  Iff.rfl

/-- Any state trajectory satisfies the initial condition `X(s) = ξ_i`. -/
theorem IsStateTrajectory.init {a b s T : ℝ} {n : ℕ} {G : DifferentialGame a b s T n}
    {hsT : s ≤ T} {u : MarketL2 a b n} {i : Fin n} {X : C(Icc s T, SpatialL2 a b)}
    (hX : IsStateTrajectory G hsT u i X) :
    X ⟨s, left_mem_Icc.mpr hsT⟩ = G.initDemand i := by
  have hs := hX ⟨s, left_mem_Icc.mpr hsT⟩
  simpa using hs

/-- Every integral state trajectory `X` has derivative `stateDriftCurve G u i X t` within `[s, T]`
at every `t ∈ [s, T]`. -/
theorem IsStateTrajectory.hasDerivWithinAt {a b s T : ℝ} {n : ℕ} {G : DifferentialGame a b s T n}
    {hsT : s ≤ T} {u : MarketL2 a b n} {i : Fin n} {X : C(Icc s T, SpatialL2 a b)}
    (hX : IsStateTrajectory G hsT u i X) (t : Icc s T) :
    HasDerivWithinAt (iccExtend hsT X) (stateDriftCurve G u i X t) (Icc s T) t := by
  have hd : HasDerivWithinAt (fun τ ↦ G.initDemand i +
      iccIntegral hsT (stateDriftCurve G u i X) s τ)
      (stateDriftCurve G u i X t) (Icc s T) t :=
    (hasDerivWithinAt_iccIntegral_right hsT (stateDriftCurve G u i X) t).const_add
      (G.initDemand i)
  refine hd.congr (fun τ hτ ↦ ?_) ?_
  · rw [iccExtend_of_mem hsT X hτ, hX ⟨τ, hτ⟩]
  · rw [iccExtend_coe hsT X t, hX t]

/-- Equivalence between the integral formulation `IsStateTrajectory` and the differential form on
`[s, T]` when `s < T`. -/
theorem isStateTrajectory_iff_hasDerivWithinAt {a b s T : ℝ} {n : ℕ}
    (G : DifferentialGame a b s T n) (hsT : s < T) (u : MarketL2 a b n) (i : Fin n)
    (X : C(Icc s T, SpatialL2 a b)) :
    IsStateTrajectory G hsT.le u i X ↔
      X ⟨s, left_mem_Icc.mpr hsT.le⟩ = G.initDemand i ∧
        ∀ t : Icc s T,
          HasDerivWithinAt (iccExtend hsT.le X) (stateDriftCurve G u i X t) (Icc s T) t := by
  refine ⟨fun hX ↦ ⟨hX.init, hX.hasDerivWithinAt⟩, fun ⟨hinit, hderiv⟩ t ↦ ?_⟩
  let φ : ℝ → SpatialL2 a b := fun τ ↦
    iccExtend hsT.le X τ - (G.initDemand i + iccIntegral hsT.le (stateDriftCurve G u i X) s τ)
  have hφ_deriv : ∀ τ ∈ Icc s T, HasDerivWithinAt φ 0 (Icc s T) τ := by
    intro τ hτ
    have hd₁ := hderiv ⟨τ, hτ⟩
    have hd₂ : HasDerivWithinAt (fun r ↦ G.initDemand i +
        iccIntegral hsT.le (stateDriftCurve G u i X) s r)
        (stateDriftCurve G u i X ⟨τ, hτ⟩) (Icc s T) τ :=
      (hasDerivWithinAt_iccIntegral_right hsT.le (stateDriftCurve G u i X) ⟨τ, hτ⟩).const_add
        (G.initDemand i)
    have hsub := hd₁.fun_sub hd₂
    rw [sub_self] at hsub
    exact hsub
  have hdiff : DifferentiableOn ℝ φ (Icc s T) :=
    fun τ hτ ↦ (hφ_deriv τ hτ).differentiableWithinAt
  have hfderiv0 : ∀ τ ∈ Icc s T, fderivWithin ℝ φ (Icc s T) τ = 0 := by
    intro τ hτ
    have hf := (hφ_deriv τ hτ).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hsT τ hτ)
    ext
    simp [hf]
  have hconst := (convex_Icc s T).is_const_of_fderivWithin_eq_zero hdiff hfderiv0
    t.2 (left_mem_Icc.mpr hsT.le)
  have hφs : φ s = 0 := by
    simp [φ, iccExtend_of_mem hsT.le X (left_mem_Icc.mpr hsT.le), hinit]
  have hφt : φ t = 0 := hconst.trans hφs
  have hsub : X t - (G.initDemand i + iccIntegral hsT.le (stateDriftCurve G u i X) s t) = 0 := by
    simpa [φ] using hφt
  exact sub_eq_zero.mp hsub

/-- General forward Volterra contraction theorem: for any continuous Banach-space-valued operator
family `K : C(Icc s T, E →L[ℝ] E)` and drift `g : C(Icc s T, E)`, the forward integral equation
`X t = x₀ + ∫_s^t (K τ (X τ) + g τ) dτ` admits a unique continuous solution `X : C(Icc s T, E)`. -/
theorem existsUnique_forward_volterra {s T : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hsT : s ≤ T) (x₀ : E) (K : C(Icc s T, E →L[ℝ] E)) (g : C(Icc s T, E)) :
    ∃! X : C(Icc s T, E), ∀ t : Icc s T,
      X t = x₀ + iccIntegral hsT
        ⟨fun τ ↦ K τ (X τ) + g τ,
          (isBoundedBilinearMap_apply.continuous.comp
            (K.continuous.prodMk X.continuous)).add g.continuous⟩ s t := by
  have hcomp : CompactSpace (Icc s T) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hcpl : CompleteSpace C(Icc s T, E) :=
    (ContinuousMap.isometryEquivBoundedOfCompact (Icc s T) E).completeSpace_iff.mpr inferInstance
  let M : C(Icc s T, E) → C(Icc s T, E) := fun X ↦
    ⟨fun t ↦ x₀ + iccIntegral hsT
      ⟨fun τ ↦ K τ (X τ) + g τ,
        (isBoundedBilinearMap_apply.continuous.comp
          (K.continuous.prodMk X.continuous)).add g.continuous⟩ s t,
      continuous_const.add ((continuous_iccIntegral_right hsT _ s).comp continuous_subtype_val)⟩
  have hiter : ∀ (k : ℕ) (X Y : C(Icc s T, E)) (t : Icc s T),
      ‖M^[k] X t - M^[k] Y t‖ ≤
        (‖K‖ ^ k * ((t : ℝ) - s) ^ k / (Nat.factorial k : ℝ)) * ‖X - Y‖ := by
    intro k X Y
    induction k with
    | zero =>
      intro t
      simp only [Function.iterate_zero, id_eq, pow_zero, one_mul, Nat.factorial_zero,
        Nat.cast_one, div_one]
      exact (X - Y).norm_coe_le_norm t
    | succ k ih =>
      intro t
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      let d : C(Icc s T, E) :=
        ⟨fun τ ↦ K τ (M^[k] X τ - M^[k] Y τ),
          isBoundedBilinearMap_apply.continuous.comp
            (K.continuous.prodMk ((M^[k] X).continuous.sub (M^[k] Y).continuous))⟩
      have hdiff : M (M^[k] X) t - M (M^[k] Y) t = iccIntegral hsT d s t := by
        change (x₀ + iccIntegral hsT _ s t) - (x₀ + iccIntegral hsT _ s t) = iccIntegral hsT d s t
        rw [add_sub_add_left_eq_sub, ← iccIntegral_sub]
        congr 1
        ext τ
        simp [d, map_sub, add_sub_add_right_eq_sub]
      rw [hdiff, iccIntegral_def]
      have hbound_int :
          ‖∫ τ in s..(t : ℝ), iccExtend hsT d τ‖ ≤
            ∫ τ in s..(t : ℝ),
              (‖K‖ ^ (k + 1) * ‖X - Y‖ / (Nat.factorial k : ℝ)) * (τ - s) ^ k := by
        refine intervalIntegral.norm_integral_le_of_norm_le t.2.1 ?_ ?_
        · refine Filter.Eventually.of_forall fun τ hτ ↦ ?_
          have hmem : τ ∈ Icc s T := ⟨hτ.1.le, le_trans hτ.2 t.2.2⟩
          rw [iccExtend_of_mem hsT d hmem]
          calc ‖d ⟨τ, hmem⟩‖
              = ‖K ⟨τ, hmem⟩ (M^[k] X ⟨τ, hmem⟩ - M^[k] Y ⟨τ, hmem⟩)‖ := rfl
            _ ≤ ‖K ⟨τ, hmem⟩‖ * ‖M^[k] X ⟨τ, hmem⟩ - M^[k] Y ⟨τ, hmem⟩‖ :=
                (K ⟨τ, hmem⟩).le_opNorm _
            _ ≤ ‖K‖ * ((‖K‖ ^ k * (τ - s) ^ k / (Nat.factorial k : ℝ)) * ‖X - Y‖) :=
                mul_le_mul (K.norm_coe_le_norm ⟨τ, hmem⟩) (ih ⟨τ, hmem⟩) (norm_nonneg _)
                  (norm_nonneg K)
            _ = (‖K‖ ^ (k + 1) * ‖X - Y‖ / (Nat.factorial k : ℝ)) * (τ - s) ^ k := by
                rw [pow_succ']
                ring
        · exact ((continuous_id.sub continuous_const).pow k).const_mul _ |>.intervalIntegrable _ _
      have heval_int :
          (∫ τ in s..(t : ℝ),
            (‖K‖ ^ (k + 1) * ‖X - Y‖ / (Nat.factorial k : ℝ)) * (τ - s) ^ k) =
            (‖K‖ ^ (k + 1) * ((t : ℝ) - s) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) *
              ‖X - Y‖ := by
        rw [intervalIntegral.integral_const_mul]
        have hk0 : ((k : ℝ) + 1) ≠ 0 := by positivity
        have hfac0 : (Nat.factorial k : ℝ) ≠ 0 := by positivity
        have hprim : ∀ τ ∈ uIcc s (t : ℝ),
            HasDerivAt (fun r : ℝ ↦ (r - s) ^ (k + 1) / ((k : ℝ) + 1)) ((τ - s) ^ k) τ := by
          intro τ _
          have hd := ((hasDerivAt_id τ).sub_const s).fun_pow (k + 1) |>.div_const ((k : ℝ) + 1)
          have hderiv_eq :
              (((k + 1 : ℕ) : ℝ) * (id τ - s) ^ (k + 1 - 1) * 1 / ((k : ℝ) + 1)) =
                (τ - s) ^ k := by
            simp only [id_eq, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, mul_one,
              mul_div_cancel_left₀ _ hk0]
          rwa [hderiv_eq] at hd
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
          (((continuous_id.sub continuous_const).pow k).intervalIntegrable _ _)]
        simp only [sub_self, zero_pow (Nat.succ_ne_zero k), zero_div, sub_zero, Nat.factorial_succ,
          Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        field_simp [hk0, hfac0]
      exact hbound_int.trans_eq heval_int
  have hlim : Tendsto (fun k : ℕ ↦ (‖K‖ * (T - s)) ^ k / (Nat.factorial k : ℝ)) atTop (𝓝 0) :=
    FloorSemiring.tendsto_pow_div_factorial_atTop (‖K‖ * (T - s))
  obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
  have hcontract : ContractingWith (1 / 2 : ℝ≥0) (M^[k]) := by
    refine ⟨by norm_num, ?_⟩
    rw [lipschitzWith_iff_dist_le_mul]
    intro X Y
    rw [dist_eq_norm, dist_eq_norm]
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
    have hts : (t : ℝ) - s ≤ T - s := sub_le_sub_right t.2.2 s
    have hts_nonneg : 0 ≤ (t : ℝ) - s := sub_nonneg.mpr t.2.1
    have hpow : ‖K‖ ^ k * ((t : ℝ) - s) ^ k ≤ (‖K‖ * (T - s)) ^ k := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hts_nonneg hts k)
        (pow_nonneg (norm_nonneg K) k)
    have hdiv : ‖K‖ ^ k * ((t : ℝ) - s) ^ k / (Nat.factorial k : ℝ) ≤ 1 / 2 := by
      calc ‖K‖ ^ k * ((t : ℝ) - s) ^ k / (Nat.factorial k : ℝ)
          ≤ (‖K‖ * (T - s)) ^ k / (Nat.factorial k : ℝ) :=
            div_le_div_of_nonneg_right hpow (Nat.cast_nonneg _)
        _ ≤ 1 / 2 := le_of_lt hk
    calc ‖(M^[k] X - M^[k] Y) t‖
        = ‖M^[k] X t - M^[k] Y t‖ := rfl
      _ ≤ (‖K‖ ^ k * ((t : ℝ) - s) ^ k / (Nat.factorial k : ℝ)) * ‖X - Y‖ := hiter k X Y t
      _ ≤ (1 / 2 : ℝ) * ‖X - Y‖ :=
          mul_le_mul_of_nonneg_right hdiv (norm_nonneg (X - Y))
      _ = ((1 / 2 : ℝ≥0) : ℝ) * ‖X - Y‖ := by norm_num
  have hne_C : Nonempty C(Icc s T, E) := ⟨0⟩
  let X_star : C(Icc s T, E) := hcontract.fixedPoint (M^[k])
  have hfix : M X_star = X_star := hcontract.isFixedPt_fixedPoint_iterate
  refine ⟨X_star, fun t ↦ ?_, fun Y hY ↦ ?_⟩
  · exact (congrArg (fun Z : C(Icc s T, E) ↦ Z t) hfix).symm
  · have hMY : M Y = Y := by
      ext t
      exact (hY t).symm
    have hMkY : Function.IsFixedPt (M^[k]) Y := Function.IsFixedPt.iterate hMY k
    exact hcontract.fixedPoint_unique hMkY

/-- Existence and uniqueness of the continuous state trajectory `X_i ∈ C([s, T], H)` for any
market strategy profile `u ∈ MarketL2 a b n` and any `s ≤ T`. -/
theorem existsUnique_stateTrajectory {a b s T : ℝ} {n : ℕ} (G : DifferentialGame a b s T n)
    (hsT : s ≤ T) (u : MarketL2 a b n) (i : Fin n) :
    ∃! X : C(Icc s T, SpatialL2 a b), IsStateTrajectory G hsT u i X := by
  let g : C(Icc s T, SpatialL2 a b) :=
    ⟨fun τ ↦ ∑ j : Fin n, G.controlOp i j τ (u j) + G.drift i τ, by
      refine (continuous_finsetSum _ fun j _ ↦ ?_).add (G.drift i).continuous
      exact (ContinuousLinearMap.apply ℝ (SpatialL2 a b) (u j)).continuous.comp
        (G.controlOp i j).continuous⟩
  have heq : ∀ X : C(Icc s T, SpatialL2 a b),
      (∀ t : Icc s T,
        X t = G.initDemand i + iccIntegral hsT
          ⟨fun τ ↦ G.stateOp i τ (X τ) + g τ,
            (isBoundedBilinearMap_apply.continuous.comp
              ((G.stateOp i).continuous.prodMk X.continuous)).add g.continuous⟩ s t) ↔
      IsStateTrajectory G hsT u i X := by
    intro X
    rw [isStateTrajectory_iff]
    refine forall_congr' fun t ↦ ?_
    have hcurve : (⟨fun τ ↦ G.stateOp i τ (X τ) + g τ,
        (isBoundedBilinearMap_apply.continuous.comp
          ((G.stateOp i).continuous.prodMk X.continuous)).add g.continuous⟩ :
        C(Icc s T, SpatialL2 a b)) = stateDriftCurve G u i X := by
      refine ContinuousMap.ext fun τ ↦ ?_
      simp only [ContinuousMap.coe_mk, stateDriftCurve_apply, g, add_assoc]
    rw [hcurve]
  simpa only [heq] using existsUnique_forward_volterra hsT (G.initDemand i) (G.stateOp i) g

/-- Canonical demand trajectory `X_i ∈ C([s, T], H)` solving the forward state equation in market
`i` under control `u`. -/
@[expose]
noncomputable def stateTrajectory {a b s T : ℝ} {n : ℕ} (G : DifferentialGame a b s T n)
    (hsT : s ≤ T) (u : MarketL2 a b n) (i : Fin n) : C(Icc s T, SpatialL2 a b) :=
  (existsUnique_stateTrajectory G hsT u i).choose

/-- `stateTrajectory G hsT u i` satisfies `IsStateTrajectory G hsT u i`. -/
theorem stateTrajectory_spec {a b s T : ℝ} {n : ℕ} (G : DifferentialGame a b s T n) (hsT : s ≤ T)
    (u : MarketL2 a b n) (i : Fin n) :
    IsStateTrajectory G hsT u i (stateTrajectory G hsT u i) :=
  (existsUnique_stateTrajectory G hsT u i).choose_spec.1

/-- Integral equation satisfied by `stateTrajectory G hsT u i` at every `t ∈ [s, T]`. -/
theorem stateTrajectory_eq {a b s T : ℝ} {n : ℕ} (G : DifferentialGame a b s T n) (hsT : s ≤ T)
    (u : MarketL2 a b n) (i : Fin n) (t : Icc s T) :
    stateTrajectory G hsT u i t =
      G.initDemand i + iccIntegral hsT (stateDriftCurve G u i (stateTrajectory G hsT u i)) s t :=
  stateTrajectory_spec G hsT u i t

/-- Uniqueness of `stateTrajectory`: any `X` satisfying `IsStateTrajectory G hsT u i X` equals
`stateTrajectory G hsT u i`. -/
theorem eq_stateTrajectory_of_isStateTrajectory {a b s T : ℝ} {n : ℕ}
    {G : DifferentialGame a b s T n} {hsT : s ≤ T} {u : MarketL2 a b n} {i : Fin n}
    {X : C(Icc s T, SpatialL2 a b)} (hX : IsStateTrajectory G hsT u i X) :
    X = stateTrajectory G hsT u i :=
  (existsUnique_stateTrajectory G hsT u i).choose_spec.2 X hX

@[simp, grind =]
theorem stateTrajectory_init {a b s T : ℝ} {n : ℕ} (G : DifferentialGame a b s T n) (hsT : s ≤ T)
    (u : MarketL2 a b n) (i : Fin n) :
    stateTrajectory G hsT u i ⟨s, left_mem_Icc.mpr hsT⟩ = G.initDemand i :=
  (stateTrajectory_spec G hsT u i).init

/-- Derivative of `stateTrajectory G hsT u i` within `[s, T]` at `t ∈ [s, T]`. -/
theorem hasDerivWithinAt_stateTrajectory {a b s T : ℝ} {n : ℕ} (G : DifferentialGame a b s T n)
    (hsT : s ≤ T) (u : MarketL2 a b n) (i : Fin n) (t : Icc s T) :
    HasDerivWithinAt (iccExtend hsT (stateTrajectory G hsT u i))
      (stateDriftCurve G u i (stateTrajectory G hsT u i) t) (Icc s T) t :=
  (stateTrajectory_spec G hsT u i).hasDerivWithinAt t

/-- Integral identity for the difference of two state trajectories in market `i` under controls
`u₁` and `u₂`. -/
theorem stateTrajectory_sub_eq {a b s T : ℝ} {n : ℕ} (G : DifferentialGame a b s T n)
    (hsT : s ≤ T) (u₁ u₂ : MarketL2 a b n) (i : Fin n) (t : Icc s T) :
    stateTrajectory G hsT u₁ i t - stateTrajectory G hsT u₂ i t =
      iccIntegral hsT
        ⟨fun τ ↦ G.stateOp i τ (stateTrajectory G hsT u₁ i τ - stateTrajectory G hsT u₂ i τ) +
          ∑ j : Fin n, G.controlOp i j τ (u₁ j - u₂ j), by
          refine (isBoundedBilinearMap_apply.continuous.comp
            ((G.stateOp i).continuous.prodMk
              ((stateTrajectory G hsT u₁ i).continuous.sub
                (stateTrajectory G hsT u₂ i).continuous))).add ?_
          refine continuous_finsetSum _ fun j _ ↦ ?_
          exact (ContinuousLinearMap.apply ℝ (SpatialL2 a b) (u₁ j - u₂ j)).continuous.comp
            (G.controlOp i j).continuous⟩
        s t := by
  rw [stateTrajectory_eq G hsT u₁ i t, stateTrajectory_eq G hsT u₂ i t,
    add_sub_add_left_eq_sub, ← iccIntegral_sub]
  congr 1
  refine ContinuousMap.ext fun τ ↦ ?_
  simp only [ContinuousMap.sub_apply, ContinuousMap.coe_mk, stateDriftCurve_apply, map_sub,
    Finset.sum_sub_distrib]
  abel

end Papers.arxiv_2508_07623
