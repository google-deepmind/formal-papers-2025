module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lóránt Nagy, Miklós Rásonyi, "On the
   utility problem in a market where price impact is transient", arXiv:2511.12093 (v2),
   https://arxiv.org/abs/2511.12093v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2511_12093.MarketModel

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Nonconvexity Examples and Monotonicity Remarks

Formalizes the counterexamples and structural remarks on convexity and indirect utility concavity
from Section 2 of Lóránt Nagy and Miklós Rásonyi, *"On the utility problem in a market where
price impact is transient"* (`arXiv:2511.12093v2`).

## Main declarations

* `Papers.arxiv_2511_12093.gaussianReal_isOpen_pos`,
  `Papers.arxiv_2511_12093.gaussianReal_Ioi_pos`,
  `Papers.arxiv_2511_12093.gaussianReal_Iio_pos`,
  `Papers.arxiv_2511_12093.eq_zero_of_ae_mul_le`: full support of nondegenerate real Gaussian
  laws on open sets and rays, forcing linear-dominance coefficients to vanish.
* `Papers.arxiv_2511_12093.dominatedTerminalCash`: the set $\mathcal{S}$ of measurable random
  variables almost surely dominated by the terminal cash account of a liquidating strategy.
* `Papers.arxiv_2511_12093.coordMeasure`, `Papers.arxiv_2511_12093.coordFiltration`,
  `Papers.arxiv_2511_12093.exampleNotConvexMarket`,
  `Papers.arxiv_2511_12093.not_convex_dominatedTerminalCash`: explicit three-period independent
  standard Gaussian transient-impact market whose dominated terminal cash set fails convexity.
* `Papers.arxiv_2511_12093.HasMonotoneDepthResilience`,
  `Papers.arxiv_2511_12093.diffusionMarket`,
  `Papers.arxiv_2511_12093.not_hasMonotoneDepthResilience_diffusion`: discrete-time
  Bank–Dolinsky depth-resilience monotonicity condition and its failure on both the nonconvex
  Gaussian market and a two-step exponential diffusion with nondegenerate covariance.
* `Papers.arxiv_2511_12093.returnMeasure`,
  `Papers.arxiv_2511_12093.oneStepReturnUtility`,
  `Papers.arxiv_2511_12093.oneStepReturnUtility_eq_sSup`,
  `Papers.arxiv_2511_12093.hasDerivWithinAt_oneStepReturnUtility_left`,
  `Papers.arxiv_2511_12093.hasDerivWithinAt_oneStepReturnUtility_right`,
  `Papers.arxiv_2511_12093.not_differentiableAt_oneStepReturnUtility_two`,
  `Papers.arxiv_2511_12093.not_concaveOn_oneStepReturnUtility`: one-step frictionless binary
  market with logarithmic utility over $\{0, 1\}$, computing one-sided derivatives $1/2$ and
  $5/8$ at $z = 2$ and proving non-differentiability and non-concavity on $(1, \infty)$.

## Source correspondence

Corresponds to `impfin.tex` (`arXiv:2511.12093v2`), Section 2:
* `\label{notconvex}` (lines 284–329): `dominatedTerminalCash`, `coordMeasure`,
  `coordFiltration`, `exampleNotConvexMarket`, `strategyH`, `strategyG`,
  `not_convex_dominatedTerminalCash`.
* `\label{megjegyzes}` (lines 331–344): `HasMonotoneDepthResilience`,
  `not_hasMonotoneDepthResilience_exampleNotConvexMarket`, `diffusionMarket`,
  `not_hasMonotoneDepthResilience_diffusion`.
* `\label{noncon}`, `\label{baru}` (lines 361–380): `returnMeasure`, `oneStepReturnUtility`,
  `oneStepReturnUtility_eq_sSup`, `oneStepReturnUtility_eq_sSup_of_law`,
  `hasDerivWithinAt_oneStepReturnUtility_left`, `hasDerivWithinAt_oneStepReturnUtility_right`,
  `not_differentiableAt_oneStepReturnUtility_two`, `not_concaveOn_oneStepReturnUtility`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_12093

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Gaussian Support and Product-Coordinate Peeling -/

section GaussianSupport

/-- A nondegenerate real Gaussian measure assigns strictly positive measure to every nonempty
open subset of `ℝ`. -/
theorem gaussianReal_isOpen_pos (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {s : Set ℝ}
    (hs_open : IsOpen s) (hs_ne : s.Nonempty) : 0 < gaussianReal μ v s := by
  by_contra h_le
  exact (hs_open.measure_pos volume hs_ne).ne'
    (gaussianReal_absolutelyContinuous' μ hv (nonpos_iff_eq_zero.mp (not_lt.mp h_le)))

/-- A nondegenerate real Gaussian measure assigns strictly positive measure to `(a, ∞)`. -/
theorem gaussianReal_Ioi_pos (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (a : ℝ) :
    0 < gaussianReal μ v (Set.Ioi a) :=
  gaussianReal_isOpen_pos μ hv isOpen_Ioi ⟨a + 1, lt_add_one a⟩

/-- A nondegenerate real Gaussian measure assigns strictly positive measure to `(-∞, a)`. -/
theorem gaussianReal_Iio_pos (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (a : ℝ) :
    0 < gaussianReal μ v (Set.Iio a) :=
  gaussianReal_isOpen_pos μ hv isOpen_Iio ⟨a - 1, sub_one_lt a⟩

/-- If `c * x ≤ a` holds almost everywhere under a nondegenerate real Gaussian law, then
`c = 0`. -/
theorem eq_zero_of_ae_mul_le {μ : ℝ} {v : ℝ≥0} (hv : v ≠ 0) {c a : ℝ}
    (h : ∀ᵐ x ∂gaussianReal μ v, c * x ≤ a) : c = 0 := by
  by_contra hc
  rcases lt_or_gt_of_ne hc with hc_lt | hc_gt
  · refine (gaussianReal_Iio_pos μ hv (a / c)).ne'
      (measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp h))
    change ¬ (c * x ≤ a)
    rw [not_le, mul_comm]
    exact (lt_div_iff_of_neg hc_lt).mp hx
  · refine (gaussianReal_Ioi_pos μ hv (a / c)).ne'
      (measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp h))
    change ¬ (c * x ≤ a)
    rw [not_le, mul_comm]
    exact (div_lt_iff₀ hc_gt).mp hx

/-- A product of standard real Gaussian measures on `Fin n → ℝ` assigns strictly positive measure
to every nonempty open set. -/
theorem gaussianPi_open_pos (n : ℕ) {U : Set (Fin n → ℝ)} (hU_open : IsOpen U)
    (hU_ne : U.Nonempty) : 0 < (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) U := by
  obtain ⟨x, hx⟩ := hU_ne
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU_open x hx
  have h_ball :
      0 < (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) (Metric.ball x r) := by
    rw [Measure.pi_ball _ x hr_pos, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro i _
    exact (gaussianReal_isOpen_pos 0 one_ne_zero Metric.isOpen_ball
      ⟨x i, Metric.mem_ball_self hr_pos⟩).ne'
  exact lt_of_lt_of_le h_ball (measure_mono hr_sub)

end GaussianSupport

/-! ### 2. Nonconvexity of Dominated Terminal Cash -/

section NotConvexExample

/-- Set $\mathcal{S}$ of measurable random variables dominated almost surely by the terminal
cash account $\xi^X_T$ of some liquidating strategy $X \in \mathcal{A}_0$. -/
def dominatedTerminalCash {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℕ mΩ} (M : TransientMarket P ℱ) : Set (Ω → ℝ) :=
  {Y : Ω → ℝ | Measurable Y ∧
    ∃ X : ℕ → Ω → ℝ, IsLiquidatingStrategy M X ∧ Y ≤ᵐ[P] cashAccount M X M.T}

/-- Definitional characterization of membership in `dominatedTerminalCash`. -/
theorem mem_dominatedTerminalCash_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℕ mΩ} (M : TransientMarket P ℱ) (Y : Ω → ℝ) :
    Y ∈ dominatedTerminalCash M ↔
      Measurable Y ∧ ∃ X : ℕ → Ω → ℝ, IsLiquidatingStrategy M X ∧ Y ≤ᵐ[P] cashAccount M X M.T :=
  Iff.rfl

/-- Every liquidating strategy's terminal cash account belongs to `dominatedTerminalCash`. -/
theorem cashAccount_mem_dominatedTerminalCash {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℕ mΩ} (M : TransientMarket P ℱ) {X : ℕ → Ω → ℝ}
    (hX : IsLiquidatingStrategy M X) :
    cashAccount M X M.T ∈ dominatedTerminalCash M :=
  ⟨measurable_cashAccount_ambient M hX.admissible le_rfl, X, hX, EventuallyEq.le EventuallyEq.rfl⟩

/-- Product measure of three independent standard real Gaussians on `Fin 3 → ℝ`. -/
noncomputable def coordMeasure : Measure (Fin 3 → ℝ) :=
  Measure.pi fun _ : Fin 3 ↦ gaussianReal 0 1

/-- Definitional unfolding of `coordMeasure`. -/
theorem coordMeasure_def :
    coordMeasure = Measure.pi fun _ : Fin 3 ↦ gaussianReal 0 1 := by rfl

/-- `coordMeasure` is a probability measure. -/
instance instIsProbabilityMeasureCoordMeasure : IsProbabilityMeasure coordMeasure := by
  rw [coordMeasure_def]; infer_instance

/-- Prefix projection of `Fin 3 → ℝ` onto the first `min t 3` coordinates. -/
def coordPrefix (t : ℕ) (ω : Fin 3 → ℝ) : Fin (min t 3) → ℝ :=
  fun j ↦ ω ⟨j.1, lt_of_lt_of_le j.isLt (min_le_right t 3)⟩

/-- Definitional unfolding of `coordPrefix`. -/
theorem coordPrefix_def (t : ℕ) (ω : Fin 3 → ℝ) (j : Fin (min t 3)) :
    coordPrefix t ω j = ω ⟨j.1, lt_of_lt_of_le j.isLt (min_le_right t 3)⟩ := by rfl

private lemma measurable_coordPrefix (t : ℕ) : Measurable (coordPrefix t) :=
  measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _

/-- Natural coordinate filtration on `Fin 3 → ℝ` with `ℱ 0 = ⊥` and `ℱ t` generated by the
first `min t 3` coordinates. -/
def coordFiltration : Filtration ℕ (inferInstance : MeasurableSpace (Fin 3 → ℝ)) where
  seq t := MeasurableSpace.pi.comap (coordPrefix t)
  mono' t₁ t₂ hle := by
    let r : (Fin (min t₂ 3) → ℝ) → (Fin (min t₁ 3) → ℝ) :=
      fun v j ↦ v ⟨j.1, lt_of_lt_of_le j.isLt (le_min (le_trans (min_le_left _ _) hle)
        (min_le_right _ _))⟩
    have h_comp : coordPrefix t₁ = r ∘ coordPrefix t₂ := rfl
    have h_meas : Measurable r := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
    dsimp only
    rw [h_comp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono h_meas.comap_le
  le' t := (measurable_coordPrefix t).comap_le

/-- Evaluation of `coordFiltration` at time `t`. -/
theorem coordFiltration_apply (t : ℕ) :
    coordFiltration t = MeasurableSpace.pi.comap (coordPrefix t) := by rfl

/-- At time `0`, `coordFiltration 0` is the bottom `σ`-algebra `⊥`. -/
theorem coordFiltration_zero : coordFiltration 0 = ⊥ := by
  rw [coordFiltration_apply]
  refine le_antisymm ?_ bot_le
  rintro s ⟨u, _, rfl⟩
  have h_sub : Subsingleton (Fin (min 0 3) → ℝ) :=
    ⟨fun _ _ ↦ funext fun j ↦ absurd j.isLt (by simp)⟩
  rcases u.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact @MeasurableSet.empty _ ⊥
  · have h_univ : u = Set.univ := Set.eq_univ_iff_forall.mpr fun y ↦ (h_sub.elim y x) ▸ hx
    rw [h_univ]
    exact @MeasurableSet.univ _ ⊥

/-- `coordFiltration 0` is `coordMeasure`-trivial. -/
theorem isTrivialSigmaAlgebra_coordFiltration_zero :
    IsTrivialSigmaAlgebra coordMeasure (coordFiltration 0) := by
  rw [isTrivialSigmaAlgebra_iff, coordFiltration_zero]
  intro s hs
  rw [MeasurableSpace.measurableSet_bot_iff] at hs
  rcases hs with rfl | rfl
  · exact Or.inl measure_empty
  · exact Or.inr measure_univ

/-- Mid-price process for the three-period nonconvexity market: `P 0 = 0` and `P t ω = ω (t - 1)`
for `1 ≤ t ≤ 3`. -/
def examplePrice (t : ℕ) (ω : Fin 3 → ℝ) : ℝ :=
  if h : 1 ≤ t ∧ t ≤ 3 then ω ⟨t - 1, by omega⟩ else 0

/-- Definitional unfolding of `examplePrice`. -/
theorem examplePrice_def (t : ℕ) (ω : Fin 3 → ℝ) :
    examplePrice t ω = if h : 1 ≤ t ∧ t ≤ 3 then ω ⟨t - 1, by omega⟩ else 0 := by rfl

/-- Value of `examplePrice` at time `0`. -/
@[simp] theorem examplePrice_zero (ω : Fin 3 → ℝ) : examplePrice 0 ω = 0 := by
  simp [examplePrice_def]

/-- Value of `examplePrice` at time `1`. -/
@[simp] theorem examplePrice_one (ω : Fin 3 → ℝ) : examplePrice 1 ω = ω 0 := by
  simp [examplePrice_def]

/-- Value of `examplePrice` at time `2`. -/
@[simp] theorem examplePrice_two (ω : Fin 3 → ℝ) : examplePrice 2 ω = ω 1 := by
  simp [examplePrice_def]

/-- Value of `examplePrice` at time `3`. -/
@[simp] theorem examplePrice_three (ω : Fin 3 → ℝ) : examplePrice 3 ω = ω 2 := by
  simp [examplePrice_def]

private lemma measurable_examplePrice_adapted (t : ℕ) :
    Measurable[coordFiltration t] (examplePrice t) := by
  by_cases ht : 1 ≤ t ∧ t ≤ 3
  · have h_eq : examplePrice t =
        (fun v : Fin (min t 3) → ℝ ↦ v ⟨t - 1, by omega⟩) ∘ coordPrefix t := by
      ext ω; simp [examplePrice_def, ht, coordPrefix_def]
    rw [h_eq, coordFiltration_apply]
    exact (measurable_pi_apply _).comp (comap_measurable (coordPrefix t))
  · have h_eq : examplePrice t = fun _ ↦ 0 := by ext ω; simp [examplePrice_def, ht]
    rw [h_eq]; exact measurable_const

/-- Ambient measurability of `examplePrice t`. -/
theorem measurable_examplePrice (t : ℕ) : Measurable (examplePrice t) :=
  (measurable_examplePrice_adapted t).mono (coordFiltration.le t) le_rfl

/-- `coordFiltration` coincides with the natural filtration of `examplePrice`. -/
theorem coordFiltration_eq_natural :
    coordFiltration =
      Filtration.natural examplePrice fun t ↦ (measurable_examplePrice t).stronglyMeasurable := by
  ext t s
  constructor
  · intro hs
    have h_le :
        coordFiltration t ≤
          Filtration.natural examplePrice
            (fun k ↦ (measurable_examplePrice k).stronglyMeasurable) t := by
      rw [coordFiltration_apply, MeasurableSpace.pi, MeasurableSpace.comap_iSup]
      refine iSup_le fun j ↦ ?_
      rw [MeasurableSpace.comap_comp]
      have h_eq :
          ((fun b : Fin (min t 3) → ℝ ↦ b j) ∘ coordPrefix t) = examplePrice ((j : ℕ) + 1) := by
        ext ω
        have hj1 : 1 ≤ (j : ℕ) + 1 := Nat.le_add_left 1 _
        have hj3 : (j : ℕ) + 1 ≤ 3 := by omega
        simp [coordPrefix_def, examplePrice_def, hj1, hj3]
      rw [h_eq]
      exact le_iSup_of_le ((j : ℕ) + 1) (le_iSup_of_le (by omega) le_rfl)
    exact h_le s hs
  · intro hs
    have h_nat_le :
        Filtration.natural examplePrice
          (fun k ↦ (measurable_examplePrice k).stronglyMeasurable) t ≤ coordFiltration t :=
      iSup₂_le fun k hk ↦ Measurable.comap_le
        ((measurable_examplePrice_adapted k).mono (coordFiltration.mono hk) le_rfl)
    exact h_nat_le s hs

/-- Three-period transient-impact market with zero resilience, zero initial spread, zero
obligation, independent standard Gaussian prices, and depths `(1, 10, 10)`. -/
noncomputable def exampleNotConvexMarket : TransientMarket coordMeasure coordFiltration where
  T := 3
  two_le_T := by decide
  price := examplePrice
  price_adapted t _ := measurable_examplePrice_adapted t
  resilience _ _ := 0
  resilience_adapted _ _ := measurable_const
  resilience_nonneg _ _ _ := le_rfl
  depth t _ := if t = 1 then 1 else 10
  depth_adapted _ _ _ := measurable_const
  depth_pos t _ _ _ := by split_ifs <;> norm_num
  initSpread := 0
  initSpread_nonneg := le_rfl
  obligation _ := 0
  obligation_measurable := measurable_const

/-- Horizon of `exampleNotConvexMarket`. -/
@[simp] theorem exampleNotConvexMarket_T : exampleNotConvexMarket.T = 3 := by rfl

/-- Price process of `exampleNotConvexMarket`. -/
@[simp] theorem exampleNotConvexMarket_price (t : ℕ) (ω : Fin 3 → ℝ) :
    exampleNotConvexMarket.price t ω = examplePrice t ω := by rfl

/-- Zero resilience of `exampleNotConvexMarket`. -/
@[simp] theorem exampleNotConvexMarket_resilience (t : ℕ) (ω : Fin 3 → ℝ) :
    exampleNotConvexMarket.resilience t ω = 0 := by rfl

/-- Market depth at time `1` in `exampleNotConvexMarket`. -/
@[simp] theorem exampleNotConvexMarket_depth_one (ω : Fin 3 → ℝ) :
    exampleNotConvexMarket.depth 1 ω = 1 := by rfl

/-- Market depth at time `2` in `exampleNotConvexMarket`. -/
@[simp] theorem exampleNotConvexMarket_depth_two (ω : Fin 3 → ℝ) :
    exampleNotConvexMarket.depth 2 ω = 10 := by rfl

/-- Market depth at time `3` in `exampleNotConvexMarket`. -/
@[simp] theorem exampleNotConvexMarket_depth_three (ω : Fin 3 → ℝ) :
    exampleNotConvexMarket.depth 3 ω = 10 := by rfl

/-- Zero initial half-spread of `exampleNotConvexMarket`. -/
@[simp]
theorem exampleNotConvexMarket_initSpread : exampleNotConvexMarket.initSpread = 0 := by rfl

/-- All discount factors in `exampleNotConvexMarket` equal `1`. -/
@[simp] theorem exampleNotConvexMarket_discount (j t : ℕ) (ω : Fin 3 → ℝ) :
    discount exampleNotConvexMarket j t ω = 1 := by simp [discount_def]

/-- Explicit terminal cash account formula for any strategy in `exampleNotConvexMarket`. -/
theorem exampleNotConvexMarket_cashAccount_eq (X : ℕ → (Fin 3 → ℝ) → ℝ) (ω : Fin 3 → ℝ) :
    cashAccount exampleNotConvexMarket X 3 ω =
      -(ω 0 * strategyIncrement X 1 ω + ω 1 * strategyIncrement X 2 ω +
          ω 2 * strategyIncrement X 3 ω) -
        (|strategyIncrement X 1 ω| ^ 2 +
          |strategyIncrement X 2 ω| *
            (|strategyIncrement X 1 ω| + |strategyIncrement X 2 ω| / 10) +
          |strategyIncrement X 3 ω| *
            (|strategyIncrement X 1 ω| + |strategyIncrement X 2 ω| / 10 +
              |strategyIncrement X 3 ω| / 10)) := by
  have h := cashAccount_terminal_eq_explicit exampleNotConvexMarket X ω
  rw [exampleNotConvexMarket_T] at h
  rw [h]
  have h1 : (Finset.Icc 1 1 : Finset ℕ) = {1} := by decide
  have h2 : (Finset.Icc 1 2 : Finset ℕ) = {1, 2} := by decide
  have h3 : (Finset.Icc 1 3 : Finset ℕ) = {1, 2, 3} := by decide
  simp only [h3, h2, h1, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
    Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true,
    exampleNotConvexMarket_price, examplePrice_one, examplePrice_two, examplePrice_three,
    exampleNotConvexMarket_discount, exampleNotConvexMarket_initSpread, mul_zero, zero_add,
    exampleNotConvexMarket_depth_one, exampleNotConvexMarket_depth_two,
    exampleNotConvexMarket_depth_three, div_one, one_div, inv_mul_eq_div]
  ring

/-- Deterministic increments `(1, 1, -2)` for `strategyH`. -/
def incrementsH (t : ℕ) (_ : Fin 3 → ℝ) : ℝ :=
  if t = 1 then 1 else if t = 2 then 1 else if t = 3 then -2 else 0

/-- Deterministic increments `(3/2, 0, -3/2)` for `strategyG`. -/
noncomputable def incrementsG (t : ℕ) (_ : Fin 3 → ℝ) : ℝ :=
  if t = 1 then 3 / 2 else if t = 2 then 0 else if t = 3 then -3 / 2 else 0

/-- First deterministic liquidating strategy `H = (1, 1, -2)`. -/
noncomputable def strategyH : ℕ → (Fin 3 → ℝ) → ℝ := strategyFromIncrements incrementsH

/-- Second deterministic liquidating strategy `G = (3/2, 0, -3/2)`. -/
noncomputable def strategyG : ℕ → (Fin 3 → ℝ) → ℝ := strategyFromIncrements incrementsG

/-- Definitional unfolding of `strategyH`. -/
theorem strategyH_def : strategyH = strategyFromIncrements incrementsH := by rfl

/-- Definitional unfolding of `strategyG`. -/
theorem strategyG_def : strategyG = strategyFromIncrements incrementsG := by rfl

/-- `strategyH` is an admissible liquidating strategy in `exampleNotConvexMarket`. -/
theorem isLiquidatingStrategy_strategyH :
    IsLiquidatingStrategy exampleNotConvexMarket strategyH := by
  rw [strategyH_def]
  refine isLiquidatingStrategy_strategyFromIncrements exampleNotConvexMarket
    (fun _ _ _ ↦ measurable_const) fun _ ↦ ?_
  rw [exampleNotConvexMarket_T]
  have h2 : (Finset.Icc 1 (3 - 1) : Finset ℕ) = {1, 2} := by decide
  rw [h2]; simp [incrementsH]; norm_num

/-- `strategyG` is an admissible liquidating strategy in `exampleNotConvexMarket`. -/
theorem isLiquidatingStrategy_strategyG :
    IsLiquidatingStrategy exampleNotConvexMarket strategyG := by
  rw [strategyG_def]
  refine isLiquidatingStrategy_strategyFromIncrements exampleNotConvexMarket
    (fun _ _ _ ↦ measurable_const) fun _ ↦ ?_
  rw [exampleNotConvexMarket_T]
  have h2 : (Finset.Icc 1 (3 - 1) : Finset ℕ) = {1, 2} := by decide
  rw [h2]; simp [incrementsG]; norm_num

/-- Terminal cash account of `strategyH` in `exampleNotConvexMarket`. -/
theorem cashAccount_strategyH (ω : Fin 3 → ℝ) :
    cashAccount exampleNotConvexMarket strategyH 3 ω = -(ω 0 + ω 1 - 2 * ω 2) - 47 / 10 := by
  rw [exampleNotConvexMarket_cashAccount_eq, strategyH_def,
    strategyIncrement_strategyFromIncrements_of_pos incrementsH (by decide) ω,
    strategyIncrement_strategyFromIncrements_of_pos incrementsH (by decide) ω,
    strategyIncrement_strategyFromIncrements_of_pos incrementsH (by decide) ω]
  simp [incrementsH]; norm_num; ring

/-- Terminal cash account of `strategyG` in `exampleNotConvexMarket`. -/
theorem cashAccount_strategyG (ω : Fin 3 → ℝ) :
    cashAccount exampleNotConvexMarket strategyG 3 ω =
      -(3 / 2 * ω 0 - 3 / 2 * ω 2) - 189 / 40 := by
  rw [exampleNotConvexMarket_cashAccount_eq, strategyG_def,
    strategyIncrement_strategyFromIncrements_of_pos incrementsG (by decide) ω,
    strategyIncrement_strategyFromIncrements_of_pos incrementsG (by decide) ω,
    strategyIncrement_strategyFromIncrements_of_pos incrementsG (by decide) ω]
  simp [incrementsG]; norm_num; ring

private lemma eq_of_measurable_comap {α β γ : Type*} [mβ : MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSingletonClass γ] {g : α → β} {f : α → γ}
    (hf : Measurable[mβ.comap g] f) {x y : α} (hxy : g x = g y) : f x = f y := by
  obtain ⟨s, _, hs⟩ := hf (MeasurableSet.singleton (f x))
  have hx : g x ∈ s := by change x ∈ g ⁻¹' s; rw [hs]; rfl
  have hy : y ∈ g ⁻¹' s := by change g y ∈ s; rw [← hxy]; exact hx
  rw [hs] at hy; exact hy.symm

private lemma eq_const_of_measurable_coordFiltration_zero {f : (Fin 3 → ℝ) → ℝ}
    (hf : Measurable[coordFiltration 0] f) : ∃ c : ℝ, f = fun _ ↦ c :=
  have h_sub : Subsingleton (Fin (min 0 3) → ℝ) :=
    ⟨fun _ _ ↦ funext fun j ↦ absurd j.isLt (by simp)⟩
  ⟨f 0, funext fun ω ↦ eq_of_measurable_comap hf (h_sub.elim _ _)⟩

private lemma eq_of_measurable_coordFiltration_one {f : (Fin 3 → ℝ) → ℝ}
    (hf : Measurable[coordFiltration 1] f) {ω₁ ω₂ : Fin 3 → ℝ} (h0 : ω₁ 0 = ω₂ 0) :
    f ω₁ = f ω₂ :=
  eq_of_measurable_comap hf (funext fun j ↦ by fin_cases j; exact h0)

private lemma insertNth_eq_update {n : ℕ} (i : Fin (n + 1)) (x : ℝ) (y : Fin n → ℝ) :
    i.insertNth x y = Function.update (i.insertNth (α := fun _ ↦ ℝ) (0 : ℝ) y) i x := by
  ext k
  by_cases hki : k = i
  · subst hki; simp
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
    simp [Fin.succAbove_ne]

private lemma ae_coeff_eq_zero_of_ae_linear_le {c a : (Fin 3 → ℝ) → ℝ} (hc : Measurable c)
    (i : Fin 3) (hc_indep : ∀ ω x, c (Function.update ω i x) = c ω)
    (ha_indep : ∀ ω x, a (Function.update ω i x) = a ω)
    (hle : ∀ᵐ ω ∂coordMeasure, c ω * ω i ≤ a ω) :
    ∀ᵐ ω ∂coordMeasure, c ω = 0 := by
  let μ : Fin 3 → Measure ℝ := fun _ ↦ gaussianReal 0 1
  let ν : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1
  let e : (Fin 2 → ℝ) × ℝ ≃ᵐ (Fin 3 → ℝ) :=
    (MeasurableEquiv.prodComm (α := Fin 2 → ℝ) (β := ℝ)).trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) i).symm
  have hmp : MeasurePreserving e (ν.prod (gaussianReal 0 1)) coordMeasure :=
    ((measurePreserving_piFinSuccAbove μ i).symm).comp Measure.measurePreserving_swap
  have hle_prod : ∀ᵐ p ∂(ν.prod (gaussianReal 0 1)),
      c (i.insertNth (α := fun _ ↦ ℝ) 0 p.1) * p.2 ≤
        a (i.insertNth (α := fun _ ↦ ℝ) 0 p.1) := by
    refine (ae_of_ae_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hle)).mono fun p hp ↦ ?_
    have he_eq : e p = i.insertNth p.2 p.1 := rfl
    rwa [he_eq, Fin.insertNth_apply_same, insertNth_eq_update i p.2 p.1, hc_indep, ha_indep] at hp
  have hc_fst : ∀ᵐ y ∂ν, c (i.insertNth (α := fun _ ↦ ℝ) 0 y) = 0 := by
    refine (Measure.ae_ae_of_ae_prod hle_prod).mono fun y hy ↦ ?_
    dsimp only at hy
    exact eq_zero_of_ae_mul_le one_ne_zero hy
  have hc_prod : ∀ᵐ p ∂(ν.prod (gaussianReal 0 1)), c (e p) = 0 := by
    refine (measurePreserving_fst.quasiMeasurePreserving.ae hc_fst).mono fun p hp ↦ ?_
    have he_eq : e p = i.insertNth p.2 p.1 := rfl
    rw [he_eq, insertNth_eq_update i p.2 p.1, hc_indep]
    exact hp
  have h_map : ∀ᵐ ω ∂Measure.map e (ν.prod (gaussianReal 0 1)), c ω = 0 :=
    (ae_map_iff hmp.measurable.aemeasurable (hc (measurableSet_singleton 0))).mpr hc_prod
  rwa [hmp.map_eq] at h_map

/-- No liquidating strategy in `exampleNotConvexMarket` dominates the midpoint of `strategyH`
and `strategyG` almost surely. -/
theorem not_exists_liquidatingStrategy_ge_midpoint :
    ¬ ∃ X : ℕ → (Fin 3 → ℝ) → ℝ, IsLiquidatingStrategy exampleNotConvexMarket X ∧
      ((1 / 2 : ℝ) • cashAccount exampleNotConvexMarket strategyH 3 +
          (1 / 2 : ℝ) • cashAccount exampleNotConvexMarket strategyG 3) ≤ᵐ[coordMeasure]
        cashAccount exampleNotConvexMarket X 3 := by
  rintro ⟨X, hX, hdom⟩
  have h1_meas : Measurable[coordFiltration 0] (strategyIncrement X 1) :=
    measurable_strategyIncrement hX.admissible (by decide) (by decide)
  have h2_meas : Measurable[coordFiltration 1] (strategyIncrement X 2) :=
    measurable_strategyIncrement hX.admissible (by decide) (by decide)
  obtain ⟨h1_const, hh1⟩ := eq_const_of_measurable_coordFiltration_zero h1_meas
  let h2 : (Fin 3 → ℝ) → ℝ := strategyIncrement X 2
  let h3 : (Fin 3 → ℝ) → ℝ := strategyIncrement X 3
  have hh1_apply (ω : Fin 3 → ℝ) : strategyIncrement X 1 ω = h1_const := congrFun hh1 ω
  have hh3_eq (ω : Fin 3 → ℝ) : h3 ω = -(h1_const + h2 ω) := by
    have h_term := strategyIncrement_terminal_eq_neg_sum hX ω
    rw [exampleNotConvexMarket_T] at h_term
    have h_icc2 : (Finset.Icc 1 (3 - 1) : Finset ℕ) = {1, 2} := by decide
    rw [h_icc2, Finset.sum_insert (by decide), Finset.sum_singleton, hh1_apply] at h_term
    dsimp only [h3, h2]
    rw [h_term]
  have hh2_indep (k : Fin 3) (hk : k ≠ 0) (ω : Fin 3 → ℝ) (x : ℝ) :
      h2 (Function.update ω k x) = h2 ω :=
    eq_of_measurable_coordFiltration_one h2_meas (by simp [hk.symm])
  have hh3_indep (k : Fin 3) (hk : k ≠ 0) (ω : Fin 3 → ℝ) (x : ℝ) :
      h3 (Function.update ω k x) = h3 ω := by
    rw [hh3_eq, hh3_eq, hh2_indep k hk]
  let fric (ω : Fin 3 → ℝ) : ℝ :=
    |h1_const| ^ 2 + |h2 ω| * (|h1_const| + |h2 ω| / 10) +
      |h3 ω| * (|h1_const| + |h2 ω| / 10 + |h3 ω| / 10)
  have hfric_indep (k : Fin 3) (hk : k ≠ 0) (ω : Fin 3 → ℝ) (x : ℝ) :
      fric (Function.update ω k x) = fric ω := by
    simp only [fric, hh2_indep k hk, hh3_indep k hk]
  have h_ineq : ∀ᵐ ω ∂coordMeasure,
      (h3 ω - (-7 / 4)) * ω 2 + (h2 ω - 1 / 2) * ω 1 + (h1_const - 5 / 4) * ω 0 ≤
        377 / 80 - fric ω := by
    refine hdom.mono fun ω hω ↦ ?_
    have h_lhs :
        ((1 / 2 : ℝ) • cashAccount exampleNotConvexMarket strategyH 3 +
            (1 / 2 : ℝ) • cashAccount exampleNotConvexMarket strategyG 3) ω =
          -(5 / 4 * ω 0 + 1 / 2 * ω 1 - 7 / 4 * ω 2) - 377 / 80 := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, cashAccount_strategyH,
        cashAccount_strategyG]
      ring
    have h_rhs :
        cashAccount exampleNotConvexMarket X 3 ω =
          -(ω 0 * h1_const + ω 1 * h2 ω + ω 2 * h3 ω) - fric ω := by
      rw [exampleNotConvexMarket_cashAccount_eq, hh1_apply]
    rw [h_lhs, h_rhs] at hω; linarith
  have hc3_meas : Measurable (fun ω ↦ h3 ω - (-7 / 4 : ℝ)) :=
    (measurable_strategyIncrement_ambient hX.admissible (by decide)).sub measurable_const
  have hc2_meas : Measurable (fun ω ↦ h2 ω - (1 / 2 : ℝ)) :=
    (measurable_strategyIncrement_ambient hX.admissible (by decide)).sub measurable_const
  have h_c3_zero : ∀ᵐ ω ∂coordMeasure, h3 ω - (-7 / 4 : ℝ) = 0 := by
    refine ae_coeff_eq_zero_of_ae_linear_le hc3_meas 2
      (a := fun ω ↦ 377 / 80 - fric ω - (h2 ω - 1 / 2) * ω 1 - (h1_const - 5 / 4) * ω 0)
      (fun ω x ↦ by simp [hh3_indep 2 (by decide)])
      (fun ω x ↦ by simp [hfric_indep 2 (by decide), hh2_indep 2 (by decide)]) ?_
    exact h_ineq.mono fun ω hω ↦ by linarith
  have h_ineq2 : ∀ᵐ ω ∂coordMeasure,
      (h2 ω - 1 / 2) * ω 1 ≤ (377 / 80 - fric ω) - (h1_const - 5 / 4) * ω 0 := by
    filter_upwards [h_ineq, h_c3_zero] with ω hω h30
    rw [h30, zero_mul, zero_add] at hω; linarith
  have h_c2_zero : ∀ᵐ ω ∂coordMeasure, h2 ω - (1 / 2 : ℝ) = 0 :=
    ae_coeff_eq_zero_of_ae_linear_le hc2_meas 1
      (a := fun ω ↦ (377 / 80 - fric ω) - (h1_const - 5 / 4) * ω 0)
      (fun ω x ↦ by simp [hh2_indep 1 (by decide)])
      (fun ω x ↦ by simp [hfric_indep 1 (by decide)]) h_ineq2
  let fricConst : ℝ :=
    |h1_const| ^ 2 + |(1 / 2 : ℝ)| * (|h1_const| + |(1 / 2 : ℝ)| / 10) +
      |(-7 / 4 : ℝ)| * (|h1_const| + |(1 / 2 : ℝ)| / 10 + |(-7 / 4 : ℝ)| / 10)
  have h_c1_zero : ∀ᵐ ω ∂coordMeasure, h1_const - (5 / 4 : ℝ) = 0 := by
    refine ae_coeff_eq_zero_of_ae_linear_le
      (c := fun _ ↦ h1_const - (5 / 4 : ℝ)) (a := fun _ ↦ 377 / 80 - fricConst)
      measurable_const 0 (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) ?_
    filter_upwards [h_ineq2, h_c2_zero, h_c3_zero] with ω hω h20 h30
    have hfric_val : fric ω = fricConst := by
      dsimp only [fric, fricConst]
      rw [sub_eq_zero.mp h20, sub_eq_zero.mp h30]
    rw [h20, zero_mul, hfric_val] at hω; linarith
  have h_all : ∀ᵐ ω ∂coordMeasure,
      h1_const = 5 / 4 ∧ h2 ω = 1 / 2 ∧ h3 ω = -7 / 4 ∧ 377 / 80 - fric ω ≥ 0 := by
    filter_upwards [h_ineq, h_c1_zero, h_c2_zero, h_c3_zero] with ω hω h10 h20 h30
    refine ⟨sub_eq_zero.mp h10, sub_eq_zero.mp h20, sub_eq_zero.mp h30, ?_⟩
    rw [h10, h20, h30, zero_mul, zero_mul, zero_mul, add_zero, add_zero] at hω; linarith
  obtain ⟨ω, h1_eq, h2_eq, h3_eq, h_num⟩ := h_all.exists
  have h_fric_eval : fric ω = 767 / 160 := by
    dsimp only [fric]; rw [h1_eq, h2_eq, h3_eq]; norm_num
  linarith

/-- The set `dominatedTerminalCash exampleNotConvexMarket` fails convexity. -/
theorem not_convex_dominatedTerminalCash :
    ¬ Convex ℝ (dominatedTerminalCash exampleNotConvexMarket) := by
  intro hconv
  have h_mid :
      ((1 / 2 : ℝ) • cashAccount exampleNotConvexMarket strategyH 3 +
          (1 / 2 : ℝ) • cashAccount exampleNotConvexMarket strategyG 3) ∈
        dominatedTerminalCash exampleNotConvexMarket :=
    hconv (cashAccount_mem_dominatedTerminalCash _ isLiquidatingStrategy_strategyH)
      (cashAccount_mem_dominatedTerminalCash _ isLiquidatingStrategy_strategyG)
      (by norm_num) (by norm_num) (by norm_num)
  rw [mem_dominatedTerminalCash_iff, exampleNotConvexMarket_T] at h_mid
  exact not_exists_liquidatingStrategy_ge_midpoint h_mid.2

end NotConvexExample

/-! ### 3. Failure of the Bank–Dolinsky Monotonicity Condition -/

section MonotonicityRemark

/-- Bank–Dolinsky monotonicity condition in discrete time: the discounted depth process
$t \mapsto \rho_{0,t}^2 \delta_t$ is almost surely strictly decreasing on $\{1, \ldots, T\}$. -/
def HasMonotoneDepthResilience {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℕ mΩ} (M : TransientMarket P ℱ) : Prop :=
  ∀ᵐ ω ∂P, StrictAntiOn (fun t ↦ (discount M 0 t ω) ^ 2 * M.depth t ω) (Set.Icc 1 M.T)

/-- Pointwise inequality characterization of `HasMonotoneDepthResilience`. -/
theorem hasMonotoneDepthResilience_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℕ mΩ} (M : TransientMarket P ℱ) :
    HasMonotoneDepthResilience M ↔
      ∀ᵐ ω ∂P, ∀ s t, 1 ≤ s → s < t → t ≤ M.T →
        (discount M 0 t ω) ^ 2 * M.depth t ω < (discount M 0 s ω) ^ 2 * M.depth s ω := by
  refine ⟨fun h ↦ h.mono fun ω hω s t hs hst ht ↦ ?_, fun h ↦ h.mono fun ω hω s hs t ht hst ↦ ?_⟩
  · exact hω ⟨hs, hst.le.trans ht⟩ ⟨hs.trans hst.le, ht⟩ hst
  · exact hω s t hs.1 hst ht.2

/-- The market `exampleNotConvexMarket` violates `HasMonotoneDepthResilience`. -/
theorem not_hasMonotoneDepthResilience_exampleNotConvexMarket :
    ¬ HasMonotoneDepthResilience exampleNotConvexMarket := by
  rw [hasMonotoneDepthResilience_iff]
  intro h
  obtain ⟨_, hω⟩ := h.exists
  have h_lt := hω 1 2 le_rfl (by decide) (by decide)
  simp only [exampleNotConvexMarket_discount, one_pow, one_mul,
    exampleNotConvexMarket_depth_two, exampleNotConvexMarket_depth_one] at h_lt
  norm_num at h_lt

/-- Product measure of four independent standard Gaussians driving a two-step two-dimensional
diffusion discretization. -/
noncomputable def diffusionMeasure : Measure (Fin 4 → ℝ) :=
  Measure.pi fun _ : Fin 4 ↦ gaussianReal 0 1

/-- Definitional unfolding of `diffusionMeasure`. -/
theorem diffusionMeasure_def :
    diffusionMeasure = Measure.pi fun _ : Fin 4 ↦ gaussianReal 0 1 := by rfl

/-- `diffusionMeasure` is a probability measure. -/
instance instIsProbabilityMeasureDiffusionMeasure : IsProbabilityMeasure diffusionMeasure := by
  rw [diffusionMeasure_def]; infer_instance

/-- Prefix projection of `Fin 4 → ℝ` onto the first `min (2 * t) 4` coordinates. -/
def diffusionPrefix (t : ℕ) (ω : Fin 4 → ℝ) : Fin (min (2 * t) 4) → ℝ :=
  fun j ↦ ω ⟨j.1, lt_of_lt_of_le j.isLt (min_le_right (2 * t) 4)⟩

private lemma measurable_diffusionPrefix (t : ℕ) : Measurable (diffusionPrefix t) :=
  measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _

/-- Natural filtration on `Fin 4 → ℝ` revealing two Gaussian shocks at each discrete step. -/
def diffusionFiltration : Filtration ℕ (inferInstance : MeasurableSpace (Fin 4 → ℝ)) where
  seq t := MeasurableSpace.pi.comap (diffusionPrefix t)
  mono' t₁ t₂ hle := by
    let r : (Fin (min (2 * t₂) 4) → ℝ) → (Fin (min (2 * t₁) 4) → ℝ) :=
      fun v j ↦ v ⟨j.1, lt_of_lt_of_le j.isLt (le_min (le_trans (min_le_left _ _)
        (Nat.mul_le_mul_left 2 hle)) (min_le_right _ _))⟩
    have h_comp : diffusionPrefix t₁ = r ∘ diffusionPrefix t₂ := rfl
    have h_meas : Measurable r := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
    dsimp only
    rw [h_comp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono h_meas.comap_le
  le' t := (measurable_diffusionPrefix t).comap_le

/-- First-step two-dimensional Gaussian shock vector. -/
def diffusionShock1 (ω : Fin 4 → ℝ) : Fin 2 → ℝ :=
  fun j ↦ ω ⟨j.1, lt_of_lt_of_le j.isLt (by decide)⟩

/-- Second-step two-dimensional Gaussian shock vector. -/
def diffusionShock2 (ω : Fin 4 → ℝ) : Fin 2 → ℝ :=
  fun j ↦ ω ⟨j.1 + 2, by omega⟩

private lemma measurable_diffusionShock1_coord (j : Fin 2) :
    Measurable[diffusionFiltration 1] (fun ω ↦ diffusionShock1 ω j) := by
  change Measurable[MeasurableSpace.pi.comap (diffusionPrefix 1)]
    ((fun v : Fin (min (2 * 1) 4) → ℝ ↦ v ⟨j.1, lt_of_lt_of_le j.isLt (by decide)⟩) ∘
      diffusionPrefix 1)
  exact (measurable_pi_apply _).comp (comap_measurable (diffusionPrefix 1))

private lemma measurable_diffusionShock2_coord (j : Fin 2) :
    Measurable[diffusionFiltration 2] (fun ω ↦ diffusionShock2 ω j) := by
  change Measurable[MeasurableSpace.pi.comap (diffusionPrefix 2)]
    ((fun v : Fin (min (2 * 2) 4) → ℝ ↦ v ⟨j.1 + 2, by omega⟩) ∘ diffusionPrefix 2)
  exact (measurable_pi_apply _).comp (comap_measurable (diffusionPrefix 2))

/-- Coordinate walk `(x₀ + t μ + ...)` driven by `diffusionShock1` and `diffusionShock2`. -/
def diffusionCoord (x₀ μ : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) (coord : Fin 2)
    (t : ℕ) (ω : Fin 4 → ℝ) : ℝ :=
  if t = 0 then x₀
  else if t = 1 then x₀ + μ + (A.mulVec (diffusionShock1 ω)) coord
  else x₀ + 2 * μ + (A.mulVec (diffusionShock1 ω)) coord + (A.mulVec (diffusionShock2 ω)) coord

private lemma continuous_diffusionCoord (x₀ μ : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) (coord : Fin 2)
    (t : ℕ) : Continuous (diffusionCoord x₀ μ A coord t) := by
  have h1 : Continuous (fun ω ↦ (A.mulVec (diffusionShock1 ω)) coord) := by
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_finsetSum _ fun j _ ↦
      continuous_const.mul (continuous_apply (⟨j.1, lt_of_lt_of_le j.isLt (by decide)⟩ : Fin 4))
  have h2 : Continuous (fun ω ↦ (A.mulVec (diffusionShock2 ω)) coord) := by
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_finsetSum _ fun j _ ↦
      continuous_const.mul (continuous_apply (⟨j.1 + 2, by omega⟩ : Fin 4))
  unfold diffusionCoord
  rcases eq_or_ne t 0 with rfl | ht0
  · simp only [↓reduceIte]; exact continuous_const
  · rcases eq_or_ne t 1 with rfl | ht1
    · simp only [one_ne_zero, ↓reduceIte]; exact continuous_const.add h1
    · simp only [ht0, ht1, ↓reduceIte]; exact (continuous_const.add h1).add h2

private lemma measurable_diffusionCoord (x₀ μ : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ)
    (coord : Fin 2) (t : ℕ) :
    Measurable[diffusionFiltration t] (diffusionCoord x₀ μ A coord t) := by
  have h1 : Measurable[diffusionFiltration 1] (fun ω ↦ (A.mulVec (diffusionShock1 ω)) coord) := by
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum _ fun j _ ↦
      measurable_const.mul (measurable_diffusionShock1_coord j)
  have h2 : Measurable[diffusionFiltration 2] (fun ω ↦ (A.mulVec (diffusionShock2 ω)) coord) := by
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum _ fun j _ ↦
      measurable_const.mul (measurable_diffusionShock2_coord j)
  unfold diffusionCoord
  rcases eq_or_ne t 0 with rfl | ht0
  · simp only [↓reduceIte]; exact measurable_const
  · rcases eq_or_ne t 1 with rfl | ht1
    · simp only [one_ne_zero, ↓reduceIte]; exact measurable_const.add h1
    · simp only [ht0, ht1, ↓reduceIte]
      exact (measurable_const.add (h1.mono (diffusionFiltration.mono (by omega)) le_rfl)).add
        (h2.mono (diffusionFiltration.mono (by omega)) le_rfl)

/-- Two-period discrete-time market with exponential resilience $r_t = \exp(Q_t)$ and depth
$\delta_t = \delta + \exp(W_t)$ driven by a two-dimensional Gaussian walk `(Q_t, W_t)` with
drift `(μQ, μW)` and diffusion matrix `A`. -/
noncomputable def diffusionMarket (q₀ w₀ μQ μW δ : ℝ) (hδ : 0 < δ)
    (A : Matrix (Fin 2) (Fin 2) ℝ) : TransientMarket diffusionMeasure diffusionFiltration where
  T := 2
  two_le_T := le_rfl
  price t ω := diffusionCoord q₀ μQ A 0 t ω
  price_adapted t _ := measurable_diffusionCoord q₀ μQ A 0 t
  resilience t ω := Real.exp (diffusionCoord q₀ μQ A 0 t ω)
  resilience_adapted t _ :=
    Real.continuous_exp.measurable.comp (measurable_diffusionCoord q₀ μQ A 0 t)
  resilience_nonneg _ _ _ := (Real.exp_pos _).le
  depth t ω := δ + Real.exp (diffusionCoord w₀ μW A 1 t ω)
  depth_adapted t _ _ :=
    measurable_const.add
      (Real.continuous_exp.measurable.comp (measurable_diffusionCoord w₀ μW A 1 t))
  depth_pos _ _ _ _ := add_pos hδ (Real.exp_pos _)
  initSpread := 0
  initSpread_nonneg := le_rfl
  obligation _ := 0
  obligation_measurable := measurable_const

/-- Horizon of `diffusionMarket`. -/
@[simp]
theorem diffusionMarket_T (q₀ w₀ μQ μW δ : ℝ) (hδ : 0 < δ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (diffusionMarket q₀ w₀ μQ μW δ hδ A).T = 2 := by rfl

/-- Resilience process of `diffusionMarket`. -/
@[simp] theorem diffusionMarket_resilience (q₀ w₀ μQ μW δ : ℝ) (hδ : 0 < δ)
    (A : Matrix (Fin 2) (Fin 2) ℝ) (t : ℕ) (ω : Fin 4 → ℝ) :
    (diffusionMarket q₀ w₀ μQ μW δ hδ A).resilience t ω =
      Real.exp (diffusionCoord q₀ μQ A 0 t ω) := by rfl

/-- Depth process of `diffusionMarket`. -/
@[simp] theorem diffusionMarket_depth (q₀ w₀ μQ μW δ : ℝ) (hδ : 0 < δ)
    (A : Matrix (Fin 2) (Fin 2) ℝ) (t : ℕ) (ω : Fin 4 → ℝ) :
    (diffusionMarket q₀ w₀ μQ μW δ hδ A).depth t ω =
      δ + Real.exp (diffusionCoord w₀ μW A 1 t ω) := by rfl

/-- `diffusionMarket` satisfies the uniform positive depth lower bound `HasDepthLowerBound`. -/
theorem hasDepthLowerBound_diffusionMarket (q₀ w₀ μQ μW δ : ℝ) (hδ : 0 < δ)
    (A : Matrix (Fin 2) (Fin 2) ℝ) :
    HasDepthLowerBound (diffusionMarket q₀ w₀ μQ μW δ hδ A) := by
  rw [hasDepthLowerBound_iff]
  refine ⟨δ, hδ, fun t _ _ ↦ Eventually.of_forall fun ω ↦ ?_⟩
  rw [diffusionMarket_depth]
  linarith [Real.exp_pos (diffusionCoord w₀ μW A 1 t ω)]

/-- In `diffusionMarket`, if `A` is invertible (`A.det ≠ 0`), then the event that
$\rho_{0,1}^2 \delta_1 < \rho_{0,2}^2 \delta_2$ has strictly positive probability. -/
theorem pos_measure_diffusion_depth_resilience_increase (q₀ w₀ μQ μW δ : ℝ) (hδ : 0 < δ)
    {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.det ≠ 0) :
    0 < diffusionMeasure
      {ω | (discount (diffusionMarket q₀ w₀ μQ μW δ hδ A) 0 1 ω) ^ 2 *
          (diffusionMarket q₀ w₀ μQ μW δ hδ A).depth 1 ω <
        (discount (diffusionMarket q₀ w₀ μQ μW δ hδ A) 0 2 ω) ^ 2 *
          (diffusionMarket q₀ w₀ μQ μW δ hδ A).depth 2 ω} := by
  let M := diffusionMarket q₀ w₀ μQ μW δ hδ A
  let lhs : (Fin 4 → ℝ) → ℝ := fun ω ↦ (discount M 0 1 ω) ^ 2 * M.depth 1 ω
  let rhs : (Fin 4 → ℝ) → ℝ := fun ω ↦ (discount M 0 2 ω) ^ 2 * M.depth 2 ω
  have h_disc_cont (t : ℕ) : Continuous (discount M 0 t) := by
    have h_eq : discount M 0 t =
        fun ω ↦ Real.exp (-∑ i ∈ Finset.Ico 0 t, M.resilience i ω) := by
      ext ω; exact discount_def M 0 t ω
    rw [h_eq]
    refine Real.continuous_exp.comp (Continuous.neg (continuous_finsetSum _ fun i _ ↦ ?_))
    exact Real.continuous_exp.comp (continuous_diffusionCoord q₀ μQ A 0 i)
  have h_depth_cont (t : ℕ) : Continuous (M.depth t) :=
    continuous_const.add (Real.continuous_exp.comp (continuous_diffusionCoord w₀ μW A 1 t))
  have h_open : IsOpen {ω | lhs ω < rhs ω} :=
    isOpen_lt ((h_disc_cont 1).pow 2 |>.mul (h_depth_cont 1))
      ((h_disc_cont 2).pow 2 |>.mul (h_depth_cont 2))
  let L : ℝ :=
    Real.log (Real.exp (2 * Real.exp (q₀ + μQ)) * (δ + Real.exp (w₀ + μW)) + 1) -
      (w₀ + 2 * μW)
  let detA : ℝ := A 0 0 * A 1 1 - A 0 1 * A 1 0
  have hdetA : detA ≠ 0 := by simpa only [detA, ← Matrix.det_fin_two] using hA
  let ω₀ : Fin 4 → ℝ :=
    fun k ↦ if k = 2 then -A 0 1 * L / detA else if k = 3 then A 0 0 * L / detA else 0
  have h_shock1 : diffusionShock1 ω₀ = 0 := by
    ext j; fin_cases j <;> simp [diffusionShock1, ω₀]
  have h_mul1 (i : Fin 2) : (A.mulVec (diffusionShock1 ω₀)) i = 0 := by
    rw [h_shock1, Matrix.mulVec_zero, Pi.zero_apply]
  have h_mul2_1 : (A.mulVec (diffusionShock2 ω₀)) 1 = L := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, diffusionShock2, ω₀, Fin.isValue]
    have h2 : (⟨(0 : Fin 2).1 + 2, by omega⟩ : Fin 4) = 2 := rfl
    have h3 : (⟨(1 : Fin 2).1 + 2, by omega⟩ : Fin 4) = 3 := rfl
    rw [h2, h3]
    simp only [↓reduceIte, show (3 : Fin 4) ≠ 2 by decide]
    have h_alg :
        A 1 0 * (-A 0 1 * L / detA) + A 1 1 * (A 0 0 * L / detA) =
          L * ((A 0 0 * A 1 1 - A 0 1 * A 1 0) / detA) := by ring
    rw [h_alg, show A 0 0 * A 1 1 - A 0 1 * A 1 0 = detA from rfl, div_self hdetA, mul_one]
  have hQ0 : diffusionCoord q₀ μQ A 0 0 ω₀ = q₀ := by simp [diffusionCoord]
  have hQ1 : diffusionCoord q₀ μQ A 0 1 ω₀ = q₀ + μQ := by simp [diffusionCoord, h_mul1 0]
  have hW1 : diffusionCoord w₀ μW A 1 1 ω₀ = w₀ + μW := by simp [diffusionCoord, h_mul1 1]
  have hW2 : diffusionCoord w₀ μW A 1 2 ω₀ = w₀ + 2 * μW + L := by
    simp [diffusionCoord, h_mul1 1, h_mul2_1]
  have h_exp_gt :
      Real.exp (2 * Real.exp (q₀ + μQ)) * (δ + Real.exp (w₀ + μW)) <
        δ + Real.exp (w₀ + 2 * μW + L) := by
    have h_arg : w₀ + 2 * μW + L =
        Real.log (Real.exp (2 * Real.exp (q₀ + μQ)) * (δ + Real.exp (w₀ + μW)) + 1) := by
      simp only [L]; ring
    rw [h_arg, Real.exp_log (by positivity)]; linarith
  have h_mem : ω₀ ∈ {ω | lhs ω < rhs ω} := by
    change lhs ω₀ < rhs ω₀
    have h_lhs_eq : lhs ω₀ = Real.exp (-2 * Real.exp q₀) * (δ + Real.exp (w₀ + μW)) := by
      have h_ico1 : (Finset.Ico 0 1 : Finset ℕ) = {0} := by decide
      simp only [lhs, discount_def, h_ico1, Finset.sum_singleton, ← Real.exp_nat_mul]
      dsimp only [M]
      rw [diffusionMarket_resilience, diffusionMarket_depth, hQ0, hW1]
      congr 1; congr 1; push_cast; ring
    have h_rhs_eq : rhs ω₀ =
        Real.exp (-2 * Real.exp q₀) *
          (Real.exp (-2 * Real.exp (q₀ + μQ)) * (δ + Real.exp (w₀ + 2 * μW + L))) := by
      have h_ico2 : (Finset.Ico 0 2 : Finset ℕ) = {0, 1} := by decide
      simp only [rhs, discount_def, h_ico2, Finset.sum_insert, Finset.mem_singleton,
        zero_ne_one, not_false_eq_true, Finset.sum_singleton, ← Real.exp_nat_mul]
      dsimp only [M]
      rw [diffusionMarket_resilience, diffusionMarket_resilience, diffusionMarket_depth,
        hQ0, hQ1, hW2, ← mul_assoc, ← Real.exp_add]
      congr 1; congr 1; push_cast; ring
    rw [h_lhs_eq, h_rhs_eq]
    refine mul_lt_mul_of_pos_left ?_ (Real.exp_pos _)
    have h_step :
        δ + Real.exp (w₀ + μW) =
          Real.exp (-2 * Real.exp (q₀ + μQ)) *
            (Real.exp (2 * Real.exp (q₀ + μQ)) * (δ + Real.exp (w₀ + μW))) := by
      rw [← mul_assoc, ← Real.exp_add]; simp
    rw [h_step]
    exact mul_lt_mul_of_pos_left h_exp_gt (Real.exp_pos _)
  exact gaussianPi_open_pos 4 h_open ⟨ω₀, h_mem⟩

/-- A two-step exponential diffusion market with nondegenerate covariance matrix (`A.det ≠ 0`)
violates `HasMonotoneDepthResilience`. -/
theorem not_hasMonotoneDepthResilience_diffusion (q₀ w₀ μQ μW δ : ℝ) (hδ : 0 < δ)
    {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.det ≠ 0) :
    ¬ HasMonotoneDepthResilience (diffusionMarket q₀ w₀ μQ μW δ hδ A) := by
  rw [hasMonotoneDepthResilience_iff]
  intro h_mono
  have h_pos := pos_measure_diffusion_depth_resilience_increase q₀ w₀ μQ μW δ hδ hA
  have h_null :
      diffusionMeasure
        {ω | (discount (diffusionMarket q₀ w₀ μQ μW δ hδ A) 0 1 ω) ^ 2 *
            (diffusionMarket q₀ w₀ μQ μW δ hδ A).depth 1 ω <
          (discount (diffusionMarket q₀ w₀ μQ μW δ hδ A) 0 2 ω) ^ 2 *
            (diffusionMarket q₀ w₀ μQ μW δ hδ A).depth 2 ω} = 0 := by
    refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp h_mono)
    change ¬ ∀ s t, 1 ≤ s → s < t → t ≤ (diffusionMarket q₀ w₀ μQ μW δ hδ A).T →
      (discount (diffusionMarket q₀ w₀ μQ μW δ hδ A) 0 t ω) ^ 2 *
          (diffusionMarket q₀ w₀ μQ μW δ hδ A).depth t ω <
        (discount (diffusionMarket q₀ w₀ μQ μW δ hδ A) 0 s ω) ^ 2 *
          (diffusionMarket q₀ w₀ μQ μW δ hδ A).depth s ω
    intro h_all
    rw [diffusionMarket_T] at h_all
    exact lt_asymm hω (h_all 1 2 le_rfl (by decide) (by decide))
  exact h_pos.ne' h_null

/-- Concrete standard-covariance witness showing `HasMonotoneDepthResilience` fails for the
unit-covariance diffusion `A = 1`, `δ = 1`. -/
theorem not_hasMonotoneDepthResilience_standardDiffusion :
    ¬ HasMonotoneDepthResilience
        (diffusionMarket 0 0 0 0 1 one_pos (1 : Matrix (Fin 2) (Fin 2) ℝ)) :=
  not_hasMonotoneDepthResilience_diffusion 0 0 0 0 1 one_pos (by simp)

end MonotonicityRemark

/-! ### 4. Non-Concavity of Indirect Utility in a One-Step Binary Market -/

section IndirectUtilityExample

/-- Equiprobable binary return measure assigning probability `1/2` to `2` and `-1`. -/
noncomputable def returnMeasure : Measure ℝ :=
  ProbabilityTheory.bernoulliMeasure 2 (-1) ⟨1 / 2, by norm_num⟩

/-- Definitional unfolding of `returnMeasure`. -/
theorem returnMeasure_def :
    returnMeasure = ProbabilityTheory.bernoulliMeasure 2 (-1) ⟨1 / 2, by norm_num⟩ := by rfl

/-- `returnMeasure` is a probability measure. -/
instance instIsProbabilityMeasureReturnMeasure : IsProbabilityMeasure returnMeasure := by
  rw [returnMeasure_def]; infer_instance

private lemma ofReal_half_eq_inv_two : ENNReal.ofReal (1 / 2) = 2⁻¹ := by
  rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]

/-- Under `returnMeasure`, the event `{R = 2}` has probability `1/2`. -/
@[simp] theorem returnMeasure_two : returnMeasure {2} = (1 / 2 : ℝ≥0∞) := by
  rw [returnMeasure_def, bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton 2)
    rfl (by norm_num), ← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal]
  exact ofReal_half_eq_inv_two.trans (one_div _).symm

/-- Under `returnMeasure`, the event `{R = -1}` has probability `1/2`. -/
@[simp] theorem returnMeasure_neg_one : returnMeasure {-1} = (1 / 2 : ℝ≥0∞) := by
  rw [returnMeasure_def, bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton (-1))
    (by norm_num) rfl, ← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal,
    unitInterval.coe_symm_eq]
  have h_half : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h_half]
  exact ofReal_half_eq_inv_two.trans (one_div _).symm

/-- Expectation of any `f : ℝ → ℝ` under `returnMeasure`. -/
theorem integral_returnMeasure (f : ℝ → ℝ) :
    ∫ r, f r ∂returnMeasure = (f 2 + f (-1)) / 2 := by
  rw [returnMeasure_def, integral_bernoulliMeasure]
  norm_num; ring

/-- Indirect utility $\bar{u}(z) = \max\{\ln z, (\ln(z+2) + \ln(z-1))/2\}$ for the one-step
frictionless binary market with permitted strategies $\Phi = \{0, 1\}$. -/
noncomputable def oneStepReturnUtility (z : ℝ) : ℝ :=
  max (Real.log z) ((Real.log (z + 2) + Real.log (z - 1)) / 2)

/-- Definitional unfolding of `oneStepReturnUtility`. -/
theorem oneStepReturnUtility_def (z : ℝ) :
    oneStepReturnUtility z = max (Real.log z) ((Real.log (z + 2) + Real.log (z - 1)) / 2) := by
  rfl

/-- `oneStepReturnUtility z` equals the supremum of expected log-utility over $\Phi = \{0, 1\}$
under `returnMeasure`. -/
theorem oneStepReturnUtility_eq_sSup (z : ℝ) :
    oneStepReturnUtility z =
      sSup ((fun φ : ℝ ↦ ∫ r, Real.log (z + φ * r) ∂returnMeasure) '' {0, 1}) := by
  have h0 : ∫ r, Real.log (z + (0 : ℝ) * r) ∂returnMeasure = Real.log z := by
    rw [integral_returnMeasure]; ring_nf
  have h1 :
      ∫ r, Real.log (z + (1 : ℝ) * r) ∂returnMeasure =
        (Real.log (z + 2) + Real.log (z - 1)) / 2 := by
    rw [integral_returnMeasure]; ring_nf
  rw [Set.image_pair, h0, h1, csSup_pair, oneStepReturnUtility_def]

private lemma map_preimage_eq_half_of_binary {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {R : Ω → ℝ} {a b : ℝ} (hnull : P (R ⁻¹' ({a, b} : Set ℝ))ᶜ = 0)
    (ha_eq : P (R ⁻¹' {a}) = 1 / 2) {s : Set ℝ} (ha : a ∈ s) (hb : b ∉ s) :
    P (R ⁻¹' s) = 1 / 2 := by
  have h_sub : R ⁻¹' s ⊆ R ⁻¹' {a} ∪ (R ⁻¹' ({a, b} : Set ℝ))ᶜ := by
    intro ω hω
    by_cases hωa : R ω = a
    · exact Or.inl hωa
    · refine Or.inr fun h_mem ↦ ?_
      simp only [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff] at h_mem
      rcases h_mem with h2' | hm1'
      · exact hωa h2'
      · exact hb (hm1' ▸ hω)
  have h_le : P (R ⁻¹' s) ≤ 1 / 2 := calc
    P (R ⁻¹' s) ≤ P (R ⁻¹' {a} ∪ (R ⁻¹' ({a, b} : Set ℝ))ᶜ) := measure_mono h_sub
    _ ≤ P (R ⁻¹' {a}) + P (R ⁻¹' ({a, b} : Set ℝ))ᶜ := measure_union_le _ _
    _ = 1 / 2 := by rw [ha_eq, hnull, add_zero]
  have h_ge : 1 / 2 ≤ P (R ⁻¹' s) := by
    rw [← ha_eq]
    refine measure_mono fun ω hω ↦ ?_
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω ⊢
    rw [hω]; exact ha
  exact le_antisymm h_le h_ge

/-- General probability-space characterization: for any random variable `R` on `(Ω, P)` with
`P (R ⁻¹' {2}) = 1/2` and `P (R ⁻¹' {-1}) = 1/2`, the indirect log-utility over $\Phi = \{0, 1\}$
equals `oneStepReturnUtility z`. -/
theorem oneStepReturnUtility_eq_sSup_of_law {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {R : Ω → ℝ} (hR : Measurable R)
    (h2 : P (R ⁻¹' {2}) = 1 / 2) (hm1 : P (R ⁻¹' {-1}) = 1 / 2) (z : ℝ) :
    oneStepReturnUtility z =
      sSup ((fun φ : ℝ ↦ ∫ ω, Real.log (z + φ * R ω) ∂P) '' {0, 1}) := by
  have h_disj : Disjoint (R ⁻¹' {2}) (R ⁻¹' {-1}) :=
    Set.disjoint_iff.mpr fun _ ⟨hω2, hωm1⟩ ↦ by
      have h_eq : (2 : ℝ) = -1 := hω2.symm.trans hωm1; norm_num at h_eq
  have h_null_compl : P (R ⁻¹' ({2, -1} : Set ℝ))ᶜ = 0 := by
    have h_eq_union : R ⁻¹' ({2, -1} : Set ℝ) = R ⁻¹' {2} ∪ R ⁻¹' {-1} := by ext ω; simp
    have h_meas : MeasurableSet (R ⁻¹' ({2, -1} : Set ℝ)) :=
      hR ((measurableSet_singleton (-1)).insert 2)
    rw [measure_compl h_meas (measure_ne_top P _), h_eq_union,
      measure_union h_disj (hR (measurableSet_singleton (-1))), h2, hm1, measure_univ,
      one_div, ENNReal.inv_two_add_inv_two, tsub_self]
  have h_law : P.map R = returnMeasure := by
    rw [returnMeasure_def]
    refine eq_bernoulliMeasure ?_ ?_ ?_ ?_
    · intro s hs hx2 hxm1
      have h_sub : R ⁻¹' {2} ∪ R ⁻¹' {-1} ⊆ R ⁻¹' s := by
        intro ω hω
        rcases hω with hω2 | hωm1
        · simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω2 ⊢
          rw [hω2]; exact hx2
        · simp only [Set.mem_preimage, Set.mem_singleton_iff] at hωm1 ⊢
          rw [hωm1]; exact hxm1
      have h_union : P (R ⁻¹' {2} ∪ R ⁻¹' {-1}) = 1 := by
        rw [measure_union h_disj (hR (measurableSet_singleton (-1))), h2, hm1, one_div,
          ENNReal.inv_two_add_inv_two]
      rw [Measure.map_apply hR hs]
      exact le_antisymm prob_le_one (h_union ▸ measure_mono h_sub)
    · intro s hs hx2 hxm1
      rw [Measure.map_apply hR hs,
        map_preimage_eq_half_of_binary h_null_compl h2 hx2 hxm1,
        ← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal, one_div]
      exact ofReal_half_eq_inv_two.symm
    · intro s hs hx2 hxm1
      have h_null' : P (R ⁻¹' ({-1, 2} : Set ℝ))ᶜ = 0 := by rwa [Set.pair_comm (-1 : ℝ) 2]
      have h_half : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      rw [Measure.map_apply hR hs,
        map_preimage_eq_half_of_binary h_null' hm1 hxm1 hx2,
        ← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq, h_half,
        one_div]
      exact ofReal_half_eq_inv_two.symm
    · intro s hs hx2 hxm1
      rw [Measure.map_apply hR hs]
      have h_sub_compl : R ⁻¹' s ⊆ (R ⁻¹' ({2, -1} : Set ℝ))ᶜ := by
        intro ω hω h_mem
        simp only [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff] at h_mem
        rcases h_mem with h2' | hm1'
        · exact hx2 (h2' ▸ hω)
        · exact hxm1 (hm1' ▸ hω)
      exact measure_mono_null h_sub_compl h_null_compl
  have h_int (φ : ℝ) :
      ∫ ω, Real.log (z + φ * R ω) ∂P = ∫ r, Real.log (z + φ * r) ∂returnMeasure := by
    rw [← h_law, integral_map hR.aemeasurable]
    exact (Real.measurable_log.comp (measurable_const.add
      (measurable_const.mul measurable_id))).aestronglyMeasurable
  simp_rw [h_int]
  exact oneStepReturnUtility_eq_sSup z

/-- On `(1, 2]`, `oneStepReturnUtility z = Real.log z`. -/
theorem oneStepReturnUtility_eq_left {z : ℝ} (hz1 : 1 < z) (hz2 : z ≤ 2) :
    oneStepReturnUtility z = Real.log z := by
  rw [oneStepReturnUtility_def, max_eq_left_iff]
  have h_log_le : Real.log ((z + 2) * (z - 1)) ≤ Real.log (z ^ 2) :=
    Real.log_le_log (mul_pos (by linarith) (by linarith)) (by nlinarith)
  rw [Real.log_mul (by linarith) (by linarith), Real.log_pow] at h_log_le
  norm_num at h_log_le; linarith

/-- On `[2, ∞)`, `oneStepReturnUtility z = (Real.log (z + 2) + Real.log (z - 1)) / 2`. -/
theorem oneStepReturnUtility_eq_right {z : ℝ} (hz2 : 2 ≤ z) :
    oneStepReturnUtility z = (Real.log (z + 2) + Real.log (z - 1)) / 2 := by
  rw [oneStepReturnUtility_def, max_eq_right_iff]
  have h_log_le : Real.log (z ^ 2) ≤ Real.log ((z + 2) * (z - 1)) :=
    Real.log_le_log (sq_pos_of_pos (by linarith)) (by nlinarith)
  rw [Real.log_mul (by linarith) (by linarith), Real.log_pow] at h_log_le
  norm_num at h_log_le; linarith

/-- Left-hand derivative of `oneStepReturnUtility` at `z = 2` equals `1/2`. -/
theorem hasDerivWithinAt_oneStepReturnUtility_left :
    HasDerivWithinAt oneStepReturnUtility (1 / 2) (Set.Iic 2) 2 := by
  have h_log : HasDerivWithinAt Real.log (1 / 2) (Set.Iic 2) 2 := by
    have h := (Real.hasDerivAt_log (by norm_num : (2 : ℝ) ≠ 0)).hasDerivWithinAt (s := Set.Iic 2)
    norm_num at h; exact h
  refine h_log.congr_of_eventuallyEq ?_ (oneStepReturnUtility_eq_left (by norm_num) le_rfl)
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (1 : ℝ) < 2)),
    self_mem_nhdsWithin] with y hy1 hy2
  exact oneStepReturnUtility_eq_left hy1 hy2

/-- Right-hand derivative of `oneStepReturnUtility` at `z = 2` equals `5/8`. -/
theorem hasDerivWithinAt_oneStepReturnUtility_right :
    HasDerivWithinAt oneStepReturnUtility (5 / 8) (Set.Ici 2) 2 := by
  have h1 : HasDerivWithinAt (fun y : ℝ ↦ Real.log (y + 2)) (1 / 4) (Set.Ici 2) 2 := by
    have h :=
      ((hasDerivWithinAt_id 2 (Set.Ici 2)).add_const 2).log (by norm_num : (2 : ℝ) + 2 ≠ 0)
    norm_num at h; exact h
  have h2 : HasDerivWithinAt (fun y : ℝ ↦ Real.log (y - 1)) 1 (Set.Ici 2) 2 := by
    have h :=
      ((hasDerivWithinAt_id 2 (Set.Ici 2)).sub_const 1).log (by norm_num : (2 : ℝ) - 1 ≠ 0)
    norm_num at h; exact h
  have h_comb :
      HasDerivWithinAt (fun y : ℝ ↦ (Real.log (y + 2) + Real.log (y - 1)) / 2) (5 / 8)
        (Set.Ici 2) 2 := by
    have h := (h1.add h2).div_const 2
    norm_num at h; exact h
  refine h_comb.congr_of_eventuallyEq ?_ (oneStepReturnUtility_eq_right le_rfl)
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact oneStepReturnUtility_eq_right hy

/-- `oneStepReturnUtility` is not differentiable at `z = 2`. -/
theorem not_differentiableAt_oneStepReturnUtility_two :
    ¬ DifferentiableAt ℝ oneStepReturnUtility 2 := by
  intro hdiff
  have h_left : deriv oneStepReturnUtility 2 = 1 / 2 :=
    (uniqueDiffOn_Iic 2 2 Set.self_mem_Iic).eq_deriv _ hdiff.hasDerivAt.hasDerivWithinAt
      hasDerivWithinAt_oneStepReturnUtility_left
  have h_right : deriv oneStepReturnUtility 2 = 5 / 8 :=
    (uniqueDiffOn_Ici 2 2 Set.self_mem_Ici).eq_deriv _ hdiff.hasDerivAt.hasDerivWithinAt
      hasDerivWithinAt_oneStepReturnUtility_right
  linarith

/-- `oneStepReturnUtility` fails concavity on `(1, ∞)`. -/
theorem not_concaveOn_oneStepReturnUtility :
    ¬ ConcaveOn ℝ (Set.Ioi 1) oneStepReturnUtility := by
  intro hconc
  have hL_tend : Tendsto (slope oneStepReturnUtility 2) (𝓝[<] 2) (𝓝 (1 / 2)) :=
    (hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Iio).mp
      hasDerivWithinAt_oneStepReturnUtility_left.Iio_of_Iic
  have hR_tend : Tendsto (slope oneStepReturnUtility 2) (𝓝[>] 2) (𝓝 (5 / 8)) :=
    (hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Ioi).mp
      hasDerivWithinAt_oneStepReturnUtility_right.Ioi_of_Ici
  have ha_mem_ev : ∀ᶠ a in 𝓝[<] (2 : ℝ), a ∈ Set.Ioo (1 : ℝ) 2 :=
    Ioo_mem_nhdsLT (by norm_num : (1 : ℝ) < 2)
  have ha_slope_ev : ∀ᶠ a in 𝓝[<] (2 : ℝ), slope oneStepReturnUtility 2 a < 9 / 16 :=
    hL_tend (IsOpen.mem_nhds isOpen_Iio (by norm_num : (1 / 2 : ℝ) < 9 / 16))
  have hb_mem_ev : ∀ᶠ b in 𝓝[>] (2 : ℝ), b ∈ Set.Ioi (2 : ℝ) := self_mem_nhdsWithin
  have hb_slope_ev : ∀ᶠ b in 𝓝[>] (2 : ℝ), 9 / 16 < slope oneStepReturnUtility 2 b :=
    hR_tend (IsOpen.mem_nhds isOpen_Ioi (by norm_num : (9 / 16 : ℝ) < 5 / 8))
  obtain ⟨a, ha_mem, ha_slope⟩ := (ha_mem_ev.and ha_slope_ev).exists
  obtain ⟨b, hb_mem, hb_slope⟩ := (hb_mem_ev.and hb_slope_ev).exists
  have h_anti := hconc.slope_anti (by norm_num : (2 : ℝ) ∈ Set.Ioi 1)
    ⟨ha_mem.1, ha_mem.2.ne⟩
    ⟨(by norm_num : (1 : ℝ) < 2).trans hb_mem, hb_mem.ne'⟩
    (ha_mem.2.le.trans hb_mem.le)
  linarith

end IndirectUtilityExample

end Papers.arxiv_2511_12093
