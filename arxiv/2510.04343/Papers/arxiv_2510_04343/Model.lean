module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. G. van Eck, Pieter Kleer, Johan S.
   H. van Leeuwaarden, "Robust Optimality of Bundling Goods Beyond Finite Variance",
   arXiv:2510.04343 (v2), https://arxiv.org/abs/2510.04343v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.MeanMadAmbiguity
public import PaperLib.Probability.Concentration.MeanMadSum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Mechanism Design and Distributionally Robust Mean–MAD Framework

This module formalizes the mechanism design model, mean–MAD product ambiguity sets, expected
revenue and full-information benchmark definitions, and structural individual-rationality upper
bounds from Section 2 and Section 3 of van Eck, Kleer, and van Leeuwaarden (`arXiv:2510.04343v2`).

## Main declarations

- `Papers.arxiv_2510_04343.DirectMechanism`,
  `Papers.arxiv_2510_04343.DirectMechanism.eta`,
  `Papers.arxiv_2510_04343.buyerUtility`,
  `Papers.arxiv_2510_04343.buyerUtility_def`: direct revelation mechanisms `(alloc, pay)` on `m`
  goods with Borel measurability and nonnegativity/unit-interval constraints on nonnegative
  valuations, together with buyer quasilinear utility.
- `Papers.arxiv_2510_04343.IsIncentiveCompatible`,
  `Papers.arxiv_2510_04343.IsIndividuallyRational`,
  `Papers.arxiv_2510_04343.IsTruthful`,
  `Papers.arxiv_2510_04343.IsDeterministic`,
  `Papers.arxiv_2510_04343.truthfulSet`,
  `Papers.arxiv_2510_04343.deterministicTruthfulSet`: truthfulness (dominant-strategy incentive
  compatibility and individual rationality) and determinism predicates and mechanism classes.
- `Papers.arxiv_2510_04343.bundlingMechanism`,
  `Papers.arxiv_2510_04343.bundlingMechanism_isTruthful`,
  `Papers.arxiv_2510_04343.bundlingMechanism_isDeterministic`,
  `Papers.arxiv_2510_04343.separatePostedMechanism`,
  `Papers.arxiv_2510_04343.separatePostedMechanism_isTruthful`,
  `Papers.arxiv_2510_04343.separatePostedMechanism_isDeterministic`: deterministic grand-bundling
  and itemwise separate posted-price mechanisms, instantiated and proved truthful and
  deterministic for every posted price.
- `Papers.arxiv_2510_04343.meanMadProdSet`,
  `Papers.arxiv_2510_04343.mem_meanMadProdSet_iff`,
  `Papers.arxiv_2510_04343.isProbabilityMeasure_of_mem_meanMadProdSet`,
  `Papers.arxiv_2510_04343.nonempty_meanMadProdSet_iff`,
  `Papers.arxiv_2510_04343.iidTwoPointProd`,
  `Papers.arxiv_2510_04343.iidTwoPointProd_mem_meanMadProdSet`: product mean–MAD ambiguity sets
  of independent marginal Borel probability laws and i.i.d. two-point extremal product laws.
- `Papers.arxiv_2510_04343.expectedRevenue`,
  `Papers.arxiv_2510_04343.bundlingRevenue`,
  `Papers.arxiv_2510_04343.bundlingRevenue_eq_expectedRevenue`,
  `Papers.arxiv_2510_04343.bundlingRevenue_nonneg`,
  `Papers.arxiv_2510_04343.bundlingRevenue_le_self`,
  `Papers.arxiv_2510_04343.optRevenue`: expected mechanism revenue, deterministic bundling
  revenue, and full-information optimal truthful revenue `OPT`.
- `Papers.arxiv_2510_04343.ae_nonneg_pi_of_mem_meanMadProdSet`,
  `Papers.arxiv_2510_04343.integrable_eval_pi`,
  `Papers.arxiv_2510_04343.integral_eval_pi`,
  `Papers.arxiv_2510_04343.expectedRevenue_nonneg_of_mem_meanMadProd`,
  `Papers.arxiv_2510_04343.expectedRevenue_le_mul_mean`,
  `Papers.arxiv_2510_04343.bddAbove_truthfulRevenue`,
  `Papers.arxiv_2510_04343.optRevenue_le_mul_mean`,
  `Papers.arxiv_2510_04343.le_optRevenue_of_isTruthful`: product nonnegativity, coordinate
  integration helpers, nonnegativity of expected revenue, and individual-rationality upper bound
  `m * μ`.

## Source correspondence

- `Main.tex` (`arXiv:2510.04343v2`):
  - Section 2.1: `DirectMechanism`, `buyerUtility`, `IsIncentiveCompatible`,
    `IsIndividuallyRational`, `IsTruthful`, `IsDeterministic`, `truthfulSet`,
    `deterministicTruthfulSet`, `bundlingMechanism`.
  - Section 2.2: `expectedRevenue` (`\eqref{eq:revenue}`),
    `bundlingRevenue` (`\eqref{eq:rev_bundling}`), `meanMadProdSet` (`\eqref{eq:ambi_intro}`),
    `iidTwoPointProd` (`\eqref{eq:two_point_mean_mad}`).
  - Section 3.2: `optRevenue`, `expectedRevenue_le_mul_mean`,
    `optRevenue_le_mul_mean`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators MeasureTheory ProbabilityTheory ENNReal

namespace Papers.arxiv_2510_04343

/-! ### Direct Mechanisms, Truthfulness, and Canonical Posted-Price Mechanisms -/

section MechanismDesign

/-- A direct revelation mechanism for selling `m` goods to a single buyer, consisting of a
measurable allocation rule `alloc : (Fin m → ℝ) → Fin m → ℝ` taking values in `[0, 1]` on
nonnegative valuation vectors and a measurable payment rule `pay : (Fin m → ℝ) → ℝ` that is
nonnegative on nonnegative valuation vectors. -/
@[ext]
structure DirectMechanism (m : ℕ) where
  /-- Allocation probability `z_i(v) ∈ [0, 1]` for good `i` under valuation report `v`. -/
  alloc : (Fin m → ℝ) → Fin m → ℝ
  /-- Total payment `π(v) ≥ 0` charged to the buyer under valuation report `v`. -/
  pay : (Fin m → ℝ) → ℝ
  /-- On nonnegative valuation vectors, each coordinate allocation lies in `[0, 1]`. -/
  alloc_mem : ∀ v i, (∀ j, 0 ≤ v j) → alloc v i ∈ Set.Icc (0 : ℝ) 1
  /-- On nonnegative valuation vectors, the payment is nonnegative. -/
  pay_nonneg : ∀ v, (∀ j, 0 ≤ v j) → 0 ≤ pay v
  /-- Each coordinate allocation function `v ↦ alloc v i` is Borel measurable. -/
  measurable_alloc : ∀ i, Measurable (fun v ↦ alloc v i)
  /-- The payment function `pay` is Borel measurable. -/
  measurable_pay : Measurable pay

/-- Eta reduction lemma for `DirectMechanism`. -/
@[simp]
theorem DirectMechanism.eta {m : ℕ} (A : DirectMechanism m) :
    DirectMechanism.mk A.alloc A.pay A.alloc_mem A.pay_nonneg A.measurable_alloc
      A.measurable_pay = A :=
  rfl

/-- Nonnegativity of allocation probabilities on nonnegative valuation vectors. -/
lemma DirectMechanism.alloc_nonneg {m : ℕ} (A : DirectMechanism m) {v : Fin m → ℝ}
    (hv : ∀ j, 0 ≤ v j) (i : Fin m) : 0 ≤ A.alloc v i :=
  (A.alloc_mem v i hv).1

/-- Unit upper bound on allocation probabilities on nonnegative valuation vectors. -/
lemma DirectMechanism.alloc_le_one {m : ℕ} (A : DirectMechanism m) {v : Fin m → ℝ}
    (hv : ∀ j, 0 ≤ v j) (i : Fin m) : A.alloc v i ≤ 1 :=
  (A.alloc_mem v i hv).2

/-- Quasilinear utility `(∑ i, A.alloc w i * v i) - A.pay w` of a buyer with true valuation
vector `v` who reports valuation vector `w` to mechanism `A`. -/
def buyerUtility {m : ℕ} (A : DirectMechanism m) (v w : Fin m → ℝ) : ℝ :=
  (∑ i, A.alloc w i * v i) - A.pay w

/-- Unfolding formula for `buyerUtility`. -/
lemma buyerUtility_def {m : ℕ} (A : DirectMechanism m) (v w : Fin m → ℝ) :
    buyerUtility A v w = (∑ i, A.alloc w i * v i) - A.pay w :=
  rfl

/-- Dominant-strategy incentive compatibility: for all nonnegative true valuation vectors `v` and
reported valuation vectors `w`, reporting `v` yields utility at least as large as reporting `w`.
-/
def IsIncentiveCompatible {m : ℕ} (A : DirectMechanism m) : Prop :=
  ∀ v w : Fin m → ℝ, (∀ j, 0 ≤ v j) → (∀ j, 0 ≤ w j) →
    buyerUtility A v w ≤ buyerUtility A v v

/-- Unfolding characterization of `IsIncentiveCompatible`. -/
lemma isIncentiveCompatible_iff {m : ℕ} (A : DirectMechanism m) :
    IsIncentiveCompatible A ↔
      ∀ v w : Fin m → ℝ, (∀ j, 0 ≤ v j) → (∀ j, 0 ≤ w j) →
        (∑ i, A.alloc w i * v i) - A.pay w ≤ (∑ i, A.alloc v i * v i) - A.pay v :=
  Iff.rfl

/-- Individual rationality: for every nonnegative valuation vector `v`, truthful reporting yields
nonnegative buyer utility. -/
def IsIndividuallyRational {m : ℕ} (A : DirectMechanism m) : Prop :=
  ∀ v : Fin m → ℝ, (∀ j, 0 ≤ v j) → 0 ≤ buyerUtility A v v

/-- Unfolding characterization of `IsIndividuallyRational`. -/
lemma isIndividuallyRational_iff {m : ℕ} (A : DirectMechanism m) :
    IsIndividuallyRational A ↔
      ∀ v : Fin m → ℝ, (∀ j, 0 ≤ v j) → 0 ≤ (∑ i, A.alloc v i * v i) - A.pay v :=
  Iff.rfl

/-- A direct mechanism is truthful when it is both incentive compatible and individually
rational. -/
def IsTruthful {m : ℕ} (A : DirectMechanism m) : Prop :=
  IsIncentiveCompatible A ∧ IsIndividuallyRational A

/-- Unfolding characterization of `IsTruthful`. -/
lemma isTruthful_iff {m : ℕ} (A : DirectMechanism m) :
    IsTruthful A ↔ IsIncentiveCompatible A ∧ IsIndividuallyRational A :=
  Iff.rfl

/-- A direct mechanism is deterministic when every allocation coordinate on nonnegative valuations
takes values in `{0, 1}`. -/
def IsDeterministic {m : ℕ} (A : DirectMechanism m) : Prop :=
  ∀ v i, (∀ j, 0 ≤ v j) → A.alloc v i = 0 ∨ A.alloc v i = 1

/-- Unfolding characterization of `IsDeterministic`. -/
lemma isDeterministic_iff {m : ℕ} (A : DirectMechanism m) :
    IsDeterministic A ↔ ∀ v i, (∀ j, 0 ≤ v j) → A.alloc v i = 0 ∨ A.alloc v i = 1 :=
  Iff.rfl

/-- Set `𝒜_m` of all truthful direct mechanisms for `m` goods. -/
def truthfulSet (m : ℕ) : Set (DirectMechanism m) :=
  {A | IsTruthful A}

/-- Unfolding formula for `truthfulSet`. -/
lemma truthfulSet_def (m : ℕ) : truthfulSet m = {A | IsTruthful A} :=
  rfl

/-- Membership characterization for `truthfulSet`. -/
@[simp, grind =]
theorem mem_truthfulSet_iff {m : ℕ} {A : DirectMechanism m} :
    A ∈ truthfulSet m ↔ IsTruthful A :=
  Iff.rfl

/-- Set `𝒟_m` of all deterministic truthful direct mechanisms for `m` goods. -/
def deterministicTruthfulSet (m : ℕ) : Set (DirectMechanism m) :=
  {A | IsTruthful A ∧ IsDeterministic A}

/-- Unfolding formula for `deterministicTruthfulSet`. -/
lemma deterministicTruthfulSet_def (m : ℕ) :
    deterministicTruthfulSet m = {A | IsTruthful A ∧ IsDeterministic A} :=
  rfl

/-- Membership characterization for `deterministicTruthfulSet`. -/
@[simp, grind =]
theorem mem_deterministicTruthfulSet_iff {m : ℕ} {A : DirectMechanism m} :
    A ∈ deterministicTruthfulSet m ↔ IsTruthful A ∧ IsDeterministic A :=
  Iff.rfl

/-- Deterministic grand-bundling mechanism at bundle price `p`: allocates all `m` goods and
charges `max p 0` if `p ≤ ∑ j, v j`, and allocates nothing with zero payment otherwise. -/
noncomputable def bundlingMechanism (m : ℕ) (p : ℝ) : DirectMechanism m where
  alloc v _ := by
    classical
    exact if p ≤ ∑ j, v j then 1 else 0
  pay v := by
    classical
    exact if p ≤ ∑ j, v j then max p 0 else 0
  alloc_mem v _ _ := by
    classical
    split_ifs
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨le_rfl, zero_le_one⟩
  pay_nonneg v _ := by
    classical
    split_ifs
    · exact le_max_right p 0
    · exact le_rfl
  measurable_alloc _ := by
    classical
    have hs : MeasurableSet {v : Fin m → ℝ | p ≤ ∑ j, v j} :=
      measurableSet_le measurable_const
        (Finset.measurable_sum Finset.univ fun j _ ↦ measurable_pi_apply j)
    exact Measurable.ite hs measurable_const measurable_const
  measurable_pay := by
    classical
    have hs : MeasurableSet {v : Fin m → ℝ | p ≤ ∑ j, v j} :=
      measurableSet_le measurable_const
        (Finset.measurable_sum Finset.univ fun j _ ↦ measurable_pi_apply j)
    exact Measurable.ite hs measurable_const measurable_const

/-- Allocation rule formula for `bundlingMechanism`. -/
@[simp]
theorem bundlingMechanism_alloc (m : ℕ) (p : ℝ) (v : Fin m → ℝ) (i : Fin m) :
    (bundlingMechanism m p).alloc v i = by
      classical
      exact if p ≤ ∑ j, v j then 1 else 0 :=
  rfl

/-- Payment rule formula for `bundlingMechanism`. -/
@[simp]
theorem bundlingMechanism_pay (m : ℕ) (p : ℝ) (v : Fin m → ℝ) :
    (bundlingMechanism m p).pay v = by
      classical
      exact if p ≤ ∑ j, v j then max p 0 else 0 :=
  rfl

/-- For every price `p : ℝ`, `bundlingMechanism m p` is truthful. -/
theorem bundlingMechanism_isTruthful (m : ℕ) (p : ℝ) :
    IsTruthful (bundlingMechanism m p) := by
  classical
  have hutil : ∀ v w : Fin m → ℝ,
      buyerUtility (bundlingMechanism m p) v w =
        if p ≤ ∑ j, w j then (∑ i, v i) - max p 0 else 0 := by
    intro v w
    rw [buyerUtility_def]
    simp only [bundlingMechanism_alloc, bundlingMechanism_pay]
    split_ifs <;> simp
  refine ⟨fun v w hv _ ↦ ?_, fun v hv ↦ ?_⟩
  · rw [hutil v w, hutil v v]
    rcases le_total p 0 with hp | hp
    · have hsum_v : p ≤ ∑ j, v j := hp.trans (Finset.sum_nonneg fun j _ ↦ hv j)
      rw [max_eq_right hp, sub_zero]
      by_cases hw : p ≤ ∑ j, w j
      · simp [hw, hsum_v]
      · simp [hw, hsum_v, Finset.sum_nonneg fun j _ ↦ hv j]
    · rw [max_eq_left hp]
      split_ifs with hw hv_ge <;> linarith
  · rw [hutil v v]
    rcases le_total p 0 with hp | hp
    · rw [max_eq_right hp, sub_zero]
      split_ifs
      · exact Finset.sum_nonneg fun j _ ↦ hv j
      · exact le_rfl
    · rw [max_eq_left hp]
      split_ifs with hv_ge <;> linarith

/-- For every price `p : ℝ`, `bundlingMechanism m p` is deterministic. -/
theorem bundlingMechanism_isDeterministic (m : ℕ) (p : ℝ) :
    IsDeterministic (bundlingMechanism m p) := by
  classical
  intro v i _
  rw [bundlingMechanism_alloc]
  split_ifs <;> simp

/-- Itemwise separate posted-price mechanism at uniform price `p`: independently allocates each
good `i` and charges `max p 0` for that good whenever `max p 0 ≤ v i`. -/
noncomputable def separatePostedMechanism (m : ℕ) (p : ℝ) : DirectMechanism m where
  alloc v i := by
    classical
    exact if max p 0 ≤ v i then 1 else 0
  pay v := by
    classical
    exact ∑ i, if max p 0 ≤ v i then max p 0 else 0
  alloc_mem v i _ := by
    classical
    split_ifs
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨le_rfl, zero_le_one⟩
  pay_nonneg v _ := by
    classical
    refine Finset.sum_nonneg fun i _ ↦ ?_
    split_ifs
    · exact le_max_right p 0
    · exact le_rfl
  measurable_alloc i := by
    classical
    have hs : MeasurableSet {v : Fin m → ℝ | max p 0 ≤ v i} :=
      measurableSet_le measurable_const (measurable_pi_apply i)
    exact Measurable.ite hs measurable_const measurable_const
  measurable_pay := by
    classical
    refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    have hs : MeasurableSet {v : Fin m → ℝ | max p 0 ≤ v i} :=
      measurableSet_le measurable_const (measurable_pi_apply i)
    exact Measurable.ite hs measurable_const measurable_const

/-- Allocation rule formula for `separatePostedMechanism`. -/
@[simp]
theorem separatePostedMechanism_alloc (m : ℕ) (p : ℝ) (v : Fin m → ℝ) (i : Fin m) :
    (separatePostedMechanism m p).alloc v i = by
      classical
      exact if max p 0 ≤ v i then 1 else 0 :=
  rfl

/-- Payment rule formula for `separatePostedMechanism`. -/
@[simp]
theorem separatePostedMechanism_pay (m : ℕ) (p : ℝ) (v : Fin m → ℝ) :
    (separatePostedMechanism m p).pay v = by
      classical
      exact ∑ i, if max p 0 ≤ v i then max p 0 else 0 :=
  rfl

/-- For every price `p : ℝ`, `separatePostedMechanism m p` is truthful. -/
theorem separatePostedMechanism_isTruthful (m : ℕ) (p : ℝ) :
    IsTruthful (separatePostedMechanism m p) := by
  classical
  set q : ℝ := max p 0
  have hutil : ∀ v w : Fin m → ℝ,
      buyerUtility (separatePostedMechanism m p) v w =
        ∑ i, ((if q ≤ w i then (1 : ℝ) else 0) * v i - if q ≤ w i then q else 0) := by
    intro v w
    rw [buyerUtility_def]
    simp only [separatePostedMechanism_alloc, separatePostedMechanism_pay,
      ← Finset.sum_sub_distrib, q]
  refine ⟨fun v w _ _ ↦ ?_, fun v _ ↦ ?_⟩
  · rw [hutil v w, hutil v v]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    split_ifs <;> linarith
  · rw [hutil v v]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    split_ifs <;> linarith

/-- For every price `p : ℝ`, `separatePostedMechanism m p` is deterministic. -/
theorem separatePostedMechanism_isDeterministic (m : ℕ) (p : ℝ) :
    IsDeterministic (separatePostedMechanism m p) := by
  classical
  intro v i _
  rw [separatePostedMechanism_alloc]
  split_ifs <;> simp

end MechanismDesign

/-! ### Mean–MAD Product Ambiguity Sets and Revenue Bounds -/

section ProductAmbiguityAndRevenue

/-- Product ambiguity set `𝒫(μ, d)^m` of `m`-tuples of independent nonnegative Borel probability
measures on `ℝ` each having mean `μ` and mean absolute deviation `d`. -/
def meanMadProdSet (m : ℕ) (μ d : ℝ) : Set (Fin m → Measure ℝ) :=
  {P | ∀ i, P i ∈ ProbabilityTheory.meanMadAmbiguitySet μ d}

/-- Unfolding formula for `meanMadProdSet`. -/
lemma meanMadProdSet_def (m : ℕ) (μ d : ℝ) :
    meanMadProdSet m μ d = {P | ∀ i, P i ∈ ProbabilityTheory.meanMadAmbiguitySet μ d} :=
  rfl

/-- Membership characterization for `meanMadProdSet`. -/
@[simp, grind =]
theorem mem_meanMadProdSet_iff {m : ℕ} {μ d : ℝ} {P : Fin m → Measure ℝ} :
    P ∈ meanMadProdSet m μ d ↔ ∀ i, P i ∈ ProbabilityTheory.meanMadAmbiguitySet μ d :=
  Iff.rfl

/-- Each marginal measure of `P ∈ meanMadProdSet m μ d` is a Borel probability measure on `ℝ`. -/
theorem isProbabilityMeasure_of_mem_meanMadProdSet {m : ℕ} {μ d : ℝ}
    {P : Fin m → Measure ℝ} (hP : P ∈ meanMadProdSet m μ d) (i : Fin m) :
    IsProbabilityMeasure (P i) :=
  (hP i).1

/-- Feasibility characterization for `meanMadProdSet m μ d` with `1 ≤ m` and `0 < μ`:
`meanMadProdSet m μ d` is nonempty if and only if `0 ≤ d ∧ d < 2 * μ`. -/
theorem nonempty_meanMadProdSet_iff {m : ℕ} (hm : 1 ≤ m) {μ d : ℝ} (hμ : 0 < μ) :
    (meanMadProdSet m μ d).Nonempty ↔ 0 ≤ d ∧ d < 2 * μ := by
  constructor
  · rintro ⟨P, hP⟩
    exact (ProbabilityTheory.nonempty_meanMadAmbiguitySet_iff hμ).mp
      ⟨P ⟨0, hm⟩, hP ⟨0, hm⟩⟩
  · intro hd
    obtain ⟨P₀, hP₀⟩ := (ProbabilityTheory.nonempty_meanMadAmbiguitySet_iff hμ).mpr hd
    exact ⟨fun _ ↦ P₀, fun _ ↦ hP₀⟩

/-- Independent and identically distributed product tuple `ℙ_α^m` of two-point extremal mean–MAD
measures `ProbabilityTheory.twoPointMeanMadMeasure μ d α`. -/
noncomputable def iidTwoPointProd (m : ℕ) (μ d α : ℝ) : Fin m → Measure ℝ :=
  fun _ ↦ ProbabilityTheory.twoPointMeanMadMeasure μ d α

/-- Unfolding formula for `iidTwoPointProd`. -/
lemma iidTwoPointProd_def (m : ℕ) (μ d α : ℝ) :
    iidTwoPointProd m μ d α = fun _ ↦ ProbabilityTheory.twoPointMeanMadMeasure μ d α :=
  rfl

/-- Coordinate evaluation of `iidTwoPointProd`. -/
@[simp]
theorem iidTwoPointProd_apply (m : ℕ) (μ d α : ℝ) (i : Fin m) :
    iidTwoPointProd m μ d α i = ProbabilityTheory.twoPointMeanMadMeasure μ d α :=
  rfl

/-- Each coordinate of `iidTwoPointProd m μ d α` is a Borel probability measure on `ℝ`. -/
instance instIsProbabilityMeasureIidTwoPointProd (m : ℕ) (μ d α : ℝ) (i : Fin m) :
    IsProbabilityMeasure (iidTwoPointProd m μ d α i) :=
  ProbabilityTheory.instIsProbabilityMeasureTwoPointMeanMadMeasure μ d α

/-- For `0 ≤ d`, `d / (2 * μ) ≤ α < 1`, and `0 < μ`, `iidTwoPointProd m μ d α` belongs to
`meanMadProdSet m μ d`. -/
theorem iidTwoPointProd_mem_meanMadProdSet (m : ℕ) {μ d α : ℝ} (hd : 0 ≤ d)
    (hα_low : d / (2 * μ) ≤ α) (hα_high : α < 1) (hμ : 0 < μ) :
    iidTwoPointProd m μ d α ∈ meanMadProdSet m μ d :=
  fun _ ↦ ProbabilityTheory.twoPointMeanMadMeasure_mem_meanMadAmbiguitySet hd hα_low hα_high hμ

/-- Expected revenue `REV(A, ℙ^m) = ∫ v, A.pay v ∂(Measure.pi P)` of a direct mechanism
`A` under product valuation distribution `Measure.pi P`. -/
noncomputable def expectedRevenue {m : ℕ} (A : DirectMechanism m) (P : Fin m → Measure ℝ) : ℝ :=
  ∫ v, A.pay v ∂(Measure.pi P)

/-- Unfolding formula for `expectedRevenue`. -/
lemma expectedRevenue_def {m : ℕ} (A : DirectMechanism m) (P : Fin m → Measure ℝ) :
    expectedRevenue A P = ∫ v, A.pay v ∂(Measure.pi P) :=
  rfl

/-- Deterministic grand-bundling revenue `BUND(p, ℙ^m) = p * (Measure.pi P).real
{v | p ≤ ∑ i, v i}` at bundle price `p`. -/
noncomputable def bundlingRevenue (m : ℕ) (p : ℝ) (P : Fin m → Measure ℝ) : ℝ :=
  p * (Measure.pi P).real {v | p ≤ ∑ i, v i}

/-- Unfolding formula for `bundlingRevenue`. -/
lemma bundlingRevenue_def (m : ℕ) (p : ℝ) (P : Fin m → Measure ℝ) :
    bundlingRevenue m p P = p * (Measure.pi P).real {v | p ≤ ∑ i, v i} :=
  rfl

/-- For `0 ≤ p`, `bundlingRevenue m p P` equals `expectedRevenue (bundlingMechanism m p) P`. -/
theorem bundlingRevenue_eq_expectedRevenue (m : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (P : Fin m → Measure ℝ) :
    bundlingRevenue m p P = expectedRevenue (bundlingMechanism m p) P := by
  classical
  rw [bundlingRevenue_def, expectedRevenue_def]
  have hs : MeasurableSet {v : Fin m → ℝ | p ≤ ∑ i, v i} :=
    measurableSet_le measurable_const
      (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i)
  have hfun : (fun v : Fin m → ℝ ↦ (bundlingMechanism m p).pay v) =
      Set.indicator {v : Fin m → ℝ | p ≤ ∑ i, v i} (fun _ ↦ p) := by
    ext v
    rw [bundlingMechanism_pay, max_eq_left hp]
    by_cases hv : p ≤ ∑ i, v i
    · simp [hv]
    · simp [hv]
  rw [hfun, integral_indicator hs, setIntegral_const, smul_eq_mul, mul_comm]

/-- For `0 ≤ p`, `bundlingRevenue m p P` is nonnegative. -/
theorem bundlingRevenue_nonneg (m : ℕ) {p : ℝ} (hp : 0 ≤ p) (P : Fin m → Measure ℝ) :
    0 ≤ bundlingRevenue m p P :=
  mul_nonneg hp measureReal_nonneg

/-- For `0 ≤ p` and product probability measures `P`, `bundlingRevenue m p P ≤ p`. -/
theorem bundlingRevenue_le_self (m : ℕ) {p : ℝ} (hp : 0 ≤ p) (P : Fin m → Measure ℝ)
    [∀ i, IsProbabilityMeasure (P i)] :
    bundlingRevenue m p P ≤ p := by
  rw [bundlingRevenue_def]
  have hprob : (Measure.pi P).real {v : Fin m → ℝ | p ≤ ∑ i, v i} ≤ 1 :=
    (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  calc
    p * (Measure.pi P).real {v : Fin m → ℝ | p ≤ ∑ i, v i} ≤ p * 1 :=
      mul_le_mul_of_nonneg_left hprob hp
    _ = p := mul_one p

/-- Full-information optimal truthful expected revenue `OPT(m, ℙ^m) = sSup {r | ∃ A,
IsTruthful A ∧ r = expectedRevenue A P}`. -/
noncomputable def optRevenue (m : ℕ) (P : Fin m → Measure ℝ) : ℝ :=
  sSup {r : ℝ | ∃ A : DirectMechanism m, IsTruthful A ∧ r = expectedRevenue A P}

/-- Unfolding formula for `optRevenue`. -/
lemma optRevenue_def (m : ℕ) (P : Fin m → Measure ℝ) :
    optRevenue m P =
      sSup {r : ℝ | ∃ A : DirectMechanism m, IsTruthful A ∧ r = expectedRevenue A P} :=
  rfl

/-- Under a product law `P ∈ meanMadProdSet m μ d`, coordinates are a.e. nonnegative. -/
theorem ae_nonneg_pi_of_mem_meanMadProdSet {m : ℕ} {μ d : ℝ} {P : Fin m → Measure ℝ}
    (hP : P ∈ meanMadProdSet m μ d) :
    ∀ᵐ v ∂(Measure.pi P), ∀ j, 0 ≤ v j := by
  have hprob : ∀ i, IsProbabilityMeasure (P i) := isProbabilityMeasure_of_mem_meanMadProdSet hP
  rw [ae_all_iff]
  intro j
  have hmap : Measure.map (fun v : Fin m → ℝ ↦ v j) (Measure.pi P) = P j :=
    (measurePreserving_eval P j).map_eq
  have hae : ∀ᵐ x ∂(Measure.map (fun v : Fin m → ℝ ↦ v j) (Measure.pi P)),
      x ∈ Set.Ici (0 : ℝ) := by
    rw [hmap]
    exact (hP j).2.2.1
  exact (ae_map_iff (measurable_pi_apply j).aemeasurable measurableSet_Ici).mp hae

/-- Coordinate projection `v ↦ v i` preserves integrability under `Measure.pi P`. -/
theorem integrable_eval_pi {m : ℕ} {P : Fin m → Measure ℝ}
    [∀ i, IsProbabilityMeasure (P i)] (i : Fin m) {f : ℝ → ℝ} (hf : Integrable f (P i)) :
    Integrable (fun v : Fin m → ℝ ↦ f (v i)) (Measure.pi P) := by
  have hmap : Measure.map (fun v : Fin m → ℝ ↦ v i) (Measure.pi P) = P i :=
    (measurePreserving_eval P i).map_eq
  rw [← hmap] at hf
  exact (integrable_map_measure hf.aestronglyMeasurable
    (measurable_pi_apply i).aemeasurable).mp hf

/-- Expectation of a single-coordinate function `v ↦ f (v i)` under `Measure.pi P`. -/
theorem integral_eval_pi {m : ℕ} {P : Fin m → Measure ℝ}
    [∀ i, IsProbabilityMeasure (P i)] (i : Fin m) {f : ℝ → ℝ} (hf : Integrable f (P i)) :
    ∫ v : Fin m → ℝ, f (v i) ∂(Measure.pi P) = ∫ x, f x ∂(P i) := by
  have hmap : Measure.map (fun v : Fin m → ℝ ↦ v i) (Measure.pi P) = P i :=
    (measurePreserving_eval P i).map_eq
  have hf' : AEStronglyMeasurable f (Measure.map (fun v : Fin m → ℝ ↦ v i) (Measure.pi P)) :=
    hmap ▸ hf.aestronglyMeasurable
  rw [← integral_map (measurable_pi_apply i).aemeasurable hf', hmap]

/-- For any direct mechanism `A` and product law `P ∈ meanMadProdSet m μ d`, expected revenue is
nonnegative. -/
theorem expectedRevenue_nonneg_of_mem_meanMadProd {m : ℕ} {μ d : ℝ}
    {A : DirectMechanism m} {P : Fin m → Measure ℝ} (hP : P ∈ meanMadProdSet m μ d) :
    0 ≤ expectedRevenue A P := by
  rw [expectedRevenue_def]
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_nonneg_pi_of_mem_meanMadProdSet hP] with v hv
  exact A.pay_nonneg v hv

/-- Individual-rationality upper bound: for any truthful mechanism `A` and product law
`P ∈ meanMadProdSet m μ d`, `expectedRevenue A P ≤ (m : ℝ) * μ`. -/
theorem expectedRevenue_le_mul_mean {m : ℕ} {μ d : ℝ} {A : DirectMechanism m}
    (hA : IsTruthful A) {P : Fin m → Measure ℝ} (hP : P ∈ meanMadProdSet m μ d) :
    expectedRevenue A P ≤ (m : ℝ) * μ := by
  have hprob : ∀ i, IsProbabilityMeasure (P i) := isProbabilityMeasure_of_mem_meanMadProdSet hP
  have hae_nn : ∀ᵐ v ∂(Measure.pi P), ∀ j, 0 ≤ v j := ae_nonneg_pi_of_mem_meanMadProdSet hP
  have hint_coord : ∀ i : Fin m, Integrable (fun v : Fin m → ℝ ↦ v i) (Measure.pi P) :=
    fun i ↦ integrable_eval_pi i (hP i).2.1
  have hint_sum : Integrable (fun v : Fin m → ℝ ↦ ∑ i, v i) (Measure.pi P) :=
    integrable_finsetSum Finset.univ fun i _ ↦ hint_coord i
  have hae_bound : ∀ᵐ v ∂(Measure.pi P), ‖A.pay v‖ ≤ ∑ i, v i := by
    filter_upwards [hae_nn] with v hv
    have hpay_nn : 0 ≤ A.pay v := A.pay_nonneg v hv
    have hir : A.pay v ≤ ∑ i, A.alloc v i * v i :=
      sub_nonneg.mp ((isIndividuallyRational_iff A).mp hA.2 v hv)
    have hsum_le : ∑ i, A.alloc v i * v i ≤ ∑ i, v i := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      calc
        A.alloc v i * v i ≤ 1 * v i :=
          mul_le_mul_of_nonneg_right (A.alloc_le_one hv i) (hv i)
        _ = v i := one_mul (v i)
    rw [Real.norm_of_nonneg hpay_nn]
    exact hir.trans hsum_le
  have hint_pay : Integrable A.pay (Measure.pi P) :=
    hint_sum.mono' A.measurable_pay.aestronglyMeasurable hae_bound
  have hae_le : A.pay ≤ᵐ[Measure.pi P] fun v : Fin m → ℝ ↦ ∑ i, v i := by
    filter_upwards [hae_bound] with v hv
    exact (le_abs_self (A.pay v)).trans hv
  rw [expectedRevenue_def]
  calc
    ∫ v, A.pay v ∂(Measure.pi P) ≤ ∫ v, (∑ i, v i) ∂(Measure.pi P) :=
      integral_mono_ae hint_pay hint_sum hae_le
    _ = ∑ i : Fin m, ∫ v, v i ∂(Measure.pi P) :=
      integral_finsetSum Finset.univ fun i _ ↦ hint_coord i
    _ = ∑ i : Fin m, ∫ x, x ∂(P i) :=
      Finset.sum_congr rfl fun i _ ↦ integral_eval_pi i (hP i).2.1
    _ = ∑ _i : Fin m, μ :=
      Finset.sum_congr rfl fun i _ ↦ (hP i).2.2.2.1
    _ = (m : ℝ) * μ := by simp

/-- For `P ∈ meanMadProdSet m μ d`, the set of expected revenues of truthful mechanisms is bounded
above (by `m * μ`). -/
theorem bddAbove_truthfulRevenue {m : ℕ} {μ d : ℝ} {P : Fin m → Measure ℝ}
    (hP : P ∈ meanMadProdSet m μ d) :
    BddAbove {r : ℝ | ∃ A : DirectMechanism m, IsTruthful A ∧ r = expectedRevenue A P} :=
  ⟨(m : ℝ) * μ, fun _ ⟨_, hA, hr⟩ ↦ hr ▸ expectedRevenue_le_mul_mean hA hP⟩

/-- For `P ∈ meanMadProdSet m μ d`, the full-information optimal revenue `optRevenue m P` is at most
`m * μ`. -/
theorem optRevenue_le_mul_mean {m : ℕ} {μ d : ℝ} {P : Fin m → Measure ℝ}
    (hP : P ∈ meanMadProdSet m μ d) :
    optRevenue m P ≤ (m : ℝ) * μ := by
  have hne : {r : ℝ | ∃ A : DirectMechanism m, IsTruthful A ∧ r = expectedRevenue A P}.Nonempty :=
    ⟨expectedRevenue (bundlingMechanism m 0) P, bundlingMechanism m 0,
      bundlingMechanism_isTruthful m 0, rfl⟩
  rw [optRevenue_def]
  exact csSup_le hne fun _ ⟨_, hA, hr⟩ ↦ hr ▸ expectedRevenue_le_mul_mean hA hP

/-- For any truthful mechanism `A` and product law `P ∈ meanMadProdSet m μ d`,
`expectedRevenue A P ≤ optRevenue m P`. -/
theorem le_optRevenue_of_isTruthful {m : ℕ} {μ d : ℝ} {A : DirectMechanism m}
    (hA : IsTruthful A) {P : Fin m → Measure ℝ} (hP : P ∈ meanMadProdSet m μ d) :
    expectedRevenue A P ≤ optRevenue m P :=
  le_csSup (bddAbove_truthfulRevenue hP) ⟨A, hA, rfl⟩

end ProductAmbiguityAndRevenue

end Papers.arxiv_2510_04343
