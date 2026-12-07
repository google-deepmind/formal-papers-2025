module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sezen Ece Kayacık, Beste Basciftci, Albert
   H. Schrotenboer, Iris F. A. Vis, Evrim Ursavas, "Hydrogen Network Expansion Planning
   considering the Chicken-and-egg Dilemma and Market Uncertainty", arXiv:2501.03744 (v2),
   https://arxiv.org/abs/2501.03744. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Papers.arxiv_2501_03744.MonolithicDuality
public import Papers.arxiv_2501_03744.OperationalKKT

/-!
# Location-Based Continuous and Discrete Reformulations (Section 2.3, Theorems 2–3)

This module formalizes the Section 2.3 location-based reformulation theorems of
`arXiv:2501.03744v2` (with Appendices A–B formalized in `MomentVariants.lean`), building on
`MonolithicDuality` and `OperationalKKT`:

1. **McCormick linearization (`IsMcCormickFeasible`)**: exact bilinear-to-linear equivalence on
   `{0, 1}` variables for location-based (`Φ¹`, `Φ²` with `x ∈ {0, 1}`) bilinear products
   (`isMcCormickFeasible_mul_eq`, `exists_isMcCormickFeasible_eq`, `locationReformulationObj`,
   `locationReformulationObj_eq_momentDualObjective`).
2. **Continuous support reformulation (Section 2.3, Theorem 2)**: `validBetaBoundFn` and
   **Theorem 2** (`continuous_reformulation`), establishing exact equivalence between
   `IsRobustOptimal` under `unboundedLocMoment` and the McCormick + Big-M KKT continuous-support
   reformulation (17).
3. **Discrete support reformulation (Section 2.3, Remark 1 & Theorem 3)**:
   - `discreteWorstCaseExpectedCost`, `discreteRobustObjective`, `IsDiscreteRobustOptimal`, and
     `IsDiscreteRecourseFeasible`.
   - Unconditional basic-feasible-solution McCormick upper bound `validDiscreteBetaBound` and
     `validDiscreteBetaBoundFn` (`validDiscreteBetaBound_pos`,
     `exists_discreteOptimalDual_le_validDiscreteBetaBound`), bounding optimal discrete dual
     multipliers `(β₁, β₂)` for all first-stage feasible `(x, y)` and all `ε ≥ 0` (including
     `ε = 0`, without any Slater hypothesis).
   - **Theorem 3** (`discrete_reformulation`): single-stage mixed-integer linear reformulation (18)
     over any finite discrete support `(K, ξ)` with `K ⊆ demandSupport P`.
4. **Compiled-source counterexamples and sharpness**:
   - `master_cut_unindexed_flow_counterexample`: unindexed `(h, z, v)` in Master Problem `(MP)`
     cut `(19b)` and multi-cut constraint `(22)` vs. scenario-indexed `(h^k, z^k, v^k)`.
   - `discrete_literal_node_sum_counterexample`: summing flow conservation over all nodes
     `N` in Theorem 3 `(18d)–(18f)` and `(MP)` `(19d)–(19f)` vs. `N^D` and `N^S ∪ N^I` in
     `(3c)–(3e)`.
   - `discrete_validBetaBound_sharpness_counterexample`: continuous `validBetaBound` need not bound
     optimal discrete dual multipliers on general `K ⊆ demandSupport P`.

## Main declarations

- `IsMcCormickFeasible`, `locationReformulationObj`, `validBetaBoundFn`,
  `continuous_reformulation`.
- `discreteWorstCaseExpectedCost`, `discreteRobustObjective`, `IsDiscreteRobustOptimal`,
  `IsDiscreteRecourseFeasible`, `DiscPrimalCol`, `DiscDualRow`, `discPrimalMatrix`,
  `discStandardMatrix`, `discRestrictedMap`, `discSubsetNorm`, `discreteRecourseBound`,
  `validDiscreteBetaBound`, `validDiscreteBetaBoundFn`, `validDiscreteBetaBound_pos`,
  `exists_discreteOptimalDual_le_validDiscreteBetaBound`, `discrete_reformulation`.
- `master_cut_unindexed_flow_counterexample`, `discrete_literal_node_sum_counterexample`,
  `discrete_validBetaBound_sharpness_counterexample`.

## Source correspondence

Corresponds to `arXiv:2501.03744v2`:
- Section 2.3: `(12)` (`IsMcCormickFeasible`), Theorem 2 / `(17)` (`continuous_reformulation`),
  Remark 1 & Theorem 3 / `(18a)–(18h)` (`discrete_reformulation`).

## Formalization Notes

See `README.md#formalization-notes` for compiled-source details: (1) Model `(18)` `(18d)–(18f)`
and `(MP)` `(19d)–(19f)` write flow conservation sums over `N` rather than `N^D` and
`N^S ∪ N^I` (`discrete_literal_node_sum_counterexample`); (2) Master Problem `(MP)` cut `(19b)`
and multi-cut constraint `(22)` omit the scenario superscript `k` on `(h, z, v)`
(`master_cut_unindexed_flow_counterexample`); and (3) explicit dual bounds `validBetaBound` and
`validDiscreteBetaBound`.
-/

public section

open MeasureTheory Set
open scoped BigOperators Matrix

namespace Papers.arxiv_2501_03744

/-! ### 1. McCormick Linearization for Location-Based Bilinear Terms -/

/-- Exact binary McCormick envelope linearizing `Φ₁ i j t = x i t * β₁ j t` and
`Φ₂ i j t = x i t * β₂ j t` given valid dual upper bounds `βbar₁, βbar₂`. -/
def IsMcCormickFeasible {Supply Demand : Type*} {T : ℕ}
    (βbar₁ βbar₂ : Demand → Fin T → ℝ)
    (x : Supply → Fin T → ℝ) (β₁ β₂ : Demand → Fin T → ℝ)
    (Φ₁ Φ₂ : Supply → Demand → Fin T → ℝ) : Prop :=
  (∀ i j t, 0 ≤ Φ₁ i j t ∧ Φ₁ i j t ≤ βbar₁ j t * x i t ∧
    Φ₁ i j t ≤ β₁ j t ∧ β₁ j t - βbar₁ j t * (1 - x i t) ≤ Φ₁ i j t) ∧
  (∀ i j t, 0 ≤ Φ₂ i j t ∧ Φ₂ i j t ≤ βbar₂ j t * x i t ∧
    Φ₂ i j t ≤ β₂ j t ∧ β₂ j t - βbar₂ j t * (1 - x i t) ≤ Φ₂ i j t)

lemma isMcCormickFeasible_def {Supply Demand : Type*} {T : ℕ}
    (βbar₁ βbar₂ : Demand → Fin T → ℝ) (x : Supply → Fin T → ℝ)
    (β₁ β₂ : Demand → Fin T → ℝ) (Φ₁ Φ₂ : Supply → Demand → Fin T → ℝ) :
    IsMcCormickFeasible βbar₁ βbar₂ x β₁ β₂ Φ₁ Φ₂ =
      ((∀ i j t, 0 ≤ Φ₁ i j t ∧ Φ₁ i j t ≤ βbar₁ j t * x i t ∧
        Φ₁ i j t ≤ β₁ j t ∧ β₁ j t - βbar₁ j t * (1 - x i t) ≤ Φ₁ i j t) ∧
      (∀ i j t, 0 ≤ Φ₂ i j t ∧ Φ₂ i j t ≤ βbar₂ j t * x i t ∧
        Φ₂ i j t ≤ β₂ j t ∧ β₂ j t - βbar₂ j t * (1 - x i t) ≤ Φ₂ i j t)) := by rfl

@[simp, grind =]
lemma isMcCormickFeasible_iff {Supply Demand : Type*} {T : ℕ}
    {βbar₁ βbar₂ : Demand → Fin T → ℝ} {x : Supply → Fin T → ℝ}
    {β₁ β₂ : Demand → Fin T → ℝ} {Φ₁ Φ₂ : Supply → Demand → Fin T → ℝ} :
    IsMcCormickFeasible βbar₁ βbar₂ x β₁ β₂ Φ₁ Φ₂ ↔
      (∀ i j t, 0 ≤ Φ₁ i j t ∧ Φ₁ i j t ≤ βbar₁ j t * x i t ∧
        Φ₁ i j t ≤ β₁ j t ∧ β₁ j t - βbar₁ j t * (1 - x i t) ≤ Φ₁ i j t) ∧
      (∀ i j t, 0 ≤ Φ₂ i j t ∧ Φ₂ i j t ≤ βbar₂ j t * x i t ∧
        Φ₂ i j t ≤ β₂ j t ∧ β₂ j t - βbar₂ j t * (1 - x i t) ≤ Φ₂ i j t) := .rfl

theorem isMcCormickFeasible_mul_eq {Supply Demand : Type*} {T : ℕ}
    {βbar₁ βbar₂ : Demand → Fin T → ℝ}
    {x : Supply → Fin T → ℝ} (hx : ∀ i t, Optimization.IsBinary (x i t))
    {β₁ β₂ : Demand → Fin T → ℝ}
    {Φ₁ Φ₂ : Supply → Demand → Fin T → ℝ}
    (hmc : IsMcCormickFeasible βbar₁ βbar₂ x β₁ β₂ Φ₁ Φ₂) (i : Supply) (j : Demand) (t : Fin T) :
    Φ₁ i j t = x i t * β₁ j t ∧ Φ₂ i j t = x i t * β₂ j t := by
  rcases hmc with ⟨h1, h2⟩
  obtain ⟨h1a, h1b, h1c, h1d⟩ := h1 i j t
  obtain ⟨h2a, h2b, h2c, h2d⟩ := h2 i j t
  rcases hx i t with hx0 | hx1
  · rw [hx0, mul_zero] at h1b h2b; rw [hx0]; exact ⟨by linarith, by linarith⟩
  · rw [hx1, sub_self, mul_zero, sub_zero] at h1d h2d; rw [hx1]; exact ⟨by linarith, by linarith⟩

theorem exists_isMcCormickFeasible_eq {Supply Demand : Type*} {T : ℕ}
    {βbar₁ βbar₂ : Demand → Fin T → ℝ}
    {x : Supply → Fin T → ℝ} (hx : ∀ i t, Optimization.IsBinary (x i t))
    {β₁ β₂ : Demand → Fin T → ℝ}
    (hβ₁_lo : ∀ j t, 0 ≤ β₁ j t) (hβ₁_hi : ∀ j t, β₁ j t ≤ βbar₁ j t)
    (hβ₂_lo : ∀ j t, 0 ≤ β₂ j t) (hβ₂_hi : ∀ j t, β₂ j t ≤ βbar₂ j t) :
    IsMcCormickFeasible βbar₁ βbar₂ x β₁ β₂
      (fun i j t ↦ x i t * β₁ j t) (fun i j t ↦ x i t * β₂ j t) := by
  refine ⟨fun i j t ↦ ?_, fun i j t ↦ ?_⟩
  · rcases hx i t with h | h <;> simp [h, hβ₁_lo j t, hβ₁_hi j t]
  · rcases hx i t with h | h <;> simp [h, hβ₂_lo j t, hβ₂_hi j t]

/-- Linearized objective function for the unbounded location-based moment reformulation. -/
def locationReformulationObj {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    (barMu : Demand → Fin T → ℝ) (lamL : Supply → Demand → ℝ)
    (x y : Supply → Fin T → ℝ) (α : ℝ) (β₁ β₂ : Demand → Fin T → ℝ)
    (Φ₁ Φ₂ : Supply → Demand → Fin T → ℝ) : ℝ :=
  firstStageCost P x y + α +
    ∑ t : Fin T, ∑ j : Demand,
      (barMu j t * β₁ j t + barMu j t * ∑ i : Supply, lamL i j * Φ₁ i j t +
          P.meanRadius j t * β₁ j t -
        barMu j t * β₂ j t - barMu j t * ∑ i : Supply, lamL i j * Φ₂ i j t +
          P.meanRadius j t * β₂ j t)

lemma locationReformulationObj_def {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    (barMu : Demand → Fin T → ℝ) (lamL : Supply → Demand → ℝ)
    (x y : Supply → Fin T → ℝ) (α : ℝ) (β₁ β₂ : Demand → Fin T → ℝ)
    (Φ₁ Φ₂ : Supply → Demand → Fin T → ℝ) :
    locationReformulationObj P barMu lamL x y α β₁ β₂ Φ₁ Φ₂ =
      firstStageCost P x y + α +
        ∑ t : Fin T, ∑ j : Demand,
          (barMu j t * β₁ j t + barMu j t * ∑ i : Supply, lamL i j * Φ₁ i j t +
              P.meanRadius j t * β₁ j t -
            barMu j t * β₂ j t - barMu j t * ∑ i : Supply, lamL i j * Φ₂ i j t +
              P.meanRadius j t * β₂ j t) := by rfl

theorem locationReformulationObj_eq_momentDualObjective {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    (barMu : Demand → Fin T → ℝ) (lamL : Supply → Demand → ℝ)
    {βbar₁ βbar₂ : Demand → Fin T → ℝ}
    {x y : Supply → Fin T → ℝ} (hx : ∀ i t, Optimization.IsBinary (x i t))
    {α : ℝ} {β₁ β₂ : Demand → Fin T → ℝ} {Φ₁ Φ₂ : Supply → Demand → Fin T → ℝ}
    (hmc : IsMcCormickFeasible βbar₁ βbar₂ x β₁ β₂ Φ₁ Φ₂) :
    locationReformulationObj P barMu lamL x y α β₁ β₂ Φ₁ Φ₂ =
      firstStageCost P x y +
        momentDualObjective P (unboundedLocMoment barMu lamL x) α β₁ β₂ := by
  rw [locationReformulationObj_def, momentDualObjective_def]
  have hsum : ∑ t : Fin T, ∑ j : Demand,
      (barMu j t * β₁ j t + barMu j t * ∑ i : Supply, lamL i j * Φ₁ i j t +
          P.meanRadius j t * β₁ j t -
        barMu j t * β₂ j t - barMu j t * ∑ i : Supply, lamL i j * Φ₂ i j t +
          P.meanRadius j t * β₂ j t) =
      ∑ t : Fin T, ∑ j : Demand,
        (β₁ j t * (unboundedLocMoment barMu lamL x j t + P.meanRadius j t) -
          β₂ j t * (unboundedLocMoment barMu lamL x j t - P.meanRadius j t)) := by
    refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : ∑ i : Supply, lamL i j * Φ₁ i j t = (∑ i : Supply, lamL i j * x i t) * β₁ j t := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [(isMcCormickFeasible_mul_eq hx hmc i j t).1]; ring
    have h2 : ∑ i : Supply, lamL i j * Φ₂ i j t = (∑ i : Supply, lamL i j * x i t) * β₂ j t := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [(isMcCormickFeasible_mul_eq hx hmc i j t).2]; ring
    rw [h1, h2, unboundedLocMoment_apply]; ring
  rw [hsum]; ring

/-! ### 2. Theorem 2: Continuous Reformulation -/

/-- Valid dual upper bound matrix `βbar_{jt} = validBetaBound P t` for McCormick constraints. -/
def validBetaBoundFn {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T) : Demand → Fin T → ℝ :=
  fun _ t ↦ validBetaBound P t

@[simp] lemma validBetaBoundFn_apply {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T) (j : Demand) (t : Fin T) :
    validBetaBoundFn P j t = validBetaBound P t := by rfl

/-- Continuous-support location-based reformulation: under `unboundedLocMoment barMu lamL` and
nonempty ambiguity sets for all first-stage feasible `(x, y)`, `(x, y)` satisfies `IsRobustOptimal`
if and only if `(x, y)` extends to an optimal solution `(x, y, α, β₁, β₂, Φ₁, Φ₂)` of the
McCormick and Big-M KKT-cut continuous reformulation. -/
theorem continuous_reformulation {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] [Nonempty Port] {T : ℕ}
    {P : HydrogenExpansionProgram Supply Port Demand T} (hP : IsWellPosedProgram P)
    (barMu : Demand → Fin T → ℝ) (lamL : Supply → Demand → ℝ)
    (h_ne : ∀ x y, IsFirstStageFeasible P x y →
      (ambiguitySet P (unboundedLocMoment barMu lamL x)).Nonempty)
    (x y : Supply → Fin T → ℝ) :
    IsRobustOptimal P (fun x _ ↦ unboundedLocMoment barMu lamL x) x y ↔
      ∃ α : ℝ, ∃ β₁ β₂ : Demand → Fin T → ℝ, ∃ Φ₁ Φ₂ : Supply → Demand → Fin T → ℝ,
        IsFirstStageFeasible P x y ∧
        (∀ j t, 0 ≤ β₁ j t ∧ β₁ j t ≤ validBetaBound P t) ∧
        (∀ j t, 0 ≤ β₂ j t ∧ β₂ j t ≤ validBetaBound P t) ∧
        IsMcCormickFeasible (validBetaBoundFn P) (validBetaBoundFn P) x β₁ β₂ Φ₁ Φ₂ ∧
        (∀ ξ ∈ demandSupport P,
          sSup {val : ℝ | ∃ h z v ν τ η ψ κ₁ κ₂ κ₃ κ₄ κ₅,
            IsKKTLinearFeasible P y ξ (validKKTBigM P)
              h z v ν τ η ψ κ₁ κ₂ κ₃ κ₄ κ₅ ∧
            val = kktSubproblemVal P ξ h z v} -
            ∑ t : Fin T, ∑ j : Demand, (β₁ j t - β₂ j t) * ξ j t ≤ α) ∧
        ∀ x' y' α' β₁' β₂' Φ₁' Φ₂',
          IsFirstStageFeasible P x' y' →
          (∀ j t, 0 ≤ β₁' j t ∧ β₁' j t ≤ validBetaBound P t) →
          (∀ j t, 0 ≤ β₂' j t ∧ β₂' j t ≤ validBetaBound P t) →
          IsMcCormickFeasible (validBetaBoundFn P) (validBetaBoundFn P) x' β₁' β₂' Φ₁' Φ₂' →
          (∀ ξ ∈ demandSupport P,
            sSup {val : ℝ | ∃ h z v ν τ η ψ κ₁ κ₂ κ₃ κ₄ κ₅,
              IsKKTLinearFeasible P y' ξ (validKKTBigM P)
                h z v ν τ η ψ κ₁ κ₂ κ₃ κ₄ κ₅ ∧
              val = kktSubproblemVal P ξ h z v} -
              ∑ t : Fin T, ∑ j : Demand, (β₁' j t - β₂' j t) * ξ j t ≤ α') →
          locationReformulationObj P barMu lamL x y α β₁ β₂ Φ₁ Φ₂ ≤
            locationReformulationObj P barMu lamL x' y' α' β₁' β₂' Φ₁' Φ₂' := by
  have hy_cap_of_feas : ∀ {x₀ y₀ : Supply → Fin T → ℝ}, IsFirstStageFeasible P x₀ y₀ →
      ∀ i t, y₀ i t ≤ max 0 (P.capLimit i t) := fun hfeas i t ↦
    (hfeas.y_le_capLimit hP.capLimit_nonneg i t).trans (le_max_right _ _)
  have hfeas_eqv : ∀ {x₀ y₀ : Supply → Fin T → ℝ} {α₀ : ℝ} {β₁₀ β₂₀ : Demand → Fin T → ℝ},
      IsFirstStageFeasible P x₀ y₀ →
      (∀ j t, 0 ≤ β₁₀ j t) → (∀ j t, 0 ≤ β₂₀ j t) →
      ((∀ ξ ∈ demandSupport P,
        sSup {val : ℝ | ∃ h z v ν τ η ψ κ₁ κ₂ κ₃ κ₄ κ₅,
          IsKKTLinearFeasible P y₀ ξ (validKKTBigM P)
            h z v ν τ η ψ κ₁ κ₂ κ₃ κ₄ κ₅ ∧
          val = kktSubproblemVal P ξ h z v} -
          ∑ t : Fin T, ∑ j : Demand, (β₁₀ j t - β₂₀ j t) * ξ j t ≤ α₀) ↔
        IsMomentDualFeasible P y₀ α₀ β₁₀ β₂₀) := by
    intro x₀ y₀ α₀ β₁₀ β₂₀ hf₀ hb1 hb2
    rw [isMomentDualFeasible_iff]
    refine ⟨fun h ↦ ⟨hb1, hb2, fun ξ hξ ↦ ?_⟩, fun ⟨_, _, h⟩ ξ hξ ↦ ?_⟩
    · have hk := recourseValue_eq_sSup_kktLinear hP hf₀.y_nonneg (hy_cap_of_feas hf₀) hξ
      have hle := h ξ hξ
      rw [← hk] at hle; linarith
    · have hk := recourseValue_eq_sSup_kktLinear hP hf₀.y_nonneg (hy_cap_of_feas hf₀) hξ
      have hle := h ξ hξ
      rw [← hk]; linarith
  rw [monolithic_reformulation_bounded hP (fun x _ ↦ unboundedLocMoment barMu lamL x) h_ne x y]
  constructor
  · rintro ⟨α, β₁, β₂, hfeas, hdual, hbd, hopt⟩
    rcases isMomentDualFeasible_iff.mp hdual with ⟨hdual1, hdual2, _⟩
    refine ⟨α, β₁, β₂, (fun i j t ↦ x i t * β₁ j t), (fun i j t ↦ x i t * β₂ j t),
      hfeas, fun j t ↦ ⟨hdual1 j t, (hbd j t).1⟩, fun j t ↦ ⟨hdual2 j t, (hbd j t).2⟩,
      exists_isMcCormickFeasible_eq hfeas.x_isBinary hdual1 (fun j t ↦ (hbd j t).1)
        hdual2 (fun j t ↦ (hbd j t).2),
      (hfeas_eqv hfeas hdual1 hdual2).mpr hdual,
      fun x' y' α' β₁' β₂' Φ₁' Φ₂' hfeas' hb1' hb2' hmc' hcut' ↦ ?_⟩
    have hmc0 := exists_isMcCormickFeasible_eq hfeas.x_isBinary hdual1 (fun j t ↦ (hbd j t).1)
      hdual2 (fun j t ↦ (hbd j t).2)
    have hdual' := (hfeas_eqv hfeas' (fun j t ↦ (hb1' j t).1)
      (fun j t ↦ (hb2' j t).1)).mp hcut'
    rw [locationReformulationObj_eq_momentDualObjective P barMu lamL hfeas.x_isBinary hmc0,
      locationReformulationObj_eq_momentDualObjective P barMu lamL hfeas'.x_isBinary hmc']
    exact hopt x' y' α' β₁' β₂' hfeas' hdual'
  · rintro ⟨α, β₁, β₂, Φ₁, Φ₂, hfeas, hb1, hb2, hmc, hcut, hopt⟩
    have hdual : IsMomentDualFeasible P y α β₁ β₂ :=
      (hfeas_eqv hfeas (fun j t ↦ (hb1 j t).1) (fun j t ↦ (hb2 j t).1)).mp hcut
    refine ⟨α, β₁, β₂, hfeas, hdual, fun j t ↦ ⟨(hb1 j t).2, (hb2 j t).2⟩,
      fun x' y' α' β₁' β₂' hfeas' hdual' ↦ ?_⟩
    obtain ⟨α_b, β₁_b, β₂_b, hdual_b, hbd_b, heq_b⟩ :=
      exists_momentDualObjective_eq_worstCaseExpectedCost hP hfeas'.y_nonneg (h_ne x' y' hfeas')
    rcases isMomentDualFeasible_iff.mp hdual_b with ⟨hdual_b1, hdual_b2, _⟩
    have hle_b : momentDualObjective P (unboundedLocMoment barMu lamL x') α_b β₁_b β₂_b ≤
        momentDualObjective P (unboundedLocMoment barMu lamL x') α' β₁' β₂' := by
      rw [heq_b]
      exact worstCaseExpectedCost_le_momentDualObjective hP hfeas'.y_nonneg
        (h_ne x' y' hfeas') hdual'
    have hmc_b := exists_isMcCormickFeasible_eq hfeas'.x_isBinary hdual_b1
      (fun j t ↦ (hbd_b j t).1) hdual_b2 (fun j t ↦ (hbd_b j t).2)
    have hcut_b := (hfeas_eqv hfeas' hdual_b1 hdual_b2).mpr hdual_b
    have hopt' := hopt x' y' α_b β₁_b β₂_b (fun i j t ↦ x' i t * β₁_b j t)
      (fun i j t ↦ x' i t * β₂_b j t) hfeas' (fun j t ↦ ⟨hdual_b1 j t, (hbd_b j t).1⟩)
      (fun j t ↦ ⟨hdual_b2 j t, (hbd_b j t).2⟩) hmc_b hcut_b
    rw [locationReformulationObj_eq_momentDualObjective P barMu lamL hfeas.x_isBinary hmc,
      locationReformulationObj_eq_momentDualObjective P barMu lamL hfeas'.x_isBinary hmc_b]
      at hopt'
    linarith

/-! ### 3. Remark 1 & Theorem 3: Discrete Support Reformulation and Counterexamples -/

/-- Worst-case expected operational cost over discrete probability distributions supported on
finite scenario family `(K, ξ)`. -/
noncomputable def discreteWorstCaseExpectedCost {Supply Port Demand Idx : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    (K : Finset Idx) (ξ : Idx → Demand → Fin T → ℝ)
    (m : Demand → Fin T → ℝ) (y : Supply → Fin T → ℝ) : ℝ :=
  sSup {val : ℝ | ∃ π : Idx → ℝ, (∀ k ∈ K, 0 ≤ π k) ∧ ∑ k ∈ K, π k = 1 ∧
    (∀ j t, m j t - P.meanRadius j t ≤ ∑ k ∈ K, π k * ξ k j t ∧
      ∑ k ∈ K, π k * ξ k j t ≤ m j t + P.meanRadius j t) ∧
    val = ∑ k ∈ K, π k * recourseValue P y (ξ k)}

lemma discreteWorstCaseExpectedCost_def {Supply Port Demand Idx : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    (K : Finset Idx) (ξ : Idx → Demand → Fin T → ℝ)
    (m : Demand → Fin T → ℝ) (y : Supply → Fin T → ℝ) :
    discreteWorstCaseExpectedCost P K ξ m y =
      sSup {val : ℝ | ∃ π : Idx → ℝ, (∀ k ∈ K, 0 ≤ π k) ∧ ∑ k ∈ K, π k = 1 ∧
        (∀ j t, m j t - P.meanRadius j t ≤ ∑ k ∈ K, π k * ξ k j t ∧
          ∑ k ∈ K, π k * ξ k j t ≤ m j t + P.meanRadius j t) ∧
        val = ∑ k ∈ K, π k * recourseValue P y (ξ k)} := by rfl

/-- Two-stage distributionally robust objective over finite discrete support `(K, ξ)`. -/
noncomputable def discreteRobustObjective {Supply Port Demand Idx : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    (K : Finset Idx) (ξ : Idx → Demand → Fin T → ℝ)
    (μ : (Supply → Fin T → ℝ) → (Supply → Fin T → ℝ) → Demand → Fin T → ℝ)
    (x y : Supply → Fin T → ℝ) : ℝ :=
  firstStageCost P x y + discreteWorstCaseExpectedCost P K ξ (μ x y) y

lemma discreteRobustObjective_def {Supply Port Demand Idx : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    (K : Finset Idx) (ξ : Idx → Demand → Fin T → ℝ)
    (μ : (Supply → Fin T → ℝ) → (Supply → Fin T → ℝ) → Demand → Fin T → ℝ)
    (x y : Supply → Fin T → ℝ) :
    discreteRobustObjective P K ξ μ x y =
      firstStageCost P x y + discreteWorstCaseExpectedCost P K ξ (μ x y) y := by rfl

@[simp] lemma discreteRobustObjective_apply {Supply Port Demand Idx : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    (K : Finset Idx) (ξ : Idx → Demand → Fin T → ℝ)
    (μ : (Supply → Fin T → ℝ) → (Supply → Fin T → ℝ) → Demand → Fin T → ℝ)
    (x y : Supply → Fin T → ℝ) :
    discreteRobustObjective P K ξ μ x y =
      firstStageCost P x y + discreteWorstCaseExpectedCost P K ξ (μ x y) y := by rfl

/-- Optimality predicate for the discrete-support distributionally robust expansion problem. -/
def IsDiscreteRobustOptimal {Supply Port Demand Idx : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    (K : Finset Idx) (ξ : Idx → Demand → Fin T → ℝ)
    (μ : (Supply → Fin T → ℝ) → (Supply → Fin T → ℝ) → Demand → Fin T → ℝ)
    (x y : Supply → Fin T → ℝ) : Prop :=
  IsFirstStageFeasible P x y ∧
    ∀ x' y', IsFirstStageFeasible P x' y' →
      discreteRobustObjective P K ξ μ x y ≤ discreteRobustObjective P K ξ μ x' y'

lemma isDiscreteRobustOptimal_def {Supply Port Demand Idx : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    (K : Finset Idx) (ξ : Idx → Demand → Fin T → ℝ)
    (μ : (Supply → Fin T → ℝ) → (Supply → Fin T → ℝ) → Demand → Fin T → ℝ)
    (x y : Supply → Fin T → ℝ) :
    IsDiscreteRobustOptimal P K ξ μ x y = (IsFirstStageFeasible P x y ∧
      ∀ x' y', IsFirstStageFeasible P x' y' →
        discreteRobustObjective P K ξ μ x y ≤ discreteRobustObjective P K ξ μ x' y') := by rfl

@[simp, grind =]
lemma isDiscreteRobustOptimal_iff {Supply Port Demand Idx : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    {P : HydrogenExpansionProgram Supply Port Demand T}
    {K : Finset Idx} {ξ : Idx → Demand → Fin T → ℝ}
    {μ : (Supply → Fin T → ℝ) → (Supply → Fin T → ℝ) → Demand → Fin T → ℝ}
    {x y : Supply → Fin T → ℝ} :
    IsDiscreteRobustOptimal P K ξ μ x y ↔ IsFirstStageFeasible P x y ∧
      ∀ x' y', IsFirstStageFeasible P x' y' →
        discreteRobustObjective P K ξ μ x y ≤ discreteRobustObjective P K ξ μ x' y' := .rfl

/-- Scenario-indexed operational feasibility and epigraph cut constraints over discrete scenario
support `(K, ξ)`. -/
def IsDiscreteRecourseFeasible {Supply Port Demand Idx : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    (K : Finset Idx) (ξ : Idx → Demand → Fin T → ℝ)
    (y : Supply → Fin T → ℝ) (α : ℝ) (β₁ β₂ : Demand → Fin T → ℝ)
    (h : Idx → Supply → Fin T → ℝ)
    (z : Idx → NetworkNode Supply Port Demand → NetworkNode Supply Port Demand → Fin T → ℝ)
    (v : Idx → Port → Fin T → ℝ) : Prop :=
  ∀ k ∈ K, IsSubproblemFeasible y (ξ k) (h k) (z k) (v k) ∧
    subproblemObj P (ξ k) (h k) (z k) (v k) ≤
      α + ∑ t : Fin T, ∑ j : Demand, (β₁ j t - β₂ j t) * ξ k j t

lemma isDiscreteRecourseFeasible_def {Supply Port Demand Idx : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T) (K : Finset Idx)
    (ξ : Idx → Demand → Fin T → ℝ) (y : Supply → Fin T → ℝ) (α : ℝ)
    (β₁ β₂ : Demand → Fin T → ℝ) (h : Idx → Supply → Fin T → ℝ)
    (z : Idx → NetworkNode Supply Port Demand → NetworkNode Supply Port Demand → Fin T → ℝ)
    (v : Idx → Port → Fin T → ℝ) :
    IsDiscreteRecourseFeasible P K ξ y α β₁ β₂ h z v =
      (∀ k ∈ K, IsSubproblemFeasible y (ξ k) (h k) (z k) (v k) ∧
        subproblemObj P (ξ k) (h k) (z k) (v k) ≤
          α + ∑ t : Fin T, ∑ j : Demand, (β₁ j t - β₂ j t) * ξ k j t) := by rfl

lemma isDiscreteRecourseFeasible_iff {Supply Port Demand Idx : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    {P : HydrogenExpansionProgram Supply Port Demand T} {K : Finset Idx}
    {ξ : Idx → Demand → Fin T → ℝ} {y : Supply → Fin T → ℝ} {α : ℝ}
    {β₁ β₂ : Demand → Fin T → ℝ} {h : Idx → Supply → Fin T → ℝ}
    {z : Idx → NetworkNode Supply Port Demand → NetworkNode Supply Port Demand → Fin T → ℝ}
    {v : Idx → Port → Fin T → ℝ} :
    IsDiscreteRecourseFeasible P K ξ y α β₁ β₂ h z v ↔
      ∀ k ∈ K, IsSubproblemFeasible y (ξ k) (h k) (z k) (v k) ∧
        subproblemObj P (ξ k) (h k) (z k) (v k) ≤
          α + ∑ t : Fin T, ∑ j : Demand, (β₁ j t - β₂ j t) * ξ k j t := .rfl

/-- Scenario column index subtype `{k : Idx // k ∈ K}` for the discrete moment LP. -/
abbrev DiscPrimalCol (Idx : Type*) (K : Finset Idx) : Type _ :=
  {k : Idx // k ∈ K}

/-- Dual variable row index type `1 + 1 + (Demand × Fin T) + (Demand × Fin T)` for the discrete
moment LP. -/
abbrev DiscDualRow (Demand : Type*) (T : ℕ) : Type _ :=
  Unit ⊕ Unit ⊕ (Demand × Fin T) ⊕ (Demand × Fin T)

/-- Constraint matrix `A` of the discrete inner moment primal LP `min {c ⬝ᵥ x | A *ᵥ x ≥ b, x ≥ 0}`
depending only on `(K, ξ)`. -/
def discPrimalMatrix {Demand Idx : Type*} {T : ℕ}
    (K : Finset Idx) (ξ : Idx → Demand → Fin T → ℝ) :
    Matrix (DiscDualRow Demand T) (DiscPrimalCol Idx K) ℝ :=
  Matrix.of fun r k ↦ match r with
    | Sum.inl () => 1
    | Sum.inr (Sum.inl ()) => -1
    | Sum.inr (Sum.inr (Sum.inl (j, t))) => -(ξ k.1 j t)
    | Sum.inr (Sum.inr (Sum.inr (j, t))) => ξ k.1 j t

/-- Standard-form dual constraint matrix `[Aᵀ | I]` on `DiscDualRow Demand T ⊕ DiscPrimalCol Idx K`,
depending only on `(K, ξ)`. -/
noncomputable def discStandardMatrix {Demand Idx : Type*} {T : ℕ}
    (K : Finset Idx) (ξ : Idx → Demand → Fin T → ℝ) :
    Matrix (DiscPrimalCol Idx K) (DiscDualRow Demand T ⊕ DiscPrimalCol Idx K) ℝ := by
  classical
  exact Matrix.of fun k j ↦ match j with
    | Sum.inl r => discPrimalMatrix K ξ r k
    | Sum.inr k' => if k = k' then 1 else 0

private lemma discStandardMatrix_mulVec {Demand Idx : Type*} [Fintype Demand] {T : ℕ}
    (K : Finset Idx) (ξ : Idx → Demand → Fin T → ℝ)
    (u : DiscDualRow Demand T ⊕ DiscPrimalCol Idx K → ℝ) (k : DiscPrimalCol Idx K) :
    (discStandardMatrix K ξ *ᵥ u) k =
      ((discPrimalMatrix K ξ)ᵀ *ᵥ (u ∘ Sum.inl)) k + u (Sum.inr k) := by
  classical
  simp only [discStandardMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Matrix.transpose_apply, Function.comp_apply, Fintype.sum_sum_type]
  congr 1
  have hsum : ∑ k' : DiscPrimalCol Idx K, (if k = k' then (1 : ℝ) else 0) * u (Sum.inr k') =
      ∑ k' : DiscPrimalCol Idx K, if k = k' then u (Sum.inr k') else 0 :=
    Finset.sum_congr rfl fun k' _ ↦ by split_ifs <;> ring
  rw [hsum, Finset.sum_ite_eq]
  simp

/-- Column-restricted linear map `(S → ℝ) →ₗ[ℝ] (DiscPrimalCol Idx K → ℝ)` associated with a
candidate support subset `S` of standard-form dual variables. -/
noncomputable def discRestrictedMap {Demand Idx : Type*} {T : ℕ}
    (K : Finset Idx) (ξ : Idx → Demand → Fin T → ℝ)
    (S : Finset (DiscDualRow Demand T ⊕ DiscPrimalCol Idx K)) :
    (S → ℝ) →ₗ[ℝ] (DiscPrimalCol Idx K → ℝ) where
  toFun v k := ∑ j : S, discStandardMatrix K ξ k j.1 * v j
  map_add' v₁ v₂ := by
    ext k; simp [mul_add, Finset.sum_add_distrib]
  map_smul' r v := by
    ext k; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma discRestrictedMap_eq_mulVec {Demand Idx : Type*} [Fintype Demand] {T : ℕ}
    (K : Finset Idx) (ξ : Idx → Demand → Fin T → ℝ)
    (S : Finset (DiscDualRow Demand T ⊕ DiscPrimalCol Idx K))
    {u : DiscDualRow Demand T ⊕ DiscPrimalCol Idx K → ℝ}
    (hu : ∀ j, j ∉ S → u j = 0) :
    discRestrictedMap K ξ S (fun j : S ↦ u j.1) = discStandardMatrix K ξ *ᵥ u := by
  classical
  ext k
  change (∑ j : S, discStandardMatrix K ξ k j.1 * u j.1) =
    ∑ j : DiscDualRow Demand T ⊕ DiscPrimalCol Idx K, discStandardMatrix K ξ k j * u j
  rw [Finset.sum_coe_sort S (fun j ↦ discStandardMatrix K ξ k j * u j)]
  exact Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ by rw [hu j hj, mul_zero]

/-- Operator norm bound on the chosen left inverse of `discRestrictedMap K ξ S` when injective,
and `0` otherwise. -/
noncomputable def discSubsetNorm {Demand Idx : Type*} {T : ℕ}
    (K : Finset Idx) (ξ : Idx → Demand → Fin T → ℝ)
    (S : Finset (DiscDualRow Demand T ⊕ DiscPrimalCol Idx K)) : ℝ := by
  classical
  exact if h : Function.Injective (discRestrictedMap K ξ S) then
    ∑ j : S, ∑ k : DiscPrimalCol Idx K,
      |((discRestrictedMap K ξ S).exists_leftInverse_of_injective
        (LinearMap.ker_eq_bot.mpr h)).choose (Pi.single k 1) j|
  else 0

theorem discSubsetNorm_nonneg {Demand Idx : Type*} {T : ℕ}
    (K : Finset Idx) (ξ : Idx → Demand → Fin T → ℝ)
    (S : Finset (DiscDualRow Demand T ⊕ DiscPrimalCol Idx K)) :
    0 ≤ discSubsetNorm K ξ S := by
  classical
  dsimp [discSubsetNorm]
  split_ifs
  · exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  · exact le_rfl

private lemma abs_le_discSubsetNorm_of_injective {Demand Idx : Type*} {T : ℕ}
    (K : Finset Idx) (ξ : Idx → Demand → Fin T → ℝ)
    (S : Finset (DiscDualRow Demand T ⊕ DiscPrimalCol Idx K))
    (h : Function.Injective (discRestrictedMap K ξ S))
    {v : S → ℝ} {c : DiscPrimalCol Idx K → ℝ} {M_f : ℝ} (hMf_nn : 0 ≤ M_f)
    (hv : discRestrictedMap K ξ S v = c)
    (hc : ∀ k : DiscPrimalCol Idx K, |c k| ≤ M_f) (j : S) :
    |v j| ≤ discSubsetNorm K ξ S * M_f := by
  classical
  let hker : LinearMap.ker (discRestrictedMap K ξ S) = ⊥ := LinearMap.ker_eq_bot.mpr h
  let g := ((discRestrictedMap K ξ S).exists_leftInverse_of_injective hker).choose
  have hg : g.comp (discRestrictedMap K ξ S) = LinearMap.id :=
    ((discRestrictedMap K ξ S).exists_leftInverse_of_injective hker).choose_spec
  have hgv : g c = v := by rw [← hv]; exact LinearMap.congr_fun hg v
  have hc_sum : c = ∑ k : DiscPrimalCol Idx K, c k • Pi.single k (1 : ℝ) := by
    ext k'; simp [Finset.sum_apply, Pi.single_apply]
  have hv_eq : v j = ∑ k : DiscPrimalCol Idx K, c k * g (Pi.single k 1) j := by
    conv_lhs => rw [← hgv, hc_sum]
    rw [map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, Pi.smul_apply, smul_eq_mul]
  have hnorm_eq : discSubsetNorm K ξ S =
      ∑ j' : S, ∑ k : DiscPrimalCol Idx K, |g (Pi.single k 1) j'| := by
    dsimp [discSubsetNorm, g, hker]; split_ifs; rfl
  rw [hv_eq, hnorm_eq]
  calc |∑ k : DiscPrimalCol Idx K, c k * g (Pi.single k 1) j|
      ≤ ∑ k : DiscPrimalCol Idx K, |c k * g (Pi.single k 1) j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k : DiscPrimalCol Idx K, |c k| * |g (Pi.single k 1) j| :=
        Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
    _ ≤ ∑ k : DiscPrimalCol Idx K, M_f * |g (Pi.single k 1) j| :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hc k) (abs_nonneg _)
    _ = (∑ k : DiscPrimalCol Idx K, |g (Pi.single k 1) j|) * M_f := by
        rw [← Finset.mul_sum, mul_comm]
    _ ≤ (∑ j' : S, ∑ k : DiscPrimalCol Idx K, |g (Pi.single k 1) j'|) * M_f :=
        mul_le_mul_of_nonneg_right
          (Finset.single_le_sum
            (f := fun j' : S ↦ ∑ k : DiscPrimalCol Idx K, |g (Pi.single k 1) j'|)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)) hMf_nn

/-- Explicit uniform upper bound on `|recourseValue P y ξ₀|` over all capacities
`0 ≤ y ≤ max 0 P.capLimit` and demand realizations `ξ₀ ∈ demandSupport P`. -/
noncomputable def discreteRecourseBound {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T) : ℝ :=
  |recourseValue P 0 0| + (∑ t : Fin T, periodLipConst P t) *
    ((∑ i : Supply, ∑ t : Fin T, max 0 (P.capLimit i t)) +
      (∑ j : Demand, ∑ t : Fin T, max 0 (P.demandHigh j t)))

lemma discreteRecourseBound_def {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T) :
    discreteRecourseBound P =
      |recourseValue P 0 0| + (∑ t : Fin T, periodLipConst P t) *
        ((∑ i : Supply, ∑ t : Fin T, max 0 (P.capLimit i t)) +
          (∑ j : Demand, ∑ t : Fin T, max 0 (P.demandHigh j t))) := by rfl

theorem discreteRecourseBound_nonneg {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T) :
    0 ≤ discreteRecourseBound P :=
  add_nonneg (abs_nonneg _) (mul_nonneg
    (Finset.sum_nonneg fun t _ ↦ periodLipConst_nonneg P t)
    (add_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_left 0 _)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_left 0 _)))

private lemma abs_recourseValue_le_discreteRecourseBound {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] [Nonempty Port] {T : ℕ}
    {P : HydrogenExpansionProgram Supply Port Demand T} (hP : IsWellPosedProgram P)
    {y : Supply → Fin T → ℝ} (hy : ∀ i t, 0 ≤ y i t)
    (hy_cap : ∀ i t, y i t ≤ max 0 (P.capLimit i t))
    {ξ₀ : Demand → Fin T → ℝ} (hξ₀ : ξ₀ ∈ demandSupport P) :
    |recourseValue P y ξ₀| ≤ discreteRecourseBound P := by
  have hξ_nn : ∀ j t, 0 ≤ ξ₀ j t :=
    fun j t ↦ (hP.demandLow_nonneg j t).trans (mem_demandSupport_iff.mp hξ₀ j t).1
  have h0y : ∀ i t, 0 ≤ (0 : Supply → Fin T → ℝ) i t := fun _ _ ↦ le_rfl
  have h0x : ∀ j t, 0 ≤ (0 : Demand → Fin T → ℝ) j t := fun _ _ ↦ le_rfl
  have hdiff : |recourseValue P y ξ₀ - recourseValue P 0 0| ≤
      (∑ t : Fin T, periodLipConst P t) *
        ((∑ i : Supply, ∑ t : Fin T, |y i t|) + (∑ j : Demand, ∑ t : Fin T, |ξ₀ j t|)) := by
    rw [recourseValue_eq_sum_periodRecourseValue P hy hξ_nn,
      recourseValue_eq_sum_periodRecourseValue P h0y h0x, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun t _ ↦
      abs_periodRecourseValue_sub_le P t hy h0y (fun j ↦ hξ_nn j t) (fun j ↦ h0x j t)).trans ?_)
    have hY : ∀ t : Fin T, (∑ i : Supply, |cumCapacity y i t - cumCapacity 0 i t|) ≤
        ∑ i : Supply, ∑ t' : Fin T, |y i t'| := fun t ↦
      Finset.sum_le_sum fun i _ ↦ by simpa [sub_zero] using abs_cumCapacity_sub_le y 0 i t
    have hX : ∀ t : Fin T, (∑ j : Demand, |ξ₀ j t - (0 : Demand → Fin T → ℝ) j t|) ≤
        ∑ j : Demand, ∑ t' : Fin T, |ξ₀ j t'| := fun t ↦
      Finset.sum_le_sum fun j _ ↦ by
        simpa [sub_zero] using
          Finset.single_le_sum (fun t' _ ↦ abs_nonneg (ξ₀ j t')) (Finset.mem_univ t)
    refine (Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left
      (add_le_add (hY t) (hX t)) (periodLipConst_nonneg P t)).trans_eq ?_
    rw [← Finset.sum_mul]
  have hy_sum : ∑ i : Supply, ∑ t : Fin T, |y i t| ≤
      ∑ i : Supply, ∑ t : Fin T, max 0 (P.capLimit i t) :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun t _ ↦ by
      rw [abs_of_nonneg (hy i t)]; exact hy_cap i t
  have hξ_sum : ∑ j : Demand, ∑ t : Fin T, |ξ₀ j t| ≤
      ∑ j : Demand, ∑ t : Fin T, max 0 (P.demandHigh j t) :=
    Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun t _ ↦ by
      rw [abs_of_nonneg (hξ_nn j t)]
      exact (mem_demandSupport_iff.mp hξ₀ j t).2.trans (le_max_right 0 _)
  have hmul := mul_le_mul_of_nonneg_left (add_le_add hy_sum hξ_sum)
    (Finset.sum_nonneg fun t (_ : t ∈ Finset.univ) ↦ periodLipConst_nonneg P t)
  have hsub := abs_sub_abs_le_abs_sub (recourseValue P y ξ₀) (recourseValue P 0 0)
  rw [discreteRecourseBound_def]; linarith

/-- Unconditional McCormick upper bound on optimal discrete dual multipliers `(β₁, β₂)` over a
finite discrete support `(K, ξ)`, obtained by summing basic-feasible-solution left-inverse operator
norms over all column subsets `S` of `[Aᵀ | I]` and multiplying by `discreteRecourseBound P`. -/
noncomputable def validDiscreteBetaBound {Supply Port Demand Idx : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    (K : Finset Idx) (ξ : Idx → Demand → Fin T → ℝ) : ℝ :=
  (∑ S : Finset (DiscDualRow Demand T ⊕ DiscPrimalCol Idx K),
    discSubsetNorm K ξ S) * discreteRecourseBound P + 1

lemma validDiscreteBetaBound_def {Supply Port Demand Idx : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    (K : Finset Idx) (ξ : Idx → Demand → Fin T → ℝ) :
    validDiscreteBetaBound P K ξ =
      (∑ S : Finset (DiscDualRow Demand T ⊕ DiscPrimalCol Idx K),
        discSubsetNorm K ξ S) * discreteRecourseBound P + 1 := by rfl

/-- Strict positivity of `validDiscreteBetaBound P K ξ`. -/
theorem validDiscreteBetaBound_pos {Supply Port Demand Idx : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    (K : Finset Idx) (ξ : Idx → Demand → Fin T → ℝ) :
    0 < validDiscreteBetaBound P K ξ := by
  rw [validDiscreteBetaBound_def]
  exact add_pos_of_nonneg_of_pos
    (mul_nonneg (Finset.sum_nonneg fun S _ ↦ discSubsetNorm_nonneg K ξ S)
      (discreteRecourseBound_nonneg P)) zero_lt_one

/-- Constant matrix `βbar_{jt} = validDiscreteBetaBound P K ξ` for discrete McCormick envelopes. -/
noncomputable def validDiscreteBetaBoundFn {Supply Port Demand Idx : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    (K : Finset Idx) (ξ : Idx → Demand → Fin T → ℝ) : Demand → Fin T → ℝ :=
  fun _ _ ↦ validDiscreteBetaBound P K ξ

lemma validDiscreteBetaBoundFn_def {Supply Port Demand Idx : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    (K : Finset Idx) (ξ : Idx → Demand → Fin T → ℝ) :
    validDiscreteBetaBoundFn P K ξ = fun _ _ ↦ validDiscreteBetaBound P K ξ := by rfl

@[simp]
lemma validDiscreteBetaBoundFn_apply {Supply Port Demand Idx : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    (K : Finset Idx) (ξ : Idx → Demand → Fin T → ℝ) (j : Demand) (t : Fin T) :
    validDiscreteBetaBoundFn P K ξ j t = validDiscreteBetaBound P K ξ := by rfl

private noncomputable def discretePrimalCost {Supply Port Demand Idx : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T) (K : Finset Idx)
    (ξ : Idx → Demand → Fin T → ℝ) (y : Supply → Fin T → ℝ) :
    DiscPrimalCol Idx K → ℝ :=
  fun k ↦ -(recourseValue P y (ξ k.1))

/-- Unconditional discrete moment LP strong duality with uniform multiplier bound
`validDiscreteBetaBound P K ξ`: for every capacity `0 ≤ y ≤ max 0 P.capLimit` and compatible moment
`m` (including `ε = 0` without any Slater assumption), there exist optimal dual multipliers
`(α, β₁, β₂)` bounded coordinatewise by `validDiscreteBetaBound P K ξ`. -/
theorem exists_discreteOptimalDual_le_validDiscreteBetaBound {Supply Port Demand Idx : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] [Nonempty Port] {T : ℕ}
    {P : HydrogenExpansionProgram Supply Port Demand T} (hP : IsWellPosedProgram P)
    (K : Finset Idx) (ξ : Idx → Demand → Fin T → ℝ)
    (hK_supp : ∀ k ∈ K, ξ k ∈ demandSupport P)
    {y : Supply → Fin T → ℝ} (hy : ∀ i t, 0 ≤ y i t)
    (hy_cap : ∀ i t, y i t ≤ max 0 (P.capLimit i t))
    {m : Demand → Fin T → ℝ}
    (hK_ne : ∃ π : Idx → ℝ, (∀ k ∈ K, 0 ≤ π k) ∧ ∑ k ∈ K, π k = 1 ∧
      ∀ j t, m j t - P.meanRadius j t ≤ ∑ k ∈ K, π k * ξ k j t ∧
        ∑ k ∈ K, π k * ξ k j t ≤ m j t + P.meanRadius j t) :
    ∃ α : ℝ, ∃ β₁ β₂ : Demand → Fin T → ℝ,
      (∀ j t, 0 ≤ β₁ j t ∧ β₁ j t ≤ validDiscreteBetaBound P K ξ) ∧
      (∀ j t, 0 ≤ β₂ j t ∧ β₂ j t ≤ validDiscreteBetaBound P K ξ) ∧
      (∀ k ∈ K, recourseValue P y (ξ k) ≤
        α + ∑ t : Fin T, ∑ j : Demand, (β₁ j t - β₂ j t) * ξ k j t) ∧
      momentDualObjective P m α β₁ β₂ = discreteWorstCaseExpectedCost P K ξ m y := by
  classical
  let R₁ := DiscDualRow Demand T
  let Col₀ := DiscPrimalCol Idx K
  let A : Matrix R₁ Col₀ ℝ := discPrimalMatrix K ξ
  let M : Matrix Col₀ (R₁ ⊕ Col₀) ℝ := discStandardMatrix K ξ
  let b : R₁ → ℝ := fun r ↦ match r with
    | Sum.inl () => 1
    | Sum.inr (Sum.inl ()) => -1
    | Sum.inr (Sum.inr (Sum.inl (j, t))) => -(m j t + P.meanRadius j t)
    | Sum.inr (Sum.inr (Sum.inr (j, t))) => m j t - P.meanRadius j t
  let c : Col₀ → ℝ := discretePrimalCost P K ξ y
  have hc_bd : ∀ k : Col₀, |c k| ≤ discreteRecourseBound P := fun k ↦ by
    dsimp [c, discretePrimalCost]; rw [abs_neg]
    exact abs_recourseValue_le_discreteRecourseBound hP hy hy_cap (hK_supp k.1 k.2)
  have hP_of_pi : ∀ {π : Idx → ℝ}, (∀ k ∈ K, 0 ≤ π k) → ∑ k ∈ K, π k = 1 →
      (∀ j t, m j t - P.meanRadius j t ≤ ∑ k ∈ K, π k * ξ k j t ∧
        ∑ k ∈ K, π k * ξ k j t ≤ m j t + P.meanRadius j t) →
      LinearProgramming.IsIneqPrimalFeasible A b (fun k : Col₀ ↦ π k.1) := by
    intro π hπ_nn hπ_sum hπ_bds
    refine ⟨fun r ↦ ?_, fun k ↦ hπ_nn k.1 k.2⟩
    rcases r with ⟨⟩ | ⟨⟩ | ⟨j, t⟩ | ⟨j, t⟩
    · simp only [A, discPrimalMatrix, b, Matrix.mulVec, dotProduct, Matrix.of_apply, one_mul]
      have hs : (∑ k : Col₀, π k.1) = ∑ k ∈ K, π k := Finset.sum_coe_sort K π
      rw [hs]; exact hπ_sum.ge
    · simp only [A, discPrimalMatrix, b, Matrix.mulVec, dotProduct, Matrix.of_apply, neg_mul,
        Finset.sum_neg_distrib, one_mul]
      have hs : (∑ k : Col₀, π k.1) = ∑ k ∈ K, π k := Finset.sum_coe_sort K π
      rw [hs]; linarith [hπ_sum]
    · simp only [A, discPrimalMatrix, b, Matrix.mulVec, dotProduct, Matrix.of_apply, neg_mul,
        Finset.sum_neg_distrib]
      have hs : ∑ k : Col₀, ξ k.1 j t * π k.1 = ∑ k ∈ K, π k * ξ k j t := by
        rw [← Finset.sum_coe_sort K (fun k ↦ π k * ξ k j t)]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hs]; linarith [(hπ_bds j t).2]
    · simp only [A, discPrimalMatrix, b, Matrix.mulVec, dotProduct, Matrix.of_apply]
      have hs : ∑ k : Col₀, ξ k.1 j t * π k.1 = ∑ k ∈ K, π k * ξ k j t := by
        rw [← Finset.sum_coe_sort K (fun k ↦ π k * ξ k j t)]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hs]; exact (hπ_bds j t).1
  obtain ⟨π₀, hπ₀_nn, hπ₀_sum, hπ₀_bds⟩ := hK_ne
  have hP_feas : ∃ x, LinearProgramming.IsIneqPrimalFeasible A b x :=
    ⟨fun k ↦ π₀ k.1, hP_of_pi hπ₀_nn hπ₀_sum hπ₀_bds⟩
  have hD_feas : ∃ w, LinearProgramming.IsIneqDualFeasible A c w := by
    let B : ℝ := discreteRecourseBound P
    let w : R₁ → ℝ := fun r ↦ match r with
      | Sum.inl () => 0 | Sum.inr (Sum.inl ()) => B | Sum.inr (Sum.inr _) => 0
    refine ⟨w, fun k ↦ ?_, fun r ↦ ?_⟩
    · simp only [A, discPrimalMatrix, c, discretePrimalCost, Matrix.mulVec, Matrix.transpose_apply,
        dotProduct, Matrix.of_apply]
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [Fintype.sum_unique, w, mul_zero, one_mul, neg_mul, zero_add, add_zero,
        Finset.sum_const_zero]
      have hbk := (abs_le.mp (abs_recourseValue_le_discreteRecourseBound hP hy hy_cap
        (hK_supp k.1 k.2))).2
      dsimp [B] at *; linarith
    · rcases r with ⟨⟩ | ⟨⟩ | ⟨j, t⟩ | ⟨j, t⟩
      · exact le_rfl
      · exact discreteRecourseBound_nonneg P
      · exact le_rfl
      · exact le_rfl
  obtain ⟨x_star, w₀, hx_opt, hw_opt, hgap⟩ :=
    LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible hP_feas hD_feas
  -- Reduce standard-form optimal dual solutions to a minimal-support basic feasible solution.
  let q : R₁ ⊕ Col₀ → ℝ := Sum.elim (-b) 0
  have hq_dot : ∀ u : R₁ ⊕ Col₀ → ℝ, q ⬝ᵥ u = -(b ⬝ᵥ (u ∘ Sum.inl)) := fun u ↦ by
    simp [q, dotProduct, Fintype.sum_sum_type, Finset.sum_neg_distrib]
  have hDual_of_std : ∀ {u : R₁ ⊕ Col₀ → ℝ}, M *ᵥ u = c → (∀ j, 0 ≤ u j) →
      LinearProgramming.IsIneqDualFeasible A c (u ∘ Sum.inl) ∧ -(b ⬝ᵥ w₀) ≤ q ⬝ᵥ u := by
    intro u hMu hu_nn
    have hfeas_u : LinearProgramming.IsIneqDualFeasible A c (u ∘ Sum.inl) := by
      refine ⟨fun k ↦ ?_, fun r ↦ hu_nn (Sum.inl r)⟩
      have hk := congrFun hMu k; rw [discStandardMatrix_mulVec] at hk
      change ((discPrimalMatrix K ξ)ᵀ *ᵥ (u ∘ Sum.inl)) k ≤ c k
      linarith [hu_nn (Sum.inr k)]
    exact ⟨hfeas_u, by rw [hq_dot]; exact neg_le_neg (hw_opt.2 (u ∘ Sum.inl) hfeas_u)⟩
  let OptSet : Set (R₁ ⊕ Col₀ → ℝ) := {u | M *ᵥ u = c ∧ (∀ j, 0 ≤ u j) ∧ q ⬝ᵥ u ≤ -(b ⬝ᵥ w₀)}
  let u₀ : R₁ ⊕ Col₀ → ℝ := Sum.elim w₀ (c - Aᵀ *ᵥ w₀)
  have hu₀ : u₀ ∈ OptSet :=
    ⟨funext fun k ↦ by
        rw [discStandardMatrix_mulVec]; change (Aᵀ *ᵥ w₀) k + (c k - (Aᵀ *ᵥ w₀) k) = c k; ring,
      fun j ↦ Sum.recOn j (fun r ↦ hw_opt.1.2 r) (fun k ↦ sub_nonneg.mpr (hw_opt.1.1 k)),
      by rw [hq_dot]; exact le_rfl⟩
  let supp : (R₁ ⊕ Col₀ → ℝ) → Finset (R₁ ⊕ Col₀) :=
    fun u ↦ Finset.univ.filter (fun j ↦ u j ≠ 0)
  have hex_card : ∃ n : ℕ, ∃ u ∈ OptSet, (supp u).card = n := ⟨(supp u₀).card, u₀, hu₀, rfl⟩
  obtain ⟨u_star, hu_star, hcard_star⟩ := Nat.find_spec hex_card
  have hmin_card : ∀ u ∈ OptSet, (supp u_star).card ≤ (supp u).card := fun u hu ↦ by
    rw [hcard_star]; exact Nat.find_min' hex_card ⟨u, hu, rfl⟩
  let S : Finset (R₁ ⊕ Col₀) := supp u_star
  have h_inj : Function.Injective (discRestrictedMap K ξ S) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hv_ne
    obtain ⟨j_sub, hj_sub⟩ : ∃ j : S, v j ≠ 0 := Function.ne_iff.mp hv_ne
    let j₀ : R₁ ⊕ Col₀ := j_sub.1
    have hj₀_S : j₀ ∈ S := j_sub.2
    let d : R₁ ⊕ Col₀ → ℝ := fun j ↦ if hj : j ∈ S then v ⟨j, hj⟩ else 0
    have hd_out : ∀ j, j ∉ S → d j = 0 := fun j hj ↦ by simp [d, hj]
    have hd_j₀ : d j₀ ≠ 0 := by simpa [d, j₀, hj₀_S] using hj_sub
    have hMd : M *ᵥ d = 0 := by
      have hres : discRestrictedMap K ξ S (fun j : S ↦ d j.1) = discRestrictedMap K ξ S v := by
        congr 1; ext j; simp [d, j.2]
      rw [← discRestrictedMap_eq_mulVec K ξ S hd_out, hres, hv]
    let d' : R₁ ⊕ Col₀ → ℝ :=
      if q ⬝ᵥ d < 0 then d else if 0 < q ⬝ᵥ d then -d else if d j₀ < 0 then d else -d
    have hd'_cases : d' = d ∨ d' = -d := by dsimp [d']; split_ifs <;> simp
    have hMd' : M *ᵥ d' = 0 := by
      rcases hd'_cases with hd'e | hd'e <;> rw [hd'e]
      · exact hMd
      · rw [Matrix.mulVec_neg, hMd, neg_zero]
    have hd'_out : ∀ j, j ∉ S → d' j = 0 := fun j hj ↦ by
      rcases hd'_cases with hd'e | hd'e <;> simp [hd'e, hd_out j hj]
    have hex_neg_of_q : q ⬝ᵥ d' < 0 → ∃ j, d' j < 0 := fun hq_neg ↦ by
      by_contra h_all_nn
      push Not at h_all_nn
      have hMu' : M *ᵥ (u_star + d') = c := by rw [Matrix.mulVec_add, hu_star.1, hMd', add_zero]
      have hu'_nn : ∀ j, 0 ≤ (u_star + d') j := fun j ↦ add_nonneg (hu_star.2.1 j) (h_all_nn j)
      have hlow := (hDual_of_std hMu' hu'_nn).2
      rw [dotProduct_add] at hlow; linarith [hu_star.2.2]
    have hqd'_and_neg : q ⬝ᵥ d' ≤ 0 ∧ ∃ j, d' j < 0 := by
      by_cases h1 : q ⬝ᵥ d < 0
      · have hd'_eq : d' = d := by simp [d', h1]
        have hlt : q ⬝ᵥ d' < 0 := by rwa [hd'_eq]
        exact ⟨hlt.le, hex_neg_of_q hlt⟩
      · by_cases h2 : 0 < q ⬝ᵥ d
        · have hd'_eq : d' = -d := by simp [d', h1, h2]
          have hlt : q ⬝ᵥ d' < 0 := by rw [hd'_eq, dotProduct_neg]; linarith
          exact ⟨hlt.le, hex_neg_of_q hlt⟩
        · have hq0 : q ⬝ᵥ d = 0 := by linarith
          have hd'_eq : d' = if d j₀ < 0 then d else -d := by simp [d', h1, h2]
          have hqd'0 : q ⬝ᵥ d' = 0 := by
            rcases hd'_cases with hd'e | hd'e <;> simp [hd'e, hq0]
          refine ⟨hqd'0.le, j₀, ?_⟩
          rw [hd'_eq]; split_ifs with hdj
          · exact hdj
          · push Not at hdj; simp [lt_of_le_of_ne hdj hd_j₀.symm]
    obtain ⟨hqd'_le, j_neg, hj_neg⟩ := hqd'_and_neg
    have hj_neg_S : j_neg ∈ S := by by_contra hj_not; linarith [hd'_out j_neg hj_not]
    let NegSet : Finset (R₁ ⊕ Col₀) := S.filter (fun j ↦ d' j < 0)
    have hNeg : NegSet.Nonempty := ⟨j_neg, Finset.mem_filter.mpr ⟨hj_neg_S, hj_neg⟩⟩
    obtain ⟨j_min, hj_min, ht_eq⟩ :=
      Finset.exists_mem_eq_inf' hNeg (fun j ↦ u_star j / (-d' j))
    let t_step : ℝ := NegSet.inf' hNeg (fun j ↦ u_star j / (-d' j))
    have ht_step : t_step = u_star j_min / (-d' j_min) := ht_eq
    obtain ⟨hj_min_S, hd'_min⟩ := Finset.mem_filter.mp hj_min
    have hu_min_pos : 0 < u_star j_min :=
      lt_of_le_of_ne (hu_star.2.1 j_min) (Finset.mem_filter.mp hj_min_S).2.symm
    have ht_pos : 0 < t_step := by
      rw [ht_step]; exact div_pos hu_min_pos (neg_pos.mpr hd'_min)
    let u_new : R₁ ⊕ Col₀ → ℝ := u_star + t_step • d'
    have hu_new : u_new ∈ OptSet := by
      refine ⟨?_, fun j ↦ ?_, ?_⟩
      · rw [Matrix.mulVec_add, Matrix.mulVec_smul, hu_star.1, hMd', smul_zero, add_zero]
      · change 0 ≤ u_star j + t_step * d' j
        rcases lt_or_ge (d' j) 0 with hj_lt | hj_ge
        · have hj_S : j ∈ S := by by_contra hj_not; linarith [hd'_out j hj_not]
          have hle_div : t_step ≤ u_star j / (-d' j) :=
            Finset.inf'_le (fun j' ↦ u_star j' / (-d' j')) (Finset.mem_filter.mpr ⟨hj_S, hj_lt⟩)
          have hmul_le := (le_div_iff₀ (neg_pos.mpr hj_lt)).mp hle_div
          linarith
        · exact add_nonneg (hu_star.2.1 j) (mul_nonneg ht_pos.le hj_ge)
      · have hqu_new : q ⬝ᵥ u_new = q ⬝ᵥ u_star + t_step * (q ⬝ᵥ d') := by
          rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
        linarith [hu_star.2.2, mul_nonpos_of_nonneg_of_nonpos ht_pos.le hqd'_le]
    have hsub : supp u_new ⊆ S.erase j_min := fun j hj ↦ by
      have hj_ne0 : u_new j ≠ 0 := (Finset.mem_filter.mp hj).2
      have hj_ne_min : j ≠ j_min := by
        intro hj_eq; rw [hj_eq] at hj_ne0; apply hj_ne0
        change u_star j_min + t_step * d' j_min = 0
        rw [ht_step]
        have hcancel := div_mul_cancel₀ (u_star j_min) (neg_pos.mpr hd'_min).ne'
        linarith
      have hj_S : j ∈ S := by
        by_contra hj_not
        have hu0_j : u_star j = 0 := by
          by_contra hu_ne; exact hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hu_ne⟩)
        apply hj_ne0; change u_star j + t_step * d' j = 0
        rw [hu0_j, hd'_out j hj_not, mul_zero, add_zero]
      exact Finset.mem_erase.mpr ⟨hj_ne_min, hj_S⟩
    exact (hmin_card u_new hu_new).not_gt
      ((Finset.card_le_card hsub).trans_lt (Finset.card_erase_lt_of_mem hj_min_S))
  -- Bound every coordinate of `u_star` by `validDiscreteBetaBound P K ξ`.
  have hu_star_out : ∀ j, j ∉ S → u_star j = 0 := fun j hj ↦ by
    by_contra hne; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
  have hres_star : discRestrictedMap K ξ S (fun j : S ↦ u_star j.1) = c := by
    rw [discRestrictedMap_eq_mulVec K ξ S hu_star_out, hu_star.1]
  have hu_star_le : ∀ j : R₁ ⊕ Col₀, u_star j ≤ validDiscreteBetaBound P K ξ := fun j ↦ by
    by_cases hj : j ∈ S
    · have habs := abs_le_discSubsetNorm_of_injective K ξ S h_inj
        (discreteRecourseBound_nonneg P) hres_star hc_bd ⟨j, hj⟩
      have hS_le : discSubsetNorm K ξ S ≤ ∑ S' : Finset (R₁ ⊕ Col₀), discSubsetNorm K ξ S' :=
        Finset.single_le_sum (fun S' _ ↦ discSubsetNorm_nonneg K ξ S') (Finset.mem_univ S)
      have hprod_le := mul_le_mul_of_nonneg_right hS_le (discreteRecourseBound_nonneg P)
      rw [validDiscreteBetaBound_def]; linarith [le_abs_self (u_star j)]
    · rw [hu_star_out j hj]; exact (validDiscreteBetaBound_pos P K ξ).le
  -- Extract optimal `(α, β₁, β₂)` from `w_star := u_star ∘ Sum.inl`.
  let w_star : R₁ → ℝ := u_star ∘ Sum.inl
  obtain ⟨hw_star_feas, hq_ge⟩ := hDual_of_std hu_star.1 hu_star.2.1
  have hbw_eq : b ⬝ᵥ w_star = b ⬝ᵥ w₀ := by
    have hq_le := hu_star.2.2; rw [hq_dot] at hq_le hq_ge; linarith
  let α : ℝ := w_star (Sum.inr (Sum.inl ())) - w_star (Sum.inl ())
  let β₁ : Demand → Fin T → ℝ := fun j t ↦ w_star (Sum.inr (Sum.inr (Sum.inl (j, t))))
  let β₂ : Demand → Fin T → ℝ := fun j t ↦ w_star (Sum.inr (Sum.inr (Sum.inr (j, t))))
  have hw_nn := hw_star_feas.2
  have hw_dual := hw_star_feas.1
  have hfeas_k : ∀ k ∈ K, recourseValue P y (ξ k) ≤
      α + ∑ t : Fin T, ∑ j : Demand, (β₁ j t - β₂ j t) * ξ k j t := by
    intro k hk
    have hdk := hw_dual ⟨k, hk⟩
    simp only [A, discPrimalMatrix, c, discretePrimalCost, Matrix.mulVec, Matrix.transpose_apply,
      dotProduct, Matrix.of_apply] at hdk
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type] at hdk
    simp only [Fintype.sum_unique, one_mul, neg_mul, Finset.sum_neg_distrib] at hdk
    have hcomm1 : ∑ t : Fin T, ∑ j : Demand, ξ k j t * β₁ j t =
        ∑ x : Demand × Fin T, ξ k x.1 x.2 * β₁ x.1 x.2 := by rw [Fintype.sum_prod_type_right]
    have hcomm2 : ∑ t : Fin T, ∑ j : Demand, ξ k j t * β₂ j t =
        ∑ x : Demand × Fin T, ξ k x.1 x.2 * β₂ x.1 x.2 := by rw [Fintype.sum_prod_type_right]
    have hs : ∑ t : Fin T, ∑ j : Demand, (β₁ j t - β₂ j t) * ξ k j t =
        (∑ t : Fin T, ∑ j : Demand, ξ k j t * β₁ j t) -
        (∑ t : Fin T, ∑ j : Demand, ξ k j t * β₂ j t) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    dsimp only [α, β₁, β₂] at hs hcomm1 hcomm2 ⊢; linarith [hdk, hs, hcomm1, hcomm2]
  have hobj_eq : momentDualObjective P m α β₁ β₂ = -(b ⬝ᵥ w_star) := by
    rw [momentDualObjective_def]; simp only [dotProduct, b]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [Fintype.sum_unique, one_mul, neg_mul]
    have hs1 : ∑ t : Fin T, ∑ j : Demand,
        (β₁ j t * (m j t + P.meanRadius j t) - β₂ j t * (m j t - P.meanRadius j t)) =
        (∑ t : Fin T, ∑ j : Demand, (m j t + P.meanRadius j t) * β₁ j t) -
        (∑ t : Fin T, ∑ j : Demand, (m j t - P.meanRadius j t) * β₂ j t) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hs3 : ∑ x : Demand × Fin T, (m x.1 x.2 - P.meanRadius x.1 x.2) *
          w_star (Sum.inr (Sum.inr (Sum.inr x))) =
        ∑ t : Fin T, ∑ j : Demand, (m j t - P.meanRadius j t) * β₂ j t :=
      Fintype.sum_prod_type_right _
    dsimp only [α, β₁, β₂] at hs1 hs3 ⊢
    have hsum_neg : ∑ x : Demand × Fin T, -((m x.1 x.2 + P.meanRadius x.1 x.2) *
          w_star (Sum.inr (Sum.inr (Sum.inl x)))) =
        -∑ t : Fin T, ∑ j : Demand,
          (m j t + P.meanRadius j t) * w_star (Sum.inr (Sum.inr (Sum.inl (j, t)))) := by
      rw [Finset.sum_neg_distrib, Fintype.sum_prod_type_right]
    linarith [hs1, hsum_neg, hs3]
  have hprimal_eq : -(c ⬝ᵥ x_star) = discreteWorstCaseExpectedCost P K ξ m y := by
    let π_star : Idx → ℝ := fun k ↦ if hk : k ∈ K then x_star ⟨k, hk⟩ else 0
    have hπ_nn : ∀ k ∈ K, 0 ≤ π_star k := fun k hk ↦ by
      dsimp only [π_star]; split_ifs; exact hx_opt.1.2 ⟨k, hk⟩
    have hπ_sum : ∑ k ∈ K, π_star k = 1 := by
      have ha1 := hx_opt.1.1 (Sum.inl ())
      have ha2 := hx_opt.1.1 (Sum.inr (Sum.inl ()))
      simp only [A, discPrimalMatrix, b, Matrix.mulVec, dotProduct, Matrix.of_apply, one_mul,
        neg_mul, Finset.sum_neg_distrib] at ha1 ha2
      have hseq : ∑ k ∈ K, π_star k = ∑ k : Col₀, x_star k := by
        rw [← Finset.sum_coe_sort K]; exact Finset.sum_congr rfl fun k _ ↦ by simp [π_star, k.2]
      linarith
    have hπ_bds : ∀ j t, m j t - P.meanRadius j t ≤ ∑ k ∈ K, π_star k * ξ k j t ∧
        ∑ k ∈ K, π_star k * ξ k j t ≤ m j t + P.meanRadius j t := fun j t ↦ by
      have h1 := hx_opt.1.1 (Sum.inr (Sum.inr (Sum.inl (j, t))))
      have h2 := hx_opt.1.1 (Sum.inr (Sum.inr (Sum.inr (j, t))))
      simp only [A, discPrimalMatrix, b, Matrix.mulVec, dotProduct, Matrix.of_apply, neg_mul,
        Finset.sum_neg_distrib] at h1 h2
      have hseq : ∑ k ∈ K, π_star k * ξ k j t = ∑ k : Col₀, ξ k.1 j t * x_star k := by
        rw [← Finset.sum_coe_sort K (fun k ↦ π_star k * ξ k j t)]
        exact Finset.sum_congr rfl fun k _ ↦ by simp [π_star, k.2]; ring
      rw [hseq]; exact ⟨h2, by linarith⟩
    have hval_eq : -(c ⬝ᵥ x_star) = ∑ k ∈ K, π_star k * recourseValue P y (ξ k) := by
      simp only [c, discretePrimalCost, dotProduct, neg_mul, Finset.sum_neg_distrib, neg_neg]
      rw [← Finset.sum_coe_sort K (fun k ↦ π_star k * recourseValue P y (ξ k))]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [π_star, k.2]; ring
    have hG : IsGreatest {val : ℝ | ∃ π : Idx → ℝ, (∀ k ∈ K, 0 ≤ π k) ∧ ∑ k ∈ K, π k = 1 ∧
        (∀ j t, m j t - P.meanRadius j t ≤ ∑ k ∈ K, π k * ξ k j t ∧
          ∑ k ∈ K, π k * ξ k j t ≤ m j t + P.meanRadius j t) ∧
        val = ∑ k ∈ K, π k * recourseValue P y (ξ k)} (-(c ⬝ᵥ x_star)) := by
      refine ⟨⟨π_star, hπ_nn, hπ_sum, hπ_bds, hval_eq⟩, ?_⟩
      rintro _ ⟨π', hπ'_nn, hπ'_sum, hπ'_bds, rfl⟩
      have hle := hx_opt.2 (fun k ↦ π' k.1) (hP_of_pi hπ'_nn hπ'_sum hπ'_bds)
      have hdot' : -(c ⬝ᵥ fun k : Col₀ ↦ π' k.1) =
          ∑ k ∈ K, π' k * recourseValue P y (ξ k) := by
        simp only [c, discretePrimalCost, dotProduct, neg_mul, Finset.sum_neg_distrib, neg_neg]
        rw [← Finset.sum_coe_sort K (fun k ↦ π' k * recourseValue P y (ξ k))]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      linarith
    exact hG.csSup_eq.symm
  refine ⟨α, β₁, β₂,
    fun j t ↦ ⟨hw_nn (Sum.inr (Sum.inr (Sum.inl (j, t)))),
      hu_star_le (Sum.inl (Sum.inr (Sum.inr (Sum.inl (j, t)))))⟩,
    fun j t ↦ ⟨hw_nn (Sum.inr (Sum.inr (Sum.inr (j, t)))),
      hu_star_le (Sum.inl (Sum.inr (Sum.inr (Sum.inr (j, t)))))⟩,
    hfeas_k, ?_⟩
  rw [hobj_eq, hbw_eq, ← hgap, hprimal_eq]

private lemma discrete_weak_duality {Supply Port Demand Idx : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    {P : HydrogenExpansionProgram Supply Port Demand T}
    (K : Finset Idx) (ξ : Idx → Demand → Fin T → ℝ)
    {y : Supply → Fin T → ℝ} {m : Demand → Fin T → ℝ}
    (hK_ne : ∃ π : Idx → ℝ, (∀ k ∈ K, 0 ≤ π k) ∧ ∑ k ∈ K, π k = 1 ∧
      ∀ j t, m j t - P.meanRadius j t ≤ ∑ k ∈ K, π k * ξ k j t ∧
        ∑ k ∈ K, π k * ξ k j t ≤ m j t + P.meanRadius j t)
    {α : ℝ} {β₁ β₂ : Demand → Fin T → ℝ}
    (hb1 : ∀ j t, 0 ≤ β₁ j t) (hb2 : ∀ j t, 0 ≤ β₂ j t)
    (hfeas_k : ∀ k ∈ K, recourseValue P y (ξ k) ≤
      α + ∑ t : Fin T, ∑ j : Demand, (β₁ j t - β₂ j t) * ξ k j t) :
    discreteWorstCaseExpectedCost P K ξ m y ≤ momentDualObjective P m α β₁ β₂ := by
  obtain ⟨π₀, hπ₀⟩ := hK_ne
  refine csSup_le ⟨_, ⟨π₀, hπ₀.1, hπ₀.2.1, hπ₀.2.2, rfl⟩⟩ ?_
  rintro _ ⟨π, hπ_nn, hπ_sum, hπ_bds, rfl⟩
  have h1 : ∑ k ∈ K, π k * recourseValue P y (ξ k) ≤
      ∑ k ∈ K, π k * (α + ∑ t : Fin T, ∑ j : Demand, (β₁ j t - β₂ j t) * ξ k j t) :=
    Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (hfeas_k k hk) (hπ_nn k hk)
  have h2 : ∑ k ∈ K, π k * (α + ∑ t : Fin T, ∑ j : Demand, (β₁ j t - β₂ j t) * ξ k j t) =
      α + ∑ t : Fin T, ∑ j : Demand, (β₁ j t - β₂ j t) * (∑ k ∈ K, π k * ξ k j t) := by
    simp only [mul_add, Finset.sum_add_distrib]
    have ha : ∑ k ∈ K, π k * α = α := by rw [← Finset.sum_mul, hπ_sum, one_mul]
    rw [ha]; congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have h3 : α + ∑ t : Fin T, ∑ j : Demand, (β₁ j t - β₂ j t) * (∑ k ∈ K, π k * ξ k j t) ≤
      momentDualObjective P m α β₁ β₂ := by
    rw [momentDualObjective_def]
    refine add_le_add_right (Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun j _ ↦ ?_) α
    have ha : β₁ j t * (∑ k ∈ K, π k * ξ k j t) ≤ β₁ j t * (m j t + P.meanRadius j t) :=
      mul_le_mul_of_nonneg_left (hπ_bds j t).2 (hb1 j t)
    have hb : β₂ j t * (m j t - P.meanRadius j t) ≤ β₂ j t * (∑ k ∈ K, π k * ξ k j t) :=
      mul_le_mul_of_nonneg_left (hπ_bds j t).1 (hb2 j t)
    linarith
  linarith

/-- Discrete-support single-stage MILP reformulation: over any finite discrete support `(K, ξ)`
with `K ⊆ demandSupport P` and location-based moment `unboundedLocMoment`, if the discrete
ambiguity set is nonempty for every first-stage feasible `(x, y)`, then `(x, y)` satisfies
`IsDiscreteRobustOptimal` if and only if `(x, y)` extends to an optimal solution of the linearized
single-stage program with McCormick bound `validDiscreteBetaBound P K ξ` and scenario-indexed
recourse variables `(h^k, z^k, v^k)`. -/
theorem discrete_reformulation {Supply Port Demand Idx : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] [Nonempty Port] {T : ℕ}
    {P : HydrogenExpansionProgram Supply Port Demand T} (hP : IsWellPosedProgram P)
    (K : Finset Idx) (ξ : Idx → Demand → Fin T → ℝ)
    (hK_supp : ∀ k ∈ K, ξ k ∈ demandSupport P)
    (barMu : Demand → Fin T → ℝ) (lamL : Supply → Demand → ℝ)
    (h_ne : ∀ x y, IsFirstStageFeasible P x y →
      ∃ π : Idx → ℝ, (∀ k ∈ K, 0 ≤ π k) ∧ ∑ k ∈ K, π k = 1 ∧
        ∀ j t, unboundedLocMoment barMu lamL x j t - P.meanRadius j t ≤
            ∑ k ∈ K, π k * ξ k j t ∧
          ∑ k ∈ K, π k * ξ k j t ≤
            unboundedLocMoment barMu lamL x j t + P.meanRadius j t)
    (x y : Supply → Fin T → ℝ) :
    IsDiscreteRobustOptimal P K ξ (fun x _ ↦ unboundedLocMoment barMu lamL x) x y ↔
      ∃ α : ℝ, ∃ β₁ β₂ : Demand → Fin T → ℝ, ∃ Φ₁ Φ₂ : Supply → Demand → Fin T → ℝ,
      ∃ h : Idx → Supply → Fin T → ℝ,
      ∃ z : Idx → NetworkNode Supply Port Demand → NetworkNode Supply Port Demand → Fin T → ℝ,
      ∃ v : Idx → Port → Fin T → ℝ,
        IsFirstStageFeasible P x y ∧
        (∀ j t, 0 ≤ β₁ j t ∧ β₁ j t ≤ validDiscreteBetaBound P K ξ) ∧
        (∀ j t, 0 ≤ β₂ j t ∧ β₂ j t ≤ validDiscreteBetaBound P K ξ) ∧
        IsMcCormickFeasible (validDiscreteBetaBoundFn P K ξ) (validDiscreteBetaBoundFn P K ξ)
          x β₁ β₂ Φ₁ Φ₂ ∧
        IsDiscreteRecourseFeasible P K ξ y α β₁ β₂ h z v ∧
        ∀ x' y' α' β₁' β₂' Φ₁' Φ₂' h' z' v',
          IsFirstStageFeasible P x' y' →
          (∀ j t, 0 ≤ β₁' j t ∧ β₁' j t ≤ validDiscreteBetaBound P K ξ) →
          (∀ j t, 0 ≤ β₂' j t ∧ β₂' j t ≤ validDiscreteBetaBound P K ξ) →
          IsMcCormickFeasible (validDiscreteBetaBoundFn P K ξ) (validDiscreteBetaBoundFn P K ξ)
            x' β₁' β₂' Φ₁' Φ₂' →
          IsDiscreteRecourseFeasible P K ξ y' α' β₁' β₂' h' z' v' →
          locationReformulationObj P barMu lamL x y α β₁ β₂ Φ₁ Φ₂ ≤
            locationReformulationObj P barMu lamL x' y' α' β₁' β₂' Φ₁' Φ₂' := by
  have hy_cap_of_feas : ∀ {x₀ y₀ : Supply → Fin T → ℝ}, IsFirstStageFeasible P x₀ y₀ →
      ∀ i t, y₀ i t ≤ max 0 (P.capLimit i t) := fun hfeas i t ↦
    (hfeas.y_le_capLimit hP.capLimit_nonneg i t).trans (le_max_right _ _)
  have hξ_nn : ∀ k ∈ K, ∀ j t, 0 ≤ ξ k j t :=
    fun k hk j t ↦ (hP.demandLow_nonneg j t).trans (mem_demandSupport_iff.mp (hK_supp k hk) j t).1
  have hrec_eqv : ∀ {y₀ : Supply → Fin T → ℝ}, (∀ i t, 0 ≤ y₀ i t) →
      ∀ {α₀ : ℝ} {β₁₀ β₂₀ : Demand → Fin T → ℝ},
      (∃ h z v, IsDiscreteRecourseFeasible P K ξ y₀ α₀ β₁₀ β₂₀ h z v) ↔
        ∀ k ∈ K, recourseValue P y₀ (ξ k) ≤
          α₀ + ∑ t : Fin T, ∑ j : Demand, (β₁₀ j t - β₂₀ j t) * ξ k j t := by
    intro y₀ hy₀ α₀ β₁₀ β₂₀
    constructor
    · rintro ⟨h, z, v, hrec⟩ k hk
      obtain ⟨hf, hle⟩ := hrec k hk
      exact (recourseValue_le_of_feasible P hf).trans hle
    · intro hcut
      have hex : ∀ k : Idx, ∃ q : SubproblemFlowTuple Supply Port Demand T,
          k ∈ K → IsSubproblemFeasible y₀ (ξ k) q.1 q.2.1 q.2.2 ∧
            subproblemObj P (ξ k) q.1 q.2.1 q.2.2 ≤
              α₀ + ∑ t : Fin T, ∑ j : Demand, (β₁₀ j t - β₂₀ j t) * ξ k j t := fun k ↦ by
        by_cases hk : k ∈ K
        · obtain ⟨h_k, z_k, v_k, hf_k, heq_k⟩ :=
            exists_feasible_recourseValue_eq P hy₀ (hξ_nn k hk)
          exact ⟨(h_k, z_k, v_k), fun _ ↦ ⟨hf_k, heq_k.le.trans (hcut k hk)⟩⟩
        · exact ⟨(0, 0, 0), fun hk' ↦ absurd hk' hk⟩
      choose q hq using hex
      exact ⟨fun k ↦ (q k).1, fun k ↦ (q k).2.1, fun k ↦ (q k).2.2, fun k hk ↦ hq k hk⟩
  constructor
  · rintro ⟨hfeas, hopt⟩
    obtain ⟨α, β₁, β₂, hb1, hb2, hfeas_k, heq⟩ :=
      exists_discreteOptimalDual_le_validDiscreteBetaBound hP K ξ hK_supp
        hfeas.y_nonneg (hy_cap_of_feas hfeas) (h_ne x y hfeas)
    obtain ⟨h, z, v, hrec⟩ := (hrec_eqv hfeas.y_nonneg).mpr hfeas_k
    have hmc0 := exists_isMcCormickFeasible_eq (βbar₁ := validDiscreteBetaBoundFn P K ξ)
      (βbar₂ := validDiscreteBetaBoundFn P K ξ) hfeas.x_isBinary
      (fun j t ↦ (hb1 j t).1) (fun j t ↦ (hb1 j t).2)
      (fun j t ↦ (hb2 j t).1) (fun j t ↦ (hb2 j t).2)
    refine ⟨α, β₁, β₂, (fun i j t ↦ x i t * β₁ j t), (fun i j t ↦ x i t * β₂ j t),
      h, z, v, hfeas, hb1, hb2, hmc0, hrec,
      fun x' y' α' β₁' β₂' Φ₁' Φ₂' h' z' v' hfeas' hb1' hb2' hmc' hrec' ↦ ?_⟩
    rw [locationReformulationObj_eq_momentDualObjective P barMu lamL hfeas.x_isBinary hmc0,
      locationReformulationObj_eq_momentDualObjective P barMu lamL hfeas'.x_isBinary hmc', heq]
    have hcut' : ∀ k ∈ K, recourseValue P y' (ξ k) ≤
        α' + ∑ t : Fin T, ∑ j : Demand, (β₁' j t - β₂' j t) * ξ k j t :=
      (hrec_eqv hfeas'.y_nonneg).mp ⟨h', z', v', hrec'⟩
    have hweak' := discrete_weak_duality K ξ (h_ne x' y' hfeas')
      (fun j t ↦ (hb1' j t).1) (fun j t ↦ (hb2' j t).1) hcut'
    have hro := hopt x' y' hfeas'
    rw [discreteRobustObjective, discreteRobustObjective] at hro
    linarith
  · rintro ⟨α, β₁, β₂, Φ₁, Φ₂, h, z, v, hfeas, hb1, hb2, hmc, hrec, hopt⟩
    refine ⟨hfeas, fun x' y' hfeas' ↦ ?_⟩
    obtain ⟨α', β₁', β₂', hb1', hb2', hfeas_k', heq'⟩ :=
      exists_discreteOptimalDual_le_validDiscreteBetaBound hP K ξ hK_supp
        hfeas'.y_nonneg (hy_cap_of_feas hfeas') (h_ne x' y' hfeas')
    obtain ⟨h', z', v', hrec'⟩ := (hrec_eqv hfeas'.y_nonneg).mpr hfeas_k'
    have hmc' := exists_isMcCormickFeasible_eq (βbar₁ := validDiscreteBetaBoundFn P K ξ)
      (βbar₂ := validDiscreteBetaBoundFn P K ξ) hfeas'.x_isBinary
      (fun j t ↦ (hb1' j t).1) (fun j t ↦ (hb1' j t).2)
      (fun j t ↦ (hb2' j t).1) (fun j t ↦ (hb2' j t).2)
    have hopt' := hopt x' y' α' β₁' β₂' (fun i j t ↦ x' i t * β₁' j t)
      (fun i j t ↦ x' i t * β₂' j t) h' z' v' hfeas' hb1' hb2' hmc' hrec'
    rw [locationReformulationObj_eq_momentDualObjective P barMu lamL hfeas.x_isBinary hmc,
      locationReformulationObj_eq_momentDualObjective P barMu lamL hfeas'.x_isBinary hmc', heq']
      at hopt'
    have hcut : ∀ k ∈ K, recourseValue P y (ξ k) ≤
        α + ∑ t : Fin T, ∑ j : Demand, (β₁ j t - β₂ j t) * ξ k j t :=
      (hrec_eqv hfeas.y_nonneg).mp ⟨h, z, v, hrec⟩
    have hweak := discrete_weak_duality K ξ (h_ne x y hfeas)
      (fun j t ↦ (hb1 j t).1) (fun j t ↦ (hb2 j t).1) hcut
    rw [discreteRobustObjective, discreteRobustObjective]
    linarith

/-- Unindexed vs. scenario-indexed operational flow counterexample: on a well-posed single-supply,
single-port, single-demand, single-period network (`T = 1`) with two distinct scenarios `ξ 0 = 1`
and `ξ 1 = 2`, requiring a single unindexed operational flow tuple `(h, z, v)` to satisfy
`IsSubproblemFeasible y (ξ k) h z v` simultaneously for `k = 0, 1` is impossible (`1 = 2`), whereas
scenario-indexed flows `(h k, z k, v k)` are feasible. -/
theorem master_cut_unindexed_flow_counterexample :
    ∃ (P : HydrogenExpansionProgram Unit Unit Unit 1)
      (ξ : Fin 2 → Unit → Fin 1 → ℝ) (y : Unit → Fin 1 → ℝ),
      IsWellPosedProgram P ∧ (∀ k, ξ k ∈ demandSupport P) ∧ (∀ i t, 0 ≤ y i t) ∧
      (¬ ∃ (h : Unit → Fin 1 → ℝ)
        (z : NetworkNode Unit Unit Unit → NetworkNode Unit Unit Unit → Fin 1 → ℝ)
        (v : Unit → Fin 1 → ℝ),
          ∀ k : Fin 2, IsSubproblemFeasible y (ξ k) h z v) ∧
      (∃ (h : Fin 2 → Unit → Fin 1 → ℝ)
        (z : Fin 2 → NetworkNode Unit Unit Unit → NetworkNode Unit Unit Unit → Fin 1 → ℝ)
        (v : Fin 2 → Unit → Fin 1 → ℝ),
          ∀ k : Fin 2, IsSubproblemFeasible y (ξ k) (h k) (z k) (v k)) := by
  let P : HydrogenExpansionProgram Unit Unit Unit 1 :=
    { setupCost := 0, varCapCost := 0, capLimit := fun _ _ ↦ 2,
      prodCost := fun _ _ ↦ 1, importCost := fun _ _ ↦ 2, transCost := 0,
      revenue := 0, demandLow := fun _ _ ↦ 1, demandHigh := fun _ _ ↦ 2,
      meanRadius := fun _ _ ↦ 0 }
  let ξ : Fin 2 → Unit → Fin 1 → ℝ := fun k _ _ ↦ if k = 0 then 1 else 2
  refine ⟨P, ξ, 0, isWellPosedProgram_iff.mpr
    ⟨fun _ _ ↦ by norm_num, fun _ _ ↦ by norm_num, fun _ _ ↦ by norm_num, fun _ _ ↦ by norm_num⟩,
    fun k ↦ mem_demandSupport_iff.mpr fun _ _ ↦ by fin_cases k <;> norm_num [P, ξ],
    fun _ _ ↦ le_rfl, ?_, ?_⟩
  · rintro ⟨h, z, v, hfeas⟩
    have h0 := (isSubproblemFeasible_iff.mp (hfeas 0)).2.2.2.1 () 0
    have h1 := (isSubproblemFeasible_iff.mp (hfeas 1)).2.2.2.1 () 0
    simp only [ξ, Fin.isValue, ↓reduceIte, Fin.reduceEq] at h0 h1
    linarith
  · have h_rec : ∀ k : Fin 2, ∃ (ht : Unit → Fin 1 → ℝ)
        (zt : NetworkNode Unit Unit Unit → NetworkNode Unit Unit Unit → Fin 1 → ℝ)
        (vt : Unit → Fin 1 → ℝ), IsSubproblemFeasible 0 (ξ k) ht zt vt := fun k ↦
      exists_isSubproblemFeasible (fun _ _ ↦ le_rfl) (fun _ _ ↦ by fin_cases k <;> norm_num [ξ])
    choose h z v hfeas using h_rec
    exact ⟨h, z, v, hfeas⟩

/-- Full-node-sum vs. bipartite flow-conservation counterexample: on a well-posed single-node
network with `recourseValue P y ξ = 4`, summing flow conservation over all `NetworkNode` vertices
instead of bipartite supply/port-to-demand arcs allows a demand-node self-loop `z (demandNode ())
(demandNode ()) = 1` with `h = 0`, `v = 0`, and `subproblemObj P ξ h z v = 0 < 4`. -/
theorem discrete_literal_node_sum_counterexample :
    ∃ (P : HydrogenExpansionProgram Unit Unit Unit 1)
      (y : Unit → Fin 1 → ℝ) (ξ : Unit → Fin 1 → ℝ)
      (h : Unit → Fin 1 → ℝ)
      (z : NetworkNode Unit Unit Unit → NetworkNode Unit Unit Unit → Fin 1 → ℝ)
      (v : Unit → Fin 1 → ℝ),
      IsWellPosedProgram P ∧ IsFirstStageFeasible P 0 y ∧ ξ ∈ demandSupport P ∧
      recourseValue P y ξ = 4 ∧
      (∀ i t, h i t ≤ cumCapacity y i t) ∧
      (∀ i t, h i t = ∑ w : NetworkNode Unit Unit Unit, z (supplyNode i) w t) ∧
      (∀ p t, v p t = ∑ w : NetworkNode Unit Unit Unit, z (portNode p) w t) ∧
      (∀ j t, ∑ u : NetworkNode Unit Unit Unit, z u (demandNode j) t = ξ j t) ∧
      (∀ i t, 0 ≤ h i t) ∧ (∀ u w t, 0 ≤ z u w t) ∧ (∀ p t, 0 ≤ v p t) ∧
      subproblemObj P ξ h z v = 0 ∧
      subproblemObj P ξ h z v < recourseValue P y ξ := by
  let P : HydrogenExpansionProgram Unit Unit Unit 1 :=
    { setupCost := 0, varCapCost := 0, capLimit := fun _ _ ↦ 1,
      prodCost := fun _ _ ↦ 2, importCost := fun _ _ ↦ 3, transCost := fun _ _ _ ↦ 1,
      revenue := 0, demandLow := fun _ _ ↦ 1, demandHigh := fun _ _ ↦ 1,
      meanRadius := 0 }
  let y : Unit → Fin 1 → ℝ := 0
  let ξ : Unit → Fin 1 → ℝ := fun _ _ ↦ 1
  let z : NetworkNode Unit Unit Unit → NetworkNode Unit Unit Unit → Fin 1 → ℝ :=
    fun u w _ ↦ match u, w with
      | Sum.inr (Sum.inr ()), Sum.inr (Sum.inr ()) => 1
      | _, _ => 0
  have hP : IsWellPosedProgram P := isWellPosedProgram_iff.mpr
    ⟨fun _ _ ↦ by norm_num, fun _ _ ↦ by norm_num, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl⟩
  have hfs : IsFirstStageFeasible P 0 y := isFirstStageFeasible_iff.mpr
    ⟨fun _ _ ↦ by simp [y], fun _ t ht ↦ absurd ht (by omega),
      fun _ _ ↦ Optimization.isBinary_zero, fun _ _ ↦ le_rfl⟩
  have hsupp : ξ ∈ demandSupport P := mem_demandSupport_iff.mpr fun _ _ ↦ ⟨le_rfl, le_rfl⟩
  have hrec : recourseValue P y ξ = 4 := by
    refine le_antisymm ?_ ?_
    · let zp : NetworkNode Unit Unit Unit → NetworkNode Unit Unit Unit → Fin 1 → ℝ :=
        fun u w _ ↦ match u, w with
          | Sum.inr (Sum.inl ()), Sum.inr (Sum.inr ()) => 1
          | _, _ => 0
      have hfp : IsSubproblemFeasible y ξ 0 zp (fun _ _ ↦ 1) := isSubproblemFeasible_iff.mpr
        ⟨fun _ _ ↦ by rw [cumCapacity_def]; simp [y],
          fun _ _ ↦ by simp [supplyNode_def, demandNode_def, zp],
          fun _ _ ↦ by simp [portNode_def, demandNode_def, zp],
          fun _ _ ↦ by simp [supplyNode_def, portNode_def, demandNode_def, zp, ξ],
          fun _ _ ↦ le_rfl, fun u w _ ↦ by
            rcases u with ⟨⟩ | (⟨⟩ | ⟨⟩) <;> rcases w with ⟨⟩ | (⟨⟩ | ⟨⟩) <;> norm_num [zp],
          fun _ _ ↦ by norm_num⟩
      have hle := recourseValue_le_of_feasible P hfp
      rw [subproblemObj_def] at hle
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
        P, Pi.zero_apply, mul_zero, zero_add, supplyNode_def, portNode_def, demandNode_def, zp,
        ξ] at hle
      norm_num at hle
      exact hle
    · rw [le_recourseValue_iff P (y := y) (ξ := ξ) (fun _ _ ↦ le_rfl)
        (fun _ _ ↦ by norm_num [ξ])]
      intro h' z' v' hf'
      rcases isSubproblemFeasible_iff.mp hf' with ⟨hf1, hf2, hf3, hf4, hf5, _, _⟩
      have hc1 : h' () 0 ≤ 0 := by
        have h1 := hf1 () 0; rw [cumCapacity_def] at h1; simpa [y] using h1
      have hh0 : h' () 0 = 0 := le_antisymm hc1 (hf5 () 0)
      have hc2 : h' () 0 = z' (supplyNode ()) (demandNode ()) 0 := by
        simpa using hf2 () 0
      have hc3 : v' () 0 = z' (portNode ()) (demandNode ()) 0 := by
        simpa using hf3 () 0
      have hc4 : z' (supplyNode ()) (demandNode ()) 0 +
          z' (portNode ()) (demandNode ()) 0 = 1 := by
        simpa [ξ] using hf4 () 0
      rw [subproblemObj_def]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
        P, Pi.zero_apply, zero_mul, sub_zero]
      linarith
  have hobj : subproblemObj P ξ 0 z 0 = 0 := by
    rw [subproblemObj_def]
    simp [P, z, supplyNode_def, portNode_def, demandNode_def]
  refine ⟨P, y, ξ, 0, z, 0, hP, hfs, hsupp, hrec,
    fun _ _ ↦ by rw [cumCapacity_def]; simp [y],
    fun _ _ ↦ by
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp [supplyNode_def, z],
    fun _ _ ↦ by
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp [portNode_def, z],
    fun _ _ ↦ by
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp [demandNode_def, z, ξ],
    fun _ _ ↦ le_rfl,
    fun u w _ ↦ by
      rcases u with ⟨⟩ | (⟨⟩ | ⟨⟩) <;> rcases w with ⟨⟩ | (⟨⟩ | ⟨⟩) <;> norm_num [z],
    fun _ _ ↦ le_rfl,
    hobj, by linarith⟩

/-- **Sharpness counterexample showing continuous `validBetaBound P` does not bound discrete dual
multipliers on general `K ⊆ demandSupport P`**:
On a 1-supply, 1-port, 2-demand, 1-period network (`validBetaBound P 0 = 4`), take 3 discrete
scenarios `K = {ξ⁰ = (0, 0), ξ¹ = (1, 0), ξ² = (1/2, 1/20)}` and moment `m = (1/2, 1/40)` with
`ε = 0`. Although `(x, y) = (1, 1/2)` is first-stage feasible with `m` uniquely attained at
`π = (1/4, 1/4, 1/2)` and `recourseValue` Lipschitz in `ℓ₁`, ANY optimal discrete dual multiplier
has `β₂ 1 0 ≥ 8 > 4 = validBetaBound P 0`. -/
theorem discrete_validBetaBound_sharpness_counterexample :
    ∃ (P : HydrogenExpansionProgram Unit Unit (Fin 2) 1)
      (ξ : Fin 3 → Fin 2 → Fin 1 → ℝ) (y : Unit → Fin 1 → ℝ) (m : Fin 2 → Fin 1 → ℝ),
      IsWellPosedProgram P ∧ (∀ k, ξ k ∈ demandSupport P) ∧ (∀ i t, 0 ≤ y i t) ∧
      (∃ π : Fin 3 → ℝ, (∀ k, 0 ≤ π k) ∧ ∑ k : Fin 3, π k = 1 ∧
        ∀ j t, m j t - P.meanRadius j t ≤ ∑ k : Fin 3, π k * ξ k j t ∧
          ∑ k : Fin 3, π k * ξ k j t ≤ m j t + P.meanRadius j t) ∧
      (∀ α : ℝ, ∀ β₁ β₂ : Fin 2 → Fin 1 → ℝ,
        (∀ j t, 0 ≤ β₁ j t) → (∀ j t, 0 ≤ β₂ j t) →
        (∀ k : Fin 3, recourseValue P y (ξ k) ≤
          α + ∑ t : Fin 1, ∑ j : Fin 2, (β₁ j t - β₂ j t) * ξ k j t) →
        momentDualObjective P m α β₁ β₂ =
          discreteWorstCaseExpectedCost P Finset.univ ξ m y →
        validBetaBound P 0 < β₂ 1 0) := by
  let P : HydrogenExpansionProgram Unit Unit (Fin 2) 1 :=
    { setupCost := 0, varCapCost := 0, capLimit := fun _ _ ↦ 1,
      prodCost := 0, importCost := fun _ _ ↦ 2, transCost := 0,
      revenue := fun j _ ↦ if j = 0 then 1 else 0,
      demandLow := 0, demandHigh := fun _ _ ↦ 1, meanRadius := 0 }
  let ξ : Fin 3 → Fin 2 → Fin 1 → ℝ := fun k j _ ↦
    match k, j with
    | 0, 0 => 0 | 0, 1 => 0
    | 1, 0 => 1 | 1, 1 => 0
    | 2, 0 => 1 / 2 | 2, 1 => 1 / 20
  let y : Unit → Fin 1 → ℝ := fun _ _ ↦ 1 / 2
  let m : Fin 2 → Fin 1 → ℝ := fun j _ ↦ if j = 0 then 1 / 2 else 1 / 40
  have hP : IsWellPosedProgram P := isWellPosedProgram_iff.mpr
    ⟨fun _ _ ↦ by norm_num, fun _ _ ↦ le_rfl, fun j _ ↦ by fin_cases j <;> norm_num [P],
      fun _ _ ↦ le_rfl⟩
  have hsupp : ∀ k, ξ k ∈ demandSupport P := fun k ↦ mem_demandSupport_iff.mpr fun j _ ↦ by
    fin_cases k <;> fin_cases j <;> norm_num [P, ξ]
  have hy : ∀ i t, 0 ≤ y i t := fun _ _ ↦ by norm_num [y]
  let π₀ : Fin 3 → ℝ := fun k ↦ if k = 2 then 1 / 2 else 1 / 4
  have hπ₀ : (∀ k, 0 ≤ π₀ k) ∧ ∑ k : Fin 3, π₀ k = 1 ∧
      ∀ j t, m j t - P.meanRadius j t ≤ ∑ k : Fin 3, π₀ k * ξ k j t ∧
        ∑ k : Fin 3, π₀ k * ξ k j t ≤ m j t + P.meanRadius j t := by
    refine ⟨fun k ↦ by fin_cases k <;> norm_num [π₀], by norm_num [Fin.sum_univ_three, π₀],
      fun j t ↦ ?_⟩
    fin_cases j <;> fin_cases t <;> norm_num [Fin.sum_univ_three, P, m, π₀, ξ]
  have hrec0 : recourseValue P y (ξ 0) = 0 := by
    refine le_antisymm ?_ ?_
    · have hf : IsSubproblemFeasible y (ξ 0) (0 : Unit → Fin 1 → ℝ)
          (0 : NetworkNode Unit Unit (Fin 2) → NetworkNode Unit Unit (Fin 2) → Fin 1 → ℝ)
          (0 : Unit → Fin 1 → ℝ) := isSubproblemFeasible_iff.mpr
        ⟨fun _ _ ↦ by rw [cumCapacity_def]; simp [y],
          fun _ _ ↦ by simp, fun _ _ ↦ by simp,
          fun j _ ↦ by fin_cases j <;> simp [ξ], fun _ _ ↦ le_rfl, fun _ _ _ ↦ le_rfl,
          fun _ _ ↦ le_rfl⟩
      have hle := recourseValue_le_of_feasible P hf
      rw [subproblemObj_def] at hle
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
        Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add, P, ξ,
        Fin.sum_univ_two] at hle
      norm_num at hle
      exact hle
    · rw [le_recourseValue_iff P hy (fun j t ↦ (mem_demandSupport_iff.mp (hsupp 0) j t).1)]
      intro h z v hf
      have hv_nn := (isSubproblemFeasible_iff.mp hf).2.2.2.2.2.2 () 0
      rw [subproblemObj_def]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
        P, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add, ξ,
        Fin.sum_univ_two]
      linarith
  have hrec1 : recourseValue P y (ξ 1) = 0 := by
    refine le_antisymm ?_ ?_
    · let z : NetworkNode Unit Unit (Fin 2) → NetworkNode Unit Unit (Fin 2) → Fin 1 → ℝ :=
        fun u w _ ↦ match u, w with
          | Sum.inl (), Sum.inr (Sum.inr 0) => 1 / 2
          | Sum.inr (Sum.inl ()), Sum.inr (Sum.inr 0) => 1 / 2
          | _, _ => 0
      have hf : IsSubproblemFeasible y (ξ 1) (fun _ _ ↦ 1 / 2) z (fun _ _ ↦ 1 / 2) :=
        isSubproblemFeasible_iff.mpr
        ⟨fun _ _ ↦ by rw [cumCapacity_def]; norm_num [y],
          fun _ _ ↦ by simp_rw [supplyNode_def, demandNode_def]; simp [z, Fin.sum_univ_two],
          fun _ _ ↦ by simp_rw [portNode_def, demandNode_def]; simp [z, Fin.sum_univ_two],
          fun j _ ↦ by
            simp_rw [supplyNode_def, portNode_def, demandNode_def]
            fin_cases j <;> norm_num [z, ξ],
          fun _ _ ↦ by norm_num, fun u w _ ↦ by
            rcases u with ⟨⟩ | (⟨⟩ | a) <;> rcases w with ⟨⟩ | (⟨⟩ | b) <;>
              first | exact le_rfl | fin_cases b <;> norm_num [z],
          fun _ _ ↦ by norm_num⟩
      have hle := recourseValue_le_of_feasible P hf
      rw [subproblemObj_def] at hle
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
        P, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, Fin.sum_univ_two,
        ↓reduceIte, one_mul, Fin.reduceEq, sub_zero, ξ] at hle
      norm_num at hle
      exact hle
    · rw [le_recourseValue_iff P hy (fun j t ↦ (mem_demandSupport_iff.mp (hsupp 1) j t).1)]
      intro h z v hf
      rcases isSubproblemFeasible_iff.mp hf with ⟨hf1, hf2, hf3, hf4, _, hf6, _⟩
      have hc1 : h () 0 ≤ 1 / 2 := by
        have h1 := hf1 () 0
        rw [cumCapacity_def] at h1
        simpa [y] using h1
      have hc2 : h () 0 =
          z (supplyNode ()) (demandNode 0) 0 + z (supplyNode ()) (demandNode 1) 0 := by
        simpa [Fin.sum_univ_two] using hf2 () 0
      have hc3 : v () 0 =
          z (portNode ()) (demandNode 0) 0 + z (portNode ()) (demandNode 1) 0 := by
        simpa [Fin.sum_univ_two] using hf3 () 0
      have hc40 : z (supplyNode ()) (demandNode 0) 0 + z (portNode ()) (demandNode 0) 0 = 1 := by
        simpa [ξ] using hf4 0 0
      rw [subproblemObj_def]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
        P, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, Fin.sum_univ_two,
        ↓reduceIte, one_mul, Fin.reduceEq, sub_zero, ξ, mul_zero]
      linarith [hf6 (supplyNode ()) (demandNode 1) 0, hf6 (portNode ()) (demandNode 1) 0]
  have hrec2 : recourseValue P y (ξ 2) = -(2 / 5) := by
    refine le_antisymm ?_ ?_
    · let z : NetworkNode Unit Unit (Fin 2) → NetworkNode Unit Unit (Fin 2) → Fin 1 → ℝ :=
        fun u w _ ↦ match u, w with
          | Sum.inl (), Sum.inr (Sum.inr 0) => 1 / 2
          | Sum.inr (Sum.inl ()), Sum.inr (Sum.inr 1) => 1 / 20
          | _, _ => 0
      have hf : IsSubproblemFeasible y (ξ 2) (fun _ _ ↦ 1 / 2) z (fun _ _ ↦ 1 / 20) :=
        isSubproblemFeasible_iff.mpr
        ⟨fun _ _ ↦ by rw [cumCapacity_def]; norm_num [y],
          fun _ _ ↦ by simp_rw [supplyNode_def, demandNode_def]; simp [z, Fin.sum_univ_two],
          fun _ _ ↦ by simp_rw [portNode_def, demandNode_def]; simp [z, Fin.sum_univ_two],
          fun j _ ↦ by
            simp_rw [supplyNode_def, portNode_def, demandNode_def]
            fin_cases j <;> norm_num [z, ξ],
          fun _ _ ↦ by norm_num, fun u w _ ↦ by
            rcases u with ⟨⟩ | (⟨⟩ | a) <;> rcases w with ⟨⟩ | (⟨⟩ | b) <;>
              first | exact le_rfl | fin_cases b <;> norm_num [z],
          fun _ _ ↦ by norm_num⟩
      have hle := recourseValue_le_of_feasible P hf
      rw [subproblemObj_def] at hle
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
        P, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, Fin.sum_univ_two,
        ↓reduceIte, one_mul, Fin.reduceEq, sub_zero, ξ] at hle
      norm_num at hle
      exact hle
    · rw [le_recourseValue_iff P hy (fun j t ↦ (mem_demandSupport_iff.mp (hsupp 2) j t).1)]
      intro h z v hf
      rcases isSubproblemFeasible_iff.mp hf with ⟨hf1, hf2, hf3, hf4, _, hf6, hf7⟩
      have hv_nn := hf7 () 0
      have hc3 : v () 0 =
          z (portNode ()) (demandNode 0) 0 + z (portNode ()) (demandNode 1) 0 := by
        simpa [Fin.sum_univ_two] using hf3 () 0
      have hc41 : z (supplyNode ()) (demandNode 1) 0 +
          z (portNode ()) (demandNode 1) 0 = 1 / 20 := by
        simpa [ξ] using hf4 1 0
      have hc1 : h () 0 ≤ 1 / 2 := by
        have h1 := hf1 () 0; rw [cumCapacity_def] at h1; simpa [y] using h1
      have hc2 : h () 0 =
          z (supplyNode ()) (demandNode 0) 0 + z (supplyNode ()) (demandNode 1) 0 := by
        simpa [Fin.sum_univ_two] using hf2 () 0
      have hc40 : z (supplyNode ()) (demandNode 0) 0 +
          z (portNode ()) (demandNode 0) 0 = 1 / 2 := by simpa [ξ] using hf4 0 0
      rw [subproblemObj_def]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
        P, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, Fin.sum_univ_two,
        ↓reduceIte, one_mul, Fin.reduceEq, sub_zero, ξ]
      linarith [hf6 (supplyNode ()) (demandNode 0) 0, hf6 (supplyNode ()) (demandNode 1) 0,
        hf6 (portNode ()) (demandNode 0) 0, hf6 (portNode ()) (demandNode 1) 0]
  have hbound_val : validBetaBound P 0 = 4 := by
    rw [validBetaBound_def, periodLipConst_def]
    simp only [P, Finset.univ_unique, Fin.isValue, Pi.zero_apply, abs_zero,
      Finset.sum_const_zero, add_zero, zero_add]
    have hsum2 : ∑ x ∈ ({PUnit.unit} : Finset Unit), |(2 : ℝ)| = 2 := by simp
    have hsum1 : ∑ j : Fin 2, |(if j = (0 : Fin 2) then (1 : ℝ) else 0)| = 1 := by
      simp [Fin.sum_univ_two]
    rw [hsum2, hsum1]; norm_num
  refine ⟨P, ξ, y, m, hP, hsupp, hy, ⟨π₀, hπ₀⟩, fun α β₁ β₂ hb1 hb2 hfeas heq ↦ ?_⟩
  have hw_ge : -(1 / 5 : ℝ) ≤ discreteWorstCaseExpectedCost P Finset.univ ξ m y := by
    refine le_csSup ⟨0, ?_⟩ ⟨π₀, fun k _ ↦ hπ₀.1 k, hπ₀.2.1, hπ₀.2.2, ?_⟩
    · rintro _ ⟨π', hπ'_nn, _, _, rfl⟩
      refine Finset.sum_nonpos fun k hk ↦ mul_nonpos_of_nonneg_of_nonpos (hπ'_nn k hk) ?_
      fin_cases k
      · exact hrec0.le
      · exact hrec1.le
      · change recourseValue P y (ξ 2) ≤ 0; rw [hrec2]; norm_num
    · rw [Fin.sum_univ_three, hrec0, hrec1, hrec2]; norm_num [π₀]
  have hw_le : discreteWorstCaseExpectedCost P Finset.univ ξ m y ≤ -(1 / 5 : ℝ) := by
    refine csSup_le ⟨_, ⟨π₀, fun k _ ↦ hπ₀.1 k, hπ₀.2.1, hπ₀.2.2, rfl⟩⟩ ?_
    rintro _ ⟨π', hπ'_nn, hπ'_sum, hπ'_bds, rfl⟩
    have h0 := (hπ'_bds 0 0); have h1 := (hπ'_bds 1 0)
    simp only [P, m, ξ, Fin.isValue, ↓reduceIte, Fin.sum_univ_three] at h0 h1
    norm_num at h1
    have hp2 : π' 2 = 1 / 2 := by linarith [h1.1, h1.2]
    rw [Fin.sum_univ_three, hrec0, hrec1, hrec2, hp2]
    linarith [hπ'_nn 0 (Finset.mem_univ 0), hπ'_nn 1 (Finset.mem_univ 1)]
  have hwc_eq : discreteWorstCaseExpectedCost P Finset.univ ξ m y = -(1 / 5 : ℝ) :=
    le_antisymm hw_le hw_ge
  have hk0 := hfeas 0; have hk1 := hfeas 1
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
    Fin.sum_univ_two, ξ, mul_zero, add_zero, hrec0, hrec1] at hk0 hk1
  rw [momentDualObjective_def, hwc_eq] at heq
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
    Fin.sum_univ_two, P, m, ↓reduceIte, Fin.reduceEq] at heq
  norm_num at hk1 heq; rw [hbound_val]; linarith [hb1 0 0, hb2 0 0, hb1 1 0, hb2 1 0]

end Papers.arxiv_2501_03744
