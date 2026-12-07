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

public import Papers.arxiv_2501_03744.Reformulations

/-!
# Classical and Accelerated Column-and-Constraint Generation Algorithms

This module formalizes Sections 3 and 3.1 (and Remark 2) of `arXiv:2501.03744v2` under standard
Lean axioms, building on `Papers.arxiv_2501_03744.Reformulations`:

1. **Classical C&CG decomposition (Section 3, `(MP)` and `(SP)`)**:
   - `IsCCGMasterFeasible`, `ccgMaster_lower_bound`, `ccgMaster_le_robustObjective`,
     `isCCGMasterFeasible_mono`.
   - `ccgSubproblemVal`, `ccgSubproblemVal_eq_sSup_recourse`,
     `exists_mem_demandSupport_eq_ccgSubproblemVal`, `ccgCandidateUB`,
     `robustObjective_le_ccgCandidateUB`, `isRobustOptimal_of_ccg_zero_gap`.
2. **Algorithm acceleration strategies & Algorithm 1 (Section 3.1)**:
   - Strategy 1: `dynamicRelGap`, `dynamicRelGap_mem_Icc`, `dynamicRelGap_eq_final_of_equal`,
     `inexact_ccg_suboptimality_bound`.
   - Strategy 2: `ccgPeriodSubproblemVal`, `exists_mem_periodBox_eq_ccgPeriodSubproblemVal`,
     `ccgSubproblemVal_eq_sum_period`, `IsCCGMultiCutMasterFeasible`, `ccgMultiCutMasterObj`,
     `isCCGMasterFeasible_of_multiCut`, `ccgMultiCut_lower_bound`,
     `exists_multiCut_strictly_tighter_than_singleCut`.
   - Strategy 3: `singleSpikeScenario`, `singleSpikeScenario_mem_demandSupport`,
     `singleSpikeScenario_injective`, `card_image_singleSpikeScenario`.
3. **Discrete C&CG decomposition (Remark 2)**:
   - `discreteCCGSubproblemVal`, `exists_mem_eq_discreteCCGSubproblemVal`,
     `IsDiscreteCCGMasterFeasible`, `isDiscreteCCGMasterFeasible_mono`,
     `discreteCCGMaster_lower_bound`, `discreteCCGMaster_le_discreteRobustObjective`,
     `discreteRobustObjective_le_of_isDiscreteCCGMasterFeasible_full`, `discreteCCGCandidateUB`,
     `discreteRobustObjective_le_discreteCCGCandidateUB`, and
     `isDiscreteRobustOptimal_of_ccg_zero_gap`.

## Main declarations

- `IsCCGMasterFeasible`, `ccgMaster_lower_bound`, `ccgMaster_le_robustObjective`,
  `isCCGMasterFeasible_mono`, `ccgSubproblemVal`, `ccgSubproblemVal_eq_sSup_recourse`,
  `exists_mem_demandSupport_eq_ccgSubproblemVal`, `ccgCandidateUB`,
  `robustObjective_le_ccgCandidateUB`, `isRobustOptimal_of_ccg_zero_gap`.
- `dynamicRelGap`, `dynamicRelGap_mem_Icc`, `dynamicRelGap_eq_final_of_equal`,
  `inexact_ccg_suboptimality_bound`, `ccgPeriodSubproblemVal`,
  `exists_mem_periodBox_eq_ccgPeriodSubproblemVal`, `ccgSubproblemVal_eq_sum_period`,
  `IsCCGMultiCutMasterFeasible`, `ccgMultiCutMasterObj`, `isCCGMasterFeasible_of_multiCut`,
  `ccgMultiCut_lower_bound`, `exists_multiCut_strictly_tighter_than_singleCut`,
  `singleSpikeScenario`, `singleSpikeScenario_mem_demandSupport`, `singleSpikeScenario_injective`,
  `card_image_singleSpikeScenario`.
- `discreteCCGSubproblemVal`, `exists_mem_eq_discreteCCGSubproblemVal`,
  `IsDiscreteCCGMasterFeasible`, `isDiscreteCCGMasterFeasible_mono`,
  `discreteCCGMaster_lower_bound`, `discreteCCGMaster_le_discreteRobustObjective`,
  `discreteRobustObjective_le_of_isDiscreteCCGMasterFeasible_full`, `discreteCCGCandidateUB`,
  `discreteRobustObjective_le_discreteCCGCandidateUB`, `isDiscreteRobustOptimal_of_ccg_zero_gap`.

## Source correspondence

Corresponds to `arXiv:2501.03744v2`:
- Section 3: `(19)` `(MP)` (`(19a)`–`(19b)`), `(20)` `(SP)`.
- Section 3.1: `(21)` (`dynamicRelGap`), multi-cut constraint `(22)`, Algorithm 1 (steps 10–13),
  Remark 2 `(23)` (`discreteCCGSubproblemVal`).

## Formalization Notes

See `README.md#formalization-notes` regarding scenario-indexed recourse variables `(h^k, z^k,
v^k)` and bipartite flow conservation in `(MP)` (`(19)`) and multi-cut constraint `(22)`.
-/

public section

open MeasureTheory Set
open scoped BigOperators Matrix

namespace Papers.arxiv_2501_03744

/-! ### 1. Classical Column-and-Constraint Generation (Section 3) -/

/-- Feasibility predicate for the continuous-support C&CG master problem over scenario index subset
`S'` and scenario map `ξ_S`. -/
def IsCCGMasterFeasible {Supply Port Demand Idx : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    (S' : Finset Idx) (ξ_S : Idx → Demand → Fin T → ℝ)
    (x y : Supply → Fin T → ℝ) (α : ℝ) (β₁ β₂ : Demand → Fin T → ℝ)
    (Φ₁ Φ₂ : Supply → Demand → Fin T → ℝ)
    (h : Idx → Supply → Fin T → ℝ)
    (z : Idx → NetworkNode Supply Port Demand → NetworkNode Supply Port Demand → Fin T → ℝ)
    (v : Idx → Port → Fin T → ℝ) : Prop :=
  IsFirstStageFeasible P x y ∧
  (∀ j t, 0 ≤ β₁ j t ∧ β₁ j t ≤ validBetaBound P t) ∧
  (∀ j t, 0 ≤ β₂ j t ∧ β₂ j t ≤ validBetaBound P t) ∧
  IsMcCormickFeasible (validBetaBoundFn P) (validBetaBoundFn P) x β₁ β₂ Φ₁ Φ₂ ∧
  IsDiscreteRecourseFeasible P S' ξ_S y α β₁ β₂ h z v

lemma isCCGMasterFeasible_def {Supply Port Demand Idx : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    (S' : Finset Idx) (ξ_S : Idx → Demand → Fin T → ℝ)
    (x y : Supply → Fin T → ℝ) (α : ℝ) (β₁ β₂ : Demand → Fin T → ℝ)
    (Φ₁ Φ₂ : Supply → Demand → Fin T → ℝ)
    (h : Idx → Supply → Fin T → ℝ)
    (z : Idx → NetworkNode Supply Port Demand → NetworkNode Supply Port Demand → Fin T → ℝ)
    (v : Idx → Port → Fin T → ℝ) :
    IsCCGMasterFeasible P S' ξ_S x y α β₁ β₂ Φ₁ Φ₂ h z v =
      (IsFirstStageFeasible P x y ∧
      (∀ j t, 0 ≤ β₁ j t ∧ β₁ j t ≤ validBetaBound P t) ∧
      (∀ j t, 0 ≤ β₂ j t ∧ β₂ j t ≤ validBetaBound P t) ∧
      IsMcCormickFeasible (validBetaBoundFn P) (validBetaBoundFn P) x β₁ β₂ Φ₁ Φ₂ ∧
      IsDiscreteRecourseFeasible P S' ξ_S y α β₁ β₂ h z v) := by rfl

@[simp, grind =]
lemma isCCGMasterFeasible_iff {Supply Port Demand Idx : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    {P : HydrogenExpansionProgram Supply Port Demand T}
    {S' : Finset Idx} {ξ_S : Idx → Demand → Fin T → ℝ}
    {x y : Supply → Fin T → ℝ} {α : ℝ} {β₁ β₂ : Demand → Fin T → ℝ}
    {Φ₁ Φ₂ : Supply → Demand → Fin T → ℝ}
    {h : Idx → Supply → Fin T → ℝ}
    {z : Idx → NetworkNode Supply Port Demand → NetworkNode Supply Port Demand → Fin T → ℝ}
    {v : Idx → Port → Fin T → ℝ} :
    IsCCGMasterFeasible P S' ξ_S x y α β₁ β₂ Φ₁ Φ₂ h z v ↔
      IsFirstStageFeasible P x y ∧
      (∀ j t, 0 ≤ β₁ j t ∧ β₁ j t ≤ validBetaBound P t) ∧
      (∀ j t, 0 ≤ β₂ j t ∧ β₂ j t ≤ validBetaBound P t) ∧
      IsMcCormickFeasible (validBetaBoundFn P) (validBetaBoundFn P) x β₁ β₂ Φ₁ Φ₂ ∧
      IsDiscreteRecourseFeasible P S' ξ_S y α β₁ β₂ h z v := .rfl

/-- Scenario-subset monotonicity for the C&CG master problem: adding scenarios shrinks the feasible
region, so any point feasible for `S₂` is feasible for `S₁ ⊆ S₂`. -/
theorem isCCGMasterFeasible_mono {Supply Port Demand Idx : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    {P : HydrogenExpansionProgram Supply Port Demand T}
    {S₁ S₂ : Finset Idx} (hsub : S₁ ⊆ S₂) {ξ_S : Idx → Demand → Fin T → ℝ}
    {x y : Supply → Fin T → ℝ} {α : ℝ} {β₁ β₂ : Demand → Fin T → ℝ}
    {Φ₁ Φ₂ : Supply → Demand → Fin T → ℝ}
    {h : Idx → Supply → Fin T → ℝ}
    {z : Idx → NetworkNode Supply Port Demand → NetworkNode Supply Port Demand → Fin T → ℝ}
    {v : Idx → Port → Fin T → ℝ}
    (hf : IsCCGMasterFeasible P S₂ ξ_S x y α β₁ β₂ Φ₁ Φ₂ h z v) :
    IsCCGMasterFeasible P S₁ ξ_S x y α β₁ β₂ Φ₁ Φ₂ h z v :=
  ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1,
    isDiscreteRecourseFeasible_iff.mpr fun k hk ↦
      isDiscreteRecourseFeasible_iff.mp hf.2.2.2.2 k (hsub hk)⟩

lemma exists_ccg_dual_witness {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] [Nonempty Port] {T : ℕ}
    {P : HydrogenExpansionProgram Supply Port Demand T} (hP : IsWellPosedProgram P)
    (barMu : Demand → Fin T → ℝ) (lamL : Supply → Demand → ℝ)
    {x y : Supply → Fin T → ℝ} (hfeas : IsFirstStageFeasible P x y)
    (hne : (ambiguitySet P (unboundedLocMoment barMu lamL x)).Nonempty) :
    ∃ α : ℝ, ∃ β₁ β₂ : Demand → Fin T → ℝ, ∃ Φ₁ Φ₂ : Supply → Demand → Fin T → ℝ,
      IsMomentDualFeasible P y α β₁ β₂ ∧
      (∀ j t, 0 ≤ β₁ j t ∧ β₁ j t ≤ validBetaBound P t) ∧
      (∀ j t, 0 ≤ β₂ j t ∧ β₂ j t ≤ validBetaBound P t) ∧
      IsMcCormickFeasible (validBetaBoundFn P) (validBetaBoundFn P) x β₁ β₂ Φ₁ Φ₂ ∧
      locationReformulationObj P barMu lamL x y α β₁ β₂ Φ₁ Φ₂ =
        robustObjective P (fun x _ ↦ unboundedLocMoment barMu lamL x) x y := by
  obtain ⟨α, β₁, β₂, hdual, hbd, heq_dual⟩ :=
    exists_momentDualObjective_eq_worstCaseExpectedCost hP hfeas.y_nonneg hne
  rcases isMomentDualFeasible_iff.mp hdual with ⟨hdual1, hdual2, _⟩
  let Φ₁ : Supply → Demand → Fin T → ℝ := fun i j t ↦ x i t * β₁ j t
  let Φ₂ : Supply → Demand → Fin T → ℝ := fun i j t ↦ x i t * β₂ j t
  have hb1 : ∀ j t, 0 ≤ β₁ j t ∧ β₁ j t ≤ validBetaBound P t :=
    fun j t ↦ ⟨hdual1 j t, (hbd j t).1⟩
  have hb2 : ∀ j t, 0 ≤ β₂ j t ∧ β₂ j t ≤ validBetaBound P t :=
    fun j t ↦ ⟨hdual2 j t, (hbd j t).2⟩
  have hmc : IsMcCormickFeasible (validBetaBoundFn P) (validBetaBoundFn P) x β₁ β₂ Φ₁ Φ₂ :=
    exists_isMcCormickFeasible_eq
      (βbar₁ := validBetaBoundFn P) (βbar₂ := validBetaBoundFn P) hfeas.x_isBinary
      (fun j t ↦ (hb1 j t).1) (fun j t ↦ (validBetaBoundFn_apply P j t).symm ▸ (hb1 j t).2)
      (fun j t ↦ (hb2 j t).1) (fun j t ↦ (validBetaBoundFn_apply P j t).symm ▸ (hb2 j t).2)
  refine ⟨α, β₁, β₂, Φ₁, Φ₂, hdual, hb1, hb2, hmc, ?_⟩
  rw [locationReformulationObj_eq_momentDualObjective P barMu lamL hfeas.x_isBinary hmc,
    heq_dual, robustObjective_apply]

/-- Every robust-feasible `(x, y)` extends to a C&CG master-feasible tuple over any scenario subset
`S' ⊆ demandSupport P` attaining the exact `robustObjective` value; consequently, the C&CG master
problem gives a valid lower bound on the distributionally robust problem. -/
theorem ccgMaster_lower_bound {Supply Port Demand Idx : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] [Nonempty Port] {T : ℕ}
    {P : HydrogenExpansionProgram Supply Port Demand T} (hP : IsWellPosedProgram P)
    (S' : Finset Idx) (ξ_S : Idx → Demand → Fin T → ℝ)
    (hS'_supp : ∀ k ∈ S', ξ_S k ∈ demandSupport P)
    (barMu : Demand → Fin T → ℝ) (lamL : Supply → Demand → ℝ)
    {x y : Supply → Fin T → ℝ} (hfeas : IsFirstStageFeasible P x y)
    (hne : (ambiguitySet P (unboundedLocMoment barMu lamL x)).Nonempty) :
    ∃ α : ℝ, ∃ β₁ β₂ : Demand → Fin T → ℝ, ∃ Φ₁ Φ₂ : Supply → Demand → Fin T → ℝ,
    ∃ h : Idx → Supply → Fin T → ℝ,
    ∃ z : Idx → NetworkNode Supply Port Demand → NetworkNode Supply Port Demand → Fin T → ℝ,
    ∃ v : Idx → Port → Fin T → ℝ,
      IsCCGMasterFeasible P S' ξ_S x y α β₁ β₂ Φ₁ Φ₂ h z v ∧
      locationReformulationObj P barMu lamL x y α β₁ β₂ Φ₁ Φ₂ =
        robustObjective P (fun x _ ↦ unboundedLocMoment barMu lamL x) x y := by
  classical
  obtain ⟨α, β₁, β₂, Φ₁, Φ₂, hdual, hb1, hb2, hmc, hobj_eq⟩ :=
    exists_ccg_dual_witness hP barMu lamL hfeas hne
  have hξ_nn : ∀ k ∈ S', ∀ j t, 0 ≤ ξ_S k j t :=
    fun k hk j t ↦ (hP.demandLow_nonneg j t).trans (mem_demandSupport_iff.mp (hS'_supp k hk) j t).1
  have hex : ∀ k : Idx, ∃ q : SubproblemFlowTuple Supply Port Demand T,
      k ∈ S' → IsSubproblemFeasible y (ξ_S k) q.1 q.2.1 q.2.2 ∧
        subproblemObj P (ξ_S k) q.1 q.2.1 q.2.2 ≤
          α + ∑ t : Fin T, ∑ j : Demand, (β₁ j t - β₂ j t) * ξ_S k j t := fun k ↦ by
    by_cases hk : k ∈ S'
    · obtain ⟨hk_h, hk_z, hk_v, hf_k, heq_k⟩ :=
        exists_feasible_recourseValue_eq P hfeas.y_nonneg (hξ_nn k hk)
      have hcut_k := (isMomentDualFeasible_iff.mp hdual).2.2 (ξ_S k) (hS'_supp k hk)
      exact ⟨(hk_h, hk_z, hk_v), fun _ ↦ ⟨hf_k, heq_k.le.trans hcut_k⟩⟩
    · exact ⟨(0, 0, 0), fun hk' ↦ absurd hk' hk⟩
  choose q hq using hex
  exact ⟨α, β₁, β₂, Φ₁, Φ₂, fun k ↦ (q k).1, fun k ↦ (q k).2.1, fun k ↦ (q k).2.2,
    ⟨hfeas, hb1, hb2, hmc, isDiscreteRecourseFeasible_iff.mpr fun k hk ↦ hq k hk⟩, hobj_eq⟩

/-- Any value `z_MP` lower-bounding all C&CG master-feasible points over `S'` satisfies
`z_MP ≤ robustObjective ... x' y'` for every first-stage feasible `(x', y')` with nonempty
ambiguity set. -/
theorem ccgMaster_le_robustObjective {Supply Port Demand Idx : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] [Nonempty Port] {T : ℕ}
    {P : HydrogenExpansionProgram Supply Port Demand T} (hP : IsWellPosedProgram P)
    (S' : Finset Idx) (ξ_S : Idx → Demand → Fin T → ℝ)
    (hS'_supp : ∀ k ∈ S', ξ_S k ∈ demandSupport P)
    (barMu : Demand → Fin T → ℝ) (lamL : Supply → Demand → ℝ)
    {z_MP : ℝ}
    (hz : ∀ x y α β₁ β₂ Φ₁ Φ₂ h z v,
      IsCCGMasterFeasible P S' ξ_S x y α β₁ β₂ Φ₁ Φ₂ h z v →
      z_MP ≤ locationReformulationObj P barMu lamL x y α β₁ β₂ Φ₁ Φ₂)
    {x' y' : Supply → Fin T → ℝ} (hfeas' : IsFirstStageFeasible P x' y')
    (hne' : (ambiguitySet P (unboundedLocMoment barMu lamL x')).Nonempty) :
    z_MP ≤ robustObjective P (fun x _ ↦ unboundedLocMoment barMu lamL x) x' y' := by
  obtain ⟨α, β₁, β₂, Φ₁, Φ₂, h, z, v, hf, heq⟩ :=
    ccgMaster_lower_bound hP S' ξ_S hS'_supp barMu lamL hfeas' hne'
  exact heq ▸ hz x' y' α β₁ β₂ Φ₁ Φ₂ h z v hf

/-- Optimal value of the C&CG separation subproblem maximizing the KKT-linearized operational cost
minus `∑ (β₁ - β₂) ξ` over `ξ ∈ demandSupport P`. -/
noncomputable def ccgSubproblemVal {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    (y : Supply → Fin T → ℝ) (β₁ β₂ : Demand → Fin T → ℝ) : ℝ :=
  sSup {val : ℝ | ∃ ξ ∈ demandSupport P,
    ∃ h z v ν τ η ψ κ₁ κ₂ κ₃ κ₄ κ₅,
      IsKKTLinearFeasible P y ξ (validKKTBigM P) h z v ν τ η ψ κ₁ κ₂ κ₃ κ₄ κ₅ ∧
      val = kktSubproblemVal P ξ h z v - ∑ t : Fin T, ∑ j : Demand, (β₁ j t - β₂ j t) * ξ j t}

lemma ccgSubproblemVal_def {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    (y : Supply → Fin T → ℝ) (β₁ β₂ : Demand → Fin T → ℝ) :
    ccgSubproblemVal P y β₁ β₂ =
      sSup {val : ℝ | ∃ ξ ∈ demandSupport P,
        ∃ h z v ν τ η ψ κ₁ κ₂ κ₃ κ₄ κ₅,
          IsKKTLinearFeasible P y ξ (validKKTBigM P) h z v ν τ η ψ κ₁ κ₂ κ₃ κ₄ κ₅ ∧
          val = kktSubproblemVal P ξ h z v -
            ∑ t : Fin T, ∑ j : Demand, (β₁ j t - β₂ j t) * ξ j t} := by rfl

private lemma continuousOn_ccgDualObj {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] [Nonempty Port] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    {y : Supply → Fin T → ℝ} (hy : ∀ i t, 0 ≤ y i t) (β₁ β₂ : Demand → Fin T → ℝ) :
    ContinuousOn (fun ξ : Demand → Fin T → ℝ ↦
      recourseValue P y ξ - ∑ t : Fin T, ∑ j : Demand, (β₁ j t - β₂ j t) * ξ j t)
      {ξ : Demand → Fin T → ℝ | ∀ j t, 0 ≤ ξ j t} := by
  refine (continuousOn_recourseValue_xi P hy).sub ?_
  refine (continuous_finsetSum Finset.univ fun t _ ↦
    continuous_finsetSum Finset.univ fun j _ ↦ ?_).continuousOn
  exact continuous_const.mul ((continuous_apply t).comp (continuous_apply j))

private lemma exists_mem_demandSupport_isMaxOn_recourse {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] [Nonempty Port] {T : ℕ}
    {P : HydrogenExpansionProgram Supply Port Demand T} (hP : IsWellPosedProgram P)
    {y : Supply → Fin T → ℝ} (hy : ∀ i t, 0 ≤ y i t) (β₁ β₂ : Demand → Fin T → ℝ) :
    ∃ ξ_star ∈ demandSupport P,
      IsMaxOn (fun ξ ↦ recourseValue P y ξ -
        ∑ t : Fin T, ∑ j : Demand, (β₁ j t - β₂ j t) * ξ j t) (demandSupport P) ξ_star := by
  have hsub : demandSupport P ⊆ {ξ : Demand → Fin T → ℝ | ∀ j t, 0 ≤ ξ j t} :=
    fun ξ hξ j t ↦ (hP.demandLow_nonneg j t).trans (mem_demandSupport_iff.mp hξ j t).1
  obtain ⟨ξ₀, hξ₀⟩ := demandSupport_nonempty hP.demandLow_le_demandHigh
  exact (isCompact_demandSupport P).exists_isMaxOn ⟨ξ₀, hξ₀⟩
    ((continuousOn_ccgDualObj P hy β₁ β₂).mono hsub)

/-- Equivalence between `ccgSubproblemVal` (KKT-linearized separation subproblem) and the supremum
of `recourseValue P y ξ - ∑ (β₁ - β₂) ξ` over `demandSupport P`. -/
theorem ccgSubproblemVal_eq_sSup_recourse {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] [Nonempty Port] {T : ℕ}
    {P : HydrogenExpansionProgram Supply Port Demand T} (hP : IsWellPosedProgram P)
    {y : Supply → Fin T → ℝ} (hy : ∀ i t, 0 ≤ y i t)
    (hy_cap : ∀ i t, y i t ≤ max 0 (P.capLimit i t)) (β₁ β₂ : Demand → Fin T → ℝ) :
    ccgSubproblemVal P y β₁ β₂ =
      sSup ((fun ξ ↦ recourseValue P y ξ -
        ∑ t : Fin T, ∑ j : Demand, (β₁ j t - β₂ j t) * ξ j t) '' demandSupport P) := by
  classical
  obtain ⟨ξ_star, hξ_star_mem, hξ_star_max⟩ :=
    exists_mem_demandSupport_isMaxOn_recourse hP hy β₁ β₂
  let M_val : ℝ :=
    recourseValue P y ξ_star - ∑ t : Fin T, ∑ j : Demand, (β₁ j t - β₂ j t) * ξ_star j t
  have hξ_star_nn : ∀ j t, 0 ≤ ξ_star j t :=
    fun j t ↦ (hP.demandLow_nonneg j t).trans (mem_demandSupport_iff.mp hξ_star_mem j t).1
  have hξ_star_hi : ∀ j t, ξ_star j t ≤ P.demandHigh j t :=
    fun j t ↦ (mem_demandSupport_iff.mp hξ_star_mem j t).2
  choose ht zt vt νt τt ηt ψt κ₁ κ₂ κ₃ κ₄ κ₅ h_spec using fun t : Fin T ↦
    exists_isPeriodKKTLinearFeasible_eq_periodRecourseValue hP hy hy_cap t
      (fun j ↦ hξ_star_nn j t) (fun j ↦ hξ_star_hi j t)
  have hlin_star : IsKKTLinearFeasible P y ξ_star (validKKTBigM P)
      (fun i t ↦ ht t i) (fun a b t ↦ zt t a b) (fun p t ↦ vt t p)
      (fun i t ↦ νt t i) (fun i t ↦ τt t i) (fun p t ↦ ηt t p) (fun j t ↦ ψt t j)
      (fun i t ↦ κ₁ t i) (fun i t ↦ κ₂ t i) (fun p t ↦ κ₃ t p)
      (fun i j t ↦ κ₄ t i j) (fun p j t ↦ κ₅ t p j) :=
    isKKTLinearFeasible_iff.mpr fun t ↦ (h_spec t).1
  have heq_star : kktSubproblemVal P ξ_star (fun i t ↦ ht t i) (fun a b t ↦ zt t a b)
      (fun p t ↦ vt t p) = recourseValue P y ξ_star := by
    rw [kktSubproblemVal_def, subproblemObj_eq_sum_periodSubproblemObj,
      recourseValue_eq_sum_periodRecourseValue P hy hξ_star_nn]
    exact Finset.sum_congr rfl fun t _ ↦ (h_spec t).2
  have hG1 : IsGreatest {val : ℝ | ∃ ξ ∈ demandSupport P,
      ∃ h z v ν τ η ψ κ₁ κ₂ κ₃ κ₄ κ₅,
        IsKKTLinearFeasible P y ξ (validKKTBigM P) h z v ν τ η ψ κ₁ κ₂ κ₃ κ₄ κ₅ ∧
        val = kktSubproblemVal P ξ h z v -
          ∑ t : Fin T, ∑ j : Demand, (β₁ j t - β₂ j t) * ξ j t} M_val := by
    refine ⟨⟨ξ_star, hξ_star_mem, _, _, _, _, _, _, _, _, _, _, _, _, hlin_star, ?_⟩, ?_⟩
    · simp only [M_val, heq_star]
    · rintro _ ⟨ξ, hξ, h, z, v, ν, τ, η, ψ, κ₁, κ₂, κ₃, κ₄, κ₅, hlin, rfl⟩
      have hξ_nn : ∀ j t, 0 ≤ ξ j t :=
        fun j t ↦ (hP.demandLow_nonneg j t).trans (mem_demandSupport_iff.mp hξ j t).1
      have hkkt_eq : kktSubproblemVal P ξ h z v = recourseValue P y ξ := by
        rw [kktSubproblemVal_def, subproblemObj_eq_sum_periodSubproblemObj,
          recourseValue_eq_sum_periodRecourseValue P hy hξ_nn]
        exact Finset.sum_congr rfl fun t _ ↦
          periodSubproblemObj_eq_periodRecourseValue_of_isPeriodKKTExactFeasible
            (isPeriodKKTExactFeasible_of_isPeriodKKTLinearFeasible
              (isKKTLinearFeasible_iff.mp hlin t))
      rw [hkkt_eq]
      exact isMaxOn_iff.mp hξ_star_max ξ hξ
  have hG2 : IsGreatest ((fun ξ ↦ recourseValue P y ξ -
      ∑ t : Fin T, ∑ j : Demand, (β₁ j t - β₂ j t) * ξ j t) '' demandSupport P) M_val :=
    ⟨⟨ξ_star, hξ_star_mem, rfl⟩, fun _ ⟨ξ, hξ, heq⟩ ↦ heq ▸ isMaxOn_iff.mp hξ_star_max ξ hξ⟩
  rw [ccgSubproblemVal_def, hG1.csSup_eq, hG2.csSup_eq]

/-- Worst-case scenario attainment for the continuous-support C&CG separation subproblem on
`demandSupport P`. -/
theorem exists_mem_demandSupport_eq_ccgSubproblemVal {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] [Nonempty Port] {T : ℕ}
    {P : HydrogenExpansionProgram Supply Port Demand T} (hP : IsWellPosedProgram P)
    {y : Supply → Fin T → ℝ} (hy : ∀ i t, 0 ≤ y i t)
    (hy_cap : ∀ i t, y i t ≤ max 0 (P.capLimit i t)) (β₁ β₂ : Demand → Fin T → ℝ) :
    ∃ ξ_star ∈ demandSupport P,
      recourseValue P y ξ_star - ∑ t : Fin T, ∑ j : Demand, (β₁ j t - β₂ j t) * ξ_star j t =
        ccgSubproblemVal P y β₁ β₂ ∧
      ∀ ξ ∈ demandSupport P,
        recourseValue P y ξ - ∑ t : Fin T, ∑ j : Demand, (β₁ j t - β₂ j t) * ξ j t ≤
          ccgSubproblemVal P y β₁ β₂ := by
  obtain ⟨ξ_star, hξ_star_mem, hmax⟩ := exists_mem_demandSupport_isMaxOn_recourse hP hy β₁ β₂
  have hsub : demandSupport P ⊆ {ξ : Demand → Fin T → ℝ | ∀ j t, 0 ≤ ξ j t} :=
    fun ξ hξ j t ↦ (hP.demandLow_nonneg j t).trans (mem_demandSupport_iff.mp hξ j t).1
  have hbdd := (isCompact_demandSupport P).bddAbove_image
    ((continuousOn_ccgDualObj P hy β₁ β₂).mono hsub)
  have hG : IsGreatest ((fun ξ ↦ recourseValue P y ξ -
      ∑ t : Fin T, ∑ j : Demand, (β₁ j t - β₂ j t) * ξ j t) '' demandSupport P)
      (recourseValue P y ξ_star - ∑ t : Fin T, ∑ j : Demand, (β₁ j t - β₂ j t) * ξ_star j t) :=
    ⟨⟨ξ_star, hξ_star_mem, rfl⟩, fun _ ⟨ξ, hξ, heq⟩ ↦ heq ▸ isMaxOn_iff.mp hmax ξ hξ⟩
  have heq : ccgSubproblemVal P y β₁ β₂ =
      recourseValue P y ξ_star - ∑ t : Fin T, ∑ j : Demand, (β₁ j t - β₂ j t) * ξ_star j t := by
    rw [ccgSubproblemVal_eq_sSup_recourse hP hy hy_cap β₁ β₂, hG.csSup_eq]
  refine ⟨ξ_star, hξ_star_mem, heq.symm, fun ξ hξ ↦ ?_⟩
  rw [ccgSubproblemVal_eq_sSup_recourse hP hy hy_cap β₁ β₂]
  exact le_csSup hbdd ⟨ξ, hξ, rfl⟩

/-- Candidate upper bound for continuous-support C&CG obtained by substituting `ccgSubproblemVal`
for the epigraph variable `α`. -/
noncomputable def ccgCandidateUB {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    (barMu : Demand → Fin T → ℝ) (lamL : Supply → Demand → ℝ)
    (x y : Supply → Fin T → ℝ) (β₁ β₂ : Demand → Fin T → ℝ)
    (Φ₁ Φ₂ : Supply → Demand → Fin T → ℝ) : ℝ :=
  locationReformulationObj P barMu lamL x y (ccgSubproblemVal P y β₁ β₂) β₁ β₂ Φ₁ Φ₂

lemma ccgCandidateUB_def {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    (barMu : Demand → Fin T → ℝ) (lamL : Supply → Demand → ℝ)
    (x y : Supply → Fin T → ℝ) (β₁ β₂ : Demand → Fin T → ℝ)
    (Φ₁ Φ₂ : Supply → Demand → Fin T → ℝ) :
    ccgCandidateUB P barMu lamL x y β₁ β₂ Φ₁ Φ₂ =
      locationReformulationObj P barMu lamL x y (ccgSubproblemVal P y β₁ β₂) β₁ β₂ Φ₁ Φ₂ := by rfl

/-- C&CG upper-bound validity: for any first-stage feasible `(x, y)` and McCormick-feasible
`(β₁, β₂, Φ₁, Φ₂)`, `ccgCandidateUB` upper-bounds `robustObjective` at `(x, y)`. -/
theorem robustObjective_le_ccgCandidateUB {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] [Nonempty Port] {T : ℕ}
    {P : HydrogenExpansionProgram Supply Port Demand T} (hP : IsWellPosedProgram P)
    (barMu : Demand → Fin T → ℝ) (lamL : Supply → Demand → ℝ)
    {βbar₁ βbar₂ : Demand → Fin T → ℝ}
    {x y : Supply → Fin T → ℝ} (hfeas : IsFirstStageFeasible P x y)
    {β₁ β₂ : Demand → Fin T → ℝ} (hβ₁ : ∀ j t, 0 ≤ β₁ j t) (hβ₂ : ∀ j t, 0 ≤ β₂ j t)
    {Φ₁ Φ₂ : Supply → Demand → Fin T → ℝ}
    (hmc : IsMcCormickFeasible βbar₁ βbar₂ x β₁ β₂ Φ₁ Φ₂)
    (hne : (ambiguitySet P (unboundedLocMoment barMu lamL x)).Nonempty) :
    robustObjective P (fun x _ ↦ unboundedLocMoment barMu lamL x) x y ≤
      ccgCandidateUB P barMu lamL x y β₁ β₂ Φ₁ Φ₂ := by
  have hy_cap : ∀ i t, y i t ≤ max 0 (P.capLimit i t) :=
    fun i t ↦ (hfeas.y_le_capLimit hP.capLimit_nonneg i t).trans (le_max_right _ _)
  obtain ⟨_, _, _, hle⟩ :=
    exists_mem_demandSupport_eq_ccgSubproblemVal hP hfeas.y_nonneg hy_cap β₁ β₂
  have hdual : IsMomentDualFeasible P y (ccgSubproblemVal P y β₁ β₂) β₁ β₂ :=
    isMomentDualFeasible_iff.mpr ⟨hβ₁, hβ₂, fun ξ hξ ↦ by linarith [hle ξ hξ]⟩
  have hweak := worstCaseExpectedCost_le_momentDualObjective hP hfeas.y_nonneg hne hdual
  rw [ccgCandidateUB_def,
    locationReformulationObj_eq_momentDualObjective P barMu lamL hfeas.x_isBinary hmc,
    robustObjective_apply]
  linarith

/-- Zero-gap global optimality for C&CG: if `(x, y, α, β₁, β₂, Φ₁, Φ₂, h, z, v)` is master-optimal
over `S' ⊆ demandSupport P` and `ccgCandidateUB ≤ locationReformulationObj`, then `(x, y)` is
globally distributionally robust optimal (`IsRobustOptimal`). -/
theorem isRobustOptimal_of_ccg_zero_gap {Supply Port Demand Idx : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] [Nonempty Port] {T : ℕ}
    {P : HydrogenExpansionProgram Supply Port Demand T} (hP : IsWellPosedProgram P)
    (S' : Finset Idx) (ξ_S : Idx → Demand → Fin T → ℝ)
    (hS'_supp : ∀ k ∈ S', ξ_S k ∈ demandSupport P)
    (barMu : Demand → Fin T → ℝ) (lamL : Supply → Demand → ℝ)
    (h_ne : ∀ x' y', IsFirstStageFeasible P x' y' →
      (ambiguitySet P (unboundedLocMoment barMu lamL x')).Nonempty)
    {x y : Supply → Fin T → ℝ} {α : ℝ} {β₁ β₂ : Demand → Fin T → ℝ}
    {Φ₁ Φ₂ : Supply → Demand → Fin T → ℝ}
    {h : Idx → Supply → Fin T → ℝ}
    {z : Idx → NetworkNode Supply Port Demand → NetworkNode Supply Port Demand → Fin T → ℝ}
    {v : Idx → Port → Fin T → ℝ}
    (hmp : IsCCGMasterFeasible P S' ξ_S x y α β₁ β₂ Φ₁ Φ₂ h z v)
    (hopt : ∀ x' y' α' β₁' β₂' Φ₁' Φ₂' h' z' v',
      IsCCGMasterFeasible P S' ξ_S x' y' α' β₁' β₂' Φ₁' Φ₂' h' z' v' →
      locationReformulationObj P barMu lamL x y α β₁ β₂ Φ₁ Φ₂ ≤
        locationReformulationObj P barMu lamL x' y' α' β₁' β₂' Φ₁' Φ₂')
    (hgap : ccgCandidateUB P barMu lamL x y β₁ β₂ Φ₁ Φ₂ ≤
      locationReformulationObj P barMu lamL x y α β₁ β₂ Φ₁ Φ₂) :
    IsRobustOptimal P (fun x _ ↦ unboundedLocMoment barMu lamL x) x y := by
  refine isRobustOptimal_iff.mpr ⟨hmp.1, fun x' y' hfeas' ↦ ?_⟩
  have hub := robustObjective_le_ccgCandidateUB hP barMu lamL hmp.1
    (fun j t ↦ (hmp.2.1 j t).1) (fun j t ↦ (hmp.2.2.1 j t).1) hmp.2.2.2.1 (h_ne x y hmp.1)
  have hlb := ccgMaster_le_robustObjective hP S' ξ_S hS'_supp barMu lamL
    (fun x' y' α' β₁' β₂' Φ₁' Φ₂' h' z' v' hf' ↦ hopt x' y' α' β₁' β₂' Φ₁' Φ₂' h' z' v' hf')
    hfeas' (h_ne x' y' hfeas')
  linarith

/-! ### 2. Algorithm Acceleration Strategies and Algorithm 1 (Section 3.1) -/

/-- Dynamic relative optimality gap threshold `max(min(δ_i, f_pct * ((UB - LB) / UB)), δ_f)` for
inexact C&CG master solves. -/
noncomputable def dynamicRelGap (δ_i δ_f f_pct LB UB : ℝ) : ℝ :=
  max (min δ_i (f_pct * ((UB - LB) / UB))) δ_f

lemma dynamicRelGap_def (δ_i δ_f f_pct LB UB : ℝ) :
    dynamicRelGap δ_i δ_f f_pct LB UB = max (min δ_i (f_pct * ((UB - LB) / UB))) δ_f := by rfl

/-- When `δ_f ≤ δ_i`, `dynamicRelGap δ_i δ_f f_pct LB UB` lies between `δ_f` and `δ_i`. -/
theorem dynamicRelGap_mem_Icc {δ_i δ_f f_pct LB UB : ℝ} (h : δ_f ≤ δ_i) :
    δ_f ≤ dynamicRelGap δ_i δ_f f_pct LB UB ∧ dynamicRelGap δ_i δ_f f_pct LB UB ≤ δ_i := by
  rw [dynamicRelGap_def]
  exact ⟨le_max_right _ _, max_le (min_le_left _ _) h⟩

/-- When the lower and upper bounds coincide (`LB = UB`) with `UB ≠ 0` and `0 ≤ δ_f`, the dynamic
relative gap threshold equals the final tolerance `δ_f`. -/
theorem dynamicRelGap_eq_final_of_equal {δ_i δ_f f_pct UB : ℝ} (hUB : UB ≠ 0) (hδ : 0 ≤ δ_f) :
    dynamicRelGap δ_i δ_f f_pct UB UB = δ_f := by
  rw [dynamicRelGap_def, sub_div, div_self hUB, sub_self, mul_zero]
  exact max_eq_right ((min_le_right _ _).trans hδ)

/-- Inexact-master global suboptimality certificate: if an inexact C&CG master solution attains
objective `LB` within relative tolerance `δ ≥ 0` of every master-feasible objective
(`LB - δ * |LB| ≤ z_MP`), and an incumbent `(x_inc, y_inc)` satisfies `robustObjective ≤ UB` with
`UB - LB ≤ ε_tol * |UB|`, then `(x_inc, y_inc)` is `(ε_tol * |UB| + δ * |LB|)`-optimal across all
first-stage feasible `(x', y')` with nonempty ambiguity sets. -/
theorem inexact_ccg_suboptimality_bound {Supply Port Demand Idx : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] [Nonempty Port] {T : ℕ}
    {P : HydrogenExpansionProgram Supply Port Demand T} (hP : IsWellPosedProgram P)
    (S' : Finset Idx) (ξ_S : Idx → Demand → Fin T → ℝ)
    (hS'_supp : ∀ k ∈ S', ξ_S k ∈ demandSupport P)
    (barMu : Demand → Fin T → ℝ) (lamL : Supply → Demand → ℝ)
    {LB UB δ ε_tol : ℝ}
    (h_inexact : ∀ x y α β₁ β₂ Φ₁ Φ₂ h z v,
      IsCCGMasterFeasible P S' ξ_S x y α β₁ β₂ Φ₁ Φ₂ h z v →
      LB - δ * |LB| ≤ locationReformulationObj P barMu lamL x y α β₁ β₂ Φ₁ Φ₂)
    {x_inc y_inc : Supply → Fin T → ℝ}
    (h_inc_ub : robustObjective P (fun x _ ↦ unboundedLocMoment barMu lamL x) x_inc y_inc ≤ UB)
    (h_stop : UB - LB ≤ ε_tol * |UB|)
    {x' y' : Supply → Fin T → ℝ} (hfeas' : IsFirstStageFeasible P x' y')
    (hne' : (ambiguitySet P (unboundedLocMoment barMu lamL x')).Nonempty) :
    robustObjective P (fun x _ ↦ unboundedLocMoment barMu lamL x) x_inc y_inc -
      robustObjective P (fun x _ ↦ unboundedLocMoment barMu lamL x) x' y' ≤
      ε_tol * |UB| + δ * |LB| := by
  have hlb := ccgMaster_le_robustObjective hP S' ξ_S hS'_supp barMu lamL h_inexact hfeas' hne'
  linarith

/-- Single-period C&CG separation subproblem value over the period-`t` demand box. -/
noncomputable def ccgPeriodSubproblemVal {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    (y : Supply → Fin T → ℝ) (β₁ β₂ : Demand → Fin T → ℝ) (t : Fin T) : ℝ :=
  sSup ((fun ξ_t : Demand → ℝ ↦
    periodRecourseValue P y ξ_t t - ∑ j : Demand, (β₁ j t - β₂ j t) * ξ_t j) ''
    (Set.pi Set.univ fun j ↦ Set.Icc (P.demandLow j t) (P.demandHigh j t)))

lemma ccgPeriodSubproblemVal_def {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    (y : Supply → Fin T → ℝ) (β₁ β₂ : Demand → Fin T → ℝ) (t : Fin T) :
    ccgPeriodSubproblemVal P y β₁ β₂ t =
      sSup ((fun ξ_t : Demand → ℝ ↦
        periodRecourseValue P y ξ_t t - ∑ j : Demand, (β₁ j t - β₂ j t) * ξ_t j) ''
        Set.pi Set.univ fun j ↦ Set.Icc (P.demandLow j t) (P.demandHigh j t)) := by rfl

private lemma continuousOn_periodRecourseValue_fixed_y {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] [Nonempty Port] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    {y : Supply → Fin T → ℝ} (hy : ∀ i t', 0 ≤ y i t') (t : Fin T) :
    ContinuousOn (fun ξ_t : Demand → ℝ ↦ periodRecourseValue P y ξ_t t)
      {ξ_t : Demand → ℝ | ∀ j, 0 ≤ ξ_t j} := by
  have hLip : ∃ L : ℝ, 0 ≤ L ∧ ∀ ξ₁ ξ₂ : Demand → ℝ,
      (∀ j, 0 ≤ ξ₁ j) → (∀ j, 0 ≤ ξ₂ j) →
      |periodRecourseValue P y ξ₁ t - periodRecourseValue P y ξ₂ t| ≤
        L * ∑ j : Demand, |ξ₁ j - ξ₂ j| := by
    obtain ⟨L, hL_nn, hL⟩ := exists_lipschitz_recourseValue_pair P
    refine ⟨L, hL_nn, fun ξ₁ ξ₂ hξ₁ hξ₂ ↦ ?_⟩
    classical
    let Ξ₁ : Demand → Fin T → ℝ := fun j t' ↦ if t' = t then ξ₁ j else 0
    let Ξ₂ : Demand → Fin T → ℝ := fun j t' ↦ if t' = t then ξ₂ j else 0
    have hΞ₁ : ∀ j t', 0 ≤ Ξ₁ j t' := fun j t' ↦ by
      dsimp [Ξ₁]; split_ifs <;> [exact hξ₁ j; exact le_rfl]
    have hΞ₂ : ∀ j t', 0 ≤ Ξ₂ j t' := fun j t' ↦ by
      dsimp [Ξ₂]; split_ifs <;> [exact hξ₂ j; exact le_rfl]
    have hbound := hL hy hy hΞ₁ hΞ₂
    have hrec_diff :
        recourseValue P y Ξ₁ - recourseValue P y Ξ₂ =
          periodRecourseValue P y ξ₁ t - periodRecourseValue P y ξ₂ t := by
      rw [recourseValue_eq_sum_periodRecourseValue P hy hΞ₁,
        recourseValue_eq_sum_periodRecourseValue P hy hΞ₂, ← Finset.sum_sub_distrib]
      refine (Finset.sum_eq_single (M := ℝ) t (fun t' _ hne ↦ ?_)
        (fun ht ↦ absurd (Finset.mem_univ t) ht)).trans ?_
      · have h0 : (fun j ↦ Ξ₁ j t') = (fun j ↦ Ξ₂ j t') := funext fun j ↦ by simp [Ξ₁, Ξ₂, hne]
        rw [h0, sub_self]
      · simp [Ξ₁, Ξ₂]
    have hΞ_sum : (∑ i : Supply, ∑ t' : Fin T, |y i t' - y i t'|) +
        (∑ j : Demand, ∑ t' : Fin T, |Ξ₁ j t' - Ξ₂ j t'|) = ∑ j : Demand, |ξ₁ j - ξ₂ j| := by
      have h1 : (∑ i : Supply, ∑ t' : Fin T, |y i t' - y i t'|) = 0 := by simp
      have h2 : ∑ j : Demand, ∑ t' : Fin T, |Ξ₁ j t' - Ξ₂ j t'| = ∑ j : Demand, |ξ₁ j - ξ₂ j| := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        refine Finset.sum_eq_single t (fun t' _ hne ↦ by simp [Ξ₁, Ξ₂, hne])
          (fun ht ↦ absurd (Finset.mem_univ t) ht) |>.trans ?_
        simp [Ξ₁, Ξ₂]
      linarith
    rwa [hrec_diff, hΞ_sum] at hbound
  obtain ⟨L, hL_nn, hLip_eq⟩ := hLip
  rw [Metric.continuousOn_iff]
  rintro ξ₁ hξ₁ ε hε
  let M : ℝ := (Fintype.card Demand : ℝ)
  let K : ℝ := L * M + 1
  have hM_nn : 0 ≤ M := Nat.cast_nonneg _
  have hK : 0 < K := add_pos_of_nonneg_of_pos (mul_nonneg hL_nn hM_nn) zero_lt_one
  refine ⟨ε / K, div_pos hε hK, fun ξ₂ hξ₂ hdist ↦ ?_⟩
  rw [Real.dist_eq]
  have hx_c : ∀ j, |ξ₂ j - ξ₁ j| ≤ dist ξ₂ ξ₁ := fun j ↦ by
    rw [← Real.dist_eq]; exact dist_le_pi_dist ξ₂ ξ₁ j
  have hsum_le : ∑ j : Demand, |ξ₂ j - ξ₁ j| ≤ M * dist ξ₂ ξ₁ := by
    refine (Finset.sum_le_sum fun j _ ↦ hx_c j).trans_eq ?_
    simp [M]
  have h1 : |periodRecourseValue P y ξ₂ t - periodRecourseValue P y ξ₁ t| ≤ L * (M * dist ξ₂ ξ₁) :=
    (hLip_eq ξ₂ ξ₁ hξ₂ hξ₁).trans (mul_le_mul_of_nonneg_left hsum_le hL_nn)
  have hd_nn : 0 ≤ dist ξ₂ ξ₁ := dist_nonneg
  have h2 : L * (M * dist ξ₂ ξ₁) ≤ K * dist ξ₂ ξ₁ := by
    have : L * (M * dist ξ₂ ξ₁) = (L * M) * dist ξ₂ ξ₁ := by ring
    rw [this]
    refine mul_le_mul_of_nonneg_right ?_ hd_nn
    dsimp [K]; linarith
  have h3 : K * dist ξ₂ ξ₁ < K * (ε / K) := mul_lt_mul_of_pos_left hdist hK
  have h4 : K * (ε / K) = ε := mul_div_cancel₀ ε hK.ne'
  linarith

/-- Worst-case period-`t` demand vector attainment for `ccgPeriodSubproblemVal`. -/
theorem exists_mem_periodBox_eq_ccgPeriodSubproblemVal {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] [Nonempty Port] {T : ℕ}
    {P : HydrogenExpansionProgram Supply Port Demand T} (hP : IsWellPosedProgram P)
    {y : Supply → Fin T → ℝ} (hy : ∀ i t', 0 ≤ y i t')
    (β₁ β₂ : Demand → Fin T → ℝ) (t : Fin T) :
    ∃ ξ_t ∈ Set.pi Set.univ (fun j ↦ Set.Icc (P.demandLow j t) (P.demandHigh j t)),
      periodRecourseValue P y ξ_t t - ∑ j : Demand, (β₁ j t - β₂ j t) * ξ_t j =
        ccgPeriodSubproblemVal P y β₁ β₂ t ∧
      ∀ ξ_t' ∈ Set.pi Set.univ (fun j ↦ Set.Icc (P.demandLow j t) (P.demandHigh j t)),
        periodRecourseValue P y ξ_t' t - ∑ j : Demand, (β₁ j t - β₂ j t) * ξ_t' j ≤
          ccgPeriodSubproblemVal P y β₁ β₂ t := by
  let Box : Set (Demand → ℝ) :=
    Set.pi Set.univ fun j ↦ Set.Icc (P.demandLow j t) (P.demandHigh j t)
  have hBox_comp : IsCompact Box := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hBox_ne : Box.Nonempty :=
    ⟨fun j ↦ P.demandLow j t, fun j _ ↦ ⟨le_rfl, hP.demandLow_le_demandHigh j t⟩⟩
  let g : (Demand → ℝ) → ℝ :=
    fun ξ_t ↦ periodRecourseValue P y ξ_t t - ∑ j : Demand, (β₁ j t - β₂ j t) * ξ_t j
  have hg_cont : ContinuousOn g Box := by
    have hsub : Box ⊆ {ξ_t : Demand → ℝ | ∀ j, 0 ≤ ξ_t j} :=
      fun ξ_t hξ_t j ↦ (hP.demandLow_nonneg j t).trans (hξ_t j trivial).1
    have hcont_rec : ContinuousOn (fun ξ_t : Demand → ℝ ↦ periodRecourseValue P y ξ_t t) Box :=
      (continuousOn_periodRecourseValue_fixed_y P hy t).mono hsub
    have hcont_lin :
        Continuous (fun ξ_t : Demand → ℝ ↦ ∑ j : Demand, (β₁ j t - β₂ j t) * ξ_t j) :=
      continuous_finsetSum Finset.univ fun j _ ↦ continuous_const.mul (continuous_apply j)
    exact hcont_rec.sub hcont_lin.continuousOn
  obtain ⟨ξ_star, hξ_mem, hmax⟩ := hBox_comp.exists_isMaxOn hBox_ne hg_cont
  have hG : IsGreatest (g '' Box) (g ξ_star) :=
    ⟨⟨ξ_star, hξ_mem, rfl⟩, fun _ ⟨ξ', hξ', heq⟩ ↦ heq ▸ isMaxOn_iff.mp hmax ξ' hξ'⟩
  have heq : ccgPeriodSubproblemVal P y β₁ β₂ t = g ξ_star := by
    rw [ccgPeriodSubproblemVal_def]; exact hG.csSup_eq
  refine ⟨ξ_star, hξ_mem, heq.symm, fun ξ_t' hξ_t' ↦ ?_⟩
  rw [heq]; exact isMaxOn_iff.mp hmax ξ_t' hξ_t'

/-- Exact period decomposition: the full-horizon C&CG separation subproblem value decomposes
additively into the `T` independent single-period subproblem values. -/
theorem ccgSubproblemVal_eq_sum_period {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] [Nonempty Port] {T : ℕ}
    {P : HydrogenExpansionProgram Supply Port Demand T} (hP : IsWellPosedProgram P)
    {y : Supply → Fin T → ℝ} (hy : ∀ i t, 0 ≤ y i t)
    (hy_cap : ∀ i t, y i t ≤ max 0 (P.capLimit i t)) (β₁ β₂ : Demand → Fin T → ℝ) :
    ccgSubproblemVal P y β₁ β₂ = ∑ t : Fin T, ccgPeriodSubproblemVal P y β₁ β₂ t := by
  choose ξ_t hξ_t_spec using fun t : Fin T ↦
    exists_mem_periodBox_eq_ccgPeriodSubproblemVal hP hy β₁ β₂ t
  let ξ_full : Demand → Fin T → ℝ := fun j t ↦ ξ_t t j
  have hξ_full_mem : ξ_full ∈ demandSupport P :=
    mem_demandSupport_iff.mpr fun j t ↦ (hξ_t_spec t).1 j trivial
  have hξ_full_nn : ∀ j t, 0 ≤ ξ_full j t :=
    fun j t ↦ (hP.demandLow_nonneg j t).trans (mem_demandSupport_iff.mp hξ_full_mem j t).1
  obtain ⟨ξ_star, hξ_star_mem, hξ_star_eq, hξ_star_le⟩ :=
    exists_mem_demandSupport_eq_ccgSubproblemVal hP hy hy_cap β₁ β₂
  have hξ_star_nn : ∀ j t, 0 ≤ ξ_star j t :=
    fun j t ↦ (hP.demandLow_nonneg j t).trans (mem_demandSupport_iff.mp hξ_star_mem j t).1
  have hge : ∑ t : Fin T, ccgPeriodSubproblemVal P y β₁ β₂ t ≤ ccgSubproblemVal P y β₁ β₂ := by
    calc ∑ t : Fin T, ccgPeriodSubproblemVal P y β₁ β₂ t
        = ∑ t : Fin T, (periodRecourseValue P y (fun j ↦ ξ_full j t) t -
            ∑ j : Demand, (β₁ j t - β₂ j t) * ξ_full j t) :=
          Finset.sum_congr rfl fun t _ ↦ ((hξ_t_spec t).2.1).symm
      _ = recourseValue P y ξ_full -
            ∑ t : Fin T, ∑ j : Demand, (β₁ j t - β₂ j t) * ξ_full j t := by
          rw [Finset.sum_sub_distrib, recourseValue_eq_sum_periodRecourseValue P hy hξ_full_nn]
      _ ≤ ccgSubproblemVal P y β₁ β₂ := hξ_star_le ξ_full hξ_full_mem
  have hle : ccgSubproblemVal P y β₁ β₂ ≤ ∑ t : Fin T, ccgPeriodSubproblemVal P y β₁ β₂ t := by
    calc ccgSubproblemVal P y β₁ β₂
        = recourseValue P y ξ_star -
            ∑ t : Fin T, ∑ j : Demand, (β₁ j t - β₂ j t) * ξ_star j t := hξ_star_eq.symm
      _ = ∑ t : Fin T, (periodRecourseValue P y (fun j ↦ ξ_star j t) t -
            ∑ j : Demand, (β₁ j t - β₂ j t) * ξ_star j t) := by
          rw [recourseValue_eq_sum_periodRecourseValue P hy hξ_star_nn, Finset.sum_sub_distrib]
      _ ≤ ∑ t : Fin T, ccgPeriodSubproblemVal P y β₁ β₂ t :=
          Finset.sum_le_sum fun t _ ↦ (hξ_t_spec t).2.2 (fun j ↦ ξ_star j t)
            (fun j _ ↦ mem_demandSupport_iff.mp hξ_star_mem j t)
  exact le_antisymm hle hge

/-- Multi-cut C&CG master problem feasibility with period-specific epigraph variables
`α_vec : Fin T → ℝ`. -/
def IsCCGMultiCutMasterFeasible {Supply Port Demand Idx : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    (S' : Finset Idx) (ξ_S : Idx → Demand → Fin T → ℝ)
    (x y : Supply → Fin T → ℝ) (α_vec : Fin T → ℝ) (β₁ β₂ : Demand → Fin T → ℝ)
    (Φ₁ Φ₂ : Supply → Demand → Fin T → ℝ)
    (h : Idx → Supply → Fin T → ℝ)
    (z : Idx → NetworkNode Supply Port Demand → NetworkNode Supply Port Demand → Fin T → ℝ)
    (v : Idx → Port → Fin T → ℝ) : Prop :=
  IsFirstStageFeasible P x y ∧
  (∀ j t, 0 ≤ β₁ j t ∧ β₁ j t ≤ validBetaBound P t) ∧
  (∀ j t, 0 ≤ β₂ j t ∧ β₂ j t ≤ validBetaBound P t) ∧
  IsMcCormickFeasible (validBetaBoundFn P) (validBetaBoundFn P) x β₁ β₂ Φ₁ Φ₂ ∧
  ∀ k ∈ S', ∀ t : Fin T,
    IsPeriodSubproblemFeasible y t (fun j ↦ ξ_S k j t) (fun i ↦ h k i t)
      (fun u w ↦ z k u w t) (fun p ↦ v k p t) ∧
    periodSubproblemObj P t (fun j ↦ ξ_S k j t) (fun i ↦ h k i t)
      (fun u w ↦ z k u w t) (fun p ↦ v k p t) -
      ∑ j : Demand, (β₁ j t - β₂ j t) * ξ_S k j t ≤ α_vec t

lemma isCCGMultiCutMasterFeasible_def {Supply Port Demand Idx : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    (S' : Finset Idx) (ξ_S : Idx → Demand → Fin T → ℝ)
    (x y : Supply → Fin T → ℝ) (α_vec : Fin T → ℝ) (β₁ β₂ : Demand → Fin T → ℝ)
    (Φ₁ Φ₂ : Supply → Demand → Fin T → ℝ)
    (h : Idx → Supply → Fin T → ℝ)
    (z : Idx → NetworkNode Supply Port Demand → NetworkNode Supply Port Demand → Fin T → ℝ)
    (v : Idx → Port → Fin T → ℝ) :
    IsCCGMultiCutMasterFeasible P S' ξ_S x y α_vec β₁ β₂ Φ₁ Φ₂ h z v =
      (IsFirstStageFeasible P x y ∧
      (∀ j t, 0 ≤ β₁ j t ∧ β₁ j t ≤ validBetaBound P t) ∧
      (∀ j t, 0 ≤ β₂ j t ∧ β₂ j t ≤ validBetaBound P t) ∧
      IsMcCormickFeasible (validBetaBoundFn P) (validBetaBoundFn P) x β₁ β₂ Φ₁ Φ₂ ∧
      ∀ k ∈ S', ∀ t : Fin T,
        IsPeriodSubproblemFeasible y t (fun j ↦ ξ_S k j t) (fun i ↦ h k i t)
          (fun u w ↦ z k u w t) (fun p ↦ v k p t) ∧
        periodSubproblemObj P t (fun j ↦ ξ_S k j t) (fun i ↦ h k i t)
          (fun u w ↦ z k u w t) (fun p ↦ v k p t) -
          ∑ j : Demand, (β₁ j t - β₂ j t) * ξ_S k j t ≤ α_vec t) := by rfl

/-- Multi-cut C&CG master problem objective replacing `α` with `∑ t, α_vec t`. -/
def ccgMultiCutMasterObj {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    (barMu : Demand → Fin T → ℝ) (lamL : Supply → Demand → ℝ)
    (x y : Supply → Fin T → ℝ) (α_vec : Fin T → ℝ) (β₁ β₂ : Demand → Fin T → ℝ)
    (Φ₁ Φ₂ : Supply → Demand → Fin T → ℝ) : ℝ :=
  locationReformulationObj P barMu lamL x y (∑ t : Fin T, α_vec t) β₁ β₂ Φ₁ Φ₂

lemma ccgMultiCutMasterObj_def {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    (barMu : Demand → Fin T → ℝ) (lamL : Supply → Demand → ℝ)
    (x y : Supply → Fin T → ℝ) (α_vec : Fin T → ℝ) (β₁ β₂ : Demand → Fin T → ℝ)
    (Φ₁ Φ₂ : Supply → Demand → Fin T → ℝ) :
    ccgMultiCutMasterObj P barMu lamL x y α_vec β₁ β₂ Φ₁ Φ₂ =
      locationReformulationObj P barMu lamL x y (∑ t : Fin T, α_vec t) β₁ β₂ Φ₁ Φ₂ := by rfl

/-- Multi-cut feasibility implies single-cut C&CG master feasibility with `α = ∑ t, α_vec t` and
identical objective, proving the multi-cut master relaxation is at least as tight as the
single-cut master. -/
theorem isCCGMasterFeasible_of_multiCut {Supply Port Demand Idx : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    {P : HydrogenExpansionProgram Supply Port Demand T}
    {S' : Finset Idx} {ξ_S : Idx → Demand → Fin T → ℝ}
    {x y : Supply → Fin T → ℝ} {α_vec : Fin T → ℝ} {β₁ β₂ : Demand → Fin T → ℝ}
    {Φ₁ Φ₂ : Supply → Demand → Fin T → ℝ}
    {h : Idx → Supply → Fin T → ℝ}
    {z : Idx → NetworkNode Supply Port Demand → NetworkNode Supply Port Demand → Fin T → ℝ}
    {v : Idx → Port → Fin T → ℝ}
    (hm : IsCCGMultiCutMasterFeasible P S' ξ_S x y α_vec β₁ β₂ Φ₁ Φ₂ h z v) :
    IsCCGMasterFeasible P S' ξ_S x y (∑ t : Fin T, α_vec t) β₁ β₂ Φ₁ Φ₂ h z v := by
  refine ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1,
    isDiscreteRecourseFeasible_iff.mpr fun k hk ↦ ⟨?_, ?_⟩⟩
  · exact isSubproblemFeasible_iff_forall_period.mpr fun t ↦ (hm.2.2.2.2 k hk t).1
  · have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) ↦ (hm.2.2.2.2 k hk t).2
    rw [Finset.sum_sub_distrib, ← subproblemObj_eq_sum_periodSubproblemObj] at hsum
    linarith

/-- Every robust-feasible `(x, y)` extends to a multi-cut C&CG master-feasible point attaining
`robustObjective`, so the multi-cut master remains a valid lower bound. -/
theorem ccgMultiCut_lower_bound {Supply Port Demand Idx : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] [Nonempty Port] {T : ℕ}
    {P : HydrogenExpansionProgram Supply Port Demand T} (hP : IsWellPosedProgram P)
    (S' : Finset Idx) (ξ_S : Idx → Demand → Fin T → ℝ)
    (hS'_supp : ∀ k ∈ S', ξ_S k ∈ demandSupport P)
    (barMu : Demand → Fin T → ℝ) (lamL : Supply → Demand → ℝ)
    {x y : Supply → Fin T → ℝ} (hfeas : IsFirstStageFeasible P x y)
    (hne : (ambiguitySet P (unboundedLocMoment barMu lamL x)).Nonempty) :
    ∃ α_vec : Fin T → ℝ, ∃ β₁ β₂ : Demand → Fin T → ℝ, ∃ Φ₁ Φ₂ : Supply → Demand → Fin T → ℝ,
    ∃ h : Idx → Supply → Fin T → ℝ,
    ∃ z : Idx → NetworkNode Supply Port Demand → NetworkNode Supply Port Demand → Fin T → ℝ,
    ∃ v : Idx → Port → Fin T → ℝ,
      IsCCGMultiCutMasterFeasible P S' ξ_S x y α_vec β₁ β₂ Φ₁ Φ₂ h z v ∧
      ccgMultiCutMasterObj P barMu lamL x y α_vec β₁ β₂ Φ₁ Φ₂ =
        robustObjective P (fun x _ ↦ unboundedLocMoment barMu lamL x) x y := by
  classical
  obtain ⟨α, β₁, β₂, Φ₁, Φ₂, hdual, hb1, hb2, hmc, hobj_eq⟩ :=
    exists_ccg_dual_witness hP barMu lamL hfeas hne
  rcases isMomentDualFeasible_iff.mp hdual with ⟨hdual1, hdual2, hdual_cut⟩
  have hy_cap : ∀ i t, y i t ≤ max 0 (P.capLimit i t) :=
    fun i t ↦ (hfeas.y_le_capLimit hP.capLimit_nonneg i t).trans (le_max_right _ _)
  let α_vec : Fin T → ℝ := fun t ↦ ccgPeriodSubproblemVal P y β₁ β₂ t
  have hsum_α_le : ∑ t : Fin T, α_vec t ≤ α := by
    dsimp [α_vec]
    rw [← ccgSubproblemVal_eq_sum_period hP hfeas.y_nonneg hy_cap β₁ β₂]
    obtain ⟨ξ_star, hξ_star_mem, hξ_star_eq, _⟩ :=
      exists_mem_demandSupport_eq_ccgSubproblemVal hP hfeas.y_nonneg hy_cap β₁ β₂
    rw [← hξ_star_eq]
    linarith [hdual_cut ξ_star hξ_star_mem]
  have hsum_α_ge : α ≤ ∑ t : Fin T, α_vec t := by
    have hdual_mc : IsMomentDualFeasible P y (∑ t : Fin T, α_vec t) β₁ β₂ := by
      refine isMomentDualFeasible_iff.mpr ⟨hdual1, hdual2, fun ξ hξ ↦ ?_⟩
      obtain ⟨_, _, _, hle⟩ :=
        exists_mem_demandSupport_eq_ccgSubproblemVal hP hfeas.y_nonneg hy_cap β₁ β₂
      have hsub_le := hle ξ hξ
      rw [ccgSubproblemVal_eq_sum_period hP hfeas.y_nonneg hy_cap β₁ β₂] at hsub_le
      dsimp [α_vec]; linarith
    have hweak := worstCaseExpectedCost_le_momentDualObjective hP hfeas.y_nonneg hne hdual_mc
    rw [locationReformulationObj_eq_momentDualObjective P barMu lamL hfeas.x_isBinary hmc]
      at hobj_eq
    have hwc_eq : worstCaseExpectedCost P (unboundedLocMoment barMu lamL x) y =
        momentDualObjective P (unboundedLocMoment barMu lamL x) α β₁ β₂ := by
      rw [robustObjective_apply] at hobj_eq; linarith
    rw [hwc_eq, momentDualObjective_apply, momentDualObjective_apply] at hweak
    linarith
  have hsum_eq : ∑ t : Fin T, α_vec t = α := le_antisymm hsum_α_le hsum_α_ge
  have hξ_nn : ∀ k ∈ S', ∀ j t, 0 ≤ ξ_S k j t :=
    fun k hk j t ↦ (hP.demandLow_nonneg j t).trans (mem_demandSupport_iff.mp (hS'_supp k hk) j t).1
  have hex : ∀ k : Idx, ∃ q : SubproblemFlowTuple Supply Port Demand T,
      k ∈ S' → ∀ t : Fin T,
        IsPeriodSubproblemFeasible y t (fun j ↦ ξ_S k j t) (fun i ↦ q.1 i t)
          (fun u w ↦ q.2.1 u w t) (fun p ↦ q.2.2 p t) ∧
        periodSubproblemObj P t (fun j ↦ ξ_S k j t) (fun i ↦ q.1 i t)
          (fun u w ↦ q.2.1 u w t) (fun p ↦ q.2.2 p t) -
          ∑ j : Demand, (β₁ j t - β₂ j t) * ξ_S k j t ≤ α_vec t := fun k ↦ by
    by_cases hk : k ∈ S'
    · obtain ⟨hk_h, hk_z, hk_v, hf_k, heq_k⟩ :=
        exists_feasible_recourseValue_eq P hfeas.y_nonneg (hξ_nn k hk)
      refine ⟨(hk_h, hk_z, hk_v), fun _ t ↦ ⟨isSubproblemFeasible_iff_forall_period.mp hf_k t, ?_⟩⟩
      have hper_eq : periodSubproblemObj P t (fun j ↦ ξ_S k j t) (fun i ↦ hk_h i t)
          (fun u w ↦ hk_z u w t) (fun p ↦ hk_v p t) =
          periodRecourseValue P y (fun j ↦ ξ_S k j t) t := by
        have hf_t := isSubproblemFeasible_iff_forall_period.mp hf_k t
        have hle_t := periodRecourseValue_le_of_feasible P hf_t
        by_contra hne_t
        have hlt_t : periodRecourseValue P y (fun j ↦ ξ_S k j t) t <
            periodSubproblemObj P t (fun j ↦ ξ_S k j t) (fun i ↦ hk_h i t)
              (fun u w ↦ hk_z u w t) (fun p ↦ hk_v p t) := lt_of_le_of_ne hle_t (Ne.symm hne_t)
        have hsum_lt : ∑ t' : Fin T, periodRecourseValue P y (fun j ↦ ξ_S k j t') t' <
            ∑ t' : Fin T, periodSubproblemObj P t' (fun j ↦ ξ_S k j t') (fun i ↦ hk_h i t')
              (fun u w ↦ hk_z u w t') (fun p ↦ hk_v p t') :=
          Finset.sum_lt_sum (fun t' _ ↦ periodRecourseValue_le_of_feasible P
            (isSubproblemFeasible_iff_forall_period.mp hf_k t')) ⟨t, Finset.mem_univ t, hlt_t⟩
        rw [← recourseValue_eq_sum_periodRecourseValue P hfeas.y_nonneg (hξ_nn k hk),
          ← subproblemObj_eq_sum_periodSubproblemObj] at hsum_lt
        linarith
      rw [hper_eq]
      obtain ⟨_, _, _, hle_t⟩ :=
        exists_mem_periodBox_eq_ccgPeriodSubproblemVal hP hfeas.y_nonneg β₁ β₂ t
      exact hle_t (fun j ↦ ξ_S k j t) (fun j _ ↦ mem_demandSupport_iff.mp (hS'_supp k hk) j t)
    · exact ⟨(0, 0, 0), fun hk' ↦ absurd hk' hk⟩
  choose q hq using hex
  refine ⟨α_vec, β₁, β₂, Φ₁, Φ₂, fun k ↦ (q k).1, fun k ↦ (q k).2.1, fun k ↦ (q k).2.2,
    ⟨hfeas, hb1, hb2, hmc, fun k hk t ↦ hq k hk t⟩, ?_⟩
  rwa [ccgMultiCutMasterObj_def, hsum_eq]

/-- **Strict Multi-Cut Improvement**: on a concrete `T = 2`, 2-scenario well-posed program,
the multi-cut master relaxation achieves a strictly tighter (larger) epigraph lower bound
`∑ t, α_vec t` than the single-cut master epigraph `α` (`SingleCutLB < MultiCutLB`). -/
theorem exists_multiCut_strictly_tighter_than_singleCut :
    ∃ (P : HydrogenExpansionProgram Unit Unit Unit 2) (ξ_S : Fin 2 → Unit → Fin 2 → ℝ)
      (x y : Unit → Fin 2 → ℝ) (β₁ β₂ : Unit → Fin 2 → ℝ)
      (Φ₁ Φ₂ : Unit → Unit → Fin 2 → ℝ),
      IsWellPosedProgram P ∧
      (∀ k, ξ_S k ∈ demandSupport P) ∧
      IsFirstStageFeasible P x y ∧
      (∀ j t, 0 ≤ β₁ j t ∧ β₁ j t ≤ validBetaBound P t) ∧
      (∀ j t, 0 ≤ β₂ j t ∧ β₂ j t ≤ validBetaBound P t) ∧
      IsMcCormickFeasible (validBetaBoundFn P) (validBetaBoundFn P) x β₁ β₂ Φ₁ Φ₂ ∧
      (∃ α_sc h_sc z_sc v_sc,
        IsCCGMasterFeasible P Finset.univ ξ_S x y α_sc β₁ β₂ Φ₁ Φ₂ h_sc z_sc v_sc ∧
        ∀ α_vec h_mc z_mc v_mc,
          IsCCGMultiCutMasterFeasible P Finset.univ ξ_S x y α_vec β₁ β₂ Φ₁ Φ₂ h_mc z_mc v_mc →
          α_sc < ∑ t : Fin 2, α_vec t) := by
  let P : HydrogenExpansionProgram Unit Unit Unit 2 :=
    { setupCost := 0, varCapCost := 0, capLimit := fun _ _ ↦ 2,
      prodCost := 0, importCost := fun _ t ↦ if t = 0 then 1 else 2,
      transCost := 0, revenue := 0,
      demandLow := fun _ _ ↦ 0, demandHigh := fun _ _ ↦ 1, meanRadius := 0 }
  let ξ_S : Fin 2 → Unit → Fin 2 → ℝ := fun k _ t ↦
    if (k = 0 ∧ t = 0) ∨ (k = 1 ∧ t = 1) then 1 else 0
  let x : Unit → Fin 2 → ℝ := 0
  let y : Unit → Fin 2 → ℝ := 0
  let β₁ : Unit → Fin 2 → ℝ := 0
  let β₂ : Unit → Fin 2 → ℝ := 0
  let Φ₁ : Unit → Unit → Fin 2 → ℝ := 0
  let Φ₂ : Unit → Unit → Fin 2 → ℝ := 0
  have hP : IsWellPosedProgram P := isWellPosedProgram_iff.mpr
    ⟨fun _ _ ↦ by norm_num, fun _ _ ↦ le_rfl, fun _ _ ↦ by norm_num, fun _ _ ↦ le_rfl⟩
  have hsupp : ∀ k, ξ_S k ∈ demandSupport P := fun k ↦ mem_demandSupport_iff.mpr fun _ t ↦ by
    fin_cases k <;> fin_cases t <;> norm_num [P, ξ_S]
  have hfeas : IsFirstStageFeasible P x y := isFirstStageFeasible_zero P
  have hb1 : ∀ j t, 0 ≤ β₁ j t ∧ β₁ j t ≤ validBetaBound P t :=
    fun j t ↦ ⟨le_rfl, (validBetaBound_pos P t).le⟩
  have hb2 : ∀ j t, 0 ≤ β₂ j t ∧ β₂ j t ≤ validBetaBound P t :=
    fun j t ↦ ⟨le_rfl, (validBetaBound_pos P t).le⟩
  have hmc : IsMcCormickFeasible (validBetaBoundFn P) (validBetaBoundFn P) x β₁ β₂ Φ₁ Φ₂ := by
    rw [isMcCormickFeasible_iff]
    refine ⟨fun i j t ↦ ?_, fun i j t ↦ ?_⟩
    · have h0 : (0 : ℝ) ≤ validBetaBoundFn P j t :=
        (validBetaBoundFn_apply P j t).symm ▸ (validBetaBound_pos P t).le
      have hx0 : x i t = 0 := rfl
      have hb0 : β₁ j t = 0 := rfl
      have hf0 : Φ₁ i j t = 0 := rfl
      rw [hx0, hb0, hf0]
      exact ⟨le_rfl, by simp, le_rfl, by simpa using h0⟩
    · have h0 : (0 : ℝ) ≤ validBetaBoundFn P j t :=
        (validBetaBoundFn_apply P j t).symm ▸ (validBetaBound_pos P t).le
      have hx0 : x i t = 0 := rfl
      have hb0 : β₂ j t = 0 := rfl
      have hf0 : Φ₂ i j t = 0 := rfl
      rw [hx0, hb0, hf0]
      exact ⟨le_rfl, by simp, le_rfl, by simpa using h0⟩
  let h_sc : Fin 2 → Unit → Fin 2 → ℝ := 0
  let z_sc : Fin 2 → NetworkNode Unit Unit Unit → NetworkNode Unit Unit Unit → Fin 2 → ℝ :=
    fun k u w t ↦ match u, w with
      | Sum.inr (Sum.inl ()), Sum.inr (Sum.inr ()) => ξ_S k () t
      | _, _ => 0
  let v_sc : Fin 2 → Unit → Fin 2 → ℝ := fun k _ t ↦ ξ_S k () t
  have hsc_feas : IsCCGMasterFeasible P Finset.univ ξ_S x y 2 β₁ β₂ Φ₁ Φ₂ h_sc z_sc v_sc := by
    refine ⟨hfeas, hb1, hb2, hmc, isDiscreteRecourseFeasible_iff.mpr fun k _ ↦
      ⟨isSubproblemFeasible_iff.mpr ⟨fun _ _ ↦ by rw [cumCapacity_def]; simp [h_sc, y],
      fun _ _ ↦ by
        rw [Finset.univ_unique, Finset.sum_singleton]
        simp [h_sc, z_sc, supplyNode_def, demandNode_def],
      fun _ _ ↦ by
        rw [Finset.univ_unique, Finset.sum_singleton]
        simp [v_sc, z_sc, portNode_def, demandNode_def],
      fun _ _ ↦ by
        simp [Finset.univ_unique, z_sc, supplyNode_def, portNode_def, demandNode_def],
      fun _ _ ↦ le_rfl, fun u w t ↦ ?_, fun _ t ↦ ?_⟩, ?_⟩⟩
    · rcases u with ⟨⟩ | (⟨⟩ | ⟨⟩) <;> rcases w with ⟨⟩ | (⟨⟩ | ⟨⟩)
      all_goals dsimp only [z_sc]
      all_goals first
        | exact le_rfl
        | exact ((hP.demandLow_nonneg () t).trans (mem_demandSupport_iff.mp (hsupp k) () t).1)
    · exact (hP.demandLow_nonneg () t).trans (mem_demandSupport_iff.mp (hsupp k) () t).1
    · rw [subproblemObj_def]
      fin_cases k <;>
        norm_num [Fin.sum_univ_two, P, ξ_S, h_sc, v_sc, z_sc, supplyNode_def, portNode_def,
          demandNode_def, β₁, β₂]
  refine ⟨P, ξ_S, x, y, β₁, β₂, Φ₁, Φ₂, hP, hsupp, hfeas, hb1, hb2, hmc,
    2, h_sc, z_sc, v_sc, hsc_feas, fun α_vec h_mc z_mc v_mc hmc_feas ↦ ?_⟩
  have hc0 := hmc_feas.2.2.2.2 0 (Finset.mem_univ 0) 0
  have hc1 := hmc_feas.2.2.2.2 1 (Finset.mem_univ 1) 1
  have hval0 : 1 ≤ α_vec 0 := by
    have hv : v_mc 0 () 0 = 1 := by
      rcases isPeriodSubproblemFeasible_iff.mp hc0.1 with ⟨hf1, hf2, hf3, hf4, hf5, hf6, _⟩
      have h1 := hf1 ()
      have h2 := hf2 ()
      have h3 := hf3 ()
      have h4 := hf4 ()
      rw [cumCapacity_def] at h1
      have h1' : h_mc 0 () 0 ≤ 0 := by simpa [y] using h1
      have hnn_h : 0 ≤ h_mc 0 () 0 := hf5 ()
      have hnn_z : 0 ≤ z_mc 0 (supplyNode ()) (demandNode ()) 0 := hf6 _ _
      simp only [Finset.univ_unique, Finset.sum_singleton] at h2 h3 h4
      have h4' : z_mc 0 (supplyNode ()) (demandNode ()) 0 +
          z_mc 0 (portNode ()) (demandNode ()) 0 = 1 := by
        simpa [ξ_S] using h4
      have hz0 : z_mc 0 (supplyNode ()) (demandNode ()) 0 = 0 := by linarith
      have hv0 : v_mc 0 () 0 = z_mc 0 (portNode ()) (demandNode ()) 0 := by
        simpa using h3
      linarith
    have hobj : 1 ≤ periodSubproblemObj P 0 (fun j ↦ ξ_S 0 j 0) (fun i ↦ h_mc 0 i 0)
        (fun u w ↦ z_mc 0 u w 0) (fun p ↦ v_mc 0 p 0) -
        ∑ j : Unit, (β₁ j 0 - β₂ j 0) * ξ_S 0 j 0 := by
      rw [periodSubproblemObj_def]
      simp only [Finset.univ_unique, Fin.isValue, Finset.sum_singleton, P,
        Pi.zero_apply, ↓reduceIte, zero_mul, one_mul, sub_zero, add_zero, zero_add, β₁, β₂]
      linarith
    linarith [hc0.2]
  have hval1 : 2 ≤ α_vec 1 := by
    have hv : v_mc 1 () 1 = 1 := by
      rcases isPeriodSubproblemFeasible_iff.mp hc1.1 with ⟨hf1, hf2, hf3, hf4, hf5, hf6, _⟩
      have h1 := hf1 ()
      have h2 := hf2 ()
      have h3 := hf3 ()
      have h4 := hf4 ()
      rw [cumCapacity_def] at h1
      have h1' : h_mc 1 () 1 ≤ 0 := by simpa [y] using h1
      have hnn_h : 0 ≤ h_mc 1 () 1 := hf5 ()
      have hnn_z : 0 ≤ z_mc 1 (supplyNode ()) (demandNode ()) 1 := hf6 _ _
      simp only [Finset.univ_unique, Finset.sum_singleton] at h2 h3 h4
      have h4' : z_mc 1 (supplyNode ()) (demandNode ()) 1 +
          z_mc 1 (portNode ()) (demandNode ()) 1 = 1 := by
        simpa [ξ_S] using h4
      have hz0 : z_mc 1 (supplyNode ()) (demandNode ()) 1 = 0 := by linarith
      have hv0 : v_mc 1 () 1 = z_mc 1 (portNode ()) (demandNode ()) 1 := by
        simpa using h3
      linarith
    have hobj : 2 ≤ periodSubproblemObj P 1 (fun j ↦ ξ_S 1 j 1) (fun i ↦ h_mc 1 i 1)
        (fun u w ↦ z_mc 1 u w 1) (fun p ↦ v_mc 1 p 1) -
        ∑ j : Unit, (β₁ j 1 - β₂ j 1) * ξ_S 1 j 1 := by
      rw [periodSubproblemObj_def]
      have hite : (if (1 : Fin 2) = 0 then (1 : ℝ) else 2) = 2 := by
        rw [ite_eq_right]; intro h; exact absurd h (by decide)
      simp only [Finset.univ_unique, Fin.isValue, Finset.sum_singleton, P, Pi.zero_apply,
        hite, zero_mul, sub_zero, add_zero, zero_add, β₁, β₂]
      linarith
    linarith [hc1.2]
  rw [Fin.sum_univ_two]
  linarith

/-- Predetermined single-spike warm-start scenario where node `j₀` at period `t₀` attains its
upper demand bound `P.demandHigh j₀ t₀` and all other `(j, t)` stay at `P.demandLow j t`. -/
def singleSpikeScenario {Supply Port Demand : Type*} {T : ℕ}
    [DecidableEq Demand] (P : HydrogenExpansionProgram Supply Port Demand T)
    (j₀ : Demand) (t₀ : Fin T) : Demand → Fin T → ℝ :=
  fun j t ↦ if j = j₀ ∧ t = t₀ then P.demandHigh j t else P.demandLow j t

lemma singleSpikeScenario_def {Supply Port Demand : Type*} {T : ℕ}
    [DecidableEq Demand] (P : HydrogenExpansionProgram Supply Port Demand T)
    (j₀ : Demand) (t₀ : Fin T) (j : Demand) (t : Fin T) :
    singleSpikeScenario P j₀ t₀ j t =
      if j = j₀ ∧ t = t₀ then P.demandHigh j t else P.demandLow j t := by rfl

/-- Every predetermined single-spike scenario `singleSpikeScenario P j₀ t₀` belongs to
`demandSupport P` when `P` is well-posed. -/
theorem singleSpikeScenario_mem_demandSupport {Supply Port Demand : Type*} {T : ℕ}
    [DecidableEq Demand] {P : HydrogenExpansionProgram Supply Port Demand T}
    (hP : IsWellPosedProgram P) (j₀ : Demand) (t₀ : Fin T) :
    singleSpikeScenario P j₀ t₀ ∈ demandSupport P := by
  rw [mem_demandSupport_iff]
  intro j t; dsimp [singleSpikeScenario]; split_ifs
  · exact ⟨hP.demandLow_le_demandHigh j t, le_rfl⟩
  · exact ⟨le_rfl, hP.demandLow_le_demandHigh j t⟩

/-- Injectivity of `(j, t) ↦ singleSpikeScenario P j t` when `P.demandLow < P.demandHigh` at all
coordinates. -/
theorem singleSpikeScenario_injective {Supply Port Demand : Type*} {T : ℕ}
    [DecidableEq Demand] {P : HydrogenExpansionProgram Supply Port Demand T}
    (hlt : ∀ j t, P.demandLow j t < P.demandHigh j t) :
    Function.Injective (fun p : Demand × Fin T ↦ singleSpikeScenario P p.1 p.2) := by
  rintro ⟨j₁, t₁⟩ ⟨j₂, t₂⟩ heq
  have hpt := congrFun (congrFun heq j₁) t₁
  simp only [singleSpikeScenario, and_self, ↓reduceIte] at hpt
  by_cases h12 : j₁ = j₂ ∧ t₁ = t₂
  · cases h12.1; cases h12.2; rfl
  · simp only [h12, ↓reduceIte] at hpt
    exact absurd hpt (hlt j₁ t₁).ne'

/-- Exact cardinality `|Demand| * T` of the predetermined single-spike warm-start scenario set
when `P.demandLow < P.demandHigh` everywhere. -/
theorem card_image_singleSpikeScenario {Supply Port Demand : Type*}
    [Fintype Demand] [DecidableEq Demand] {T : ℕ}
    {P : HydrogenExpansionProgram Supply Port Demand T}
    (hlt : ∀ j t, P.demandLow j t < P.demandHigh j t) :
    ((Finset.univ : Finset (Demand × Fin T)).image
      (fun p ↦ singleSpikeScenario P p.1 p.2)).card = Fintype.card Demand * T := by
  rw [Finset.card_image_of_injective _ (singleSpikeScenario_injective hlt),
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin]

/-! ### 3. Remark 2: Discrete C&CG Decomposition ((23)) -/

/-- Optimal value of the discrete-support C&CG worst-case scenario separation subproblem over
finite support `(K, ξ)`. -/
noncomputable def discreteCCGSubproblemVal {Supply Port Demand Idx : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    (K : Finset Idx) (ξ : Idx → Demand → Fin T → ℝ)
    (y : Supply → Fin T → ℝ) (β₁ β₂ : Demand → Fin T → ℝ) : ℝ :=
  sSup ((fun k ↦ recourseValue P y (ξ k) -
    ∑ t : Fin T, ∑ j : Demand, (β₁ j t - β₂ j t) * ξ k j t) '' (K : Set Idx))

lemma discreteCCGSubproblemVal_def {Supply Port Demand Idx : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    (K : Finset Idx) (ξ : Idx → Demand → Fin T → ℝ)
    (y : Supply → Fin T → ℝ) (β₁ β₂ : Demand → Fin T → ℝ) :
    discreteCCGSubproblemVal P K ξ y β₁ β₂ =
      sSup ((fun k ↦ recourseValue P y (ξ k) -
        ∑ t : Fin T, ∑ j : Demand, (β₁ j t - β₂ j t) * ξ k j t) '' (K : Set Idx)) := by rfl

/-- Attainment of `discreteCCGSubproblemVal` via `Finset.exists_max_image` when `K.Nonempty`. -/
theorem exists_mem_eq_discreteCCGSubproblemVal {Supply Port Demand Idx : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    {K : Finset Idx} (hK : K.Nonempty) (ξ : Idx → Demand → Fin T → ℝ)
    (y : Supply → Fin T → ℝ) (β₁ β₂ : Demand → Fin T → ℝ) :
    ∃ k_star ∈ K,
      recourseValue P y (ξ k_star) - ∑ t : Fin T, ∑ j : Demand, (β₁ j t - β₂ j t) * ξ k_star j t =
        discreteCCGSubproblemVal P K ξ y β₁ β₂ ∧
      ∀ k ∈ K,
        recourseValue P y (ξ k) - ∑ t : Fin T, ∑ j : Demand, (β₁ j t - β₂ j t) * ξ k j t ≤
          discreteCCGSubproblemVal P K ξ y β₁ β₂ := by
  let g : Idx → ℝ := fun k ↦
    recourseValue P y (ξ k) - ∑ t : Fin T, ∑ j : Demand, (β₁ j t - β₂ j t) * ξ k j t
  obtain ⟨k_star, hk_mem, hmax⟩ := K.exists_max_image g hK
  have hG : IsGreatest (g '' (K : Set Idx)) (g k_star) :=
    ⟨⟨k_star, hk_mem, rfl⟩, fun _ ⟨k, hk, heq⟩ ↦ heq ▸ hmax k hk⟩
  have heq : discreteCCGSubproblemVal P K ξ y β₁ β₂ = g k_star := by
    rw [discreteCCGSubproblemVal_def]; exact hG.csSup_eq
  refine ⟨k_star, hk_mem, heq.symm, fun k hk ↦ ?_⟩
  rw [heq]; exact hmax k hk

/-- Feasibility predicate for the discrete-support C&CG master problem over a scenario subset `S'`
of a finite scenario support `(K, ξ)`, using the discrete dual multiplier bound
`validDiscreteBetaBound P K ξ`. -/
def IsDiscreteCCGMasterFeasible {Supply Port Demand Idx : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    (K S' : Finset Idx) (ξ : Idx → Demand → Fin T → ℝ)
    (x y : Supply → Fin T → ℝ) (α : ℝ) (β₁ β₂ : Demand → Fin T → ℝ)
    (Φ₁ Φ₂ : Supply → Demand → Fin T → ℝ)
    (h : Idx → Supply → Fin T → ℝ)
    (z : Idx → NetworkNode Supply Port Demand → NetworkNode Supply Port Demand → Fin T → ℝ)
    (v : Idx → Port → Fin T → ℝ) : Prop :=
  IsFirstStageFeasible P x y ∧
  (∀ j t, 0 ≤ β₁ j t ∧ β₁ j t ≤ validDiscreteBetaBound P K ξ) ∧
  (∀ j t, 0 ≤ β₂ j t ∧ β₂ j t ≤ validDiscreteBetaBound P K ξ) ∧
  IsMcCormickFeasible (validDiscreteBetaBoundFn P K ξ) (validDiscreteBetaBoundFn P K ξ)
    x β₁ β₂ Φ₁ Φ₂ ∧
  IsDiscreteRecourseFeasible P S' ξ y α β₁ β₂ h z v

lemma isDiscreteCCGMasterFeasible_def {Supply Port Demand Idx : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    (K S' : Finset Idx) (ξ : Idx → Demand → Fin T → ℝ)
    (x y : Supply → Fin T → ℝ) (α : ℝ) (β₁ β₂ : Demand → Fin T → ℝ)
    (Φ₁ Φ₂ : Supply → Demand → Fin T → ℝ)
    (h : Idx → Supply → Fin T → ℝ)
    (z : Idx → NetworkNode Supply Port Demand → NetworkNode Supply Port Demand → Fin T → ℝ)
    (v : Idx → Port → Fin T → ℝ) :
    IsDiscreteCCGMasterFeasible P K S' ξ x y α β₁ β₂ Φ₁ Φ₂ h z v =
      (IsFirstStageFeasible P x y ∧
      (∀ j t, 0 ≤ β₁ j t ∧ β₁ j t ≤ validDiscreteBetaBound P K ξ) ∧
      (∀ j t, 0 ≤ β₂ j t ∧ β₂ j t ≤ validDiscreteBetaBound P K ξ) ∧
      IsMcCormickFeasible (validDiscreteBetaBoundFn P K ξ) (validDiscreteBetaBoundFn P K ξ)
        x β₁ β₂ Φ₁ Φ₂ ∧
      IsDiscreteRecourseFeasible P S' ξ y α β₁ β₂ h z v) := by rfl

@[simp, grind =]
lemma isDiscreteCCGMasterFeasible_iff {Supply Port Demand Idx : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    {P : HydrogenExpansionProgram Supply Port Demand T}
    {K S' : Finset Idx} {ξ : Idx → Demand → Fin T → ℝ}
    {x y : Supply → Fin T → ℝ} {α : ℝ} {β₁ β₂ : Demand → Fin T → ℝ}
    {Φ₁ Φ₂ : Supply → Demand → Fin T → ℝ}
    {h : Idx → Supply → Fin T → ℝ}
    {z : Idx → NetworkNode Supply Port Demand → NetworkNode Supply Port Demand → Fin T → ℝ}
    {v : Idx → Port → Fin T → ℝ} :
    IsDiscreteCCGMasterFeasible P K S' ξ x y α β₁ β₂ Φ₁ Φ₂ h z v ↔
      IsFirstStageFeasible P x y ∧
      (∀ j t, 0 ≤ β₁ j t ∧ β₁ j t ≤ validDiscreteBetaBound P K ξ) ∧
      (∀ j t, 0 ≤ β₂ j t ∧ β₂ j t ≤ validDiscreteBetaBound P K ξ) ∧
      IsMcCormickFeasible (validDiscreteBetaBoundFn P K ξ) (validDiscreteBetaBoundFn P K ξ)
        x β₁ β₂ Φ₁ Φ₂ ∧
      IsDiscreteRecourseFeasible P S' ξ y α β₁ β₂ h z v := .rfl

/-- Scenario-subset monotonicity for `IsDiscreteCCGMasterFeasible`: any tuple feasible for `S₂`
remains feasible for every subset `S₁ ⊆ S₂`. -/
theorem isDiscreteCCGMasterFeasible_mono {Supply Port Demand Idx : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    {P : HydrogenExpansionProgram Supply Port Demand T}
    {K S₁ S₂ : Finset Idx} (hsub : S₁ ⊆ S₂) {ξ : Idx → Demand → Fin T → ℝ}
    {x y : Supply → Fin T → ℝ} {α : ℝ} {β₁ β₂ : Demand → Fin T → ℝ}
    {Φ₁ Φ₂ : Supply → Demand → Fin T → ℝ}
    {h : Idx → Supply → Fin T → ℝ}
    {z : Idx → NetworkNode Supply Port Demand → NetworkNode Supply Port Demand → Fin T → ℝ}
    {v : Idx → Port → Fin T → ℝ}
    (hf : IsDiscreteCCGMasterFeasible P K S₂ ξ x y α β₁ β₂ Φ₁ Φ₂ h z v) :
    IsDiscreteCCGMasterFeasible P K S₁ ξ x y α β₁ β₂ Φ₁ Φ₂ h z v :=
  ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1,
    isDiscreteRecourseFeasible_iff.mpr fun k hk ↦
      isDiscreteRecourseFeasible_iff.mp hf.2.2.2.2 k (hsub hk)⟩

/-- Unconditional discrete C&CG master lower-bound validity: for any subset `S' ⊆ K` of a discrete
support `(K, ξ)` contained in `demandSupport P`, every first-stage feasible `(x, y)` with nonempty
discrete ambiguity set extends to a tuple satisfying `IsDiscreteCCGMasterFeasible P K S' ξ` whose
master objective equals `discreteRobustObjective`. -/
theorem discreteCCGMaster_lower_bound {Supply Port Demand Idx : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] [Nonempty Port] {T : ℕ}
    {P : HydrogenExpansionProgram Supply Port Demand T} (hP : IsWellPosedProgram P)
    {S' K : Finset Idx} (hsub : S' ⊆ K) (ξ : Idx → Demand → Fin T → ℝ)
    (hK_supp : ∀ k ∈ K, ξ k ∈ demandSupport P)
    (barMu : Demand → Fin T → ℝ) (lamL : Supply → Demand → ℝ)
    {x y : Supply → Fin T → ℝ} (hfeas : IsFirstStageFeasible P x y)
    (h_ne : ∃ π : Idx → ℝ, (∀ k ∈ K, 0 ≤ π k) ∧ ∑ k ∈ K, π k = 1 ∧
      ∀ j t, unboundedLocMoment barMu lamL x j t - P.meanRadius j t ≤
          ∑ k ∈ K, π k * ξ k j t ∧
        ∑ k ∈ K, π k * ξ k j t ≤
          unboundedLocMoment barMu lamL x j t + P.meanRadius j t) :
    ∃ α : ℝ, ∃ β₁ β₂ : Demand → Fin T → ℝ, ∃ Φ₁ Φ₂ : Supply → Demand → Fin T → ℝ,
    ∃ h : Idx → Supply → Fin T → ℝ,
    ∃ z : Idx → NetworkNode Supply Port Demand → NetworkNode Supply Port Demand → Fin T → ℝ,
    ∃ v : Idx → Port → Fin T → ℝ,
      IsDiscreteCCGMasterFeasible P K S' ξ x y α β₁ β₂ Φ₁ Φ₂ h z v ∧
      locationReformulationObj P barMu lamL x y α β₁ β₂ Φ₁ Φ₂ =
        discreteRobustObjective P K ξ (fun x _ ↦ unboundedLocMoment barMu lamL x) x y := by
  classical
  have hy_cap : ∀ i t, y i t ≤ max 0 (P.capLimit i t) := fun i t ↦
    (hfeas.y_le_capLimit hP.capLimit_nonneg i t).trans (le_max_right _ _)
  obtain ⟨α, β₁, β₂, hb1, hb2, hcut, heq_dual⟩ :=
    exists_discreteOptimalDual_le_validDiscreteBetaBound hP K ξ hK_supp hfeas.y_nonneg hy_cap h_ne
  let Φ₁ : Supply → Demand → Fin T → ℝ := fun i j t ↦ x i t * β₁ j t
  let Φ₂ : Supply → Demand → Fin T → ℝ := fun i j t ↦ x i t * β₂ j t
  have hmc : IsMcCormickFeasible (validDiscreteBetaBoundFn P K ξ) (validDiscreteBetaBoundFn P K ξ)
      x β₁ β₂ Φ₁ Φ₂ :=
    exists_isMcCormickFeasible_eq
      (βbar₁ := validDiscreteBetaBoundFn P K ξ) (βbar₂ := validDiscreteBetaBoundFn P K ξ)
      hfeas.x_isBinary (fun j t ↦ (hb1 j t).1)
      (fun j t ↦ (validDiscreteBetaBoundFn_apply P K ξ j t).symm ▸ (hb1 j t).2)
      (fun j t ↦ (hb2 j t).1)
      (fun j t ↦ (validDiscreteBetaBoundFn_apply P K ξ j t).symm ▸ (hb2 j t).2)
  have hex_rec : ∀ k : Idx, ∃ q : SubproblemFlowTuple Supply Port Demand T,
      k ∈ S' → IsSubproblemFeasible y (ξ k) q.1 q.2.1 q.2.2 ∧
        subproblemObj P (ξ k) q.1 q.2.1 q.2.2 ≤
          α + ∑ t : Fin T, ∑ j : Demand, (β₁ j t - β₂ j t) * ξ k j t := fun k ↦ by
    by_cases hk : k ∈ S'
    · have hkK := hsub hk
      have hξ_nn : ∀ j t, 0 ≤ ξ k j t :=
        fun j t ↦ (hP.demandLow_nonneg j t).trans
          (mem_demandSupport_iff.mp (hK_supp k hkK) j t).1
      obtain ⟨hk_h, hk_z, hk_v, hf_k, heq_k⟩ :=
        exists_feasible_recourseValue_eq P hfeas.y_nonneg hξ_nn
      exact ⟨(hk_h, hk_z, hk_v), fun _ ↦ ⟨hf_k, heq_k.le.trans (hcut k hkK)⟩⟩
    · exact ⟨(0, 0, 0), fun hk' ↦ absurd hk' hk⟩
  choose q hq using hex_rec
  refine ⟨α, β₁, β₂, Φ₁, Φ₂, fun k ↦ (q k).1, fun k ↦ (q k).2.1, fun k ↦ (q k).2.2,
    ⟨hfeas, hb1, hb2, hmc, isDiscreteRecourseFeasible_iff.mpr fun k hk ↦ hq k hk⟩, ?_⟩
  rw [locationReformulationObj_eq_momentDualObjective P barMu lamL hfeas.x_isBinary hmc,
    heq_dual, discreteRobustObjective_def]

/-- Any value `z_MP` lower-bounding `locationReformulationObj` across all points satisfying
`IsDiscreteCCGMasterFeasible P K S' ξ` lower-bounds `discreteRobustObjective` at every first-stage
feasible `(x', y')` with nonempty discrete ambiguity set. -/
theorem discreteCCGMaster_le_discreteRobustObjective {Supply Port Demand Idx : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] [Nonempty Port] {T : ℕ}
    {P : HydrogenExpansionProgram Supply Port Demand T} (hP : IsWellPosedProgram P)
    {S' K : Finset Idx} (hsub : S' ⊆ K) (ξ : Idx → Demand → Fin T → ℝ)
    (hK_supp : ∀ k ∈ K, ξ k ∈ demandSupport P)
    (barMu : Demand → Fin T → ℝ) (lamL : Supply → Demand → ℝ)
    {z_MP : ℝ}
    (hz : ∀ x y α β₁ β₂ Φ₁ Φ₂ h z v,
      IsDiscreteCCGMasterFeasible P K S' ξ x y α β₁ β₂ Φ₁ Φ₂ h z v →
      z_MP ≤ locationReformulationObj P barMu lamL x y α β₁ β₂ Φ₁ Φ₂)
    {x' y' : Supply → Fin T → ℝ} (hfeas' : IsFirstStageFeasible P x' y')
    (h_ne' : ∃ π : Idx → ℝ, (∀ k ∈ K, 0 ≤ π k) ∧ ∑ k ∈ K, π k = 1 ∧
      ∀ j t, unboundedLocMoment barMu lamL x' j t - P.meanRadius j t ≤
          ∑ k ∈ K, π k * ξ k j t ∧
        ∑ k ∈ K, π k * ξ k j t ≤
          unboundedLocMoment barMu lamL x' j t + P.meanRadius j t) :
    z_MP ≤ discreteRobustObjective P K ξ (fun x _ ↦ unboundedLocMoment barMu lamL x) x' y' := by
  obtain ⟨α, β₁, β₂, Φ₁, Φ₂, h, z, v, hf, heq⟩ :=
    discreteCCGMaster_lower_bound hP hsub ξ hK_supp barMu lamL hfeas' h_ne'
  exact heq ▸ hz x' y' α β₁ β₂ Φ₁ Φ₂ h z v hf

private lemma discreteRobustObjective_le_locationReformulationObj_of_cut
    {Supply Port Demand Idx : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    {P : HydrogenExpansionProgram Supply Port Demand T}
    (K : Finset Idx) (ξ : Idx → Demand → Fin T → ℝ)
    (barMu : Demand → Fin T → ℝ) (lamL : Supply → Demand → ℝ)
    {βbar₁ βbar₂ : Demand → Fin T → ℝ}
    {x y : Supply → Fin T → ℝ} (hx : ∀ i t, Optimization.IsBinary (x i t))
    {α : ℝ} {β₁ β₂ : Demand → Fin T → ℝ}
    (hβ₁ : ∀ j t, 0 ≤ β₁ j t) (hβ₂ : ∀ j t, 0 ≤ β₂ j t)
    {Φ₁ Φ₂ : Supply → Demand → Fin T → ℝ}
    (hmc : IsMcCormickFeasible βbar₁ βbar₂ x β₁ β₂ Φ₁ Φ₂)
    (hcut : ∀ k ∈ K, recourseValue P y (ξ k) ≤
      α + ∑ t : Fin T, ∑ j : Demand, (β₁ j t - β₂ j t) * ξ k j t)
    (hπ_ne : ∃ π : Idx → ℝ, (∀ k ∈ K, 0 ≤ π k) ∧ ∑ k ∈ K, π k = 1 ∧
      ∀ j t, unboundedLocMoment barMu lamL x j t - P.meanRadius j t ≤
          ∑ k ∈ K, π k * ξ k j t ∧
        ∑ k ∈ K, π k * ξ k j t ≤
          unboundedLocMoment barMu lamL x j t + P.meanRadius j t) :
    discreteRobustObjective P K ξ (fun x _ ↦ unboundedLocMoment barMu lamL x) x y ≤
      locationReformulationObj P barMu lamL x y α β₁ β₂ Φ₁ Φ₂ := by
  rw [locationReformulationObj_eq_momentDualObjective P barMu lamL hx hmc,
    discreteRobustObjective_def, discreteWorstCaseExpectedCost_def]
  refine add_le_add_right ?_ _
  obtain ⟨π₀, hπ₀⟩ := hπ_ne
  refine csSup_le ⟨_, ⟨π₀, hπ₀.1, hπ₀.2.1, hπ₀.2.2, rfl⟩⟩ ?_
  rintro _ ⟨π, hπ_nn, hπ_sum, hπ_bds, rfl⟩
  have h1 : ∑ k ∈ K, π k * recourseValue P y (ξ k) ≤
      ∑ k ∈ K, π k * (α + ∑ t : Fin T, ∑ j : Demand, (β₁ j t - β₂ j t) * ξ k j t) :=
    Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (hcut k hk) (hπ_nn k hk)
  have h2 : ∑ k ∈ K, π k * (α + ∑ t : Fin T, ∑ j : Demand, (β₁ j t - β₂ j t) * ξ k j t) =
      α + ∑ t : Fin T, ∑ j : Demand, (β₁ j t - β₂ j t) * (∑ k ∈ K, π k * ξ k j t) := by
    simp only [mul_add, Finset.sum_add_distrib]
    have ha : ∑ k ∈ K, π k * α = α := by rw [← Finset.sum_mul, hπ_sum, one_mul]
    rw [ha]; congr 1
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have h3 : α + ∑ t : Fin T, ∑ j : Demand, (β₁ j t - β₂ j t) * (∑ k ∈ K, π k * ξ k j t) ≤
      momentDualObjective P (unboundedLocMoment barMu lamL x) α β₁ β₂ := by
    rw [momentDualObjective_def]
    refine add_le_add_right (Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun j _ ↦ ?_) α
    have ha := mul_le_mul_of_nonneg_left (hπ_bds j t).2 (hβ₁ j t)
    have hb := mul_le_mul_of_nonneg_left (hπ_bds j t).1 (hβ₂ j t)
    linarith
  linarith

/-- Weak duality at full scenario enumeration (`S' = K`): any tuple satisfying
`IsDiscreteCCGMasterFeasible P K K ξ` has objective at least `discreteRobustObjective` whenever the
discrete ambiguity set is nonempty. -/
theorem discreteRobustObjective_le_of_isDiscreteCCGMasterFeasible_full
    {Supply Port Demand Idx : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    {P : HydrogenExpansionProgram Supply Port Demand T}
    (K : Finset Idx) (ξ : Idx → Demand → Fin T → ℝ)
    (barMu : Demand → Fin T → ℝ) (lamL : Supply → Demand → ℝ)
    {x y : Supply → Fin T → ℝ} {α : ℝ} {β₁ β₂ : Demand → Fin T → ℝ}
    {Φ₁ Φ₂ : Supply → Demand → Fin T → ℝ}
    {h : Idx → Supply → Fin T → ℝ}
    {z : Idx → NetworkNode Supply Port Demand → NetworkNode Supply Port Demand → Fin T → ℝ}
    {v : Idx → Port → Fin T → ℝ}
    (hmp : IsDiscreteCCGMasterFeasible P K K ξ x y α β₁ β₂ Φ₁ Φ₂ h z v)
    (hπ_ne : ∃ π : Idx → ℝ, (∀ k ∈ K, 0 ≤ π k) ∧ ∑ k ∈ K, π k = 1 ∧
      ∀ j t, unboundedLocMoment barMu lamL x j t - P.meanRadius j t ≤
          ∑ k ∈ K, π k * ξ k j t ∧
        ∑ k ∈ K, π k * ξ k j t ≤
          unboundedLocMoment barMu lamL x j t + P.meanRadius j t) :
    discreteRobustObjective P K ξ (fun x _ ↦ unboundedLocMoment barMu lamL x) x y ≤
      locationReformulationObj P barMu lamL x y α β₁ β₂ Φ₁ Φ₂ :=
  discreteRobustObjective_le_locationReformulationObj_of_cut K ξ barMu lamL
    hmp.1.x_isBinary (fun j t ↦ (hmp.2.1 j t).1) (fun j t ↦ (hmp.2.2.1 j t).1) hmp.2.2.2.1
    (fun k hk ↦ (recourseValue_le_of_feasible P
      ((isDiscreteRecourseFeasible_iff.mp hmp.2.2.2.2) k hk).1).trans
        ((isDiscreteRecourseFeasible_iff.mp hmp.2.2.2.2) k hk).2)
    hπ_ne

/-- Candidate upper bound for discrete-support C&CG obtained by substituting
`discreteCCGSubproblemVal P K ξ y β₁ β₂` for the epigraph variable `α`. -/
noncomputable def discreteCCGCandidateUB {Supply Port Demand Idx : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    (K : Finset Idx) (ξ : Idx → Demand → Fin T → ℝ)
    (barMu : Demand → Fin T → ℝ) (lamL : Supply → Demand → ℝ)
    (x y : Supply → Fin T → ℝ) (β₁ β₂ : Demand → Fin T → ℝ)
    (Φ₁ Φ₂ : Supply → Demand → Fin T → ℝ) : ℝ :=
  locationReformulationObj P barMu lamL x y
    (discreteCCGSubproblemVal P K ξ y β₁ β₂) β₁ β₂ Φ₁ Φ₂

lemma discreteCCGCandidateUB_def {Supply Port Demand Idx : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    (K : Finset Idx) (ξ : Idx → Demand → Fin T → ℝ)
    (barMu : Demand → Fin T → ℝ) (lamL : Supply → Demand → ℝ)
    (x y : Supply → Fin T → ℝ) (β₁ β₂ : Demand → Fin T → ℝ)
    (Φ₁ Φ₂ : Supply → Demand → Fin T → ℝ) :
    discreteCCGCandidateUB P K ξ barMu lamL x y β₁ β₂ Φ₁ Φ₂ =
      locationReformulationObj P barMu lamL x y
        (discreteCCGSubproblemVal P K ξ y β₁ β₂) β₁ β₂ Φ₁ Φ₂ := by rfl

/-- Discrete C&CG candidate upper-bound validity: for any first-stage feasible `(x, y)`,
`β₁, β₂ ≥ 0`, and McCormick envelopes `(Φ₁, Φ₂)`, `discreteCCGCandidateUB` upper-bounds
`discreteRobustObjective` whenever the discrete ambiguity set over `K` is nonempty. -/
theorem discreteRobustObjective_le_discreteCCGCandidateUB {Supply Port Demand Idx : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    {P : HydrogenExpansionProgram Supply Port Demand T}
    (K : Finset Idx) (ξ : Idx → Demand → Fin T → ℝ)
    (barMu : Demand → Fin T → ℝ) (lamL : Supply → Demand → ℝ)
    {βbar₁ βbar₂ : Demand → Fin T → ℝ}
    {x y : Supply → Fin T → ℝ} (hfeas : IsFirstStageFeasible P x y)
    {β₁ β₂ : Demand → Fin T → ℝ} (hβ₁ : ∀ j t, 0 ≤ β₁ j t) (hβ₂ : ∀ j t, 0 ≤ β₂ j t)
    {Φ₁ Φ₂ : Supply → Demand → Fin T → ℝ}
    (hmc : IsMcCormickFeasible βbar₁ βbar₂ x β₁ β₂ Φ₁ Φ₂)
    (hπ_ne : ∃ π : Idx → ℝ, (∀ k ∈ K, 0 ≤ π k) ∧ ∑ k ∈ K, π k = 1 ∧
      ∀ j t, unboundedLocMoment barMu lamL x j t - P.meanRadius j t ≤
          ∑ k ∈ K, π k * ξ k j t ∧
        ∑ k ∈ K, π k * ξ k j t ≤
          unboundedLocMoment barMu lamL x j t + P.meanRadius j t) :
    discreteRobustObjective P K ξ (fun x _ ↦ unboundedLocMoment barMu lamL x) x y ≤
      discreteCCGCandidateUB P K ξ barMu lamL x y β₁ β₂ Φ₁ Φ₂ := by
  have hK : K.Nonempty := by
    obtain ⟨π, _, hπ_sum, _⟩ := hπ_ne
    by_contra h_emp
    rw [Finset.not_nonempty_iff_eq_empty] at h_emp
    subst h_emp
    simp at hπ_sum
  obtain ⟨_, _, _, hle_all⟩ := exists_mem_eq_discreteCCGSubproblemVal P hK ξ y β₁ β₂
  rw [discreteCCGCandidateUB_def]
  exact discreteRobustObjective_le_locationReformulationObj_of_cut K ξ barMu lamL
    hfeas.x_isBinary hβ₁ hβ₂ hmc (fun k hk ↦ by linarith [hle_all k hk]) hπ_ne

/-- Zero-gap global optimality for discrete-support C&CG: when a master-optimal solution for
`IsDiscreteCCGMasterFeasible P K S' ξ` over `S' ⊆ K` has `discreteCCGCandidateUB` at most the
master objective, `(x, y)` is globally discrete-robust optimal (`IsDiscreteRobustOptimal`). -/
theorem isDiscreteRobustOptimal_of_ccg_zero_gap {Supply Port Demand Idx : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] [Nonempty Port] {T : ℕ}
    {P : HydrogenExpansionProgram Supply Port Demand T} (hP : IsWellPosedProgram P)
    {S' K : Finset Idx} (hsub : S' ⊆ K) (ξ : Idx → Demand → Fin T → ℝ)
    (hK_supp : ∀ k ∈ K, ξ k ∈ demandSupport P)
    (barMu : Demand → Fin T → ℝ) (lamL : Supply → Demand → ℝ)
    (h_ne : ∀ x' y', IsFirstStageFeasible P x' y' →
      ∃ π : Idx → ℝ, (∀ k ∈ K, 0 ≤ π k) ∧ ∑ k ∈ K, π k = 1 ∧
        ∀ j t, unboundedLocMoment barMu lamL x' j t - P.meanRadius j t ≤
            ∑ k ∈ K, π k * ξ k j t ∧
          ∑ k ∈ K, π k * ξ k j t ≤
            unboundedLocMoment barMu lamL x' j t + P.meanRadius j t)
    {x y : Supply → Fin T → ℝ} {α : ℝ} {β₁ β₂ : Demand → Fin T → ℝ}
    {Φ₁ Φ₂ : Supply → Demand → Fin T → ℝ}
    {h : Idx → Supply → Fin T → ℝ}
    {z : Idx → NetworkNode Supply Port Demand → NetworkNode Supply Port Demand → Fin T → ℝ}
    {v : Idx → Port → Fin T → ℝ}
    (hmp : IsDiscreteCCGMasterFeasible P K S' ξ x y α β₁ β₂ Φ₁ Φ₂ h z v)
    (hopt : ∀ x' y' α' β₁' β₂' Φ₁' Φ₂' h' z' v',
      IsDiscreteCCGMasterFeasible P K S' ξ x' y' α' β₁' β₂' Φ₁' Φ₂' h' z' v' →
      locationReformulationObj P barMu lamL x y α β₁ β₂ Φ₁ Φ₂ ≤
        locationReformulationObj P barMu lamL x' y' α' β₁' β₂' Φ₁' Φ₂')
    (hgap : discreteCCGCandidateUB P K ξ barMu lamL x y β₁ β₂ Φ₁ Φ₂ ≤
      locationReformulationObj P barMu lamL x y α β₁ β₂ Φ₁ Φ₂) :
    IsDiscreteRobustOptimal P K ξ (fun x _ ↦ unboundedLocMoment barMu lamL x) x y := by
  refine isDiscreteRobustOptimal_iff.mpr ⟨hmp.1, fun x' y' hfeas' ↦ ?_⟩
  have hub := discreteRobustObjective_le_discreteCCGCandidateUB K ξ barMu lamL
    hmp.1 (fun j t ↦ (hmp.2.1 j t).1) (fun j t ↦ (hmp.2.2.1 j t).1) hmp.2.2.2.1
    (h_ne x y hmp.1)
  have hlb := discreteCCGMaster_le_discreteRobustObjective hP hsub ξ hK_supp barMu lamL
    hopt hfeas' (h_ne x' y' hfeas')
  linarith

end Papers.arxiv_2501_03744
