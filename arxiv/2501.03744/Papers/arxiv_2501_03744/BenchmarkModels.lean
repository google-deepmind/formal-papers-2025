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

public import Papers.arxiv_2501_03744.Algorithms

/-!
# Benders Decomposition, Out-of-Sample Evaluation, and Deterministic Model

This module formalizes Sections 3.2, 4.2.2, and Appendix D of `arXiv:2501.03744v2` under standard
Lean axioms, building on `Papers.arxiv_2501_03744.Algorithms`:

1. **Benders decomposition and C&CG dominance (Section 3.2)**:
   - `bendersCutRHS`, `IsBendersMasterFeasible`, `bendersMaster_lower_bound`,
     `isBendersMasterFeasible_mono`, `isBendersMasterFeasible_of_isCCGMasterFeasible`.
2. **Out-of-sample evaluation model (Section 4.2.2)**:
   - `IsOutOfSampleFeasible`, `outOfSampleObj`, `exists_isLeast_outOfSampleObj`.
3. **Decision-dependent deterministic model (Appendix D)**:
   - `IsDeterministicFeasible`, `deterministicObj`, `exists_isLeast_deterministicObj`,
     `deterministic_le_robustObjective`, `deterministic_eq_robustObjective_of_degenerate`.

## Main declarations

- `bendersCutRHS`, `IsBendersMasterFeasible`, `bendersMaster_lower_bound`,
  `isBendersMasterFeasible_of_isCCGMasterFeasible`.
- `IsOutOfSampleFeasible`, `outOfSampleObj`, `exists_isLeast_outOfSampleObj`.
- `IsDeterministicFeasible`, `deterministicObj`, `exists_isLeast_deterministicObj`,
  `deterministic_le_robustObjective`, `deterministic_eq_robustObjective_of_degenerate`.

## Source correspondence

Corresponds to `arXiv:2501.03744v2`:
- Section 3.2: `(24a)`–`(24b)` Benders decomposition `(BMP)`.
- Section 4.2.2: `(25)` Out-of-sample evaluation.
- Appendix D: `(34a)`–`(34i)` Decision-dependent deterministic formulation.

## Formalization Notes

See `README.md#formalization-notes` regarding the `(24b)` cumulative-capacity summation limit and
Appendix D `(34c)` period index.
-/

public section

open MeasureTheory Set
open scoped BigOperators Matrix

namespace Papers.arxiv_2501_03744

/-! ### 1. Benders Decomposition and C&CG Cut Dominance (Section 3.2) -/

/-- Right-hand side of a Benders optimality cut generated from scenario `ξ_star` and operational
dual multipliers `(ν_star, ψ_star)`. -/
def bendersCutRHS {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    (ξ_star : Demand → Fin T → ℝ) (y : Supply → Fin T → ℝ) (β₁ β₂ : Demand → Fin T → ℝ)
    (ν_star : Supply → Fin T → ℝ) (ψ_star : Demand → Fin T → ℝ) : ℝ :=
  ∑ t : Fin T, ((∑ i : Supply, -(cumCapacity y i t) * ν_star i t) +
    ∑ j : Demand, (ξ_star j t * ψ_star j t - P.revenue j t * ξ_star j t -
      (β₁ j t - β₂ j t) * ξ_star j t))

lemma bendersCutRHS_def {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    (ξ_star : Demand → Fin T → ℝ) (y : Supply → Fin T → ℝ) (β₁ β₂ : Demand → Fin T → ℝ)
    (ν_star : Supply → Fin T → ℝ) (ψ_star : Demand → Fin T → ℝ) :
    bendersCutRHS P ξ_star y β₁ β₂ ν_star ψ_star =
      ∑ t : Fin T, ((∑ i : Supply, -(cumCapacity y i t) * ν_star i t) +
        ∑ j : Demand, (ξ_star j t * ψ_star j t - P.revenue j t * ξ_star j t -
          (β₁ j t - β₂ j t) * ξ_star j t)) := by rfl

lemma bendersCutRHS_eq_dualSubproblemObj_sub {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    (ξ_star : Demand → Fin T → ℝ) (y : Supply → Fin T → ℝ) (β₁ β₂ : Demand → Fin T → ℝ)
    (ν_star : Supply → Fin T → ℝ) (ψ_star : Demand → Fin T → ℝ) :
    bendersCutRHS P ξ_star y β₁ β₂ ν_star ψ_star =
      dualSubproblemObj P y ξ_star ν_star ψ_star -
        ∑ t : Fin T, ∑ j : Demand, (β₁ j t - β₂ j t) * ξ_star j t := by
  rw [bendersCutRHS_def P, dualSubproblemObj_def P, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [periodDualSubproblemObj_def P, add_sub_assoc]
  congr 1
  simp_rw [sub_eq_add_neg, Finset.sum_add_distrib, ← Finset.sum_neg_distrib]

/-- Feasibility predicate for the Benders master problem over finite cut index set `Θ` with
scenario-dual cut family `(ξ_Θ, ν_Θ, τ_Θ, η_Θ, ψ_Θ)`. -/
def IsBendersMasterFeasible {Supply Port Demand Idx : Type*} {T : ℕ}
    [Fintype Supply] [Fintype Port] [Fintype Demand]
    (P : HydrogenExpansionProgram Supply Port Demand T)
    (Θ : Finset Idx) (ξ_Θ : Idx → Demand → Fin T → ℝ)
    (ν_Θ τ_Θ : Idx → Supply → Fin T → ℝ)
    (η_Θ : Idx → Port → Fin T → ℝ) (ψ_Θ : Idx → Demand → Fin T → ℝ)
    (x y : Supply → Fin T → ℝ) (α : ℝ) (β₁ β₂ : Demand → Fin T → ℝ)
    (Φ₁ Φ₂ : Supply → Demand → Fin T → ℝ) : Prop :=
  IsFirstStageFeasible P x y ∧
  (∀ j t, 0 ≤ β₁ j t ∧ β₁ j t ≤ validBetaBound P t) ∧
  (∀ j t, 0 ≤ β₂ j t ∧ β₂ j t ≤ validBetaBound P t) ∧
  IsMcCormickFeasible (validBetaBoundFn P) (validBetaBoundFn P) x β₁ β₂ Φ₁ Φ₂ ∧
  ∀ k ∈ Θ, IsDualSubproblemFeasible P (ν_Θ k) (τ_Θ k) (η_Θ k) (ψ_Θ k) ∧
    bendersCutRHS P (ξ_Θ k) y β₁ β₂ (ν_Θ k) (ψ_Θ k) ≤ α

lemma isBendersMasterFeasible_def {Supply Port Demand Idx : Type*} {T : ℕ}
    [Fintype Supply] [Fintype Port] [Fintype Demand]
    (P : HydrogenExpansionProgram Supply Port Demand T)
    (Θ : Finset Idx) (ξ_Θ : Idx → Demand → Fin T → ℝ)
    (ν_Θ τ_Θ : Idx → Supply → Fin T → ℝ)
    (η_Θ : Idx → Port → Fin T → ℝ) (ψ_Θ : Idx → Demand → Fin T → ℝ)
    (x y : Supply → Fin T → ℝ) (α : ℝ) (β₁ β₂ : Demand → Fin T → ℝ)
    (Φ₁ Φ₂ : Supply → Demand → Fin T → ℝ) :
    IsBendersMasterFeasible P Θ ξ_Θ ν_Θ τ_Θ η_Θ ψ_Θ x y α β₁ β₂ Φ₁ Φ₂ =
      (IsFirstStageFeasible P x y ∧
      (∀ j t, 0 ≤ β₁ j t ∧ β₁ j t ≤ validBetaBound P t) ∧
      (∀ j t, 0 ≤ β₂ j t ∧ β₂ j t ≤ validBetaBound P t) ∧
      IsMcCormickFeasible (validBetaBoundFn P) (validBetaBoundFn P) x β₁ β₂ Φ₁ Φ₂ ∧
      ∀ k ∈ Θ, IsDualSubproblemFeasible P (ν_Θ k) (τ_Θ k) (η_Θ k) (ψ_Θ k) ∧
        bendersCutRHS P (ξ_Θ k) y β₁ β₂ (ν_Θ k) (ψ_Θ k) ≤ α) := by rfl

@[simp, grind =]
lemma isBendersMasterFeasible_iff {Supply Port Demand Idx : Type*} {T : ℕ}
    [Fintype Supply] [Fintype Port] [Fintype Demand]
    {P : HydrogenExpansionProgram Supply Port Demand T}
    {Θ : Finset Idx} {ξ_Θ : Idx → Demand → Fin T → ℝ}
    {ν_Θ τ_Θ : Idx → Supply → Fin T → ℝ}
    {η_Θ : Idx → Port → Fin T → ℝ} {ψ_Θ : Idx → Demand → Fin T → ℝ}
    {x y : Supply → Fin T → ℝ} {α : ℝ} {β₁ β₂ : Demand → Fin T → ℝ}
    {Φ₁ Φ₂ : Supply → Demand → Fin T → ℝ} :
    IsBendersMasterFeasible P Θ ξ_Θ ν_Θ τ_Θ η_Θ ψ_Θ x y α β₁ β₂ Φ₁ Φ₂ ↔
      IsFirstStageFeasible P x y ∧
      (∀ j t, 0 ≤ β₁ j t ∧ β₁ j t ≤ validBetaBound P t) ∧
      (∀ j t, 0 ≤ β₂ j t ∧ β₂ j t ≤ validBetaBound P t) ∧
      IsMcCormickFeasible (validBetaBoundFn P) (validBetaBoundFn P) x β₁ β₂ Φ₁ Φ₂ ∧
      ∀ k ∈ Θ, IsDualSubproblemFeasible P (ν_Θ k) (τ_Θ k) (η_Θ k) (ψ_Θ k) ∧
        bendersCutRHS P (ξ_Θ k) y β₁ β₂ (ν_Θ k) (ψ_Θ k) ≤ α := .rfl

/-- Cut-set monotonicity for the Benders master problem: adding cuts shrinks the feasible set
(`Θ₁ ⊆ Θ₂`). -/
theorem isBendersMasterFeasible_mono {Supply Port Demand Idx : Type*} {T : ℕ}
    [Fintype Supply] [Fintype Port] [Fintype Demand]
    {P : HydrogenExpansionProgram Supply Port Demand T}
    {Θ₁ Θ₂ : Finset Idx} (hsub : Θ₁ ⊆ Θ₂) {ξ_Θ : Idx → Demand → Fin T → ℝ}
    {ν_Θ τ_Θ : Idx → Supply → Fin T → ℝ}
    {η_Θ : Idx → Port → Fin T → ℝ} {ψ_Θ : Idx → Demand → Fin T → ℝ}
    {x y : Supply → Fin T → ℝ} {α : ℝ} {β₁ β₂ : Demand → Fin T → ℝ}
    {Φ₁ Φ₂ : Supply → Demand → Fin T → ℝ}
    (hf : IsBendersMasterFeasible P Θ₂ ξ_Θ ν_Θ τ_Θ η_Θ ψ_Θ x y α β₁ β₂ Φ₁ Φ₂) :
    IsBendersMasterFeasible P Θ₁ ξ_Θ ν_Θ τ_Θ η_Θ ψ_Θ x y α β₁ β₂ Φ₁ Φ₂ := by
  rw [isBendersMasterFeasible_iff] at hf ⊢
  exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, fun k hk ↦ hf.2.2.2.2 k (hsub hk)⟩

/-- Benders lower-bound validity: every robust-feasible `(x, y)` extends to a Benders master
feasible point over any family of dual-feasible cuts `(ξ_Θ k, ν_Θ k, τ_Θ k, η_Θ k, ψ_Θ k)` with
`ξ_Θ k ∈ demandSupport P`, attaining `robustObjective`. -/
theorem bendersMaster_lower_bound {Supply Port Demand Idx : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] [Nonempty Port] {T : ℕ}
    {P : HydrogenExpansionProgram Supply Port Demand T} (hP : IsWellPosedProgram P)
    (Θ : Finset Idx) (ξ_Θ : Idx → Demand → Fin T → ℝ)
    (hΘ_supp : ∀ k ∈ Θ, ξ_Θ k ∈ demandSupport P)
    (ν_Θ τ_Θ : Idx → Supply → Fin T → ℝ)
    (η_Θ : Idx → Port → Fin T → ℝ) (ψ_Θ : Idx → Demand → Fin T → ℝ)
    (hΘ_dual : ∀ k ∈ Θ, IsDualSubproblemFeasible P (ν_Θ k) (τ_Θ k) (η_Θ k) (ψ_Θ k))
    (barMu : Demand → Fin T → ℝ) (lamL : Supply → Demand → ℝ)
    {x y : Supply → Fin T → ℝ} (hfeas : IsFirstStageFeasible P x y)
    (hne : (ambiguitySet P (unboundedLocMoment barMu lamL x)).Nonempty) :
    ∃ α : ℝ, ∃ β₁ β₂ : Demand → Fin T → ℝ, ∃ Φ₁ Φ₂ : Supply → Demand → Fin T → ℝ,
      IsBendersMasterFeasible P Θ ξ_Θ ν_Θ τ_Θ η_Θ ψ_Θ x y α β₁ β₂ Φ₁ Φ₂ ∧
      locationReformulationObj P barMu lamL x y α β₁ β₂ Φ₁ Φ₂ =
        robustObjective P (fun x _ ↦ unboundedLocMoment barMu lamL x) x y := by
  obtain ⟨α, β₁, β₂, Φ₁, Φ₂, hdual, hb1, hb2, hmc, hobj_eq⟩ :=
    exists_ccg_dual_witness hP barMu lamL hfeas hne
  refine ⟨α, β₁, β₂, Φ₁, Φ₂,
    isBendersMasterFeasible_iff.mpr ⟨hfeas, hb1, hb2, hmc, fun k hk ↦ ⟨hΘ_dual k hk, ?_⟩⟩,
    hobj_eq⟩
  have hξ_nn : ∀ j t, 0 ≤ ξ_Θ k j t :=
    fun j t ↦ (hP.demandLow_nonneg j t).trans (mem_demandSupport_iff.mp (hΘ_supp k hk) j t).1
  obtain ⟨hk_h, hk_z, hk_v, hf_k, heq_k⟩ :=
    exists_feasible_recourseValue_eq P hfeas.y_nonneg hξ_nn
  have hweak_lp : dualSubproblemObj P y (ξ_Θ k) (ν_Θ k) (ψ_Θ k) ≤ recourseValue P y (ξ_Θ k) := by
    rw [← heq_k, dualSubproblemObj_def, subproblemObj_eq_sum_periodSubproblemObj]
    exact Finset.sum_le_sum fun t _ ↦ periodDualSubproblemObj_le_periodSubproblemObj P
      (isSubproblemFeasible_iff_forall_period.mp hf_k t)
      (isDualSubproblemFeasible_iff_forall_period.mp (hΘ_dual k hk) t)
  rw [bendersCutRHS_eq_dualSubproblemObj_sub]
  linarith [(isMomentDualFeasible_iff.mp hdual).2.2 (ξ_Θ k) (hΘ_supp k hk)]

/-- C&CG dominates Benders: for any shared scenario set `S'` and any dual-feasible cut
multipliers `(ν_S k, τ_S k, η_S k, ψ_S k)` at `ξ_S k`, every C&CG master feasible tuple
`(x, y, α, β₁, β₂, Φ₁, Φ₂, h, z, v)` satisfies the Benders master constraints. -/
theorem isBendersMasterFeasible_of_isCCGMasterFeasible {Supply Port Demand Idx : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    {P : HydrogenExpansionProgram Supply Port Demand T}
    {S' : Finset Idx} {ξ_S : Idx → Demand → Fin T → ℝ}
    {ν_S τ_S : Idx → Supply → Fin T → ℝ}
    {η_S : Idx → Port → Fin T → ℝ} {ψ_S : Idx → Demand → Fin T → ℝ}
    (h_dual : ∀ k ∈ S', IsDualSubproblemFeasible P (ν_S k) (τ_S k) (η_S k) (ψ_S k))
    {x y : Supply → Fin T → ℝ} {α : ℝ} {β₁ β₂ : Demand → Fin T → ℝ}
    {Φ₁ Φ₂ : Supply → Demand → Fin T → ℝ}
    {h : Idx → Supply → Fin T → ℝ}
    {z : Idx → NetworkNode Supply Port Demand → NetworkNode Supply Port Demand → Fin T → ℝ}
    {v : Idx → Port → Fin T → ℝ}
    (hccg : IsCCGMasterFeasible P S' ξ_S x y α β₁ β₂ Φ₁ Φ₂ h z v) :
    IsBendersMasterFeasible P S' ξ_S ν_S τ_S η_S ψ_S x y α β₁ β₂ Φ₁ Φ₂ := by
  rcases isCCGMasterFeasible_iff.mp hccg with ⟨hf, hb1, hb2, hmc, hrec⟩
  refine isBendersMasterFeasible_iff.mpr ⟨hf, hb1, hb2, hmc, fun k hk ↦ ⟨h_dual k hk, ?_⟩⟩
  have hk_rec := isDiscreteRecourseFeasible_iff.mp hrec k hk
  have hweak : dualSubproblemObj P y (ξ_S k) (ν_S k) (ψ_S k) ≤
      subproblemObj P (ξ_S k) (h k) (z k) (v k) := by
    rw [dualSubproblemObj_def, subproblemObj_eq_sum_periodSubproblemObj]
    exact Finset.sum_le_sum fun t _ ↦ periodDualSubproblemObj_le_periodSubproblemObj P
      (isSubproblemFeasible_iff_forall_period.mp hk_rec.1 t)
      (isDualSubproblemFeasible_iff_forall_period.mp (h_dual k hk) t)
  rw [bendersCutRHS_eq_dualSubproblemObj_sub]
  linarith [hk_rec.2]

/-! ### 2. Out-of-Sample Evaluation Model (Section 4.2.2, (25)) -/

/-- Scenario-indexed operational feasibility for out-of-sample simulation evaluation over scenario
index set `Ω` with realizations `d`. -/
def IsOutOfSampleFeasible {Supply Port Demand Idx : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (Ω : Finset Idx) (d : Idx → Demand → Fin T → ℝ) (y_hat : Supply → Fin T → ℝ)
    (h : Idx → Supply → Fin T → ℝ)
    (z : Idx → NetworkNode Supply Port Demand → NetworkNode Supply Port Demand → Fin T → ℝ)
    (v : Idx → Port → Fin T → ℝ) : Prop :=
  ∀ ω ∈ Ω, IsSubproblemFeasible y_hat (d ω) (h ω) (z ω) (v ω)

lemma isOutOfSampleFeasible_def {Supply Port Demand Idx : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (Ω : Finset Idx) (d : Idx → Demand → Fin T → ℝ) (y_hat : Supply → Fin T → ℝ)
    (h : Idx → Supply → Fin T → ℝ)
    (z : Idx → NetworkNode Supply Port Demand → NetworkNode Supply Port Demand → Fin T → ℝ)
    (v : Idx → Port → Fin T → ℝ) :
    IsOutOfSampleFeasible Ω d y_hat h z v =
      (∀ ω ∈ Ω, IsSubproblemFeasible y_hat (d ω) (h ω) (z ω) (v ω)) := by rfl

@[simp, grind =]
lemma isOutOfSampleFeasible_iff {Supply Port Demand Idx : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    {Ω : Finset Idx} {d : Idx → Demand → Fin T → ℝ} {y_hat : Supply → Fin T → ℝ}
    {h : Idx → Supply → Fin T → ℝ}
    {z : Idx → NetworkNode Supply Port Demand → NetworkNode Supply Port Demand → Fin T → ℝ}
    {v : Idx → Port → Fin T → ℝ} :
    IsOutOfSampleFeasible Ω d y_hat h z v ↔
      ∀ ω ∈ Ω, IsSubproblemFeasible y_hat (d ω) (h ω) (z ω) (v ω) := .rfl

/-- Expected total investment and operational cost for out-of-sample evaluation across scenarios
`ω ∈ Ω` with weights `p ω`. -/
def outOfSampleObj {Supply Port Demand Idx : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    (Ω : Finset Idx) (p : Idx → ℝ) (d : Idx → Demand → Fin T → ℝ)
    (x_hat y_hat : Supply → Fin T → ℝ)
    (h : Idx → Supply → Fin T → ℝ)
    (z : Idx → NetworkNode Supply Port Demand → NetworkNode Supply Port Demand → Fin T → ℝ)
    (v : Idx → Port → Fin T → ℝ) : ℝ :=
  firstStageCost P x_hat y_hat +
    ∑ ω ∈ Ω, p ω * subproblemObj P (d ω) (h ω) (z ω) (v ω)

lemma outOfSampleObj_def {Supply Port Demand Idx : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    (Ω : Finset Idx) (p : Idx → ℝ) (d : Idx → Demand → Fin T → ℝ)
    (x_hat y_hat : Supply → Fin T → ℝ)
    (h : Idx → Supply → Fin T → ℝ)
    (z : Idx → NetworkNode Supply Port Demand → NetworkNode Supply Port Demand → Fin T → ℝ)
    (v : Idx → Port → Fin T → ℝ) :
    outOfSampleObj P Ω p d x_hat y_hat h z v =
      firstStageCost P x_hat y_hat +
        ∑ ω ∈ Ω, p ω * subproblemObj P (d ω) (h ω) (z ω) (v ω) := by rfl

/-- Attainment and scenario separability of the out-of-sample evaluation model: when `y_hat ≥ 0`,
`d ω ≥ 0`, and `p ω ≥ 0`, the minimum over all feasible operational trajectories `(h, z, v)` is
attained and equals `firstStageCost P x_hat y_hat + ∑ ω ∈ Ω, p ω * recourseValue P y_hat (d ω)`. -/
theorem exists_isLeast_outOfSampleObj {Supply Port Demand Idx : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] [Nonempty Port] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    (Ω : Finset Idx) (p : Idx → ℝ) (d : Idx → Demand → Fin T → ℝ)
    {x_hat y_hat : Supply → Fin T → ℝ}
    (hy : ∀ i t, 0 ≤ y_hat i t)
    (hd : ∀ ω ∈ Ω, ∀ j t, 0 ≤ d ω j t) (hp : ∀ ω ∈ Ω, 0 ≤ p ω) :
    ∃ (h : Idx → Supply → Fin T → ℝ)
      (z : Idx → NetworkNode Supply Port Demand → NetworkNode Supply Port Demand → Fin T → ℝ)
      (v : Idx → Port → Fin T → ℝ),
      IsOutOfSampleFeasible Ω d y_hat h z v ∧
      outOfSampleObj P Ω p d x_hat y_hat h z v =
        firstStageCost P x_hat y_hat + ∑ ω ∈ Ω, p ω * recourseValue P y_hat (d ω) ∧
      ∀ h' z' v', IsOutOfSampleFeasible Ω d y_hat h' z' v' →
        outOfSampleObj P Ω p d x_hat y_hat h z v ≤
          outOfSampleObj P Ω p d x_hat y_hat h' z' v' := by
  classical
  have hex : ∀ ω : Idx, ∃ q : SubproblemFlowTuple Supply Port Demand T,
      ω ∈ Ω → IsSubproblemFeasible y_hat (d ω) q.1 q.2.1 q.2.2 ∧
        subproblemObj P (d ω) q.1 q.2.1 q.2.2 = recourseValue P y_hat (d ω) := fun ω ↦ by
    by_cases hω : ω ∈ Ω
    · obtain ⟨h_ω, z_ω, v_ω, hf_ω, heq_ω⟩ := exists_feasible_recourseValue_eq P hy (hd ω hω)
      exact ⟨(h_ω, z_ω, v_ω), fun _ ↦ ⟨hf_ω, heq_ω⟩⟩
    · exact ⟨(0, 0, 0), fun hω' ↦ absurd hω' hω⟩
  choose q hq using hex
  let h : Idx → Supply → Fin T → ℝ := fun ω ↦ (q ω).1
  let z : Idx → NetworkNode Supply Port Demand → NetworkNode Supply Port Demand → Fin T → ℝ :=
    fun ω ↦ (q ω).2.1
  let v : Idx → Port → Fin T → ℝ := fun ω ↦ (q ω).2.2
  have hf : IsOutOfSampleFeasible Ω d y_hat h z v := fun ω hω ↦ (hq ω hω).1
  have heq : outOfSampleObj P Ω p d x_hat y_hat h z v =
      firstStageCost P x_hat y_hat + ∑ ω ∈ Ω, p ω * recourseValue P y_hat (d ω) := by
    rw [outOfSampleObj_def]; congr 1
    exact Finset.sum_congr rfl fun ω hω ↦ by rw [(hq ω hω).2]
  refine ⟨h, z, v, hf, heq, fun h' z' v' hf' ↦ ?_⟩
  rw [outOfSampleObj_def, outOfSampleObj_def]
  refine add_le_add_right (Finset.sum_le_sum fun ω hω ↦ mul_le_mul_of_nonneg_left ?_ (hp ω hω)) _
  rw [(hq ω hω).2]
  exact recourseValue_le_of_feasible P (hf' ω hω)

/-! ### 3. Decision-Dependent Deterministic Formulation (Appendix D) -/

/-- Feasibility predicate for the decision-dependent deterministic expansion model (`DET+DDU`). -/
def IsDeterministicFeasible {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    (barMu : Demand → Fin T → ℝ) (lamL : Supply → Demand → ℝ)
    (x y : Supply → Fin T → ℝ)
    (h : Supply → Fin T → ℝ)
    (z : NetworkNode Supply Port Demand → NetworkNode Supply Port Demand → Fin T → ℝ)
    (v : Port → Fin T → ℝ) : Prop :=
  IsFirstStageFeasible P x y ∧ IsSubproblemFeasible y (unboundedLocMoment barMu lamL x) h z v

lemma isDeterministicFeasible_def {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    (barMu : Demand → Fin T → ℝ) (lamL : Supply → Demand → ℝ)
    (x y : Supply → Fin T → ℝ)
    (h : Supply → Fin T → ℝ)
    (z : NetworkNode Supply Port Demand → NetworkNode Supply Port Demand → Fin T → ℝ)
    (v : Port → Fin T → ℝ) :
    IsDeterministicFeasible P barMu lamL x y h z v =
      (IsFirstStageFeasible P x y ∧
        IsSubproblemFeasible y (unboundedLocMoment barMu lamL x) h z v) := by rfl

@[simp, grind =]
lemma isDeterministicFeasible_iff {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    {P : HydrogenExpansionProgram Supply Port Demand T}
    {barMu : Demand → Fin T → ℝ} {lamL : Supply → Demand → ℝ}
    {x y : Supply → Fin T → ℝ}
    {h : Supply → Fin T → ℝ}
    {z : NetworkNode Supply Port Demand → NetworkNode Supply Port Demand → Fin T → ℝ}
    {v : Port → Fin T → ℝ} :
    IsDeterministicFeasible P barMu lamL x y h z v ↔
      IsFirstStageFeasible P x y ∧
        IsSubproblemFeasible y (unboundedLocMoment barMu lamL x) h z v := .rfl

/-- Total investment and operational objective of the decision-dependent deterministic model. -/
def deterministicObj {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    (barMu : Demand → Fin T → ℝ) (lamL : Supply → Demand → ℝ)
    (x y : Supply → Fin T → ℝ)
    (h : Supply → Fin T → ℝ)
    (z : NetworkNode Supply Port Demand → NetworkNode Supply Port Demand → Fin T → ℝ)
    (v : Port → Fin T → ℝ) : ℝ :=
  firstStageCost P x y + subproblemObj P (unboundedLocMoment barMu lamL x) h z v

lemma deterministicObj_def {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    (barMu : Demand → Fin T → ℝ) (lamL : Supply → Demand → ℝ)
    (x y : Supply → Fin T → ℝ)
    (h : Supply → Fin T → ℝ)
    (z : NetworkNode Supply Port Demand → NetworkNode Supply Port Demand → Fin T → ℝ)
    (v : Port → Fin T → ℝ) :
    deterministicObj P barMu lamL x y h z v =
      firstStageCost P x y + subproblemObj P (unboundedLocMoment barMu lamL x) h z v := by rfl

private lemma continuousOn_deterministicObj {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] [Nonempty Port] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    (barMu : Demand → Fin T → ℝ) (lamL : Supply → Demand → ℝ)
    (hbarMu : ∀ j t, 0 ≤ barMu j t) (hlam : ∀ i j, 0 ≤ lamL i j) :
    ContinuousOn (fun p : (Supply → Fin T → ℝ) × (Supply → Fin T → ℝ) ↦
      firstStageCost P p.1 p.2 + recourseValue P p.2 (unboundedLocMoment barMu lamL p.1))
      {p | IsFirstStageFeasible P p.1 p.2} := by
  have hLip : ∃ L : ℝ, 0 ≤ L ∧ ∀ p₁ p₂ : (Supply → Fin T → ℝ) × (Supply → Fin T → ℝ),
      IsFirstStageFeasible P p₁.1 p₁.2 → IsFirstStageFeasible P p₂.1 p₂.2 →
      |recourseValue P p₁.2 (unboundedLocMoment barMu lamL p₁.1) -
        recourseValue P p₂.2 (unboundedLocMoment barMu lamL p₂.1)| ≤
        L * ((∑ i : Supply, ∑ t : Fin T, |p₁.2 i t - p₂.2 i t|) +
          ∑ j : Demand, ∑ t : Fin T,
            |unboundedLocMoment barMu lamL p₁.1 j t -
              unboundedLocMoment barMu lamL p₂.1 j t|) := by
    obtain ⟨L, hL_nn, hL⟩ := exists_lipschitz_recourseValue_pair P
    refine ⟨L, hL_nn, fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ hf₁ hf₂ ↦ hL hf₁.y_nonneg hf₂.y_nonneg ?_ ?_⟩
    · exact fun j t ↦ by
        rw [unboundedLocMoment_apply]
        exact mul_nonneg (hbarMu j t) (add_nonneg zero_le_one
          (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hlam i j) (hf₁.x_nonneg i t)))
    · exact fun j t ↦ by
        rw [unboundedLocMoment_apply]
        exact mul_nonneg (hbarMu j t) (add_nonneg zero_le_one
          (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hlam i j) (hf₂.x_nonneg i t)))
  obtain ⟨L, hL_nn, hLip_eq⟩ := hLip
  have hcont_rec : ContinuousOn (fun p : (Supply → Fin T → ℝ) × (Supply → Fin T → ℝ) ↦
      recourseValue P p.2 (unboundedLocMoment barMu lamL p.1))
      {p | IsFirstStageFeasible P p.1 p.2} := by
    rw [Metric.continuousOn_iff]
    rintro ⟨x₁, y₁⟩ hf₁ ε hε
    let C : ℝ := (∑ j : Demand, ∑ t : Fin T, |barMu j t| * ∑ i : Supply, |lamL i j|) +
      (Fintype.card Supply : ℝ) * (T : ℝ)
    let K : ℝ := L * C + 1
    have hC_nn : 0 ≤ C := add_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
      (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    have hK : 0 < K := add_pos_of_nonneg_of_pos (mul_nonneg hL_nn hC_nn) zero_lt_one
    refine ⟨ε / K, div_pos hε hK, fun ⟨x₂, y₂⟩ hf₂ hdist ↦ ?_⟩
    rw [Real.dist_eq]
    have hx_c : ∀ i t, |x₂ i t - x₁ i t| ≤ dist (x₂, y₂) (x₁, y₁) := fun i t ↦ by
      rw [← Real.dist_eq]
      exact ((dist_le_pi_dist (x₂ i) (x₁ i) t).trans (dist_le_pi_dist x₂ x₁ i)).trans
        (le_max_left _ _)
    have hy_c : ∀ i t, |y₂ i t - y₁ i t| ≤ dist (x₂, y₂) (x₁, y₁) := fun i t ↦ by
      rw [← Real.dist_eq]
      exact ((dist_le_pi_dist (y₂ i) (y₁ i) t).trans (dist_le_pi_dist y₂ y₁ i)).trans
        (le_max_right _ _)
    have hsum_y : ∑ i : Supply, ∑ t : Fin T, |y₂ i t - y₁ i t| ≤
        (Fintype.card Supply : ℝ) * (T : ℝ) * dist (x₂, y₂) (x₁, y₁) := by
      refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun t _ ↦ hy_c i t).trans_eq ?_
      simp [mul_assoc]
    have hsum_mu : ∑ j : Demand, ∑ t : Fin T,
        |unboundedLocMoment barMu lamL x₂ j t - unboundedLocMoment barMu lamL x₁ j t| ≤
        (∑ j : Demand, ∑ t : Fin T, |barMu j t| * ∑ i : Supply, |lamL i j|) *
          dist (x₂, y₂) (x₁, y₁) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun t _ ↦ ?_
      have hdiff : unboundedLocMoment barMu lamL x₂ j t - unboundedLocMoment barMu lamL x₁ j t =
          barMu j t * ∑ i : Supply, lamL i j * (x₂ i t - x₁ i t) := by
        rw [unboundedLocMoment_apply, unboundedLocMoment_apply, ← mul_sub]
        congr 1
        simp only [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hdiff, abs_mul, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hx_c i t) (abs_nonneg _)
    have htot : (∑ i : Supply, ∑ t : Fin T, |y₂ i t - y₁ i t|) +
        ∑ j : Demand, ∑ t : Fin T,
          |unboundedLocMoment barMu lamL x₂ j t - unboundedLocMoment barMu lamL x₁ j t| ≤
        C * dist (x₂, y₂) (x₁, y₁) := by
      calc _ ≤ (Fintype.card Supply : ℝ) * (T : ℝ) * dist (x₂, y₂) (x₁, y₁) +
            (∑ j : Demand, ∑ t : Fin T, |barMu j t| * ∑ i : Supply, |lamL i j|) *
              dist (x₂, y₂) (x₁, y₁) := add_le_add hsum_y hsum_mu
        _ = C * dist (x₂, y₂) (x₁, y₁) := by dsimp [C]; ring
    have h1 := (hLip_eq (x₂, y₂) (x₁, y₁) hf₂ hf₁).trans (mul_le_mul_of_nonneg_left htot hL_nn)
    have h2 : L * (C * dist (x₂, y₂) (x₁, y₁)) ≤ K * dist (x₂, y₂) (x₁, y₁) := by
      have : L * (C * dist (x₂, y₂) (x₁, y₁)) = (L * C) * dist (x₂, y₂) (x₁, y₁) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) dist_nonneg
    have h3 : K * dist (x₂, y₂) (x₁, y₁) < K * (ε / K) := mul_lt_mul_of_pos_left hdist hK
    have h4 : K * (ε / K) = ε := mul_div_cancel₀ ε hK.ne'
    linarith
  exact (continuous_firstStageCost P).continuousOn.add hcont_rec

/-- Global minimum attainment and second-stage reduction for the decision-dependent deterministic
formulation: under `barMu ≥ 0` and `lamL ≥ 0`, a global minimum `(x*, y*, h*, z*, v*)` exists, and
its objective equals `firstStageCost P x* y* + recourseValue P y* (unboundedLocMoment barMu lamL
x*)`. -/
theorem exists_isLeast_deterministicObj {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] [Nonempty Port] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    (barMu : Demand → Fin T → ℝ) (lamL : Supply → Demand → ℝ)
    (hbarMu : ∀ j t, 0 ≤ barMu j t) (hlam : ∀ i j, 0 ≤ lamL i j) :
    ∃ (x y : Supply → Fin T → ℝ)
      (h : Supply → Fin T → ℝ)
      (z : NetworkNode Supply Port Demand → NetworkNode Supply Port Demand → Fin T → ℝ)
      (v : Port → Fin T → ℝ),
      IsDeterministicFeasible P barMu lamL x y h z v ∧
      deterministicObj P barMu lamL x y h z v =
        firstStageCost P x y + recourseValue P y (unboundedLocMoment barMu lamL x) ∧
      ∀ x' y' h' z' v', IsDeterministicFeasible P barMu lamL x' y' h' z' v' →
        deterministicObj P barMu lamL x y h z v ≤
          deterministicObj P barMu lamL x' y' h' z' v' := by
  let S : Set ((Supply → Fin T → ℝ) × (Supply → Fin T → ℝ)) :=
    {p | IsFirstStageFeasible P p.1 p.2}
  have hS_comp : IsCompact S := isCompact_firstStageFeasibleSet P
  have hS_ne : S.Nonempty := ⟨(0, 0), isFirstStageFeasible_zero P⟩
  let g : (Supply → Fin T → ℝ) × (Supply → Fin T → ℝ) → ℝ :=
    fun p ↦ firstStageCost P p.1 p.2 + recourseValue P p.2 (unboundedLocMoment barMu lamL p.1)
  have hg_cont : ContinuousOn g S := continuousOn_deterministicObj P barMu lamL hbarMu hlam
  obtain ⟨⟨x_star, y_star⟩, hfeas_star, hmin⟩ := hS_comp.exists_isMinOn hS_ne hg_cont
  have hm_nn : ∀ j t, 0 ≤ unboundedLocMoment barMu lamL x_star j t := fun j t ↦ by
    rw [unboundedLocMoment_apply]
    exact mul_nonneg (hbarMu j t) (add_nonneg zero_le_one (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (hlam i j) (hfeas_star.x_nonneg i t)))
  obtain ⟨h_star, z_star, v_star, hf_sub, heq_sub⟩ :=
    exists_feasible_recourseValue_eq P hfeas_star.y_nonneg hm_nn
  refine ⟨x_star, y_star, h_star, z_star, v_star,
    isDeterministicFeasible_iff.mpr ⟨hfeas_star, hf_sub⟩, ?_, fun x' y' h' z' v' hf' ↦ ?_⟩
  · rw [deterministicObj_def, heq_sub]
  · rw [deterministicObj_def, deterministicObj_def, heq_sub]
    have hf'_ := isDeterministicFeasible_iff.mp hf'
    have hle1 : g (x_star, y_star) ≤ g (x', y') := isMinOn_iff.mp hmin (x', y') hf'_.1
    have hle2 : recourseValue P y' (unboundedLocMoment barMu lamL x') ≤
        subproblemObj P (unboundedLocMoment barMu lamL x') h' z' v' :=
      recourseValue_le_of_feasible P hf'_.2
    dsimp [g] at hle1; linarith

/-- Distributionally robust dominance over deterministic evaluation (`DET+DDU ≤ DRO+DDU`): whenever
the nominal decision-dependent mean `unboundedLocMoment barMu lamL x` lies inside `demandSupport P`,
the Dirac measure at the mean lies in `ambiguitySet P`, so the deterministic cost never exceeds
`robustObjective`. -/
theorem deterministic_le_robustObjective {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] [Nonempty Port] {T : ℕ}
    {P : HydrogenExpansionProgram Supply Port Demand T} (hP : IsWellPosedProgram P)
    (barMu : Demand → Fin T → ℝ) (lamL : Supply → Demand → ℝ)
    {x y : Supply → Fin T → ℝ} (hfeas : IsFirstStageFeasible P x y)
    (h_supp : unboundedLocMoment barMu lamL x ∈ demandSupport P) :
    firstStageCost P x y + recourseValue P y (unboundedLocMoment barMu lamL x) ≤
      robustObjective P (fun x _ ↦ unboundedLocMoment barMu lamL x) x y := by
  let ξ₀ : Demand → Fin T → ℝ := unboundedLocMoment barMu lamL x
  have hdirac : Measure.dirac ξ₀ ∈ ambiguitySet P ξ₀ := by
    rw [dirac_mem_ambiguitySet_iff]
    refine ⟨h_supp, fun j t ↦ ?_⟩
    have hrad := hP.meanRadius_nonneg j t
    exact ⟨by linarith, by linarith⟩
  have hint := integral_recourseValue_le_worstCaseExpectedCost hP hfeas.y_nonneg hdirac
  have h_ae : ∀ᵐ ξ ∂Measure.dirac ξ₀, recourseValue P y ξ = recourseValue P y ξ₀ :=
    ((ae_dirac_iff (MeasurableSet.singleton ξ₀)).mpr rfl).mono fun ξ hξ ↦ by rw [hξ]
  have hdirac_eq : ∫ ξ, recourseValue P y ξ ∂Measure.dirac ξ₀ = recourseValue P y ξ₀ := by
    calc ∫ ξ, recourseValue P y ξ ∂Measure.dirac ξ₀
        = ∫ _, recourseValue P y ξ₀ ∂Measure.dirac ξ₀ := integral_congr_ae h_ae
      _ = recourseValue P y ξ₀ := by simp
  rw [hdirac_eq] at hint
  rw [robustObjective_apply]
  exact add_le_add_right hint _

/-- Exact collapse of `robustObjective` to the deterministic objective when `demandLow` and
`demandHigh` both equal the nominal mean `unboundedLocMoment barMu lamL x`. -/
theorem deterministic_eq_robustObjective_of_degenerate {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] [Nonempty Port] {T : ℕ}
    {P : HydrogenExpansionProgram Supply Port Demand T} (hP : IsWellPosedProgram P)
    (barMu : Demand → Fin T → ℝ) (lamL : Supply → Demand → ℝ)
    {x y : Supply → Fin T → ℝ} (hfeas : IsFirstStageFeasible P x y)
    (h_lo : P.demandLow = unboundedLocMoment barMu lamL x)
    (h_hi : P.demandHigh = unboundedLocMoment barMu lamL x) :
    firstStageCost P x y + recourseValue P y (unboundedLocMoment barMu lamL x) =
      robustObjective P (fun x _ ↦ unboundedLocMoment barMu lamL x) x y := by
  have h_supp : unboundedLocMoment barMu lamL x ∈ demandSupport P := by
    rw [mem_demandSupport_iff]
    intro j t; rw [h_lo, h_hi]; exact ⟨le_rfl, le_rfl⟩
  refine le_antisymm (deterministic_le_robustObjective hP barMu lamL hfeas h_supp) ?_
  have hne : (ambiguitySet P (unboundedLocMoment barMu lamL x)).Nonempty := by
    refine ⟨Measure.dirac (unboundedLocMoment barMu lamL x), ?_⟩
    rw [dirac_mem_ambiguitySet_iff]
    refine ⟨h_supp, fun j t ↦ ?_⟩
    have hrad := hP.meanRadius_nonneg j t
    exact ⟨by linarith, by linarith⟩
  rw [robustObjective_apply, worstCaseExpectedCost_def]
  refine add_le_add_right (csSup_le (hne.image _) ?_) _
  rintro _ ⟨μ, hμ, rfl⟩
  obtain ⟨hprob, hsupp_ae, _⟩ := mem_ambiguitySet_iff.mp hμ
  have h_ae : ∀ᵐ ξ ∂μ, ξ = unboundedLocMoment barMu lamL x := by
    refine (ae_iff.mpr hsupp_ae).mono fun ξ hξ ↦ ?_
    ext j t
    obtain ⟨h1, h2⟩ := mem_demandSupport_iff.mp hξ j t
    rw [h_lo] at h1; rw [h_hi] at h2
    exact le_antisymm h2 h1
  have hint_eq : ∫ ξ, recourseValue P y ξ ∂μ =
      recourseValue P y (unboundedLocMoment barMu lamL x) := by
    calc ∫ ξ, recourseValue P y ξ ∂μ
        = ∫ _, recourseValue P y (unboundedLocMoment barMu lamL x) ∂μ :=
          integral_congr_ae (h_ae.mono fun ξ heq ↦ by rw [heq])
      _ = recourseValue P y (unboundedLocMoment barMu lamL x) := by simp
  exact hint_eq.le

end Papers.arxiv_2501_03744
