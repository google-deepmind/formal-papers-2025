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

public import PaperLib.Optimization.LinearProgramming.UnrestrictedDual
public import Papers.arxiv_2501_03744.Ambiguity

/-!
# Second-Stage LP Dual `DUALSP` and Big-M Linearized KKT Theory

This module formalizes the second-stage operational LP dual `DUALSP`, strong duality, and the
Big-M linearized KKT equivalence for the operational subproblem, building on
`Papers.arxiv_2501_03744.Ambiguity` and
`PaperLib.Optimization.LinearProgramming.UnrestrictedDual`:

1. **Second-stage operational LP dual `DUALSP`**: `IsPeriodDualSubproblemFeasible`,
   `periodDualSubproblemObj`, `IsDualSubproblemFeasible`, `dualSubproblemObj`, weak duality
   (`periodDualSubproblemObj_le_periodSubproblemObj`), and strong LP duality
   (`exists_isPeriodDualSubproblemFeasible_eq_periodRecourseValue`,
   `periodRecourseValue_eq_periodDualObj`, `recourseValue_eq_dualSubproblemObj`).
2. **Big-M linearized KKT equivalence**: derives the explicit `validKKTBigM` bound on optimal
   primal and dual variables (`exists_isPeriodKKTLinearFeasible_eq_periodRecourseValue`) and
   establishes equivalence between `periodRecourseValue` / `recourseValue` and the Big-M
   linearized KKT conditions (`IsPeriodKKTLinearFeasible`, `IsKKTLinearFeasible`,
   `kktSubproblemVal`, `periodRecourseValue_eq_sSup_kktLinear`, `recourseValue_eq_sSup_kktLinear`).

## Main declarations

- `IsPeriodDualSubproblemFeasible`, `periodDualSubproblemObj`, `IsDualSubproblemFeasible`,
  `dualSubproblemObj`.
- `exists_isPeriodDualSubproblemFeasible`, `periodSubproblemObj_sub_periodDualSubproblemObj_eq`,
  `periodDualSubproblemObj_le_periodSubproblemObj`,
  `exists_isPeriodDualSubproblemFeasible_eq_periodRecourseValue`,
  `periodRecourseValue_eq_periodDualObj`, `recourseValue_eq_dualSubproblemObj`.
- `validKKTBigM`, `validKKTBigM_pos`, `IsPeriodKKTExactFeasible`, `IsPeriodKKTLinearFeasible`,
  `IsKKTLinearFeasible`, `kktSubproblemVal`,
  `isPeriodKKTExactFeasible_of_isPeriodKKTLinearFeasible`,
  `periodSubproblemObj_eq_periodRecourseValue_of_isPeriodKKTExactFeasible`,
  `exists_isPeriodKKTLinearFeasible_eq_periodRecourseValue`,
  `periodRecourseValue_eq_sSup_kktLinear`, `recourseValue_eq_sSup_kktLinear`.

## Source correspondence

Corresponds to `arXiv:2501.03744v2`:
- Section 2.3: `(14)` (`IsPeriodDualSubproblemFeasible`, `IsDualSubproblemFeasible`,
  `dualSubproblemObj`), `(15a)`–`(15g)` (`IsPeriodKKTExactFeasible`), and `(16a)`–`(16f)`
  (`IsPeriodKKTLinearFeasible`, `IsKKTLinearFeasible`).

## Formalization Notes

See `README.md#formalization-notes`: `(14a)` in the compiled source prints
`∑_{t' ∈ [1, t']} - y_{it'} ν_{it}` (a typographic prime on the upper summation limit
corresponding to `(3b)`'s `t' ∈ [1, t]`), and `dualSubproblemObj` uses the cumulative capacity
`cumCapacity y i t = ∑ t' ≤ t, y i t'` matching `(3b)`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2501_03744

/-! ### 1. Second-Stage LP Dual `DUALSP` and Strong Duality -/

/-- Dual feasibility predicate for the single-period operational LP subproblem at period `t`. -/
def IsPeriodDualSubproblemFeasible {Supply Port Demand : Type*} {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T) (t : Fin T)
    (νt τt : Supply → ℝ) (ηt : Port → ℝ) (ψt : Demand → ℝ) : Prop :=
  (∀ i, -νt i + τt i ≤ P.prodCost i t) ∧
  (∀ p, ηt p ≤ P.importCost p t) ∧
  (∀ i j, -τt i + ψt j ≤ P.transCost (supplyNode i) (demandNode j) t) ∧
  (∀ p j, -ηt p + ψt j ≤ P.transCost (portNode p) (demandNode j) t) ∧
  (∀ i, 0 ≤ νt i)

lemma isPeriodDualSubproblemFeasible_def {Supply Port Demand : Type*} {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T) (t : Fin T)
    (νt τt : Supply → ℝ) (ηt : Port → ℝ) (ψt : Demand → ℝ) :
    IsPeriodDualSubproblemFeasible P t νt τt ηt ψt =
      ((∀ i, -νt i + τt i ≤ P.prodCost i t) ∧
      (∀ p, ηt p ≤ P.importCost p t) ∧
      (∀ i j, -τt i + ψt j ≤ P.transCost (supplyNode i) (demandNode j) t) ∧
      (∀ p j, -ηt p + ψt j ≤ P.transCost (portNode p) (demandNode j) t) ∧
      (∀ i, 0 ≤ νt i)) := by rfl

@[simp, grind =]
lemma isPeriodDualSubproblemFeasible_iff {Supply Port Demand : Type*} {T : ℕ}
    {P : HydrogenExpansionProgram Supply Port Demand T} {t : Fin T}
    {νt τt : Supply → ℝ} {ηt : Port → ℝ} {ψt : Demand → ℝ} :
    IsPeriodDualSubproblemFeasible P t νt τt ηt ψt ↔
      (∀ i, -νt i + τt i ≤ P.prodCost i t) ∧
      (∀ p, ηt p ≤ P.importCost p t) ∧
      (∀ i j, -τt i + ψt j ≤ P.transCost (supplyNode i) (demandNode j) t) ∧
      (∀ p j, -ηt p + ψt j ≤ P.transCost (portNode p) (demandNode j) t) ∧
      (∀ i, 0 ≤ νt i) := .rfl

/-- Dual objective value for the single-period operational LP subproblem at period `t`. -/
def periodDualSubproblemObj {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    (y : Supply → Fin T → ℝ) (t : Fin T) (ξt : Demand → ℝ)
    (νt : Supply → ℝ) (ψt : Demand → ℝ) : ℝ :=
  (∑ i : Supply, -cumCapacity y i t * νt i) + ∑ j : Demand, (ξt j * ψt j - P.revenue j t * ξt j)

lemma periodDualSubproblemObj_def {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    (y : Supply → Fin T → ℝ) (t : Fin T) (ξt : Demand → ℝ)
    (νt : Supply → ℝ) (ψt : Demand → ℝ) :
    periodDualSubproblemObj P y t ξt νt ψt =
      (∑ i : Supply, -cumCapacity y i t * νt i) +
        ∑ j : Demand, (ξt j * ψt j - P.revenue j t * ξt j) := by rfl

/-- Full-horizon dual feasibility predicate for the second-stage operational LP subproblem. -/
def IsDualSubproblemFeasible {Supply Port Demand : Type*} {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    (ν τ : Supply → Fin T → ℝ) (η : Port → Fin T → ℝ) (ψ : Demand → Fin T → ℝ) : Prop :=
  (∀ i t, -ν i t + τ i t ≤ P.prodCost i t) ∧
  (∀ p t, η p t ≤ P.importCost p t) ∧
  (∀ i j t, -τ i t + ψ j t ≤ P.transCost (supplyNode i) (demandNode j) t) ∧
  (∀ p j t, -η p t + ψ j t ≤ P.transCost (portNode p) (demandNode j) t) ∧
  (∀ i t, 0 ≤ ν i t)

lemma isDualSubproblemFeasible_def {Supply Port Demand : Type*} {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    (ν τ : Supply → Fin T → ℝ) (η : Port → Fin T → ℝ) (ψ : Demand → Fin T → ℝ) :
    IsDualSubproblemFeasible P ν τ η ψ =
      ((∀ i t, -ν i t + τ i t ≤ P.prodCost i t) ∧
      (∀ p t, η p t ≤ P.importCost p t) ∧
      (∀ i j t, -τ i t + ψ j t ≤ P.transCost (supplyNode i) (demandNode j) t) ∧
      (∀ p j t, -η p t + ψ j t ≤ P.transCost (portNode p) (demandNode j) t) ∧
      (∀ i t, 0 ≤ ν i t)) := by rfl

@[simp, grind =]
lemma isDualSubproblemFeasible_iff {Supply Port Demand : Type*} {T : ℕ}
    {P : HydrogenExpansionProgram Supply Port Demand T}
    {ν τ : Supply → Fin T → ℝ} {η : Port → Fin T → ℝ} {ψ : Demand → Fin T → ℝ} :
    IsDualSubproblemFeasible P ν τ η ψ ↔
      (∀ i t, -ν i t + τ i t ≤ P.prodCost i t) ∧
      (∀ p t, η p t ≤ P.importCost p t) ∧
      (∀ i j t, -τ i t + ψ j t ≤ P.transCost (supplyNode i) (demandNode j) t) ∧
      (∀ p j t, -η p t + ψ j t ≤ P.transCost (portNode p) (demandNode j) t) ∧
      (∀ i t, 0 ≤ ν i t) := .rfl

lemma isDualSubproblemFeasible_iff_forall_period {Supply Port Demand : Type*} {T : ℕ}
    {P : HydrogenExpansionProgram Supply Port Demand T}
    {ν τ : Supply → Fin T → ℝ} {η : Port → Fin T → ℝ} {ψ : Demand → Fin T → ℝ} :
    IsDualSubproblemFeasible P ν τ η ψ ↔
      ∀ t : Fin T, IsPeriodDualSubproblemFeasible P t (fun i ↦ ν i t) (fun i ↦ τ i t)
        (fun p ↦ η p t) (fun j ↦ ψ j t) := by
  simp only [isDualSubproblemFeasible_iff, isPeriodDualSubproblemFeasible_iff]
  aesop

/-- Full-horizon dual objective value for the second-stage operational LP subproblem. -/
def dualSubproblemObj {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    (y : Supply → Fin T → ℝ) (ξ : Demand → Fin T → ℝ)
    (ν : Supply → Fin T → ℝ) (ψ : Demand → Fin T → ℝ) : ℝ :=
  ∑ t : Fin T, periodDualSubproblemObj P y t (fun j ↦ ξ j t) (fun i ↦ ν i t) (fun j ↦ ψ j t)

lemma dualSubproblemObj_def {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    (y : Supply → Fin T → ℝ) (ξ : Demand → Fin T → ℝ)
    (ν : Supply → Fin T → ℝ) (ψ : Demand → Fin T → ℝ) :
    dualSubproblemObj P y ξ ν ψ =
      ∑ t : Fin T,
        periodDualSubproblemObj P y t (fun j ↦ ξ j t) (fun i ↦ ν i t) (fun j ↦ ψ j t) := by rfl

/-- Existence of a feasible dual solution for the single-period operational LP subproblem. -/
theorem exists_isPeriodDualSubproblemFeasible {Supply Port Demand : Type*}
    [Finite Supply] [Finite Port] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T) (t : Fin T) :
    ∃ νt τt ηt ψt, IsPeriodDualSubproblemFeasible P t νt τt ηt ψt := by
  let _ := Fintype.ofFinite Supply
  let _ := Fintype.ofFinite Port
  let τ₀ : Supply → ℝ := fun i ↦ P.prodCost i t
  let η₀ : Port → ℝ := fun p ↦ P.importCost p t
  let ψ₀ : Demand → ℝ := fun j ↦
    -(∑ i : Supply, (|P.prodCost i t| + |P.transCost (supplyNode i) (demandNode j) t|)) -
      (∑ p : Port, (|P.importCost p t| + |P.transCost (portNode p) (demandNode j) t|))
  refine ⟨0, τ₀, η₀, ψ₀, fun _ ↦ by simp [τ₀], fun _ ↦ le_rfl, fun i j ↦ ?_, fun p j ↦ ?_,
    fun _ ↦ le_rfl⟩
  · have h1 : |P.prodCost i t| + |P.transCost (supplyNode i) (demandNode j) t| ≤
        ∑ i' : Supply, (|P.prodCost i' t| + |P.transCost (supplyNode i') (demandNode j) t|) :=
      Finset.single_le_sum
        (f := fun i' : Supply ↦
          |P.prodCost i' t| + |P.transCost (supplyNode i') (demandNode j) t|)
        (fun i' _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ i)
    have h2 :
        0 ≤ ∑ p' : Port, (|P.importCost p' t| + |P.transCost (portNode p') (demandNode j) t|) :=
      Finset.sum_nonneg fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)
    dsimp [τ₀, ψ₀]
    linarith [neg_le_abs (P.prodCost i t), neg_le_abs (P.transCost (supplyNode i) (demandNode j) t)]
  · have h1 :
        0 ≤ ∑ i' : Supply, (|P.prodCost i' t| + |P.transCost (supplyNode i') (demandNode j) t|) :=
      Finset.sum_nonneg fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)
    have h2 : |P.importCost p t| + |P.transCost (portNode p) (demandNode j) t| ≤
        ∑ p' : Port, (|P.importCost p' t| + |P.transCost (portNode p') (demandNode j) t|) :=
      Finset.single_le_sum
        (f := fun p' : Port ↦
          |P.importCost p' t| + |P.transCost (portNode p') (demandNode j) t|)
        (fun p' _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ p)
    dsimp [η₀, ψ₀]
    linarith [neg_le_abs (P.importCost p t), neg_le_abs (P.transCost (portNode p) (demandNode j) t)]

/-- Exact duality gap identity between the single-period primal and dual subproblem objectives. -/
theorem periodSubproblemObj_sub_periodDualSubproblemObj_eq {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    (y : Supply → Fin T → ℝ) (t : Fin T) (ξt : Demand → ℝ)
    (ht : Supply → ℝ) (zt : NetworkNode Supply Port Demand → NetworkNode Supply Port Demand → ℝ)
    (vt : Port → ℝ) (νt τt : Supply → ℝ) (ηt : Port → ℝ) (ψt : Demand → ℝ)
    (hc2 : ∀ i, ht i = ∑ j : Demand, zt (supplyNode i) (demandNode j))
    (hc3 : ∀ p, vt p = ∑ j : Demand, zt (portNode p) (demandNode j))
    (hc4 : ∀ j, (∑ i : Supply, zt (supplyNode i) (demandNode j)) +
      (∑ p : Port, zt (portNode p) (demandNode j)) = ξt j) :
    periodSubproblemObj P t ξt ht zt vt - periodDualSubproblemObj P y t ξt νt ψt =
      (∑ i : Supply, (cumCapacity y i t - ht i) * νt i) +
      (∑ i : Supply, (P.prodCost i t + νt i - τt i) * ht i) +
      (∑ p : Port, (P.importCost p t - ηt p) * vt p) +
      (∑ i : Supply, ∑ j : Demand,
        (P.transCost (supplyNode i) (demandNode j) t + τt i - ψt j) *
          zt (supplyNode i) (demandNode j)) +
      (∑ p : Port, ∑ j : Demand,
        (P.transCost (portNode p) (demandNode j) t + ηt p - ψt j) *
          zt (portNode p) (demandNode j)) := by
  rw [periodSubproblemObj_def, periodDualSubproblemObj_def]
  have hξ_id : ∑ j : Demand, ξt j * ψt j =
      (∑ i : Supply, τt i * ht i) + (∑ p : Port, ηt p * vt p) -
      (∑ i : Supply, ∑ j : Demand, (τt i - ψt j) * zt (supplyNode i) (demandNode j)) -
      (∑ p : Port, ∑ j : Demand, (ηt p - ψt j) * zt (portNode p) (demandNode j)) := by
    have h1 : ∑ j : Demand, ξt j * ψt j =
        (∑ i : Supply, ∑ j : Demand, ψt j * zt (supplyNode i) (demandNode j)) +
        (∑ p : Port, ∑ j : Demand, ψt j * zt (portNode p) (demandNode j)) := by
      calc ∑ j : Demand, ξt j * ψt j
          = ∑ j : Demand, ((∑ i : Supply, zt (supplyNode i) (demandNode j)) +
              (∑ p : Port, zt (portNode p) (demandNode j))) * ψt j := by
              refine Finset.sum_congr rfl fun j _ ↦ by rw [hc4 j]
        _ = (∑ j : Demand, ∑ i : Supply, ψt j * zt (supplyNode i) (demandNode j)) +
            (∑ j : Demand, ∑ p : Port, ψt j * zt (portNode p) (demandNode j)) := by
              simp_rw [add_mul, Finset.sum_add_distrib, Finset.sum_mul, mul_comm]
        _ = (∑ i : Supply, ∑ j : Demand, ψt j * zt (supplyNode i) (demandNode j)) +
            (∑ p : Port, ∑ j : Demand, ψt j * zt (portNode p) (demandNode j)) := by
              rw [Finset.sum_comm]; congr 1; exact Finset.sum_comm
    have h2 : ∑ i : Supply, τt i * ht i =
        ∑ i : Supply, ∑ j : Demand, τt i * zt (supplyNode i) (demandNode j) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hc2 i, Finset.mul_sum]
    have h3 : ∑ p : Port, ηt p * vt p =
        ∑ p : Port, ∑ j : Demand, ηt p * zt (portNode p) (demandNode j) :=
      Finset.sum_congr rfl fun p _ ↦ by rw [hc3 p, Finset.mul_sum]
    rw [h1, h2, h3]
    simp only [sub_mul, Finset.sum_sub_distrib]
    ring
  have htrans : ∑ j : Demand, (((∑ i : Supply, P.transCost (supplyNode i) (demandNode j) t *
          zt (supplyNode i) (demandNode j)) +
        (∑ p : Port, P.transCost (portNode p) (demandNode j) t *
          zt (portNode p) (demandNode j))) - P.revenue j t * ξt j) =
      (∑ i : Supply, ∑ j : Demand, P.transCost (supplyNode i) (demandNode j) t *
        zt (supplyNode i) (demandNode j)) +
      (∑ p : Port, ∑ j : Demand, P.transCost (portNode p) (demandNode j) t *
        zt (portNode p) (demandNode j)) -
      ∑ j : Demand, P.revenue j t * ξt j := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun j i ↦
      P.transCost (supplyNode i) (demandNode j) t * zt (supplyNode i) (demandNode j)),
      Finset.sum_comm (f := fun j p ↦
        P.transCost (portNode p) (demandNode j) t * zt (portNode p) (demandNode j))]
  rw [htrans]
  have hrev : ∑ j : Demand, (ξt j * ψt j - P.revenue j t * ξt j) =
      (∑ j : Demand, ξt j * ψt j) - ∑ j : Demand, P.revenue j t * ξt j :=
    Finset.sum_sub_distrib (f := fun j ↦ ξt j * ψt j) (g := fun j ↦ P.revenue j t * ξt j)
  rw [hrev, hξ_id]
  simp only [add_mul, sub_mul, neg_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib]
  have hcomm : ∑ i : Supply, ht i * νt i = ∑ i : Supply, νt i * ht i :=
    Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  linarith [hcomm]

/-- Weak LP duality for the single-period operational subproblem: any feasible dual objective value
is at most any feasible primal objective value. -/
theorem periodDualSubproblemObj_le_periodSubproblemObj {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    {y : Supply → Fin T → ℝ} {t : Fin T} {ξt : Demand → ℝ}
    {ht : Supply → ℝ} {zt : NetworkNode Supply Port Demand → NetworkNode Supply Port Demand → ℝ}
    {vt : Port → ℝ} {νt τt : Supply → ℝ} {ηt : Port → ℝ} {ψt : Demand → ℝ}
    (hf : IsPeriodSubproblemFeasible y t ξt ht zt vt)
    (hd : IsPeriodDualSubproblemFeasible P t νt τt ηt ψt) :
    periodDualSubproblemObj P y t ξt νt ψt ≤ periodSubproblemObj P t ξt ht zt vt := by
  rcases isPeriodSubproblemFeasible_iff.mp hf with ⟨hf1, hf2, hf3, hf4, hf5, hf6, hf7⟩
  have hgap := periodSubproblemObj_sub_periodDualSubproblemObj_eq P y t ξt ht zt vt νt τt ηt ψt
    hf2 hf3 hf4
  have t1 : 0 ≤ ∑ i : Supply, (cumCapacity y i t - ht i) * νt i :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (sub_nonneg.mpr (hf1 i)) (hd.2.2.2.2 i)
  have t2 : 0 ≤ ∑ i : Supply, (P.prodCost i t + νt i - τt i) * ht i :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (by linarith [hd.1 i]) (hf5 i)
  have t3 : 0 ≤ ∑ p : Port, (P.importCost p t - ηt p) * vt p :=
    Finset.sum_nonneg fun p _ ↦ mul_nonneg (by linarith [hd.2.1 p]) (hf7 p)
  have t4 : 0 ≤ ∑ i : Supply, ∑ j : Demand,
      (P.transCost (supplyNode i) (demandNode j) t + τt i - ψt j) *
        zt (supplyNode i) (demandNode j) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (by linarith [hd.2.2.1 i j]) (hf6 _ _)
  have t5 : 0 ≤ ∑ p : Port, ∑ j : Demand,
      (P.transCost (portNode p) (demandNode j) t + ηt p - ψt j) *
        zt (portNode p) (demandNode j) :=
    Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (by linarith [hd.2.2.2.1 p j]) (hf6 _ _)
  linarith

-- Matrix LP bridge for `periodRecourseValue` -> `periodDualSubproblemObj`
private abbrev SpRow (Supply Port Demand : Type*) :=
  Supply ⊕ Supply ⊕ Port ⊕ Demand

private abbrev SpCol (Supply Port Demand : Type*) :=
  Supply ⊕ (Supply × Demand) ⊕ (Port × Demand) ⊕ Port

private noncomputable def periodDualMatrix {Supply Port Demand : Type*}
    [DecidableEq Supply] [DecidableEq Port] [DecidableEq Demand] :
    Matrix (SpCol Supply Port Demand) (SpRow Supply Port Demand) ℝ :=
  Matrix.of fun c r ↦ match c, r with
    | Sum.inl i, Sum.inl i' => if i = i' then -1 else 0
    | Sum.inl i, Sum.inr (Sum.inl i') => if i = i' then 1 else 0
    | Sum.inr (Sum.inl (i, _)), Sum.inr (Sum.inl i') => if i = i' then -1 else 0
    | Sum.inr (Sum.inl (_, j)), Sum.inr (Sum.inr (Sum.inr j')) => if j = j' then 1 else 0
    | Sum.inr (Sum.inr (Sum.inl (p, _))), Sum.inr (Sum.inr (Sum.inl p')) => if p = p' then -1 else 0
    | Sum.inr (Sum.inr (Sum.inl (_, j))), Sum.inr (Sum.inr (Sum.inr j')) => if j = j' then 1 else 0
    | Sum.inr (Sum.inr (Sum.inr p)), Sum.inr (Sum.inr (Sum.inl p')) => if p = p' then 1 else 0
    | _, _ => 0

private def periodDualCost {Supply Port Demand : Type*} {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T) (t : Fin T) :
    SpCol Supply Port Demand → ℝ
  | Sum.inl i => P.prodCost i t
  | Sum.inr (Sum.inl (i, j)) => P.transCost (supplyNode i) (demandNode j) t
  | Sum.inr (Sum.inr (Sum.inl (p, j))) => P.transCost (portNode p) (demandNode j) t
  | Sum.inr (Sum.inr (Sum.inr p)) => P.importCost p t

private def periodDualRhs {Supply Port Demand : Type*} {T : ℕ}
    (y : Supply → Fin T → ℝ) (t : Fin T) (ξt : Demand → ℝ) :
    SpRow Supply Port Demand → ℝ
  | Sum.inl i => -cumCapacity y i t
  | Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr (Sum.inl _)) => 0
  | Sum.inr (Sum.inr (Sum.inr j)) => ξt j

private noncomputable def periodDualFullMatrix {Supply Port Demand : Type*}
    [DecidableEq Supply] [DecidableEq Port] [DecidableEq Demand] :
    Matrix (SpCol Supply Port Demand ⊕ Supply) (SpRow Supply Port Demand) ℝ :=
  Matrix.fromRows (periodDualMatrix)
    (Matrix.of fun i r ↦ match r with | Sum.inl i' => if i = i' then -1 else 0 | _ => 0)

private def periodDualFullCost {Supply Port Demand : Type*} {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T) (t : Fin T) :
    SpCol Supply Port Demand ⊕ Supply → ℝ :=
  Sum.elim (periodDualCost P t) 0

private def packDualVar {Supply Port Demand : Type*}
    (νt τt : Supply → ℝ) (ηt : Port → ℝ) (ψt : Demand → ℝ) :
    SpRow Supply Port Demand → ℝ
  | Sum.inl i => νt i
  | Sum.inr (Sum.inl i) => τt i
  | Sum.inr (Sum.inr (Sum.inl p)) => ηt p
  | Sum.inr (Sum.inr (Sum.inr j)) => ψt j

private lemma periodDualFullMatrix_mulVec_pack {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand]
    [DecidableEq Supply] [DecidableEq Port] [DecidableEq Demand]
    (νt τt : Supply → ℝ) (ηt : Port → ℝ) (ψt : Demand → ℝ) :
    (∀ i, (periodDualFullMatrix *ᵥ packDualVar νt τt ηt ψt) (Sum.inl (Sum.inl i)) =
      -νt i + τt i) ∧
    (∀ i j, (periodDualFullMatrix *ᵥ packDualVar νt τt ηt ψt)
        (Sum.inl (Sum.inr (Sum.inl (i, j)))) = -τt i + ψt j) ∧
    (∀ p j, (periodDualFullMatrix *ᵥ packDualVar νt τt ηt ψt)
        (Sum.inl (Sum.inr (Sum.inr (Sum.inl (p, j))))) = -ηt p + ψt j) ∧
    (∀ p, (periodDualFullMatrix *ᵥ packDualVar νt τt ηt ψt)
        (Sum.inl (Sum.inr (Sum.inr (Sum.inr p)))) = ηt p) ∧
    (∀ i, (periodDualFullMatrix *ᵥ packDualVar νt τt ηt ψt) (Sum.inr i) = -νt i) := by
  refine ⟨fun i ↦ ?_, fun i j ↦ ?_, fun p j ↦ ?_, fun p ↦ ?_, fun i ↦ ?_⟩ <;>
    simp [periodDualFullMatrix, periodDualMatrix, Matrix.mulVec, dotProduct, packDualVar,
      Fintype.sum_sum_type]

private lemma periodDualRhs_dotProduct_pack {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (y : Supply → Fin T → ℝ) (t : Fin T) (ξt : Demand → ℝ)
    (νt τt : Supply → ℝ) (ηt : Port → ℝ) (ψt : Demand → ℝ) :
    periodDualRhs y t ξt ⬝ᵥ packDualVar νt τt ηt ψt =
      (∑ i : Supply, -cumCapacity y i t * νt i) + ∑ j : Demand, ξt j * ψt j := by
  simp [dotProduct, periodDualRhs, packDualVar, Fintype.sum_sum_type]

/-- Strong LP duality for the single-period operational subproblem: there exists a feasible dual
solution `(νt, τt, ηt, ψt)` attaining `periodRecourseValue P y ξt t`. -/
theorem exists_isPeriodDualSubproblemFeasible_eq_periodRecourseValue {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] [Nonempty Port] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    {y : Supply → Fin T → ℝ} (hy : ∀ i t', 0 ≤ y i t') (t : Fin T)
    {ξt : Demand → ℝ} (hξ : ∀ j, 0 ≤ ξt j) :
    ∃ νt τt ηt ψt, IsPeriodDualSubproblemFeasible P t νt τt ηt ψt ∧
      periodDualSubproblemObj P y t ξt νt ψt = periodRecourseValue P y ξt t := by
  classical
  let A : Matrix (SpCol Supply Port Demand ⊕ Supply) (SpRow Supply Port Demand) ℝ :=
    -periodDualFullMatrix
  let b : SpCol Supply Port Demand ⊕ Supply → ℝ := -periodDualFullCost P t
  let c : SpRow Supply Port Demand → ℝ := -periodDualRhs y t ξt
  have hP_feas : ∃ d, LinearProgramming.IsUnrestrictedIneqPrimalFeasible A b d := by
    obtain ⟨νt, τt, ηt, ψt, hd⟩ := exists_isPeriodDualSubproblemFeasible P t
    refine ⟨packDualVar νt τt ηt ψt, fun k ↦ ?_⟩
    have hm := periodDualFullMatrix_mulVec_pack νt τt ηt ψt
    dsimp [A, b, periodDualFullCost]
    rw [Matrix.neg_mulVec, Pi.neg_apply]
    change -(Sum.elim (periodDualCost P t) 0 k) ≤
      -((periodDualFullMatrix *ᵥ packDualVar νt τt ηt ψt) k)
    rw [neg_le_neg_iff]
    rcases k with ((i | ⟨i, j⟩ | ⟨p, j⟩ | p) | i)
    · simpa [periodDualCost, hm.1 i] using hd.1 i
    · simpa [periodDualCost, hm.2.1 i j] using hd.2.2.1 i j
    · simpa [periodDualCost, hm.2.2.1 p j] using hd.2.2.2.1 p j
    · simpa [periodDualCost, hm.2.2.2.1 p] using hd.2.1 p
    · have h0 := hd.2.2.2.2 i
      simpa [hm.2.2.2.2 i] using h0
  obtain ⟨ht₀, zt₀, vt₀, hf₀⟩ := exists_isPeriodSubproblemFeasible (Port := Port) hy t hξ
  let packPrimal (ht : Supply → ℝ)
      (zt : NetworkNode Supply Port Demand → NetworkNode Supply Port Demand → ℝ)
      (vt : Port → ℝ) (st : Supply → ℝ) : SpCol Supply Port Demand ⊕ Supply → ℝ
    | Sum.inl (Sum.inl i) => ht i
    | Sum.inl (Sum.inr (Sum.inl (i, j))) => zt (supplyNode i) (demandNode j)
    | Sum.inl (Sum.inr (Sum.inr (Sum.inl (p, j)))) => zt (portNode p) (demandNode j)
    | Sum.inl (Sum.inr (Sum.inr (Sum.inr p))) => vt p
    | Sum.inr i => st i
  have hpack_dual : ∀ (ht : Supply → ℝ)
      (zt : NetworkNode Supply Port Demand → NetworkNode Supply Port Demand → ℝ)
      (vt : Port → ℝ) (st : Supply → ℝ),
      A.transpose *ᵥ packPrimal ht zt vt st = c ↔
        (∀ i, ht i + st i = cumCapacity y i t) ∧
        (∀ i, ht i = ∑ j : Demand, zt (supplyNode i) (demandNode j)) ∧
        (∀ p, vt p = ∑ j : Demand, zt (portNode p) (demandNode j)) ∧
        (∀ j, (∑ i : Supply, zt (supplyNode i) (demandNode j)) +
          (∑ p : Port, zt (portNode p) (demandNode j)) = ξt j) := by
    intro ht zt vt st
    rw [funext_iff]
    constructor
    · intro h
      refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun p ↦ ?_, fun j ↦ ?_⟩
      · have hi := h (Sum.inl i)
        simp [A, c, periodDualFullMatrix, periodDualMatrix, periodDualRhs, Matrix.mulVec,
          dotProduct, packPrimal, Fintype.sum_sum_type] at hi
        linarith
      · have hi := h (Sum.inr (Sum.inl i))
        simp [A, c, periodDualFullMatrix, periodDualMatrix, periodDualRhs, Matrix.mulVec,
          dotProduct, packPrimal, Fintype.sum_sum_type, Fintype.sum_prod_type] at hi
        linarith
      · have hp := h (Sum.inr (Sum.inr (Sum.inl p)))
        simp [A, c, periodDualFullMatrix, periodDualMatrix, periodDualRhs, Matrix.mulVec,
          dotProduct, packPrimal, Fintype.sum_sum_type, Fintype.sum_prod_type] at hp
        linarith
      · have hj := h (Sum.inr (Sum.inr (Sum.inr j)))
        simp [A, c, periodDualFullMatrix, periodDualMatrix, periodDualRhs, Matrix.mulVec,
          dotProduct, packPrimal, Fintype.sum_sum_type, Fintype.sum_prod_type] at hj
        linarith
    · rintro ⟨h1, h2, h3, h4⟩ (i | i | p | j)
      · simp [A, c, periodDualFullMatrix, periodDualMatrix, periodDualRhs, Matrix.mulVec,
          dotProduct, packPrimal, Fintype.sum_sum_type]; linarith [h1 i]
      · simp [A, c, periodDualFullMatrix, periodDualMatrix, periodDualRhs, Matrix.mulVec,
          dotProduct, packPrimal, Fintype.sum_sum_type, Fintype.sum_prod_type]; linarith [h2 i]
      · simp [A, c, periodDualFullMatrix, periodDualMatrix, periodDualRhs, Matrix.mulVec,
          dotProduct, packPrimal, Fintype.sum_sum_type, Fintype.sum_prod_type]; linarith [h3 p]
      · simp [A, c, periodDualFullMatrix, periodDualMatrix, periodDualRhs, Matrix.mulVec,
          dotProduct, packPrimal, Fintype.sum_sum_type, Fintype.sum_prod_type]; linarith [h4 j]
  have hD_feas : ∃ u, LinearProgramming.IsUnrestrictedIneqDualFeasible A c u := by
    rcases isPeriodSubproblemFeasible_iff.mp hf₀ with
      ⟨hf₀1, hf₀2, hf₀3, hf₀4, hf₀5, hf₀6, hf₀7⟩
    refine ⟨packPrimal ht₀ zt₀ vt₀ (fun i ↦ cumCapacity y i t - ht₀ i), ?_, ?_⟩
    · exact (hpack_dual _ _ _ _).mpr ⟨fun i ↦ by ring, hf₀2, hf₀3, hf₀4⟩
    · rintro ((i | ⟨i, j⟩ | ⟨p, j⟩ | p) | i)
      · exact hf₀5 i
      · exact hf₀6 _ _
      · exact hf₀6 _ _
      · exact hf₀7 p
      · exact sub_nonneg.mpr (hf₀1 i)
  obtain ⟨d_star, u_star, hd_star, hu_star, heq_du⟩ :=
    LinearProgramming.exists_isUnrestrictedIneqPrimalOptimal_and_dualOptimal_of_feasible
      hP_feas hD_feas
  let νt : Supply → ℝ := fun i ↦ d_star (Sum.inl i)
  let τt : Supply → ℝ := fun i ↦ d_star (Sum.inr (Sum.inl i))
  let ηt : Port → ℝ := fun p ↦ d_star (Sum.inr (Sum.inr (Sum.inl p)))
  let ψt : Demand → ℝ := fun j ↦ d_star (Sum.inr (Sum.inr (Sum.inr j)))
  have hd_eq : d_star = packDualVar νt τt ηt ψt := by
    ext (i | i | p | j) <;> rfl
  have hd_feas : IsPeriodDualSubproblemFeasible P t νt τt ηt ψt := by
    have hp := hd_star.isUnrestrictedIneqPrimalFeasible
    have hm := periodDualFullMatrix_mulVec_pack νt τt ηt ψt
    rw [← hd_eq] at hm
    refine ⟨fun i ↦ ?_, fun p ↦ ?_, fun i j ↦ ?_, fun p j ↦ ?_, fun i ↦ ?_⟩
    · have hk := hp.le_mulVec (Sum.inl (Sum.inl i))
      dsimp [A, b, periodDualFullCost, periodDualCost] at hk
      rw [Matrix.neg_mulVec, Pi.neg_apply, hm.1 i] at hk; linarith
    · have hk := hp.le_mulVec (Sum.inl (Sum.inr (Sum.inr (Sum.inr p))))
      dsimp [A, b, periodDualFullCost, periodDualCost] at hk
      rw [Matrix.neg_mulVec, Pi.neg_apply, hm.2.2.2.1 p] at hk; linarith
    · have hk := hp.le_mulVec (Sum.inl (Sum.inr (Sum.inl (i, j))))
      dsimp [A, b, periodDualFullCost, periodDualCost] at hk
      rw [Matrix.neg_mulVec, Pi.neg_apply, hm.2.1 i j] at hk; linarith
    · have hk := hp.le_mulVec (Sum.inl (Sum.inr (Sum.inr (Sum.inl (p, j)))))
      dsimp [A, b, periodDualFullCost, periodDualCost] at hk
      rw [Matrix.neg_mulVec, Pi.neg_apply, hm.2.2.1 p j] at hk; linarith
    · have hk := hp.le_mulVec (Sum.inr i)
      dsimp [A, b, periodDualFullCost] at hk
      rw [Matrix.neg_mulVec, Pi.neg_apply, hm.2.2.2.2 i] at hk; linarith
  obtain ⟨ht_opt, zt_opt, vt_opt, hf_opt, hL_opt⟩ := exists_isLeast_periodSubproblemObj P hy t hξ
  have hdual_val : periodDualSubproblemObj P y t ξt νt ψt = -(c ⬝ᵥ d_star) -
      ∑ j : Demand, P.revenue j t * ξt j := by
    rw [periodDualSubproblemObj_def, hd_eq]
    have hdot := periodDualRhs_dotProduct_pack y t ξt νt τt ηt ψt
    have hc_dot : -(c ⬝ᵥ packDualVar νt τt ηt ψt) =
        periodDualRhs y t ξt ⬝ᵥ packDualVar νt τt ηt ψt := by
      dsimp [c]; rw [neg_dotProduct, neg_neg]
    rw [hc_dot, hdot, Finset.sum_sub_distrib]; ring
  have hle_opt : periodSubproblemObj P t ξt ht_opt zt_opt vt_opt ≤
      periodDualSubproblemObj P y t ξt νt ψt := by
    let ht_s : Supply → ℝ := fun i ↦ u_star (Sum.inl (Sum.inl i))
    let zt_s : NetworkNode Supply Port Demand → NetworkNode Supply Port Demand → ℝ :=
      fun a b ↦ match a, b with
        | Sum.inl i, Sum.inr (Sum.inr j) => u_star (Sum.inl (Sum.inr (Sum.inl (i, j))))
        | Sum.inr (Sum.inl p), Sum.inr (Sum.inr j) =>
          u_star (Sum.inl (Sum.inr (Sum.inr (Sum.inl (p, j)))))
        | _, _ => 0
    let vt_s : Port → ℝ := fun p ↦ u_star (Sum.inl (Sum.inr (Sum.inr (Sum.inr p))))
    let st_s : Supply → ℝ := fun i ↦ u_star (Sum.inr i)
    have hu_eq : u_star = packPrimal ht_s zt_s vt_s st_s := by
      ext ((i | ⟨i, j⟩ | ⟨p, j⟩ | p) | i) <;>
        simp [packPrimal, ht_s, zt_s, vt_s, st_s, supplyNode_def, portNode_def, demandNode_def]
    have hfeas_u : IsPeriodSubproblemFeasible y t ξt ht_s zt_s vt_s := by
      obtain ⟨hu_feas_eq, hu_nn⟩ := hu_star.isUnrestrictedIneqDualFeasible
      rw [hu_eq] at hu_feas_eq
      obtain ⟨h1, h2, h3, h4⟩ := (hpack_dual _ _ _ _).mp hu_feas_eq
      refine isPeriodSubproblemFeasible_iff.mpr
        ⟨fun i ↦ ?_, h2, h3, h4, fun i ↦ hu_nn (Sum.inl (Sum.inl i)),
        fun a b ↦ ?_, fun p ↦ hu_nn (Sum.inl (Sum.inr (Sum.inr (Sum.inr p))))⟩
      · have hs : 0 ≤ st_s i := hu_nn (Sum.inr i)
        linarith [h1 i]
      · rcases a with i | (p | d₁) <;> rcases b with i' | (p' | j)
        · exact le_rfl
        · exact le_rfl
        · exact hu_nn (Sum.inl (Sum.inr (Sum.inl (i, j))))
        · exact le_rfl
        · exact le_rfl
        · exact hu_nn (Sum.inl (Sum.inr (Sum.inr (Sum.inl (p, j)))))
        · exact le_rfl
        · exact le_rfl
        · exact le_rfl
    have hb_u : -(b ⬝ᵥ u_star) =
        periodSubproblemObj P t ξt ht_s zt_s vt_s + ∑ j : Demand, P.revenue j t * ξt j := by
      have hdot_u : b ⬝ᵥ u_star =
          -(∑ i : Supply, P.prodCost i t * ht_s i +
            (∑ i : Supply, ∑ j : Demand,
              P.transCost (supplyNode i) (demandNode j) t *
                zt_s (supplyNode i) (demandNode j)) +
            (∑ p : Port, ∑ j : Demand,
              P.transCost (portNode p) (demandNode j) t *
                zt_s (portNode p) (demandNode j)) +
            ∑ p : Port, P.importCost p t * vt_s p) := by
        rw [hu_eq]
        simp [b, periodDualFullCost, periodDualCost, packPrimal, dotProduct,
          Fintype.sum_sum_type, Fintype.sum_prod_type]
        ring
      rw [hdot_u, neg_neg, periodSubproblemObj_def]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hs1 : ∑ i : Supply, ∑ j : Demand,
            P.transCost (supplyNode i) (demandNode j) t * zt_s (supplyNode i) (demandNode j) =
          ∑ j : Demand, ∑ i : Supply,
            P.transCost (supplyNode i) (demandNode j) t * zt_s (supplyNode i) (demandNode j) :=
        Finset.sum_comm
      have hs2 : ∑ p : Port, ∑ j : Demand,
            P.transCost (portNode p) (demandNode j) t * zt_s (portNode p) (demandNode j) =
          ∑ j : Demand, ∑ p : Port,
            P.transCost (portNode p) (demandNode j) t * zt_s (portNode p) (demandNode j) :=
        Finset.sum_comm
      rw [hs1, hs2]; ring
    have h1 : periodSubproblemObj P t ξt ht_opt zt_opt vt_opt ≤
        periodSubproblemObj P t ξt ht_s zt_s vt_s :=
      hL_opt.2 ⟨(ht_s, zt_s, vt_s), hfeas_u, rfl⟩
    rw [hdual_val, heq_du, hb_u]
    linarith
  have hge_opt : periodDualSubproblemObj P y t ξt νt ψt ≤
      periodSubproblemObj P t ξt ht_opt zt_opt vt_opt :=
    periodDualSubproblemObj_le_periodSubproblemObj P hf_opt hd_feas
  have hL_cs := hL_opt.csInf_eq
  rw [← periodRecourseValue_def] at hL_cs
  exact ⟨νt, τt, ηt, ψt, hd_feas, (le_antisymm hge_opt hle_opt).trans hL_cs.symm⟩

/-- Single-period strong LP duality in supremum form: `periodRecourseValue P y ξt t` equals the
supremum of `periodDualSubproblemObj` over dual-feasible multipliers. -/
theorem periodRecourseValue_eq_periodDualObj {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] [Nonempty Port] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    {y : Supply → Fin T → ℝ} (hy : ∀ i t', 0 ≤ y i t') (t : Fin T)
    {ξt : Demand → ℝ} (hξ : ∀ j, 0 ≤ ξt j) :
    periodRecourseValue P y ξt t =
      sSup {v : ℝ | ∃ νt τt ηt ψt, IsPeriodDualSubproblemFeasible P t νt τt ηt ψt ∧
        v = periodDualSubproblemObj P y t ξt νt ψt} := by
  obtain ⟨νt, τt, ηt, ψt, hd, heq⟩ :=
    exists_isPeriodDualSubproblemFeasible_eq_periodRecourseValue P hy t hξ
  have hG : IsGreatest {v : ℝ | ∃ νt τt ηt ψt, IsPeriodDualSubproblemFeasible P t νt τt ηt ψt ∧
      v = periodDualSubproblemObj P y t ξt νt ψt} (periodRecourseValue P y ξt t) := by
    refine ⟨⟨νt, τt, ηt, ψt, hd, heq.symm⟩, ?_⟩
    rintro _ ⟨νt', τt', ηt', ψt', hd', rfl⟩
    obtain ⟨ht, zt, vt, hf, heq_p⟩ := exists_feasible_periodRecourseValue_eq P hy t hξ
    rw [← heq_p]
    exact periodDualSubproblemObj_le_periodSubproblemObj P hf hd'
  exact hG.csSup_eq.symm

/-- Full-horizon operational LP strong duality: when `y ≥ 0` and `ξ ≥ 0`, there exist dual-feasible
multipliers `(ν, τ, η, ψ)` whose `dualSubproblemObj` equals `recourseValue P y ξ`. -/
theorem recourseValue_eq_dualSubproblemObj {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] [Nonempty Port] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    {y : Supply → Fin T → ℝ} (hy : ∀ i t, 0 ≤ y i t)
    {ξ : Demand → Fin T → ℝ} (hξ : ∀ j t, 0 ≤ ξ j t) :
    ∃ ν τ η ψ, IsDualSubproblemFeasible P ν τ η ψ ∧
      dualSubproblemObj P y ξ ν ψ = recourseValue P y ξ := by
  choose νt τt ηt ψt h_spec using fun t : Fin T ↦
    exists_isPeriodDualSubproblemFeasible_eq_periodRecourseValue P hy t (fun j ↦ hξ j t)
  refine ⟨fun i t ↦ νt t i, fun i t ↦ τt t i, fun p t ↦ ηt t p, fun j t ↦ ψt t j, ?_, ?_⟩
  · exact isDualSubproblemFeasible_iff_forall_period.mpr fun t ↦ (h_spec t).1
  · rw [recourseValue_eq_sum_periodRecourseValue P hy hξ, dualSubproblemObj_def]
    exact Finset.sum_congr rfl fun t _ ↦ (h_spec t).2

/-! ### 2. Big-M Linearized KKT Conditions (Equations (15)–(16)) -/

/-- Explicit valid Big-M bound for linearizing the operational complementary slackness conditions
on any program `P`, `0 ≤ y ≤ max 0 P.capLimit`, and `ξ ∈ demandSupport P`. -/
noncomputable def validKKTBigM {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T) : ℝ :=
  let maxCap : ℝ := (∑ t : Fin T, ∑ i : Supply, max 0 (P.capLimit i t))
  let maxDem : ℝ := ∑ j : Demand, ∑ t : Fin T, P.demandHigh j t
  let maxCost : ℝ :=
    (∑ t : Fin T, ∑ i : Supply, |P.prodCost i t|) +
    (∑ t : Fin T, ∑ p : Port, |P.importCost p t|) +
    (∑ t : Fin T, ∑ j : Demand,
      ((∑ i : Supply, |P.transCost (supplyNode i) (demandNode j) t|) +
        (∑ p : Port, |P.transCost (portNode p) (demandNode j) t|)))
  max (maxCap + maxDem) (8 * maxCost + 1) + 1

/-- Strict positivity of the explicit KKT Big-M bound `validKKTBigM P`. -/
theorem validKKTBigM_pos {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T) : 0 < validKKTBigM P := by
  dsimp [validKKTBigM]
  have h1 : 0 ≤ ∑ t : Fin T, ∑ i : Supply, |P.prodCost i t| :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have h2 : 0 ≤ ∑ t : Fin T, ∑ p : Port, |P.importCost p t| :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have h3 : 0 ≤ ∑ t : Fin T, ∑ j : Demand,
      ((∑ i : Supply, |P.transCost (supplyNode i) (demandNode j) t|) +
        (∑ p : Port, |P.transCost (portNode p) (demandNode j) t|)) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ add_nonneg
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have h4 : 0 < 8 * ((∑ t : Fin T, ∑ i : Supply, |P.prodCost i t|) +
      (∑ t : Fin T, ∑ p : Port, |P.importCost p t|) +
      (∑ t : Fin T, ∑ j : Demand,
        ((∑ i : Supply, |P.transCost (supplyNode i) (demandNode j) t|) +
          (∑ p : Port, |P.transCost (portNode p) (demandNode j) t|)))) + 1 := by linarith
  exact add_pos_of_nonneg_of_pos (le_trans h4.le (le_max_right _ _)) zero_lt_one

/-- Exact primal-dual feasibility and complementary slackness conditions for a single period `t`. -/
def IsPeriodKKTExactFeasible {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    (y : Supply → Fin T → ℝ) (t : Fin T) (ξt : Demand → ℝ)
    (ht : Supply → ℝ) (zt : NetworkNode Supply Port Demand → NetworkNode Supply Port Demand → ℝ)
    (vt : Port → ℝ) (νt τt : Supply → ℝ) (ηt : Port → ℝ) (ψt : Demand → ℝ) : Prop :=
  IsPeriodSubproblemFeasible y t ξt ht zt vt ∧
  IsPeriodDualSubproblemFeasible P t νt τt ηt ψt ∧
  (∀ i, (cumCapacity y i t - ht i) * νt i = 0) ∧
  (∀ i, (P.prodCost i t + νt i - τt i) * ht i = 0) ∧
  (∀ p, (P.importCost p t - ηt p) * vt p = 0) ∧
  (∀ i j, (P.transCost (supplyNode i) (demandNode j) t + τt i - ψt j) *
    zt (supplyNode i) (demandNode j) = 0) ∧
  (∀ p j, (P.transCost (portNode p) (demandNode j) t + ηt p - ψt j) *
    zt (portNode p) (demandNode j) = 0)

/-- Big-M binary-linearized KKT feasibility predicate for a single period `t`. -/
def IsPeriodKKTLinearFeasible {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    (y : Supply → Fin T → ℝ) (t : Fin T) (ξt : Demand → ℝ) (M : ℝ)
    (ht : Supply → ℝ) (zt : NetworkNode Supply Port Demand → NetworkNode Supply Port Demand → ℝ)
    (vt : Port → ℝ) (νt τt : Supply → ℝ) (ηt : Port → ℝ) (ψt : Demand → ℝ)
    (κ₁ κ₂ : Supply → ℝ) (κ₃ : Port → ℝ)
    (κ₄ : Supply → Demand → ℝ) (κ₅ : Port → Demand → ℝ) : Prop :=
  IsPeriodSubproblemFeasible y t ξt ht zt vt ∧
  IsPeriodDualSubproblemFeasible P t νt τt ηt ψt ∧
  (∀ i, cumCapacity y i t - ht i ≤ M * κ₁ i ∧ νt i ≤ M * (1 - κ₁ i) ∧
    Optimization.IsBinary (κ₁ i)) ∧
  (∀ i, P.prodCost i t + νt i - τt i ≤ M * κ₂ i ∧ ht i ≤ M * (1 - κ₂ i) ∧
    Optimization.IsBinary (κ₂ i)) ∧
  (∀ p, P.importCost p t - ηt p ≤ M * κ₃ p ∧ vt p ≤ M * (1 - κ₃ p) ∧
    Optimization.IsBinary (κ₃ p)) ∧
  (∀ i j, P.transCost (supplyNode i) (demandNode j) t + τt i - ψt j ≤ M * κ₄ i j ∧
    zt (supplyNode i) (demandNode j) ≤ M * (1 - κ₄ i j) ∧ Optimization.IsBinary (κ₄ i j)) ∧
  (∀ p j, P.transCost (portNode p) (demandNode j) t + ηt p - ψt j ≤ M * κ₅ p j ∧
    zt (portNode p) (demandNode j) ≤ M * (1 - κ₅ p j) ∧ Optimization.IsBinary (κ₅ p j))

/-- Full-horizon Big-M binary-linearized KKT feasibility predicate across all periods
`t : Fin T`. -/
def IsKKTLinearFeasible {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    (y : Supply → Fin T → ℝ) (ξ : Demand → Fin T → ℝ) (M : ℝ)
    (h : Supply → Fin T → ℝ)
    (z : NetworkNode Supply Port Demand → NetworkNode Supply Port Demand → Fin T → ℝ)
    (v : Port → Fin T → ℝ) (ν τ : Supply → Fin T → ℝ)
    (η : Port → Fin T → ℝ) (ψ : Demand → Fin T → ℝ)
    (κ₁ κ₂ : Supply → Fin T → ℝ) (κ₃ : Port → Fin T → ℝ)
    (κ₄ : Supply → Demand → Fin T → ℝ) (κ₅ : Port → Demand → Fin T → ℝ) : Prop :=
  ∀ t : Fin T, IsPeriodKKTLinearFeasible P y t (fun j ↦ ξ j t) M
    (fun i ↦ h i t) (fun a b ↦ z a b t) (fun p ↦ v p t)
    (fun i ↦ ν i t) (fun i ↦ τ i t) (fun p ↦ η p t) (fun j ↦ ψ j t)
    (fun i ↦ κ₁ i t) (fun i ↦ κ₂ i t) (fun p ↦ κ₃ p t) (fun i j ↦ κ₄ i j t) (fun p j ↦ κ₅ p j t)

lemma isKKTLinearFeasible_def {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    (y : Supply → Fin T → ℝ) (ξ : Demand → Fin T → ℝ) (M : ℝ)
    (h : Supply → Fin T → ℝ)
    (z : NetworkNode Supply Port Demand → NetworkNode Supply Port Demand → Fin T → ℝ)
    (v : Port → Fin T → ℝ) (ν τ : Supply → Fin T → ℝ)
    (η : Port → Fin T → ℝ) (ψ : Demand → Fin T → ℝ)
    (κ₁ κ₂ : Supply → Fin T → ℝ) (κ₃ : Port → Fin T → ℝ)
    (κ₄ : Supply → Demand → Fin T → ℝ) (κ₅ : Port → Demand → Fin T → ℝ) :
    IsKKTLinearFeasible P y ξ M h z v ν τ η ψ κ₁ κ₂ κ₃ κ₄ κ₅ =
      (∀ t : Fin T, IsPeriodKKTLinearFeasible P y t (fun j ↦ ξ j t) M
        (fun i ↦ h i t) (fun a b ↦ z a b t) (fun p ↦ v p t)
        (fun i ↦ ν i t) (fun i ↦ τ i t) (fun p ↦ η p t) (fun j ↦ ψ j t)
        (fun i ↦ κ₁ i t) (fun i ↦ κ₂ i t) (fun p ↦ κ₃ p t)
        (fun i j ↦ κ₄ i j t) (fun p j ↦ κ₅ p j t)) := by rfl

lemma isKKTLinearFeasible_iff {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    {P : HydrogenExpansionProgram Supply Port Demand T}
    {y : Supply → Fin T → ℝ} {ξ : Demand → Fin T → ℝ} {M : ℝ}
    {h : Supply → Fin T → ℝ}
    {z : NetworkNode Supply Port Demand → NetworkNode Supply Port Demand → Fin T → ℝ}
    {v : Port → Fin T → ℝ} {ν τ : Supply → Fin T → ℝ}
    {η : Port → Fin T → ℝ} {ψ : Demand → Fin T → ℝ}
    {κ₁ κ₂ : Supply → Fin T → ℝ} {κ₃ : Port → Fin T → ℝ}
    {κ₄ : Supply → Demand → Fin T → ℝ} {κ₅ : Port → Demand → Fin T → ℝ} :
    IsKKTLinearFeasible P y ξ M h z v ν τ η ψ κ₁ κ₂ κ₃ κ₄ κ₅ ↔
      ∀ t : Fin T, IsPeriodKKTLinearFeasible P y t (fun j ↦ ξ j t) M
        (fun i ↦ h i t) (fun a b ↦ z a b t) (fun p ↦ v p t)
        (fun i ↦ ν i t) (fun i ↦ τ i t) (fun p ↦ η p t) (fun j ↦ ψ j t)
        (fun i ↦ κ₁ i t) (fun i ↦ κ₂ i t) (fun p ↦ κ₃ p t)
        (fun i j ↦ κ₄ i j t) (fun p j ↦ κ₅ p j t) := .rfl

/-- Every Big-M binary-linearized period-KKT feasible tuple satisfies exact complementary
slackness (`IsPeriodKKTExactFeasible`). -/
theorem isPeriodKKTExactFeasible_of_isPeriodKKTLinearFeasible {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    {P : HydrogenExpansionProgram Supply Port Demand T}
    {y : Supply → Fin T → ℝ} {t : Fin T} {ξt : Demand → ℝ} {M : ℝ}
    {ht : Supply → ℝ} {zt : NetworkNode Supply Port Demand → NetworkNode Supply Port Demand → ℝ}
    {vt : Port → ℝ} {νt τt : Supply → ℝ} {ηt : Port → ℝ} {ψt : Demand → ℝ}
    {κ₁ κ₂ : Supply → ℝ} {κ₃ : Port → ℝ}
    {κ₄ : Supply → Demand → ℝ} {κ₅ : Port → Demand → ℝ}
    (hlin : IsPeriodKKTLinearFeasible P y t ξt M ht zt vt νt τt ηt ψt κ₁ κ₂ κ₃ κ₄ κ₅) :
    IsPeriodKKTExactFeasible P y t ξt ht zt vt νt τt ηt ψt := by
  rcases hlin with ⟨hf, hd, hk1, hk2, hk3, hk4, hk5⟩
  rcases isPeriodSubproblemFeasible_iff.mp hf with ⟨hf1, hf2, hf3, hf4, hf5, hf6, hf7⟩
  refine ⟨hf, hd, fun i ↦ ?_, fun i ↦ ?_, fun p ↦ ?_, fun i j ↦ ?_, fun p j ↦ ?_⟩
  · obtain ⟨a, b, hb⟩ := hk1 i
    rcases hb with h0 | h1
    · rw [h0, mul_zero] at a
      have hle : cumCapacity y i t - ht i = 0 := le_antisymm a (sub_nonneg.mpr (hf1 i))
      rw [hle, zero_mul]
    · rw [h1, sub_self, mul_zero] at b
      have hle : νt i = 0 := le_antisymm b (hd.2.2.2.2 i)
      rw [hle, mul_zero]
  · obtain ⟨a, b, hb⟩ := hk2 i
    rcases hb with h0 | h1
    · rw [h0, mul_zero] at a
      have hle : P.prodCost i t + νt i - τt i = 0 := le_antisymm a (by linarith [hd.1 i])
      rw [hle, zero_mul]
    · rw [h1, sub_self, mul_zero] at b
      have hle : ht i = 0 := le_antisymm b (hf5 i)
      rw [hle, mul_zero]
  · obtain ⟨a, b, hb⟩ := hk3 p
    rcases hb with h0 | h1
    · rw [h0, mul_zero] at a
      have hle : P.importCost p t - ηt p = 0 := le_antisymm a (by linarith [hd.2.1 p])
      rw [hle, zero_mul]
    · rw [h1, sub_self, mul_zero] at b
      have hle : vt p = 0 := le_antisymm b (hf7 p)
      rw [hle, mul_zero]
  · obtain ⟨a, b, hb⟩ := hk4 i j
    rcases hb with h0 | h1
    · rw [h0, mul_zero] at a
      have hle : P.transCost (supplyNode i) (demandNode j) t + τt i - ψt j = 0 :=
        le_antisymm a (by linarith [hd.2.2.1 i j])
      rw [hle, zero_mul]
    · rw [h1, sub_self, mul_zero] at b
      have hle : zt (supplyNode i) (demandNode j) = 0 := le_antisymm b (hf6 _ _)
      rw [hle, mul_zero]
  · obtain ⟨a, b, hb⟩ := hk5 p j
    rcases hb with h0 | h1
    · rw [h0, mul_zero] at a
      have hle : P.transCost (portNode p) (demandNode j) t + ηt p - ψt j = 0 :=
        le_antisymm a (by linarith [hd.2.2.2.1 p j])
      rw [hle, zero_mul]
    · rw [h1, sub_self, mul_zero] at b
      have hle : zt (portNode p) (demandNode j) = 0 := le_antisymm b (hf6 _ _)
      rw [hle, mul_zero]

/-- Any exact period-KKT feasible primal-dual tuple attains `periodRecourseValue P y ξt t`. -/
theorem periodSubproblemObj_eq_periodRecourseValue_of_isPeriodKKTExactFeasible
    {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    {P : HydrogenExpansionProgram Supply Port Demand T}
    {y : Supply → Fin T → ℝ} {t : Fin T} {ξt : Demand → ℝ}
    {ht : Supply → ℝ} {zt : NetworkNode Supply Port Demand → NetworkNode Supply Port Demand → ℝ}
    {vt : Port → ℝ} {νt τt : Supply → ℝ} {ηt : Port → ℝ} {ψt : Demand → ℝ}
    (hkkt : IsPeriodKKTExactFeasible P y t ξt ht zt vt νt τt ηt ψt) :
    periodSubproblemObj P t ξt ht zt vt = periodRecourseValue P y ξt t := by
  rcases hkkt with ⟨hf, hd, hcs1, hcs2, hcs3, hcs4, hcs5⟩
  rcases isPeriodSubproblemFeasible_iff.mp hf with ⟨_, hf2, hf3, hf4, _, _, _⟩
  have hgap := periodSubproblemObj_sub_periodDualSubproblemObj_eq P y t ξt ht zt vt νt τt ηt ψt
    hf2 hf3 hf4
  simp only [hcs1, hcs2, hcs3, hcs4, hcs5, Finset.sum_const_zero, add_zero] at hgap
  have heq : periodSubproblemObj P t ξt ht zt vt = periodDualSubproblemObj P y t ξt νt ψt :=
    sub_eq_zero.mp hgap
  have hle : periodSubproblemObj P t ξt ht zt vt ≤ periodRecourseValue P y ξt t := by
    rw [periodRecourseValue_def]
    refine le_csInf ⟨_, ⟨(ht, zt, vt), hf, rfl⟩⟩ ?_
    rintro _ ⟨⟨ht', zt', vt'⟩, hf', rfl⟩
    exact heq.trans_le (periodDualSubproblemObj_le_periodSubproblemObj P hf' hd)
  exact le_antisymm hle (periodRecourseValue_le_of_feasible P hf)

/-- Existence of a period-`t` primal-dual-binary tuple satisfying `IsPeriodKKTLinearFeasible` with
Big-M bound `validKKTBigM P` and attaining `periodRecourseValue P y ξt t`. -/
theorem exists_isPeriodKKTLinearFeasible_eq_periodRecourseValue {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] [Nonempty Port] {T : ℕ}
    {P : HydrogenExpansionProgram Supply Port Demand T} (hP : IsWellPosedProgram P)
    {y : Supply → Fin T → ℝ} (hy : ∀ i t', 0 ≤ y i t')
    (hy_cap : ∀ i t', y i t' ≤ max 0 (P.capLimit i t'))
    (t : Fin T) {ξt : Demand → ℝ} (hξ : ∀ j, 0 ≤ ξt j) (hξ_hi : ∀ j, ξt j ≤ P.demandHigh j t) :
    ∃ ht zt vt νt τt ηt ψt κ₁ κ₂ κ₃ κ₄ κ₅,
      IsPeriodKKTLinearFeasible P y t ξt (validKKTBigM P)
        ht zt vt νt τt ηt ψt κ₁ κ₂ κ₃ κ₄ κ₅ ∧
      periodSubproblemObj P t ξt ht zt vt = periodRecourseValue P y ξt t := by
  classical
  obtain ⟨ht, zt, vt, hf, heq_p⟩ := exists_feasible_periodRecourseValue_eq P hy t hξ
  rcases isPeriodSubproblemFeasible_iff.mp hf with ⟨hf1, hf2, hf3, hf4, hf5, hf6, hf7⟩
  obtain ⟨νt, τt, ηt, ψt, hd, heq_d⟩ :=
    exists_isPeriodDualSubproblemFeasible_eq_periodRecourseValue P hy t hξ
  have hgap := periodSubproblemObj_sub_periodDualSubproblemObj_eq P y t ξt ht zt vt νt τt ηt ψt
    hf2 hf3 hf4
  rw [heq_p, heq_d, sub_self] at hgap
  have ht1 : ∀ i : Supply, 0 ≤ (cumCapacity y i t - ht i) * νt i := fun i ↦
    mul_nonneg (sub_nonneg.mpr (hf1 i)) (hd.2.2.2.2 i)
  have ht2 : ∀ i : Supply, 0 ≤ (P.prodCost i t + νt i - τt i) * ht i := fun i ↦
    mul_nonneg (by linarith [hd.1 i]) (hf5 i)
  have ht3 : ∀ p : Port, 0 ≤ (P.importCost p t - ηt p) * vt p := fun p ↦
    mul_nonneg (by linarith [hd.2.1 p]) (hf7 p)
  have ht4 : ∀ i : Supply, ∀ j : Demand,
      0 ≤ (P.transCost (supplyNode i) (demandNode j) t + τt i - ψt j) *
        zt (supplyNode i) (demandNode j) := fun i j ↦
    mul_nonneg (by linarith [hd.2.2.1 i j]) (hf6 _ _)
  have ht5 : ∀ p : Port, ∀ j : Demand,
      0 ≤ (P.transCost (portNode p) (demandNode j) t + ηt p - ψt j) *
        zt (portNode p) (demandNode j) := fun p j ↦
    mul_nonneg (by linarith [hd.2.2.2.1 p j]) (hf6 _ _)
  have hs1_nn : 0 ≤ ∑ i : Supply, (cumCapacity y i t - ht i) * νt i :=
    Finset.sum_nonneg fun i _ ↦ ht1 i
  have hs2_nn : 0 ≤ ∑ i : Supply, (P.prodCost i t + νt i - τt i) * ht i :=
    Finset.sum_nonneg fun i _ ↦ ht2 i
  have hs3_nn : 0 ≤ ∑ p : Port, (P.importCost p t - ηt p) * vt p :=
    Finset.sum_nonneg fun p _ ↦ ht3 p
  have hs4_nn : 0 ≤ ∑ i : Supply, ∑ j : Demand,
      (P.transCost (supplyNode i) (demandNode j) t + τt i - ψt j) *
        zt (supplyNode i) (demandNode j) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ht4 i j
  have hs5_nn : 0 ≤ ∑ p : Port, ∑ j : Demand,
      (P.transCost (portNode p) (demandNode j) t + ηt p - ψt j) *
        zt (portNode p) (demandNode j) :=
    Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun j _ ↦ ht5 p j
  have hcs1 : ∀ i, (cumCapacity y i t - ht i) * νt i = 0 := fun i ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ ht1 x).mp
      (by linarith [hgap, hs2_nn, hs3_nn, hs4_nn, hs5_nn]) i (Finset.mem_univ i)
  have hcs2 : ∀ i, (P.prodCost i t + νt i - τt i) * ht i = 0 := fun i ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ ht2 x).mp
      (by linarith [hgap, hs1_nn, hs3_nn, hs4_nn, hs5_nn]) i (Finset.mem_univ i)
  have hcs3 : ∀ p, (P.importCost p t - ηt p) * vt p = 0 := fun p ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ ht3 x).mp
      (by linarith [hgap, hs1_nn, hs2_nn, hs4_nn, hs5_nn]) p (Finset.mem_univ p)
  have hcs4 : ∀ i j, (P.transCost (supplyNode i) (demandNode j) t + τt i - ψt j) *
      zt (supplyNode i) (demandNode j) = 0 := fun i j ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ ht4 i x).mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
        Finset.sum_nonneg fun y _ ↦ ht4 x y).mp
        (by linarith [hgap, hs1_nn, hs2_nn, hs3_nn, hs5_nn]) i (Finset.mem_univ i))
      j (Finset.mem_univ j)
  have hcs5 : ∀ p j, (P.transCost (portNode p) (demandNode j) t + ηt p - ψt j) *
      zt (portNode p) (demandNode j) = 0 := fun p j ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ ht5 p x).mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
        Finset.sum_nonneg fun y _ ↦ ht5 x y).mp
        (by linarith [hgap, hs1_nn, hs2_nn, hs3_nn, hs4_nn]) p (Finset.mem_univ p))
      j (Finset.mem_univ j)
  let M₀ : ℝ :=
    (∑ t' : Fin T, ∑ i : Supply, |P.prodCost i t'|) +
    (∑ t' : Fin T, ∑ p : Port, |P.importCost p t'|) +
    (∑ t' : Fin T, ∑ j : Demand,
      ((∑ i : Supply, |P.transCost (supplyNode i) (demandNode j) t'|) +
        (∑ p : Port, |P.transCost (portNode p) (demandNode j) t'|)))
  have hP_bdd : ∀ i, |P.prodCost i t| ≤ M₀ := fun i ↦ by
    have h1 : |P.prodCost i t| ≤ ∑ i' : Supply, |P.prodCost i' t| :=
      Finset.single_le_sum (fun x _ ↦ abs_nonneg (P.prodCost x t)) (Finset.mem_univ i)
    have h2 : ∑ i' : Supply, |P.prodCost i' t| ≤ ∑ t' : Fin T, ∑ i' : Supply, |P.prodCost i' t'| :=
      Finset.single_le_sum (f := fun t' : Fin T ↦ ∑ i' : Supply, |P.prodCost i' t'|)
        (fun x _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ t)
    have ha : 0 ≤ ∑ t' : Fin T, ∑ p : Port, |P.importCost p t'| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hb : 0 ≤ ∑ t' : Fin T, ∑ j : Demand,
        ((∑ i' : Supply, |P.transCost (supplyNode i') (demandNode j) t'|) +
          (∑ p' : Port, |P.transCost (portNode p') (demandNode j) t'|)) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ add_nonneg
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    dsimp [M₀]; linarith
  have hI_bdd : ∀ p, |P.importCost p t| ≤ M₀ := fun p ↦ by
    have h1 : |P.importCost p t| ≤ ∑ p' : Port, |P.importCost p' t| :=
      Finset.single_le_sum (fun x _ ↦ abs_nonneg (P.importCost x t)) (Finset.mem_univ p)
    have h2 : ∑ p' : Port, |P.importCost p' t| ≤ ∑ t' : Fin T, ∑ p' : Port, |P.importCost p' t'| :=
      Finset.single_le_sum (f := fun t' : Fin T ↦ ∑ p' : Port, |P.importCost p' t'|)
        (fun x _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ t)
    have ha : 0 ≤ ∑ t' : Fin T, ∑ i : Supply, |P.prodCost i t'| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hb : 0 ≤ ∑ t' : Fin T, ∑ j : Demand,
        ((∑ i' : Supply, |P.transCost (supplyNode i') (demandNode j) t'|) +
          (∑ p' : Port, |P.transCost (portNode p') (demandNode j) t'|)) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ add_nonneg
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    dsimp [M₀]; linarith
  have hT_bdd : ∀ j,
      (∀ i, |P.transCost (supplyNode i) (demandNode j) t| ≤ M₀) ∧
      (∀ p, |P.transCost (portNode p) (demandNode j) t| ≤ M₀) := fun j ↦ by
    have hS : ∀ i, |P.transCost (supplyNode i) (demandNode j) t| ≤
        (∑ i' : Supply, |P.transCost (supplyNode i') (demandNode j) t|) +
          (∑ p' : Port, |P.transCost (portNode p') (demandNode j) t|) := fun i ↦ by
      have hle := Finset.single_le_sum
        (fun x _ ↦ abs_nonneg (P.transCost (supplyNode x) (demandNode j) t)) (Finset.mem_univ i)
      exact hle.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
    have hP_t : ∀ p, |P.transCost (portNode p) (demandNode j) t| ≤
        (∑ i' : Supply, |P.transCost (supplyNode i') (demandNode j) t|) +
          (∑ p' : Port, |P.transCost (portNode p') (demandNode j) t|) := fun p ↦ by
      have hle := Finset.single_le_sum
        (fun x _ ↦ abs_nonneg (P.transCost (portNode x) (demandNode j) t)) (Finset.mem_univ p)
      exact hle.trans (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
    have hJ : (∑ i' : Supply, |P.transCost (supplyNode i') (demandNode j) t|) +
          (∑ p' : Port, |P.transCost (portNode p') (demandNode j) t|) ≤
        ∑ t' : Fin T, ∑ j' : Demand,
          ((∑ i' : Supply, |P.transCost (supplyNode i') (demandNode j') t'|) +
            (∑ p' : Port, |P.transCost (portNode p') (demandNode j') t'|)) := by
      have h1 : (∑ i' : Supply, |P.transCost (supplyNode i') (demandNode j) t|) +
            (∑ p' : Port, |P.transCost (portNode p') (demandNode j) t|) ≤
          ∑ j' : Demand, ((∑ i' : Supply, |P.transCost (supplyNode i') (demandNode j') t|) +
            (∑ p' : Port, |P.transCost (portNode p') (demandNode j') t|)) :=
        Finset.single_le_sum (f := fun j' : Demand ↦
          (∑ i' : Supply, |P.transCost (supplyNode i') (demandNode j') t|) +
          (∑ p' : Port, |P.transCost (portNode p') (demandNode j') t|))
          (fun _ _ ↦ add_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
            (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)) (Finset.mem_univ j)
      have h2 := Finset.single_le_sum (f := fun t' : Fin T ↦ ∑ j' : Demand,
          ((∑ i' : Supply, |P.transCost (supplyNode i') (demandNode j') t'|) +
            (∑ p' : Port, |P.transCost (portNode p') (demandNode j') t'|)))
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ add_nonneg
          (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
        (Finset.mem_univ t)
      exact h1.trans h2
    have ha : 0 ≤ ∑ t' : Fin T, ∑ i : Supply, |P.prodCost i t'| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hb : 0 ≤ ∑ t' : Fin T, ∑ p : Port, |P.importCost p t'| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    exact ⟨fun i ↦ by linarith [hS i, hJ], fun p ↦ by linarith [hP_t p, hJ]⟩
  have hM₀_nn : 0 ≤ M₀ := by
    have p₀ : Port := Classical.arbitrary Port
    exact (abs_nonneg _).trans (hI_bdd p₀)
  have hψ_hi : ∀ j, ψt j ≤ 2 * M₀ := fun j ↦ by
    have p₀ : Port := Classical.arbitrary Port
    have h1 := hd.2.1 p₀
    have h2 := hd.2.2.2.1 p₀ j
    have h3 := (abs_le.mp (hI_bdd p₀)).2
    have h4 := (abs_le.mp ((hT_bdd j).2 p₀)).2
    linarith
  let ηt' : Port → ℝ := fun p ↦ max (ηt p) (-M₀)
  let ψt' : Demand → ℝ := fun j ↦ max (ψt j) (-2 * M₀)
  let τt' : Supply → ℝ := fun i ↦ min (max (τt i) (-M₀)) (3 * M₀)
  let νt' : Supply → ℝ := fun i ↦ min (νt i) (4 * M₀)
  have h_act_τ : ∀ i, 0 < ht i → τt' i = τt i ∧ νt' i = νt i := by
    intro i hht
    have hsum_pos : 0 < ∑ j : Demand, zt (supplyNode i) (demandNode j) := by
      rw [← hf2 i]; exact hht
    obtain ⟨j₀, _, hj₀⟩ :=
      (Finset.sum_pos_iff_of_nonneg (fun j _ ↦ hf6 (supplyNode i) (demandNode j))).mp
        hsum_pos
    have hcP_eq : P.prodCost i t + νt i - τt i = 0 :=
      (mul_eq_zero.mp (hcs2 i)).resolve_right hht.ne'
    have hcT_eq : P.transCost (supplyNode i) (demandNode j₀) t + τt i - ψt j₀ = 0 :=
      (mul_eq_zero.mp (hcs4 i j₀)).resolve_right hj₀.ne'
    have hτ_lo : -M₀ ≤ τt i := by
      have h1 := (abs_le.mp (hP_bdd i)).1
      have h2 := hd.2.2.2.2 i
      linarith
    have hτ_hi : τt i ≤ 3 * M₀ := by
      have h1 := (abs_le.mp ((hT_bdd j₀).1 i)).1
      have h2 := hψ_hi j₀
      linarith
    have hν_hi : νt i ≤ 4 * M₀ := by
      have h1 := (abs_le.mp (hP_bdd i)).1
      linarith
    refine ⟨?_, min_eq_left hν_hi⟩
    dsimp [τt']; rw [max_eq_left hτ_lo, min_eq_left hτ_hi]
  have h_act_zS : ∀ i j, 0 < zt (supplyNode i) (demandNode j) →
      τt' i = τt i ∧ νt' i = νt i ∧ ψt' j = ψt j := by
    intro i j hz
    have hht : 0 < ht i := by
      rw [hf2 i]
      exact Finset.single_le_sum (fun j' _ ↦ hf6 (supplyNode i) (demandNode j'))
        (Finset.mem_univ j) |>.trans_lt' hz
    obtain ⟨hτ_eq, hν_eq⟩ := h_act_τ i hht
    have hcT_eq : P.transCost (supplyNode i) (demandNode j) t + τt i - ψt j = 0 :=
      (mul_eq_zero.mp (hcs4 i j)).resolve_right hz.ne'
    have hψ_lo : -2 * M₀ ≤ ψt j := by
      have h1 := (abs_le.mp ((hT_bdd j).1 i)).1
      have h2 : -M₀ ≤ τt i := by
        rw [← hτ_eq]; exact le_min (le_max_right _ _) (by linarith)
      linarith
    exact ⟨hτ_eq, hν_eq, max_eq_left hψ_lo⟩
  have h_act_zP : ∀ p j, 0 < zt (portNode p) (demandNode j) →
      ηt' p = ηt p ∧ ψt' j = ψt j := by
    intro p j hz
    have hvt : 0 < vt p := by
      rw [hf3 p]
      exact Finset.single_le_sum (fun j' _ ↦ hf6 (portNode p) (demandNode j'))
        (Finset.mem_univ j) |>.trans_lt' hz
    have hcI_eq : P.importCost p t - ηt p = 0 :=
      (mul_eq_zero.mp (hcs3 p)).resolve_right hvt.ne'
    have hη_lo : -M₀ ≤ ηt p := by
      have h1 := (abs_le.mp (hI_bdd p)).1; linarith
    have hcT_eq : P.transCost (portNode p) (demandNode j) t + ηt p - ψt j = 0 :=
      (mul_eq_zero.mp (hcs5 p j)).resolve_right hz.ne'
    have hψ_lo : -2 * M₀ ≤ ψt j := by
      have h1 := (abs_le.mp ((hT_bdd j).2 p)).1; linarith
    exact ⟨max_eq_left hη_lo, max_eq_left hψ_lo⟩
  have hd' : IsPeriodDualSubproblemFeasible P t νt' τt' ηt' ψt' := by
    refine ⟨fun i ↦ ?_, fun p ↦ ?_, fun i j ↦ ?_, fun p j ↦ ?_, fun i ↦ ?_⟩
    · dsimp [νt', τt']
      by_cases hν : νt i ≤ 4 * M₀
      · rw [min_eq_left hν]
        by_cases hτ : τt i ≤ 3 * M₀
        · rw [min_eq_left (max_le hτ (by linarith))]
          by_cases hτl : -M₀ ≤ τt i
          · rw [max_eq_left hτl]; exact hd.1 i
          · push Not at hτl; rw [max_eq_right hτl.le]
            linarith [hd.2.2.2.2 i, (abs_le.mp (hP_bdd i)).1]
        · push Not at hτ
          rw [min_eq_right (le_trans (by linarith) (le_max_left _ _))]
          linarith [hd.1 i]
      · push Not at hν
        rw [min_eq_right hν.le]
        have hτ_le : min (max (τt i) (-M₀)) (3 * M₀) ≤ 3 * M₀ := min_le_right _ _
        linarith [(abs_le.mp (hP_bdd i)).1]
    · dsimp [ηt']
      exact max_le (hd.2.1 p) ((abs_le.mp (hI_bdd p)).1)
    · dsimp [τt', ψt']
      by_cases hψ : -2 * M₀ ≤ ψt j
      · rw [max_eq_left hψ]
        by_cases hτ_hi : τt i ≤ 3 * M₀
        · by_cases hτ_lo : -M₀ ≤ τt i
          · rw [max_eq_left hτ_lo, min_eq_left hτ_hi]; exact hd.2.2.1 i j
          · push Not at hτ_lo
            rw [max_eq_right hτ_lo.le, min_eq_left (by linarith)]
            linarith [hd.2.2.1 i j]
        · push Not at hτ_hi
          rw [min_eq_right (le_trans (by linarith) (le_max_left _ _))]
          linarith [hψ_hi j, (abs_le.mp ((hT_bdd j).1 i)).1]
      · push Not at hψ
        rw [max_eq_right hψ.le]
        have hτ_ge : -M₀ ≤ min (max (τt i) (-M₀)) (3 * M₀) :=
          le_min (le_max_right _ _) (by linarith)
        linarith [(abs_le.mp ((hT_bdd j).1 i)).1]
    · dsimp [ηt', ψt']
      by_cases hψ : -2 * M₀ ≤ ψt j
      · rw [max_eq_left hψ]
        have hη_ge : ηt p ≤ max (ηt p) (-M₀) := le_max_left _ _
        linarith [hd.2.2.2.1 p j]
      · push Not at hψ
        rw [max_eq_right hψ.le]
        have hη_ge : -M₀ ≤ max (ηt p) (-M₀) := le_max_right _ _
        linarith [(abs_le.mp ((hT_bdd j).2 p)).2, (abs_le.mp ((hT_bdd j).2 p)).1]
    · exact le_min (hd.2.2.2.2 i) (by linarith)
  let M : ℝ := validKKTBigM P
  have hM_cap : ∀ i, cumCapacity y i t - ht i ≤ M := fun i ↦ by
    have h1 : cumCapacity y i t ≤ ∑ t' : Fin T, ∑ i' : Supply, max 0 (P.capLimit i' t') := by
      rw [cumCapacity_def]
      calc ∑ t' ∈ Finset.univ.filter (· ≤ t), y i t'
          ≤ ∑ t' ∈ Finset.univ.filter (· ≤ t), max 0 (P.capLimit i t') :=
            Finset.sum_le_sum fun t' _ ↦ hy_cap i t'
        _ ≤ ∑ t' : Fin T, max 0 (P.capLimit i t') :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ ↦ le_max_left _ _)
        _ ≤ ∑ t' : Fin T, ∑ i' : Supply, max 0 (P.capLimit i' t') :=
            Finset.sum_le_sum fun t' _ ↦ Finset.single_le_sum
              (fun i' _ ↦ le_max_left 0 (P.capLimit i' t')) (Finset.mem_univ i)
    have h2 : 0 ≤ ∑ j : Demand, ∑ t' : Fin T, P.demandHigh j t' :=
      Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun t' _ ↦
        (hP.demandLow_nonneg j t').trans (hP.demandLow_le_demandHigh j t')
    have h3 : 0 ≤ ht i := hf5 i
    dsimp [M, validKKTBigM]
    linarith [le_max_left (∑ t' : Fin T, ∑ i' : Supply, max 0 (P.capLimit i' t') +
      ∑ j : Demand, ∑ t' : Fin T, P.demandHigh j t') (8 * M₀ + 1)]
  have hdem_sum : ∑ j : Demand, ξt j ≤ ∑ j : Demand, ∑ t' : Fin T, P.demandHigh j t' :=
    Finset.sum_le_sum fun j _ ↦ (hξ_hi j).trans (Finset.single_le_sum
      (fun t' _ ↦ (hP.demandLow_nonneg j t').trans (hP.demandLow_le_demandHigh j t'))
      (Finset.mem_univ t))
  have hM_dem_bd : ∀ a : ℝ, a ≤ ∑ j : Demand, ξt j → a ≤ M := fun a ha ↦ by
    have h1 : 0 ≤ ∑ t' : Fin T, ∑ i : Supply, max 0 (P.capLimit i t') :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_left _ _
    dsimp [M, validKKTBigM]
    linarith [le_max_left (∑ t' : Fin T, ∑ i' : Supply, max 0 (P.capLimit i' t') +
      ∑ j : Demand, ∑ t' : Fin T, P.demandHigh j t') (8 * M₀ + 1)]
  have h_ht_le : ∀ i, ht i ≤ M := fun i ↦ hM_dem_bd _ (by
    rw [hf2 i]
    calc ∑ j : Demand, zt (supplyNode i) (demandNode j)
        ≤ ∑ j : Demand, ((∑ i' : Supply, zt (supplyNode i') (demandNode j)) +
            ∑ p : Port, zt (portNode p) (demandNode j)) :=
          Finset.sum_le_sum fun j _ ↦ (Finset.single_le_sum (fun i' _ ↦ hf6 _ _)
            (Finset.mem_univ i)).trans (le_add_of_nonneg_right
              (Finset.sum_nonneg fun _ _ ↦ hf6 _ _))
      _ = ∑ j : Demand, ξt j := Finset.sum_congr rfl fun j _ ↦ hf4 j)
  have h_vt_le : ∀ p, vt p ≤ M := fun p ↦ hM_dem_bd _ (by
    rw [hf3 p]
    calc ∑ j : Demand, zt (portNode p) (demandNode j)
        ≤ ∑ j : Demand, ((∑ i : Supply, zt (supplyNode i) (demandNode j)) +
            ∑ p' : Port, zt (portNode p') (demandNode j)) :=
          Finset.sum_le_sum fun j _ ↦ (Finset.single_le_sum (fun p' _ ↦ hf6 _ _)
            (Finset.mem_univ p)).trans (le_add_of_nonneg_left
              (Finset.sum_nonneg fun _ _ ↦ hf6 _ _))
      _ = ∑ j : Demand, ξt j := Finset.sum_congr rfl fun j _ ↦ hf4 j)
  have h_ztS_le : ∀ i j, zt (supplyNode i) (demandNode j) ≤ M := fun i j ↦
    (Finset.single_le_sum (fun j' _ ↦ hf6 (supplyNode i) (demandNode j'))
      (Finset.mem_univ j)).trans ((hf2 i).symm.le.trans (h_ht_le i))
  have h_ztP_le : ∀ p j, zt (portNode p) (demandNode j) ≤ M := fun p j ↦
    (Finset.single_le_sum (fun j' _ ↦ hf6 (portNode p) (demandNode j'))
      (Finset.mem_univ j)).trans ((hf3 p).symm.le.trans (h_vt_le p))
  have h_M_cost : 8 * M₀ ≤ M := by
    have h1 := le_max_right (∑ t' : Fin T, ∑ i : Supply, max 0 (P.capLimit i t') +
      ∑ j : Demand, ∑ t' : Fin T, P.demandHigh j t') (8 * M₀ + 1)
    dsimp [M, validKKTBigM]; linarith
  have h_ν_le : ∀ i, νt' i ≤ M := fun i ↦ (min_le_right _ _).trans (by linarith)
  have h_τ_bds : ∀ i, -M₀ ≤ τt' i ∧ τt' i ≤ 3 * M₀ := fun i ↦
    ⟨le_min (le_max_right _ _) (by linarith), min_le_right _ _⟩
  have h_η_bds : ∀ p, -M₀ ≤ ηt' p ∧ ηt' p ≤ M₀ := fun p ↦
    ⟨le_max_right _ _, max_le ((hd.2.1 p).trans (abs_le.mp (hI_bdd p)).2) (by linarith)⟩
  have h_ψ_bds : ∀ j, -2 * M₀ ≤ ψt' j ∧ ψt' j ≤ 2 * M₀ := fun j ↦
    ⟨le_max_right _ _, max_le (hψ_hi j) (by linarith)⟩
  let κ₁ : Supply → ℝ := fun i ↦ if νt' i = 0 then 1 else 0
  let κ₂ : Supply → ℝ := fun i ↦ if ht i = 0 then 1 else 0
  let κ₃ : Port → ℝ := fun p ↦ if vt p = 0 then 1 else 0
  let κ₄ : Supply → Demand → ℝ := fun i j ↦ if zt (supplyNode i) (demandNode j) = 0 then 1 else 0
  let κ₅ : Port → Demand → ℝ := fun p j ↦ if zt (portNode p) (demandNode j) = 0 then 1 else 0
  refine ⟨ht, zt, vt, νt', τt', ηt', ψt', κ₁, κ₂, κ₃, κ₄, κ₅,
    ⟨hf, hd', fun i ↦ ?_, fun i ↦ ?_, fun p ↦ ?_, fun i j ↦ ?_, fun p j ↦ ?_⟩, heq_p⟩
  · dsimp [κ₁]; split_ifs with h0
    · simp only [mul_one, sub_self, mul_zero, Optimization.isBinary_one, and_true]
      exact ⟨hM_cap i, h0.le⟩
    · simp only [mul_zero, sub_zero, mul_one, Optimization.isBinary_zero, and_true]
      have hpos : 0 < νt' i := lt_of_le_of_ne (hd'.2.2.2.2 i) (Ne.symm h0)
      have hν_pos : 0 < νt i := by
        dsimp [νt'] at hpos; exact lt_of_lt_of_le hpos (min_le_left _ _)
      have heq0 := (mul_eq_zero.mp (hcs1 i)).resolve_right hν_pos.ne'
      exact ⟨heq0.le, h_ν_le i⟩
  · dsimp [κ₂]; split_ifs with h0
    · simp only [mul_one, sub_self, mul_zero, Optimization.isBinary_one, and_true]
      have hs1 := (abs_le.mp (hP_bdd i)).2
      have hs2 := h_ν_le i
      have hs3 := (h_τ_bds i).1
      have hν4 : νt' i ≤ 4 * M₀ := min_le_right _ _
      exact ⟨by linarith, h0.le⟩
    · simp only [mul_zero, sub_zero, mul_one, Optimization.isBinary_zero, and_true]
      have hpos : 0 < ht i := lt_of_le_of_ne (hf5 i) (Ne.symm h0)
      obtain ⟨hτ_eq, hν_eq⟩ := h_act_τ i hpos
      have heq0 := (mul_eq_zero.mp (hcs2 i)).resolve_right hpos.ne'
      rw [hτ_eq, hν_eq]
      exact ⟨heq0.le, h_ht_le i⟩
  · dsimp [κ₃]; split_ifs with h0
    · simp only [mul_one, sub_self, mul_zero, Optimization.isBinary_one, and_true]
      have hs1 := (abs_le.mp (hI_bdd p)).2
      have hs2 := (h_η_bds p).1
      exact ⟨by linarith, h0.le⟩
    · simp only [mul_zero, sub_zero, mul_one, Optimization.isBinary_zero, and_true]
      have hpos : 0 < vt p := lt_of_le_of_ne (hf7 p) (Ne.symm h0)
      have heq0 := (mul_eq_zero.mp (hcs3 p)).resolve_right hpos.ne'
      have hη_lo : -M₀ ≤ ηt p := by
        have h1 := (abs_le.mp (hI_bdd p)).1; linarith
      have hη_eq : ηt' p = ηt p := max_eq_left hη_lo
      rw [hη_eq]
      exact ⟨heq0.le, h_vt_le p⟩
  · dsimp [κ₄]; split_ifs with h0
    · simp only [mul_one, sub_self, mul_zero, Optimization.isBinary_one, and_true]
      have hs1 := (abs_le.mp ((hT_bdd j).1 i)).2
      have hs2 := (h_τ_bds i).2
      have hs3 := (h_ψ_bds j).1
      exact ⟨by linarith, h0.le⟩
    · simp only [mul_zero, sub_zero, mul_one, Optimization.isBinary_zero, and_true]
      have hpos : 0 < zt (supplyNode i) (demandNode j) :=
        lt_of_le_of_ne (hf6 _ _) (Ne.symm h0)
      obtain ⟨hτ_eq, _, hψ_eq⟩ := h_act_zS i j hpos
      have heq0 := (mul_eq_zero.mp (hcs4 i j)).resolve_right hpos.ne'
      rw [hτ_eq, hψ_eq]
      exact ⟨heq0.le, h_ztS_le i j⟩
  · dsimp [κ₅]; split_ifs with h0
    · simp only [mul_one, sub_self, mul_zero, Optimization.isBinary_one, and_true]
      have hs1 := (abs_le.mp ((hT_bdd j).2 p)).2
      have hs2 := (h_η_bds p).2
      have hs3 := (h_ψ_bds j).1
      exact ⟨by linarith, h0.le⟩
    · simp only [mul_zero, sub_zero, mul_one, Optimization.isBinary_zero, and_true]
      have hpos : 0 < zt (portNode p) (demandNode j) :=
        lt_of_le_of_ne (hf6 _ _) (Ne.symm h0)
      obtain ⟨hη_eq, hψ_eq⟩ := h_act_zP p j hpos
      have heq0 := (mul_eq_zero.mp (hcs5 p j)).resolve_right hpos.ne'
      rw [hη_eq, hψ_eq]
      exact ⟨heq0.le, h_ztP_le p j⟩

/-- Operational objective value `subproblemObj P ξ h z v` evaluated on KKT-feasible primal flow
variables. -/
def kktSubproblemVal {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T) (ξ : Demand → Fin T → ℝ)
    (h : Supply → Fin T → ℝ)
    (z : NetworkNode Supply Port Demand → NetworkNode Supply Port Demand → Fin T → ℝ)
    (v : Port → Fin T → ℝ) : ℝ :=
  subproblemObj P ξ h z v

lemma kktSubproblemVal_def {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T) (ξ : Demand → Fin T → ℝ)
    (h : Supply → Fin T → ℝ)
    (z : NetworkNode Supply Port Demand → NetworkNode Supply Port Demand → Fin T → ℝ)
    (v : Port → Fin T → ℝ) :
    kktSubproblemVal P ξ h z v = subproblemObj P ξ h z v := by rfl

/-- Single-period binary-linearized KKT equivalence: `periodRecourseValue P y ξt t` equals the
supremum of `periodSubproblemObj` over all tuples satisfying `IsPeriodKKTLinearFeasible` with
Big-M bound `validKKTBigM P`. -/
theorem periodRecourseValue_eq_sSup_kktLinear {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] [Nonempty Port] {T : ℕ}
    {P : HydrogenExpansionProgram Supply Port Demand T} (hP : IsWellPosedProgram P)
    {y : Supply → Fin T → ℝ} (hy : ∀ i t', 0 ≤ y i t')
    (hy_cap : ∀ i t', y i t' ≤ max 0 (P.capLimit i t'))
    (t : Fin T) {ξt : Demand → ℝ} (hξ : ∀ j, 0 ≤ ξt j) (hξ_hi : ∀ j, ξt j ≤ P.demandHigh j t) :
    periodRecourseValue P y ξt t =
      sSup {val : ℝ | ∃ ht zt vt νt τt ηt ψt κ₁ κ₂ κ₃ κ₄ κ₅,
        IsPeriodKKTLinearFeasible P y t ξt (validKKTBigM P)
          ht zt vt νt τt ηt ψt κ₁ κ₂ κ₃ κ₄ κ₅ ∧
        val = periodSubproblemObj P t ξt ht zt vt} := by
  obtain ⟨ht, zt, vt, νt, τt, ηt, ψt, κ₁, κ₂, κ₃, κ₄, κ₅, hlin, heq⟩ :=
    exists_isPeriodKKTLinearFeasible_eq_periodRecourseValue hP hy hy_cap t hξ hξ_hi
  have hG : IsGreatest {val : ℝ | ∃ ht zt vt νt τt ηt ψt κ₁ κ₂ κ₃ κ₄ κ₅,
      IsPeriodKKTLinearFeasible P y t ξt (validKKTBigM P)
        ht zt vt νt τt ηt ψt κ₁ κ₂ κ₃ κ₄ κ₅ ∧
      val = periodSubproblemObj P t ξt ht zt vt} (periodRecourseValue P y ξt t) := by
    refine ⟨⟨ht, zt, vt, νt, τt, ηt, ψt, κ₁, κ₂, κ₃, κ₄, κ₅, hlin, heq.symm⟩, ?_⟩
    rintro _ ⟨ht', zt', vt', νt', τt', ηt', ψt', κ₁', κ₂', κ₃', κ₄', κ₅', hlin', rfl⟩
    exact (periodSubproblemObj_eq_periodRecourseValue_of_isPeriodKKTExactFeasible
      (isPeriodKKTExactFeasible_of_isPeriodKKTLinearFeasible hlin')).le
  exact hG.csSup_eq.symm

/-- Full-horizon binary-linearized KKT equivalence: for any `ξ ∈ demandSupport P` and bounded
nonnegative capacity additions `y`, `recourseValue P y ξ` equals the supremum of `kktSubproblemVal`
over all tuples satisfying `IsKKTLinearFeasible P y ξ (validKKTBigM P)`. -/
theorem recourseValue_eq_sSup_kktLinear {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] [Nonempty Port] {T : ℕ}
    {P : HydrogenExpansionProgram Supply Port Demand T} (hP : IsWellPosedProgram P)
    {y : Supply → Fin T → ℝ} (hy : ∀ i t, 0 ≤ y i t)
    (hy_cap : ∀ i t, y i t ≤ max 0 (P.capLimit i t))
    {ξ : Demand → Fin T → ℝ} (hξ : ξ ∈ demandSupport P) :
    recourseValue P y ξ =
      sSup {val : ℝ | ∃ h z v ν τ η ψ κ₁ κ₂ κ₃ κ₄ κ₅,
        IsKKTLinearFeasible P y ξ (validKKTBigM P)
          h z v ν τ η ψ κ₁ κ₂ κ₃ κ₄ κ₅ ∧
        val = kktSubproblemVal P ξ h z v} := by
  have hξ_nn : ∀ j t, 0 ≤ ξ j t :=
    fun j t ↦ (hP.demandLow_nonneg j t).trans (mem_demandSupport_iff.mp hξ j t).1
  have hξ_hi : ∀ j t, ξ j t ≤ P.demandHigh j t :=
    fun j t ↦ (mem_demandSupport_iff.mp hξ j t).2
  choose ht zt vt νt τt ηt ψt κ₁ κ₂ κ₃ κ₄ κ₅ h_spec using fun t : Fin T ↦
    exists_isPeriodKKTLinearFeasible_eq_periodRecourseValue hP hy hy_cap t
      (fun j ↦ hξ_nn j t) (fun j ↦ hξ_hi j t)
  have hlin_full : IsKKTLinearFeasible P y ξ (validKKTBigM P)
      (fun i t ↦ ht t i) (fun a b t ↦ zt t a b) (fun p t ↦ vt t p)
      (fun i t ↦ νt t i) (fun i t ↦ τt t i) (fun p t ↦ ηt t p) (fun j t ↦ ψt t j)
      (fun i t ↦ κ₁ t i) (fun i t ↦ κ₂ t i) (fun p t ↦ κ₃ t p)
      (fun i j t ↦ κ₄ t i j) (fun p j t ↦ κ₅ t p j) := fun t ↦ (h_spec t).1
  have heq_full : kktSubproblemVal P ξ (fun i t ↦ ht t i) (fun a b t ↦ zt t a b)
      (fun p t ↦ vt t p) = recourseValue P y ξ := by
    rw [kktSubproblemVal_def, subproblemObj_eq_sum_periodSubproblemObj,
      recourseValue_eq_sum_periodRecourseValue P hy hξ_nn]
    exact Finset.sum_congr rfl fun t _ ↦ (h_spec t).2
  have hG : IsGreatest {val : ℝ | ∃ h z v ν τ η ψ κ₁ κ₂ κ₃ κ₄ κ₅,
      IsKKTLinearFeasible P y ξ (validKKTBigM P) h z v ν τ η ψ κ₁ κ₂ κ₃ κ₄ κ₅ ∧
      val = kktSubproblemVal P ξ h z v} (recourseValue P y ξ) := by
    refine ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, hlin_full, heq_full.symm⟩, ?_⟩
    rintro _ ⟨h', z', v', ν', τ', η', ψ', κ₁', κ₂', κ₃', κ₄', κ₅', hlin', rfl⟩
    rw [kktSubproblemVal_def, subproblemObj_eq_sum_periodSubproblemObj,
      recourseValue_eq_sum_periodRecourseValue P hy hξ_nn]
    exact Finset.sum_le_sum fun t _ ↦
      (periodSubproblemObj_eq_periodRecourseValue_of_isPeriodKKTExactFeasible
        (isPeriodKKTExactFeasible_of_isPeriodKKTLinearFeasible (hlin' t))).le
  exact hG.csSup_eq.symm

end Papers.arxiv_2501_03744
