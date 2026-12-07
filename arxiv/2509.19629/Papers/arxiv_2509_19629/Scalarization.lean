module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nahid Sultana, M. M. Rizvi, G. M. Wali Ullah,
and Micah Nehring, "A Multiobjective Optimization Framework for Irrigation Water Allocation",
arXiv:2509.19629, https://arxiv.org/abs/2509.19629v3. Original paper copyright (c) 2026 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (Section 5 of CC BY 4.0, see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical models, statements, and proofs translated and formalized in Lean 4; no
endorsement by the original authors or copyright holders is implied.
See README.md. -/

public import Papers.arxiv_2509_19629.Model

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Weighted-Constraint Scalarization (`P_w^k`) and Algorithm 1 for Irrigation Allocation

Formalizes the weighted-constraint scalarization framework (Section 7) and
Algorithm 1 (Appendix `\label{appen}`: Subsections 10.1 `\label{solprocedure}` and 10.2
`\label{mopalg}`) from `MOPWA.tex` (`arXiv:2509.19629`), directly
applying `PaperLib.Optimization.Multiobjective.ShiftedWeightedConstraint` (`posSimplexSet`,
`weightedConstraintSector`, `IsShiftedWeightedConstraintOpt`):

- **Weight space (`W`)**: `Papers.arxiv_2509_19629.weightSimplex := Multiobjective.posSimplexSet
  (Fin 2)`.
- **Printed literal scalar subproblems (`\label{nchep1}`, lines 538–554)**:
  `IsPrintedSubproblem1Opt` and `IsPrintedSubproblem2Opt`, which apply `(P_w^k)` directly to
  `f₁` (`netBenefit`) rather than shifted `-f₁` (`utopiaBenefit - f₁`). Proves structural
  infeasibility of printed `(P_w^2)` whenever `w₁ * f₁(p) > w₂ * f₂(p.2)` for all feasible `p`
  (e.g., positive net benefit exceeding EFD at equal weights) and shows that unshifted `-f₁` also
  renders `(P_w^1)`'s sector empty whenever `f₁ > 0` and `f₂ ≥ 0`.
- **Repaired Burachik–Kaya–Rizvi utopia-shifted scalarization (`P_w^k`)**:
  with utopia vector `utopiaVec u₁ u₂ := ![-u₁, u₂]` (typically `u₁` strictly above Model 1's
  maximum `netBenefit` and `u₂ < 0`, e.g., `u₂ = -1` since `f₂ ≥ 0`), specializes
  `weightedConstraintSector S w (utopiaVec u₁ u₂) b.biObjective k` and
  `IsShiftedWeightedConstraintOpt S w (utopiaVec u₁ u₂) b.biObjective k`, proving:
  * Compactness and Weierstrass attainment on any compact `S` (including `feasibleSet` and
    `boxFeasibleSet`);
  * Soundness of Algorithm 1 Step 4(b): comparing the pair of subproblem solutions `(x₁, x₂)`
    and discarding strongly dominated points produces globally weakly Pareto-efficient Model 3
    solutions (`isModel3WeaklyEfficientOn_of_pairFilter`);
  * Complete Pareto-frontier coverage across all `w ∈ W`: every Pareto-efficient point of Model 3
    on `S` (across the entire EFD spectrum) is strictly recovered by `(P_w^k)` for explicit positive
    simplex weights `w ∈ weightSimplex`.
- **Algorithm 1 grid sweep**: formalizes `algOnePairSelect` (Step 4(b)),
  `algOneGridCandidates` (Step 4 over a finite weight grid `wGrid : Fin N → Fin 2 → ℝ`), and
  `algOneParetoFilter` (global non-dominated filtering), proving that every point returned by
  Step 4(b) is weakly Pareto efficient and every globally filtered survivor is non-dominated within
  the grid output.

## Main declarations

* `Papers.arxiv_2509_19629.weightSimplex`, `Papers.arxiv_2509_19629.mem_weightSimplex_iff`.
* `Papers.arxiv_2509_19629.IrrigationBasin.IsPrintedSubproblem1Opt`,
  `Papers.arxiv_2509_19629.IrrigationBasin.IsPrintedSubproblem2Opt`,
  `Papers.arxiv_2509_19629.IrrigationBasin.printedSubproblem2_sector_empty_of_lt`,
  `Papers.arxiv_2509_19629.IrrigationBasin.unshifted_neg_sector1_empty_of_pos`.
* `Papers.arxiv_2509_19629.utopiaVec`,
  `Papers.arxiv_2509_19629.IrrigationBasin.repairedSector`,
  `Papers.arxiv_2509_19629.IrrigationBasin.IsRepairedSubproblemOpt`,
  `Papers.arxiv_2509_19629.IrrigationBasin.exists_isRepairedSubproblemOpt_of_isCompact`,
  `Papers.arxiv_2509_19629.IrrigationBasin.isModel3WeaklyEfficientOn_of_pairFilter`,
  `IrrigationBasin.exists_weightSimplex_repairedSubproblemOpt_of_isEfficient`,
  `IrrigationBasin.exists_weightSimplex_repairedSubproblemOpt_of_isWeaklyEfficient`.
* `Papers.arxiv_2509_19629.AlgOnePair`,
  `Papers.arxiv_2509_19629.IrrigationBasin.IsAlgOnePairSpec`,
  `Papers.arxiv_2509_19629.algOnePairCandidates`,
  `Papers.arxiv_2509_19629.algOneGridCandidates`,
  `Papers.arxiv_2509_19629.algOneParetoFilter`,
  `IrrigationBasin.isModel3WeaklyEfficientOn_of_mem_algOneGridCandidates`,
  `Papers.arxiv_2509_19629.IrrigationBasin.not_lt_of_mem_algOneParetoFilter`.

## Source correspondence

* `MOPWA.tex` (`arXiv:2509.19629`), Section 7 (`\label{MOP}`: `W`,
  Equations `\eqref{nchep1}`–`\eqref{nchep2}`, Case Study 7.1 `\label{ex2}`, lines 532–566) and
  Appendix (`\label{appen}`: Subsections 10.1 `\label{solprocedure}` and 10.2 `\label{mopalg}`,
  Algorithm 1, lines 757–800).

## Formalization Notes

Documents structurally why the literal `f₁` printed in `\eqref{nchep1}`–`\eqref{nchep2}` (and
`\min f₁` in Algorithm 1 Step 2, line 782) fails to correspond to Model 3 (`\min (-f₁, f₂)`), why
unshifted `-f₁` leaves sector 1 empty when `f₁ > 0`, and why `discarding any non-dominated points`
(line 566) must be read as `discarding any dominated points` (line 793).
-/

@[expose] public section

namespace Papers.arxiv_2509_19629

open Multiobjective

/-- The positive normalized weight space `W = {w ∈ ℝ² | w 0 > 0 ∧ w 1 > 0 ∧ w 0 + w 1 = 1}`
from Section 7 (`\label{MOP}`, lines 534–536). -/
abbrev weightSimplex : Set (Fin 2 → ℝ) := posSimplexSet (Fin 2)

theorem mem_weightSimplex_iff {w : Fin 2 → ℝ} :
    w ∈ weightSimplex ↔ 0 < w 0 ∧ 0 < w 1 ∧ w 0 + w 1 = 1 :=
  mem_posSimplexSet_fin_two_iff

/-- Utopia reference vector `(-u₁, u₂)` for `biObjective = (-f₁, f₂)`:
`biObjective p 0 - utopiaVec u₁ u₂ 0 = u₁ - f₁(p)` and
`biObjective p 1 - utopiaVec u₁ u₂ 1 = f₂(p.2) - u₂`. -/
def utopiaVec (u₁ u₂ : ℝ) : Fin 2 → ℝ := ![-u₁, u₂]

theorem utopiaVec_def (u₁ u₂ : ℝ) : utopiaVec u₁ u₂ = ![-u₁, u₂] := rfl

@[simp, grind =]
theorem utopiaVec_zero (u₁ u₂ : ℝ) : utopiaVec u₁ u₂ 0 = -u₁ := rfl

@[simp, grind =]
theorem utopiaVec_one (u₁ u₂ : ℝ) : utopiaVec u₁ u₂ 1 = u₂ := rfl

namespace IrrigationBasin

section PrintedSubproblems

variable {C M : Type*} [Fintype C] [Fintype M] (b : IrrigationBasin C M)

/-- Literal printed constraint set of `(P_w^1)` (`\label{nchep1}`, lines 538–545):
`{p ∈ S | w 1 * f₂(p.2) ≤ w 0 * f₁(p)}`. -/
def printedSubproblem1Sector (S : Set ((C → ℝ) × (M → ℝ))) (w : Fin 2 → ℝ) :
    Set ((C → ℝ) × (M → ℝ)) :=
  {p ∈ S | w 1 * b.envFlowDeficit p.2 ≤ w 0 * b.netBenefit p}

/-- Literal printed subproblem `(P_w^1)`: minimizing `w 0 * f₁(p)` (positive
net benefit!) over `printedSubproblem1Sector S w`. -/
def IsPrintedSubproblem1Opt (S : Set ((C → ℝ) × (M → ℝ))) (w : Fin 2 → ℝ)
    (pStar : (C → ℝ) × (M → ℝ)) : Prop :=
  pStar ∈ b.printedSubproblem1Sector S w ∧
    IsMinOn (fun p ↦ w 0 * b.netBenefit p) (b.printedSubproblem1Sector S w) pStar

/-- Literal printed constraint set of `(P_w^2)` (`\label{nchep2}`, lines 547–554):
`{p ∈ S | w 0 * f₁(p) ≤ w 1 * f₂(p.2)}`. -/
def printedSubproblem2Sector (S : Set ((C → ℝ) × (M → ℝ))) (w : Fin 2 → ℝ) :
    Set ((C → ℝ) × (M → ℝ)) :=
  {p ∈ S | w 0 * b.netBenefit p ≤ w 1 * b.envFlowDeficit p.2}

/-- Literal printed subproblem `(P_w^2)`: minimizing `w 1 * f₂(p.2)` over
`printedSubproblem2Sector S w`. -/
def IsPrintedSubproblem2Opt (S : Set ((C → ℝ) × (M → ℝ))) (w : Fin 2 → ℝ)
    (pStar : (C → ℝ) × (M → ℝ)) : Prop :=
  pStar ∈ b.printedSubproblem2Sector S w ∧
    IsMinOn (fun p ↦ w 1 * b.envFlowDeficit p.2) (b.printedSubproblem2Sector S w) pStar

/-- **Infeasibility of printed `(P_w^2)`**: whenever `w 1 * f₂(p.2) < w 0 * f₁(p)` for all `p ∈ S`
(for example, whenever profit exceeds `1200` AUD at equal weights `w = (1/2, 1/2)`), the literal
printed constraint set `printedSubproblem2Sector S w` is empty and no `(P_w^2)` solution exists. -/
theorem printedSubproblem2_sector_empty_of_lt {S : Set ((C → ℝ) × (M → ℝ))} {w : Fin 2 → ℝ}
    (h : ∀ p ∈ S, w 1 * b.envFlowDeficit p.2 < w 0 * b.netBenefit p) :
    b.printedSubproblem2Sector S w = ∅ := by
  ext p
  simp only [printedSubproblem2Sector, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
    not_and]
  intro hp
  exact not_le_of_gt (h p hp)

/-- **Infeasibility of unshifted `(-f₁, f₂)` in `(P_w^1)`**: even if `+f₁` in `\eqref{nchep1}` is
replaced by `-f₁` without an upper utopia shift (`u₁ - f₁`), whenever `0 < w 0`, `0 < w 1`,
`0 < f₁(p)`, and `0 ≤ f₂(p.2)`, the unshifted sector
`weightedConstraintSector S w 0 b.biObjective 0` is empty. -/
theorem unshifted_neg_sector1_empty_of_pos {S : Set ((C → ℝ) × (M → ℝ))} {w : Fin 2 → ℝ}
    (hw0 : 0 < w 0) (hw1 : 0 < w 1) (hpos : ∀ p ∈ S, 0 < b.netBenefit p) :
    weightedConstraintSector S w 0 b.biObjective 0 = ∅ := by
  ext p
  simp only [mem_weightedConstraintSector_fin_two_zero_iff, Pi.zero_apply, sub_zero,
    biObjective_zero, biObjective_one, Set.mem_empty_iff_false, iff_false, not_and]
  intro hp
  have h1 : 0 ≤ w 1 * b.envFlowDeficit p.2 := mul_nonneg hw1.le (b.envFlowDeficit_nonneg p.2)
  have h0 : w 0 * (-b.netBenefit p) < 0 := mul_neg_of_pos_of_neg hw0 (neg_lt_zero.mpr (hpos p hp))
  exact not_le_of_gt (h0.trans_le h1)

end PrintedSubproblems

section RepairedScalarization

variable {C M : Type*} [Fintype C] [Fintype M] (b : IrrigationBasin C M)

/-- Repaired utopia-shifted weighted-constraint sector `weightedConstraintSector` for Model 3
`biObjective = (-f₁, f₂)` with reference vector `utopiaVec u₁ u₂`:
* `k = 0`: `w 1 * (f₂(p.2) - u₂) ≤ w 0 * (u₁ - f₁(p))`;
* `k = 1`: `w 0 * (u₁ - f₁(p)) ≤ w 1 * (f₂(p.2) - u₂)`. -/
def repairedSector (S : Set ((C → ℝ) × (M → ℝ))) (w : Fin 2 → ℝ) (u₁ u₂ : ℝ) (k : Fin 2) :
    Set ((C → ℝ) × (M → ℝ)) :=
  weightedConstraintSector S w (utopiaVec u₁ u₂) b.biObjective k

theorem repairedSector_def (S : Set ((C → ℝ) × (M → ℝ))) (w : Fin 2 → ℝ) (u₁ u₂ : ℝ)
    (k : Fin 2) :
    b.repairedSector S w u₁ u₂ k =
      weightedConstraintSector S w (utopiaVec u₁ u₂) b.biObjective k := rfl

@[simp, grind =]
theorem mem_repairedSector_zero_iff {S : Set ((C → ℝ) × (M → ℝ))} {w : Fin 2 → ℝ} {u₁ u₂ : ℝ}
    {p : (C → ℝ) × (M → ℝ)} :
    p ∈ b.repairedSector S w u₁ u₂ 0 ↔
      p ∈ S ∧ w 1 * (b.envFlowDeficit p.2 - u₂) ≤ w 0 * (u₁ - b.netBenefit p) := by
  simp only [repairedSector_def, mem_weightedConstraintSector_fin_two_zero_iff,
    biObjective_zero, biObjective_one, utopiaVec_zero, utopiaVec_one]
  ring_nf

@[simp, grind =]
theorem mem_repairedSector_one_iff {S : Set ((C → ℝ) × (M → ℝ))} {w : Fin 2 → ℝ} {u₁ u₂ : ℝ}
    {p : (C → ℝ) × (M → ℝ)} :
    p ∈ b.repairedSector S w u₁ u₂ 1 ↔
      p ∈ S ∧ w 0 * (u₁ - b.netBenefit p) ≤ w 1 * (b.envFlowDeficit p.2 - u₂) := by
  simp only [repairedSector_def, mem_weightedConstraintSector_fin_two_one_iff,
    biObjective_zero, biObjective_one, utopiaVec_zero, utopiaVec_one]
  ring_nf

/-- Optimal solution predicate for the repaired utopia-shifted weighted-constraint subproblem
`(P_w^k)` (`k = 0, 1`) on Model 3. -/
def IsRepairedSubproblemOpt (S : Set ((C → ℝ) × (M → ℝ))) (w : Fin 2 → ℝ) (u₁ u₂ : ℝ)
    (k : Fin 2) (pStar : (C → ℝ) × (M → ℝ)) : Prop :=
  IsShiftedWeightedConstraintOpt S w (utopiaVec u₁ u₂) b.biObjective k pStar

theorem isRepairedSubproblemOpt_def (S : Set ((C → ℝ) × (M → ℝ))) (w : Fin 2 → ℝ) (u₁ u₂ : ℝ)
    (k : Fin 2) (pStar : (C → ℝ) × (M → ℝ)) :
    b.IsRepairedSubproblemOpt S w u₁ u₂ k pStar =
      IsShiftedWeightedConstraintOpt S w (utopiaVec u₁ u₂) b.biObjective k pStar := rfl

@[simp, grind =]
theorem isRepairedSubproblemOpt_iff {S : Set ((C → ℝ) × (M → ℝ))} {w : Fin 2 → ℝ} {u₁ u₂ : ℝ}
    {k : Fin 2} {pStar : (C → ℝ) × (M → ℝ)} :
    b.IsRepairedSubproblemOpt S w u₁ u₂ k pStar ↔
      IsShiftedWeightedConstraintOpt S w (utopiaVec u₁ u₂) b.biObjective k pStar := Iff.rfl

/-- Explicit scalar characterization of `(P_w^0)` optimality: maximizing `netBenefit` (equivalently
minimizing `w 0 * (u₁ - netBenefit p)`) on `repairedSector S w u₁ u₂ 0`. -/
theorem isRepairedSubproblemOpt_zero_iff {S : Set ((C → ℝ) × (M → ℝ))} {w : Fin 2 → ℝ}
    (hw0 : 0 < w 0) {u₁ u₂ : ℝ} {pStar : (C → ℝ) × (M → ℝ)} :
    b.IsRepairedSubproblemOpt S w u₁ u₂ 0 pStar ↔
      pStar ∈ b.repairedSector S w u₁ u₂ 0 ∧
        IsMaxOn b.netBenefit (b.repairedSector S w u₁ u₂ 0) pStar := by
  simp only [isRepairedSubproblemOpt_def, isShiftedWeightedConstraintOpt_iff, repairedSector_def]
  refine and_congr_right fun _ ↦ ?_
  rw [isMinOn_shiftedWeightedObj_iff hw0]
  simp only [isMinOn_iff, isMaxOn_iff, biObjective_zero, neg_le_neg_iff]

/-- Explicit scalar characterization of `(P_w^1)` optimality: minimizing `envFlowDeficit` on
`repairedSector S w u₁ u₂ 1`. -/
theorem isRepairedSubproblemOpt_one_iff {S : Set ((C → ℝ) × (M → ℝ))} {w : Fin 2 → ℝ}
    (hw1 : 0 < w 1) {u₁ u₂ : ℝ} {pStar : (C → ℝ) × (M → ℝ)} :
    b.IsRepairedSubproblemOpt S w u₁ u₂ 1 pStar ↔
      pStar ∈ b.repairedSector S w u₁ u₂ 1 ∧
        IsMinOn (fun p ↦ b.envFlowDeficit p.2) (b.repairedSector S w u₁ u₂ 1) pStar := by
  simp only [isRepairedSubproblemOpt_def, isShiftedWeightedConstraintOpt_iff, repairedSector_def]
  refine and_congr_right fun _ ↦ ?_
  rw [isMinOn_shiftedWeightedObj_iff hw1]
  simp only [isMinOn_iff, biObjective_one]

/-- Weierstrass attainment for the repaired weighted-constraint subproblem `(P_w^k)` whenever `S`
is compact (e.g., `b.feasibleSet` or `b.boxFeasibleSet maxCrop maxEnv`) and the sector is
nonempty. -/
theorem exists_isRepairedSubproblemOpt_of_isCompact {S : Set ((C → ℝ) × (M → ℝ))}
    (hS : IsCompact S) (w : Fin 2 → ℝ) (u₁ u₂ : ℝ) {k : Fin 2}
    (hne : (b.repairedSector S w u₁ u₂ k).Nonempty) :
    ∃ pStar, b.IsRepairedSubproblemOpt S w u₁ u₂ k pStar :=
  exists_isShiftedWeightedConstraintOpt_of_isCompact hS w (utopiaVec u₁ u₂)
    (fun i ↦ (b.continuous_biObjective_coord i).continuousOn) hne

/-- **Soundness of Algorithm 1 Step 4(b) for Model 3**: if `w ∈ weightSimplex`, `pStar` solves
the repaired subproblem `(P_w^k)`, and either the complementary sector `1 - k` is empty or its
solution `qStar` does not strongly dominate `pStar`, then `pStar` is globally weakly Pareto
efficient for Model 3 on `S`. -/
theorem isModel3WeaklyEfficientOn_of_pairFilter {S : Set ((C → ℝ) × (M → ℝ))} {w : Fin 2 → ℝ}
    (hw : w ∈ weightSimplex) {u₁ u₂ : ℝ} {k : Fin 2} {pStar : (C → ℝ) × (M → ℝ)}
    (hk : b.IsRepairedSubproblemOpt S w u₁ u₂ k pStar)
    (hfilter : (b.repairedSector S w u₁ u₂ (1 - k) = ∅) ∨
      ∃ qStar, b.IsRepairedSubproblemOpt S w u₁ u₂ (1 - k) qStar ∧
        ¬ StronglyDominates (b.biObjective qStar) (b.biObjective pStar)) :
    b.IsModel3WeaklyEfficientOn S pStar :=
  isWeaklyEfficient_fin_two_of_not_stronglyDominates hw.1 hk hfilter

/-- **Non-convex weak-efficiency completeness of `(P_w^k)` for Model 3**: for any strict utopia
bounds `f₁(p) < u₁` and `u₂ < f₂(p.2)` on `S` (for example `u₁ = M₁ + 1` and `u₂ = -1`), every
weakly Pareto-efficient point of Model 3 solves both `(P_w^0)` and `(P_w^1)` for explicit
positive weights `w ∈ weightSimplex`. -/
theorem exists_weightSimplex_repairedSubproblemOpt_of_isWeaklyEfficient
    {S : Set ((C → ℝ) × (M → ℝ))} {u₁ u₂ : ℝ} (hu₁ : ∀ p ∈ S, b.netBenefit p < u₁)
    (hu₂ : ∀ p ∈ S, u₂ < b.envFlowDeficit p.2) {pStar : (C → ℝ) × (M → ℝ)}
    (hW : b.IsModel3WeaklyEfficientOn S pStar) :
    ∃ w ∈ weightSimplex, ∀ k : Fin 2, b.IsRepairedSubproblemOpt S w u₁ u₂ k pStar := by
  have hz : ∀ p ∈ S, ∀ i : Fin 2, utopiaVec u₁ u₂ i < b.biObjective p i := fun p hp i ↦ by
    fin_cases i
    · simpa [utopiaVec_zero, biObjective_zero] using hu₁ p hp
    · simpa [utopiaVec_one, biObjective_one] using hu₂ p hp
  exact exists_posSimplexSet_isShiftedWeightedConstraintOpt_of_isWeaklyEfficient hW hz

/-- **Complete Pareto-frontier coverage of `(P_w^k)` for Model 3**: for any strict utopia bounds
`f₁(p) < u₁` and `u₂ < f₂(p.2)` on `S`, every Pareto-efficient point `pStar` of Model 3 (across
the entire feasible EFD spectrum) strictly solves both `(P_w^0)` and `(P_w^1)` for explicit
positive simplex weights `w ∈ weightSimplex`. -/
theorem exists_weightSimplex_repairedSubproblemOpt_of_isEfficient
    {S : Set ((C → ℝ) × (M → ℝ))} {u₁ u₂ : ℝ} (hu₁ : ∀ p ∈ S, b.netBenefit p < u₁)
    (hu₂ : ∀ p ∈ S, u₂ < b.envFlowDeficit p.2) {pStar : (C → ℝ) × (M → ℝ)}
    (hEff : b.IsModel3EfficientOn S pStar) :
    ∃ w ∈ weightSimplex, ∀ k : Fin 2,
      b.IsRepairedSubproblemOpt S w u₁ u₂ k pStar ∧
        ∀ q ∈ b.repairedSector S w u₁ u₂ k, b.biObjective q ≠ b.biObjective pStar →
          shiftedWeightedObj w (utopiaVec u₁ u₂) b.biObjective k pStar <
            shiftedWeightedObj w (utopiaVec u₁ u₂) b.biObjective k q := by
  have hz : ∀ p ∈ S, ∀ i : Fin 2, utopiaVec u₁ u₂ i < b.biObjective p i := fun p hp i ↦ by
    fin_cases i
    · simpa [utopiaVec_zero, biObjective_zero] using hu₁ p hp
    · simpa [utopiaVec_one, biObjective_one] using hu₂ p hp
  exact exists_posSimplexSet_isShiftedWeightedConstraintOpt_of_isEfficient hEff hz

end RepairedScalarization

section AlgorithmOne

/-- Candidate output returned by solving subproblems `(P_w^0)` and `(P_w^1)` at a single grid
weight `w`: either one optimal solution in the unique nonempty sector, or two optimal solutions
`(x₀, x₁)` across both sectors. -/
inductive AlgOnePair (α : Type*)
  | single0 (x₀ : α)
  | single1 (x₁ : α)
  | both (x₀ x₁ : α)

/-- Specification that an `AlgOnePair` faithfully records exact optimal solutions of `(P_w^0)` and
`(P_w^1)` on `S` (reflecting sector emptiness when only one sector is nonempty). -/
def IsAlgOnePairSpec {C M : Type*} [Fintype C] [Fintype M]
    (b : IrrigationBasin C M) (S : Set ((C → ℝ) × (M → ℝ))) (w : Fin 2 → ℝ) (u₁ u₂ : ℝ) :
    AlgOnePair ((C → ℝ) × (M → ℝ)) → Prop
  | .single0 x₀ =>
      b.IsRepairedSubproblemOpt S w u₁ u₂ 0 x₀ ∧ b.repairedSector S w u₁ u₂ 1 = ∅
  | .single1 x₁ =>
      b.IsRepairedSubproblemOpt S w u₁ u₂ 1 x₁ ∧ b.repairedSector S w u₁ u₂ 0 = ∅
  | .both x₀ x₁ =>
      b.IsRepairedSubproblemOpt S w u₁ u₂ 0 x₀ ∧ b.IsRepairedSubproblemOpt S w u₁ u₂ 1 x₁

/-- Step 4(b) pairwise dominance selection (`\label{mopalg}`, lines 789–795): given a pair of
subproblem solutions `(x₀, x₁)`, discard any point strictly dominated (in `(-f₁, f₂)`) by its
partner (note: line 566 prints "discarding any non-dominated points" where line 793 specifies
"any dominated point is discarded"). -/
noncomputable def algOnePairCandidates {C M : Type*} [Fintype C] [Fintype M]
    (b : IrrigationBasin C M) (pair : AlgOnePair ((C → ℝ) × (M → ℝ))) :
    List ((C → ℝ) × (M → ℝ)) :=
  match pair with
  | .single0 x₀ => [x₀]
  | .single1 x₁ => [x₁]
  | .both x₀ x₁ => by
      classical
      let dom01 := b.biObjective x₀ ≤ b.biObjective x₁ ∧ b.biObjective x₀ ≠ b.biObjective x₁
      let dom10 := b.biObjective x₁ ≤ b.biObjective x₀ ∧ b.biObjective x₁ ≠ b.biObjective x₀
      exact (if dom10 then [] else [x₀]) ++ (if dom01 then [] else [x₁])

/-- Grid sweep over `N` weights `(wGrid j)_{j < N}` collecting all Step 4(b) candidates. -/
noncomputable def algOneGridCandidates {C M : Type*} [Fintype C] [Fintype M] {N : ℕ}
    (b : IrrigationBasin C M) (pairs : Fin N → AlgOnePair ((C → ℝ) × (M → ℝ))) :
    List ((C → ℝ) × (M → ℝ)) :=
  (List.finRange N).flatMap fun j ↦ algOnePairCandidates b (pairs j)

/-- Global pairwise Pareto filter across a finite list of candidate decisions, keeping exactly those
candidates not strictly dominated (`<`) in `b.biObjective` by any candidate in the list. -/
noncomputable def algOneParetoFilter {C M : Type*} [Fintype C] [Fintype M]
    (b : IrrigationBasin C M) (cands : List ((C → ℝ) × (M → ℝ))) :
    List ((C → ℝ) × (M → ℝ)) := by
  classical
  exact cands.filter fun p ↦ ¬ ∃ q ∈ cands, b.biObjective q < b.biObjective p

/-- Every candidate emitted by Step 4(b) for a valid weight `w ∈ weightSimplex` is globally
weakly Pareto efficient for Model 3 on `S`. -/
theorem isModel3WeaklyEfficientOn_of_mem_algOnePairCandidates
    {C M : Type*} [Fintype C] [Fintype M] (b : IrrigationBasin C M)
    {S : Set ((C → ℝ) × (M → ℝ))} {w : Fin 2 → ℝ} (hw : w ∈ weightSimplex) {u₁ u₂ : ℝ}
    {pair : AlgOnePair ((C → ℝ) × (M → ℝ))} (hspec : b.IsAlgOnePairSpec S w u₁ u₂ pair)
    {p : (C → ℝ) × (M → ℝ)} (hp : p ∈ algOnePairCandidates b pair) :
    b.IsModel3WeaklyEfficientOn S p := by
  classical
  cases pair with
  | single0 x₀ =>
      simp only [algOnePairCandidates, List.mem_singleton] at hp
      subst hp
      exact b.isModel3WeaklyEfficientOn_of_pairFilter hw hspec.1 (Or.inl hspec.2)
  | single1 x₁ =>
      simp only [algOnePairCandidates, List.mem_singleton] at hp
      subst hp
      exact b.isModel3WeaklyEfficientOn_of_pairFilter hw hspec.1 (Or.inl hspec.2)
  | both x₀ x₁ =>
      simp only [algOnePairCandidates, List.mem_append] at hp
      rcases hp with h0 | h1
      · split_ifs at h0 with hdom
        · simp at h0
        · simp only [List.mem_singleton] at h0; subst h0
          refine b.isModel3WeaklyEfficientOn_of_pairFilter hw hspec.1
            (Or.inr ⟨x₁, hspec.2, fun hstr ↦ hdom ⟨hstr.le, hstr.lt.ne⟩⟩)
      · split_ifs at h1 with hdom
        · simp at h1
        · simp only [List.mem_singleton] at h1; subst h1
          refine b.isModel3WeaklyEfficientOn_of_pairFilter hw hspec.2
            (Or.inr ⟨x₀, hspec.1, fun hstr ↦ hdom ⟨hstr.le, hstr.lt.ne⟩⟩)

/-- Every candidate emitted across the full Algorithm 1 grid sweep `algOneGridCandidates` is
globally weakly Pareto efficient for Model 3 on `S`. -/
theorem isModel3WeaklyEfficientOn_of_mem_algOneGridCandidates
    {C M : Type*} [Fintype C] [Fintype M] {N : ℕ} (b : IrrigationBasin C M)
    {S : Set ((C → ℝ) × (M → ℝ))} {wGrid : Fin N → Fin 2 → ℝ}
    (hw : ∀ j, wGrid j ∈ weightSimplex) {u₁ u₂ : ℝ}
    {pairs : Fin N → AlgOnePair ((C → ℝ) × (M → ℝ))}
    (hspec : ∀ j, b.IsAlgOnePairSpec S (wGrid j) u₁ u₂ (pairs j))
    {p : (C → ℝ) × (M → ℝ)} (hp : p ∈ algOneGridCandidates b pairs) :
    b.IsModel3WeaklyEfficientOn S p := by
  simp only [algOneGridCandidates, List.mem_flatMap, List.mem_finRange, true_and] at hp
  obtain ⟨j, hj⟩ := hp
  exact b.isModel3WeaklyEfficientOn_of_mem_algOnePairCandidates (hw j) (hspec j) hj

/-- Any survivor of `algOneParetoFilter` is feasible (when all candidates are) and is not
Pareto-dominated by any other candidate in the grid output. -/
theorem not_lt_of_mem_algOneParetoFilter
    {C M : Type*} [Fintype C] [Fintype M] (b : IrrigationBasin C M)
    {cands : List ((C → ℝ) × (M → ℝ))} {p : (C → ℝ) × (M → ℝ)}
    (hp : p ∈ algOneParetoFilter b cands) :
    p ∈ cands ∧ ∀ q ∈ cands, ¬ b.biObjective q < b.biObjective p := by
  classical
  simpa only [algOneParetoFilter, List.mem_filter, decide_eq_true_eq, not_exists,
    not_and] using hp

end AlgorithmOne

end IrrigationBasin

end Papers.arxiv_2509_19629
