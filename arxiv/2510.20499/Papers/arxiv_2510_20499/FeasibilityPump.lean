module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akif Çördük, Piotr Sielski,
   Alice Boucher, and Kumar Aatish, "GPU-Accelerated Primal Heuristics for Mixed
   Integer Programming", arXiv:2510.20499 (v2), https://arxiv.org/abs/2510.20499v2.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied.
   See README.md. -/

public import Papers.arxiv_2510_20499.BoundPropagation
public import Papers.arxiv_2510_20499.LocalSearch

/-!
# Extended Feasibility Pump, Objective Cutting Planes, and Fused Heuristic

Formalization of the Extended Feasibility Pump, objective cutting-plane extension, and
end-to-end Fused Heuristic synthesis from `arXiv:2510.20499v2` (Section 1, Section 2.5,
and Appendix Algorithm 2 `\label{alg:fused_heuristic}`):

1. **Feasibility Pump $L_1$-projection distance and zero-distance feasibility**:
   `Optimization.fpL1Dist` measuring the $\ell_1$ distance from a continuous vector `x` to an
   integer point `xInt`, metric properties, and zero-distance MILP feasibility
   (`Optimization.isMILPFeasible_of_fpL1Dist_eq_zero`).
2. **Epigraph LP linearization, warm-start slack, objective FP, and two-stage FP**:
   epigraph feasibility `Optimization.IsFPEpigraphFeasible`, warm-start slack vector
   `Optimization.fpWarmStartSlack` proving exact equivalence between epigraph LP minimization
   and $L_1$-distance minimization, objective-blended FP objective `Optimization.objectiveFPObj`,
   and binary/subset two-stage projection distance `Optimization.twoStageFPDist`.
3. **Nearest-integer rounding, Fischetti–Glover–Lodi monotonicity, and propagated disturbance**:
   nearest-integer rounding `Optimization.roundNearestInt` / `Optimization.roundNearestVec`,
   monotone nonincreasing convergence `Optimization.antitone_and_tendsto_of_fpTrajectory`,
   cycle escape by bound-propagated rounding
   (`Optimization.exists_propagatedRounding_escapes_cycle_to_milp`), and strict post-projection
   $L_1$-distance disturbance
   (`Optimization.exists_propagatedRounding_increases_fpL1Dist_and_escapes_cycle`).
4. **Projection-history cycle detection**:
   rolling average `Optimization.projHistoryAvg` and the 10% improvement cycle criterion
   `Optimization.IsFPCycleDetected`.
5. **Objective cutting planes and end-to-end Fused Heuristic synthesis**:
   `Optimization.MixedIntegerLinearProgram.addObjectiveCut`, breakthrough and strict
   primal-gap improvement, iterated anytime cutting-plane chains
   `Optimization.anytime_objCut_chain`, and complete end-to-end verification on
   `Optimization.benchmarkMILP`.

## Main declarations

- `Optimization.fpL1Dist`, `Optimization.isMILPFeasible_of_fpL1Dist_eq_zero`.
- `Optimization.IsFPEpigraphFeasible`, `Optimization.fpWarmStartSlack`,
  `Optimization.fpL1Dist_le_sum_of_isFPEpigraphFeasible`,
  `Optimization.isFPEpigraphFeasible_fpWarmStartSlack`,
  `Optimization.exists_isFPEpigraphFeasible_sum_le_iff`.
- `Optimization.objectiveFPObj`, `Optimization.twoStageFPDist`,
  `Optimization.mem_mixedIntPoints_of_twoStageFPDist_eq_zero`.
- `Optimization.roundNearestInt`, `Optimization.roundNearestVec`,
  `Optimization.fpL1Dist_roundNearestVec_le`,
  `Optimization.fpL1Dist_next_le_of_isMin_projection`,
  `Optimization.antitone_and_tendsto_of_fpTrajectory`,
  `Optimization.exists_propagatedRounding_escapes_cycle_to_milp`,
  `Optimization.exists_propagatedRounding_increases_fpL1Dist_and_escapes_cycle`.
- `Optimization.projHistoryAvg`, `Optimization.IsFPCycleDetected`,
  `Optimization.isFPCycleDetected_iff_nine_tenths`, `Optimization.isFPCycleDetected_replicate`.
- `Optimization.MixedIntegerLinearProgram.addObjectiveCut`,
  `Optimization.MixedIntegerLinearProgram.isMILPFeasible_and_isBreakthroughMove_of_addObjectiveCut`,
  `Optimization.IterOption`, `Optimization.objCutTower`, `Optimization.anytime_objCut_chain`,
  `Optimization.benchmarkMILP_fusedHeuristic_lift_step`,
  `Optimization.benchmarkMILP_fusedHeuristic_objCut_endToEnd`.

## Source correspondence

Formalizes Section 1, Section 2.5, and Appendix Algorithm 2 of
`main.tex` (`arXiv:2510.20499v2`):

- Section 1, line 124 (Feasibility Pump $L_1$ projection, zero-distance feasibility,
  Fischetti–Glover–Lodi monotone convergence, two-stage and objective FP):
  `Optimization.fpL1Dist`, `Optimization.isMILPFeasible_of_fpL1Dist_eq_zero`,
  `Optimization.objectiveFPObj`, `Optimization.twoStageFPDist`,
  `Optimization.fpL1Dist_next_le_of_isMin_projection`,
  `Optimization.antitone_and_tendsto_of_fpTrajectory`.
- Section 2.5, lines 214–221 (two-stage FP, objective FP, epigraph LP linearization, PDLP
  primal warm-start):
  `Optimization.IsFPEpigraphFeasible`, `Optimization.fpWarmStartSlack`,
  `Optimization.fpL1Dist_le_sum_of_isFPEpigraphFeasible`,
  `Optimization.isFPEpigraphFeasible_fpWarmStartSlack`,
  `Optimization.exists_isFPEpigraphFeasible_sum_le_iff`.
- Section 2.5, line 223 (disturbance of FP monotonicity by rounding heuristics and 10% cycle
  detection):
  `Optimization.exists_propagatedRounding_escapes_cycle_to_milp`,
  `Optimization.exists_propagatedRounding_increases_fpL1Dist_and_escapes_cycle`,
  `Optimization.projHistoryAvg`, `Optimization.IsFPCycleDetected`,
  `Optimization.isFPCycleDetected_iff_nine_tenths`.
- Section 2.5, line 225 & Appendix Algorithm 2, lines 326–378
  (objective cutting-plane improvement heuristic and fused heuristic synthesis):
  `Optimization.MixedIntegerLinearProgram.addObjectiveCut`,
  `Optimization.MixedIntegerLinearProgram.isMILPFeasible_and_isBreakthroughMove_of_addObjectiveCut`,
  `Optimization.anytime_objCut_chain`, `Optimization.benchmarkMILP_fusedHeuristic_lift_step`,
  `Optimization.benchmarkMILP_fusedHeuristic_objCut_endToEnd`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Optimization

open scoped Matrix

/-! ### 1. Feasibility Pump L1-projection distance and zero-distance MILP feasibility -/

section FPL1Distance

variable {κ ι₁ ι₂ : Type*} [Fintype ι₁]

/-- Feasibility Pump $L_1$-projection distance `∑ i, |x i - xInt i|` between a continuous vector
`x` and an integer point `xInt`. -/
noncomputable def fpL1Dist (x xInt : ι₁ → ℝ) : ℝ :=
  ∑ i, |x i - xInt i|

/-- Definitional equality for `fpL1Dist`. -/
lemma fpL1Dist_def (x xInt : ι₁ → ℝ) :
    fpL1Dist x xInt = ∑ i, |x i - xInt i| := rfl

/-- Evaluation formula for `fpL1Dist x xInt`. -/
@[simp, grind =]
lemma fpL1Dist_apply (x xInt : ι₁ → ℝ) :
    fpL1Dist x xInt = ∑ i, |x i - xInt i| := rfl

/-- `fpL1Dist x x` vanishes for every vector `x`. -/
lemma fpL1Dist_self (x : ι₁ → ℝ) : fpL1Dist x x = 0 := by
  simp [fpL1Dist_apply]

/-- `fpL1Dist` is always nonnegative. -/
theorem fpL1Dist_nonneg (x xInt : ι₁ → ℝ) : 0 ≤ fpL1Dist x xInt :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Symmetry of `fpL1Dist`. -/
theorem fpL1Dist_comm (x xInt : ι₁ → ℝ) : fpL1Dist x xInt = fpL1Dist xInt x := by
  simp only [fpL1Dist_apply, abs_sub_comm]

/-- Triangle inequality for `fpL1Dist`. -/
theorem fpL1Dist_triangle (x y z : ι₁ → ℝ) :
    fpL1Dist x z ≤ fpL1Dist x y + fpL1Dist y z := by
  simp only [fpL1Dist_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ abs_sub_le (x i) (y i) (z i)

/-- `fpL1Dist x xInt = 0` holds if and only if `x = xInt`. -/
theorem fpL1Dist_eq_zero_iff {x xInt : ι₁ → ℝ} :
    fpL1Dist x xInt = 0 ↔ x = xInt := by
  rw [fpL1Dist_apply, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)]
  refine ⟨fun h ↦ funext fun i ↦ sub_eq_zero.mp (abs_eq_zero.mp (h i (Finset.mem_univ i))),
    fun h i _ ↦ by subst h; simp⟩

/-- **Zero-distance MILP feasibility.** If `(x, y)` is LP-feasible for `P`, `xInt ∈ intPoints ι₁`,
and `fpL1Dist x xInt = 0`, then `x = xInt` and `(x, y)` is MILP-feasible for `P`. -/
theorem isMILPFeasible_of_fpL1Dist_eq_zero [Fintype ι₂]
    {P : MixedIntegerLinearProgram κ ι₁ ι₂} {x xInt : ι₁ → ℝ} {y : ι₂ → ℝ}
    (hlp : P.IsLPFeasible x y) (hxInt : xInt ∈ intPoints ι₁) (hdist : fpL1Dist x xInt = 0) :
    x = xInt ∧ P.IsMILPFeasible x y := by
  have hx : x = xInt := fpL1Dist_eq_zero_iff.mp hdist
  exact ⟨hx, (MixedIntegerLinearProgram.isMILPFeasible_iff).mpr ⟨hx ▸ hxInt, hlp⟩⟩

end FPL1Distance

/-! ### 2. Epigraph LP linearization, warm-start slack, objective FP, and two-stage FP -/

section WarmStartSlack

variable {ι₁ : Type*}

/-- PDLP primal warm-start slack vector `fun i ↦ |x i - xInt i|` for the FP projection
epigraph LP. -/
noncomputable def fpWarmStartSlack (x xInt : ι₁ → ℝ) : ι₁ → ℝ :=
  fun i ↦ |x i - xInt i|

/-- Definitional equality for `fpWarmStartSlack`. -/
lemma fpWarmStartSlack_def (x xInt : ι₁ → ℝ) :
    fpWarmStartSlack x xInt = fun i ↦ |x i - xInt i| := rfl

/-- Coordinatewise evaluation of `fpWarmStartSlack x xInt`. -/
@[simp, grind =]
lemma fpWarmStartSlack_apply (x xInt : ι₁ → ℝ) (i : ι₁) :
    fpWarmStartSlack x xInt i = |x i - xInt i| := rfl

end WarmStartSlack

section EpigraphAndVariants

variable {κ ι₁ ι₂ : Type*} [Fintype ι₁]

/-- Epigraph LP linearization feasibility for Feasibility Pump projection: `(x, y)` is
LP-feasible for `P` and slack variables `s : ι₁ → ℝ` satisfy `|x i - xInt i| ≤ s i` via the
linear inequalities `x i - xInt i ≤ s i` and `xInt i - x i ≤ s i`. -/
def IsFPEpigraphFeasible [Fintype ι₂] (P : MixedIntegerLinearProgram κ ι₁ ι₂)
    (xInt x : ι₁ → ℝ) (y : ι₂ → ℝ) (s : ι₁ → ℝ) : Prop :=
  P.IsLPFeasible x y ∧ ∀ i, x i - xInt i ≤ s i ∧ xInt i - x i ≤ s i

/-- Definitional equality for `IsFPEpigraphFeasible`. -/
lemma isFPEpigraphFeasible_def [Fintype ι₂] (P : MixedIntegerLinearProgram κ ι₁ ι₂)
    (xInt x : ι₁ → ℝ) (y : ι₂ → ℝ) (s : ι₁ → ℝ) :
    IsFPEpigraphFeasible P xInt x y s =
      (P.IsLPFeasible x y ∧ ∀ i, x i - xInt i ≤ s i ∧ xInt i - x i ≤ s i) := rfl

/-- Characterization of `IsFPEpigraphFeasible P xInt x y s`. -/
@[simp, grind =]
lemma isFPEpigraphFeasible_iff [Fintype ι₂] {P : MixedIntegerLinearProgram κ ι₁ ι₂}
    {xInt x : ι₁ → ℝ} {y : ι₂ → ℝ} {s : ι₁ → ℝ} :
    IsFPEpigraphFeasible P xInt x y s ↔
      P.IsLPFeasible x y ∧ ∀ i, x i - xInt i ≤ s i ∧ xInt i - x i ≤ s i := Iff.rfl

/-- Every epigraph-feasible slack variable `s i` is nonnegative. -/
theorem nonneg_of_isFPEpigraphFeasible [Fintype ι₂]
    {P : MixedIntegerLinearProgram κ ι₁ ι₂} {xInt x : ι₁ → ℝ} {y : ι₂ → ℝ} {s : ι₁ → ℝ}
    (h : IsFPEpigraphFeasible P xInt x y s) (i : ι₁) : 0 ≤ s i := by
  have hi := (isFPEpigraphFeasible_iff.mp h).2 i
  linarith [hi.1, hi.2]

/-- Every epigraph-feasible slack coordinate `s i` dominates `|x i - xInt i|`. -/
theorem abs_sub_le_of_isFPEpigraphFeasible [Fintype ι₂]
    {P : MixedIntegerLinearProgram κ ι₁ ι₂} {xInt x : ι₁ → ℝ} {y : ι₂ → ℝ} {s : ι₁ → ℝ}
    (h : IsFPEpigraphFeasible P xInt x y s) (i : ι₁) : |x i - xInt i| ≤ s i := by
  have hi := (isFPEpigraphFeasible_iff.mp h).2 i
  exact abs_le.mpr ⟨by linarith [hi.2], hi.1⟩

/-- Every epigraph-feasible triple `(x, y, s)` satisfies `fpL1Dist x xInt ≤ ∑ i, s i`. -/
theorem fpL1Dist_le_sum_of_isFPEpigraphFeasible [Fintype ι₂]
    {P : MixedIntegerLinearProgram κ ι₁ ι₂} {xInt x : ι₁ → ℝ} {y : ι₂ → ℝ} {s : ι₁ → ℝ}
    (h : IsFPEpigraphFeasible P xInt x y s) : fpL1Dist x xInt ≤ ∑ i, s i := by
  rw [fpL1Dist_apply]
  exact Finset.sum_le_sum fun i _ ↦ abs_sub_le_of_isFPEpigraphFeasible h i

/-- For any LP-feasible `(x, y)`, the warm-start slack `fpWarmStartSlack x xInt` is
epigraph-feasible. -/
theorem isFPEpigraphFeasible_fpWarmStartSlack [Fintype ι₂]
    {P : MixedIntegerLinearProgram κ ι₁ ι₂} {x xInt : ι₁ → ℝ} {y : ι₂ → ℝ}
    (hlp : P.IsLPFeasible x y) :
    IsFPEpigraphFeasible P xInt x y (fpWarmStartSlack x xInt) := by
  refine isFPEpigraphFeasible_iff.mpr ⟨hlp, fun i ↦ ?_⟩
  rw [fpWarmStartSlack_apply]
  exact ⟨le_abs_self _, neg_sub (x i) (xInt i) ▸ neg_le_abs _⟩

/-- The sum of `fpWarmStartSlack x xInt` equals `fpL1Dist x xInt` exactly. -/
theorem sum_fpWarmStartSlack (x xInt : ι₁ → ℝ) :
    ∑ i, fpWarmStartSlack x xInt i = fpL1Dist x xInt := by
  simp only [fpWarmStartSlack_apply, fpL1Dist_apply]

/-- Exact epigraph equivalence: there exists an epigraph-feasible slack `s` with `∑ i, s i ≤ r`
if and only if `(x, y)` is LP-feasible and `fpL1Dist x xInt ≤ r`. -/
theorem exists_isFPEpigraphFeasible_sum_le_iff [Fintype ι₂]
    {P : MixedIntegerLinearProgram κ ι₁ ι₂} {xInt x : ι₁ → ℝ} {y : ι₂ → ℝ} {r : ℝ} :
    (∃ s, IsFPEpigraphFeasible P xInt x y s ∧ ∑ i, s i ≤ r) ↔
      P.IsLPFeasible x y ∧ fpL1Dist x xInt ≤ r := by
  refine ⟨fun ⟨s, hs, hsum⟩ ↦
      ⟨(isFPEpigraphFeasible_iff.mp hs).1,
        (fpL1Dist_le_sum_of_isFPEpigraphFeasible hs).trans hsum⟩,
    fun ⟨hlp, hdist⟩ ↦ ⟨fpWarmStartSlack x xInt,
      isFPEpigraphFeasible_fpWarmStartSlack hlp,
      (sum_fpWarmStartSlack x xInt).symm ▸ hdist⟩⟩

/-- Objective Feasibility Pump objective `(1 - α) * fpL1Dist x xInt + α * P.obj x y`
interpolating between the $L_1$ projection distance (`α = 0`) and the MILP objective (`α = 1`). -/
noncomputable def objectiveFPObj [Fintype ι₂] (P : MixedIntegerLinearProgram κ ι₁ ι₂)
    (α : ℝ) (xInt x : ι₁ → ℝ) (y : ι₂ → ℝ) : ℝ :=
  (1 - α) * fpL1Dist x xInt + α * P.obj x y

/-- Definitional equality for `objectiveFPObj`. -/
lemma objectiveFPObj_def [Fintype ι₂] (P : MixedIntegerLinearProgram κ ι₁ ι₂)
    (α : ℝ) (xInt x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    objectiveFPObj P α xInt x y = (1 - α) * fpL1Dist x xInt + α * P.obj x y := rfl

/-- Evaluation formula for `objectiveFPObj`. -/
@[simp, grind =]
lemma objectiveFPObj_apply [Fintype ι₂] (P : MixedIntegerLinearProgram κ ι₁ ι₂)
    (α : ℝ) (xInt x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    objectiveFPObj P α xInt x y = (1 - α) * fpL1Dist x xInt + α * P.obj x y := rfl

/-- At `α = 0`, `objectiveFPObj` reduces to `fpL1Dist x xInt`. -/
lemma objectiveFPObj_zero [Fintype ι₂] (P : MixedIntegerLinearProgram κ ι₁ ι₂)
    (xInt x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    objectiveFPObj P 0 xInt x y = fpL1Dist x xInt := by
  simp [objectiveFPObj_apply]

/-- At `α = 1`, `objectiveFPObj` reduces to `P.obj x y`. -/
lemma objectiveFPObj_one [Fintype ι₂] (P : MixedIntegerLinearProgram κ ι₁ ι₂)
    (xInt x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    objectiveFPObj P 1 xInt x y = P.obj x y := by
  simp [objectiveFPObj_apply]

/-- For `α ∈ [0, 1]`, `objectiveFPObj P α xInt x y` is sandwiched between
`min (fpL1Dist x xInt) (P.obj x y)` and `max (fpL1Dist x xInt) (P.obj x y)`. -/
theorem objectiveFPObj_mem_Icc_min_max [Fintype ι₂]
    (P : MixedIntegerLinearProgram κ ι₁ ι₂) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1)
    (xInt x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    objectiveFPObj P α xInt x y ∈
      Set.Icc (min (fpL1Dist x xInt) (P.obj x y)) (max (fpL1Dist x xInt) (P.obj x y)) := by
  rw [Set.mem_Icc, objectiveFPObj_apply]
  have h1a : 0 ≤ 1 - α := sub_nonneg.mpr h1
  refine ⟨?_, ?_⟩
  · calc min (fpL1Dist x xInt) (P.obj x y)
      _ = (1 - α) * min (fpL1Dist x xInt) (P.obj x y) +
            α * min (fpL1Dist x xInt) (P.obj x y) := by ring
      _ ≤ (1 - α) * fpL1Dist x xInt + α * P.obj x y :=
          add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) h1a)
            (mul_le_mul_of_nonneg_left (min_le_right _ _) h0)
  · calc (1 - α) * fpL1Dist x xInt + α * P.obj x y
      _ ≤ (1 - α) * max (fpL1Dist x xInt) (P.obj x y) +
            α * max (fpL1Dist x xInt) (P.obj x y) :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) h1a)
            (mul_le_mul_of_nonneg_left (le_max_right _ _) h0)
      _ = max (fpL1Dist x xInt) (P.obj x y) := by ring

end EpigraphAndVariants

section TwoStageFP

variable {ι₁ : Type*}

/-- Two-stage Feasibility Pump partial $L_1$ distance `∑ i ∈ B, |x i - xInt i|` restricted to a
first-stage coordinate subset `B : Finset ι₁` (such as binary variables). -/
noncomputable def twoStageFPDist (B : Finset ι₁) (x xInt : ι₁ → ℝ) : ℝ :=
  ∑ i ∈ B, |x i - xInt i|

/-- Definitional equality for `twoStageFPDist`. -/
lemma twoStageFPDist_def (B : Finset ι₁) (x xInt : ι₁ → ℝ) :
    twoStageFPDist B x xInt = ∑ i ∈ B, |x i - xInt i| := rfl

/-- Evaluation formula for `twoStageFPDist B x xInt`. -/
@[simp, grind =]
lemma twoStageFPDist_apply (B : Finset ι₁) (x xInt : ι₁ → ℝ) :
    twoStageFPDist B x xInt = ∑ i ∈ B, |x i - xInt i| := rfl

/-- `twoStageFPDist B x xInt` is always nonnegative. -/
theorem twoStageFPDist_nonneg (B : Finset ι₁) (x xInt : ι₁ → ℝ) :
    0 ≤ twoStageFPDist B x xInt :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Zero two-stage distance on `B` against integer values on `B` certifies partial integrality
`x ∈ mixedIntPoints (B : Set ι₁)`. -/
theorem mem_mixedIntPoints_of_twoStageFPDist_eq_zero {B : Finset ι₁} {x xInt : ι₁ → ℝ}
    (hdist : twoStageFPDist B x xInt = 0) (hxInt : ∀ i ∈ B, ∃ z : ℤ, (z : ℝ) = xInt i) :
    x ∈ mixedIntPoints (B : Set ι₁) := by
  rw [twoStageFPDist_apply, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)] at hdist
  refine mem_mixedIntPoints_iff.mpr fun i hi ↦ ?_
  have hi_eq : x i = xInt i := sub_eq_zero.mp (abs_eq_zero.mp (hdist i hi))
  simpa only [← hi_eq] using hxInt i hi

/-- The stage-1 distance `twoStageFPDist B x xInt` never exceeds the full `fpL1Dist x xInt`. -/
theorem twoStageFPDist_le_fpL1Dist [Fintype ι₁] (B : Finset ι₁) (x xInt : ι₁ → ℝ) :
    twoStageFPDist B x xInt ≤ fpL1Dist x xInt := by
  rw [twoStageFPDist_apply, fpL1Dist_apply]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B) fun _ _ _ ↦ abs_nonneg _

/-- Over `Finset.univ`, `twoStageFPDist Finset.univ x xInt` coincides with `fpL1Dist x xInt`. -/
lemma twoStageFPDist_univ [Fintype ι₁] (x xInt : ι₁ → ℝ) :
    twoStageFPDist Finset.univ x xInt = fpL1Dist x xInt := rfl

end TwoStageFP

/-! ### 3. Nearest-integer rounding, Fischetti–Glover–Lodi monotonicity, and disturbance -/

section RoundingAndMonotonicity

/-- Nearest-integer rounding `⌊r + 1 / 2⌋` breaking half-integer ties upward. -/
noncomputable def roundNearestInt (r : ℝ) : ℤ :=
  ⌊r + 1 / 2⌋

/-- Definitional equality for `roundNearestInt`. -/
lemma roundNearestInt_def (r : ℝ) : roundNearestInt r = ⌊r + 1 / 2⌋ := rfl

/-- Evaluation formula for `roundNearestInt`. -/
@[simp, grind =]
lemma roundNearestInt_apply (r : ℝ) : roundNearestInt r = ⌊r + 1 / 2⌋ := rfl

/-- Rounding an integer cast `(z : ℝ)` recovers `z`. -/
lemma roundNearestInt_intCast (z : ℤ) : roundNearestInt (z : ℝ) = z := by
  rw [roundNearestInt_apply, Int.floor_eq_iff]
  norm_num

/-- Every real number `r` lies within `1 / 2` of `roundNearestInt r`. -/
theorem abs_sub_roundNearestInt_le_half (r : ℝ) :
    |r - (roundNearestInt r : ℝ)| ≤ 1 / 2 := by
  rw [roundNearestInt_apply, abs_le]
  have hlo : (⌊r + 1 / 2⌋ : ℝ) ≤ r + 1 / 2 := Int.floor_le _
  have hhi : r + 1 / 2 < (⌊r + 1 / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  exact ⟨by linarith, by linarith⟩

/-- `roundNearestInt r` minimizes the distance `|r - (z : ℝ)|` over all integers `z : ℤ`. -/
theorem abs_sub_roundNearestInt_le (r : ℝ) (z : ℤ) :
    |r - (roundNearestInt r : ℝ)| ≤ |r - (z : ℝ)| := by
  have hhalf := abs_sub_roundNearestInt_le_half r
  rcases lt_or_ge z (roundNearestInt r) with hlt | hge
  · have hle : z + 1 ≤ roundNearestInt r := hlt
    have hcast : (z : ℝ) + 1 ≤ (roundNearestInt r : ℝ) := by exact_mod_cast hle
    have hfl : (roundNearestInt r : ℝ) ≤ r + 1 / 2 := by
      rw [roundNearestInt_apply]; exact Int.floor_le _
    have hpos : 1 / 2 ≤ r - (z : ℝ) := by linarith
    exact hhalf.trans (hpos.trans (le_abs_self _))
  · rcases eq_or_lt_of_le hge with rfl | hgt
    · exact le_rfl
    · have hle : roundNearestInt r + 1 ≤ z := hgt
      have hcast : (roundNearestInt r : ℝ) + 1 ≤ (z : ℝ) := by exact_mod_cast hle
      have hfl : r + 1 / 2 < (roundNearestInt r : ℝ) + 1 := by
        rw [roundNearestInt_apply]; exact Int.lt_floor_add_one _
      have hpos : 1 / 2 ≤ (z : ℝ) - r := by linarith
      exact hhalf.trans (hpos.trans (abs_sub_comm r (z : ℝ) ▸ le_abs_self _))

/-- Coordinatewise nearest-integer rounding `fun i ↦ (roundNearestInt (x i) : ℝ)`. -/
noncomputable def roundNearestVec {ι₁ : Type*} (x : ι₁ → ℝ) : ι₁ → ℝ :=
  fun i ↦ (roundNearestInt (x i) : ℝ)

/-- Definitional equality for `roundNearestVec`. -/
lemma roundNearestVec_def {ι₁ : Type*} (x : ι₁ → ℝ) :
    roundNearestVec x = fun i ↦ (roundNearestInt (x i) : ℝ) := rfl

/-- Coordinatewise evaluation of `roundNearestVec x`. -/
@[simp, grind =]
lemma roundNearestVec_apply {ι₁ : Type*} (x : ι₁ → ℝ) (i : ι₁) :
    roundNearestVec x i = (roundNearestInt (x i) : ℝ) := rfl

/-- `roundNearestVec x` always lies in `intPoints ι₁`. -/
theorem roundNearestVec_mem_intPoints {ι₁ : Type*} (x : ι₁ → ℝ) :
    roundNearestVec x ∈ intPoints ι₁ :=
  mem_intPoints_iff.mpr fun i ↦ ⟨roundNearestInt (x i), rfl⟩

/-- Nearest-integer rounding fixes every integer vector `x ∈ intPoints ι₁`. -/
theorem roundNearestVec_eq_self_of_mem_intPoints {ι₁ : Type*} {x : ι₁ → ℝ}
    (hx : x ∈ intPoints ι₁) : roundNearestVec x = x := by
  ext i
  obtain ⟨z, hz⟩ := mem_intPoints_iff.mp hx i
  rw [roundNearestVec_apply, ← hz, roundNearestInt_intCast]

/-- `roundNearestVec x` minimizes `fpL1Dist x ·` over all integer vectors `xInt ∈ intPoints ι₁`. -/
theorem fpL1Dist_roundNearestVec_le {ι₁ : Type*} [Fintype ι₁]
    (x : ι₁ → ℝ) {xInt : ι₁ → ℝ} (hxInt : xInt ∈ intPoints ι₁) :
    fpL1Dist x (roundNearestVec x) ≤ fpL1Dist x xInt := by
  rw [fpL1Dist_apply, fpL1Dist_apply]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  obtain ⟨z, hz⟩ := mem_intPoints_iff.mp hxInt i
  rw [roundNearestVec_apply, ← hz]
  exact abs_sub_roundNearestInt_le (x i) z

/-- Rounding distance is always bounded by `(Fintype.card ι₁ : ℝ) / 2`. -/
theorem fpL1Dist_roundNearestVec_le_half_card {ι₁ : Type*} [Fintype ι₁] (x : ι₁ → ℝ) :
    fpL1Dist x (roundNearestVec x) ≤ (Fintype.card ι₁ : ℝ) / 2 := by
  rw [fpL1Dist_apply]
  calc ∑ i : ι₁, |x i - roundNearestVec x i|
    _ ≤ ∑ _i : ι₁, (1 / 2 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ abs_sub_roundNearestInt_le_half (x i)
    _ = (Fintype.card ι₁ : ℝ) / 2 := by simp [div_eq_mul_inv]

/-- **One-step Fischetti–Glover–Lodi monotonicity.** If `(x, y)` is LP-feasible,
`xInt ∈ intPoints ι₁`, and `x'` minimizes `fpL1Dist · (roundNearestVec x)` among LP-feasible
points of `P`, then `fpL1Dist x' (roundNearestVec x) ≤ fpL1Dist x xInt`. -/
theorem fpL1Dist_next_le_of_isMin_projection {κ ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {P : MixedIntegerLinearProgram κ ι₁ ι₂} {x xInt x' : ι₁ → ℝ} {y : ι₂ → ℝ}
    (hlp : P.IsLPFeasible x y) (hxInt : xInt ∈ intPoints ι₁)
    (hmin : ∀ u v, P.IsLPFeasible u v →
      fpL1Dist x' (roundNearestVec x) ≤ fpL1Dist u (roundNearestVec x)) :
    fpL1Dist x' (roundNearestVec x) ≤ fpL1Dist x xInt :=
  (hmin x y hlp).trans (fpL1Dist_roundNearestVec_le x hxInt)

/-- **Fischetti–Glover–Lodi monotone convergence.** Along any Feasibility Pump trajectory with
exact nearest-integer rounding and $L_1$-optimal LP projections, the sequence
`n ↦ fpL1Dist (x n) (xInt n)` is antitone, nonnegative, and converges to its infimum. -/
theorem antitone_and_tendsto_of_fpTrajectory {κ ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {P : MixedIntegerLinearProgram κ ι₁ ι₂}
    {x : ℕ → ι₁ → ℝ} {y : ℕ → ι₂ → ℝ} {xInt : ℕ → ι₁ → ℝ}
    (htraj : ∀ n, P.IsLPFeasible (x n) (y n) ∧ xInt n ∈ intPoints ι₁ ∧
      xInt (n + 1) = roundNearestVec (x n) ∧
      ∀ u v, P.IsLPFeasible u v →
        fpL1Dist (x (n + 1)) (xInt (n + 1)) ≤ fpL1Dist u (xInt (n + 1))) :
    Antitone (fun n ↦ fpL1Dist (x n) (xInt n)) ∧
      (∀ n, 0 ≤ fpL1Dist (x n) (xInt n)) ∧
      Filter.Tendsto (fun n ↦ fpL1Dist (x n) (xInt n)) Filter.atTop
        (nhds (⨅ n, fpL1Dist (x n) (xInt n))) := by
  have hanti : Antitone (fun n ↦ fpL1Dist (x n) (xInt n)) := by
    refine antitone_nat_of_succ_le fun n ↦ ?_
    obtain ⟨hlp, hxInt, hround, hmin⟩ := htraj n
    rw [hround] at hmin ⊢
    exact fpL1Dist_next_le_of_isMin_projection hlp hxInt hmin
  have hnn : ∀ n, 0 ≤ fpL1Dist (x n) (xInt n) := fun n ↦ fpL1Dist_nonneg _ _
  have hbdd : BddBelow (Set.range fun n ↦ fpL1Dist (x n) (xInt n)) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact hnn n⟩
  exact ⟨hanti, hnn, tendsto_atTop_ciInf hanti hbdd⟩

end RoundingAndMonotonicity

section PropagatedDisturbance

private noncomputable def cycleEscapeMILP : MixedIntegerLinearProgram (Fin 2) (Fin 2) (Fin 0) where
  c := ![1, 1]
  d := ![]
  A := Matrix.of ![![2, 2], ![-2, -2]]
  B := Matrix.of fun _ j ↦ Fin.elim0 j
  g := ![3, -1]
  lInt := ![0, 0]
  uInt := ![1, 1]
  lCont := ![]
  uCont := ![]

private lemma cycleEscapeMILP_isLPFeasible_iff {x : Fin 2 → ℝ} {y : Fin 0 → ℝ} :
    cycleEscapeMILP.IsLPFeasible x y ↔
      0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 ∧
        2 * x 0 + 2 * x 1 ≤ 3 ∧ -2 * x 0 - 2 * x 1 ≤ -1 := by
  have hfin2 (Q : Fin 2 → Prop) : (∀ i, Q i) ↔ Q 0 ∧ Q 1 :=
    ⟨fun h ↦ ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ i ↦ by fin_cases i <;> assumption⟩
  have hfin0 (Q : Fin 0 → Prop) : (∀ j, Q j) ↔ True :=
    ⟨fun _ ↦ trivial, fun _ j ↦ Fin.elim0 j⟩
  simp only [MixedIntegerLinearProgram.isLPFeasible_iff, Set.mem_Icc, Pi.le_def, hfin2, hfin0,
    MixedIntegerLinearProgram.constraintLHS_apply, cycleEscapeMILP, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Fin.sum_univ_zero, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, add_zero]
  constructor
  · rintro ⟨⟨⟨hx0l, hx1l⟩, hx0u, hx1u⟩, -, h0, h1⟩
    exact ⟨hx0l, hx0u, hx1l, hx1u, by linarith, by linarith⟩
  · rintro ⟨hx0l, hx0u, hx1l, hx1u, h0, h1⟩
    exact ⟨⟨⟨hx0l, hx1l⟩, hx0u, hx1u⟩, ⟨trivial, trivial⟩, by linarith, by linarith⟩

private lemma cycleEscape_minActivity (l u : Fin 2 ⊕ Fin 0 → ℝ) (k : Fin 2) :
    minActivity cycleEscapeMILP.combinedMatrix l u k =
      if k = 0 then 2 * l (Sum.inl 0) + 2 * l (Sum.inl 1)
      else -2 * u (Sum.inl 0) - 2 * u (Sum.inl 1) := by
  fin_cases k <;>
    simp only [minActivity_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_zero,
      MixedIntegerLinearProgram.combinedMatrix_inl, cycleEscapeMILP, Matrix.of_apply,
      Fin.isValue, add_zero] <;>
    split_ifs <;> norm_num <;> ring

private lemma cycleEscape_A (k i : Fin 2) :
    cycleEscapeMILP.A k i = (![![2, 2], ![-2, -2]] : Fin 2 → Fin 2 → ℝ) k i := rfl

private lemma cycleEscape_g0 : cycleEscapeMILP.g 0 = 3 := rfl
private lemma cycleEscape_g1 : cycleEscapeMILP.g 1 = -1 := rfl
private lemma cycleEscape_lInt (i : Fin 2) : cycleEscapeMILP.lInt i = 0 := by fin_cases i <;> rfl
private lemma cycleEscape_uInt (i : Fin 2) : cycleEscapeMILP.uInt i = 1 := by fin_cases i <;> rfl

/-- **Cycle escape via constraint-propagated rounding.** On an explicit 2-variable, 2-constraint
pure integer program over `[0, 1]²`, `roundNearestVec` stalls in a non-zero $L_1$-distance fixed
point `(![1 / 4, 1 / 4], ![0, 0])` (`fpL1Dist = 1 / 2`), whereas fixing `x₀ = roundNearestInt (x 0)`
and running Savelsbergh integer bound propagation tightens `x₁` to `1`, escaping directly to the
MILP-feasible solution `(![0, 1], ![])`. -/
theorem exists_propagatedRounding_escapes_cycle_to_milp :
    ∃ (P : MixedIntegerLinearProgram (Fin 2) (Fin 2) (Fin 0))
      (x xInt xProp : Fin 2 → ℝ) (y : Fin 0 → ℝ),
      P.IsLPFeasible x y ∧
      xInt ∈ intPoints (Fin 2) ∧
      (∀ u v, P.IsLPFeasible u v → fpL1Dist x xInt ≤ fpL1Dist u xInt) ∧
      0 < fpL1Dist x xInt ∧
      roundNearestVec x = xInt ∧
      let lFix := coordUpdate P.combinedLower (Sum.inl 0) (roundNearestInt (x 0) : ℝ)
      let uFix := coordUpdate P.combinedUpper (Sum.inl 0) (roundNearestInt (x 0) : ℝ)
      xProp 0 = (roundNearestInt (x 0) : ℝ) ∧
      xProp 1 = tightenIntLower P.combinedMatrix P.g (Set.range Sum.inl) lFix uFix (Sum.inl 1) ∧
      xProp 1 = tightenIntUpper P.combinedMatrix P.g (Set.range Sum.inl) lFix uFix (Sum.inl 1) ∧
      xProp ≠ xInt ∧
      P.IsMILPFeasible xProp y := by
  let x : Fin 2 → ℝ := ![1 / 4, 1 / 4]
  let xInt : Fin 2 → ℝ := ![0, 0]
  let xProp : Fin 2 → ℝ := ![0, 1]
  let y : Fin 0 → ℝ := ![]
  have hlp : cycleEscapeMILP.IsLPFeasible x y := by
    rw [cycleEscapeMILP_isLPFeasible_iff]; norm_num [x]
  have hxInt : xInt ∈ intPoints (Fin 2) :=
    mem_intPoints_iff.mpr fun i ↦ ⟨0, by fin_cases i <;> simp [xInt]⟩
  have hmin : ∀ u v, cycleEscapeMILP.IsLPFeasible u v →
      fpL1Dist x xInt ≤ fpL1Dist u xInt := by
    intro u v huv
    obtain ⟨hu0l, -, hu1l, -, -, hrow1⟩ := cycleEscapeMILP_isLPFeasible_iff.mp huv
    simp only [fpL1Dist_apply, Fin.sum_univ_two, Fin.isValue, x, xInt, Matrix.cons_val_zero,
      Matrix.cons_val_one, sub_zero]
    rw [abs_of_nonneg hu0l, abs_of_nonneg hu1l]
    norm_num
    linarith
  have hpos : 0 < fpL1Dist x xInt := by
    simp only [fpL1Dist_apply, Fin.sum_univ_two, x, xInt]; norm_num
  have hr0 : roundNearestInt (x 0) = 0 := by
    rw [roundNearestInt_apply, Int.floor_eq_iff]; norm_num [x]
  have hround : roundNearestVec x = xInt := by
    have hfl : ⌊(1 / 4 : ℝ) + 1 / 2⌋ = 0 := Int.floor_eq_iff.mpr (by norm_num)
    ext i
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      · rw [roundNearestVec_apply, roundNearestInt_apply]
        dsimp [x, xInt]
        rw [hfl]
        simp
  let lFix := coordUpdate cycleEscapeMILP.combinedLower (Sum.inl 0) (roundNearestInt (x 0) : ℝ)
  let uFix := coordUpdate cycleEscapeMILP.combinedUpper (Sum.inl 0) (roundNearestInt (x 0) : ℝ)
  have hl0 : lFix (Sum.inl 0) = 0 := by simp only [lFix, coordUpdate_same, hr0, Int.cast_zero]
  have hl1 : lFix (Sum.inl 1) = 0 := by
    simp [lFix, coordUpdate_of_ne, MixedIntegerLinearProgram.combinedLower_inl, cycleEscape_lInt]
  have hu0 : uFix (Sum.inl 0) = 0 := by simp only [uFix, coordUpdate_same, hr0, Int.cast_zero]
  have hu1 : uFix (Sum.inl 1) = 1 := by
    simp [uFix, coordUpdate_of_ne, MixedIntegerLinearProgram.combinedUpper_inl, cycleEscape_uInt]
  have hcand1 : impliedLowerCand cycleEscapeMILP.combinedMatrix cycleEscapeMILP.g
      lFix uFix 1 (Sum.inl 1) = 1 / 2 := by
    rw [impliedLowerCand_apply, cycleEscape_g1, cycleEscape_minActivity, hl0, hl1, hu0, hu1,
      MixedIntegerLinearProgram.combinedMatrix_inl, cycleEscape_A]
    norm_num
  have htl : tightenLower cycleEscapeMILP.combinedMatrix cycleEscapeMILP.g lFix uFix (Sum.inl 1) =
      1 / 2 := by
    refine le_antisymm (tightenLower_le_iff.mpr ⟨by rw [hl1]; norm_num, fun k hk ↦ ?_⟩) ?_
    · rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
      · rw [MixedIntegerLinearProgram.combinedMatrix_inl, cycleEscape_A] at hk; norm_num at hk
      · exact hcand1.le
    · rw [← hcand1]
      exact impliedLowerCand_le_tightenLower _ _ _ _
        (by rw [MixedIntegerLinearProgram.combinedMatrix_inl, cycleEscape_A]; norm_num)
  have hucand0 : impliedUpperCand cycleEscapeMILP.combinedMatrix cycleEscapeMILP.g
      lFix uFix 0 (Sum.inl 1) = 3 / 2 := by
    rw [impliedUpperCand_apply, cycleEscape_g0, cycleEscape_minActivity, hl0, hl1, hu0, hu1,
      MixedIntegerLinearProgram.combinedMatrix_inl, cycleEscape_A]
    norm_num
  have htu : tightenUpper cycleEscapeMILP.combinedMatrix cycleEscapeMILP.g lFix uFix (Sum.inl 1) =
      1 := by
    refine le_antisymm ((tightenUpper_le _ _ _ _ (Sum.inl 1)).trans (by rw [hu1]))
      (le_tightenUpper_iff.mpr ⟨by rw [hu1], fun k hk ↦ ?_⟩)
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · rw [hucand0]; norm_num
    · rw [MixedIntegerLinearProgram.combinedMatrix_inl, cycleEscape_A] at hk; norm_num at hk
  have htil : tightenIntLower cycleEscapeMILP.combinedMatrix cycleEscapeMILP.g (Set.range Sum.inl)
      lFix uFix (Sum.inl 1) = 1 := by
    classical
    rw [tightenIntLower_apply, ite_eq_left_of_eq_true _ _ (eq_true (Set.mem_range_self 1)), htl]
    norm_num [show ⌈(1 / 2 : ℝ)⌉ = 1 from Int.ceil_eq_iff.mpr (by norm_num)]
  have htiu : tightenIntUpper cycleEscapeMILP.combinedMatrix cycleEscapeMILP.g (Set.range Sum.inl)
      lFix uFix (Sum.inl 1) = 1 := by
    classical
    rw [tightenIntUpper_apply, ite_eq_left_of_eq_true _ _ (eq_true (Set.mem_range_self 1)), htu]
    norm_num
  have hxProp_milp : cycleEscapeMILP.IsMILPFeasible xProp y := by
    refine (MixedIntegerLinearProgram.isMILPFeasible_iff).mpr
      ⟨mem_intPoints_iff.mpr fun i ↦ ?_, cycleEscapeMILP_isLPFeasible_iff.mpr ?_⟩
    · fin_cases i
      · exact ⟨0, by simp [xProp]⟩
      · exact ⟨1, by simp [xProp]⟩
    · norm_num [xProp]
  have hxProp0 : xProp 0 = (roundNearestInt (x 0) : ℝ) := by
    rw [hr0]; simp [xProp]
  have hxProp1_l : xProp 1 =
      tightenIntLower cycleEscapeMILP.combinedMatrix cycleEscapeMILP.g (Set.range Sum.inl)
        lFix uFix (Sum.inl 1) := by
    rw [htil]; simp [xProp]
  have hxProp1_u : xProp 1 =
      tightenIntUpper cycleEscapeMILP.combinedMatrix cycleEscapeMILP.g (Set.range Sum.inl)
        lFix uFix (Sum.inl 1) := by
    rw [htiu]; simp [xProp]
  refine ⟨cycleEscapeMILP, x, xInt, xProp, y, hlp, hxInt, hmin, hpos, hround, hxProp0, hxProp1_l,
    hxProp1_u, ?_, hxProp_milp⟩
  intro h
  have h1 := congrFun h 1
  norm_num [xProp, xInt] at h1

private noncomputable def disturbMILP : MixedIntegerLinearProgram (Fin 2) (Fin 2) (Fin 1) where
  c := ![1, 1]
  d := ![0]
  A := Matrix.of ![![-2, -2], ![0, 4]]
  B := Matrix.of ![![1], ![-1]]
  g := ![-1, 1]
  lInt := ![0, 0]
  uInt := ![2, 2]
  lCont := ![0]
  uCont := ![3]

private lemma disturbMILP_isLPFeasible_iff {x : Fin 2 → ℝ} {y : Fin 1 → ℝ} :
    disturbMILP.IsLPFeasible x y ↔
      0 ≤ x 0 ∧ x 0 ≤ 2 ∧ 0 ≤ x 1 ∧ x 1 ≤ 2 ∧ 0 ≤ y 0 ∧ y 0 ≤ 3 ∧
        -2 * x 0 - 2 * x 1 + y 0 ≤ -1 ∧ 4 * x 1 - y 0 ≤ 1 := by
  have hfin2 (Q : Fin 2 → Prop) : (∀ i, Q i) ↔ Q 0 ∧ Q 1 :=
    ⟨fun h ↦ ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ i ↦ by fin_cases i <;> assumption⟩
  have hfin1 (Q : Fin 1 → Prop) : (∀ j, Q j) ↔ Q 0 :=
    ⟨fun h ↦ h 0, fun h0 j ↦ by fin_cases j; exact h0⟩
  simp only [MixedIntegerLinearProgram.isLPFeasible_iff, Set.mem_Icc, Pi.le_def, hfin2, hfin1,
    MixedIntegerLinearProgram.constraintLHS_apply, disturbMILP, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Fin.sum_univ_one, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  constructor
  · rintro ⟨⟨⟨hx0l, hx1l⟩, hx0u, hx1u⟩, ⟨hy0l, hy0u⟩, h0, h1⟩
    exact ⟨hx0l, hx0u, hx1l, hx1u, hy0l, hy0u, by linarith, by linarith⟩
  · rintro ⟨hx0l, hx0u, hx1l, hx1u, hy0l, hy0u, h0, h1⟩
    exact ⟨⟨⟨hx0l, hx1l⟩, hx0u, hx1u⟩, ⟨hy0l, hy0u⟩, by linarith, by linarith⟩

private lemma disturb_A (k i : Fin 2) :
    disturbMILP.A k i = (![![-2, -2], ![0, 4]] : Fin 2 → Fin 2 → ℝ) k i := rfl
private lemma disturb_B (k : Fin 2) (j : Fin 1) :
    disturbMILP.B k j = (![![1], ![-1]] : Fin 2 → Fin 1 → ℝ) k j := rfl
private lemma disturb_g0 : disturbMILP.g 0 = -1 := rfl
private lemma disturb_g1 : disturbMILP.g 1 = 1 := rfl
private lemma disturb_lInt (i : Fin 2) : disturbMILP.lInt i = 0 := by fin_cases i <;> rfl
private lemma disturb_uInt (i : Fin 2) : disturbMILP.uInt i = 2 := by fin_cases i <;> rfl
private lemma disturb_lCont (j : Fin 1) : disturbMILP.lCont j = 0 := by fin_cases j; rfl
private lemma disturb_uCont (j : Fin 1) : disturbMILP.uCont j = 3 := by fin_cases j; rfl

private lemma disturb_minActivity0 (l u : Fin 2 ⊕ Fin 1 → ℝ) :
    minActivity disturbMILP.combinedMatrix l u 0 =
      -2 * u (Sum.inl 0) - 2 * u (Sum.inl 1) + l (Sum.inr 0) := by
  simp only [minActivity_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_one,
    MixedIntegerLinearProgram.combinedMatrix_inl, MixedIntegerLinearProgram.combinedMatrix_inr,
    disturb_A, disturb_B, Fin.isValue]
  norm_num; ring

private lemma disturb_minActivity1 (l u : Fin 2 ⊕ Fin 1 → ℝ) :
    minActivity disturbMILP.combinedMatrix l u 1 = 4 * l (Sum.inl 1) - u (Sum.inr 0) := by
  simp only [minActivity_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_one,
    MixedIntegerLinearProgram.combinedMatrix_inl, MixedIntegerLinearProgram.combinedMatrix_inr,
    disturb_A, disturb_B, Fin.isValue]
  norm_num; ring

/-- **Propagated-rounding disturbance of FP monotonicity.** On an explicit MILP-feasible
2-integer, 1-continuous program, standard nearest-integer rounding stalls in a positive-distance
fixed point `(x, xInt)` (`fpL1Dist = 1 / 2`), while fixing `x₀` to `roundNearestInt (x 0)` and
applying Savelsbergh integer bound propagation produces an integer vector `xProp ≠ xInt` whose
$L_1$ distance to *every* LP-feasible point strictly exceeds `fpL1Dist x xInt`
(`1 ≤ fpL1Dist u xProp`), strictly disturbing Fischetti–Glover–Lodi monotonicity. -/
theorem exists_propagatedRounding_increases_fpL1Dist_and_escapes_cycle :
    ∃ (P : MixedIntegerLinearProgram (Fin 2) (Fin 2) (Fin 1))
      (x xInt xProp : Fin 2 → ℝ) (y : Fin 1 → ℝ),
      (∃ xOpt yOpt, P.IsMILPFeasible xOpt yOpt) ∧
      P.IsLPFeasible x y ∧
      xInt ∈ intPoints (Fin 2) ∧
      (∀ u v, P.IsLPFeasible u v → fpL1Dist x xInt ≤ fpL1Dist u xInt) ∧
      0 < fpL1Dist x xInt ∧
      roundNearestVec x = xInt ∧
      let lFix := coordUpdate P.combinedLower (Sum.inl 0) (roundNearestInt (x 0) : ℝ)
      let uFix := coordUpdate P.combinedUpper (Sum.inl 0) (roundNearestInt (x 0) : ℝ)
      xProp ∈ intPoints (Fin 2) ∧
      xProp 0 = (roundNearestInt (x 0) : ℝ) ∧
      xProp 1 = tightenIntLower P.combinedMatrix P.g (Set.range Sum.inl) lFix uFix (Sum.inl 1) ∧
      xProp 1 = tightenIntUpper P.combinedMatrix P.g (Set.range Sum.inl) lFix uFix (Sum.inl 1) ∧
      xProp ≠ xInt ∧
      (∀ u v, P.IsLPFeasible u v → fpL1Dist x xInt < fpL1Dist u xProp) := by
  let x : Fin 2 → ℝ := ![1 / 4, 1 / 4]
  let xInt : Fin 2 → ℝ := ![0, 0]
  let xProp : Fin 2 → ℝ := ![0, 1]
  let y : Fin 1 → ℝ := ![0]
  have hopt : disturbMILP.IsMILPFeasible ![1, 1] ![3] := by
    refine (MixedIntegerLinearProgram.isMILPFeasible_iff).mpr
      ⟨mem_intPoints_iff.mpr fun i ↦ ⟨1, by fin_cases i <;> simp⟩,
        disturbMILP_isLPFeasible_iff.mpr (by norm_num)⟩
  have hlp : disturbMILP.IsLPFeasible x y := by
    rw [disturbMILP_isLPFeasible_iff]; norm_num [x, y]
  have hxInt : xInt ∈ intPoints (Fin 2) :=
    mem_intPoints_iff.mpr fun i ↦ ⟨0, by fin_cases i <;> simp [xInt]⟩
  have hxPropInt : xProp ∈ intPoints (Fin 2) :=
    mem_intPoints_iff.mpr fun i ↦ by
      fin_cases i
      · exact ⟨0, by simp [xProp]⟩
      · exact ⟨1, by simp [xProp]⟩
  have hmin : ∀ u v, disturbMILP.IsLPFeasible u v →
      fpL1Dist x xInt ≤ fpL1Dist u xInt := by
    intro u v huv
    obtain ⟨hu0l, -, hu1l, -, hv0l, -, hrow0, -⟩ := disturbMILP_isLPFeasible_iff.mp huv
    simp only [fpL1Dist_apply, Fin.sum_univ_two, Fin.isValue, x, xInt, Matrix.cons_val_zero,
      Matrix.cons_val_one, sub_zero]
    rw [abs_of_nonneg hu0l, abs_of_nonneg hu1l]
    norm_num
    linarith
  have hpos : 0 < fpL1Dist x xInt := by
    simp only [fpL1Dist_apply, Fin.sum_univ_two, x, xInt]; norm_num
  have hr0 : roundNearestInt (x 0) = 0 := by
    rw [roundNearestInt_apply, Int.floor_eq_iff]; norm_num [x]
  have hround : roundNearestVec x = xInt := by
    have hfl : ⌊(1 / 4 : ℝ) + 1 / 2⌋ = 0 := Int.floor_eq_iff.mpr (by norm_num)
    ext i
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      · rw [roundNearestVec_apply, roundNearestInt_apply]
        dsimp [x, xInt]
        rw [hfl]
        simp
  let lFix := coordUpdate disturbMILP.combinedLower (Sum.inl 0) (roundNearestInt (x 0) : ℝ)
  let uFix := coordUpdate disturbMILP.combinedUpper (Sum.inl 0) (roundNearestInt (x 0) : ℝ)
  have hl0 : lFix (Sum.inl 0) = 0 := by simp only [lFix, coordUpdate_same, hr0, Int.cast_zero]
  have hl1 : lFix (Sum.inl 1) = 0 := by
    simp [lFix, coordUpdate_of_ne, MixedIntegerLinearProgram.combinedLower_inl, disturb_lInt]
  have hlc : lFix (Sum.inr 0) = 0 := by
    simp [lFix, coordUpdate_of_ne, MixedIntegerLinearProgram.combinedLower_inr, disturb_lCont]
  have hu0 : uFix (Sum.inl 0) = 0 := by simp only [uFix, coordUpdate_same, hr0, Int.cast_zero]
  have hu1 : uFix (Sum.inl 1) = 2 := by
    simp [uFix, coordUpdate_of_ne, MixedIntegerLinearProgram.combinedUpper_inl, disturb_uInt]
  have huc : uFix (Sum.inr 0) = 3 := by
    simp [uFix, coordUpdate_of_ne, MixedIntegerLinearProgram.combinedUpper_inr, disturb_uCont]
  have hcand0 : impliedLowerCand disturbMILP.combinedMatrix disturbMILP.g
      lFix uFix 0 (Sum.inl 1) = 1 / 2 := by
    rw [impliedLowerCand_apply, disturb_g0, disturb_minActivity0, hlc, hu0, hu1,
      MixedIntegerLinearProgram.combinedMatrix_inl, disturb_A]
    norm_num
  have htl : tightenLower disturbMILP.combinedMatrix disturbMILP.g lFix uFix (Sum.inl 1) =
      1 / 2 := by
    refine le_antisymm (tightenLower_le_iff.mpr ⟨by rw [hl1]; norm_num, fun k hk ↦ ?_⟩) ?_
    · rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
      · exact hcand0.le
      · rw [MixedIntegerLinearProgram.combinedMatrix_inl, disturb_A] at hk; norm_num at hk
    · rw [← hcand0]
      exact impliedLowerCand_le_tightenLower _ _ _ _
        (by rw [MixedIntegerLinearProgram.combinedMatrix_inl, disturb_A]; norm_num)
  have hucand1 : impliedUpperCand disturbMILP.combinedMatrix disturbMILP.g
      lFix uFix 1 (Sum.inl 1) = 1 := by
    rw [impliedUpperCand_apply, disturb_g1, disturb_minActivity1, hl1, huc,
      MixedIntegerLinearProgram.combinedMatrix_inl, disturb_A]
    norm_num
  have htu : tightenUpper disturbMILP.combinedMatrix disturbMILP.g lFix uFix (Sum.inl 1) = 1 := by
    refine le_antisymm ?_ (le_tightenUpper_iff.mpr ⟨by rw [hu1]; norm_num, fun k hk ↦ ?_⟩)
    · rw [← hucand1]
      exact tightenUpper_le_impliedUpperCand _ _ _ _
        (by rw [MixedIntegerLinearProgram.combinedMatrix_inl, disturb_A]; norm_num)
    · rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
      · rw [MixedIntegerLinearProgram.combinedMatrix_inl, disturb_A] at hk; norm_num at hk
      · exact hucand1.ge
  have htil : tightenIntLower disturbMILP.combinedMatrix disturbMILP.g (Set.range Sum.inl)
      lFix uFix (Sum.inl 1) = 1 := by
    classical
    rw [tightenIntLower_apply, ite_eq_left_of_eq_true _ _ (eq_true (Set.mem_range_self 1)), htl]
    norm_num [show ⌈(1 / 2 : ℝ)⌉ = 1 from Int.ceil_eq_iff.mpr (by norm_num)]
  have htiu : tightenIntUpper disturbMILP.combinedMatrix disturbMILP.g (Set.range Sum.inl)
      lFix uFix (Sum.inl 1) = 1 := by
    classical
    rw [tightenIntUpper_apply, ite_eq_left_of_eq_true _ _ (eq_true (Set.mem_range_self 1)), htu]
    norm_num
  have hdist_inc : ∀ u v, disturbMILP.IsLPFeasible u v → fpL1Dist x xInt < fpL1Dist u xProp := by
    intro u v huv
    obtain ⟨hu0l, -, -, -, -, -, hrow0, hrow1⟩ := disturbMILP_isLPFeasible_iff.mp huv
    have hu1_le_u0 : u 1 ≤ u 0 := by linarith
    have hdist0 : fpL1Dist x xInt = 1 / 2 := by
      simp only [fpL1Dist_apply, Fin.sum_univ_two, x, xInt]; norm_num
    have hdist_ge : 1 ≤ fpL1Dist u xProp := by
      simp only [fpL1Dist_apply, Fin.sum_univ_two, Fin.isValue, xProp, Matrix.cons_val_zero,
        Matrix.cons_val_one, sub_zero]
      rw [abs_of_nonneg hu0l]
      rcases le_or_gt (u 1) 1 with hle1 | hgt1
      · rw [abs_of_nonpos (sub_nonpos.mpr hle1)]
        linarith
      · rw [abs_of_pos (sub_pos.mpr hgt1)]
        linarith
    linarith
  have hxProp0 : xProp 0 = (roundNearestInt (x 0) : ℝ) := by
    rw [hr0]; simp [xProp]
  have hxProp1_l : xProp 1 =
      tightenIntLower disturbMILP.combinedMatrix disturbMILP.g (Set.range Sum.inl)
        lFix uFix (Sum.inl 1) := by
    rw [htil]; simp [xProp]
  have hxProp1_u : xProp 1 =
      tightenIntUpper disturbMILP.combinedMatrix disturbMILP.g (Set.range Sum.inl)
        lFix uFix (Sum.inl 1) := by
    rw [htiu]; simp [xProp]
  refine ⟨disturbMILP, x, xInt, xProp, y, ⟨![1, 1], ![3], hopt⟩, hlp, hxInt, hmin, hpos, hround,
    hxPropInt, hxProp0, hxProp1_l, hxProp1_u, ?_, hdist_inc⟩
  intro h
  have h1 := congrFun h 1
  norm_num [xProp, xInt] at h1

end PropagatedDisturbance

/-! ### 4. Cycle detection criterion -/

section CycleDetection

/-- Average projection distance `hist.sum / (hist.length : ℝ)` over the recorded projection
history `hist : List ℝ` (evaluating to `0` when `hist = []`). -/
noncomputable def projHistoryAvg (hist : List ℝ) : ℝ :=
  hist.sum / (hist.length : ℝ)

/-- Definitional equality for `projHistoryAvg`. -/
lemma projHistoryAvg_def (hist : List ℝ) :
    projHistoryAvg hist = hist.sum / (hist.length : ℝ) := rfl

/-- Evaluation formula for `projHistoryAvg hist`. -/
@[simp, grind =]
lemma projHistoryAvg_apply (hist : List ℝ) :
    projHistoryAvg hist = hist.sum / (hist.length : ℝ) := rfl

/-- When all recorded projection distances are nonnegative, `projHistoryAvg hist` is nonnegative. -/
theorem projHistoryAvg_nonneg {hist : List ℝ} (hnn : ∀ d ∈ hist, 0 ≤ d) :
    0 ≤ projHistoryAvg hist :=
  div_nonneg (List.sum_nonneg hnn) (Nat.cast_nonneg _)

/-- On a constant history `List.replicate N d` of positive length `0 < N`, `projHistoryAvg` equals
`d`. -/
theorem projHistoryAvg_replicate {N : ℕ} (hN : 0 < N) (d : ℝ) :
    projHistoryAvg (List.replicate N d) = d := by
  rw [projHistoryAvg_apply, List.sum_replicate, List.length_replicate, nsmul_eq_mul]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [mul_div_cancel_left₀ d hN0]

/-- Cycle detection criterion: `hist` is nonempty and the new projection distance `dNew` fails to
improve upon `projHistoryAvg hist` by more than `10%`, i.e.,
`projHistoryAvg hist - dNew ≤ (1 / 10 : ℝ) * projHistoryAvg hist`. -/
def IsFPCycleDetected (hist : List ℝ) (dNew : ℝ) : Prop :=
  hist ≠ [] ∧ projHistoryAvg hist - dNew ≤ (1 / 10 : ℝ) * projHistoryAvg hist

/-- Definitional equality for `IsFPCycleDetected`. -/
lemma isFPCycleDetected_def (hist : List ℝ) (dNew : ℝ) :
    IsFPCycleDetected hist dNew =
      (hist ≠ [] ∧ projHistoryAvg hist - dNew ≤ (1 / 10 : ℝ) * projHistoryAvg hist) := rfl

/-- Characterization of `IsFPCycleDetected hist dNew`. -/
@[simp, grind =]
lemma isFPCycleDetected_iff {hist : List ℝ} {dNew : ℝ} :
    IsFPCycleDetected hist dNew ↔
      hist ≠ [] ∧ projHistoryAvg hist - dNew ≤ (1 / 10 : ℝ) * projHistoryAvg hist := Iff.rfl

/-- Nine-tenths threshold characterization: `IsFPCycleDetected hist dNew` holds if and only if
`hist ≠ []` and `(9 / 10 : ℝ) * projHistoryAvg hist ≤ dNew`. -/
theorem isFPCycleDetected_iff_nine_tenths {hist : List ℝ} {dNew : ℝ} :
    IsFPCycleDetected hist dNew ↔
      hist ≠ [] ∧ (9 / 10 : ℝ) * projHistoryAvg hist ≤ dNew := by
  rw [isFPCycleDetected_iff]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Any constant nonnegative cycle `List.replicate N d` (`0 < N`, `0 ≤ d`) with `dNew = d` triggers
`IsFPCycleDetected`. -/
theorem isFPCycleDetected_replicate {N : ℕ} (hN : 0 < N) {d : ℝ} (hd : 0 ≤ d) :
    IsFPCycleDetected (List.replicate N d) d := by
  rw [isFPCycleDetected_iff_nine_tenths, projHistoryAvg_replicate hN d]
  exact ⟨by simp [hN.ne'], by linarith⟩

/-- Any strict improvement `dNew < (9 / 10 : ℝ) * projHistoryAvg hist` avoids cycle detection. -/
theorem not_isFPCycleDetected_of_lt {hist : List ℝ} {dNew : ℝ}
    (hlt : dNew < (9 / 10 : ℝ) * projHistoryAvg hist) :
    ¬ IsFPCycleDetected hist dNew := by
  rw [isFPCycleDetected_iff_nine_tenths]
  rintro ⟨_, hle⟩
  exact not_lt_of_ge hle hlt

end CycleDetection

/-! ### 5. Objective cutting-plane improvement and Algorithm 2 (`FusedHeuristic`) synthesis -/

namespace MixedIntegerLinearProgram

section ObjectiveCut

variable {κ ι₁ ι₂ : Type*}

/-- **Objective cutting-plane restriction.** Prepends the linear objective inequality
`c ⬝ᵥ x + d ⬝ᵥ y ≤ cutoff` as constraint `none : Option κ` while keeping all original constraints
under `some k` and the original objective and boxes. -/
def addObjectiveCut (P : MixedIntegerLinearProgram κ ι₁ ι₂) (cutoff : ℝ) :
    MixedIntegerLinearProgram (Option κ) ι₁ ι₂ where
  c := P.c
  d := P.d
  A := Matrix.of fun o i ↦ Option.casesOn o (P.c i) (fun k ↦ P.A k i)
  B := Matrix.of fun o j ↦ Option.casesOn o (P.d j) (fun k ↦ P.B k j)
  g := fun o ↦ Option.casesOn o cutoff P.g
  lInt := P.lInt
  uInt := P.uInt
  lCont := P.lCont
  uCont := P.uCont

/-- Definitional equality for `MixedIntegerLinearProgram.addObjectiveCut`. -/
lemma addObjectiveCut_def (P : MixedIntegerLinearProgram κ ι₁ ι₂) (cutoff : ℝ) :
    P.addObjectiveCut cutoff =
      { c := P.c
        d := P.d
        A := Matrix.of fun o i ↦ Option.casesOn o (P.c i) (fun k ↦ P.A k i)
        B := Matrix.of fun o j ↦ Option.casesOn o (P.d j) (fun k ↦ P.B k j)
        g := fun o ↦ Option.casesOn o cutoff P.g
        lInt := P.lInt
        uInt := P.uInt
        lCont := P.lCont
        uCont := P.uCont } := rfl

/-- Integer objective vector of `P.addObjectiveCut cutoff` equals `P.c`. -/
@[simp, grind =]
lemma addObjectiveCut_c (P : MixedIntegerLinearProgram κ ι₁ ι₂) (cutoff : ℝ) :
    (P.addObjectiveCut cutoff).c = P.c := rfl

/-- Continuous objective vector of `P.addObjectiveCut cutoff` equals `P.d`. -/
@[simp, grind =]
lemma addObjectiveCut_d (P : MixedIntegerLinearProgram κ ι₁ ι₂) (cutoff : ℝ) :
    (P.addObjectiveCut cutoff).d = P.d := rfl

/-- Integer lower bounds of `P.addObjectiveCut cutoff` equal `P.lInt`. -/
@[simp, grind =]
lemma addObjectiveCut_lInt (P : MixedIntegerLinearProgram κ ι₁ ι₂) (cutoff : ℝ) :
    (P.addObjectiveCut cutoff).lInt = P.lInt := rfl

/-- Integer upper bounds of `P.addObjectiveCut cutoff` equal `P.uInt`. -/
@[simp, grind =]
lemma addObjectiveCut_uInt (P : MixedIntegerLinearProgram κ ι₁ ι₂) (cutoff : ℝ) :
    (P.addObjectiveCut cutoff).uInt = P.uInt := rfl

/-- Continuous lower bounds of `P.addObjectiveCut cutoff` equal `P.lCont`. -/
@[simp, grind =]
lemma addObjectiveCut_lCont (P : MixedIntegerLinearProgram κ ι₁ ι₂) (cutoff : ℝ) :
    (P.addObjectiveCut cutoff).lCont = P.lCont := rfl

/-- Continuous upper bounds of `P.addObjectiveCut cutoff` equal `P.uCont`. -/
@[simp, grind =]
lemma addObjectiveCut_uCont (P : MixedIntegerLinearProgram κ ι₁ ι₂) (cutoff : ℝ) :
    (P.addObjectiveCut cutoff).uCont = P.uCont := rfl

/-- Row `none` of `(P.addObjectiveCut cutoff).A` equals `P.c`. -/
@[simp, grind =]
lemma addObjectiveCut_A_none (P : MixedIntegerLinearProgram κ ι₁ ι₂) (cutoff : ℝ) (i : ι₁) :
    (P.addObjectiveCut cutoff).A none i = P.c i := rfl

/-- Row `some k` of `(P.addObjectiveCut cutoff).A` equals `P.A k`. -/
@[simp, grind =]
lemma addObjectiveCut_A_some (P : MixedIntegerLinearProgram κ ι₁ ι₂) (cutoff : ℝ)
    (k : κ) (i : ι₁) :
    (P.addObjectiveCut cutoff).A (some k) i = P.A k i := rfl

/-- Row `none` of `(P.addObjectiveCut cutoff).B` equals `P.d`. -/
@[simp, grind =]
lemma addObjectiveCut_B_none (P : MixedIntegerLinearProgram κ ι₁ ι₂) (cutoff : ℝ) (j : ι₂) :
    (P.addObjectiveCut cutoff).B none j = P.d j := rfl

/-- Row `some k` of `(P.addObjectiveCut cutoff).B` equals `P.B k`. -/
@[simp, grind =]
lemma addObjectiveCut_B_some (P : MixedIntegerLinearProgram κ ι₁ ι₂) (cutoff : ℝ)
    (k : κ) (j : ι₂) :
    (P.addObjectiveCut cutoff).B (some k) j = P.B k j := rfl

/-- Right-hand side of `P.addObjectiveCut cutoff` at `none` equals `cutoff`. -/
@[simp, grind =]
lemma addObjectiveCut_g_none (P : MixedIntegerLinearProgram κ ι₁ ι₂) (cutoff : ℝ) :
    (P.addObjectiveCut cutoff).g none = cutoff := rfl

/-- Right-hand side of `P.addObjectiveCut cutoff` at `some k` equals `P.g k`. -/
@[simp, grind =]
lemma addObjectiveCut_g_some (P : MixedIntegerLinearProgram κ ι₁ ι₂) (cutoff : ℝ) (k : κ) :
    (P.addObjectiveCut cutoff).g (some k) = P.g k := rfl

variable [Fintype ι₁] [Fintype ι₂]

/-- Evaluating the objective on `P.addObjectiveCut cutoff` coincides with `P.obj x y`. -/
@[simp]
theorem addObjectiveCut_obj (P : MixedIntegerLinearProgram κ ι₁ ι₂) (cutoff : ℝ)
    (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    (P.addObjectiveCut cutoff).obj x y = P.obj x y := by
  simp only [obj_apply, addObjectiveCut_c, addObjectiveCut_d]

/-- Constraint `none` of `P.addObjectiveCut cutoff` evaluates `P.obj x y`. -/
@[grind =]
theorem addObjectiveCut_constraintLHS_none (P : MixedIntegerLinearProgram κ ι₁ ι₂) (cutoff : ℝ)
    (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    (P.addObjectiveCut cutoff).constraintLHS x y none = P.obj x y := by
  simp only [constraintLHS_apply, obj_apply, Matrix.mulVec, dotProduct, addObjectiveCut_A_none,
    addObjectiveCut_B_none]

/-- Constraint `some k` of `P.addObjectiveCut cutoff` coincides with `P.constraintLHS x y k`. -/
@[grind =]
theorem addObjectiveCut_constraintLHS_some (P : MixedIntegerLinearProgram κ ι₁ ι₂) (cutoff : ℝ)
    (x : ι₁ → ℝ) (y : ι₂ → ℝ) (k : κ) :
    (P.addObjectiveCut cutoff).constraintLHS x y (some k) = P.constraintLHS x y k := by
  simp only [constraintLHS_apply, Matrix.mulVec, dotProduct, addObjectiveCut_A_some,
    addObjectiveCut_B_some]

/-- LP feasibility for `P.addObjectiveCut cutoff` holds if and only if `(x, y)` is LP-feasible
for `P` and satisfies `P.obj x y ≤ cutoff`. -/
theorem isLPFeasible_addObjectiveCut_iff {P : MixedIntegerLinearProgram κ ι₁ ι₂} {cutoff : ℝ}
    {x : ι₁ → ℝ} {y : ι₂ → ℝ} :
    (P.addObjectiveCut cutoff).IsLPFeasible x y ↔ P.IsLPFeasible x y ∧ P.obj x y ≤ cutoff := by
  simp only [isLPFeasible_iff, addObjectiveCut_lInt, addObjectiveCut_uInt, addObjectiveCut_lCont,
    addObjectiveCut_uCont, Pi.le_def, Option.forall, addObjectiveCut_constraintLHS_none,
    addObjectiveCut_g_none, addObjectiveCut_constraintLHS_some, addObjectiveCut_g_some]
  tauto

/-- MILP feasibility for `P.addObjectiveCut cutoff` holds if and only if `(x, y)` is MILP-feasible
for `P` and satisfies `P.obj x y ≤ cutoff`. -/
theorem isMILPFeasible_addObjectiveCut_iff {P : MixedIntegerLinearProgram κ ι₁ ι₂} {cutoff : ℝ}
    {x : ι₁ → ℝ} {y : ι₂ → ℝ} :
    (P.addObjectiveCut cutoff).IsMILPFeasible x y ↔ P.IsMILPFeasible x y ∧ P.obj x y ≤ cutoff := by
  rw [isMILPFeasible_iff, isLPFeasible_addObjectiveCut_iff, isMILPFeasible_iff]
  tauto

/-- **Strict incumbent and breakthrough improvement.** For `0 < ε`, any MILP-feasible solution
`(x, y)` of `P.addObjectiveCut (P.obj xBest yBest - ε)` is MILP-feasible for `P`, improves the
objective by at least `ε`, and forms an `IsBreakthroughMove`. -/
theorem isMILPFeasible_and_isBreakthroughMove_of_addObjectiveCut
    {P : MixedIntegerLinearProgram κ ι₁ ι₂} {xBest x : ι₁ → ℝ} {yBest y : ι₂ → ℝ} {ε : ℝ}
    (hε : 0 < ε) (hfeas : (P.addObjectiveCut (P.obj xBest yBest - ε)).IsMILPFeasible x y) :
    P.IsMILPFeasible x y ∧ P.obj x y ≤ P.obj xBest yBest - ε ∧
      P.obj x y < P.obj xBest yBest ∧ IsBreakthroughMove P xBest x yBest y := by
  obtain ⟨hmilp, hle⟩ := isMILPFeasible_addObjectiveCut_iff.mp hfeas
  have hlt : P.obj x y < P.obj xBest yBest := by linarith
  exact ⟨hmilp, hle, hlt, (isBreakthroughMove_iff).mpr ⟨hmilp, hlt⟩⟩

/-- Strict primal-gap decrease under objective cutting-plane improvement in the positive regime
`0 < zOpt ≤ P.obj x y`. -/
theorem primalGap_lt_of_addObjectiveCut_of_pos {P : MixedIntegerLinearProgram κ ι₁ ι₂}
    {xBest x : ι₁ → ℝ} {yBest y : ι₂ → ℝ} {ε zOpt : ℝ}
    (hε : 0 < ε) (hzOpt : 0 < zOpt) (hlb : zOpt ≤ P.obj x y)
    (hfeas : (P.addObjectiveCut (P.obj xBest yBest - ε)).IsMILPFeasible x y) :
    primalGap true (P.obj x y) zOpt < primalGap true (P.obj xBest yBest) zOpt :=
  (isMILPFeasible_and_isBreakthroughMove_of_addObjectiveCut hε hfeas).2.2.2.primalGap_lt_of_pos
    hzOpt hlb

/-- Strict primal-gap decrease under objective cutting-plane improvement in the nonpositive regime
`zOpt ≤ P.obj x y` and `P.obj xBest yBest ≤ 0`. -/
theorem primalGap_lt_of_addObjectiveCut_of_nonpos {P : MixedIntegerLinearProgram κ ι₁ ι₂}
    {xBest x : ι₁ → ℝ} {yBest y : ι₂ → ℝ} {ε zOpt : ℝ}
    (hε : 0 < ε) (hlb : zOpt ≤ P.obj x y) (hnp : P.obj xBest yBest ≤ 0)
    (hfeas : (P.addObjectiveCut (P.obj xBest yBest - ε)).IsMILPFeasible x y) :
    primalGap true (P.obj x y) zOpt < primalGap true (P.obj xBest yBest) zOpt :=
  (isMILPFeasible_and_isBreakthroughMove_of_addObjectiveCut hε hfeas).2.2.2.primalGap_lt_of_nonpos
    hlb hnp

end ObjectiveCut

end MixedIntegerLinearProgram

section AnytimeImprovementChain

variable {κ ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]

/-- Iterated `Option` constraint-index family `Option^[t] κ` after `t` objective cutting planes.
-/
abbrev IterOption.{u} (κ : Type u) : ℕ → Type u
  | 0 => κ
  | t + 1 => Option (IterOption κ t)

/-- Base case `IterOption κ 0 = κ`. -/
lemma iterOption_zero (κ : Type*) : IterOption κ 0 = κ := rfl

/-- Step case `IterOption κ (t + 1) = Option (IterOption κ t)`. -/
lemma iterOption_succ (κ : Type*) (t : ℕ) : IterOption κ (t + 1) = Option (IterOption κ t) := rfl

/-- Tower of successively restricted MILP instances `P₀ = P`,
`P_{t+1} = P_t.addObjectiveCut (P.obj (x t) (y t) - ε)`. -/
def objCutTower (P : MixedIntegerLinearProgram κ ι₁ ι₂)
    (x : ℕ → ι₁ → ℝ) (y : ℕ → ι₂ → ℝ) (ε : ℝ) :
    (t : ℕ) → MixedIntegerLinearProgram (IterOption κ t) ι₁ ι₂
  | 0 => P
  | t + 1 => (objCutTower P x y ε t).addObjectiveCut (P.obj (x t) (y t) - ε)

/-- Definitional equality for `objCutTower` at `t = 0`. -/
lemma objCutTower_zero (P : MixedIntegerLinearProgram κ ι₁ ι₂)
    (x : ℕ → ι₁ → ℝ) (y : ℕ → ι₂ → ℝ) (ε : ℝ) :
    objCutTower P x y ε 0 = P := rfl

/-- Definitional equality for `objCutTower` at `t + 1`. -/
lemma objCutTower_succ (P : MixedIntegerLinearProgram κ ι₁ ι₂)
    (x : ℕ → ι₁ → ℝ) (y : ℕ → ι₂ → ℝ) (ε : ℝ) (t : ℕ) :
    objCutTower P x y ε (t + 1) =
      (objCutTower P x y ε t).addObjectiveCut (P.obj (x t) (y t) - ε) := rfl

/-- Every level `objCutTower P x y ε t` preserves the original objective `P.obj`. -/
theorem objCutTower_obj (P : MixedIntegerLinearProgram κ ι₁ ι₂)
    (x : ℕ → ι₁ → ℝ) (y : ℕ → ι₂ → ℝ) (ε : ℝ) (t : ℕ) (u : ι₁ → ℝ) (v : ι₂ → ℝ) :
    (objCutTower P x y ε t).obj u v = P.obj u v := by
  induction t with
  | zero => rfl
  | succ t ih =>
      dsimp only [objCutTower]
      rw [MixedIntegerLinearProgram.addObjectiveCut_obj, ih]

/-- Any MILP-feasible point of `objCutTower P x y ε t` is MILP-feasible for the base problem `P`.
-/
theorem isMILPFeasible_of_objCutTower {P : MixedIntegerLinearProgram κ ι₁ ι₂}
    {x : ℕ → ι₁ → ℝ} {y : ℕ → ι₂ → ℝ} {ε : ℝ} {t : ℕ} {u : ι₁ → ℝ} {v : ι₂ → ℝ}
    (h : (objCutTower P x y ε t).IsMILPFeasible u v) : P.IsMILPFeasible u v := by
  induction t with
  | zero => exact h
  | succ t ih =>
      dsimp only [objCutTower] at h
      rw [MixedIntegerLinearProgram.isMILPFeasible_addObjectiveCut_iff] at h
      exact ih h.1

/-- **Iterated anytime improvement chain.** Across any `K`-step sequence `(x t, y t)` where each
`(x t, y t)` is MILP-feasible in the successively cut problem `objCutTower P x y ε t` (`0 < ε`),
every iterate is MILP-feasible for `P`, every step is an `IsBreakthroughMove`, and
`P.obj (x K) (y K) ≤ P.obj (x 0) (y 0) - (K : ℝ) * ε`. -/
theorem anytime_objCut_chain {P : MixedIntegerLinearProgram κ ι₁ ι₂}
    {x : ℕ → ι₁ → ℝ} {y : ℕ → ι₂ → ℝ} {ε : ℝ} (hε : 0 < ε) (K : ℕ)
    (hchain : ∀ t ≤ K, (objCutTower P x y ε t).IsMILPFeasible (x t) (y t)) :
    (∀ t ≤ K, P.IsMILPFeasible (x t) (y t)) ∧
      (∀ t < K, IsBreakthroughMove P (x t) (x (t + 1)) (y t) (y (t + 1))) ∧
      P.obj (x K) (y K) ≤ P.obj (x 0) (y 0) - (K : ℝ) * ε := by
  have hfeas : ∀ t ≤ K, P.IsMILPFeasible (x t) (y t) :=
    fun t ht ↦ isMILPFeasible_of_objCutTower (hchain t ht)
  have hstep : ∀ t < K, P.obj (x (t + 1)) (y (t + 1)) ≤ P.obj (x t) (y t) - ε := by
    intro t ht
    have hnext := hchain (t + 1) ht
    dsimp only [objCutTower] at hnext
    rw [MixedIntegerLinearProgram.isMILPFeasible_addObjectiveCut_iff,
      objCutTower_obj] at hnext
    exact hnext.2
  have hbt : ∀ t < K, IsBreakthroughMove P (x t) (x (t + 1)) (y t) (y (t + 1)) := by
    intro t ht
    refine (isBreakthroughMove_iff).mpr ⟨hfeas (t + 1) ht, ?_⟩
    linarith [hstep t ht]
  have hdrop : ∀ m ≤ K, P.obj (x m) (y m) ≤ P.obj (x 0) (y 0) - (m : ℝ) * ε := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
        have hlt : m < K := hm
        have ihm := ih (Nat.le_of_lt hlt)
        have hsm := hstep m hlt
        push_cast
        linarith
  exact ⟨hfeas, hbt, hdrop K le_rfl⟩

end AnytimeImprovementChain

/-! ### 6. End-to-end Algorithm 2 (`FusedHeuristic`) synthesis on `benchmarkMILP` -/

section BenchmarkFusedHeuristic

private lemma bm_c (i : Fin 3) : benchmarkMILP.c i = (![-3, -4, -1] : Fin 3 → ℝ) i := by
  fin_cases i <;> rfl
private lemma bm_d (j : Fin 2) : benchmarkMILP.d j = (![3, 1] : Fin 2 → ℝ) j := by
  fin_cases j <;> rfl
private lemma bm_A (k i : Fin 3) :
    benchmarkMILP.A k i = (![![2, 2, 1], ![-2, 1, 2], ![0, 0, 0]] : Fin 3 → Fin 3 → ℝ) k i := rfl
private lemma bm_B (k : Fin 3) (j : Fin 2) :
    benchmarkMILP.B k j = (![![-1, 0], ![0, 0], ![0, 1]] : Fin 3 → Fin 2 → ℝ) k j := rfl
private lemma bm_g : benchmarkMILP.g = ![5, 5, 2] := rfl
private lemma bm_lInt (i : Fin 3) : benchmarkMILP.lInt i = 0 := by fin_cases i <;> rfl
private lemma bm_uInt : benchmarkMILP.uInt = ![1, 2, 4] := rfl
private lemma bm_lCont (j : Fin 2) : benchmarkMILP.lCont j = 0 := by fin_cases j <;> rfl
private lemma bm_uCont (j : Fin 2) : benchmarkMILP.uCont j = 3 := by fin_cases j <;> rfl

/-- **Initial all-zero fallback and Lift Move step on `benchmarkMILP`.** Starting from the
all-zero solution `(0, 0)` (`obj = 0`, `primalGap = 1`), applying an integer Lift Move on `x₀`
produces `x₁ = coordUpdate 0 0 1` (`obj = -3`, `IsBreakthroughMove`), reducing `primalGap` strictly
from `1` to `2 / 3`. -/
theorem benchmarkMILP_fusedHeuristic_lift_step :
    let v := intLiftMoveValue benchmarkMILP.combinedMatrix benchmarkMILP.g
      benchmarkMILP.combinedLower benchmarkMILP.combinedUpper benchmarkMILP.combinedObj
      (Sum.elim (0 : Fin 3 → ℝ) (0 : Fin 2 → ℝ)) (Sum.inl 0)
    benchmarkMILP.IsMILPFeasible 0 0 ∧
      primalGap true (benchmarkMILP.obj 0 0) (-9) = 1 ∧
      benchmarkMILP.IsMILPFeasible (coordUpdate 0 0 v) 0 ∧
      benchmarkMILP.obj (coordUpdate 0 0 v) 0 = -3 ∧
      IsBreakthroughMove benchmarkMILP 0 (coordUpdate 0 0 v) 0 0 ∧
      primalGap true (benchmarkMILP.obj (coordUpdate 0 0 v) 0) (-9) = 2 / 3 ∧
      primalGap true (benchmarkMILP.obj (coordUpdate 0 0 v) 0) (-9) <
        primalGap true (benchmarkMILP.obj 0 0) (-9) := by
  dsimp only
  obtain ⟨-, hfeas1, hobj1, hbt⟩ := benchmarkMILP_liftMove_witness
  have hpg0 : primalGap true (benchmarkMILP.obj 0 0) (-9) = 1 := by
    rw [benchmarkMILP_obj_zero, benchmarkMILP_primalGap_zero]
  have hpg1 : primalGap true (benchmarkMILP.obj (coordUpdate 0 0
      (intLiftMoveValue benchmarkMILP.combinedMatrix benchmarkMILP.g
        benchmarkMILP.combinedLower benchmarkMILP.combinedUpper benchmarkMILP.combinedObj
        (Sum.elim (0 : Fin 3 → ℝ) (0 : Fin 2 → ℝ)) (Sum.inl 0))) 0) (-9) = 2 / 3 := by
    rw [hobj1, primalGap_of_nonneg_mul (by norm_num)]
    norm_num
  refine ⟨benchmarkMILP_isMILPFeasible_zero, hpg0, hfeas1, hobj1, hbt, hpg1, ?_⟩
  rw [hpg0, hpg1]; norm_num

private lemma bm_cut_minActivity (k : Option (Fin 3)) :
    minActivity (benchmarkMILP.addObjectiveCut (-9)).combinedMatrix
      (benchmarkMILP.addObjectiveCut (-9)).combinedLower
      (benchmarkMILP.addObjectiveCut (-9)).combinedUpper k =
      match k with
      | none => -15
      | some 0 => -3
      | some 1 => -2
      | some 2 => 0 := by
  cases k with
  | none =>
      simp only [minActivity_apply, Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_two,
        MixedIntegerLinearProgram.combinedMatrix_inl, MixedIntegerLinearProgram.combinedMatrix_inr,
        MixedIntegerLinearProgram.combinedLower_inl, MixedIntegerLinearProgram.combinedLower_inr,
        MixedIntegerLinearProgram.combinedUpper_inl, MixedIntegerLinearProgram.combinedUpper_inr,
        MixedIntegerLinearProgram.addObjectiveCut_A_none,
        MixedIntegerLinearProgram.addObjectiveCut_B_none,
        MixedIntegerLinearProgram.addObjectiveCut_lInt,
        MixedIntegerLinearProgram.addObjectiveCut_uInt,
        MixedIntegerLinearProgram.addObjectiveCut_lCont,
        MixedIntegerLinearProgram.addObjectiveCut_uCont,
        bm_c, bm_d, bm_lInt, bm_uInt, bm_lCont, bm_uCont, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      norm_num
  | some k =>
      fin_cases k <;>
        simp only [minActivity_apply, Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_two,
          MixedIntegerLinearProgram.combinedMatrix_inl,
          MixedIntegerLinearProgram.combinedMatrix_inr,
          MixedIntegerLinearProgram.combinedLower_inl, MixedIntegerLinearProgram.combinedLower_inr,
          MixedIntegerLinearProgram.combinedUpper_inl, MixedIntegerLinearProgram.combinedUpper_inr,
          MixedIntegerLinearProgram.addObjectiveCut_A_some,
          MixedIntegerLinearProgram.addObjectiveCut_B_some,
          MixedIntegerLinearProgram.addObjectiveCut_lInt,
          MixedIntegerLinearProgram.addObjectiveCut_uInt,
          MixedIntegerLinearProgram.addObjectiveCut_lCont,
          MixedIntegerLinearProgram.addObjectiveCut_uCont,
          bm_A, bm_B, bm_lInt, bm_uInt, bm_lCont, bm_uCont, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val] <;>
        norm_num

/-- **End-to-end objective cutting-plane, bound-propagation, optimality, and termination
verification on `benchmarkMILP`.** Starting from the suboptimal incumbent `(![1, 1, 1], ![0, 0])`
(`obj = -8`, `primalGap = 1 / 9`), adding the integral objective cut
`P₁ := benchmarkMILP.addObjectiveCut (-9)` (`ε = 1`):
1. preserves the global optimum `(![0, 2, 1], ![0, 0])` inside the `intBoundPropStep`-tightened
   box while strictly tightening `x₁` lower bound (`0 < 1`) and `x₂, y₀, y₁` upper bounds, and
   leaving the mixed-integer feasible set invariant;
2. uniquely certifies global MILP optimality (`benchmarkMILP.obj x y = -9`, `primalGap = 0`,
   `IsBreakthroughMove`) for every `P₁.IsMILPFeasible x y`;
3. renders the next objective-cut restriction `P₁.addObjectiveCut (-10)` infeasible
   (`milpFeasibleSet = ∅`), terminating further improvement. -/
theorem benchmarkMILP_fusedHeuristic_objCut_endToEnd :
    let P₁ := benchmarkMILP.addObjectiveCut (benchmarkMILP.obj ![1, 1, 1] ![0, 0] - 1)
    let lu' := intBoundPropStep P₁.combinedMatrix P₁.g (Set.range Sum.inl)
      (P₁.combinedLower, P₁.combinedUpper)
    benchmarkMILP.IsMILPFeasible ![1, 1, 1] ![0, 0] ∧
      primalGap true (benchmarkMILP.obj ![1, 1, 1] ![0, 0]) (-9) = 1 / 9 ∧
      P₁.IsMILPFeasible ![0, 2, 1] ![0, 0] ∧
      P₁.combinedLower (Sum.inl 1) < lu'.1 (Sum.inl 1) ∧
      lu'.2 (Sum.inl 2) < P₁.combinedUpper (Sum.inl 2) ∧
      lu'.2 (Sum.inr 0) < P₁.combinedUpper (Sum.inr 0) ∧
      lu'.2 (Sum.inr 1) < P₁.combinedUpper (Sum.inr 1) ∧
      Sum.elim (![0, 2, 1] : Fin 3 → ℝ) (![0, 0] : Fin 2 → ℝ) ∈ Set.Icc lu'.1 lu'.2 ∧
      (∀ x y, P₁.IsMILPFeasible x y →
        benchmarkMILP.IsMILPFeasible x y ∧
        benchmarkMILP.obj x y = -9 ∧
        primalGap true (benchmarkMILP.obj x y) (-9) = 0 ∧
        IsBreakthroughMove benchmarkMILP ![1, 1, 1] x ![0, 0] y) ∧
      (P₁.addObjectiveCut (-10)).milpFeasibleSet = ∅ := by
  have hsub_obj : benchmarkMILP.obj ![1, 1, 1] ![0, 0] = -8 := benchmarkMILP_obj_subopt
  have hcut_val : benchmarkMILP.obj ![1, 1, 1] ![0, 0] - 1 = -9 := by rw [hsub_obj]; norm_num
  dsimp only
  rw [hcut_val]
  let P₁ := benchmarkMILP.addObjectiveCut (-9)
  have hopt_P₁ : P₁.IsMILPFeasible ![0, 2, 1] ![0, 0] := by
    rw [MixedIntegerLinearProgram.isMILPFeasible_addObjectiveCut_iff, benchmarkMILP_obj_opt]
    exact ⟨benchmarkMILP_isMILPFeasible_opt, le_rfl⟩
  have hx1_lb : (1 / 2 : ℝ) ≤ tightenLower P₁.combinedMatrix P₁.g
      P₁.combinedLower P₁.combinedUpper (Sum.inl 1) := by
    refine le_trans ?_ (impliedLowerCand_le_tightenLower _ _ _ _ (k := (none : Option (Fin 3))) ?_)
    · rw [impliedLowerCand_apply, MixedIntegerLinearProgram.addObjectiveCut_g_none,
        bm_cut_minActivity, MixedIntegerLinearProgram.combinedMatrix_inl,
        MixedIntegerLinearProgram.addObjectiveCut_A_none, bm_c,
        MixedIntegerLinearProgram.combinedUpper_inl,
        MixedIntegerLinearProgram.addObjectiveCut_uInt, bm_uInt]
      norm_num
    · rw [MixedIntegerLinearProgram.combinedMatrix_inl,
        MixedIntegerLinearProgram.addObjectiveCut_A_none, bm_c]
      norm_num
  have hx1_lt : P₁.combinedLower (Sum.inl 1) <
      tightenIntLower P₁.combinedMatrix P₁.g (Set.range Sum.inl)
        P₁.combinedLower P₁.combinedUpper (Sum.inl 1) := by
    classical
    rw [tightenIntLower_apply, ite_eq_left_of_eq_true _ _ (eq_true (Set.mem_range_self 1)),
      MixedIntegerLinearProgram.combinedLower_inl,
      MixedIntegerLinearProgram.addObjectiveCut_lInt, bm_lInt]
    have hceil_half : (1 : ℤ) = ⌈(1 / 2 : ℝ)⌉ := (Int.ceil_eq_iff.mpr (by norm_num)).symm
    have hceil : (1 : ℝ) ≤ (⌈tightenLower P₁.combinedMatrix P₁.g
        P₁.combinedLower P₁.combinedUpper (Sum.inl 1)⌉ : ℝ) := by
      exact_mod_cast hceil_half ▸ Int.ceil_mono hx1_lb
    linarith
  have hx2_ub : tightenUpper P₁.combinedMatrix P₁.g
      P₁.combinedLower P₁.combinedUpper (Sum.inl 2) ≤ 7 / 2 := by
    refine le_trans (tightenUpper_le_impliedUpperCand _ _ _ _ (k := some (1 : Fin 3)) ?_) ?_
    · rw [MixedIntegerLinearProgram.combinedMatrix_inl,
        MixedIntegerLinearProgram.addObjectiveCut_A_some, bm_A]
      norm_num
    · rw [impliedUpperCand_apply, MixedIntegerLinearProgram.addObjectiveCut_g_some, bm_g,
        bm_cut_minActivity, MixedIntegerLinearProgram.combinedMatrix_inl,
        MixedIntegerLinearProgram.addObjectiveCut_A_some, bm_A,
        MixedIntegerLinearProgram.combinedLower_inl,
        MixedIntegerLinearProgram.addObjectiveCut_lInt, bm_lInt]
      norm_num
  have hx2_lt : tightenIntUpper P₁.combinedMatrix P₁.g (Set.range Sum.inl)
      P₁.combinedLower P₁.combinedUpper (Sum.inl 2) < P₁.combinedUpper (Sum.inl 2) := by
    classical
    rw [tightenIntUpper_apply, ite_eq_left_of_eq_true _ _ (eq_true (Set.mem_range_self 2)),
      MixedIntegerLinearProgram.combinedUpper_inl,
      MixedIntegerLinearProgram.addObjectiveCut_uInt, bm_uInt]
    have hfl : ⌊(7 / 2 : ℝ)⌋ = (3 : ℤ) := Int.floor_eq_iff.mpr (by norm_num)
    have hfloor : (⌊tightenUpper P₁.combinedMatrix P₁.g
        P₁.combinedLower P₁.combinedUpper (Sum.inl 2)⌋ : ℝ) ≤ 3 := by
      exact_mod_cast (Int.floor_mono hx2_ub).trans hfl.le
    norm_num at hfloor ⊢
    linarith
  have hy0_lt : tightenIntUpper P₁.combinedMatrix P₁.g (Set.range Sum.inl)
      P₁.combinedLower P₁.combinedUpper (Sum.inr 0) < P₁.combinedUpper (Sum.inr 0) := by
    classical
    have hnot : (Sum.inr 0 : Fin 3 ⊕ Fin 2) ∉ Set.range Sum.inl := by
      rintro ⟨_, h⟩; exact Sum.inl_ne_inr h
    rw [tightenIntUpper_apply, ite_eq_right_of_eq_false _ _ (eq_false hnot),
      MixedIntegerLinearProgram.combinedUpper_inr,
      MixedIntegerLinearProgram.addObjectiveCut_uCont, bm_uCont]
    have hle : tightenUpper P₁.combinedMatrix P₁.g
        P₁.combinedLower P₁.combinedUpper (Sum.inr 0) ≤ 2 := by
      refine le_trans
        (tightenUpper_le_impliedUpperCand _ _ _ _ (k := (none : Option (Fin 3))) ?_) ?_
      · rw [MixedIntegerLinearProgram.combinedMatrix_inr,
          MixedIntegerLinearProgram.addObjectiveCut_B_none, bm_d]
        norm_num
      · rw [impliedUpperCand_apply, MixedIntegerLinearProgram.addObjectiveCut_g_none,
          bm_cut_minActivity, MixedIntegerLinearProgram.combinedMatrix_inr,
          MixedIntegerLinearProgram.addObjectiveCut_B_none, bm_d,
          MixedIntegerLinearProgram.combinedLower_inr,
          MixedIntegerLinearProgram.addObjectiveCut_lCont, bm_lCont]
        norm_num
    linarith
  have hy1_lt : tightenIntUpper P₁.combinedMatrix P₁.g (Set.range Sum.inl)
      P₁.combinedLower P₁.combinedUpper (Sum.inr 1) < P₁.combinedUpper (Sum.inr 1) := by
    classical
    have hnot : (Sum.inr 1 : Fin 3 ⊕ Fin 2) ∉ Set.range Sum.inl := by
      rintro ⟨_, h⟩; exact Sum.inl_ne_inr h
    rw [tightenIntUpper_apply, ite_eq_right_of_eq_false _ _ (eq_false hnot),
      MixedIntegerLinearProgram.combinedUpper_inr,
      MixedIntegerLinearProgram.addObjectiveCut_uCont, bm_uCont]
    have hle : tightenUpper P₁.combinedMatrix P₁.g
        P₁.combinedLower P₁.combinedUpper (Sum.inr 1) ≤ 2 := by
      refine le_trans (tightenUpper_le_impliedUpperCand _ _ _ _ (k := some (2 : Fin 3)) ?_) ?_
      · rw [MixedIntegerLinearProgram.combinedMatrix_inr,
          MixedIntegerLinearProgram.addObjectiveCut_B_some, bm_B]
        norm_num
      · rw [impliedUpperCand_apply, MixedIntegerLinearProgram.addObjectiveCut_g_some, bm_g,
          bm_cut_minActivity, MixedIntegerLinearProgram.combinedMatrix_inr,
          MixedIntegerLinearProgram.addObjectiveCut_B_some, bm_B,
          MixedIntegerLinearProgram.combinedLower_inr,
          MixedIntegerLinearProgram.addObjectiveCut_lCont, bm_lCont]
        norm_num
    linarith
  have hmem_box : Sum.elim (![0, 2, 1] : Fin 3 → ℝ) (![0, 0] : Fin 2 → ℝ) ∈
      Set.Icc (intBoundPropStep P₁.combinedMatrix P₁.g (Set.range Sum.inl)
        (P₁.combinedLower, P₁.combinedUpper)).1
        (intBoundPropStep P₁.combinedMatrix P₁.g (Set.range Sum.inl)
        (P₁.combinedLower, P₁.combinedUpper)).2 := by
    rcases P₁.isMILPFeasible_iff_mem_mixedIntPoints.mp hopt_P₁ with ⟨hmix, hbox, hpoly⟩
    rw [Matrix.mem_halfspacePolyhedron_iff] at hpoly
    rw [intBoundPropStep_apply]
    exact mem_Icc_tightenInt_of_mulVec_le hmix hbox hpoly
  have hcert : ∀ x y, P₁.IsMILPFeasible x y →
      benchmarkMILP.IsMILPFeasible x y ∧ benchmarkMILP.obj x y = -9 ∧
        primalGap true (benchmarkMILP.obj x y) (-9) = 0 ∧
        IsBreakthroughMove benchmarkMILP ![1, 1, 1] x ![0, 0] y := by
    intro x y hxy
    have hge : -9 ≤ benchmarkMILP.obj x y :=
      benchmarkMILP_milp_obj_ge
        (MixedIntegerLinearProgram.isMILPFeasible_addObjectiveCut_iff.mp hxy).1
    have hxy' :
        (benchmarkMILP.addObjectiveCut (benchmarkMILP.obj ![1, 1, 1] ![0, 0] - 1)).IsMILPFeasible
          x y := by
      rwa [hcut_val]
    have hbt := MixedIntegerLinearProgram.isMILPFeasible_and_isBreakthroughMove_of_addObjectiveCut
      (ε := 1) one_pos hxy'
    have hobj_eq : benchmarkMILP.obj x y = -9 := by linarith [hbt.2.1, hge]
    refine ⟨hbt.1, hobj_eq, ?_, hbt.2.2.2⟩
    rw [hobj_eq, primalGap_self]
  have hempty : (P₁.addObjectiveCut (-10)).milpFeasibleSet = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro ⟨x, y⟩ hmem
    rw [MixedIntegerLinearProgram.mem_milpFeasibleSet_iff,
      MixedIntegerLinearProgram.isMILPFeasible_addObjectiveCut_iff,
      MixedIntegerLinearProgram.addObjectiveCut_obj,
      MixedIntegerLinearProgram.isMILPFeasible_addObjectiveCut_iff] at hmem
    have hge := benchmarkMILP_milp_obj_ge hmem.1.1
    linarith [hmem.2, hge]
  refine ⟨benchmarkMILP_isMILPFeasible_subopt, ?_, hopt_P₁, hx1_lt, hx2_lt, hy0_lt, hy1_lt,
    hmem_box, hcert, hempty⟩
  rw [hsub_obj, benchmarkMILP_primalGap_subopt]

end BenchmarkFusedHeuristic

end Optimization
