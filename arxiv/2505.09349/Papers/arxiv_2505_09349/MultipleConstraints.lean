/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ilnura Usmanova and Kfir Yehuda Levy, "Safe Primal-Dual Optimization with a Single Smooth
Constraint", arXiv:2505.09349v1, https://arxiv.org/abs/2505.09349. Original paper copyright
(c) 2025 Ilnura Usmanova and Kfir Yehuda Levy, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.NonsmoothOptimization.RandomizedSmoothing
public import Papers.arxiv_2505_09349.Defs
public import Papers.arxiv_2505_09349.DualProperties

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Extension to Multiple Safety Constraints via Randomized Smoothing

Reduction of finitely many safety constraints `g i x ≤ 0` (`i : ι`) to a single smooth constraint
via pointwise maximum aggregation `maxConstraint g x = sup_i g i x` and randomized ball smoothing
`NonsmoothOptimization.ballSmoothedFun`, together with the conservative safety shift
`conservativeSmoothedConstraint ν L_g g x = smoothedMaxConstraint ν g x + L_g * ν`.

## Main declarations

* `Papers.arxiv_2505_09349.maxConstraint`,
  `Papers.arxiv_2505_09349.maxConstraint_def`,
  `Papers.arxiv_2505_09349.le_maxConstraint`,
  `Papers.arxiv_2505_09349.maxConstraint_le_iff`,
  `Papers.arxiv_2505_09349.exists_eq_maxConstraint`,
  `Papers.arxiv_2505_09349.mem_feasibleSet_maxConstraint_iff`,
  `Papers.arxiv_2505_09349.feasibleSet_maxConstraint_eq_iInter`,
  `Papers.arxiv_2505_09349.feasibleSet_maxConstraint_eq_ineqFeasibleSet`,
  `Papers.arxiv_2505_09349.lipschitzWith_maxConstraint`,
  `Papers.arxiv_2505_09349.hasLipschitzOn_maxConstraint`,
  `Papers.arxiv_2505_09349.continuous_maxConstraint`,
  `Papers.arxiv_2505_09349.convexOn_maxConstraint`:
  pointwise maximum constraint reduction and preservation of feasibility, Lipschitz continuity,
  continuity, and convexity.
* `Papers.arxiv_2505_09349.smoothedMaxConstraint`,
  `Papers.arxiv_2505_09349.conservativeSmoothedConstraint`,
  `Papers.arxiv_2505_09349.abs_smoothedMaxConstraint_sub_le`,
  `Papers.arxiv_2505_09349.lipschitzWith_smoothedMaxConstraint`,
  `Papers.arxiv_2505_09349.lipschitzWith_conservativeSmoothedConstraint`,
  `Papers.arxiv_2505_09349.hasLipschitzOn_conservativeSmoothedConstraint`,
  `Papers.arxiv_2505_09349.convexOn_smoothedMaxConstraint`,
  `Papers.arxiv_2505_09349.convexOn_conservativeSmoothedConstraint`,
  `Papers.arxiv_2505_09349.hasLipschitzGrad_smoothedMaxConstraint`,
  `Papers.arxiv_2505_09349.hasLipschitzGrad_conservativeSmoothedConstraint`:
  randomized ball smoothing of the maximum constraint, uniform `O(ν)` approximation, Lipschitz
  and convexity preservation, and `(√d * L_g / ν)`-smoothness.
* `Papers.arxiv_2505_09349.maxConstraint_le_conservativeSmoothedConstraint`,
  `Papers.arxiv_2505_09349.conservativeSmoothedConstraint_le_add`,
  `Papers.arxiv_2505_09349.forall_le_zero_of_conservativeSmoothedConstraint_nonpos`,
  `Papers.arxiv_2505_09349.feasibleSet_conservativeSmoothedConstraint_subset`,
  `Papers.arxiv_2505_09349.isApproxFeasibleSol_maxConstraint_of_conservativeSmoothedConstraint`,
  `Papers.arxiv_2505_09349.hasSlaterPoint_conservativeSmoothedConstraint`,
  `Papers.arxiv_2505_09349.compl_maxConstraint_le_of_smoothed`,
  `Papers.arxiv_2505_09349.compl_maxConstraint_le_of_smoothed_radius`,
  `Papers.arxiv_2505_09349.smoothed_dual_strongConcavity_modulus_ge`,
  `Papers.arxiv_2505_09349.inv_smoothed_dual_strongConcavity_modulus_le`,
  `Papers.arxiv_2505_09349.strongConvexOn_neg_dualFun_conservativeSmoothedConstraint_Icc`,
  `Papers.arxiv_2505_09349.exists_primal_dual_opt_conservativeSmoothedConstraint`:
  safety transfer, Slater margin transfer, complementarity transfer at `ν = O(ε_c)`, explicit
  `Ω(ε_c)` local dual strong concavity lower bound and `O(1 / ε_c)` curvature-inverse trade-off,
  and primal-dual existence on the smoothed single-constraint reduction.
* `Papers.arxiv_2505_09349.multiple_constraints_planar_witness`:
  concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` with two linear constraints.

## Source correspondence

From `Ilnura Usmanova and Kfir Yehuda Levy, Safe Primal-Dual Optimization with a Single Smooth`
`Constraint, arXiv:2505.09349v1`:

* Section 6 (`main.tex:1424-1439`, Extension to Multiple Safety Constraints):
  `Papers.arxiv_2505_09349.maxConstraint`,
  `Papers.arxiv_2505_09349.smoothedMaxConstraint`,
  `Papers.arxiv_2505_09349.conservativeSmoothedConstraint`,
  `Papers.arxiv_2505_09349.hasLipschitzGrad_smoothedMaxConstraint`,
  `Papers.arxiv_2505_09349.forall_le_zero_of_conservativeSmoothedConstraint_nonpos`,
  `Papers.arxiv_2505_09349.hasSlaterPoint_conservativeSmoothedConstraint`,
  `Papers.arxiv_2505_09349.compl_maxConstraint_le_of_smoothed`,
  `Papers.arxiv_2505_09349.smoothed_dual_strongConcavity_modulus_ge`,
  `Papers.arxiv_2505_09349.strongConvexOn_neg_dualFun_conservativeSmoothedConstraint_Icc`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TauCeti.Probability Topology
open scoped NNReal RealInnerProductSpace

namespace Papers.arxiv_2505_09349

/-! ### Maximum constraint reduction -/

section MaxConstraintBasic

variable {E ι : Type*} [Fintype ι] [Nonempty ι]

/-- Pointwise maximum constraint `max_{i : ι} g i x` aggregating finitely many constraints into
a single scalar constraint. -/
@[expose]
def maxConstraint (g : ι → E → ℝ) (x : E) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ g i x)

/-- Definitional formula for `Papers.arxiv_2505_09349.maxConstraint`. -/
theorem maxConstraint_def (g : ι → E → ℝ) (x : E) :
    maxConstraint g x = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ g i x) := rfl

/-- Each individual constraint `g i x` is bounded above by `maxConstraint g x`. -/
theorem le_maxConstraint {g : ι → E → ℝ} {x : E} (i : ι) :
    g i x ≤ maxConstraint g x :=
  Finset.le_sup' (f := fun j ↦ g j x) (Finset.mem_univ i)

/-- Upper-bound characterization of `Papers.arxiv_2505_09349.maxConstraint`. -/
@[simp, grind =]
theorem maxConstraint_le_iff {g : ι → E → ℝ} {x : E} {c : ℝ} :
    maxConstraint g x ≤ c ↔ ∀ i : ι, g i x ≤ c := by
  rw [maxConstraint_def, Finset.sup'_le_iff]
  exact ⟨fun h i ↦ h i (Finset.mem_univ i), fun h i _ ↦ h i⟩

/-- On a finite nonempty index type `ι`, the pointwise maximum is attained at some constraint
index `i : ι`. -/
theorem exists_eq_maxConstraint (g : ι → E → ℝ) (x : E) :
    ∃ i : ι, g i x = maxConstraint g x := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ g j x)
  exact ⟨i, hi.symm⟩

/-- Feasibility for `maxConstraint g` is equivalent to simultaneous feasibility of all
constraints `g i`. -/
theorem mem_feasibleSet_maxConstraint_iff {g : ι → E → ℝ} {x : E} :
    x ∈ feasibleSet (maxConstraint g) ↔ ∀ i : ι, g i x ≤ 0 := by
  rw [mem_feasibleSet_iff, maxConstraint_le_iff]

/-- The feasible set of `maxConstraint g` is the intersection of the individual feasible sets. -/
theorem feasibleSet_maxConstraint_eq_iInter (g : ι → E → ℝ) :
    feasibleSet (maxConstraint g) = ⋂ i : ι, feasibleSet (g i) := by
  ext x
  simp

/-- Bridge to `TauCeti.ineqFeasibleSet` on `Set.univ`. -/
theorem feasibleSet_maxConstraint_eq_ineqFeasibleSet (g : ι → E → ℝ) :
    feasibleSet (maxConstraint g) = TauCeti.ineqFeasibleSet univ g := by
  ext x
  simp

end MaxConstraintBasic

section MaxConstraintRegularity

variable {E ι : Type*} [Fintype ι] [Nonempty ι]

/-- Pointwise maximum preserves global `L`-Lipschitz continuity. -/
theorem lipschitzWith_maxConstraint [PseudoMetricSpace E] {L : ℝ≥0} {g : ι → E → ℝ}
    (hg : ∀ i : ι, LipschitzWith L (g i)) :
    LipschitzWith L (maxConstraint g) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq]
  have hle : ∀ u v : E, maxConstraint g u - maxConstraint g v ≤ (L : ℝ) * dist u v := fun u v ↦ by
    have hmax : maxConstraint g u ≤ maxConstraint g v + (L : ℝ) * dist u v := by
      rw [maxConstraint_le_iff]
      intro i
      have hlip : |g i u - g i v| ≤ (L : ℝ) * dist u v := by
        simpa [Real.dist_eq] using (hg i).dist_le_mul u v
      have hsub : g i u - g i v ≤ (L : ℝ) * dist u v := (le_abs_self _).trans hlip
      have hgv : g i v ≤ maxConstraint g v := le_maxConstraint i
      linarith
    linarith
  refine abs_sub_le_iff.2 ⟨hle x y, ?_⟩
  simpa [dist_comm] using hle y x

/-- Pointwise maximum preserves `HasLipschitzOn L · S` on any subset `S`. -/
theorem hasLipschitzOn_maxConstraint [NormedAddCommGroup E] {L : ℝ} {g : ι → E → ℝ} {S : Set E}
    (hg : ∀ i : ι, HasLipschitzOn L (g i) S) :
    HasLipschitzOn L (maxConstraint g) S := by
  have hL : 0 ≤ L := ‹Nonempty ι›.elim fun i ↦ (hg i).1
  refine ⟨hL, fun x hx y hy ↦ ?_⟩
  have hle : ∀ u ∈ S, ∀ v ∈ S, maxConstraint g u - maxConstraint g v ≤ L * ‖u - v‖ :=
    fun u hu v hv ↦ by
      have hmax : maxConstraint g u ≤ maxConstraint g v + L * ‖u - v‖ := by
        rw [maxConstraint_le_iff]
        intro i
        have hsub : g i u - g i v ≤ L * ‖u - v‖ := (le_abs_self _).trans ((hg i).2 u hu v hv)
        have hgv : g i v ≤ maxConstraint g v := le_maxConstraint i
        linarith
      linarith
  refine abs_sub_le_iff.2 ⟨hle x hx y hy, ?_⟩
  simpa [norm_sub_rev] using hle y hy x hx

/-- Pointwise maximum of finitely many continuous functions is continuous. -/
theorem continuous_maxConstraint [TopologicalSpace E] {g : ι → E → ℝ}
    (hg : ∀ i : ι, Continuous (g i)) :
    Continuous (maxConstraint g) := by
  classical
  have hsup : ∀ (s : Finset ι) (hs : s.Nonempty),
      Continuous (fun x : E ↦ s.sup' hs (fun i ↦ g i x)) := by
    intro s hs
    refine Finset.Nonempty.cons_induction (fun i ↦ ?_) (fun i t hit ht ih ↦ ?_) hs
    · simpa using hg i
    · have heq : (fun x : E ↦ (Finset.cons i t hit).sup' (Finset.cons_nonempty hit)
          (fun j ↦ g j x)) = fun x : E ↦ max (g i x) (t.sup' ht (fun j ↦ g j x)) := by
        ext x
        exact Finset.sup'_cons ht (fun j ↦ g j x)
      rw [heq]
      exact (hg i).max ih
  exact hsup Finset.univ Finset.univ_nonempty

/-- Pointwise maximum preserves convexity on any set `S`. -/
theorem convexOn_maxConstraint [AddCommMonoid E] [Module ℝ E] {S : Set E} {g : ι → E → ℝ}
    (hg : ∀ i : ι, ConvexOn ℝ S (g i)) :
    ConvexOn ℝ S (maxConstraint g) := by
  have hS : Convex ℝ S := ‹Nonempty ι›.elim fun i ↦ (hg i).1
  refine ⟨hS, fun x hx y hy a b ha hb hab ↦ ?_⟩
  rw [maxConstraint_le_iff]
  intro i
  calc g i (a • x + b • y)
      ≤ a • g i x + b • g i y := (hg i).2 hx hy ha hb hab
    _ ≤ a • maxConstraint g x + b • maxConstraint g y := by
        simp only [smul_eq_mul]
        gcongr
        · exact le_maxConstraint i
        · exact le_maxConstraint i

end MaxConstraintRegularity

/-! ### Randomized ball-smoothed constraint and conservative safety shift -/

section SmoothedConstraint

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Fintype ι] [Nonempty ι]

/-- Randomized ball smoothing of the pointwise maximum constraint `maxConstraint g` at smoothing
radius `ν`. -/
@[expose]
def smoothedMaxConstraint (ν : ℝ) (g : ι → E → ℝ) (x : E) : ℝ :=
  NonsmoothOptimization.ballSmoothedFun ν (maxConstraint g) x

/-- Definitional formula for `Papers.arxiv_2505_09349.smoothedMaxConstraint`. -/
theorem smoothedMaxConstraint_def (ν : ℝ) (g : ι → E → ℝ) (x : E) :
    smoothedMaxConstraint ν g x =
      NonsmoothOptimization.ballSmoothedFun ν (maxConstraint g) x := rfl

/-- Evaluation simplification for `Papers.arxiv_2505_09349.smoothedMaxConstraint`. -/
@[simp, grind =]
theorem smoothedMaxConstraint_apply (ν : ℝ) (g : ι → E → ℝ) (x : E) :
    smoothedMaxConstraint ν g x =
      NonsmoothOptimization.ballSmoothedFun ν (maxConstraint g) x := rfl

/-- At smoothing radius `0`, `smoothedMaxConstraint 0 g` recovers `maxConstraint g`. -/
theorem smoothedMaxConstraint_zero_radius (g : ι → E → ℝ) (x : E) :
    smoothedMaxConstraint 0 g x = maxConstraint g x :=
  NonsmoothOptimization.ballSmoothedFun_zero_radius (maxConstraint g) x

/-- Conservatively shifted smoothed constraint `smoothedMaxConstraint ν g x + L_g * ν`, ensuring
that nonpositivity implies simultaneous feasibility of all original constraints `g i`. -/
@[expose]
def conservativeSmoothedConstraint (ν : ℝ) (L_g : ℝ≥0) (g : ι → E → ℝ) (x : E) : ℝ :=
  smoothedMaxConstraint ν g x + (L_g : ℝ) * ν

/-- Definitional formula for `Papers.arxiv_2505_09349.conservativeSmoothedConstraint`. -/
theorem conservativeSmoothedConstraint_def (ν : ℝ) (L_g : ℝ≥0) (g : ι → E → ℝ) (x : E) :
    conservativeSmoothedConstraint ν L_g g x = smoothedMaxConstraint ν g x + (L_g : ℝ) * ν := rfl

/-- Evaluation simplification for `Papers.arxiv_2505_09349.conservativeSmoothedConstraint`. -/
@[simp, grind =]
theorem conservativeSmoothedConstraint_apply (ν : ℝ) (L_g : ℝ≥0) (g : ι → E → ℝ) (x : E) :
    conservativeSmoothedConstraint ν L_g g x = smoothedMaxConstraint ν g x + (L_g : ℝ) * ν := rfl

/-- Uniform `O(ν)` approximation error between `smoothedMaxConstraint ν g` and
`maxConstraint g`. -/
theorem abs_smoothedMaxConstraint_sub_le {ν : ℝ} {L_g : ℝ≥0} {g : ι → E → ℝ}
    (hν : 0 ≤ ν) (hg : ∀ i : ι, LipschitzWith L_g (g i)) (x : E) :
    |smoothedMaxConstraint ν g x - maxConstraint g x| ≤ ν * (L_g : ℝ) :=
  NonsmoothOptimization.abs_ballSmoothedFun_sub_le (lipschitzWith_maxConstraint hg) hν x

/-- Randomized ball smoothing preserves the global Lipschitz constant `L_g` of the constraints. -/
theorem lipschitzWith_smoothedMaxConstraint {L_g : ℝ≥0} {g : ι → E → ℝ}
    (hg : ∀ i : ι, LipschitzWith L_g (g i)) (ν : ℝ) :
    LipschitzWith L_g (smoothedMaxConstraint ν g) :=
  NonsmoothOptimization.lipschitzWith_ballSmoothedFun (lipschitzWith_maxConstraint hg) ν

/-- Adding the constant safety shift `(L_g : ℝ) * ν` preserves the global Lipschitz constant
`L_g`. -/
theorem lipschitzWith_conservativeSmoothedConstraint {L_g : ℝ≥0} {g : ι → E → ℝ}
    (hg : ∀ i : ι, LipschitzWith L_g (g i)) (ν : ℝ) :
    LipschitzWith L_g (conservativeSmoothedConstraint ν L_g g) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simpa [conservativeSmoothedConstraint_def, Real.dist_eq] using
    (lipschitzWith_smoothedMaxConstraint hg ν).dist_le_mul x y

/-- Bridge from `LipschitzWith L_g` to `HasLipschitzOn (L_g : ℝ)` for
`conservativeSmoothedConstraint`. -/
theorem hasLipschitzOn_conservativeSmoothedConstraint {L_g : ℝ≥0} {g : ι → E → ℝ}
    (hg : ∀ i : ι, LipschitzWith L_g (g i)) (ν : ℝ) (S : Set E) :
    HasLipschitzOn (L_g : ℝ) (conservativeSmoothedConstraint ν L_g g) S :=
  hasLipschitzOn_of_lipschitzWith (lipschitzWith_conservativeSmoothedConstraint hg ν) S

/-- Randomized ball smoothing preserves convexity of the aggregated constraint. -/
theorem convexOn_smoothedMaxConstraint {g : ι → E → ℝ}
    (hg : ∀ i : ι, ConvexOn ℝ univ (g i)) (ν : ℝ) :
    ConvexOn ℝ univ (smoothedMaxConstraint ν g) := by
  have hmax : ConvexOn ℝ univ (maxConstraint g) := convexOn_maxConstraint hg
  have hcont : Continuous (maxConstraint g) :=
    continuousOn_univ.1 (hmax.continuousOn isOpen_univ)
  have hzero : ConvexOn ℝ univ (fun z : E ↦ maxConstraint g z + ((0 : ℝ) / 2) * ‖z‖ ^ 2) := by
    simpa using hmax
  have hsm := NonsmoothOptimization.convexOn_ballSmoothedFun_add_half_norm_sq hcont hzero ν
  have hsm' : ConvexOn ℝ univ (fun z : E ↦
      NonsmoothOptimization.ballSmoothedFun ν (maxConstraint g) z) := by
    simpa only [zero_div, zero_mul, add_zero] using hsm
  exact hsm'

/-- Adding the constant safety shift `(L_g : ℝ) * ν` preserves convexity. -/
theorem convexOn_conservativeSmoothedConstraint {g : ι → E → ℝ}
    (hg : ∀ i : ι, ConvexOn ℝ univ (g i)) (ν : ℝ) (L_g : ℝ≥0) :
    ConvexOn ℝ univ (conservativeSmoothedConstraint ν L_g g) :=
  (convexOn_smoothedMaxConstraint hg ν).add_const ((L_g : ℝ) * ν)

/-- Smoothness of `smoothedMaxConstraint ν g`: on a finite-dimensional real inner product space
of dimension `d ≥ 1`, `smoothedMaxConstraint ν g` has a `(√d * L_g / ν)`-Lipschitz Fréchet
gradient given by the spherical expectation of `NonsmoothOptimization.twoPointEstimator`. -/
theorem hasLipschitzGrad_smoothedMaxConstraint (h1 : 1 ≤ Module.finrank ℝ E)
    {ν : ℝ} {L_g : ℝ≥0} {g : ι → E → ℝ} (hν : 0 < ν) (hg : ∀ i : ι, LipschitzWith L_g (g i)) :
    TauCeti.HasLipschitzGrad (Real.sqrt (Module.finrank ℝ E) * (L_g : ℝ) / ν)
      (smoothedMaxConstraint ν g)
      (fun x ↦ ∫ u : Metric.sphere (0 : E) 1,
        NonsmoothOptimization.twoPointEstimator (maxConstraint g) ν x (u : E)
        ∂uniformSphereMeasure E) := by
  have hmax : LipschitzWith L_g (maxConstraint g) := lipschitzWith_maxConstraint hg
  refine ⟨by positivity, fun x ↦ ?_, fun x y ↦ ?_⟩
  · exact PaperLib.Optimization.FirstOrder.hasGradientAt_iff_hasFDerivAt_innerSL.1
      (NonsmoothOptimization.hasGradientAt_ballSmoothedFun h1 hmax hν x)
  · have hlip := NonsmoothOptimization.lipschitzWith_integral_twoPointEstimator h1 hmax hν
    have hdist := hlip.dist_le_mul x y
    rw [dist_eq_norm, dist_eq_norm] at hdist
    exact hdist

/-- Smoothness of `conservativeSmoothedConstraint ν L_g g` with the identical
`(√d * L_g / ν)`-Lipschitz gradient as `smoothedMaxConstraint ν g`. -/
theorem hasLipschitzGrad_conservativeSmoothedConstraint (h1 : 1 ≤ Module.finrank ℝ E)
    {ν : ℝ} {L_g : ℝ≥0} {g : ι → E → ℝ} (hν : 0 < ν) (hg : ∀ i : ι, LipschitzWith L_g (g i)) :
    TauCeti.HasLipschitzGrad (Real.sqrt (Module.finrank ℝ E) * (L_g : ℝ) / ν)
      (conservativeSmoothedConstraint ν L_g g)
      (fun x ↦ ∫ u : Metric.sphere (0 : E) 1,
        NonsmoothOptimization.twoPointEstimator (maxConstraint g) ν x (u : E)
        ∂uniformSphereMeasure E) := by
  have hsm := hasLipschitzGrad_smoothedMaxConstraint h1 hν hg
  refine ⟨hsm.1, fun x ↦ ?_, hsm.2.2⟩
  exact (hsm.2.1 x).add_const ((L_g : ℝ) * ν)

end SmoothedConstraint

/-! ### Safety transfer, Slater margin transfer, complementarity, and dual curvature trade-off -/

section SafetyAndTradeoff

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Fintype ι] [Nonempty ι]

/-- Lower envelope: the conservative smoothed constraint uniformly majorizes `maxConstraint g`. -/
theorem maxConstraint_le_conservativeSmoothedConstraint {ν : ℝ} {L_g : ℝ≥0} {g : ι → E → ℝ}
    (hν : 0 ≤ ν) (hg : ∀ i : ι, LipschitzWith L_g (g i)) (x : E) :
    maxConstraint g x ≤ conservativeSmoothedConstraint ν L_g g x := by
  have habs := abs_le.1 (abs_smoothedMaxConstraint_sub_le hν hg x)
  rw [conservativeSmoothedConstraint_apply]
  linarith

/-- Upper envelope: `conservativeSmoothedConstraint ν L_g g x` exceeds `maxConstraint g x` by at
most `2 * L_g * ν`. -/
theorem conservativeSmoothedConstraint_le_add {ν : ℝ} {L_g : ℝ≥0} {g : ι → E → ℝ}
    (hν : 0 ≤ ν) (hg : ∀ i : ι, LipschitzWith L_g (g i)) (x : E) :
    conservativeSmoothedConstraint ν L_g g x ≤ maxConstraint g x + 2 * (L_g : ℝ) * ν := by
  have habs := abs_le.1 (abs_smoothedMaxConstraint_sub_le hν hg x)
  rw [conservativeSmoothedConstraint_apply]
  linarith

/-- **Safety transfer**: any point feasible for `conservativeSmoothedConstraint ν L_g g` is
feasible for `maxConstraint g` and simultaneously satisfies `g i x ≤ 0` for all `i : ι`. -/
theorem forall_le_zero_of_conservativeSmoothedConstraint_nonpos {ν : ℝ} {L_g : ℝ≥0}
    {g : ι → E → ℝ} {x : E} (hν : 0 ≤ ν) (hg : ∀ i : ι, LipschitzWith L_g (g i))
    (hx : conservativeSmoothedConstraint ν L_g g x ≤ 0) :
    maxConstraint g x ≤ 0 ∧ ∀ i : ι, g i x ≤ 0 := by
  have hmax : maxConstraint g x ≤ 0 :=
    (maxConstraint_le_conservativeSmoothedConstraint hν hg x).trans hx
  exact ⟨hmax, maxConstraint_le_iff.1 hmax⟩

/-- Set-level safety transfer: the feasible region of the conservative smoothed constraint is
contained in the feasible region of `maxConstraint g`. -/
theorem feasibleSet_conservativeSmoothedConstraint_subset {ν : ℝ} {L_g : ℝ≥0} {g : ι → E → ℝ}
    (hν : 0 ≤ ν) (hg : ∀ i : ι, LipschitzWith L_g (g i)) :
    feasibleSet (conservativeSmoothedConstraint ν L_g g) ⊆ feasibleSet (maxConstraint g) :=
  fun _ hx ↦ mem_feasibleSet_iff.2
    (forall_le_zero_of_conservativeSmoothedConstraint_nonpos hν hg
      (mem_feasibleSet_iff.1 hx)).1

/-- Any `ε`-approximate feasible solution for the conservative smoothed constraint is also an
`ε`-approximate feasible solution for `maxConstraint g` relative to the same reference point. -/
theorem isApproxFeasibleSol_maxConstraint_of_conservativeSmoothedConstraint {ν ε : ℝ} {L_g : ℝ≥0}
    {f : E → ℝ} {g : ι → E → ℝ} {xStar x : E} (hν : 0 ≤ ν)
    (hg : ∀ i : ι, LipschitzWith L_g (g i))
    (hsol : IsApproxFeasibleSol f (conservativeSmoothedConstraint ν L_g g) xStar x ε) :
    IsApproxFeasibleSol f (maxConstraint g) xStar x ε :=
  ⟨hsol.1, (forall_le_zero_of_conservativeSmoothedConstraint_nonpos hν hg hsol.2).1⟩

/-- **Slater margin transfer**: if `xHat` strictly satisfies every constraint with margin `β`
(`∀ i, g i xHat ≤ -β`) and `2 * L_g * ν < β`, then `xHat` is a Slater point for
`conservativeSmoothedConstraint ν L_g g` with positive margin `β - 2 * L_g * ν`. -/
theorem hasSlaterPoint_conservativeSmoothedConstraint {ν β : ℝ} {L_g : ℝ≥0} {g : ι → E → ℝ}
    {xHat : E} (hν : 0 ≤ ν) (hg : ∀ i : ι, LipschitzWith L_g (g i))
    (hβ : ∀ i : ι, g i xHat ≤ -β) (hsmall : 2 * (L_g : ℝ) * ν < β) :
    HasSlaterPoint (conservativeSmoothedConstraint ν L_g g) xHat (β - 2 * (L_g : ℝ) * ν) := by
  have hmax : maxConstraint g xHat ≤ -β := maxConstraint_le_iff.2 hβ
  have hupp := conservativeSmoothedConstraint_le_add hν hg xHat
  exact ⟨by linarith, by linarith⟩

/-- **Complementarity transfer**: if `-lam * conservativeSmoothedConstraint ν L_g g x ≤ ε_c / 2`
for `0 ≤ lam ≤ Λ` and `2 * Λ * L_g * ν ≤ ε_c / 2`, then `-lam * maxConstraint g x ≤ ε_c`. -/
theorem compl_maxConstraint_le_of_smoothed {ν lam Λ ε_c : ℝ} {L_g : ℝ≥0} {g : ι → E → ℝ} {x : E}
    (hν : 0 ≤ ν) (hlam0 : 0 ≤ lam) (hlamΛ : lam ≤ Λ) (hg : ∀ i : ι, LipschitzWith L_g (g i))
    (hcompl : -lam * conservativeSmoothedConstraint ν L_g g x ≤ ε_c / 2)
    (hnu : 2 * Λ * (L_g : ℝ) * ν ≤ ε_c / 2) :
    -lam * maxConstraint g x ≤ ε_c := by
  have hupp := conservativeSmoothedConstraint_le_add hν hg x
  have hstep1 : -lam * maxConstraint g x ≤
      -lam * conservativeSmoothedConstraint ν L_g g x + 2 * lam * (L_g : ℝ) * ν := by
    have hmul := mul_le_mul_of_nonneg_left hupp hlam0
    linarith
  have hstep2 : 2 * lam * (L_g : ℝ) * ν ≤ 2 * Λ * (L_g : ℝ) * ν := by
    have hcoeff : 0 ≤ 2 * (L_g : ℝ) * ν := by positivity
    nlinarith
  linarith

/-- Complementarity transfer specialized to the canonical smoothing radius
`ν = ε_c / (4 * Λ * L_g)`. -/
theorem compl_maxConstraint_le_of_smoothed_radius {lam Λ ε_c : ℝ} {L_g : ℝ≥0} {g : ι → E → ℝ}
    {x : E} (hε : 0 < ε_c) (hΛ : 0 < Λ) (hLg : 0 < (L_g : ℝ)) (hlam0 : 0 ≤ lam) (hlamΛ : lam ≤ Λ)
    (hg : ∀ i : ι, LipschitzWith L_g (g i))
    (hcompl : -lam * conservativeSmoothedConstraint (ε_c / (4 * Λ * (L_g : ℝ))) L_g g x ≤
      ε_c / 2) :
    -lam * maxConstraint g x ≤ ε_c := by
  have hν : 0 ≤ ε_c / (4 * Λ * (L_g : ℝ)) := by positivity
  have hnu : 2 * Λ * (L_g : ℝ) * (ε_c / (4 * Λ * (L_g : ℝ))) ≤ ε_c / 2 := by
    have hden : (4 : ℝ) * Λ * (L_g : ℝ) ≠ 0 := by positivity
    have heq : 2 * Λ * (L_g : ℝ) * (ε_c / (4 * Λ * (L_g : ℝ))) = ε_c / 2 := by
      field_simp [hden]
      ring
    exact heq.le
  exact compl_maxConstraint_le_of_smoothed hν hlam0 hlamΛ hg hcompl hnu

end SafetyAndTradeoff

section DualCurvatureTradeoff

/-- **Explicit `Ω(ε_c)` lower bound on the smoothed local dual strong concavity modulus**:
with smoothing radius `ν = ε_c / (4 * Λ * L_g)` and gradient Lipschitz constant
`M_ν = √d * L_g / ν`, the local dual strong concavity modulus `l ^ 2 / (M_f + lam * M_ν)`
satisfies
`l ^ 2 * ε_c / (M_f * ε_c + 4 * Λ ^ 2 * √d * L_g ^ 2) ≤ l ^ 2 / (M_f + lam * M_ν)`
for all `lam ≤ Λ` with `0 < M_f + lam * M_ν`. -/
theorem smoothed_dual_strongConcavity_modulus_ge {d : ℕ} {M_f lam Λ ε_c l : ℝ} {L_g : ℝ≥0}
    (hε : 0 < ε_c) (hΛ : 0 < Λ) (hLg : 0 < (L_g : ℝ)) (hlamΛ : lam ≤ Λ)
    (hden : 0 < M_f + lam * (Real.sqrt d * (L_g : ℝ) / (ε_c / (4 * Λ * (L_g : ℝ))))) :
    l ^ 2 * ε_c / (M_f * ε_c + 4 * Λ ^ 2 * Real.sqrt d * (L_g : ℝ) ^ 2) ≤
      l ^ 2 / (M_f + lam * (Real.sqrt d * (L_g : ℝ) / (ε_c / (4 * Λ * (L_g : ℝ))))) := by
  set ν : ℝ := ε_c / (4 * Λ * (L_g : ℝ))
  set M_ν : ℝ := Real.sqrt d * (L_g : ℝ) / ν
  have hν_pos : 0 < ν := by positivity
  have hMν_nn : 0 ≤ M_ν := by positivity
  have hMν_eq : Λ * M_ν = 4 * Λ ^ 2 * Real.sqrt d * (L_g : ℝ) ^ 2 / ε_c := by
    dsimp only [M_ν, ν]
    field_simp [hε.ne', hΛ.ne', hLg.ne']
  have hden_le : M_f + lam * M_ν ≤
      (M_f * ε_c + 4 * Λ ^ 2 * Real.sqrt d * (L_g : ℝ) ^ 2) / ε_c := by
    calc M_f + lam * M_ν
        ≤ M_f + Λ * M_ν := by nlinarith
      _ = M_f + 4 * Λ ^ 2 * Real.sqrt d * (L_g : ℝ) ^ 2 / ε_c := by rw [hMν_eq]
      _ = (M_f * ε_c + 4 * Λ ^ 2 * Real.sqrt d * (L_g : ℝ) ^ 2) / ε_c := by
          field_simp [hε.ne']
  have hdiv : l ^ 2 / ((M_f * ε_c + 4 * Λ ^ 2 * Real.sqrt d * (L_g : ℝ) ^ 2) / ε_c) ≤
      l ^ 2 / (M_f + lam * M_ν) :=
    div_le_div_of_nonneg_left (sq_nonneg l) hden hden_le
  have hlhs : l ^ 2 / ((M_f * ε_c + 4 * Λ ^ 2 * Real.sqrt d * (L_g : ℝ) ^ 2) / ε_c) =
      l ^ 2 * ε_c / (M_f * ε_c + 4 * Λ ^ 2 * Real.sqrt d * (L_g : ℝ) ^ 2) := by
    rw [div_div_eq_mul_div]
  rwa [hlhs] at hdiv

/-- **Explicit `O(1 / ε_c)` upper bound on the inverse dual strong concavity modulus `1 / μ_d`**:
under the canonical smoothing radius `ν = ε_c / (4 * Λ * L_g)`, `1 / μ_d` grows at most linearly
in `1 / ε_c`, accounting for the `1 / ε` complexity slowdown across the strongly convex, convex,
and non-convex regimes. -/
theorem inv_smoothed_dual_strongConcavity_modulus_le {d : ℕ} {M_f lam Λ ε_c l : ℝ} {L_g : ℝ≥0}
    (hε : 0 < ε_c) (hΛ : 0 < Λ) (hLg : 0 < (L_g : ℝ)) (hl : 0 < l) (hlamΛ : lam ≤ Λ) :
    1 / (l ^ 2 / (M_f + lam * (Real.sqrt d * (L_g : ℝ) / (ε_c / (4 * Λ * (L_g : ℝ)))))) ≤
      M_f / l ^ 2 + (4 * Λ ^ 2 * Real.sqrt d * (L_g : ℝ) ^ 2 / l ^ 2) * (1 / ε_c) := by
  set ν : ℝ := ε_c / (4 * Λ * (L_g : ℝ))
  set M_ν : ℝ := Real.sqrt d * (L_g : ℝ) / ν
  have hν_pos : 0 < ν := by positivity
  have hMν_nn : 0 ≤ M_ν := by positivity
  have hMν_eq : Λ * M_ν = 4 * Λ ^ 2 * Real.sqrt d * (L_g : ℝ) ^ 2 / ε_c := by
    dsimp only [M_ν, ν]
    field_simp [hε.ne', hΛ.ne', hLg.ne']
  have hl2 : 0 < l ^ 2 := sq_pos_of_pos hl
  have h1 : 1 / (l ^ 2 / (M_f + lam * M_ν)) = (M_f + lam * M_ν) / l ^ 2 := by
    rw [one_div_div]
  rw [h1]
  have hle : M_f + lam * M_ν ≤ M_f + 4 * Λ ^ 2 * Real.sqrt d * (L_g : ℝ) ^ 2 / ε_c := by
    rw [← hMν_eq]
    nlinarith
  calc (M_f + lam * M_ν) / l ^ 2
      ≤ (M_f + 4 * Λ ^ 2 * Real.sqrt d * (L_g : ℝ) ^ 2 / ε_c) / l ^ 2 :=
        div_le_div_of_nonneg_right hle hl2.le
    _ = M_f / l ^ 2 + (4 * Λ ^ 2 * Real.sqrt d * (L_g : ℝ) ^ 2 / l ^ 2) * (1 / ε_c) := by
        field_simp [hl2.ne', hε.ne']

end DualCurvatureTradeoff

section SmoothedDualBridge

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Fintype ι] [Nonempty ι]

private lemma strongConvexOn_mono_modulus {S : Set ℝ} {μ₁ μ₂ : ℝ} {φ : ℝ → ℝ}
    (hφ : StrongConvexOn S μ₁ φ) (hle : μ₂ ≤ μ₁) : StrongConvexOn S μ₂ φ := by
  refine ⟨hφ.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h := hφ.2 hx hy ha hb hab
  dsimp only at h ⊢
  have hquad : a * b * (μ₂ / 2 * ‖x - y‖ ^ 2) ≤ a * b * (μ₁ / 2 * ‖x - y‖ ^ 2) := by gcongr
  linarith

/-- **Local dual strong concavity for the smoothed multi-constraint reduction**:
combining `hasLipschitzGrad_conservativeSmoothedConstraint`,
`strongConvexOn_neg_dualFun_Icc`, and `smoothed_dual_strongConcavity_modulus_ge`, the negative
dual function `-dualFun f (conservativeSmoothedConstraint ν L_g g)` at the canonical smoothing
radius `ν = ε_c / (4 * Λ * L_g)` is locally strongly convex on `Icc lamLo lamHi` with explicit
`Ω(ε_c)` modulus `l ^ 2 * ε_c / (M_f * ε_c + 4 * Λ ^ 2 * √d * L_g ^ 2)`. -/
theorem strongConvexOn_neg_dualFun_conservativeSmoothedConstraint_Icc
    (h1 : 1 ≤ Module.finrank ℝ E) {μ_f M_f lamLo lamHi Λ ε_c l : ℝ} {L_g : ℝ≥0}
    {f : E → ℝ} {gf : E → E} {g : ι → E → ℝ}
    (hμ : 0 < μ_f) (hlo : 0 ≤ lamLo) (hl : 0 ≤ l) (hε : 0 < ε_c) (hΛ : 0 < Λ)
    (hLg : 0 < (L_g : ℝ)) (hhiΛ : lamHi ≤ Λ)
    (hML : 0 < M_f + lamHi *
      (Real.sqrt (Module.finrank ℝ E) * (L_g : ℝ) / (ε_c / (4 * Λ * (L_g : ℝ)))))
    (hf_conv : StrongConvexOn univ μ_f f) (hf_sm : TauCeti.HasLipschitzGrad M_f f gf)
    (hg_lip : ∀ i : ι, LipschitzWith L_g (g i)) (hg_conv : ∀ i : ι, ConvexOn ℝ univ (g i))
    (hl_bd : ∀ lam ∈ Icc lamLo lamHi,
      l ≤ ‖∫ u : Metric.sphere (0 : E) 1,
        NonsmoothOptimization.twoPointEstimator (maxConstraint g) (ε_c / (4 * Λ * (L_g : ℝ)))
          (primalOpt f (conservativeSmoothedConstraint (ε_c / (4 * Λ * (L_g : ℝ))) L_g g) lam)
          (u : E) ∂uniformSphereMeasure E‖) :
    StrongConvexOn (Icc lamLo lamHi)
      (l ^ 2 * ε_c /
        (M_f * ε_c + 4 * Λ ^ 2 * Real.sqrt (Module.finrank ℝ E) * (L_g : ℝ) ^ 2))
      (fun lam ↦ -dualFun f
        (conservativeSmoothedConstraint (ε_c / (4 * Λ * (L_g : ℝ))) L_g g) lam) := by
  set ν : ℝ := ε_c / (4 * Λ * (L_g : ℝ))
  have hν_pos : 0 < ν := by positivity
  have hsc := strongConvexOn_neg_dualFun_Icc hμ hlo hl hML hf_conv hf_sm
    (convexOn_conservativeSmoothedConstraint hg_conv ν L_g)
    (hasLipschitzGrad_conservativeSmoothedConstraint h1 hν_pos hg_lip) hl_bd
  have hmod := smoothed_dual_strongConcavity_modulus_ge
    (d := Module.finrank ℝ E) (l := l) hε hΛ hLg hhiΛ hML
  exact strongConvexOn_mono_modulus hsc hmod

/-- **Primal-dual existence and safety for the smoothed multi-constraint reduction**:
for a strongly convex continuous objective `f` and convex `L_g`-Lipschitz constraints `g i`
with joint Slater point `xHat` (`∀ i, g i xHat ≤ -β`) and smoothing radius `0 ≤ ν` satisfying
`2 * L_g * ν < β`, the conservatively smoothed single-constraint problem admits a primal-dual
optimal pair `(xStar, lamStar)` that is safe for all original constraints (`∀ i, g i xStar ≤ 0`)
with dual multiplier bound `lamStar ≤ (f xHat - f xStar) / (β - 2 * L_g * ν)`. -/
theorem exists_primal_dual_opt_conservativeSmoothedConstraint {μ_f ν β : ℝ} {L_g : ℝ≥0}
    {f : E → ℝ} {g : ι → E → ℝ} {xHat : E}
    (hμ : 0 < μ_f) (hν : 0 ≤ ν) (hf_conv : StrongConvexOn univ μ_f f) (hf_cont : Continuous f)
    (hg_lip : ∀ i : ι, LipschitzWith L_g (g i)) (hg_conv : ∀ i : ι, ConvexOn ℝ univ (g i))
    (hβ : ∀ i : ι, g i xHat ≤ -β) (hsmall : 2 * (L_g : ℝ) * ν < β) :
    ∃ (xStar : E) (lamStar : ℝ),
      xStar ∈ feasibleSet (conservativeSmoothedConstraint ν L_g g) ∧
      (∀ i : ι, g i xStar ≤ 0) ∧
      IsMinOn f (feasibleSet (conservativeSmoothedConstraint ν L_g g)) xStar ∧
      0 ≤ lamStar ∧ lamStar * conservativeSmoothedConstraint ν L_g g xStar = 0 ∧
      xStar = primalOpt f (conservativeSmoothedConstraint ν L_g g) lamStar ∧
      dualFun f (conservativeSmoothedConstraint ν L_g g) lamStar = f xStar ∧
      IsMaxOn (dualFun f (conservativeSmoothedConstraint ν L_g g)) (Ici 0) lamStar ∧
      lamStar ≤ (f xHat - f xStar) / (β - 2 * (L_g : ℝ) * ν) := by
  have hsl := hasSlaterPoint_conservativeSmoothedConstraint hν hg_lip hβ hsmall
  have hg_sm_conv := convexOn_conservativeSmoothedConstraint hg_conv ν L_g
  have hg_sm_cont : Continuous (conservativeSmoothedConstraint ν L_g g) :=
    (lipschitzWith_conservativeSmoothedConstraint hg_lip ν).continuous
  obtain ⟨xStar, lamStar, hxStar, hmin, hlam_nn, hcompl, hxStar_eq, hd_eq, hd_max⟩ :=
    exists_primal_dual_opt_of_strongConvexOn hμ hf_conv hf_cont hg_sm_conv hg_sm_cont hsl
  have hsafe := (forall_le_zero_of_conservativeSmoothedConstraint_nonpos hν hg_lip
    (mem_feasibleSet_iff.1 hxStar)).2
  have hLmin : IsMinOn (fun z ↦ lagrangian f (conservativeSmoothedConstraint ν L_g g) z lamStar)
      univ xStar := by
    rw [hxStar_eq]
    have hsc : StrongConvexOn univ μ_f
        (fun z ↦ lagrangian f (conservativeSmoothedConstraint ν L_g g) z lamStar) := by
      simpa [mul_zero, add_zero] using
        strongConvexOn_lagrangian hlam_nn hf_conv (strongConvexOn_zero.2 hg_sm_conv)
    exact isMinOn_primalOpt hμ hsc (hf_cont.add (continuous_const.mul hg_sm_cont))
  have hlam_ub : lamStar ≤ (f xHat - f xStar) / (β - 2 * (L_g : ℝ) * ν) :=
    lamStar_le_div hlam_nn hcompl hLmin hsl le_rfl
  exact ⟨xStar, lamStar, hxStar, hsafe, hmin, hlam_nn, hcompl, hxStar_eq, hd_eq, hd_max, hlam_ub⟩

end SmoothedDualBridge

/-! ### Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` -/

section Witness

/-- Concrete planar non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` with `ι = Fin 2` and linear
constraints `g 0 x = x 0 - 1`, `g 1 x = x 1 - 1`: simultaneously verifies `LipschitzWith 1`,
`ConvexOn ℝ univ`, `hasLipschitzGrad_smoothedMaxConstraint`,
`hasLipschitzGrad_conservativeSmoothedConstraint`, `hasSlaterPoint_conservativeSmoothedConstraint`,
and `forall_le_zero_of_conservativeSmoothedConstraint_nonpos` at the strictly feasible origin. -/
theorem multiple_constraints_planar_witness :
    let g : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i x ↦ x i - 1
    let ν : ℝ := 1 / 4
    let G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        NonsmoothOptimization.twoPointEstimator (maxConstraint g) ν x
          (u : EuclideanSpace ℝ (Fin 2))
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))
    (∀ i : Fin 2, LipschitzWith 1 (g i)) ∧
      (∀ i : Fin 2, ConvexOn ℝ univ (g i)) ∧
      TauCeti.HasLipschitzGrad
        (Real.sqrt (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) * ((1 : ℝ≥0) : ℝ) / ν)
        (smoothedMaxConstraint ν g) G ∧
      TauCeti.HasLipschitzGrad
        (Real.sqrt (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) * ((1 : ℝ≥0) : ℝ) / ν)
        (conservativeSmoothedConstraint ν 1 g) G ∧
      HasSlaterPoint (conservativeSmoothedConstraint ν 1 g) 0 (1 - 2 * ((1 : ℝ≥0) : ℝ) * ν) ∧
      (conservativeSmoothedConstraint ν 1 g 0 ≤ 0 ∧
        maxConstraint g 0 ≤ 0 ∧ ∀ i : Fin 2, g i 0 ≤ 0) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2),
        conservativeSmoothedConstraint ν 1 g x ≤ 0 →
          maxConstraint g x ≤ 0 ∧ ∀ i : Fin 2, g i x ≤ 0) := by
  intro g ν G
  have hg_lip : ∀ i : Fin 2, LipschitzWith 1 (g i) := fun i ↦ by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    have hcoord : ‖(x - y) i‖ ≤ ‖x - y‖ := PiLp.norm_apply_le (x - y) i
    simpa [g, Real.dist_eq, dist_eq_norm, Real.norm_eq_abs, PiLp.sub_apply] using hcoord
  have hg_conv : ∀ i : Fin 2, ConvexOn ℝ univ (g i) := fun i ↦ by
    refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
    simp only [g, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have h1 : (1 : ℝ) = a * 1 + b * 1 := by rw [← add_mul, hab, one_mul]
    linarith
  have h1 : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [finrank_euclideanSpace_fin]
    norm_num
  have hν_pos : 0 < ν := by norm_num [ν]
  have hsm := hasLipschitzGrad_smoothedMaxConstraint h1 hν_pos hg_lip
  have hcsm := hasLipschitzGrad_conservativeSmoothedConstraint h1 hν_pos hg_lip
  have hβ : ∀ i : Fin 2, g i 0 ≤ -(1 : ℝ) := fun i ↦ by
    simp [g]
  have hsmall : 2 * ((1 : ℝ≥0) : ℝ) * ν < 1 := by norm_num [ν]
  have hsl := hasSlaterPoint_conservativeSmoothedConstraint hν_pos.le hg_lip hβ hsmall
  have h0_nonpos : conservativeSmoothedConstraint ν 1 g 0 ≤ 0 := by
    linarith [hsl.1, hsl.2]
  have h0_safe := forall_le_zero_of_conservativeSmoothedConstraint_nonpos hν_pos.le hg_lip h0_nonpos
  exact ⟨hg_lip, hg_conv, hsm, hcsm, hsl, ⟨h0_nonpos, h0_safe.1, h0_safe.2⟩,
    fun x hx ↦ forall_le_zero_of_conservativeSmoothedConstraint_nonpos hν_pos.le hg_lip hx⟩

end Witness

end Papers.arxiv_2505_09349

end
