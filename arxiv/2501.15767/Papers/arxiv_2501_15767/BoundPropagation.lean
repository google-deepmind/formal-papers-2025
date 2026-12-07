module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Maaz, Timothy C. Y. Chan, "Formal
   Verification of Markov Processes with Learned Parameters", arXiv:2501.15767 (v2),
   https://arxiv.org/abs/2501.15767v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_15767.Defs
public import PaperLib.LinearAlgebra.Matrix.MMatrix
public import PaperLib.LinearAlgebra.Matrix.Substochastic
public import PaperLib.NumericalAnalysis.IntervalArithmetic.RealInterval
public import PaperLib.NumericalAnalysis.IntervalArithmetic.IntervalMatrix.GaussSeidel

import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Instances.Matrix

/-!
# Parameter and Value-Vector Bound Propagation for Learned Markov Processes

Formalizes affine parameter bound propagation, discounted Markov resolvent bounds, initial
value-vector bounds, strictly row-substochastic reachability and hitting-time value bounds,
program-level propagated box enclosures, and Appendix D statement-discrepancy counterexamples from
Maaz and Chan, *Formal Verification of Markov Processes with Learned Parameters*
(`arXiv:2501.15767v2`), under standard Lean axioms:

1. **Affine bound propagation** (`main.tex:271-274`, `610-620`): `affineLowerBound`,
   `affineUpperBound`, `affineLowerMinimizer`, `affineUpperMaximizer`, `affineIntervalBound`,
   `mem_affineIntervalBound`, `mem_affineIntervalBound_iff_exists`,
   `affineIntervalBound_isExactBox`.
2. **Discounted resolvent & value bounds** (`main.tex:278-288`, `622-630`):
   `perronRoot_smul_of_mem_rowStochastic`, `isNonsingularMMatrix_one_sub_smul_of_mem_rowStochastic`,
   `hasSum_smul_pow_inv_one_sub_smul_of_mem_rowStochastic`,
   `inv_one_sub_smul_nonneg_of_mem_rowStochastic`, `rowSum_inv_one_sub_smul_of_mem_rowStochastic`,
   `inv_one_sub_smul_mulVec_one_of_mem_rowStochastic`, `inv_one_sub_smul_le_of_mem_rowStochastic`,
   `inverse_bounds_of_mem_rowStochastic`, `minVecEntry`, `maxVecEntry`,
   `bellman_eq_iff_eq_inv_one_sub_smul_mulVec`, `v_bounds_of_mem_rowStochastic`,
   `v_bounds_of_bellman_eq`, `inv_one_sub_smul_mulVec_const_of_mem_rowStochastic`.
3. **Strictly row-substochastic resolvent, reachability, hitting-time, and program enclosures**
   (`main.tex:265-267`, `665-712`): `maxRowSum`, `strictlyRowSubstochastic_resolvent_bounds`,
   `reachability_v_bounds_maxRowSum`, `reachability_v_bounds_uniform`,
   `reachability_v_bounds_upperMatrix`, `hittingTime_v_bounds_maxRowSum`,
   `hittingTime_v_bounds_uniform`, `hittingTime_v_bounds_upperMatrix`,
   `mem_thetaBox_of_bounds`, `discountedRewardProgram_affine_bounds`,
   `discountedRewardProgram_v_bounds`, `discountedRewardProgram_mem_linearSolutionSet`,
   `reachabilityProgram_affine_bounds`, `reachabilityProgram_v_bounds`,
   `reachabilityProgram_mem_linearSolutionSet`, `hittingTimeProgram_affine_bounds`,
   `hittingTimeProgram_v_bounds`, `hittingTimeProgram_mem_linearSolutionSet`.
4. **Formalization note on Corollaries D.2–D.3 (`main.tex:681-710`)**: Corollaries D.2–D.3
   set `α = max_i ∑_j Q_{ij}^{max}` without requiring `maxRowSum QMax < 1`; we prove all
   three valid forms and formalize
   `exists_strictlyRowSubstochastic_maxRowSum_upper_gt_one_counterexample`,
   `exists_reachabilityProgram_tight_box_maxRowSum_upper_gt_one_counterexample`, and
   `exists_hittingTimeProgram_tight_box_maxRowSum_upper_gt_one_counterexample`.
-/

@[expose] public section

open scoped Matrix Topology

namespace Papers.arxiv_2501_15767

noncomputable section

/-! ### 1. Affine parameter bound propagation -/

section AffineBounds

variable {κ ℓ : Type*}

/-- Corner parameter vector minimizing the `i`-th component of `θ ↦ A *ᵥ θ + b` on `[θMin, θMax]`.
-/
def affineLowerMinimizer (A : Matrix κ ℓ ℝ) (θMin θMax : ℓ → ℝ) (i : κ) (j : ℓ) : ℝ :=
  if 0 ≤ A i j then θMin j else θMax j
/-- Definitional expansion of `affineLowerMinimizer`. -/
theorem affineLowerMinimizer_def (A : Matrix κ ℓ ℝ) (θMin θMax : ℓ → ℝ) (i : κ) (j : ℓ) :
    affineLowerMinimizer A θMin θMax i j = if 0 ≤ A i j then θMin j else θMax j := rfl
/-- Evaluation of `affineLowerMinimizer` at index `j`. -/
@[simp, grind =] theorem affineLowerMinimizer_apply (A : Matrix κ ℓ ℝ) (θMin θMax : ℓ → ℝ)
    (i : κ) (j : ℓ) :
    affineLowerMinimizer A θMin θMax i j = if 0 ≤ A i j then θMin j else θMax j := rfl
/-- The corner minimizer `affineLowerMinimizer A θMin θMax i` lies in `[θMin, θMax]`. -/
theorem affineLowerMinimizer_mem_box (A : Matrix κ ℓ ℝ)
    {θMin θMax : ℓ → ℝ} (h : ∀ j, θMin j ≤ θMax j) (i : κ) (j : ℓ) :
    θMin j ≤ affineLowerMinimizer A θMin θMax i j ∧
      affineLowerMinimizer A θMin θMax i j ≤ θMax j := by
  rw [affineLowerMinimizer_apply]; split_ifs <;> [exact ⟨le_rfl, h j⟩; exact ⟨h j, le_rfl⟩]

/-- Corner parameter vector maximizing the `i`-th component of `θ ↦ A *ᵥ θ + b` on `[θMin, θMax]`.
-/
def affineUpperMaximizer (A : Matrix κ ℓ ℝ) (θMin θMax : ℓ → ℝ) (i : κ) (j : ℓ) : ℝ :=
  if 0 ≤ A i j then θMax j else θMin j
/-- Definitional expansion of `affineUpperMaximizer`. -/
theorem affineUpperMaximizer_def (A : Matrix κ ℓ ℝ) (θMin θMax : ℓ → ℝ) (i : κ) (j : ℓ) :
    affineUpperMaximizer A θMin θMax i j = if 0 ≤ A i j then θMax j else θMin j := rfl
/-- Evaluation of `affineUpperMaximizer` at index `j`. -/
@[simp, grind =] theorem affineUpperMaximizer_apply (A : Matrix κ ℓ ℝ) (θMin θMax : ℓ → ℝ)
    (i : κ) (j : ℓ) :
    affineUpperMaximizer A θMin θMax i j = if 0 ≤ A i j then θMax j else θMin j := rfl
/-- The corner maximizer `affineUpperMaximizer A θMin θMax i` lies in `[θMin, θMax]`. -/
theorem affineUpperMaximizer_mem_box (A : Matrix κ ℓ ℝ)
    {θMin θMax : ℓ → ℝ} (h : ∀ j, θMin j ≤ θMax j) (i : κ) (j : ℓ) :
    θMin j ≤ affineUpperMaximizer A θMin θMax i j ∧
      affineUpperMaximizer A θMin θMax i j ≤ θMax j := by
  rw [affineUpperMaximizer_apply]; split_ifs <;> [exact ⟨h j, le_rfl⟩; exact ⟨le_rfl, h j⟩]

variable [Fintype ℓ]

/-- Componentwise lower bound on `θ ↦ A *ᵥ θ + b` over `[θMin, θMax]`. -/
def affineLowerBound (A : Matrix κ ℓ ℝ) (b : κ → ℝ) (θMin θMax : ℓ → ℝ) (i : κ) : ℝ :=
  b i + ∑ j : ℓ, A i j * (if 0 ≤ A i j then θMin j else θMax j)
/-- Definitional expansion of `affineLowerBound`. -/
theorem affineLowerBound_def (A : Matrix κ ℓ ℝ) (b : κ → ℝ) (θMin θMax : ℓ → ℝ) (i : κ) :
    affineLowerBound A b θMin θMax i =
      b i + ∑ j : ℓ, A i j * (if 0 ≤ A i j then θMin j else θMax j) := rfl
/-- Componentwise upper bound on `θ ↦ A *ᵥ θ + b` over `[θMin, θMax]`. -/
def affineUpperBound (A : Matrix κ ℓ ℝ) (b : κ → ℝ) (θMin θMax : ℓ → ℝ) (i : κ) : ℝ :=
  b i + ∑ j : ℓ, A i j * (if 0 ≤ A i j then θMax j else θMin j)
/-- Definitional expansion of `affineUpperBound`. -/
theorem affineUpperBound_def (A : Matrix κ ℓ ℝ) (b : κ → ℝ) (θMin θMax : ℓ → ℝ) (i : κ) :
    affineUpperBound A b θMin θMax i =
      b i + ∑ j : ℓ, A i j * (if 0 ≤ A i j then θMax j else θMin j) := rfl

private lemma mul_ite_le_mul_of_mem_Icc {a lo hi x : ℝ} (hlo : lo ≤ x) (hhi : x ≤ hi) :
    a * (if 0 ≤ a then lo else hi) ≤ a * x := by
  split_ifs with ha
  · exact mul_le_mul_of_nonneg_left hlo ha
  · push Not at ha; exact mul_le_mul_of_nonpos_left hhi ha.le
private lemma mul_le_mul_ite_of_mem_Icc {a lo hi x : ℝ} (hlo : lo ≤ x) (hhi : x ≤ hi) :
    a * x ≤ a * (if 0 ≤ a then hi else lo) := by
  split_ifs with ha
  · exact mul_le_mul_of_nonneg_left hhi ha
  · push Not at ha; exact mul_le_mul_of_nonpos_left hlo ha.le

/-- Lower bound on `(A *ᵥ θ + b) i` when `θ` lies in `[θMin, θMax]`. -/
theorem affineLowerBound_le_mulVec_add (A : Matrix κ ℓ ℝ) (b : κ → ℝ)
    {θMin θMax θ : ℓ → ℝ} (hθ : ∀ j, θMin j ≤ θ j ∧ θ j ≤ θMax j) (i : κ) :
    affineLowerBound A b θMin θMax i ≤ (A *ᵥ θ + b) i := by
  rw [affineLowerBound_def, Pi.add_apply, add_comm ((A *ᵥ θ) i) (b i), Matrix.mulVec, dotProduct]
  exact add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦ mul_ite_le_mul_of_mem_Icc (hθ j).1 (hθ j).2)
/-- Upper bound on `(A *ᵥ θ + b) i` when `θ` lies in `[θMin, θMax]`. -/
theorem mulVec_add_le_affineUpperBound (A : Matrix κ ℓ ℝ) (b : κ → ℝ)
    {θMin θMax θ : ℓ → ℝ} (hθ : ∀ j, θMin j ≤ θ j ∧ θ j ≤ θMax j) (i : κ) :
    (A *ᵥ θ + b) i ≤ affineUpperBound A b θMin θMax i := by
  rw [affineUpperBound_def, Pi.add_apply, add_comm ((A *ᵥ θ) i) (b i), Matrix.mulVec, dotProduct]
  exact add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦ mul_le_mul_ite_of_mem_Icc (hθ j).1 (hθ j).2)
/-- Two-sided componentwise bounds on `A *ᵥ θ + b` for `θ ∈ [θMin, θMax]`. -/
theorem affineLowerBound_le_and_le_affineUpperBound (A : Matrix κ ℓ ℝ) (b : κ → ℝ)
    {θMin θMax θ : ℓ → ℝ} (hθ : ∀ j, θMin j ≤ θ j ∧ θ j ≤ θMax j) (i : κ) :
    affineLowerBound A b θMin θMax i ≤ (A *ᵥ θ + b) i ∧
      (A *ᵥ θ + b) i ≤ affineUpperBound A b θMin θMax i :=
  ⟨affineLowerBound_le_mulVec_add A b hθ i, mulVec_add_le_affineUpperBound A b hθ i⟩
/-- Affine parameter bound propagation for `y = A *ᵥ θ + b` over `[θMin, θMax]`. -/
theorem affine_bounds_of_mem_box (A : Matrix κ ℓ ℝ) (b : κ → ℝ)
    {θMin θMax θ : ℓ → ℝ} {y : κ → ℝ} (hθ : ∀ j, θMin j ≤ θ j ∧ θ j ≤ θMax j)
    (hy : y = A *ᵥ θ + b) (i : κ) :
    affineLowerBound A b θMin θMax i ≤ y i ∧ y i ≤ affineUpperBound A b θMin θMax i := by
  subst hy; exact affineLowerBound_le_and_le_affineUpperBound A b hθ i
/-- Propagated lower bound is at most propagated upper bound when `θMin ≤ θMax`. -/
theorem affineLowerBound_le_affineUpperBound (A : Matrix κ ℓ ℝ) (b : κ → ℝ)
    {θMin θMax : ℓ → ℝ} (h : ∀ j, θMin j ≤ θMax j) (i : κ) :
    affineLowerBound A b θMin θMax i ≤ affineUpperBound A b θMin θMax i :=
  have hmem : ∀ j, θMin j ≤ θMin j ∧ θMin j ≤ θMax j := fun j ↦ ⟨le_rfl, h j⟩
  (affineLowerBound_le_mulVec_add A b hmem i).trans (mulVec_add_le_affineUpperBound A b hmem i)

/-- `affineLowerMinimizer A θMin θMax i` attains `affineLowerBound A b θMin θMax i`. -/
theorem mulVec_add_affineLowerMinimizer (A : Matrix κ ℓ ℝ) (b : κ → ℝ)
    (θMin θMax : ℓ → ℝ) (i : κ) :
    (A *ᵥ affineLowerMinimizer A θMin θMax i + b) i = affineLowerBound A b θMin θMax i := by
  simp [affineLowerBound_def, Matrix.mulVec, dotProduct, add_comm (b i)]
/-- Sharpness of `affineLowerBound`: existence of a box point attaining the lower bound. -/
theorem exists_mem_box_eq_affineLowerBound (A : Matrix κ ℓ ℝ) (b : κ → ℝ)
    {θMin θMax : ℓ → ℝ} (h : ∀ j, θMin j ≤ θMax j) (i : κ) :
    ∃ θ : ℓ → ℝ, (∀ j, θMin j ≤ θ j ∧ θ j ≤ θMax j) ∧
      (A *ᵥ θ + b) i = affineLowerBound A b θMin θMax i :=
  ⟨affineLowerMinimizer A θMin θMax i, affineLowerMinimizer_mem_box A h i,
    mulVec_add_affineLowerMinimizer A b θMin θMax i⟩
/-- `affineUpperMaximizer A θMin θMax i` attains `affineUpperBound A b θMin θMax i`. -/
theorem mulVec_add_affineUpperMaximizer (A : Matrix κ ℓ ℝ) (b : κ → ℝ)
    (θMin θMax : ℓ → ℝ) (i : κ) :
    (A *ᵥ affineUpperMaximizer A θMin θMax i + b) i = affineUpperBound A b θMin θMax i := by
  simp [affineUpperBound_def, Matrix.mulVec, dotProduct, add_comm (b i)]
/-- Sharpness of `affineUpperBound`: existence of a box point attaining the upper bound. -/
theorem exists_mem_box_eq_affineUpperBound (A : Matrix κ ℓ ℝ) (b : κ → ℝ)
    {θMin θMax : ℓ → ℝ} (h : ∀ j, θMin j ≤ θMax j) (i : κ) :
    ∃ θ : ℓ → ℝ, (∀ j, θMin j ≤ θ j ∧ θ j ≤ θMax j) ∧
      (A *ᵥ θ + b) i = affineUpperBound A b θMin θMax i :=
  ⟨affineUpperMaximizer A θMin θMax i, affineUpperMaximizer_mem_box A h i,
    mulVec_add_affineUpperMaximizer A b θMin θMax i⟩

/-- Closed real interval enclosing `(A *ᵥ θ + b) i` over the interval box `θBox`. -/
def affineIntervalBound (A : Matrix κ ℓ ℝ) (b : κ → ℝ)
    (θBox : ℓ → NumericalAnalysis.RealInterval) (i : κ) : NumericalAnalysis.RealInterval where
  lo := affineLowerBound A b (fun j ↦ (θBox j).lo) (fun j ↦ (θBox j).hi) i
  hi := affineUpperBound A b (fun j ↦ (θBox j).lo) (fun j ↦ (θBox j).hi) i
  le := affineLowerBound_le_affineUpperBound A b (fun j ↦ (θBox j).le) i
/-- Lower endpoint of `affineIntervalBound`. -/
@[simp, grind =] theorem affineIntervalBound_lo (A : Matrix κ ℓ ℝ) (b : κ → ℝ)
    (θBox : ℓ → NumericalAnalysis.RealInterval) (i : κ) :
    (affineIntervalBound A b θBox i).lo =
      affineLowerBound A b (fun j ↦ (θBox j).lo) (fun j ↦ (θBox j).hi) i := rfl
/-- Upper endpoint of `affineIntervalBound`. -/
@[simp, grind =] theorem affineIntervalBound_hi (A : Matrix κ ℓ ℝ) (b : κ → ℝ)
    (θBox : ℓ → NumericalAnalysis.RealInterval) (i : κ) :
    (affineIntervalBound A b θBox i).hi =
      affineUpperBound A b (fun j ↦ (θBox j).lo) (fun j ↦ (θBox j).hi) i := rfl
/-- Soundness of `affineIntervalBound`: if `θ j ∈ θBox j` for all `j`, then `(A *ᵥ θ + b) i`
belongs to `affineIntervalBound A b θBox i`. -/
theorem mem_affineIntervalBound (A : Matrix κ ℓ ℝ) (b : κ → ℝ)
    (θBox : ℓ → NumericalAnalysis.RealInterval) {θ : ℓ → ℝ}
    (hθ : ∀ j, (θBox j).mem (θ j)) (i : κ) :
    (affineIntervalBound A b θBox i).mem ((A *ᵥ θ + b) i) :=
  affineLowerBound_le_and_le_affineUpperBound A b hθ i
/-- Exact image characterization of `affineIntervalBound`: `y ∈ affineIntervalBound A b θBox i`
iff `y = (A *ᵥ θ + b) i` for some `θ` in `θBox`. -/
theorem mem_affineIntervalBound_iff_exists (A : Matrix κ ℓ ℝ) (b : κ → ℝ)
    (θBox : ℓ → NumericalAnalysis.RealInterval) (i : κ) (y : ℝ) :
    (affineIntervalBound A b θBox i).mem y ↔
      ∃ θ : ℓ → ℝ, (∀ j, (θBox j).mem (θ j)) ∧ (A *ᵥ θ + b) i = y := by
  constructor
  · rintro ⟨hlo, hhi⟩
    obtain ⟨θ₀, hθ₀, hv₀⟩ := exists_mem_box_eq_affineLowerBound A b (fun j ↦ (θBox j).le) i
    obtain ⟨θ₁, hθ₁, hv₁⟩ := exists_mem_box_eq_affineUpperBound A b (fun j ↦ (θBox j).le) i
    change (A *ᵥ θ₀ + b) i = (affineIntervalBound A b θBox i).lo at hv₀
    change (A *ᵥ θ₁ + b) i = (affineIntervalBound A b θBox i).hi at hv₁
    set lo := (affineIntervalBound A b θBox i).lo
    set hi := (affineIntervalBound A b θBox i).hi
    rcases eq_or_lt_of_le (affineIntervalBound A b θBox i).le with heq | hlt
    · exact ⟨θ₀, hθ₀, by linarith⟩
    · have hpos : 0 < hi - lo := sub_pos.mpr hlt
      set t : ℝ := (y - lo) / (hi - lo)
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hlo) hpos.le
      have ht1 : t ≤ 1 := (div_le_one hpos).mpr (sub_le_sub_right hhi lo)
      refine ⟨fun j ↦ (1 - t) * θ₀ j + t * θ₁ j, fun j ↦ ⟨?_, ?_⟩, ?_⟩
      · nlinarith [(hθ₀ j).1, (hθ₁ j).1]
      · nlinarith [(hθ₀ j).2, (hθ₁ j).2]
      · have hlin : (A *ᵥ (fun j ↦ (1 - t) * θ₀ j + t * θ₁ j) + b) i =
            (1 - t) * (A *ᵥ θ₀ + b) i + t * (A *ᵥ θ₁ + b) i := by
          simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
          have hsum : (∑ j : ℓ, A i j * ((1 - t) * θ₀ j + t * θ₁ j)) =
              (1 - t) * (∑ j : ℓ, A i j * θ₀ j) + t * (∑ j : ℓ, A i j * θ₁ j) := by
            simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
          rw [hsum]; ring
        rw [hlin, hv₀, hv₁]
        have ht_mul : t * (hi - lo) = y - lo := div_mul_cancel₀ (y - lo) hpos.ne'
        linarith
  · rintro ⟨θ, hθ, rfl⟩; exact mem_affineIntervalBound A b θBox hθ i
/-- Exact box tightness (interval hull property) of `affineIntervalBound`. -/
theorem affineIntervalBound_isExactBox (A : Matrix κ ℓ ℝ) (b : κ → ℝ)
    (θBox : ℓ → NumericalAnalysis.RealInterval) (i : κ) :
    (∀ θ : ℓ → ℝ, (∀ j, (θBox j).mem (θ j)) →
      (affineIntervalBound A b θBox i).mem ((A *ᵥ θ + b) i)) ∧
    (∃ θ : ℓ → ℝ, (∀ j, (θBox j).mem (θ j)) ∧
      (A *ᵥ θ + b) i = (affineIntervalBound A b θBox i).lo) ∧
    (∃ θ : ℓ → ℝ, (∀ j, (θBox j).mem (θ j)) ∧
      (A *ᵥ θ + b) i = (affineIntervalBound A b θBox i).hi) ∧
    (∀ I : NumericalAnalysis.RealInterval,
      (∀ θ : ℓ → ℝ, (∀ j, (θBox j).mem (θ j)) → I.mem ((A *ᵥ θ + b) i)) →
      I.lo ≤ (affineIntervalBound A b θBox i).lo ∧
        (affineIntervalBound A b θBox i).hi ≤ I.hi) := by
  refine ⟨fun θ hθ ↦ mem_affineIntervalBound A b θBox hθ i,
    exists_mem_box_eq_affineLowerBound A b (fun j ↦ (θBox j).le) i,
    exists_mem_box_eq_affineUpperBound A b (fun j ↦ (θBox j).le) i,
    fun I hI ↦ ?_⟩
  obtain ⟨θ₀, hθ₀, hv₀⟩ := exists_mem_box_eq_affineLowerBound A b (fun j ↦ (θBox j).le) i
  obtain ⟨θ₁, hθ₁, hv₁⟩ := exists_mem_box_eq_affineUpperBound A b (fun j ↦ (θBox j).le) i
  change (A *ᵥ θ₀ + b) i = (affineIntervalBound A b θBox i).lo at hv₀
  change (A *ᵥ θ₁ + b) i = (affineIntervalBound A b θBox i).hi at hv₁
  exact ⟨hv₀ ▸ (hI θ₀ hθ₀).1, hv₁ ▸ (hI θ₁ hθ₁).2⟩

end AffineBounds

/-! ### 2. Discounted row-stochastic resolvent bounds -/

section DiscountedResolvent

variable {ι : Type*} [Fintype ι]

/-- On a nonempty finite index type, the Perron root of any entrywise nonnegative matrix is bounded
above by any uniform upper bound on its row sums. -/
theorem perronRoot_le_of_rowSum_le [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {α : ℝ} (hrow : ∀ i, ∑ j, A i j ≤ α) : A.perronRoot ≤ α := by
  classical
  exact le_of_forall_gt_imp_ge_of_dense fun θ hθ ↦ by
    simpa using (Matrix.perronRoot_lt_of_pow_rowSum_lt hA Nat.one_pos fun i ↦ by
      rw [pow_one]; exact (hrow i).trans_lt hθ).le

/-- On a nonempty finite index type, an entrywise nonnegative matrix with constant row sum `α ≥ 0`
has Perron root equal to `α`. -/
theorem perronRoot_eq_of_rowSum_eq [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {α : ℝ} (hα : 0 ≤ α) (hrow : ∀ i, ∑ j, A i j = α) :
    A.perronRoot = α :=
  le_antisymm (perronRoot_le_of_rowSum_le hA fun i ↦ (hrow i).le)
    (Matrix.le_perronRoot_of_le_rowSum hA hα fun i ↦ (hrow i).ge)

variable [DecidableEq ι]

/-- On a nonempty finite index type, scaling a row-stochastic matrix `P` by `lam ≥ 0` scales its
Perron root to `lam * P.perronRoot = lam`. -/
theorem perronRoot_smul_of_mem_rowStochastic [Nonempty ι] {P : Matrix ι ι ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ ι) {lam : ℝ} (hlam : 0 ≤ lam) :
    (lam • P).perronRoot = lam * P.perronRoot := by
  have hnn : ∀ i j, 0 ≤ (lam • P) i j := fun _ _ ↦
    mul_nonneg hlam (Matrix.nonneg_of_mem_rowStochastic hP)
  have hrow : ∀ i, ∑ j, (lam • P) i j = lam := fun i ↦ by
    simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum,
      Matrix.sum_row_of_mem_rowStochastic hP i, mul_one]
  rw [perronRoot_eq_of_rowSum_eq hnn hlam hrow,
    Matrix.perronRoot_eq_one_of_mem_rowStochastic hP, mul_one]

/-- For any row-stochastic matrix `P` and discount factor `lam ∈ (0, 1)`, the discounted Bellman
operator `1 - lam • P` is a nonsingular M-matrix. -/
theorem isNonsingularMMatrix_one_sub_smul_of_mem_rowStochastic {P : Matrix ι ι ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ ι) {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    ((1 : Matrix ι ι ℝ) - lam • P).IsNonsingularMMatrix :=
  ⟨1, lam • P, zero_le_one, fun _ _ ↦ mul_nonneg hlam.1.le (Matrix.nonneg_of_mem_rowStochastic hP),
    perronRoot_smul_lt_one_of_mem_rowStochastic hP hlam, by simp⟩

/-- Neumann series expansion of the discounted resolvent inverse:
`∑' k, (lam ^ k) • (P ^ k) = (1 - lam • P)⁻¹` for `P ∈ Matrix.rowStochastic ℝ ι` and
`lam ∈ (0, 1)`. -/
theorem hasSum_smul_pow_inv_one_sub_smul_of_mem_rowStochastic {P : Matrix ι ι ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ ι) {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    HasSum (fun k : ℕ ↦ (lam ^ k) • (P ^ k)) ((1 : Matrix ι ι ℝ) - lam • P)⁻¹ := by
  simpa only [smul_pow] using
    Matrix.hasSum_pow_inv_one_sub_of_perronRoot_lt_one
      (perronRoot_smul_lt_one_of_mem_rowStochastic hP hlam)

private lemma hasSum_inv_one_sub_smul_apply_of_mem_rowStochastic {P : Matrix ι ι ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ ι) {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (i j : ι) :
    HasSum (fun k : ℕ ↦ lam ^ k * (P ^ k) i j) (((1 : Matrix ι ι ℝ) - lam • P)⁻¹ i j) := by
  simpa only [Matrix.smul_apply, smul_eq_mul] using
    Pi.hasSum.mp (Pi.hasSum.mp (hasSum_smul_pow_inv_one_sub_smul_of_mem_rowStochastic hP hlam) i) j

/-- Every entry of `((1 - lam • P)⁻¹)` is nonnegative when `P` is row-stochastic and
`lam ∈ (0, 1)`. -/
theorem inv_one_sub_smul_nonneg_of_mem_rowStochastic {P : Matrix ι ι ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ ι) {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (i j : ι) :
    0 ≤ ((1 : Matrix ι ι ℝ) - lam • P)⁻¹ i j :=
  Matrix.inv_one_sub_nonneg_of_perronRoot_lt_one
    (fun _ _ ↦ mul_nonneg hlam.1.le (Matrix.nonneg_of_mem_rowStochastic hP))
    (perronRoot_smul_lt_one_of_mem_rowStochastic hP hlam) i j

/-- Every row of `((1 - lam • P)⁻¹)` sums to `1 / (1 - lam)` when `P` is row-stochastic and
`lam ∈ (0, 1)`. -/
theorem rowSum_inv_one_sub_smul_of_mem_rowStochastic {P : Matrix ι ι ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ ι) {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (i : ι) :
    ∑ j : ι, ((1 : Matrix ι ι ℝ) - lam • P)⁻¹ i j = 1 / (1 - lam) := by
  have hsum : HasSum (fun k : ℕ ↦ ∑ j : ι, lam ^ k * (P ^ k) i j)
      (∑ j : ι, ((1 : Matrix ι ι ℝ) - lam • P)⁻¹ i j) :=
    hasSum_sum fun j _ ↦ hasSum_inv_one_sub_smul_apply_of_mem_rowStochastic hP hlam i j
  have hterm : (fun k : ℕ ↦ ∑ j : ι, lam ^ k * (P ^ k) i j) = fun k : ℕ ↦ lam ^ k := by
    ext k; rw [← Finset.mul_sum, Matrix.sum_row_of_mem_rowStochastic (Submonoid.pow_mem _ hP k) i,
      mul_one]
  rw [hterm] at hsum; rw [hsum.unique (hasSum_geometric_of_lt_one hlam.1.le hlam.2), one_div]

/-- Action of `((1 - lam • P)⁻¹)` on the all-ones vector `1` yields `(1 / (1 - lam)) • 1`. -/
theorem inv_one_sub_smul_mulVec_one_of_mem_rowStochastic {P : Matrix ι ι ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ ι) {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    ((1 : Matrix ι ι ℝ) - lam • P)⁻¹ *ᵥ 1 = (1 / (1 - lam)) • (1 : ι → ℝ) := by
  ext i; simp [Matrix.mulVec, dotProduct, rowSum_inv_one_sub_smul_of_mem_rowStochastic hP hlam i]

/-- Every entry of `((1 - lam • P)⁻¹)` is bounded above by `1 / (1 - lam)` when `P` is
row-stochastic and `lam ∈ (0, 1)`. -/
theorem inv_one_sub_smul_le_of_mem_rowStochastic {P : Matrix ι ι ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ ι) {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (i j : ι) :
    ((1 : Matrix ι ι ℝ) - lam • P)⁻¹ i j ≤ 1 / (1 - lam) := by
  rw [← rowSum_inv_one_sub_smul_of_mem_rowStochastic hP hlam i]
  exact Finset.single_le_sum
    (fun k _ ↦ inv_one_sub_smul_nonneg_of_mem_rowStochastic hP hlam i k) (Finset.mem_univ j)

/-- Every entry of `((1 - lam • P)⁻¹)` lies in `[0, 1 / (1 - lam)]` when `P` is row-stochastic and
`lam ∈ (0, 1)`. -/
theorem inv_one_sub_smul_mem_Icc_of_mem_rowStochastic {P : Matrix ι ι ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ ι) {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (i j : ι) :
    ((1 : Matrix ι ι ℝ) - lam • P)⁻¹ i j ∈ Set.Icc 0 (1 / (1 - lam)) :=
  ⟨inv_one_sub_smul_nonneg_of_mem_rowStochastic hP hlam i j,
    inv_one_sub_smul_le_of_mem_rowStochastic hP hlam i j⟩

/-- Combined discounted resolvent bounds for a row-stochastic matrix `P` and discount factor
`lam ∈ (0, 1)`: every entry of `(1 - lam • P)⁻¹` lies in `[0, 1 / (1 - lam)]` and every row sum
equals `1 / (1 - lam)`. -/
theorem inverse_bounds_of_mem_rowStochastic {P : Matrix ι ι ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ ι) {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    (∀ i j : ι, ((1 : Matrix ι ι ℝ) - lam • P)⁻¹ i j ∈ Set.Icc 0 (1 / (1 - lam))) ∧
      ∀ i : ι, ∑ j : ι, ((1 : Matrix ι ι ℝ) - lam • P)⁻¹ i j = 1 / (1 - lam) :=
  ⟨inv_one_sub_smul_mem_Icc_of_mem_rowStochastic hP hlam,
    rowSum_inv_one_sub_smul_of_mem_rowStochastic hP hlam⟩

end DiscountedResolvent

/-! ### 3. Initial discounted value-vector bounds -/

section DiscountedValueBounds

variable {ι : Type*} [Fintype ι]

section VecExtrema

variable [Nonempty ι]

/-- Minimum entry `min_j u_j` of a real vector on a nonempty finite index type. -/
def minVecEntry (u : ι → ℝ) : ℝ := Finset.univ.inf' Finset.univ_nonempty u
/-- Definitional expansion of `minVecEntry`. -/
theorem minVecEntry_def (u : ι → ℝ) :
    minVecEntry u = Finset.univ.inf' Finset.univ_nonempty u := rfl
/-- `minVecEntry u` is a lower bound on every component `u i`. -/
theorem minVecEntry_le (u : ι → ℝ) (i : ι) : minVecEntry u ≤ u i :=
  Finset.inf'_le u (Finset.mem_univ i)
/-- Universal property of `minVecEntry u` as the greatest lower bound of the entries of `u`. -/
@[simp, grind =] theorem le_minVecEntry_iff {u : ι → ℝ} {c : ℝ} :
    c ≤ minVecEntry u ↔ ∀ i, c ≤ u i := by simp [minVecEntry_def]
/-- `minVecEntry u` is attained at some coordinate `i : ι`. -/
theorem exists_eq_minVecEntry (u : ι → ℝ) : ∃ i : ι, u i = minVecEntry u := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty u; exact ⟨i, hi.symm⟩
/-- Maximum entry `max_j u_j` of a real vector on a nonempty finite index type. -/
def maxVecEntry (u : ι → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty u
/-- Definitional expansion of `maxVecEntry`. -/
theorem maxVecEntry_def (u : ι → ℝ) :
    maxVecEntry u = Finset.univ.sup' Finset.univ_nonempty u := rfl
/-- `maxVecEntry u` is an upper bound on every component `u i`. -/
theorem le_maxVecEntry (u : ι → ℝ) (i : ι) : u i ≤ maxVecEntry u :=
  Finset.le_sup' u (Finset.mem_univ i)
/-- Universal property of `maxVecEntry u` as the least upper bound of the entries of `u`. -/
@[simp, grind =] theorem maxVecEntry_le_iff {u : ι → ℝ} {c : ℝ} :
    maxVecEntry u ≤ c ↔ ∀ i, u i ≤ c := by simp [maxVecEntry_def]
/-- `maxVecEntry u` is attained at some coordinate `i : ι`. -/
theorem exists_eq_maxVecEntry (u : ι → ℝ) : ∃ i : ι, u i = maxVecEntry u := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty u; exact ⟨i, hi.symm⟩
/-- If `u ≤ v` entrywise, then `minVecEntry u ≤ maxVecEntry v`. -/
theorem minVecEntry_le_maxVecEntry {u v : ι → ℝ} (h : ∀ i, u i ≤ v i) :
    minVecEntry u ≤ maxVecEntry v :=
  let ⟨i₀⟩ := ‹Nonempty ι›; (minVecEntry_le u i₀).trans ((h i₀).trans (le_maxVecEntry v i₀))
/-- Minimum entry of a constant vector `(fun _ ↦ c)` is `c`. -/
@[simp] theorem minVecEntry_const (c : ℝ) : minVecEntry (fun _ : ι ↦ c) = c :=
  le_antisymm (minVecEntry_le (fun _ : ι ↦ c) (Classical.arbitrary ι))
    (le_minVecEntry_iff.mpr fun _ ↦ le_rfl)
/-- Maximum entry of a constant vector `(fun _ ↦ c)` is `c`. -/
@[simp] theorem maxVecEntry_const (c : ℝ) : maxVecEntry (fun _ : ι ↦ c) = c :=
  le_antisymm (maxVecEntry_le_iff.mpr fun _ ↦ le_rfl)
    (le_maxVecEntry (fun _ : ι ↦ c) (Classical.arbitrary ι))

end VecExtrema

variable [DecidableEq ι]

/-- Discounted Bellman equation `v = lam • (P *ᵥ v) + r` iff `v = ((1 - lam • P)⁻¹) *ᵥ r`. -/
theorem bellman_eq_iff_eq_inv_one_sub_smul_mulVec {P : Matrix ι ι ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ ι) {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1)
    (v r : ι → ℝ) :
    v = lam • (P *ᵥ v) + r ↔ v = ((1 : Matrix ι ι ℝ) - lam • P)⁻¹ *ᵥ r := by
  have hdet : IsUnit ((1 : Matrix ι ι ℝ) - lam • P).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_smul_of_mem_rowStochastic hP hlam)
  have hsub : v = lam • (P *ᵥ v) + r ↔ ((1 : Matrix ι ι ℝ) - lam • P) *ᵥ v = r := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, sub_eq_iff_eq_add, add_comm r]
  rw [hsub]
  exact ⟨fun hr ↦ by rw [← hr, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
      Matrix.one_mulVec],
    by rintro rfl; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]⟩
/-- Initial componentwise value-vector bounds for `v = (1 - lam • P)⁻¹ *ᵥ r`. -/
theorem v_bounds_of_mem_rowStochastic [Nonempty ι] {P : Matrix ι ι ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ ι) {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1)
    {r rMin rMax : ι → ℝ} (hr : ∀ i, rMin i ≤ r i ∧ r i ≤ rMax i) (i : ι) :
    (1 / (1 - lam)) * minVecEntry rMin ≤ (((1 : Matrix ι ι ℝ) - lam • P)⁻¹ *ᵥ r) i ∧
      (((1 : Matrix ι ι ℝ) - lam • P)⁻¹ *ᵥ r) i ≤ (1 / (1 - lam)) * maxVecEntry rMax := by
  have hrow := rowSum_inv_one_sub_smul_of_mem_rowStochastic hP hlam i
  have hnn : ∀ j, 0 ≤ ((1 : Matrix ι ι ℝ) - lam • P)⁻¹ i j :=
    inv_one_sub_smul_nonneg_of_mem_rowStochastic hP hlam i
  simp only [Matrix.mulVec, dotProduct]
  refine ⟨?_, ?_⟩
  · rw [← hrow, Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left ((minVecEntry_le rMin j).trans (hr j).1) (hnn j)
  · rw [← hrow, Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left ((hr j).2.trans (le_maxVecEntry rMax j)) (hnn j)
/-- Initial componentwise value-vector bounds for any solution `v` of `v = lam • (P *ᵥ v) + r`. -/
theorem v_bounds_of_bellman_eq [Nonempty ι] {P : Matrix ι ι ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ ι) {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1)
    {v r rMin rMax : ι → ℝ} (hv : v = lam • (P *ᵥ v) + r)
    (hr : ∀ i, rMin i ≤ r i ∧ r i ≤ rMax i) (i : ι) :
    (1 / (1 - lam)) * minVecEntry rMin ≤ v i ∧ v i ≤ (1 / (1 - lam)) * maxVecEntry rMax := by
  rw [(bellman_eq_iff_eq_inv_one_sub_smul_mulVec hP hlam v r).mp hv]
  exact v_bounds_of_mem_rowStochastic hP hlam hr i
/-- Sharpness of discounted value bounds for a constant reward vector `r = fun _ ↦ c`. -/
theorem inv_one_sub_smul_mulVec_const_of_mem_rowStochastic {P : Matrix ι ι ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ ι) {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1)
    (c : ℝ) (i : ι) :
    (((1 : Matrix ι ι ℝ) - lam • P)⁻¹ *ᵥ fun _ ↦ c) i = (1 / (1 - lam)) * c := by
  simp only [Matrix.mulVec, dotProduct, ← Finset.sum_mul,
    rowSum_inv_one_sub_smul_of_mem_rowStochastic hP hlam i]

end DiscountedValueBounds

/-! ### 4. Strictly row-substochastic resolvent bounds -/

section StrictlyRowSubstochasticResolvent

variable {τ : Type*} [Fintype τ]

/-- Every entry of a strictly row-substochastic nonnegative matrix lies in `[0, 1]`. -/
theorem entry_mem_Icc_of_strictlyRowSubstochastic {Q : Matrix τ τ ℝ}
    (hQ_nonneg : ∀ i j, 0 ≤ Q i j) (hQ_row : ∀ i, ∑ j, Q i j < 1) (i j : τ) :
    Q i j ∈ Set.Icc 0 1 :=
  ⟨hQ_nonneg i j,
    (Finset.single_le_sum (fun k _ ↦ hQ_nonneg i k) (Finset.mem_univ j)).trans (hQ_row i).le⟩

variable [Nonempty τ]

/-- Maximum row sum `α = max_i ∑_j Q_{ij}` of `Q` on a nonempty finite index type. -/
def maxRowSum (Q : Matrix τ τ ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ j, Q i j
/-- Definitional expansion of `maxRowSum`. -/
theorem maxRowSum_def (Q : Matrix τ τ ℝ) :
    maxRowSum Q = Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ j, Q i j := rfl
/-- Every row sum of `Q` is bounded above by `maxRowSum Q`. -/
theorem rowSum_le_maxRowSum (Q : Matrix τ τ ℝ) (i : τ) : ∑ j, Q i j ≤ maxRowSum Q :=
  Finset.le_sup' (fun i ↦ ∑ j, Q i j) (Finset.mem_univ i)
/-- Universal property of `maxRowSum Q`. -/
@[simp, grind =] theorem maxRowSum_le_iff {Q : Matrix τ τ ℝ} {c : ℝ} :
    maxRowSum Q ≤ c ↔ ∀ i, ∑ j, Q i j ≤ c := by simp [maxRowSum_def]
/-- `maxRowSum Q < c` iff every row sum of `Q` is strictly less than `c`. -/
@[simp, grind =] theorem maxRowSum_lt_iff {Q : Matrix τ τ ℝ} {c : ℝ} :
    maxRowSum Q < c ↔ ∀ i, ∑ j, Q i j < c := by simp [maxRowSum_def]
/-- `maxRowSum Q` is attained by the row sum of some row `i : τ`. -/
theorem exists_rowSum_eq_maxRowSum (Q : Matrix τ τ ℝ) : ∃ i : τ, ∑ j, Q i j = maxRowSum Q := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun i ↦ ∑ j, Q i j
  exact ⟨i, hi.symm⟩
/-- Nonnegativity of `maxRowSum Q` for entrywise nonnegative `Q`. -/
theorem maxRowSum_nonneg {Q : Matrix τ τ ℝ} (hQ : ∀ i j, 0 ≤ Q i j) : 0 ≤ maxRowSum Q :=
  let ⟨i₀⟩ := ‹Nonempty τ›; (Finset.sum_nonneg fun j _ ↦ hQ i₀ j).trans (rowSum_le_maxRowSum Q i₀)
/-- Monotonicity of `maxRowSum` under entrywise inequality. -/
theorem maxRowSum_mono {Q₁ Q₂ : Matrix τ τ ℝ} (h : ∀ i j, Q₁ i j ≤ Q₂ i j) :
    maxRowSum Q₁ ≤ maxRowSum Q₂ :=
  maxRowSum_le_iff.mpr fun i ↦ (Finset.sum_le_sum fun j _ ↦ h i j).trans (rowSum_le_maxRowSum Q₂ i)
/-- Perron root of an entrywise nonnegative matrix is at most `maxRowSum Q`. -/
theorem perronRoot_le_maxRowSum {Q : Matrix τ τ ℝ} (hQ_nonneg : ∀ i j, 0 ≤ Q i j) :
    Q.perronRoot ≤ maxRowSum Q := perronRoot_le_of_rowSum_le hQ_nonneg (rowSum_le_maxRowSum Q)
/-- Perron root of a strictly row-substochastic matrix is strictly less than `1`. -/
theorem perronRoot_lt_one_of_strictlyRowSubstochastic {Q : Matrix τ τ ℝ}
    (hQ_nonneg : ∀ i j, 0 ≤ Q i j) (hQ_row : ∀ i, ∑ j, Q i j < 1) : Q.perronRoot < 1 :=
  (perronRoot_le_maxRowSum hQ_nonneg).trans_lt (maxRowSum_lt_iff.mpr hQ_row)

variable [DecidableEq τ]

/-- `1 - Q` is a nonsingular M-matrix when `Q` is strictly row-substochastic. -/
theorem isNonsingularMMatrix_one_sub_of_strictlyRowSubstochastic {Q : Matrix τ τ ℝ}
    (hQ_nonneg : ∀ i j, 0 ≤ Q i j) (hQ_row : ∀ i, ∑ j, Q i j < 1) :
    ((1 : Matrix τ τ ℝ) - Q).IsNonsingularMMatrix :=
  ⟨1, Q, zero_le_one, hQ_nonneg, perronRoot_lt_one_of_strictlyRowSubstochastic hQ_nonneg hQ_row,
    by simp⟩
/-- `1 - Q` is a unit when `Q` is strictly row-substochastic. -/
private lemma isUnit_one_sub_of_strictlyRowSubstochastic {Q : Matrix τ τ ℝ}
    (hQ_nonneg : ∀ i j, 0 ≤ Q i j) (hQ_row : ∀ i, ∑ j, Q i j < 1) :
    IsUnit ((1 : Matrix τ τ ℝ) - Q) :=
  Matrix.isUnit_one_sub_of_perronRoot_lt_one
    (perronRoot_lt_one_of_strictlyRowSubstochastic hQ_nonneg hQ_row)
/-- Neumann series `∑' k, Q ^ k` converges to `(1 - Q)⁻¹`. -/
private lemma hasSum_pow_inv_one_sub_of_strictlyRowSubstochastic {Q : Matrix τ τ ℝ}
    (hQ_nonneg : ∀ i j, 0 ≤ Q i j) (hQ_row : ∀ i, ∑ j, Q i j < 1) :
    HasSum (fun k : ℕ ↦ Q ^ k) ((1 : Matrix τ τ ℝ) - Q)⁻¹ :=
  Matrix.hasSum_pow_inv_one_sub_of_perronRoot_lt_one
    (perronRoot_lt_one_of_strictlyRowSubstochastic hQ_nonneg hQ_row)

private lemma hasSum_inv_one_sub_apply_of_strictlyRowSubstochastic {Q : Matrix τ τ ℝ}
    (hQ_nonneg : ∀ i j, 0 ≤ Q i j) (hQ_row : ∀ i, ∑ j, Q i j < 1) (i j : τ) :
    HasSum (fun k : ℕ ↦ (Q ^ k) i j) (((1 : Matrix τ τ ℝ) - Q)⁻¹ i j) :=
  Pi.hasSum.mp
    (Pi.hasSum.mp (hasSum_pow_inv_one_sub_of_strictlyRowSubstochastic hQ_nonneg hQ_row) i) j

/-- Entrywise nonnegativity of `(1 - Q)⁻¹` for strictly row-substochastic `Q`. -/
private lemma inv_one_sub_nonneg_of_strictlyRowSubstochastic {Q : Matrix τ τ ℝ}
    (hQ_nonneg : ∀ i j, 0 ≤ Q i j) (hQ_row : ∀ i, ∑ j, Q i j < 1) (i j : τ) :
    0 ≤ ((1 : Matrix τ τ ℝ) - Q)⁻¹ i j :=
  Matrix.inv_one_sub_nonneg_of_perronRoot_lt_one hQ_nonneg
    (perronRoot_lt_one_of_strictlyRowSubstochastic hQ_nonneg hQ_row) i j
/-- Row sums of `Q ^ k` are at most `α ^ k` when row sums of `Q` are at most `α`. -/
theorem rowSum_pow_le_of_rowSum_le {Q : Matrix τ τ ℝ} (hQ_nonneg : ∀ i j, 0 ≤ Q i j)
    {α : ℝ} (hQ_α : ∀ i, ∑ j, Q i j ≤ α) (k : ℕ) (i : τ) : ∑ j : τ, (Q ^ k) i j ≤ α ^ k := by
  have hα_nonneg : 0 ≤ α :=
    let ⟨i₀⟩ := ‹Nonempty τ›; (Finset.sum_nonneg fun j _ ↦ hQ_nonneg i₀ j).trans (hQ_α i₀)
  induction k generalizing i with
  | zero => simp [Matrix.one_apply]
  | succ k ih =>
    calc ∑ j : τ, (Q ^ (k + 1)) i j
        = ∑ l : τ, Q i l * ∑ j : τ, (Q ^ k) l j := by
          simp_rw [pow_succ', Matrix.mul_apply, Finset.mul_sum]; exact Finset.sum_comm
      _ ≤ ∑ l : τ, Q i l * α ^ k :=
          Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left (ih l) (hQ_nonneg i l)
      _ = (∑ l : τ, Q i l) * α ^ k := (Finset.sum_mul _ _ _).symm
      _ ≤ α * α ^ k := mul_le_mul_of_nonneg_right (hQ_α i) (pow_nonneg hα_nonneg k)
      _ = α ^ (k + 1) := (pow_succ' α k).symm
/-- Row sums of `(1 - Q)⁻¹` are at most `1 / (1 - α)` when row sums of `Q` are at most `α < 1`. -/
theorem rowSum_inv_one_sub_le_of_rowSum_le {Q : Matrix τ τ ℝ}
    (hQ_nonneg : ∀ i j, 0 ≤ Q i j) {α : ℝ} (hQ_α : ∀ i, ∑ j, Q i j ≤ α) (hα : α < 1) (i : τ) :
    ∑ j : τ, ((1 : Matrix τ τ ℝ) - Q)⁻¹ i j ≤ 1 / (1 - α) := by
  have hQ_row : ∀ l, ∑ j, Q l j < 1 := fun l ↦ (hQ_α l).trans_lt hα
  have hα_nonneg : 0 ≤ α :=
    let ⟨i₀⟩ := ‹Nonempty τ›; (Finset.sum_nonneg fun j _ ↦ hQ_nonneg i₀ j).trans (hQ_α i₀)
  have hsum : HasSum (fun k : ℕ ↦ ∑ j : τ, (Q ^ k) i j)
      (∑ j : τ, ((1 : Matrix τ τ ℝ) - Q)⁻¹ i j) :=
    hasSum_sum fun j _ ↦ hasSum_inv_one_sub_apply_of_strictlyRowSubstochastic hQ_nonneg hQ_row i j
  rw [one_div]; exact hasSum_le (fun k ↦ rowSum_pow_le_of_rowSum_le hQ_nonneg hQ_α k i) hsum
    (hasSum_geometric_of_lt_one hα_nonneg hα)
/-- Row sums of `(1 - Q)⁻¹` are at most `1 / (1 - maxRowSum Q)`. -/
theorem rowSum_inv_one_sub_le_of_strictlyRowSubstochastic {Q : Matrix τ τ ℝ}
    (hQ_nonneg : ∀ i j, 0 ≤ Q i j) (hQ_row : ∀ i, ∑ j, Q i j < 1) (i : τ) :
    ∑ j : τ, ((1 : Matrix τ τ ℝ) - Q)⁻¹ i j ≤ 1 / (1 - maxRowSum Q) :=
  rowSum_inv_one_sub_le_of_rowSum_le hQ_nonneg (rowSum_le_maxRowSum Q)
    (maxRowSum_lt_iff.mpr hQ_row) i
/-- Every diagonal entry of `(1 - Q)⁻¹` is at least `1` when `Q` is strictly row-substochastic. -/
theorem one_le_diag_inv_one_sub_of_strictlyRowSubstochastic {Q : Matrix τ τ ℝ}
    (hQ_nonneg : ∀ i j, 0 ≤ Q i j) (hQ_row : ∀ i, ∑ j, Q i j < 1) (i : τ) :
    1 ≤ ((1 : Matrix τ τ ℝ) - Q)⁻¹ i i := by
  have hsum := hasSum_inv_one_sub_apply_of_strictlyRowSubstochastic hQ_nonneg hQ_row i i
  rw [← hsum.tsum_eq]
  simpa using hsum.summable.le_tsum 0 fun k _ ↦ Matrix.pow_apply_nonneg hQ_nonneg k i i
/-- Every row sum of `(1 - Q)⁻¹` is at least `1` when `Q` is strictly row-substochastic. -/
theorem one_le_rowSum_inv_one_sub_of_strictlyRowSubstochastic {Q : Matrix τ τ ℝ}
    (hQ_nonneg : ∀ i j, 0 ≤ Q i j) (hQ_row : ∀ i, ∑ j, Q i j < 1) (i : τ) :
    1 ≤ ∑ j : τ, ((1 : Matrix τ τ ℝ) - Q)⁻¹ i j :=
  (one_le_diag_inv_one_sub_of_strictlyRowSubstochastic hQ_nonneg hQ_row i).trans
    (Finset.single_le_sum
      (fun j _ ↦ inv_one_sub_nonneg_of_strictlyRowSubstochastic hQ_nonneg hQ_row i j)
      (Finset.mem_univ i))
/-- Every entry of `(1 - Q)⁻¹` belongs to `[0, 1 / (1 - α)]` when row sums are at most `α < 1`. -/
theorem inv_one_sub_mem_Icc_of_rowSum_le {Q : Matrix τ τ ℝ}
    (hQ_nonneg : ∀ i j, 0 ≤ Q i j) {α : ℝ} (hQ_α : ∀ i, ∑ j, Q i j ≤ α) (hα : α < 1) (i j : τ) :
    ((1 : Matrix τ τ ℝ) - Q)⁻¹ i j ∈ Set.Icc 0 (1 / (1 - α)) := by
  have hQ_row : ∀ l, ∑ k, Q l k < 1 := fun l ↦ (hQ_α l).trans_lt hα
  exact ⟨inv_one_sub_nonneg_of_strictlyRowSubstochastic hQ_nonneg hQ_row i j,
    (Finset.single_le_sum
      (fun k _ ↦ inv_one_sub_nonneg_of_strictlyRowSubstochastic hQ_nonneg hQ_row i k)
      (Finset.mem_univ j)).trans (rowSum_inv_one_sub_le_of_rowSum_le hQ_nonneg hQ_α hα i)⟩
/-- Every entry of `(1 - Q)⁻¹` belongs to `[0, 1 / (1 - maxRowSum Q)]`. -/
theorem inv_one_sub_mem_Icc_of_strictlyRowSubstochastic {Q : Matrix τ τ ℝ}
    (hQ_nonneg : ∀ i j, 0 ≤ Q i j) (hQ_row : ∀ i, ∑ j, Q i j < 1) (i j : τ) :
    ((1 : Matrix τ τ ℝ) - Q)⁻¹ i j ∈ Set.Icc 0 (1 / (1 - maxRowSum Q)) :=
  inv_one_sub_mem_Icc_of_rowSum_le hQ_nonneg (rowSum_le_maxRowSum Q)
    (maxRowSum_lt_iff.mpr hQ_row) i j
/-- Combined five-part resolvent theorem for a strictly row-substochastic matrix `Q`. -/
theorem strictlyRowSubstochastic_resolvent_bounds {Q : Matrix τ τ ℝ}
    (hQ_nonneg : ∀ i j, 0 ≤ Q i j) (hQ_row : ∀ i, ∑ j, Q i j < 1) :
    Q.perronRoot < 1 ∧ ((1 : Matrix τ τ ℝ) - Q).IsNonsingularMMatrix ∧
      (∀ i j : τ, 0 ≤ ((1 : Matrix τ τ ℝ) - Q)⁻¹ i j) ∧
      (∀ i : τ, ∑ j : τ, ((1 : Matrix τ τ ℝ) - Q)⁻¹ i j ≤ 1 / (1 - maxRowSum Q)) ∧
      (∀ i j : τ, ((1 : Matrix τ τ ℝ) - Q)⁻¹ i j ∈ Set.Icc 0 (1 / (1 - maxRowSum Q))) :=
  ⟨perronRoot_lt_one_of_strictlyRowSubstochastic hQ_nonneg hQ_row,
    isNonsingularMMatrix_one_sub_of_strictlyRowSubstochastic hQ_nonneg hQ_row,
    inv_one_sub_nonneg_of_strictlyRowSubstochastic hQ_nonneg hQ_row,
    rowSum_inv_one_sub_le_of_strictlyRowSubstochastic hQ_nonneg hQ_row,
    inv_one_sub_mem_Icc_of_strictlyRowSubstochastic hQ_nonneg hQ_row⟩

end StrictlyRowSubstochasticResolvent

/-! ### 5. Reachability and hitting-time initial value bounds and errata counterexample -/

section ReachabilityAndHittingTimeBounds

variable {τ σ : Type*} [Fintype σ]

/-- Row-sum bounds on `R *ᵥ 1` when `R` is bounded entrywise by `RMin ≤ R ≤ RMax`. -/
theorem reachability_rowSum_bounds {R RMin RMax : Matrix τ σ ℝ}
    (hR : ∀ j k, RMin j k ≤ R j k ∧ R j k ≤ RMax j k) (j : τ) :
    ∑ k : σ, RMin j k ≤ (R *ᵥ 1) j ∧ (R *ᵥ 1) j ≤ ∑ k : σ, RMax j k := by
  simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one]
  exact ⟨Finset.sum_le_sum fun k _ ↦ (hR j k).1, Finset.sum_le_sum fun k _ ↦ (hR j k).2⟩

variable [Fintype τ] [DecidableEq τ] [Nonempty τ]

/-- Reachability value-vector bounds under any uniform row-sum bound `∑ j, Q i j ≤ α < 1`. -/
theorem reachability_v_bounds_uniform {Q : Matrix τ τ ℝ}
    (hQ_nonneg : ∀ i j, 0 ≤ Q i j) {α : ℝ} (hQ_α : ∀ i, ∑ j, Q i j ≤ α) (hα : α < 1)
    {R RMax : Matrix τ σ ℝ} (hR_nonneg : ∀ j k, 0 ≤ R j k)
    (hR_max : ∀ j k, R j k ≤ RMax j k) (i : τ) :
    0 ≤ (((1 : Matrix τ τ ℝ) - Q)⁻¹ *ᵥ (R *ᵥ 1)) i ∧
      (((1 : Matrix τ τ ℝ) - Q)⁻¹ *ᵥ (R *ᵥ 1)) i ≤
        (1 / (1 - α)) * maxVecEntry (fun j ↦ ∑ k, RMax j k) := by
  have hQ_row : ∀ l, ∑ j, Q l j < 1 := fun l ↦ (hQ_α l).trans_lt hα
  have hinv_nn : ∀ j, 0 ≤ ((1 : Matrix τ τ ℝ) - Q)⁻¹ i j :=
    inv_one_sub_nonneg_of_strictlyRowSubstochastic hQ_nonneg hQ_row i
  have hR1_nn : ∀ j, 0 ≤ (R *ᵥ 1) j := fun j ↦ by
    simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one]
    exact Finset.sum_nonneg fun k _ ↦ hR_nonneg j k
  have hR1_le : ∀ j, (R *ᵥ 1) j ≤ maxVecEntry (fun l ↦ ∑ k, RMax l k) := fun j ↦ by
    simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one]
    exact (Finset.sum_le_sum fun k _ ↦ hR_max j k).trans
      (le_maxVecEntry (fun l ↦ ∑ k, RMax l k) j)
  have hM_nn : 0 ≤ maxVecEntry (fun l ↦ ∑ k, RMax l k) :=
    let ⟨j₀⟩ := ‹Nonempty τ›; (hR1_nn j₀).trans (hR1_le j₀)
  simp only [Matrix.mulVec, dotProduct]
  refine ⟨Finset.sum_nonneg fun j _ ↦ mul_nonneg (hinv_nn j) (hR1_nn j), ?_⟩
  calc ∑ j : τ, ((1 : Matrix τ τ ℝ) - Q)⁻¹ i j * (R *ᵥ 1) j
      ≤ ∑ j : τ, ((1 : Matrix τ τ ℝ) - Q)⁻¹ i j * maxVecEntry (fun l ↦ ∑ k, RMax l k) :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hR1_le j) (hinv_nn j)
    _ = (∑ j : τ, ((1 : Matrix τ τ ℝ) - Q)⁻¹ i j) * maxVecEntry (fun l ↦ ∑ k, RMax l k) :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ (1 / (1 - α)) * maxVecEntry (fun l ↦ ∑ k, RMax l k) :=
        mul_le_mul_of_nonneg_right (rowSum_inv_one_sub_le_of_rowSum_le hQ_nonneg hQ_α hα i) hM_nn
/-- Reachability value-vector bounds using the exact maximum row sum `α = maxRowSum Q < 1`. -/
theorem reachability_v_bounds_maxRowSum {Q : Matrix τ τ ℝ}
    (hQ_nonneg : ∀ i j, 0 ≤ Q i j) (hQ_row : ∀ i, ∑ j, Q i j < 1)
    {R RMax : Matrix τ σ ℝ} (hR_nonneg : ∀ j k, 0 ≤ R j k)
    (hR_max : ∀ j k, R j k ≤ RMax j k) (i : τ) :
    0 ≤ (((1 : Matrix τ τ ℝ) - Q)⁻¹ *ᵥ (R *ᵥ 1)) i ∧
      (((1 : Matrix τ τ ℝ) - Q)⁻¹ *ᵥ (R *ᵥ 1)) i ≤
        (1 / (1 - maxRowSum Q)) * maxVecEntry (fun j ↦ ∑ k, RMax j k) :=
  reachability_v_bounds_uniform hQ_nonneg (rowSum_le_maxRowSum Q)
    (maxRowSum_lt_iff.mpr hQ_row) hR_nonneg hR_max i
/-- Reachability value-vector bounds using `α = maxRowSum QMax` when `maxRowSum QMax < 1`. -/
theorem reachability_v_bounds_upperMatrix {Q QMax : Matrix τ τ ℝ}
    (hQ_nonneg : ∀ i j, 0 ≤ Q i j) (hQ_le : ∀ i j, Q i j ≤ QMax i j)
    (hQMax_lt : maxRowSum QMax < 1)
    {R RMax : Matrix τ σ ℝ} (hR_nonneg : ∀ j k, 0 ≤ R j k)
    (hR_max : ∀ j k, R j k ≤ RMax j k) (i : τ) :
    0 ≤ (((1 : Matrix τ τ ℝ) - Q)⁻¹ *ᵥ (R *ᵥ 1)) i ∧
      (((1 : Matrix τ τ ℝ) - Q)⁻¹ *ᵥ (R *ᵥ 1)) i ≤
        (1 / (1 - maxRowSum QMax)) * maxVecEntry (fun j ↦ ∑ k, RMax j k) :=
  reachability_v_bounds_uniform hQ_nonneg
    (fun l ↦ (rowSum_le_maxRowSum Q l).trans (maxRowSum_mono hQ_le)) hQMax_lt hR_nonneg hR_max i
/-- Hitting-time value-vector bounds under any uniform row-sum bound `∑ j, Q i j ≤ α < 1`. -/
theorem hittingTime_v_bounds_uniform {Q : Matrix τ τ ℝ}
    (hQ_nonneg : ∀ i j, 0 ≤ Q i j) {α : ℝ} (hQ_α : ∀ i, ∑ j, Q i j ≤ α) (hα : α < 1) (i : τ) :
    0 ≤ (((1 : Matrix τ τ ℝ) - Q)⁻¹ *ᵥ 1) i ∧
      (((1 : Matrix τ τ ℝ) - Q)⁻¹ *ᵥ 1) i ≤ 1 / (1 - α) := by
  have hQ_row : ∀ l, ∑ j, Q l j < 1 := fun l ↦ (hQ_α l).trans_lt hα
  simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one]
  exact ⟨Finset.sum_nonneg fun j _ ↦
      inv_one_sub_nonneg_of_strictlyRowSubstochastic hQ_nonneg hQ_row i j,
    rowSum_inv_one_sub_le_of_rowSum_le hQ_nonneg hQ_α hα i⟩
/-- Hitting-time value-vector bounds using the exact maximum row sum `α = maxRowSum Q < 1`. -/
theorem hittingTime_v_bounds_maxRowSum {Q : Matrix τ τ ℝ}
    (hQ_nonneg : ∀ i j, 0 ≤ Q i j) (hQ_row : ∀ i, ∑ j, Q i j < 1) (i : τ) :
    0 ≤ (((1 : Matrix τ τ ℝ) - Q)⁻¹ *ᵥ 1) i ∧
      (((1 : Matrix τ τ ℝ) - Q)⁻¹ *ᵥ 1) i ≤ 1 / (1 - maxRowSum Q) :=
  hittingTime_v_bounds_uniform hQ_nonneg (rowSum_le_maxRowSum Q) (maxRowSum_lt_iff.mpr hQ_row) i
/-- Every component of `v = (1 - Q)⁻¹ *ᵥ 1` is at least `1` for strictly row-substochastic `Q`. -/
theorem one_le_hittingTime_v_of_strictlyRowSubstochastic {Q : Matrix τ τ ℝ}
    (hQ_nonneg : ∀ i j, 0 ≤ Q i j) (hQ_row : ∀ i, ∑ j, Q i j < 1) (i : τ) :
    1 ≤ (((1 : Matrix τ τ ℝ) - Q)⁻¹ *ᵥ 1) i := by
  simpa only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one] using
    one_le_rowSum_inv_one_sub_of_strictlyRowSubstochastic hQ_nonneg hQ_row i
/-- Hitting-time value-vector bounds using `α = maxRowSum QMax` when `maxRowSum QMax < 1`. -/
theorem hittingTime_v_bounds_upperMatrix {Q QMax : Matrix τ τ ℝ}
    (hQ_nonneg : ∀ i j, 0 ≤ Q i j) (hQ_le : ∀ i j, Q i j ≤ QMax i j)
    (hQMax_lt : maxRowSum QMax < 1) (i : τ) :
    0 ≤ (((1 : Matrix τ τ ℝ) - Q)⁻¹ *ᵥ 1) i ∧
      (((1 : Matrix τ τ ℝ) - Q)⁻¹ *ᵥ 1) i ≤ 1 / (1 - maxRowSum QMax) :=
  hittingTime_v_bounds_uniform hQ_nonneg
    (fun l ↦ (rowSum_le_maxRowSum Q l).trans (maxRowSum_mono hQ_le)) hQMax_lt i

/-- Concrete `Fin 2 × Fin 2` strictly row-substochastic transient transition matrix. -/
def errataCounterexampleQ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(1 / 4 : ℝ), 1 / 4], ![1 / 4, 1 / 4]]
/-- Concrete `Fin 2 × Fin 2` elementwise upper-bound matrix whose row sums equal `3 / 2 > 1`. -/
def errataCounterexampleQMax : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(3 / 4 : ℝ), 3 / 4], ![3 / 4, 3 / 4]]
/-- Concrete `Fin 2 × Fin 1` transient-to-target transition matrix with all entries `1 / 2`. -/
def errataCounterexampleR : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of ![![(1 / 2 : ℝ)], ![1 / 2]]

/-- Counterexample showing that taking `α = maxRowSum QMax` in Corollaries D.2–D.3 without
requiring `maxRowSum QMax < 1` can produce `α = 3 / 2 > 1` and negative claimed upper bounds. -/
theorem exists_strictlyRowSubstochastic_maxRowSum_upper_gt_one_counterexample :
    ∃ (Q QMin QMax : Matrix (Fin 2) (Fin 2) ℝ) (R RMin RMax : Matrix (Fin 2) (Fin 1) ℝ),
      (∀ i : Fin 2, ∑ j : Fin 2, Q i j = 1 / 2 ∧ ∑ j : Fin 2, Q i j < 1) ∧
      (∀ i j : Fin 2, 0 ≤ QMin i j ∧ QMin i j ≤ Q i j ∧ Q i j ≤ QMax i j ∧ QMax i j < 1) ∧
      (∀ i : Fin 2, ∀ k : Fin 1,
        0 ≤ RMin i k ∧ RMin i k ≤ R i k ∧ R i k ≤ RMax i k ∧ RMax i k ≤ 1) ∧
      (∀ i : Fin 2, ∑ k : Fin 1, R i k ≤ 1) ∧
      maxRowSum QMax = 3 / 2 ∧ 1 < maxRowSum QMax ∧
      (((1 : Matrix (Fin 2) (Fin 2) ℝ) - Q)⁻¹ *ᵥ 1) 0 = 2 ∧
      1 / (1 - maxRowSum QMax) = -2 ∧
      ¬ ((((1 : Matrix (Fin 2) (Fin 2) ℝ) - Q)⁻¹ *ᵥ 1) 0 ≤ 1 / (1 - maxRowSum QMax)) ∧
      (((1 : Matrix (Fin 2) (Fin 2) ℝ) - Q)⁻¹ *ᵥ (R *ᵥ 1)) 0 = 1 ∧
      (1 / (1 - maxRowSum QMax)) * maxVecEntry (fun j : Fin 2 ↦ ∑ k : Fin 1, RMax j k) = -1 ∧
      ¬ ((((1 : Matrix (Fin 2) (Fin 2) ℝ) - Q)⁻¹ *ᵥ (R *ᵥ 1)) 0 ≤
        (1 / (1 - maxRowSum QMax)) * maxVecEntry (fun j : Fin 2 ↦ ∑ k : Fin 1, RMax j k)) := by
  have hinv : ((1 : Matrix (Fin 2) (Fin 2) ℝ) - errataCounterexampleQ)⁻¹ =
      Matrix.of ![![(3 / 2 : ℝ), 1 / 2], ![1 / 2, 3 / 2]] :=
    Matrix.inv_eq_right_inv <| by
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [errataCounterexampleQ, Matrix.mul_apply, Fin.sum_univ_two]
  have hmax : maxRowSum errataCounterexampleQMax = 3 / 2 := by
    have hrow : ∀ i : Fin 2, ∑ j : Fin 2, errataCounterexampleQMax i j = 3 / 2 := fun i ↦ by
      fin_cases i <;> norm_num [errataCounterexampleQMax, Fin.sum_univ_two]
    exact le_antisymm (maxRowSum_le_iff.mpr fun i ↦ (hrow i).le)
      ((hrow 0).symm.le.trans (rowSum_le_maxRowSum errataCounterexampleQMax 0))
  have hRmax : maxVecEntry (fun j : Fin 2 ↦ ∑ k : Fin 1, errataCounterexampleR j k) = 1 / 2 := by
    have hRrow : ∀ j : Fin 2, ∑ k : Fin 1, errataCounterexampleR j k = 1 / 2 := fun j ↦ by
      fin_cases j <;> norm_num [errataCounterexampleR, Fin.sum_univ_one]
    exact le_antisymm (maxVecEntry_le_iff.mpr fun j ↦ (hRrow j).le)
      ((hRrow 0).symm.le.trans
        (le_maxVecEntry (fun j : Fin 2 ↦ ∑ k : Fin 1, errataCounterexampleR j k) 0))
  refine ⟨errataCounterexampleQ, errataCounterexampleQ, errataCounterexampleQMax,
    errataCounterexampleR, errataCounterexampleR, errataCounterexampleR,
    fun i ↦ by fin_cases i <;> norm_num [errataCounterexampleQ, Fin.sum_univ_two],
    fun i j ↦ by fin_cases i <;> fin_cases j <;>
      norm_num [errataCounterexampleQ, errataCounterexampleQMax],
    fun i k ↦ by fin_cases i <;> fin_cases k <;> norm_num [errataCounterexampleR],
    fun i ↦ by fin_cases i <;> norm_num [errataCounterexampleR, Fin.sum_univ_one],
    hmax, by rw [hmax]; norm_num,
    by rw [hinv]; norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two],
    by rw [hmax]; norm_num,
    by rw [hinv, hmax]; norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two],
    by rw [hinv]; norm_num [errataCounterexampleR, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Fin.sum_univ_one],
    by rw [hmax, hRmax]; norm_num,
    by rw [hinv, hmax, hRmax]; norm_num [errataCounterexampleR, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Fin.sum_univ_one]⟩

end ReachabilityAndHittingTimeBounds

/-! ### 6. Program-level propagated box enclosures and tight-box errata counterexamples -/

section ProgramBoundPropagationAndTightErrata

private lemma eq_inv_one_sub_mulVec_of_strictlyRowSubstochastic {τ : Type*} [Fintype τ]
    [DecidableEq τ] {Q : Matrix τ τ ℝ} (hQ : IsUniformStrictlyRowSubstochastic Q)
    {v b : τ → ℝ} (hv : v = Q *ᵥ v + b) : v = ((1 : Matrix τ τ ℝ) - Q)⁻¹ *ᵥ b := by
  have hdet : IsUnit ((1 : Matrix τ τ ℝ) - Q).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hQ.isUnit_one_sub
  have hsub : ((1 : Matrix τ τ ℝ) - Q) *ᵥ v = b := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_iff_eq_add, add_comm b]; exact hv
  rw [← hsub, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

section ProgramEnclosures

private lemma mem_thetaBox_of_eq {μ ιf : Type*} {ℓ : ιf → Type*}
    {f : ∀ i : ιf, (μ → ℝ) → (ℓ i → ℝ)} {X : Set (μ → ℝ)}
    {θBox : (Σ i, ℓ i) → NumericalAnalysis.RealInterval}
    (hθBox : ∀ x ∈ X, ∀ (i : ιf) (j : ℓ i), (θBox ⟨i, j⟩).mem (f i x j))
    {x : μ → ℝ} {θ : (Σ i, ℓ i) → ℝ}
    (hf : ∀ i : ιf, (fun j ↦ θ ⟨i, j⟩) = f i x) (hx : x ∈ X) :
    ∀ p : Σ i, ℓ i, (θBox p).mem (θ p) := fun ⟨i, j⟩ ↦ by
  simpa only [congrFun (hf i) j] using hθBox x hx i j

/-- Componentwise bounds on `θ = [f₁(x), …, f_{k_f}(x)]ᵀ` derived from coordinatewise extrema of
each ML model `fᵢ` over `x ∈ X` (`main.tex:265-267`). -/
theorem mem_thetaBox_of_bounds {μ ιf : Type*} {ℓ : ιf → Type*}
    {f : ∀ i : ιf, (μ → ℝ) → (ℓ i → ℝ)} {X : Set (μ → ℝ)}
    {θMin θMax : (Σ i, ℓ i) → ℝ}
    (hbounds : ∀ x ∈ X, ∀ (i : ιf) (j : ℓ i),
      θMin ⟨i, j⟩ ≤ f i x j ∧ f i x j ≤ θMax ⟨i, j⟩)
    {x : μ → ℝ} {θ : (Σ i, ℓ i) → ℝ}
    (hf : ∀ i : ιf, (fun j ↦ θ ⟨i, j⟩) = f i x) (hx : x ∈ X) :
    ∀ p : Σ i, ℓ i, θMin p ≤ θ p ∧ θ p ≤ θMax p := fun ⟨i, j⟩ ↦ by
  simpa only [congrFun (hf i) j] using hbounds x hx i j

private lemma mem_linearSolutionSet_of_eq {τ : Type*} [Fintype τ] [DecidableEq τ]
    {MBox : NumericalAnalysis.IntervalMatrix τ τ} {bBox : τ → NumericalAnalysis.RealInterval}
    {M : Matrix τ τ ℝ} {b v : τ → ℝ}
    (hM : MBox.mem M) (hb : ∀ i, (bBox i).mem (b i)) (hv : v = M *ᵥ v + b) :
    v ∈ NumericalAnalysis.IntervalMatrix.linearSolutionSet
      (NumericalAnalysis.IntervalMatrix.oneSub MBox) bBox := by
  rw [NumericalAnalysis.IntervalMatrix.mem_linearSolutionSet_iff]
  refine ⟨(1 : Matrix τ τ ℝ) - M, NumericalAnalysis.IntervalMatrix.mem_oneSub hM,
    b, (NumericalAnalysis.IntervalMatrix.vecMem_iff _ _).mpr hb, ?_⟩
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_iff_eq_add, add_comm b]; exact hv

variable {ι τ σ μ ιf κπ κP κr κQ κQR : Type*} {ℓ : ιf → Type*}
  [Fintype ιf] [∀ i, Fintype (ℓ i)]

/-- Propagated parameter box enclosures for any feasible assignment of `DiscountedRewardProgram`. -/
theorem discountedRewardProgram_affine_bounds [Fintype ι] [DecidableEq ι]
    {prog : DiscountedRewardProgram ι μ ιf ℓ κπ κP κr}
    {a : DiscountedRewardAssignment ι μ ιf ℓ} (ha : IsDiscountedRewardFeasible prog a)
    {θBox : (Σ i, ℓ i) → NumericalAnalysis.RealInterval}
    (hθBox : ∀ x ∈ prog.X, ∀ (i : ιf) (j : ℓ i), (θBox ⟨i, j⟩).mem (prog.f i x j)) :
    (∀ p : Σ i, ℓ i, (θBox p).mem (a.θ p)) ∧
    (∀ i : ι, (affineIntervalBound prog.Aπ prog.bπ θBox i).mem (a.π i)) ∧
    (NumericalAnalysis.IntervalMatrix.ofEntry
      fun i j ↦ affineIntervalBound prog.AP prog.bP θBox (i, j)).mem a.P ∧
    (∀ i : ι, (affineIntervalBound prog.Ar prog.br θBox i).mem (a.r i)) := by
  rcases isDiscountedRewardFeasible_iff.mp ha with ⟨_, hf, hπ, hP, hr, _, _, _, _, _, hx⟩
  have hθ := mem_thetaBox_of_eq hθBox hf hx
  refine ⟨hθ, fun i ↦ hπ ▸ mem_affineIntervalBound prog.Aπ prog.bπ θBox hθ i,
    (NumericalAnalysis.IntervalMatrix.mem_ofEntry _ _).mpr fun i j ↦ ?_,
    fun i ↦ hr ▸ mem_affineIntervalBound prog.Ar prog.br θBox hθ i⟩
  rw [show a.P i j = (prog.AP *ᵥ a.θ + prog.bP) (i, j) by
    simpa only [vecMatrix_apply] using congrFun hP (i, j)]
  exact mem_affineIntervalBound prog.AP prog.bP θBox hθ (i, j)

/-- Propagated initial value-vector enclosure for any feasible assignment of
`DiscountedRewardProgram` with `lam ∈ (0, 1)`. -/
theorem discountedRewardProgram_v_bounds [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {prog : DiscountedRewardProgram ι μ ιf ℓ κπ κP κr}
    (hlam : prog.lam ∈ Set.Ioo (0 : ℝ) 1)
    {a : DiscountedRewardAssignment ι μ ιf ℓ} (ha : IsDiscountedRewardFeasible prog a)
    {θBox : (Σ i, ℓ i) → NumericalAnalysis.RealInterval}
    (hθBox : ∀ x ∈ prog.X, ∀ (i : ιf) (j : ℓ i), (θBox ⟨i, j⟩).mem (prog.f i x j)) (i : ι) :
    (1 / (1 - prog.lam)) *
        minVecEntry (fun j ↦ (affineIntervalBound prog.Ar prog.br θBox j).lo) ≤ a.v i ∧
      a.v i ≤ (1 / (1 - prog.lam)) *
        maxVecEntry (fun j ↦ (affineIntervalBound prog.Ar prog.br θBox j).hi) := by
  have hr := (discountedRewardProgram_affine_bounds ha hθBox).2.2.2
  rcases isDiscountedRewardFeasible_iff.mp ha with ⟨hv, _, _, _, _, _, _, _, hP, _, _⟩
  exact v_bounds_of_bellman_eq hP hlam hv hr i

/-- Solution-set membership of `a.v` in the propagated interval linear system `(I - λ [P]) v = [r]`
for any feasible assignment of `DiscountedRewardProgram` with `0 ≤ prog.lam`. -/
theorem discountedRewardProgram_mem_linearSolutionSet [Fintype ι] [DecidableEq ι]
    {prog : DiscountedRewardProgram ι μ ιf ℓ κπ κP κr} (hlam : 0 ≤ prog.lam)
    {a : DiscountedRewardAssignment ι μ ιf ℓ} (ha : IsDiscountedRewardFeasible prog a)
    {θBox : (Σ i, ℓ i) → NumericalAnalysis.RealInterval}
    (hθBox : ∀ x ∈ prog.X, ∀ (i : ιf) (j : ℓ i), (θBox ⟨i, j⟩).mem (prog.f i x j)) :
    let PBox := NumericalAnalysis.IntervalMatrix.ofEntry
      fun i j ↦ affineIntervalBound prog.AP prog.bP θBox (i, j)
    let NBox : NumericalAnalysis.IntervalMatrix ι ι :=
      ⟨prog.lam • PBox.lo, prog.lam • PBox.hi,
        fun i j ↦ mul_le_mul_of_nonneg_left (PBox.le i j) hlam⟩
    a.v ∈ NumericalAnalysis.IntervalMatrix.linearSolutionSet
      (NumericalAnalysis.IntervalMatrix.oneSub NBox)
      (affineIntervalBound prog.Ar prog.br θBox) := by
  dsimp only
  obtain ⟨_, _, hPmem, hrmem⟩ := discountedRewardProgram_affine_bounds ha hθBox
  exact mem_linearSolutionSet_of_eq (M := prog.lam • a.P)
    ((NumericalAnalysis.IntervalMatrix.mem_def _ _).mpr fun i j ↦
      ⟨mul_le_mul_of_nonneg_left (hPmem i j).1 hlam,
       mul_le_mul_of_nonneg_left (hPmem i j).2 hlam⟩)
    hrmem (by rw [Matrix.smul_mulVec]; exact (isDiscountedRewardFeasible_iff.mp ha).1)

/-- Propagated parameter box enclosures for any feasible assignment of `ReachabilityProgram`. -/
theorem reachabilityProgram_affine_bounds [Fintype τ] [Fintype σ]
    {prog : ReachabilityProgram τ σ μ ιf ℓ κπ κQR}
    {a : ReachabilityAssignment τ σ μ ιf ℓ} (ha : IsReachabilityFeasible prog a)
    {θBox : (Σ i, ℓ i) → NumericalAnalysis.RealInterval}
    (hθBox : ∀ x ∈ prog.X, ∀ (i : ιf) (j : ℓ i), (θBox ⟨i, j⟩).mem (prog.f i x j)) :
    (∀ p : Σ i, ℓ i, (θBox p).mem (a.θ p)) ∧
    (∀ i : τ, (affineIntervalBound prog.Aπ prog.bπ θBox i).mem (a.πT i)) ∧
    (NumericalAnalysis.IntervalMatrix.ofEntry
      fun i j ↦ affineIntervalBound prog.AQ prog.bQ θBox (i, j)).mem a.Q ∧
    (NumericalAnalysis.IntervalMatrix.ofEntry
      fun i k ↦ affineIntervalBound prog.AR prog.bR θBox (i, k)).mem a.R := by
  rcases isReachabilityFeasible_iff.mp ha with ⟨_, hf, hπ, hQ, hR, _, _, _, _, _, hx⟩
  have hθ := mem_thetaBox_of_eq hθBox hf hx
  refine ⟨hθ, fun i ↦ hπ ▸ mem_affineIntervalBound prog.Aπ prog.bπ θBox hθ i,
    (NumericalAnalysis.IntervalMatrix.mem_ofEntry _ _).mpr fun i j ↦ ?_,
    (NumericalAnalysis.IntervalMatrix.mem_ofEntry _ _).mpr fun i k ↦ ?_⟩
  · rw [show a.Q i j = (prog.AQ *ᵥ a.θ + prog.bQ) (i, j) by
      simpa only [vecMatrix_apply] using congrFun hQ (i, j)]
    exact mem_affineIntervalBound prog.AQ prog.bQ θBox hθ (i, j)
  · rw [show a.R i k = (prog.AR *ᵥ a.θ + prog.bR) (i, k) by
      simpa only [vecMatrix_apply] using congrFun hR (i, k)]
    exact mem_affineIntervalBound prog.AR prog.bR θBox hθ (i, k)

/-- Propagated initial value-vector enclosure for any feasible assignment of `ReachabilityProgram`
when `maxRowSum QMax < 1`. -/
theorem reachabilityProgram_v_bounds [Fintype τ] [Nonempty τ] [Fintype σ]
    {prog : ReachabilityProgram τ σ μ ιf ℓ κπ κQR}
    {a : ReachabilityAssignment τ σ μ ιf ℓ} (ha : IsReachabilityFeasible prog a)
    {θBox : (Σ i, ℓ i) → NumericalAnalysis.RealInterval}
    (hθBox : ∀ x ∈ prog.X, ∀ (i : ιf) (j : ℓ i), (θBox ⟨i, j⟩).mem (prog.f i x j))
    (hQMax_lt :
      maxRowSum (fun i j ↦ (affineIntervalBound prog.AQ prog.bQ θBox (i, j)).hi) < 1) (i : τ) :
    0 ≤ a.v i ∧
      a.v i ≤
        (1 / (1 - maxRowSum (fun i j ↦ (affineIntervalBound prog.AQ prog.bQ θBox (i, j)).hi))) *
          maxVecEntry (fun j ↦ ∑ k, (affineIntervalBound prog.AR prog.bR θBox (j, k)).hi) := by
  classical
  obtain ⟨_, _, hQmem, hRmem⟩ := reachabilityProgram_affine_bounds ha hθBox
  rcases isReachabilityFeasible_iff.mp ha with ⟨hv0, _, _, _, _, _, _, hQ, hR, _, _⟩
  rw [eq_inv_one_sub_mulVec_of_strictlyRowSubstochastic hQ hv0]
  exact reachability_v_bounds_upperMatrix hQ.nonneg (fun r c ↦ (hQmem r c).2) hQMax_lt
    hR.nonneg (fun j k ↦ (hRmem j k).2) i

/-- Solution-set membership of `a.v` in the propagated interval linear system `(I - [Q]) v = [R] 1`
for any feasible assignment of `ReachabilityProgram`. -/
theorem reachabilityProgram_mem_linearSolutionSet [Fintype τ] [DecidableEq τ] [Fintype σ]
    {prog : ReachabilityProgram τ σ μ ιf ℓ κπ κQR}
    {a : ReachabilityAssignment τ σ μ ιf ℓ} (ha : IsReachabilityFeasible prog a)
    {θBox : (Σ i, ℓ i) → NumericalAnalysis.RealInterval}
    (hθBox : ∀ x ∈ prog.X, ∀ (i : ιf) (j : ℓ i), (θBox ⟨i, j⟩).mem (prog.f i x j)) :
    let QBox := NumericalAnalysis.IntervalMatrix.ofEntry
      fun i j ↦ affineIntervalBound prog.AQ prog.bQ θBox (i, j)
    let bBox := fun i : τ ↦ NumericalAnalysis.IntervalMatrix.intervalSum Finset.univ
      fun k : σ ↦ affineIntervalBound prog.AR prog.bR θBox (i, k)
    a.v ∈ NumericalAnalysis.IntervalMatrix.linearSolutionSet
      (NumericalAnalysis.IntervalMatrix.oneSub QBox) bBox := by
  dsimp only
  obtain ⟨_, _, hQmem, hRmem⟩ := reachabilityProgram_affine_bounds ha hθBox
  have hb : ∀ i : τ, (NumericalAnalysis.IntervalMatrix.intervalSum Finset.univ
      fun k : σ ↦ affineIntervalBound prog.AR prog.bR θBox (i, k)).mem
      ((a.R *ᵥ (1 : σ → ℝ)) i) := fun i ↦ by
    rw [mulVec_one_apply]
    exact NumericalAnalysis.IntervalMatrix.mem_intervalSum (Finset.univ : Finset σ)
      (fun k : σ ↦ affineIntervalBound prog.AR prog.bR θBox (i, k))
      (fun k _ ↦ hRmem i k)
  exact mem_linearSolutionSet_of_eq hQmem hb (isReachabilityFeasible_iff.mp ha).1

/-- Propagated parameter box enclosures for any feasible assignment of `HittingTimeProgram`. -/
theorem hittingTimeProgram_affine_bounds [Fintype τ]
    {prog : HittingTimeProgram τ μ ιf ℓ κπ κQ}
    {a : HittingTimeAssignment τ μ ιf ℓ} (ha : IsHittingTimeFeasible prog a)
    {θBox : (Σ i, ℓ i) → NumericalAnalysis.RealInterval}
    (hθBox : ∀ x ∈ prog.X, ∀ (i : ιf) (j : ℓ i), (θBox ⟨i, j⟩).mem (prog.f i x j)) :
    (∀ p : Σ i, ℓ i, (θBox p).mem (a.θ p)) ∧
    (∀ i : τ, (affineIntervalBound prog.Aπ prog.bπ θBox i).mem (a.πT i)) ∧
    (NumericalAnalysis.IntervalMatrix.ofEntry
      fun i j ↦ affineIntervalBound prog.AQ prog.bQ θBox (i, j)).mem a.Q := by
  rcases isHittingTimeFeasible_iff.mp ha with ⟨_, hf, hπ, hQ, _, _, _, _, hx⟩
  have hθ := mem_thetaBox_of_eq hθBox hf hx
  refine ⟨hθ, fun i ↦ hπ ▸ mem_affineIntervalBound prog.Aπ prog.bπ θBox hθ i,
    (NumericalAnalysis.IntervalMatrix.mem_ofEntry _ _).mpr fun i j ↦ ?_⟩
  rw [show a.Q i j = (prog.AQ *ᵥ a.θ + prog.bQ) (i, j) by
    simpa only [vecMatrix_apply] using congrFun hQ (i, j)]
  exact mem_affineIntervalBound prog.AQ prog.bQ θBox hθ (i, j)

/-- Propagated initial value-vector enclosure for any feasible assignment of `HittingTimeProgram`
when `maxRowSum QMax < 1`. -/
theorem hittingTimeProgram_v_bounds [Fintype τ] [Nonempty τ]
    {prog : HittingTimeProgram τ μ ιf ℓ κπ κQ}
    {a : HittingTimeAssignment τ μ ιf ℓ} (ha : IsHittingTimeFeasible prog a)
    {θBox : (Σ i, ℓ i) → NumericalAnalysis.RealInterval}
    (hθBox : ∀ x ∈ prog.X, ∀ (i : ιf) (j : ℓ i), (θBox ⟨i, j⟩).mem (prog.f i x j))
    (hQMax_lt :
      maxRowSum (fun i j ↦ (affineIntervalBound prog.AQ prog.bQ θBox (i, j)).hi) < 1) (i : τ) :
    1 ≤ a.v i ∧
      a.v i ≤ 1 / (1 -
        maxRowSum (fun i j ↦ (affineIntervalBound prog.AQ prog.bQ θBox (i, j)).hi)) := by
  classical
  obtain ⟨_, _, hQmem⟩ := hittingTimeProgram_affine_bounds ha hθBox
  rcases isHittingTimeFeasible_iff.mp ha with ⟨hv0, _, _, _, _, _, hQ, _, _⟩
  rw [eq_inv_one_sub_mulVec_of_strictlyRowSubstochastic hQ hv0]
  exact ⟨one_le_hittingTime_v_of_strictlyRowSubstochastic hQ.nonneg hQ.rowSum_lt_one i,
    (hittingTime_v_bounds_upperMatrix hQ.nonneg (fun r c ↦ (hQmem r c).2) hQMax_lt i).2⟩

/-- Solution-set membership of `a.v` in the propagated interval linear system `(I - [Q]) v = 1`
for any feasible assignment of `HittingTimeProgram`. -/
theorem hittingTimeProgram_mem_linearSolutionSet [Fintype τ] [DecidableEq τ]
    {prog : HittingTimeProgram τ μ ιf ℓ κπ κQ}
    {a : HittingTimeAssignment τ μ ιf ℓ} (ha : IsHittingTimeFeasible prog a)
    {θBox : (Σ i, ℓ i) → NumericalAnalysis.RealInterval}
    (hθBox : ∀ x ∈ prog.X, ∀ (i : ιf) (j : ℓ i), (θBox ⟨i, j⟩).mem (prog.f i x j)) :
    let QBox := NumericalAnalysis.IntervalMatrix.ofEntry
      fun i j ↦ affineIntervalBound prog.AQ prog.bQ θBox (i, j)
    a.v ∈ NumericalAnalysis.IntervalMatrix.linearSolutionSet
      (NumericalAnalysis.IntervalMatrix.oneSub QBox)
      (fun _ : τ ↦ NumericalAnalysis.RealInterval.singleton 1) := by
  dsimp only
  obtain ⟨_, _, hQmem⟩ := hittingTimeProgram_affine_bounds ha hθBox
  exact mem_linearSolutionSet_of_eq hQmem
    (fun _ ↦ (NumericalAnalysis.RealInterval.mem_singleton 1 1).mpr rfl)
    (isHittingTimeFeasible_iff.mp ha).1

end ProgramEnclosures

section StrengthenedTightBoxErrata

private def tightErrataX : Set (Fin 1 → ℝ) := { x : Fin 1 → ℝ | 1 / 8 ≤ x 0 ∧ x 0 ≤ 3 / 8 }
private def tightErrataF : ∀ _ : Fin 1, (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ x ↦ x
private def tightErrataThetaBox : (Σ _ : Fin 1, Fin 1) → NumericalAnalysis.RealInterval :=
  fun _ ↦ ⟨1 / 8, 3 / 8, by norm_num⟩
private def tightErrataAQ : Matrix (Fin 2 × Fin 2) (Σ _ : Fin 1, Fin 1) ℝ :=
  Matrix.of fun p _ ↦ match p with | (0, 0) => 2 | (0, 1) => -2 | (1, 0) => 0 | (1, 1) => 0
private def tightErrataBQ : Fin 2 × Fin 2 → ℝ
  | (0, 0) => 0 | (0, 1) => 7 / 8 | (1, 0) => 1 / 4 | (1, 1) => 1 / 4
private def tightErrataQOf (x : Fin 1 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![2 * x 0, 7 / 8 - 2 * x 0], ![1 / 4, 1 / 4]]
private def tightErrataR : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 / 8 : ℝ), 0], ![1 / 2, 0]]
private def tightErrataPiT : Fin 2 → ℝ := ![1 / 2, 1 / 2]

private def tightErrataReachabilityProgram :
    ReachabilityProgram (Fin 2) (Fin 2) (Fin 1) (Fin 1) (fun _ : Fin 1 ↦ Fin 1) (Fin 0)
      (Fin 0) where
  f := tightErrataF; Aπ := 0; bπ := tightErrataPiT; AQ := tightErrataAQ; bQ := tightErrataBQ
  AR := 0; bR := vecMatrix tightErrataR; Cπ := 0; dπ := 0; CQR := 0; dQR := 0; X := tightErrataX

private def tightErrataHittingTimeProgram :
    HittingTimeProgram (Fin 2) (Fin 1) (Fin 1) (fun _ : Fin 1 ↦ Fin 1) (Fin 0) (Fin 0) where
  f := tightErrataF; Aπ := 0; bπ := tightErrataPiT; AQ := tightErrataAQ; bQ := tightErrataBQ
  Cπ := 0; dπ := 0; CQ := 0; dQ := 0; X := tightErrataX

private lemma isMILPRepresentableSet_tightErrataX : IsMILPRepresentableSet tightErrataX := by
  let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![(-1 : ℝ)], ![1]]
  let b : Fin 2 → ℝ := ![-1 / 8, 3 / 8]
  have heq : tightErrataX = A.halfspacePolyhedron b := by
    ext x; rw [Matrix.mem_halfspacePolyhedron_iff]
    simp only [tightErrataX, Set.mem_ofPred_eq, Pi.le_def, Fin.forall_fin_two, Matrix.mulVec,
      dotProduct, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, A,
        b]
    exact ⟨fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩,
      fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩⟩
  rw [heq, isMILPRepresentableSet_iff]
  exact ⟨[A.halfspacePolyhedron b], fun P hP ↦ by
    rcases List.mem_singleton.mp hP with rfl; exact isConvexPolyhedron_halfspacePolyhedron A b,
    by simp⟩

private lemma isMILPRepresentableFun_tightErrataF (i : Fin 1) :
    IsMILPRepresentableFun (tightErrataF i) := by
  let Ax : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![(1 : ℝ)], ![-1]]
  let Ay : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![(-1 : ℝ)], ![1]]
  let b : Fin 2 → ℝ := ![0, 0]
  have heq : { p : (Fin 1 → ℝ) × (Fin 1 → ℝ) | p.2 = tightErrataF i p.1 } =
      { p : (Fin 1 → ℝ) × (Fin 1 → ℝ) | Ax *ᵥ p.1 + Ay *ᵥ p.2 ≤ b } := by
    ext p
    simp only [tightErrataF, Set.mem_ofPred_eq, Pi.le_def, Pi.add_apply, Fin.forall_fin_two,
      Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Ax, Ay, b]
    refine ⟨fun h ↦ by rw [h]; exact ⟨by linarith, by linarith⟩, fun h ↦ ?_⟩
    ext j; fin_cases j; simp only [Fin.zero_eta]; linarith [h.1, h.2]
  rw [isMILPRepresentableFun_def, heq, isMILPRepresentableSet_iff]
  exact ⟨[{ p : (Fin 1 → ℝ) × (Fin 1 → ℝ) | Ax *ᵥ p.1 + Ay *ᵥ p.2 ≤ b }],
    fun P hP ↦ by rcases List.mem_singleton.mp hP with rfl
                  exact isConvexPolyhedron_jointHalfspace Ax Ay b,
    by simp⟩

private lemma tightErrataQOf_eq_unvec {x : Fin 1 → ℝ} {θ : (Σ _ : Fin 1, Fin 1) → ℝ}
    (hf : ∀ i : Fin 1, (fun j ↦ θ ⟨i, j⟩) = tightErrataF i x) :
    unvecMatrix (tightErrataAQ *ᵥ θ + tightErrataBQ) = tightErrataQOf x := by
  have hθ0 : θ ⟨0, 0⟩ = x 0 := congrFun (hf 0) 0
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [tightErrataAQ, tightErrataBQ, tightErrataQOf, Matrix.mulVec, dotProduct,
      Fintype.sum_sigma, hθ0]
  ring

private lemma tightErrataQOf_properties {x : Fin 1 → ℝ} (hx : x ∈ tightErrataX) :
    IsUniformStrictlyRowSubstochastic (tightErrataQOf x) ∧
    (∀ i : Fin 2, ∑ j : Fin 2, tightErrataQOf x i j ≤ 7 / 8) ∧
    tightErrataQOf x *ᵥ (1 : Fin 2 → ℝ) + tightErrataR *ᵥ (1 : Fin 2 → ℝ) = (1 : Fin 2 → ℝ) := by
  rcases hx with ⟨hx0, hx1⟩
  rw [isUniformStrictlyRowSubstochastic_iff]
  refine ⟨⟨fun i j ↦ ?_, fun i ↦ ?_⟩, fun i ↦ ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [tightErrataQOf] <;> linarith
  · fin_cases i
    · simp [tightErrataQOf, Fin.sum_univ_two]; linarith
    · norm_num [tightErrataQOf, Fin.sum_univ_two]
  · fin_cases i
    · simp [tightErrataQOf, Fin.sum_univ_two]
    · norm_num [tightErrataQOf, Fin.sum_univ_two]
  · ext i; fin_cases i
    · simp [tightErrataQOf, tightErrataR, dotProduct, Fin.sum_univ_two]; ring
    · simp [tightErrataQOf, tightErrataR, dotProduct, Fin.sum_univ_two]; ring

private lemma isSubstochasticVec_tightErrataPiT : IsSubstochasticVec tightErrataPiT := by
  rw [isSubstochasticVec_iff]
  exact ⟨fun i ↦ by fin_cases i <;> norm_num [tightErrataPiT],
    by norm_num [tightErrataPiT, Fin.sum_univ_two]⟩

private def tightErrataReachabilityAssignment (x₀ : ℝ) :
    ReachabilityAssignment (Fin 2) (Fin 2) (Fin 1) (Fin 1) (fun _ : Fin 1 ↦ Fin 1) where
  πT := tightErrataPiT; Q := tightErrataQOf (fun _ ↦ x₀); R := tightErrataR
  v := (1 : Fin 2 → ℝ); x := fun _ ↦ x₀; θ := fun _ ↦ x₀

private lemma tightErrataReachabilityAssignment_feasible {x₀ : ℝ}
    (hx₀ : 1 / 8 ≤ x₀ ∧ x₀ ≤ 3 / 8) :
    IsReachabilityFeasible tightErrataReachabilityProgram
      (tightErrataReachabilityAssignment x₀) := by
  have hx : (fun _ : Fin 1 ↦ x₀) ∈ tightErrataX := hx₀
  obtain ⟨hQ, _, hsum⟩ := tightErrataQOf_properties hx
  have hf : ∀ i : Fin 1, (fun j ↦ (tightErrataReachabilityAssignment x₀).θ ⟨i, j⟩) =
      tightErrataF i (tightErrataReachabilityAssignment x₀).x := fun i ↦ by fin_cases i; rfl
  have hQeq : (tightErrataReachabilityAssignment x₀).Q =
      unvecMatrix (tightErrataAQ *ᵥ (tightErrataReachabilityAssignment x₀).θ + tightErrataBQ) :=
    (tightErrataQOf_eq_unvec hf).symm
  rw [isReachabilityFeasible_iff]
  refine ⟨by simpa [tightErrataReachabilityAssignment] using hsum.symm, hf,
    by ext i; fin_cases i <;> simp [tightErrataReachabilityAssignment,
      tightErrataReachabilityProgram],
    (congrArg vecMatrix hQeq).trans (vecMatrix_unvecMatrix _),
    by ext p; rcases p with ⟨i, k⟩; fin_cases i <;> fin_cases k <;>
      simp [tightErrataReachabilityAssignment, tightErrataReachabilityProgram, tightErrataR],
    Pi.le_def.mpr fun (i : Fin 0) ↦ i.elim0, Pi.le_def.mpr fun (i : Fin 0) ↦ i.elim0, hQ,
    ?_, isSubstochasticVec_tightErrataPiT, hx⟩
  rw [isRectRowSubstochastic_iff]
  exact ⟨fun i k ↦ by fin_cases i <;> fin_cases k <;>
      norm_num [tightErrataReachabilityAssignment, tightErrataR],
    fun i ↦ by fin_cases i <;>
      norm_num [tightErrataReachabilityAssignment, tightErrataR, Fin.sum_univ_two]⟩

private def tightErrataHittingTimeAssignment (x₀ : ℝ) :
    HittingTimeAssignment (Fin 2) (Fin 1) (Fin 1) (fun _ : Fin 1 ↦ Fin 1) where
  πT := tightErrataPiT; Q := tightErrataQOf (fun _ ↦ x₀)
  v := ((1 : Matrix (Fin 2) (Fin 2) ℝ) - tightErrataQOf (fun _ ↦ x₀))⁻¹ *ᵥ (1 : Fin 2 → ℝ)
  x := fun _ ↦ x₀; θ := fun _ ↦ x₀

private lemma tightErrataHittingTimeAssignment_feasible {x₀ : ℝ}
    (hx₀ : 1 / 8 ≤ x₀ ∧ x₀ ≤ 3 / 8) :
    IsHittingTimeFeasible tightErrataHittingTimeProgram
      (tightErrataHittingTimeAssignment x₀) := by
  have hx : (fun _ : Fin 1 ↦ x₀) ∈ tightErrataX := hx₀
  obtain ⟨hQ, _, _⟩ := tightErrataQOf_properties hx
  have hf : ∀ i : Fin 1, (fun j ↦ (tightErrataHittingTimeAssignment x₀).θ ⟨i, j⟩) =
      tightErrataF i (tightErrataHittingTimeAssignment x₀).x := fun i ↦ by fin_cases i; rfl
  have hdet : IsUnit ((1 : Matrix (Fin 2) (Fin 2) ℝ) - tightErrataQOf (fun _ ↦ x₀)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hQ.isUnit_one_sub
  have hQeq : (tightErrataHittingTimeAssignment x₀).Q =
      unvecMatrix (tightErrataAQ *ᵥ (tightErrataHittingTimeAssignment x₀).θ + tightErrataBQ) :=
    (tightErrataQOf_eq_unvec hf).symm
  rw [isHittingTimeFeasible_iff]
  refine ⟨?_, hf,
    by ext i; fin_cases i <;> simp [tightErrataHittingTimeAssignment,
      tightErrataHittingTimeProgram],
    (congrArg vecMatrix hQeq).trans (vecMatrix_unvecMatrix _),
    Pi.le_def.mpr fun (i : Fin 0) ↦ i.elim0, Pi.le_def.mpr fun (i : Fin 0) ↦ i.elim0,
    hQ, isSubstochasticVec_tightErrataPiT, hx⟩
  have hmul : ((1 : Matrix (Fin 2) (Fin 2) ℝ) - tightErrataQOf (fun _ ↦ x₀)) *ᵥ
      (tightErrataHittingTimeAssignment x₀).v = (1 : Fin 2 → ℝ) := by
    simp only [tightErrataHittingTimeAssignment, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_iff_eq_add, add_comm (1 : Fin 2 → ℝ)] at hmul
  exact hmul

private lemma tightErrataQBox_eval :
    (Matrix.of fun i j : Fin 2 ↦
      (affineIntervalBound tightErrataAQ tightErrataBQ tightErrataThetaBox (i, j)).lo) =
      Matrix.of ![![(1 / 4 : ℝ), 1 / 8], ![1 / 4, 1 / 4]] ∧
    (Matrix.of fun i j : Fin 2 ↦
      (affineIntervalBound tightErrataAQ tightErrataBQ tightErrataThetaBox (i, j)).hi) =
      Matrix.of ![![(3 / 4 : ℝ), 5 / 8], ![1 / 4, 1 / 4]] ∧
    maxRowSum (Matrix.of ![![(3 / 4 : ℝ), 5 / 8], ![1 / 4, 1 / 4]]) = 11 / 8 := by
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [affineIntervalBound_lo, affineLowerBound_def, tightErrataAQ, tightErrataBQ,
        tightErrataThetaBox],
    by ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [affineIntervalBound_hi, affineUpperBound_def, tightErrataAQ, tightErrataBQ,
        tightErrataThetaBox], ?_⟩
  have hrow0 : ∑ j : Fin 2, (Matrix.of ![![(3 / 4 : ℝ), 5 / 8], ![1 / 4, 1 / 4]]) 0 j = 11 / 8 := by
    norm_num [Fin.sum_univ_two]
  exact le_antisymm (maxRowSum_le_iff.mpr fun i ↦ by fin_cases i <;> norm_num [Fin.sum_univ_two])
    (hrow0.symm.le.trans (rowSum_le_maxRowSum _ 0))

private lemma tightErrataQBox_entries_attained {α : Type*} (assign : ℝ → α)
    (P : α → Prop) (getQ : α → Matrix (Fin 2) (Fin 2) ℝ)
    (hLo : P (assign (1 / 8))) (hHi : P (assign (3 / 8)))
    (hQ : ∀ x₀, getQ (assign x₀) = tightErrataQOf (fun _ ↦ x₀)) (i j : Fin 2) :
    (∃ a, P a ∧ getQ a i j =
      (Matrix.of ![![(1 / 4 : ℝ), 1 / 8], ![1 / 4, 1 / 4]]) i j) ∧
    (∃ a, P a ∧ getQ a i j =
      (Matrix.of ![![(3 / 4 : ℝ), 5 / 8], ![1 / 4, 1 / 4]]) i j) := by
  fin_cases i <;> fin_cases j
  · exact ⟨⟨_, hLo, by rw [hQ]; norm_num [tightErrataQOf]⟩,
      ⟨_, hHi, by rw [hQ]; norm_num [tightErrataQOf]⟩⟩
  · exact ⟨⟨_, hHi, by rw [hQ]; norm_num [tightErrataQOf]⟩,
      ⟨_, hLo, by rw [hQ]; norm_num [tightErrataQOf]⟩⟩
  · exact ⟨⟨_, hLo, by rw [hQ]; norm_num [tightErrataQOf]⟩,
      ⟨_, hLo, by rw [hQ]; norm_num [tightErrataQOf]⟩⟩
  · exact ⟨⟨_, hLo, by rw [hQ]; norm_num [tightErrataQOf]⟩,
      ⟨_, hLo, by rw [hQ]; norm_num [tightErrataQOf]⟩⟩

/-- Strengthened Errata #1 full-program counterexample for `ReachabilityProgram` on `Fin 2`. -/
theorem exists_reachabilityProgram_tight_box_maxRowSum_upper_gt_one_counterexample :
    ∃ (prog : ReachabilityProgram (Fin 2) (Fin 2) (Fin 1) (Fin 1)
        (fun _ : Fin 1 ↦ Fin 1) (Fin 0) (Fin 0))
      (θBox : (Σ _ : Fin 1, Fin 1) → NumericalAnalysis.RealInterval),
      IsMILPRepresentableSet prog.X ∧
      (∀ i : Fin 1, IsMILPRepresentableFun (prog.f i)) ∧
      (∀ x ∈ prog.X, ∀ (i : Fin 1) (j : Fin 1), (θBox ⟨i, j⟩).mem (prog.f i x j)) ∧
      (∀ (i : Fin 1) (j : Fin 1),
        (∃ x ∈ prog.X, prog.f i x j = (θBox ⟨i, j⟩).lo) ∧
        (∃ x ∈ prog.X, prog.f i x j = (θBox ⟨i, j⟩).hi)) ∧
      (∃ a : ReachabilityAssignment (Fin 2) (Fin 2) (Fin 1) (Fin 1) (fun _ : Fin 1 ↦ Fin 1),
        IsReachabilityFeasible prog a) ∧
      (∀ a : ReachabilityAssignment (Fin 2) (Fin 2) (Fin 1) (Fin 1) (fun _ : Fin 1 ↦ Fin 1),
        IsReachabilityFeasible prog a →
          IsUniformStrictlyRowSubstochastic a.Q ∧
          (∀ i : Fin 2, ∑ j : Fin 2, a.Q i j ≤ 7 / 8) ∧
          a.Q *ᵥ (1 : Fin 2 → ℝ) + a.R *ᵥ (1 : Fin 2 → ℝ) = (1 : Fin 2 → ℝ) ∧
          0 < a.v 0 ∧ 0 < a.v 1 ∧ a.v 0 = 1 ∧ a.v 1 = 1) ∧
      (let QMin : Matrix (Fin 2) (Fin 2) ℝ :=
        Matrix.of fun i j ↦ (affineIntervalBound prog.AQ prog.bQ θBox (i, j)).lo
       let QMax : Matrix (Fin 2) (Fin 2) ℝ :=
        Matrix.of fun i j ↦ (affineIntervalBound prog.AQ prog.bQ θBox (i, j)).hi
       let RMax : Matrix (Fin 2) (Fin 2) ℝ :=
        Matrix.of fun i k ↦ (affineIntervalBound prog.AR prog.bR θBox (i, k)).hi
       (∀ i j : Fin 2, 0 ≤ QMin i j ∧ QMin i j ≤ QMax i j ∧ QMax i j < 1) ∧
       (∀ i j : Fin 2,
         (∃ a, IsReachabilityFeasible prog a ∧ a.Q i j = QMin i j) ∧
         (∃ a, IsReachabilityFeasible prog a ∧ a.Q i j = QMax i j)) ∧
       maxRowSum QMax = 11 / 8 ∧ 1 < maxRowSum QMax ∧
       1 / (1 - maxRowSum QMax) = -8 / 3 ∧
       (1 / (1 - maxRowSum QMax)) * maxVecEntry (fun j : Fin 2 ↦ ∑ k : Fin 2, RMax j k) = -4 / 3 ∧
       ∀ a, IsReachabilityFeasible prog a →
         ¬ (a.v 0 ≤
           (1 / (1 - maxRowSum QMax)) * maxVecEntry (fun j : Fin 2 ↦ ∑ k : Fin 2, RMax j k))) := by
  have haLo := tightErrataReachabilityAssignment_feasible (x₀ := 1 / 8) (by norm_num)
  have haHi := tightErrataReachabilityAssignment_feasible (x₀ := 3 / 8) (by norm_num)
  obtain ⟨hQMin, hQMax, hmax⟩ := tightErrataQBox_eval
  have hRMax : (Matrix.of fun i k : Fin 2 ↦
      (affineIntervalBound tightErrataReachabilityProgram.AR tightErrataReachabilityProgram.bR
        tightErrataThetaBox (i, k)).hi) = tightErrataR := by
    ext i k; fin_cases i <;> fin_cases k <;>
      norm_num [affineIntervalBound_hi, affineUpperBound_def, tightErrataReachabilityProgram,
        tightErrataR]
  have hRmaxEntry : maxVecEntry (fun j : Fin 2 ↦ ∑ k : Fin 2, tightErrataR j k) = 1 / 2 :=
    le_antisymm
      (maxVecEntry_le_iff.mpr fun j ↦ by fin_cases j <;> norm_num [tightErrataR, Fin.sum_univ_two])
      ((by norm_num [tightErrataR, Fin.sum_univ_two] :
          (1 / 2 : ℝ) ≤ ∑ k : Fin 2, tightErrataR 1 k).trans
        (le_maxVecEntry (fun j : Fin 2 ↦ ∑ k : Fin 2, tightErrataR j k) 1))
  have hFeasProps : ∀ a, IsReachabilityFeasible tightErrataReachabilityProgram a →
      IsUniformStrictlyRowSubstochastic a.Q ∧
      (∀ i : Fin 2, ∑ j : Fin 2, a.Q i j ≤ 7 / 8) ∧
      a.Q *ᵥ (1 : Fin 2 → ℝ) + a.R *ᵥ (1 : Fin 2 → ℝ) = (1 : Fin 2 → ℝ) ∧
      0 < a.v 0 ∧ 0 < a.v 1 ∧ a.v 0 = 1 ∧ a.v 1 = 1 := by
    intro a ha
    rcases isReachabilityFeasible_iff.mp ha with ⟨hv, hf, _, hQeq, hReq, _, _, hQ, _, _, hx⟩
    have hQ_eq : a.Q = tightErrataQOf a.x :=
      (unvecMatrix_vecMatrix a.Q).symm.trans (hQeq ▸ tightErrataQOf_eq_unvec hf)
    have hR_eq : a.R = tightErrataR := by
      ext r c; have h := congrFun hReq (r, c)
      fin_cases r <;> fin_cases c <;> simpa [tightErrataReachabilityProgram, tightErrataR] using h
    obtain ⟨_, hrow78, hsum1⟩ := tightErrataQOf_properties hx
    have hsum1' : a.Q *ᵥ (1 : Fin 2 → ℝ) + a.R *ᵥ (1 : Fin 2 → ℝ) = (1 : Fin 2 → ℝ) := by
      rw [hQ_eq, hR_eq]; exact hsum1
    have hv1 : a.v = (1 : Fin 2 → ℝ) :=
      (eq_inv_one_sub_mulVec_of_strictlyRowSubstochastic hQ hv).trans
        (eq_inv_one_sub_mulVec_of_strictlyRowSubstochastic hQ hsum1'.symm).symm
    have hv0 : a.v 0 = 1 := congrFun hv1 0
    have hv1' : a.v 1 = 1 := congrFun hv1 1
    exact ⟨hQ, hQ_eq ▸ hrow78, hsum1', by linarith, by linarith, hv0, hv1'⟩
  refine ⟨tightErrataReachabilityProgram, tightErrataThetaBox,
    isMILPRepresentableSet_tightErrataX, isMILPRepresentableFun_tightErrataF,
    fun x hx i j ↦ by fin_cases i; fin_cases j; exact hx,
    fun i j ↦ by fin_cases i; fin_cases j; exact
      ⟨⟨fun _ ↦ 1 / 8, by norm_num [tightErrataReachabilityProgram, tightErrataX], rfl⟩,
       ⟨fun _ ↦ 3 / 8, by norm_num [tightErrataReachabilityProgram, tightErrataX], rfl⟩⟩,
    ⟨_, haLo⟩, hFeasProps, ?_⟩
  dsimp only; rw [hRMax]; dsimp only [tightErrataReachabilityProgram]
  rw [hQMin, hQMax, hRmaxEntry, hmax]
  refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num,
    tightErrataQBox_entries_attained tightErrataReachabilityAssignment
      (IsReachabilityFeasible tightErrataReachabilityProgram) (fun a ↦ a.Q) haLo haHi
      (fun _ ↦ rfl),
    rfl, by norm_num, by norm_num, by norm_num, fun a ha ↦ ?_⟩
  rw [(hFeasProps a ha).2.2.2.2.2.1]; norm_num

/-- Strengthened Errata #1 full-program counterexample for `HittingTimeProgram` on `Fin 2`. -/
theorem exists_hittingTimeProgram_tight_box_maxRowSum_upper_gt_one_counterexample :
    ∃ (prog : HittingTimeProgram (Fin 2) (Fin 1) (Fin 1)
        (fun _ : Fin 1 ↦ Fin 1) (Fin 0) (Fin 0))
      (θBox : (Σ _ : Fin 1, Fin 1) → NumericalAnalysis.RealInterval),
      IsMILPRepresentableSet prog.X ∧
      (∀ i : Fin 1, IsMILPRepresentableFun (prog.f i)) ∧
      (∀ x ∈ prog.X, ∀ (i : Fin 1) (j : Fin 1), (θBox ⟨i, j⟩).mem (prog.f i x j)) ∧
      (∀ (i : Fin 1) (j : Fin 1),
        (∃ x ∈ prog.X, prog.f i x j = (θBox ⟨i, j⟩).lo) ∧
        (∃ x ∈ prog.X, prog.f i x j = (θBox ⟨i, j⟩).hi)) ∧
      (∃ a : HittingTimeAssignment (Fin 2) (Fin 1) (Fin 1) (fun _ : Fin 1 ↦ Fin 1),
        IsHittingTimeFeasible prog a) ∧
      (∀ a : HittingTimeAssignment (Fin 2) (Fin 1) (Fin 1) (fun _ : Fin 1 ↦ Fin 1),
        IsHittingTimeFeasible prog a →
          IsUniformStrictlyRowSubstochastic a.Q ∧
          (∀ i : Fin 2, ∑ j : Fin 2, a.Q i j ≤ 7 / 8) ∧
          0 < a.v 0 ∧ 0 < a.v 1 ∧ 1 ≤ a.v 0 ∧ 1 ≤ a.v 1) ∧
      (let QMin : Matrix (Fin 2) (Fin 2) ℝ :=
        Matrix.of fun i j ↦ (affineIntervalBound prog.AQ prog.bQ θBox (i, j)).lo
       let QMax : Matrix (Fin 2) (Fin 2) ℝ :=
        Matrix.of fun i j ↦ (affineIntervalBound prog.AQ prog.bQ θBox (i, j)).hi
       (∀ i j : Fin 2, 0 ≤ QMin i j ∧ QMin i j ≤ QMax i j ∧ QMax i j < 1) ∧
       (∀ i j : Fin 2,
         (∃ a, IsHittingTimeFeasible prog a ∧ a.Q i j = QMin i j) ∧
         (∃ a, IsHittingTimeFeasible prog a ∧ a.Q i j = QMax i j)) ∧
       maxRowSum QMax = 11 / 8 ∧ 1 < maxRowSum QMax ∧
       1 / (1 - maxRowSum QMax) = -8 / 3 ∧
       ∀ a, IsHittingTimeFeasible prog a → ¬ (a.v 0 ≤ 1 / (1 - maxRowSum QMax))) := by
  have haLo := tightErrataHittingTimeAssignment_feasible (x₀ := 1 / 8) (by norm_num)
  have haHi := tightErrataHittingTimeAssignment_feasible (x₀ := 3 / 8) (by norm_num)
  obtain ⟨hQMin, hQMax, hmax⟩ := tightErrataQBox_eval
  have hFeasProps : ∀ a, IsHittingTimeFeasible tightErrataHittingTimeProgram a →
      IsUniformStrictlyRowSubstochastic a.Q ∧
      (∀ i : Fin 2, ∑ j : Fin 2, a.Q i j ≤ 7 / 8) ∧
      0 < a.v 0 ∧ 0 < a.v 1 ∧ 1 ≤ a.v 0 ∧ 1 ≤ a.v 1 := by
    intro a ha
    rcases isHittingTimeFeasible_iff.mp ha with ⟨hv, hf, _, hQeq, _, _, hQ, _, hx⟩
    have hQ_eq : a.Q = tightErrataQOf a.x :=
      (unvecMatrix_vecMatrix a.Q).symm.trans (hQeq ▸ tightErrataQOf_eq_unvec hf)
    obtain ⟨_, hrow78, _⟩ := tightErrataQOf_properties hx
    have hv_eq := eq_inv_one_sub_mulVec_of_strictlyRowSubstochastic hQ hv
    have hv0 : 1 ≤ a.v 0 :=
      hv_eq ▸ one_le_hittingTime_v_of_strictlyRowSubstochastic hQ.nonneg hQ.rowSum_lt_one 0
    have hv1 : 1 ≤ a.v 1 :=
      hv_eq ▸ one_le_hittingTime_v_of_strictlyRowSubstochastic hQ.nonneg hQ.rowSum_lt_one 1
    exact ⟨hQ, hQ_eq ▸ hrow78, by linarith, by linarith, hv0, hv1⟩
  refine ⟨tightErrataHittingTimeProgram, tightErrataThetaBox,
    isMILPRepresentableSet_tightErrataX, isMILPRepresentableFun_tightErrataF,
    fun x hx i j ↦ by fin_cases i; fin_cases j; exact hx,
    fun i j ↦ by fin_cases i; fin_cases j; exact
      ⟨⟨fun _ ↦ 1 / 8, by norm_num [tightErrataHittingTimeProgram, tightErrataX], rfl⟩,
       ⟨fun _ ↦ 3 / 8, by norm_num [tightErrataHittingTimeProgram, tightErrataX], rfl⟩⟩,
    ⟨_, haLo⟩, hFeasProps, ?_⟩
  dsimp only [tightErrataHittingTimeProgram]
  rw [hQMin, hQMax, hmax]
  refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num,
    tightErrataQBox_entries_attained tightErrataHittingTimeAssignment
      (IsHittingTimeFeasible tightErrataHittingTimeProgram) (fun a ↦ a.Q) haLo haHi
      (fun _ ↦ rfl),
    rfl, by norm_num, by norm_num, fun a ha ↦ ?_⟩
  have hv0 := (hFeasProps a ha).2.2.2.2.1
  linarith

end StrengthenedTightBoxErrata

/-- Nonnegative scalar multiplication `c • A` on `NumericalAnalysis.IntervalMatrix ι κ`. -/
def smulIntervalMatrix {ι κ : Type*} (c : ℝ) (hc : 0 ≤ c)
    (A : NumericalAnalysis.IntervalMatrix ι κ) : NumericalAnalysis.IntervalMatrix ι κ where
  lo := c • A.lo
  hi := c • A.hi
  le i j := mul_le_mul_of_nonneg_left (A.le i j) hc

/-- Lower endpoint matrix of `smulIntervalMatrix c hc A`. -/
@[simp, grind =] theorem smulIntervalMatrix_lo {ι κ : Type*} (c : ℝ) (hc : 0 ≤ c)
    (A : NumericalAnalysis.IntervalMatrix ι κ) : (smulIntervalMatrix c hc A).lo = c • A.lo := rfl

/-- Upper endpoint matrix of `smulIntervalMatrix c hc A`. -/
@[simp, grind =] theorem smulIntervalMatrix_hi {ι κ : Type*} (c : ℝ) (hc : 0 ≤ c)
    (A : NumericalAnalysis.IntervalMatrix ι κ) : (smulIntervalMatrix c hc A).hi = c • A.hi := rfl

/-- Scaling membership soundness: if `M ∈ A` and `0 ≤ c`, then
`c • M ∈ smulIntervalMatrix c hc A`. -/
theorem mem_smulIntervalMatrix {ι κ : Type*} {c : ℝ} (hc : 0 ≤ c)
    {A : NumericalAnalysis.IntervalMatrix ι κ} {M : Matrix ι κ ℝ} (hM : A.mem M) :
    (smulIntervalMatrix c hc A).mem (c • M) :=
  (NumericalAnalysis.IntervalMatrix.mem_def _ _).mpr fun i j ↦
    ⟨mul_le_mul_of_nonneg_left (hM i j).1 hc, mul_le_mul_of_nonneg_left (hM i j).2 hc⟩

/-- Non-degenerate `Fin 2` joint-hypothesis witness for the repaired upper-matrix Corollaries D.2
and D.3 (`maxRowSum QMax < 1`). -/
theorem exists_reachability_hittingTime_upperMatrix_valid_witness :
    ∃ (Q QMax : Matrix (Fin 2) (Fin 2) ℝ) (R RMax : Matrix (Fin 2) (Fin 1) ℝ),
      IsUniformStrictlyRowSubstochastic Q ∧
      (∀ i j, 0 ≤ Q i j ∧ Q i j ≤ QMax i j) ∧
      maxRowSum QMax = 3 / 4 ∧ maxRowSum QMax < 1 ∧
      IsRectRowSubstochastic R ∧
      (∀ j k, 0 ≤ R j k ∧ R j k ≤ RMax j k) ∧
      (∀ i : Fin 2, 0 ≤ (((1 : Matrix (Fin 2) (Fin 2) ℝ) - Q)⁻¹ *ᵥ (R *ᵥ 1)) i ∧
        (((1 : Matrix (Fin 2) (Fin 2) ℝ) - Q)⁻¹ *ᵥ (R *ᵥ 1)) i ≤
          (1 / (1 - maxRowSum QMax)) * maxVecEntry (fun j ↦ ∑ k, RMax j k)) ∧
      (∀ i : Fin 2, 0 ≤ (((1 : Matrix (Fin 2) (Fin 2) ℝ) - Q)⁻¹ *ᵥ 1) i ∧
        (((1 : Matrix (Fin 2) (Fin 2) ℝ) - Q)⁻¹ *ᵥ 1) i ≤ 1 / (1 - maxRowSum QMax)) := by
  let QMax : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 / 2 : ℝ), 1 / 4], ![1 / 4, 1 / 2]]
  have hQ : IsUniformStrictlyRowSubstochastic errataCounterexampleQ :=
    isUniformStrictlyRowSubstochastic_iff.mpr
      ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [errataCounterexampleQ],
       fun i ↦ by fin_cases i <;> norm_num [errataCounterexampleQ, Fin.sum_univ_two]⟩
  have hR : IsRectRowSubstochastic errataCounterexampleR :=
    isRectRowSubstochastic_iff.mpr
      ⟨fun i k ↦ by fin_cases i <;> fin_cases k <;> norm_num [errataCounterexampleR],
       fun i ↦ by fin_cases i <;> norm_num [errataCounterexampleR, Fin.sum_univ_one]⟩
  have hQ_le : ∀ i j, 0 ≤ errataCounterexampleQ i j ∧ errataCounterexampleQ i j ≤ QMax i j := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [errataCounterexampleQ, QMax]
  have hmax : maxRowSum QMax = 3 / 4 := by
    have hrow : ∀ i : Fin 2, ∑ j : Fin 2, QMax i j = 3 / 4 := fun i ↦ by
      fin_cases i <;> norm_num [QMax, Fin.sum_univ_two]
    exact le_antisymm (maxRowSum_le_iff.mpr fun i ↦ (hrow i).le)
      ((hrow 0).symm.le.trans (rowSum_le_maxRowSum QMax 0))
  have hmax_lt : maxRowSum QMax < 1 := by rw [hmax]; norm_num
  exact ⟨errataCounterexampleQ, QMax, errataCounterexampleR, errataCounterexampleR,
    hQ, hQ_le, hmax, hmax_lt, hR, fun j k ↦ ⟨hR.nonneg j k, le_rfl⟩,
    fun i ↦ reachability_v_bounds_upperMatrix hQ.nonneg (fun r c ↦ (hQ_le r c).2) hmax_lt
      hR.nonneg (fun _ _ ↦ le_rfl) i,
    fun i ↦ hittingTime_v_bounds_upperMatrix hQ.nonneg (fun r c ↦ (hQ_le r c).2) hmax_lt i⟩

end ProgramBoundPropagationAndTightErrata

end

end Papers.arxiv_2501_15767
