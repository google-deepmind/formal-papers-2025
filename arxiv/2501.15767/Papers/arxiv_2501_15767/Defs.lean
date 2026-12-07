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

public import Mathlib.Data.EReal.Basic
public import PaperLib.LinearAlgebra.Matrix.MMatrix
public import PaperLib.LinearAlgebra.Matrix.Substochastic
public import PaperLib.Optimization.IntegerProgramming.Basic
public import TauCeti.Analysis.Convex.Polyhedron.Basic
public import TauCeti.Analysis.Convex.StdSimplex

/-!
# Core Definitions for Formal Verification of Learned Markov Processes

Defines the shared predicates, full-chain partition restrictions, Markov verification quantities,
matrix vectorization, multi-model concatenation, MILP-representable sets and functions on
`TauCeti.IsConvexPolyhedron`, and mixed-integer bilinear program structures and feasibility
predicates for learned Markov processes under standard Lean axioms.

## Main declarations

* **Markov predicates & partitions**: `IsSubstochasticVec`, `IsUniformStrictlyRowSubstochastic`,
  `IsRectRowSubstochastic`, `IsAbsorbingState`, `IsTransientState`, `transientSubmatrix`,
  `targetTransitionMatrix`, `transientInitVec`,
  `isUniformStrictlyRowSubstochastic_smul_of_mem_rowStochastic`,
  `perronRoot_smul_lt_one_of_mem_rowStochastic`, `isUnit_one_sub_smul_of_mem_rowStochastic`.
* **Core verification quantities**: `reachabilityValueVec`, `reachabilityProb`,
  `hittingTimeValueVec`, `expectedHittingTime`, `discountedValueVec`, `discountedReward`,
  `discountedRewardSeries`.
* **Vectorization & MILP-representability**: `vecMatrix`, `unvecMatrix`, `vecMatrixEquiv`,
  `vecMatrixLinearEquiv`, `concatModelOutputs`, `IsMILPRepresentableSet`,
  `IsMILPRepresentableFun`, `isConvexPolyhedron_halfspacePolyhedron`,
  `isConvexPolyhedron_jointHalfspace`.
* **Bilinear programs & feasibility**: `DiscountedRewardProgram`, `DiscountedRewardAssignment`,
  `IsDiscountedRewardFeasible`, `IsDiscountedRewardWindowFeasible`, `ReachabilityProgram`,
  `ReachabilityAssignment`, `IsReachabilityFeasible`, `IsReachabilityWindowFeasible`,
  `HittingTimeProgram`, `HittingTimeAssignment`, `IsHittingTimeFeasible`,
  `IsHittingTimeWindowFeasible`.

## Source correspondence

Corresponds to `main.tex`:
* Section 3: Markov chain/MRP preliminaries,
  transient/target partitions, and the three verification quantities.
* Section 3.1 (`Embedding ML Models`) and Appendix A:
  matrix vectorization, concatenated multi-model outputs, MILP-representable sets and functions,
  and optimization/feasibility bilinear programs with extended-real reward windows.

## Formalization notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2501_15767

/-! ### 1. Markov Process Predicates and Full-Chain Partition Restrictions -/

section Substochastic

variable {τ : Type*} [Fintype τ]

/-- A finite vector `πT : τ → ℝ` is substochastic if all entries are nonnegative and sum to at
most `1`. -/
def IsSubstochasticVec (πT : τ → ℝ) : Prop :=
  (∀ i, 0 ≤ πT i) ∧ ∑ i, πT i ≤ 1

/-- Definitional expansion of `IsSubstochasticVec`. -/
theorem isSubstochasticVec_def (πT : τ → ℝ) :
    IsSubstochasticVec πT ↔ (∀ i, 0 ≤ πT i) ∧ ∑ i, πT i ≤ 1 := Iff.rfl

/-- Characterization of `IsSubstochasticVec` by entrywise nonnegativity and total mass `≤ 1`. -/
@[simp, grind =] theorem isSubstochasticVec_iff {πT : τ → ℝ} :
    IsSubstochasticVec πT ↔ (∀ i, 0 ≤ πT i) ∧ ∑ i, πT i ≤ 1 := Iff.rfl

/-- Every component of a substochastic vector is nonnegative. -/
theorem IsSubstochasticVec.nonneg {πT : τ → ℝ} (hπ : IsSubstochasticVec πT) (i : τ) :
    0 ≤ πT i := hπ.1 i

/-- The components of a substochastic vector sum to at most `1`. -/
theorem IsSubstochasticVec.sum_le_one {πT : τ → ℝ} (hπ : IsSubstochasticVec πT) :
    ∑ i, πT i ≤ 1 := hπ.2

/-- Every component of a substochastic vector is at most `1`. -/
theorem IsSubstochasticVec.le_one {πT : τ → ℝ} (hπ : IsSubstochasticVec πT) (i : τ) :
    πT i ≤ 1 :=
  (Finset.single_le_sum (fun j _ ↦ hπ.nonneg j) (Finset.mem_univ i)).trans hπ.sum_le_one

/-- Every component of a substochastic vector lies in `[0, 1]`. -/
theorem IsSubstochasticVec.mem_Icc {πT : τ → ℝ} (hπ : IsSubstochasticVec πT) (i : τ) :
    πT i ∈ Set.Icc (0 : ℝ) 1 := ⟨hπ.nonneg i, hπ.le_one i⟩

/-- Every stochastic vector in `Convexity.StdSimplex ℝ τ` is substochastic. -/
theorem IsSubstochasticVec.of_mem_stdSimplex {πT : τ → ℝ}
    (hπ : πT ∈ Set.range (fun t : Convexity.StdSimplex ℝ τ ↦ ⇑t.weights)) :
    IsSubstochasticVec πT := by
  have ⟨hnn, hsum⟩ := Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mp hπ
  exact ⟨hnn, hsum.le⟩

/-- Point-mass initial distribution `Pi.single i 1` is substochastic. -/
theorem isSubstochasticVec_single [DecidableEq τ] (i : τ) :
    IsSubstochasticVec (Pi.single i (1 : ℝ)) :=
  ⟨fun j ↦ by by_cases h : j = i <;> simp [h], by simp⟩

/-- A square matrix `Q : Matrix τ τ ℝ` is uniformly strictly row-substochastic if all entries are
nonnegative and every row sum is strictly less than `1`. -/
def IsUniformStrictlyRowSubstochastic (Q : Matrix τ τ ℝ) : Prop :=
  (∀ i j, 0 ≤ Q i j) ∧ ∀ i, ∑ j, Q i j < 1

/-- Definitional expansion of `IsUniformStrictlyRowSubstochastic`. -/
theorem isUniformStrictlyRowSubstochastic_def (Q : Matrix τ τ ℝ) :
    IsUniformStrictlyRowSubstochastic Q ↔ (∀ i j, 0 ≤ Q i j) ∧ ∀ i, ∑ j, Q i j < 1 := Iff.rfl

/-- Characterization of `IsUniformStrictlyRowSubstochastic`. -/
@[simp, grind =] theorem isUniformStrictlyRowSubstochastic_iff {Q : Matrix τ τ ℝ} :
    IsUniformStrictlyRowSubstochastic Q ↔ (∀ i j, 0 ≤ Q i j) ∧ ∀ i, ∑ j, Q i j < 1 := Iff.rfl

/-- Entries of a uniformly strictly row-substochastic matrix are nonnegative. -/
theorem IsUniformStrictlyRowSubstochastic.nonneg {Q : Matrix τ τ ℝ}
    (hQ : IsUniformStrictlyRowSubstochastic Q) (i j : τ) : 0 ≤ Q i j := hQ.1 i j

/-- Every row sum of a uniformly strictly row-substochastic matrix is strictly less than `1`. -/
theorem IsUniformStrictlyRowSubstochastic.rowSum_lt_one {Q : Matrix τ τ ℝ}
    (hQ : IsUniformStrictlyRowSubstochastic Q) (i : τ) : ∑ j, Q i j < 1 := hQ.2 i

/-- Every entry of a uniformly strictly row-substochastic matrix is strictly less than `1`. -/
theorem IsUniformStrictlyRowSubstochastic.entry_lt_one {Q : Matrix τ τ ℝ}
    (hQ : IsUniformStrictlyRowSubstochastic Q) (i j : τ) : Q i j < 1 :=
  (Finset.single_le_sum (fun k _ ↦ hQ.nonneg i k) (Finset.mem_univ j)).trans_lt
    (hQ.rowSum_lt_one i)

/-- Every uniformly strictly row-substochastic matrix is row-substochastic. -/
theorem IsUniformStrictlyRowSubstochastic.isRowSubstochastic {Q : Matrix τ τ ℝ}
    (hQ : IsUniformStrictlyRowSubstochastic Q) : Q.IsRowSubstochastic :=
  ⟨hQ.nonneg, fun i ↦ (hQ.rowSum_lt_one i).le⟩

/-- On a nonempty state space, a uniformly strictly row-substochastic matrix is strictly
row-substochastic in the sense of `Matrix.IsStrictlyRowSubstochastic`. -/
theorem IsUniformStrictlyRowSubstochastic.isStrictlyRowSubstochastic [Nonempty τ]
    {Q : Matrix τ τ ℝ} (hQ : IsUniformStrictlyRowSubstochastic Q) :
    Q.IsStrictlyRowSubstochastic :=
  let ⟨i₀⟩ := ‹Nonempty τ›
  ⟨hQ.isRowSubstochastic, i₀, hQ.rowSum_lt_one i₀⟩

/-- Every uniformly strictly row-substochastic matrix has Perron root strictly less than `1`. -/
theorem IsUniformStrictlyRowSubstochastic.perronRoot_lt_one {Q : Matrix τ τ ℝ}
    (hQ : IsUniformStrictlyRowSubstochastic Q) : Q.perronRoot < 1 := by
  classical
  exact Matrix.perronRoot_lt_one_of_forall_exists_pow_rowSum_lt_one hQ.isRowSubstochastic
    fun i ↦ ⟨1, Nat.one_pos, by simpa using hQ.rowSum_lt_one i⟩

/-- For a uniformly strictly row-substochastic matrix `Q`, `1 - Q` is a unit. -/
theorem IsUniformStrictlyRowSubstochastic.isUnit_one_sub [DecidableEq τ] {Q : Matrix τ τ ℝ}
    (hQ : IsUniformStrictlyRowSubstochastic Q) : IsUnit ((1 : Matrix τ τ ℝ) - Q) :=
  Matrix.isUnit_one_sub_of_perronRoot_lt_one hQ.perronRoot_lt_one

/-- For a uniformly strictly row-substochastic matrix `Q`, `∑ Q^t` converges to `(1 - Q)⁻¹`. -/
theorem IsUniformStrictlyRowSubstochastic.hasSum_pow_inv_one_sub [DecidableEq τ]
    {Q : Matrix τ τ ℝ} (hQ : IsUniformStrictlyRowSubstochastic Q) :
    HasSum (fun t : ℕ ↦ Q ^ t) ((1 : Matrix τ τ ℝ) - Q)⁻¹ :=
  Matrix.hasSum_pow_inv_one_sub_of_perronRoot_lt_one hQ.perronRoot_lt_one

/-- For a uniformly strictly row-substochastic matrix `Q`, `(1 - Q)⁻¹` is entrywise nonnegative. -/
theorem IsUniformStrictlyRowSubstochastic.inv_one_sub_nonneg [DecidableEq τ] {Q : Matrix τ τ ℝ}
    (hQ : IsUniformStrictlyRowSubstochastic Q) (i j : τ) :
    0 ≤ ((1 : Matrix τ τ ℝ) - Q)⁻¹ i j :=
  Matrix.inv_one_sub_nonneg_of_perronRoot_lt_one hQ.nonneg hQ.perronRoot_lt_one i j

/-- Scaling a row-stochastic matrix `P` by `lam ∈ (0, 1)` produces a uniformly strictly
row-substochastic matrix `lam • P`. -/
theorem isUniformStrictlyRowSubstochastic_smul_of_mem_rowStochastic [DecidableEq τ]
    {P : Matrix τ τ ℝ} (hP : P ∈ Matrix.rowStochastic ℝ τ) {lam : ℝ}
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    IsUniformStrictlyRowSubstochastic (lam • P) := by
  refine ⟨fun i j ↦ mul_nonneg hlam.1.le (Matrix.nonneg_of_mem_rowStochastic hP), fun i ↦ ?_⟩
  simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum,
    Matrix.sum_row_of_mem_rowStochastic hP i, mul_one]
  exact hlam.2

/-- For row-stochastic `P` and `lam ∈ (0, 1)`, `(lam • P).perronRoot < 1`. -/
theorem perronRoot_smul_lt_one_of_mem_rowStochastic [DecidableEq τ] {P : Matrix τ τ ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ τ) {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    (lam • P).perronRoot < 1 :=
  (isUniformStrictlyRowSubstochastic_smul_of_mem_rowStochastic hP hlam).perronRoot_lt_one

/-- For row-stochastic `P` and `lam ∈ (0, 1)`, `1 - lam • P` is a unit. -/
theorem isUnit_one_sub_smul_of_mem_rowStochastic [DecidableEq τ] {P : Matrix τ τ ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ τ) {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    IsUnit ((1 : Matrix τ τ ℝ) - lam • P) :=
  (isUniformStrictlyRowSubstochastic_smul_of_mem_rowStochastic hP hlam).isUnit_one_sub

end Substochastic

section RectRowSubstochastic

variable {τ σ : Type*} [Fintype σ]

/-- A rectangular transition matrix `R : Matrix τ σ ℝ` from transient states `τ` to target states
`σ` is row-substochastic if all entries are nonnegative and every row sum is at most `1`. -/
def IsRectRowSubstochastic (R : Matrix τ σ ℝ) : Prop :=
  (∀ i j, 0 ≤ R i j) ∧ ∀ i, ∑ j, R i j ≤ 1

/-- Definitional expansion of `IsRectRowSubstochastic`. -/
theorem isRectRowSubstochastic_def (R : Matrix τ σ ℝ) :
    IsRectRowSubstochastic R ↔ (∀ i j, 0 ≤ R i j) ∧ ∀ i, ∑ j, R i j ≤ 1 := Iff.rfl

/-- Characterization of `IsRectRowSubstochastic`. -/
@[simp, grind =] theorem isRectRowSubstochastic_iff {R : Matrix τ σ ℝ} :
    IsRectRowSubstochastic R ↔ (∀ i j, 0 ≤ R i j) ∧ ∀ i, ∑ j, R i j ≤ 1 := Iff.rfl

/-- Entries of a rectangular row-substochastic matrix are nonnegative. -/
theorem IsRectRowSubstochastic.nonneg {R : Matrix τ σ ℝ}
    (hR : IsRectRowSubstochastic R) (i : τ) (j : σ) : 0 ≤ R i j := hR.1 i j

/-- Every row sum of a rectangular row-substochastic matrix is at most `1`. -/
theorem IsRectRowSubstochastic.rowSum_le_one {R : Matrix τ σ ℝ}
    (hR : IsRectRowSubstochastic R) (i : τ) : ∑ j, R i j ≤ 1 := hR.2 i

/-- Every entry of a rectangular row-substochastic matrix is at most `1`. -/
theorem IsRectRowSubstochastic.le_one {R : Matrix τ σ ℝ}
    (hR : IsRectRowSubstochastic R) (i : τ) (j : σ) : R i j ≤ 1 :=
  (Finset.single_le_sum (fun k _ ↦ hR.nonneg i k) (Finset.mem_univ j)).trans (hR.rowSum_le_one i)

/-- Acting on the all-ones vector `1 : σ → ℝ` computes the row sums of `R`. -/
@[scoped simp] theorem mulVec_one_apply (R : Matrix τ σ ℝ) (i : τ) :
    (R *ᵥ (1 : σ → ℝ)) i = ∑ j, R i j := by
  simp [Matrix.mulVec, dotProduct]

/-- For a rectangular row-substochastic matrix `R`, `R *ᵥ 1` is entrywise nonnegative. -/
theorem IsRectRowSubstochastic.mulVec_one_nonneg {R : Matrix τ σ ℝ}
    (hR : IsRectRowSubstochastic R) (i : τ) : 0 ≤ (R *ᵥ (1 : σ → ℝ)) i := by
  rw [mulVec_one_apply]
  exact Finset.sum_nonneg fun j _ ↦ hR.nonneg i j

/-- For a rectangular row-substochastic matrix `R`, `R *ᵥ 1` is entrywise at most `1`. -/
theorem IsRectRowSubstochastic.mulVec_one_le_one {R : Matrix τ σ ℝ}
    (hR : IsRectRowSubstochastic R) (i : τ) : (R *ᵥ (1 : σ → ℝ)) i ≤ 1 := by
  rw [mulVec_one_apply]
  exact hR.rowSum_le_one i

end RectRowSubstochastic

section AbsorbingAndPartition

variable {ι : Type*}

/-- A state `i : ι` of a Markov chain is absorbing if `P i j = 0` for all `j ≠ i`. -/
def IsAbsorbingState (P : Matrix ι ι ℝ) (i : ι) : Prop :=
  ∀ j ≠ i, P i j = 0

/-- Definitional expansion of `IsAbsorbingState`. -/
theorem isAbsorbingState_def (P : Matrix ι ι ℝ) (i : ι) :
    IsAbsorbingState P i ↔ ∀ j ≠ i, P i j = 0 := Iff.rfl

/-- Characterization of `IsAbsorbingState`. -/
@[simp, grind =] theorem isAbsorbingState_iff {P : Matrix ι ι ℝ} {i : ι} :
    IsAbsorbingState P i ↔ ∀ j ≠ i, P i j = 0 := Iff.rfl

/-- A state `i : ι` of a Markov chain is transient if it is not absorbing. -/
def IsTransientState (P : Matrix ι ι ℝ) (i : ι) : Prop :=
  ¬ IsAbsorbingState P i

/-- Definitional expansion of `IsTransientState`. -/
theorem isTransientState_def (P : Matrix ι ι ℝ) (i : ι) :
    IsTransientState P i ↔ ¬ IsAbsorbingState P i := Iff.rfl

/-- Characterization of `IsTransientState`. -/
@[simp, grind =] theorem isTransientState_iff {P : Matrix ι ι ℝ} {i : ι} :
    IsTransientState P i ↔ ∃ j ≠ i, P i j ≠ 0 := by
  rw [isTransientState_def, isAbsorbingState_iff]
  push Not
  rfl

/-- Restriction `Q` of transition matrix `P` to the transient complement `T = Sᶜ`. -/
def transientSubmatrix (P : Matrix ι ι ℝ) (S : Set ι) : Matrix (↥Sᶜ) (↥Sᶜ) ℝ :=
  P.submatrix Subtype.val Subtype.val

/-- Definitional expansion of `transientSubmatrix`. -/
theorem transientSubmatrix_def (P : Matrix ι ι ℝ) (S : Set ι) :
    transientSubmatrix P S = P.submatrix Subtype.val Subtype.val := by rfl

/-- Entry evaluation of `transientSubmatrix`. -/
@[simp, grind =] theorem transientSubmatrix_apply (P : Matrix ι ι ℝ) (S : Set ι)
    (i j : ↥Sᶜ) : transientSubmatrix P S i j = P i.1 j.1 := by rfl

/-- Transition submatrix `R` from the transient complement `T = Sᶜ` to target set `S`. -/
def targetTransitionMatrix (P : Matrix ι ι ℝ) (S : Set ι) : Matrix (↥Sᶜ) (↥S) ℝ :=
  P.submatrix Subtype.val Subtype.val

/-- Definitional expansion of `targetTransitionMatrix`. -/
theorem targetTransitionMatrix_def (P : Matrix ι ι ℝ) (S : Set ι) :
    targetTransitionMatrix P S = P.submatrix Subtype.val Subtype.val := by rfl

/-- Entry evaluation of `targetTransitionMatrix`. -/
@[simp, grind =] theorem targetTransitionMatrix_apply (P : Matrix ι ι ℝ) (S : Set ι)
    (i : ↥Sᶜ) (j : ↥S) : targetTransitionMatrix P S i j = P i.1 j.1 := by rfl

/-- Restriction `πT` of initial distribution `π` to the transient complement `T = Sᶜ`. -/
def transientInitVec (π : ι → ℝ) (S : Set ι) : ↥Sᶜ → ℝ :=
  fun i ↦ π i.1

/-- Definitional expansion of `transientInitVec`. -/
theorem transientInitVec_def (π : ι → ℝ) (S : Set ι) :
    transientInitVec π S = fun i ↦ π i.1 := by rfl

/-- Entry evaluation of `transientInitVec`. -/
@[simp, grind =] theorem transientInitVec_apply (π : ι → ℝ) (S : Set ι) (i : ↥Sᶜ) :
    transientInitVec π S i = π i.1 := by rfl

end AbsorbingAndPartition

/-! ### 2. Core Markov Verification Quantities -/

section CoreQuantities

variable {ι τ σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ] [Fintype σ]

/-- Reachability value vector `v = (I - Q)⁻¹ R 1` from each transient state in `τ`. -/
noncomputable def reachabilityValueVec (Q : Matrix τ τ ℝ) (R : Matrix τ σ ℝ) : τ → ℝ :=
  ((1 : Matrix τ τ ℝ) - Q)⁻¹ *ᵥ (R *ᵥ (1 : σ → ℝ))

/-- Definitional expansion of `reachabilityValueVec`. -/
theorem reachabilityValueVec_def (Q : Matrix τ τ ℝ) (R : Matrix τ σ ℝ) :
    reachabilityValueVec Q R = ((1 : Matrix τ τ ℝ) - Q)⁻¹ *ᵥ (R *ᵥ (1 : σ → ℝ)) := by rfl

/-- Reachability probability `πTᵀ (I - Q)⁻¹ R 1` from initial transient distribution `πT`. -/
noncomputable def reachabilityProb (πT : τ → ℝ) (Q : Matrix τ τ ℝ) (R : Matrix τ σ ℝ) : ℝ :=
  πT ⬝ᵥ reachabilityValueVec Q R

/-- Definitional expansion of `reachabilityProb`. -/
theorem reachabilityProb_def (πT : τ → ℝ) (Q : Matrix τ τ ℝ) (R : Matrix τ σ ℝ) :
    reachabilityProb πT Q R = πT ⬝ᵥ reachabilityValueVec Q R := by rfl

/-- Expected hitting time value vector `v = (I - Q)⁻¹ 1` from each transient state in `τ`. -/
noncomputable def hittingTimeValueVec (Q : Matrix τ τ ℝ) : τ → ℝ :=
  ((1 : Matrix τ τ ℝ) - Q)⁻¹ *ᵥ (1 : τ → ℝ)

/-- Definitional expansion of `hittingTimeValueVec`. -/
theorem hittingTimeValueVec_def (Q : Matrix τ τ ℝ) :
    hittingTimeValueVec Q = ((1 : Matrix τ τ ℝ) - Q)⁻¹ *ᵥ (1 : τ → ℝ) := by rfl

/-- Expected hitting time `πTᵀ (I - Q)⁻¹ 1` from initial transient distribution `πT`. -/
noncomputable def expectedHittingTime (πT : τ → ℝ) (Q : Matrix τ τ ℝ) : ℝ :=
  πT ⬝ᵥ hittingTimeValueVec Q

/-- Definitional expansion of `expectedHittingTime`. -/
theorem expectedHittingTime_def (πT : τ → ℝ) (Q : Matrix τ τ ℝ) :
    expectedHittingTime πT Q = πT ⬝ᵥ hittingTimeValueVec Q := by rfl

/-- Discounted value function vector `v = (I - λ P)⁻¹ r` of a Markov reward process. -/
noncomputable def discountedValueVec (lam : ℝ) (P : Matrix ι ι ℝ) (r : ι → ℝ) : ι → ℝ :=
  ((1 : Matrix ι ι ℝ) - lam • P)⁻¹ *ᵥ r

/-- Definitional expansion of `discountedValueVec`. -/
theorem discountedValueVec_def (lam : ℝ) (P : Matrix ι ι ℝ) (r : ι → ℝ) :
    discountedValueVec lam P r = ((1 : Matrix ι ι ℝ) - lam • P)⁻¹ *ᵥ r := by rfl

/-- Total infinite-horizon discounted reward `πᵀ (I - λ P)⁻¹ r` in resolvent form. -/
noncomputable def discountedReward (lam : ℝ) (π : ι → ℝ) (P : Matrix ι ι ℝ) (r : ι → ℝ) : ℝ :=
  π ⬝ᵥ discountedValueVec lam P r

/-- Definitional expansion of `discountedReward`. -/
theorem discountedReward_def (lam : ℝ) (π : ι → ℝ) (P : Matrix ι ι ℝ) (r : ι → ℝ) :
    discountedReward lam π P r = π ⬝ᵥ discountedValueVec lam P r := by rfl

/-- Total infinite-horizon discounted reward `∑'_{t=0}^∞ λ^t πᵀ P^t r` in time-series form. -/
noncomputable def discountedRewardSeries
    (lam : ℝ) (π : ι → ℝ) (P : Matrix ι ι ℝ) (r : ι → ℝ) : ℝ :=
  ∑' t : ℕ, lam ^ t * (π ⬝ᵥ ((P ^ t) *ᵥ r))

/-- Definitional expansion of `discountedRewardSeries`. -/
theorem discountedRewardSeries_def (lam : ℝ) (π : ι → ℝ) (P : Matrix ι ι ℝ) (r : ι → ℝ) :
    discountedRewardSeries lam π P r = ∑' t : ℕ, lam ^ t * (π ⬝ᵥ ((P ^ t) *ᵥ r)) := by rfl

end CoreQuantities

/-! ### 3. Matrix Vectorization, Multi-Model Concatenation, and MILP-Representability -/

section VectorizationAndConcat

variable {ι κ μ ιf : Type*} {ℓ : ιf → Type*}

/-- Vectorization `vec(M) : ι × κ → ℝ` of a matrix `M : Matrix ι κ ℝ` indexed by pairs. -/
def vecMatrix (M : Matrix ι κ ℝ) : ι × κ → ℝ :=
  fun p ↦ M p.1 p.2

/-- Definitional expansion of `vecMatrix`. -/
theorem vecMatrix_def (M : Matrix ι κ ℝ) : vecMatrix M = fun p ↦ M p.1 p.2 := by rfl

/-- Evaluation of `vecMatrix M` at a row-column pair `p = (i, j)`. -/
@[simp, grind =] theorem vecMatrix_apply (M : Matrix ι κ ℝ) (p : ι × κ) :
    vecMatrix M p = M p.1 p.2 := by rfl

/-- Inverse of matrix vectorization, reshaping `v : ι × κ → ℝ` into `Matrix ι κ ℝ`. -/
def unvecMatrix (v : ι × κ → ℝ) : Matrix ι κ ℝ :=
  fun i j ↦ v (i, j)

/-- Definitional expansion of `unvecMatrix`. -/
theorem unvecMatrix_def (v : ι × κ → ℝ) : unvecMatrix v = fun i j ↦ v (i, j) := by rfl

/-- Evaluation of `unvecMatrix v` at row `i` and column `j`. -/
@[simp, grind =] theorem unvecMatrix_apply (v : ι × κ → ℝ) (i : ι) (j : κ) :
    unvecMatrix v i j = v (i, j) := by rfl

/-- `unvecMatrix` is a left inverse to `vecMatrix`. -/
@[simp] theorem unvecMatrix_vecMatrix (M : Matrix ι κ ℝ) : unvecMatrix (vecMatrix M) = M := by rfl

/-- `vecMatrix` is a left inverse to `unvecMatrix`. -/
@[simp] theorem vecMatrix_unvecMatrix (v : ι × κ → ℝ) : vecMatrix (unvecMatrix v) = v := by rfl

/-- Equivalence between `Matrix ι κ ℝ` and vectorized representations `ι × κ → ℝ`. -/
def vecMatrixEquiv : Matrix ι κ ℝ ≃ (ι × κ → ℝ) where
  toFun := vecMatrix
  invFun := unvecMatrix
  left_inv := unvecMatrix_vecMatrix
  right_inv := vecMatrix_unvecMatrix

/-- Evaluation of `vecMatrixEquiv`. -/
@[simp] theorem vecMatrixEquiv_apply (M : Matrix ι κ ℝ) :
    vecMatrixEquiv M = vecMatrix M := by rfl

/-- Evaluation of `vecMatrixEquiv.symm`. -/
@[simp] theorem vecMatrixEquiv_symm_apply (v : ι × κ → ℝ) :
    vecMatrixEquiv.symm v = unvecMatrix v := by rfl

/-- `ℝ`-linear equivalence between `Matrix ι κ ℝ` and `ι × κ → ℝ` given by `vecMatrix`. -/
def vecMatrixLinearEquiv : Matrix ι κ ℝ ≃ₗ[ℝ] (ι × κ → ℝ) where
  toEquiv := vecMatrixEquiv
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation of `vecMatrixLinearEquiv`. -/
@[simp] theorem vecMatrixLinearEquiv_apply (M : Matrix ι κ ℝ) :
    vecMatrixLinearEquiv M = vecMatrix M := by rfl

/-- Evaluation of `vecMatrixLinearEquiv.symm`. -/
@[simp] theorem vecMatrixLinearEquiv_symm_apply (v : ι × κ → ℝ) :
    vecMatrixLinearEquiv.symm v = unvecMatrix v := by rfl

/-- Concatenated output vector `θ = [f₁(x), …, f_{k_f}(x)]ᵀ` of a family of ML models. -/
def concatModelOutputs (f : ∀ i : ιf, (μ → ℝ) → (ℓ i → ℝ)) (x : μ → ℝ) :
    (Σ i : ιf, ℓ i) → ℝ :=
  fun p ↦ f p.1 x p.2

/-- Definitional expansion of `concatModelOutputs`. -/
theorem concatModelOutputs_def (f : ∀ i : ιf, (μ → ℝ) → (ℓ i → ℝ)) (x : μ → ℝ) :
    concatModelOutputs f x = fun p ↦ f p.1 x p.2 := by rfl

/-- Evaluation of `concatModelOutputs` at a model-output coordinate `p = ⟨i, j⟩`. -/
@[simp, grind =] theorem concatModelOutputs_apply
    (f : ∀ i : ιf, (μ → ℝ) → (ℓ i → ℝ)) (x : μ → ℝ) (p : Σ i : ιf, ℓ i) :
    concatModelOutputs f x p = f p.1 x p.2 := by rfl

/-- Coordinatewise characterization of `θ = concatModelOutputs f x`. -/
theorem eq_concatModelOutputs_iff {f : ∀ i : ιf, (μ → ℝ) → (ℓ i → ℝ)} {x : μ → ℝ}
    {θ : (Σ i : ιf, ℓ i) → ℝ} :
    θ = concatModelOutputs f x ↔ ∀ i : ιf, (fun j ↦ θ ⟨i, j⟩) = f i x := by
  refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
  · ext j; rw [h, concatModelOutputs_apply]
  · ext ⟨i, j⟩; rw [concatModelOutputs_apply]; exact congrFun (h i) j

end VectorizationAndConcat

section MILPRepresentable

/-- A subset `S ⊆ E` is MILP-representable if it is a finite union of convex polyhedra in the
sense of `TauCeti.IsConvexPolyhedron`. -/
def IsMILPRepresentableSet {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (S : Set E) : Prop :=
  ∃ (L : List (Set E)), (∀ P ∈ L, TauCeti.IsConvexPolyhedron P) ∧ S = ⋃ P ∈ L, P

/-- Definitional expansion of `IsMILPRepresentableSet`. -/
theorem isMILPRepresentableSet_def {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (S : Set E) :
    IsMILPRepresentableSet S ↔
      ∃ (L : List (Set E)), (∀ P ∈ L, TauCeti.IsConvexPolyhedron P) ∧ S = ⋃ P ∈ L, P :=
  Iff.rfl

/-- Characterization of `IsMILPRepresentableSet`. -/
theorem isMILPRepresentableSet_iff {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {S : Set E} :
    IsMILPRepresentableSet S ↔
      ∃ (L : List (Set E)), (∀ P ∈ L, TauCeti.IsConvexPolyhedron P) ∧ S = ⋃ P ∈ L, P :=
  Iff.rfl

/-- A function `f : (μ → ℝ) → (ℓ → ℝ)` is MILP-representable if its graph
`{ (x, y) | y = f x }` is a MILP-representable subset of `(μ → ℝ) × (ℓ → ℝ)`. -/
def IsMILPRepresentableFun {μ ℓ : Type*} (f : (μ → ℝ) → (ℓ → ℝ)) : Prop :=
  IsMILPRepresentableSet { p : (μ → ℝ) × (ℓ → ℝ) | p.2 = f p.1 }

/-- Definitional expansion of `IsMILPRepresentableFun`. -/
theorem isMILPRepresentableFun_def {μ ℓ : Type*} (f : (μ → ℝ) → (ℓ → ℝ)) :
    IsMILPRepresentableFun f ↔
      IsMILPRepresentableSet { p : (μ → ℝ) × (ℓ → ℝ) | p.2 = f p.1 } := Iff.rfl

/-- Characterization of `IsMILPRepresentableFun`. -/
theorem isMILPRepresentableFun_iff {μ ℓ : Type*} {f : (μ → ℝ) → (ℓ → ℝ)} :
    IsMILPRepresentableFun f ↔
      IsMILPRepresentableSet { p : (μ → ℝ) × (ℓ → ℝ) | p.2 = f p.1 } := Iff.rfl

private lemma continuous_sum_mul_apply {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (c : ι → ℝ) (g : ι → α → ℝ) (hg : ∀ j ∈ s, Continuous (g j)) :
    Continuous fun x ↦ ∑ j ∈ s, c j * g j x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have h1 : Continuous fun x ↦ c a * g a x :=
      continuous_const.mul (hg a (Finset.mem_insert_self a s))
    have h2 : Continuous fun x ↦ ∑ j ∈ s, c j * g j x :=
      ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)
    have hadd : Continuous fun x ↦ c a * g a x + ∑ j ∈ s, c j * g j x := h1.add h2
    simpa only [Finset.sum_insert ha] using hadd

private def mulVecRowAffine {κ μ : Type*} [Fintype μ]
    (A : Matrix κ μ ℝ) (b : κ → ℝ) (i : κ) : (μ → ℝ) →ᴬ[ℝ] ℝ where
  toFun x := (A *ᵥ x) i - b i
  linear := LinearMap.proj i ∘ₗ A.mulVecLin
  map_vadd' x v := by
    simp only [vadd_eq_add, LinearMap.comp_apply, Matrix.mulVecLin_apply, LinearMap.proj_apply,
      Matrix.mulVec_add, Pi.add_apply]
    ring
  cont := by
    have hmul : Continuous fun x : μ → ℝ ↦ (A *ᵥ x) i := by
      change Continuous fun x : μ → ℝ ↦ ∑ j : μ, A i j * x j
      exact continuous_sum_mul_apply Finset.univ (A i) (fun j (x : μ → ℝ) ↦ x j)
        fun j _ ↦ continuous_apply j
    exact hmul.sub continuous_const

/-- Every finite matrix halfspace polyhedron `A.halfspacePolyhedron b = {x | A *ᵥ x ≤ b}` is a
convex polyhedron in the sense of `TauCeti.IsConvexPolyhedron`. -/
theorem isConvexPolyhedron_halfspacePolyhedron {κ μ : Type*} [Finite κ] [Fintype μ]
    (A : Matrix κ μ ℝ) (b : κ → ℝ) :
    TauCeti.IsConvexPolyhedron (A.halfspacePolyhedron b) := by
  have heq : A.halfspacePolyhedron b = { x : μ → ℝ | ∀ i : κ, mulVecRowAffine A b i x ≤ 0 } := by
    ext x
    rw [Matrix.mem_halfspacePolyhedron_iff]
    simp [Pi.le_def, mulVecRowAffine]
  rw [heq]
  exact TauCeti.isConvexPolyhedron_setOf_forall (mulVecRowAffine A b)

private def jointMulVecRowAffine {κ μ ℓ : Type*} [Fintype μ] [Fintype ℓ]
    (Ax : Matrix κ μ ℝ) (Ay : Matrix κ ℓ ℝ) (b : κ → ℝ) (i : κ) :
    ((μ → ℝ) × (ℓ → ℝ)) →ᴬ[ℝ] ℝ where
  toFun p := (Ax *ᵥ p.1) i + (Ay *ᵥ p.2) i - b i
  linear := (LinearMap.proj i ∘ₗ Ax.mulVecLin).coprod (LinearMap.proj i ∘ₗ Ay.mulVecLin)
  map_vadd' p v := by
    simp only [vadd_eq_add, Prod.fst_add, Prod.snd_add, LinearMap.coprod_apply,
      LinearMap.comp_apply, Matrix.mulVecLin_apply, LinearMap.proj_apply,
      Matrix.mulVec_add, Pi.add_apply]
    ring
  cont := by
    have hx : Continuous fun p : (μ → ℝ) × (ℓ → ℝ) ↦ (Ax *ᵥ p.1) i := by
      change Continuous fun p : (μ → ℝ) × (ℓ → ℝ) ↦ ∑ j : μ, Ax i j * p.1 j
      exact continuous_sum_mul_apply Finset.univ (Ax i) (fun j (p : (μ → ℝ) × (ℓ → ℝ)) ↦ p.1 j)
        fun j _ ↦ (continuous_apply j).comp continuous_fst
    have hy : Continuous fun p : (μ → ℝ) × (ℓ → ℝ) ↦ (Ay *ᵥ p.2) i := by
      change Continuous fun p : (μ → ℝ) × (ℓ → ℝ) ↦ ∑ j : ℓ, Ay i j * p.2 j
      exact continuous_sum_mul_apply Finset.univ (Ay i) (fun j (p : (μ → ℝ) × (ℓ → ℝ)) ↦ p.2 j)
        fun j _ ↦ (continuous_apply j).comp continuous_snd
    exact (hx.add hy).sub continuous_const

/-- Every joint finite linear inequality set `{ (x, y) | Ax *ᵥ x + Ay *ᵥ y ≤ b }` is a convex
polyhedron in `(μ → ℝ) × (ℓ → ℝ)`. -/
theorem isConvexPolyhedron_jointHalfspace {κ μ ℓ : Type*} [Finite κ] [Fintype μ] [Fintype ℓ]
    (Ax : Matrix κ μ ℝ) (Ay : Matrix κ ℓ ℝ) (b : κ → ℝ) :
    TauCeti.IsConvexPolyhedron { p : (μ → ℝ) × (ℓ → ℝ) | Ax *ᵥ p.1 + Ay *ᵥ p.2 ≤ b } := by
  have heq : { p : (μ → ℝ) × (ℓ → ℝ) | Ax *ᵥ p.1 + Ay *ᵥ p.2 ≤ b } =
      { p | ∀ i : κ, jointMulVecRowAffine Ax Ay b i p ≤ 0 } := by
    ext p
    simp [Pi.le_def, jointMulVecRowAffine]
  rw [heq]
  exact TauCeti.isConvexPolyhedron_setOf_forall (jointMulVecRowAffine Ax Ay b)

end MILPRepresentable

/-! ### 4. Bilinear Program Structures and Feasibility Predicates -/

section BilinearFormulations

variable {ι τ σ μ ιf κπ κP κr κQ κQR : Type*} {ℓ : ιf → Type*}

/-- Problem data for the mixed-integer bilinear optimization problem for the total
infinite-horizon discounted reward of a Markov reward process with embedded ML models `f`. -/
structure DiscountedRewardProgram (ι μ ιf : Type*) (ℓ : ιf → Type*) (κπ κP κr : Type*) where
  /-- Discount factor `λ ∈ (0, 1)`. -/ lam : ℝ
  /-- Family of ML models `fᵢ : (μ → ℝ) → (ℓ i → ℝ)`. -/ f : ∀ i : ιf, (μ → ℝ) → (ℓ i → ℝ)
  /-- Affine weight matrix mapping `θ` to initial distribution `π`. -/ Aπ : Matrix ι (Σ i, ℓ i) ℝ
  /-- Affine offset vector for initial distribution `π`. -/ bπ : ι → ℝ
  /-- Affine weight matrix mapping `θ` to `vec(P)`. -/ AP : Matrix (ι × ι) (Σ i, ℓ i) ℝ
  /-- Affine offset vector for `vec(P)`. -/ bP : ι × ι → ℝ
  /-- Affine weight matrix mapping `θ` to reward vector `r`. -/ Ar : Matrix ι (Σ i, ℓ i) ℝ
  /-- Affine offset vector for reward vector `r`. -/ br : ι → ℝ
  /-- Linear inequality matrix on `π`. -/ Cπ : Matrix κπ ι ℝ
  /-- Linear inequality right-hand side on `π`. -/ dπ : κπ → ℝ
  /-- Linear inequality matrix on `vec(P)`. -/ CP : Matrix κP (ι × ι) ℝ
  /-- Linear inequality right-hand side on `vec(P)`. -/ dP : κP → ℝ
  /-- Linear inequality matrix on `r`. -/ Cr : Matrix κr ι ℝ
  /-- Linear inequality right-hand side on `r`. -/ dr : κr → ℝ
  /-- Feature domain `𝒳 ⊆ (μ → ℝ)`. -/ X : Set (μ → ℝ)

/-- Decision variables `(π, P, r, v, x, θ)` of the discounted reward bilinear program. -/
structure DiscountedRewardAssignment (ι μ ιf : Type*) (ℓ : ιf → Type*) where
  /-- Initial state distribution vector `π`. -/ π : ι → ℝ
  /-- State transition probability matrix `P`. -/ P : Matrix ι ι ℝ
  /-- State reward vector `r`. -/ r : ι → ℝ
  /-- Discounted value function vector `v`. -/ v : ι → ℝ
  /-- Input feature vector `x`. -/ x : μ → ℝ
  /-- Concatenated ML output vector `θ`. -/ θ : (Σ i, ℓ i) → ℝ

/-- Feasibility predicate for the discounted reward bilinear optimization problem. -/
def IsDiscountedRewardFeasible [Fintype ι] [DecidableEq ι] [Fintype ιf] [∀ i, Fintype (ℓ i)]
    (prog : DiscountedRewardProgram ι μ ιf ℓ κπ κP κr)
    (a : DiscountedRewardAssignment ι μ ιf ℓ) : Prop :=
  a.v = prog.lam • (a.P *ᵥ a.v) + a.r ∧ (∀ i : ιf, (fun j ↦ a.θ ⟨i, j⟩) = prog.f i a.x) ∧
    a.π = prog.Aπ *ᵥ a.θ + prog.bπ ∧ vecMatrix a.P = prog.AP *ᵥ a.θ + prog.bP ∧
    a.r = prog.Ar *ᵥ a.θ + prog.br ∧ prog.Cπ *ᵥ a.π ≤ prog.dπ ∧
    prog.CP *ᵥ vecMatrix a.P ≤ prog.dP ∧ prog.Cr *ᵥ a.r ≤ prog.dr ∧
    a.P ∈ Matrix.rowStochastic ℝ ι ∧
    a.π ∈ Set.range (fun t : Convexity.StdSimplex ℝ ι ↦ ⇑t.weights) ∧ a.x ∈ prog.X

/-- Definitional expansion of `IsDiscountedRewardFeasible`. -/
theorem isDiscountedRewardFeasible_def [Fintype ι] [DecidableEq ι] [Fintype ιf]
    [∀ i, Fintype (ℓ i)] (prog : DiscountedRewardProgram ι μ ιf ℓ κπ κP κr)
    (a : DiscountedRewardAssignment ι μ ιf ℓ) :
    IsDiscountedRewardFeasible prog a ↔
      a.v = prog.lam • (a.P *ᵥ a.v) + a.r ∧ (∀ i : ιf, (fun j ↦ a.θ ⟨i, j⟩) = prog.f i a.x) ∧
        a.π = prog.Aπ *ᵥ a.θ + prog.bπ ∧ vecMatrix a.P = prog.AP *ᵥ a.θ + prog.bP ∧
        a.r = prog.Ar *ᵥ a.θ + prog.br ∧ prog.Cπ *ᵥ a.π ≤ prog.dπ ∧
        prog.CP *ᵥ vecMatrix a.P ≤ prog.dP ∧ prog.Cr *ᵥ a.r ≤ prog.dr ∧
        a.P ∈ Matrix.rowStochastic ℝ ι ∧
        a.π ∈ Set.range (fun t : Convexity.StdSimplex ℝ ι ↦ ⇑t.weights) ∧ a.x ∈ prog.X := Iff.rfl

/-- Characterization of `IsDiscountedRewardFeasible`. -/
@[simp, grind =] theorem isDiscountedRewardFeasible_iff [Fintype ι] [DecidableEq ι] [Fintype ιf]
    [∀ i, Fintype (ℓ i)] {prog : DiscountedRewardProgram ι μ ιf ℓ κπ κP κr}
    {a : DiscountedRewardAssignment ι μ ιf ℓ} :
    IsDiscountedRewardFeasible prog a ↔
      a.v = prog.lam • (a.P *ᵥ a.v) + a.r ∧ (∀ i : ιf, (fun j ↦ a.θ ⟨i, j⟩) = prog.f i a.x) ∧
        a.π = prog.Aπ *ᵥ a.θ + prog.bπ ∧ vecMatrix a.P = prog.AP *ᵥ a.θ + prog.bP ∧
        a.r = prog.Ar *ᵥ a.θ + prog.br ∧ prog.Cπ *ᵥ a.π ≤ prog.dπ ∧
        prog.CP *ᵥ vecMatrix a.P ≤ prog.dP ∧ prog.Cr *ᵥ a.r ≤ prog.dr ∧
        a.P ∈ Matrix.rowStochastic ℝ ι ∧
        a.π ∈ Set.range (fun t : Convexity.StdSimplex ℝ ι ↦ ⇑t.weights) ∧ a.x ∈ prog.X := Iff.rfl

/-- Extended-real window feasibility predicate `Wmin ≤ πᵀ v ≤ Wmax` for the discounted reward
problem, supporting `Wmin, Wmax : EReal` (`±∞`). -/
def IsDiscountedRewardWindowFeasible [Fintype ι] [DecidableEq ι] [Fintype ιf] [∀ i, Fintype (ℓ i)]
    (prog : DiscountedRewardProgram ι μ ιf ℓ κπ κP κr) (Wmin Wmax : EReal)
    (a : DiscountedRewardAssignment ι μ ιf ℓ) : Prop :=
  IsDiscountedRewardFeasible prog a ∧
    Wmin ≤ ((a.π ⬝ᵥ a.v : ℝ) : EReal) ∧ ((a.π ⬝ᵥ a.v : ℝ) : EReal) ≤ Wmax

/-- Definitional expansion of `IsDiscountedRewardWindowFeasible`. -/
theorem isDiscountedRewardWindowFeasible_def [Fintype ι] [DecidableEq ι] [Fintype ιf]
    [∀ i, Fintype (ℓ i)] (prog : DiscountedRewardProgram ι μ ιf ℓ κπ κP κr) (Wmin Wmax : EReal)
    (a : DiscountedRewardAssignment ι μ ιf ℓ) :
    IsDiscountedRewardWindowFeasible prog Wmin Wmax a ↔
      IsDiscountedRewardFeasible prog a ∧
        Wmin ≤ ((a.π ⬝ᵥ a.v : ℝ) : EReal) ∧ ((a.π ⬝ᵥ a.v : ℝ) : EReal) ≤ Wmax := Iff.rfl

/-- Characterization of `IsDiscountedRewardWindowFeasible`. -/
@[simp, grind =] theorem isDiscountedRewardWindowFeasible_iff [Fintype ι] [DecidableEq ι]
    [Fintype ιf] [∀ i, Fintype (ℓ i)] {prog : DiscountedRewardProgram ι μ ιf ℓ κπ κP κr}
    {Wmin Wmax : EReal} {a : DiscountedRewardAssignment ι μ ιf ℓ} :
    IsDiscountedRewardWindowFeasible prog Wmin Wmax a ↔
      IsDiscountedRewardFeasible prog a ∧
        Wmin ≤ ((a.π ⬝ᵥ a.v : ℝ) : EReal) ∧ ((a.π ⬝ᵥ a.v : ℝ) : EReal) ≤ Wmax := Iff.rfl

/-- Problem data for the mixed-integer bilinear optimization problem for reachability to target
states `σ` from transient states `τ` with embedded ML models `f`. -/
structure ReachabilityProgram (τ σ μ ιf : Type*) (ℓ : ιf → Type*) (κπ κQR : Type*) where
  /-- Family of ML models `fᵢ : (μ → ℝ) → (ℓ i → ℝ)`. -/ f : ∀ i : ιf, (μ → ℝ) → (ℓ i → ℝ)
  /-- Affine weight matrix mapping `θ` to initial transient distribution `πT`. -/
  Aπ : Matrix τ (Σ i, ℓ i) ℝ
  /-- Affine offset vector for `πT`. -/ bπ : τ → ℝ
  /-- Affine weight matrix mapping `θ` to `vec(Q)`. -/ AQ : Matrix (τ × τ) (Σ i, ℓ i) ℝ
  /-- Affine offset vector for `vec(Q)`. -/ bQ : τ × τ → ℝ
  /-- Affine weight matrix mapping `θ` to `vec(R)`. -/ AR : Matrix (τ × σ) (Σ i, ℓ i) ℝ
  /-- Affine offset vector for `vec(R)`. -/ bR : τ × σ → ℝ
  /-- Linear inequality matrix on `πT`. -/ Cπ : Matrix κπ τ ℝ
  /-- Linear inequality right-hand side on `πT`. -/ dπ : κπ → ℝ
  /-- Joint linear inequality matrix on `[vec(Q), vec(R)]`. -/
  CQR : Matrix κQR ((τ × τ) ⊕ (τ × σ)) ℝ
  /-- Joint linear inequality right-hand side on `[vec(Q), vec(R)]`. -/ dQR : κQR → ℝ
  /-- Feature domain `𝒳 ⊆ (μ → ℝ)`. -/ X : Set (μ → ℝ)

/-- Decision variables `(πT, Q, R, v, x, θ)` of the reachability bilinear program. -/
structure ReachabilityAssignment (τ σ μ ιf : Type*) (ℓ : ιf → Type*) where
  /-- Initial distribution `πT` over transient states `τ`. -/ πT : τ → ℝ
  /-- Sub-transition matrix `Q` among transient states `τ`. -/ Q : Matrix τ τ ℝ
  /-- Transition matrix `R` from transient states `τ` to target states `σ`. -/ R : Matrix τ σ ℝ
  /-- Reachability value vector `v`. -/ v : τ → ℝ
  /-- Input feature vector `x`. -/ x : μ → ℝ
  /-- Concatenated ML output vector `θ`. -/ θ : (Σ i, ℓ i) → ℝ

/-- Feasibility predicate for the reachability bilinear optimization problem. -/
def IsReachabilityFeasible [Fintype τ] [Fintype σ] [Fintype ιf] [∀ i, Fintype (ℓ i)]
    (prog : ReachabilityProgram τ σ μ ιf ℓ κπ κQR)
    (a : ReachabilityAssignment τ σ μ ιf ℓ) : Prop :=
  a.v = a.Q *ᵥ a.v + a.R *ᵥ (1 : σ → ℝ) ∧ (∀ i : ιf, (fun j ↦ a.θ ⟨i, j⟩) = prog.f i a.x) ∧
    a.πT = prog.Aπ *ᵥ a.θ + prog.bπ ∧ vecMatrix a.Q = prog.AQ *ᵥ a.θ + prog.bQ ∧
    vecMatrix a.R = prog.AR *ᵥ a.θ + prog.bR ∧ prog.Cπ *ᵥ a.πT ≤ prog.dπ ∧
    prog.CQR *ᵥ Sum.elim (vecMatrix a.Q) (vecMatrix a.R) ≤ prog.dQR ∧
    IsUniformStrictlyRowSubstochastic a.Q ∧ IsRectRowSubstochastic a.R ∧
    IsSubstochasticVec a.πT ∧ a.x ∈ prog.X

/-- Definitional expansion of `IsReachabilityFeasible`. -/
theorem isReachabilityFeasible_def [Fintype τ] [Fintype σ] [Fintype ιf] [∀ i, Fintype (ℓ i)]
    (prog : ReachabilityProgram τ σ μ ιf ℓ κπ κQR)
    (a : ReachabilityAssignment τ σ μ ιf ℓ) :
    IsReachabilityFeasible prog a ↔
      a.v = a.Q *ᵥ a.v + a.R *ᵥ (1 : σ → ℝ) ∧ (∀ i : ιf, (fun j ↦ a.θ ⟨i, j⟩) = prog.f i a.x) ∧
        a.πT = prog.Aπ *ᵥ a.θ + prog.bπ ∧ vecMatrix a.Q = prog.AQ *ᵥ a.θ + prog.bQ ∧
        vecMatrix a.R = prog.AR *ᵥ a.θ + prog.bR ∧ prog.Cπ *ᵥ a.πT ≤ prog.dπ ∧
        prog.CQR *ᵥ Sum.elim (vecMatrix a.Q) (vecMatrix a.R) ≤ prog.dQR ∧
        IsUniformStrictlyRowSubstochastic a.Q ∧ IsRectRowSubstochastic a.R ∧
        IsSubstochasticVec a.πT ∧ a.x ∈ prog.X := Iff.rfl

/-- Characterization of `IsReachabilityFeasible`. -/
@[simp, grind =] theorem isReachabilityFeasible_iff [Fintype τ] [Fintype σ] [Fintype ιf]
    [∀ i, Fintype (ℓ i)] {prog : ReachabilityProgram τ σ μ ιf ℓ κπ κQR}
    {a : ReachabilityAssignment τ σ μ ιf ℓ} :
    IsReachabilityFeasible prog a ↔
      a.v = a.Q *ᵥ a.v + a.R *ᵥ (1 : σ → ℝ) ∧ (∀ i : ιf, (fun j ↦ a.θ ⟨i, j⟩) = prog.f i a.x) ∧
        a.πT = prog.Aπ *ᵥ a.θ + prog.bπ ∧ vecMatrix a.Q = prog.AQ *ᵥ a.θ + prog.bQ ∧
        vecMatrix a.R = prog.AR *ᵥ a.θ + prog.bR ∧ prog.Cπ *ᵥ a.πT ≤ prog.dπ ∧
        prog.CQR *ᵥ Sum.elim (vecMatrix a.Q) (vecMatrix a.R) ≤ prog.dQR ∧
        IsUniformStrictlyRowSubstochastic a.Q ∧ IsRectRowSubstochastic a.R ∧
        IsSubstochasticVec a.πT ∧ a.x ∈ prog.X := Iff.rfl

/-- Extended-real window feasibility predicate `Wmin ≤ πTᵀ v ≤ Wmax` for the reachability
problem, supporting `Wmin, Wmax : EReal` (`±∞`). -/
def IsReachabilityWindowFeasible [Fintype τ] [Fintype σ] [Fintype ιf] [∀ i, Fintype (ℓ i)]
    (prog : ReachabilityProgram τ σ μ ιf ℓ κπ κQR) (Wmin Wmax : EReal)
    (a : ReachabilityAssignment τ σ μ ιf ℓ) : Prop :=
  IsReachabilityFeasible prog a ∧
    Wmin ≤ ((a.πT ⬝ᵥ a.v : ℝ) : EReal) ∧ ((a.πT ⬝ᵥ a.v : ℝ) : EReal) ≤ Wmax

/-- Definitional expansion of `IsReachabilityWindowFeasible`. -/
theorem isReachabilityWindowFeasible_def [Fintype τ] [Fintype σ] [Fintype ιf]
    [∀ i, Fintype (ℓ i)] (prog : ReachabilityProgram τ σ μ ιf ℓ κπ κQR) (Wmin Wmax : EReal)
    (a : ReachabilityAssignment τ σ μ ιf ℓ) :
    IsReachabilityWindowFeasible prog Wmin Wmax a ↔
      IsReachabilityFeasible prog a ∧
        Wmin ≤ ((a.πT ⬝ᵥ a.v : ℝ) : EReal) ∧ ((a.πT ⬝ᵥ a.v : ℝ) : EReal) ≤ Wmax := Iff.rfl

/-- Characterization of `IsReachabilityWindowFeasible`. -/
@[simp, grind =] theorem isReachabilityWindowFeasible_iff [Fintype τ] [Fintype σ] [Fintype ιf]
    [∀ i, Fintype (ℓ i)] {prog : ReachabilityProgram τ σ μ ιf ℓ κπ κQR} {Wmin Wmax : EReal}
    {a : ReachabilityAssignment τ σ μ ιf ℓ} :
    IsReachabilityWindowFeasible prog Wmin Wmax a ↔
      IsReachabilityFeasible prog a ∧
        Wmin ≤ ((a.πT ⬝ᵥ a.v : ℝ) : EReal) ∧ ((a.πT ⬝ᵥ a.v : ℝ) : EReal) ≤ Wmax := Iff.rfl

/-- Problem data for the mixed-integer bilinear optimization problem for expected hitting time
from transient states `τ` with embedded ML models `f`. -/
structure HittingTimeProgram (τ μ ιf : Type*) (ℓ : ιf → Type*) (κπ κQ : Type*) where
  /-- Family of ML models `fᵢ : (μ → ℝ) → (ℓ i → ℝ)`. -/ f : ∀ i : ιf, (μ → ℝ) → (ℓ i → ℝ)
  /-- Affine weight matrix mapping `θ` to initial transient distribution `πT`. -/
  Aπ : Matrix τ (Σ i, ℓ i) ℝ
  /-- Affine offset vector for `πT`. -/ bπ : τ → ℝ
  /-- Affine weight matrix mapping `θ` to `vec(Q)`. -/ AQ : Matrix (τ × τ) (Σ i, ℓ i) ℝ
  /-- Affine offset vector for `vec(Q)`. -/ bQ : τ × τ → ℝ
  /-- Linear inequality matrix on `πT`. -/ Cπ : Matrix κπ τ ℝ
  /-- Linear inequality right-hand side on `πT`. -/ dπ : κπ → ℝ
  /-- Linear inequality matrix on `vec(Q)`. -/ CQ : Matrix κQ (τ × τ) ℝ
  /-- Linear inequality right-hand side on `vec(Q)`. -/ dQ : κQ → ℝ
  /-- Feature domain `𝒳 ⊆ (μ → ℝ)`. -/ X : Set (μ → ℝ)

/-- Decision variables `(πT, Q, v, x, θ)` of the expected hitting time bilinear program. -/
structure HittingTimeAssignment (τ μ ιf : Type*) (ℓ : ιf → Type*) where
  /-- Initial distribution `πT` over transient states `τ`. -/ πT : τ → ℝ
  /-- Sub-transition matrix `Q` among transient states `τ`. -/ Q : Matrix τ τ ℝ
  /-- Expected hitting time value vector `v`. -/ v : τ → ℝ
  /-- Input feature vector `x`. -/ x : μ → ℝ
  /-- Concatenated ML output vector `θ`. -/ θ : (Σ i, ℓ i) → ℝ

/-- Feasibility predicate for the expected hitting time bilinear optimization problem. -/
def IsHittingTimeFeasible [Fintype τ] [Fintype ιf] [∀ i, Fintype (ℓ i)]
    (prog : HittingTimeProgram τ μ ιf ℓ κπ κQ)
    (a : HittingTimeAssignment τ μ ιf ℓ) : Prop :=
  a.v = a.Q *ᵥ a.v + (1 : τ → ℝ) ∧ (∀ i : ιf, (fun j ↦ a.θ ⟨i, j⟩) = prog.f i a.x) ∧
    a.πT = prog.Aπ *ᵥ a.θ + prog.bπ ∧ vecMatrix a.Q = prog.AQ *ᵥ a.θ + prog.bQ ∧
    prog.Cπ *ᵥ a.πT ≤ prog.dπ ∧ prog.CQ *ᵥ vecMatrix a.Q ≤ prog.dQ ∧
    IsUniformStrictlyRowSubstochastic a.Q ∧ IsSubstochasticVec a.πT ∧ a.x ∈ prog.X

/-- Definitional expansion of `IsHittingTimeFeasible`. -/
theorem isHittingTimeFeasible_def [Fintype τ] [Fintype ιf] [∀ i, Fintype (ℓ i)]
    (prog : HittingTimeProgram τ μ ιf ℓ κπ κQ)
    (a : HittingTimeAssignment τ μ ιf ℓ) :
    IsHittingTimeFeasible prog a ↔
      a.v = a.Q *ᵥ a.v + (1 : τ → ℝ) ∧ (∀ i : ιf, (fun j ↦ a.θ ⟨i, j⟩) = prog.f i a.x) ∧
        a.πT = prog.Aπ *ᵥ a.θ + prog.bπ ∧ vecMatrix a.Q = prog.AQ *ᵥ a.θ + prog.bQ ∧
        prog.Cπ *ᵥ a.πT ≤ prog.dπ ∧ prog.CQ *ᵥ vecMatrix a.Q ≤ prog.dQ ∧
        IsUniformStrictlyRowSubstochastic a.Q ∧ IsSubstochasticVec a.πT ∧ a.x ∈ prog.X := Iff.rfl

/-- Characterization of `IsHittingTimeFeasible`. -/
@[simp, grind =] theorem isHittingTimeFeasible_iff [Fintype τ] [Fintype ιf]
    [∀ i, Fintype (ℓ i)] {prog : HittingTimeProgram τ μ ιf ℓ κπ κQ}
    {a : HittingTimeAssignment τ μ ιf ℓ} :
    IsHittingTimeFeasible prog a ↔
      a.v = a.Q *ᵥ a.v + (1 : τ → ℝ) ∧ (∀ i : ιf, (fun j ↦ a.θ ⟨i, j⟩) = prog.f i a.x) ∧
        a.πT = prog.Aπ *ᵥ a.θ + prog.bπ ∧ vecMatrix a.Q = prog.AQ *ᵥ a.θ + prog.bQ ∧
        prog.Cπ *ᵥ a.πT ≤ prog.dπ ∧ prog.CQ *ᵥ vecMatrix a.Q ≤ prog.dQ ∧
        IsUniformStrictlyRowSubstochastic a.Q ∧ IsSubstochasticVec a.πT ∧ a.x ∈ prog.X := Iff.rfl

/-- Extended-real window feasibility predicate `Wmin ≤ πTᵀ v ≤ Wmax` for the expected hitting
time problem, supporting `Wmin, Wmax : EReal` (`±∞`). -/
def IsHittingTimeWindowFeasible [Fintype τ] [Fintype ιf] [∀ i, Fintype (ℓ i)]
    (prog : HittingTimeProgram τ μ ιf ℓ κπ κQ) (Wmin Wmax : EReal)
    (a : HittingTimeAssignment τ μ ιf ℓ) : Prop :=
  IsHittingTimeFeasible prog a ∧
    Wmin ≤ ((a.πT ⬝ᵥ a.v : ℝ) : EReal) ∧ ((a.πT ⬝ᵥ a.v : ℝ) : EReal) ≤ Wmax

/-- Definitional expansion of `IsHittingTimeWindowFeasible`. -/
theorem isHittingTimeWindowFeasible_def [Fintype τ] [Fintype ιf] [∀ i, Fintype (ℓ i)]
    (prog : HittingTimeProgram τ μ ιf ℓ κπ κQ) (Wmin Wmax : EReal)
    (a : HittingTimeAssignment τ μ ιf ℓ) :
    IsHittingTimeWindowFeasible prog Wmin Wmax a ↔
      IsHittingTimeFeasible prog a ∧
        Wmin ≤ ((a.πT ⬝ᵥ a.v : ℝ) : EReal) ∧ ((a.πT ⬝ᵥ a.v : ℝ) : EReal) ≤ Wmax := Iff.rfl

/-- Characterization of `IsHittingTimeWindowFeasible`. -/
@[simp, grind =] theorem isHittingTimeWindowFeasible_iff [Fintype τ] [Fintype ιf]
    [∀ i, Fintype (ℓ i)] {prog : HittingTimeProgram τ μ ιf ℓ κπ κQ} {Wmin Wmax : EReal}
    {a : HittingTimeAssignment τ μ ιf ℓ} :
    IsHittingTimeWindowFeasible prog Wmin Wmax a ↔
      IsHittingTimeFeasible prog a ∧
        Wmin ≤ ((a.πT ⬝ᵥ a.v : ℝ) : EReal) ∧ ((a.πT ⬝ᵥ a.v : ℝ) : EReal) ≤ Wmax := Iff.rfl

end BilinearFormulations

end Papers.arxiv_2501_15767
