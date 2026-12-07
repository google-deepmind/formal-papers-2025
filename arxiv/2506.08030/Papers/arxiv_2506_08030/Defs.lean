module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Liu, Rahul Mazumder, "MOSS:
   Multi-Objective Optimization for Stable Rule Sets", arXiv:2506.08030 (v2),
   https://arxiv.org/abs/2506.08030. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for MOSS (Multi-Objective Optimization for Stable Rule Sets)

Core mathematical definitions and basic API lemmas for the MOSS framework of
Brian Liu and Rahul Mazumder, *MOSS: Multi-Objective Optimization for Stable Rule Sets*
(`arXiv:2506.08030v2`).

## Main declarations

- **Stability metrics** (Section 2.1, and Appendix F):
  `diceSorensen`, `empiricalStability`, `empiricalStabilityLiteral`,
  `jaccardSimilarity`, `ochiaiSimilarity`, `pogSimilarity`.
- **In-sample stability & binary feasible sets** (Section 2.3, and
  Section 3.1):
  `inSampleStability`, `isBinaryVec`, `binaryIndicator`, `activeSupport`,
  `sparsityFeasibleSet`, `mossFeasibleSet`, `unitCube`, `nonnegOrthant`.
- **Regularized in-sample loss & Gram matrix** (Section 2.4,
  and Section 3.1.2):
  `colVec`, `activeSubmatrix`, `ridgeLossObj`, `supportConstraintSet`, `gramMatrix`,
  `inSampleLoss`, `mossBiObj`.
- **Gradient & cutting planes** (Section 3.2):
  `inSampleLossGrad`, `cuttingPlaneVal`, `cuttingPlaneApprox`.
- **Coordinate descent Lagrangian & Rashomon sets** (Section 3.5,
  Appendix B, and Section 5):
  `cdLagrangian`, `cdResidual`, `cdCoordSubproblem`, `cdUnconstrainedOpt`,
  `cdCoordUpdateVal`, `cdCoordStep`, `rashomonSet`, `ridgeRashomonSet`.

## Source correspondence

- `KDD2025/MOSS_arxiv.tex` (`arXiv:2506.08030v2`), Sections 2–3, Section 5, Appendices B and F.

## Formalization Notes

See `README.md#formalization-notes`. In particular, `empiricalStability` implements the
repaired pairwise average `(T * (T - 1))⁻¹ * ∑_{i ≠ j} DSC(R_i, R_j)`, while
`empiricalStabilityLiteral` records the literal printed factor `(T * (T - 1) / 2)` from Eq. (2).
-/

public section

namespace Papers.arxiv_2506_08030

open scoped InnerProductSpace Matrix

noncomputable section

/-! ### Stability Measures (Section 2.1 & Appendix F) -/

section StabilityMeasures

/-- Dice–Sørensen coefficient between two finite rule sets `R₁` and `R₂`:
`2 * |R₁ ∩ R₂| / (|R₁| + |R₂|)`. -/
def diceSorensen {α : Type*} [DecidableEq α] (R₁ R₂ : Finset α) : ℝ :=
  (2 * ((R₁ ∩ R₂).card : ℝ)) / ((R₁.card : ℝ) + (R₂.card : ℝ))

lemma diceSorensen_def {α : Type*} [DecidableEq α] (R₁ R₂ : Finset α) :
    diceSorensen R₁ R₂ = (2 * ((R₁ ∩ R₂).card : ℝ)) / ((R₁.card : ℝ) + (R₂.card : ℝ)) := by
  rfl

/-- Repaired empirical stability of a family `R` of `T` rule sets, defined as the average pairwise
Dice–Sørensen coefficient over all ordered pairs `i ≠ j`. -/
def empiricalStability {α : Type*} [DecidableEq α] {T : ℕ} (R : Fin T → Finset α) : ℝ :=
  (1 / ((T : ℝ) * ((T : ℝ) - 1))) *
    ∑ i : Fin T, ∑ j ∈ Finset.univ.erase i, diceSorensen (R i) (R j)

lemma empiricalStability_def {α : Type*} [DecidableEq α] {T : ℕ} (R : Fin T → Finset α) :
    empiricalStability R =
      (1 / ((T : ℝ) * ((T : ℝ) - 1))) *
        ∑ i : Fin T, ∑ j ∈ Finset.univ.erase i, diceSorensen (R i) (R j) := by
  rfl

/-- Unnormalized empirical stability variant multiplying the sum of pairwise Dice–Sørensen
coefficients over ordered pairs `i ≠ j` by `T * (T - 1) / 2`. -/
def empiricalStabilityLiteral {α : Type*} [DecidableEq α] {T : ℕ} (R : Fin T → Finset α) : ℝ :=
  (((T : ℝ) * ((T : ℝ) - 1)) / 2) *
    ∑ i : Fin T, ∑ j ∈ Finset.univ.erase i, diceSorensen (R i) (R j)

lemma empiricalStabilityLiteral_def {α : Type*} [DecidableEq α] {T : ℕ} (R : Fin T → Finset α) :
    empiricalStabilityLiteral R =
      (((T : ℝ) * ((T : ℝ) - 1)) / 2) *
        ∑ i : Fin T, ∑ j ∈ Finset.univ.erase i, diceSorensen (R i) (R j) := by
  rfl

/-- Jaccard similarity between two finite rule sets `R₁` and `R₂`: `|R₁ ∩ R₂| / |R₁ ∪ R₂|`. -/
def jaccardSimilarity {α : Type*} [DecidableEq α] (R₁ R₂ : Finset α) : ℝ :=
  ((R₁ ∩ R₂).card : ℝ) / ((R₁ ∪ R₂).card : ℝ)

lemma jaccardSimilarity_def {α : Type*} [DecidableEq α] (R₁ R₂ : Finset α) :
    jaccardSimilarity R₁ R₂ = ((R₁ ∩ R₂).card : ℝ) / ((R₁ ∪ R₂).card : ℝ) := by
  rfl

/-- Ochiai similarity between two finite rule sets `R₁` and `R₂`:
`|R₁ ∩ R₂| / √(|R₁| * |R₂|)`. -/
def ochiaiSimilarity {α : Type*} [DecidableEq α] (R₁ R₂ : Finset α) : ℝ :=
  ((R₁ ∩ R₂).card : ℝ) / Real.sqrt ((R₁.card : ℝ) * (R₂.card : ℝ))

lemma ochiaiSimilarity_def {α : Type*} [DecidableEq α] (R₁ R₂ : Finset α) :
    ochiaiSimilarity R₁ R₂ =
      ((R₁ ∩ R₂).card : ℝ) / Real.sqrt ((R₁.card : ℝ) * (R₂.card : ℝ)) := by
  rfl

/-- Percentage of overlapping genes / rules (POG) similarity: `|R₁ ∩ R₂| / |R₁|`. -/
def pogSimilarity {α : Type*} [DecidableEq α] (R₁ R₂ : Finset α) : ℝ :=
  ((R₁ ∩ R₂).card : ℝ) / (R₁.card : ℝ)

lemma pogSimilarity_def {α : Type*} [DecidableEq α] (R₁ R₂ : Finset α) :
    pogSimilarity R₁ R₂ = ((R₁ ∩ R₂).card : ℝ) / (R₁.card : ℝ) := by
  rfl

end StabilityMeasures

/-! ### In-Sample Stability, Binary Vectors, and Feasible Sets (Sections 2.3 & 3.1) -/

section FeasibleSets

/-- In-sample stability objective `H₁(z) = ∑ i, π i * z i` of a selection vector `z`. -/
def inSampleStability {m : ℕ} (π : Fin m → ℝ) (z : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∑ i : Fin m, π i * z i

lemma inSampleStability_def {m : ℕ} (π : Fin m → ℝ) (z : EuclideanSpace ℝ (Fin m)) :
    inSampleStability π z = ∑ i : Fin m, π i * z i := by
  rfl

@[simp]
lemma inSampleStability_zero {m : ℕ} (π : Fin m → ℝ) :
    inSampleStability π 0 = 0 := by
  simp [inSampleStability]

lemma inSampleStability_add {m : ℕ} (π : Fin m → ℝ) (z₁ z₂ : EuclideanSpace ℝ (Fin m)) :
    inSampleStability π (z₁ + z₂) = inSampleStability π z₁ + inSampleStability π z₂ := by
  simp [inSampleStability, mul_add, Finset.sum_add_distrib]

lemma inSampleStability_smul {m : ℕ} (π : Fin m → ℝ) (c : ℝ) (z : EuclideanSpace ℝ (Fin m)) :
    inSampleStability π (c • z) = c * inSampleStability π z := by
  simp only [inSampleStability, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Predicate asserting that every coordinate of `z : EuclideanSpace ℝ (Fin m)` lies in `{0, 1}`. -/
def isBinaryVec {m : ℕ} (z : EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ i : Fin m, z i = 0 ∨ z i = 1

lemma isBinaryVec_def {m : ℕ} (z : EuclideanSpace ℝ (Fin m)) :
    isBinaryVec z = (∀ i : Fin m, z i = 0 ∨ z i = 1) := by
  rfl

@[simp]
lemma isBinaryVec_iff {m : ℕ} {z : EuclideanSpace ℝ (Fin m)} :
    isBinaryVec z ↔ ∀ i : Fin m, z i = 0 ∨ z i = 1 := by
  rfl

/-- Indicator vector in `EuclideanSpace ℝ (Fin m)` of a finite index set `S : Finset (Fin m)`. -/
def binaryIndicator {m : ℕ} (S : Finset (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i ↦ if i ∈ S then (1 : ℝ) else 0

lemma binaryIndicator_def {m : ℕ} (S : Finset (Fin m)) :
    binaryIndicator S = WithLp.toLp 2 fun i ↦ if i ∈ S then (1 : ℝ) else 0 := by
  rfl

@[simp]
lemma binaryIndicator_apply {m : ℕ} (S : Finset (Fin m)) (i : Fin m) :
    binaryIndicator S i = if i ∈ S then (1 : ℝ) else 0 := by
  rfl

lemma binaryIndicator_isBinaryVec {m : ℕ} (S : Finset (Fin m)) :
    isBinaryVec (binaryIndicator S) := by
  intro i
  by_cases hi : i ∈ S <;> simp [hi]

lemma sum_binaryIndicator {m : ℕ} (S : Finset (Fin m)) :
    ∑ i : Fin m, binaryIndicator S i = (S.card : ℝ) := by
  simp [binaryIndicator_apply]

@[simp]
lemma inSampleStability_binaryIndicator {m : ℕ} (π : Fin m → ℝ) (S : Finset (Fin m)) :
    inSampleStability π (binaryIndicator S) = ∑ i ∈ S, π i := by
  simp [inSampleStability, binaryIndicator_apply]

/-- Active support `{i : Fin m | z i ≠ 0}` of a selection vector `z`. -/
def activeSupport {m : ℕ} (z : EuclideanSpace ℝ (Fin m)) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun i ↦ z i ≠ 0

lemma activeSupport_def {m : ℕ} (z : EuclideanSpace ℝ (Fin m)) :
    activeSupport z = by classical exact Finset.univ.filter fun i ↦ z i ≠ 0 := by
  rfl

@[simp]
lemma mem_activeSupport_iff {m : ℕ} {z : EuclideanSpace ℝ (Fin m)} {i : Fin m} :
    i ∈ activeSupport z ↔ z i ≠ 0 := by
  classical
  simp [activeSupport]

lemma binaryIndicator_activeSupport {m : ℕ} {z : EuclideanSpace ℝ (Fin m)}
    (hz : isBinaryVec z) : binaryIndicator (activeSupport z) = z := by
  ext i
  rcases hz i with h0 | h1
  · simp [h0]
  · simp [h1]

@[simp]
lemma activeSupport_binaryIndicator {m : ℕ} (S : Finset (Fin m)) :
    activeSupport (binaryIndicator S) = S := by
  ext i
  by_cases hi : i ∈ S <;> simp [hi]

lemma binaryIndicator_injective {m : ℕ} :
    Function.Injective (binaryIndicator (m := m)) := by
  intro S₁ S₂ h
  have := congrArg activeSupport h
  simpa using this

lemma sum_eq_card_activeSupport {m : ℕ} {z : EuclideanSpace ℝ (Fin m)}
    (hz : isBinaryVec z) : ∑ i : Fin m, z i = ((activeSupport z).card : ℝ) := by
  conv_lhs => rw [← binaryIndicator_activeSupport hz]
  exact sum_binaryIndicator (activeSupport z)

lemma inSampleStability_eq_sum_activeSupport {m : ℕ} (π : Fin m → ℝ)
    {z : EuclideanSpace ℝ (Fin m)} (hz : isBinaryVec z) :
    inSampleStability π z = ∑ i ∈ activeSupport z, π i := by
  conv_lhs => rw [← binaryIndicator_activeSupport hz]
  exact inSampleStability_binaryIndicator π (activeSupport z)

/-- Binary cardinality-constrained feasible set `{z ∈ {0, 1}^m | ∑ i, z i ≤ k}`. -/
def sparsityFeasibleSet (m k : ℕ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {z | isBinaryVec z ∧ ∑ i : Fin m, z i ≤ (k : ℝ)}

lemma sparsityFeasibleSet_def (m k : ℕ) :
    sparsityFeasibleSet m k = {z | isBinaryVec z ∧ ∑ i : Fin m, z i ≤ (k : ℝ)} := by
  rfl

@[simp]
lemma mem_sparsityFeasibleSet_iff {m k : ℕ} {z : EuclideanSpace ℝ (Fin m)} :
    z ∈ sparsityFeasibleSet m k ↔ isBinaryVec z ∧ ∑ i : Fin m, z i ≤ (k : ℝ) := by
  rfl

lemma binaryIndicator_mem_sparsityFeasibleSet_iff {m k : ℕ} {S : Finset (Fin m)} :
    binaryIndicator S ∈ sparsityFeasibleSet m k ↔ S.card ≤ k := by
  constructor
  · intro h
    have hle := h.2
    rw [sum_binaryIndicator] at hle
    exact_mod_cast hle
  · intro h
    refine ⟨binaryIndicator_isBinaryVec S, ?_⟩
    rw [sum_binaryIndicator]
    exact_mod_cast h

/-- The binary sparsity-constrained feasible set is finite. -/
theorem sparsityFeasibleSet_finite (m k : ℕ) : (sparsityFeasibleSet m k).Finite := by
  have hsub : sparsityFeasibleSet m k ⊆ Set.range (binaryIndicator (m := m)) := by
    intro z hz
    exact ⟨activeSupport z, binaryIndicator_activeSupport hz.1⟩
  exact (Set.finite_range _).subset hsub

/-- Feasible set of the single-objective MOSS `ε`-constraint program: binary vectors with
`∑ i, z i ≤ k` and `inSampleStability π z ≥ ε`. -/
def mossFeasibleSet {m : ℕ} (π : Fin m → ℝ) (ε : ℝ) (k : ℕ) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  {z | z ∈ sparsityFeasibleSet m k ∧ ε ≤ inSampleStability π z}

lemma mossFeasibleSet_def {m : ℕ} (π : Fin m → ℝ) (ε : ℝ) (k : ℕ) :
    mossFeasibleSet π ε k = {z | z ∈ sparsityFeasibleSet m k ∧ ε ≤ inSampleStability π z} := by
  rfl

@[simp]
lemma mem_mossFeasibleSet_iff {m : ℕ} {π : Fin m → ℝ} {ε : ℝ} {k : ℕ}
    {z : EuclideanSpace ℝ (Fin m)} :
    z ∈ mossFeasibleSet π ε k ↔ z ∈ sparsityFeasibleSet m k ∧ ε ≤ inSampleStability π z := by
  rfl

lemma mossFeasibleSet_subset_sparsityFeasibleSet {m : ℕ} (π : Fin m → ℝ) (ε : ℝ) (k : ℕ) :
    mossFeasibleSet π ε k ⊆ sparsityFeasibleSet m k :=
  fun _ hz ↦ hz.1

/-- The MOSS `ε`-constraint feasible set is finite. -/
theorem mossFeasibleSet_finite {m : ℕ} (π : Fin m → ℝ) (ε : ℝ) (k : ℕ) :
    (mossFeasibleSet π ε k).Finite :=
  (sparsityFeasibleSet_finite m k).subset (mossFeasibleSet_subset_sparsityFeasibleSet π ε k)

/-- Increasing the stability threshold `ε` shrinks the MOSS feasible set (nested structure). -/
theorem mossFeasibleSet_antitone_eps {m : ℕ} (π : Fin m → ℝ) {ε₁ ε₂ : ℝ} (hε : ε₂ ≤ ε₁) (k : ℕ) :
    mossFeasibleSet π ε₁ k ⊆ mossFeasibleSet π ε₂ k :=
  fun _ hz ↦ ⟨hz.1, hε.trans hz.2⟩

/-- Closed unit hypercube `[0, 1]^m` in `EuclideanSpace ℝ (Fin m)`. -/
def unitCube (m : ℕ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {z | ∀ i : Fin m, z i ∈ Set.Icc (0 : ℝ) 1}

lemma unitCube_def (m : ℕ) :
    unitCube m = {z | ∀ i : Fin m, z i ∈ Set.Icc (0 : ℝ) 1} := by
  rfl

@[simp]
lemma mem_unitCube_iff {m : ℕ} {z : EuclideanSpace ℝ (Fin m)} :
    z ∈ unitCube m ↔ ∀ i : Fin m, z i ∈ Set.Icc (0 : ℝ) 1 := by
  rfl

/-- Nonnegative orthant `{z | ∀ i, 0 ≤ z i}` in `EuclideanSpace ℝ (Fin m)`. -/
def nonnegOrthant (m : ℕ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {z | ∀ i : Fin m, 0 ≤ z i}

lemma nonnegOrthant_def (m : ℕ) :
    nonnegOrthant m = {z | ∀ i : Fin m, 0 ≤ z i} := by
  rfl

@[simp]
lemma mem_nonnegOrthant_iff {m : ℕ} {z : EuclideanSpace ℝ (Fin m)} :
    z ∈ nonnegOrthant m ↔ ∀ i : Fin m, 0 ≤ z i := by
  rfl

lemma unitCube_subset_nonnegOrthant (m : ℕ) : unitCube m ⊆ nonnegOrthant m :=
  fun _ hz i ↦ (hz i).1

lemma mem_unitCube_of_isBinaryVec {m : ℕ} {z : EuclideanSpace ℝ (Fin m)} (hz : isBinaryVec z) :
    z ∈ unitCube m := by
  intro i
  rcases hz i with h0 | h1
  · simp [h0]
  · simp [h1]

lemma mem_nonnegOrthant_of_isBinaryVec {m : ℕ} {z : EuclideanSpace ℝ (Fin m)}
    (hz : isBinaryVec z) : z ∈ nonnegOrthant m :=
  unitCube_subset_nonnegOrthant m (mem_unitCube_of_isBinaryVec hz)

/-- The unit hypercube `[0, 1]^m` is convex. -/
theorem convex_unitCube (m : ℕ) : Convex ℝ (unitCube m) := by
  intro x hx y hy a b ha hb hab i
  have hxi := hx i
  have hyi := hy i
  constructor
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith [hxi.1, hyi.1]
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith [hxi.2, hyi.2]

/-- The nonnegative orthant `{z | ∀ i, 0 ≤ z i}` is convex. -/
theorem convex_nonnegOrthant (m : ℕ) : Convex ℝ (nonnegOrthant m) := by
  intro x hx y hy a b ha hb _ i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))

end FeasibleSets

/-! ### Prediction Matrix, Primal Ridge Loss, and Closed-Form Loss `H₂` (Sections 2.4 & 3.1) -/

section AccuracyObjective

/-- The `i`-th column of a prediction matrix `M : Matrix (Fin n) (Fin m) ℝ` viewed in
`EuclideanSpace ℝ (Fin n)`. -/
def colVec {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) (i : Fin m) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun r ↦ M r i

lemma colVec_def {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) (i : Fin m) :
    colVec M i = WithLp.toLp 2 fun r ↦ M r i := by
  rfl

@[simp]
lemma colVec_apply {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) (i : Fin m) (r : Fin n) :
    colVec M i r = M r i := by
  rfl

/-- Submatrix `M_κ` obtained by restricting `M : Matrix (Fin n) (Fin m) ℝ` to the columns indexed
by `κ : Finset (Fin m)`. -/
def activeSubmatrix {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) (κ : Finset (Fin m)) :
    Matrix (Fin n) κ ℝ :=
  M.submatrix id Subtype.val

lemma activeSubmatrix_def {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) (κ : Finset (Fin m)) :
    activeSubmatrix M κ = M.submatrix id Subtype.val := by
  rfl

@[simp]
lemma activeSubmatrix_apply {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) (κ : Finset (Fin m))
    (r : Fin n) (j : κ) : activeSubmatrix M κ r j = M r j.1 := by
  rfl

private lemma toEuclideanLin_apply_coord {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (w : EuclideanSpace ℝ (Fin m)) (r : Fin n) :
    M.toEuclideanLin w r = ∑ i : Fin m, M r i * w i := by
  simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]

lemma toEuclideanLin_eq_sum_smul_colVec {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (w : EuclideanSpace ℝ (Fin m)) :
    M.toEuclideanLin w = ∑ i : Fin m, w i • colVec M i := by
  ext r
  rw [toEuclideanLin_apply_coord]
  simp [mul_comm]

/-- Ridge-regularized squared loss `(1/2) ‖y - M w‖₂² + (1/(2γ)) ‖w‖₂²`. -/
def ridgeLossObj {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (γ : ℝ) (w : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (1 / 2 : ℝ) * ‖y - M.toEuclideanLin w‖ ^ 2 + (1 / (2 * γ)) * ‖w‖ ^ 2

lemma ridgeLossObj_def {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (γ : ℝ) (w : EuclideanSpace ℝ (Fin m)) :
    ridgeLossObj M y γ w =
      (1 / 2 : ℝ) * ‖y - M.toEuclideanLin w‖ ^ 2 + (1 / (2 * γ)) * ‖w‖ ^ 2 := by
  rfl

/-- Linear support constraint `{w | ∀ i, w i * (1 - z i) = 0}` restricting weights to active
coordinates of `z`. -/
def supportConstraintSet {m : ℕ} (z : EuclideanSpace ℝ (Fin m)) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  {w | ∀ i : Fin m, w i * (1 - z i) = 0}

lemma supportConstraintSet_def {m : ℕ} (z : EuclideanSpace ℝ (Fin m)) :
    supportConstraintSet z = {w | ∀ i : Fin m, w i * (1 - z i) = 0} := by
  rfl

@[simp]
lemma mem_supportConstraintSet_iff {m : ℕ} {z w : EuclideanSpace ℝ (Fin m)} :
    w ∈ supportConstraintSet z ↔ ∀ i : Fin m, w i * (1 - z i) = 0 := by
  rfl

/-- Regularized Gram matrix `A(z) = I_n + γ ∑_{i=1}^m z_i M_i M_iᵀ` associated with prediction
matrix `M`, ridge parameter `γ`, and selection weights `z`. -/
def gramMatrix {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) (γ : ℝ)
    (z : EuclideanSpace ℝ (Fin m)) : Matrix (Fin n) (Fin n) ℝ :=
  (1 : Matrix (Fin n) (Fin n) ℝ) +
    γ • ∑ i : Fin m, z i • Matrix.vecMulVec (fun r ↦ M r i) (fun r ↦ M r i)

lemma gramMatrix_def {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) (γ : ℝ)
    (z : EuclideanSpace ℝ (Fin m)) :
    gramMatrix M γ z =
      (1 : Matrix (Fin n) (Fin n) ℝ) +
        γ • ∑ i : Fin m, z i • Matrix.vecMulVec (fun r ↦ M r i) (fun r ↦ M r i) := by
  rfl

lemma gramMatrix_apply {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) (γ : ℝ)
    (z : EuclideanSpace ℝ (Fin m)) (r s : Fin n) :
    gramMatrix M γ z r s =
      (1 : Matrix (Fin n) (Fin n) ℝ) r s + γ * ∑ i : Fin m, z i * (M r i * M s i) := by
  simp [gramMatrix, Matrix.sum_apply, Matrix.vecMulVec_apply]

@[simp]
lemma gramMatrix_zero {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) (γ : ℝ) :
    gramMatrix M γ 0 = (1 : Matrix (Fin n) (Fin n) ℝ) := by
  simp [gramMatrix]

/-- The Gram matrix `A(z) = I_n + γ ∑_i z_i M_i M_iᵀ` is symmetric (`IsHermitian`). -/
theorem gramMatrix_isHermitian {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) (γ : ℝ)
    (z : EuclideanSpace ℝ (Fin m)) : (gramMatrix M γ z).IsHermitian := by
  ext r s
  simp only [Matrix.conjTranspose_apply, star_trivial, gramMatrix_apply, Matrix.one_apply]
  congr 1
  · by_cases h : r = s
    · subst h; simp
    · simp [h, Ne.symm h]
  · congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring

/-- Closed-form regularized in-sample loss
`H₂(z) = (1/2) yᵀ (I_n + γ ∑_i z_i M_i M_iᵀ)⁻¹ y`. -/
def inSampleLoss {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (γ : ℝ) (z : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (1 / 2 : ℝ) * ⟪y, (gramMatrix M γ z)⁻¹.toEuclideanLin y⟫_ℝ

lemma inSampleLoss_def {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (γ : ℝ) (z : EuclideanSpace ℝ (Fin m)) :
    inSampleLoss M y γ z = (1 / 2 : ℝ) * ⟪y, (gramMatrix M γ z)⁻¹.toEuclideanLin y⟫_ℝ := by
  rfl

@[simp]
lemma inSampleLoss_zero {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (γ : ℝ) :
    inSampleLoss M y γ 0 = (1 / 2 : ℝ) * ‖y‖ ^ 2 := by
  simp [inSampleLoss, gramMatrix_zero]

/-- Bi-objective vector `z ↦ (-H₁(z), H₂(z))` minimized in the MOSS bi-objective integer
program. -/
def mossBiObj {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (γ : ℝ) (π : Fin m → ℝ)
    (z : EuclideanSpace ℝ (Fin m)) : Fin 2 → ℝ :=
  ![-inSampleStability π z, inSampleLoss M y γ z]

lemma mossBiObj_def {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (γ : ℝ) (π : Fin m → ℝ)
    (z : EuclideanSpace ℝ (Fin m)) :
    mossBiObj M y γ π z = ![-inSampleStability π z, inSampleLoss M y γ z] := by
  rfl

@[simp]
lemma mossBiObj_zero {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (γ : ℝ) (π : Fin m → ℝ)
    (z : EuclideanSpace ℝ (Fin m)) :
    mossBiObj M y γ π z 0 = -inSampleStability π z := by
  rfl

@[simp]
lemma mossBiObj_one {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (γ : ℝ) (π : Fin m → ℝ)
    (z : EuclideanSpace ℝ (Fin m)) :
    mossBiObj M y γ π z 1 = inSampleLoss M y γ z := by
  rfl

end AccuracyObjective

/-! ### Gradient and Cutting-Plane Approximations (Section 3.2) -/

section CuttingPlanes

/-- Closed-form gradient `∇ H₂(z)` with `i`-th coordinate
`-(γ / 2) * ⟨M_i, A(z)⁻¹ y⟩²`. -/
def inSampleLossGrad {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (γ : ℝ) (z : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i ↦ -(γ / 2) * (⟪colVec M i, (gramMatrix M γ z)⁻¹.toEuclideanLin y⟫_ℝ) ^ 2

lemma inSampleLossGrad_def {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (γ : ℝ) (z : EuclideanSpace ℝ (Fin m)) :
    inSampleLossGrad M y γ z =
      WithLp.toLp 2 fun i ↦
        -(γ / 2) * (⟪colVec M i, (gramMatrix M γ z)⁻¹.toEuclideanLin y⟫_ℝ) ^ 2 := by
  rfl

@[simp]
lemma inSampleLossGrad_apply {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (γ : ℝ) (z : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    inSampleLossGrad M y γ z i =
      -(γ / 2) * (⟪colVec M i, (gramMatrix M γ z)⁻¹.toEuclideanLin y⟫_ℝ) ^ 2 := by
  rfl

/-- First-order cutting-plane lower approximation of `H₂` linearized at `c` and evaluated at `z`:
`H₂(c) + ⟨∇ H₂(c), z - c⟩`. -/
def cuttingPlaneVal {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (γ : ℝ) (c z : EuclideanSpace ℝ (Fin m)) : ℝ :=
  inSampleLoss M y γ c + ⟪inSampleLossGrad M y γ c, z - c⟫_ℝ

lemma cuttingPlaneVal_def {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (γ : ℝ) (c z : EuclideanSpace ℝ (Fin m)) :
    cuttingPlaneVal M y γ c z =
      inSampleLoss M y γ c + ⟪inSampleLossGrad M y γ c, z - c⟫_ℝ := by
  rfl

@[simp]
lemma cuttingPlaneVal_self {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (γ : ℝ) (c : EuclideanSpace ℝ (Fin m)) :
    cuttingPlaneVal M y γ c c = inSampleLoss M y γ c := by
  simp [cuttingPlaneVal]

/-- Piecewise-linear cutting-plane outer approximation `max_{c ∈ S} (H₂(c) + ⟨∇ H₂(c), z - c⟩)`
for a nonempty finite cut set `S`. -/
def cuttingPlaneApprox {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (γ : ℝ)
    (S : Finset (EuclideanSpace ℝ (Fin m))) (hS : S.Nonempty)
    (z : EuclideanSpace ℝ (Fin m)) : ℝ :=
  S.sup' hS fun c ↦ cuttingPlaneVal M y γ c z

lemma cuttingPlaneApprox_def {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (γ : ℝ)
    (S : Finset (EuclideanSpace ℝ (Fin m))) (hS : S.Nonempty)
    (z : EuclideanSpace ℝ (Fin m)) :
    cuttingPlaneApprox M y γ S hS z = S.sup' hS fun c ↦ cuttingPlaneVal M y γ c z := by
  rfl

lemma le_cuttingPlaneApprox {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (γ : ℝ)
    {S : Finset (EuclideanSpace ℝ (Fin m))} (hS : S.Nonempty)
    {c : EuclideanSpace ℝ (Fin m)} (hc : c ∈ S) (z : EuclideanSpace ℝ (Fin m)) :
    cuttingPlaneVal M y γ c z ≤ cuttingPlaneApprox M y γ S hS z :=
  Finset.le_sup' (fun x ↦ cuttingPlaneVal M y γ x z) hc

lemma cuttingPlaneApprox_le_iff {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (γ : ℝ)
    {S : Finset (EuclideanSpace ℝ (Fin m))} (hS : S.Nonempty)
    {z : EuclideanSpace ℝ (Fin m)} {r : ℝ} :
    cuttingPlaneApprox M y γ S hS z ≤ r ↔ ∀ c ∈ S, cuttingPlaneVal M y γ c z ≤ r := by
  rw [cuttingPlaneApprox_def, Finset.sup'_le_iff]

lemma cuttingPlaneApprox_mono {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (γ : ℝ)
    {S₁ S₂ : Finset (EuclideanSpace ℝ (Fin m))} (hS₁ : S₁.Nonempty) (hS₂ : S₂.Nonempty)
    (hsub : S₁ ⊆ S₂) (z : EuclideanSpace ℝ (Fin m)) :
    cuttingPlaneApprox M y γ S₁ hS₁ z ≤ cuttingPlaneApprox M y γ S₂ hS₂ z :=
  (cuttingPlaneApprox_le_iff M y γ hS₁).mpr fun _ hc ↦
    le_cuttingPlaneApprox M y γ hS₂ (hsub hc) z

end CuttingPlanes

/-! ### Coordinate Descent Heuristic & Rashomon Formulations (Section 3.5, App. B, Section 5) -/

section CoordinateDescentAndRashomon

/-- Unconstrained `ℓ₀`-penalized ridge Lagrangian objective
`(1/2) (‖y - M w‖₂² + (1/γ) ‖w‖₂²) + ∑_i 1(w_i ≠ 0) (lam₁ - π_i lam₂)`. -/
def cdLagrangian {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (γ : ℝ) (π : Fin m → ℝ) (lam₁ lam₂ : ℝ)
    (w : EuclideanSpace ℝ (Fin m)) : ℝ := by
  classical
  exact (1 / 2 : ℝ) * (‖y - M.toEuclideanLin w‖ ^ 2 + (1 / γ) * ‖w‖ ^ 2) +
    ∑ i : Fin m, (if w i ≠ 0 then (1 : ℝ) else 0) * (lam₁ - π i * lam₂)

lemma cdLagrangian_def {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (γ : ℝ) (π : Fin m → ℝ) (lam₁ lam₂ : ℝ)
    (w : EuclideanSpace ℝ (Fin m)) :
    cdLagrangian M y γ π lam₁ lam₂ w = by
      classical
      exact (1 / 2 : ℝ) * (‖y - M.toEuclideanLin w‖ ^ 2 + (1 / γ) * ‖w‖ ^ 2) +
        ∑ i : Fin m, (if w i ≠ 0 then (1 : ℝ) else 0) * (lam₁ - π i * lam₂) := by
  rfl

/-- Partial residual `r_j = y - ∑_{i ≠ j} w_i M_i` for cyclic coordinate update `j`. -/
def cdResidual {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (w : EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    EuclideanSpace ℝ (Fin n) :=
  y - ∑ i ∈ Finset.univ.erase j, w i • colVec M i

lemma cdResidual_def {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (w : EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    cdResidual M y w j = y - ∑ i ∈ Finset.univ.erase j, w i • colVec M i := by
  rfl

/-- One-dimensional coordinate subproblem objective
`(1/2) ‖r_j - t M_j‖₂² + (1/(2γ)) t² + 1(t ≠ 0) (lam₁ - π_j lam₂)`. -/
def cdCoordSubproblem {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (γ : ℝ) (π : Fin m → ℝ) (lam₁ lam₂ : ℝ)
    (w : EuclideanSpace ℝ (Fin m)) (j : Fin m) (t : ℝ) : ℝ := by
  classical
  exact (1 / 2 : ℝ) * ‖cdResidual M y w j - t • colVec M j‖ ^ 2 +
    (1 / (2 * γ)) * t ^ 2 + (if t ≠ 0 then (1 : ℝ) else 0) * (lam₁ - π j * lam₂)

lemma cdCoordSubproblem_def {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (γ : ℝ) (π : Fin m → ℝ) (lam₁ lam₂ : ℝ)
    (w : EuclideanSpace ℝ (Fin m)) (j : Fin m) (t : ℝ) :
    cdCoordSubproblem M y γ π lam₁ lam₂ w j t = by
      classical
      exact (1 / 2 : ℝ) * ‖cdResidual M y w j - t • colVec M j‖ ^ 2 +
        (1 / (2 * γ)) * t ^ 2 + (if t ≠ 0 then (1 : ℝ) else 0) * (lam₁ - π j * lam₂) := by
  rfl

/-- Unconstrained smooth coordinate minimizer `w_j* = ⟨M_j, r_j⟩ / (‖M_j‖₂² + 1/γ)`. -/
def cdUnconstrainedOpt {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (γ : ℝ) (w : EuclideanSpace ℝ (Fin m)) (j : Fin m) : ℝ :=
  ⟪colVec M j, cdResidual M y w j⟫_ℝ / (‖colVec M j‖ ^ 2 + 1 / γ)

lemma cdUnconstrainedOpt_def {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (γ : ℝ) (w : EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    cdUnconstrainedOpt M y γ w j =
      ⟪colVec M j, cdResidual M y w j⟫_ℝ / (‖colVec M j‖ ^ 2 + 1 / γ) := by
  rfl

/-- Closed-form coordinate update value comparing `t = 0` against `t = w_j*`. -/
def cdCoordUpdateVal {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (γ : ℝ) (π : Fin m → ℝ) (lam₁ lam₂ : ℝ)
    (w : EuclideanSpace ℝ (Fin m)) (j : Fin m) : ℝ :=
  let wStar := cdUnconstrainedOpt M y γ w j
  let obj0 := (1 / 2 : ℝ) * ‖cdResidual M y w j‖ ^ 2
  let objNZ := (1 / 2 : ℝ) * ‖cdResidual M y w j - wStar • colVec M j‖ ^ 2 +
    (1 / (2 * γ)) * wStar ^ 2 + (lam₁ - π j * lam₂)
  if objNZ < obj0 then wStar else 0

lemma cdCoordUpdateVal_def {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (γ : ℝ) (π : Fin m → ℝ) (lam₁ lam₂ : ℝ)
    (w : EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    cdCoordUpdateVal M y γ π lam₁ lam₂ w j =
      let wStar := cdUnconstrainedOpt M y γ w j
      let obj0 := (1 / 2 : ℝ) * ‖cdResidual M y w j‖ ^ 2
      let objNZ := (1 / 2 : ℝ) * ‖cdResidual M y w j - wStar • colVec M j‖ ^ 2 +
        (1 / (2 * γ)) * wStar ^ 2 + (lam₁ - π j * lam₂)
      if objNZ < obj0 then wStar else 0 := by
  rfl

/-- Single coordinate update `w ↦ update w j (cdCoordUpdateVal ...)` in cyclic coordinate
descent. -/
def cdCoordStep {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (γ : ℝ) (π : Fin m → ℝ) (lam₁ lam₂ : ℝ)
    (w : EuclideanSpace ℝ (Fin m)) (j : Fin m) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (Function.update w.ofLp j (cdCoordUpdateVal M y γ π lam₁ lam₂ w j))

lemma cdCoordStep_def {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (γ : ℝ) (π : Fin m → ℝ) (lam₁ lam₂ : ℝ)
    (w : EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    cdCoordStep M y γ π lam₁ lam₂ w j =
      WithLp.toLp 2 (Function.update w.ofLp j (cdCoordUpdateVal M y γ π lam₁ lam₂ w j)) := by
  rfl

@[simp]
lemma cdCoordStep_apply_self {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (γ : ℝ) (π : Fin m → ℝ) (lam₁ lam₂ : ℝ)
    (w : EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    cdCoordStep M y γ π lam₁ lam₂ w j j = cdCoordUpdateVal M y γ π lam₁ lam₂ w j := by
  simp [cdCoordStep]

@[simp]
lemma cdCoordStep_apply_ne {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (γ : ℝ) (π : Fin m → ℝ) (lam₁ lam₂ : ℝ)
    (w : EuclideanSpace ℝ (Fin m)) {j i : Fin m} (hij : i ≠ j) :
    cdCoordStep M y γ π lam₁ lam₂ w j i = w i := by
  simp [cdCoordStep, hij]

/-- Rashomon set of sparse rule-set models `(w, z)` achieving unregularized squared loss at most
`LStar + ψ`. -/
def rashomonSet {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (k : ℕ) (LStar ψ : ℝ) :
    Set (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) :=
  {p | p.2 ∈ sparsityFeasibleSet m k ∧ p.1 ∈ supportConstraintSet p.2 ∧
    (1 / 2 : ℝ) * ‖y - M.toEuclideanLin p.1‖ ^ 2 ≤ LStar + ψ}

lemma rashomonSet_def {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (k : ℕ) (LStar ψ : ℝ) :
    rashomonSet M y k LStar ψ =
      {p | p.2 ∈ sparsityFeasibleSet m k ∧ p.1 ∈ supportConstraintSet p.2 ∧
        (1 / 2 : ℝ) * ‖y - M.toEuclideanLin p.1‖ ^ 2 ≤ LStar + ψ} := by
  rfl

@[simp]
lemma mem_rashomonSet_iff {n m : ℕ} {M : Matrix (Fin n) (Fin m) ℝ}
    {y : EuclideanSpace ℝ (Fin n)} {k : ℕ} {LStar ψ : ℝ}
    {p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)} :
    p ∈ rashomonSet M y k LStar ψ ↔
      p.2 ∈ sparsityFeasibleSet m k ∧ p.1 ∈ supportConstraintSet p.2 ∧
        (1 / 2 : ℝ) * ‖y - M.toEuclideanLin p.1‖ ^ 2 ≤ LStar + ψ := by
  rfl

/-- Ridge-regularized Rashomon set `{z ∈ sparsityFeasibleSet m k | H₂(z) ≤ τ}` obtained by moving
the in-sample loss objective `H₂` into the constraint set. -/
def ridgeRashomonSet {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (γ : ℝ) (k : ℕ) (τ : ℝ) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  {z | z ∈ sparsityFeasibleSet m k ∧ inSampleLoss M y γ z ≤ τ}

lemma ridgeRashomonSet_def {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (γ : ℝ) (k : ℕ) (τ : ℝ) :
    ridgeRashomonSet M y γ k τ =
      {z | z ∈ sparsityFeasibleSet m k ∧ inSampleLoss M y γ z ≤ τ} := by
  rfl

@[simp]
lemma mem_ridgeRashomonSet_iff {n m : ℕ} {M : Matrix (Fin n) (Fin m) ℝ}
    {y : EuclideanSpace ℝ (Fin n)} {γ : ℝ} {k : ℕ} {τ : ℝ}
    {z : EuclideanSpace ℝ (Fin m)} :
    z ∈ ridgeRashomonSet M y γ k τ ↔
      z ∈ sparsityFeasibleSet m k ∧ inSampleLoss M y γ z ≤ τ := by
  rfl

end CoordinateDescentAndRashomon

end

end Papers.arxiv_2506_08030
