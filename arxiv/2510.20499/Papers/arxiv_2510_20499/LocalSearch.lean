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

public import PaperLib.Optimization.BigM.IntervalIndicator
public import PaperLib.Optimization.LinearProgramming.NormalEquations
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2510_20499.Defs

/-!
# Local Search, Base Move Operators, and Distance-2 Neighborhoods

This module formalizes the local search framework, base move operators, hierarchical scoring,
distance-2 bipartite neighborhood structure, and warp-level load balancing for mixed-integer
linear programming:

1. **Single-variable coordinate updates and Lagrangian weighted violation**:
   `Optimization.coordUpdate`, the exact single-variable LHS delta identity, binary flip
   specialization preserving `Optimization.IsBinary`, constraint violation
   `Optimization.constraintViolation`, Lagrangian weighted violation
   `Optimization.weightedViolation`, feasibility characterization for strictly positive weights, and
   column-support delta localization.
2. **Local-MIP base move operators and hierarchical scoring**:
   Mixed Tight Moves (`Optimization.mtmDelta`, `Optimization.mtmTarget`,
   `Optimization.intMtmTarget`) with exact constraint satisfaction and integer optimality;
   Lift Moves (`Optimization.liftLower`, `Optimization.liftUpper`, `Optimization.liftMoveValue`,
   `Optimization.intLiftMoveValue`) with exact single-variable feasibility intervals, feasibility
   and integrality preservation, objective descent, and MILP lifting; Breakthrough Moves
   (`Optimization.IsBreakthroughMove`) with transitivity and primal-gap reduction; and
   hierarchical two-level move scoring (`Optimization.hierarchicalScoreLe`) with guaranteed
   finite-set maxima.
3. **Distance-2 bipartite variable-neighborhood graph and invariance**:
   constraint sharing (`Optimization.SharesConstraint`), the distance-2 simple graph
   `Optimization.distTwoGraph`, sparse SpMM (`(M.map abs)ᵀ * M.map abs`) and normal-equations
   (`Matrix.normalMatrix`) characterizations, quadratic $O(N^2)$ edge upper bounds with
   single-dense-row tightness, and exact invariance of constraint LHS values, MTM targets,
   weighted-violation deltas, and Lift Move bounds outside the distance-2 neighborhood.
4. **Prefix-sum warp chunking**:
   `Optimization.warpCount` and `Optimization.warpChunk`, proving clean disjoint partitioning of
   `Finset.range M.nnz` into `⌈M.nnz / 32⌉` contiguous warp chunks of size at most `32`.
5. **Concrete witnesses on `Optimization.benchmarkMILP`**:
   positive and negative distance-2 adjacency witnesses, instantiated invariance under `x₀` updates,
   a concrete integer MTM repair witness, and concrete strictly improving MILP-feasible Lift and
   Breakthrough moves.

## Main declarations

- `Optimization.coordUpdate`, `Optimization.mulVec_coordUpdate_apply`,
  `Optimization.binaryFlip_spec`, `Optimization.constraintViolation`,
  `Optimization.weightedViolation`, `Optimization.weightedViolation_eq_zero_iff`,
  `Optimization.weightedViolation_coordUpdate_sub`,
  `Optimization.weightedViolation_coordUpdate_sub_colSupport`.
- `Optimization.mtmDelta`, `Optimization.mtmTarget`, `Optimization.intMtmTarget`,
  `Optimization.mulVec_coordUpdate_mtmTarget`, `Optimization.mulVec_coordUpdate_intMtmTarget_le`.
- `Optimization.liftLower`, `Optimization.liftUpper`, `Optimization.liftMoveValue`,
  `Optimization.intLiftMoveValue`, `Optimization.coordUpdate_feasible_iff_mem_Icc_lift`,
  `Optimization.coordUpdate_liftMoveValue_feasible`,
  `Optimization.dotProduct_coordUpdate_liftMoveValue_le`,
  `Optimization.coordUpdate_intLiftMoveValue_feasible`,
  `Optimization.dotProduct_coordUpdate_intLiftMoveValue_le`.
- `Optimization.IsBreakthroughMove`, `Optimization.hierarchicalScoreLe`,
  `Optimization.exists_max_hierarchicalScore`.
- `Optimization.SharesConstraint`, `Optimization.distTwoGraph`,
  `Optimization.sharesConstraint_iff_pos_transpose_mul_abs`,
  `Optimization.sharesConstraint_iff_mem_supportPattern_normalMatrix`,
  `Optimization.card_edgeFinset_distTwoGraph_le_choose_two`,
  `Optimization.card_edgeFinset_distTwoGraph_le_sq`,
  `Optimization.distTwoGraph_eq_top_of_dense_row`,
  `Optimization.card_edgeFinset_distTwoGraph_eq_of_dense_row`,
  `Optimization.mulVec_coordUpdate_eq_of_not_sharesConstraint`,
  `Optimization.intMtmTarget_coordUpdate_eq_of_not_sharesConstraint`,
  `Optimization.weightedViolation_coordUpdate_sub_eq_of_not_sharesConstraint`.
- `Optimization.warpCount`, `Optimization.warpChunk`, `Optimization.warpCount_bounds`,
  `Optimization.biUnion_warpChunk_eq_range`.
- `Optimization.benchmarkMILP_distTwoGraph_adj_inl0_inl1`,
  `Optimization.benchmarkMILP_not_distTwoGraph_adj_inl0_inr1`,
  `Optimization.benchmarkMILP_invariance_inl0_inr1`,
  `Optimization.benchmarkMILP_liftMove_witness`.

## Source correspondence

Formalizes Section 2.4 ("Local Search", lines 185–213) of
`main.tex` (`arXiv:2510.20499v2`):

- Lines 188, 197 (Lagrangian relaxation and weighted constraint violation):
  `Optimization.constraintViolation`, `Optimization.weightedViolation`,
  `Optimization.weightedViolation_nonneg`, `Optimization.weightedViolation_eq_zero_iff`.
- Lines 190–192, 201 (MTM, Lift Move, Breakthrough Move, hierarchical scoring):
  `Optimization.mtmDelta`, `Optimization.mtmTarget`, `Optimization.intMtmTarget`,
  `Optimization.liftLower`, `Optimization.liftUpper`, `Optimization.liftMoveValue`,
  `Optimization.intLiftMoveValue`, `Optimization.IsBreakthroughMove`,
  `Optimization.hierarchicalScoreLe`, `Optimization.exists_max_hierarchicalScore`.
- Lines 202–203 (distance-2 neighborhood via sparse SpMM, $O(N^2)$ edge bound, invariance):
  `Optimization.SharesConstraint`, `Optimization.distTwoGraph`,
  `Optimization.sharesConstraint_iff_pos_transpose_mul_abs`,
  `Optimization.sharesConstraint_iff_mem_supportPattern_normalMatrix`,
  `Optimization.card_edgeFinset_distTwoGraph_le_choose_two`,
  `Optimization.distTwoGraph_eq_top_of_dense_row`,
  `Optimization.mulVec_coordUpdate_eq_of_not_sharesConstraint`,
  `Optimization.weightedViolation_coordUpdate_sub_eq_of_not_sharesConstraint`.
- Line 204 (binary flip specialization): `Optimization.mulVec_coordUpdate_binaryFlip`,
  `Optimization.binaryFlip_spec`.
- Line 206 (prefix-sum warp chunking into groups of 32 nonzeros):
  `Optimization.warpCount`, `Optimization.warpChunk`, `Optimization.warpCount_bounds`,
  `Optimization.biUnion_warpChunk_eq_range`.
- Line 208 (single-variable LHS update formula): `Optimization.mulVec_coordUpdate_apply`.
- Line 210 (reduction selection of maximum-scoring move):
  `Optimization.exists_max_hierarchicalScore`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Optimization

open scoped Matrix

/-! ### 1. Coordinate updates, single-variable LHS deltas, and weighted violations -/

section CoordUpdate

variable {ι : Type*}

/-- Single-coordinate update `z[i ↦ v]` without requiring `[DecidableEq ι]` in callers. -/
noncomputable def coordUpdate (z : ι → ℝ) (i : ι) (v : ℝ) : ι → ℝ :=
  @Function.update ι (fun _ ↦ ℝ) (Classical.decEq ι) z i v

lemma coordUpdate_def (z : ι → ℝ) (i : ι) (v : ℝ) :
    coordUpdate z i v = @Function.update ι (fun _ ↦ ℝ) (Classical.decEq ι) z i v := rfl

@[simp, grind =]
lemma coordUpdate_same (z : ι → ℝ) (i : ι) (v : ℝ) : coordUpdate z i v i = v :=
  @Function.update_self ι (fun _ ↦ ℝ) (Classical.decEq ι) i v z

@[simp, grind =]
lemma coordUpdate_of_ne (z : ι → ℝ) {i j : ι} (h : j ≠ i) (v : ℝ) :
    coordUpdate z i v j = z j :=
  @Function.update_of_ne ι (fun _ ↦ ℝ) (Classical.decEq ι) j i h v z

@[simp, grind =]
lemma coordUpdate_self (z : ι → ℝ) (i : ι) : coordUpdate z i (z i) = z := by
  ext j; by_cases hj : j = i <;> simp [hj]

@[simp, grind =]
lemma coordUpdate_idem (z : ι → ℝ) (i : ι) (v₁ v₂ : ℝ) :
    coordUpdate (coordUpdate z i v₁) i v₂ = coordUpdate z i v₂ := by
  ext j; by_cases hj : j = i <;> simp [hj]

/-- Updates at distinct coordinates `i ≠ j` commute. -/
lemma coordUpdate_comm (z : ι → ℝ) {i j : ι} (hij : i ≠ j) (v₁ v₂ : ℝ) :
    coordUpdate (coordUpdate z i v₁) j v₂ = coordUpdate (coordUpdate z j v₂) i v₁ := by
  ext k
  by_cases hki : k = i
  · subst hki; simp [hij]
  · by_cases hkj : k = j <;> simp [hki, hkj, hij.symm]

/-- Applying the binary flip `v ↦ 1 - v` twice at coordinate `i` restores `z`. -/
lemma coordUpdate_binaryFlip_involutive (z : ι → ℝ) (i : ι) :
    coordUpdate (coordUpdate z i (1 - z i)) i (1 - (1 - z i)) = z := by
  rw [coordUpdate_idem, sub_sub_cancel, coordUpdate_self]

/-- When `z ∈ Set.Icc l u`, `coordUpdate z i v ∈ Set.Icc l u` iff `l i ≤ v ∧ v ≤ u i`. -/
lemma coordUpdate_mem_Icc_iff {l u z : ι → ℝ} (hz : z ∈ Set.Icc l u) (i : ι) (v : ℝ) :
    coordUpdate z i v ∈ Set.Icc l u ↔ l i ≤ v ∧ v ≤ u i := by
  simp only [Set.mem_Icc, Pi.le_def]
  refine ⟨fun ⟨hl, hu⟩ ↦ ⟨by simpa using hl i, by simpa using hu i⟩, fun ⟨hlv, hvu⟩ ↦ ⟨?_, ?_⟩⟩
  · intro j
    by_cases hj : j = i
    · subst hj; simpa using hlv
    · simpa [hj] using hz.1 j
  · intro j
    by_cases hj : j = i
    · subst hj; simpa using hvu
    · simpa [hj] using hz.2 j

/-- Updating a coordinate of `z ∈ mixedIntPoints I` by an integer `n : ℤ` stays in
`mixedIntPoints I`. -/
lemma coordUpdate_intCast_mem_mixedIntPoints {I : Set ι} {z : ι → ℝ}
    (hz : z ∈ mixedIntPoints I) (i : ι) (n : ℤ) :
    coordUpdate z i (n : ℝ) ∈ mixedIntPoints I := by
  rw [mem_mixedIntPoints_iff] at hz ⊢
  intro j hjI
  by_cases hji : j = i
  · subst hji; exact ⟨n, by simp⟩
  · simpa [hji] using hz j hjI

/-- Updating a non-integral coordinate `i ∉ I` of `z ∈ mixedIntPoints I` preserves
`mixedIntPoints I`. -/
lemma coordUpdate_mem_mixedIntPoints_of_notMem {I : Set ι} {z : ι → ℝ}
    (hz : z ∈ mixedIntPoints I) {i : ι} (hi : i ∉ I) (v : ℝ) :
    coordUpdate z i v ∈ mixedIntPoints I := by
  rw [mem_mixedIntPoints_iff] at hz ⊢
  intro j hjI
  have hji : j ≠ i := fun h ↦ hi (h ▸ hjI)
  simpa [hji] using hz j hjI

end CoordUpdate

section SumCoordUpdate

variable {ι₁ ι₂ : Type*}

@[simp, grind =]
lemma sum_elim_coordUpdate_inl (x : ι₁ → ℝ) (y : ι₂ → ℝ) (i : ι₁) (v : ℝ) :
    Sum.elim (coordUpdate x i v) y = coordUpdate (Sum.elim x y) (Sum.inl i) v := by
  ext s
  cases s with
  | inl i' =>
    by_cases hi : i' = i
    · subst hi; simp
    · simp [hi]
  | inr j => simp

@[simp, grind =]
lemma sum_elim_coordUpdate_inr (x : ι₁ → ℝ) (y : ι₂ → ℝ) (j : ι₂) (v : ℝ) :
    Sum.elim x (coordUpdate y j v) = coordUpdate (Sum.elim x y) (Sum.inr j) v := by
  ext s
  cases s with
  | inl i => simp
  | inr j' =>
    by_cases hj : j' = j
    · subst hj; simp
    · simp [hj]

end SumCoordUpdate

section SingleVarDelta

variable {κ ι : Type*} [Fintype ι]

/-- Exact single-variable dot-product update identity:
`c ⬝ᵥ coordUpdate z i v = c ⬝ᵥ z + c i * (v - z i)`. -/
theorem dotProduct_coordUpdate (c z : ι → ℝ) (i : ι) (v : ℝ) :
    c ⬝ᵥ coordUpdate z i v = c ⬝ᵥ z + c i * (v - z i) := by
  classical
  simp only [dotProduct]
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ c j * coordUpdate z i v j) (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ (fun j ↦ c j * z j) (Finset.mem_univ i)]
  have hsum :
      (∑ j ∈ Finset.univ.erase i, c j * coordUpdate z i v j) =
        ∑ j ∈ Finset.univ.erase i, c j * z j :=
    Finset.sum_congr rfl fun j hj ↦ by rw [coordUpdate_of_ne z (Finset.ne_of_mem_erase hj)]
  rw [coordUpdate_same, hsum]; ring

/-- **Single-variable LHS delta identity.** Updating coordinate `i` of `z` to `v` changes row
`k` of `M *ᵥ z` by `M k i * (v - z i)`. -/
theorem mulVec_coordUpdate_apply (M : Matrix κ ι ℝ) (z : ι → ℝ) (i : ι) (v : ℝ) (k : κ) :
    (M *ᵥ coordUpdate z i v) k = (M *ᵥ z) k + M k i * (v - z i) :=
  dotProduct_coordUpdate (M k) z i v

/-- If `M k i = 0`, updating variable `i` leaves row `k` of `M *ᵥ z` unchanged. -/
lemma mulVec_coordUpdate_eq_self_of_eq_zero {M : Matrix κ ι ℝ} {z : ι → ℝ} {i : ι} {k : κ}
    (hk : M k i = 0) (v : ℝ) :
    (M *ᵥ coordUpdate z i v) k = (M *ᵥ z) k := by
  rw [mulVec_coordUpdate_apply, hk, zero_mul, add_zero]

/-- If `k ∉ M.colSupport i`, updating variable `i` leaves row `k` of `M *ᵥ z` unchanged. -/
lemma mulVec_coordUpdate_eq_self_of_notMem_colSupport {M : Matrix κ ι ℝ} {z : ι → ℝ} {i : ι}
    {k : κ} (hk : k ∉ M.colSupport i) (v : ℝ) :
    (M *ᵥ coordUpdate z i v) k = (M *ᵥ z) k :=
  mulVec_coordUpdate_eq_self_of_eq_zero (not_not.mp (Matrix.mem_colSupport_iff.not.mp hk)) v

/-- **Binary flip LHS update identity.** Flipping variable `i` via `z i ↦ 1 - z i` updates row
`k` of `M *ᵥ z` by `(1 - 2 * z i) * M k i`. -/
theorem mulVec_coordUpdate_binaryFlip (M : Matrix κ ι ℝ) (z : ι → ℝ) (i : ι) (k : κ) :
    (M *ᵥ coordUpdate z i (1 - z i)) k = (M *ᵥ z) k + (1 - 2 * z i) * M k i := by
  rw [mulVec_coordUpdate_apply]; ring

/-- **Binary flip specialization.** If `IsBinary (z i)`, flipping `z i ↦ 1 - z i` preserves
binarity and updates `(M *ᵥ z) k` by `(1 - 2 * z i) * M k i`. -/
theorem binaryFlip_spec {z : ι → ℝ} {i : ι} (hz : IsBinary (z i)) (M : Matrix κ ι ℝ) (k : κ) :
    IsBinary (1 - z i) ∧
      (M *ᵥ coordUpdate z i (1 - z i)) k = (M *ᵥ z) k + (1 - 2 * z i) * M k i :=
  ⟨hz.one_sub, mulVec_coordUpdate_binaryFlip M z i k⟩

/-- Constraint violation `max 0 ((M *ᵥ z) k - g k)` on row `k` for `M *ᵥ z ≤ g`. -/
noncomputable def constraintViolation (M : Matrix κ ι ℝ) (g : κ → ℝ) (z : ι → ℝ)
    (k : κ) : ℝ :=
  max 0 ((M *ᵥ z) k - g k)

lemma constraintViolation_def (M : Matrix κ ι ℝ) (g : κ → ℝ) (z : ι → ℝ) :
    constraintViolation M g z = fun k ↦ max 0 ((M *ᵥ z) k - g k) := rfl

@[simp, grind =]
lemma constraintViolation_apply (M : Matrix κ ι ℝ) (g : κ → ℝ) (z : ι → ℝ) (k : κ) :
    constraintViolation M g z k = max 0 ((M *ᵥ z) k - g k) := rfl

/-- Every constraint violation is nonnegative. -/
lemma constraintViolation_nonneg (M : Matrix κ ι ℝ) (g : κ → ℝ) (z : ι → ℝ) (k : κ) :
    0 ≤ constraintViolation M g z k := le_max_left 0 _

/-- Row `k` has zero violation if and only if `(M *ᵥ z) k ≤ g k`. -/
@[grind =]
theorem constraintViolation_eq_zero_iff (M : Matrix κ ι ℝ) (g : κ → ℝ) (z : ι → ℝ) (k : κ) :
    constraintViolation M g z k = 0 ↔ (M *ᵥ z) k ≤ g k := by
  rw [constraintViolation_apply, max_eq_left_iff, sub_nonpos]

/-- Row `k` has strictly positive violation if and only if `g k < (M *ᵥ z) k`. -/
theorem constraintViolation_pos_iff (M : Matrix κ ι ℝ) (g : κ → ℝ) (z : ι → ℝ) (k : κ) :
    0 < constraintViolation M g z k ↔ g k < (M *ᵥ z) k := by
  rw [constraintViolation_apply, lt_max_iff, lt_self_iff_false, false_or, sub_pos]

/-- When `M k i = 0`, updating variable `i` leaves row `k`'s violation unchanged. -/
lemma constraintViolation_coordUpdate_of_eq_zero {M : Matrix κ ι ℝ} (g : κ → ℝ) {z : ι → ℝ}
    {i : ι} {k : κ} (hk : M k i = 0) (v : ℝ) :
    constraintViolation M g (coordUpdate z i v) k = constraintViolation M g z k := by
  simp only [constraintViolation_apply, mulVec_coordUpdate_eq_self_of_eq_zero hk]

section WeightedViolation

variable [Fintype κ]

/-- Lagrangian weighted constraint violation `∑ k, w k * constraintViolation M g z k`. -/
noncomputable def weightedViolation (M : Matrix κ ι ℝ) (g w : κ → ℝ) (z : ι → ℝ) : ℝ :=
  ∑ k, w k * constraintViolation M g z k

lemma weightedViolation_def (M : Matrix κ ι ℝ) (g w : κ → ℝ) (z : ι → ℝ) :
    weightedViolation M g w z = ∑ k, w k * constraintViolation M g z k := rfl

@[simp, grind =]
lemma weightedViolation_apply (M : Matrix κ ι ℝ) (g w : κ → ℝ) (z : ι → ℝ) :
    weightedViolation M g w z = ∑ k, w k * constraintViolation M g z k := rfl

/-- When all penalty weights `w k` are nonnegative, `weightedViolation M g w z` is nonnegative. -/
theorem weightedViolation_nonneg (M : Matrix κ ι ℝ) (g : κ → ℝ) {w : κ → ℝ}
    (hw : ∀ k, 0 ≤ w k) (z : ι → ℝ) :
    0 ≤ weightedViolation M g w z :=
  Finset.sum_nonneg fun k _ ↦ mul_nonneg (hw k) (constraintViolation_nonneg M g z k)

/-- **Weighted violation feasibility characterization.** For strictly positive penalty weights
`∀ k, 0 < w k`, `weightedViolation M g w z = 0` holds if and only if `M *ᵥ z ≤ g`. -/
theorem weightedViolation_eq_zero_iff (M : Matrix κ ι ℝ) (g : κ → ℝ) {w : κ → ℝ}
    (hw : ∀ k, 0 < w k) (z : ι → ℝ) :
    weightedViolation M g w z = 0 ↔ M *ᵥ z ≤ g := by
  rw [weightedViolation_apply, Finset.sum_eq_zero_iff_of_nonneg
    fun k _ ↦ mul_nonneg (hw k).le (constraintViolation_nonneg M g z k)]
  refine ⟨fun h k ↦ ?_, fun h k _ ↦ ?_⟩
  · rcases mul_eq_zero.mp (h k (Finset.mem_univ k)) with hw0 | hcv0
    · exact False.elim ((hw k).ne' hw0)
    · exact (constraintViolation_eq_zero_iff M g z k).mp hcv0
  · rw [(constraintViolation_eq_zero_iff M g z k).mpr (h k), mul_zero]

/-- **Violation delta localization (nonzero filter form).** Updating coordinate `i` changes
`weightedViolation M g w` only through constraint rows with `M k i ≠ 0`. -/
theorem weightedViolation_coordUpdate_sub (M : Matrix κ ι ℝ) (g w : κ → ℝ)
    (z : ι → ℝ) (i : ι) (v : ℝ) :
    weightedViolation M g w (coordUpdate z i v) - weightedViolation M g w z =
      ∑ k ∈ Finset.univ.filter (fun k ↦ M k i ≠ 0),
        w k * (constraintViolation M g (coordUpdate z i v) k - constraintViolation M g z k) := by
  simp only [weightedViolation_apply, ← Finset.sum_sub_distrib, ← mul_sub]
  symm
  apply Finset.sum_subset (Finset.filter_subset (fun k ↦ M k i ≠ 0) Finset.univ)
  intro k _ hk
  have hzero : M k i = 0 := by simpa [Finset.mem_filter] using hk
  rw [constraintViolation_coordUpdate_of_eq_zero g hzero v, sub_self, mul_zero]

/-- **Violation delta localization (column-support form).** Updating coordinate `i` changes
`weightedViolation M g w` only through constraint rows in `M.colSupport i`. -/
theorem weightedViolation_coordUpdate_sub_colSupport (M : Matrix κ ι ℝ) (g w : κ → ℝ)
    (z : ι → ℝ) (i : ι) [DecidablePred (· ∈ M.colSupport i)] (v : ℝ) :
    weightedViolation M g w (coordUpdate z i v) - weightedViolation M g w z =
      ∑ k ∈ Finset.univ.filter (fun k ↦ k ∈ M.colSupport i),
        w k * (constraintViolation M g (coordUpdate z i v) k - constraintViolation M g z k) := by
  rw [weightedViolation_coordUpdate_sub]
  refine Finset.sum_congr (by ext k; simp [Matrix.mem_colSupport_iff]) fun _ _ ↦ rfl

end WeightedViolation

end SingleVarDelta

/-! ### 2. Base move operators (MTM, Lift Move, Breakthrough Move) and hierarchical scoring -/

section BaseMoveOperators

variable {κ ι : Type*} [Fintype ι]

/-- Mixed Tight Move (MTM) step delta `(g k - (M *ᵥ z) k) / M k i` for variable `i` on row `k`.
Intended for nonzero entries `M k i ≠ 0`. -/
noncomputable def mtmDelta (M : Matrix κ ι ℝ) (g : κ → ℝ) (z : ι → ℝ) (k : κ) (i : ι) : ℝ :=
  (g k - (M *ᵥ z) k) / M k i

lemma mtmDelta_def (M : Matrix κ ι ℝ) (g : κ → ℝ) (z : ι → ℝ) (k : κ) (i : ι) :
    mtmDelta M g z k i = (g k - (M *ᵥ z) k) / M k i := rfl

@[simp, grind =]
lemma mtmDelta_apply (M : Matrix κ ι ℝ) (g : κ → ℝ) (z : ι → ℝ) (k : κ) (i : ι) :
    mtmDelta M g z k i = (g k - (M *ᵥ z) k) / M k i := rfl

/-- Mixed Tight Move (MTM) real target `z i + mtmDelta M g z k i` tightening row `k` at variable
`i`. Intended for nonzero entries `M k i ≠ 0`. -/
noncomputable def mtmTarget (M : Matrix κ ι ℝ) (g : κ → ℝ) (z : ι → ℝ) (k : κ) (i : ι) : ℝ :=
  z i + mtmDelta M g z k i

lemma mtmTarget_def (M : Matrix κ ι ℝ) (g : κ → ℝ) (z : ι → ℝ) (k : κ) (i : ι) :
    mtmTarget M g z k i = z i + mtmDelta M g z k i := rfl

@[simp, grind =]
lemma mtmTarget_apply (M : Matrix κ ι ℝ) (g : κ → ℝ) (z : ι → ℝ) (k : κ) (i : ι) :
    mtmTarget M g z k i = z i + mtmDelta M g z k i := rfl

/-- **MTM exact tightness.** Whenever `M k i ≠ 0`, setting variable `i` to `mtmTarget M g z k i`
achieves `(M *ᵥ coordUpdate z i (mtmTarget M g z k i)) k = g k`. -/
theorem mulVec_coordUpdate_mtmTarget (M : Matrix κ ι ℝ) (g : κ → ℝ) (z : ι → ℝ)
    {k : κ} {i : ι} (hki : M k i ≠ 0) :
    (M *ᵥ coordUpdate z i (mtmTarget M g z k i)) k = g k := by
  rw [mulVec_coordUpdate_apply, mtmTarget_apply, mtmDelta_apply, add_sub_cancel_left,
    mul_div_cancel₀ _ hki]
  ring

/-- Whenever `M k i ≠ 0`, moving to `mtmTarget M g z k i` zeroes out `constraintViolation` on
row `k`. -/
theorem constraintViolation_coordUpdate_mtmTarget (M : Matrix κ ι ℝ) (g : κ → ℝ) (z : ι → ℝ)
    {k : κ} {i : ι} (hki : M k i ≠ 0) :
    constraintViolation M g (coordUpdate z i (mtmTarget M g z k i)) k = 0 :=
  (constraintViolation_eq_zero_iff M g _ k).mpr (mulVec_coordUpdate_mtmTarget M g z hki).le

/-- For `0 < M k i`, constraint `k` holds at `coordUpdate z i v` iff `v ≤ mtmTarget M g z k i`. -/
theorem mulVec_coordUpdate_le_iff_le_mtmTarget (M : Matrix κ ι ℝ) (g : κ → ℝ) (z : ι → ℝ)
    {k : κ} {i : ι} (hpos : 0 < M k i) (v : ℝ) :
    (M *ᵥ coordUpdate z i v) k ≤ g k ↔ v ≤ mtmTarget M g z k i := by
  rw [mulVec_coordUpdate_apply, mtmTarget_apply, mtmDelta_apply]
  have hdiv : (M *ᵥ z) k + M k i * (v - z i) ≤ g k ↔ v - z i ≤ (g k - (M *ᵥ z) k) / M k i := by
    rw [le_div_iff₀ hpos, mul_comm (v - z i)]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  exact hdiv.trans ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- For `M k i < 0`, constraint `k` holds at `coordUpdate z i v` iff `mtmTarget M g z k i ≤ v`. -/
theorem mulVec_coordUpdate_le_iff_mtmTarget_le (M : Matrix κ ι ℝ) (g : κ → ℝ) (z : ι → ℝ)
    {k : κ} {i : ι} (hneg : M k i < 0) (v : ℝ) :
    (M *ᵥ coordUpdate z i v) k ≤ g k ↔ mtmTarget M g z k i ≤ v := by
  rw [mulVec_coordUpdate_apply, mtmTarget_apply, mtmDelta_apply]
  have hdiv : (M *ᵥ z) k + M k i * (v - z i) ≤ g k ↔ (g k - (M *ᵥ z) k) / M k i ≤ v - z i := by
    rw [div_le_iff_of_neg hneg, mul_comm (v - z i)]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  exact hdiv.trans ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Integer-rounded Mixed Tight Move target `⌊mtmTarget M g z k i⌋` when `0 < M k i` and
`⌈mtmTarget M g z k i⌉` otherwise. -/
noncomputable def intMtmTarget (M : Matrix κ ι ℝ) (g : κ → ℝ) (z : ι → ℝ) (k : κ) (i : ι) : ℤ :=
  if 0 < M k i then ⌊mtmTarget M g z k i⌋ else ⌈mtmTarget M g z k i⌉

lemma intMtmTarget_def (M : Matrix κ ι ℝ) (g : κ → ℝ) (z : ι → ℝ) (k : κ) (i : ι) :
    intMtmTarget M g z k i =
      if 0 < M k i then ⌊mtmTarget M g z k i⌋ else ⌈mtmTarget M g z k i⌉ := rfl

@[simp, grind =]
lemma intMtmTarget_apply (M : Matrix κ ι ℝ) (g : κ → ℝ) (z : ι → ℝ) (k : κ) (i : ι) :
    intMtmTarget M g z k i =
      if 0 < M k i then ⌊mtmTarget M g z k i⌋ else ⌈mtmTarget M g z k i⌉ := rfl

/-- For `0 < M k i`, an integer `n : ℤ` satisfies constraint `k` iff `n ≤ intMtmTarget M g z k i`
(both feasibility and greatest-integer optimality). -/
theorem mulVec_coordUpdate_intCast_le_iff_le_intMtmTarget (M : Matrix κ ι ℝ) (g : κ → ℝ)
    (z : ι → ℝ) {k : κ} {i : ι} (hpos : 0 < M k i) (n : ℤ) :
    (M *ᵥ coordUpdate z i (n : ℝ)) k ≤ g k ↔ n ≤ intMtmTarget M g z k i := by
  rw [mulVec_coordUpdate_le_iff_le_mtmTarget M g z hpos, intMtmTarget_apply]
  simp only [hpos, ↓reduceIte]
  exact Int.le_floor.symm

/-- For `M k i < 0`, an integer `n : ℤ` satisfies constraint `k` iff `intMtmTarget M g z k i ≤ n`
(both feasibility and least-integer optimality). -/
theorem mulVec_coordUpdate_intCast_le_iff_intMtmTarget_le (M : Matrix κ ι ℝ) (g : κ → ℝ)
    (z : ι → ℝ) {k : κ} {i : ι} (hneg : M k i < 0) (n : ℤ) :
    (M *ᵥ coordUpdate z i (n : ℝ)) k ≤ g k ↔ intMtmTarget M g z k i ≤ n := by
  rw [mulVec_coordUpdate_le_iff_mtmTarget_le M g z hneg, intMtmTarget_apply]
  simp only [not_lt_of_gt hneg, ↓reduceIte]
  exact Int.ceil_le.symm

/-- **Integer MTM feasibility.** Whenever `M k i ≠ 0`, setting variable `i` to
`(intMtmTarget M g z k i : ℝ)` satisfies constraint `k`. -/
theorem mulVec_coordUpdate_intMtmTarget_le (M : Matrix κ ι ℝ) (g : κ → ℝ) (z : ι → ℝ)
    {k : κ} {i : ι} (hki : M k i ≠ 0) :
    (M *ᵥ coordUpdate z i (intMtmTarget M g z k i : ℝ)) k ≤ g k := by
  rcases lt_or_gt_of_ne hki with hneg | hpos
  · exact (mulVec_coordUpdate_intCast_le_iff_intMtmTarget_le M g z hneg _).mpr le_rfl
  · exact (mulVec_coordUpdate_intCast_le_iff_le_intMtmTarget M g z hpos _).mpr le_rfl

/-- Whenever `M k i ≠ 0`, the integer MTM move zeroes out `constraintViolation` on row `k`. -/
theorem constraintViolation_coordUpdate_intMtmTarget (M : Matrix κ ι ℝ) (g : κ → ℝ) (z : ι → ℝ)
    {k : κ} {i : ι} (hki : M k i ≠ 0) :
    constraintViolation M g (coordUpdate z i (intMtmTarget M g z k i : ℝ)) k = 0 :=
  (constraintViolation_eq_zero_iff M g _ k).mpr (mulVec_coordUpdate_intMtmTarget_le M g z hki)

section LiftMove

variable [Fintype κ]

/-- Lower endpoint of the Lift Move feasibility interval for variable `i` around `z`. -/
noncomputable def liftLower (M : Matrix κ ι ℝ) (g : κ → ℝ) (l z : ι → ℝ) (i : ι) : ℝ :=
  if h : (Finset.univ.filter (fun k ↦ M k i < 0)).Nonempty then
    max (l i) ((Finset.univ.filter (fun k ↦ M k i < 0)).sup' h fun k ↦
      z i + (g k - (M *ᵥ z) k) / M k i)
  else l i

lemma liftLower_def (M : Matrix κ ι ℝ) (g : κ → ℝ) (l z : ι → ℝ) :
    liftLower M g l z = fun i ↦
      if h : (Finset.univ.filter (fun k ↦ M k i < 0)).Nonempty then
        max (l i) ((Finset.univ.filter (fun k ↦ M k i < 0)).sup' h fun k ↦
          z i + (g k - (M *ᵥ z) k) / M k i)
      else l i := rfl

@[simp, grind =]
lemma liftLower_apply (M : Matrix κ ι ℝ) (g : κ → ℝ) (l z : ι → ℝ) (i : ι) :
    liftLower M g l z i =
      if h : (Finset.univ.filter (fun k ↦ M k i < 0)).Nonempty then
        max (l i) ((Finset.univ.filter (fun k ↦ M k i < 0)).sup' h fun k ↦
          z i + (g k - (M *ᵥ z) k) / M k i)
      else l i := rfl

/-- Upper endpoint of the Lift Move feasibility interval for variable `i` around `z`. -/
noncomputable def liftUpper (M : Matrix κ ι ℝ) (g : κ → ℝ) (u z : ι → ℝ) (i : ι) : ℝ :=
  if h : (Finset.univ.filter (fun k ↦ 0 < M k i)).Nonempty then
    min (u i) ((Finset.univ.filter (fun k ↦ 0 < M k i)).inf' h fun k ↦
      z i + (g k - (M *ᵥ z) k) / M k i)
  else u i

lemma liftUpper_def (M : Matrix κ ι ℝ) (g : κ → ℝ) (u z : ι → ℝ) :
    liftUpper M g u z = fun i ↦
      if h : (Finset.univ.filter (fun k ↦ 0 < M k i)).Nonempty then
        min (u i) ((Finset.univ.filter (fun k ↦ 0 < M k i)).inf' h fun k ↦
          z i + (g k - (M *ᵥ z) k) / M k i)
      else u i := rfl

@[simp, grind =]
lemma liftUpper_apply (M : Matrix κ ι ℝ) (g : κ → ℝ) (u z : ι → ℝ) (i : ι) :
    liftUpper M g u z i =
      if h : (Finset.univ.filter (fun k ↦ 0 < M k i)).Nonempty then
        min (u i) ((Finset.univ.filter (fun k ↦ 0 < M k i)).inf' h fun k ↦
          z i + (g k - (M *ᵥ z) k) / M k i)
      else u i := rfl

/-- Characterization of `liftLower M g l z i ≤ v`. -/
theorem liftLower_le_iff (M : Matrix κ ι ℝ) (g : κ → ℝ) (l z : ι → ℝ) (i : ι) (v : ℝ) :
    liftLower M g l z i ≤ v ↔ l i ≤ v ∧ ∀ k, M k i < 0 → mtmTarget M g z k i ≤ v := by
  rw [liftLower_apply]
  split_ifs with h
  · simp only [max_le_iff, Finset.sup'_le_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  · rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    exact ⟨fun hlv ↦ ⟨hlv, fun k hk ↦ False.elim (h (Finset.mem_univ k) hk)⟩, fun h' ↦ h'.1⟩

/-- Characterization of `v ≤ liftUpper M g u z i`. -/
theorem le_liftUpper_iff (M : Matrix κ ι ℝ) (g : κ → ℝ) (u z : ι → ℝ) (i : ι) (v : ℝ) :
    v ≤ liftUpper M g u z i ↔ v ≤ u i ∧ ∀ k, 0 < M k i → v ≤ mtmTarget M g z k i := by
  rw [liftUpper_apply]
  split_ifs with h
  · simp only [le_min_iff, Finset.le_inf'_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  · rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    exact ⟨fun hvu ↦ ⟨hvu, fun k hk ↦ False.elim (h (Finset.mem_univ k) hk)⟩, fun h' ↦ h'.1⟩

/-- Whenever `z ∈ Set.Icc l u` and `M *ᵥ z ≤ g`, `z i ∈ [liftLower, liftUpper]`. -/
theorem mem_Icc_liftLower_liftUpper_self {M : Matrix κ ι ℝ} {g : κ → ℝ} {l u z : ι → ℝ}
    (hz : z ∈ Set.Icc l u) (hMz : M *ᵥ z ≤ g) (i : ι) :
    z i ∈ Set.Icc (liftLower M g l z i) (liftUpper M g u z i) := by
  refine ⟨(liftLower_le_iff M g l z i (z i)).mpr ⟨hz.1 i, fun k hneg ↦ ?_⟩,
    (le_liftUpper_iff M g u z i (z i)).mpr ⟨hz.2 i, fun k hpos ↦ ?_⟩⟩
  · exact (mulVec_coordUpdate_le_iff_mtmTarget_le M g z hneg (z i)).mp (by simpa using hMz k)
  · exact (mulVec_coordUpdate_le_iff_le_mtmTarget M g z hpos (z i)).mp (by simpa using hMz k)

/-- **Exact Lift Move feasibility characterization.** For `z ∈ Set.Icc l u` with `M *ᵥ z ≤ g`,
updating coordinate `i` to `v` preserves `Set.Icc l u` and `M *ᵥ _ ≤ g` if and only if
`v ∈ Set.Icc (liftLower M g l z i) (liftUpper M g u z i)`. -/
theorem coordUpdate_feasible_iff_mem_Icc_lift {M : Matrix κ ι ℝ} {g : κ → ℝ} {l u z : ι → ℝ}
    (hz : z ∈ Set.Icc l u) (hMz : M *ᵥ z ≤ g) (i : ι) (v : ℝ) :
    (coordUpdate z i v ∈ Set.Icc l u ∧ M *ᵥ coordUpdate z i v ≤ g) ↔
      v ∈ Set.Icc (liftLower M g l z i) (liftUpper M g u z i) := by
  rw [coordUpdate_mem_Icc_iff hz, Set.mem_Icc, liftLower_le_iff, le_liftUpper_iff]
  constructor
  · rintro ⟨⟨hlv, hvu⟩, hMv⟩
    exact ⟨⟨hlv, fun k hn ↦ (mulVec_coordUpdate_le_iff_mtmTarget_le M g z hn v).mp (hMv k)⟩,
      ⟨hvu, fun k hp ↦ (mulVec_coordUpdate_le_iff_le_mtmTarget M g z hp v).mp (hMv k)⟩⟩
  · rintro ⟨⟨hlv, hneg⟩, ⟨hvu, hpos⟩⟩
    refine ⟨⟨hlv, hvu⟩, fun k ↦ ?_⟩
    rcases lt_trichotomy (M k i) 0 with hk_neg | hk_zero | hk_pos
    · exact (mulVec_coordUpdate_le_iff_mtmTarget_le M g z hk_neg v).mpr (hneg k hk_neg)
    · rw [mulVec_coordUpdate_eq_self_of_eq_zero hk_zero v]; exact hMz k
    · exact (mulVec_coordUpdate_le_iff_le_mtmTarget M g z hk_pos v).mpr (hpos k hk_pos)

/-- Continuous Lift Move target value for variable `i`. -/
noncomputable def liftMoveValue (M : Matrix κ ι ℝ) (g : κ → ℝ) (l u c z : ι → ℝ)
    (i : ι) : ℝ :=
  if 0 < c i then liftLower M g l z i
  else if c i < 0 then liftUpper M g u z i
  else z i

lemma liftMoveValue_def (M : Matrix κ ι ℝ) (g : κ → ℝ) (l u c z : ι → ℝ) (i : ι) :
    liftMoveValue M g l u c z i =
      if 0 < c i then liftLower M g l z i
      else if c i < 0 then liftUpper M g u z i
      else z i := rfl

@[simp, grind =]
lemma liftMoveValue_apply (M : Matrix κ ι ℝ) (g : κ → ℝ) (l u c z : ι → ℝ) (i : ι) :
    liftMoveValue M g l u c z i =
      if 0 < c i then liftLower M g l z i
      else if c i < 0 then liftUpper M g u z i
      else z i := rfl

/-- When `z ∈ Set.Icc l u` and `M *ᵥ z ≤ g`, `liftMoveValue` lies in `[liftLower, liftUpper]`. -/
lemma liftMoveValue_mem_Icc {M : Matrix κ ι ℝ} {g : κ → ℝ} {l u : ι → ℝ} (c : ι → ℝ)
    {z : ι → ℝ} (hz : z ∈ Set.Icc l u) (hMz : M *ᵥ z ≤ g) (i : ι) :
    liftMoveValue M g l u c z i ∈ Set.Icc (liftLower M g l z i) (liftUpper M g u z i) := by
  have hself := mem_Icc_liftLower_liftUpper_self hz hMz i
  have hlu := hself.1.trans hself.2
  rw [liftMoveValue_apply]
  split_ifs <;> [exact ⟨le_rfl, hlu⟩; exact ⟨hlu, le_rfl⟩; exact hself]

/-- **Lift Move feasibility preservation.** Updating coordinate `i` to `liftMoveValue` preserves
box membership `Set.Icc l u` and linear feasibility `M *ᵥ _ ≤ g`. -/
theorem coordUpdate_liftMoveValue_feasible {M : Matrix κ ι ℝ} {g : κ → ℝ} {l u : ι → ℝ}
    (c : ι → ℝ) {z : ι → ℝ} (hz : z ∈ Set.Icc l u) (hMz : M *ᵥ z ≤ g) (i : ι) :
    coordUpdate z i (liftMoveValue M g l u c z i) ∈ Set.Icc l u ∧
      M *ᵥ coordUpdate z i (liftMoveValue M g l u c z i) ≤ g :=
  (coordUpdate_feasible_iff_mem_Icc_lift hz hMz i _).mpr (liftMoveValue_mem_Icc c hz hMz i)

/-- **Lift Move single-coordinate optimality.** Among all feasible updates at `i`, `liftMoveValue`
minimizes `c ⬝ᵥ coordUpdate z i v`. -/
theorem dotProduct_coordUpdate_liftMoveValue_le_of_feasible {M : Matrix κ ι ℝ} {g : κ → ℝ}
    {l u : ι → ℝ} (c : ι → ℝ) {z : ι → ℝ} (hz : z ∈ Set.Icc l u) (hMz : M *ᵥ z ≤ g)
    (i : ι) {v : ℝ} (hv : coordUpdate z i v ∈ Set.Icc l u ∧ M *ᵥ coordUpdate z i v ≤ g) :
    c ⬝ᵥ coordUpdate z i (liftMoveValue M g l u c z i) ≤ c ⬝ᵥ coordUpdate z i v := by
  have hv_mem := (coordUpdate_feasible_iff_mem_Icc_lift hz hMz i v).mp hv
  rw [dotProduct_coordUpdate, dotProduct_coordUpdate, liftMoveValue_apply]
  split_ifs with hpos hneg
  · exact add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_sub_right hv_mem.1 _) hpos.le) _
  · exact add_le_add_right (mul_le_mul_of_nonpos_left (sub_le_sub_right hv_mem.2 _) hneg.le) _
  · simp [le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)]

/-- **Lift Move objective monotonicity.** For feasible `z`, applying `liftMoveValue` at `i` does not
increase `c ⬝ᵥ z`. -/
theorem dotProduct_coordUpdate_liftMoveValue_le {M : Matrix κ ι ℝ} {g : κ → ℝ} {l u : ι → ℝ}
    (c : ι → ℝ) {z : ι → ℝ} (hz : z ∈ Set.Icc l u) (hMz : M *ᵥ z ≤ g) (i : ι) :
    c ⬝ᵥ coordUpdate z i (liftMoveValue M g l u c z i) ≤ c ⬝ᵥ z := by
  simpa using dotProduct_coordUpdate_liftMoveValue_le_of_feasible c hz hMz i (v := z i)
    (by simpa using And.intro hz hMz)

/-- **Lift Move strict improvement.** When `0 < c i ∧ liftLower M g l z i < z i` or
`c i < 0 ∧ z i < liftUpper M g u z i`, the Lift Move strictly improves `c ⬝ᵥ z`. -/
theorem dotProduct_coordUpdate_liftMoveValue_lt (M : Matrix κ ι ℝ) (g : κ → ℝ) (l u c z : ι → ℝ)
    (i : ι)
    (himp : (0 < c i ∧ liftLower M g l z i < z i) ∨
      (c i < 0 ∧ z i < liftUpper M g u z i)) :
    c ⬝ᵥ coordUpdate z i (liftMoveValue M g l u c z i) < c ⬝ᵥ z := by
  rw [dotProduct_coordUpdate, liftMoveValue_apply]
  rcases himp with ⟨hpos, hlt⟩ | ⟨hneg, hlt⟩
  · simp only [hpos, ↓reduceIte]
    have hmul : c i * (liftLower M g l z i - z i) < 0 :=
      mul_neg_of_pos_of_neg hpos (sub_neg.mpr hlt)
    linarith
  · simp only [not_lt_of_gt hneg, ↓reduceIte, hneg]
    have hmul : c i * (liftUpper M g u z i - z i) < 0 :=
      mul_neg_of_neg_of_pos hneg (sub_pos.mpr hlt)
    linarith

/-- Integer-clamped Lift Move target value for variable `i`: `⌈liftLower⌉` when `0 < c i`,
`⌊liftUpper⌋` when `c i < 0`, and `z i` when `c i = 0`. -/
noncomputable def intLiftMoveValue (M : Matrix κ ι ℝ) (g : κ → ℝ) (l u c z : ι → ℝ)
    (i : ι) : ℝ :=
  if 0 < c i then (⌈liftLower M g l z i⌉ : ℝ)
  else if c i < 0 then (⌊liftUpper M g u z i⌋ : ℝ)
  else z i

lemma intLiftMoveValue_def (M : Matrix κ ι ℝ) (g : κ → ℝ) (l u c z : ι → ℝ) (i : ι) :
    intLiftMoveValue M g l u c z i =
      if 0 < c i then (⌈liftLower M g l z i⌉ : ℝ)
      else if c i < 0 then (⌊liftUpper M g u z i⌋ : ℝ)
      else z i := rfl

@[simp, grind =]
lemma intLiftMoveValue_apply (M : Matrix κ ι ℝ) (g : κ → ℝ) (l u c z : ι → ℝ) (i : ι) :
    intLiftMoveValue M g l u c z i =
      if 0 < c i then (⌈liftLower M g l z i⌉ : ℝ)
      else if c i < 0 then (⌊liftUpper M g u z i⌋ : ℝ)
      else z i := rfl

/-- When `z ∈ Set.Icc l u`, `M *ᵥ z ≤ g`, and `z i` is an integer,
`intLiftMoveValue M g l u c z i` lies in `Set.Icc (liftLower M g l z i) (liftUpper M g u z i)`. -/
lemma intLiftMoveValue_mem_Icc {M : Matrix κ ι ℝ} {g : κ → ℝ} {l u : ι → ℝ} (c : ι → ℝ)
    {z : ι → ℝ} (hz : z ∈ Set.Icc l u) (hMz : M *ᵥ z ≤ g) {i : ι}
    (hzInt : ∃ n : ℤ, (n : ℝ) = z i) :
    intLiftMoveValue M g l u c z i ∈ Set.Icc (liftLower M g l z i) (liftUpper M g u z i) := by
  have hself := mem_Icc_liftLower_liftUpper_self hz hMz i
  rcases hzInt with ⟨n, hn⟩
  rw [intLiftMoveValue_apply]
  split_ifs with hpos hneg
  · have hceil_le_n : (⌈liftLower M g l z i⌉ : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Int.ceil_le.mpr (hn ▸ hself.1)
    exact ⟨Int.le_ceil _, hceil_le_n.trans (hn ▸ hself.2)⟩
  · have hn_le_floor : (n : ℝ) ≤ (⌊liftUpper M g u z i⌋ : ℝ) := by
      exact_mod_cast Int.le_floor.mpr (hn ▸ hself.2)
    exact ⟨hself.1.trans (hn ▸ hn_le_floor), Int.floor_le _⟩
  · exact hself

/-- **Integer Lift Move feasibility preservation.** Whenever `z ∈ Set.Icc l u`, `M *ᵥ z ≤ g`, and
`z i` is an integer, updating coordinate `i` to `intLiftMoveValue` preserves box and linear
feasibility. -/
theorem coordUpdate_intLiftMoveValue_feasible {M : Matrix κ ι ℝ} {g : κ → ℝ} {l u : ι → ℝ}
    (c : ι → ℝ) {z : ι → ℝ} (hz : z ∈ Set.Icc l u) (hMz : M *ᵥ z ≤ g) {i : ι}
    (hzInt : ∃ n : ℤ, (n : ℝ) = z i) :
    coordUpdate z i (intLiftMoveValue M g l u c z i) ∈ Set.Icc l u ∧
      M *ᵥ coordUpdate z i (intLiftMoveValue M g l u c z i) ≤ g :=
  (coordUpdate_feasible_iff_mem_Icc_lift hz hMz i _).mpr
    (intLiftMoveValue_mem_Icc c hz hMz hzInt)

/-- **Integer Lift Move integrality preservation.** Updating `i` of `z ∈ mixedIntPoints I` to
`intLiftMoveValue` preserves `mixedIntPoints I`. -/
theorem coordUpdate_intLiftMoveValue_mem_mixedIntPoints (M : Matrix κ ι ℝ) (g : κ → ℝ)
    (l u c : ι → ℝ) {I : Set ι} {z : ι → ℝ} (hz : z ∈ mixedIntPoints I) (i : ι) :
    coordUpdate z i (intLiftMoveValue M g l u c z i) ∈ mixedIntPoints I := by
  rw [intLiftMoveValue_apply]
  split_ifs
  · exact coordUpdate_intCast_mem_mixedIntPoints hz i ⌈liftLower M g l z i⌉
  · exact coordUpdate_intCast_mem_mixedIntPoints hz i ⌊liftUpper M g u z i⌋
  · simpa using hz

/-- **Integer Lift Move objective monotonicity.** For feasible `z` with integral coordinate `z i`,
applying `intLiftMoveValue` at `i` does not increase `c ⬝ᵥ z`. -/
theorem dotProduct_coordUpdate_intLiftMoveValue_le {M : Matrix κ ι ℝ} {g : κ → ℝ}
    {l u : ι → ℝ} (c : ι → ℝ) {z : ι → ℝ} (hz : z ∈ Set.Icc l u) (hMz : M *ᵥ z ≤ g) {i : ι}
    (hzInt : ∃ n : ℤ, (n : ℝ) = z i) :
    c ⬝ᵥ coordUpdate z i (intLiftMoveValue M g l u c z i) ≤ c ⬝ᵥ z := by
  have hself := mem_Icc_liftLower_liftUpper_self hz hMz i
  rcases hzInt with ⟨n, hn⟩
  rw [dotProduct_coordUpdate, intLiftMoveValue_apply]
  split_ifs with hpos hneg
  · have hle : (⌈liftLower M g l z i⌉ : ℝ) ≤ z i := by
      rw [← hn]; exact_mod_cast Int.ceil_le.mpr (hn ▸ hself.1)
    have hmul : c i * ((⌈liftLower M g l z i⌉ : ℝ) - z i) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hpos.le (sub_nonpos.mpr hle)
    linarith
  · have hle : z i ≤ (⌊liftUpper M g u z i⌋ : ℝ) := by
      rw [← hn]; exact_mod_cast Int.le_floor.mpr (hn ▸ hself.2)
    have hmul : c i * ((⌊liftUpper M g u z i⌋ : ℝ) - z i) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hneg.le (sub_nonneg.mpr hle)
    linarith
  · simp

/-- **Integer Lift Move strict improvement.** When `0 < c i ∧ (⌈liftLower M g l z i⌉ : ℝ) < z i`
or `c i < 0 ∧ z i < (⌊liftUpper M g u z i⌋ : ℝ)`, `intLiftMoveValue` strictly improves `c ⬝ᵥ z`. -/
theorem dotProduct_coordUpdate_intLiftMoveValue_lt (M : Matrix κ ι ℝ) (g : κ → ℝ)
    (l u c z : ι → ℝ) (i : ι)
    (himp : (0 < c i ∧ (⌈liftLower M g l z i⌉ : ℝ) < z i) ∨
      (c i < 0 ∧ z i < (⌊liftUpper M g u z i⌋ : ℝ))) :
    c ⬝ᵥ coordUpdate z i (intLiftMoveValue M g l u c z i) < c ⬝ᵥ z := by
  rw [dotProduct_coordUpdate, intLiftMoveValue_apply]
  rcases himp with ⟨hpos, hlt⟩ | ⟨hneg, hlt⟩
  · simp only [hpos, ↓reduceIte]
    have hmul : c i * ((⌈liftLower M g l z i⌉ : ℝ) - z i) < 0 :=
      mul_neg_of_pos_of_neg hpos (sub_neg.mpr hlt)
    linarith
  · simp only [not_lt_of_gt hneg, ↓reduceIte, hneg]
    have hmul : c i * ((⌊liftUpper M g u z i⌋ : ℝ) - z i) < 0 :=
      mul_neg_of_neg_of_pos hneg (sub_pos.mpr hlt)
    linarith

end LiftMove

end BaseMoveOperators

section BreakthroughAndScoring

variable {κ ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]

/-- **Breakthrough Move.** A move from `(x, y)` to `(x', y')` is a breakthrough move for `P` if
`(x', y')` is MILP-feasible and strictly improves the objective (`P.obj x' y' < P.obj x y`). -/
def IsBreakthroughMove (P : MixedIntegerLinearProgram κ ι₁ ι₂)
    (x x' : ι₁ → ℝ) (y y' : ι₂ → ℝ) : Prop :=
  P.IsMILPFeasible x' y' ∧ P.obj x' y' < P.obj x y

lemma isBreakthroughMove_def (P : MixedIntegerLinearProgram κ ι₁ ι₂)
    (x x' : ι₁ → ℝ) (y y' : ι₂ → ℝ) :
    IsBreakthroughMove P x x' y y' = (P.IsMILPFeasible x' y' ∧ P.obj x' y' < P.obj x y) := rfl

@[simp, grind =]
lemma isBreakthroughMove_iff {P : MixedIntegerLinearProgram κ ι₁ ι₂}
    {x x' : ι₁ → ℝ} {y y' : ι₂ → ℝ} :
    IsBreakthroughMove P x x' y y' ↔ P.IsMILPFeasible x' y' ∧ P.obj x' y' < P.obj x y := Iff.rfl

/-- Composition of breakthrough moves is a breakthrough move. -/
theorem IsBreakthroughMove.trans {P : MixedIntegerLinearProgram κ ι₁ ι₂}
    {x x' x'' : ι₁ → ℝ} {y y' y'' : ι₂ → ℝ}
    (h₁ : IsBreakthroughMove P x x' y y') (h₂ : IsBreakthroughMove P x' x'' y' y'') :
    IsBreakthroughMove P x x'' y y'' := ⟨h₂.1, h₂.2.trans h₁.2⟩

/-- In `0 ≤ zOpt ≤ P.obj x' y'`, a breakthrough move does not increase the primal gap. -/
theorem IsBreakthroughMove.primalGap_le_of_nonneg {P : MixedIntegerLinearProgram κ ι₁ ι₂}
    {x x' : ι₁ → ℝ} {y y' : ι₂ → ℝ} {zOpt : ℝ}
    (h : IsBreakthroughMove P x x' y y') (hzOpt : 0 ≤ zOpt) (hlb : zOpt ≤ P.obj x' y') :
    primalGap true (P.obj x' y') zOpt ≤ primalGap true (P.obj x y) zOpt :=
  primalGap_mono_of_nonneg hzOpt hlb h.2.le

/-- In `0 < zOpt ≤ P.obj x' y'`, a breakthrough move strictly reduces the primal gap. -/
theorem IsBreakthroughMove.primalGap_lt_of_pos {P : MixedIntegerLinearProgram κ ι₁ ι₂}
    {x x' : ι₁ → ℝ} {y y' : ι₂ → ℝ} {zOpt : ℝ}
    (h : IsBreakthroughMove P x x' y y') (hzOpt : 0 < zOpt) (hlb : zOpt ≤ P.obj x' y') :
    primalGap true (P.obj x' y') zOpt < primalGap true (P.obj x y) zOpt :=
  primalGap_strictMono_of_pos hzOpt hlb h.2

/-- In `zOpt ≤ P.obj x' y'` and `P.obj x y ≤ 0`, a breakthrough move strictly reduces primal gap. -/
theorem IsBreakthroughMove.primalGap_lt_of_nonpos {P : MixedIntegerLinearProgram κ ι₁ ι₂}
    {x x' : ι₁ → ℝ} {y y' : ι₂ → ℝ} {zOpt : ℝ}
    (h : IsBreakthroughMove P x x' y y') (hlb : zOpt ≤ P.obj x' y') (hnp : P.obj x y ≤ 0) :
    primalGap true (P.obj x' y') zOpt < primalGap true (P.obj x y) zOpt :=
  primalGap_strictMono_of_nonpos hlb h.2 hnp

section MILPLiftBridge

variable [Fintype κ]

/-- Applying an integer Lift Move at `Sum.inl i` to a MILP-feasible `(x, y)` preserves MILP
feasibility and does not increase `P.obj`. -/
theorem isMILPFeasible_and_obj_le_of_intLiftMove (P : MixedIntegerLinearProgram κ ι₁ ι₂)
    {x : ι₁ → ℝ} {y : ι₂ → ℝ} (hfeas : P.IsMILPFeasible x y) (i : ι₁) :
    let v := intLiftMoveValue P.combinedMatrix P.g P.combinedLower P.combinedUpper P.combinedObj
      (Sum.elim x y) (Sum.inl i)
    P.IsMILPFeasible (coordUpdate x i v) y ∧ P.obj (coordUpdate x i v) y ≤ P.obj x y := by
  dsimp only
  rcases P.isMILPFeasible_iff_mem_mixedIntPoints.mp hfeas with ⟨hmix, hbox, hpoly⟩
  rw [Matrix.mem_halfspacePolyhedron_iff] at hpoly
  have hxInt : ∃ n : ℤ, (n : ℝ) = Sum.elim x y (Sum.inl i) :=
    mem_mixedIntPoints_iff.mp hmix (Sum.inl i) ⟨i, rfl⟩
  have hfeas' := coordUpdate_intLiftMoveValue_feasible P.combinedObj hbox hpoly hxInt
  have hmix' := coordUpdate_intLiftMoveValue_mem_mixedIntPoints P.combinedMatrix P.g
    P.combinedLower P.combinedUpper P.combinedObj hmix (Sum.inl i)
  have hobj' := dotProduct_coordUpdate_intLiftMoveValue_le P.combinedObj hbox hpoly hxInt
  rw [← sum_elim_coordUpdate_inl] at hfeas' hmix' hobj'
  refine ⟨P.isMILPFeasible_iff_mem_mixedIntPoints.mpr ⟨hmix', hfeas'.1, ?_⟩, ?_⟩
  · exact Matrix.mem_halfspacePolyhedron_iff.mpr hfeas'.2
  · simpa only [MixedIntegerLinearProgram.combinedObj_dotProduct_elim] using hobj'

/-- Applying a continuous Lift Move at `Sum.inr j` to a MILP-feasible `(x, y)` preserves MILP
feasibility and does not increase `P.obj`. -/
theorem isMILPFeasible_and_obj_le_of_contLiftMove (P : MixedIntegerLinearProgram κ ι₁ ι₂)
    {x : ι₁ → ℝ} {y : ι₂ → ℝ} (hfeas : P.IsMILPFeasible x y) (j : ι₂) :
    let v := liftMoveValue P.combinedMatrix P.g P.combinedLower P.combinedUpper P.combinedObj
      (Sum.elim x y) (Sum.inr j)
    P.IsMILPFeasible x (coordUpdate y j v) ∧ P.obj x (coordUpdate y j v) ≤ P.obj x y := by
  dsimp only
  rcases P.isMILPFeasible_iff_mem_mixedIntPoints.mp hfeas with ⟨hmix, hbox, hpoly⟩
  rw [Matrix.mem_halfspacePolyhedron_iff] at hpoly
  have hfeas' := coordUpdate_liftMoveValue_feasible P.combinedObj hbox hpoly (Sum.inr j)
  have hnotMem : (Sum.inr j : ι₁ ⊕ ι₂) ∉ Set.range Sum.inl := by
    rintro ⟨i, hi⟩; exact Sum.inl_ne_inr hi
  have hmix' := coordUpdate_mem_mixedIntPoints_of_notMem hmix hnotMem
    (liftMoveValue P.combinedMatrix P.g P.combinedLower P.combinedUpper P.combinedObj
      (Sum.elim x y) (Sum.inr j))
  have hobj' := dotProduct_coordUpdate_liftMoveValue_le P.combinedObj hbox hpoly (Sum.inr j)
  rw [← sum_elim_coordUpdate_inr] at hfeas' hmix' hobj'
  refine ⟨P.isMILPFeasible_iff_mem_mixedIntPoints.mpr ⟨hmix', hfeas'.1, ?_⟩, ?_⟩
  · exact Matrix.mem_halfspacePolyhedron_iff.mpr hfeas'.2
  · simpa only [MixedIntegerLinearProgram.combinedObj_dotProduct_elim] using hobj'

/-- An integer Lift Move achieving strict objective improvement on a MILP-feasible `(x, y)` is
an `IsBreakthroughMove`. -/
theorem isBreakthroughMove_of_intLiftMove (P : MixedIntegerLinearProgram κ ι₁ ι₂)
    {x : ι₁ → ℝ} {y : ι₂ → ℝ} (hfeas : P.IsMILPFeasible x y) (i : ι₁)
    (himp :
      (0 < P.c i ∧
        (⌈liftLower P.combinedMatrix P.g P.combinedLower (Sum.elim x y) (Sum.inl i)⌉ : ℝ) <
          x i) ∨
      (P.c i < 0 ∧
        x i <
          (⌊liftUpper P.combinedMatrix P.g P.combinedUpper (Sum.elim x y) (Sum.inl i)⌋ : ℝ))) :
    let v := intLiftMoveValue P.combinedMatrix P.g P.combinedLower P.combinedUpper P.combinedObj
      (Sum.elim x y) (Sum.inl i)
    IsBreakthroughMove P x (coordUpdate x i v) y y := by
  dsimp only
  refine ⟨(isMILPFeasible_and_obj_le_of_intLiftMove P hfeas i).1, ?_⟩
  have hlt := dotProduct_coordUpdate_intLiftMoveValue_lt P.combinedMatrix P.g P.combinedLower
    P.combinedUpper P.combinedObj (Sum.elim x y) (Sum.inl i) himp
  rw [← sum_elim_coordUpdate_inl] at hlt
  simpa only [MixedIntegerLinearProgram.combinedObj_dotProduct_elim] using hlt

end MILPLiftBridge

end BreakthroughAndScoring

section HierarchicalScoring

/-- **Hierarchical two-level move score comparison.** Compares two-level `(primary, secondary)`
scores in `ℝ × ℝ` lexicographically: `s₁.1 < s₂.1` or `s₁.1 = s₂.1 ∧ s₁.2 ≤ s₂.2`. -/
def hierarchicalScoreLe (s₁ s₂ : ℝ × ℝ) : Prop :=
  Prod.Lex (· < ·) (· ≤ ·) s₁ s₂

lemma hierarchicalScoreLe_def (s₁ s₂ : ℝ × ℝ) :
    hierarchicalScoreLe s₁ s₂ = Prod.Lex (· < ·) (· ≤ ·) s₁ s₂ := rfl

@[simp, grind =]
lemma hierarchicalScoreLe_iff (s₁ s₂ : ℝ × ℝ) :
    hierarchicalScoreLe s₁ s₂ ↔ s₁.1 < s₂.1 ∨ s₁.1 = s₂.1 ∧ s₁.2 ≤ s₂.2 := Prod.lex_def

/-- Equivalence between `hierarchicalScoreLe s₁ s₂` and the lexicographic order
`toLex s₁ ≤ toLex s₂` on `ℝ ×ₗ ℝ`. -/
lemma hierarchicalScoreLe_iff_toLex_le (s₁ s₂ : ℝ × ℝ) :
    hierarchicalScoreLe s₁ s₂ ↔ toLex s₁ ≤ toLex s₂ := by
  rw [hierarchicalScoreLe_iff, Prod.Lex.toLex_le_toLex]

/-- Reflexivity of `hierarchicalScoreLe`. -/
theorem hierarchicalScoreLe_refl (s : ℝ × ℝ) : hierarchicalScoreLe s s :=
  (hierarchicalScoreLe_iff_toLex_le s s).mpr le_rfl

/-- Transitivity of `hierarchicalScoreLe`. -/
theorem hierarchicalScoreLe_trans {s₁ s₂ s₃ : ℝ × ℝ}
    (h₁₂ : hierarchicalScoreLe s₁ s₂) (h₂₃ : hierarchicalScoreLe s₂ s₃) :
    hierarchicalScoreLe s₁ s₃ :=
  (hierarchicalScoreLe_iff_toLex_le s₁ s₃).mpr
    (((hierarchicalScoreLe_iff_toLex_le s₁ s₂).mp h₁₂).trans
      ((hierarchicalScoreLe_iff_toLex_le s₂ s₃).mp h₂₃))

/-- Antisymmetry of `hierarchicalScoreLe`. -/
theorem hierarchicalScoreLe_antisymm {s₁ s₂ : ℝ × ℝ}
    (h₁₂ : hierarchicalScoreLe s₁ s₂) (h₂₁ : hierarchicalScoreLe s₂ s₁) : s₁ = s₂ :=
  congrArg ofLex (le_antisymm ((hierarchicalScoreLe_iff_toLex_le s₁ s₂).mp h₁₂)
    ((hierarchicalScoreLe_iff_toLex_le s₂ s₁).mp h₂₁))

/-- Totality of `hierarchicalScoreLe` on `ℝ × ℝ`. -/
theorem hierarchicalScoreLe_total (s₁ s₂ : ℝ × ℝ) :
    hierarchicalScoreLe s₁ s₂ ∨ hierarchicalScoreLe s₂ s₁ := by
  simpa only [hierarchicalScoreLe_iff_toLex_le] using le_total (toLex s₁) (toLex s₂)

/-- **Reduction kernel candidate selection.** Every nonempty finite set `S` of candidate moves
with two-level score `score : α → ℝ × ℝ` contains a maximum-scoring candidate. -/
theorem exists_max_hierarchicalScore {α : Type*} (S : Finset α) (hS : S.Nonempty)
    (score : α → ℝ × ℝ) :
    ∃ a ∈ S, ∀ b ∈ S, hierarchicalScoreLe (score b) (score a) := by
  obtain ⟨a, haS, hmax⟩ := Finset.exists_max_image S (fun x ↦ toLex (score x)) hS
  exact ⟨a, haS, fun b hbS ↦
    (hierarchicalScoreLe_iff_toLex_le (score b) (score a)).mpr (hmax b hbS)⟩

end HierarchicalScoring

/-! ### 3. Distance-2 bipartite neighborhood, sparse SpMM, and score invariance -/

section DistanceTwoNeighborhood

variable {κ ι : Type*}

/-- Two variable coordinates `i, j : ι` share a constraint in `M` when
`(M.colSupport i ∩ M.colSupport j).Nonempty`. -/
def SharesConstraint (M : Matrix κ ι ℝ) (i j : ι) : Prop :=
  (M.colSupport i ∩ M.colSupport j).Nonempty

lemma sharesConstraint_def (M : Matrix κ ι ℝ) (i j : ι) :
    SharesConstraint M i j = (M.colSupport i ∩ M.colSupport j).Nonempty := rfl

@[simp, grind =]
lemma sharesConstraint_iff {M : Matrix κ ι ℝ} {i j : ι} :
    SharesConstraint M i j ↔ ∃ k, M k i ≠ 0 ∧ M k j ≠ 0 := by
  simp only [sharesConstraint_def, Set.Nonempty, Set.mem_inter_iff, Matrix.mem_colSupport_iff]

/-- Symmetry of `SharesConstraint`: `SharesConstraint M i j` implies `SharesConstraint M j i`. -/
lemma SharesConstraint.symm {M : Matrix κ ι ℝ} {i j : ι} (h : SharesConstraint M i j) :
    SharesConstraint M j i := by
  rw [sharesConstraint_iff] at h ⊢
  obtain ⟨k, hki, hkj⟩ := h
  exact ⟨k, hkj, hki⟩

/-- Commutativity of `SharesConstraint` in its two variable arguments. -/
lemma sharesConstraint_comm (M : Matrix κ ι ℝ) (i j : ι) :
    SharesConstraint M i j ↔ SharesConstraint M j i :=
  ⟨SharesConstraint.symm, SharesConstraint.symm⟩

private lemma eq_zero_of_not_sharesConstraint {M : Matrix κ ι ℝ} {i j : ι}
    (hns : ¬ SharesConstraint M i j) {k : κ} (hkj : M k j ≠ 0) : M k i = 0 := by
  by_contra hki
  exact hns (sharesConstraint_iff.mpr ⟨k, hki, hkj⟩)

/-- **Distance-2 bipartite variable-neighborhood graph.** Distinct variables `i ≠ j` are adjacent
in `distTwoGraph M` iff they co-occur in at least one constraint row of `M`. -/
def distTwoGraph (M : Matrix κ ι ℝ) : SimpleGraph ι where
  Adj i j := i ≠ j ∧ SharesConstraint M i j
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := h.1 rfl

lemma distTwoGraph_def (M : Matrix κ ι ℝ) :
    distTwoGraph M =
      { Adj := fun i j ↦ i ≠ j ∧ SharesConstraint M i j
        symm := { symm := fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩ }
        loopless := { irrefl := fun _ h ↦ h.1 rfl } } := rfl

@[simp, grind =]
lemma distTwoGraph_adj (M : Matrix κ ι ℝ) (i j : ι) :
    (distTwoGraph M).Adj i j ↔ i ≠ j ∧ SharesConstraint M i j := Iff.rfl

/-- Explicit matrix-entry characterization of adjacency in `distTwoGraph M`: `i` and `j` are
adjacent if and only if `i ≠ j` and some row `k` has both `M k i ≠ 0` and `M k j ≠ 0`. -/
theorem distTwoGraph_adj_iff (M : Matrix κ ι ℝ) (i j : ι) :
    (distTwoGraph M).Adj i j ↔ i ≠ j ∧ ∃ k, M k i ≠ 0 ∧ M k j ≠ 0 := by
  simp only [distTwoGraph_adj, sharesConstraint_iff]

/-- Distinct coordinates `j ≠ i` that are not adjacent in `distTwoGraph M` do not share any
constraint in `M`. -/
lemma not_sharesConstraint_of_ne_of_not_adj {M : Matrix κ ι ℝ} {i j : ι}
    (hne : j ≠ i) (hnadj : ¬ (distTwoGraph M).Adj i j) :
    ¬ SharesConstraint M i j :=
  fun h ↦ hnadj ((distTwoGraph_adj M i j).mpr ⟨hne.symm, h⟩)

section SparseSpMM

variable [Fintype κ]

/-- **Sparse SpMM characterization.** Over finite rows `κ`, `SharesConstraint M i j` holds iff
`0 < ((M.map abs)ᵀ * M.map abs) i j`. -/
theorem sharesConstraint_iff_pos_transpose_mul_abs (M : Matrix κ ι ℝ) (i j : ι) :
    SharesConstraint M i j ↔ 0 < ((M.map abs)ᵀ * M.map abs) i j := by
  rw [sharesConstraint_iff]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply]
  have hnonneg : ∀ k ∈ (Finset.univ : Finset κ), 0 ≤ |M k i| * |M k j| :=
    fun k _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)
  constructor
  · rintro ⟨k, hki, hkj⟩
    exact Finset.sum_pos' hnonneg
      ⟨k, Finset.mem_univ k, mul_pos (abs_pos.mpr hki) (abs_pos.mpr hkj)⟩
  · intro hpos
    obtain ⟨k, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
    exact ⟨k, fun hi ↦ hne (by simp [hi]), fun hj ↦ hne (by simp [hj])⟩

/-- **Sparse SpMM characterization of `distTwoGraph M`.** Distinct variables `i ≠ j` are adjacent
in `distTwoGraph M` iff `0 < ((M.map abs)ᵀ * M.map abs) i j`. -/
theorem distTwoGraph_adj_iff_pos_transpose_mul_abs (M : Matrix κ ι ℝ) (i j : ι) :
    (distTwoGraph M).Adj i j ↔ i ≠ j ∧ 0 < ((M.map abs)ᵀ * M.map abs) i j := by
  rw [distTwoGraph_adj, sharesConstraint_iff_pos_transpose_mul_abs]

/-- Relating `(M.map abs)ᵀ * M.map abs` to `Matrix.normalMatrix` with unit weights `1 : κ → ℝ`. -/
theorem normalMatrix_abs_transpose_one_eq [DecidableEq κ] (M : Matrix κ ι ℝ) :
    (M.map abs)ᵀ.normalMatrix (1 : κ → ℝ) = (M.map abs)ᵀ * M.map abs := by
  ext i j; simp [Matrix.normalMatrix_apply, Matrix.mul_apply]

/-- **Normal-equations support-pattern characterization.** Variables `i` and `j` share a constraint
in `M` iff `(i, j)` lies in `((M.map abs)ᵀ.normalMatrix 1).supportPattern`. -/
theorem sharesConstraint_iff_mem_supportPattern_normalMatrix [DecidableEq κ]
    (M : Matrix κ ι ℝ) (i j : ι) :
    SharesConstraint M i j ↔
      (i, j) ∈ ((M.map abs)ᵀ.normalMatrix (1 : κ → ℝ)).supportPattern := by
  have h1 : ∀ k : κ, 0 < (1 : κ → ℝ) k := fun _ ↦ zero_lt_one
  have hA : ∀ r c, 0 ≤ (M.map abs)ᵀ r c := fun _ _ ↦ abs_nonneg _
  rw [Matrix.supportPattern_normalMatrix_eq_iUnion h1 hA, Set.mem_iUnion]
  simp only [Set.mem_prod, Matrix.colSupport_transpose, Matrix.mem_rowSupport_iff,
    Matrix.map_apply, ne_eq, abs_eq_zero, sharesConstraint_iff]

end SparseSpMM

section EdgeCountAndTightness

/-- **$O(N^2)$ edge bound (binomial form).** On finite `ι`, `distTwoGraph M` has at most
`(Fintype.card ι).choose 2` edges. -/
theorem card_edgeFinset_distTwoGraph_le_choose_two [Fintype ι]
    (M : Matrix κ ι ℝ) [DecidableRel (distTwoGraph M).Adj] :
    (distTwoGraph M).edgeFinset.card ≤ (Fintype.card ι).choose 2 :=
  (distTwoGraph M).card_edgeFinset_le_card_choose_two

/-- **$O(N^2)$ quadratic edge bound.** On finite `ι`, `distTwoGraph M` has at most
`Fintype.card ι ^ 2` edges. -/
theorem card_edgeFinset_distTwoGraph_le_sq [Fintype ι]
    (M : Matrix κ ι ℝ) [DecidableRel (distTwoGraph M).Adj] :
    (distTwoGraph M).edgeFinset.card ≤ Fintype.card ι ^ 2 := by
  calc
    (distTwoGraph M).edgeFinset.card ≤ (Fintype.card ι).choose 2 :=
      card_edgeFinset_distTwoGraph_le_choose_two M
    _ = Fintype.card ι * (Fintype.card ι - 1) / 2 := Nat.choose_two_right _
    _ ≤ Fintype.card ι * (Fintype.card ι - 1) := Nat.div_le_self _ 2
    _ ≤ Fintype.card ι * Fintype.card ι := Nat.mul_le_mul_left _ (Nat.sub_le _ 1)
    _ = Fintype.card ι ^ 2 := (sq _).symm

/-- **Single-dense-row completeness.** If `M` has a completely nonzero row `k₀`, then
`distTwoGraph M = ⊤`. -/
theorem distTwoGraph_eq_top_of_dense_row {M : Matrix κ ι ℝ} {k₀ : κ}
    (hk₀ : ∀ i, M k₀ i ≠ 0) : distTwoGraph M = ⊤ := by
  ext i j
  simp only [distTwoGraph_adj, SimpleGraph.top_adj, sharesConstraint_iff]
  exact ⟨fun h ↦ h.1, fun hij ↦ ⟨hij, k₀, hk₀ i, hk₀ j⟩⟩

/-- **Single-dense-row quadratic tightness.** If `M` has a completely nonzero row `k₀`, then
`(distTwoGraph M).edgeFinset.card = Fintype.card ι * (Fintype.card ι - 1) / 2`. -/
theorem card_edgeFinset_distTwoGraph_eq_of_dense_row [Fintype ι]
    {M : Matrix κ ι ℝ} {k₀ : κ} (hk₀ : ∀ i, M k₀ i ≠ 0)
    [DecidableRel (distTwoGraph M).Adj] :
    (distTwoGraph M).edgeFinset.card = Fintype.card ι * (Fintype.card ι - 1) / 2 := by
  classical
  have htop : distTwoGraph M = ⊤ := distTwoGraph_eq_top_of_dense_row hk₀
  have hcard :
      (distTwoGraph M).edgeFinset.card = (⊤ : SimpleGraph ι).edgeFinset.card := by
    rw [SimpleGraph.edgeFinset_card, SimpleGraph.edgeFinset_card]
    exact Fintype.card_eq.mpr
      ⟨⟨fun e ↦ ⟨e.1, htop ▸ e.2⟩, fun e ↦ ⟨e.1, htop.symm ▸ e.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩⟩
  rw [hcard, SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Nat.choose_two_right]

/-- Under a single dense row `k₀` of `M`, `(M.map abs)ᵀ.normalMatrix 1` has `Fintype.card ι ^ 2`
nonzero entries. -/
theorem nnz_normalMatrix_abs_eq_card_sq_of_dense_row [Fintype κ] [DecidableEq κ] [Fintype ι]
    {M : Matrix κ ι ℝ} {k₀ : κ} (hk₀ : ∀ i, M k₀ i ≠ 0) :
    ((M.map abs)ᵀ.normalMatrix (1 : κ → ℝ)).nnz = Fintype.card ι ^ 2 :=
  Matrix.nnz_normalMatrix_eq_card_sq_of_forall_ne_zero (A := (M.map abs)ᵀ) (d := 1) (j₀ := k₀)
    (fun _ ↦ zero_lt_one) (fun _ _ ↦ abs_nonneg _)
    (fun i ↦ by simpa [Matrix.transpose_apply, Matrix.map_apply] using hk₀ i)

end EdgeCountAndTightness

section NeighborhoodInvariance

variable [Fintype ι]

/-- **Invariance 1: Constraint LHS invariance on `M.colSupport j`.** If `¬ SharesConstraint M i j`,
updating `i` leaves `(M *ᵥ z) k` unchanged for every `k ∈ M.colSupport j`. -/
theorem mulVec_coordUpdate_eq_of_not_sharesConstraint {M : Matrix κ ι ℝ} {i j : ι}
    (hns : ¬ SharesConstraint M i j) (z : ι → ℝ) (vᵢ : ℝ) {k : κ} (hk : k ∈ M.colSupport j) :
    (M *ᵥ coordUpdate z i vᵢ) k = (M *ᵥ z) k := by
  rw [Matrix.mem_colSupport_iff] at hk
  exact mulVec_coordUpdate_eq_self_of_eq_zero (eq_zero_of_not_sharesConstraint hns hk) vᵢ

/-- **Invariance 2a: MTM delta invariance outside the distance-2 neighborhood.** -/
theorem mtmDelta_coordUpdate_eq_of_not_sharesConstraint {M : Matrix κ ι ℝ} (g : κ → ℝ) {i j : ι}
    (hns : ¬ SharesConstraint M i j) (z : ι → ℝ) (vᵢ : ℝ) {k : κ} (hk : k ∈ M.colSupport j) :
    mtmDelta M g (coordUpdate z i vᵢ) k j = mtmDelta M g z k j := by
  rw [mtmDelta_apply, mtmDelta_apply, mulVec_coordUpdate_eq_of_not_sharesConstraint hns z vᵢ hk]

/-- **Invariance 2b: MTM real target invariance outside the distance-2 neighborhood.** -/
theorem mtmTarget_coordUpdate_eq_of_not_sharesConstraint {M : Matrix κ ι ℝ} (g : κ → ℝ) {i j : ι}
    (hne : j ≠ i) (hns : ¬ SharesConstraint M i j) (z : ι → ℝ) (vᵢ : ℝ) {k : κ}
    (hk : k ∈ M.colSupport j) :
    mtmTarget M g (coordUpdate z i vᵢ) k j = mtmTarget M g z k j := by
  rw [mtmTarget_apply, mtmTarget_apply, coordUpdate_of_ne z hne vᵢ,
    mtmDelta_coordUpdate_eq_of_not_sharesConstraint g hns z vᵢ hk]

/-- **Invariance 2c: Integer MTM target invariance outside the distance-2 neighborhood.** -/
theorem intMtmTarget_coordUpdate_eq_of_not_sharesConstraint {M : Matrix κ ι ℝ} (g : κ → ℝ)
    {i j : ι} (hne : j ≠ i) (hns : ¬ SharesConstraint M i j) (z : ι → ℝ) (vᵢ : ℝ) {k : κ}
    (hk : k ∈ M.colSupport j) :
    intMtmTarget M g (coordUpdate z i vᵢ) k j = intMtmTarget M g z k j := by
  rw [intMtmTarget_apply, intMtmTarget_apply,
    mtmTarget_coordUpdate_eq_of_not_sharesConstraint g hne hns z vᵢ hk]

/-- **Invariance 3: Weighted-violation-delta invariance outside the distance-2 neighborhood.**
For `j ≠ i` with `¬ SharesConstraint M i j`, any candidate `vⱼ : ℝ`, and any weight vector `w`,
the weighted-violation delta of moving `j` to `vⱼ` is invariant under updating `i` to `vᵢ`. -/
theorem weightedViolation_coordUpdate_sub_eq_of_not_sharesConstraint [Fintype κ]
    {M : Matrix κ ι ℝ} (g w : κ → ℝ) {i j : ι} (hne : j ≠ i) (hns : ¬ SharesConstraint M i j)
    (z : ι → ℝ) (vᵢ vⱼ : ℝ) :
    weightedViolation M g w (coordUpdate (coordUpdate z i vᵢ) j vⱼ) -
        weightedViolation M g w (coordUpdate z i vᵢ) =
      weightedViolation M g w (coordUpdate z j vⱼ) - weightedViolation M g w z := by
  simp only [weightedViolation_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hkj : M k j = 0
  · rw [constraintViolation_coordUpdate_of_eq_zero g hkj vⱼ,
      constraintViolation_coordUpdate_of_eq_zero g hkj vⱼ, sub_self, sub_self]
  · have hki : M k i = 0 := eq_zero_of_not_sharesConstraint hns hkj
    rw [coordUpdate_comm z hne.symm vᵢ vⱼ,
      constraintViolation_coordUpdate_of_eq_zero g hki vᵢ,
      constraintViolation_coordUpdate_of_eq_zero g hki vᵢ]

/-- Lift Move lower endpoint invariance outside the distance-2 neighborhood. -/
theorem liftLower_coordUpdate_eq_of_not_sharesConstraint [Fintype κ] {M : Matrix κ ι ℝ}
    (g : κ → ℝ) (l : ι → ℝ) {i j : ι} (hne : j ≠ i) (hns : ¬ SharesConstraint M i j)
    (z : ι → ℝ) (vᵢ : ℝ) :
    liftLower M g l (coordUpdate z i vᵢ) j = liftLower M g l z j := by
  simp only [liftLower_apply]
  split_ifs with h
  · congr 1
    refine Finset.sup'_congr h rfl fun k hk ↦ ?_
    have hkj : M k j ≠ 0 := (Finset.mem_filter.mp hk).2.ne
    have hki : M k i = 0 := eq_zero_of_not_sharesConstraint hns hkj
    rw [coordUpdate_of_ne z hne vᵢ, mulVec_coordUpdate_eq_self_of_eq_zero hki vᵢ]
  · rfl

/-- Lift Move upper endpoint invariance outside the distance-2 neighborhood. -/
theorem liftUpper_coordUpdate_eq_of_not_sharesConstraint [Fintype κ] {M : Matrix κ ι ℝ}
    (g : κ → ℝ) (u : ι → ℝ) {i j : ι} (hne : j ≠ i) (hns : ¬ SharesConstraint M i j)
    (z : ι → ℝ) (vᵢ : ℝ) :
    liftUpper M g u (coordUpdate z i vᵢ) j = liftUpper M g u z j := by
  simp only [liftUpper_apply]
  split_ifs with h
  · congr 1
    refine Finset.inf'_congr h rfl fun k hk ↦ ?_
    have hkj : M k j ≠ 0 := (Finset.mem_filter.mp hk).2.ne'
    have hki : M k i = 0 := eq_zero_of_not_sharesConstraint hns hkj
    rw [coordUpdate_of_ne z hne vᵢ, mulVec_coordUpdate_eq_self_of_eq_zero hki vᵢ]
  · rfl

/-- Graph-adjacency form of constraint LHS invariance outside `distTwoGraph M`. -/
theorem mulVec_coordUpdate_eq_of_not_adj {M : Matrix κ ι ℝ} {i j : ι}
    (hne : j ≠ i) (hnadj : ¬ (distTwoGraph M).Adj i j) (z : ι → ℝ) (vᵢ : ℝ) {k : κ}
    (hk : k ∈ M.colSupport j) :
    (M *ᵥ coordUpdate z i vᵢ) k = (M *ᵥ z) k :=
  mulVec_coordUpdate_eq_of_not_sharesConstraint
    (not_sharesConstraint_of_ne_of_not_adj hne hnadj) z vᵢ hk

/-- Graph-adjacency form of integer MTM target invariance outside `distTwoGraph M`. -/
theorem intMtmTarget_coordUpdate_eq_of_not_adj {M : Matrix κ ι ℝ} (g : κ → ℝ) {i j : ι}
    (hne : j ≠ i) (hnadj : ¬ (distTwoGraph M).Adj i j) (z : ι → ℝ) (vᵢ : ℝ) {k : κ}
    (hk : k ∈ M.colSupport j) :
    intMtmTarget M g (coordUpdate z i vᵢ) k j = intMtmTarget M g z k j :=
  intMtmTarget_coordUpdate_eq_of_not_sharesConstraint g hne
    (not_sharesConstraint_of_ne_of_not_adj hne hnadj) z vᵢ hk

/-- Graph-adjacency form of weighted-violation-delta invariance outside `distTwoGraph M`. -/
theorem weightedViolation_coordUpdate_sub_eq_of_not_adj [Fintype κ] {M : Matrix κ ι ℝ}
    (g w : κ → ℝ) {i j : ι} (hne : j ≠ i) (hnadj : ¬ (distTwoGraph M).Adj i j)
    (z : ι → ℝ) (vᵢ vⱼ : ℝ) :
    weightedViolation M g w (coordUpdate (coordUpdate z i vᵢ) j vⱼ) -
        weightedViolation M g w (coordUpdate z i vᵢ) =
      weightedViolation M g w (coordUpdate z j vⱼ) - weightedViolation M g w z :=
  weightedViolation_coordUpdate_sub_eq_of_not_sharesConstraint g w hne
    (not_sharesConstraint_of_ne_of_not_adj hne hnadj) z vᵢ vⱼ

end NeighborhoodInvariance

end DistanceTwoNeighborhood

/-! ### 4. Prefix-sum warp chunking for matrix nonzeros -/

section WarpChunking

variable {κ ι : Type*}

/-- Number of 32-element CUDA warps `⌈M.nnz / 32⌉ = (M.nnz + 31) / 32` for `M.nnz` nonzeros. -/
noncomputable def warpCount (M : Matrix κ ι ℝ) : ℕ :=
  (M.nnz + 31) / 32

lemma warpCount_def : warpCount = fun (M : Matrix κ ι ℝ) ↦ (M.nnz + 31) / 32 := rfl

@[simp, grind =]
lemma warpCount_apply (M : Matrix κ ι ℝ) : warpCount M = (M.nnz + 31) / 32 := rfl

/-- Contiguous index chunk `[32 * w, min M.nnz (32 * (w + 1)))` assigned to warp `w`. -/
noncomputable def warpChunk (M : Matrix κ ι ℝ) (w : ℕ) : Finset ℕ :=
  Finset.Ico (32 * w) (min M.nnz (32 * (w + 1)))

lemma warpChunk_def (M : Matrix κ ι ℝ) (w : ℕ) :
    warpChunk M w = Finset.Ico (32 * w) (min M.nnz (32 * (w + 1))) := rfl

@[simp, grind =]
lemma mem_warpChunk_iff {M : Matrix κ ι ℝ} {w x : ℕ} :
    x ∈ warpChunk M w ↔ 32 * w ≤ x ∧ x < M.nnz ∧ x < 32 * (w + 1) := by
  simp only [warpChunk_def, Finset.mem_Ico, lt_min_iff]

/-- **Tight warp-coverage bounds.** `M.nnz ≤ 32 * warpCount M < M.nnz + 32`. -/
theorem warpCount_bounds (M : Matrix κ ι ℝ) :
    M.nnz ≤ 32 * warpCount M ∧ 32 * warpCount M < M.nnz + 32 := by
  rw [warpCount_apply]
  have hdiv := Nat.div_add_mod (M.nnz + 31) 32
  have hmod := Nat.mod_lt (M.nnz + 31) (by decide : 0 < 32)
  omega

/-- Minimality characterization of `warpCount M`: `warpCount M ≤ q ↔ M.nnz ≤ 32 * q`. -/
theorem warpCount_le_iff (M : Matrix κ ι ℝ) (q : ℕ) :
    warpCount M ≤ q ↔ M.nnz ≤ 32 * q := by
  obtain ⟨hle, hlt⟩ := warpCount_bounds M
  refine ⟨fun hq ↦ hle.trans (Nat.mul_le_mul_left 32 hq), fun hq ↦ ?_⟩
  by_contra hlt_q
  have hmul : 32 * q + 32 ≤ 32 * warpCount M := by
    calc 32 * q + 32 = 32 * (q + 1) := by ring
      _ ≤ 32 * warpCount M := Nat.mul_le_mul_left 32 (by omega)
  omega

/-- Every warp chunk contains at most `32` nonzero indices. -/
theorem warpChunk_card_le (M : Matrix κ ι ℝ) (w : ℕ) : (warpChunk M w).card ≤ 32 := by
  rw [warpChunk_def, Nat.card_Ico]
  have hmin : min M.nnz (32 * (w + 1)) ≤ 32 * (w + 1) := min_le_right _ _
  omega

/-- Distinct warp chunks are pairwise disjoint. -/
theorem warpChunk_pairwiseDisjoint (M : Matrix κ ι ℝ) :
    Set.PairwiseDisjoint (Finset.range (warpCount M) : Set ℕ) (warpChunk M) := by
  intro w₁ _ w₂ _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  simp only [mem_warpChunk_iff] at hx₁ hx₂
  rcases lt_or_gt_of_ne hne with hlt | hlt <;> omega

/-- **Exact prefix-sum warp partition.** The union of `warpChunk M w` over
`w ∈ Finset.range (warpCount M)` equals `Finset.range M.nnz`. -/
theorem biUnion_warpChunk_eq_range (M : Matrix κ ι ℝ) :
    (Finset.range (warpCount M)).biUnion (warpChunk M) = Finset.range M.nnz := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_range, mem_warpChunk_iff]
  refine ⟨fun ⟨_, _, _, hxN, _⟩ ↦ hxN, fun hxN ↦ ?_⟩
  obtain ⟨hle, _⟩ := warpCount_bounds M
  have hdiv := Nat.div_add_mod x 32
  have hmod := Nat.mod_lt x (by decide : 0 < 32)
  refine ⟨x / 32, Nat.lt_of_mul_lt_mul_left (by omega : 32 * (x / 32) < 32 * warpCount M),
    by omega, hxN, by omega⟩

/-- Every warp chunk indexed by `w < warpCount M` is nonempty. -/
theorem warpChunk_nonempty_of_lt (M : Matrix κ ι ℝ) {w : ℕ} (hw : w < warpCount M) :
    (warpChunk M w).Nonempty := by
  refine ⟨32 * w, ?_⟩
  rw [mem_warpChunk_iff]
  have hlt : 32 * w < M.nnz := by
    by_contra hle
    push Not at hle
    exact (not_le_of_gt hw) ((warpCount_le_iff M w).mpr hle)
  exact ⟨le_rfl, hlt, by omega⟩

end WarpChunking

/-! ### 5. Concrete non-vacuity witnesses on `benchmarkMILP` -/

section BenchmarkWitnesses

private lemma benchmarkMILP_A_val :
    benchmarkMILP.A 0 0 = 2 ∧ benchmarkMILP.A 0 1 = 2 ∧ benchmarkMILP.A 0 2 = 1 ∧
      benchmarkMILP.A 1 0 = -2 ∧ benchmarkMILP.A 1 1 = 1 ∧ benchmarkMILP.A 1 2 = 2 ∧
      benchmarkMILP.A 2 0 = 0 ∧ benchmarkMILP.A 2 1 = 0 ∧ benchmarkMILP.A 2 2 = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma benchmarkMILP_B_val :
    benchmarkMILP.B 0 0 = -1 ∧ benchmarkMILP.B 0 1 = 0 ∧
      benchmarkMILP.B 1 0 = 0 ∧ benchmarkMILP.B 1 1 = 0 ∧
      benchmarkMILP.B 2 0 = 0 ∧ benchmarkMILP.B 2 1 = 1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma benchmarkMILP_bounds_val :
    benchmarkMILP.c 0 = -3 ∧ benchmarkMILP.c 1 = -4 ∧ benchmarkMILP.c 2 = -1 ∧
      benchmarkMILP.d 0 = 3 ∧ benchmarkMILP.d 1 = 1 ∧
      benchmarkMILP.g 0 = 5 ∧ benchmarkMILP.g 1 = 5 ∧ benchmarkMILP.g 2 = 2 ∧
      benchmarkMILP.lInt 0 = 0 ∧ benchmarkMILP.uInt 0 = 1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- On `benchmarkMILP.combinedMatrix`, integer variables `x₀` (`Sum.inl 0`) and `x₁`
(`Sum.inl 1`) are distance-2 neighbors. -/
theorem benchmarkMILP_distTwoGraph_adj_inl0_inl1 :
    (distTwoGraph benchmarkMILP.combinedMatrix).Adj (Sum.inl 0) (Sum.inl 1) := by
  rw [distTwoGraph_adj_iff]
  refine ⟨by decide, 0, ?_, ?_⟩
  · rw [MixedIntegerLinearProgram.combinedMatrix_inl, benchmarkMILP_A_val.1]; norm_num
  · rw [MixedIntegerLinearProgram.combinedMatrix_inl, benchmarkMILP_A_val.2.1]; norm_num

/-- On `benchmarkMILP.combinedMatrix`, integer variable `x₀` (`Sum.inl 0`) and continuous
variable `y₁` (`Sum.inr 1`) are NOT distance-2 neighbors. -/
theorem benchmarkMILP_not_distTwoGraph_adj_inl0_inr1 :
    ¬ (distTwoGraph benchmarkMILP.combinedMatrix).Adj (Sum.inl 0) (Sum.inr 1) := by
  rw [distTwoGraph_adj_iff]
  rintro ⟨_, k, h0, h1⟩
  fin_cases k <;> dsimp at h0 h1
  · exact h1 benchmarkMILP_B_val.2.1
  · exact h1 benchmarkMILP_B_val.2.2.2.1
  · exact h0 benchmarkMILP_A_val.2.2.2.2.2.2.1

/-- Instantiation of weighted-violation-delta invariance on `benchmarkMILP`: updating `x₀`
(`Sum.inl 0`) leaves the weighted-violation delta of moving `y₁` (`Sum.inr 1`) invariant. -/
theorem benchmarkMILP_invariance_inl0_inr1 (z : Fin 3 ⊕ Fin 2 → ℝ) (w : Fin 3 → ℝ)
    (v₀ v₁ : ℝ) :
    weightedViolation benchmarkMILP.combinedMatrix benchmarkMILP.g w
        (coordUpdate (coordUpdate z (Sum.inl 0) v₀) (Sum.inr 1) v₁) -
      weightedViolation benchmarkMILP.combinedMatrix benchmarkMILP.g w
        (coordUpdate z (Sum.inl 0) v₀) =
      weightedViolation benchmarkMILP.combinedMatrix benchmarkMILP.g w
          (coordUpdate z (Sum.inr 1) v₁) -
        weightedViolation benchmarkMILP.combinedMatrix benchmarkMILP.g w z :=
  weightedViolation_coordUpdate_sub_eq_of_not_adj benchmarkMILP.g w
    (by decide) benchmarkMILP_not_distTwoGraph_adj_inl0_inr1 z v₀ v₁

/-- Instantiation of MTM target invariance on `benchmarkMILP`: updating `x₀` leaves the MTM
target for `y₁` on row `2` invariant. -/
theorem benchmarkMILP_mtmTarget_invariance_inl0_inr1 (z : Fin 3 ⊕ Fin 2 → ℝ) (v₀ : ℝ) :
    mtmTarget benchmarkMILP.combinedMatrix benchmarkMILP.g
        (coordUpdate z (Sum.inl 0) v₀) 2 (Sum.inr 1) =
      mtmTarget benchmarkMILP.combinedMatrix benchmarkMILP.g z 2 (Sum.inr 1) := by
  refine mtmTarget_coordUpdate_eq_of_not_sharesConstraint benchmarkMILP.g (by decide) ?_ z v₀ ?_
  · exact not_sharesConstraint_of_ne_of_not_adj (by decide)
      benchmarkMILP_not_distTwoGraph_adj_inl0_inr1
  · rw [Matrix.mem_colSupport_iff, MixedIntegerLinearProgram.combinedMatrix_inr,
      benchmarkMILP_B_val.2.2.2.2.2]
    norm_num

/-- Concrete integer MTM repair witness on `benchmarkMILP`: at `(![1, 2, 1], ![0, 0])`, row `0`
has violation `2`, and `intMtmTarget` on row `0` at `x₁` produces `1`, clearing row `0`. -/
theorem benchmarkMILP_mtm_witness :
    let z := Sum.elim (![1, 2, 1] : Fin 3 → ℝ) (![0, 0] : Fin 2 → ℝ)
    constraintViolation benchmarkMILP.combinedMatrix benchmarkMILP.g z 0 = 2 ∧
      intMtmTarget benchmarkMILP.combinedMatrix benchmarkMILP.g z 0 (Sum.inl 1) = 1 ∧
      constraintViolation benchmarkMILP.combinedMatrix benchmarkMILP.g
        (coordUpdate z (Sum.inl 1) 1) 0 = 0 := by
  have hLHS :
      (benchmarkMILP.combinedMatrix *ᵥ Sum.elim (![1, 2, 1] : Fin 3 → ℝ) ![0, 0]) 0 = 7 := by
    rw [MixedIntegerLinearProgram.combinedMatrix_mulVec_elim,
      MixedIntegerLinearProgram.constraintLHS_apply]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [benchmarkMILP_A_val.1, benchmarkMILP_A_val.2.1, benchmarkMILP_A_val.2.2.1,
      benchmarkMILP_B_val.1, benchmarkMILP_B_val.2.1]
    norm_num
  have hM01 : benchmarkMILP.combinedMatrix 0 (Sum.inl 1) = 2 := by
    rw [MixedIntegerLinearProgram.combinedMatrix_inl, benchmarkMILP_A_val.2.1]
  have hz1 : Sum.elim (![1, 2, 1] : Fin 3 → ℝ) ![0, 0] (Sum.inl 1) = 2 := by simp
  refine ⟨?_, ?_, ?_⟩
  · rw [constraintViolation_apply, hLHS, benchmarkMILP_bounds_val.2.2.2.2.2.1]; norm_num
  · rw [intMtmTarget_apply, mtmTarget_apply, mtmDelta_apply, hLHS, hM01, hz1,
      benchmarkMILP_bounds_val.2.2.2.2.2.1]
    norm_num
  · have hstep := mulVec_coordUpdate_apply benchmarkMILP.combinedMatrix
      (Sum.elim (![1, 2, 1] : Fin 3 → ℝ) ![0, 0]) (Sum.inl 1) 1 0
    rw [constraintViolation_apply, hstep, hLHS, hM01, hz1, benchmarkMILP_bounds_val.2.2.2.2.2.1]
    norm_num

/-- Concrete Lift and Breakthrough Move witness on `benchmarkMILP`: starting from feasible
`(0, 0)` (objective `0`), the integer Lift Move on `x₀` computes `1`, yields `coordUpdate 0 0 1`,
preserves MILP feasibility, improves objective to `-3`, and forms an `IsBreakthroughMove`. -/
theorem benchmarkMILP_liftMove_witness :
    let v := intLiftMoveValue benchmarkMILP.combinedMatrix benchmarkMILP.g
      benchmarkMILP.combinedLower benchmarkMILP.combinedUpper benchmarkMILP.combinedObj
      (Sum.elim (0 : Fin 3 → ℝ) (0 : Fin 2 → ℝ)) (Sum.inl 0)
    v = 1 ∧
      benchmarkMILP.IsMILPFeasible (coordUpdate 0 0 v) 0 ∧
      benchmarkMILP.obj (coordUpdate 0 0 v) 0 = -3 ∧
      IsBreakthroughMove benchmarkMILP 0 (coordUpdate 0 0 v) 0 0 := by
  dsimp only
  have hzero : (benchmarkMILP.combinedMatrix *ᵥ Sum.elim (0 : Fin 3 → ℝ) 0) = 0 := by
    ext k; simp
  have hobj0 : benchmarkMILP.combinedObj (Sum.inl 0) = -3 := by
    rw [MixedIntegerLinearProgram.combinedObj_inl, benchmarkMILP_bounds_val.1]
  have hu0 : benchmarkMILP.combinedUpper (Sum.inl 0) = 1 := by
    rw [MixedIntegerLinearProgram.combinedUpper_inl, benchmarkMILP_bounds_val.2.2.2.2.2.2.2.2.2]
  have hfilter :
      Finset.univ.filter (fun k : Fin 3 ↦ 0 < benchmarkMILP.combinedMatrix k (Sum.inl 0)) =
        {0} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rw [MixedIntegerLinearProgram.combinedMatrix_inl]
    fin_cases k <;> dsimp
    · simp [benchmarkMILP_A_val.1]
    · simp [benchmarkMILP_A_val.2.2.2.1]
    · simp [benchmarkMILP_A_val.2.2.2.2.2.2.1]
  have hv :
      intLiftMoveValue benchmarkMILP.combinedMatrix benchmarkMILP.g
        benchmarkMILP.combinedLower benchmarkMILP.combinedUpper benchmarkMILP.combinedObj
        (Sum.elim (0 : Fin 3 → ℝ) 0) (Sum.inl 0) = 1 := by
    rw [intLiftMoveValue_apply]
    split_ifs with h1 h2
    · linarith
    · rw [liftUpper_apply]
      split_ifs with hne
      · have hM00 : benchmarkMILP.combinedMatrix 0 (Sum.inl 0) = 2 := by
          rw [MixedIntegerLinearProgram.combinedMatrix_inl, benchmarkMILP_A_val.1]
        simp only [hfilter, Finset.inf'_singleton, hu0, hzero, Pi.zero_apply, Sum.elim_inl,
          sub_zero, zero_add, hM00, benchmarkMILP_bounds_val.2.2.2.2.2.1]
        norm_num
      · exact False.elim (hne (by rw [hfilter]; exact Finset.singleton_nonempty 0))
    · linarith
  have hbridge := isMILPFeasible_and_obj_le_of_intLiftMove benchmarkMILP
    benchmarkMILP_isMILPFeasible_zero 0
  have hfeas1 : benchmarkMILP.IsMILPFeasible (coordUpdate 0 0 1) 0 := by
    have hb := hbridge.1
    rwa [hv] at hb
  have hobj1 : benchmarkMILP.obj (coordUpdate 0 0 1) 0 = -3 := by
    rw [benchmarkMILP_obj_eq]
    rw [coordUpdate_same 0 0 1, coordUpdate_of_ne 0 (by decide) 1,
      coordUpdate_of_ne 0 (by decide) 1]
    norm_num
  rw [hv]
  refine ⟨rfl, hfeas1, hobj1, hfeas1, ?_⟩
  rw [hobj1, benchmarkMILP_obj_zero]
  norm_num

end BenchmarkWitnesses

end Optimization
