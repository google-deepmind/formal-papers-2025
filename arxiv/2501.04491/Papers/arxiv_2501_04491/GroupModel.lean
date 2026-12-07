module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanan Zhao, Qiaoli Dong, Yufei Zhao,
   Chunlin Wu, "A fast iterative thresholding and support-and-scale shrinking algorithm (fits3)
   for non-lipschitz group sparse optimization (i): the case of least-squares fidelity",
   arXiv:2501.04491v1, https://arxiv.org/abs/2501.04491. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.MeanInequalitiesPow

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Matrix Norms, Group Partitions, and Finite-Dimensional `ℓ_γ` (Quasi-)Norms

This module establishes the linear-algebraic and finite-dimensional `ℓ_γ` infrastructure for
non-overlapping group sparse least-squares optimization (`FITS³`):

1. **Spectral matrix norms and least-squares calculus**: `opNorm`, `gramOpNorm`, transpose adjoint
   identities, exact second-order quadratic expansion `half_norm_sub_sq_expand`, Fréchet
   differentiability `hasFDerivAt_leastSquares`, and smoothness `contDiff_leastSquares`.
2. **Non-overlapping group partitions**: `GroupPartition`, block restriction `restrictGroup`,
   product equivalence `blockEquiv`, orthogonal norm/inner-product decompositions, group-support
   projection `zeroOutside`, and canonical `singleton` and `uniform` partitions.
3. **Finite-dimensional `ℓ_γ` (quasi-)norms, norm comparisons, and supports**: `lpNorm`,
   `groupLpNorm`, `lpqQuasiNormRpow`, `groupSupport`, `coordSupport`, norm monotonicity
   `lpNorm_le_of_le`, and Hölder comparison `lpNorm_le_card_rpow_mul` / `normSuccConst`.

## Main declarations

* `Papers.arxiv_2501_04491.opNorm`, `Papers.arxiv_2501_04491.gramOpNorm`,
  `Papers.arxiv_2501_04491.inner_transpose_toEuclideanLin_left`,
  `Papers.arxiv_2501_04491.inner_transpose_toEuclideanLin_right`,
  `Papers.arxiv_2501_04491.half_norm_sub_sq_expand`,
  `Papers.arxiv_2501_04491.hasFDerivAt_leastSquares`,
  `Papers.arxiv_2501_04491.contDiff_leastSquares`.
* `Papers.arxiv_2501_04491.GroupPartition`,
  `Papers.arxiv_2501_04491.GroupPartition.restrictGroup`,
  `Papers.arxiv_2501_04491.GroupPartition.blockEquiv`,
  `Papers.arxiv_2501_04491.GroupPartition.zeroOutside`,
  `Papers.arxiv_2501_04491.GroupPartition.singleton`,
  `Papers.arxiv_2501_04491.GroupPartition.uniform`.
* `Papers.arxiv_2501_04491.lpNorm`, `Papers.arxiv_2501_04491.groupLpNorm`,
  `Papers.arxiv_2501_04491.lpqQuasiNormRpow`, `Papers.arxiv_2501_04491.groupSupport`,
  `Papers.arxiv_2501_04491.coordSupport`, `Papers.arxiv_2501_04491.lpNorm_le_of_le`,
  `Papers.arxiv_2501_04491.normSuccConst`,
  `Papers.arxiv_2501_04491.lpNorm_le_normSuccConst_mul`,
  `Papers.arxiv_2501_04491.lpNorm_le_const_mul_succ`,
  `Papers.arxiv_2501_04491.lpNorm_one_le_sqrt_mul_lpNorm_two`.

## Source correspondence

Anchored to `FITS3-group.tex` (`arXiv:2501.04491v1`, submitted
2025-01-08):

* Section 2 (`FITS3-group.tex`, lines 269–299; group partition `𝒢`, support sets `𝒮(x)`,
  `s(x_{g_i})`, and `ℓ_{p, q}` quasi-norm power): `GroupPartition`, `groupLpNorm`,
  `lpqQuasiNormRpow`, `groupSupport`, `coordSupport`.
* Lemma 1 (`FITS3-group.tex`, lines 416–421; Eq. (5)): `lpNorm_le_of_le`.
* Lemma 2 (`FITS3-group.tex`, lines 423–429; Eq. (6)): `normSuccConst`,
  `lpNorm_le_normSuccConst_mul`, `lpNorm_le_const_mul_succ`, `lpNorm_one_le_sqrt_mul_lpNorm_two`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology
open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2501_04491

/-! ### Matrix Operator Norms and Least-Squares Calculus -/

section MatrixNorms

variable {m n : ℕ}

/-- Spectral operator norm `‖A‖₂` of a real `m × n` matrix on `EuclideanSpace ℝ`. -/
def opNorm (A : Matrix (Fin m) (Fin n) ℝ) : ℝ := ‖A.toEuclideanLin.toContinuousLinearMap‖

/-- Spectral operator norm `‖Aᵀ A‖₂` of the Gram matrix `Aᵀ * A` on `EuclideanSpace ℝ (Fin n)`. -/
def gramOpNorm (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ‖(Aᵀ * A).toEuclideanLin.toContinuousLinearMap‖

/-- Definitional unfolding of `opNorm`. -/
theorem opNorm_def (A : Matrix (Fin m) (Fin n) ℝ) :
    opNorm A = ‖A.toEuclideanLin.toContinuousLinearMap‖ := by rfl

/-- Definitional unfolding of `gramOpNorm`. -/
theorem gramOpNorm_def (A : Matrix (Fin m) (Fin n) ℝ) :
    gramOpNorm A = ‖(Aᵀ * A).toEuclideanLin.toContinuousLinearMap‖ := by rfl

/-- Nonnegativity of `opNorm A`. -/
theorem opNorm_nonneg (A : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ opNorm A := norm_nonneg _

/-- Nonnegativity of `gramOpNorm A`. -/
theorem gramOpNorm_nonneg (A : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ gramOpNorm A := norm_nonneg _

/-- Operator norm bound `‖A x‖ ≤ opNorm A * ‖x‖` on `EuclideanSpace ℝ`. -/
theorem norm_toEuclideanLin_le (A : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖A.toEuclideanLin x‖ ≤ opNorm A * ‖x‖ :=
  A.toEuclideanLin.toContinuousLinearMap.le_opNorm x

private lemma transpose_toEuclideanLin_eq_adjoint (A : Matrix (Fin m) (Fin n) ℝ) :
    Aᵀ.toEuclideanLin.toContinuousLinearMap =
      A.toEuclideanLin.toContinuousLinearMap.adjoint := by
  have h1 : Aᵀ = A.conjTranspose := by ext i j; simp
  rw [h1, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  exact LinearMap.adjoint_toContinuousLinearMap A.toEuclideanLin

/-- Adjoint inner-product identity `⟪Aᵀ y, x⟫ = ⟪y, A x⟫` on `EuclideanSpace ℝ`. -/
theorem inner_transpose_toEuclideanLin_left (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    ⟪Aᵀ.toEuclideanLin y, x⟫ = ⟪y, A.toEuclideanLin x⟫ := by
  have h := ContinuousLinearMap.adjoint_inner_left A.toEuclideanLin.toContinuousLinearMap x y
  rwa [← transpose_toEuclideanLin_eq_adjoint] at h

/-- Adjoint inner-product identity `⟪x, Aᵀ y⟫ = ⟪A x, y⟫` on `EuclideanSpace ℝ`. -/
theorem inner_transpose_toEuclideanLin_right (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    ⟪x, Aᵀ.toEuclideanLin y⟫ = ⟪A.toEuclideanLin x, y⟫ := by
  rw [real_inner_comm, inner_transpose_toEuclideanLin_left, real_inner_comm]

/-- Invariance of the spectral operator norm under matrix transposition: `opNorm Aᵀ = opNorm A`. -/
@[simp, grind =]
theorem opNorm_transpose (A : Matrix (Fin m) (Fin n) ℝ) : opNorm Aᵀ = opNorm A := by
  rw [opNorm_def, transpose_toEuclideanLin_eq_adjoint, LinearIsometryEquiv.norm_map, opNorm_def]

/-- Operator norm bound `‖Aᵀ y‖ ≤ opNorm A * ‖y‖` for the transposed matrix. -/
theorem norm_transpose_toEuclideanLin_le (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) : ‖Aᵀ.toEuclideanLin y‖ ≤ opNorm A * ‖y‖ := by
  simpa only [opNorm_transpose] using norm_toEuclideanLin_le Aᵀ y

/-- Operator norm bound `‖(Aᵀ * A) x‖ ≤ gramOpNorm A * ‖x‖` for the Gram operator. -/
theorem norm_gram_toEuclideanLin_le (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ‖(Aᵀ * A).toEuclideanLin x‖ ≤ gramOpNorm A * ‖x‖ :=
  (Aᵀ * A).toEuclideanLin.toContinuousLinearMap.le_opNorm x

/-- Factorization `(Aᵀ * A).toEuclideanLin = Aᵀ.toEuclideanLin.comp A.toEuclideanLin`. -/
theorem gram_toEuclideanLin_eq_comp (A : Matrix (Fin m) (Fin n) ℝ) :
    (Aᵀ * A).toEuclideanLin = Aᵀ.toEuclideanLin.comp A.toEuclideanLin := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toEuclideanLin_eq_toLin_orthonormal,
    Matrix.toEuclideanLin_eq_toLin_orthonormal]
  exact Matrix.toLin_mul _ _ _ Aᵀ A

/-- Gram quadratic form identity `⟪x, (Aᵀ * A) x⟫ = ‖A x‖ ^ 2`. -/
theorem inner_gram_eq_norm_sq (A : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪x, (Aᵀ * A).toEuclideanLin x⟫ = ‖A.toEuclideanLin x‖ ^ 2 := by
  rw [gram_toEuclideanLin_eq_comp, LinearMap.comp_apply, inner_transpose_toEuclideanLin_right,
    real_inner_self_eq_norm_sq]

/-- Quadratic Gram norm bound `‖A x‖ ^ 2 ≤ gramOpNorm A * ‖x‖ ^ 2`. -/
theorem norm_toEuclideanLin_sq_le_gramOpNorm (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖A.toEuclideanLin x‖ ^ 2 ≤ gramOpNorm A * ‖x‖ ^ 2 := by
  calc
    ‖A.toEuclideanLin x‖ ^ 2 = ⟪x, (Aᵀ * A).toEuclideanLin x⟫ := (inner_gram_eq_norm_sq A x).symm
    _ ≤ ‖x‖ * ‖(Aᵀ * A).toEuclideanLin x‖ := real_inner_le_norm _ _
    _ ≤ ‖x‖ * (gramOpNorm A * ‖x‖) := by gcongr; exact norm_gram_toEuclideanLin_le A x
    _ = gramOpNorm A * ‖x‖ ^ 2 := by ring

/-- Exact C*-identity `gramOpNorm A = opNorm A ^ 2` relating the Gram and matrix operator norms. -/
theorem gramOpNorm_eq_opNorm_sq (A : Matrix (Fin m) (Fin n) ℝ) : gramOpNorm A = opNorm A ^ 2 := by
  have hcomp : (Aᵀ * A).toEuclideanLin.toContinuousLinearMap =
      A.toEuclideanLin.toContinuousLinearMap.adjoint.comp
        A.toEuclideanLin.toContinuousLinearMap := by
    apply ContinuousLinearMap.coe_injective; ext x : 1
    change (Aᵀ * A).toEuclideanLin x =
      (A.toEuclideanLin.toContinuousLinearMap.adjoint) (A.toEuclideanLin x)
    rw [← transpose_toEuclideanLin_eq_adjoint, gram_toEuclideanLin_eq_comp]; rfl
  rw [gramOpNorm_def, hcomp, ContinuousLinearMap.norm_adjoint_comp_self, sq, opNorm_def]

/-- Strict positivity of `opNorm A` for any nonzero matrix `A ≠ 0`. -/
theorem opNorm_pos_of_ne_zero {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0) : 0 < opNorm A := by
  rw [opNorm_def, norm_pos_iff]; intro h0; apply hA; apply Matrix.toEuclideanLin.injective
  ext x : 1; simpa using DFunLike.congr_fun h0 x

/-- Strict positivity of `gramOpNorm A` for any nonzero matrix `A ≠ 0`. -/
theorem gramOpNorm_pos_of_ne_zero {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0) :
    0 < gramOpNorm A := by
  rw [gramOpNorm_eq_opNorm_sq]; exact pow_pos (opNorm_pos_of_ne_zero hA) 2

/-- Exact second-order quadratic expansion of `(1 / 2) * ‖A x - b‖ ^ 2` around `z`. -/
theorem half_norm_sub_sq_expand (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x z : EuclideanSpace ℝ (Fin n)) :
    (1 / 2 : ℝ) * ‖A.toEuclideanLin x - b‖ ^ 2 =
      (1 / 2 : ℝ) * ‖A.toEuclideanLin z - b‖ ^ 2 +
        ⟪x - z, Aᵀ.toEuclideanLin (A.toEuclideanLin z - b)⟫ +
        (1 / 2 : ℝ) * ‖A.toEuclideanLin (x - z)‖ ^ 2 := by
  have hsplit : A.toEuclideanLin x - b =
      (A.toEuclideanLin z - b) + A.toEuclideanLin (x - z) := by rw [map_sub]; abel
  rw [hsplit, norm_add_sq_real, inner_transpose_toEuclideanLin_right, real_inner_comm]; ring

/-- Fréchet derivative of `u ↦ (1 / 2) * ‖A u - b‖ ^ 2` at `x`. -/
theorem hasFDerivAt_leastSquares (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun u ↦ (1 / 2 : ℝ) * ‖A.toEuclideanLin u - b‖ ^ 2)
      (innerSL ℝ (Aᵀ.toEuclideanLin (A.toEuclideanLin x - b))) x := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    A.toEuclideanLin.toContinuousLinearMap
  have hsub : HasFDerivAt (fun u ↦ A.toEuclideanLin u - b) L x := (L.hasFDerivAt).sub_const b
  refine (hsub.norm_sq.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    smul_eq_mul, L, LinearMap.coe_toContinuousLinearMap']
  rw [inner_transpose_toEuclideanLin_left]; ring

/-- Smoothness (`C^∞`) of `x ↦ (1 / 2) * ‖A x - b‖ ^ 2`. -/
theorem contDiff_leastSquares {k : WithTop ℕ∞} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    ContDiff ℝ k (fun x ↦ (1 / 2 : ℝ) * ‖A.toEuclideanLin x - b‖ ^ 2) := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    A.toEuclideanLin.toContinuousLinearMap
  exact contDiff_const.mul ((L.contDiff.sub contDiff_const).norm_sq ℝ)

end MatrixNorms

/-! ### Non-Overlapping Group Partitions -/

section GroupPartition

/-- A partition `𝒢 = {g₁, ..., g_r}` of `Fin n` into `r` nonempty, pairwise disjoint subsets. -/
@[ext]
structure GroupPartition (n r : ℕ) where
  /-- Coordinate index subset `g_i ⊆ Fin n` of the `i`-th group. -/
  group : Fin r → Finset (Fin n)
  /-- Every group `g_i` is nonempty. -/
  nonempty : ∀ i, (group i).Nonempty
  /-- Distinct groups are disjoint. -/
  pairwiseDisjoint : Set.PairwiseDisjoint (Set.univ : Set (Fin r)) group
  /-- The union of all groups covers `Fin n`. -/
  biUnion_univ : Finset.univ.biUnion group = Finset.univ

namespace GroupPartition

variable {n r : ℕ}

/-- Every coordinate `j : Fin n` belongs to at least one group `G.group i`. -/
theorem exists_mem_group (G : GroupPartition n r) (j : Fin n) : ∃ i : Fin r, j ∈ G.group i := by
  have hj : j ∈ Finset.univ.biUnion G.group := by rw [G.biUnion_univ]; exact Finset.mem_univ j
  simpa using Finset.mem_biUnion.mp hj

/-- Unique group index `i : Fin r` whose coordinate block `G.group i` contains `j : Fin n`. -/
def groupOf (G : GroupPartition n r) (j : Fin n) : Fin r :=
  Classical.choose (exists_mem_group G j)

/-- Every coordinate `j` belongs to its assigned group `G.group (G.groupOf j)`. -/
@[simp]
theorem mem_group_groupOf (G : GroupPartition n r) (j : Fin n) : j ∈ G.group (G.groupOf j) :=
  Classical.choose_spec (exists_mem_group G j)

/-- Uniqueness characterization of `G.groupOf j`: `G.groupOf j = i` iff `j ∈ G.group i`. -/
theorem groupOf_eq_iff (G : GroupPartition n r) {j : Fin n} {i : Fin r} :
    G.groupOf j = i ↔ j ∈ G.group i := by
  refine ⟨fun h ↦ h ▸ G.mem_group_groupOf j, fun hji ↦ ?_⟩
  by_contra hne
  exact Finset.disjoint_left.mp
    (G.pairwiseDisjoint (Set.mem_univ _) (Set.mem_univ _) hne) (G.mem_group_groupOf j) hji

/-- Membership in `G.group i` is equivalent to `G.groupOf j = i`. -/
theorem mem_group_iff_groupOf_eq (G : GroupPartition n r) {j : Fin n} {i : Fin r} :
    j ∈ G.group i ↔ G.groupOf j = i := (G.groupOf_eq_iff).symm

/-- Summing a function over each group and then over all groups equals summing over `Fin n`. -/
theorem sum_group_eq_univ {M : Type*} [AddCommMonoid M] (G : GroupPartition n r)
    (f : Fin n → M) : ∑ i : Fin r, ∑ j ∈ G.group i, f j = ∑ j : Fin n, f j := by
  rw [← Finset.sum_biUnion, G.biUnion_univ]
  exact fun i _ i' _ hne ↦ G.pairwiseDisjoint (Set.mem_univ i) (Set.mem_univ i') hne

/-- The group cardinalities sum to the ambient dimension `n`. -/
@[simp]
theorem sum_card_eq (G : GroupPartition n r) : ∑ i : Fin r, (G.group i).card = n := by
  simpa using G.sum_group_eq_univ (fun _ ↦ (1 : ℕ))

/-- Every group has cardinality at most `n`. -/
theorem card_le (G : GroupPartition n r) (i : Fin r) : (G.group i).card ≤ n := by
  simpa using Finset.card_le_univ (G.group i)

/-- Every group has strictly positive cardinality. -/
theorem card_pos (G : GroupPartition n r) (i : Fin r) : 0 < (G.group i).card :=
  (G.nonempty i).card_pos

/-- Restriction `x_{g_i}` of `x ∈ ℝⁿ` to `EuclideanSpace ℝ (G.group i)`. -/
def restrictGroup (G : GroupPartition n r) (i : Fin r) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (G.group i) :=
  WithLp.toLp 2 (fun j : G.group i ↦ x j.1)

/-- Definitional unfolding of `GroupPartition.restrictGroup`. -/
theorem restrictGroup_def (G : GroupPartition n r) (i : Fin r) (x : EuclideanSpace ℝ (Fin n)) :
    G.restrictGroup i x = WithLp.toLp 2 (fun j : G.group i ↦ x j.1) := by rfl

@[simp, grind =]
theorem restrictGroup_apply (G : GroupPartition n r) (i : Fin r) (x : EuclideanSpace ℝ (Fin n))
    (j : G.group i) : G.restrictGroup i x j = x j.1 := by rfl

@[simp]
theorem restrictGroup_zero (G : GroupPartition n r) (i : Fin r) : G.restrictGroup i 0 = 0 := by
  ext j; simp only [G.restrictGroup_apply, PiLp.zero_apply]

@[simp]
theorem restrictGroup_add (G : GroupPartition n r) (i : Fin r) (x y : EuclideanSpace ℝ (Fin n)) :
    G.restrictGroup i (x + y) = G.restrictGroup i x + G.restrictGroup i y := by
  ext j; simp only [G.restrictGroup_apply, PiLp.add_apply]

@[simp]
theorem restrictGroup_sub (G : GroupPartition n r) (i : Fin r) (x y : EuclideanSpace ℝ (Fin n)) :
    G.restrictGroup i (x - y) = G.restrictGroup i x - G.restrictGroup i y := by
  ext j; simp only [G.restrictGroup_apply, PiLp.sub_apply]

@[simp]
theorem restrictGroup_smul (G : GroupPartition n r) (i : Fin r) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    G.restrictGroup i (c • x) = c • G.restrictGroup i x := by
  ext j; simp only [G.restrictGroup_apply, PiLp.smul_apply]

/-- Squared Euclidean norm decomposition across groups: `‖x‖ ^ 2 = ∑ i, ‖x_{g_i}‖ ^ 2`. -/
theorem norm_sq_eq_sum_group (G : GroupPartition n r) (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ^ 2 = ∑ i : Fin r, ‖G.restrictGroup i x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, ← G.sum_group_eq_univ]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  simpa using (Finset.sum_coe_sort (G.group i) (fun j ↦ x j ^ 2)).symm

/-- Continuous linear equivalence identifying `EuclideanSpace ℝ (Fin n)` with the product of block
Euclidean spaces `∀ i : Fin r, EuclideanSpace ℝ (G.group i)`. -/
def blockEquiv (G : GroupPartition n r) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] (∀ i : Fin r, EuclideanSpace ℝ (G.group i)) where
  toLinearEquiv :=
    { toFun := fun x i ↦ G.restrictGroup i x
      map_add' := fun x y ↦ by ext i j; simp
      map_smul' := fun c x ↦ by ext i j; simp
      invFun := fun u ↦ WithLp.toLp 2 (fun j : Fin n ↦ u (G.groupOf j) ⟨j, G.mem_group_groupOf j⟩)
      left_inv := fun x ↦ by ext j; rfl
      right_inv := fun u ↦ by
        ext i ⟨j, hj⟩
        have hgi : G.groupOf j = i := G.groupOf_eq_iff.mpr hj
        subst hgi; rfl }
  continuous_toFun := continuous_pi fun i ↦ (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun j ↦ PiLp.continuous_apply 2 (fun _ ↦ ℝ) j.1)
  continuous_invFun := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun j ↦
      (PiLp.continuous_apply 2 (fun _ : G.group (G.groupOf j) ↦ ℝ)
        ⟨j, G.mem_group_groupOf j⟩).comp (continuous_apply (G.groupOf j)))

/-- Definitional characterization of `GroupPartition.blockEquiv` on coordinates. -/
theorem blockEquiv_def (G : GroupPartition n r) (x : EuclideanSpace ℝ (Fin n)) :
    G.blockEquiv x = fun i : Fin r ↦ G.restrictGroup i x := by rfl

@[simp, grind =]
theorem blockEquiv_apply (G : GroupPartition n r) (x : EuclideanSpace ℝ (Fin n)) (i : Fin r) :
    G.blockEquiv x i = G.restrictGroup i x := by rfl

@[simp, grind =]
theorem blockEquiv_symm_apply (G : GroupPartition n r)
    (u : ∀ i : Fin r, EuclideanSpace ℝ (G.group i)) (j : Fin n) :
    G.blockEquiv.symm u j = u (G.groupOf j) ⟨j, G.mem_group_groupOf j⟩ := by rfl

/-- Euclidean inner-product decomposition across groups:
`⟪x, y⟫ = ∑ i : Fin r, ⟪G.restrictGroup i x, G.restrictGroup i y⟫`. -/
theorem inner_eq_sum_group (G : GroupPartition n r) (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪x, y⟫ = ∑ i : Fin r, ⟪G.restrictGroup i x, G.restrictGroup i y⟫ := by
  rw [PiLp.inner_apply, ← G.sum_group_eq_univ]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PiLp.inner_apply]
  simpa using (Finset.sum_coe_sort (G.group i) (fun j ↦ ⟪x j, y j⟫)).symm

/-- Coordinate projection `x_S ∈ ℝⁿ` retaining groups `i ∈ S` and zeroing out `𝒢 \ S`. -/
def zeroOutside (G : GroupPartition n r) (S : Finset (Fin r)) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun j : Fin n ↦ if G.groupOf j ∈ S then x j else 0)

/-- Definitional unfolding of `GroupPartition.zeroOutside`. -/
theorem zeroOutside_def (G : GroupPartition n r) (S : Finset (Fin r))
    (x : EuclideanSpace ℝ (Fin n)) :
    G.zeroOutside S x = WithLp.toLp 2 (fun j : Fin n ↦ if G.groupOf j ∈ S then x j else 0) := by rfl

@[simp, grind =]
theorem zeroOutside_apply (G : GroupPartition n r) (S : Finset (Fin r))
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    G.zeroOutside S x j = if G.groupOf j ∈ S then x j else 0 := by rfl

@[simp]
theorem zeroOutside_zero (G : GroupPartition n r) (S : Finset (Fin r)) :
    G.zeroOutside S 0 = 0 := by
  ext j; simp only [G.zeroOutside_apply, PiLp.zero_apply, ite_self]

theorem zeroOutside_add (G : GroupPartition n r) (S : Finset (Fin r))
    (x y : EuclideanSpace ℝ (Fin n)) :
    G.zeroOutside S (x + y) = G.zeroOutside S x + G.zeroOutside S y := by
  ext j; simp only [G.zeroOutside_apply, PiLp.add_apply]; split_ifs <;> simp

theorem zeroOutside_sub (G : GroupPartition n r) (S : Finset (Fin r))
    (x y : EuclideanSpace ℝ (Fin n)) :
    G.zeroOutside S (x - y) = G.zeroOutside S x - G.zeroOutside S y := by
  ext j; simp only [G.zeroOutside_apply, PiLp.sub_apply]; split_ifs <;> simp

theorem zeroOutside_smul (G : GroupPartition n r) (S : Finset (Fin r)) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    G.zeroOutside S (c • x) = c • G.zeroOutside S x := by
  ext j; simp only [G.zeroOutside_apply, PiLp.smul_apply, smul_eq_mul]; split_ifs <;> ring

/-- Restriction of `G.zeroOutside S x` to a retained group `i ∈ S`. -/
theorem restrictGroup_zeroOutside_of_mem (G : GroupPartition n r) {S : Finset (Fin r)}
    {i : Fin r} (hi : i ∈ S) (x : EuclideanSpace ℝ (Fin n)) :
    G.restrictGroup i (G.zeroOutside S x) = G.restrictGroup i x := by
  ext ⟨j, hj⟩
  have hgi : G.groupOf j = i := G.groupOf_eq_iff.mpr hj
  simp [hgi, hi]

/-- Restriction of `G.zeroOutside S x` to a zeroed group `i ∉ S`. -/
theorem restrictGroup_zeroOutside_of_notMem (G : GroupPartition n r) {S : Finset (Fin r)}
    {i : Fin r} (hi : i ∉ S) (x : EuclideanSpace ℝ (Fin n)) :
    G.restrictGroup i (G.zeroOutside S x) = 0 := by
  ext ⟨j, hj⟩
  have hgi : G.groupOf j = i := G.groupOf_eq_iff.mpr hj
  simp [hgi, hi]

/-- Group-support projection does not increase the Euclidean norm: `‖x_S‖ ≤ ‖x‖`. -/
theorem norm_zeroOutside_le (G : GroupPartition n r) (S : Finset (Fin r))
    (x : EuclideanSpace ℝ (Fin n)) : ‖G.zeroOutside S x‖ ≤ ‖x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simp only [G.zeroOutside_apply]; split_ifs
  · exact le_rfl
  · simp [sq_nonneg]

/-- Degenerate singleton group partition of `Fin n` into `n` one-element groups `{i}`. -/
def singleton (n : ℕ) : GroupPartition n n where
  group i := {i}
  nonempty i := Finset.singleton_nonempty i
  pairwiseDisjoint _ _ _ _ hij := Finset.disjoint_singleton.mpr hij
  biUnion_univ := by ext j; simp

/-- Equal-size contiguous group partition of `Fin (r * l)` into `r` blocks of size `l > 0`. -/
def uniform (r l : ℕ) (hl : 0 < l) : GroupPartition (r * l) r where
  group i := Finset.univ.filter (fun j : Fin (r * l) ↦ j.1 / l = i.1)
  nonempty i := ⟨⟨i.1 * l, lt_of_lt_of_le (by nlinarith [hl]) (Nat.mul_le_mul_right l i.2)⟩,
    by simp [Nat.mul_div_cancel _ hl]⟩
  pairwiseDisjoint _ _ _ _ hne :=
    Finset.disjoint_filter.mpr fun _ _ hi hi' ↦ hne (Fin.ext (hi.symm.trans hi'))
  biUnion_univ := by
    ext j; simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, iff_true]
    have hj : j.1 < l * r := by simpa only [Nat.mul_comm] using j.2
    exact ⟨⟨j.1 / l, Nat.div_lt_of_lt_mul hj⟩, rfl⟩

end GroupPartition

end GroupPartition

/-! ### Finite-Dimensional `ℓ_γ` (Quasi-)Norms, Norm Comparisons, and Supports -/

section LpNorms

/-- Finite-dimensional `ℓ_γ` (quasi-)norm `(∑ j, |w j| ^ γ) ^ (1 / γ)` of a real vector `w`. -/
def lpNorm {ι : Type*} [Fintype ι] (γ : ℝ) (w : ι → ℝ) : ℝ := (∑ j : ι, |w j| ^ γ) ^ (1 / γ)

/-- Group `ℓ_p` (quasi-)norm `‖x_{g_i}‖_p` of the `i`-th coordinate block of `x ∈ ℝⁿ`. -/
def groupLpNorm {n r : ℕ} (G : GroupPartition n r) (p : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (i : Fin r) : ℝ := lpNorm p (fun j : G.group i ↦ x j.1)

/-- Definitional unfolding of `lpNorm`. -/
theorem lpNorm_def {ι : Type*} [Fintype ι] (γ : ℝ) (w : ι → ℝ) :
    lpNorm γ w = (∑ j : ι, |w j| ^ γ) ^ (1 / γ) := by rfl

/-- Definitional unfolding of `groupLpNorm`. -/
theorem groupLpNorm_def {n r : ℕ} (G : GroupPartition n r) (p : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin r) :
    groupLpNorm G p x i = lpNorm p (fun j : G.group i ↦ x j.1) := by rfl

/-- Nonnegativity of `lpNorm γ w`. -/
theorem lpNorm_nonneg {ι : Type*} [Fintype ι] (γ : ℝ) (w : ι → ℝ) : 0 ≤ lpNorm γ w :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _

/-- Power identity `lpNorm γ w ^ γ = ∑ j, |w j| ^ γ` for `γ > 0`. -/
theorem lpNorm_rpow {ι : Type*} [Fintype ι] {γ : ℝ} (hγ : 0 < γ) (w : ι → ℝ) :
    lpNorm γ w ^ γ = ∑ j : ι, |w j| ^ γ := by
  rw [lpNorm_def, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
    one_div_mul_cancel hγ.ne', Real.rpow_one]

/-- `lpNorm γ 0 = 0` for `γ > 0`. -/
@[simp]
theorem lpNorm_zero {ι : Type*} [Fintype ι] {γ : ℝ} (hγ : 0 < γ) : lpNorm γ (0 : ι → ℝ) = 0 := by
  rw [lpNorm_def]; simp [Real.zero_rpow hγ.ne', Real.zero_rpow (inv_ne_zero hγ.ne')]

/-- When `ι` is empty and `γ > 0`, `lpNorm γ w = 0`. -/
theorem lpNorm_eq_zero_of_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι] {γ : ℝ} (hγ : 0 < γ)
    (w : ι → ℝ) : lpNorm γ w = 0 := by
  rw [lpNorm_def]; simp [Real.zero_rpow (inv_ne_zero hγ.ne')]

/-- For `γ > 0`, `lpNorm γ w = 0` if and only if `w = 0`. -/
theorem lpNorm_eq_zero_iff {ι : Type*} [Fintype ι] {γ : ℝ} (hγ : 0 < γ) {w : ι → ℝ} :
    lpNorm γ w = 0 ↔ w = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ lpNorm_zero hγ⟩
  have hsum : ∑ j : ι, |w j| ^ γ = 0 := by rw [← lpNorm_rpow hγ w, h0, Real.zero_rpow hγ.ne']
  have hall := (Finset.sum_eq_zero_iff_of_nonneg
    fun j _ ↦ Real.rpow_nonneg (abs_nonneg (w j)) γ).mp hsum
  ext j; by_contra hne
  exact (Real.rpow_pos_of_pos (abs_pos.mpr hne) γ).ne' (hall j (Finset.mem_univ j))

/-- For `γ > 0`, `0 < lpNorm γ w` if and only if `w ≠ 0`. -/
theorem lpNorm_pos_iff {ι : Type*} [Fintype ι] {γ : ℝ} (hγ : 0 < γ) {w : ι → ℝ} :
    0 < lpNorm γ w ↔ w ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (lpNorm_nonneg γ w), ne_comm, Ne, lpNorm_eq_zero_iff hγ]

/-- Symmetry `lpNorm γ (-w) = lpNorm γ w`. -/
@[simp, grind =]
theorem lpNorm_neg {ι : Type*} [Fintype ι] (γ : ℝ) (w : ι → ℝ) : lpNorm γ (-w) = lpNorm γ w := by
  simp [lpNorm_def]

/-- Positive homogeneity `lpNorm γ (c • w) = |c| * lpNorm γ w` for `γ > 0`. -/
theorem lpNorm_smul {ι : Type*} [Fintype ι] {γ : ℝ} (hγ : 0 < γ) (c : ℝ) (w : ι → ℝ) :
    lpNorm γ (c • w) = |c| * lpNorm γ w := by
  rw [lpNorm_def, lpNorm_def]
  have hc : ∀ j : ι, |(c • w) j| ^ γ = |c| ^ γ * |w j| ^ γ := fun j ↦ by
    simp [Pi.smul_apply, smul_eq_mul, abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg (w j))]
  simp_rw [hc, ← Finset.mul_sum]
  rw [Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) γ)
    (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
    ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hγ.ne', Real.rpow_one]

/-- Coordinatewise lower bound `|w j| ≤ lpNorm γ w` for `γ > 0`. -/
theorem abs_le_lpNorm {ι : Type*} [Fintype ι] {γ : ℝ} (hγ : 0 < γ) (w : ι → ℝ) (j : ι) :
    |w j| ≤ lpNorm γ w := by
  have hj : |w j| ^ γ ≤ ∑ k : ι, |w k| ^ γ :=
    Finset.single_le_sum (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_univ j)
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) hj (one_div_nonneg.mpr hγ.le)
  rwa [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hγ.ne', Real.rpow_one] at hpow

/-- Evaluation of `lpNorm 1 w` as `∑ j, |w j|`. -/
@[simp, grind =]
theorem lpNorm_one {ι : Type*} [Fintype ι] (w : ι → ℝ) : lpNorm 1 w = ∑ j : ι, |w j| := by
  simp [lpNorm_def]

/-- Evaluation of `lpNorm 2 w` as `√(∑ j, w j ^ 2)`. -/
theorem lpNorm_two {ι : Type*} [Fintype ι] (w : ι → ℝ) : lpNorm 2 w = √(∑ j : ι, w j ^ 2) := by
  rw [lpNorm_def, Real.sqrt_eq_rpow]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by rw [Real.rpow_two, sq_abs]

/-- Agreement of `lpNorm 2` with the canonical norm on `EuclideanSpace ℝ (Fin n)`. -/
@[simp, grind =]
theorem lpNorm_two_euclidean {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    lpNorm 2 (fun j : Fin n ↦ x j) = ‖x‖ := by
  rw [lpNorm_two, EuclideanSpace.norm_eq]; simp [Real.norm_eq_abs, sq_abs]

/-- Minkowski triangle inequality `lpNorm p (u + v) ≤ lpNorm p u + lpNorm p v` for `1 ≤ p`. -/
theorem lpNorm_add_le {ι : Type*} [Fintype ι] {p : ℝ} (hp : 1 ≤ p) (u v : ι → ℝ) :
    lpNorm p (u + v) ≤ lpNorm p u + lpNorm p v := by
  simpa only [lpNorm_def, Pi.add_apply] using Real.Lp_add_le Finset.univ u v hp

/-- Reverse triangle inequality `|lpNorm p u - lpNorm p v| ≤ lpNorm p (u - v)` for `1 ≤ p`. -/
theorem abs_lpNorm_sub_le {ι : Type*} [Fintype ι] {p : ℝ} (hp : 1 ≤ p) (u v : ι → ℝ) :
    |lpNorm p u - lpNorm p v| ≤ lpNorm p (u - v) := by
  rw [abs_sub_le_iff]
  refine ⟨sub_le_iff_le_add.mpr ?_, sub_le_iff_le_add.mpr ?_⟩
  · simpa [sub_add_cancel] using lpNorm_add_le hp (u - v) v
  · have h := lpNorm_add_le hp (v - u) u
    rwa [sub_add_cancel, ← lpNorm_neg p (v - u), neg_sub] at h

/-- Continuity of `w ↦ lpNorm γ w` on `ι → ℝ` for any `γ > 0`. -/
theorem continuous_lpNorm {ι : Type*} [Fintype ι] {γ : ℝ} (hγ : 0 < γ) :
    Continuous (lpNorm γ : (ι → ℝ) → ℝ) := by
  unfold lpNorm
  refine Continuous.rpow_const ?_ (fun _ ↦ Or.inr (one_div_nonneg.mpr hγ.le))
  have hsum : ∀ s : Finset ι, Continuous (fun w : ι → ℝ ↦ ∑ j ∈ s, |w j| ^ γ) := fun s ↦ by
    classical
    refine Finset.induction_on s continuous_const fun a s ha ih ↦ ?_
    simp_rw [Finset.sum_insert ha]
    exact (((continuous_apply a).abs).rpow_const (fun _ ↦ Or.inr hγ.le)).add ih
  exact hsum Finset.univ

/-- Monotonicity of finite-dimensional `ℓ_γ` (quasi-)norms: for `0 < γ₁ ≤ γ₂`,
`lpNorm γ₂ w ≤ lpNorm γ₁ w`. -/
theorem lpNorm_le_of_le {ι : Type*} [Fintype ι] {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hle : γ₁ ≤ γ₂)
    (w : ι → ℝ) : lpNorm γ₂ w ≤ lpNorm γ₁ w := by
  have hγ₂ : 0 < γ₂ := hγ₁.trans_le hle
  by_cases hw : w = 0
  · subst hw; simp [lpNorm_zero hγ₁, lpNorm_zero hγ₂]
  · have hpos : 0 < lpNorm γ₁ w := (lpNorm_pos_iff hγ₁).mpr hw
    have hsum : ∑ j : ι, (|w j| / lpNorm γ₁ w) ^ γ₂ ≤ 1 := calc
      ∑ j : ι, (|w j| / lpNorm γ₁ w) ^ γ₂
        ≤ ∑ j : ι, (|w j| / lpNorm γ₁ w) ^ γ₁ := Finset.sum_le_sum fun j _ ↦
          Real.rpow_le_rpow_of_exponent_ge' (div_nonneg (abs_nonneg _) hpos.le)
            ((div_le_one hpos).mpr (abs_le_lpNorm hγ₁ w j)) hγ₁.le hle
      _ = (∑ j : ι, |w j| ^ γ₁) / (lpNorm γ₁ w) ^ γ₁ := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun j _ ↦ Real.div_rpow (abs_nonneg _) hpos.le γ₁
      _ = 1 := by rw [← lpNorm_rpow hγ₁ w]; exact div_self (Real.rpow_pos_of_pos hpos γ₁).ne'
    have hpow := Real.rpow_le_rpow
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (div_nonneg (abs_nonneg _) hpos.le) _)
      hsum (one_div_nonneg.mpr hγ₂.le)
    rw [Real.one_rpow] at hpow
    have hscale : (∑ j : ι, (|w j| / lpNorm γ₁ w) ^ γ₂) ^ (1 / γ₂) =
        lpNorm γ₂ w / lpNorm γ₁ w := by
      have h := lpNorm_smul hγ₂ (lpNorm γ₁ w)⁻¹ w
      rw [abs_inv, abs_of_pos hpos, inv_mul_eq_div, lpNorm_def] at h
      rw [← h]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hpos, div_eq_mul_inv, mul_comm]
    rwa [hscale, div_le_one hpos] at hpow

/-- Sharp finite-dimensional Hölder norm comparison: for `0 < γ₁ ≤ γ₂`,
`lpNorm γ₁ w ≤ (Fintype.card ι) ^ (1 / γ₁ - 1 / γ₂) * lpNorm γ₂ w`. -/
theorem lpNorm_le_card_rpow_mul {ι : Type*} [Fintype ι] {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁)
    (hle : γ₁ ≤ γ₂) (w : ι → ℝ) :
    lpNorm γ₁ w ≤ (Fintype.card ι : ℝ) ^ (1 / γ₁ - 1 / γ₂) * lpNorm γ₂ w := by
  have hγ₂ : 0 < γ₂ := hγ₁.trans_le hle
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · rw [lpNorm_eq_zero_of_isEmpty hγ₁, lpNorm_eq_zero_of_isEmpty hγ₂, mul_zero]
  · have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    let p : ℝ := γ₂ / γ₁
    have hp : 1 ≤ p := (one_le_div hγ₁).mpr hle
    have hsum := Real.rpow_sum_le_const_mul_sum_rpow Finset.univ (fun j : ι ↦ |w j| ^ γ₁) hp
    simp only [Finset.card_univ] at hsum
    have habs : ∀ j : ι, |(|w j| ^ γ₁)| = |w j| ^ γ₁ := fun j ↦
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
    have hrpow : ∀ j : ι, (|w j| ^ γ₁) ^ p = |w j| ^ γ₂ := fun j ↦ by
      rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hγ₁.ne']
    simp_rw [habs, hrpow] at hsum
    have hexp := Real.rpow_le_rpow
      (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) p)
      hsum (one_div_nonneg.mpr hγ₂.le)
    have lhs_eq : ((∑ j : ι, |w j| ^ γ₁) ^ p) ^ (1 / γ₂) = lpNorm γ₁ w := by
      rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
      have hmul : p * (1 / γ₂) = 1 / γ₁ := by dsimp [p]; field_simp [hγ₁.ne', hγ₂.ne']
      rw [hmul, lpNorm_def]
    have rhs_eq : ((Fintype.card ι : ℝ) ^ (p - 1) * ∑ j : ι, |w j| ^ γ₂) ^ (1 / γ₂) =
        (Fintype.card ι : ℝ) ^ (1 / γ₁ - 1 / γ₂) * lpNorm γ₂ w := by
      rw [Real.mul_rpow (Real.rpow_nonneg hcard_pos.le _)
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
        ← Real.rpow_mul hcard_pos.le, lpNorm_def]
      congr 2; dsimp [p]; field_simp [hγ₁.ne', hγ₂.ne']
    rwa [lhs_eq, rhs_eq] at hexp

/-- Existence of a positive constant `C > 0` such that `lpNorm γ w ≤ C * lpNorm (γ + 1) w`
for all `w : ι → ℝ` when `γ > 0`. -/
theorem lpNorm_le_const_mul_succ {ι : Type*} [Fintype ι] {γ : ℝ} (hγ : 0 < γ) :
    ∃ C > 0, ∀ w : ι → ℝ, lpNorm γ w ≤ C * lpNorm (γ + 1) w := by
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · refine ⟨1, zero_lt_one, fun w ↦ ?_⟩
    rw [lpNorm_eq_zero_of_isEmpty hγ, lpNorm_eq_zero_of_isEmpty (by linarith), mul_zero]
  · refine ⟨(Fintype.card ι : ℝ) ^ (1 / γ - 1 / (γ + 1)),
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr Fintype.card_pos) _,
      fun w ↦ lpNorm_le_card_rpow_mul hγ (by linarith) w⟩

/-- Explicit dimension-monotone comparison constant `C̃_γ = (max d 1) ^ (1 / γ - 1 / (γ + 1))`
for `γ > 0` (and `1` otherwise) bounding `‖w‖_γ ≤ C̃_γ ‖w‖_{γ + 1}` in dimension at most `d`. -/
def normSuccConst (d : ℕ) (γ : ℝ) : ℝ :=
  if 0 < γ then ((max d 1 : ℕ) : ℝ) ^ (1 / γ - 1 / (γ + 1)) else 1

/-- Definitional unfolding of `normSuccConst`. -/
theorem normSuccConst_def (d : ℕ) (γ : ℝ) :
    normSuccConst d γ = if 0 < γ then ((max d 1 : ℕ) : ℝ) ^ (1 / γ - 1 / (γ + 1)) else 1 := by rfl

/-- Strict positivity `0 < normSuccConst d γ` for all `d : ℕ` and `γ : ℝ`. -/
theorem normSuccConst_pos (d : ℕ) (γ : ℝ) : 0 < normSuccConst d γ := by
  rw [normSuccConst_def]; split_ifs
  · exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one
      (le_max_right d 1))) _
  · exact zero_lt_one

/-- Explicit comparison `lpNorm γ w ≤ normSuccConst d γ * lpNorm (γ + 1) w` whenever
`Fintype.card ι ≤ d` and `0 < γ`. -/
theorem lpNorm_le_normSuccConst_mul {ι : Type*} [Fintype ι] {d : ℕ} (hd : Fintype.card ι ≤ d)
    {γ : ℝ} (hγ : 0 < γ) (w : ι → ℝ) :
    lpNorm γ w ≤ normSuccConst d γ * lpNorm (γ + 1) w := by
  rw [normSuccConst_def, ite_eq_left hγ]
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · rw [lpNorm_eq_zero_of_isEmpty hγ, lpNorm_eq_zero_of_isEmpty (by linarith), mul_zero]
  · have hle : γ ≤ γ + 1 := by linarith
    have hexp : 0 ≤ 1 / γ - 1 / (γ + 1) := sub_nonneg.mpr (one_div_le_one_div_of_le hγ hle)
    have hcard : (Fintype.card ι : ℝ) ≤ ((max d 1 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (le_trans hd (le_max_left d 1))
    exact le_trans (lpNorm_le_card_rpow_mul hγ hle w)
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (Nat.cast_nonneg _) hcard hexp)
        (lpNorm_nonneg (γ + 1) w))

/-- Explicit `γ = 1` comparison `lpNorm 1 w ≤ √(Fintype.card ι) * lpNorm 2 w`. -/
theorem lpNorm_one_le_sqrt_mul_lpNorm_two {ι : Type*} [Fintype ι] (w : ι → ℝ) :
    lpNorm 1 w ≤ √(Fintype.card ι : ℝ) * lpNorm 2 w := by
  have h := lpNorm_le_card_rpow_mul (γ₁ := 1) (γ₂ := 2) zero_lt_one (by norm_num) w
  have hexp : (1 : ℝ) / 1 - 1 / 2 = 1 / 2 := by norm_num
  rwa [hexp, ← Real.sqrt_eq_rpow] at h

/-- Euclidean `ℓ₁`–`ℓ₂` norm bound `(∑ j, |x j|) ≤ √n * ‖x‖` on `EuclideanSpace ℝ (Fin n)`. -/
theorem norm_l1_le_sqrt_mul_norm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    (∑ j : Fin n, |x j|) ≤ √(n : ℝ) * ‖x‖ := by
  simpa [lpNorm_one, lpNorm_two_euclidean] using
    lpNorm_one_le_sqrt_mul_lpNorm_two (fun j : Fin n ↦ x j)

/-- Euclidean `ℓ₂`–`ℓ₁` norm bound `‖x‖ ≤ ∑ j, |x j|` on `EuclideanSpace ℝ (Fin n)`. -/
theorem norm_le_l1 {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ≤ ∑ j : Fin n, |x j| := by
  simpa [lpNorm_one, lpNorm_two_euclidean] using
    lpNorm_le_of_le (γ₁ := 1) (γ₂ := 2) zero_lt_one (by norm_num) (fun j : Fin n ↦ x j)

/-- Continuity of `x ↦ groupLpNorm G p x i` on `EuclideanSpace ℝ (Fin n)` for `p > 0`. -/
theorem continuous_groupLpNorm {n r : ℕ} (G : GroupPartition n r) {p : ℝ} (hp : 0 < p) (i : Fin r) :
    Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ groupLpNorm G p x i) :=
  (continuous_lpNorm hp).comp
    (continuous_pi fun j : G.group i ↦ PiLp.continuous_apply 2 (fun _ ↦ ℝ) j.1)

/-- Nonnegativity of `groupLpNorm G p x i`. -/
theorem groupLpNorm_nonneg {n r : ℕ} (G : GroupPartition n r) (p : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin r) : 0 ≤ groupLpNorm G p x i := by
  rw [groupLpNorm_def G]; exact lpNorm_nonneg p _

/-- Power identity `groupLpNorm G p x i ^ p = ∑ j ∈ G.group i, |x j| ^ p` for `p > 0`. -/
theorem groupLpNorm_rpow {n r : ℕ} (G : GroupPartition n r) {p : ℝ} (hp : 0 < p)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin r) :
    groupLpNorm G p x i ^ p = ∑ j ∈ G.group i, |x j| ^ p := by
  rw [groupLpNorm_def, lpNorm_rpow hp]; exact Finset.sum_coe_sort (G.group i) (fun j ↦ |x j| ^ p)

/-- `groupLpNorm G p 0 i = 0` for `p > 0`. -/
@[simp]
theorem groupLpNorm_zero {n r : ℕ} (G : GroupPartition n r) {p : ℝ} (hp : 0 < p) (i : Fin r) :
    groupLpNorm G p 0 i = 0 := by
  rw [groupLpNorm_def G]; exact lpNorm_zero hp

/-- For `p > 0`, `groupLpNorm G p x i = 0` if and only if `G.restrictGroup i x = 0`. -/
theorem groupLpNorm_eq_zero_iff {n r : ℕ} (G : GroupPartition n r) {p : ℝ} (hp : 0 < p)
    {x : EuclideanSpace ℝ (Fin n)} {i : Fin r} :
    groupLpNorm G p x i = 0 ↔ G.restrictGroup i x = 0 := by
  rw [groupLpNorm_def, lpNorm_eq_zero_iff hp]
  exact ⟨fun h ↦ by ext j; exact congr_fun h j,
    fun h ↦ funext fun j ↦ by simpa using congr_arg (fun v : EuclideanSpace ℝ (G.group i) ↦ v j) h⟩

/-- For `p > 0`, `0 < groupLpNorm G p x i` if and only if `G.restrictGroup i x ≠ 0`. -/
theorem groupLpNorm_pos_iff {n r : ℕ} (G : GroupPartition n r) {p : ℝ} (hp : 0 < p)
    {x : EuclideanSpace ℝ (Fin n)} {i : Fin r} :
    0 < groupLpNorm G p x i ↔ G.restrictGroup i x ≠ 0 := by
  rw [groupLpNorm_def, lpNorm_pos_iff hp, Ne, Ne]; congr! 1
  rw [← lpNorm_eq_zero_iff hp, ← groupLpNorm_def, groupLpNorm_eq_zero_iff G hp]

/-- Triangle inequality for `groupLpNorm` when `1 ≤ p`. -/
theorem groupLpNorm_add_le {n r : ℕ} (G : GroupPartition n r) {p : ℝ} (hp : 1 ≤ p)
    (x y : EuclideanSpace ℝ (Fin n)) (i : Fin r) :
    groupLpNorm G p (x + y) i ≤ groupLpNorm G p x i + groupLpNorm G p y i :=
  lpNorm_add_le hp (fun j : G.group i ↦ x j.1) (fun j : G.group i ↦ y j.1)

/-- Reverse triangle inequality for `groupLpNorm` when `1 ≤ p`. -/
theorem abs_groupLpNorm_sub_le {n r : ℕ} (G : GroupPartition n r) {p : ℝ} (hp : 1 ≤ p)
    (x y : EuclideanSpace ℝ (Fin n)) (i : Fin r) :
    |groupLpNorm G p x i - groupLpNorm G p y i| ≤ groupLpNorm G p (x - y) i :=
  abs_lpNorm_sub_le hp (fun j : G.group i ↦ x j.1) (fun j : G.group i ↦ y j.1)

/-- Agreement of `groupLpNorm G 2 x i` with the Euclidean norm `‖G.restrictGroup i x‖`. -/
@[simp, grind =]
theorem groupLpNorm_two_eq {n r : ℕ} (G : GroupPartition n r) (x : EuclideanSpace ℝ (Fin n))
    (i : Fin r) : groupLpNorm G 2 x i = ‖G.restrictGroup i x‖ := by
  rw [groupLpNorm_def, lpNorm_two, EuclideanSpace.norm_eq]; simp [Real.norm_eq_abs, sq_abs]

/-- Group norm of `G.zeroOutside S x` on a retained group `i ∈ S`. -/
theorem groupLpNorm_zeroOutside_of_mem {n r : ℕ} (G : GroupPartition n r) {S : Finset (Fin r)}
    {i : Fin r} (hi : i ∈ S) (p : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    groupLpNorm G p (G.zeroOutside S x) i = groupLpNorm G p x i := by
  rw [groupLpNorm_def, groupLpNorm_def]
  congr 1; funext ⟨j, hj⟩
  have hgi : G.groupOf j = i := G.groupOf_eq_iff.mpr hj
  simp [hgi, hi]

/-- Group norm of `G.zeroOutside S x` on a zeroed group `i ∉ S`. -/
theorem groupLpNorm_zeroOutside_of_notMem {n r : ℕ} (G : GroupPartition n r) {S : Finset (Fin r)}
    {i : Fin r} (hi : i ∉ S) {p : ℝ} (hp : 0 < p) (x : EuclideanSpace ℝ (Fin n)) :
    groupLpNorm G p (G.zeroOutside S x) i = 0 := by
  rw [groupLpNorm_eq_zero_iff G hp]
  exact G.restrictGroup_zeroOutside_of_notMem hi x

/-- Group `ℓ_{p, q}` quasi-norm power `‖x‖_{p, q} ^ q = ∑ i : Fin r, ‖x_{g_i}‖_p ^ q`. -/
def lpqQuasiNormRpow {n r : ℕ} (G : GroupPartition n r) (p q : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ := ∑ i : Fin r, groupLpNorm G p x i ^ q

/-- Definitional unfolding of `lpqQuasiNormRpow`. -/
theorem lpqQuasiNormRpow_def {n r : ℕ} (G : GroupPartition n r) (p q : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    lpqQuasiNormRpow G p q x = ∑ i : Fin r, groupLpNorm G p x i ^ q := by rfl

/-- Group support set `𝒮(x) = {i ∈ Fin r | x_{g_i} ≠ 0}` of `x ∈ ℝⁿ`. -/
def groupSupport {n r : ℕ} (G : GroupPartition n r) (x : EuclideanSpace ℝ (Fin n)) :
    Finset (Fin r) := by classical exact Finset.univ.filter (fun i ↦ G.restrictGroup i x ≠ 0)

/-- Intra-group coordinate support set `s(x_{g_i}) = {j ∈ g_i | x_j ≠ 0}`. -/
def coordSupport {n r : ℕ} (G : GroupPartition n r) (x : EuclideanSpace ℝ (Fin n))
    (i : Fin r) : Finset (Fin n) := by classical exact (G.group i).filter (fun j ↦ x j ≠ 0)

@[simp, grind =]
theorem mem_groupSupport_iff {n r : ℕ} (G : GroupPartition n r)
    {x : EuclideanSpace ℝ (Fin n)} {i : Fin r} :
    i ∈ groupSupport G x ↔ G.restrictGroup i x ≠ 0 := by classical simp [groupSupport]

/-- Equivalence `i ∈ groupSupport G x ↔ groupLpNorm G p x i ≠ 0` for `p > 0`. -/
theorem mem_groupSupport_iff_groupLpNorm_ne_zero {n r : ℕ} (G : GroupPartition n r) {p : ℝ}
    (hp : 0 < p) {x : EuclideanSpace ℝ (Fin n)} {i : Fin r} :
    i ∈ groupSupport G x ↔ groupLpNorm G p x i ≠ 0 := by
  rw [mem_groupSupport_iff]; exact not_congr (groupLpNorm_eq_zero_iff G hp).symm

@[simp, grind =]
theorem mem_coordSupport_iff {n r : ℕ} (G : GroupPartition n r)
    {x : EuclideanSpace ℝ (Fin n)} {i : Fin r} {j : Fin n} :
    j ∈ coordSupport G x i ↔ j ∈ G.group i ∧ x j ≠ 0 := by
  classical
  change j ∈ (G.group i).filter (fun k ↦ x k ≠ 0) ↔ j ∈ G.group i ∧ x j ≠ 0
  simp

/-- Every coordinate in `coordSupport G x i` belongs to `G.group i`. -/
theorem coordSupport_subset_group {n r : ℕ} (G : GroupPartition n r)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin r) :
    coordSupport G x i ⊆ G.group i := fun _ hj ↦ ((mem_coordSupport_iff G).mp hj).1

/-- Whenever `i ∈ groupSupport G x`, `coordSupport G x i` is nonempty. -/
theorem coordSupport_nonempty_of_mem_groupSupport {n r : ℕ} (G : GroupPartition n r)
    {x : EuclideanSpace ℝ (Fin n)} {i : Fin r} (hi : i ∈ groupSupport G x) :
    (coordSupport G x i).Nonempty := by
  rw [mem_groupSupport_iff] at hi; by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp; apply hi; ext j
  have hjnot : j.1 ∉ coordSupport G x i := by simp [hemp]
  rw [mem_coordSupport_iff, not_and, not_not] at hjnot; exact hjnot j.2

/-- Group support of `G.zeroOutside S x` is contained in `S`. -/
theorem groupSupport_zeroOutside_subset {n r : ℕ} (G : GroupPartition n r) (S : Finset (Fin r))
    (x : EuclideanSpace ℝ (Fin n)) : groupSupport G (G.zeroOutside S x) ⊆ S := by
  intro i hi
  by_contra hiS
  rw [mem_groupSupport_iff, G.restrictGroup_zeroOutside_of_notMem hiS] at hi
  exact hi rfl

/-- If `groupSupport G x ⊆ S`, then `G.zeroOutside S x = x`. -/
theorem GroupPartition.zeroOutside_eq_self_of_support_subset {n r : ℕ} (G : GroupPartition n r)
    {S : Finset (Fin r)} {x : EuclideanSpace ℝ (Fin n)} (hS : groupSupport G x ⊆ S) :
    G.zeroOutside S x = x := by
  ext j; rw [GroupPartition.zeroOutside_apply]; split_ifs with hj
  · rfl
  · symm; by_contra hxj; apply hj; apply hS; rw [mem_groupSupport_iff]; intro h0
    have hval := congr_arg
      (fun v : EuclideanSpace ℝ (G.group (G.groupOf j)) ↦ v ⟨j, G.mem_group_groupOf j⟩) h0
    exact hxj (by simpa using hval)

/-- If `groupSupport G x ⊆ S` and `groupSupport G y ⊆ S`, then
`G.zeroOutside S (x - y) = x - y`. -/
theorem GroupPartition.zeroOutside_sub_eq_of_support_subset {n r : ℕ} (G : GroupPartition n r)
    {S : Finset (Fin r)} {x y : EuclideanSpace ℝ (Fin n)}
    (hx : groupSupport G x ⊆ S) (hy : groupSupport G y ⊆ S) :
    G.zeroOutside S (x - y) = x - y := by
  rw [G.zeroOutside_sub, G.zeroOutside_eq_self_of_support_subset hx,
    G.zeroOutside_eq_self_of_support_subset hy]

end LpNorms

end Papers.arxiv_2501_04491
