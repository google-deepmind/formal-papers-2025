module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tran T. A. Nghia, Nghia V. Vo, Khoa V. H.
   Vu, "Nonsmooth Newton methods with effective subspaces for polyhedral regularization",
   arXiv:2511.16514, https://arxiv.org/abs/2511.16514. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.Convex.Majorization
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import TauCeti.Analysis.Convex.Conjugate
public import TauCeti.Analysis.Convex.Polyhedron.Basic
public import TauCeti.Analysis.Convex.Subdifferential

import PaperLib.Optimization.Convex.PolyhedralErrorBound

/-!
# Sorted $\ell_1$ Norm Regularizer, Dual Ball, Subdifferential, and Effective Subspace

Formalization of Section 4, Example (iii) (Sorted $\ell_1$ norm / SLOPE and OSCAR regularizers) of
Tran T. A. Nghia, Nghia V. Vo, and Khoa V. H. Vu, *Nonsmooth Newton methods with effective
subspaces for polyhedral regularization* (`arXiv:2511.16514`).

## Main declarations

- **Definitions**: `realSign`, `absSorted`, `sortedL1Norm`, `sortedL1Fun`, `oscarWeights`,
  `antitone_oscarWeights`, `nonneg_oscarWeights`, `topKAbsSum`, `cumWeight`, `sortedL1DualBall`,
  `sortedL1ActiveSet`, `topKStrictAbove`, `topKEqual`, `topKStrictBelow`, `topKDualSet`.
- **Support function, conjugate, and normal cone**: `topKAbsSum_eq_finset_sup`,
  `isGreatest_inner_topKDualSet`, `topKAbsSum_eq_supportFun`,
  `isConvexPolyhedron_sortedL1DualBall`, `sortedL1Fun_eq_supportFun`,
  `fenchelConjugate_sortedL1Fun`, `subdifferential_topKAbsSum_eq_argmax`,
  `normalCone_sortedL1DualBall_eq_cone_active`.
- **Subdifferential of $s_k$ and effective subspace**: `subdifferential_topKAbsSum_of_eq_zero`,
  `subdifferential_topKAbsSum_of_pos`, `span_subdifferential_topKAbsSum_of_eq_zero`,
  `subdifferential_topKAbsSum_eq_singleton_of_pos_of_eq_card`,
  `span_subdifferential_topKAbsSum_of_pos_of_eq_card`,
  `span_subdifferential_topKAbsSum_of_pos_of_lt_card`,
  `vectorSpan_subdifferential_fenchelConjugate_sortedL1Fun`.

## Source correspondence

Read against `main.tex` (Section 4, Example (iii), `arXiv:2511.16514v3`):

- Section 4, Eq. (7): `sortedL1Norm`, `sortedL1Fun`, `oscarWeights`, `antitone_oscarWeights`,
  `nonneg_oscarWeights`.
- Section 4, Eq. (8): `topKAbsSum`, `cumWeight`, `sortedL1DualBall`,
  `isConvexPolyhedron_sortedL1DualBall`, `sortedL1Fun_eq_supportFun`,
  `fenchelConjugate_sortedL1Fun`.
- Section 4, Eq. (9): `sortedL1ActiveSet`, `normalCone_sortedL1DualBall_eq_cone_active`.
- Section 4, Eqs. (11)–(13): `topKDualSet`,
  `topKAbsSum_eq_finset_sup`, `isGreatest_inner_topKDualSet`, `topKAbsSum_eq_supportFun`,
  `subdifferential_topKAbsSum_eq_argmax`.
- Section 4, Eqs. (14)–(16): `topKStrictAbove`, `topKEqual`,
  `topKStrictBelow`, `subdifferential_topKAbsSum_of_eq_zero`, `subdifferential_topKAbsSum_of_pos`.
- Proposition 4.2: `span_subdifferential_topKAbsSum_of_eq_zero`,
  `subdifferential_topKAbsSum_eq_singleton_of_pos_of_eq_card`,
  `span_subdifferential_topKAbsSum_of_pos_of_eq_card`,
  `span_subdifferential_topKAbsSum_of_pos_of_lt_card`.
- Section 4, Eq. (10): `vectorSpan_subdifferential_fenchelConjugate_sortedL1Fun`.

## Formalization notes

In `arXiv:2511.16514v3`, the positive-threshold branch of Proposition 4.2 ($|z|_{(k)} > 0$) omits
the boundary case $k = |T_k| + |E_k|$ (in 0-indexed form,
`k.val + 1 = (topKStrictAbove k z).card + (topKEqual k z).card`), where the box constraint
$|v_i| \le 1$ forces $|v_i| = 1$ for all $i \in E_k$, so $\partial s_k(z) = \{v_k\}$ is a singleton
and $\mathrm{span}\,\partial s_k(z) = \mathrm{span}\{v_k\}$. Both cases ($k = |T_k| + |E_k|$ and
$k < |T_k| + |E_k|$) are proved sharply here.
-/

public section

namespace Papers.arxiv_2511_16514

open scoped InnerProductSpace

/-! ### 1. Real sign function and Euclidean inner-product helpers -/

section RealSign

/-- Real sign function: `1` on positive reals, `-1` on negative reals, and `0` at `0`. -/
noncomputable def realSign (a : ℝ) : ℝ :=
  if 0 < a then 1 else if a < 0 then -1 else 0

/-- Definitional unfolding of `realSign`. -/
theorem realSign_def (a : ℝ) :
    realSign a = if 0 < a then 1 else if a < 0 then -1 else 0 := by rw [realSign]

@[simp]
theorem realSign_pos {a : ℝ} (ha : 0 < a) : realSign a = 1 := by
  rw [realSign_def, ite_eq_left ha]

@[simp]
theorem realSign_neg {a : ℝ} (ha : a < 0) : realSign a = -1 := by
  rw [realSign_def, ite_eq_right (not_lt.mpr ha.le), ite_eq_left ha]

@[simp]
theorem realSign_zero : realSign 0 = 0 := by
  rw [realSign_def, ite_eq_right (lt_irrefl 0), ite_eq_right (lt_irrefl 0)]

@[simp]
theorem realSign_mul_self_eq_abs (a : ℝ) : realSign a * a = |a| := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rw [realSign_neg ha, abs_of_neg ha]; ring
  · simp
  · rw [realSign_pos ha, abs_of_pos ha, one_mul]

/-- The real sign always has absolute value at most `1`. -/
theorem abs_realSign_le_one (a : ℝ) : |realSign a| ≤ 1 := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rw [realSign_neg ha]; norm_num
  · simp
  · rw [realSign_pos ha]; norm_num

/-- For any nonzero real number `a`, `|realSign a| = 1`. -/
theorem abs_realSign_of_ne_zero {a : ℝ} (ha : a ≠ 0) : |realSign a| = 1 := by
  rcases ha.lt_or_gt with h | h
  · rw [realSign_neg h]; norm_num
  · rw [realSign_pos h]; norm_num

@[simp]
theorem realSign_ne_zero_iff {a : ℝ} : realSign a ≠ 0 ↔ a ≠ 0 := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · simp [realSign_neg ha, ha.ne]
  · simp
  · simp [realSign_pos ha, ha.ne']

private lemma realSign_mul_self_one {a : ℝ} (ha : a ≠ 0) : realSign a * realSign a = 1 := by
  rcases ha.lt_or_gt with h | h
  · rw [realSign_neg h]; norm_num
  · rw [realSign_pos h]; norm_num

private lemma eq_realSign_of_mul_eq_abs {a v : ℝ} (ha : a ≠ 0) (h : v * a = |a|) :
    v = realSign a :=
  sub_eq_zero.mp ((mul_eq_zero.mp
    (by rw [sub_mul, h, realSign_mul_self_eq_abs, sub_self])).resolve_right ha)

private lemma eq_abs_mul_realSign_of_mul_eq_abs {a v : ℝ} (ha : a ≠ 0) (h : v * a = |v| * |a|) :
    v = |v| * realSign a :=
  sub_eq_zero.mp ((mul_eq_zero.mp
    (by rw [sub_mul, h, mul_assoc, realSign_mul_self_eq_abs, sub_self])).resolve_right ha)

private lemma inner_eq_sum {n : ℕ} (v z : EuclideanSpace ℝ (Fin n)) :
    ⟪v, z⟫_ℝ = ∑ i : Fin n, v.ofLp i * z.ofLp i := by
  rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]

private lemma innerₗ_apply_eq {n : ℕ} (v z : EuclideanSpace ℝ (Fin n)) :
    (innerₗ (EuclideanSpace ℝ (Fin n))) v z = ⟪v, z⟫_ℝ := rfl

private lemma ofLp_single_apply {n : ℕ} (i j : Fin n) (a : ℝ) :
    (EuclideanSpace.single i a).ofLp j = if j = i then a else 0 := by
  rw [PiLp.ofLp_single, Pi.single_apply]

end RealSign

/-! ### 2. Sorted $\ell_1$ norm, OSCAR weights, dual ball, and index sets -/

section Definitions

/-- Decreasing rearrangement $(|x|_{(1)}, \dots, |x|_{(n)})$ of the coordinatewise absolute values
of `x : EuclideanSpace ℝ (Fin n)`. -/
noncomputable def absSorted {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : Fin n → ℝ :=
  TauCeti.decSort (fun i ↦ |x.ofLp i|)

/-- Definitional unfolding of `absSorted`. -/
theorem absSorted_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    absSorted x = TauCeti.decSort (fun i ↦ |x.ofLp i|) := by rw [absSorted]

/-- Coordinate evaluation of `absSorted`. -/
theorem absSorted_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    absSorted x i = TauCeti.decSort (fun j ↦ |x.ofLp j|) i := by rw [absSorted]

/-- `absSorted x` is antitone (nonincreasing). -/
theorem absSorted_antitone {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : Antitone (absSorted x) :=
  TauCeti.decSort_antitone _

/-- Every coordinate of `absSorted x` is nonnegative. -/
theorem absSorted_nonneg {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    0 ≤ absSorted x i := by
  rw [absSorted_apply, TauCeti.decSort_eq_comp_sortDesc]; exact abs_nonneg _

@[simp]
theorem absSorted_zero {n : ℕ} : absSorted (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  rw [absSorted_def]
  have h0 : (fun i : Fin n ↦ |(0 : EuclideanSpace ℝ (Fin n)).ofLp i|) = 0 := by ext i; simp
  rw [h0]; exact TauCeti.decSort_eq_self_of_antitone antitone_const

/-- The sorted $\ell_1$ (SLOPE) norm $g(x) = \sum_{i=1}^n \lambda_i |x|_{(i)}$
(Section 4, Eq. (7)). -/
noncomputable def sortedL1Norm {n : ℕ} (lam : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, lam i * absSorted x i

/-- Definitional unfolding of `sortedL1Norm`. -/
theorem sortedL1Norm_def {n : ℕ} (lam : Fin n → ℝ) :
    sortedL1Norm lam = fun x ↦ ∑ i : Fin n, lam i * absSorted x i := by ext x; rw [sortedL1Norm]

/-- Pointwise evaluation of `sortedL1Norm`. -/
theorem sortedL1Norm_apply {n : ℕ} (lam : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    sortedL1Norm lam x = ∑ i : Fin n, lam i * absSorted x i := by rw [sortedL1Norm]

@[simp]
theorem sortedL1Norm_zero {n : ℕ} (lam : Fin n → ℝ) :
    sortedL1Norm lam (0 : EuclideanSpace ℝ (Fin n)) = 0 := by simp [sortedL1Norm_apply]

/-- Extended-real sorted $\ell_1$ regularizer $g(x) = \sum_{i=1}^n \lambda_i |x|_{(i)}$
(Section 4, Eq. (7)). -/
noncomputable def sortedL1Fun {n : ℕ} (lam : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  (sortedL1Norm lam x : EReal)

/-- Definitional unfolding of `sortedL1Fun`. -/
theorem sortedL1Fun_def {n : ℕ} (lam : Fin n → ℝ) :
    sortedL1Fun lam = fun x ↦ (sortedL1Norm lam x : EReal) := by ext x; rw [sortedL1Fun]

@[simp]
theorem sortedL1Fun_apply {n : ℕ} (lam : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    sortedL1Fun lam x = (sortedL1Norm lam x : EReal) := by rw [sortedL1Fun]

/-- OSCAR weight sequence $\lambda_i = w_1 + w_2 (n - 1 - i)$ (0-indexed). -/
def oscarWeights (n : ℕ) (w₁ w₂ : ℝ) (i : Fin n) : ℝ :=
  w₁ + w₂ * (n - 1 - i.val : ℝ)

/-- Definitional unfolding of `oscarWeights`. -/
theorem oscarWeights_def (n : ℕ) (w₁ w₂ : ℝ) :
    oscarWeights n w₁ w₂ = fun i ↦ w₁ + w₂ * (n - 1 - i.val : ℝ) := by ext i; rw [oscarWeights]

@[simp]
theorem oscarWeights_apply (n : ℕ) (w₁ w₂ : ℝ) (i : Fin n) :
    oscarWeights n w₁ w₂ i = w₁ + w₂ * (n - 1 - i.val : ℝ) := by rw [oscarWeights]

/-- For `0 ≤ w₂`, the OSCAR weights are antitone (nonincreasing). -/
theorem antitone_oscarWeights (n : ℕ) (w₁ : ℝ) {w₂ : ℝ} (hw₂ : 0 ≤ w₂) :
    Antitone (oscarWeights n w₁ w₂) := fun i j hij ↦ by
  simp only [oscarWeights_apply]
  have hij' : (i.val : ℝ) ≤ (j.val : ℝ) := Nat.cast_le.mpr hij
  nlinarith

/-- For `0 ≤ w₁` and `0 ≤ w₂`, the OSCAR weights are nonnegative. -/
theorem nonneg_oscarWeights (n : ℕ) {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (i : Fin n) :
    0 ≤ oscarWeights n w₁ w₂ i := by
  simp only [oscarWeights_apply]
  have hi : (i.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast i.isLt
  nlinarith

/-- Sum of the `k.val + 1` largest absolute coordinates of `z`: $s_k(z) = \sum_{i \le k} |z|_{(i)}$.
-/
noncomputable def topKAbsSum {n : ℕ} (k : Fin n) (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i ∈ Finset.univ.filter (· ≤ k), absSorted z i

/-- Definitional unfolding of `topKAbsSum`. -/
theorem topKAbsSum_def {n : ℕ} (k : Fin n) :
    topKAbsSum k = fun z ↦ ∑ i ∈ Finset.univ.filter (· ≤ k), absSorted z i := by
  ext z; rw [topKAbsSum]

/-- Pointwise evaluation of `topKAbsSum`. -/
theorem topKAbsSum_apply {n : ℕ} (k : Fin n) (z : EuclideanSpace ℝ (Fin n)) :
    topKAbsSum k z = ∑ i ∈ Finset.univ.filter (· ≤ k), absSorted z i := by rw [topKAbsSum]

@[simp]
theorem topKAbsSum_zero {n : ℕ} (k : Fin n) :
    topKAbsSum k (0 : EuclideanSpace ℝ (Fin n)) = 0 := by simp [topKAbsSum_apply]

/-- Cumulative weight sum $\Lambda_k = \sum_{i \le k} \lambda_i$. -/
def cumWeight {n : ℕ} (lam : Fin n → ℝ) (k : Fin n) : ℝ :=
  ∑ i ∈ Finset.univ.filter (· ≤ k), lam i

/-- Definitional unfolding of `cumWeight`. -/
theorem cumWeight_def {n : ℕ} (lam : Fin n → ℝ) :
    cumWeight lam = fun k ↦ ∑ i ∈ Finset.univ.filter (· ≤ k), lam i := by ext k; rw [cumWeight]

/-- Pointwise evaluation of `cumWeight`. -/
theorem cumWeight_apply {n : ℕ} (lam : Fin n → ℝ) (k : Fin n) :
    cumWeight lam k = ∑ i ∈ Finset.univ.filter (· ≤ k), lam i := by rw [cumWeight]

/-- The dual unit ball $C_\lambda = \{z \mid \forall k,\, s_k(z) \le \Lambda_k\}$
(Section 4, Eq. (8)). -/
def sortedL1DualBall {n : ℕ} (lam : Fin n → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {z | ∀ k : Fin n, topKAbsSum k z ≤ cumWeight lam k}

/-- Definitional unfolding of `sortedL1DualBall`. -/
theorem sortedL1DualBall_def {n : ℕ} (lam : Fin n → ℝ) :
    sortedL1DualBall lam = {z | ∀ k : Fin n, topKAbsSum k z ≤ cumWeight lam k} := by
  rw [sortedL1DualBall]

@[simp]
theorem mem_sortedL1DualBall_iff {n : ℕ} {lam : Fin n → ℝ} {z : EuclideanSpace ℝ (Fin n)} :
    z ∈ sortedL1DualBall lam ↔ ∀ k : Fin n, topKAbsSum k z ≤ cumWeight lam k := by
  rw [sortedL1DualBall_def]; rfl

/-- The active index set $A(z) = \{k \mid s_k(z) = \Lambda_k\}$ (Section 4, Eq. (9)). -/
noncomputable def sortedL1ActiveSet {n : ℕ} (lam : Fin n → ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    Finset (Fin n) :=
  Finset.univ.filter fun k ↦ topKAbsSum k z = cumWeight lam k

/-- Definitional unfolding of `sortedL1ActiveSet`. -/
theorem sortedL1ActiveSet_def {n : ℕ} (lam : Fin n → ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    sortedL1ActiveSet lam z = Finset.univ.filter fun k ↦ topKAbsSum k z = cumWeight lam k := by
  rw [sortedL1ActiveSet]

@[simp]
theorem mem_sortedL1ActiveSet_iff {n : ℕ} {lam : Fin n → ℝ} {z : EuclideanSpace ℝ (Fin n)}
    {k : Fin n} : k ∈ sortedL1ActiveSet lam z ↔ topKAbsSum k z = cumWeight lam k := by
  simp [sortedL1ActiveSet_def]

/-- Indices strictly exceeding $|z|_{(k)}$: $T_k = \{i \mid |z_i| > |z|_{(k)}\}$. -/
noncomputable def topKStrictAbove {n : ℕ} (k : Fin n) (z : EuclideanSpace ℝ (Fin n)) :
    Finset (Fin n) :=
  Finset.univ.filter fun i ↦ absSorted z k < |z.ofLp i|

/-- Definitional unfolding of `topKStrictAbove`. -/
theorem topKStrictAbove_def {n : ℕ} (k : Fin n) (z : EuclideanSpace ℝ (Fin n)) :
    topKStrictAbove k z = Finset.univ.filter fun i ↦ absSorted z k < |z.ofLp i| := by
  rw [topKStrictAbove]

@[simp]
theorem mem_topKStrictAbove_iff {n : ℕ} {k : Fin n} {z : EuclideanSpace ℝ (Fin n)} {i : Fin n} :
    i ∈ topKStrictAbove k z ↔ absSorted z k < |z.ofLp i| := by simp [topKStrictAbove_def]

/-- Indices equal to $|z|_{(k)}$: $E_k = \{i \mid |z_i| = |z|_{(k)}\}$. -/
noncomputable def topKEqual {n : ℕ} (k : Fin n) (z : EuclideanSpace ℝ (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ |z.ofLp i| = absSorted z k

/-- Definitional unfolding of `topKEqual`. -/
theorem topKEqual_def {n : ℕ} (k : Fin n) (z : EuclideanSpace ℝ (Fin n)) :
    topKEqual k z = Finset.univ.filter fun i ↦ |z.ofLp i| = absSorted z k := by rw [topKEqual]

@[simp]
theorem mem_topKEqual_iff {n : ℕ} {k : Fin n} {z : EuclideanSpace ℝ (Fin n)} {i : Fin n} :
    i ∈ topKEqual k z ↔ |z.ofLp i| = absSorted z k := by simp [topKEqual_def]

/-- Indices strictly below $|z|_{(k)}$: $R_k = \{i \mid |z_i| < |z|_{(k)}\}$. -/
noncomputable def topKStrictBelow {n : ℕ} (k : Fin n) (z : EuclideanSpace ℝ (Fin n)) :
    Finset (Fin n) :=
  Finset.univ.filter fun i ↦ |z.ofLp i| < absSorted z k

/-- Definitional unfolding of `topKStrictBelow`. -/
theorem topKStrictBelow_def {n : ℕ} (k : Fin n) (z : EuclideanSpace ℝ (Fin n)) :
    topKStrictBelow k z = Finset.univ.filter fun i ↦ |z.ofLp i| < absSorted z k := by
  rw [topKStrictBelow]

@[simp]
theorem mem_topKStrictBelow_iff {n : ℕ} {k : Fin n} {z : EuclideanSpace ℝ (Fin n)} {i : Fin n} :
    i ∈ topKStrictBelow k z ↔ |z.ofLp i| < absSorted z k := by simp [topKStrictBelow_def]

/-- Dual set $\{v \mid \|v\|_\infty \le 1 \land \|v\|_1 \le k + 1\}$ for $s_k$
(Section 4, Eq. (11)). -/
def topKDualSet {n : ℕ} (k : Fin n) : Set (EuclideanSpace ℝ (Fin n)) :=
  {v | (∀ i, |v.ofLp i| ≤ 1) ∧ ∑ i, |v.ofLp i| ≤ (k.val + 1 : ℝ)}

/-- Definitional unfolding of `topKDualSet`. -/
theorem topKDualSet_def {n : ℕ} (k : Fin n) :
    topKDualSet k = {v | (∀ i, |v.ofLp i| ≤ 1) ∧ ∑ i, |v.ofLp i| ≤ (k.val + 1 : ℝ)} := by
  rw [topKDualSet]

@[simp]
theorem mem_topKDualSet_iff {n : ℕ} {k : Fin n} {v : EuclideanSpace ℝ (Fin n)} :
    v ∈ topKDualSet k ↔ (∀ i, |v.ofLp i| ≤ 1) ∧ ∑ i, |v.ofLp i| ≤ (k.val + 1 : ℝ) := by
  rw [topKDualSet_def]; rfl

end Definitions

/-! ### 3. Index-set partition and support-function representation of $s_k$ -/

section TopKSupportFun

private lemma card_filter_le {n : ℕ} (k : Fin n) :
    (Finset.univ.filter (· ≤ k)).card = k.val + 1 := by
  have hbij : Finset.univ.filter (· ≤ k) =
      Finset.univ.map (Fin.castLEEmb (Nat.succ_le_of_lt k.isLt)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
    exact ⟨fun hi ↦ ⟨⟨i.val, Nat.lt_succ_of_le hi⟩, rfl⟩,
      fun ⟨j, hj⟩ ↦ hj ▸ Nat.le_of_lt_succ j.isLt⟩
  rw [hbij, Finset.card_map, Finset.card_fin]

private lemma card_filter_lt {n : ℕ} (k : Fin n) :
    (Finset.univ.filter (· < k)).card = k.val := by
  have hbij : Finset.univ.filter (· < k) = Finset.univ.map (Fin.castLEEmb k.isLt.le) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
    exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  rw [hbij, Finset.card_map, Finset.card_fin]

private lemma topKAbsSum_eq_prefixSum {n : ℕ} (k : Fin n) (z : EuclideanSpace ℝ (Fin n)) :
    topKAbsSum k z = TauCeti.prefixSum (k.val + 1) (absSorted z) := by
  rw [topKAbsSum_apply, TauCeti.prefixSum_def]
  refine Finset.sum_congr (by ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    Fin.le_def, Nat.lt_succ_iff]) fun _ _ ↦ rfl

private lemma absSorted_eq_of_sortDesc {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    absSorted z j = |z.ofLp (Tuple.sortDesc (fun i ↦ |z.ofLp i|) j)| := by
  rw [absSorted_apply, TauCeti.decSort_eq_comp_sortDesc]; rfl

/-- The set $E_k = \{i \mid |z_i| = |z|_{(k)}\}$ is always nonempty. -/
theorem topKEqual_nonempty {n : ℕ} (k : Fin n) (z : EuclideanSpace ℝ (Fin n)) :
    (topKEqual k z).Nonempty :=
  ⟨Tuple.sortDesc (fun i ↦ |z.ofLp i|) k,
    mem_topKEqual_iff.mpr (absSorted_eq_of_sortDesc z k).symm⟩

/-- Cardinality upper bound $|T_k| \le k$ (0-indexed). -/
theorem topKStrictAbove_card_le {n : ℕ} (k : Fin n) (z : EuclideanSpace ℝ (Fin n)) :
    (topKStrictAbove k z).card ≤ k.val := by
  set σ := Tuple.sortDesc (fun i ↦ |z.ofLp i|)
  have hsub : topKStrictAbove k z ⊆ (Finset.univ.filter (· < k)).map σ.toEmbedding := by
    intro i hi
    rw [mem_topKStrictAbove_iff] at hi
    refine Finset.mem_map.mpr ⟨σ.symm i, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hge
    have hle := absSorted_antitone z (not_lt.mp hge)
    rw [absSorted_eq_of_sortDesc] at hle
    simp only [σ, Equiv.apply_symm_apply] at hle
    linarith
  exact (Finset.card_le_card hsub).trans (by rw [Finset.card_map, card_filter_lt])

/-- Cardinality lower bound $k + 1 \le |T_k| + |E_k|$ (0-indexed). -/
theorem le_card_topKStrictAbove_add_topKEqual {n : ℕ} (k : Fin n) (z : EuclideanSpace ℝ (Fin n)) :
    k.val + 1 ≤ (topKStrictAbove k z).card + (topKEqual k z).card := by
  set σ := Tuple.sortDesc (fun i ↦ |z.ofLp i|)
  have hdisj : Disjoint (topKStrictAbove k z) (topKEqual k z) :=
    Finset.disjoint_left.mpr fun i h1 h2 ↦ by
      rw [mem_topKStrictAbove_iff] at h1; rw [mem_topKEqual_iff] at h2; linarith
  have hsub : (Finset.univ.filter (· ≤ k)).map σ.toEmbedding ⊆
      topKStrictAbove k z ∪ topKEqual k z := by
    rintro i hi
    rcases Finset.mem_map.mp hi with ⟨j, hj, rfl⟩
    have hge : absSorted z k ≤ |z.ofLp (σ j)| := by
      rw [← absSorted_eq_of_sortDesc]; exact absSorted_antitone z (Finset.mem_filter.mp hj).2
    rcases hge.eq_or_lt with heq | hlt
    · exact Finset.mem_union_right _ (mem_topKEqual_iff.mpr heq.symm)
    · exact Finset.mem_union_left _ (mem_topKStrictAbove_iff.mpr hlt)
  rw [← Finset.card_union_of_disjoint hdisj]
  calc k.val + 1 = ((Finset.univ.filter (· ≤ k)).map σ.toEmbedding).card := by
        rw [Finset.card_map, card_filter_le]
    _ ≤ (topKStrictAbove k z ∪ topKEqual k z).card := Finset.card_le_card hsub

private lemma sum_univ_partition_topK {n : ℕ} (k : Fin n) (z : EuclideanSpace ℝ (Fin n))
    (f : Fin n → ℝ) :
    ∑ i : Fin n, f i =
      ∑ i ∈ topKStrictAbove k z, f i + ∑ i ∈ topKEqual k z, f i +
        ∑ i ∈ topKStrictBelow k z, f i := by
  have h12 : Disjoint (topKStrictAbove k z) (topKEqual k z) :=
    Finset.disjoint_left.mpr fun i h1 h2 ↦ by
      rw [mem_topKStrictAbove_iff] at h1; rw [mem_topKEqual_iff] at h2; linarith
  have h123 : Disjoint (topKStrictAbove k z ∪ topKEqual k z) (topKStrictBelow k z) :=
    Finset.disjoint_left.mpr fun i h1 h2 ↦ by
      rw [mem_topKStrictBelow_iff] at h2
      rcases Finset.mem_union.mp h1 with h | h
      · rw [mem_topKStrictAbove_iff] at h; linarith
      · rw [mem_topKEqual_iff] at h; linarith
  have huniv : topKStrictAbove k z ∪ topKEqual k z ∪ topKStrictBelow k z = Finset.univ := by
    ext i
    simp only [Finset.mem_union, mem_topKStrictAbove_iff, mem_topKEqual_iff,
      mem_topKStrictBelow_iff, Finset.mem_univ, iff_true]
    rcases lt_trichotomy (|z.ofLp i|) (absSorted z k) with h | h | h
    · exact .inr h
    · exact .inl (.inr h)
    · exact .inl (.inl h)
  rw [← huniv, Finset.sum_union h123, Finset.sum_union h12]

private lemma topKAbsSum_eq_sum_topKStrictAbove_add {n : ℕ} (k : Fin n)
    (z : EuclideanSpace ℝ (Fin n)) :
    topKAbsSum k z =
      ∑ i ∈ topKStrictAbove k z, |z.ofLp i| +
        ((k.val + 1 : ℝ) - (topKStrictAbove k z).card) * absSorted z k := by
  set σ := Tuple.sortDesc (fun i ↦ |z.ofLp i|)
  set S₀ : Finset (Fin n) := (Finset.univ.filter (· ≤ k)).map σ.toEmbedding
  have hS₀_card : S₀.card = k.val + 1 := by rw [Finset.card_map, card_filter_le]
  have hS₀_sum : topKAbsSum k z = ∑ i ∈ S₀, |z.ofLp i| := by
    rw [topKAbsSum_apply, Finset.sum_map]
    exact Finset.sum_congr rfl fun j _ ↦ absSorted_eq_of_sortDesc z j
  have hT_sub : topKStrictAbove k z ⊆ S₀ := by
    intro i hi
    rw [mem_topKStrictAbove_iff] at hi
    refine Finset.mem_map.mpr ⟨σ.symm i, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hgt
    have hle := absSorted_antitone z (le_of_lt (not_le.mp hgt))
    rw [absSorted_eq_of_sortDesc] at hle
    simp only [σ, Equiv.apply_symm_apply] at hle
    linarith
  have hsdiff_eq : ∀ i ∈ S₀ \ topKStrictAbove k z, |z.ofLp i| = absSorted z k := by
    intro i hi
    rcases Finset.mem_sdiff.mp hi with ⟨hiS, hiT⟩
    rcases Finset.mem_map.mp hiS with ⟨j, hj, rfl⟩
    have hge : absSorted z k ≤ |z.ofLp (σ j)| := by
      rw [← absSorted_eq_of_sortDesc]; exact absSorted_antitone z (Finset.mem_filter.mp hj).2
    exact le_antisymm (not_lt.mp (by rwa [mem_topKStrictAbove_iff] at hiT)) hge
  have hcard_sdiff : ((S₀ \ topKStrictAbove k z).card : ℝ) =
      (k.val + 1 : ℝ) - (topKStrictAbove k z).card := by
    have h1 : (S₀ \ topKStrictAbove k z).card + (topKStrictAbove k z).card = k.val + 1 := by
      rw [Finset.card_sdiff_add_card_eq_card hT_sub, hS₀_card]
    have h2 : ((S₀ \ topKStrictAbove k z).card : ℝ) + (topKStrictAbove k z).card = k.val + 1 := by
      exact_mod_cast h1
    linarith
  rw [hS₀_sum, ← Finset.sum_sdiff hT_sub, add_comm,
    Finset.sum_congr rfl hsdiff_eq, Finset.sum_const, nsmul_eq_mul, hcard_sdiff]

private lemma topKAbsSum_sub_sum_abs_mul {n : ℕ} (k : Fin n) (v z : EuclideanSpace ℝ (Fin n)) :
    topKAbsSum k z - ∑ i : Fin n, |v.ofLp i| * |z.ofLp i| =
      ∑ i ∈ topKStrictAbove k z, (1 - |v.ofLp i|) * (|z.ofLp i| - absSorted z k) +
        ((k.val + 1 : ℝ) - ∑ i : Fin n, |v.ofLp i|) * absSorted z k +
        ∑ i ∈ topKStrictBelow k z, |v.ofLp i| * (absSorted z k - |z.ofLp i|) := by
  rw [topKAbsSum_eq_sum_topKStrictAbove_add k z,
    sum_univ_partition_topK k z (fun i ↦ |v.ofLp i| * |z.ofLp i|),
    sum_univ_partition_topK k z (fun i ↦ |v.ofLp i|)]
  have hE : ∑ i ∈ topKEqual k z, |v.ofLp i| * |z.ofLp i| =
      (∑ i ∈ topKEqual k z, |v.ofLp i|) * absSorted z k := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i hi ↦ by rw [mem_topKEqual_iff.mp hi]
  have hT : ∑ i ∈ topKStrictAbove k z, (1 - |v.ofLp i|) * (|z.ofLp i| - absSorted z k) =
      ∑ i ∈ topKStrictAbove k z, |z.ofLp i| - ∑ i ∈ topKStrictAbove k z, |v.ofLp i| * |z.ofLp i| -
        (topKStrictAbove k z).card * absSorted z k +
        (∑ i ∈ topKStrictAbove k z, |v.ofLp i|) * absSorted z k := by
    rw [Finset.sum_congr rfl (fun _ _ ↦ by ring : ∀ i ∈ topKStrictAbove k z,
        (1 - |v.ofLp i|) * (|z.ofLp i| - absSorted z k) =
          |z.ofLp i| - |v.ofLp i| * |z.ofLp i| - absSorted z k + |v.ofLp i| * absSorted z k),
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul]
  have hR : ∑ i ∈ topKStrictBelow k z, |v.ofLp i| * (absSorted z k - |z.ofLp i|) =
      (∑ i ∈ topKStrictBelow k z, |v.ofLp i|) * absSorted z k -
        ∑ i ∈ topKStrictBelow k z, |v.ofLp i| * |z.ofLp i| := by
    rw [Finset.sum_congr rfl (fun _ _ ↦ by ring : ∀ i ∈ topKStrictBelow k z,
        |v.ofLp i| * (absSorted z k - |z.ofLp i|) =
          |v.ofLp i| * absSorted z k - |v.ofLp i| * |z.ofLp i|),
      Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [hE, hT, hR]; ring

private def signedIndicator {n : ℕ} (S : Finset (Fin n)) (σ : Fin n → Bool) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ if i ∈ S then (if σ i then (1 : ℝ) else -1) else 0

private lemma inner_signedIndicator {n : ℕ} (S : Finset (Fin n)) (σ : Fin n → Bool)
    (z : EuclideanSpace ℝ (Fin n)) :
    ⟪signedIndicator S σ, z⟫_ℝ = ∑ i ∈ S, (if σ i then (1 : ℝ) else -1) * z.ofLp i := by
  rw [inner_eq_sum]
  calc ∑ i : Fin n, (signedIndicator S σ).ofLp i * z.ofLp i
      = ∑ i : Fin n, if i ∈ S then (if σ i then (1 : ℝ) else -1) * z.ofLp i else 0 :=
          Finset.sum_congr rfl fun i _ ↦ by simp only [signedIndicator]; split_ifs <;> simp
    _ = ∑ i ∈ S, (if σ i then (1 : ℝ) else -1) * z.ofLp i := by
          rw [Finset.sum_ite_mem, Finset.univ_inter]

private lemma signedIndicator_mem_topKDualSet {n : ℕ} {k : Fin n} {S : Finset (Fin n)}
    (hS : S.card = k.val + 1) (σ : Fin n → Bool) :
    signedIndicator S σ ∈ topKDualSet k := by
  rw [mem_topKDualSet_iff]
  refine ⟨fun i ↦ by simp only [signedIndicator]; split_ifs <;> norm_num, ?_⟩
  have habs : ∀ i : Fin n, |(signedIndicator S σ).ofLp i| = if i ∈ S then (1 : ℝ) else 0 :=
    fun i ↦ by simp only [signedIndicator]; split_ifs <;> norm_num
  simp_rw [habs, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one,
    hS]
  push_cast; exact le_rfl

private lemma inner_le_topKAbsSum {n : ℕ} {k : Fin n} {v : EuclideanSpace ℝ (Fin n)}
    (hv : v ∈ topKDualSet k) (z : EuclideanSpace ℝ (Fin n)) :
    ⟪v, z⟫_ℝ ≤ topKAbsSum k z := by
  rw [mem_topKDualSet_iff] at hv
  have h1 : ⟪v, z⟫_ℝ ≤ ∑ i : Fin n, |v.ofLp i| * |z.ofLp i| := by
    rw [inner_eq_sum]
    exact Finset.sum_le_sum fun i _ ↦ (le_abs_self _).trans_eq (abs_mul _ _)
  have h2 : 0 ≤ topKAbsSum k z - ∑ i : Fin n, |v.ofLp i| * |z.ofLp i| := by
    rw [topKAbsSum_sub_sum_abs_mul]
    have hT : 0 ≤ ∑ i ∈ topKStrictAbove k z,
        (1 - |v.ofLp i|) * (|z.ofLp i| - absSorted z k) :=
      Finset.sum_nonneg fun i hi ↦ mul_nonneg (sub_nonneg.mpr (hv.1 i))
        (sub_nonneg.mpr (mem_topKStrictAbove_iff.mp hi).le)
    have hM : 0 ≤ ((k.val + 1 : ℝ) - ∑ i : Fin n, |v.ofLp i|) * absSorted z k :=
      mul_nonneg (sub_nonneg.mpr hv.2) (absSorted_nonneg z k)
    have hR : 0 ≤ ∑ i ∈ topKStrictBelow k z, |v.ofLp i| * (absSorted z k - |z.ofLp i|) :=
      Finset.sum_nonneg fun i hi ↦ mul_nonneg (abs_nonneg _)
        (sub_nonneg.mpr (mem_topKStrictBelow_iff.mp hi).le)
    linarith
  linarith

private lemma exists_signedIndicator_eq_topKAbsSum {n : ℕ} (k : Fin n)
    (z : EuclideanSpace ℝ (Fin n)) :
    ∃ (S : Finset (Fin n)) (σ : Fin n → Bool),
      S.card = k.val + 1 ∧ ⟪signedIndicator S σ, z⟫_ℝ = topKAbsSum k z := by
  classical
  set π := Tuple.sortDesc (fun i ↦ |z.ofLp i|)
  set S : Finset (Fin n) := (Finset.univ.filter (· ≤ k)).map π.toEmbedding
  let σ : Fin n → Bool := fun i ↦ decide (0 ≤ z.ofLp i)
  refine ⟨S, σ, by rw [Finset.card_map, card_filter_le], ?_⟩
  rw [inner_signedIndicator, topKAbsSum_apply, Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [absSorted_eq_of_sortDesc]
  simp only [Equiv.toEmbedding_apply, σ]
  by_cases h : 0 ≤ z.ofLp (π j)
  · simp [h, π, abs_of_nonneg h]
  · simp [h, π, abs_of_neg (not_le.mp h)]

/-- Finite signed-subset maximum representation of `topKAbsSum k z`: $s_k(z)$ is the maximum of
$\sum_{i \in S} \sigma_i z_i$ over all $(k+1)$-element subsets $S \subseteq \mathrm{Fin}\, n$ and
sign assignments $\sigma : \mathrm{Fin}\, n \to \{\pm 1\}$. -/
theorem topKAbsSum_eq_finset_sup {n : ℕ} (k : Fin n) (z : EuclideanSpace ℝ (Fin n)) :
    IsGreatest
      {r : ℝ | ∃ (S : Finset (Fin n)) (σ : Fin n → Bool),
        S.card = k.val + 1 ∧ r = ∑ i ∈ S, (if σ i then (1 : ℝ) else -1) * z.ofLp i}
      (topKAbsSum k z) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨S, σ, hS, heq⟩ := exists_signedIndicator_eq_topKAbsSum k z
    rw [inner_signedIndicator] at heq
    exact ⟨S, σ, hS, heq.symm⟩
  · rintro r ⟨S, σ, hS, rfl⟩
    rw [← inner_signedIndicator]
    exact inner_le_topKAbsSum (signedIndicator_mem_topKDualSet hS σ) z

/-- Real-valued maximum characterization of $s_k(z)$ over `topKDualSet k` (Section 4, Eq. (11)). -/
theorem isGreatest_inner_topKDualSet {n : ℕ} (k : Fin n) (z : EuclideanSpace ℝ (Fin n)) :
    IsGreatest ((fun v ↦ ⟪v, z⟫_ℝ) '' topKDualSet k) (topKAbsSum k z) := by
  refine ⟨?_, by rintro _ ⟨v, hv, rfl⟩; exact inner_le_topKAbsSum hv z⟩
  obtain ⟨S, σ, hS, heq⟩ := exists_signedIndicator_eq_topKAbsSum k z
  exact ⟨signedIndicator S σ, signedIndicator_mem_topKDualSet hS σ, heq⟩

/-- Support-function representation of $s_k$: $(s_k(z) : \overline{\mathbb{R}}) =
\sigma_{\mathrm{topKDualSet}\, k}(z)$ (Section 4, Eq. (11)). -/
theorem topKAbsSum_eq_supportFun {n : ℕ} (k : Fin n) (z : EuclideanSpace ℝ (Fin n)) :
    (topKAbsSum k z : EReal) =
      VariationalAnalysis.supportFun (innerₗ _) (topKDualSet k) z := by
  obtain ⟨⟨v₀, hv₀, heq⟩, hmax⟩ := isGreatest_inner_topKDualSet k z
  refine le_antisymm ?_ ((VariationalAnalysis.supportFun_le_iff (innerₗ _)).mpr fun v hv ↦ ?_)
  · rw [← heq]; exact VariationalAnalysis.le_supportFun (innerₗ _) hv₀ z
  · exact EReal.coe_le_coe_iff.mpr (hmax ⟨v, hv, rfl⟩)

end TopKSupportFun

/-! ### 4. Polyhedrality, Fenchel conjugate, and normal cone of $C_\lambda$ -/

section ConjugateAndNormalCone

private abbrev DualHalfspaceIdx (n : ℕ) :=
  Σ k : Fin n, {S : Finset (Fin n) // S.card = k.val + 1} × (Fin n → Bool)

private def dualHalfspaceNormal {n : ℕ} (idx : DualHalfspaceIdx n) : EuclideanSpace ℝ (Fin n) :=
  signedIndicator idx.2.1.1 idx.2.2

private def dualHalfspaceRHS {n : ℕ} (lam : Fin n → ℝ) (idx : DualHalfspaceIdx n) : ℝ :=
  cumWeight lam idx.1

private lemma sortedL1DualBall_eq_halfspaceInter {n : ℕ} (lam : Fin n → ℝ) :
    sortedL1DualBall lam =
      {z : EuclideanSpace ℝ (Fin n) |
        ∀ idx : DualHalfspaceIdx n, ⟪dualHalfspaceNormal idx, z⟫_ℝ ≤ dualHalfspaceRHS lam idx} := by
  ext z
  simp only [mem_sortedL1DualBall_iff, Set.mem_ofPred_eq]
  refine ⟨fun hz idx ↦ (inner_le_topKAbsSum
    (signedIndicator_mem_topKDualSet idx.2.1.2 idx.2.2) z).trans (hz idx.1), fun hz k ↦ ?_⟩
  obtain ⟨S, σ, hS, heq⟩ := exists_signedIndicator_eq_topKAbsSum k z
  rw [← heq]; exact hz ⟨k, ⟨S, hS⟩, σ⟩

/-- The dual unit ball $C_\lambda$ is a convex polyhedron (Section 4, Eq. (8)). -/
theorem isConvexPolyhedron_sortedL1DualBall {n : ℕ} (lam : Fin n → ℝ) :
    TauCeti.IsConvexPolyhedron (sortedL1DualBall lam) := by
  rw [sortedL1DualBall_eq_halfspaceInter lam]
  exact TauCeti.isConvexPolyhedron_halfspaceInter dualHalfspaceNormal (dualHalfspaceRHS lam)

private lemma sum_mul_eq_abel_sum {n : ℕ} (u v : Fin n → ℝ) :
    let d : Fin n → ℝ := fun j ↦
      if h : j.val + 1 < n then v j - v ⟨j.val + 1, h⟩ else v j
    ∑ i : Fin n, u i * v i = ∑ j : Fin n, d j * ∑ i ∈ Finset.univ.filter (· ≤ j), u i := by
  intro d
  have hdown : ∀ m : ℕ, ∀ (j : Fin n), n - 1 - j.val = m →
      v j = ∑ r ∈ Finset.univ.filter (j ≤ ·), d r := by
    intro m
    induction m with
    | zero =>
      intro j hj
      have hnot : ¬ j.val + 1 < n := by omega
      have hfilt : Finset.univ.filter (j ≤ ·) = {j} := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.le_def, Fin.ext_iff]; omega
      rw [hfilt, Finset.sum_singleton]; simp [d, hnot]
    | succ m ih =>
      intro j hj
      have hlt : j.val + 1 < n := by omega
      set j' : Fin n := ⟨j.val + 1, hlt⟩
      have hsplit : Finset.univ.filter (j ≤ ·) = insert j (Finset.univ.filter (j' ≤ ·)) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.le_def, Fin.ext_iff, j']; omega
      have hnotmem : j ∉ Finset.univ.filter (j' ≤ ·) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, j']; omega
      rw [hsplit, Finset.sum_insert hnotmem, ← ih j' (by simp only [j']; omega)]; simp [d, hlt, j']
  calc ∑ i : Fin n, u i * v i
      = ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i ≤ ·), u i * d j :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hdown _ i rfl, Finset.mul_sum]
    _ = ∑ i : Fin n, ∑ j : Fin n, if i ≤ j then u i * d j else 0 :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_filter _ _
    _ = ∑ j : Fin n, ∑ i : Fin n, if i ≤ j then u i * d j else 0 := Finset.sum_comm
    _ = ∑ j : Fin n, d j * ∑ i ∈ Finset.univ.filter (· ≤ j), u i :=
          Finset.sum_congr rfl fun _ _ ↦ by
            rw [← Finset.sum_filter, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- The sorted $\ell_1$ regularizer $g$ equals the support function of $C_\lambda$
(Section 4, Eq. (8)). -/
theorem sortedL1Fun_eq_supportFun {n : ℕ} {lam : Fin n → ℝ}
    (hlam_anti : Antitone lam) (hlam_nonneg : ∀ i, 0 ≤ lam i) :
    sortedL1Fun lam = VariationalAnalysis.supportFun (innerₗ _) (sortedL1DualBall lam) := by
  classical
  ext x
  rw [sortedL1Fun_apply]
  set π := Tuple.sortDesc (fun i ↦ |x.ofLp i|)
  let z₀ : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 fun i ↦ (if 0 ≤ x.ofLp i then (1 : ℝ) else -1) * lam (π.symm i)
  have hz₀_mem : z₀ ∈ sortedL1DualBall lam := by
    rw [mem_sortedL1DualBall_iff]; intro k
    have habs : (fun i ↦ |z₀.ofLp i|) = lam ∘ π.symm := by
      ext i; simp only [z₀, Function.comp_apply, abs_mul]
      rw [show |if 0 ≤ x.ofLp i then (1 : ℝ) else -1| = 1 by split_ifs <;> norm_num, one_mul,
        abs_of_nonneg (hlam_nonneg _)]
    have hsort : absSorted z₀ = lam := by
      rw [absSorted_def, habs, TauCeti.decSort_comp_perm,
        TauCeti.decSort_eq_self_of_antitone hlam_anti]
    rw [topKAbsSum_apply, cumWeight_apply, hsort]
  have hz₀_inner : ⟪z₀, x⟫_ℝ = sortedL1Norm lam x := by
    rw [inner_eq_sum, sortedL1Norm_apply]
    calc ∑ i : Fin n, z₀.ofLp i * x.ofLp i
        = ∑ i : Fin n, lam (π.symm i) * |x.ofLp i| := Finset.sum_congr rfl fun i _ ↦ by
            simp only [z₀]; by_cases h : 0 ≤ x.ofLp i
            · simp [h, abs_of_nonneg h, mul_comm]
            · rw [ite_eq_right h, abs_of_neg (not_le.mp h)]; ring
      _ = ∑ j : Fin n, lam j * |x.ofLp (π j)| := Fintype.sum_equiv π.symm _ _ fun _ ↦ by simp
      _ = ∑ j : Fin n, lam j * absSorted x j :=
            Finset.sum_congr rfl fun j _ ↦ by rw [absSorted_eq_of_sortDesc]
  refine le_antisymm ?_ ((VariationalAnalysis.supportFun_le_iff (innerₗ _)).mpr fun z hz ↦ ?_)
  · rw [← hz₀_inner]; exact VariationalAnalysis.le_supportFun (innerₗ _) hz₀_mem x
  · rw [innerₗ_apply_eq, EReal.coe_le_coe_iff]
    rw [mem_sortedL1DualBall_iff] at hz
    have h1 : ⟪z, x⟫_ℝ ≤ ∑ i : Fin n, |z.ofLp (π i)| * absSorted x i := by
      rw [inner_eq_sum]
      calc ∑ i : Fin n, z.ofLp i * x.ofLp i
          ≤ ∑ i : Fin n, |z.ofLp i| * |x.ofLp i| :=
              Finset.sum_le_sum fun _ _ ↦ (le_abs_self _).trans_eq (abs_mul _ _)
        _ = ∑ i : Fin n, |z.ofLp (π i)| * absSorted x i :=
              (Fintype.sum_equiv π _ _ fun j ↦ by rw [absSorted_eq_of_sortDesc]).symm
    have h2 : ∑ i : Fin n, |z.ofLp (π i)| * absSorted x i ≤ sortedL1Norm lam x := by
      rw [sortedL1Norm_apply, sum_mul_eq_abel_sum (fun i ↦ |z.ofLp (π i)|) (absSorted x),
        sum_mul_eq_abel_sum lam (absSorted x)]
      refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (by
        dsimp only
        split_ifs with h
        · exact sub_nonneg.mpr (absSorted_antitone x (Fin.le_def.mpr (Nat.le_succ j.val)))
        · exact absSorted_nonneg x j)
      set Sj : Finset (Fin n) := (Finset.univ.filter (· ≤ j)).map π.toEmbedding
      rw [show ∑ i ∈ Finset.univ.filter (· ≤ j), |z.ofLp (π i)| = ∑ m ∈ Sj, |z.ofLp m| by
        rw [Finset.sum_map]; rfl, ← cumWeight_apply]
      calc ∑ m ∈ Sj, |z.ofLp m|
          ≤ TauCeti.prefixSum Sj.card (absSorted z) :=
            TauCeti.sum_le_prefixSum_decSort (fun m ↦ |z.ofLp m|) Sj
        _ = topKAbsSum j z := by rw [Finset.card_map, card_filter_le, topKAbsSum_eq_prefixSum]
        _ ≤ cumWeight lam j := hz j
    exact h1.trans h2

/-- The Fenchel conjugate of the sorted $\ell_1$ regularizer $g$ is the indicator function of
$C_\lambda$ (Section 4, Eq. (8)). -/
theorem fenchelConjugate_sortedL1Fun {n : ℕ} {lam : Fin n → ℝ}
    (hlam_anti : Antitone lam) (hlam_nonneg : ∀ i, 0 ≤ lam i) :
    TauCeti.fenchelConjugate (innerₗ _) (sortedL1Fun lam) =
      VariationalAnalysis.charIndicator (sortedL1DualBall lam) := by
  rw [sortedL1Fun_eq_supportFun hlam_anti hlam_nonneg]
  exact VariationalAnalysis.fenchelConjugate_innerₗ_supportFun_eq_charIndicator
    (isConvexPolyhedron_sortedL1DualBall lam).convex
    (isConvexPolyhedron_sortedL1DualBall lam).isClosed

/-- Argmax characterization of the subdifferential of $s_k$ (Section 4, Eq. (13)):
$v \in \partial s_k(z)$ iff $v \in \mathrm{topKDualSet}\, k$ and $\langle v, z \rangle = s_k(z)$. -/
theorem subdifferential_topKAbsSum_eq_argmax {n : ℕ} (k : Fin n)
    (z v : EuclideanSpace ℝ (Fin n)) :
    v ∈ TauCeti.subdifferential (innerₗ _) (fun w ↦ (topKAbsSum k w : EReal)) z ↔
      v ∈ topKDualSet k ∧ ⟪v, z⟫_ℝ = topKAbsSum k z := by
  classical
  rw [TauCeti.mem_subdifferential_coe_iff]
  have hinner : ∀ w : EuclideanSpace ℝ (Fin n),
      (innerₗ (EuclideanSpace ℝ (Fin n))) (w - z) v = ⟪v, w⟫_ℝ - ⟪v, z⟫_ℝ := fun w ↦ by
    rw [innerₗ_apply_eq, real_inner_comm, inner_sub_right]
  simp_rw [hinner]
  constructor
  · intro hv
    have h0 : topKAbsSum k z ≤ ⟪v, z⟫_ℝ := by
      have h := hv 0; simp only [inner_zero_right, zero_sub, topKAbsSum_zero] at h; linarith
    have h2 : ⟪v, z⟫_ℝ ≤ topKAbsSum k z := by
      have h := hv ((2 : ℝ) • z)
      have hscale : topKAbsSum k ((2 : ℝ) • z) = 2 * topKAbsSum k z := by
        rw [topKAbsSum_apply, topKAbsSum_apply, Finset.mul_sum]
        have hsort : absSorted ((2 : ℝ) • z) = fun i ↦ 2 * absSorted z i := by
          have habs : (fun i ↦ |((2 : ℝ) • z).ofLp i|) = fun i ↦ 2 * |z.ofLp i| := by
            ext i; simp [abs_mul]
          rw [absSorted_def, habs, TauCeti.decSort_const_mul (by norm_num)]; rfl
        rw [hsort]
      rw [inner_smul_right, hscale] at h; linarith
    have heq : ⟪v, z⟫_ℝ = topKAbsSum k z := le_antisymm h2 h0
    have hdom : ∀ w : EuclideanSpace ℝ (Fin n), ⟪v, w⟫_ℝ ≤ topKAbsSum k w :=
      fun w ↦ by linarith [hv w]
    refine ⟨(mem_topKDualSet_iff).mpr ⟨fun i ↦ ?_, ?_⟩, heq⟩
    · let w : EuclideanSpace ℝ (Fin n) :=
        (if 0 ≤ v.ofLp i then (1 : ℝ) else -1) • EuclideanSpace.single i (1 : ℝ)
      have hw_inner : ⟪v, w⟫_ℝ = |v.ofLp i| := by
        rw [inner_smul_right, EuclideanSpace.inner_single_right]
        simp only [one_mul, RCLike.conj_to_real]
        split_ifs with hi
        · rw [one_mul, abs_of_nonneg hi]
        · rw [abs_of_neg (not_le.mp hi)]; ring
      have hw_top : topKAbsSum k w ≤ 1 := by
        rw [topKAbsSum_apply]
        calc ∑ j ∈ Finset.univ.filter (· ≤ k), absSorted w j
            ≤ ∑ j : Fin n, absSorted w j :=
              Finset.sum_le_univ_sum_of_nonneg fun j ↦ absSorted_nonneg w j
          _ = ∑ j : Fin n, |w.ofLp j| := TauCeti.sum_decSort _
          _ = 1 := by
              have hc : ∀ j : Fin n, |w.ofLp j| = if j = i then 1 else 0 := fun j ↦ by
                simp only [w, PiLp.smul_apply, ofLp_single_apply, smul_eq_mul]
                by_cases hji : j = i
                · subst hji; simp only [↓reduceIte, mul_one]; split_ifs <;> norm_num
                · simp [hji]
              simp [hc]
      linarith [hdom w]
    · let w : EuclideanSpace ℝ (Fin n) :=
        WithLp.toLp 2 fun i ↦ if 0 ≤ v.ofLp i then (1 : ℝ) else -1
      have hw_inner : ⟪v, w⟫_ℝ = ∑ i : Fin n, |v.ofLp i| := by
        rw [inner_eq_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by
          simp only [w]; split_ifs with hi
          · rw [mul_one, abs_of_nonneg hi]
          · rw [abs_of_neg (not_le.mp hi)]; ring
      have hw_abs : absSorted w = fun _ ↦ (1 : ℝ) := by
        rw [absSorted_def, show (fun i ↦ |w.ofLp i|) = fun _ ↦ (1 : ℝ) by
          ext i; simp only [w]; split_ifs <;> norm_num]
        exact TauCeti.decSort_eq_self_of_antitone antitone_const
      have hw_top : topKAbsSum k w = (k.val + 1 : ℝ) := by
        rw [topKAbsSum_apply, hw_abs, Finset.sum_const, card_filter_le]; simp
      linarith [hdom w]
  · rintro ⟨hv, heq⟩ w; linarith [inner_le_topKAbsSum hv w]

/-- Polyhedral normal-cone formula for $C_\lambda$ (Section 4, Eq. (9)): at any $z \in C_\lambda$,
the normal cone $N_{C_\lambda}(z)$ is the conic hull of $\bigcup_{k \in A(z)} \partial s_k(z)$.
Via polyhedral Farkas duality, this holds for arbitrary weight vectors `lam : Fin n → ℝ`. -/
theorem normalCone_sortedL1DualBall_eq_cone_active {n : ℕ} {lam : Fin n → ℝ}
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ sortedL1DualBall lam) :
    Optimization.normalCone (sortedL1DualBall lam) z =
      (PointedCone.hull ℝ
        (⋃ k ∈ (sortedL1ActiveSet lam z : Set (Fin n)),
          TauCeti.subdifferential (innerₗ _) (fun w ↦ (topKAbsSum k w : EReal)) z) :
        Set (EuclideanSpace ℝ (Fin n))) := by
  classical
  set U : Set (EuclideanSpace ℝ (Fin n)) :=
    ⋃ k ∈ (sortedL1ActiveSet lam z : Set (Fin n)),
      TauCeti.subdifferential (innerₗ _) (fun w ↦ (topKAbsSum k w : EReal)) z
  ext v
  constructor
  · intro hv
    rw [Optimization.mem_normalCone_iff] at hv
    have hz' : ∀ idx : DualHalfspaceIdx n,
        ⟪dualHalfspaceNormal idx, z⟫_ℝ ≤ dualHalfspaceRHS lam idx := by
      simpa only [sortedL1DualBall_eq_halfspaceInter, Set.mem_ofPred_eq] using hv.1
    have hv' : ∀ y : EuclideanSpace ℝ (Fin n),
        (∀ idx : DualHalfspaceIdx n,
          ⟪dualHalfspaceNormal idx, y⟫_ℝ ≤ dualHalfspaceRHS lam idx) →
        ⟪v, y - z⟫_ℝ ≤ 0 := fun y hy ↦
      hv.2 y (by simpa only [sortedL1DualBall_eq_halfspaceInter, Set.mem_ofPred_eq] using hy)
    obtain ⟨c, hc_nn, hc_inact, hv_eq⟩ :=
      TauCeti.mem_active_cone_of_forall_inner_le_zero
        dualHalfspaceNormal (dualHalfspaceRHS lam) hz' hv'
    rw [hv_eq]
    refine Submodule.sum_mem (PointedCone.hull ℝ U) fun idx _ ↦ ?_
    rcases (hc_nn idx).eq_or_lt with h0 | hpos
    · rw [← h0, zero_smul]; exact zero_mem _
    · have hact : ⟪dualHalfspaceNormal idx, z⟫_ℝ = cumWeight lam idx.1 :=
        le_antisymm (hz' idx) (not_lt.mp fun hlt ↦ hpos.ne' (hc_inact idx hlt))
      have hmem_dual := signedIndicator_mem_topKDualSet idx.2.1.2 idx.2.2
      have hle1 := inner_le_topKAbsSum hmem_dual z
      have hle2 := mem_sortedL1DualBall_iff.mp hz idx.1
      have hk_act : idx.1 ∈ sortedL1ActiveSet lam z :=
        mem_sortedL1ActiveSet_iff.mpr (le_antisymm hle2 (by rw [← hact]; exact hle1))
      have hsub : dualHalfspaceNormal idx ∈
          TauCeti.subdifferential (innerₗ _) (fun w ↦ (topKAbsSum idx.1 w : EReal)) z :=
        (subdifferential_topKAbsSum_eq_argmax idx.1 z _).mpr
          ⟨hmem_dual, le_antisymm hle1 (by rw [hact]; exact hle2)⟩
      exact (PointedCone.hull ℝ U).smul_mem (hc_nn idx)
        (PointedCone.subset_hull (Set.mem_biUnion (Finset.mem_coe.mpr hk_act) hsub))
  · intro hv
    let N : PointedCone ℝ (EuclideanSpace ℝ (Fin n)) :=
      { carrier := Optimization.normalCone (sortedL1DualBall lam) z
        add_mem' := fun ha hb ↦ Optimization.add_mem_normalCone ha hb
        zero_mem' := Optimization.zero_mem_normalCone hz
        smul_mem' := fun c _ hu ↦ Optimization.smul_mem_normalCone c.2 hu }
    have hle : PointedCone.hull ℝ U ≤ N := by
      rw [PointedCone.hull, Submodule.span_le]
      rintro w hw
      rcases Set.mem_iUnion₂.mp hw with ⟨k, hk, hwk⟩
      have hk_eq := mem_sortedL1ActiveSet_iff.mp (Finset.mem_coe.mp hk)
      rw [TauCeti.mem_subdifferential_coe_iff] at hwk
      refine ⟨hz, fun y hy ↦ ?_⟩
      have hstep := hwk y
      rw [innerₗ_apply_eq, real_inner_comm] at hstep
      linarith [mem_sortedL1DualBall_iff.mp hy k]
    exact hle hv

end ConjugateAndNormalCone

/-! ### 5. Subdifferential of $s_k(z)$ and effective subspace formulas -/

section SubdifferentialAndSpan

private lemma not_mem_topKStrictAbove_of_mem_topKEqual {n : ℕ} {k : Fin n}
    {z : EuclideanSpace ℝ (Fin n)} {i : Fin n} (hi : i ∈ topKEqual k z) :
    i ∉ topKStrictAbove k z := fun hT ↦ by
  rw [mem_topKEqual_iff] at hi; rw [mem_topKStrictAbove_iff] at hT; linarith

private lemma mem_topKStrictBelow_of_not_mem {n : ℕ} {k : Fin n}
    {z : EuclideanSpace ℝ (Fin n)} {i : Fin n}
    (hT : i ∉ topKStrictAbove k z) (hE : i ∉ topKEqual k z) : i ∈ topKStrictBelow k z := by
  rw [mem_topKStrictBelow_iff]
  rw [mem_topKStrictAbove_iff, not_lt] at hT
  rw [mem_topKEqual_iff] at hE
  exact lt_of_le_of_ne hT hE

/-- Explicit formula for $\partial s_k(z)$ when $|z|_{(k)} = 0$ (Section 4, Eq. (15)). -/
theorem subdifferential_topKAbsSum_of_eq_zero {n : ℕ} {k : Fin n}
    {z : EuclideanSpace ℝ (Fin n)} (hzero : absSorted z k = 0) :
    TauCeti.subdifferential (innerₗ _) (fun w ↦ (topKAbsSum k w : EReal)) z =
      {v | (∀ i, |v.ofLp i| ≤ 1) ∧ (∑ i, |v.ofLp i| ≤ (k.val + 1 : ℝ)) ∧
        ∀ i ∈ topKStrictAbove k z, v.ofLp i = realSign (z.ofLp i)} := by
  ext v
  rw [subdifferential_topKAbsSum_eq_argmax, mem_topKDualSet_iff, Set.mem_ofPred_eq]
  have hsk : topKAbsSum k z = ∑ i ∈ topKStrictAbove k z, |z.ofLp i| := by
    rw [topKAbsSum_eq_sum_topKStrictAbove_add, hzero, mul_zero, add_zero]
  have hinner_T : ⟪v, z⟫_ℝ = ∑ i ∈ topKStrictAbove k z, v.ofLp i * z.ofLp i := by
    rw [inner_eq_sum]
    refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
    rw [mem_topKStrictAbove_iff, hzero, not_lt] at hi
    rw [abs_nonpos_iff.mp hi, mul_zero]
  constructor
  · rintro ⟨⟨hv1, hv2⟩, heq⟩
    refine ⟨hv1, hv2, fun i hi ↦ ?_⟩
    rw [hinner_T, hsk] at heq
    have hle : ∀ j ∈ topKStrictAbove k z, v.ofLp j * z.ofLp j ≤ |z.ofLp j| := fun j _ ↦ by
      calc v.ofLp j * z.ofLp j ≤ |v.ofLp j| * |z.ofLp j| :=
            (le_abs_self _).trans_eq (abs_mul _ _)
        _ ≤ 1 * |z.ofLp j| := mul_le_mul_of_nonneg_right (hv1 j) (abs_nonneg _)
        _ = |z.ofLp j| := one_mul _
    have hterm_eq : v.ofLp i * z.ofLp i = |z.ofLp i| := by
      by_contra hne
      linarith [Finset.sum_lt_sum hle ⟨i, hi, lt_of_le_of_ne (hle i hi) hne⟩]
    exact eq_realSign_of_mul_eq_abs
      (abs_pos.mp (hzero ▸ mem_topKStrictAbove_iff.mp hi)) hterm_eq
  · rintro ⟨hv1, hv2, hvT⟩
    refine ⟨⟨hv1, hv2⟩, ?_⟩
    rw [hinner_T, hsk]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [hvT i hi, realSign_mul_self_eq_abs]

/-- Explicit formula for $\partial s_k(z)$ when $|z|_{(k)} > 0$ (Section 4, Eq. (16)). -/
theorem subdifferential_topKAbsSum_of_pos {n : ℕ} {k : Fin n}
    {z : EuclideanSpace ℝ (Fin n)} (hpos : 0 < absSorted z k) :
    TauCeti.subdifferential (innerₗ _) (fun w ↦ (topKAbsSum k w : EReal)) z =
      {v | (∀ i, |v.ofLp i| ≤ 1) ∧
        (∀ i ∈ topKStrictAbove k z, v.ofLp i = realSign (z.ofLp i)) ∧
        (∀ i ∈ topKEqual k z, ∃ t ≥ (0 : ℝ), v.ofLp i = t * realSign (z.ofLp i)) ∧
        (∀ i ∈ topKStrictBelow k z, v.ofLp i = 0) ∧
        ∑ i ∈ topKEqual k z, |v.ofLp i| = (k.val + 1 : ℝ) - (topKStrictAbove k z).card} := by
  ext v
  rw [subdifferential_topKAbsSum_eq_argmax, mem_topKDualSet_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hv1, hv2⟩, heq⟩
    have hdiff0 : ∑ i : Fin n, (|v.ofLp i| * |z.ofLp i| - v.ofLp i * z.ofLp i) +
        (∑ i ∈ topKStrictAbove k z, (1 - |v.ofLp i|) * (|z.ofLp i| - absSorted z k) +
          ((k.val + 1 : ℝ) - ∑ i : Fin n, |v.ofLp i|) * absSorted z k +
          ∑ i ∈ topKStrictBelow k z, |v.ofLp i| * (absSorted z k - |z.ofLp i|)) = 0 := by
      rw [← topKAbsSum_sub_sum_abs_mul, Finset.sum_sub_distrib, ← inner_eq_sum]; linarith
    have hA_nn : 0 ≤ ∑ i : Fin n, (|v.ofLp i| * |z.ofLp i| - v.ofLp i * z.ofLp i) :=
      Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (by rw [← abs_mul]; exact le_abs_self _)
    have hT_nn : 0 ≤ ∑ i ∈ topKStrictAbove k z,
        (1 - |v.ofLp i|) * (|z.ofLp i| - absSorted z k) :=
      Finset.sum_nonneg fun i hi ↦ mul_nonneg (sub_nonneg.mpr (hv1 i))
        (sub_nonneg.mpr (mem_topKStrictAbove_iff.mp hi).le)
    have hM_nn : 0 ≤ ((k.val + 1 : ℝ) - ∑ i : Fin n, |v.ofLp i|) * absSorted z k :=
      mul_nonneg (sub_nonneg.mpr hv2) hpos.le
    have hR_nn : 0 ≤ ∑ i ∈ topKStrictBelow k z, |v.ofLp i| * (absSorted z k - |z.ofLp i|) :=
      Finset.sum_nonneg fun i hi ↦ mul_nonneg (abs_nonneg _)
        (sub_nonneg.mpr (mem_topKStrictBelow_iff.mp hi).le)
    have hA0 : ∑ i : Fin n, (|v.ofLp i| * |z.ofLp i| - v.ofLp i * z.ofLp i) = 0 := by linarith
    have hT0 : ∑ i ∈ topKStrictAbove k z,
        (1 - |v.ofLp i|) * (|z.ofLp i| - absSorted z k) = 0 := by linarith
    have hM0 : ((k.val + 1 : ℝ) - ∑ i : Fin n, |v.ofLp i|) * absSorted z k = 0 := by linarith
    have hR0 : ∑ i ∈ topKStrictBelow k z,
        |v.ofLp i| * (absSorted z k - |z.ofLp i|) = 0 := by linarith
    have hsign_all : ∀ i : Fin n, v.ofLp i * z.ofLp i = |v.ofLp i| * |z.ofLp i| := fun i ↦ by
      linarith [(Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        sub_nonneg.mpr (by rw [← abs_mul]; exact le_abs_self (v.ofLp j * z.ofLp j))).mp hA0
        i (Finset.mem_univ i)]
    have hvT : ∀ i ∈ topKStrictAbove k z, v.ofLp i = realSign (z.ofLp i) := fun i hi ↦ by
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun j hj ↦ mul_nonneg
        (sub_nonneg.mpr (hv1 j)) (sub_nonneg.mpr (mem_topKStrictAbove_iff.mp hj).le)).mp hT0 i hi
      have habs1 : |v.ofLp i| = 1 := (sub_eq_zero.mp ((mul_eq_zero.mp hterm).resolve_right
        (sub_pos.mpr (mem_topKStrictAbove_iff.mp hi)).ne')).symm
      exact eq_realSign_of_mul_eq_abs (abs_pos.mp (hpos.trans (mem_topKStrictAbove_iff.mp hi)))
        (by rw [hsign_all i, habs1, one_mul])
    have hvE : ∀ i ∈ topKEqual k z, ∃ t ≥ (0 : ℝ), v.ofLp i = t * realSign (z.ofLp i) :=
      fun i hi ↦ ⟨|v.ofLp i|, abs_nonneg _, eq_abs_mul_realSign_of_mul_eq_abs
        (abs_pos.mp (by rw [mem_topKEqual_iff.mp hi]; exact hpos)) (hsign_all i)⟩
    have hvR : ∀ i ∈ topKStrictBelow k z, v.ofLp i = 0 := fun i hi ↦ by
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun j hj ↦ mul_nonneg (abs_nonneg _)
        (sub_nonneg.mpr (mem_topKStrictBelow_iff.mp hj).le)).mp hR0 i hi
      exact abs_eq_zero.mp ((mul_eq_zero.mp hterm).resolve_right
        (sub_pos.mpr (mem_topKStrictBelow_iff.mp hi)).ne')
    have hsum_all : ∑ i : Fin n, |v.ofLp i| = (k.val + 1 : ℝ) := by
      linarith [(mul_eq_zero.mp hM0).resolve_right hpos.ne']
    have hsumT : ∑ i ∈ topKStrictAbove k z, |v.ofLp i| = (topKStrictAbove k z).card := by
      have h1 : ∀ i ∈ topKStrictAbove k z, |v.ofLp i| = 1 := fun i hi ↦ by
        rw [hvT i hi]
        exact abs_realSign_of_ne_zero (abs_pos.mp (hpos.trans (mem_topKStrictAbove_iff.mp hi)))
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsumR : ∑ i ∈ topKStrictBelow k z, |v.ofLp i| = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [hvR i hi, abs_zero]
    refine ⟨hv1, hvT, hvE, hvR, ?_⟩
    linarith [sum_univ_partition_topK k z (fun i ↦ |v.ofLp i|)]
  · rintro ⟨hv1, hvT, hvE, hvR, hsumE⟩
    have hsumT : ∑ i ∈ topKStrictAbove k z, |v.ofLp i| = (topKStrictAbove k z).card := by
      have h1 : ∀ i ∈ topKStrictAbove k z, |v.ofLp i| = 1 := fun i hi ↦ by
        rw [hvT i hi]
        exact abs_realSign_of_ne_zero (abs_pos.mp (hpos.trans (mem_topKStrictAbove_iff.mp hi)))
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsumR : ∑ i ∈ topKStrictBelow k z, |v.ofLp i| = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [hvR i hi, abs_zero]
    refine ⟨⟨hv1, by linarith [sum_univ_partition_topK k z (fun i ↦ |v.ofLp i|)]⟩, ?_⟩
    rw [inner_eq_sum, sum_univ_partition_topK k z (fun i ↦ v.ofLp i * z.ofLp i),
      topKAbsSum_eq_sum_topKStrictAbove_add]
    have hiT : ∑ i ∈ topKStrictAbove k z, v.ofLp i * z.ofLp i =
        ∑ i ∈ topKStrictAbove k z, |z.ofLp i| :=
      Finset.sum_congr rfl fun i hi ↦ by rw [hvT i hi, realSign_mul_self_eq_abs]
    have hiE : ∑ i ∈ topKEqual k z, v.ofLp i * z.ofLp i =
        (∑ i ∈ topKEqual k z, |v.ofLp i|) * absSorted z k := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      obtain ⟨t, ht, hvi⟩ := hvE i hi
      have hzi_abs : |z.ofLp i| = absSorted z k := mem_topKEqual_iff.mp hi
      rw [hvi, abs_mul, abs_of_nonneg ht, abs_realSign_of_ne_zero (abs_pos.mp (hzi_abs ▸ hpos)),
        mul_one, mul_assoc, realSign_mul_self_eq_abs, hzi_abs]
    have hiR : ∑ i ∈ topKStrictBelow k z, v.ofLp i * z.ofLp i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [hvR i hi, zero_mul]
    rw [hiT, hiE, hiR, hsumE, add_zero]

/-- Linear span of $\partial s_k(z)$ when $|z|_{(k)} = 0$ (Proposition 4.2, first branch):
$\mathrm{span}\,\partial s_k(z) = \mathrm{span}(\{v_k\} \cup \{e_j : j \in E_k\})$ for any
$v_k \in \partial s_k(z)$. -/
theorem span_subdifferential_topKAbsSum_of_eq_zero {n : ℕ} {k : Fin n}
    {z vk : EuclideanSpace ℝ (Fin n)} (hzero : absSorted z k = 0)
    (hvk : vk ∈ TauCeti.subdifferential (innerₗ _) (fun w ↦ (topKAbsSum k w : EReal)) z) :
    Submodule.span ℝ
        (TauCeti.subdifferential (innerₗ _) (fun w ↦ (topKAbsSum k w : EReal)) z) =
      Submodule.span ℝ ({vk} ∪
        (fun j ↦ EuclideanSpace.single j (1 : ℝ)) '' (topKEqual k z : Set (Fin n))) := by
  classical
  have hvk_char : (∀ i, |vk.ofLp i| ≤ 1) ∧ (∑ i, |vk.ofLp i| ≤ (k.val + 1 : ℝ)) ∧
      ∀ i ∈ topKStrictAbove k z, vk.ofLp i = realSign (z.ofLp i) := by
    simpa only [subdifferential_topKAbsSum_of_eq_zero hzero, Set.mem_ofPred_eq] using hvk
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    intro v hv
    have hv_char : (∀ i, |v.ofLp i| ≤ 1) ∧ (∑ i, |v.ofLp i| ≤ (k.val + 1 : ℝ)) ∧
        ∀ i ∈ topKStrictAbove k z, v.ofLp i = realSign (z.ofLp i) := by
      simpa only [subdifferential_topKAbsSum_of_eq_zero hzero, Set.mem_ofPred_eq] using hv
    have hdiff : v - vk =
        ∑ j ∈ topKEqual k z, (v.ofLp j - vk.ofLp j) • EuclideanSpace.single j (1 : ℝ) := by
      ext i
      rw [PiLp.sub_apply, WithLp.ofLp_sum, Finset.sum_apply]
      simp only [PiLp.smul_apply, ofLp_single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq]
      by_cases hiE : i ∈ topKEqual k z
      · simp [hiE]
      · rw [ite_eq_right hiE]
        have hiT : i ∈ topKStrictAbove k z := by
          rw [mem_topKStrictAbove_iff, hzero]; rw [mem_topKEqual_iff, hzero] at hiE
          exact lt_of_le_of_ne (abs_nonneg _) (Ne.symm hiE)
        rw [hv_char.2.2 i hiT, hvk_char.2.2 i hiT, sub_self]
    have hsub_mem : v - vk ∈ Submodule.span ℝ ({vk} ∪
        (fun j ↦ EuclideanSpace.single j (1 : ℝ)) '' (topKEqual k z : Set (Fin n))) := by
      rw [hdiff]
      exact Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_union_right _ ⟨j, Finset.mem_coe.mpr hj, rfl⟩))
    simpa [sub_add_cancel] using Submodule.add_mem _ hsub_mem
      (Submodule.subset_span (Set.mem_union_left _ rfl))
  · rw [Submodule.span_le]
    rintro u (rfl | ⟨j, hj, rfl⟩)
    · exact Submodule.subset_span hvk
    · have hjT := not_mem_topKStrictAbove_of_mem_topKEqual (Finset.mem_coe.mp hj)
      let w₀ : EuclideanSpace ℝ (Fin n) :=
        WithLp.toLp 2 fun i ↦ if i ∈ topKStrictAbove k z then realSign (z.ofLp i) else 0
      have hw₀_abs : ∀ i : Fin n, |w₀.ofLp i| = if i ∈ topKStrictAbove k z then 1 else 0 :=
        fun i ↦ by
          simp only [w₀]; split_ifs with hi
          · exact abs_realSign_of_ne_zero (abs_pos.mp (hzero ▸ mem_topKStrictAbove_iff.mp hi))
          · exact abs_zero
      have hcard : ((topKStrictAbove k z).card : ℝ) ≤ (k.val : ℝ) :=
        Nat.cast_le.mpr (topKStrictAbove_card_le k z)
      have hw₀_mem : w₀ ∈
          TauCeti.subdifferential (innerₗ _) (fun w ↦ (topKAbsSum k w : EReal)) z := by
        rw [subdifferential_topKAbsSum_of_eq_zero hzero, Set.mem_ofPred_eq]
        refine ⟨fun i ↦ by rw [hw₀_abs i]; split_ifs <;> norm_num, ?_,
          fun i hi ↦ by simp [w₀, hi]⟩
        simp_rw [hw₀_abs, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
          mul_one]; linarith
      let w₁ : EuclideanSpace ℝ (Fin n) := w₀ + EuclideanSpace.single j (1 : ℝ)
      have hw₁_mem : w₁ ∈
          TauCeti.subdifferential (innerₗ _) (fun w ↦ (topKAbsSum k w : EReal)) z := by
        rw [subdifferential_topKAbsSum_of_eq_zero hzero, Set.mem_ofPred_eq]
        have hcoord : ∀ i : Fin n,
            |w₁.ofLp i| = if i ∈ insert j (topKStrictAbove k z) then 1 else 0 := fun i ↦ by
          by_cases hij : i = j
          · subst hij
            simp only [w₁, PiLp.add_apply, ofLp_single_apply, ↓reduceIte, w₀, ite_eq_right hjT,
              zero_add, abs_one, Finset.mem_insert_self]
          · simp only [w₁, PiLp.add_apply, ofLp_single_apply, hij, ite_false, add_zero,
              Finset.mem_insert, false_or]
            exact hw₀_abs i
        refine ⟨fun i ↦ by rw [hcoord i]; split_ifs <;> norm_num, ?_, fun i hi ↦ ?_⟩
        · simp_rw [hcoord, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
            mul_one, Finset.card_insert_of_notMem hjT]
          push_cast; linarith
        · have hij : i ≠ j := fun h ↦ hjT (h ▸ hi)
          simp only [w₁, PiLp.add_apply, ofLp_single_apply, ite_eq_right hij, add_zero, w₀,
            ite_eq_left hi]
      have hsingle : EuclideanSpace.single j (1 : ℝ) = w₁ - w₀ := by simp [w₁]
      change EuclideanSpace.single j (1 : ℝ) ∈ _
      rw [hsingle]
      exact Submodule.sub_mem _ (Submodule.subset_span hw₁_mem) (Submodule.subset_span hw₀_mem)

/-- Repaired boundary case of Proposition 4.2: when $|z|_{(k)} > 0$ and
$k + 1 = |T_k| + |E_k|$ (0-indexed), $\partial s_k(z) = \{v_k\}$ is a singleton for any
$v_k \in \partial s_k(z)$. -/
theorem subdifferential_topKAbsSum_eq_singleton_of_pos_of_eq_card {n : ℕ} {k : Fin n}
    {z vk : EuclideanSpace ℝ (Fin n)} (hpos : 0 < absSorted z k)
    (hcard : k.val + 1 = (topKStrictAbove k z).card + (topKEqual k z).card)
    (hvk : vk ∈ TauCeti.subdifferential (innerₗ _) (fun w ↦ (topKAbsSum k w : EReal)) z) :
    TauCeti.subdifferential (innerₗ _) (fun w ↦ (topKAbsSum k w : EReal)) z = {vk} := by
  have hdet : ∀ v ∈ TauCeti.subdifferential (innerₗ _) (fun w ↦ (topKAbsSum k w : EReal)) z,
      ∀ i : Fin n, v.ofLp i =
        if i ∈ topKStrictAbove k z ∪ topKEqual k z then realSign (z.ofLp i) else 0 := by
    intro v hv i
    rw [subdifferential_topKAbsSum_of_pos hpos, Set.mem_ofPred_eq] at hv
    rcases hv with ⟨hv1, hvT, hvE, hvR, hsumE⟩
    have hsumE' : ∑ j ∈ topKEqual k z, |v.ofLp j| = ∑ _j ∈ topKEqual k z, (1 : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, hsumE]
      have hcard' : (k.val + 1 : ℝ) = (topKStrictAbove k z).card + (topKEqual k z).card := by
        exact_mod_cast hcard
      linarith
    have habsE : ∀ j ∈ topKEqual k z, |v.ofLp j| = 1 := fun j hj ↦ by
      by_contra hne
      linarith [Finset.sum_lt_sum (fun m _ ↦ hv1 m) ⟨j, hj, lt_of_le_of_ne (hv1 j) hne⟩]
    by_cases hiT : i ∈ topKStrictAbove k z
    · simp [hiT, hvT i hiT]
    · by_cases hiE : i ∈ topKEqual k z
      · simp only [Finset.mem_union, hiT, hiE, or_true, ↓reduceIte]
        obtain ⟨t, ht, hvi⟩ := hvE i hiE
        have hzi_ne : z.ofLp i ≠ 0 := abs_pos.mp (by rw [mem_topKEqual_iff.mp hiE]; exact hpos)
        have ht1 : t = 1 := by
          have habs := habsE i hiE
          rwa [hvi, abs_mul, abs_of_nonneg ht, abs_realSign_of_ne_zero hzi_ne, mul_one] at habs
        rw [hvi, ht1, one_mul]
      · simp [hiT, hiE, hvR i (mem_topKStrictBelow_of_not_mem hiT hiE)]
  ext v; simp only [Set.mem_singleton_iff]
  exact ⟨fun hv ↦ by ext i; rw [hdet v hv i, hdet vk hvk i], fun h ↦ h ▸ hvk⟩

/-- Repaired boundary case of Proposition 4.2: when $|z|_{(k)} > 0$ and
$k + 1 = |T_k| + |E_k|$ (0-indexed), $\mathrm{span}\,\partial s_k(z) = \mathrm{span}\{v_k\}$ for
any $v_k \in \partial s_k(z)$. -/
theorem span_subdifferential_topKAbsSum_of_pos_of_eq_card {n : ℕ} {k : Fin n}
    {z vk : EuclideanSpace ℝ (Fin n)} (hpos : 0 < absSorted z k)
    (hcard : k.val + 1 = (topKStrictAbove k z).card + (topKEqual k z).card)
    (hvk : vk ∈ TauCeti.subdifferential (innerₗ _) (fun w ↦ (topKAbsSum k w : EReal)) z) :
    Submodule.span ℝ
        (TauCeti.subdifferential (innerₗ _) (fun w ↦ (topKAbsSum k w : EReal)) z) =
      Submodule.span ℝ {vk} := by
  rw [subdifferential_topKAbsSum_eq_singleton_of_pos_of_eq_card hpos hcard hvk]

private lemma sub_eq_sum_topKEqual_basis {n : ℕ} {k : Fin n} {z v vk : EuclideanSpace ℝ (Fin n)}
    (hpos : 0 < absSorted z k)
    (hv : v ∈ TauCeti.subdifferential (innerₗ _) (fun w ↦ (topKAbsSum k w : EReal)) z)
    (hvk : vk ∈ TauCeti.subdifferential (innerₗ _) (fun w ↦ (topKAbsSum k w : EReal)) z) :
    let mk := (topKEqual k z).max' (topKEqual_nonempty k z)
    v - vk = ∑ j ∈ (topKEqual k z).erase mk, (v.ofLp j - vk.ofLp j) •
      (EuclideanSpace.single j (1 : ℝ) -
        (realSign (z.ofLp j) / realSign (z.ofLp mk)) • EuclideanSpace.single mk (1 : ℝ)) := by
  classical
  intro mk
  have hmk_mem : mk ∈ topKEqual k z := Finset.max'_mem _ _
  have hmk_sign_ne : realSign (z.ofLp mk) ≠ 0 :=
    realSign_ne_zero_iff.mpr (abs_pos.mp (by rw [mem_topKEqual_iff.mp hmk_mem]; exact hpos))
  rw [subdifferential_topKAbsSum_of_pos hpos, Set.mem_ofPred_eq] at hv hvk
  have hE_inner : ∀ w : EuclideanSpace ℝ (Fin n),
      (∀ i ∈ topKEqual k z, ∃ t ≥ (0 : ℝ), w.ofLp i = t * realSign (z.ofLp i)) →
      ∑ i ∈ topKEqual k z, w.ofLp i * realSign (z.ofLp i) =
        ∑ i ∈ topKEqual k z, |w.ofLp i| := fun w hwE ↦
    Finset.sum_congr rfl fun i hi ↦ by
      obtain ⟨t, ht, hwi⟩ := hwE i hi
      have hzi_ne : z.ofLp i ≠ 0 := abs_pos.mp (by rw [mem_topKEqual_iff.mp hi]; exact hpos)
      rw [hwi, mul_assoc, realSign_mul_self_one hzi_ne, mul_one, abs_mul, abs_of_nonneg ht,
        abs_realSign_of_ne_zero hzi_ne, mul_one]
  have hsum_orth : ∑ i ∈ topKEqual k z, (v.ofLp i - vk.ofLp i) * realSign (z.ofLp i) = 0 := by
    rw [Finset.sum_congr rfl (fun _ _ ↦ sub_mul _ _ _), Finset.sum_sub_distrib,
      hE_inner v hv.2.2.1, hE_inner vk hvk.2.2.1, hv.2.2.2.2, hvk.2.2.2.2, sub_self]
  have hmk_coord : v.ofLp mk - vk.ofLp mk =
      -∑ j ∈ (topKEqual k z).erase mk,
        (v.ofLp j - vk.ofLp j) * (realSign (z.ofLp j) / realSign (z.ofLp mk)) := by
    rw [← Finset.add_sum_erase _ _ hmk_mem] at hsum_orth
    have h1 : (v.ofLp mk - vk.ofLp mk) * realSign (z.ofLp mk) =
        -∑ j ∈ (topKEqual k z).erase mk, (v.ofLp j - vk.ofLp j) * realSign (z.ofLp j) := by
      linarith
    have h2 := congrArg (· / realSign (z.ofLp mk)) h1
    rw [mul_div_cancel_right₀ _ hmk_sign_ne, neg_div, Finset.sum_div] at h2
    rw [h2]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_div_assoc _ _ _
  ext i
  rw [PiLp.sub_apply, WithLp.ofLp_sum, Finset.sum_apply]
  have hcoord : ∀ j ∈ (topKEqual k z).erase mk,
      ((v.ofLp j - vk.ofLp j) • (EuclideanSpace.single j (1 : ℝ) -
        (realSign (z.ofLp j) / realSign (z.ofLp mk)) • EuclideanSpace.single mk (1 : ℝ))).ofLp i =
        (if i = j then v.ofLp j - vk.ofLp j else 0) -
          (if i = mk then (v.ofLp j - vk.ofLp j) *
            (realSign (z.ofLp j) / realSign (z.ofLp mk)) else 0) := fun j _ ↦ by
    simp only [PiLp.smul_apply, PiLp.sub_apply, ofLp_single_apply, smul_eq_mul, mul_sub]
    by_cases hij : i = j <;> by_cases him : i = mk <;> simp [hij, him]
  rw [Finset.sum_congr rfl hcoord, Finset.sum_sub_distrib]
  by_cases him : i = mk
  · subst him
    rw [Finset.sum_eq_zero fun j hj ↦ ite_eq_right (Ne.symm (Finset.ne_of_mem_erase hj)), zero_sub,
      hmk_coord]
    simp
  · rw [Finset.sum_eq_zero fun _ _ ↦ ite_eq_right him, sub_zero, Finset.sum_ite_eq]
    by_cases hiE : i ∈ topKEqual k z
    · rw [ite_eq_left (Finset.mem_erase.mpr ⟨him, hiE⟩)]
    · rw [ite_eq_right (fun h ↦ hiE (Finset.mem_of_mem_erase h))]
      by_cases hiT : i ∈ topKStrictAbove k z
      · rw [hv.2.1 i hiT, hvk.2.1 i hiT, sub_self]
      · have hiR := mem_topKStrictBelow_of_not_mem hiT hiE
        rw [hv.2.2.2.1 i hiR, hvk.2.2.2.1 i hiR, sub_self]

private lemma topKEqual_basis_mem_span_subdiff {n : ℕ} {k : Fin n} {z : EuclideanSpace ℝ (Fin n)}
    (hpos : 0 < absSorted z k)
    (hcard : k.val + 1 < (topKStrictAbove k z).card + (topKEqual k z).card)
    {j : Fin n}
    (hj_er : j ∈ (topKEqual k z).erase ((topKEqual k z).max' (topKEqual_nonempty k z))) :
    let mk := (topKEqual k z).max' (topKEqual_nonempty k z)
    EuclideanSpace.single j (1 : ℝ) -
        (realSign (z.ofLp j) / realSign (z.ofLp mk)) • EuclideanSpace.single mk (1 : ℝ) ∈
      Submodule.span ℝ
        (TauCeti.subdifferential (innerₗ _) (fun w ↦ (topKAbsSum k w : EReal)) z) := by
  classical
  intro mk
  have hmk_mem : mk ∈ topKEqual k z := Finset.max'_mem _ _
  have hj_ne_mk : j ≠ mk := Finset.ne_of_mem_erase hj_er
  have hjE : j ∈ topKEqual k z := Finset.mem_of_mem_erase hj_er
  have hmk_ne : z.ofLp mk ≠ 0 := abs_pos.mp (by rw [mem_topKEqual_iff.mp hmk_mem]; exact hpos)
  have hj_ne : z.ofLp j ≠ 0 := abs_pos.mp (by rw [mem_topKEqual_iff.mp hjE]; exact hpos)
  have hE_pos : (0 : ℝ) < (topKEqual k z).card :=
    Nat.cast_pos.mpr (topKEqual_nonempty k z).card_pos
  have hT_le : ((topKStrictAbove k z).card : ℝ) ≤ (k.val : ℝ) :=
    Nat.cast_le.mpr (topKStrictAbove_card_le k z)
  have hcard' : (k.val + 1 : ℝ) < (topKStrictAbove k z).card + (topKEqual k z).card := by
    exact_mod_cast hcard
  set α : ℝ := ((k.val + 1 : ℝ) - (topKStrictAbove k z).card) / (topKEqual k z).card
  have hα_pos : 0 < α := div_pos (by linarith) hE_pos
  have hα_lt : α < 1 := (div_lt_one hE_pos).mpr (by linarith)
  set ε : ℝ := min α (1 - α)
  have hε_pos : 0 < ε := lt_min hα_pos (sub_pos.mpr hα_lt)
  have hε_le1 : α + ε ≤ 1 := by linarith [min_le_right α (1 - α)]
  have hε_ge0 : 0 ≤ α - ε := by linarith [min_le_left α (1 - α)]
  let d : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j (1 : ℝ) -
    (realSign (z.ofLp j) / realSign (z.ofLp mk)) • EuclideanSpace.single mk (1 : ℝ)
  let w₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦
    if i ∈ topKStrictAbove k z then realSign (z.ofLp i)
    else if i ∈ topKEqual k z then α * realSign (z.ofLp i) else 0
  have hR_not_TE : ∀ i ∈ topKStrictBelow k z,
      i ∉ topKStrictAbove k z ∧ i ∉ topKEqual k z := fun i hi ↦ by
    rw [mem_topKStrictBelow_iff] at hi
    exact ⟨fun hT ↦ by rw [mem_topKStrictAbove_iff] at hT; linarith,
      fun hE ↦ by rw [mem_topKEqual_iff] at hE; linarith⟩
  have hw₀_abs_E : ∀ i ∈ topKEqual k z, |w₀.ofLp i| = α := fun i hi ↦ by
    have hzi_ne : z.ofLp i ≠ 0 := abs_pos.mp (by rw [mem_topKEqual_iff.mp hi]; exact hpos)
    simp only [w₀, ite_eq_right (not_mem_topKStrictAbove_of_mem_topKEqual hi), ite_eq_left hi,
      abs_mul, abs_of_nonneg hα_pos.le, abs_realSign_of_ne_zero hzi_ne, mul_one]
  have hw₀_le1 : ∀ i : Fin n, |w₀.ofLp i| ≤ 1 := fun i ↦ by
    simp only [w₀]
    split_ifs
    · exact abs_realSign_le_one _
    · rw [abs_mul, abs_of_nonneg hα_pos.le]
      exact (mul_le_mul_of_nonneg_left (abs_realSign_le_one _) hα_pos.le).trans (by linarith)
    · norm_num
  have hw₀_sum : ∑ i ∈ topKEqual k z, |w₀.ofLp i| =
      (k.val + 1 : ℝ) - (topKStrictAbove k z).card := by
    rw [Finset.sum_congr rfl hw₀_abs_E, Finset.sum_const, nsmul_eq_mul,
      mul_div_cancel₀ _ hE_pos.ne']
  have hw₀_mem : w₀ ∈ TauCeti.subdifferential (innerₗ _) (fun w ↦ (topKAbsSum k w : EReal)) z := by
    rw [subdifferential_topKAbsSum_of_pos hpos, Set.mem_ofPred_eq]
    refine ⟨hw₀_le1, fun i hi ↦ by simp [w₀, hi],
      fun i hi ↦ ⟨α, hα_pos.le, by simp [w₀, not_mem_topKStrictAbove_of_mem_topKEqual hi, hi]⟩,
      fun i hi ↦ by have ⟨h1, h2⟩ := hR_not_TE i hi; simp [w₀, h1, h2], hw₀_sum⟩
  let w₁ : EuclideanSpace ℝ (Fin n) := w₀ + (ε * realSign (z.ofLp j)) • d
  have hw₁_j : w₁.ofLp j = (α + ε) * realSign (z.ofLp j) := by
    simp only [w₁, w₀, d, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, ofLp_single_apply,
      ite_eq_right (not_mem_topKStrictAbove_of_mem_topKEqual hjE), ite_eq_left hjE, ↓reduceIte,
      ite_eq_right hj_ne_mk, smul_eq_mul, mul_zero, sub_zero, mul_one]
    ring
  have hw₁_mk : w₁.ofLp mk = (α - ε) * realSign (z.ofLp mk) := by
    simp only [w₁, w₀, d, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, ofLp_single_apply,
      ite_eq_right (not_mem_topKStrictAbove_of_mem_topKEqual hmk_mem), ite_eq_left hmk_mem,
      ite_eq_right hj_ne_mk.symm, ↓reduceIte, smul_eq_mul, mul_one, zero_sub]
    have hinv : (1 : ℝ) / realSign (z.ofLp mk) = realSign (z.ofLp mk) := by
      rw [div_eq_iff (realSign_ne_zero_iff.mpr hmk_ne), realSign_mul_self_one hmk_ne]
    calc α * realSign (z.ofLp mk) +
          ε * realSign (z.ofLp j) * -(realSign (z.ofLp j) / realSign (z.ofLp mk))
        = α * realSign (z.ofLp mk) -
          ε * (realSign (z.ofLp j) * realSign (z.ofLp j)) * (1 / realSign (z.ofLp mk)) := by ring
      _ = (α - ε) * realSign (z.ofLp mk) := by rw [realSign_mul_self_one hj_ne, hinv]; ring
  have hw₁_other : ∀ i : Fin n, i ≠ j → i ≠ mk → w₁.ofLp i = w₀.ofLp i := fun i hij him ↦ by
    simp only [w₁, d, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, ofLp_single_apply,
      ite_eq_right hij, ite_eq_right him, smul_eq_mul, mul_zero, sub_zero, add_zero]
  have hw₁_j_abs : |w₁.ofLp j| = α + ε := by
    rw [hw₁_j, abs_mul, abs_of_nonneg (by linarith), abs_realSign_of_ne_zero hj_ne, mul_one]
  have hw₁_mk_abs : |w₁.ofLp mk| = α - ε := by
    rw [hw₁_mk, abs_mul, abs_of_nonneg hε_ge0, abs_realSign_of_ne_zero hmk_ne, mul_one]
  have hw₁_mem : w₁ ∈ TauCeti.subdifferential (innerₗ _) (fun w ↦ (topKAbsSum k w : EReal)) z := by
    rw [subdifferential_topKAbsSum_of_pos hpos, Set.mem_ofPred_eq]
    refine ⟨fun i ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_, ?_⟩
    · by_cases hij : i = j
      · subst hij; linarith
      · by_cases him : i = mk
        · subst him; linarith
        · rw [hw₁_other i hij him]; exact hw₀_le1 i
    · rw [hw₁_other i (fun h ↦ not_mem_topKStrictAbove_of_mem_topKEqual hjE (h ▸ hi))
        (fun h ↦ not_mem_topKStrictAbove_of_mem_topKEqual hmk_mem (h ▸ hi))]
      simp [w₀, hi]
    · by_cases hij : i = j
      · subst hij; exact ⟨α + ε, by linarith, hw₁_j⟩
      · by_cases him : i = mk
        · subst him; exact ⟨α - ε, hε_ge0, hw₁_mk⟩
        · rw [hw₁_other i hij him]
          exact ⟨α, hα_pos.le, by simp [w₀, not_mem_topKStrictAbove_of_mem_topKEqual hi, hi]⟩
    · have ⟨h1, h2⟩ := hR_not_TE i hi
      rw [hw₁_other i (fun h ↦ h2 (h ▸ hjE)) (fun h ↦ h2 (h ▸ hmk_mem))]
      simp [w₀, h1, h2]
    · have hrest : ∀ i ∈ ((topKEqual k z).erase mk).erase j, |w₁.ofLp i| = |w₀.ofLp i| :=
        fun i hi ↦ by
          rw [hw₁_other i (Finset.ne_of_mem_erase hi)
            (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi))]
      rw [← Finset.add_sum_erase _ _ hmk_mem, ← Finset.add_sum_erase _ _ hj_er,
        Finset.sum_congr rfl hrest, hw₁_j_abs, hw₁_mk_abs]
      rw [← Finset.add_sum_erase _ _ hmk_mem, ← Finset.add_sum_erase _ _ hj_er,
        hw₀_abs_E j hjE, hw₀_abs_E mk hmk_mem] at hw₀_sum
      linarith
  have hc_ne : ε * realSign (z.ofLp j) ≠ 0 :=
    mul_ne_zero hε_pos.ne' (realSign_ne_zero_iff.mpr hj_ne)
  change d ∈ _
  rw [show d = (ε * realSign (z.ofLp j))⁻¹ • (w₁ - w₀) by
    simp only [w₁, add_sub_cancel_left, inv_smul_smul₀ hc_ne]]
  exact Submodule.smul_mem _ _
    (Submodule.sub_mem _ (Submodule.subset_span hw₁_mem) (Submodule.subset_span hw₀_mem))

/-- Linear span of $\partial s_k(z)$ when $|z|_{(k)} > 0$ and $k + 1 < |T_k| + |E_k|$ (0-indexed)
(Proposition 4.2, second branch): for $m_k = \max E_k$ and any $v_k \in \partial s_k(z)$,
$\mathrm{span}\,\partial s_k(z)$ is spanned by $v_k$ together with
$e_j - (\mathrm{sign}(z_j)/\mathrm{sign}(z_{m_k})) e_{m_k}$ for $j \in E_k \setminus \{m_k\}$. -/
theorem span_subdifferential_topKAbsSum_of_pos_of_lt_card {n : ℕ} {k : Fin n}
    {z vk : EuclideanSpace ℝ (Fin n)} (hpos : 0 < absSorted z k)
    (hcard : k.val + 1 < (topKStrictAbove k z).card + (topKEqual k z).card)
    (hvk : vk ∈ TauCeti.subdifferential (innerₗ _) (fun w ↦ (topKAbsSum k w : EReal)) z) :
    Submodule.span ℝ
        (TauCeti.subdifferential (innerₗ _) (fun w ↦ (topKAbsSum k w : EReal)) z) =
      Submodule.span ℝ ({vk} ∪
        (fun j ↦ EuclideanSpace.single j (1 : ℝ) -
          (realSign (z.ofLp j) /
            realSign (z.ofLp ((topKEqual k z).max' (topKEqual_nonempty k z)))) •
            EuclideanSpace.single ((topKEqual k z).max' (topKEqual_nonempty k z)) (1 : ℝ)) ''
          ((topKEqual k z).erase ((topKEqual k z).max' (topKEqual_nonempty k z)) :
            Set (Fin n))) := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    intro v hv
    have hdiff := sub_eq_sum_topKEqual_basis hpos hv hvk
    have hsub_mem : v - vk ∈ Submodule.span ℝ ({vk} ∪
        (fun j ↦ EuclideanSpace.single j (1 : ℝ) -
          (realSign (z.ofLp j) /
            realSign (z.ofLp ((topKEqual k z).max' (topKEqual_nonempty k z)))) •
            EuclideanSpace.single ((topKEqual k z).max' (topKEqual_nonempty k z)) (1 : ℝ)) ''
          ((topKEqual k z).erase ((topKEqual k z).max' (topKEqual_nonempty k z)) :
            Set (Fin n))) := by
      rw [hdiff]
      exact Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_union_right _ ⟨j, Finset.mem_coe.mpr hj, rfl⟩))
    simpa [sub_add_cancel] using Submodule.add_mem _ hsub_mem
      (Submodule.subset_span (Set.mem_union_left _ rfl))
  · rw [Submodule.span_le]
    rintro u (rfl | ⟨j, hj, rfl⟩)
    · exact Submodule.subset_span hvk
    · exact topKEqual_basis_mem_span_subdiff hpos hcard (Finset.mem_coe.mp hj)

/-- Effective-subspace spanning formula for the sorted $\ell_1$ regularizer (Section 4, Eq. (10)):
for antitone nonnegative weights $\lambda$ and $z \in C_\lambda$,
$\mathrm{par}\,\partial g^*(z) =
\mathrm{span}(\bigcup_{k \in A(z)} \mathrm{span}\,\partial s_k(z))$. -/
theorem vectorSpan_subdifferential_fenchelConjugate_sortedL1Fun {n : ℕ} {lam : Fin n → ℝ}
    {z : EuclideanSpace ℝ (Fin n)} (hlam_anti : Antitone lam) (hlam_nonneg : ∀ i, 0 ≤ lam i)
    (hz : z ∈ sortedL1DualBall lam) :
    vectorSpan ℝ
        (TauCeti.subdifferential (innerₗ _)
          (TauCeti.fenchelConjugate (innerₗ _) (sortedL1Fun lam)) z) =
      Submodule.span ℝ
        (⋃ k ∈ (sortedL1ActiveSet lam z : Set (Fin n)),
          (Submodule.span ℝ
            (TauCeti.subdifferential (innerₗ _) (fun w ↦ (topKAbsSum k w : EReal)) z) :
            Set (EuclideanSpace ℝ (Fin n)))) := by
  rw [fenchelConjugate_sortedL1Fun hlam_anti hlam_nonneg]
  have hsub_eq_normal :
      TauCeti.subdifferential (innerₗ _)
        (VariationalAnalysis.charIndicator (sortedL1DualBall lam)) z =
      Optimization.normalCone (sortedL1DualBall lam) z := by
    ext v
    rw [VariationalAnalysis.mem_subdifferential_charIndicator_iff, Optimization.mem_normalCone_iff]
    exact and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ by rw [innerₗ_apply_eq, real_inner_comm]
  rw [hsub_eq_normal, normalCone_sortedL1DualBall_eq_cone_active hz]
  set U : Set (EuclideanSpace ℝ (Fin n)) :=
    ⋃ k ∈ (sortedL1ActiveSet lam z : Set (Fin n)),
      TauCeti.subdifferential (innerₗ _) (fun w ↦ (topKAbsSum k w : EReal)) z
  have hvec_cone : vectorSpan ℝ (PointedCone.hull ℝ U : Set (EuclideanSpace ℝ (Fin n))) =
      Submodule.span ℝ U := by
    rw [vectorSpan_def]
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro w ⟨a, ha, b, hb, rfl⟩
      exact Submodule.sub_mem _ (PointedCone.hull_le_span ℝ U ha) (PointedCone.hull_le_span ℝ U hb)
    · rw [Submodule.span_le]
      intro u hu
      have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈
          (PointedCone.hull ℝ U : Set (EuclideanSpace ℝ (Fin n))) :=
        zero_mem (PointedCone.hull ℝ U)
      have hu' : u ∈ (PointedCone.hull ℝ U : Set (EuclideanSpace ℝ (Fin n))) :=
        PointedCone.subset_hull hu
      exact Submodule.subset_span (Set.mem_vsub.mpr ⟨u, hu', 0, h0, by simp⟩)
  rw [hvec_cone]
  refine le_antisymm ?_ ?_
  · exact Submodule.span_mono (Set.biUnion_mono Set.Subset.rfl fun _ _ ↦ Submodule.subset_span)
  · rw [Submodule.span_le]
    intro v hv
    rcases Set.mem_iUnion₂.mp hv with ⟨k, hk, hvk⟩
    exact Submodule.span_mono (Set.subset_biUnion_of_mem hk) hvk

end SubdifferentialAndSpan

end Papers.arxiv_2511_16514
