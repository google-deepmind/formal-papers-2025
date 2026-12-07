module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kristóf Bérczi and Benedek Nádor, "A note on embracing exchange sequences in oriented matroids",
arXiv:2511.14526v2, https://arxiv.org/abs/2511.14526v2. Original paper copyright (c) 2025 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal
public import Papers.arxiv_2511_14526.AffineEmbracing

import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Embracing Polyhedron and 1-Skeleton Walk Correspondence

This module formalizes the polyhedral `1`-skeleton interpretation from Section 1 of Bérczi and
Nádor (*A note on embracing exchange sequences in oriented
matroids*, arXiv:2511.14526v2). Given a finite point configuration
`p : Fin m → EuclideanSpace ℝ (Fin d)`, we construct the `(d + 1) × m` homogeneous matrix
`embracingMatrix p`, the right-hand side `embracingRHS d = (0, ..., 0, 1)`, and the embracing
polyhedron `embracingPolyhedron p = {x ≥ 0 | Mx = b}`, prove it is a compact convex polyhedron /
polytope whenever `0 ∈ convexHull ℝ (Set.range p)`, classify its extreme points as minimal
affinely independent `0`-embracing subfamilies, define its `1`-skeleton `embracingSkeleton p` on
extreme points via `Convex.IsEdge`, prove that under nondegeneracy every edge changes the support
by a single swap, and deduce that walks in the `1`-skeleton yield `0`-embracing exchange sequences.

## Main declarations

- `Papers.arxiv_2511_14526.embracingMatrix`, `Papers.arxiv_2511_14526.embracingRHS`,
  `Papers.arxiv_2511_14526.embracingPolyhedron`, `Papers.arxiv_2511_14526.embracingSupp`:
  homogeneous LP matrix, RHS vector, feasible polyhedron, and support set.
- `Papers.arxiv_2511_14526.isConvexPolyhedron_embracingPolyhedron`,
  `Papers.arxiv_2511_14526.isCompact_embracingPolyhedron`,
  `Papers.arxiv_2511_14526.embracingPolyhedron_nonempty_iff`,
  `Papers.arxiv_2511_14526.isCompactPolyhedron_embracingPolyhedron_of_zero_mem_convexHull`,
  `Papers.arxiv_2511_14526.isPolytope_embracingPolyhedron_of_zero_mem_convexHull`: polyhedrality,
  compactness, nonemptiness, and polytope structure.
- `exists_mem_embracingPolyhedron_extremePoints_of_affineIndepOn`,
  `exists_mem_embracingPolyhedron_extremePoints_of_isZeroEmbracingSimplex`,
  `extremePoint_affineIndepOn_and_zero_mem_convexHull`: extreme-point
  correspondence with `0`-embracing affinely independent subfamilies.
- `Papers.arxiv_2511_14526.embracingSkeleton`,
  `Papers.arxiv_2511_14526.embracingSkeleton_adj_ncard_symmDiff_supp`,
  `Papers.arxiv_2511_14526.embracingSkeleton_adj_ncard_symmDiff_image`,
  `Papers.arxiv_2511_14526.isZeroEmbracingExchangeSeq_of_walk`,
  `Papers.arxiv_2511_14526.exists_isZeroEmbracingExchangeSeq_of_walk`,
  `Papers.arxiv_2511_14526.embracingPolyhedron_witness_isPolytope_and_extreme`: `1`-skeleton
  graph, single-exchange edge property, walk-to-exchange-sequence theorem, and concrete planar
  witness.

## Source correspondence

Source file `simplex.tex`, Section 1 (lines 194–200).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_14526

open Set Function

section Polyhedron

/-- The `(d + 1) × m` homogeneous matrix associated with `p : Fin m → EuclideanSpace ℝ (Fin d)`:
rows `0 .. d - 1` record the coordinates of `p j` and row `d` consists of `1`'s. -/
@[expose, nolint defsWithUnderscore]
def embracingMatrix {d m : ℕ} (p : Fin m → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin (d + 1)) (Fin m) ℝ :=
  Matrix.of fun i j ↦ Fin.lastCases (1 : ℝ) (fun k : Fin d ↦ p j k) i

/-- Unfolded definition of `embracingMatrix`. -/
theorem embracingMatrix_def {d m : ℕ} (p : Fin m → EuclideanSpace ℝ (Fin d)) :
    embracingMatrix p = Matrix.of fun i j ↦ Fin.lastCases (1 : ℝ) (fun k : Fin d ↦ p j k) i := rfl

@[simp, grind =] theorem embracingMatrix_castSucc {d m : ℕ}
    (p : Fin m → EuclideanSpace ℝ (Fin d)) (k : Fin d) (j : Fin m) :
    embracingMatrix p k.castSucc j = p j k := by simp [embracingMatrix]

@[simp, grind =] theorem embracingMatrix_last {d m : ℕ}
    (p : Fin m → EuclideanSpace ℝ (Fin d)) (j : Fin m) :
    embracingMatrix p (Fin.last d) j = 1 := by simp [embracingMatrix]

/-- The right-hand side vector `(0, ..., 0, 1) ∈ ℝ^{d + 1}` for the embracing polyhedron. -/
@[expose, nolint defsWithUnderscore]
def embracingRHS (d : ℕ) : Fin (d + 1) → ℝ := Fin.lastCases (1 : ℝ) (fun _ : Fin d ↦ 0)

/-- Unfolded definition of `embracingRHS`. -/
theorem embracingRHS_def (d : ℕ) :
    embracingRHS d = Fin.lastCases (1 : ℝ) (fun _ : Fin d ↦ 0) := rfl

@[simp, grind =] theorem embracingRHS_castSucc (d : ℕ) (k : Fin d) :
    embracingRHS d k.castSucc = 0 := by simp [embracingRHS]

@[simp, grind =] theorem embracingRHS_last (d : ℕ) :
    embracingRHS d (Fin.last d) = 1 := by simp [embracingRHS]

/-- The **embracing polyhedron** `{x ∈ ℝ^m | (embracingMatrix p) *ᵥ x = embracingRHS d, x ≥ 0}`. -/
@[expose, nolint defsWithUnderscore]
def embracingPolyhedron {d m : ℕ} (p : Fin m → EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  {x | (∀ j, 0 ≤ x j) ∧ (embracingMatrix p).mulVec x.ofLp = embracingRHS d}

/-- Unfolded definition of `embracingPolyhedron`. -/
theorem embracingPolyhedron_def {d m : ℕ} (p : Fin m → EuclideanSpace ℝ (Fin d)) :
    embracingPolyhedron p =
      {x | (∀ j, 0 ≤ x j) ∧ (embracingMatrix p).mulVec x.ofLp = embracingRHS d} := rfl

@[simp, grind =] theorem mem_embracingPolyhedron_iff {d m : ℕ}
    {p : Fin m → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin m)} :
    x ∈ embracingPolyhedron p ↔
      (∀ j, 0 ≤ x j) ∧ (embracingMatrix p).mulVec x.ofLp = embracingRHS d := Iff.rfl

/-- Characterization of `embracingPolyhedron p` as nonnegative convex combinations of `p`
summing to `0`. -/
theorem mem_embracingPolyhedron_iff_convexCombo {d m : ℕ} {p : Fin m → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin m)} :
    x ∈ embracingPolyhedron p ↔
      (∀ j, 0 ≤ x j) ∧ (∑ j : Fin m, x j = 1) ∧ (∑ j : Fin m, x j • p j = 0) := by
  rw [mem_embracingPolyhedron_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [funext_iff, Fin.forall_fin_succ']
  simp only [Matrix.mulVec, dotProduct, embracingMatrix_castSucc, embracingMatrix_last,
    embracingRHS_castSucc, embracingRHS_last, one_mul]
  refine ⟨fun ⟨hc, hl⟩ ↦ ⟨hl, by ext k; simpa [mul_comm] using hc k⟩,
    fun ⟨hs, hv⟩ ↦ ⟨fun k ↦ by
      have hk := congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v k) hv
      simpa [mul_comm] using hk, hs⟩⟩

private noncomputable def rowCLM {d m : ℕ} (p : Fin m → EuclideanSpace ℝ (Fin d))
    (i : Fin (d + 1)) : StrongDual ℝ (EuclideanSpace ℝ (Fin m)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ (embracingMatrix p).mulVec x.ofLp i
      map_add' := fun x y ↦ by simp [Matrix.mulVec_add]
      map_smul' := fun r x ↦ by simp [Matrix.mulVec_smul] }

private noncomputable def embracingIneq {d m : ℕ} (p : Fin m → EuclideanSpace ℝ (Fin d)) :
    Fin m ⊕ Fin (d + 1) ⊕ Fin (d + 1) → (EuclideanSpace ℝ (Fin m) →ᴬ[ℝ] ℝ)
  | Sum.inl j => -(EuclideanSpace.proj j).toContinuousAffineMap
  | Sum.inr (Sum.inl i) =>
    (rowCLM p i).toContinuousAffineMap - ContinuousAffineMap.const ℝ _ (embracingRHS d i)
  | Sum.inr (Sum.inr i) =>
    ContinuousAffineMap.const ℝ _ (embracingRHS d i) - (rowCLM p i).toContinuousAffineMap

/-- `embracingPolyhedron p` is a convex polyhedron in the sense of `TauCeti.IsConvexPolyhedron`. -/
theorem isConvexPolyhedron_embracingPolyhedron {d m : ℕ}
    (p : Fin m → EuclideanSpace ℝ (Fin d)) :
    TauCeti.IsConvexPolyhedron (embracingPolyhedron p) := by
  have heq : embracingPolyhedron p = {x | ∀ r, embracingIneq p r x ≤ 0} := by
    ext x; rw [mem_embracingPolyhedron_iff, Set.mem_ofPred_eq, Sum.forall, Sum.forall]
    refine and_congr (forall_congr' fun j ↦ neg_nonpos.symm) ?_
    simp only [embracingIneq, ContinuousAffineMap.sub_apply,
      ContinuousLinearMap.coe_toContinuousAffineMap, ContinuousAffineMap.coe_const,
      Function.const_apply, sub_nonpos, rowCLM, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk]
    exact ⟨fun h ↦ ⟨fun i ↦ (congrFun h i).le, fun i ↦ (congrFun h i).ge⟩,
      fun ⟨h1, h2⟩ ↦ funext fun i ↦ le_antisymm (h1 i) (h2 i)⟩
  exact heq ▸ TauCeti.isConvexPolyhedron_setOf_forall _

/-- `embracingPolyhedron p` is always compact (contained in the closed unit ball around `0`). -/
theorem isCompact_embracingPolyhedron {d m : ℕ} (p : Fin m → EuclideanSpace ℝ (Fin d)) :
    IsCompact (embracingPolyhedron p) := by
  have hsub : embracingPolyhedron p ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 := by
    intro x hx
    obtain ⟨hnn, hsum, -⟩ := mem_embracingPolyhedron_iff_convexCombo.mp hx
    rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg x) zero_le_one,
      EuclideanSpace.real_norm_sq_eq, one_pow]
    calc
      ∑ j, (x j) ^ 2 ≤ ∑ j, x j := Finset.sum_le_sum fun j _ ↦ by
        have hle1 : x j ≤ 1 :=
          (Finset.single_le_sum (fun k _ ↦ hnn k) (Finset.mem_univ j)).trans_eq hsum
        nlinarith [hnn j, hle1]
      _ = 1 := hsum
  exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) 1).of_isClosed_subset
    (isConvexPolyhedron_embracingPolyhedron p).isClosed hsub

/-- `embracingPolyhedron p` is nonempty iff `0 ∈ convexHull ℝ (Set.range p)`. -/
theorem embracingPolyhedron_nonempty_iff {d m : ℕ} (p : Fin m → EuclideanSpace ℝ (Fin d)) :
    (embracingPolyhedron p).Nonempty ↔
      (0 : EuclideanSpace ℝ (Fin d)) ∈ convexHull ℝ (Set.range p) := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨hnn, hsum, hvec⟩ := mem_embracingPolyhedron_iff_convexCombo.mp hx
    exact mem_convexHull_of_exists_fintype x.ofLp p hnn hsum (fun j ↦ Set.mem_range_self j) hvec
  · intro h0
    rw [convexHull_range_eq_exists_affineCombination] at h0
    obtain ⟨s, w, hw_nn, hw_sum, hcomb⟩ := h0
    let x : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun j ↦ if j ∈ s then w j else 0
    refine ⟨x, mem_embracingPolyhedron_iff_convexCombo.mpr ⟨fun j ↦ ?_, ?_, ?_⟩⟩
    · dsimp [x]; split_ifs with hj <;> [exact hw_nn j hj; exact le_rfl]
    · rw [← hw_sum, ← Finset.sum_subset (Finset.subset_univ s) fun j _ hjs ↦ by simp [x, hjs]]
      exact Finset.sum_congr rfl fun j hj ↦ by simp [x, hj]
    · rw [Finset.affineCombination_eq_linear_combination _ _ _ hw_sum] at hcomb
      rw [← hcomb, ← Finset.sum_subset (Finset.subset_univ s) fun j _ hjs ↦ by simp [x, hjs]]
      exact Finset.sum_congr rfl fun j hj ↦ by simp [x, hj]

/-- When `0 ∈ convexHull ℝ (Set.range p)`, `embracingPolyhedron p` is a compact convex
polyhedron. -/
theorem isCompactPolyhedron_embracingPolyhedron_of_zero_mem_convexHull {d m : ℕ}
    {p : Fin m → EuclideanSpace ℝ (Fin d)}
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ convexHull ℝ (Set.range p)) :
    Convex.IsCompactPolyhedron (embracingPolyhedron p) :=
  (Convex.isCompactPolyhedron_iff).mpr
    ⟨(embracingPolyhedron_nonempty_iff p).mpr h0, isCompact_embracingPolyhedron p,
      isConvexPolyhedron_embracingPolyhedron p⟩

/-- When `0 ∈ convexHull ℝ (Set.range p)`, `embracingPolyhedron p` is a convex polytope. -/
theorem isPolytope_embracingPolyhedron_of_zero_mem_convexHull {d m : ℕ}
    {p : Fin m → EuclideanSpace ℝ (Fin d)}
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ convexHull ℝ (Set.range p)) :
    Convex.IsPolytope (embracingPolyhedron p) :=
  (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp
    (isCompactPolyhedron_embracingPolyhedron_of_zero_mem_convexHull h0)).2

/-- Support `{j : Fin m | x j ≠ 0}` of a point `x : EuclideanSpace ℝ (Fin m)`. -/
@[expose, nolint defsWithUnderscore]
def embracingSupp {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) : Set (Fin m) :=
  {j : Fin m | x j ≠ 0}

/-- Unfolded definition of `embracingSupp`. -/
theorem embracingSupp_def {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    embracingSupp x = {j : Fin m | x j ≠ 0} := rfl

@[simp, grind =] theorem mem_embracingSupp_iff {m : ℕ} {x : EuclideanSpace ℝ (Fin m)} {j : Fin m} :
    j ∈ embracingSupp x ↔ x j ≠ 0 := Iff.rfl

private lemma sum_subtype_eq_sum_univ {m : ℕ} {M : Type*} [AddCommMonoid M]
    (S : Set (Fin m)) [Fintype S] (f : Fin m → M) (hf : ∀ j ∉ S, f j = 0) :
    ∑ j : S, f j.1 = ∑ j : Fin m, f j := by
  classical
  let e : S ≃ (Finset.univ.filter (· ∈ S)) :=
    Equiv.subtypeEquivRight (fun j ↦ by simp)
  rw [Fintype.sum_equiv e (fun j : S ↦ f j.1) (fun j ↦ f j.1) (fun _ ↦ rfl),
    Finset.sum_coe_sort (Finset.univ.filter (· ∈ S))]
  exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ hf j (by simpa using hj)

private lemma embracing_perturb_mem {d m : ℕ} {p : Fin m → EuclideanSpace ℝ (Fin d)}
    {z c : EuclideanSpace ℝ (Fin m)} (hz : z ∈ embracingPolyhedron p)
    (hc_supp : ∀ j, z j = 0 → c j = 0) (hc_sum : ∑ j, c j = 0)
    (hc_vec : ∑ j, c j • p j = 0) :
    ∃ ε : ℝ, 0 < ε ∧ z + ε • c ∈ embracingPolyhedron p ∧ z - ε • c ∈ embracingPolyhedron p := by
  classical
  obtain ⟨hz_nn, hz_sum, hz_vec⟩ := mem_embracingPolyhedron_iff_convexCombo.mp hz
  let Sfin : Finset (Fin m) := Finset.univ.filter (fun j ↦ z j ≠ 0)
  have hS_ne : Sfin.Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have h0 : ∑ j : Fin m, z j = 0 := Finset.sum_eq_zero fun j _ ↦ by_contra fun hne ↦ by
      have hm : j ∈ Sfin := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
      rw [hempty] at hm; exact Finset.notMem_empty _ hm
    linarith
  obtain ⟨jmin, hjmin, hjmin_le⟩ := Sfin.exists_min_image (fun j ↦ z j) hS_ne
  have hzmin_pos : 0 < z jmin :=
    lt_of_le_of_ne (hz_nn jmin) (Finset.mem_filter.mp hjmin).2.symm
  let M : ℝ := 1 + ∑ j : Fin m, |c j|
  have hM_pos : 0 < M :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  let ε : ℝ := z jmin / M
  have hε_pos : 0 < ε := div_pos hzmin_pos hM_pos
  have hbound : ∀ j : Fin m, z j ≠ 0 → ε * |c j| ≤ z j := fun j hj ↦ by
    have hcj : |c j| ≤ M := by
      have := Finset.single_le_sum (f := fun k ↦ |c k|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ j)
      dsimp [M]; linarith
    have hxle : z jmin ≤ z j := hjmin_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
    linarith [mul_le_mul_of_nonneg_left hcj hε_pos.le,
      show ε * M = z jmin from div_mul_cancel₀ _ hM_pos.ne']
  have hstep : ∀ s : ℝ, |s| ≤ 1 → z + (s * ε) • c ∈ embracingPolyhedron p := fun s hs ↦ by
    refine mem_embracingPolyhedron_iff_convexCombo.mpr ⟨fun j ↦ ?_, ?_, ?_⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      by_cases hj : z j = 0
      · simp [hj, hc_supp j hj]
      · have hle : |s * ε * c j| ≤ z j := by
          rw [abs_mul, abs_mul, abs_of_pos hε_pos]
          exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs hε_pos.le)
            (abs_nonneg _)).trans (by simpa using hbound j hj)
        linarith [neg_le_of_abs_le hle, mul_assoc s ε (c j)]
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hz_sum, hc_sum, mul_zero, add_zero]
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_smul, Finset.sum_add_distrib,
        mul_smul, ← Finset.smul_sum, hz_vec, hc_vec, smul_zero, add_zero]
  exact ⟨ε, hε_pos, by simpa using hstep 1 (by norm_num),
    by simpa [sub_eq_add_neg, neg_smul] using hstep (-1) (by norm_num)⟩

/-- Any two points of `embracingPolyhedron p` whose supports lie inside an affinely independent
index set `S` are equal. -/
theorem eq_of_mem_embracingPolyhedron_of_affineIndepOn {d m : ℕ}
    {p : Fin m → EuclideanSpace ℝ (Fin d)} {S : Set (Fin m)} (hS : AffineIndepOn ℝ p S)
    {x y : EuclideanSpace ℝ (Fin m)} (hx : x ∈ embracingPolyhedron p)
    (hy : y ∈ embracingPolyhedron p) (hxS : embracingSupp x ⊆ S) (hyS : embracingSupp y ⊆ S) :
    x = y := by
  classical
  obtain ⟨_, hx_sum, hx_vec⟩ := mem_embracingPolyhedron_iff_convexCombo.mp hx
  obtain ⟨_, hy_sum, hy_vec⟩ := mem_embracingPolyhedron_iff_convexCombo.mp hy
  have hx_out : ∀ j ∉ S, x j = 0 := fun j hj ↦ by_contra fun hne ↦ hj (hxS hne)
  have hy_out : ∀ j ∉ S, y j = 0 := fun j hj ↦ by_contra fun hne ↦ hj (hyS hne)
  have hdiff_sum : ∑ j : S, (x j.1 - y j.1) = 0 := by
    rw [Finset.sum_sub_distrib, sum_subtype_eq_sum_univ S x.ofLp hx_out,
      sum_subtype_eq_sum_univ S y.ofLp hy_out, hx_sum, hy_sum, sub_self]
  have hdiff_vec :
      (Finset.univ : Finset S).weightedVSub (fun j : S ↦ p j.1)
        (fun j : S ↦ x j.1 - y j.1) = 0 := by
    rw [(Finset.univ : Finset S).weightedVSub_eq_linear_combination hdiff_sum]
    simp_rw [sub_smul, Finset.sum_sub_distrib]
    rw [sum_subtype_eq_sum_univ S (fun j ↦ x j • p j) (fun j hj ↦ by simp [hx_out j hj]),
      sum_subtype_eq_sum_univ S (fun j ↦ y j • p j) (fun j hj ↦ by simp [hy_out j hj]),
      hx_vec, hy_vec, sub_self]
  ext j
  by_cases hj : j ∈ S
  · exact sub_eq_zero.mp (hS Finset.univ (fun k ↦ x k.1 - y k.1) hdiff_sum hdiff_vec ⟨j, hj⟩
      (Finset.mem_univ _))
  · rw [hx_out j hj, hy_out j hj]

/-- Every `0`-embracing affinely independent subfamily `S` of `p` yields a unique point `x` of
`embracingPolyhedron p` supported in `S`, and `x` is an extreme point of `embracingPolyhedron p`. -/
theorem exists_mem_embracingPolyhedron_extremePoints_of_affineIndepOn {d m : ℕ}
    {p : Fin m → EuclideanSpace ℝ (Fin d)} {S : Set (Fin m)} (hS : AffineIndepOn ℝ p S)
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ convexHull ℝ (p '' S)) :
    ∃! x : EuclideanSpace ℝ (Fin m),
      x ∈ embracingPolyhedron p ∧ embracingSupp x ⊆ S ∧
        x ∈ (embracingPolyhedron p).extremePoints ℝ := by
  classical
  have h0' : (0 : EuclideanSpace ℝ (Fin d)) ∈ convexHull ℝ (Set.range (fun j : S ↦ p j)) := by
    rwa [show Set.range (fun j : S ↦ p j) = p '' S from by ext; simp]
  rw [convexHull_range_eq_exists_affineCombination] at h0'
  obtain ⟨u, w, hw_nn, hw_sum, hcomb⟩ := h0'
  let x : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun j ↦
    if hj : j ∈ S then (if (⟨j, hj⟩ : S) ∈ u then w ⟨j, hj⟩ else 0) else 0
  have hx_supp : embracingSupp x ⊆ S := fun j hj ↦ by_contra fun hjS ↦ hj (by simp [x, hjS])
  have hx_mem : x ∈ embracingPolyhedron p := by
    rw [mem_embracingPolyhedron_iff_convexCombo]
    have hx_out : ∀ j ∉ S, x j = 0 := fun j hj ↦ by simp [x, hj]
    refine ⟨fun j ↦ ?_, ?_, ?_⟩
    · dsimp [x]; split_ifs with hj hu
      · exact hw_nn _ hu
      · exact le_rfl
      · exact le_rfl
    · rw [← sum_subtype_eq_sum_univ S x.ofLp hx_out]
      simpa [x, Finset.sum_ite_mem, Finset.univ_inter] using hw_sum
    · rw [Finset.affineCombination_eq_linear_combination _ _ _ hw_sum] at hcomb
      rw [← sum_subtype_eq_sum_univ S (fun j ↦ x j • p j) (fun j hj ↦ by simp [hx_out j hj])]
      simpa [x, ite_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter] using hcomb
  have hx_ext : x ∈ (embracingPolyhedron p).extremePoints ℝ := by
    rw [mem_extremePoints_iff_left]
    refine ⟨hx_mem, fun y₁ hy₁ y₂ hy₂ ⟨a, b, ha, hb, hab, hmix⟩ ↦ ?_⟩
    have hy₁_supp : embracingSupp y₁ ⊆ S := fun j hj ↦ by_contra fun hjS ↦ by
      have hxj : x j = 0 := by_contra fun hne ↦ hjS (hx_supp hne)
      have hsumj : a * y₁ j + b * y₂ j = 0 := by
        simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hxj] using
          congr_arg (fun v : EuclideanSpace ℝ (Fin m) ↦ v j) hmix
      have hy₁_nn := mul_nonneg ha.le ((mem_embracingPolyhedron_iff.mp hy₁).1 j)
      have hy₂_nn := mul_nonneg hb.le ((mem_embracingPolyhedron_iff.mp hy₂).1 j)
      have h0a := (add_eq_zero_iff_of_nonneg hy₁_nn hy₂_nn).mp hsumj |>.1
      exact hj ((mul_eq_zero.mp h0a).resolve_left ha.ne')
    exact eq_of_mem_embracingPolyhedron_of_affineIndepOn hS hy₁ hx_mem hy₁_supp hx_supp
  refine ⟨x, ⟨hx_mem, hx_supp, hx_ext⟩, fun y ⟨hy_mem, hy_supp, _⟩ ↦
    eq_of_mem_embracingPolyhedron_of_affineIndepOn hS hy_mem hx_mem hy_supp hx_supp⟩

/-- Every `0`-embracing `d`-simplex `A ⊆ Set.range p` yields an extreme point `x` of
`embracingPolyhedron p` with `p '' embracingSupp x ⊆ A`. -/
theorem exists_mem_embracingPolyhedron_extremePoints_of_isZeroEmbracingSimplex {d m : ℕ}
    {p : Fin m → EuclideanSpace ℝ (Fin d)} {A : Set (EuclideanSpace ℝ (Fin d))}
    (hAp : A ⊆ Set.range p) (hA : IsZeroEmbracingSimplex A) :
    ∃ x ∈ (embracingPolyhedron p).extremePoints ℝ, p '' embracingSupp x ⊆ A := by
  classical
  choose f hf using fun a : A ↦ hAp a.2
  let S : Set (Fin m) := Set.range f
  have hpS : p '' S = A := by
    ext z; simp only [S, Set.mem_image, Set.mem_range, exists_exists_eq_and]
    exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ hf a ▸ a.2, fun hz ↦ ⟨⟨z, hz⟩, hf ⟨z, hz⟩⟩⟩
  have hinj : Function.Injective f := fun a b hab ↦ Subtype.ext <| by rw [← hf a, ← hf b, hab]
  let e : A ≃ S := Equiv.ofBijective (fun a ↦ ⟨f a, Set.mem_range_self a⟩)
    ⟨fun _ _ h ↦ hinj (congr_arg Subtype.val h), fun ⟨_, a, ha⟩ ↦ ⟨a, Subtype.ext ha⟩⟩
  have hS_ind : AffineIndepOn ℝ p S :=
    (affineIndependent_equiv' e (show (fun j : S ↦ p j.1) ∘ e = Subtype.val from
      funext fun a ↦ hf a)).mp hA.affineIndepOn
  obtain ⟨x, ⟨_, hx_supp, hx_ext⟩, _⟩ :=
    exists_mem_embracingPolyhedron_extremePoints_of_affineIndepOn hS_ind
      (hpS.symm ▸ hA.isZeroEmbracingSet)
  exact ⟨x, hx_ext, (Set.image_mono hx_supp).trans hpS.le⟩

private lemma midpoint_mem_openSegment_perturb {m : ℕ} (z c : EuclideanSpace ℝ (Fin m))
    (ε : ℝ) : z ∈ openSegment ℝ (z + ε • c) (z - ε • c) :=
  ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
    ext j; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring⟩

/-- Every extreme point `x` of `embracingPolyhedron p` has affinely independent support indices and
contains `0` in the convex hull of `p '' embracingSupp x`. -/
theorem extremePoint_affineIndepOn_and_zero_mem_convexHull {d m : ℕ}
    {p : Fin m → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin m)}
    (hx : x ∈ (embracingPolyhedron p).extremePoints ℝ) :
    AffineIndepOn ℝ p (embracingSupp x) ∧
      (0 : EuclideanSpace ℝ (Fin d)) ∈ convexHull ℝ (p '' embracingSupp x) := by
  classical
  have hxP : x ∈ embracingPolyhedron p := hx.1
  obtain ⟨hx_nn, hx_sum, hx_vec⟩ := mem_embracingPolyhedron_iff_convexCombo.mp hxP
  let Sfin : Finset (Fin m) := Finset.univ.filter (fun j ↦ j ∈ embracingSupp x)
  have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ convexHull ℝ (p '' embracingSupp x) := by
    have hsum_S : ∑ j ∈ Sfin, x j = 1 := by
      rw [← hx_sum, ← Finset.sum_subset (Finset.subset_univ Sfin) fun j _ hj ↦
        by_contra fun hne ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)]
    have hvec_S : ∑ j ∈ Sfin, x j • p j = 0 := by
      rw [← hx_vec, ← Finset.sum_subset (Finset.subset_univ Sfin) fun j _ hj ↦ by
        have hxj : x j = 0 :=
          by_contra fun hne ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
        simp [hxj]]
    simpa only [Finset.centerMass, hsum_S, inv_one, one_smul, hvec_S] using
      Finset.centerMass_mem_convexHull Sfin (fun j _ ↦ hx_nn j) (hsum_S ▸ one_pos)
        fun j hj ↦ Set.mem_image_of_mem p (Finset.mem_filter.mp hj).2
  refine ⟨?_, h0⟩
  by_contra hdep; rw [AffineIndepOn, affineIndependent_iff] at hdep; push Not at hdep
  obtain ⟨t, w, hw0, hwv, j₀, hj₀t, hj₀⟩ := hdep
  let c : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun j ↦
    if hj : j ∈ embracingSupp x then (if ⟨j, hj⟩ ∈ t then w ⟨j, hj⟩ else 0) else 0
  have hc_sum : ∑ j : Fin m, c j = 0 := by
    rw [← sum_subtype_eq_sum_univ (embracingSupp x) c.ofLp (fun j hj ↦ by simp [c, hj])]
    simpa [c, Finset.sum_ite_mem, Finset.univ_inter] using hw0
  have hc_vec : ∑ j : Fin m, c j • p j = 0 := by
    have hwv' : ∑ e ∈ t, w e • p e.1 = 0 := by
      simpa [t.weightedVSub_eq_linear_combination hw0] using hwv
    rw [← sum_subtype_eq_sum_univ (embracingSupp x) (fun j ↦ c j • p j)
      (fun j hj ↦ by simp [c, hj])]
    simpa [c, ite_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter] using hwv'
  obtain ⟨ε, hε_pos, hy₁, hy₂⟩ :=
    embracing_perturb_mem hxP (fun j hj ↦ by simp [c, hj]) hc_sum hc_vec
  have hcoord := congr_arg (fun v : EuclideanSpace ℝ (Fin m) ↦ v j₀.1)
    ((mem_extremePoints_iff_left.mp hx).2 _ hy₁ _ hy₂ (midpoint_mem_openSegment_perturb x c ε))
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hcoord
  have hcz : c j₀.1 = 0 := (mul_eq_zero.mp (add_eq_left.mp hcoord)).resolve_left hε_pos.ne'
  exact hj₀ (by simpa [c, j₀.2, hj₀t] using hcz)

/-- Any point `y ∈ embracingPolyhedron p` whose support lies inside an extreme point `x`'s
support must equal `x`. -/
theorem eq_of_mem_embracingPolyhedron_of_supp_subset {d m : ℕ}
    {p : Fin m → EuclideanSpace ℝ (Fin d)} {x y : EuclideanSpace ℝ (Fin m)}
    (hx : x ∈ (embracingPolyhedron p).extremePoints ℝ)
    (hy : y ∈ embracingPolyhedron p) (hsub : embracingSupp y ⊆ embracingSupp x) : y = x :=
  eq_of_mem_embracingPolyhedron_of_affineIndepOn
    (extremePoint_affineIndepOn_and_zero_mem_convexHull hx).1 hy hx.1 hsub Set.Subset.rfl

/-- The **`1`-skeleton** of `embracingPolyhedron p` on its set of extreme points: two distinct
extreme points are adjacent iff they lie on a common `1`-face (`Convex.IsEdge`). -/
@[nolint defsWithUnderscore]
def embracingSkeleton {d m : ℕ} (p : Fin m → EuclideanSpace ℝ (Fin d)) :
    SimpleGraph ↥((embracingPolyhedron p).extremePoints ℝ) where
  Adj u v := (u : EuclideanSpace ℝ (Fin m)) ≠ v ∧
    ∃ F : Set (EuclideanSpace ℝ (Fin m)),
      Convex.IsEdge (embracingPolyhedron p) F ∧
        (u : EuclideanSpace ℝ (Fin m)) ∈ F ∧ (v : EuclideanSpace ℝ (Fin m)) ∈ F
  symm := ⟨fun {_ _} h ↦ ⟨h.1.symm, let ⟨F, hF, hu, hv⟩ := h.2; ⟨F, hF, hv, hu⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `embracingSkeleton p`. -/
theorem embracingSkeleton_adj_iff {d m : ℕ} {p : Fin m → EuclideanSpace ℝ (Fin d)}
    {u v : ↥((embracingPolyhedron p).extremePoints ℝ)} :
    (embracingSkeleton p).Adj u v ↔
      (u : EuclideanSpace ℝ (Fin m)) ≠ v ∧
      ∃ F : Set (EuclideanSpace ℝ (Fin m)),
        Convex.IsEdge (embracingPolyhedron p) F ∧
          (u : EuclideanSpace ℝ (Fin m)) ∈ F ∧ (v : EuclideanSpace ℝ (Fin m)) ∈ F := Iff.rfl

/-- Under nondegeneracy (no `≤ d` points of `p` contain `0` in their convex hull), every extreme
point of `embracingPolyhedron p` has support of cardinality `d + 1` and its image is a
`0`-embracing `d`-simplex. -/
theorem isZeroEmbracingSimplex_of_extremePoint {d m : ℕ}
    {p : Fin m → EuclideanSpace ℝ (Fin d)}
    (hnd : ∀ I : Set (Fin m), I.ncard ≤ d → (0 : EuclideanSpace ℝ (Fin d)) ∉ convexHull ℝ (p '' I))
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ (embracingPolyhedron p).extremePoints ℝ) :
    (embracingSupp x).ncard = d + 1 ∧ IsZeroEmbracingSimplex (p '' embracingSupp x) := by
  classical
  obtain ⟨hind, h0⟩ := extremePoint_affineIndepOn_and_zero_mem_convexHull hx
  have hfin : (embracingSupp x).Finite := Set.toFinite _
  have : Fintype (embracingSupp x) := hfin.fintype
  have hle : (embracingSupp x).ncard ≤ d + 1 := by
    have hcard := hind.card_le_finrank_succ
    have hfinr :
        Module.finrank ℝ (vectorSpan ℝ (Set.range fun j : embracingSupp x ↦ p j.1)) ≤ d := by
      simpa [finrank_euclideanSpace_fin] using
        Submodule.finrank_le (vectorSpan ℝ (Set.range fun j : embracingSupp x ↦ p j.1))
    rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq] at hcard
    exact hcard.trans (Nat.add_le_add_right hfinr 1)
  have hgt : d < (embracingSupp x).ncard := by
    by_contra hle_d; exact hnd (embracingSupp x) (not_lt.mp hle_d) h0
  have hnc : (embracingSupp x).ncard = d + 1 := by omega
  have hinj : (embracingSupp x).InjOn p := hind.injOn
  let e : embracingSupp x ≃ (p '' embracingSupp x) := Equiv.Set.imageOfInjOn p _ hinj
  have hind_img : AffineIndepOn ℝ id (p '' embracingSupp x) :=
    (affineIndependent_equiv' e (funext fun _ ↦ rfl)).mp hind
  refine ⟨hnc, hfin.image p, hind_img, ?_, h0⟩
  rw [hinj.ncard_image, hnc]

/-- Under nondegeneracy, every edge `(u, v)` in `embracingSkeleton p` changes the support by
exactly one exchanged index: `|(embracingSupp u.1) △ (embracingSupp v.1)| = 2`. -/
theorem embracingSkeleton_adj_ncard_symmDiff_supp {d m : ℕ}
    {p : Fin m → EuclideanSpace ℝ (Fin d)}
    (hnd : ∀ I : Set (Fin m), I.ncard ≤ d → (0 : EuclideanSpace ℝ (Fin d)) ∉ convexHull ℝ (p '' I))
    {u v : ↥((embracingPolyhedron p).extremePoints ℝ)}
    (hadj : (embracingSkeleton p).Adj u v) :
    (symmDiff (embracingSupp u.1) (embracingSupp v.1)).ncard = 2 := by
  classical
  obtain ⟨hne, F, hFedge, huF, hvF⟩ := embracingSkeleton_adj_iff.mp hadj
  rw [Convex.isEdge_iff, Convex.isKFace_iff] at hFedge
  obtain ⟨hFface, -, hFdim⟩ := hFedge
  have hFconv : Convex ℝ F := hFface.convex (isConvexPolyhedron_embracingPolyhedron p).convex
  let z : EuclideanSpace ℝ (Fin m) := (1 / 2 : ℝ) • u.1 + (1 / 2 : ℝ) • v.1
  have hzF : z ∈ F := hFconv huF hvF (by norm_num) (by norm_num) (by norm_num)
  have hzP : z ∈ embracingPolyhedron p := hFface.subset hzF
  let S : Set (Fin m) := embracingSupp u.1 ∪ embracingSupp v.1
  have hz_supp : ∀ j, z j = 0 ↔ j ∉ S := fun j ↦ by
    have hunn := (mem_embracingPolyhedron_iff.mp u.2.1).1 j
    have hvnn := (mem_embracingPolyhedron_iff.mp v.2.1).1 j
    simp only [z, S, embracingSupp, Set.mem_union, Set.mem_ofPred_eq, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, not_or, not_not]
    exact ⟨fun hz0 ↦ ⟨by linarith, by linarith⟩, fun ⟨hu0, hv0⟩ ↦ by simp [hu0, hv0]⟩
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin m)) :=
    { carrier := {w | (∀ j ∉ S, w j = 0) ∧ (embracingMatrix p).mulVec w.ofLp = 0}
      zero_mem' := ⟨fun _ _ ↦ rfl, by simp⟩
      add_mem' := fun ha hb ↦
        ⟨fun j hj ↦ by simp [ha.1 j hj, hb.1 j hj], by simp [Matrix.mulVec_add, ha.2, hb.2]⟩
      smul_mem' := fun r a ha ↦
        ⟨fun j hj ↦ by simp [ha.1 j hj], by simp [Matrix.mulVec_smul, ha.2]⟩ }
  have hK_le : K ≤ vectorSpan ℝ F := by
    intro w hw
    have hw_sum : ∑ j, w j = 0 := by
      simpa [Matrix.mulVec, dotProduct] using congrFun hw.2 (Fin.last d)
    have hw_vec : ∑ j, w j • p j = 0 := by
      ext k; simpa [Matrix.mulVec, dotProduct, mul_comm, PiLp.smul_apply, smul_eq_mul] using
        congrFun hw.2 k.castSucc
    obtain ⟨ε, hε_pos, hy₁, hy₂⟩ :=
      embracing_perturb_mem hzP (fun j hj ↦ hw.1 j ((hz_supp j).mp hj)) hw_sum hw_vec
    have hy₁F : z + ε • w ∈ F := hFface.isExtreme.left_mem_of_mem_openSegment hy₁ hy₂ hzF
      (midpoint_mem_openSegment_perturb z w ε)
    have hvsub : ε • w ∈ vectorSpan ℝ F := by
      simpa [vsub_eq_sub, add_sub_cancel_left] using vsub_mem_vectorSpan ℝ hy₁F hzF
    simpa [inv_smul_smul₀ hε_pos.ne'] using (vectorSpan ℝ F).smul_mem ε⁻¹ hvsub
  have hK_finr : Module.finrank ℝ K ≤ 1 := (Submodule.finrank_mono hK_le).trans_eq hFdim
  let SuppSpace : Submodule ℝ (EuclideanSpace ℝ (Fin m)) :=
    { carrier := {w | ∀ j ∉ S, w j = 0}
      zero_mem' := fun _ _ ↦ rfl
      add_mem' := fun ha hb j hj ↦ by simp [ha j hj, hb j hj]
      smul_mem' := fun r a ha j hj ↦ by simp [ha j hj] }
  let L : SuppSpace →ₗ[ℝ] (Fin (d + 1) → ℝ) :=
    { toFun := fun w ↦ (embracingMatrix p).mulVec w.1.ofLp
      map_add' := fun a b ↦ by simp [Matrix.mulVec_add]
      map_smul' := fun r a ↦ by simp [Matrix.mulVec_smul] }
  have hker_eq : Module.finrank ℝ (LinearMap.ker L) = Module.finrank ℝ K :=
    LinearEquiv.finrank_eq
      { toFun := fun w ↦ ⟨w.1.1, w.1.2, w.2⟩, invFun := fun w ↦ ⟨⟨w.1, w.2.1⟩, w.2.2⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hSupp_eq : Module.finrank ℝ SuppSpace = S.ncard := by
    have heq : Module.finrank ℝ SuppSpace = Module.finrank ℝ (S → ℝ) :=
      LinearEquiv.finrank_eq
        { toFun := fun w j ↦ w.1 j.1
          invFun := fun f ↦ ⟨WithLp.toLp 2 fun j ↦ if hj : j ∈ S then f ⟨j, hj⟩ else 0,
            fun j hj ↦ by simp [hj]⟩
          left_inv := fun w ↦ Subtype.ext (by ext j; by_cases hj : j ∈ S <;> simp [hj, w.2 j])
          right_inv := fun f ↦ by ext j; simp [j.2]
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    rw [heq, Module.finrank_pi, Fintype.card_eq_nat_card, Nat.card_coe_set_eq]
  have hS_le : S.ncard ≤ d + 2 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker L
    have hrange : Module.finrank ℝ (LinearMap.range L) ≤ d + 1 := by
      simpa [Module.finrank_pi, Fintype.card_fin] using Submodule.finrank_le (LinearMap.range L)
    rw [hSupp_eq, hker_eq] at hrn; omega
  have hu_card := (isZeroEmbracingSimplex_of_extremePoint hnd u.2).1
  have hv_card := (isZeroEmbracingSimplex_of_extremePoint hnd v.2).1
  have hne_supp : embracingSupp u.1 ≠ embracingSupp v.1 := fun heq ↦ hne <|
    eq_of_mem_embracingPolyhedron_of_supp_subset v.2 u.2.1 heq.subset
  have hinter_lt : (embracingSupp u.1 ∩ embracingSupp v.1).ncard < d + 1 := by
    by_contra hge
    have heq_u : embracingSupp u.1 ∩ embracingSupp v.1 = embracingSupp u.1 :=
      Set.eq_of_subset_of_ncard_le Set.inter_subset_left (by omega) (Set.toFinite _)
    have hsub : embracingSupp u.1 ⊆ embracingSupp v.1 := heq_u ▸ Set.inter_subset_right
    exact hne_supp (Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite _))
  have hiu : (embracingSupp u.1 ∩ embracingSupp v.1).ncard + S.ncard =
      (embracingSupp u.1).ncard + (embracingSupp v.1).ncard :=
    Set.ncard_inter_add_ncard_union (embracingSupp u.1) (embracingSupp v.1)
      (Set.toFinite _) (Set.toFinite _)
  have hsd : (symmDiff (embracingSupp u.1) (embracingSupp v.1)).ncard +
      (embracingSupp u.1 ∩ embracingSupp v.1).ncard = S.ncard := by
    rw [Set.symmDiff_def]
    have hdisj : Disjoint ((embracingSupp u.1 \ embracingSupp v.1) ∪
        (embracingSupp v.1 \ embracingSupp u.1)) (embracingSupp u.1 ∩ embracingSupp v.1) := by
      rw [Set.disjoint_left]
      rintro j (⟨_, hjv⟩ | ⟨_, hju⟩) ⟨hju', hjv'⟩ <;> [exact hjv hjv'; exact hju hju']
    rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
    congr 1; ext j; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff, S]; tauto
  omega

/-- When `p` is injective and nondegenerate, every edge in `embracingSkeleton p` satisfies
`|(p '' embracingSupp u.1) △ (p '' embracingSupp v.1)| = 2`. -/
theorem embracingSkeleton_adj_ncard_symmDiff_image {d m : ℕ}
    {p : Fin m → EuclideanSpace ℝ (Fin d)} (hp : Function.Injective p)
    (hnd : ∀ I : Set (Fin m), I.ncard ≤ d → (0 : EuclideanSpace ℝ (Fin d)) ∉ convexHull ℝ (p '' I))
    {u v : ↥((embracingPolyhedron p).extremePoints ℝ)}
    (hadj : (embracingSkeleton p).Adj u v) :
    (symmDiff (p '' embracingSupp u.1) (p '' embracingSupp v.1)).ncard = 2 := by
  rw [← Set.image_symmDiff hp, Set.ncard_image_of_injective _ hp]
  exact embracingSkeleton_adj_ncard_symmDiff_supp hnd hadj

/-- Under injectivity and nondegeneracy, any walk `w` in `embracingSkeleton p` with `Set.range p`
lying in the union of the endpoint simplices induces a `0`-embracing exchange sequence of length
`w.length`. -/
theorem isZeroEmbracingExchangeSeq_of_walk {d m : ℕ}
    {p : Fin m → EuclideanSpace ℝ (Fin d)} (hp : Function.Injective p)
    (hnd : ∀ I : Set (Fin m), I.ncard ≤ d → (0 : EuclideanSpace ℝ (Fin d)) ∉ convexHull ℝ (p '' I))
    {u v : ↥((embracingPolyhedron p).extremePoints ℝ)} (w : (embracingSkeleton p).Walk u v)
    (hsub : Set.range p ⊆ (p '' embracingSupp u.1) ∪ (p '' embracingSupp v.1)) :
    IsZeroEmbracingExchangeSeq (p '' embracingSupp u.1) (p '' embracingSupp v.1)
      (fun i : Fin (w.length + 1) ↦ p '' embracingSupp (w.getVert i).1) :=
  ⟨by simp, by simp,
   fun i ↦ ⟨(Set.image_subset_range p _).trans hsub,
     (isZeroEmbracingSimplex_of_extremePoint hnd (w.getVert i).2).2⟩,
   fun i ↦ embracingSkeleton_adj_ncard_symmDiff_image hp hnd (w.adj_getVert_succ i.isLt)⟩

private lemma symmDiff_image_ncard_eq_zero_or_two {d m : ℕ}
    {p : Fin m → EuclideanSpace ℝ (Fin d)}
    (hnd : ∀ I : Set (Fin m), I.ncard ≤ d → (0 : EuclideanSpace ℝ (Fin d)) ∉ convexHull ℝ (p '' I))
    {u v : ↥((embracingPolyhedron p).extremePoints ℝ)}
    (hadj : (embracingSkeleton p).Adj u v) :
    p '' embracingSupp u.1 = p '' embracingSupp v.1 ∨
      (symmDiff (p '' embracingSupp u.1) (p '' embracingSupp v.1)).ncard = 2 := by
  classical
  have hsd := embracingSkeleton_adj_ncard_symmDiff_supp hnd hadj
  have hu_card := (isZeroEmbracingSimplex_of_extremePoint hnd u.2).1
  have hv_card := (isZeroEmbracingSimplex_of_extremePoint hnd v.2).1
  have hsd_eq : (embracingSupp u.1 \ embracingSupp v.1).ncard +
      (embracingSupp v.1 \ embracingSupp u.1).ncard = 2 := by
    rw [← hsd, Set.symmDiff_def, Set.ncard_union_eq _ (Set.toFinite _) (Set.toFinite _)]
    exact Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.1
  have hdiff_eq : (embracingSupp u.1 \ embracingSupp v.1).ncard =
      (embracingSupp v.1 \ embracingSupp u.1).ncard := by
    have h1 := Set.ncard_inter_add_ncard_sdiff_eq_ncard (embracingSupp u.1) (embracingSupp v.1)
      (Set.toFinite _)
    have h2 := Set.ncard_inter_add_ncard_sdiff_eq_ncard (embracingSupp v.1) (embracingSupp u.1)
      (Set.toFinite _)
    rw [Set.inter_comm] at h2; omega
  obtain ⟨a, ha⟩ :=
    Set.ncard_eq_one.mp (by omega : (embracingSupp u.1 \ embracingSupp v.1).ncard = 1)
  obtain ⟨b, hb⟩ :=
    Set.ncard_eq_one.mp (by omega : (embracingSupp v.1 \ embracingSupp u.1).ncard = 1)
  have ha_mem : a ∈ embracingSupp u.1 \ embracingSupp v.1 := ha ▸ Set.mem_singleton a
  have hb_mem : b ∈ embracingSupp v.1 \ embracingSupp u.1 := hb ▸ Set.mem_singleton b
  let I := embracingSupp u.1 ∩ embracingSupp v.1
  have hu_eq : embracingSupp u.1 = insert a I := by
    ext j; simp only [Set.mem_insert_iff, Set.mem_inter_iff, I]
    exact ⟨fun hj ↦ (em (j ∈ embracingSupp v.1)).elim (fun hjv ↦ Or.inr ⟨hj, hjv⟩)
      fun hjv ↦ Or.inl (Set.mem_singleton_iff.mp (ha ▸ ⟨hj, hjv⟩)),
      fun h ↦ h.elim (fun hja ↦ hja ▸ ha_mem.1) And.left⟩
  have hv_eq : embracingSupp v.1 = insert b I := by
    ext j; simp only [Set.mem_insert_iff, Set.mem_inter_iff, I]
    exact ⟨fun hj ↦ (em (j ∈ embracingSupp u.1)).elim (fun hju ↦ Or.inr ⟨hju, hj⟩)
      fun hju ↦ Or.inl (Set.mem_singleton_iff.mp (hb ▸ ⟨hj, hju⟩)),
      fun h ↦ h.elim (fun hjb ↦ hjb ▸ hb_mem.1) And.right⟩
  have hpu_not : p a ∉ p '' I := fun ⟨j, hj, heq⟩ ↦
    ha_mem.2 ((extremePoint_affineIndepOn_and_zero_mem_convexHull u.2).1.injOn
      ha_mem.1 hj.1 heq.symm ▸ hj.2)
  have hpv_not : p b ∉ p '' I := fun ⟨j, hj, heq⟩ ↦
    hb_mem.2 ((extremePoint_affineIndepOn_and_zero_mem_convexHull v.2).1.injOn
      hb_mem.1 hj.2 heq.symm ▸ hj.1)
  rw [hu_eq, hv_eq, Set.image_insert_eq, Set.image_insert_eq]
  by_cases hpab : p a = p b
  · exact Or.inl (by rw [hpab])
  · refine Or.inr ?_
    have heq : symmDiff (insert (p a) (p '' I)) (insert (p b) (p '' I)) = {p a, p b} := by
      ext z; simp only [Set.mem_symmDiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro (⟨rfl | hz, hnb⟩ | ⟨rfl | hz, hna⟩) <;>
          first | exact Or.inl rfl | exact Or.inr rfl | exact (hnb (Or.inr hz)).elim |
            exact (hna (Or.inr hz)).elim
      · rintro (rfl | rfl)
        · exact Or.inl ⟨Or.inl rfl, fun h ↦ h.elim hpab hpu_not⟩
        · exact Or.inr ⟨Or.inl rfl, fun h ↦ h.elim (Ne.symm hpab) hpv_not⟩
    rw [heq, Set.ncard_pair hpab]

private lemma exists_walk_seq_in_ambient {d m : ℕ}
    {p : Fin m → EuclideanSpace ℝ (Fin d)} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hpU : Set.range p ⊆ U)
    (hnd : ∀ I : Set (Fin m), I.ncard ≤ d → (0 : EuclideanSpace ℝ (Fin d)) ∉ convexHull ℝ (p '' I))
    {u v : ↥((embracingPolyhedron p).extremePoints ℝ)} (w : (embracingSkeleton p).Walk u v) :
    ∃ (q : ℕ) (T : Fin (q + 1) → Set (EuclideanSpace ℝ (Fin d))),
      q ≤ w.length ∧ T 0 = p '' embracingSupp u.1 ∧ T (Fin.last q) = p '' embracingSupp v.1 ∧
        (∀ i : Fin (q + 1), T i ⊆ U ∧ IsZeroEmbracingSimplex (T i)) ∧
        ∀ i : Fin q, (symmDiff (T i.castSucc) (T i.succ)).ncard = 2 := by
  induction w with
  | @nil a =>
    exact ⟨0, fun _ ↦ p '' embracingSupp a.1, le_rfl, rfl, rfl,
      fun _ ↦ ⟨(Set.image_subset_range p _).trans hpU,
        (isZeroEmbracingSimplex_of_extremePoint hnd a.2).2⟩, fun i ↦ Fin.elim0 i⟩
  | @cons a b c hadj w ih =>
    obtain ⟨q, T, hq, hT0, hTlast, hTU, hTdiff⟩ := ih
    rcases symmDiff_image_ncard_eq_zero_or_two hnd hadj with heq | hsd
    · refine ⟨q, T, hq.trans (Nat.le_succ _), hT0.trans heq.symm, hTlast, hTU, hTdiff⟩
    · let T' : Fin (q + 1 + 1) → Set (EuclideanSpace ℝ (Fin d)) := fun i ↦
        if hi : i.val = 0 then p '' embracingSupp a.1 else T ⟨i.val - 1, by omega⟩
      refine ⟨q + 1, T', Nat.succ_le_succ hq, by simp [T'], ?_, fun i ↦ ?_, fun i ↦ ?_⟩
      · simp only [T', Fin.last, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          ↓reduceDIte, Nat.add_sub_cancel]
        exact hTlast
      · by_cases hi : i.val = 0
        · simp only [T', hi, ↓reduceDIte]
          exact ⟨(Set.image_subset_range p _).trans hpU,
            (isZeroEmbracingSimplex_of_extremePoint hnd a.2).2⟩
        · simp only [T', hi, ↓reduceDIte]; exact hTU _
      · by_cases hi : i.val = 0
        · have h0 : i.castSucc = 0 := Fin.ext (by simp [hi])
          have h1 : i.succ = ⟨1, by omega⟩ := Fin.ext (by simp [hi])
          rw [h0, h1]
          simp only [T', Fin.val_zero, ↓reduceDIte, one_ne_zero, Nat.sub_self]
          change (symmDiff (p '' embracingSupp a.1) (T 0)).ncard = 2
          rwa [hT0]
        · have hcs : i.castSucc.val ≠ 0 := by simp [hi]
          have hsc : i.succ.val ≠ 0 := by simp
          simp only [T', hcs, hsc, ↓reduceDIte]
          have h1 : (⟨i.castSucc.val - 1, by omega⟩ : Fin (q + 1)) =
              (⟨i.val - 1, by omega⟩ : Fin q).castSucc := Fin.ext (by simp)
          have h2 : (⟨i.succ.val - 1, by omega⟩ : Fin (q + 1)) =
              (⟨i.val - 1, by omega⟩ : Fin q).succ := Fin.ext (by simp; omega)
          rw [h1, h2]; exact hTdiff _

/-- Without injectivity of `p`, any walk `w` in `embracingSkeleton p` (with `Set.range p` in the
union of the endpoint simplices) still yields a `0`-embracing exchange sequence of length
`q ≤ w.length`. -/
theorem exists_isZeroEmbracingExchangeSeq_of_walk {d m : ℕ}
    {p : Fin m → EuclideanSpace ℝ (Fin d)}
    (hnd : ∀ I : Set (Fin m), I.ncard ≤ d → (0 : EuclideanSpace ℝ (Fin d)) ∉ convexHull ℝ (p '' I))
    {u v : ↥((embracingPolyhedron p).extremePoints ℝ)} (w : (embracingSkeleton p).Walk u v)
    (hsub : Set.range p ⊆ (p '' embracingSupp u.1) ∪ (p '' embracingSupp v.1)) :
    ∃ (q : ℕ) (T : Fin (q + 1) → Set (EuclideanSpace ℝ (Fin d))),
      q ≤ w.length ∧
        IsZeroEmbracingExchangeSeq (p '' embracingSupp u.1) (p '' embracingSupp v.1) T :=
  exists_walk_seq_in_ambient hsub hnd w

/-- Concrete polyhedral non-vacuity witness on the `6`-point planar configuration formed by
`witnessSimplexA ∪ witnessSimplexB`. -/
theorem embracingPolyhedron_witness_isPolytope_and_extreme :
    let p : Fin 6 → EuclideanSpace ℝ (Fin 2) :=
      ![!₂[2, 0], !₂[-1, 2], !₂[-1, -2], !₂[1, -1], !₂[1, 3], !₂[-2, -1]]
    Convex.IsCompactPolyhedron (embracingPolyhedron p) ∧ Convex.IsPolytope (embracingPolyhedron p) ∧
      ∃ x ∈ (embracingPolyhedron p).extremePoints ℝ, p '' embracingSupp x ⊆ witnessSimplexA := by
  intro p
  have hA : witnessSimplexA ⊆ Set.range p := by
    rintro z (rfl | rfl | rfl) <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩]
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ convexHull ℝ (Set.range p) :=
    convexHull_mono hA witnessSimplexA_isZeroEmbracingSimplex.isZeroEmbracingSet
  exact ⟨isCompactPolyhedron_embracingPolyhedron_of_zero_mem_convexHull h0,
    isPolytope_embracingPolyhedron_of_zero_mem_convexHull h0,
    exists_mem_embracingPolyhedron_extremePoints_of_isZeroEmbracingSimplex hA
      witnessSimplexA_isZeroEmbracingSimplex⟩

end Polyhedron

end Papers.arxiv_2511_14526
