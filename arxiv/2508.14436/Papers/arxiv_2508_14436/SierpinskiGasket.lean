module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Asheesh Kumar Yadav, Himanshu Kumar,
Saurabh Verma, and Bilel Selmi, "Barnsley-Navascués fractal operators on Banach spaces on the
Sierpiński gasket", arXiv:2508.14436 (v2), https://arxiv.org/abs/2508.14436.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Dynamics.IteratedFunctionSystem.PostCriticallyFinite
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.ContinuousMap.Compact

/-!
# The Planar Sierpiński Gasket, Symbolic Coding, and Level-$N$ Vertex Hierarchies

This module formalizes the planar Sierpiński gasket $SG \subset \mathbb{R}^2$, its symbolic and
post-critically finite (p.c.f.) self-similar structure, level-$N$ cell decompositions $L_w(SG)$,
vertex hierarchies $V_N$, and boundary affine interpolation from Section 2 of Asheesh Kumar Yadav,
Himanshu Kumar, Saurabh Verma, and Bilel Selmi, *Barnsley-Navascués fractal operators on Banach
spaces on the Sierpiński gasket* (`arXiv:2508.14436v2`).

## Main declarations

- **Equilateral triangle vertices and Sierpiński contractions**:
  `Papers.arxiv_2508_14436.sgVertex`, `Papers.arxiv_2508_14436.sgVertex_injective`,
  `Papers.arxiv_2508_14436.dist_sgVertex_eq_one`, `Papers.arxiv_2508_14436.sgBoundarySet`,
  `Papers.arxiv_2508_14436.sgMap`, `Papers.arxiv_2508_14436.sgInvMap`,
  `Papers.arxiv_2508_14436.sgInvMap_sgMap`, `Papers.arxiv_2508_14436.sgMap_sgInvMap`,
  `Papers.arxiv_2508_14436.isContractingSimilarity_sgMap`,
  `Papers.arxiv_2508_14436.isHyperbolicIFSWith_sgMap`,
  `Papers.arxiv_2508_14436.isInjectiveIFS_sgMap`.
- **Sierpiński gasket attractor, coding map, and p.c.f. structure**:
  `Papers.arxiv_2508_14436.sierpinskiGasket`,
  `Papers.arxiv_2508_14436.isCompact_sierpinskiGasket`,
  `Papers.arxiv_2508_14436.nonempty_sierpinskiGasket`,
  `Papers.arxiv_2508_14436.sierpinskiGasket_eq_iUnion`,
  `Papers.arxiv_2508_14436.sgMap_mem_sierpinskiGasket`,
  `Papers.arxiv_2508_14436.sgVertex_mem_sierpinskiGasket`,
  `Papers.arxiv_2508_14436.sgCodingMap`, `Papers.arxiv_2508_14436.summable_sgCodingTerm`,
  `Papers.arxiv_2508_14436.isCodingMap_sgCodingMap`,
  `Papers.arxiv_2508_14436.ifsBoundary_sierpinskiGasket`,
  `Papers.arxiv_2508_14436.isPcfIFS_sierpinskiGasket`.
- **Level-$N$ tuple compositions, cells, vertex sets $V_N$, and affine interpolation**:
  `Papers.arxiv_2508_14436.sgTupleMap`, `Papers.arxiv_2508_14436.sgTupleInvMap`,
  `Papers.arxiv_2508_14436.sgCell`, `Papers.arxiv_2508_14436.sgSubMap`,
  `Papers.arxiv_2508_14436.sgVertexPt`, `Papers.arxiv_2508_14436.sgVertexSet`,
  `Papers.arxiv_2508_14436.sierpinskiGasket_eq_iUnion_sgCell`,
  `Papers.arxiv_2508_14436.sgTupleInvMap_mem_sierpinskiGasket`,
  `Papers.arxiv_2508_14436.sgCell_inter_sgCell_eq_of_ne`,
  `Papers.arxiv_2508_14436.sgVertexSet_zero`,
  `Papers.arxiv_2508_14436.sgBoundarySet_subset_sgVertexSet`,
  `Papers.arxiv_2508_14436.sgVertexSet_subset_sierpinskiGasket`,
  `Papers.arxiv_2508_14436.sgTupleMap_sgVertex_mem_sgVertexSet`,
  `Papers.arxiv_2508_14436.sgVertexSet_eq_iUnion_sgTupleMap`,
  `Papers.arxiv_2508_14436.finite_sgVertexSet`,
  `Papers.arxiv_2508_14436.closure_allVertices_sierpinskiGasket`,
  `Papers.arxiv_2508_14436.sgAffineInterp`.

## Source correspondence

- Sierpiński gasket IFS, attractor $SG = \bigcup_{i=1}^3 L_i(SG)$, $N$-fold compositions $L_w$, and
  vertex sets $V_N$ (`main2.tex`, Section 2, lines 146–152,
  `arXiv:2508.14436v2`): `sgVertex`, `sgBoundarySet`, `sgMap`, `sgInvMap`, `sierpinskiGasket`,
  `sierpinskiGasket_eq_iUnion`, `sgCodingMap`, `isCodingMap_sgCodingMap`,
  `ifsBoundary_sierpinskiGasket`, `isPcfIFS_sierpinskiGasket`, `sgTupleMap`, `sgTupleInvMap`,
  `sgCell`, `sgVertexSet`, `sgVertexSet_eq_iUnion_sgTupleMap`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_14436

open Dynamics Set
open scoped NNReal

section VerticesAndContractions

/-- The three vertices $p_0 = (0, 0)$, $p_1 = (1, 0)$, and $p_2 = (1/2, \sqrt{3}/2)$ of the unit
equilateral triangle in $\mathbb{R}^2$. -/
noncomputable def sgVertex : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => !₂[0, 0]
  | 1 => !₂[1, 0]
  | 2 => !₂[1 / 2, Real.sqrt 3 / 2]

@[simp, grind =] lemma sgVertex_zero : sgVertex 0 = !₂[(0 : ℝ), 0] := rfl
@[simp, grind =] lemma sgVertex_one : sgVertex 1 = !₂[(1 : ℝ), 0] := rfl
@[simp, grind =] lemma sgVertex_two : sgVertex 2 = !₂[(1 / 2 : ℝ), Real.sqrt 3 / 2] := rfl

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp

/-- Distinct indices in `Fin 3` map to distinct vertices of the unit equilateral triangle. -/
theorem sgVertex_injective : Function.Injective sgVertex := by
  intro i j h
  have h0 : (sgVertex i).ofLp 0 = (sgVertex j).ofLp 0 := congr_arg (fun v ↦ v.ofLp 0) h
  rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
    simp at h0 ⊢

/-- Any two distinct vertices of `sgVertex` lie at Euclidean distance $1$. -/
theorem dist_sgVertex_eq_one {i j : Fin 3} (hij : i ≠ j) : dist (sgVertex i) (sgVertex j) = 1 := by
  have hsq : dist (sgVertex i) (sgVertex j) ^ 2 = 1 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    simp only [Real.dist_eq, sq_abs]
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
      first | exact (hij rfl).elim | (simp; done) |
        (simp; nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)])
  nlinarith [dist_nonneg (x := sgVertex i) (y := sgVertex j)]

private lemma norm_sgVertex_le_one (i : Fin 3) : ‖sgVertex i‖ ≤ 1 := by
  have h0 : sgVertex 0 = 0 := by ext k; fin_cases k <;> simp
  rcases fin3_cases i with rfl | rfl | rfl
  · simp [h0]
  · have h1 := dist_sgVertex_eq_one (i := 1) (j := 0) (by decide)
    rw [h0, dist_zero_right] at h1; exact h1.le
  · have h2 := dist_sgVertex_eq_one (i := 2) (j := 0) (by decide)
    rw [h0, dist_zero_right] at h2; exact h2.le

/-- The three-point initial vertex set $V_0 = \{p_0, p_1, p_2\} \subset \mathbb{R}^2$. -/
noncomputable def sgBoundarySet : Set (EuclideanSpace ℝ (Fin 2)) := Set.range sgVertex

lemma sgBoundarySet_def : sgBoundarySet = Set.range sgVertex := rfl
@[simp, grind =] lemma mem_sgBoundarySet_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ sgBoundarySet ↔ ∃ i : Fin 3, sgVertex i = x := Iff.rfl
lemma sgVertex_mem_sgBoundarySet (i : Fin 3) : sgVertex i ∈ sgBoundarySet := ⟨i, rfl⟩

/-- The three Sierpiński gasket contraction maps $L_i(x) = \frac{1}{2}(x + p_i)$ on
$\mathbb{R}^2$. -/
noncomputable def sgMap (i : Fin 3) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (1 / 2 : ℝ) • (x + sgVertex i)

lemma sgMap_def (i : Fin 3) :
    sgMap i = fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) • (x + sgVertex i) := rfl
@[simp, grind =] lemma sgMap_apply (i : Fin 3) (x : EuclideanSpace ℝ (Fin 2)) :
    sgMap i x = (1 / 2 : ℝ) • (x + sgVertex i) := rfl

/-- The affine inverse maps $L_i^{-1}(x) = 2x - p_i$ associated with `sgMap`. -/
noncomputable def sgInvMap (i : Fin 3) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (2 : ℝ) • x - sgVertex i

lemma sgInvMap_def (i : Fin 3) :
    sgInvMap i = fun x : EuclideanSpace ℝ (Fin 2) ↦ (2 : ℝ) • x - sgVertex i := rfl
@[simp, grind =] lemma sgInvMap_apply (i : Fin 3) (x : EuclideanSpace ℝ (Fin 2)) :
    sgInvMap i x = (2 : ℝ) • x - sgVertex i := rfl

/-- Left-inverse identity $L_i^{-1}(L_i(x)) = x$ for every $i \in \mathrm{Fin}\,3$ and
$x \in \mathbb{R}^2$. -/
theorem sgInvMap_sgMap (i : Fin 3) (x : EuclideanSpace ℝ (Fin 2)) :
    sgInvMap i (sgMap i x) = x := by
  rw [sgInvMap_apply, sgMap_apply, smul_smul]; norm_num

/-- Right-inverse identity $L_i(L_i^{-1}(x)) = x$ for every $i \in \mathrm{Fin}\,3$ and
$x \in \mathbb{R}^2$. -/
theorem sgMap_sgInvMap (i : Fin 3) (x : EuclideanSpace ℝ (Fin 2)) :
    sgMap i (sgInvMap i x) = x := by
  rw [sgMap_apply, sgInvMap_apply, sub_add_cancel, smul_smul]; norm_num

/-- Each vertex $p_i$ is the fixed point of its corresponding contraction $L_i$. -/
theorem sgMap_sgVertex_self (i : Fin 3) : sgMap i (sgVertex i) = sgVertex i := by
  rw [sgMap_apply, ← two_smul ℝ (sgVertex i), smul_smul]; norm_num

/-- Each map $L_i$ is a contracting similarity on $\mathbb{R}^2$ with similarity ratio $1/2$. -/
theorem isContractingSimilarity_sgMap (i : Fin 3) : IsContractingSimilarity (1 / 2) (sgMap i) := by
  rw [isContractingSimilarity_iff]
  refine ⟨by norm_num, by norm_num, fun x y ↦ ?_⟩
  rw [sgMap_apply, sgMap_apply, dist_eq_norm, ← smul_sub, add_sub_add_right_eq_sub, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (by positivity), dist_eq_norm]

/-- The Sierpiński gasket IFS $(L_0, L_1, L_2)$ is hyperbolic on $\mathbb{R}^2$ with contraction
factor $1/2$. -/
theorem isHyperbolicIFSWith_sgMap : IsHyperbolicIFSWith (1 / 2) sgMap := by
  rw [isHyperbolicIFSWith_iff]
  refine ⟨by norm_num, fun i ↦ LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [(isContractingSimilarity_sgMap i).dist_eq x y]; push_cast; exact le_rfl

/-- Every branch $L_i$ of `sgMap` is injective on $\mathbb{R}^2$. -/
theorem isInjectiveIFS_sgMap : IsInjectiveIFS sgMap :=
  isInjectiveIFS_iff.mpr fun i ↦ Function.LeftInverse.injective (sgInvMap_sgMap i)

lemma continuous_sgMap (i : Fin 3) : Continuous (sgMap i) := isHyperbolicIFSWith_sgMap.continuous i

lemma continuous_sgInvMap (i : Fin 3) : Continuous (sgInvMap i) := by
  rw [sgInvMap_def]; exact (continuous_id.const_smul (2 : ℝ)).sub continuous_const

end VerticesAndContractions

section AttractorAndPcf

open Filter TopologicalSpace Metric
open scoped Topology

/-- The Sierpiński gasket $SG \subset \mathbb{R}^2$, defined as the unique nonempty compact
attractor of `sgMap`. -/
noncomputable def sierpinskiGasket : Set (EuclideanSpace ℝ (Fin 2)) :=
  (isHyperbolicIFSWith_sgMap.attractor : Set (EuclideanSpace ℝ (Fin 2)))

lemma sierpinskiGasket_def :
    sierpinskiGasket = (isHyperbolicIFSWith_sgMap.attractor : Set (EuclideanSpace ℝ (Fin 2))) := rfl

/-- The Sierpiński gasket $SG$ is a compact subset of $\mathbb{R}^2$. -/
theorem isCompact_sierpinskiGasket : IsCompact sierpinskiGasket :=
  isHyperbolicIFSWith_sgMap.attractor.isCompact

/-- The Sierpiński gasket $SG$ is nonempty. -/
theorem nonempty_sierpinskiGasket : sierpinskiGasket.Nonempty :=
  isHyperbolicIFSWith_sgMap.attractor.nonempty

/-- Compact-space instance on the subtype `sierpinskiGasket`. -/
instance instCompactSpaceSierpinskiGasket : CompactSpace sierpinskiGasket :=
  isCompact_iff_compactSpace.mp isCompact_sierpinskiGasket

/-- Nonemptiness instance on the subtype `sierpinskiGasket`. -/
instance instNonemptySierpinskiGasket : Nonempty sierpinskiGasket :=
  nonempty_sierpinskiGasket.to_subtype

/-- Self-similarity identity $SG = \bigcup_{i \in \mathrm{Fin}\,3} L_i(SG)$. -/
theorem sierpinskiGasket_eq_iUnion :
    sierpinskiGasket = ⋃ i : Fin 3, sgMap i '' sierpinskiGasket := by
  rw [sierpinskiGasket_def, isHyperbolicIFSWith_sgMap.attractor_eq]
  exact (iUnion_image_attractor isHyperbolicIFSWith_sgMap.isHyperbolicIFS).symm

/-- Each contraction $L_i$ maps points of $SG$ into $SG$. -/
theorem sgMap_mem_sierpinskiGasket (i : Fin 3) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ sierpinskiGasket) : sgMap i x ∈ sierpinskiGasket := by
  rw [sierpinskiGasket_eq_iUnion]; exact mem_iUnion.mpr ⟨i, x, hx, rfl⟩

/-- Each vertex $p_i$ of the equilateral triangle belongs to the Sierpiński gasket $SG$. -/
theorem sgVertex_mem_sierpinskiGasket (i : Fin 3) : sgVertex i ∈ sierpinskiGasket := by
  obtain ⟨x₀, hx₀⟩ := nonempty_sierpinskiGasket
  have hiter : ∀ n : ℕ, (sgMap i)^[n] x₀ ∈ sierpinskiGasket := fun n ↦ by
    induction n with
    | zero => exact hx₀
    | succ n ih => rw [Function.iterate_succ_apply']; exact sgMap_mem_sierpinskiGasket i ih
  have hcontr : ContractingWith (1 / 2) (sgMap i) := isHyperbolicIFSWith_sgMap.contractingWith i
  have hfix : ContractingWith.fixedPoint (sgMap i) hcontr = sgVertex i :=
    (ContractingWith.fixedPoint_unique hcontr (sgMap_sgVertex_self i)).symm
  exact isCompact_sierpinskiGasket.isClosed.mem_of_tendsto
    (hfix ▸ hcontr.tendsto_iterate_fixedPoint x₀) (Eventually.of_forall hiter)

private def sgTriangle : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 ≤ x.ofLp 1 ∧ x.ofLp 1 ≤ Real.sqrt 3 * x.ofLp 0 ∧
    x.ofLp 1 ≤ Real.sqrt 3 * (1 - x.ofLp 0)}

private lemma isClosed_sgTriangle : IsClosed sgTriangle := by
  have hc0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0) := PiLp.continuous_apply 2 _ 0
  have hc1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 1) := PiLp.continuous_apply 2 _ 1
  exact (isClosed_le continuous_const hc1).inter
    ((isClosed_le hc1 (continuous_const.mul hc0)).inter
      (isClosed_le hc1 (continuous_const.mul (continuous_const.sub hc0))))

private lemma sgVertex_mem_sgTriangle (i : Fin 3) : sgVertex i ∈ sgTriangle := by
  have h3 : (0 : ℝ) ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  rcases fin3_cases i with rfl | rfl | rfl
  · simp [sgTriangle, h3]
  · simp [sgTriangle, h3]
  · refine ⟨?_, ?_, ?_⟩ <;> (simp; linarith)

private lemma mapsTo_sgMap_sgTriangle (i : Fin 3) : MapsTo (sgMap i) sgTriangle sgTriangle := by
  intro x ⟨hx1, hx2, hx3⟩
  rcases sgVertex_mem_sgTriangle i with ⟨hv1, hv2, hv3⟩
  have h0 : (sgMap i x).ofLp 0 = (1 / 2 : ℝ) * (x.ofLp 0 + (sgVertex i).ofLp 0) := by
    simp [sgMap]; ring
  have h1 : (sgMap i x).ofLp 1 = (1 / 2 : ℝ) * (x.ofLp 1 + (sgVertex i).ofLp 1) := by
    simp [sgMap]; ring
  have hd1 : Real.sqrt 3 * (sgMap i x).ofLp 0 =
      (1 / 2 : ℝ) * (Real.sqrt 3 * x.ofLp 0 + Real.sqrt 3 * (sgVertex i).ofLp 0) := by
    rw [h0]; ring
  have hd2 : Real.sqrt 3 * (1 - (sgMap i x).ofLp 0) =
      (1 / 2 : ℝ) * (Real.sqrt 3 * (1 - x.ofLp 0) + Real.sqrt 3 * (1 - (sgVertex i).ofLp 0)) := by
    rw [h0]; ring
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma sierpinskiGasket_subset_sgTriangle : sierpinskiGasket ⊆ sgTriangle := by
  rw [sierpinskiGasket_def, isHyperbolicIFSWith_sgMap.attractor_eq]
  exact attractor_subset_of_mapsTo isHyperbolicIFSWith_sgMap.isHyperbolicIFS
    isClosed_sgTriangle ⟨sgVertex 0, sgVertex_mem_sgTriangle 0⟩ mapsTo_sgMap_sgTriangle

private lemma eq_sgVertex_of_sgMap_eq_sgMap {i j : Fin 3} (hij : i ≠ j)
    {y z : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ sgTriangle) (hz : z ∈ sgTriangle)
    (heq : sgMap i y = sgMap j z) : y = sgVertex j ∧ z = sgVertex i := by
  have h3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rcases hy with ⟨hy1, hy2, hy3⟩
  rcases hz with ⟨hz1, hz2, hz3⟩
  have h0 : y.ofLp 0 + (sgVertex i).ofLp 0 = z.ofLp 0 + (sgVertex j).ofLp 0 := by
    have := congr_arg (fun v ↦ v.ofLp 0) heq
    simp only [sgMap_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul] at this; linarith
  have h1 : y.ofLp 1 + (sgVertex i).ofLp 1 = z.ofLp 1 + (sgVertex j).ofLp 1 := by
    have := congr_arg (fun v ↦ v.ofLp 1) heq
    simp only [sgMap_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul] at this; linarith
  have hmky : ∀ k : Fin 3, y.ofLp 0 = (sgVertex k).ofLp 0 →
      y.ofLp 1 = (sgVertex k).ofLp 1 → y = sgVertex k := fun k ha hb ↦ by
    ext m; fin_cases m <;> [exact ha; exact hb]
  have hmkz : ∀ k : Fin 3, z.ofLp 0 = (sgVertex k).ofLp 0 →
      z.ofLp 1 = (sgVertex k).ofLp 1 → z = sgVertex k := fun k ha hb ↦ by
    ext m; fin_cases m <;> [exact ha; exact hb]
  rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
    first | exact (hij rfl).elim |
      (simp at h0 h1; exact ⟨hmky _ (by simp; nlinarith) (by simp; nlinarith),
        hmkz _ (by simp; nlinarith) (by simp; nlinarith)⟩)

/-- Explicit symbolic coding map $\pi(\omega) = \sum_{n=0}^{\infty} 2^{-(n+1)} p_{\omega_n}$ from
infinite sequences $\mathbb{N} \to \mathrm{Fin}\,3$ onto the Sierpiński gasket. -/
noncomputable def sgCodingMap (ω : ℕ → Fin 3) : EuclideanSpace ℝ (Fin 2) :=
  ∑' n : ℕ, ((1 / 2 : ℝ) ^ (n + 1)) • sgVertex (ω n)

lemma sgCodingMap_def (ω : ℕ → Fin 3) :
    sgCodingMap ω = ∑' n : ℕ, ((1 / 2 : ℝ) ^ (n + 1)) • sgVertex (ω n) := rfl

private lemma summable_half_pow_succ : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) := by
  have h1 : (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) = fun n ↦ (1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) :=
    funext fun n ↦ pow_succ (1 / 2 : ℝ) n
  rw [h1]; exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _

/-- The dyadic series defining `sgCodingMap` is summable in $\mathbb{R}^2$ for every
sequence $\omega : \mathbb{N} \to \mathrm{Fin}\,3$. -/
theorem summable_sgCodingTerm (ω : ℕ → Fin 3) :
    Summable (fun n : ℕ ↦ ((1 / 2 : ℝ) ^ (n + 1)) • sgVertex (ω n)) := by
  refine Summable.of_norm_bounded summable_half_pow_succ fun n ↦ ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (norm_sgVertex_le_one (ω n))

private lemma norm_sgCodingMap_le_one (ω : ℕ → Fin 3) : ‖sgCodingMap ω‖ ≤ 1 := by
  have hsum1 : (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1)) = 1 := by
    have h1 : (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) = fun n ↦ (1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) :=
      funext fun n ↦ pow_succ (1 / 2 : ℝ) n
    rw [h1, tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  refine (norm_tsum_le_tsum_norm (summable_sgCodingTerm ω).norm).trans ?_
  refine ((summable_sgCodingTerm ω).norm.tsum_le_tsum (fun n ↦ ?_) summable_half_pow_succ).trans_eq
    hsum1
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (norm_sgVertex_le_one (ω n))

/-- Prepending a symbol $i \in \mathrm{Fin}\,3$ intertwines `sgCodingMap` with `sgMap i`. -/
@[simp, grind =] theorem sgCodingMap_seqPrepend (i : Fin 3) (ω : ℕ → Fin 3) :
    sgCodingMap (seqPrepend i ω) = sgMap i (sgCodingMap ω) := by
  rw [sgCodingMap_def, (summable_sgCodingTerm (seqPrepend i ω)).tsum_eq_zero_add]
  simp only [seqPrepend_zero, seqPrepend_succ, zero_add, pow_one]
  have htail : (∑' n : ℕ, ((1 / 2 : ℝ) ^ (n + 1 + 1)) • sgVertex (ω n)) =
      (1 / 2 : ℝ) • sgCodingMap ω := by
    rw [sgCodingMap_def, ← tsum_const_smul'' (1 / 2 : ℝ)]
    congr 1; ext n; rw [pow_succ', mul_smul]
  rw [htail, sgMap_apply, smul_add, add_comm]

/-- A constant symbolic sequence $(i, i, \dots)$ maps under `sgCodingMap` to `sgVertex i`. -/
theorem sgCodingMap_const (i : Fin 3) : sgCodingMap (fun _ : ℕ ↦ i) = sgVertex i := by
  have hcontr : ContractingWith (1 / 2) (sgMap i) := isHyperbolicIFSWith_sgMap.contractingWith i
  have hprep : seqPrepend i (fun _ : ℕ ↦ i) = fun _ : ℕ ↦ i := by funext n; cases n <;> rfl
  have hfix₁ : sgMap i (sgCodingMap (fun _ : ℕ ↦ i)) = sgCodingMap (fun _ : ℕ ↦ i) := by
    rw [← sgCodingMap_seqPrepend, hprep]
  exact (ContractingWith.fixedPoint_unique hcontr hfix₁).trans
    (ContractingWith.fixedPoint_unique hcontr (sgMap_sgVertex_self i)).symm

/-- The series map `sgCodingMap` is the unique symbolic coding map for `sgMap` onto
`sierpinskiGasket`. -/
theorem isCodingMap_sgCodingMap : IsCodingMap sgMap sierpinskiGasket sgCodingMap := by
  rcases existsUnique_codingMap isHyperbolicIFSWith_sgMap with ⟨π, hπ, _⟩
  rw [← sierpinskiGasket_def] at hπ
  have hword : ∀ (w : Word (Fin 3)) (ω : ℕ → Fin 3),
      sgCodingMap (seqAppendWord w ω) = wordMap sgMap w (sgCodingMap ω) := fun w ω ↦ by
    induction w with
    | nil => rfl
    | cons i w ih => simp [sgCodingMap_seqPrepend, ih]
  have hball : sierpinskiGasket ⊆ Metric.closedBall 0 1 := by
    rw [sierpinskiGasket_def, isHyperbolicIFSWith_sgMap.attractor_eq]
    refine attractor_subset_of_mapsTo isHyperbolicIFSWith_sgMap.isHyperbolicIFS
      Metric.isClosed_closedBall ⟨0, Metric.mem_closedBall_self zero_le_one⟩ fun i x hx ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
    rw [sgMap_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    linarith [(norm_add_le x (sgVertex i)).trans (add_le_add hx (norm_sgVertex_le_one i))]
  have hEq : sgCodingMap = π := by
    funext ω; refine dist_le_zero.mp ?_
    have htend : Tendsto (fun n : ℕ ↦ ((1 / 2 : ℝ) ^ n) * 2) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_const 2
    refine ge_of_tendsto' htend fun n ↦ ?_
    have h1 : sgCodingMap ω = wordMap sgMap (seqRestrict ω n) (sgCodingMap (seqShift^[n] ω)) := by
      rw [← hword, seqAppendWord_seqRestrict_seqShift]
    have h2 : π ω = wordMap sgMap (seqRestrict ω n) (π (seqShift^[n] ω)) := by
      rw [← hπ.map_seqAppendWord, seqAppendWord_seqRestrict_seqShift]
    have hd := (lipschitzWith_wordMap isHyperbolicIFSWith_sgMap.lipschitzWith
      (seqRestrict ω n)).dist_le_mul (sgCodingMap (seqShift^[n] ω)) (π (seqShift^[n] ω))
    rw [← h1, ← h2, length_seqRestrict] at hd
    have hπ_norm : ‖π (seqShift^[n] ω)‖ ≤ 1 := by
      simpa [dist_zero_right] using hball (hπ.mem_attractor _)
    have hbound : dist (sgCodingMap (seqShift^[n] ω)) (π (seqShift^[n] ω)) ≤ 2 :=
      (dist_le_norm_add_norm _ _).trans (by linarith [norm_sgCodingMap_le_one (seqShift^[n] ω)])
    exact hd.trans (by push_cast; exact mul_le_mul_of_nonneg_left hbound (by positivity))
  exact hEq ▸ hπ

private lemma sgMap_eq_sgVertex_iff {k i : Fin 3} {y : EuclideanSpace ℝ (Fin 2)}
    (hy : y ∈ sgTriangle) : sgMap k y = sgVertex i ↔ k = i ∧ y = sgVertex i := by
  refine ⟨fun h ↦ ?_, fun ⟨hk, hy_eq⟩ ↦ by rw [hk, hy_eq, sgMap_sgVertex_self]⟩
  rw [← sgMap_sgVertex_self i] at h
  rcases eq_or_ne k i with rfl | hki
  · exact ⟨rfl, isInjectiveIFS_sgMap k h⟩
  · exact (hki (sgVertex_injective
      (eq_sgVertex_of_sgMap_eq_sgMap hki hy (sgVertex_mem_sgTriangle i) h).2).symm).elim

private lemma sgCodingMap_eq_sgVertex_iff (ω : ℕ → Fin 3) (i : Fin 3) :
    sgCodingMap ω = sgVertex i ↔ ω = fun _ : ℕ ↦ i := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, sgCodingMap_const]⟩
  have hshift : ∀ τ : ℕ → Fin 3, sgCodingMap τ = sgVertex i →
      τ 0 = i ∧ sgCodingMap (seqShift τ) = sgVertex i := fun τ hτ ↦ by
    have h0 : sgMap (τ 0) (sgCodingMap (seqShift τ)) = sgVertex i := by
      rw [← sgCodingMap_seqPrepend, seqPrepend_zero_seqShift, hτ]
    exact (sgMap_eq_sgVertex_iff
      (sierpinskiGasket_subset_sgTriangle (isCodingMap_sgCodingMap.mem_attractor _))).mp h0
  have hiter : ∀ n : ℕ, sgCodingMap (seqShift^[n] ω) = sgVertex i := fun n ↦ by
    induction n with
    | zero => exact h
    | succ n ih => rw [Function.iterate_succ_apply']; exact (hshift _ ih).2
  funext n
  have hn := (hshift (seqShift^[n] ω) (hiter n)).1
  rwa [seqShift_iterate, zero_add] at hn

private lemma postCriticalSet_sierpinskiGasket :
    postCriticalSet sgMap sierpinskiGasket sgCodingMap =
      Set.range (fun i : Fin 3 ↦ fun _ : ℕ ↦ i) := by
  ext ω; rw [mem_postCriticalSet_iff, mem_range]
  constructor
  · rintro ⟨m, τ, hτ, rfl⟩
    rw [mem_criticalSet_iff, mem_criticalOverlap_iff] at hτ
    rcases hτ with ⟨i, j, hij, ⟨y, hy, hiy⟩, ⟨z, hz, hjz⟩⟩
    rcases eq_sgVertex_of_sgMap_eq_sgMap hij
      (sierpinskiGasket_subset_sgTriangle hy) (sierpinskiGasket_subset_sgTriangle hz)
      (hiy.trans hjz.symm) with ⟨rfl, rfl⟩
    have hτ_eq : sgMap (τ 0) (sgCodingMap (seqShift τ)) = sgMap i (sgVertex j) := by
      rw [← sgCodingMap_seqPrepend, seqPrepend_zero_seqShift, hiy]
    have hshift_const : ∃ k : Fin 3, seqShift τ = fun _ : ℕ ↦ k := by
      rcases eq_or_ne (τ 0) i with h0 | h0
      · rw [h0] at hτ_eq
        exact ⟨j, (sgCodingMap_eq_sgVertex_iff _ j).mp (isInjectiveIFS_sgMap i hτ_eq)⟩
      · have hp := eq_sgVertex_of_sgMap_eq_sgMap h0
          (sierpinskiGasket_subset_sgTriangle (isCodingMap_sgCodingMap.mem_attractor _))
          (sgVertex_mem_sgTriangle j) hτ_eq
        exact ⟨i, (sgCodingMap_eq_sgVertex_iff _ i).mp hp.1⟩
    rcases hshift_const with ⟨k, hk⟩
    refine ⟨k, funext fun n ↦ ?_⟩
    rw [seqShift_iterate]
    simpa [seqShift_apply, Nat.add_assoc, Nat.add_comm 1 m] using
      (congr_arg (fun f : ℕ → Fin 3 ↦ f (n + m)) hk).symm
  · rintro ⟨k, rfl⟩
    let i : Fin 3 := k + 1
    have hik : i ≠ k := by fin_cases k <;> decide
    refine ⟨0, seqPrepend i (fun _ : ℕ ↦ k), ?_, rfl⟩
    rw [mem_criticalSet_iff, mem_criticalOverlap_iff]
    exact ⟨i, k, hik,
      ⟨sgVertex k, sgVertex_mem_sierpinskiGasket k, by simp [sgCodingMap_const]⟩,
      ⟨sgVertex i, sgVertex_mem_sierpinskiGasket i,
        by simp [sgCodingMap_const, sgMap_apply, add_comm]⟩⟩

/-- Kigami's symbolic boundary $V_0 = \pi(\mathcal{P})$ of the Sierpiński gasket equals the
three-point triangle vertex set `sgBoundarySet`. -/
theorem ifsBoundary_sierpinskiGasket :
    ifsBoundary sgMap sierpinskiGasket sgCodingMap = sgBoundarySet := by
  rw [ifsBoundary_def, postCriticalSet_sierpinskiGasket, ← range_comp]
  ext x; simp [sgBoundarySet_def, sgCodingMap_const]

/-- The Sierpiński gasket $(L_0, L_1, L_2)$ with coding map `sgCodingMap` is a post-critically
finite (p.c.f.) self-similar system with contraction factor $1/2$. -/
theorem isPcfIFS_sierpinskiGasket : IsPcfIFS (1 / 2) sgMap sierpinskiGasket sgCodingMap := by
  rw [isPcfIFS_iff]
  refine ⟨isHyperbolicIFSWith_sgMap, isInjectiveIFS_sgMap, isCodingMap_sgCodingMap, ?_⟩
  rw [postCriticalSet_sierpinskiGasket]; exact Set.finite_range _

end AttractorAndPcf

section CellsAndVertices

/-- The $N$-fold composition $L_w = L_{w_0} \circ \cdots \circ L_{w_{N-1}}$ on $\mathbb{R}^2$
associated with a tuple word $w \in (\mathrm{Fin}\,3)^N$. -/
noncomputable def sgTupleMap {N : ℕ} (w : Fin N → Fin 3) :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  wordMap sgMap (List.ofFn w)

lemma sgTupleMap_def {N : ℕ} (w : Fin N → Fin 3) : sgTupleMap w = wordMap sgMap (List.ofFn w) := rfl

/-- The $N$-fold inverse map $L_w^{-1} = L_{w_{N-1}}^{-1} \circ \cdots \circ L_{w_0}^{-1}$ on
$\mathbb{R}^2$ associated with a tuple word $w \in (\mathrm{Fin}\,3)^N$. -/
noncomputable def sgTupleInvMap {N : ℕ} (w : Fin N → Fin 3) :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  (List.ofFn w).foldl (fun g i ↦ sgInvMap i ∘ g) id

lemma sgTupleInvMap_def {N : ℕ} (w : Fin N → Fin 3) :
    sgTupleInvMap w = (List.ofFn w).foldl (fun g i ↦ sgInvMap i ∘ g) id := rfl

private lemma foldl_sgInvMap_comp (l : List (Fin 3))
    (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    l.foldl (fun h i ↦ sgInvMap i ∘ h) g = l.foldl (fun h i ↦ sgInvMap i ∘ h) id ∘ g := by
  induction l generalizing g with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih (sgInvMap i ∘ g), ih (sgInvMap i ∘ id)]; rfl

private lemma foldl_sgInvMap_wordMap (l : List (Fin 3)) (x : EuclideanSpace ℝ (Fin 2)) :
    l.foldl (fun h i ↦ sgInvMap i ∘ h) id (wordMap sgMap l x) = x := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldl_cons, foldl_sgInvMap_comp, Function.comp_apply, Function.comp_apply, id_eq,
      wordMap_cons, Function.comp_apply, sgInvMap_sgMap, ih]

private lemma wordMap_foldl_sgInvMap (l : List (Fin 3)) (x : EuclideanSpace ℝ (Fin 2)) :
    wordMap sgMap l (l.foldl (fun h i ↦ sgInvMap i ∘ h) id x) = x := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldl_cons, foldl_sgInvMap_comp, Function.comp_apply, Function.comp_apply, id_eq,
      wordMap_cons, Function.comp_apply, ih, sgMap_sgInvMap]

private lemma continuous_foldl_sgInvMap (l : List (Fin 3)) :
    Continuous (l.foldl (fun h i ↦ sgInvMap i ∘ h) id) := by
  induction l with
  | nil => exact continuous_id
  | cons i l ih =>
    rw [List.foldl_cons, foldl_sgInvMap_comp]
    exact ih.comp ((continuous_sgInvMap i).comp continuous_id)

/-- Left-inverse identity $L_w^{-1}(L_w(x)) = x$ for every $w \in (\mathrm{Fin}\,3)^N$ and
$x \in \mathbb{R}^2$. -/
@[simp, grind =] theorem sgTupleInvMap_sgTupleMap {N : ℕ} (w : Fin N → Fin 3)
    (x : EuclideanSpace ℝ (Fin 2)) : sgTupleInvMap w (sgTupleMap w x) = x :=
  foldl_sgInvMap_wordMap (List.ofFn w) x

/-- Right-inverse identity $L_w(L_w^{-1}(x)) = x$ for every $w \in (\mathrm{Fin}\,3)^N$ and
$x \in \mathbb{R}^2$. -/
@[simp, grind =] theorem sgTupleMap_sgTupleInvMap {N : ℕ} (w : Fin N → Fin 3)
    (x : EuclideanSpace ℝ (Fin 2)) : sgTupleMap w (sgTupleInvMap w x) = x :=
  wordMap_foldl_sgInvMap (List.ofFn w) x

/-- Every $N$-fold composition $L_w$ is injective on $\mathbb{R}^2$. -/
theorem sgTupleMap_injective {N : ℕ} (w : Fin N → Fin 3) : Function.Injective (sgTupleMap w) :=
  Function.LeftInverse.injective (sgTupleInvMap_sgTupleMap w)

/-- Continuity of `sgTupleMap w` on $\mathbb{R}^2$. -/
theorem continuous_sgTupleMap {N : ℕ} (w : Fin N → Fin 3) : Continuous (sgTupleMap w) :=
  continuous_wordMap continuous_sgMap (List.ofFn w)

/-- Continuity of `sgTupleInvMap w` on $\mathbb{R}^2$. -/
theorem continuous_sgTupleInvMap {N : ℕ} (w : Fin N → Fin 3) : Continuous (sgTupleInvMap w) :=
  continuous_foldl_sgInvMap (List.ofFn w)

/-- A constant tuple $w = (i, \dots, i) \in (\mathrm{Fin}\,3)^N$ fixes the vertex $p_i$. -/
@[simp, grind =] theorem sgTupleMap_const_sgVertex (N : ℕ) (i : Fin 3) :
    sgTupleMap (fun _ : Fin N ↦ i) (sgVertex i) = sgVertex i := by
  have hrep : ∀ l : List (Fin 3), (∀ a ∈ l, a = i) → wordMap sgMap l (sgVertex i) = sgVertex i := by
    intro l hl
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [wordMap_cons, Function.comp_apply, ih (fun b hb ↦ hl b (List.mem_cons_of_mem a hb)),
        hl a List.mem_cons_self, sgMap_sgVertex_self]
  exact hrep (List.ofFn (fun _ : Fin N ↦ i)) (by simp)

/-- Every $N$-fold composition $L_w$ maps $SG$ into $SG$. -/
theorem sgTupleMap_mem_sierpinskiGasket {N : ℕ} (w : Fin N → Fin 3)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ sierpinskiGasket) :
    sgTupleMap w x ∈ sierpinskiGasket :=
  ifsCell_subset_of_mapsTo isCodingMap_sgCodingMap.image_subset (List.ofFn w) ⟨x, hx, rfl⟩

/-- The level-$N$ cell $L_w(SG) \subset \mathbb{R}^2$ indexed by $w \in (\mathrm{Fin}\,3)^N$. -/
noncomputable def sgCell {N : ℕ} (w : Fin N → Fin 3) : Set (EuclideanSpace ℝ (Fin 2)) :=
  sgTupleMap w '' sierpinskiGasket

lemma sgCell_def {N : ℕ} (w : Fin N → Fin 3) : sgCell w = sgTupleMap w '' sierpinskiGasket := rfl
lemma sgCell_eq_ifsCell {N : ℕ} (w : Fin N → Fin 3) :
    sgCell w = ifsCell sgMap sierpinskiGasket (List.ofFn w) := rfl

/-- Every level-$N$ cell $L_w(SG)$ is compact in $\mathbb{R}^2$. -/
theorem isCompact_sgCell {N : ℕ} (w : Fin N → Fin 3) : IsCompact (sgCell w) :=
  isCompact_sierpinskiGasket.image (continuous_sgTupleMap w)

/-- Every level-$N$ cell $L_w(SG)$ is contained in $SG$. -/
theorem sgCell_subset_sierpinskiGasket {N : ℕ} (w : Fin N → Fin 3) :
    sgCell w ⊆ sierpinskiGasket := by
  rintro _ ⟨x, hx, rfl⟩; exact sgTupleMap_mem_sierpinskiGasket w hx

/-- Bundled continuous self-map $L_w : C(SG, SG)$ induced by `sgTupleMap w`. -/
noncomputable def sgSubMap {N : ℕ} (w : Fin N → Fin 3) : C(sierpinskiGasket, sierpinskiGasket) :=
  ⟨fun x ↦ ⟨sgTupleMap w x.1, sgTupleMap_mem_sierpinskiGasket w x.2⟩,
    ((continuous_sgTupleMap w).comp continuous_subtype_val).subtype_mk _⟩

@[simp, grind =] lemma coe_sgSubMap_apply {N : ℕ} (w : Fin N → Fin 3) (x : sierpinskiGasket) :
    (sgSubMap w x : EuclideanSpace ℝ (Fin 2)) = sgTupleMap w x.1 := rfl

lemma sgSubMap_apply {N : ℕ} (w : Fin N → Fin 3) (x : sierpinskiGasket) :
    sgSubMap w x = ⟨sgTupleMap w x.1, sgTupleMap_mem_sierpinskiGasket w x.2⟩ := rfl

/-- The triangle vertex $p_i$ bundled as a point of `sierpinskiGasket`. -/
noncomputable def sgVertexPt (i : Fin 3) : sierpinskiGasket :=
  ⟨sgVertex i, sgVertex_mem_sierpinskiGasket i⟩

@[simp, grind =] lemma coe_sgVertexPt (i : Fin 3) :
    (sgVertexPt i : EuclideanSpace ℝ (Fin 2)) = sgVertex i := rfl

@[simp, grind =] lemma sgSubMap_const_sgVertexPt (N : ℕ) (i : Fin 3) :
    sgSubMap (fun _ : Fin N ↦ i) (sgVertexPt i) = sgVertexPt i :=
  Subtype.ext (sgTupleMap_const_sgVertex N i)

/-- The $N$-th level vertex set $V_N \subset SG$ of the Sierpiński gasket. -/
noncomputable def sgVertexSet (N : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  ifsVertexSet sgMap sierpinskiGasket sgCodingMap N

lemma sgVertexSet_def (N : ℕ) : sgVertexSet N = ifsVertexSet sgMap sierpinskiGasket sgCodingMap N :=
  rfl

private lemma exists_ofFn_of_length {N : ℕ} {l : List (Fin 3)} (hl : l.length = N) :
    ∃ w : Fin N → Fin 3, List.ofFn w = l := by subst hl; exact ⟨l.get, List.ofFn_get l⟩

/-- Level-$N$ cell decomposition $SG = \bigcup_{w \in (\mathrm{Fin}\,3)^N} L_w(SG)$. -/
theorem sierpinskiGasket_eq_iUnion_sgCell (N : ℕ) :
    sierpinskiGasket = ⋃ w : Fin N → Fin 3, sgCell w := by
  have h := attractor_eq_iUnion_ifsCell sierpinskiGasket_eq_iUnion N
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · rw [h] at hx
    rcases mem_iUnion₂.mp hx with ⟨l, hl, hxl⟩
    rcases exists_ofFn_of_length (mem_wordsOfLength_iff.mp hl) with ⟨w, rfl⟩
    exact mem_iUnion.mpr ⟨w, hxl⟩
  · rcases mem_iUnion.mp hx with ⟨w, hxw⟩; exact sgCell_subset_sierpinskiGasket w hxw

/-- For every point $x \in L_w(SG)$, the inverse image $L_w^{-1}(x)$ lies in $SG$. -/
theorem sgTupleInvMap_mem_sierpinskiGasket {N : ℕ} {w : Fin N → Fin 3}
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ sgCell w) :
    sgTupleInvMap w x ∈ sierpinskiGasket := by
  rcases hx with ⟨y, hy, rfl⟩; rwa [sgTupleInvMap_sgTupleMap]

/-- Any two distinct level-$N$ cells $L_{w_1}(SG)$ and $L_{w_2}(SG)$ intersect precisely in the
common images of the boundary vertex set $V_0$. -/
theorem sgCell_inter_sgCell_eq_of_ne {N : ℕ} {w₁ w₂ : Fin N → Fin 3} (hne : w₁ ≠ w₂) :
    sgCell w₁ ∩ sgCell w₂ =
      sgTupleMap w₁ '' sgBoundarySet ∩ sgTupleMap w₂ '' sgBoundarySet := by
  have hlen : (List.ofFn w₁).length = (List.ofFn w₂).length := by simp
  have hne_list : List.ofFn w₁ ≠ List.ofFn w₂ := fun h ↦ hne (List.ofFn_injective h)
  simpa only [sgCell_eq_ifsCell, sgTupleMap_def, ifsBoundary_sierpinskiGasket] using
    ifsCell_inter_ifsCell_eq_of_ne isCodingMap_sgCodingMap isInjectiveIFS_sgMap hlen hne_list

/-- At level $0$, the vertex set $V_0$ equals `sgBoundarySet`. -/
@[simp, grind =] theorem sgVertexSet_zero : sgVertexSet 0 = sgBoundarySet := by
  rw [sgVertexSet_def, ifsVertexSet_zero, ifsBoundary_sierpinskiGasket]

/-- The initial boundary set $V_0$ is contained in every level-$N$ vertex set $V_N$. -/
theorem sgBoundarySet_subset_sgVertexSet (N : ℕ) : sgBoundarySet ⊆ sgVertexSet N := by
  rw [← sgVertexSet_zero]; exact monotone_ifsVertexSet isCodingMap_sgCodingMap (Nat.zero_le N)

/-- Every level-$N$ vertex set $V_N$ is contained in $SG$. -/
theorem sgVertexSet_subset_sierpinskiGasket (N : ℕ) : sgVertexSet N ⊆ sierpinskiGasket :=
  ifsVertexSet_subset isCodingMap_sgCodingMap N

/-- Characterization of $V_N$ as the union $\bigcup_{w \in (\mathrm{Fin}\,3)^N} L_w(V_0)$. -/
theorem sgVertexSet_eq_iUnion_sgTupleMap (N : ℕ) :
    sgVertexSet N = ⋃ w : Fin N → Fin 3, sgTupleMap w '' sgBoundarySet := by
  rw [sgVertexSet_def, ifsVertexSet_eq_iUnion_ifsBoundary, ifsBoundary_sierpinskiGasket]
  ext x; simp only [mem_iUnion, mem_wordsOfLength_iff]
  refine ⟨?_, fun ⟨w, hxw⟩ ↦ ⟨List.ofFn w, List.length_ofFn, hxw⟩⟩
  rintro ⟨l, hl, hxl⟩; rcases exists_ofFn_of_length hl with ⟨w, rfl⟩; exact ⟨w, hxl⟩

/-- For every tuple $w \in (\mathrm{Fin}\,3)^N$ and vertex index $i \in \mathrm{Fin}\,3$, the image
$L_w(p_i)$ belongs to $V_N$. -/
theorem sgTupleMap_sgVertex_mem_sgVertexSet {N : ℕ} (w : Fin N → Fin 3) (i : Fin 3) :
    sgTupleMap w (sgVertex i) ∈ sgVertexSet N := by
  rw [sgVertexSet_eq_iUnion_sgTupleMap]
  exact mem_iUnion.mpr ⟨w, sgVertex i, sgVertex_mem_sgBoundarySet i, rfl⟩

/-- Every level-$N$ vertex set $V_N$ is finite. -/
theorem finite_sgVertexSet (N : ℕ) : (sgVertexSet N).Finite :=
  isPcfIFS_sierpinskiGasket.finite_ifsVertexSet N

/-- The union $V_* = \bigcup_{N \in \mathbb{N}} V_N$ of all finite-level vertices is dense in the
Sierpiński gasket $SG$. -/
theorem closure_allVertices_sierpinskiGasket :
    closure (⋃ N : ℕ, sgVertexSet N) = sierpinskiGasket := by
  have heq : (⋃ N : ℕ, sgVertexSet N) = allVertices sgMap sierpinskiGasket sgCodingMap := by
    rw [allVertices_def]; rfl
  rw [heq]
  refine closure_allVertices_eq isHyperbolicIFSWith_sgMap isCodingMap_sgCodingMap
    isCompact_sierpinskiGasket.isClosed isCompact_sierpinskiGasket.isBounded ?_
  rw [ifsBoundary_sierpinskiGasket]; exact ⟨sgVertex 0, sgVertex_mem_sgBoundarySet 0⟩

/-- Planar affine interpolation $u \mapsto u_0 + (u_1 - u_0) x_0 +
\frac{2 u_2 - u_0 - u_1}{\sqrt{3}} x_1$ restricted to $SG$, matching any prescribed real values
$u : \mathrm{Fin}\,3 \to \mathbb{R}$ at the three boundary vertices $p_0, p_1, p_2$. -/
noncomputable def sgAffineInterp (u : Fin 3 → ℝ) : C(sierpinskiGasket, ℝ) :=
  ⟨fun x ↦ u 0 + (u 1 - u 0) * x.1.ofLp 0 + ((2 * u 2 - u 0 - u 1) / Real.sqrt 3) * x.1.ofLp 1, by
    have hc0 : Continuous (fun x : sierpinskiGasket ↦ x.1.ofLp 0) :=
      (PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val
    have hc1 : Continuous (fun x : sierpinskiGasket ↦ x.1.ofLp 1) :=
      (PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val
    exact (continuous_const.add (continuous_const.mul hc0)).add (continuous_const.mul hc1)⟩

lemma sgAffineInterp_def (u : Fin 3 → ℝ) (x : sierpinskiGasket) :
    sgAffineInterp u x =
      u 0 + (u 1 - u 0) * x.1.ofLp 0 + ((2 * u 2 - u 0 - u 1) / Real.sqrt 3) * x.1.ofLp 1 := rfl

/-- Evaluation of `sgAffineInterp u` at `sgVertexPt i` recovers `u i`. -/
@[simp, grind =] theorem sgAffineInterp_sgVertexPt (u : Fin 3 → ℝ) (i : Fin 3) :
    sgAffineInterp u (sgVertexPt i) = u i := by
  rw [sgAffineInterp_def, coe_sgVertexPt]
  rcases fin3_cases i with rfl | rfl | rfl
  · simp
  · simp
  · simp
    have h3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [h3]; ring

end CellsAndVertices

end Papers.arxiv_2508_14436
