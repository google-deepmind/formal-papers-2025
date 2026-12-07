module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keishi Sando, Hideitsu Hino, "Complex
   non-backtracking matrix for directed graphs", arXiv:2507.12503 (v2),
   https://arxiv.org/abs/2507.12503, DOI: https://doi.org/10.1093/comnet/cnaf012. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_12503.Matrices
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Edge-to-Vertex Block Operator Identity and In/Out-Vector Eigenpair Correspondence

Block-operator relation between the $2m \times 2m$ complex non-backtracking matrix $B_\alpha$ and
the $2n \times 2n$ vertex block operator $\begin{pmatrix} A_\alpha & -I \\ D - I & 0 \end{pmatrix}$
via stacked out/in-vectors $(g_\alpha^{\mathrm{out}}, g_\alpha^{\mathrm{in}})$, together with a
spectral analysis of eigenpair pushforwards under standard Lean axioms.

## Main declarations

- **Stacked vertex vector and $2n \times 2n$ block matrix**:
  `inOutVector`, `inOutVector_eq_zero_iff`, `inOutVector_ne_zero_iff`, `inOutVectorLinearMap`,
  `inOutBlockMatrix`, `inOutBlockMatrix_mulVec_elim`.
- **Edge-to-vertex operator identity**:
  `complexNonBacktrackingMatrix_mulVec_apply`,
  `sum_biNeighborFinset_complexNonBacktrackingMatrix_mulVec`,
  `mul_sum_strictOutNeighborFinset_complexNonBacktrackingMatrix_mulVec`,
  `star_mul_sum_strictInNeighborFinset_complexNonBacktrackingMatrix_mulVec`,
  `outVector_complexNonBacktrackingMatrix_mulVec`,
  `sum_biNeighborFinset_in_complexNonBacktrackingMatrix_mulVec`,
  `sum_strictInNeighborFinset_in_complexNonBacktrackingMatrix_mulVec`,
  `sum_strictOutNeighborFinset_in_complexNonBacktrackingMatrix_mulVec`,
  `inVector_complexNonBacktrackingMatrix_mulVec`,
  `inOutVector_complexNonBacktrackingMatrix_mulVec`.
- **Matrix eigenpairs, linear consequence, $K_4$ counterexample, and sharp repairs**:
  `IsMatrixEigenpair`, `isMatrixEigenpair_iff_hasEigenvector_toLin'`,
  `exists_isMatrixEigenpair_iff_det_sub_smul_eq_zero`,
  `exists_isMatrixEigenpair_iff_isRoot_charpoly`,
  `inOutBlockMatrix_mulVec_inOutVector_of_mulVec_eq`,
  `k4Digraph`, `k4CounterexampleVec`, `isMatrixEigenpair_k4CounterexampleVec`,
  `inOutVector_k4CounterexampleVec_eq_zero`, `not_isMatrixEigenpair_inOutVector_k4Counterexample`,
  `det_inOutBlockMatrix_k4Digraph_sub_neg_one`, `not_exists_isMatrixEigenpair_inOutBlockMatrix_k4`,
  `not_forall_isMatrixEigenpair_inOutBlockMatrix`,
  `isMatrixEigenpair_inOutBlockMatrix_iff`, `isMatrixEigenpair_inOutBlockMatrix_iff_or`,
  `outVector_ne_zero_of_isMatrixEigenpair`, `isMatrixEigenpair_inOutBlockMatrix_of_sq_ne_one`,
  `isMatrixEigenpair_inOutBlockMatrix_of_ne_one_of_ne_neg_one`,
  `isMatrixEigenpair_inOutBlockMatrix_nonvacuity`.

## Source correspondence

- Keishi Sando and Hideitsu Hino, *Complex non-backtracking matrix for directed graphs*,
  `arXiv:2507.12503v2`, `main.tex`
  (Section 3.2, Theorem 1, Eq. (7), and the unlabelled corollary, lines 486–569).

## Formalization Notes

- **Unlabelled Corollary (`main.tex`, lines 561–565, `arXiv:2507.12503v2`)**: The compiled
  statement claims without qualification that if $(\lambda, u) \in \mathbb{C} \times
  \mathbb{C}^{2m}$ is an eigenpair of $B_\alpha$, then $(\lambda, (u_\alpha^{\mathrm{out}},
  u_\alpha^{\mathrm{in}})^\top)$ is an eigenpair of the $2n \times 2n$ block matrix
  $\begin{pmatrix} A_\alpha & -I \\ D - I & 0 \end{pmatrix}$. While the homogeneous linear equation
  always holds (`inOutBlockMatrix_mulVec_inOutVector_of_mulVec_eq`), the stacked vertex vector can
  vanish identically when $\lambda = \pm 1$, violating the nonzero-eigenvector requirement; indeed,
  $\lambda$ need not even belong to the spectrum of the $2n \times 2n$ block matrix. On the
  loopless bidirectional complete digraph $K_4$ (`k4Digraph`, $n = 4$, $m = 6$, $12$ darts) with
  $\alpha = i$ ($|\alpha| = 1$, $\alpha^4 = 1$), the explicit nonzero vector `k4CounterexampleVec`
  satisfies $B_i u = -u$ (`isMatrixEigenpair_k4CounterexampleVec`), yet
  $(u_i^{\mathrm{out}}, u_i^{\mathrm{in}}) = 0$ (`inOutVector_k4CounterexampleVec_eq_zero`) and
  $\det(\mathrm{inOutBlockMatrix} - (-1)I) = 48 \neq 0$
  (`det_inOutBlockMatrix_k4Digraph_sub_neg_one`), so $-1$ admits no eigenvector in
  $\mathbb{C}^{2n}$ (`not_exists_isMatrixEigenpair_inOutBlockMatrix_k4`). We prove both the exact
  characterization `inOutVector G α u ≠ 0` (`isMatrixEigenpair_inOutBlockMatrix_iff`) and the
  unconditional sufficient condition $\lambda^2 \neq 1$
  (`isMatrixEigenpair_inOutBlockMatrix_of_sq_ne_one`).
-/

public section

namespace Papers.arxiv_2507_12503

open Finset Function
open scoped Matrix

/-! ### 1. Stacked Vertex Vector and $2n \times 2n$ Block Matrix -/

section StackedVectorAndBlockMatrix
variable {V : Type*} [Fintype V]

/-- Stacked vertex vector $(g_\alpha^{\mathrm{out}}, g_\alpha^{\mathrm{in}}) \in
\mathbb{C}^{V \oplus V}$ combining outgoing and incoming vertex aggregations of a dart vector `g`.
-/
noncomputable def inOutVector (G : Digraph V) (α : ℂ)
    (g : G.toSimpleGraphInclusive.Dart → ℂ) : V ⊕ V → ℂ :=
  Sum.elim (outVector G α g) (inVector G g)

lemma inOutVector_def (G : Digraph V) (α : ℂ) (g : G.toSimpleGraphInclusive.Dart → ℂ) :
    inOutVector G α g = Sum.elim (outVector G α g) (inVector G g) := by rfl

@[simp, grind =] theorem inOutVector_inl (G : Digraph V) (α : ℂ)
    (g : G.toSimpleGraphInclusive.Dart → ℂ) (u : V) :
    inOutVector G α g (Sum.inl u) = outVector G α g u := by rfl

@[simp, grind =] theorem inOutVector_inr (G : Digraph V) (α : ℂ)
    (g : G.toSimpleGraphInclusive.Dart → ℂ) (u : V) :
    inOutVector G α g (Sum.inr u) = inVector G g u := by rfl

@[simp] theorem inOutVector_zero (G : Digraph V) (α : ℂ) :
    inOutVector G α 0 = 0 := by
  ext x; cases x <;> simp

@[simp] theorem inOutVector_add (G : Digraph V) (α : ℂ)
    (g₁ g₂ : G.toSimpleGraphInclusive.Dart → ℂ) :
    inOutVector G α (g₁ + g₂) = inOutVector G α g₁ + inOutVector G α g₂ := by
  ext x; cases x <;> simp

@[simp] theorem inOutVector_smul (G : Digraph V) (α c : ℂ)
    (g : G.toSimpleGraphInclusive.Dart → ℂ) :
    inOutVector G α (c • g) = c • inOutVector G α g := by
  ext x; cases x <;> simp

/-- `inOutVector G α g` vanishes if and only if both `outVector G α g` and `inVector G g` vanish.
-/
theorem inOutVector_eq_zero_iff (G : Digraph V) (α : ℂ)
    (g : G.toSimpleGraphInclusive.Dart → ℂ) :
    inOutVector G α g = 0 ↔ outVector G α g = 0 ∧ inVector G g = 0 := by
  refine ⟨fun h ↦ ⟨funext fun u ↦ ?_, funext fun u ↦ ?_⟩, fun ⟨ho, hi⟩ ↦ ?_⟩
  · simpa using congrFun h (Sum.inl u)
  · simpa using congrFun h (Sum.inr u)
  · ext x; cases x <;> simp [ho, hi]

/-- `inOutVector G α g` is nonzero if and only if `outVector G α g ≠ 0` or `inVector G g ≠ 0`. -/
theorem inOutVector_ne_zero_iff (G : Digraph V) (α : ℂ)
    (g : G.toSimpleGraphInclusive.Dart → ℂ) :
    inOutVector G α g ≠ 0 ↔ outVector G α g ≠ 0 ∨ inVector G g ≠ 0 := by
  rw [ne_eq, inOutVector_eq_zero_iff, not_and_or]

/-- `inOutVector G α` bundled as a `ℂ`-linear map `(Dart → ℂ) →ₗ[ℂ] (V ⊕ V → ℂ)`. -/
noncomputable def inOutVectorLinearMap (G : Digraph V) (α : ℂ) :
    (G.toSimpleGraphInclusive.Dart → ℂ) →ₗ[ℂ] (V ⊕ V → ℂ) where
  toFun := inOutVector G α
  map_add' := inOutVector_add G α
  map_smul' := inOutVector_smul G α

@[simp] theorem inOutVectorLinearMap_apply (G : Digraph V) (α : ℂ)
    (g : G.toSimpleGraphInclusive.Dart → ℂ) :
    inOutVectorLinearMap G α g = inOutVector G α g := by rfl

/-- Vertex-indexed $2n \times 2n$ block operator $\begin{pmatrix} A_\alpha & -I \\ D - I & 0
\end{pmatrix}$ governing the action of $B_\alpha$ on stacked out/in-vectors. -/
noncomputable def inOutBlockMatrix (G : Digraph V) [DecidableEq V] (α : ℂ) :
    Matrix (V ⊕ V) (V ⊕ V) ℂ :=
  Matrix.fromBlocks (hermitianAdjMatrix G α) (-1) (mixedDegreeMatrix G ℂ - 1) 0

lemma inOutBlockMatrix_def (G : Digraph V) [DecidableEq V] (α : ℂ) :
    inOutBlockMatrix G α =
      Matrix.fromBlocks (hermitianAdjMatrix G α) (-1) (mixedDegreeMatrix G ℂ - 1) 0 := by rfl

@[simp, grind =] theorem inOutBlockMatrix_inl_inl (G : Digraph V) [DecidableEq V] (α : ℂ)
    (u v : V) :
    inOutBlockMatrix G α (Sum.inl u) (Sum.inl v) = hermitianAdjMatrix G α u v := by rfl

@[simp, grind =] theorem inOutBlockMatrix_inl_inr (G : Digraph V) [DecidableEq V] (α : ℂ)
    (u v : V) :
    inOutBlockMatrix G α (Sum.inl u) (Sum.inr v) = (-1 : Matrix V V ℂ) u v := by rfl

@[simp, grind =] theorem inOutBlockMatrix_inr_inl (G : Digraph V) [DecidableEq V] (α : ℂ)
    (u v : V) :
    inOutBlockMatrix G α (Sum.inr u) (Sum.inl v) = (mixedDegreeMatrix G ℂ - 1) u v := by rfl

@[simp, grind =] theorem inOutBlockMatrix_inr_inr (G : Digraph V) [DecidableEq V] (α : ℂ)
    (u v : V) :
    inOutBlockMatrix G α (Sum.inr u) (Sum.inr v) = 0 := by rfl

/-- Action of `inOutBlockMatrix G α` on a stacked vector `Sum.elim x y`. -/
theorem inOutBlockMatrix_mulVec_elim (G : Digraph V) [DecidableEq V] (α : ℂ) (x y : V → ℂ) :
    inOutBlockMatrix G α *ᵥ Sum.elim x y =
      Sum.elim (hermitianAdjMatrix G α *ᵥ x - y) ((mixedDegreeMatrix G ℂ - 1) *ᵥ x) := by
  rw [inOutBlockMatrix_def, Matrix.fromBlocks_mulVec]
  simp [Matrix.neg_mulVec, Matrix.one_mulVec, sub_eq_add_neg]

end StackedVectorAndBlockMatrix

/-! ### 2. Edge-to-Vertex Block Operator Identity -/

section OperatorIdentity
variable {V : Type*} [Fintype V]

/-- Evaluation of `complexNonBacktrackingMatrix G α *ᵥ g` at a dart `e` in terms of
`outVector G α g e.snd` and the reversed-dart contribution. -/
theorem complexNonBacktrackingMatrix_mulVec_apply (G : Digraph V)
    [Fintype G.toSimpleGraphInclusive.Dart] (α : ℂ)
    (g : G.toSimpleGraphInclusive.Dart → ℂ) (e : G.toSimpleGraphInclusive.Dart) :
    (complexNonBacktrackingMatrix G α *ᵥ g) e =
      outVector G α g e.snd - dartWeight G α e.symm * g e.symm := by
  classical
  rw [Matrix.mulVec, dotProduct, outVector_eq_sum_darts]
  have huniv : @Finset.univ G.toSimpleGraphInclusive.Dart SimpleGraph.Dart.fintype =
      @Finset.univ G.toSimpleGraphInclusive.Dart ‹_› := by congr; exact Subsingleton.elim _ _
  rw [huniv]
  have hmem : e.symm ∈ univ.filter (fun f : G.toSimpleGraphInclusive.Dart ↦ f.fst = e.snd) := by
    simp
  rw [← Finset.add_sum_erase _ _ hmem]
  have herase : (univ.filter (fun f : G.toSimpleGraphInclusive.Dart ↦ f.fst = e.snd)).erase
      e.symm = univ.filter (fun f : G.toSimpleGraphInclusive.Dart ↦
        e.snd = f.fst ∧ e.symm ≠ f) := by ext f; simp [eq_comm, and_comm]
  rw [herase]
  have hsum : (∑ f : G.toSimpleGraphInclusive.Dart,
      complexNonBacktrackingMatrix G α e f * g f) =
      ∑ f ∈ univ.filter (fun f : G.toSimpleGraphInclusive.Dart ↦ e.snd = f.fst ∧ e.symm ≠ f),
        dartWeight G α f * g f := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [complexNonBacktrackingMatrix_apply, nonBacktrackingMatrix_apply]
    split_ifs <;> ring
  rw [hsum]; ring

/-- Bidirectional neighborhood sum of `complexNonBacktrackingMatrix G α *ᵥ g` outgoing from `u`. -/
theorem sum_biNeighborFinset_complexNonBacktrackingMatrix_mulVec
    (G : Digraph V) [DecidableRel G.toSimpleGraphInclusive.Adj]
    [Fintype G.toSimpleGraphInclusive.Dart] (hG : G.IsLoopless) (α : ℂ)
    (g : G.toSimpleGraphInclusive.Dart → ℂ) (u : V) :
    (∑ v ∈ biNeighborFinset G u,
        if h : G.toSimpleGraphInclusive.Adj u v then
          (complexNonBacktrackingMatrix G α *ᵥ g) ⟨(u, v), h⟩ else 0) =
      (∑ v ∈ biNeighborFinset G u, outVector G α g v) -
        ∑ v ∈ biNeighborFinset G u,
          if h : G.toSimpleGraphInclusive.Adj v u then g ⟨(v, u), h⟩ else 0 := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  have hbi : BiAdj G u v := mem_biNeighborFinset.mp hv
  have hadj : G.toSimpleGraphInclusive.Adj u v := hbi.toSimpleGraphInclusive_adj hG
  have hadj' : G.toSimpleGraphInclusive.Adj v u := hadj.symm
  have hw : dartWeight G α (⟨(u, v), hadj⟩ : G.toSimpleGraphInclusive.Dart).symm = 1 :=
    dartWeight_of_biAdj α (e := (⟨(u, v), hadj⟩ : G.toSimpleGraphInclusive.Dart).symm) hbi.symm
  simp only [hadj, hadj', ↓reduceDIte, complexNonBacktrackingMatrix_mulVec_apply, hw, one_mul]
  rfl

/-- Strict out-neighborhood weighted sum of `complexNonBacktrackingMatrix G α *ᵥ g` from `u`. -/
theorem mul_sum_strictOutNeighborFinset_complexNonBacktrackingMatrix_mulVec
    (G : Digraph V) [DecidableRel G.toSimpleGraphInclusive.Adj]
    [Fintype G.toSimpleGraphInclusive.Dart] {α : ℂ} (hα : ‖α‖ = 1)
    (g : G.toSimpleGraphInclusive.Dart → ℂ) (u : V) :
    α * (∑ v ∈ strictOutNeighborFinset G u,
        if h : G.toSimpleGraphInclusive.Adj u v then
          (complexNonBacktrackingMatrix G α *ᵥ g) ⟨(u, v), h⟩ else 0) =
      α * (∑ v ∈ strictOutNeighborFinset G u, outVector G α g v) -
        ∑ v ∈ strictOutNeighborFinset G u,
          if h : G.toSimpleGraphInclusive.Adj v u then g ⟨(v, u), h⟩ else 0 := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  have hout : StrictOutAdj G u v := mem_strictOutNeighborFinset.mp hv
  have hadj : G.toSimpleGraphInclusive.Adj u v := hout.toSimpleGraphInclusive_adj
  have hadj' : G.toSimpleGraphInclusive.Adj v u := hadj.symm
  let e : G.toSimpleGraphInclusive.Dart := ⟨(u, v), hadj⟩
  have hwe : dartWeight G α e = α := dartWeight_of_strictOutAdj α (e := e) hout
  have hmul : α * dartWeight G α e.symm = 1 :=
    (congrArg (· * dartWeight G α e.symm) hwe).symm.trans (dartWeight_mul_symm G hα e)
  simp only [hadj, hadj', ↓reduceDIte, complexNonBacktrackingMatrix_mulVec_apply]
  change α * (outVector G α g v - dartWeight G α e.symm * g e.symm) =
    α * outVector G α g v - g e.symm
  linear_combination -g e.symm * hmul

/-- Strict in-neighborhood weighted sum of `complexNonBacktrackingMatrix G α *ᵥ g` from `u`. -/
theorem star_mul_sum_strictInNeighborFinset_complexNonBacktrackingMatrix_mulVec
    (G : Digraph V) [DecidableRel G.toSimpleGraphInclusive.Adj]
    [Fintype G.toSimpleGraphInclusive.Dart] {α : ℂ} (hα : ‖α‖ = 1)
    (g : G.toSimpleGraphInclusive.Dart → ℂ) (u : V) :
    star α * (∑ v ∈ strictInNeighborFinset G u,
        if h : G.toSimpleGraphInclusive.Adj u v then
          (complexNonBacktrackingMatrix G α *ᵥ g) ⟨(u, v), h⟩ else 0) =
      star α * (∑ v ∈ strictInNeighborFinset G u, outVector G α g v) -
        ∑ v ∈ strictInNeighborFinset G u,
          if h : G.toSimpleGraphInclusive.Adj v u then g ⟨(v, u), h⟩ else 0 := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  have hin : StrictInAdj G u v := mem_strictInNeighborFinset.mp hv
  have hadj : G.toSimpleGraphInclusive.Adj u v := hin.toSimpleGraphInclusive_adj
  have hadj' : G.toSimpleGraphInclusive.Adj v u := hadj.symm
  let e : G.toSimpleGraphInclusive.Dart := ⟨(u, v), hadj⟩
  have hwe : dartWeight G α e = star α := dartWeight_of_strictInAdj α (e := e) hin
  have hmul : star α * dartWeight G α e.symm = 1 :=
    (congrArg (· * dartWeight G α e.symm) hwe).symm.trans (dartWeight_mul_symm G hα e)
  simp only [hadj, hadj', ↓reduceDIte, complexNonBacktrackingMatrix_mulVec_apply]
  change star α * (outVector G α g v - dartWeight G α e.symm * g e.symm) =
    star α * outVector G α g v - g e.symm
  linear_combination -g e.symm * hmul

private lemma hermitianAdjMatrix_mulVec_apply (G : Digraph V) (α : ℂ) (x : V → ℂ) (u : V) :
    (hermitianAdjMatrix G α *ᵥ x) u =
      (∑ v ∈ biNeighborFinset G u, x v) +
        α * (∑ v ∈ strictOutNeighborFinset G u, x v) +
        star α * (∑ v ∈ strictInNeighborFinset G u, x v) := by
  classical
  have hsub : (∑ v : V, hermitianAdjMatrix G α u v * x v) =
      ∑ v ∈ mixedNeighborFinset G u, hermitianAdjMatrix G α u v * x v := by
    refine (Finset.sum_subset (subset_univ _) fun v _ hv ↦ ?_).symm
    rw [mem_mixedNeighborFinset] at hv
    have huv : ¬ G.Adj u v := fun h ↦
      by_cases (fun h' : G.Adj v u ↦ hv (.inl (biAdj_iff.mpr ⟨h, h'⟩)))
        (fun h' ↦ hv (.inr (.inr (strictOutAdj_iff.mpr ⟨h, h'⟩))))
    have hvu : ¬ G.Adj v u := fun h ↦
      by_cases (fun h' : G.Adj u v ↦ hv (.inl (biAdj_iff.mpr ⟨h', h⟩)))
        (fun h' ↦ hv (.inr (.inl (strictInAdj_iff.mpr ⟨h, h'⟩))))
    rw [hermitianAdjMatrix_apply_of_not_adj α huv hvu, zero_mul]
  have hdisj := Finset.disjoint_union_left.mpr
    ⟨disjoint_biNeighborFinset_strictOutNeighborFinset G u,
      disjoint_strictInNeighborFinset_strictOutNeighborFinset G u⟩
  rw [Matrix.mulVec, dotProduct, hsub, mixedNeighborFinset_def, Finset.sum_union hdisj,
    Finset.sum_union (disjoint_biNeighborFinset_strictInNeighborFinset G u)]
  have hbi : (∑ v ∈ biNeighborFinset G u, hermitianAdjMatrix G α u v * x v) =
      ∑ v ∈ biNeighborFinset G u, x v :=
    Finset.sum_congr rfl fun v hv ↦ by
      rw [hermitianAdjMatrix_apply_of_biAdj α (mem_biNeighborFinset.mp hv), one_mul]
  have hin : (∑ v ∈ strictInNeighborFinset G u, hermitianAdjMatrix G α u v * x v) =
      star α * ∑ v ∈ strictInNeighborFinset G u, x v := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [hermitianAdjMatrix_apply_of_strictInAdj α (mem_strictInNeighborFinset.mp hv)]
  have hout : (∑ v ∈ strictOutNeighborFinset G u, hermitianAdjMatrix G α u v * x v) =
      α * ∑ v ∈ strictOutNeighborFinset G u, x v := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [hermitianAdjMatrix_apply_of_strictOutAdj α (mem_strictOutNeighborFinset.mp hv)]
  rw [hbi, hin, hout]; ring

/-- Out-vector identity `(B_α g)_α^{\mathrm{out}} = A_α g_α^{\mathrm{out}} - g_α^{\mathrm{in}}`
on loopless digraphs when `‖α‖ = 1`. -/
theorem outVector_complexNonBacktrackingMatrix_mulVec (G : Digraph V)
    [Fintype G.toSimpleGraphInclusive.Dart] (hG : G.IsLoopless) {α : ℂ} (hα : ‖α‖ = 1)
    (g : G.toSimpleGraphInclusive.Dart → ℂ) :
    outVector G α (complexNonBacktrackingMatrix G α *ᵥ g) =
      hermitianAdjMatrix G α *ᵥ outVector G α g - inVector G g := by
  classical
  ext u
  rw [Pi.sub_apply, outVector_def,
    sum_biNeighborFinset_complexNonBacktrackingMatrix_mulVec G hG α g u,
    mul_sum_strictOutNeighborFinset_complexNonBacktrackingMatrix_mulVec G hα g u,
    star_mul_sum_strictInNeighborFinset_complexNonBacktrackingMatrix_mulVec G hα g u,
    hermitianAdjMatrix_mulVec_apply, inVector_def]
  have hdisj := Finset.disjoint_union_left.mpr
    ⟨disjoint_biNeighborFinset_strictOutNeighborFinset G u,
      disjoint_strictInNeighborFinset_strictOutNeighborFinset G u⟩
  rw [mixedNeighborFinset_def, Finset.sum_union hdisj,
    Finset.sum_union (disjoint_biNeighborFinset_strictInNeighborFinset G u)]
  ring

/-- Bidirectional incoming-neighborhood sum of `complexNonBacktrackingMatrix G α *ᵥ g` into `v`. -/
theorem sum_biNeighborFinset_in_complexNonBacktrackingMatrix_mulVec
    (G : Digraph V) [DecidableRel G.toSimpleGraphInclusive.Adj]
    [Fintype G.toSimpleGraphInclusive.Dart] (hG : G.IsLoopless) (α : ℂ)
    (g : G.toSimpleGraphInclusive.Dart → ℂ) (v : V) :
    (∑ u ∈ biNeighborFinset G v,
        if h : G.toSimpleGraphInclusive.Adj u v then
          (complexNonBacktrackingMatrix G α *ᵥ g) ⟨(u, v), h⟩ else 0) =
      (∑ _u ∈ biNeighborFinset G v, outVector G α g v) -
        ∑ u ∈ biNeighborFinset G v,
          if h : G.toSimpleGraphInclusive.Adj v u then g ⟨(v, u), h⟩ else 0 := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hbi : BiAdj G v u := mem_biNeighborFinset.mp hu
  have hadj' : G.toSimpleGraphInclusive.Adj v u := hbi.toSimpleGraphInclusive_adj hG
  have hadj : G.toSimpleGraphInclusive.Adj u v := hadj'.symm
  have hw : dartWeight G α (⟨(u, v), hadj⟩ : G.toSimpleGraphInclusive.Dart).symm = 1 :=
    dartWeight_of_biAdj α (e := (⟨(u, v), hadj⟩ : G.toSimpleGraphInclusive.Dart).symm) hbi
  simp only [hadj, hadj', ↓reduceDIte, complexNonBacktrackingMatrix_mulVec_apply, hw, one_mul]
  rfl

/-- Strict in-neighborhood (`v ←_G u`) sum of `complexNonBacktrackingMatrix G α *ᵥ g` into `v`. -/
theorem sum_strictInNeighborFinset_in_complexNonBacktrackingMatrix_mulVec
    (G : Digraph V) [DecidableRel G.toSimpleGraphInclusive.Adj]
    [Fintype G.toSimpleGraphInclusive.Dart] (α : ℂ)
    (g : G.toSimpleGraphInclusive.Dart → ℂ) (v : V) :
    (∑ u ∈ strictInNeighborFinset G v,
        if h : G.toSimpleGraphInclusive.Adj u v then
          (complexNonBacktrackingMatrix G α *ᵥ g) ⟨(u, v), h⟩ else 0) =
      (∑ _u ∈ strictInNeighborFinset G v, outVector G α g v) -
        star α * ∑ u ∈ strictInNeighborFinset G v,
          if h : G.toSimpleGraphInclusive.Adj v u then g ⟨(v, u), h⟩ else 0 := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hin : StrictInAdj G v u := mem_strictInNeighborFinset.mp hu
  have hadj' : G.toSimpleGraphInclusive.Adj v u := hin.toSimpleGraphInclusive_adj
  have hadj : G.toSimpleGraphInclusive.Adj u v := hadj'.symm
  have hw : dartWeight G α (⟨(u, v), hadj⟩ : G.toSimpleGraphInclusive.Dart).symm = star α :=
    dartWeight_of_strictInAdj α (e := (⟨(u, v), hadj⟩ : G.toSimpleGraphInclusive.Dart).symm) hin
  simp only [hadj, hadj', ↓reduceDIte, complexNonBacktrackingMatrix_mulVec_apply, hw]
  rfl

/-- Strict out-neighborhood (`v →_G u`) sum of `complexNonBacktrackingMatrix G α *ᵥ g` into `v`. -/
theorem sum_strictOutNeighborFinset_in_complexNonBacktrackingMatrix_mulVec
    (G : Digraph V) [DecidableRel G.toSimpleGraphInclusive.Adj]
    [Fintype G.toSimpleGraphInclusive.Dart] (α : ℂ)
    (g : G.toSimpleGraphInclusive.Dart → ℂ) (v : V) :
    (∑ u ∈ strictOutNeighborFinset G v,
        if h : G.toSimpleGraphInclusive.Adj u v then
          (complexNonBacktrackingMatrix G α *ᵥ g) ⟨(u, v), h⟩ else 0) =
      (∑ _u ∈ strictOutNeighborFinset G v, outVector G α g v) -
        α * ∑ u ∈ strictOutNeighborFinset G v,
          if h : G.toSimpleGraphInclusive.Adj v u then g ⟨(v, u), h⟩ else 0 := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hout : StrictOutAdj G v u := mem_strictOutNeighborFinset.mp hu
  have hadj' : G.toSimpleGraphInclusive.Adj v u := hout.toSimpleGraphInclusive_adj
  have hadj : G.toSimpleGraphInclusive.Adj u v := hadj'.symm
  have hw : dartWeight G α (⟨(u, v), hadj⟩ : G.toSimpleGraphInclusive.Dart).symm = α :=
    dartWeight_of_strictOutAdj α (e := (⟨(u, v), hadj⟩ : G.toSimpleGraphInclusive.Dart).symm) hout
  simp only [hadj, hadj', ↓reduceDIte, complexNonBacktrackingMatrix_mulVec_apply, hw]
  rfl

/-- In-vector identity `(B_α g)_α^{\mathrm{in}} = (D - I) g_α^{\mathrm{out}}` on loopless digraphs
for every complex parameter `α : ℂ`. -/
theorem inVector_complexNonBacktrackingMatrix_mulVec (G : Digraph V) [DecidableEq V]
    [Fintype G.toSimpleGraphInclusive.Dart] (hG : G.IsLoopless) (α : ℂ)
    (g : G.toSimpleGraphInclusive.Dart → ℂ) :
    inVector G (complexNonBacktrackingMatrix G α *ᵥ g) =
      (mixedDegreeMatrix G ℂ - 1) *ᵥ outVector G α g := by
  classical
  ext v
  have hdisj := Finset.disjoint_union_left.mpr
    ⟨disjoint_biNeighborFinset_strictOutNeighborFinset G v,
      disjoint_strictInNeighborFinset_strictOutNeighborFinset G v⟩
  rw [inVector_def, mixedNeighborFinset_def, Finset.sum_union hdisj,
    Finset.sum_union (disjoint_biNeighborFinset_strictInNeighborFinset G v),
    sum_biNeighborFinset_in_complexNonBacktrackingMatrix_mulVec G hG α g v,
    sum_strictInNeighborFinset_in_complexNonBacktrackingMatrix_mulVec G α g v,
    sum_strictOutNeighborFinset_in_complexNonBacktrackingMatrix_mulVec G α g v]
  have hdeg : (∑ _u ∈ biNeighborFinset G v, outVector G α g v) +
      (∑ _u ∈ strictInNeighborFinset G v, outVector G α g v) +
      (∑ _u ∈ strictOutNeighborFinset G v, outVector G α g v) =
      (mixedDegree G v : ℂ) * outVector G α g v := by
    rw [← Finset.sum_union (disjoint_biNeighborFinset_strictInNeighborFinset G v),
      ← Finset.sum_union hdisj, ← mixedNeighborFinset_def, Finset.sum_const, ← mixedDegree_def,
      nsmul_eq_mul]
  have hmat : ((mixedDegreeMatrix G ℂ - 1) *ᵥ outVector G α g) v =
      ((mixedDegree G v : ℂ) - 1) * outVector G α g v := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, mixedDegreeMatrix_def,
      Matrix.mulVec_diagonal]
    ring
  rw [hmat]
  linear_combination hdeg + outVector_def G α g v

/-- Edge-to-vertex block operator identity transforming `complexNonBacktrackingMatrix G α *ᵥ g`
into `inOutBlockMatrix G α *ᵥ inOutVector G α g` on loopless digraphs when `‖α‖ = 1`. -/
theorem inOutVector_complexNonBacktrackingMatrix_mulVec (G : Digraph V) [DecidableEq V]
    [Fintype G.toSimpleGraphInclusive.Dart] (hG : G.IsLoopless) {α : ℂ} (hα : ‖α‖ = 1)
    (g : G.toSimpleGraphInclusive.Dart → ℂ) :
    inOutVector G α (complexNonBacktrackingMatrix G α *ᵥ g) =
      inOutBlockMatrix G α *ᵥ inOutVector G α g := by
  simp only [inOutVector_def]
  rw [inOutBlockMatrix_mulVec_elim,
    outVector_complexNonBacktrackingMatrix_mulVec G hG hα g,
    inVector_complexNonBacktrackingMatrix_mulVec G hG α g]

end OperatorIdentity

/-! ### 3. Eigenpair Predicate, Linear Consequence, $K_4$ Disproof, and Sharp Repairs -/

section EigenpairsAndRepairs

/-- Matrix eigenpair predicate `v ≠ 0 ∧ M *ᵥ v = μ • v` over `ℂ`. -/
def IsMatrixEigenpair {I : Type*} [Fintype I] (M : Matrix I I ℂ) (μ : ℂ) (v : I → ℂ) : Prop :=
  v ≠ 0 ∧ M *ᵥ v = μ • v

lemma isMatrixEigenpair_def {I : Type*} [Fintype I] (M : Matrix I I ℂ) (μ : ℂ) (v : I → ℂ) :
    IsMatrixEigenpair M μ v = (v ≠ 0 ∧ M *ᵥ v = μ • v) := by rfl

@[grind =] theorem isMatrixEigenpair_iff {I : Type*} [Fintype I] {M : Matrix I I ℂ} {μ : ℂ}
    {v : I → ℂ} : IsMatrixEigenpair M μ v ↔ v ≠ 0 ∧ M *ᵥ v = μ • v := by rfl

/-- Equivalence between `IsMatrixEigenpair M μ v` and
`Module.End.HasEigenvector (Matrix.toLin' M) μ v`. -/
theorem isMatrixEigenpair_iff_hasEigenvector_toLin' {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℂ) (μ : ℂ) (v : I → ℂ) :
    IsMatrixEigenpair M μ v ↔ Module.End.HasEigenvector (Matrix.toLin' M) μ v := by
  rw [isMatrixEigenpair_iff, Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff,
    Matrix.toLin'_apply, and_comm]

/-- Existence of a matrix eigenpair for `(M, μ)` is equivalent to `(M - μ • 1).det = 0`. -/
theorem exists_isMatrixEigenpair_iff_det_sub_smul_eq_zero {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℂ) (μ : ℂ) :
    (∃ v : I → ℂ, IsMatrixEigenpair M μ v) ↔ (M - μ • 1).det = 0 := by
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero]

/-- Existence of a matrix eigenpair for `(M, μ)` is equivalent to `M.charpoly.IsRoot μ`. -/
theorem exists_isMatrixEigenpair_iff_isRoot_charpoly {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℂ) (μ : ℂ) :
    (∃ v : I → ℂ, IsMatrixEigenpair M μ v) ↔ M.charpoly.IsRoot μ := by
  simp_rw [isMatrixEigenpair_iff_hasEigenvector_toLin']
  rw [← Matrix.charpoly_toLin' M, ← Module.End.hasEigenvalue_iff_isRoot_charpoly]
  exact ⟨fun ⟨v, hv⟩ ↦ Module.End.hasEigenvalue_of_hasEigenvector hv,
    fun h ↦ h.exists_hasEigenvector⟩

/-- Unconditional homogeneous linear consequence: any `B_α`-eigenvector equation `B_α *ᵥ u = μ • u`
pushes forward to `inOutBlockMatrix G α *ᵥ inOutVector G α u = μ • inOutVector G α u`. -/
theorem inOutBlockMatrix_mulVec_inOutVector_of_mulVec_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) [Fintype G.toSimpleGraphInclusive.Dart] (hG : G.IsLoopless) {α : ℂ}
    (hα : ‖α‖ = 1) {μ : ℂ} {u : G.toSimpleGraphInclusive.Dart → ℂ}
    (hu : complexNonBacktrackingMatrix G α *ᵥ u = μ • u) :
    inOutBlockMatrix G α *ᵥ inOutVector G α u = μ • inOutVector G α u := by
  rw [← inOutVector_complexNonBacktrackingMatrix_mulVec G hG hα u, hu, inOutVector_smul]

/-- Bidirectional complete digraph on `Fin 4` ($n = 4$ vertices, $m = 6$ unoriented edges, $12$
darts), serving as the concrete intended-domain counterexample carrier. -/
def k4Digraph : Digraph (Fin 4) := (⊤ : SimpleGraph (Fin 4)).toDigraph

lemma k4Digraph_def : k4Digraph = (⊤ : SimpleGraph (Fin 4)).toDigraph := by rfl

@[simp] theorem k4Digraph_adj (x y : Fin 4) : k4Digraph.Adj x y ↔ x ≠ y := by
  simp [k4Digraph_def]

/-- Scoped computable decidability of adjacency on `k4Digraph`. -/
scoped instance instDecidableRelK4DigraphAdj : DecidableRel k4Digraph.Adj :=
  fun u v ↦ decidable_of_iff (u ≠ v) (k4Digraph_adj u v).symm

/-- `k4Digraph` is loopless. -/
theorem isLoopless_k4Digraph : k4Digraph.IsLoopless :=
  (⊤ : SimpleGraph (Fin 4)).isLoopless_toDigraph

@[simp] theorem toSimpleGraphInclusive_k4Digraph :
    k4Digraph.toSimpleGraphInclusive = (⊤ : SimpleGraph (Fin 4)) :=
  (⊤ : SimpleGraph (Fin 4)).toSimpleGraphInclusive_toDigraph

/-- `k4Digraph` has $m = 6$ underlying unoriented edges. -/
theorem edgeSet_ncard_k4Digraph : k4Digraph.toSimpleGraphInclusive.edgeSet.ncard = 6 := by
  rw [toSimpleGraphInclusive_k4Digraph, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  decide

/-- `k4Digraph` has $2m = 12$ oriented darts. -/
theorem card_dart_k4Digraph : Fintype.card k4Digraph.toSimpleGraphInclusive.Dart = 12 := by
  have h := natCard_dart_eq_two_mul_ncard_edgeSet k4Digraph.toSimpleGraphInclusive
  rw [Nat.card_eq_fintype_card, edgeSet_ncard_k4Digraph] at h
  exact h

private def k4EdgeVal (x y : Fin 4) : ℂ :=
  if (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨ (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2) then 1
  else if (x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 0) ∨ (x = 1 ∧ y = 3) ∨ (x = 3 ∧ y = 1) then -1
  else 0

private lemma k4EdgeVal_symm (x y : Fin 4) : k4EdgeVal y x = k4EdgeVal x y := by
  fin_cases x <;> fin_cases y <;> simp [k4EdgeVal]

private lemma sum_k4EdgeVal_eq_zero (x : Fin 4) : (∑ y : Fin 4, k4EdgeVal x y) = 0 := by
  fin_cases x <;> simp [Fin.sum_univ_four, k4EdgeVal]

/-- Explicit nonzero dart vector on `k4Digraph` assigning `+1` on `{01, 23}`, `-1` on `{02, 13}`,
and `0` on `{03, 12}`. -/
def k4CounterexampleVec (e : k4Digraph.toSimpleGraphInclusive.Dart) : ℂ :=
  k4EdgeVal e.fst e.snd

lemma k4CounterexampleVec_def (e : k4Digraph.toSimpleGraphInclusive.Dart) :
    k4CounterexampleVec e =
      if (e.fst = 0 ∧ e.snd = 1) ∨ (e.fst = 1 ∧ e.snd = 0) ∨
          (e.fst = 2 ∧ e.snd = 3) ∨ (e.fst = 3 ∧ e.snd = 2) then 1
      else if (e.fst = 0 ∧ e.snd = 2) ∨ (e.fst = 2 ∧ e.snd = 0) ∨
          (e.fst = 1 ∧ e.snd = 3) ∨ (e.fst = 3 ∧ e.snd = 1) then -1
      else 0 := by rfl

private lemma k4CounterexampleVec_eq_k4EdgeVal (e : k4Digraph.toSimpleGraphInclusive.Dart) :
    k4CounterexampleVec e = k4EdgeVal e.fst e.snd := by rfl

@[simp] theorem k4CounterexampleVec_symm (e : k4Digraph.toSimpleGraphInclusive.Dart) :
    k4CounterexampleVec e.symm = k4CounterexampleVec e :=
  k4EdgeVal_symm e.fst e.snd

/-- `k4CounterexampleVec` is nonzero. -/
theorem k4CounterexampleVec_ne_zero : k4CounterexampleVec ≠ 0 := by
  intro h
  have hadj : k4Digraph.toSimpleGraphInclusive.Adj 0 1 := by simp
  have h01 := congrFun h ⟨(0, 1), hadj⟩
  simp [k4CounterexampleVec_def] at h01

private lemma biAdj_k4Digraph_dart (e : k4Digraph.toSimpleGraphInclusive.Dart) :
    BiAdj k4Digraph e.fst e.snd := by
  have hne : e.fst ≠ e.snd := e.adj.ne
  exact biAdj_iff.mpr ⟨by simp [hne], by simp [hne.symm]⟩

/-- Both `outVector` and `inVector` vanish on `k4CounterexampleVec` for every `α : ℂ`. -/
theorem outVector_k4CounterexampleVec_eq_zero (α : ℂ) :
    outVector k4Digraph α k4CounterexampleVec = 0 := by
  classical
  ext x
  rw [Pi.zero_apply, outVector_eq_sum_darts]
  have hrew : (∑ e ∈ univ.filter (fun e : k4Digraph.toSimpleGraphInclusive.Dart ↦ e.fst = x),
      dartWeight k4Digraph α e * k4CounterexampleVec e) =
      ∑ y ∈ univ.filter (fun y : Fin 4 ↦ x ≠ y), k4EdgeVal x y := by
    refine Finset.sum_bij (fun e _ ↦ e.snd)
      (fun e he ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2 ▸ e.adj.ne⟩)
      (fun e₁ he₁ e₂ he₂ hsnd ↦ by
        rw [SimpleGraph.Dart.ext_iff, Prod.ext_iff]
        exact ⟨((mem_filter.mp he₁).2).trans ((mem_filter.mp he₂).2).symm, hsnd⟩)
      (fun y hy ↦ ⟨⟨(x, y), by simp [(mem_filter.mp hy).2]⟩, by simp, rfl⟩)
      (fun e he ↦ ?_)
    rw [dartWeight_of_biAdj α (biAdj_k4Digraph_dart e), one_mul,
      k4CounterexampleVec_eq_k4EdgeVal, (mem_filter.mp he).2]
  rw [hrew]
  have hall : (∑ y ∈ univ.filter (fun y : Fin 4 ↦ x ≠ y), k4EdgeVal x y) =
      ∑ y : Fin 4, k4EdgeVal x y :=
    Finset.sum_subset (subset_univ _) fun y _ hy ↦ by
      rw [show y = x by simpa [eq_comm] using hy]; fin_cases x <;> simp [k4EdgeVal]
  rw [hall, sum_k4EdgeVal_eq_zero]

/-- `inVector` vanishes on `k4CounterexampleVec`. -/
theorem inVector_k4CounterexampleVec_eq_zero :
    inVector k4Digraph k4CounterexampleVec = 0 := by
  classical
  ext y
  rw [Pi.zero_apply, inVector_eq_sum_darts]
  have hrew : (∑ e ∈ univ.filter (fun e : k4Digraph.toSimpleGraphInclusive.Dart ↦ e.snd = y),
      k4CounterexampleVec e) =
      ∑ x ∈ univ.filter (fun x : Fin 4 ↦ x ≠ y), k4EdgeVal x y := by
    refine Finset.sum_bij (fun e _ ↦ e.fst)
      (fun e he ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2 ▸ e.adj.ne⟩)
      (fun e₁ he₁ e₂ he₂ hfst ↦ by
        rw [SimpleGraph.Dart.ext_iff, Prod.ext_iff]
        exact ⟨hfst, ((mem_filter.mp he₁).2).trans ((mem_filter.mp he₂).2).symm⟩)
      (fun x hx ↦ ⟨⟨(x, y), by simp [(mem_filter.mp hx).2]⟩, by simp, rfl⟩)
      (fun e he ↦ by rw [k4CounterexampleVec_eq_k4EdgeVal, (mem_filter.mp he).2])
  rw [hrew]
  have hall : (∑ x ∈ univ.filter (fun x : Fin 4 ↦ x ≠ y), k4EdgeVal x y) =
      ∑ x : Fin 4, k4EdgeVal y x := by
    rw [Finset.sum_subset (subset_univ _) fun x _ hx ↦ by
      rw [show x = y by simpa using hx]; fin_cases y <;> simp [k4EdgeVal]]
    exact Finset.sum_congr rfl fun x _ ↦ k4EdgeVal_symm y x
  rw [hall, sum_k4EdgeVal_eq_zero]

/-- The stacked vertex vector `inOutVector k4Digraph α k4CounterexampleVec` vanishes for every
`α : ℂ`. -/
@[simp] theorem inOutVector_k4CounterexampleVec_eq_zero (α : ℂ) :
    inOutVector k4Digraph α k4CounterexampleVec = 0 :=
  (inOutVector_eq_zero_iff k4Digraph α k4CounterexampleVec).mpr
    ⟨outVector_k4CounterexampleVec_eq_zero α, inVector_k4CounterexampleVec_eq_zero⟩

/-- `(-1, k4CounterexampleVec)` is a genuine eigenpair of `complexNonBacktrackingMatrix k4Digraph α`
for every `α : ℂ` (in particular at `α = Complex.I`). -/
theorem isMatrixEigenpair_k4CounterexampleVec (α : ℂ) :
    IsMatrixEigenpair (complexNonBacktrackingMatrix k4Digraph α) (-1) k4CounterexampleVec := by
  refine ⟨k4CounterexampleVec_ne_zero, ?_⟩
  ext e
  rw [complexNonBacktrackingMatrix_mulVec_apply, outVector_k4CounterexampleVec_eq_zero,
    Pi.zero_apply, dartWeight_of_biAdj α (biAdj_k4Digraph_dart e.symm), one_mul,
    k4CounterexampleVec_symm, Pi.smul_apply, smul_eq_mul]
  ring

/-- `(-1, inOutVector k4Digraph Complex.I k4CounterexampleVec)` is NOT an eigenpair of
`inOutBlockMatrix k4Digraph Complex.I`. -/
theorem not_isMatrixEigenpair_inOutVector_k4Counterexample :
    ¬ IsMatrixEigenpair (inOutBlockMatrix k4Digraph Complex.I) (-1)
      (inOutVector k4Digraph Complex.I k4CounterexampleVec) := by
  rw [isMatrixEigenpair_iff, inOutVector_k4CounterexampleVec_eq_zero]
  exact fun ⟨hne, _⟩ ↦ hne rfl

/-- Exact determinant `(inOutBlockMatrix k4Digraph α - (-1 : ℂ) • 1).det = 48` for every `α : ℂ`
(in particular at `α = Complex.I`). -/
theorem det_inOutBlockMatrix_k4Digraph_sub_neg_one (α : ℂ) :
    (inOutBlockMatrix k4Digraph α - (-1 : ℂ) • 1).det = 48 := by
  have hblock : inOutBlockMatrix k4Digraph α - (-1 : ℂ) • (1 : Matrix (Fin 4 ⊕ Fin 4) _ ℂ) =
      Matrix.fromBlocks (hermitianAdjMatrix k4Digraph α + 1) (-1)
        (mixedDegreeMatrix k4Digraph ℂ - 1) 1 := by
    rw [neg_one_smul, sub_neg_eq_add, inOutBlockMatrix_def, ← Matrix.fromBlocks_one,
      Matrix.fromBlocks_add]; simp
  rw [hblock, Matrix.det_fromBlocks_one₂₂]
  have hschur : (hermitianAdjMatrix k4Digraph α + 1) - (-1) * (mixedDegreeMatrix k4Digraph ℂ - 1) =
      Matrix.of (fun i j : Fin 4 ↦ if i = j then (3 : ℂ) else 1) := by
    ext i j
    simp only [neg_mul, one_mul, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
      Matrix.one_apply, Matrix.of_apply, mixedDegreeMatrix_apply]
    by_cases hij : i = j
    · subst hij
      have hna : ¬ k4Digraph.Adj i i := isLoopless_k4Digraph i
      have hdeg : mixedDegree k4Digraph i = 3 := by
        have heq : mixedNeighborFinset k4Digraph i = univ.filter (· ≠ i) := by
          ext j; simp [mem_mixedNeighborFinset, biAdj_iff, strictInAdj_iff, strictOutAdj_iff,
            ne_comm]
        rw [mixedDegree_def, heq]; fin_cases i <;> decide
      rw [hermitianAdjMatrix_apply_of_not_adj α hna hna, hdeg]; simp
    · have hbi : BiAdj k4Digraph i j :=
        biAdj_iff.mpr ⟨(k4Digraph_adj i j).mpr hij, (k4Digraph_adj j i).mpr (Ne.symm hij)⟩
      rw [hermitianAdjMatrix_apply_of_biAdj α hbi]
      simp [hij]
  rw [hschur, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Fin.succAbove]
  norm_num

/-- Stronger spectral obstruction on `k4Digraph`: `-1` is not an eigenvalue of
`inOutBlockMatrix k4Digraph Complex.I` for ANY vector `w : Fin 4 ⊕ Fin 4 → ℂ`. -/
theorem not_exists_isMatrixEigenpair_inOutBlockMatrix_k4 :
    ¬ ∃ w : Fin 4 ⊕ Fin 4 → ℂ,
      IsMatrixEigenpair (inOutBlockMatrix k4Digraph Complex.I) (-1) w := by
  rw [exists_isMatrixEigenpair_iff_det_sub_smul_eq_zero,
    det_inOutBlockMatrix_k4Digraph_sub_neg_one]
  norm_num

/-- Refutation of the unqualified eigenpair pushforward claim across intended-domain loopless
digraphs with unit-modulus fourth-root-of-unity parameter `α`. -/
theorem not_forall_isMatrixEigenpair_inOutBlockMatrix :
    ¬ ∀ (G : Digraph (Fin 4)) [Fintype G.toSimpleGraphInclusive.Dart], G.IsLoopless →
      ∀ (α : ℂ), ‖α‖ = 1 → α ^ 4 = 1 →
      ∀ (μ : ℂ) (u : G.toSimpleGraphInclusive.Dart → ℂ),
        IsMatrixEigenpair (complexNonBacktrackingMatrix G α) μ u →
          IsMatrixEigenpair (inOutBlockMatrix G α) μ (inOutVector G α u) := by
  intro hall
  have hI4 : Complex.I ^ 4 = 1 := by norm_num [pow_succ, Complex.I_mul_I]
  exact not_isMatrixEigenpair_inOutVector_k4Counterexample
    (hall k4Digraph isLoopless_k4Digraph Complex.I Complex.norm_I hI4 (-1) k4CounterexampleVec
      (isMatrixEigenpair_k4CounterexampleVec Complex.I))

/-- Exact `iff` repair: for any eigenpair `(μ, u)` of `complexNonBacktrackingMatrix G α` on a
loopless digraph with `‖α‖ = 1`, `(μ, inOutVector G α u)` is an eigenpair of `inOutBlockMatrix G α`
if and only if `inOutVector G α u ≠ 0`. -/
theorem isMatrixEigenpair_inOutBlockMatrix_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) [Fintype G.toSimpleGraphInclusive.Dart] (hG : G.IsLoopless) {α : ℂ}
    (hα : ‖α‖ = 1) {μ : ℂ} {u : G.toSimpleGraphInclusive.Dart → ℂ}
    (hu : IsMatrixEigenpair (complexNonBacktrackingMatrix G α) μ u) :
    IsMatrixEigenpair (inOutBlockMatrix G α) μ (inOutVector G α u) ↔
      inOutVector G α u ≠ 0 :=
  ⟨fun h ↦ h.1, fun hne ↦ ⟨hne, inOutBlockMatrix_mulVec_inOutVector_of_mulVec_eq G hG hα hu.2⟩⟩

/-- Componentwise `iff` repair in terms of `outVector G α u ≠ 0 ∨ inVector G u ≠ 0`. -/
theorem isMatrixEigenpair_inOutBlockMatrix_iff_or {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) [Fintype G.toSimpleGraphInclusive.Dart] (hG : G.IsLoopless) {α : ℂ}
    (hα : ‖α‖ = 1) {μ : ℂ} {u : G.toSimpleGraphInclusive.Dart → ℂ}
    (hu : IsMatrixEigenpair (complexNonBacktrackingMatrix G α) μ u) :
    IsMatrixEigenpair (inOutBlockMatrix G α) μ (inOutVector G α u) ↔
      outVector G α u ≠ 0 ∨ inVector G u ≠ 0 := by
  rw [isMatrixEigenpair_inOutBlockMatrix_iff G hG hα hu, inOutVector_ne_zero_iff]

/-- Nonvanishing of `outVector G α u` for any eigenpair `(μ, u)` of
`complexNonBacktrackingMatrix G α` outside the trivial spectrum `μ ^ 2 = 1` when `‖α‖ = 1`. -/
theorem outVector_ne_zero_of_isMatrixEigenpair {V : Type*} [Fintype V] (G : Digraph V)
    [Fintype G.toSimpleGraphInclusive.Dart] {α : ℂ} (hα : ‖α‖ = 1) {μ : ℂ}
    {u : G.toSimpleGraphInclusive.Dart → ℂ}
    (hu : IsMatrixEigenpair (complexNonBacktrackingMatrix G α) μ u) (hμ : μ ^ 2 ≠ 1) :
    outVector G α u ≠ 0 := by
  intro hout
  have hrel : ∀ e : G.toSimpleGraphInclusive.Dart,
      μ * u e = -(dartWeight G α e.symm * u e.symm) := fun e ↦ by
    have he := congrFun hu.2 e
    rw [Pi.smul_apply, smul_eq_mul, complexNonBacktrackingMatrix_mulVec_apply, hout,
      Pi.zero_apply, zero_sub] at he
    exact he.symm
  have hu0 : u = 0 := by
    ext e
    have hsq : μ ^ 2 * u e = u e := by
      calc μ ^ 2 * u e
          = μ * (μ * u e) := by ring
        _ = μ * -(dartWeight G α e.symm * u e.symm) := by rw [hrel e]
        _ = -(dartWeight G α e.symm * (μ * u e.symm)) := by ring
        _ = -(dartWeight G α e.symm * -(dartWeight G α e * u e)) := by
            rw [hrel e.symm, SimpleGraph.Dart.symm_symm]
        _ = (dartWeight G α e * dartWeight G α e.symm) * u e := by ring
        _ = u e := by rw [dartWeight_mul_symm G hα e, one_mul]
    have hsub : (μ ^ 2 - 1) * u e = 0 := by linear_combination hsq
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hμ)
  exact hu.1 hu0

/-- Sufficient non-trivial-spectrum repair: when `hG : G.IsLoopless`, `‖α‖ = 1`, and `μ ^ 2 ≠ 1`,
every eigenpair `(μ, u)` of `complexNonBacktrackingMatrix G α` pushes forward unconditionally to an
eigenpair `(μ, inOutVector G α u)` of `inOutBlockMatrix G α`. -/
theorem isMatrixEigenpair_inOutBlockMatrix_of_sq_ne_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) [Fintype G.toSimpleGraphInclusive.Dart] (hG : G.IsLoopless) {α : ℂ}
    (hα : ‖α‖ = 1) {μ : ℂ} {u : G.toSimpleGraphInclusive.Dart → ℂ}
    (hu : IsMatrixEigenpair (complexNonBacktrackingMatrix G α) μ u) (hμ : μ ^ 2 ≠ 1) :
    IsMatrixEigenpair (inOutBlockMatrix G α) μ (inOutVector G α u) :=
  (isMatrixEigenpair_inOutBlockMatrix_iff_or G hG hα hu).mpr
    (.inl (outVector_ne_zero_of_isMatrixEigenpair G hα hu hμ))

/-- Equivalent `μ ≠ 1` and `μ ≠ -1` formulation of the non-trivial-spectrum eigenpair pushforward.
-/
theorem isMatrixEigenpair_inOutBlockMatrix_of_ne_one_of_ne_neg_one {V : Type*} [Fintype V]
    [DecidableEq V] (G : Digraph V) [Fintype G.toSimpleGraphInclusive.Dart] (hG : G.IsLoopless)
    {α : ℂ} (hα : ‖α‖ = 1) {μ : ℂ} {u : G.toSimpleGraphInclusive.Dart → ℂ}
    (hu : IsMatrixEigenpair (complexNonBacktrackingMatrix G α) μ u) (h1 : μ ≠ 1) (hm1 : μ ≠ -1) :
    IsMatrixEigenpair (inOutBlockMatrix G α) μ (inOutVector G α u) :=
  isMatrixEigenpair_inOutBlockMatrix_of_sq_ne_one G hG hα hu fun hsq ↦
    (sq_eq_one_iff.mp hsq).elim h1 hm1

/-- Non-vacuity witness for the repaired eigenpair pushforward: on `k4Digraph` at `α = Complex.I`
and `μ = 2` (`2 ^ 2 ≠ 1`), the constant dart vector `fun _ ↦ 1` gives an eigenpair of
`complexNonBacktrackingMatrix k4Digraph Complex.I` that pushes forward to an eigenpair of
`inOutBlockMatrix k4Digraph Complex.I`. -/
theorem isMatrixEigenpair_inOutBlockMatrix_nonvacuity :
    let u : k4Digraph.toSimpleGraphInclusive.Dart → ℂ := fun _ ↦ 1
    k4Digraph.IsLoopless ∧ ‖Complex.I‖ = 1 ∧ (2 : ℂ) ^ 2 ≠ 1 ∧
      IsMatrixEigenpair (complexNonBacktrackingMatrix k4Digraph Complex.I) 2 u ∧
      IsMatrixEigenpair (inOutBlockMatrix k4Digraph Complex.I) 2
        (inOutVector k4Digraph Complex.I u) := by
  classical
  dsimp only
  let u : k4Digraph.toSimpleGraphInclusive.Dart → ℂ := fun _ ↦ 1
  have hu_ne : u ≠ 0 := by
    intro h0
    have hadj : k4Digraph.toSimpleGraphInclusive.Adj 0 1 := by simp
    have h := congrFun h0 ⟨(0, 1), hadj⟩
    simp [u] at h
  have hu_eig : IsMatrixEigenpair (complexNonBacktrackingMatrix k4Digraph Complex.I) 2 u := by
    refine ⟨hu_ne, ?_⟩
    ext e
    rw [complexNonBacktrackingMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul,
      outVector_eq_sum_darts]
    have hsum : (∑ f ∈ univ.filter (fun f : k4Digraph.toSimpleGraphInclusive.Dart ↦
        f.fst = e.snd), dartWeight k4Digraph Complex.I f * u f) = 3 := by
      have hrew : (∑ f ∈ univ.filter (fun f : k4Digraph.toSimpleGraphInclusive.Dart ↦
          f.fst = e.snd), dartWeight k4Digraph Complex.I f * u f) =
          ∑ _y ∈ univ.filter (fun y : Fin 4 ↦ e.snd ≠ y), (1 : ℂ) := by
        refine Finset.sum_bij (fun f _ ↦ f.snd)
          (fun f hf ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hf).2 ▸ f.adj.ne⟩)
          (fun f₁ hf₁ f₂ hf₂ hsnd ↦ by
            rw [SimpleGraph.Dart.ext_iff, Prod.ext_iff]
            exact ⟨((mem_filter.mp hf₁).2).trans ((mem_filter.mp hf₂).2).symm, hsnd⟩)
          (fun y hy ↦ ⟨⟨(e.snd, y), by simp [(mem_filter.mp hy).2]⟩, by simp, rfl⟩)
          (fun f _ ↦ by
            rw [dartWeight_of_biAdj Complex.I (biAdj_k4Digraph_dart f), one_mul])
      rw [hrew, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard : #(univ.filter (fun y : Fin 4 ↦ e.snd ≠ y)) = 3 := by
        have hsub : univ.filter (fun y : Fin 4 ↦ e.snd ≠ y) = univ.erase e.snd := by
          ext y
          simp [ne_comm]
        rw [hsub, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
      exact_mod_cast hcard
    rw [hsum, dartWeight_of_biAdj Complex.I (biAdj_k4Digraph_dart e.symm), one_mul]
    simp [u]
    norm_num
  have hsq : (2 : ℂ) ^ 2 ≠ 1 := by norm_num
  exact ⟨isLoopless_k4Digraph, Complex.norm_I, hsq, hu_eig,
    isMatrixEigenpair_inOutBlockMatrix_of_sq_ne_one k4Digraph isLoopless_k4Digraph
      Complex.norm_I hu_eig hsq⟩

end EigenpairsAndRepairs

end Papers.arxiv_2507_12503
