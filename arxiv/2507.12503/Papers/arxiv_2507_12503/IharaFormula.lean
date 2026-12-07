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
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Complex Ihara Determinant Formula via Bass Incidence Block Matrices

Direct algebraic proof of the complex Ihara determinant formula (Corollary 2 of Sando–Hino),
$$\det(I - u B_\alpha) = (1 - u^2)^{m - n} \det(I - u A_\alpha + u^2 (D - I)),$$
under standard Lean axioms via vertex-dart incidence matrices $S_{\mathrm{in}}, S_{\mathrm{out},
\alpha}$ and the weighted dart-reversal involution $J_\alpha$.

## Main declarations

- **Incidence and dart-reversal matrices**: `inIncidenceMatrix`, `outIncidenceMatrix`,
  `weightedOutIncidenceMatrix`, `dartReversalMatrix`, `weightedDartReversalMatrix`.
- **Algebraic incidence identities**: `weightedDartReversalMatrix_sq`,
  `weightedOutIncidenceMatrix_mul_weightedDartReversalMatrix`,
  `weightedOutIncidenceMatrix_mul_inIncidenceMatrix_transpose`, `inIncidenceMatrix_mul_transpose`,
  `inIncidenceMatrix_transpose_mul_weightedOutIncidenceMatrix_sub`.
- **Orientation determinant for $J_\alpha$**: `det_one_sub_X_smul_weightedDartReversalMatrix`.
- **Ihara determinant formulas**: `ihara_polynomial_cleared`, `ihara_polynomial_of_card_le`,
  `ihara_ratFunc`, `ihara_eval_cleared`, `ihara_eval`, `ihara_eval_of_card_le`.

## Source correspondence

- Keishi Sando and Hideitsu Hino, *Complex non-backtracking matrix for directed graphs*,
  `arXiv:2507.12503v2`, `main.tex`
  (Section 3.1, lines 417–426, proved directly over
  $\mathbb{C}[X]$ and $\mathbb{C}(X)$ via Bass's block-matrix factorization).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_12503

open Finset Function
open scoped Matrix Polynomial

/-! ### 1. Incidence and Dart-Reversal Matrices over `ℂ` -/

section IncidenceMatrices
variable {V : Type*}

/-- Vertex-to-dart incoming incidence matrix `S_in` with `(S_in)_{v, e} = 1` if `e.snd = v` and
`0` otherwise. -/
noncomputable def inIncidenceMatrix (G : Digraph V) :
    Matrix V G.toSimpleGraphInclusive.Dart ℂ := by
  classical exact Matrix.of fun v e ↦ if e.snd = v then 1 else 0

/-- Definitional unfolding of `inIncidenceMatrix`. -/
lemma inIncidenceMatrix_def (G : Digraph V) [DecidableEq V] :
    inIncidenceMatrix G = Matrix.of fun v e ↦ if e.snd = v then 1 else 0 := by
  ext; classical simp [inIncidenceMatrix]

/-- Entry formula for `inIncidenceMatrix G`. -/
theorem inIncidenceMatrix_apply (G : Digraph V) [DecidableEq V] (v : V)
    (e : G.toSimpleGraphInclusive.Dart) :
    inIncidenceMatrix G v e = if e.snd = v then 1 else 0 := by
  rw [inIncidenceMatrix_def, Matrix.of_apply]

@[simp, grind =] theorem inIncidenceMatrix_apply_snd (G : Digraph V)
    (e : G.toSimpleGraphInclusive.Dart) : inIncidenceMatrix G e.snd e = 1 := by
  classical simp [inIncidenceMatrix]

/-- Vanishing of `inIncidenceMatrix G v e` when `e.snd ≠ v`. -/
theorem inIncidenceMatrix_apply_of_ne (G : Digraph V) {v : V}
    {e : G.toSimpleGraphInclusive.Dart} (h : e.snd ≠ v) : inIncidenceMatrix G v e = 0 := by
  classical simp [inIncidenceMatrix, h]

/-- Vertex-to-dart outgoing incidence matrix `S_out` with `(S_out)_{v, e} = 1` if `e.fst = v`
and `0` otherwise. -/
noncomputable def outIncidenceMatrix (G : Digraph V) :
    Matrix V G.toSimpleGraphInclusive.Dart ℂ := by
  classical exact Matrix.of fun v e ↦ if e.fst = v then 1 else 0

/-- Definitional unfolding of `outIncidenceMatrix`. -/
lemma outIncidenceMatrix_def (G : Digraph V) [DecidableEq V] :
    outIncidenceMatrix G = Matrix.of fun v e ↦ if e.fst = v then 1 else 0 := by
  ext; classical simp [outIncidenceMatrix]

/-- Entry formula for `outIncidenceMatrix G`. -/
theorem outIncidenceMatrix_apply (G : Digraph V) [DecidableEq V] (v : V)
    (e : G.toSimpleGraphInclusive.Dart) :
    outIncidenceMatrix G v e = if e.fst = v then 1 else 0 := by
  rw [outIncidenceMatrix_def, Matrix.of_apply]

@[simp, grind =] theorem outIncidenceMatrix_apply_fst (G : Digraph V)
    (e : G.toSimpleGraphInclusive.Dart) : outIncidenceMatrix G e.fst e = 1 := by
  classical simp [outIncidenceMatrix]

/-- Vanishing of `outIncidenceMatrix G v e` when `e.fst ≠ v`. -/
theorem outIncidenceMatrix_apply_of_ne (G : Digraph V) {v : V}
    {e : G.toSimpleGraphInclusive.Dart} (h : e.fst ≠ v) : outIncidenceMatrix G v e = 0 := by
  classical simp [outIncidenceMatrix, h]

/-- Weighted outgoing incidence matrix `S_out_α` with `(S_out_α)_{v, e} = dartWeight G α e`
when `e.fst = v` and `0` otherwise. -/
noncomputable def weightedOutIncidenceMatrix (G : Digraph V) (α : ℂ) :
    Matrix V G.toSimpleGraphInclusive.Dart ℂ := by
  classical exact Matrix.of fun v e ↦ if e.fst = v then dartWeight G α e else 0

/-- Definitional unfolding of `weightedOutIncidenceMatrix`. -/
lemma weightedOutIncidenceMatrix_def (G : Digraph V) [DecidableEq V] (α : ℂ) :
    weightedOutIncidenceMatrix G α =
      Matrix.of fun v e ↦ if e.fst = v then dartWeight G α e else 0 := by
  ext; classical simp [weightedOutIncidenceMatrix]

/-- Entry formula for `weightedOutIncidenceMatrix G α`. -/
theorem weightedOutIncidenceMatrix_apply (G : Digraph V) [DecidableEq V] (α : ℂ) (v : V)
    (e : G.toSimpleGraphInclusive.Dart) :
    weightedOutIncidenceMatrix G α v e = if e.fst = v then dartWeight G α e else 0 := by
  rw [weightedOutIncidenceMatrix_def, Matrix.of_apply]

@[simp, grind =] theorem weightedOutIncidenceMatrix_apply_fst (G : Digraph V) (α : ℂ)
    (e : G.toSimpleGraphInclusive.Dart) :
    weightedOutIncidenceMatrix G α e.fst e = dartWeight G α e := by
  classical simp [weightedOutIncidenceMatrix]

/-- Vanishing of `weightedOutIncidenceMatrix G α v e` when `e.fst ≠ v`. -/
theorem weightedOutIncidenceMatrix_apply_of_ne (G : Digraph V) (α : ℂ) {v : V}
    {e : G.toSimpleGraphInclusive.Dart} (h : e.fst ≠ v) :
    weightedOutIncidenceMatrix G α v e = 0 := by
  classical simp [weightedOutIncidenceMatrix, h]

/-- Factorization `S_out_α = S_out * Λ` as a matrix product. -/
theorem weightedOutIncidenceMatrix_eq_mul (G : Digraph V)
    [Fintype G.toSimpleGraphInclusive.Dart] (α : ℂ) :
    weightedOutIncidenceMatrix G α = outIncidenceMatrix G * dartWeightMatrix G α := by
  classical
  ext v e
  rw [weightedOutIncidenceMatrix_apply, Matrix.mul_apply,
    Finset.sum_eq_single e (fun d _ hd ↦ by simp [dartWeightMatrix_apply, hd])
      (fun he ↦ (he (mem_univ e)).elim),
    dartWeightMatrix_apply_self, outIncidenceMatrix_apply]
  split_ifs <;> simp

/-- Dart-reversal involution matrix `J` with `J_{e, f} = 1` if `f = e.symm` and `0` otherwise. -/
noncomputable def dartReversalMatrix (G : Digraph V) :
    Matrix G.toSimpleGraphInclusive.Dart G.toSimpleGraphInclusive.Dart ℂ := by
  classical exact Matrix.of fun e f ↦ if f = e.symm then 1 else 0

/-- Definitional unfolding of `dartReversalMatrix`. -/
lemma dartReversalMatrix_def (G : Digraph V) [DecidableEq V] :
    dartReversalMatrix G = Matrix.of fun e f ↦ if f = e.symm then 1 else 0 := by
  ext; classical simp [dartReversalMatrix]

/-- Entry formula for `dartReversalMatrix G`. -/
theorem dartReversalMatrix_apply (G : Digraph V) [DecidableEq V]
    (e f : G.toSimpleGraphInclusive.Dart) :
    dartReversalMatrix G e f = if f = e.symm then 1 else 0 := by
  rw [dartReversalMatrix_def, Matrix.of_apply]

@[simp, grind =] theorem dartReversalMatrix_apply_symm (G : Digraph V)
    (e : G.toSimpleGraphInclusive.Dart) : dartReversalMatrix G e e.symm = 1 := by
  classical simp [dartReversalMatrix]

/-- Vanishing of `dartReversalMatrix G e f` when `f ≠ e.symm`. -/
theorem dartReversalMatrix_apply_of_ne (G : Digraph V)
    {e f : G.toSimpleGraphInclusive.Dart} (h : f ≠ e.symm) : dartReversalMatrix G e f = 0 := by
  classical simp [dartReversalMatrix, h]

/-- Weighted dart-reversal matrix `J_α` with `(J_α)_{e, f} = dartWeight G α f` if `f = e.symm`
and `0` otherwise. -/
noncomputable def weightedDartReversalMatrix (G : Digraph V) (α : ℂ) :
    Matrix G.toSimpleGraphInclusive.Dart G.toSimpleGraphInclusive.Dart ℂ := by
  classical exact Matrix.of fun e f ↦ if f = e.symm then dartWeight G α f else 0

/-- Definitional unfolding of `weightedDartReversalMatrix`. -/
lemma weightedDartReversalMatrix_def (G : Digraph V) [DecidableEq V] (α : ℂ) :
    weightedDartReversalMatrix G α =
      Matrix.of fun e f ↦ if f = e.symm then dartWeight G α f else 0 := by
  ext; classical simp [weightedDartReversalMatrix]

/-- Entry formula for `weightedDartReversalMatrix G α`. -/
theorem weightedDartReversalMatrix_apply (G : Digraph V) [DecidableEq V] (α : ℂ)
    (e f : G.toSimpleGraphInclusive.Dart) :
    weightedDartReversalMatrix G α e f = if f = e.symm then dartWeight G α f else 0 := by
  rw [weightedDartReversalMatrix_def, Matrix.of_apply]

@[simp, grind =] theorem weightedDartReversalMatrix_apply_symm (G : Digraph V) (α : ℂ)
    (e : G.toSimpleGraphInclusive.Dart) :
    weightedDartReversalMatrix G α e e.symm = dartWeight G α e.symm := by
  classical simp [weightedDartReversalMatrix]

/-- Vanishing of `weightedDartReversalMatrix G α e f` when `f ≠ e.symm`. -/
theorem weightedDartReversalMatrix_apply_of_ne (G : Digraph V) (α : ℂ)
    {e f : G.toSimpleGraphInclusive.Dart} (h : f ≠ e.symm) :
    weightedDartReversalMatrix G α e f = 0 := by
  classical simp [weightedDartReversalMatrix, h]

/-- Factorization `J_α = J * Λ` as a matrix product. -/
theorem weightedDartReversalMatrix_eq_mul (G : Digraph V)
    [Fintype G.toSimpleGraphInclusive.Dart] (α : ℂ) :
    weightedDartReversalMatrix G α = dartReversalMatrix G * dartWeightMatrix G α := by
  classical
  ext e f
  rw [weightedDartReversalMatrix_apply, Matrix.mul_apply,
    Finset.sum_eq_single f (fun d _ hd ↦ by simp [dartWeightMatrix_apply, hd])
      (fun hf ↦ (hf (mem_univ f)).elim),
    dartWeightMatrix_apply_self, dartReversalMatrix_apply]
  split_ifs <;> simp

end IncidenceMatrices

/-! ### 2. Algebraic Incidence and Reversal Identities -/

section AlgebraicIdentities
variable {V : Type*}

/-- Involution identity `J_α * J_α = 1` when `‖α‖ = 1`. -/
theorem weightedDartReversalMatrix_sq (G : Digraph V) [DecidableEq V]
    [Fintype G.toSimpleGraphInclusive.Dart] {α : ℂ} (hα : ‖α‖ = 1) :
    weightedDartReversalMatrix G α * weightedDartReversalMatrix G α = 1 := by
  ext e g
  rw [Matrix.mul_apply,
    Finset.sum_eq_single e.symm
      (fun f _ hf ↦ by simp [weightedDartReversalMatrix_apply, hf])
      (fun hmem ↦ (hmem (mem_univ e.symm)).elim),
    weightedDartReversalMatrix_apply_symm, weightedDartReversalMatrix_apply,
    SimpleGraph.Dart.symm_symm]
  by_cases hg : g = e
  · subst hg
    rw [Matrix.one_apply_eq, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
    simpa [mul_comm] using dartWeight_mul_symm G hα g
  · rw [Matrix.one_apply_ne (Ne.symm hg), ite_eq_right_iff.mpr fun h ↦ (hg h).elim, mul_zero]

/-- Incidence reversal identity `S_out_α * J_α = S_in` when `‖α‖ = 1`. -/
theorem weightedOutIncidenceMatrix_mul_weightedDartReversalMatrix (G : Digraph V)
    [Fintype G.toSimpleGraphInclusive.Dart] {α : ℂ} (hα : ‖α‖ = 1) :
    weightedOutIncidenceMatrix G α * weightedDartReversalMatrix G α = inIncidenceMatrix G := by
  classical
  ext v f
  rw [Matrix.mul_apply,
    Finset.sum_eq_single f.symm
      (fun e _ he ↦ by
        have hne : f ≠ e.symm := fun h ↦ he (by rw [h, SimpleGraph.Dart.symm_symm])
        simp [weightedDartReversalMatrix_apply_of_ne G α hne])
      (fun hmem ↦ (hmem (mem_univ f.symm)).elim),
    weightedDartReversalMatrix_apply,
    ite_eq_left_iff.mpr fun h ↦ (h (SimpleGraph.Dart.symm_symm f).symm).elim,
    weightedOutIncidenceMatrix_apply, SimpleGraph.Dart.fst_symm, inIncidenceMatrix_apply]
  split_ifs with hv
  · simpa [mul_comm] using dartWeight_mul_symm G hα f
  · simp

/-- Adjacency identity `S_out_α * S_inᵀ = hermitianAdjMatrix G α` on a loopless digraph. -/
theorem weightedOutIncidenceMatrix_mul_inIncidenceMatrix_transpose (G : Digraph V)
    [Fintype G.toSimpleGraphInclusive.Dart] (hG : G.IsLoopless) (α : ℂ) :
    weightedOutIncidenceMatrix G α * (inIncidenceMatrix G)ᵀ = hermitianAdjMatrix G α := by
  classical
  ext u v
  rw [Matrix.mul_apply]
  by_cases hadj : G.toSimpleGraphInclusive.Adj u v
  · let e₀ : G.toSimpleGraphInclusive.Dart := ⟨(u, v), hadj⟩
    rw [Finset.sum_eq_single e₀
      (fun e _ he ↦ by
        by_cases hfst : e.fst = u
        · have hsnd : e.snd ≠ v := fun hvs ↦ he (SimpleGraph.Dart.ext _ _ (Prod.ext hfst hvs))
          simp [inIncidenceMatrix_apply_of_ne G hsnd]
        · simp [weightedOutIncidenceMatrix_apply_of_ne G α hfst])
      (fun hmem ↦ (hmem (mem_univ e₀)).elim)]
    rw [Matrix.transpose_apply, show u = e₀.fst from rfl, show v = e₀.snd from rfl,
      weightedOutIncidenceMatrix_apply_fst, inIncidenceMatrix_apply_snd, mul_one]
    exact (hermitianAdjMatrix_dart_eq_dartWeight G α e₀).symm
  · have hzero : ∀ e : G.toSimpleGraphInclusive.Dart,
        weightedOutIncidenceMatrix G α u e * (inIncidenceMatrix G)ᵀ e v = 0 := by
      intro e
      by_cases hfst : e.fst = u
      · have hsnd : e.snd ≠ v := fun hvs ↦ hadj (hfst ▸ hvs ▸ e.adj)
        simp [inIncidenceMatrix_apply_of_ne G hsnd]
      · simp [weightedOutIncidenceMatrix_apply_of_ne G α hfst]
    rw [Finset.sum_eq_zero fun e _ ↦ hzero e]
    have huv : ¬ G.Adj u v := fun h ↦ hadj ⟨hG.ne_of_adj h, .inl h⟩
    have hvu : ¬ G.Adj v u := fun h ↦ hadj ⟨(hG.ne_of_adj h).symm, .inr h⟩
    exact (hermitianAdjMatrix_apply_of_not_adj α huv hvu).symm

/-- Degree identity `S_in * S_inᵀ = mixedDegreeMatrix G ℂ` on a loopless digraph. -/
theorem inIncidenceMatrix_mul_transpose (G : Digraph V) [Fintype V]
    [Fintype G.toSimpleGraphInclusive.Dart] (hG : G.IsLoopless) :
    inIncidenceMatrix G * (inIncidenceMatrix G)ᵀ = mixedDegreeMatrix G ℂ := by
  classical
  ext u v
  rw [Matrix.mul_apply]
  by_cases huv : u = v
  · subst huv
    rw [mixedDegreeMatrix_apply_self,
      ← Finset.sum_filter_add_sum_filter_not (univ : Finset G.toSimpleGraphInclusive.Dart)
        (fun e ↦ e.snd = u)]
    have h1 : (∑ e ∈ univ.filter (fun e : G.toSimpleGraphInclusive.Dart ↦ e.snd = u),
        inIncidenceMatrix G u e * (inIncidenceMatrix G)ᵀ e u) =
        #(univ.filter (fun e : G.toSimpleGraphInclusive.Dart ↦ e.snd = u)) := by
      rw [Finset.sum_congr rfl fun e he ↦ by
        have hsu : e.snd = u := (Finset.mem_filter.mp he).2
        rw [Matrix.transpose_apply, ← hsu, inIncidenceMatrix_apply_snd, mul_one]]
      simp
    have h2 : (∑ e ∈ univ.filter (fun e : G.toSimpleGraphInclusive.Dart ↦ ¬ e.snd = u),
        inIncidenceMatrix G u e * (inIncidenceMatrix G)ᵀ e u) = 0 :=
      Finset.sum_eq_zero fun e he ↦ by
        simp [inIncidenceMatrix_apply_of_ne G (Finset.mem_filter.mp he).2]
    rw [h1, h2, add_zero]
    congr 1
    rw [isLoopless_mixedDegree_eq hG u, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun e _ ↦ e.fst)
      (fun e he ↦ (SimpleGraph.mem_neighborFinset _ _ _).mpr
        ((Finset.mem_filter.mp he).2 ▸ e.adj.symm))
      (fun e₁ he₁ e₂ he₂ hfst ↦ SimpleGraph.Dart.ext _ _
        (Prod.ext hfst ((Finset.mem_filter.mp he₁).2.trans (Finset.mem_filter.mp he₂).2.symm)))
      (fun w hw ↦ ⟨⟨(w, u), ((SimpleGraph.mem_neighborFinset _ _ _).mp hw).symm⟩, by simp, rfl⟩)
  · rw [mixedDegreeMatrix_apply, ite_eq_right_iff.mpr fun h ↦ (huv h).elim]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    by_cases hsu : e.snd = u
    · have hsv : e.snd ≠ v := fun hsv ↦ huv (hsu.symm.trans hsv)
      simp [inIncidenceMatrix_apply_of_ne G hsv]
    · simp [inIncidenceMatrix_apply_of_ne G hsu]

/-- Bass non-backtracking identity `S_inᵀ * S_out_α - J_α = complexNonBacktrackingMatrix G α`. -/
theorem inIncidenceMatrix_transpose_mul_weightedOutIncidenceMatrix_sub (G : Digraph V)
    [Fintype V] (α : ℂ) :
    (inIncidenceMatrix G)ᵀ * weightedOutIncidenceMatrix G α - weightedDartReversalMatrix G α =
      complexNonBacktrackingMatrix G α := by
  classical
  ext e f
  rw [Matrix.sub_apply, Matrix.mul_apply,
    Finset.sum_eq_single e.snd
      (fun v _ hv ↦ by simp [inIncidenceMatrix_apply_of_ne G (Ne.symm hv)])
      (fun hmem ↦ (hmem (mem_univ e.snd)).elim),
    Matrix.transpose_apply, inIncidenceMatrix_apply_snd, one_mul,
    weightedOutIncidenceMatrix_apply, weightedDartReversalMatrix_apply,
    complexNonBacktrackingMatrix_apply, nonBacktrackingMatrix_apply]
  by_cases hsf : e.snd = f.fst
  · by_cases hsymm : e.symm = f
    · simp [← hsymm]
    · have hne : f ≠ e.symm := fun h ↦ hsymm h.symm
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hsf.symm h,
        ite_eq_right_iff.mpr fun h ↦ absurd h hne,
        ite_eq_left_iff.mpr fun h ↦ absurd ⟨hsf, hsymm⟩ h, sub_zero, one_mul]
  · have hsf' : f.fst ≠ e.snd := fun h ↦ hsf h.symm
    have hne : f ≠ e.symm := fun h ↦ hsf (by rw [h, SimpleGraph.Dart.fst_symm])
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsf',
      ite_eq_right_iff.mpr fun h ↦ absurd h hne,
      ite_eq_right_iff.mpr fun h ↦ absurd h.1 hsf, sub_zero, zero_mul]

end AlgebraicIdentities

/-! ### 3. Orientation Block Determinant for `J_α` -/

section OrientationDet

private lemma card_posDart_eq_ncard_edgeSet {V : Type*} [Finite V]
    {H : SimpleGraph V} [Fintype H.Dart] {D : Digraph V} [DecidableRel D.Adj]
    (hD : D.IsOrientationOf H) :
    Fintype.card {d : H.Dart // D.Adj d.fst d.snd} = H.edgeSet.ncard := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  let heq : {d : H.Dart // D.Adj d.fst d.snd} ≃ {p : V × V // D.Adj p.1 p.2} :=
    ⟨fun d ↦ ⟨d.1.toProd, d.2⟩, fun p ↦ ⟨⟨p.1, hD.adj_of_adj p.2⟩, p.2⟩,
      fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  rw [Fintype.card_congr heq, Fintype.card_subtype, ← D.arcCount_eq_card_filter,
    hD.arcCount_eq_card_edgeFinset, ← Set.ncard_coe_finset H.edgeFinset, H.coe_edgeFinset]

private noncomputable def dartOrientationSplit {V : Type*} {H : SimpleGraph V} {D : Digraph V}
    (hD : D.IsOrientationOf H) :
    {d : H.Dart // D.Adj d.fst d.snd} ⊕ {d : H.Dart // D.Adj d.fst d.snd} ≃ H.Dart := by
  classical
  exact
    { toFun := Sum.elim Subtype.val (fun d ↦ d.1.symm)
      invFun := fun d ↦ if hd : D.Adj d.fst d.snd then .inl ⟨d, hd⟩
        else .inr ⟨d.symm, (hD.adj_or_adj_of_adj d.adj).resolve_left hd⟩
      left_inv := fun x ↦ by
        rcases x with ⟨d, hd⟩ | ⟨d, hd⟩
        · simp [hd]
        · have hnot : ¬ D.Adj d.snd d.fst := hD.isOriented.not_adj_symm hd
          simp [hnot]
      right_inv := fun d ↦ by
        by_cases hd : D.Adj d.fst d.snd <;> simp [hd] }

/-- Determinant of `I - X * J_α` over `ℂ[X]`: using an orientation of the underlying simple
graph, `I - X * J_α` becomes a `2 × 2` block matrix with `1` on the diagonal and complementary
diagonal off-diagonal blocks, yielding `(1 - X ^ 2) ^ m`. -/
theorem det_one_sub_X_smul_weightedDartReversalMatrix {V : Type*} [Finite V] [DecidableEq V]
    (G : Digraph V) [Fintype G.toSimpleGraphInclusive.Dart] {α : ℂ} (hα : ‖α‖ = 1) :
    ((1 : Matrix G.toSimpleGraphInclusive.Dart G.toSimpleGraphInclusive.Dart ℂ[X]) -
      (Polynomial.X : ℂ[X]) • (weightedDartReversalMatrix G α).map Polynomial.C).det =
      (1 - (Polynomial.X : ℂ[X]) ^ 2) ^ G.toSimpleGraphInclusive.edgeSet.ncard := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  let H := G.toSimpleGraphInclusive
  obtain ⟨D, hD⟩ := H.exists_isOrientationOf
  let PosDart := {d : H.Dart // D.Adj d.fst d.snd}
  let e : PosDart ⊕ PosDart ≃ H.Dart := dartOrientationSplit hD
  let M : Matrix H.Dart H.Dart ℂ[X] :=
    1 - (Polynomial.X : ℂ[X]) • (weightedDartReversalMatrix G α).map Polynomial.C
  let D₁ : Matrix PosDart PosDart ℂ[X] :=
    Matrix.diagonal fun i ↦ -(Polynomial.X : ℂ[X]) * Polynomial.C (dartWeight G α i.1.symm)
  let D₂ : Matrix PosDart PosDart ℂ[X] :=
    Matrix.diagonal fun i ↦ -(Polynomial.X : ℂ[X]) * Polynomial.C (dartWeight G α i.1)
  have hne : ∀ i j : PosDart, i.1 ≠ j.1.symm := fun i j h ↦ by
    have hi : j.1.symm = i.1 := h.symm
    have hadj : D.Adj i.1.snd i.1.fst := by
      rw [← hi]
      exact j.2
    exact hD.isOriented.not_adj_symm i.2 hadj
  have hsub : M.submatrix e e = Matrix.fromBlocks 1 D₁ D₂ 1 := by
    refine Matrix.ext fun x y ↦ ?_
    rcases x with i | i <;> rcases y with j | j
    · have hj : j.1 ≠ i.1.symm := fun h ↦ hne j i h
      simp only [M, e, dartOrientationSplit, Matrix.submatrix_apply, Equiv.coe_fn_mk,
        Sum.elim_inl, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.map_apply, weightedDartReversalMatrix_apply_of_ne G α hj, map_zero, mul_zero,
        sub_zero, Matrix.fromBlocks_apply₁₁, Subtype.val_inj]
    · have hij : i.1 ≠ j.1.symm := hne i j
      simp only [M, e, dartOrientationSplit, Matrix.submatrix_apply, Equiv.coe_fn_mk,
        Sum.elim_inl, Sum.elim_inr, Matrix.sub_apply, Matrix.one_apply, hij, ↓reduceIte,
        Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, weightedDartReversalMatrix_apply,
        Matrix.fromBlocks_apply₁₂, D₁, Matrix.diagonal_apply]
      by_cases h : i = j
      · subst h; simp [zero_sub]
      · have hns : j.1.symm ≠ i.1.symm := fun hs ↦ h (Subtype.ext (by
          simpa using congrArg SimpleGraph.Dart.symm hs)).symm
        simp [h, hns]
    · have hij : i.1.symm ≠ j.1 := (hne j i).symm
      simp only [M, e, dartOrientationSplit, Matrix.submatrix_apply, Equiv.coe_fn_mk,
        Sum.elim_inr, Sum.elim_inl, Matrix.sub_apply, Matrix.one_apply, hij, ↓reduceIte,
        Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, weightedDartReversalMatrix_apply,
        SimpleGraph.Dart.symm_symm, Matrix.fromBlocks_apply₂₁, D₂, Matrix.diagonal_apply]
      by_cases h : i = j
      · subst h; simp [zero_sub]
      · have hji : j.1 ≠ i.1 := fun hs ↦ h (Subtype.ext hs).symm
        simp [h, hji]
    · have hj : j.1.symm ≠ i.1.symm.symm := by
        rw [SimpleGraph.Dart.symm_symm]; exact (hne i j).symm
      have heq : (i.1.symm = j.1.symm) ↔ i = j :=
        ⟨fun hs ↦ Subtype.ext (SimpleGraph.Dart.symm_symm i.1 ▸
            SimpleGraph.Dart.symm_symm j.1 ▸ congrArg SimpleGraph.Dart.symm hs),
          fun h ↦ h ▸ rfl⟩
      simp only [M, e, dartOrientationSplit, Matrix.submatrix_apply, Equiv.coe_fn_mk,
        Sum.elim_inr, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.map_apply, weightedDartReversalMatrix_apply_of_ne G α hj, map_zero, mul_zero,
        sub_zero, Matrix.fromBlocks_apply₂₂, heq]
  have hprod : (1 : Matrix PosDart PosDart ℂ[X]) - D₁ * D₂ =
      Matrix.diagonal fun _ : PosDart ↦ (1 - (Polynomial.X : ℂ[X]) ^ 2) := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [D₁, D₂, Matrix.sub_apply, Matrix.diagonal_mul_diagonal, Matrix.one_apply,
      Matrix.diagonal_apply]
    by_cases h : i = j
    · subst h
      have hw : dartWeight G α i.1.symm * dartWeight G α i.1 = 1 := by
        rw [mul_comm]; exact dartWeight_mul_symm G hα i.1
      simp only [↓reduceIte]
      calc (1 : ℂ[X]) -
          (-(Polynomial.X : ℂ[X]) * Polynomial.C (dartWeight G α i.1.symm)) *
            (-(Polynomial.X : ℂ[X]) * Polynomial.C (dartWeight G α i.1))
          = 1 - (Polynomial.X : ℂ[X]) ^ 2 *
              Polynomial.C (dartWeight G α i.1.symm * dartWeight G α i.1) := by
            rw [map_mul]; ring
        _ = 1 - (Polynomial.X : ℂ[X]) ^ 2 := by rw [hw, map_one, mul_one]
    · simp [h]
  calc M.det
      = (M.submatrix e e).det := (Matrix.det_submatrix_equiv_self e M).symm
    _ = (Matrix.fromBlocks 1 D₁ D₂ 1).det := by rw [hsub]
    _ = (1 - D₁ * D₂).det := Matrix.det_fromBlocks_one₂₂ 1 D₁ D₂
    _ = (Matrix.diagonal fun _ : PosDart ↦ (1 - (Polynomial.X : ℂ[X]) ^ 2)).det := by rw [hprod]
    _ = (1 - (Polynomial.X : ℂ[X]) ^ 2) ^ Fintype.card PosDart := by
        rw [Matrix.det_diagonal, Finset.prod_const, Finset.card_univ]
    _ = (1 - (Polynomial.X : ℂ[X]) ^ 2) ^ H.edgeSet.ncard := by
        rw [card_posDart_eq_ncard_edgeSet hD]

end OrientationDet

/-! ### 4. Bass Block Factorization and Ihara Determinant Formulas -/

section IharaFormulas

private lemma one_sub_X_sq_ne_zero : (1 - (Polynomial.X : ℂ[X]) ^ 2) ≠ 0 := by
  intro h
  have hev := congrArg (Polynomial.eval 0) h
  simp at hev

private lemma dart_card_eq_two_mul_ncard_edgeSet {V : Type*} [Finite V] (G : Digraph V)
    [Fintype G.toSimpleGraphInclusive.Dart] :
    Fintype.card G.toSimpleGraphInclusive.Dart =
      2 * G.toSimpleGraphInclusive.edgeSet.ncard := by
  rw [← Nat.card_eq_fintype_card, natCard_dart_eq_two_mul_ncard_edgeSet]

/-- Cleared polynomial form of the complex Ihara determinant formula over `ℂ[X]`:
`(1 - X^2)^n * det(I - X B_α) = (1 - X^2)^m * det(I - X A_α + X^2 (D - I))`.
Proved unconditionally for any loopless digraph on `n` vertices and `m` unoriented edges,
including the cases `m < n` and evaluations at `u = ±1`. -/
theorem ihara_polynomial_cleared {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) [Fintype G.toSimpleGraphInclusive.Dart] (hG : G.IsLoopless)
    {α : ℂ} (hα : ‖α‖ = 1) :
    (1 - (Polynomial.X : ℂ[X]) ^ 2) ^ Fintype.card V *
      ((1 : Matrix G.toSimpleGraphInclusive.Dart G.toSimpleGraphInclusive.Dart ℂ[X]) -
        (Polynomial.X : ℂ[X]) • (complexNonBacktrackingMatrix G α).map Polynomial.C).det =
      (1 - (Polynomial.X : ℂ[X]) ^ 2) ^ G.toSimpleGraphInclusive.edgeSet.ncard *
        ((1 : Matrix V V ℂ[X]) -
          (Polynomial.X : ℂ[X]) • (hermitianAdjMatrix G α).map Polynomial.C +
          (Polynomial.X : ℂ[X]) ^ 2 • ((mixedDegreeMatrix G ℂ - 1).map Polynomial.C)).det := by
  let S_in : Matrix V G.toSimpleGraphInclusive.Dart ℂ[X] :=
    (inIncidenceMatrix G).map Polynomial.C
  let S_out_α : Matrix V G.toSimpleGraphInclusive.Dart ℂ[X] :=
    (weightedOutIncidenceMatrix G α).map Polynomial.C
  let J_α : Matrix G.toSimpleGraphInclusive.Dart G.toSimpleGraphInclusive.Dart ℂ[X] :=
    (weightedDartReversalMatrix G α).map Polynomial.C
  let A_α : Matrix V V ℂ[X] := (hermitianAdjMatrix G α).map Polynomial.C
  let D : Matrix V V ℂ[X] := (mixedDegreeMatrix G ℂ).map Polynomial.C
  let B_α : Matrix G.toSimpleGraphInclusive.Dart G.toSimpleGraphInclusive.Dart ℂ[X] :=
    (complexNonBacktrackingMatrix G α).map Polynomial.C
  have hJ_sq : J_α * J_α = 1 := by
    rw [← Matrix.map_mul, weightedDartReversalMatrix_sq G hα,
      Matrix.map_one Polynomial.C Polynomial.C.map_zero Polynomial.C.map_one]
  have hS_mul_J : S_out_α * J_α = S_in := by
    rw [← Matrix.map_mul, weightedOutIncidenceMatrix_mul_weightedDartReversalMatrix G hα]
  have hS_in_T : S_out_α * S_inᵀ = A_α := by
    rw [← Matrix.transpose_map, ← Matrix.map_mul,
      weightedOutIncidenceMatrix_mul_inIncidenceMatrix_transpose G hG α]
  have hS_in_sq : S_in * S_inᵀ = D := by
    rw [← Matrix.transpose_map, ← Matrix.map_mul, inIncidenceMatrix_mul_transpose G hG]
  have hB : S_inᵀ * S_out_α - J_α = B_α := by
    rw [← Matrix.transpose_map, ← Matrix.map_mul,
      ← Matrix.map_sub _ (fun a b ↦ map_sub Polynomial.C a b),
      inIncidenceMatrix_transpose_mul_weightedOutIncidenceMatrix_sub G α]
  let pX : ℂ[X] := Polynomial.X
  let B₁₂ : Matrix V G.toSimpleGraphInclusive.Dart ℂ[X] :=
    pX • S_out_α - pX ^ 2 • S_in
  let M : Matrix (V ⊕ G.toSimpleGraphInclusive.Dart)
      (V ⊕ G.toSimpleGraphInclusive.Dart) ℂ[X] :=
    Matrix.fromBlocks 1 (pX • S_out_α) S_inᵀ (1 + pX • J_α)
  let R : Matrix (V ⊕ G.toSimpleGraphInclusive.Dart)
      (V ⊕ G.toSimpleGraphInclusive.Dart) ℂ[X] :=
    Matrix.fromBlocks 1 0 0 (1 - pX • J_α)
  let L : Matrix (V ⊕ G.toSimpleGraphInclusive.Dart)
      (V ⊕ G.toSimpleGraphInclusive.Dart) ℂ[X] :=
    Matrix.fromBlocks ((1 - pX ^ 2) • 1) (-B₁₂) 0 1
  have hM_det : M.det = (1 - pX • B_α).det := by
    rw [Matrix.det_fromBlocks_one₁₁, Matrix.mul_smul, ← hB]
    congr 1; refine Matrix.ext fun e f ↦ ?_
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hR_det : R.det =
      (1 - pX ^ 2) ^ G.toSimpleGraphInclusive.edgeSet.ncard := by
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]
    exact det_one_sub_X_smul_weightedDartReversalMatrix G hα
  have hL_det : L.det = (1 - pX ^ 2) ^ Fintype.card V := by
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one, Matrix.det_smul, Matrix.det_one,
      mul_one]
  have hMR : M * R =
      Matrix.fromBlocks 1 B₁₂ S_inᵀ ((1 - pX ^ 2) • 1) := by
    rw [Matrix.fromBlocks_multiply]
    congr 1
    · simp
    · rw [Matrix.mul_zero, zero_add, Matrix.mul_sub, Matrix.mul_one, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, hS_mul_J, ← sq]
    · simp
    · rw [Matrix.mul_zero, zero_add, Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub,
        Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hJ_sq, ← sq]
      refine Matrix.ext fun e f ↦ ?_
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hLMR : L * (M * R) =
      Matrix.fromBlocks
        ((1 : Matrix V V ℂ[X]) - pX • A_α +
          pX ^ 2 • ((mixedDegreeMatrix G ℂ - 1).map Polynomial.C))
        0 S_inᵀ ((1 - pX ^ 2) • 1) := by
    rw [hMR, Matrix.fromBlocks_multiply]
    congr 1
    · have hD1 : (mixedDegreeMatrix G ℂ - 1).map Polynomial.C = D - 1 := by
        rw [Matrix.map_sub _ (fun a b ↦ map_sub Polynomial.C a b),
          Matrix.map_one Polynomial.C Polynomial.C.map_zero Polynomial.C.map_one]
      rw [Matrix.mul_one, Matrix.neg_mul]
      dsimp only [B₁₂]
      rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, hS_in_T, hS_in_sq, hD1]
      refine Matrix.ext fun u v ↦ ?_
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
        smul_eq_mul]; ring
    · rw [Matrix.smul_mul, Matrix.one_mul, Matrix.neg_mul, Matrix.mul_smul, Matrix.mul_one,
        add_neg_cancel]
    · simp
    · simp
  have hLMR_det : (L * (M * R)).det =
      ((1 : Matrix V V ℂ[X]) - pX • A_α +
        pX ^ 2 • ((mixedDegreeMatrix G ℂ - 1).map Polynomial.C)).det *
        (1 - pX ^ 2) ^ (2 * G.toSimpleGraphInclusive.edgeSet.ncard) := by
    rw [hLMR, Matrix.det_fromBlocks_zero₁₂, Matrix.det_smul, Matrix.det_one, mul_one,
      dart_card_eq_two_mul_ncard_edgeSet G]
  have hprod_det :
      ((1 - pX ^ 2) ^ Fintype.card V * (1 - pX • B_α).det) *
        (1 - pX ^ 2) ^ G.toSimpleGraphInclusive.edgeSet.ncard =
      ((1 - pX ^ 2) ^ G.toSimpleGraphInclusive.edgeSet.ncard *
        ((1 : Matrix V V ℂ[X]) - pX • A_α +
          pX ^ 2 • ((mixedDegreeMatrix G ℂ - 1).map Polynomial.C)).det) *
        (1 - pX ^ 2) ^ G.toSimpleGraphInclusive.edgeSet.ncard := by
    calc ((1 - pX ^ 2) ^ Fintype.card V * (1 - pX • B_α).det) *
          (1 - pX ^ 2) ^ G.toSimpleGraphInclusive.edgeSet.ncard
        = L.det * (M.det * R.det) := by rw [hL_det, hM_det, hR_det, mul_assoc]
      _ = (L * (M * R)).det := by rw [← Matrix.det_mul, ← Matrix.det_mul]
      _ = ((1 : Matrix V V ℂ[X]) - pX • A_α +
            pX ^ 2 • ((mixedDegreeMatrix G ℂ - 1).map Polynomial.C)).det *
            (1 - pX ^ 2) ^ (2 * G.toSimpleGraphInclusive.edgeSet.ncard) :=
          hLMR_det
      _ = ((1 - pX ^ 2) ^ G.toSimpleGraphInclusive.edgeSet.ncard *
            ((1 : Matrix V V ℂ[X]) - pX • A_α +
              pX ^ 2 • ((mixedDegreeMatrix G ℂ - 1).map Polynomial.C)).det) *
            (1 - pX ^ 2) ^ G.toSimpleGraphInclusive.edgeSet.ncard := by
          rw [two_mul, pow_add]; ring
  exact mul_right_cancel₀ (pow_ne_zero _ one_sub_X_sq_ne_zero) hprod_det

/-- Polynomial form of the complex Ihara determinant formula over `ℂ[X]` when `|V| ≤ m`. -/
theorem ihara_polynomial_of_card_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) [Fintype G.toSimpleGraphInclusive.Dart] (hG : G.IsLoopless)
    {α : ℂ} (hα : ‖α‖ = 1)
    (hn : Fintype.card V ≤ G.toSimpleGraphInclusive.edgeSet.ncard) :
    ((1 : Matrix G.toSimpleGraphInclusive.Dart G.toSimpleGraphInclusive.Dart ℂ[X]) -
      (Polynomial.X : ℂ[X]) • (complexNonBacktrackingMatrix G α).map Polynomial.C).det =
      (1 - (Polynomial.X : ℂ[X]) ^ 2) ^
        (G.toSimpleGraphInclusive.edgeSet.ncard - Fintype.card V) *
        ((1 : Matrix V V ℂ[X]) -
          (Polynomial.X : ℂ[X]) • (hermitianAdjMatrix G α).map Polynomial.C +
          (Polynomial.X : ℂ[X]) ^ 2 • ((mixedDegreeMatrix G ℂ - 1).map Polynomial.C)).det := by
  have hcl := ihara_polynomial_cleared G hG hα
  have hpow : (1 - (Polynomial.X : ℂ[X]) ^ 2) ^ G.toSimpleGraphInclusive.edgeSet.ncard =
      (1 - (Polynomial.X : ℂ[X]) ^ 2) ^ Fintype.card V *
        (1 - (Polynomial.X : ℂ[X]) ^ 2) ^
          (G.toSimpleGraphInclusive.edgeSet.ncard - Fintype.card V) := by
    rw [← pow_add, Nat.add_sub_of_le hn]
  rw [hpow, mul_assoc] at hcl
  exact mul_left_cancel₀ (pow_ne_zero _ one_sub_X_sq_ne_zero) hcl

/-- Unconditional rational-function form of the complex Ihara determinant formula in `RatFunc ℂ`:
$$\det(I - X B_\alpha) = (1 - X^2)^{m - n} \det(I - X A_\alpha + X^2 (D - I)),$$
holding for every loopless digraph (including `m < n`) using integer powers in `RatFunc ℂ`. -/
theorem ihara_ratFunc {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) [Fintype G.toSimpleGraphInclusive.Dart] (hG : G.IsLoopless)
    {α : ℂ} (hα : ‖α‖ = 1) :
    ((1 : Matrix G.toSimpleGraphInclusive.Dart G.toSimpleGraphInclusive.Dart (RatFunc ℂ)) -
      (RatFunc.X : RatFunc ℂ) • (complexNonBacktrackingMatrix G α).map RatFunc.C).det =
      (1 - (RatFunc.X : RatFunc ℂ) ^ 2) ^
        ((G.toSimpleGraphInclusive.edgeSet.ncard : ℤ) - (Fintype.card V : ℤ)) *
        ((1 : Matrix V V (RatFunc ℂ)) -
          (RatFunc.X : RatFunc ℂ) • (hermitianAdjMatrix G α).map RatFunc.C +
          (RatFunc.X : RatFunc ℂ) ^ 2 • ((mixedDegreeMatrix G ℂ - 1).map RatFunc.C)).det := by
  let φ : ℂ[X] →+* RatFunc ℂ := algebraMap ℂ[X] (RatFunc ℂ)
  have h1x : (1 - (RatFunc.X : RatFunc ℂ) ^ 2) ≠ 0 := by
    intro h0
    apply one_sub_X_sq_ne_zero
    apply RatFunc.algebraMap_injective ℂ
    simpa [φ] using h0
  have hcl := congrArg φ (ihara_polynomial_cleared G hG hα)
  have hmap_lhs :
      φ ((1 : Matrix G.toSimpleGraphInclusive.Dart G.toSimpleGraphInclusive.Dart ℂ[X]) -
        (Polynomial.X : ℂ[X]) • (complexNonBacktrackingMatrix G α).map Polynomial.C).det =
      ((1 : Matrix G.toSimpleGraphInclusive.Dart G.toSimpleGraphInclusive.Dart (RatFunc ℂ)) -
        (RatFunc.X : RatFunc ℂ) • (complexNonBacktrackingMatrix G α).map RatFunc.C).det := by
    rw [RingHom.map_det]; congr 1; refine Matrix.ext fun e f ↦ ?_
    simp only [φ, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply,
      Matrix.smul_apply, smul_eq_mul, map_sub, map_mul, RatFunc.algebraMap_X,
      RatFunc.algebraMap_C]
    split_ifs <;> simp
  have hmap_rhs :
      φ ((1 : Matrix V V ℂ[X]) -
        (Polynomial.X : ℂ[X]) • (hermitianAdjMatrix G α).map Polynomial.C +
        (Polynomial.X : ℂ[X]) ^ 2 • ((mixedDegreeMatrix G ℂ - 1).map Polynomial.C)).det =
      ((1 : Matrix V V (RatFunc ℂ)) -
        (RatFunc.X : RatFunc ℂ) • (hermitianAdjMatrix G α).map RatFunc.C +
        (RatFunc.X : RatFunc ℂ) ^ 2 • ((mixedDegreeMatrix G ℂ - 1).map RatFunc.C)).det := by
    rw [RingHom.map_det]; congr 1; refine Matrix.ext fun u v ↦ ?_
    simp only [φ, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_sub, map_mul, map_pow,
      RatFunc.algebraMap_X, RatFunc.algebraMap_C]
    split_ifs <;> simp
  simp only [map_mul, map_pow, map_sub, map_one] at hcl
  rw [hmap_lhs, hmap_rhs] at hcl
  simp only [φ, RatFunc.algebraMap_X] at hcl
  rw [zpow_sub₀ h1x, zpow_natCast, zpow_natCast, div_eq_mul_inv]
  apply mul_left_cancel₀ (pow_ne_zero (Fintype.card V) h1x)
  calc
    (1 - (RatFunc.X : RatFunc ℂ) ^ 2) ^ Fintype.card V *
        ((1 : Matrix G.toSimpleGraphInclusive.Dart G.toSimpleGraphInclusive.Dart (RatFunc ℂ)) -
          (RatFunc.X : RatFunc ℂ) • (complexNonBacktrackingMatrix G α).map RatFunc.C).det
      = (1 - (RatFunc.X : RatFunc ℂ) ^ 2) ^ G.toSimpleGraphInclusive.edgeSet.ncard *
          ((1 : Matrix V V (RatFunc ℂ)) -
            (RatFunc.X : RatFunc ℂ) • (hermitianAdjMatrix G α).map RatFunc.C +
            (RatFunc.X : RatFunc ℂ) ^ 2 •
              ((mixedDegreeMatrix G ℂ - 1).map RatFunc.C)).det := hcl
    _ = _ := by
          rw [← mul_assoc ((1 - (RatFunc.X : RatFunc ℂ) ^ 2) ^ Fintype.card V),
            ← mul_assoc ((1 - (RatFunc.X : RatFunc ℂ) ^ 2) ^ Fintype.card V),
            mul_comm ((1 - (RatFunc.X : RatFunc ℂ) ^ 2) ^ Fintype.card V),
            mul_assoc ((1 - (RatFunc.X : RatFunc ℂ) ^ 2) ^ G.toSimpleGraphInclusive.edgeSet.ncard),
            mul_inv_cancel₀ (pow_ne_zero _ h1x), mul_one]

private lemma evalRingHom_det_dart {V : Type*} [DecidableEq V] (G : Digraph V)
    [Fintype G.toSimpleGraphInclusive.Dart] (α u : ℂ) :
    (Polynomial.evalRingHom u)
      ((1 : Matrix G.toSimpleGraphInclusive.Dart G.toSimpleGraphInclusive.Dart ℂ[X]) -
        (Polynomial.X : ℂ[X]) • (complexNonBacktrackingMatrix G α).map Polynomial.C).det =
      ((1 : Matrix G.toSimpleGraphInclusive.Dart G.toSimpleGraphInclusive.Dart ℂ) -
        u • complexNonBacktrackingMatrix G α).det := by
  rw [RingHom.map_det]; congr 1; refine Matrix.ext fun e f ↦ ?_
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.smul_apply, smul_eq_mul, Polynomial.coe_evalRingHom, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
  split_ifs <;> simp

private lemma evalRingHom_det_vertex {V : Type*} [Fintype V] [DecidableEq V] (G : Digraph V)
    (α u : ℂ) :
    (Polynomial.evalRingHom u)
      ((1 : Matrix V V ℂ[X]) -
        (Polynomial.X : ℂ[X]) • (hermitianAdjMatrix G α).map Polynomial.C +
        (Polynomial.X : ℂ[X]) ^ 2 • ((mixedDegreeMatrix G ℂ - 1).map Polynomial.C)).det =
      ((1 : Matrix V V ℂ) - u • hermitianAdjMatrix G α +
        u ^ 2 • (mixedDegreeMatrix G ℂ - 1)).det := by
  rw [RingHom.map_det]; congr 1; refine Matrix.ext fun v w ↦ ?_
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.sub_apply,
    Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, Polynomial.coe_evalRingHom,
    Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C]
  split_ifs <;> simp

/-- Cleared complex evaluation of the Ihara determinant formula for every `u : ℂ`:
`(1 - u^2)^n * det(I - u B_α) = (1 - u^2)^m * det(I - u A_α + u^2 (D - I))`. -/
theorem ihara_eval_cleared {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) [Fintype G.toSimpleGraphInclusive.Dart] (hG : G.IsLoopless)
    {α : ℂ} (hα : ‖α‖ = 1) (u : ℂ) :
    (1 - u ^ 2) ^ Fintype.card V *
      ((1 : Matrix G.toSimpleGraphInclusive.Dart G.toSimpleGraphInclusive.Dart ℂ) -
        u • complexNonBacktrackingMatrix G α).det =
      (1 - u ^ 2) ^ G.toSimpleGraphInclusive.edgeSet.ncard *
        ((1 : Matrix V V ℂ) - u • hermitianAdjMatrix G α +
          u ^ 2 • (mixedDegreeMatrix G ℂ - 1)).det := by
  have hev := congrArg (Polynomial.evalRingHom u) (ihara_polynomial_cleared G hG hα)
  simp only [map_mul, map_pow, map_sub, map_one] at hev
  rw [evalRingHom_det_dart, evalRingHom_det_vertex] at hev
  simpa using hev

/-- Complex Ihara determinant formula (Corollary 2 of Sando–Hino) for all `u : ℂ` with `u ^ 2 ≠ 1`:
$$\det(I - u B_\alpha) = (1 - u^2)^{m - n} \det(I - u A_\alpha + u^2 (D - I)).$$ -/
theorem ihara_eval {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) [Fintype G.toSimpleGraphInclusive.Dart] (hG : G.IsLoopless)
    {α : ℂ} (hα : ‖α‖ = 1) {u : ℂ} (hu : u ^ 2 ≠ 1) :
    ((1 : Matrix G.toSimpleGraphInclusive.Dart G.toSimpleGraphInclusive.Dart ℂ) -
      u • complexNonBacktrackingMatrix G α).det =
      (1 - u ^ 2) ^ ((G.toSimpleGraphInclusive.edgeSet.ncard : ℤ) - (Fintype.card V : ℤ)) *
        ((1 : Matrix V V ℂ) - u • hermitianAdjMatrix G α +
          u ^ 2 • (mixedDegreeMatrix G ℂ - 1)).det := by
  have h1u : 1 - u ^ 2 ≠ 0 := sub_ne_zero.mpr hu.symm
  have hcl := ihara_eval_cleared G hG hα u
  rw [zpow_sub₀ h1u, zpow_natCast, zpow_natCast, div_eq_mul_inv]
  apply mul_left_cancel₀ (pow_ne_zero (Fintype.card V) h1u)
  calc
    (1 - u ^ 2) ^ Fintype.card V *
        ((1 : Matrix G.toSimpleGraphInclusive.Dart G.toSimpleGraphInclusive.Dart ℂ) -
          u • complexNonBacktrackingMatrix G α).det
      = (1 - u ^ 2) ^ G.toSimpleGraphInclusive.edgeSet.ncard *
          ((1 : Matrix V V ℂ) - u • hermitianAdjMatrix G α +
            u ^ 2 • (mixedDegreeMatrix G ℂ - 1)).det := hcl
    _ = _ := by
          rw [← mul_assoc ((1 - u ^ 2) ^ Fintype.card V),
            ← mul_assoc ((1 - u ^ 2) ^ Fintype.card V),
            mul_comm ((1 - u ^ 2) ^ Fintype.card V),
            mul_assoc ((1 - u ^ 2) ^ G.toSimpleGraphInclusive.edgeSet.ncard),
            mul_inv_cancel₀ (pow_ne_zero _ h1u), mul_one]

/-- Complex Ihara determinant formula for every `u : ℂ` (including `u = ±1`) whenever `|V| ≤ m`. -/
theorem ihara_eval_of_card_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) [Fintype G.toSimpleGraphInclusive.Dart] (hG : G.IsLoopless)
    {α : ℂ} (hα : ‖α‖ = 1)
    (hn : Fintype.card V ≤ G.toSimpleGraphInclusive.edgeSet.ncard) (u : ℂ) :
    ((1 : Matrix G.toSimpleGraphInclusive.Dart G.toSimpleGraphInclusive.Dart ℂ) -
      u • complexNonBacktrackingMatrix G α).det =
      (1 - u ^ 2) ^ (G.toSimpleGraphInclusive.edgeSet.ncard - Fintype.card V) *
        ((1 : Matrix V V ℂ) - u • hermitianAdjMatrix G α +
          u ^ 2 • (mixedDegreeMatrix G ℂ - 1)).det := by
  have hev := congrArg (Polynomial.evalRingHom u) (ihara_polynomial_of_card_le G hG hα hn)
  simp only [map_mul, map_pow, map_sub, map_one] at hev
  rw [evalRingHom_det_dart, evalRingHom_det_vertex] at hev
  simpa using hev

end IharaFormulas

end Papers.arxiv_2507_12503
