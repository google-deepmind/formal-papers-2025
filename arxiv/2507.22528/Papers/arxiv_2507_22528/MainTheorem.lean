module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dang Tuan Hiep, Khai-Hoan Nguyen-Dang,
   "Supersymmetric Schur polynomials have saturated Newton polytopes", arXiv:2507.22528v2,
   https://arxiv.org/abs/2507.22528. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.PolymatroidIntegrality
public import Papers.arxiv_2507_22528.HookSupport
public import Papers.arxiv_2507_22528.PolyhedralModel

import Mathlib.Data.Fin.Tuple.Sort

/-!
# Saturated Newton Polytopes for Supersymmetric and Classical Schur Polynomials

This module proves the main theorem of `arXiv:2507.22528v2` (*Supersymmetric Schur polynomials
have saturated Newton polytopes*, Dang Tuan Hiep and Khai-Hoan Nguyen-Dang) via polymatroid base
polyhedra (`PaperLib.Optimization.Combinatorial.PolymatroidIntegrality`), together with the
repaired linear-programming attainment property (`Remark 2.1`), Rado's permutahedron theorem for
ordinary Schur polynomials (`\eqref{eq:snp_schur}`), and the Schur-product support and
Newton-polytope decompositions (`\eqref{eq:supp_s_lambda}` and `\eqref{eq:newton_s_lambda}`;
see `Papers/arxiv_2507_22528/README.md` (`## Formalization Notes`) and
`Papers/arxiv_2507_22528/Errata.lean` regarding the `P_μ` right-hand side formulas in L110–125).

## Main declarations

* `jointHookCapacity`, `isPolymatroidFn_jointHookCapacity`, `isSubmodular_jointHookCapacity`:
  the integer-valued polymatroid rank function `(I, J) ↦ hookCap lam |I| |J|` on `Fin k ⊕ Fin ℓ`.
* `newtonPolytope_superSchurPoly_eq_basePolyhedron`: exact identification of the Newton polytope
  of `superSchurPoly k ℓ R lam` with the base polyhedron of `jointHookCapacity k ℓ lam`.
* `hasSaturatedNewtonPolytope_superSchurPoly` (`Theorem 2.3`): every
  supersymmetric Schur polynomial `superSchurPoly k ℓ R lam` has a saturated Newton polytope.
* `newtonPolytope_superSchurPoly_subset_hookPolyhedron`: inclusion of `Newton(S_λ)` inside `H`.
* `exists_mem_support_isMaxOn_newtonPolytope_superSchurPoly`: repaired `Remark 2.1` linear
  optimization over `Newton(S_λ)` always attains its maximum at a monomial exponent in `Supp(S_λ)`.
* `schurCapacity`, `paperPermutahedron`, `permOrbit`,
  `mem_paperPermutahedron_iff_mem_basePolyhedron_of_antitone`,
  `basePolyhedron_schurCapacity_eq_convexHull_permOrbit`,
  `newtonPolytope_diagramSchurPoly_eq_basePolyhedron`,
  `newtonPolytope_diagramSchurPoly_eq_convexHull_permOrbit`,
  `hasSaturatedNewtonPolytope_diagramSchurPoly`: Rado's 1952 permutahedron theorem
  `\eqref{eq:snp_schur}`.
* `support_superSchurPoly_eq_iUnion_subdiagrams`,
  `newtonPolytope_superSchurPoly_eq_convexHull_iUnion`: Schur-product union equality of
  `\eqref{eq:supp_s_lambda}` and the Schur-product convex-hull decomposition corresponding to
  `\eqref{eq:newton_s_lambda}`.

## Source correspondence

Formalization of `SuperSchur.tex` (`arXiv:2507.22528v2`), using
standard Lean axioms:

* Eqs. (L99–101) and `\eqref{eq:snp_schur}` (L104–108): `paperPermutahedron`, `permOrbit`,
  `mem_paperPermutahedron_iff_mem_basePolyhedron_of_antitone`,
  `basePolyhedron_schurCapacity_eq_convexHull_permOrbit`,
  `newtonPolytope_diagramSchurPoly_eq_basePolyhedron`,
  `newtonPolytope_diagramSchurPoly_eq_convexHull_permOrbit`,
  `hasSaturatedNewtonPolytope_diagramSchurPoly`.
* Eqs. `\eqref{eq:supp_s_lambda}`, `\eqref{eq:newton_s_lambda}` (L118–125, valid Schur-product
  decompositions; see `Papers/arxiv_2507_22528/README.md` (`## Formalization Notes`) and
  `Papers/arxiv_2507_22528/Errata.lean` regarding the `P_μ` right-hand side):
  `support_superSchurPoly_eq_iUnion_subdiagrams`,
  `newtonPolytope_superSchurPoly_eq_convexHull_iUnion`.
* Theorem 2.3 (`\label{Main}`, L596–598): `hasSaturatedNewtonPolytope_superSchurPoly`.
* Remark 2.1 (L619–626, repaired to optimize over `Newton(S_λ)`):
  `exists_mem_support_isMaxOn_newtonPolytope_superSchurPoly`,
  `exists_mem_extremePoints_support_isMaxOn_newtonPolytope_superSchurPoly`.
-/

public section

namespace Papers.arxiv_2507_22528

open Finset MvPolynomial Optimization TauCeti

/-! ### Joint Hook Capacity Polymatroid and Base Polyhedron -/

section JointHookPolymatroid

/-- The joint hook capacity `S ↦ hookCap lam |S ∩ Fin k| |S ∩ Fin ℓ|` as an integer-valued set
function on `Finset (Fin k ⊕ Fin ℓ)`. -/
def jointHookCapacity (k ℓ : ℕ) (lam : YoungDiagram) (S : Finset (Fin k ⊕ Fin ℓ)) : ℤ :=
  (hookCap lam
    (S.filter fun e : Fin k ⊕ Fin ℓ ↦ e.isLeft).card
    (S.filter fun e : Fin k ⊕ Fin ℓ ↦ e.isRight).card : ℤ)

/-- Definitional unfolding of `jointHookCapacity`. -/
theorem jointHookCapacity_def (k ℓ : ℕ) (lam : YoungDiagram) (S : Finset (Fin k ⊕ Fin ℓ)) :
    jointHookCapacity k ℓ lam S =
      (hookCap lam
        (S.filter fun e : Fin k ⊕ Fin ℓ ↦ e.isLeft).card
        (S.filter fun e : Fin k ⊕ Fin ℓ ↦ e.isRight).card : ℤ) := by
  rfl

/-- `jointHookCapacity` vanishes on the empty subset. -/
@[simp]
theorem jointHookCapacity_empty (k ℓ : ℕ) (lam : YoungDiagram) :
    jointHookCapacity k ℓ lam ∅ = 0 := by
  simp [jointHookCapacity_def]

/-- On `Finset.univ`, `jointHookCapacity` evaluates to `hookCap lam k ℓ`. -/
@[simp]
theorem jointHookCapacity_univ (k ℓ : ℕ) (lam : YoungDiagram) :
    jointHookCapacity k ℓ lam Finset.univ = (hookCap lam k ℓ : ℤ) := by
  have hl : (Finset.univ.filter fun e : Fin k ⊕ Fin ℓ ↦ e.isLeft).card = k := by
    have hbij :
        (Finset.univ.filter fun e : Fin k ⊕ Fin ℓ ↦ e.isLeft).card =
          (Finset.univ : Finset (Fin k)).card := by
      refine Finset.card_bij (fun e _ ↦ match e with | Sum.inl i => i | Sum.inr _ => ⟨0, by
        exfalso; simp_all⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro e₁ he₁ e₂ he₂ heq
        rcases e₁ with i₁ | _ <;> rcases e₂ with i₂ | _
        · simp only at heq; exact congrArg Sum.inl heq
        · simp at he₂
        · simp at he₁
        · simp at he₁
      · intro i _
        exact ⟨Sum.inl i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    simpa using hbij
  have hr : (Finset.univ.filter fun e : Fin k ⊕ Fin ℓ ↦ e.isRight).card = ℓ := by
    have hbij :
        (Finset.univ.filter fun e : Fin k ⊕ Fin ℓ ↦ e.isRight).card =
          (Finset.univ : Finset (Fin ℓ)).card := by
      refine Finset.card_bij (fun e _ ↦ match e with | Sum.inr j => j | Sum.inl _ => ⟨0, by
        exfalso; simp_all⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro e₁ he₁ e₂ he₂ heq
        rcases e₁ with _ | j₁ <;> rcases e₂ with _ | j₂
        · simp at he₁
        · simp at he₁
        · simp at he₂
        · simp only at heq; exact congrArg Sum.inr heq
      · intro j _
        exact ⟨Sum.inr j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    simpa using hbij
  rw [jointHookCapacity_def, hl, hr]

/-- `jointHookCapacity k ℓ lam` is monotone with respect to subset inclusion. -/
theorem monotone_jointHookCapacity (k ℓ : ℕ) (lam : YoungDiagram) :
    Monotone (jointHookCapacity k ℓ lam) := by
  intro S T hST
  rw [jointHookCapacity_def, jointHookCapacity_def]
  exact Int.ofNat_le.mpr (hookCap_mono lam
    (Finset.card_le_card (Finset.filter_subset_filter _ hST))
    (Finset.card_le_card (Finset.filter_subset_filter _ hST)))

private lemma hookCap_succ_left (lam : YoungDiagram) (r s : ℕ) :
    hookCap lam (r + 1) s = hookCap lam r s + (lam.rowLen r - s) := by
  rw [hookCap_def, hookCap_def]
  let A : Finset (ℕ × ℕ) := lam.cells.filter fun c ↦ c.1 < r ∨ c.2 < s
  let B : Finset (ℕ × ℕ) := lam.cells.filter fun c ↦ c.1 = r ∧ s ≤ c.2
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro c hcA hcB
    rw [Finset.mem_filter] at hcA hcB
    omega
  have hun : lam.cells.filter (fun c ↦ c.1 < r + 1 ∨ c.2 < s) = A ∪ B := by
    ext c
    by_cases hc : c ∈ lam.cells
    · simp [hc, A, B]; omega
    · simp [hc, A, B]
  have hB : B.card = (Finset.Ico s (lam.rowLen r)).card := by
    refine Finset.card_bij (fun c _ ↦ c.2) ?_ ?_ ?_
    · intro c hc
      rw [Finset.mem_filter, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen] at hc
      exact Finset.mem_Ico.mpr ⟨hc.2.2, hc.2.1 ▸ hc.1⟩
    · intro c₁ hc₁ c₂ hc₂ h
      rw [Finset.mem_filter] at hc₁ hc₂
      exact Prod.ext (hc₁.2.1.trans hc₂.2.1.symm) h
    · intro j hj
      rw [Finset.mem_Ico] at hj
      have hmem : (r, j) ∈ lam.cells :=
        (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_iff_lt_rowLen.mpr hj.2)
      exact ⟨(r, j), Finset.mem_filter.mpr ⟨hmem, rfl, hj.1⟩, rfl⟩
  rw [hun, Finset.card_union_of_disjoint hdisj, hB, Nat.card_Ico]

private lemma hookCap_succ_right (lam : YoungDiagram) (r s : ℕ) :
    hookCap lam r (s + 1) = hookCap lam r s + (lam.colLen s - r) := by
  rw [hookCap_def, hookCap_def]
  let A : Finset (ℕ × ℕ) := lam.cells.filter fun c ↦ c.1 < r ∨ c.2 < s
  let B : Finset (ℕ × ℕ) := lam.cells.filter fun c ↦ r ≤ c.1 ∧ c.2 = s
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro c hcA hcB
    rw [Finset.mem_filter] at hcA hcB
    omega
  have hun : lam.cells.filter (fun c ↦ c.1 < r ∨ c.2 < s + 1) = A ∪ B := by
    ext c
    by_cases hc : c ∈ lam.cells
    · simp [hc, A, B]; omega
    · simp [hc, A, B]
  have hB : B.card = (Finset.Ico r (lam.colLen s)).card := by
    refine Finset.card_bij (fun c _ ↦ c.1) ?_ ?_ ?_
    · intro c hc
      rw [Finset.mem_filter, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_colLen] at hc
      exact Finset.mem_Ico.mpr ⟨hc.2.1, hc.2.2 ▸ hc.1⟩
    · intro c₁ hc₁ c₂ hc₂ h
      rw [Finset.mem_filter] at hc₁ hc₂
      exact Prod.ext h (hc₁.2.2.trans hc₂.2.2.symm)
    · intro i hi
      rw [Finset.mem_Ico] at hi
      have hmem : (i, s) ∈ lam.cells :=
        (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_iff_lt_colLen.mpr hi.2)
      exact ⟨(i, s), Finset.mem_filter.mpr ⟨hmem, hi.1, rfl⟩, rfl⟩
  rw [hun, Finset.card_union_of_disjoint hdisj, hB, Nat.card_Ico]

private lemma marginalReturn_jointHookCapacity_inl {k ℓ : ℕ} (lam : YoungDiagram) (i : Fin k)
    {S : Finset (Fin k ⊕ Fin ℓ)} (hi : Sum.inl i ∉ S) :
    marginalReturn (jointHookCapacity k ℓ lam) (Sum.inl i) S =
      ((lam.rowLen (S.filter fun e ↦ e.isLeft).card -
        (S.filter fun e ↦ e.isRight).card : ℕ) : ℤ) := by
  have hL : ((insert (Sum.inl i) S).filter fun e : Fin k ⊕ Fin ℓ ↦ e.isLeft).card =
      (S.filter fun e : Fin k ⊕ Fin ℓ ↦ e.isLeft).card + 1 := by
    rw [Finset.filter_insert]
    simp only [Sum.isLeft_inl, ↓reduceIte]
    exact Finset.card_insert_of_notMem fun h ↦ hi (Finset.mem_filter.mp h).1
  have hR : ((insert (Sum.inl i) S).filter fun e : Fin k ⊕ Fin ℓ ↦ e.isRight).card =
      (S.filter fun e : Fin k ⊕ Fin ℓ ↦ e.isRight).card := by
    rw [Finset.filter_insert]
    simp
  rw [marginalReturn_def, jointHookCapacity_def, jointHookCapacity_def, hL, hR,
    hookCap_succ_left]
  omega

private lemma marginalReturn_jointHookCapacity_inr {k ℓ : ℕ} (lam : YoungDiagram) (j : Fin ℓ)
    {S : Finset (Fin k ⊕ Fin ℓ)} (hj : Sum.inr j ∉ S) :
    marginalReturn (jointHookCapacity k ℓ lam) (Sum.inr j) S =
      ((lam.colLen (S.filter fun e ↦ e.isRight).card -
        (S.filter fun e ↦ e.isLeft).card : ℕ) : ℤ) := by
  have hL : ((insert (Sum.inr j) S).filter fun e : Fin k ⊕ Fin ℓ ↦ e.isLeft).card =
      (S.filter fun e : Fin k ⊕ Fin ℓ ↦ e.isLeft).card := by
    rw [Finset.filter_insert]
    simp
  have hR : ((insert (Sum.inr j) S).filter fun e : Fin k ⊕ Fin ℓ ↦ e.isRight).card =
      (S.filter fun e : Fin k ⊕ Fin ℓ ↦ e.isRight).card + 1 := by
    rw [Finset.filter_insert]
    simp only [Sum.isRight_inr, ↓reduceIte]
    exact Finset.card_insert_of_notMem fun h ↦ hj (Finset.mem_filter.mp h).1
  rw [marginalReturn_def, jointHookCapacity_def, jointHookCapacity_def, hL, hR,
    hookCap_succ_right]
  omega

/-- `jointHookCapacity k ℓ lam` is submodular on `Finset (Fin k ⊕ Fin ℓ)`. -/
theorem isSubmodular_jointHookCapacity (k ℓ : ℕ) (lam : YoungDiagram) :
    TauCeti.IsSubmodular (jointHookCapacity k ℓ lam) := by
  rw [isSubmodular_iff_marginalReturn_antitone]
  intro S T hST e he
  have heS : e ∉ S := fun h ↦ he (hST h)
  have hL : (S.filter fun e : Fin k ⊕ Fin ℓ ↦ e.isLeft).card ≤
      (T.filter fun e : Fin k ⊕ Fin ℓ ↦ e.isLeft).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ hST)
  have hR : (S.filter fun e : Fin k ⊕ Fin ℓ ↦ e.isRight).card ≤
      (T.filter fun e : Fin k ⊕ Fin ℓ ↦ e.isRight).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ hST)
  rcases e with i | j
  · rw [marginalReturn_jointHookCapacity_inl lam i he,
      marginalReturn_jointHookCapacity_inl lam i heS]
    have hrow := lam.rowLen_anti _ _ hL
    exact Int.ofNat_le.mpr (by omega)
  · rw [marginalReturn_jointHookCapacity_inr lam j he,
      marginalReturn_jointHookCapacity_inr lam j heS]
    have hcol := lam.colLen_anti _ _ hR
    exact Int.ofNat_le.mpr (by omega)

/-- `jointHookCapacity k ℓ lam` is an integer-valued polymatroid rank function on
`Fin k ⊕ Fin ℓ`. -/
theorem isPolymatroidFn_jointHookCapacity (k ℓ : ℕ) (lam : YoungDiagram) :
    IsPolymatroidFn (jointHookCapacity k ℓ lam) :=
  ⟨jointHookCapacity_empty k ℓ lam, monotone_jointHookCapacity k ℓ lam,
    isSubmodular_jointHookCapacity k ℓ lam⟩

private lemma leftFilter_card_eq_card_image {k ℓ : ℕ} (S : Finset (Fin k ⊕ Fin ℓ)) :
    (S.filter fun e : Fin k ⊕ Fin ℓ ↦ e.isLeft).card =
      ((Finset.univ.filter fun i : Fin k ↦ Sum.inl i ∈ S)).card := by
  refine Finset.card_bij (fun e _ ↦ match e with | Sum.inl i => i | Sum.inr _ => ⟨0, by
    exfalso; simp_all⟩) ?_ ?_ ?_
  · intro e he
    rw [Finset.mem_filter] at he
    rcases e with i | _
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.1⟩
    · simp at he
  · intro e₁ he₁ e₂ he₂ heq
    rw [Finset.mem_filter] at he₁ he₂
    rcases e₁ with i₁ | _ <;> rcases e₂ with i₂ | _
    · simp only at heq; exact congrArg Sum.inl heq
    · simp at he₂
    · simp at he₁
    · simp at he₁
  · intro i hi
    rw [Finset.mem_filter] at hi
    exact ⟨Sum.inl i, Finset.mem_filter.mpr ⟨hi.2, rfl⟩, rfl⟩

private lemma rightFilter_card_eq_card_image {k ℓ : ℕ} (S : Finset (Fin k ⊕ Fin ℓ)) :
    (S.filter fun e : Fin k ⊕ Fin ℓ ↦ e.isRight).card =
      ((Finset.univ.filter fun j : Fin ℓ ↦ Sum.inr j ∈ S)).card := by
  refine Finset.card_bij (fun e _ ↦ match e with | Sum.inr j => j | Sum.inl _ => ⟨0, by
    exfalso; simp_all⟩) ?_ ?_ ?_
  · intro e he
    rw [Finset.mem_filter] at he
    rcases e with _ | j
    · simp at he
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.1⟩
  · intro e₁ he₁ e₂ he₂ heq
    rw [Finset.mem_filter] at he₁ he₂
    rcases e₁ with _ | j₁ <;> rcases e₂ with _ | j₂
    · simp at he₁
    · simp at he₁
    · simp at he₂
    · simp only at heq; exact congrArg Sum.inr heq
  · intro j hj
    rw [Finset.mem_filter] at hj
    exact ⟨Sum.inr j, Finset.mem_filter.mpr ⟨hj.2, rfl⟩, rfl⟩

private lemma sum_finset_split_inl_inr {k ℓ : ℕ} {M : Type*} [AddCommMonoid M]
    (S : Finset (Fin k ⊕ Fin ℓ)) (x : Fin k ⊕ Fin ℓ → M) :
    ∑ e ∈ S, x e =
      ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ Sum.inl i ∈ S), x (Sum.inl i) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin ℓ ↦ Sum.inr j ∈ S), x (Sum.inr j) := by
  have hsplit := Finset.sum_filter_add_sum_filter_not S (fun e ↦ e.isLeft) (f := x)
  rw [← hsplit]
  congr 1
  · refine Finset.sum_bij (fun e _ ↦ match e with | Sum.inl i => i | Sum.inr _ => ⟨0, by
      exfalso; simp_all⟩) ?_ ?_ ?_ ?_
    · intro e he
      rw [Finset.mem_filter] at he
      rcases e with i | _
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.1⟩
      · simp at he
    · intro e₁ he₁ e₂ he₂ heq
      rw [Finset.mem_filter] at he₁ he₂
      rcases e₁ with i₁ | _ <;> rcases e₂ with i₂ | _
      · simp only at heq; exact congrArg Sum.inl heq
      · simp at he₂
      · simp at he₁
      · simp at he₁
    · intro i hi
      rw [Finset.mem_filter] at hi
      exact ⟨Sum.inl i, Finset.mem_filter.mpr ⟨hi.2, rfl⟩, rfl⟩
    · intro e he
      rw [Finset.mem_filter] at he
      rcases e with i | _
      · rfl
      · simp at he
  · refine Finset.sum_bij (fun e _ ↦ match e with | Sum.inr j => j | Sum.inl _ => ⟨0, by
      exfalso; simp_all⟩) ?_ ?_ ?_ ?_
    · intro e he
      rw [Finset.mem_filter] at he
      rcases e with _ | j
      · simp at he
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.1⟩
    · intro e₁ he₁ e₂ he₂ heq
      rw [Finset.mem_filter] at he₁ he₂
      rcases e₁ with _ | j₁ <;> rcases e₂ with _ | j₂
      · simp at he₁
      · simp at he₁
      · simp at he₂
      · simp only at heq; exact congrArg Sum.inr heq
    · intro j hj
      rw [Finset.mem_filter] at hj
      exact ⟨Sum.inr j, Finset.mem_filter.mpr ⟨hj.2, by simp⟩, rfl⟩
    · intro e he
      rw [Finset.mem_filter] at he
      rcases e with _ | j
      · simp at he
      · rfl

private lemma mem_basePolyhedron_jointHookCapacity_inter_intPoints_iff {k ℓ : ℕ}
    {lam : YoungDiagram} (hlam : lam.IsHookPartition k ℓ) {x : Fin k ⊕ Fin ℓ → ℝ} :
    x ∈ basePolyhedron (fun S ↦ (jointHookCapacity k ℓ lam S : ℝ)) ∩ intPoints (Fin k ⊕ Fin ℓ) ↔
      ∃ u : Fin k ⊕ Fin ℓ →₀ ℕ,
        SatisfiesJointHookInequalities k ℓ lam (fun i ↦ u (Sum.inl i)) (fun j ↦ u (Sum.inr j)) ∧
          exponentCast u = x := by
  let f : Finset (Fin k ⊕ Fin ℓ) → ℝ := fun S ↦ (jointHookCapacity k ℓ lam S : ℝ)
  have hf_mono : Monotone f := fun S T hST ↦
    Int.cast_le.mpr (monotone_jointHookCapacity k ℓ lam hST)
  constructor
  · rintro ⟨hxB, hxZ⟩
    have hx_nonneg : ∀ e : Fin k ⊕ Fin ℓ, 0 ≤ x e :=
      (basePolyhedron_subset_polymatroid_of_monotone hf_mono hxB).1
    obtain ⟨z, rfl⟩ := hxZ
    have hz_nonneg : ∀ e : Fin k ⊕ Fin ℓ, 0 ≤ z e := fun e ↦ by
      have := hx_nonneg e
      simpa using this
    let u : Fin k ⊕ Fin ℓ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun e ↦ (z e).toNat
    have hu_cast : exponentCast u = fun e ↦ (z e : ℝ) := by
      ext e
      change (((z e).toNat : ℕ) : ℝ) = (z e : ℝ)
      exact_mod_cast Int.toNat_of_nonneg (hz_nonneg e)
    refine ⟨u, ?_, hu_cast⟩
    rw [satisfiesJointHookInequalities_iff]
    rw [mem_basePolyhedron_iff, mem_extendedPolymatroid_iff] at hxB
    refine ⟨fun I J ↦ ?_, ?_⟩
    · let S : Finset (Fin k ⊕ Fin ℓ) := I.image Sum.inl ∪ J.image Sum.inr
      have hSI : (Finset.univ.filter fun i : Fin k ↦ Sum.inl i ∈ S) = I := by
        ext i; simp [S]
      have hSJ : (Finset.univ.filter fun j : Fin ℓ ↦ Sum.inr j ∈ S) = J := by
        ext j; simp [S]
      have hz_eq : ∀ e, ((Pi.intCastAddMonoidHom (Fin k ⊕ Fin ℓ) z e : ℝ)) = (u e : ℝ) :=
        fun e ↦ by
          simpa using (congrFun hu_cast e).symm
      have hsumS : ∑ e ∈ S, ((Pi.intCastAddMonoidHom (Fin k ⊕ Fin ℓ) z e : ℝ)) =
          ((∑ i ∈ I, u (Sum.inl i) + ∑ j ∈ J, u (Sum.inr j) : ℕ) : ℝ) := by
        rw [sum_finset_split_inl_inr, hSI, hSJ]
        simp only [hz_eq, Nat.cast_add, Nat.cast_sum]
      have hcapS : (jointHookCapacity k ℓ lam S : ℝ) = (hookCap lam I.card J.card : ℝ) := by
        rw [jointHookCapacity_def, leftFilter_card_eq_card_image, rightFilter_card_eq_card_image,
          hSI, hSJ, Int.cast_natCast]
      have hle := hxB.1 S
      rw [hsumS, hcapS] at hle
      exact_mod_cast hle
    · have htot := hxB.2
      rw [Fintype.sum_sum_type, jointHookCapacity_univ, hookCap_eq_card_of_isHookPartition hlam,
        Int.cast_natCast] at htot
      have hz_eq : ∀ e, ((Pi.intCastAddMonoidHom (Fin k ⊕ Fin ℓ) z e : ℝ)) = (u e : ℝ) :=
        fun e ↦ by
          simpa using (congrFun hu_cast e).symm
      simp only [hz_eq] at htot
      exact_mod_cast htot
  · rintro ⟨u, hu, rfl⟩
    rw [satisfiesJointHookInequalities_iff] at hu
    refine ⟨?_, ?_⟩
    · rw [mem_basePolyhedron_iff, mem_extendedPolymatroid_iff]
      refine ⟨fun S ↦ ?_, ?_⟩
      · rw [sum_finset_split_inl_inr]
        rw [jointHookCapacity_def, leftFilter_card_eq_card_image, rightFilter_card_eq_card_image]
        simp only [exponentCast_apply, Int.cast_natCast]
        exact_mod_cast hu.1 _ _
      · rw [jointHookCapacity_univ, hookCap_eq_card_of_isHookPartition hlam, Int.cast_natCast,
          Fintype.sum_sum_type]
        simp only [exponentCast_apply]
        exact_mod_cast hu.2
    · exact ⟨fun e ↦ (u e : ℤ), by ext e; simp⟩

end JointHookPolymatroid

/-! ### Main Theorem (`Theorem 2.3`) and Consequences -/

section MainTheorem

/-- The exponent support of `superSchurPoly k ℓ R lam` (for a `(k, ℓ)`-hook partition `lam` over
a characteristic-zero semiring `R`) coincides with the integer points of the polymatroid base
polyhedron of `jointHookCapacity k ℓ lam`. -/
theorem exponentSupport_superSchurPoly_eq_basePolyhedron_inter_intPoints (k ℓ : ℕ) (R : Type*)
    [CommSemiring R] [CharZero R] {lam : YoungDiagram} (hlam : lam.IsHookPartition k ℓ) :
    (superSchurPoly k ℓ R lam).exponentSupport =
      basePolyhedron (fun S ↦ (jointHookCapacity k ℓ lam S : ℝ)) ∩ intPoints (Fin k ⊕ Fin ℓ) := by
  ext x
  rw [mem_basePolyhedron_jointHookCapacity_inter_intPoints_iff hlam,
    MvPolynomial.mem_exponentSupport_iff]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u, (mem_support_superSchurPoly_iff_satisfiesJointHookInequalities hlam).mp hu, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u, (mem_support_superSchurPoly_iff_satisfiesJointHookInequalities hlam).mpr hu, rfl⟩

/-- The Newton polytope of `superSchurPoly k ℓ R lam` equals the polymatroid base polyhedron of
`jointHookCapacity k ℓ lam`. -/
theorem newtonPolytope_superSchurPoly_eq_basePolyhedron (k ℓ : ℕ) (R : Type*) [CommSemiring R]
    [CharZero R] {lam : YoungDiagram} (hlam : lam.IsHookPartition k ℓ) :
    (superSchurPoly k ℓ R lam).newtonPolytope =
      basePolyhedron (fun S ↦ (jointHookCapacity k ℓ lam S : ℝ)) := by
  rw [MvPolynomial.newtonPolytope_def,
    exponentSupport_superSchurPoly_eq_basePolyhedron_inter_intPoints k ℓ R hlam, ← integerHull_def]
  exact integerHull_basePolyhedron_eq (isSubmodular_jointHookCapacity k ℓ lam)

/-- **Main Theorem (`Theorem 2.3`)**: For every `k, ℓ : ℕ`, every `(k, ℓ)`-hook
partition `lam`, and every characteristic-zero commutative semiring `R`, the supersymmetric Schur
polynomial `superSchurPoly k ℓ R lam` has a saturated Newton polytope. -/
theorem hasSaturatedNewtonPolytope_superSchurPoly (k ℓ : ℕ) (R : Type*) [CommSemiring R]
    [CharZero R] {lam : YoungDiagram} (hlam : lam.IsHookPartition k ℓ) :
    HasSaturatedNewtonPolytope (superSchurPoly k ℓ R lam) := by
  rw [hasSaturatedNewtonPolytope_iff, newtonPolytope_superSchurPoly_eq_basePolyhedron k ℓ R hlam,
    exponentSupport_superSchurPoly_eq_basePolyhedron_inter_intPoints k ℓ R hlam]

/-- Unconditional form of `Theorem 2.3`: for every `lam : YoungDiagram` (when `lam` is outside
`H(k, ℓ)`, `superSchurPoly k ℓ R lam = 0`), `superSchurPoly k ℓ R lam` has a saturated Newton
polytope. -/
theorem hasSaturatedNewtonPolytope_superSchurPoly_all (k ℓ : ℕ) (R : Type*) [CommSemiring R]
    [CharZero R] (lam : YoungDiagram) :
    HasSaturatedNewtonPolytope (superSchurPoly k ℓ R lam) := by
  by_cases hlam : lam.IsHookPartition k ℓ
  · exact hasSaturatedNewtonPolytope_superSchurPoly k ℓ R hlam
  · rw [superSchurPoly_eq_zero_of_not_isHookPartition k ℓ R hlam, hasSaturatedNewtonPolytope_iff]
    simp

/-- Every point in the base polyhedron of `jointHookCapacity k ℓ lam` (hence in
`Newton(S_λ)`) lies in `hookPolyhedron k ℓ lam`. -/
theorem basePolyhedron_jointHookCapacity_subset_hookPolyhedron {k ℓ : ℕ} {lam : YoungDiagram}
    (hlam : lam.IsHookPartition k ℓ) :
    basePolyhedron (fun S ↦ (jointHookCapacity k ℓ lam S : ℝ)) ⊆ hookPolyhedron k ℓ lam := by
  let f : Finset (Fin k ⊕ Fin ℓ) → ℝ := fun S ↦ (jointHookCapacity k ℓ lam S : ℝ)
  have hf_mono : Monotone f := fun S T hST ↦
    Int.cast_le.mpr (monotone_jointHookCapacity k ℓ lam hST)
  intro x hx
  have hx_nonneg : ∀ c : Fin k ⊕ Fin ℓ, 0 ≤ x c :=
    (basePolyhedron_subset_polymatroid_of_monotone hf_mono hx).1
  rw [mem_basePolyhedron_iff, mem_extendedPolymatroid_iff] at hx
  rw [mem_hookPolyhedron_iff]
  refine ⟨fun r ↦ ?_, fun s ↦ ?_, ?_, hx_nonneg⟩
  · let I : Finset (Fin k) := Finset.univ.filter (· ≤ r)
    let S : Finset (Fin k ⊕ Fin ℓ) := I.image Sum.inl
    have hL : (S.filter fun e : Fin k ⊕ Fin ℓ ↦ e.isLeft).card = r.1 + 1 := by
      have hS : (S.filter fun e : Fin k ⊕ Fin ℓ ↦ e.isLeft) = S :=
        Finset.filter_true_of_mem fun e he ↦ by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he; rfl
      rw [hS, Finset.card_image_of_injective _ Sum.inl_injective]
      have hI : I = Finset.Iic r := by ext; simp [I]
      rw [hI, Fin.card_Iic]
    have hR : (S.filter fun e : Fin k ⊕ Fin ℓ ↦ e.isRight).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e he
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
      simp
    have hsum : ∑ e ∈ S, x e = ∑ i ∈ I, x (Sum.inl i) :=
      Finset.sum_image fun _ _ _ _ h ↦ Sum.inl_injective h
    have hle := hx.1 S
    rw [jointHookCapacity_def, hL, hR, hookCap_zero_right, Int.cast_natCast, hsum] at hle
    exact hle
  · let J : Finset (Fin ℓ) := Finset.univ.filter (· ≤ s)
    let S : Finset (Fin k ⊕ Fin ℓ) := J.image Sum.inr
    have hL : (S.filter fun e : Fin k ⊕ Fin ℓ ↦ e.isLeft).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e he
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he
      simp
    have hR : (S.filter fun e : Fin k ⊕ Fin ℓ ↦ e.isRight).card = s.1 + 1 := by
      have hS : (S.filter fun e : Fin k ⊕ Fin ℓ ↦ e.isRight) = S :=
        Finset.filter_true_of_mem fun e he ↦ by
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he; rfl
      rw [hS, Finset.card_image_of_injective _ Sum.inr_injective]
      have hJ : J = Finset.Iic s := by ext; simp [J]
      rw [hJ, Fin.card_Iic]
    have hsum : ∑ e ∈ S, x e = ∑ j ∈ J, x (Sum.inr j) :=
      Finset.sum_image fun _ _ _ _ h ↦ Sum.inr_injective h
    have hle := hx.1 S
    rw [jointHookCapacity_def, hL, hR, hookCap_zero_left, Int.cast_natCast, hsum] at hle
    exact hle
  · have htot := hx.2
    rw [jointHookCapacity_univ, hookCap_eq_card_of_isHookPartition hlam, Int.cast_natCast,
      Fintype.sum_sum_type] at htot
    exact htot

/-- For every `(k, ℓ)`-hook partition `lam`, `(superSchurPoly k ℓ R lam).newtonPolytope` is a
subset of `hookPolyhedron k ℓ lam`. -/
theorem newtonPolytope_superSchurPoly_subset_hookPolyhedron (k ℓ : ℕ) (R : Type*)
    [CommSemiring R] [CharZero R] {lam : YoungDiagram} (hlam : lam.IsHookPartition k ℓ) :
    (superSchurPoly k ℓ R lam).newtonPolytope ⊆ hookPolyhedron k ℓ lam := by
  rw [newtonPolytope_superSchurPoly_eq_basePolyhedron k ℓ R hlam]
  exact basePolyhedron_jointHookCapacity_subset_hookPolyhedron hlam

/-- **Repaired `Remark 2.1` (LP attainment over `Newton(S_λ)`)**: For every `(k, ℓ)`-hook partition
`lam` and every objective `c : Fin k ⊕ Fin ℓ → ℝ`, the linear functional `x ↦ c ⬝ᵥ x` attains
its maximum over `(superSchurPoly k ℓ R lam).newtonPolytope` at `exponentCast u` for a genuine
monomial exponent `u ∈ (superSchurPoly k ℓ R lam).support`. -/
theorem exists_mem_support_isMaxOn_newtonPolytope_superSchurPoly (k ℓ : ℕ) (R : Type*)
    [CommSemiring R] [CharZero R] {lam : YoungDiagram} (hlam : lam.IsHookPartition k ℓ)
    (c : Fin k ⊕ Fin ℓ → ℝ) :
    ∃ u ∈ (superSchurPoly k ℓ R lam).support,
      IsMaxOn (fun x ↦ c ⬝ᵥ x) (superSchurPoly k ℓ R lam).newtonPolytope (exponentCast u) := by
  have hne_supp : (superSchurPoly k ℓ R lam).exponentSupport.Nonempty := by
    let T := SuperYoungTableau.canonical k ℓ lam hlam
    exact ⟨exponentCast (superWeight T), MvPolynomial.mem_exponentSupport_iff.mpr
      ⟨superWeight T, mem_support_superSchurPoly_iff.mpr ⟨T, rfl⟩, rfl⟩⟩
  have hne_base : (basePolyhedron (fun S ↦ (jointHookCapacity k ℓ lam S : ℝ))).Nonempty := by
    obtain ⟨x, hx⟩ := hne_supp
    rw [exponentSupport_superSchurPoly_eq_basePolyhedron_inter_intPoints k ℓ R hlam] at hx
    exact ⟨x, hx.1⟩
  obtain ⟨z, ⟨hzB, hzInt⟩, hzMax⟩ :=
    exists_mem_intPoints_isMaxOn_basePolyhedron (isSubmodular_jointHookCapacity k ℓ lam)
      hne_base c
  have hzExp : z ∈ (superSchurPoly k ℓ R lam).exponentSupport := by
    rw [exponentSupport_superSchurPoly_eq_basePolyhedron_inter_intPoints k ℓ R hlam]
    exact ⟨hzB, hzInt⟩
  obtain ⟨u, hu, rfl⟩ := MvPolynomial.mem_exponentSupport_iff.mp hzExp
  refine ⟨u, hu, ?_⟩
  rw [newtonPolytope_superSchurPoly_eq_basePolyhedron k ℓ R hlam]
  simpa [dotProduct] using hzMax

/-- Extreme-point strengthening of repaired `Remark 2.1`: the linear maximum over
`(superSchurPoly k ℓ R lam).newtonPolytope` is attained at an extreme point whose coordinates come
from a genuine monomial exponent `u ∈ (superSchurPoly k ℓ R lam).support`. -/
theorem exists_mem_extremePoints_support_isMaxOn_newtonPolytope_superSchurPoly (k ℓ : ℕ)
    (R : Type*) [CommSemiring R] [CharZero R] {lam : YoungDiagram}
    (hlam : lam.IsHookPartition k ℓ) (c : Fin k ⊕ Fin ℓ → ℝ) :
    ∃ u ∈ (superSchurPoly k ℓ R lam).support,
      exponentCast u ∈ Set.extremePoints ℝ (superSchurPoly k ℓ R lam).newtonPolytope ∧
        IsMaxOn (fun x ↦ c ⬝ᵥ x) (superSchurPoly k ℓ R lam).newtonPolytope (exponentCast u) := by
  have hne_supp : (superSchurPoly k ℓ R lam).exponentSupport.Nonempty := by
    let T := SuperYoungTableau.canonical k ℓ lam hlam
    exact ⟨exponentCast (superWeight T), MvPolynomial.mem_exponentSupport_iff.mpr
      ⟨superWeight T, mem_support_superSchurPoly_iff.mpr ⟨T, rfl⟩, rfl⟩⟩
  have hne_base : (basePolyhedron (fun S ↦ (jointHookCapacity k ℓ lam S : ℝ))).Nonempty := by
    obtain ⟨x, hx⟩ := hne_supp
    rw [exponentSupport_superSchurPoly_eq_basePolyhedron_inter_intPoints k ℓ R hlam] at hx
    exact ⟨x, hx.1⟩
  obtain ⟨z, hzExt, hzMax⟩ := exists_mem_extremePoints_isMaxOn_basePolyhedron hne_base c
  have hzInt : z ∈ intPoints (Fin k ⊕ Fin ℓ) :=
    extremePoints_basePolyhedron_subset_intPoints (isSubmodular_jointHookCapacity k ℓ lam) hzExt
  have hzExp : z ∈ (superSchurPoly k ℓ R lam).exponentSupport := by
    rw [exponentSupport_superSchurPoly_eq_basePolyhedron_inter_intPoints k ℓ R hlam]
    exact ⟨extremePoints_subset hzExt, hzInt⟩
  obtain ⟨u, hu, rfl⟩ := MvPolynomial.mem_exponentSupport_iff.mp hzExp
  refine ⟨u, hu, ?_, ?_⟩
  · rwa [newtonPolytope_superSchurPoly_eq_basePolyhedron k ℓ R hlam]
  · rw [newtonPolytope_superSchurPoly_eq_basePolyhedron k ℓ R hlam]
    simpa [dotProduct] using hzMax

end MainTheorem

/-! ### Rado's Permutahedron Theorem (`\eqref{eq:snp_schur}`) and Schur-Product Expansion -/

section RadoAndExpansion

/-- The Schur permutahedron capacity `I ↦ ∑ i < |I|, lam.rowLen i` on `Finset (Fin k)`. -/
def schurCapacity (k : ℕ) (lam : YoungDiagram) (I : Finset (Fin k)) : ℤ :=
  ((∑ i ∈ Finset.range I.card, lam.rowLen i : ℕ) : ℤ)

/-- Definitional unfolding of `schurCapacity`. -/
theorem schurCapacity_def (k : ℕ) (lam : YoungDiagram) (I : Finset (Fin k)) :
    schurCapacity k lam I = ((∑ i ∈ Finset.range I.card, lam.rowLen i : ℕ) : ℤ) := by
  rfl

/-- `schurCapacity k lam` is an integer-valued polymatroid rank function on `Fin k`. -/
theorem isPolymatroidFn_schurCapacity (k : ℕ) (lam : YoungDiagram) :
    IsPolymatroidFn (schurCapacity k lam) := by
  have h0 : schurCapacity k lam ∅ = 0 := by simp [schurCapacity_def]
  have hmono : Monotone (schurCapacity k lam) := fun I J hIJ ↦ by
    rw [schurCapacity_def, schurCapacity_def]
    exact Int.ofNat_le.mpr
      (Finset.sum_le_sum_of_subset (Finset.range_mono (Finset.card_le_card hIJ)))
  have hsub : TauCeti.IsSubmodular (schurCapacity k lam) := by
    rw [isSubmodular_iff_marginalReturn_antitone]
    intro S T hST e he
    have heS : e ∉ S := fun h ↦ he (hST h)
    have hT : marginalReturn (schurCapacity k lam) e T = (lam.rowLen T.card : ℤ) := by
      rw [marginalReturn_def, schurCapacity_def, schurCapacity_def, Finset.card_insert_of_notMem he,
        Finset.sum_range_succ]
      omega
    have hS : marginalReturn (schurCapacity k lam) e S = (lam.rowLen S.card : ℤ) := by
      rw [marginalReturn_def, schurCapacity_def, schurCapacity_def,
        Finset.card_insert_of_notMem heS, Finset.sum_range_succ]
      omega
    rw [hT, hS]
    exact Int.ofNat_le.mpr (lam.rowLen_anti _ _ (Finset.card_le_card hST))
  exact ⟨h0, hmono, hsub⟩

/-- The permutahedron `Π(μ) ⊆ ℝ^k` defined in `SuperSchur.tex` (`L99–101`): nonnegative vectors
`α : Fin k → ℝ` summing to `μ.card` whose initial prefix sums `α₀ + ... + α_r` (`r + 1 < k`)
are bounded by `μ₀ + ... + μ_r`. -/
def paperPermutahedron (k : ℕ) (μ : YoungDiagram) : Set (Fin k → ℝ) :=
  {α : Fin k → ℝ |
    (∀ i : Fin k, 0 ≤ α i) ∧
    (∑ i : Fin k, α i = (μ.card : ℝ)) ∧
    ∀ r : Fin k, r.1 + 1 < k →
      ∑ i ∈ Finset.univ.filter (· ≤ r), α i ≤
        ((∑ i ∈ Finset.range (r.1 + 1), μ.rowLen i : ℕ) : ℝ)}

/-- Definitional unfolding of `paperPermutahedron`. -/
theorem paperPermutahedron_def (k : ℕ) (μ : YoungDiagram) :
    paperPermutahedron k μ =
      {α : Fin k → ℝ |
        (∀ i : Fin k, 0 ≤ α i) ∧
        (∑ i : Fin k, α i = (μ.card : ℝ)) ∧
        ∀ r : Fin k, r.1 + 1 < k →
          ∑ i ∈ Finset.univ.filter (· ≤ r), α i ≤
            ((∑ i ∈ Finset.range (r.1 + 1), μ.rowLen i : ℕ) : ℝ)} := by
  rfl

/-- Membership characterization for `paperPermutahedron`. -/
@[simp, grind =]
theorem mem_paperPermutahedron_iff {k : ℕ} {μ : YoungDiagram} {α : Fin k → ℝ} :
    α ∈ paperPermutahedron k μ ↔
      (∀ i : Fin k, 0 ≤ α i) ∧
      (∑ i : Fin k, α i = (μ.card : ℝ)) ∧
      ∀ r : Fin k, r.1 + 1 < k →
        ∑ i ∈ Finset.univ.filter (· ≤ r), α i ≤
          ((∑ i ∈ Finset.range (r.1 + 1), μ.rowLen i : ℕ) : ℝ) := by
  exact Iff.rfl

/-- The `S_k`-permutation orbit of `(lam.rowLen 0, ..., lam.rowLen (k - 1))` in `Fin k → ℝ`. -/
def permOrbit (k : ℕ) (lam : YoungDiagram) : Set (Fin k → ℝ) :=
  {x : Fin k → ℝ | ∃ π : Equiv.Perm (Fin k), ∀ i : Fin k, x i = (lam.rowLen (π i) : ℝ)}

/-- Definitional unfolding of `permOrbit`. -/
theorem permOrbit_def (k : ℕ) (lam : YoungDiagram) :
    permOrbit k lam =
      {x : Fin k → ℝ | ∃ π : Equiv.Perm (Fin k), ∀ i : Fin k, x i = (lam.rowLen (π i) : ℝ)} := by
  rfl

/-- Membership characterization for `permOrbit`. -/
@[simp, grind =]
theorem mem_permOrbit_iff {k : ℕ} {lam : YoungDiagram} {x : Fin k → ℝ} :
    x ∈ permOrbit k lam ↔
      ∃ π : Equiv.Perm (Fin k), ∀ i : Fin k, x i = (lam.rowLen (π i) : ℝ) := by
  exact Iff.rfl

private lemma card_filter_lt_fin (k s : ℕ) (hs : s ≤ k) :
    (Finset.univ.filter fun i : Fin k ↦ i.1 < s).card = s := by
  have hbij : (Finset.univ.filter fun i : Fin k ↦ i.1 < s).card = (Finset.range s).card :=
    Finset.card_bij (fun i _ ↦ i.1) (fun _ h ↦ Finset.mem_range.mpr (Finset.mem_filter.mp h).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun m hm ↦ ⟨⟨m, lt_of_lt_of_le (Finset.mem_range.mp hm) hs⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
  simpa using hbij

private lemma sum_filter_lt_fin_nat (k s : ℕ) (hs : s ≤ k) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < s), f i.1 = ∑ i ∈ Finset.range s, f i :=
  Finset.sum_bij (fun i _ ↦ i.1) (fun _ h ↦ Finset.mem_range.mpr (Finset.mem_filter.mp h).2)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun m hm ↦ ⟨⟨m, lt_of_lt_of_le (Finset.mem_range.mp hm) hs⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
    (fun _ _ ↦ rfl)

private lemma filter_le_eq_filter_lt_succ {k : ℕ} (r : Fin k) :
    Finset.univ.filter (· ≤ r) = Finset.univ.filter fun i : Fin k ↦ i.1 < r.1 + 1 := by
  ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val]; omega

private lemma sum_sdiff_filter_lt_le {k : ℕ} (s : ℕ) {y : Fin k → ℝ} (hy : Antitone y)
    (A B : Finset (Fin k)) (hcard : A.card = B.card)
    (hA : ∀ i ∈ A, i.1 < s) (hB : ∀ j ∈ B, s ≤ j.1) : ∑ j ∈ B, y j ≤ ∑ i ∈ A, y i := by
  by_cases hBne : B.Nonempty
  · obtain ⟨j₁, hj₁⟩ := hBne
    let m : Fin k := ⟨s, lt_of_le_of_lt (hB j₁ hj₁) j₁.2⟩
    calc ∑ j ∈ B, y j ≤ ∑ _ ∈ B, y m :=
          Finset.sum_le_sum fun j hj ↦ hy (Fin.le_iff_val_le_val.mpr (hB j hj))
      _ = (B.card : ℝ) * y m := by simp [Finset.sum_const, nsmul_eq_mul]
      _ = (A.card : ℝ) * y m := by rw [hcard]
      _ = ∑ _ ∈ A, y m := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ A, y i :=
          Finset.sum_le_sum fun i hi ↦ hy (Fin.le_iff_val_le_val.mpr (Nat.le_of_lt (hA i hi)))
  · rw [Finset.not_nonempty_iff_eq_empty] at hBne; subst hBne
    rw [Finset.card_empty, Finset.card_eq_zero] at hcard; subst hcard; simp

private lemma sum_sub_sum_eq_sum_sdiff {E : Type*} [DecidableEq E] (P I : Finset E) (y : E → ℝ) :
    ∑ i ∈ P, y i - ∑ i ∈ I, y i = ∑ i ∈ P \ I, y i - ∑ j ∈ I \ P, y j := by
  have hP := Finset.sum_sdiff (Finset.inter_subset_left : P ∩ I ⊆ P) (f := y)
  have hI := Finset.sum_sdiff (Finset.inter_subset_right : P ∩ I ⊆ I) (f := y)
  rw [show P \ (P ∩ I) = P \ I by ext x; simp] at hP
  rw [show I \ (P ∩ I) = I \ P by ext x; simp] at hI
  linarith

private lemma card_sdiff_eq_of_card_eq {E : Type*} [DecidableEq E]
    {P I : Finset E} (hcard : P.card = I.card) : (P \ I).card = (I \ P).card := by
  have h1 := Finset.card_sdiff_add_card_inter P I
  have h2 := Finset.card_sdiff_add_card_inter I P
  rw [Finset.inter_comm I P] at h2; omega

private lemma sum_le_sum_prefix_of_antitone {k : ℕ} {y : Fin k → ℝ} (hy : Antitone y)
    (I : Finset (Fin k)) :
    ∑ i ∈ I, y i ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < I.card), y i := by
  let P : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦ i.1 < I.card
  have hsdiff : (P \ I).card = (I \ P).card :=
    card_sdiff_eq_of_card_eq (card_filter_lt_fin k I.card (by simpa using I.card_le_univ))
  have hle : ∑ j ∈ I \ P, y j ≤ ∑ i ∈ P \ I, y i :=
    sum_sdiff_filter_lt_le I.card hy (P \ I) (I \ P) hsdiff
      (fun _ hi ↦ (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2)
      (fun _ hj ↦ by simpa [P] using (Finset.mem_sdiff.mp hj).2)
  have hsub := sum_sub_sum_eq_sum_sdiff P I y
  linarith

private lemma prefix_sub_sum_ge_of_erase {k : ℕ} {y : Fin k → ℝ} (hy : Antitone y)
    (I : Finset (Fin k)) {p₀ j₀ : Fin k} (hp₀_lt : p₀.1 < I.card) (hp₀_not : p₀ ∉ I)
    (hj₀_ge : I.card ≤ j₀.1) (hj₀_mem : j₀ ∈ I) :
    ∑ i ∈ I, y i + (y p₀ - y j₀) ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < I.card), y i := by
  let P : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦ i.1 < I.card
  have hsdiff : (P \ I).card = (I \ P).card :=
    card_sdiff_eq_of_card_eq (card_filter_lt_fin k I.card (by simpa using I.card_le_univ))
  have hp₀_mem : p₀ ∈ P \ I :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₀_lt⟩, hp₀_not⟩
  have hj₀_sdiff : j₀ ∈ I \ P := Finset.mem_sdiff.mpr ⟨hj₀_mem, by simpa [P] using hj₀_ge⟩
  let A : Finset (Fin k) := (P \ I).erase p₀
  let B : Finset (Fin k) := (I \ P).erase j₀
  have hAB_card : A.card = B.card := by
    rw [Finset.card_erase_of_mem hp₀_mem, Finset.card_erase_of_mem hj₀_sdiff, hsdiff]
  have hAB_sum : ∑ j ∈ B, y j ≤ ∑ i ∈ A, y i :=
    sum_sdiff_filter_lt_le I.card hy A B hAB_card
      (fun _ hi ↦ (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hi)).1).2)
      (fun _ hj ↦ by simpa [P] using (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hj)).2)
  have hsumP := (Finset.add_sum_erase (P \ I) y hp₀_mem).symm
  have hsumI := (Finset.add_sum_erase (I \ P) y hj₀_sdiff).symm
  have hsub := sum_sub_sum_eq_sum_sdiff P I y
  linarith

private lemma sum_add_gap_le_sum_prefix_of_notMem {k : ℕ} {y : Fin k → ℝ} (hy : Antitone y)
    {I : Finset (Fin k)} {p₀ : Fin k} (hp₀_lt : p₀.1 < I.card) (hp₀_not : p₀ ∉ I) :
    ∃ hs : I.card < k, ∑ i ∈ I, y i + (y p₀ - y ⟨I.card, hs⟩) ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < I.card), y i := by
  let P : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦ i.1 < I.card
  have hsdiff : (P \ I).card = (I \ P).card :=
    card_sdiff_eq_of_card_eq (card_filter_lt_fin k I.card (by simpa using I.card_le_univ))
  have hIne : (I \ P).Nonempty := by
    rw [← Finset.card_pos, ← hsdiff, Finset.card_pos]
    exact ⟨p₀, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₀_lt⟩, hp₀_not⟩⟩
  obtain ⟨j₀, hj₀_mem⟩ := hIne
  have hj₀_ge : I.card ≤ j₀.1 := by simpa [P] using (Finset.mem_sdiff.mp hj₀_mem).2
  have hs : I.card < k := lt_of_le_of_lt hj₀_ge j₀.2
  have hle := prefix_sub_sum_ge_of_erase hy I hp₀_lt hp₀_not hj₀_ge (Finset.mem_sdiff.mp hj₀_mem).1
  have hj₀_le : y j₀ ≤ y ⟨I.card, hs⟩ := hy (Fin.le_iff_val_le_val.mpr hj₀_ge)
  exact ⟨hs, by linarith⟩

private lemma sum_add_gap_le_sum_prefix_of_mem_ge {k : ℕ} {y : Fin k → ℝ} (hy : Antitone y)
    {I : Finset (Fin k)} (hs_pos : 0 < I.card) {j₀ : Fin k} (hj₀_ge : I.card ≤ j₀.1)
    (hj₀_mem : j₀ ∈ I) :
    ∑ i ∈ I, y i +
        (y ⟨I.card - 1, Nat.lt_of_lt_of_le (Nat.pred_lt hs_pos.ne')
          (by simpa using I.card_le_univ)⟩ - y j₀) ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < I.card), y i := by
  let P : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦ i.1 < I.card
  have hsdiff : (P \ I).card = (I \ P).card :=
    card_sdiff_eq_of_card_eq (card_filter_lt_fin k I.card (by simpa using I.card_le_univ))
  have hPne : (P \ I).Nonempty := by
    rw [← Finset.card_pos, hsdiff, Finset.card_pos]
    exact ⟨j₀, Finset.mem_sdiff.mpr ⟨hj₀_mem, by simpa [P] using hj₀_ge⟩⟩
  obtain ⟨p₀, hp₀_mem⟩ := hPne
  have hp₀_lt : p₀.1 < I.card := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp₀_mem).1).2
  have hle := prefix_sub_sum_ge_of_erase hy I hp₀_lt (Finset.mem_sdiff.mp hp₀_mem).2 hj₀_ge hj₀_mem
  have hp₀_ge : y ⟨I.card - 1, by omega⟩ ≤ y p₀ :=
    hy (Fin.le_iff_val_le_val.mpr (by simp; omega))
  linarith

/-- For an antitone vector `x : Fin k → ℝ` and `lam.colLen 0 ≤ k`, membership in the paper's
permutahedron `paperPermutahedron k lam` coincides with membership in the base polyhedron of
`schurCapacity k lam`. -/
theorem mem_paperPermutahedron_iff_mem_basePolyhedron_of_antitone
    {k : ℕ} {lam : YoungDiagram} (hlam : lam.colLen 0 ≤ k) {x : Fin k → ℝ} (hx : Antitone x) :
    x ∈ paperPermutahedron k lam ↔ x ∈ basePolyhedron (fun I ↦ (schurCapacity k lam I : ℝ)) := by
  have hcard : ∑ i ∈ Finset.range k, lam.rowLen i = lam.card :=
    (YoungDiagram.card_eq_sum_range_rowLen lam hlam).symm
  constructor
  · rintro ⟨_, hxtot, hxpre⟩
    rw [mem_basePolyhedron_iff, mem_extendedPolymatroid_iff]
    refine ⟨fun I ↦ ?_, ?_⟩
    · by_cases hI : I.Nonempty
      · have hpos : 0 < I.card := Finset.card_pos.mpr hI
        have hI_le : I.card ≤ k := by simpa using I.card_le_univ
        rcases lt_or_eq_of_le hI_le with hlt | heq
        · let r : Fin k := ⟨I.card - 1, by omega⟩
          have hr1 : r.1 + 1 < k := by simp [r]; omega
          have hpre := hxpre r hr1
          rw [filter_le_eq_filter_lt_succ] at hpre
          have hr_eq : r.1 + 1 = I.card := by simp [r]; omega
          simp only [hr_eq] at hpre
          have hle := (sum_le_sum_prefix_of_antitone hx I).trans hpre
          simpa [schurCapacity_def] using hle
        · have hfilt : (Finset.univ.filter fun i : Fin k ↦ i.1 < I.card) = Finset.univ :=
            Finset.filter_true_of_mem fun i _ ↦ heq.symm ▸ i.2
          have hle := sum_le_sum_prefix_of_antitone hx I
          rw [hfilt, hxtot] at hle
          simpa [schurCapacity_def, heq, hcard] using hle
      · rw [Finset.not_nonempty_iff_eq_empty] at hI
        subst hI
        simp [schurCapacity_def]
    · simp only [schurCapacity_def, Finset.card_univ, Fintype.card_fin, hcard, Int.cast_natCast]
      exact hxtot
  · intro hxB
    have hx_nonneg : ∀ i : Fin k, 0 ≤ x i :=
      (basePolyhedron_subset_polymatroid_of_monotone
        (fun I J hIJ ↦ Int.cast_le.mpr ((isPolymatroidFn_schurCapacity k lam).monotone hIJ))
        hxB).1
    rw [mem_basePolyhedron_iff, mem_extendedPolymatroid_iff] at hxB
    refine ⟨hx_nonneg, ?_, fun r hr ↦ ?_⟩
    · have htot := hxB.2
      simp only [schurCapacity_def, Finset.card_univ, Fintype.card_fin, hcard,
        Int.cast_natCast] at htot
      exact htot
    · let I : Finset (Fin k) := Finset.univ.filter (· ≤ r)
      have hI_card : I.card = r.1 + 1 := by
        rw [show I = Finset.univ.filter fun i : Fin k ↦ i.1 < r.1 + 1 from
          filter_le_eq_filter_lt_succ r]
        exact card_filter_lt_fin k (r.1 + 1) (by omega)
      have hle := hxB.1 I
      simpa only [schurCapacity_def, hI_card, Int.cast_natCast] using hle

private lemma comp_perm_mem_basePolyhedron_schurCapacity_of_mem (k : ℕ) (lam : YoungDiagram)
    (π : Equiv.Perm (Fin k)) {x : Fin k → ℝ}
    (hx : x ∈ basePolyhedron (fun I ↦ (schurCapacity k lam I : ℝ))) :
    (x ∘ π) ∈ basePolyhedron (fun I ↦ (schurCapacity k lam I : ℝ)) := by
  rw [mem_basePolyhedron_iff, mem_extendedPolymatroid_iff] at hx ⊢
  refine ⟨fun I ↦ ?_, ?_⟩
  · have hsum : ∑ i ∈ I, x (π i) = ∑ j ∈ I.image π, x j :=
      (Finset.sum_image fun a _ b _ h ↦ π.injective h).symm
    have hcap : schurCapacity k lam (I.image π) = schurCapacity k lam I := by
      simp only [schurCapacity_def, Finset.card_image_of_injective I π.injective]
    change ∑ i ∈ I, x (π i) ≤ (schurCapacity k lam I : ℝ)
    rw [hsum, ← hcap]
    exact hx.1 (I.image π)
  · change ∑ i : Fin k, x (π i) = _
    rw [Equiv.sum_comp π x]
    exact hx.2

private lemma comp_perm_mem_extremePoints_basePolyhedron_schurCapacity_of_mem (k : ℕ)
    (lam : YoungDiagram) (π : Equiv.Perm (Fin k)) {x : Fin k → ℝ}
    (hx : x ∈ Set.extremePoints ℝ (basePolyhedron (fun I ↦ (schurCapacity k lam I : ℝ)))) :
    (x ∘ π) ∈ Set.extremePoints ℝ (basePolyhedron (fun I ↦ (schurCapacity k lam I : ℝ))) := by
  rw [mem_extremePoints_basePolyhedron_iff] at hx ⊢
  refine ⟨comp_perm_mem_basePolyhedron_schurCapacity_of_mem k lam π hx.1, fun w hw ↦ ?_⟩
  have hw0 : w ∘ π.symm = 0 := by
    refine hx.2 (w ∘ π.symm) fun S hS ↦ ?_
    rw [isTightSet_iff] at hS
    have hS' : IsTightSet (fun I ↦ (schurCapacity k lam I : ℝ)) (x ∘ π) (S.image π.symm) := by
      rw [isTightSet_iff]
      have hsum : ∑ j ∈ S.image π.symm, (x ∘ π) j = ∑ i ∈ S, x i := by
        rw [Finset.sum_image fun a _ b _ h ↦ π.symm.injective h]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp
      have hcap : schurCapacity k lam (S.image π.symm) = schurCapacity k lam S := by
        simp only [schurCapacity_def, Finset.card_image_of_injective S π.symm.injective]
      rw [hsum, hcap]
      exact hS
    have hw_img := hw (S.image π.symm) hS'
    rwa [Finset.sum_image fun a _ b _ h ↦ π.symm.injective h] at hw_img
  ext i
  have hi := congrFun hw0 (π i)
  simpa using hi

private lemma false_of_strict_gap_pair {k : ℕ} {lam : YoungDiagram} {y : Fin k → ℝ}
    (hy_ext : y ∈ Set.extremePoints ℝ (basePolyhedron (fun I ↦ (schurCapacity k lam I : ℝ))))
    {a b : Fin k} (hab : a ≠ b)
    (h1 : ∀ I : Finset (Fin k), a ∈ I → b ∉ I → ∑ i ∈ I, y i < (schurCapacity k lam I : ℝ))
    (h2 : ∀ I : Finset (Fin k), b ∈ I → a ∉ I → ∑ i ∈ I, y i < (schurCapacity k lam I : ℝ)) :
    False := by
  let w : Fin k → ℝ :=
    fun i ↦ (Pi.single a (1 : ℝ) : Fin k → ℝ) i - (Pi.single b (1 : ℝ) : Fin k → ℝ) i
  have hw_tight : ∀ I : Finset (Fin k),
      IsTightSet (fun J ↦ (schurCapacity k lam J : ℝ)) y I → ∑ i ∈ I, w i = 0 := by
    intro I hI
    rw [isTightSet_iff] at hI
    by_cases ha : a ∈ I <;> by_cases hb : b ∈ I
    · simp [w, ha, hb]
    · exact False.elim ((h1 I ha hb).ne hI)
    · exact False.elim ((h2 I hb ha).ne hI)
    · simp [w, ha, hb]
  have hw0 := (mem_extremePoints_basePolyhedron_iff.mp hy_ext).2 w hw_tight
  have hwa := congrFun hw0 a
  simp [w, Pi.single_apply, hab] at hwa

private lemma exists_drop_of_pos_of_zero (Δ : ℕ → ℝ) {u v : ℕ} (huv : u ≤ v)
    (hu : 0 < Δ u) (hv : Δ v = 0) :
    ∃ m, u ≤ m ∧ m < v ∧ Δ (m + 1) < Δ m := by
  by_contra hnot
  push Not at hnot
  have hmono : ∀ d, u + d ≤ v → Δ u ≤ Δ (u + d) := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      have h1 := ih (by omega)
      have h2 := hnot (u + d) (by omega) (by omega)
      have hadd : u + (d + 1) = u + d + 1 := Nat.add_assoc u d 1
      rw [hadd]
      exact h1.trans h2
  have hle := hmono (v - u) (by omega)
  have heq : u + (v - u) = v := by omega
  rw [heq, hv] at hle
  linarith

private lemma antitone_extremePoint_eq_rowLen {k : ℕ} {lam : YoungDiagram}
    (hlam : lam.colLen 0 ≤ k) {y : Fin k → ℝ} (hy_anti : Antitone y)
    (hy_ext : y ∈ Set.extremePoints ℝ (basePolyhedron (fun I ↦ (schurCapacity k lam I : ℝ))))
    (i : Fin k) :
    y i = (lam.rowLen i : ℝ) := by
  classical
  by_contra hne_i
  have hy_paper : y ∈ paperPermutahedron k lam :=
    (mem_paperPermutahedron_iff_mem_basePolyhedron_of_antitone hlam hy_anti).mpr hy_ext.1
  let Sy : ℕ → ℝ := fun s ↦ ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.1 < s), y j
  let Slam : ℕ → ℝ := fun s ↦ ((∑ j ∈ Finset.range s, lam.rowLen j : ℕ) : ℝ)
  let Δ : ℕ → ℝ := fun s ↦ Slam s - Sy s
  have hΔ0 : Δ 0 = 0 := by simp [Δ, Sy, Slam]
  have hΔk : Δ k = 0 := by
    have hfilt : (Finset.univ.filter fun j : Fin k ↦ j.1 < k) = Finset.univ :=
      Finset.filter_true_of_mem fun j _ ↦ j.2
    have hSyk : Sy k = (lam.card : ℝ) := by dsimp only [Sy]; rw [hfilt]; exact hy_paper.2.1
    have hSlamk : Slam k = (lam.card : ℝ) := by
      dsimp only [Slam]; rw [← YoungDiagram.card_eq_sum_range_rowLen lam hlam]
    simp [Δ, hSyk, hSlamk]
  have hΔ_succ : ∀ (s : ℕ) (hs : s < k),
      Δ (s + 1) = Δ s + ((lam.rowLen s : ℝ) - y ⟨s, hs⟩) := by
    intro s hs
    have hfilt :
        (Finset.univ.filter fun j : Fin k ↦ j.1 < s + 1) =
          insert ⟨s, hs⟩ (Finset.univ.filter fun j : Fin k ↦ j.1 < s) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hSy_s : Sy (s + 1) = Sy s + y ⟨s, hs⟩ := by
      dsimp only [Sy]; rw [hfilt, Finset.sum_insert (by simp), add_comm]
    have hSlam_s : Slam (s + 1) = Slam s + (lam.rowLen s : ℝ) := by
      dsimp only [Slam]; rw [Finset.sum_range_succ, Nat.cast_add]
    dsimp only [Δ]; rw [hSlam_s, hSy_s]; ring
  have hΔ_nonneg : ∀ s ≤ k, 0 ≤ Δ s := by
    intro s hs
    rcases Nat.eq_zero_or_pos s with rfl | hs_pos
    · rw [hΔ0]
    · rcases lt_or_eq_of_le hs with hs_lt | rfl
      · have hpre := hy_paper.2.2 ⟨s - 1, by omega⟩ (by simp; omega)
        rw [filter_le_eq_filter_lt_succ] at hpre
        have hsub : (⟨s - 1, by omega⟩ : Fin k).1 + 1 = s := by simp; omega
        rw [hsub] at hpre; dsimp only [Δ, Slam, Sy]; linarith
      · rw [hΔk]
  have h_exists_pos : ∃ r ≤ k, 0 < Δ r := by
    by_contra hnot; push Not at hnot
    have hall0 : ∀ s ≤ k, Δ s = 0 := fun s hs ↦ le_antisymm (hnot s hs) (hΔ_nonneg s hs)
    have h1 := hall0 i.1 (le_of_lt i.2); have h2 := hall0 (i.1 + 1) i.2
    have hsucc := hΔ_succ i.1 i.2
    rw [h1, h2, Fin.eta i i.2] at hsucc
    apply hne_i; linarith
  let Spos : Finset ℕ := (Finset.range (k + 1)).filter fun r ↦ 0 < Δ r
  have hSpos_ne : Spos.Nonempty := by
    obtain ⟨r, hr_le, hr_pos⟩ := h_exists_pos
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hr_le), hr_pos⟩⟩
  let r₀ : ℕ := Spos.min' hSpos_ne
  have hr₀_mem := Finset.mem_filter.mp (Spos.min'_mem hSpos_ne)
  have hr₀_le : r₀ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr₀_mem.1)
  have hr₀_posΔ : 0 < Δ r₀ := hr₀_mem.2
  have hr₀_min : ∀ s < r₀, Δ s = 0 := fun s hs ↦ by
    have hs_not : s ∉ Spos := fun h ↦ absurd (Spos.min'_le s h) (not_le_of_gt hs)
    have hle0 : Δ s ≤ 0 := by
      by_contra hpos
      exact hs_not (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), not_le.mp hpos⟩)
    exact le_antisymm hle0 (hΔ_nonneg s (by omega))
  have hr₀_pos : 0 < r₀ := by
    by_contra h0; rw [Nat.eq_zero_of_not_pos h0, hΔ0] at hr₀_posΔ; exact lt_irrefl 0 hr₀_posΔ
  have hr₀_lt : r₀ < k := by
    rcases lt_or_eq_of_le hr₀_le with hlt | heq
    · exact hlt
    · rw [heq, hΔk] at hr₀_posΔ; exact absurd hr₀_posΔ (lt_irrefl 0)
  let a : Fin k := ⟨r₀ - 1, by omega⟩
  have ha_lt_prev : ∀ h2 : 2 ≤ r₀, y a < y ⟨r₀ - 2, by omega⟩ := fun h2 ↦ by
    have h0' := hr₀_min (r₀ - 2) (by omega); have h1' := hr₀_min (r₀ - 1) (by omega)
    have hs1 := hΔ_succ (r₀ - 2) (by omega); have hs2 := hΔ_succ (r₀ - 1) (by omega)
    rw [show r₀ - 2 + 1 = r₀ - 1 by omega, h0', h1'] at hs1
    rw [show r₀ - 1 + 1 = r₀ by omega, h1'] at hs2
    have hrow : (lam.rowLen (r₀ - 1) : ℝ) ≤ (lam.rowLen (r₀ - 2) : ℝ) :=
      Nat.cast_le.mpr (lam.rowLen_anti (r₀ - 2) (r₀ - 1) (by omega))
    dsimp only [a]; linarith
  let Q : Finset (Fin k) := Finset.univ.filter fun j : Fin k ↦ a ≤ j ∧ y j = y a
  have hQne : Q.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, rfl⟩⟩
  let q : Fin k := Q.max' hQne
  have hq_mem := Finset.mem_filter.mp (Q.max'_mem hQne)
  have haq : a ≤ q := hq_mem.2.1
  have hyq : y q = y a := hq_mem.2.2
  have haq_val : r₀ - 1 ≤ q.1 := Fin.le_iff_val_le_val.mp haq
  have hy_const : ∀ j : Fin k, a ≤ j → j ≤ q → y j = y a := fun j haj hjq ↦
    le_antisymm (hy_anti haj) (hyq ▸ hy_anti hjq)
  have hy_q_next : ∀ hqk : q.1 + 1 < k, y ⟨q.1 + 1, hqk⟩ < y a := fun hqk ↦ by
    let qn : Fin k := ⟨q.1 + 1, hqk⟩
    have hq_lt : q < qn := Fin.mk_lt_mk.mpr (Nat.lt_succ_self q.1)
    have ha_le : a ≤ qn := haq.trans hq_lt.le
    have hqn_not : qn ∉ Q := fun h ↦ absurd (Q.le_max' qn h) (not_le_of_gt hq_lt)
    exact lt_of_le_of_ne (hy_anti ha_le)
      fun heq ↦ hqn_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_le, heq⟩)
  have hΔ_pos_rq : ∀ t, r₀ ≤ t → t ≤ q.1 → 0 < Δ t := fun t hrt htq ↦ by
    by_contra hle0
    have ht0 : Δ t = 0 := le_antisymm (not_lt.mp hle0) (hΔ_nonneg t (by omega))
    obtain ⟨m, hrm, hmt, hdm⟩ := exists_drop_of_pos_of_zero Δ hrt hr₀_posΔ ht0
    have hms := hΔ_succ m (by omega)
    have hm_ge : a.1 ≤ m := by simp only [a]; omega
    have ht_ge : a.1 ≤ t := by simp only [a]; omega
    have hym : y ⟨m, by omega⟩ = y a :=
      hy_const ⟨m, by omega⟩ (Fin.mk_le_mk.mpr hm_ge) (Fin.mk_le_mk.mpr (hmt.le.trans htq))
    have hyt : y ⟨t, by omega⟩ = y a :=
      hy_const ⟨t, by omega⟩ (Fin.mk_le_mk.mpr ht_ge) (Fin.mk_le_mk.mpr htq)
    have hrow : (lam.rowLen t : ℝ) ≤ (lam.rowLen m : ℝ) :=
      Nat.cast_le.mpr (lam.rowLen_anti m t hmt.le)
    have hdt1 := hΔ_succ t (by omega)
    have hnonneg := hΔ_nonneg (t + 1) (by omega)
    linarith
  have hSy_eq : ∀ I : Finset (Fin k),
      ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.1 < I.card), y j = Sy I.card := fun _ ↦ rfl
  have hcap_eq : ∀ I : Finset (Fin k), (schurCapacity k lam I : ℝ) = Slam I.card := fun I ↦ by
    simp [schurCapacity_def, Slam]
  have hSy_le_Slam : ∀ s ≤ k, Sy s ≤ Slam s := fun s hs ↦ by
    have := hΔ_nonneg s hs; dsimp only [Δ] at this; linarith
  have h_pos_Δ : ∀ {I : Finset (Fin k)}, I.card ≤ k → 0 < Δ I.card → ∑ j ∈ I, y j < Slam I.card :=
    fun {I} _ hpos ↦ by
      have hpre := sum_le_sum_prefix_of_antitone hy_anti I
      rw [hSy_eq] at hpre
      dsimp only [Δ] at hpos
      linarith
  have h_lt_r₀ : ∀ {I : Finset (Fin k)} {j₀ : Fin k},
      0 < I.card → I.card < r₀ → a ≤ j₀ → j₀ ∈ I → ∑ j ∈ I, y j < Slam I.card :=
    fun {I j₀} hs_pos hsr haj hj_mem ↦ by
      have hs_lt : I.card < k := lt_trans hsr hr₀_lt
      have h2 : 2 ≤ r₀ := by omega
      have hgap := sum_add_gap_le_sum_prefix_of_mem_ge hy_anti hs_pos (j₀ := j₀)
        (by exact (Fin.le_iff_val_le_val.mp haj).trans' (by simp [a]; omega)) hj_mem
      rw [hSy_eq] at hgap
      have hle_prev : y ⟨r₀ - 2, by omega⟩ ≤ y ⟨I.card - 1, by omega⟩ :=
        hy_anti (Fin.mk_le_mk.mpr (by omega))
      have hy_le_a : y j₀ ≤ y a := hy_anti haj
      have hyap := ha_lt_prev h2
      have hSy_le := hSy_le_Slam I.card hs_lt.le
      linarith
  have h_notMem : ∀ {I : Finset (Fin k)} {p₀ : Fin k},
      p₀.1 < I.card → p₀ ∉ I → (∀ hs : I.card < k, y ⟨I.card, hs⟩ < y p₀) →
      ∑ j ∈ I, y j < Slam I.card :=
    fun {I p₀} hp_lt hp_not hgap ↦ by
      obtain ⟨hs, hle⟩ := sum_add_gap_le_sum_prefix_of_notMem hy_anti hp_lt hp_not
      have hSy_le := hSy_le_Slam I.card hs.le
      have hlt := hgap hs
      rw [hSy_eq] at hle
      linarith
  have h_contra : ∀ (b : Fin k), a < b → (∀ t, r₀ ≤ t → t ≤ b.1 → 0 < Δ t) →
      (∀ (I : Finset (Fin k)) (hs : I.card < k), a ∈ I → b ∉ I → b.1 < I.card →
        0 < Δ I.card ∨ y ⟨I.card, hs⟩ < y b) →
      (∀ (I : Finset (Fin k)), b ∈ I → a ∉ I → r₀ ≤ I.card → I.card ≤ b.1 →
        ∑ j ∈ I, y j < Slam I.card) →
      (∀ (s : ℕ) (hs : s < k), b.1 < s → y ⟨s, hs⟩ < y a) → False := by
    intro b hab hΔ_rb hab_hi hba_mid hba_hi
    refine false_of_strict_gap_pair hy_ext hab.ne (fun I haI hbI ↦ ?_) (fun I hbI haI ↦ ?_)
    · have hs_pos : 0 < I.card := Finset.card_pos.mpr ⟨a, haI⟩
      have hs_lt : I.card < k := by
        have hss : I ⊂ Finset.univ :=
          Finset.ssubset_univ_iff.mpr fun h ↦ hbI (h ▸ Finset.mem_univ _)
        simpa using Finset.card_lt_card hss
      rw [hcap_eq]
      by_cases hsr : I.card < r₀
      · exact h_lt_r₀ hs_pos hsr le_rfl haI
      · by_cases hsb : I.card ≤ b.1
        · exact h_pos_Δ hs_lt.le (hΔ_rb I.card (not_lt.mp hsr) hsb)
        · have hsb_lt : b.1 < I.card := not_le.mp hsb
          rcases hab_hi I hs_lt haI hbI hsb_lt with hpos | hlt
          · exact h_pos_Δ hs_lt.le hpos
          · exact h_notMem hsb_lt hbI fun hs' ↦ by simpa using hlt
    · have hs_pos : 0 < I.card := Finset.card_pos.mpr ⟨b, hbI⟩
      have hs_lt : I.card < k := by
        have hss : I ⊂ Finset.univ :=
          Finset.ssubset_univ_iff.mpr fun h ↦ haI (h ▸ Finset.mem_univ _)
        simpa using Finset.card_lt_card hss
      rw [hcap_eq]
      by_cases hsr : I.card < r₀
      · exact h_lt_r₀ hs_pos hsr hab.le hbI
      · by_cases hsb : I.card ≤ b.1
        · exact hba_mid I hbI haI (not_lt.mp hsr) hsb
        · have hsb_lt : b.1 < I.card := not_le.mp hsb
          have ha_lt : a.1 < I.card := lt_trans (Fin.lt_def.mp hab) hsb_lt
          exact h_notMem ha_lt haI fun hs' ↦ hba_hi I.card hs' hsb_lt
  by_cases hΔq : 0 < Δ (q.1 + 1)
  · have hq1_lt : q.1 + 1 < k := by
      rcases lt_or_eq_of_le (show q.1 + 1 ≤ k from q.2) with hlt | heq
      · exact hlt
      · rw [heq, hΔk] at hΔq
        exact absurd hΔq (lt_irrefl 0)
    let b : Fin k := ⟨q.1 + 1, hq1_lt⟩
    have hab : a < b := Fin.lt_def.mpr (show r₀ - 1 < q.1 + 1 by omega)
    refine h_contra b hab ?_ ?_ ?_ ?_
    · intro t hrt htb
      rcases lt_or_eq_of_le htb with hlt | heq
      · exact hΔ_pos_rq t hrt (by dsimp only [b] at hlt; omega)
      · rw [heq]; exact hΔq
    · intro I hs_lt _ _ hsb_lt
      by_cases hΔs : 0 < Δ I.card
      · exact Or.inl hΔs
      · refine Or.inr ?_
        have hΔs0 : Δ I.card = 0 :=
          le_antisymm (not_lt.mp hΔs) (hΔ_nonneg I.card hs_lt.le)
        obtain ⟨m, hbm, hms, hdm⟩ := exists_drop_of_pos_of_zero Δ hsb_lt.le hΔq hΔs0
        have hsm := hΔ_succ m (by omega)
        have hrow : (lam.rowLen I.card : ℝ) ≤ (lam.rowLen m : ℝ) :=
          Nat.cast_le.mpr (lam.rowLen_anti m I.card hms.le)
        have hm_ge : b.1 ≤ m := by dsimp only [b] at hbm; exact hbm
        have hym : y ⟨m, by omega⟩ ≤ y b := hy_anti (Fin.mk_le_mk.mpr hm_ge)
        have hds1 := hΔ_succ I.card hs_lt
        have hds1_nn : 0 ≤ Δ (I.card + 1) := hΔ_nonneg (I.card + 1) hs_lt
        linarith
    · intro I hbI _ _ hsb
      have hs_pos : 0 < I.card := Finset.card_pos.mpr ⟨b, hbI⟩
      have hs_lt : I.card < k := lt_of_le_of_lt hsb hq1_lt
      have hgap := sum_add_gap_le_sum_prefix_of_mem_ge hy_anti hs_pos (j₀ := b) hsb hbI
      rw [hSy_eq] at hgap
      have hs_q : I.card - 1 ≤ q.1 := by dsimp only [b] at hsb; omega
      have hle_q : y q ≤ y ⟨I.card - 1, by omega⟩ := hy_anti (Fin.mk_le_mk.mpr hs_q)
      have hyb := hy_q_next hq1_lt
      have hSy_le := hSy_le_Slam I.card hs_lt.le
      linarith
    · intro s hs hsb
      have hle_b : y ⟨s, hs⟩ ≤ y b := hy_anti (Fin.mk_le_mk.mpr hsb.le)
      exact lt_of_le_of_lt hle_b (hy_q_next hq1_lt)
  · have hΔq0 : Δ (q.1 + 1) = 0 :=
      le_antisymm (not_lt.mp hΔq) (hΔ_nonneg (q.1 + 1) q.2)
    have hq_ge : r₀ ≤ q.1 := by
      rcases eq_or_lt_of_le (show r₀ ≤ q.1 + 1 by omega) with heq | hlt
      · exfalso
        rw [heq, hΔq0] at hr₀_posΔ
        exact lt_irrefl 0 hr₀_posΔ
      · omega
    have hab : a < q := Fin.lt_def.mpr (show r₀ - 1 < q.1 by omega)
    refine h_contra q hab hΔ_pos_rq ?_ ?_ ?_
    · intro I hs_lt _ _ hsq
      refine Or.inr ?_
      have hqb_lt : q.1 + 1 < k := lt_of_le_of_lt hsq hs_lt
      have hle_qn : y ⟨I.card, hs_lt⟩ ≤ y ⟨q.1 + 1, hqb_lt⟩ :=
        hy_anti (Fin.mk_le_mk.mpr hsq)
      exact lt_of_le_of_lt hle_qn (hyq.symm ▸ hy_q_next hqb_lt)
    · intro I _ _ hsr hsq
      have hs_lt : I.card < k := lt_of_le_of_lt hsq q.2
      exact h_pos_Δ hs_lt.le (hΔ_pos_rq I.card hsr hsq)
    · intro s hs hsq
      have hqb_lt : q.1 + 1 < k := lt_of_le_of_lt hsq hs
      have hle_qn : y ⟨s, hs⟩ ≤ y ⟨q.1 + 1, hqb_lt⟩ := hy_anti (Fin.mk_le_mk.mpr hsq)
      exact lt_of_le_of_lt hle_qn (hy_q_next hqb_lt)

/-- **Rado's 1952 permutahedron theorem**: for `lam.colLen 0 ≤ k`, the base polyhedron of
`schurCapacity k lam` equals the convex hull of the `S_k`-orbit `permOrbit k lam`. -/
theorem basePolyhedron_schurCapacity_eq_convexHull_permOrbit (k : ℕ) {lam : YoungDiagram}
    (hlam : lam.colLen 0 ≤ k) :
    basePolyhedron (fun I ↦ (schurCapacity k lam I : ℝ)) = convexHull ℝ (permOrbit k lam) := by
  refine Set.Subset.antisymm ?_ ?_
  · rw [← convexHull_extremePoints_basePolyhedron (fun I ↦ (schurCapacity k lam I : ℝ))]
    refine convexHull_mono fun x hx ↦ ?_
    let π : Equiv.Perm (Fin k) := Tuple.sortDesc x
    have hy_anti : Antitone (x ∘ π) := Tuple.antitone_sortDesc x
    have hy_ext :
        (x ∘ π) ∈ Set.extremePoints ℝ (basePolyhedron (fun I ↦ (schurCapacity k lam I : ℝ))) :=
      comp_perm_mem_extremePoints_basePolyhedron_schurCapacity_of_mem k lam π hx
    rw [mem_permOrbit_iff]
    refine ⟨π.symm, fun i ↦ ?_⟩
    have hi := antitone_extremePoint_eq_rowLen hlam hy_anti hy_ext (π.symm i)
    simpa using hi
  · refine convexHull_min (fun x hx ↦ ?_) (convex_basePolyhedron _)
    obtain ⟨π, hπ⟩ := mem_permOrbit_iff.mp hx
    let μ : Fin k → ℝ := fun i ↦ (lam.rowLen i : ℝ)
    have hμ_anti : Antitone μ := fun i j hij ↦
      Nat.cast_le.mpr (lam.rowLen_anti i j hij)
    have hμ_paper : μ ∈ paperPermutahedron k lam := by
      refine ⟨fun i ↦ Nat.cast_nonneg _, ?_, fun r hr ↦ ?_⟩
      · dsimp only [μ]
        rw [Fin.sum_univ_eq_sum_range (fun i ↦ (lam.rowLen i : ℝ)) k, ← Nat.cast_sum,
          ← YoungDiagram.card_eq_sum_range_rowLen lam hlam]
      · dsimp only [μ]
        rw [filter_le_eq_filter_lt_succ,
          sum_filter_lt_fin_nat k (r.1 + 1) (by omega) (fun i ↦ (lam.rowLen i : ℝ)),
          ← Nat.cast_sum]
    have hμ_base : μ ∈ basePolyhedron (fun I ↦ (schurCapacity k lam I : ℝ)) :=
      (mem_paperPermutahedron_iff_mem_basePolyhedron_of_antitone hlam hμ_anti).mp hμ_paper
    have hx_eq : x = μ ∘ π := funext hπ
    rw [hx_eq]
    exact comp_perm_mem_basePolyhedron_schurCapacity_of_mem k lam π hμ_base

/-- **Equation `\eqref{eq:snp_schur}` (Rado's permutahedron theorem)**: for `lam.colLen 0 ≤ k`, the
Newton polytope of `TauCeti.diagramSchurPoly k R lam` equals the permutahedron base polyhedron of
`schurCapacity k lam`. -/
theorem newtonPolytope_diagramSchurPoly_eq_basePolyhedron (k : ℕ) (R : Type*) [CommSemiring R]
    [CharZero R] {lam : YoungDiagram} (hlam : lam.colLen 0 ≤ k) :
    (TauCeti.diagramSchurPoly k R lam).newtonPolytope =
      basePolyhedron (fun I ↦ (schurCapacity k lam I : ℝ)) := by
  let f : Finset (Fin k) → ℝ := fun I ↦ (schurCapacity k lam I : ℝ)
  have hsupp :
      (TauCeti.diagramSchurPoly k R lam).exponentSupport =
        basePolyhedron f ∩ intPoints (Fin k) := by
    ext x
    rw [MvPolynomial.mem_exponentSupport_iff]
    constructor
    · rintro ⟨d, hd, rfl⟩
      rw [mem_support_diagramSchurPoly_iff_forall_subset hlam] at hd
      refine ⟨?_, ⟨fun i ↦ (d i : ℤ), rfl⟩⟩
      rw [mem_basePolyhedron_iff, mem_extendedPolymatroid_iff]
      refine ⟨fun I ↦ ?_, ?_⟩
      · simp only [exponentCast_apply, f, schurCapacity_def]
        exact_mod_cast hd.1 I
      · have hcard : ∑ i ∈ Finset.range k, lam.rowLen i = lam.card :=
          (YoungDiagram.card_eq_sum_range_rowLen lam hlam).symm
        simp only [exponentCast_apply, f, schurCapacity_def, Finset.card_univ, Fintype.card_fin]
        rw [hcard]
        exact_mod_cast hd.2
    · rintro ⟨hxB, hxZ⟩
      have hx_nonneg : ∀ i : Fin k, 0 ≤ x i :=
        (basePolyhedron_subset_polymatroid_of_monotone
          (fun I J hIJ ↦ Int.cast_le.mpr ((isPolymatroidFn_schurCapacity k lam).monotone hIJ))
          hxB).1
      obtain ⟨z, rfl⟩ := hxZ
      have hz_nonneg : ∀ i : Fin k, 0 ≤ z i := fun i ↦ by
        have := hx_nonneg i
        simpa using this
      let d : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i ↦ (z i).toNat
      have hd_cast : exponentCast d = fun i ↦ (z i : ℝ) := by
        ext i
        change (((z i).toNat : ℕ) : ℝ) = (z i : ℝ)
        exact_mod_cast Int.toNat_of_nonneg (hz_nonneg i)
      refine ⟨d, ?_, hd_cast⟩
      rw [mem_support_diagramSchurPoly_iff_forall_subset hlam]
      rw [mem_basePolyhedron_iff, mem_extendedPolymatroid_iff] at hxB
      have hz_eq : ∀ i : Fin k, ((Pi.intCastAddMonoidHom (Fin k) z i : ℝ)) = (d i : ℝ) :=
        fun i ↦ by
          simpa using (congrFun hd_cast i).symm
      refine ⟨fun I ↦ ?_, ?_⟩
      · have hle := hxB.1 I
        simp only [hz_eq, f, schurCapacity_def] at hle
        exact_mod_cast hle
      · have htot := hxB.2
        have hcard : ∑ i ∈ Finset.range k, lam.rowLen i = lam.card :=
          (YoungDiagram.card_eq_sum_range_rowLen lam hlam).symm
        simp only [hz_eq, f, schurCapacity_def, Finset.card_univ, Fintype.card_fin] at htot
        rw [hcard] at htot
        exact_mod_cast htot
  rw [MvPolynomial.newtonPolytope_def, hsupp, ← integerHull_def]
  exact integerHull_basePolyhedron_eq (isPolymatroidFn_schurCapacity k lam).submodular

/-- **Equation `\eqref{eq:snp_schur}` (Rado's permutahedron convex-hull form)**: for
`lam.colLen 0 ≤ k`, the Newton polytope of `TauCeti.diagramSchurPoly k R lam` equals the convex
hull of `permOrbit k lam`. -/
theorem newtonPolytope_diagramSchurPoly_eq_convexHull_permOrbit (k : ℕ) (R : Type*)
    [CommSemiring R] [CharZero R] {lam : YoungDiagram} (hlam : lam.colLen 0 ≤ k) :
    (TauCeti.diagramSchurPoly k R lam).newtonPolytope = convexHull ℝ (permOrbit k lam) := by
  rw [newtonPolytope_diagramSchurPoly_eq_basePolyhedron k R hlam,
    basePolyhedron_schurCapacity_eq_convexHull_permOrbit k hlam]

/-- **Equation `\eqref{eq:snp_schur}` (SNP for ordinary Schur polynomials)**: every classical Schur
polynomial `TauCeti.diagramSchurPoly k R lam` over a characteristic-zero semiring has a saturated
Newton polytope. -/
theorem hasSaturatedNewtonPolytope_diagramSchurPoly (k : ℕ) (R : Type*) [CommSemiring R]
    [CharZero R] (lam : YoungDiagram) :
    HasSaturatedNewtonPolytope (TauCeti.diagramSchurPoly k R lam) := by
  by_cases hlam : lam.colLen 0 ≤ k
  · let e : Fin k ≃ Fin k ⊕ Fin 0 :=
      { toFun := Sum.inl
        invFun := Sum.elim id Fin.elim0
        left_inv := fun _ ↦ rfl
        right_inv := by
          rintro (i | j)
          · rfl
          · exact j.elim0 }
    have hren : MvPolynomial.rename e (TauCeti.diagramSchurPoly k R lam) =
        superSchurPoly k 0 R lam := by
      rw [superSchurPoly_zero_right]
      rfl
    have hhook : lam.IsHookPartition k 0 := YoungDiagram.isHookPartition_iff_colLen_le.mpr hlam
    rw [← hasSaturatedNewtonPolytope_rename_iff e, hren]
    exact hasSaturatedNewtonPolytope_superSchurPoly k 0 R hhook
  · have hzero : TauCeti.diagramSchurPoly k R lam = 0 := by
      have : IsEmpty (TauCeti.BoundedSSYT k lam) :=
        TauCeti.BoundedSSYT.isEmpty_of_lt_colLen (lt_of_not_ge hlam)
      rw [TauCeti.diagramSchurPoly_eq_sum, Fintype.sum_empty]
    rw [hzero, hasSaturatedNewtonPolytope_iff]
    simp

/-- **First equality of `\eqref{eq:supp_s_lambda}` (L118–121)**: The support of
`superSchurPoly k ℓ R lam` (over a characteristic-zero semiring `R`) is the union over
subdiagrams `μ ⊆ lam` of the supports of `s_μ(x) * s_{(lam / μ)'}(y)` (see `Errata.lean` for
disproof of the paper's `P_μ ∩ ℤ^{k+ℓ}` RHS). -/
theorem support_superSchurPoly_eq_iUnion_subdiagrams (k ℓ : ℕ) (R : Type*) [CommSemiring R]
    [CharZero R] (lam : YoungDiagram) :
    ((superSchurPoly k ℓ R lam).support : Set (Fin k ⊕ Fin ℓ →₀ ℕ)) =
      ⋃ μ ∈ lam.subdiagrams,
        ((MvPolynomial.rename Sum.inl (diagramSchurPoly k R μ) *
          MvPolynomial.rename Sum.inr (skewSchurPoly ℓ R μ.transpose lam.transpose)).support :
          Set (Fin k ⊕ Fin ℓ →₀ ℕ)) := by
  have hnonneg : ∀ (μ : YoungDiagram) (u : Fin k ⊕ Fin ℓ →₀ ℕ),
      ∃ n : ℕ, (MvPolynomial.rename Sum.inl (diagramSchurPoly k R μ) *
        MvPolynomial.rename Sum.inr (skewSchurPoly ℓ R μ.transpose lam.transpose)).coeff u =
          (n : R) := by
    intro μ u
    rw [diagramSchurPoly_eq_sum, skewSchurPoly_eq_sum, map_sum, map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, rename_monomial, monomial_mul_monomial, one_mul, coeff_sum,
      coeff_monomial]
    refine ⟨∑ x : BoundedSSYT k μ, ∑ y : BoundedSkewSSYT ℓ μ.transpose lam.transpose,
      if Finsupp.mapDomain Sum.inl x.weight + Finsupp.mapDomain Sum.inr y.weight = u then 1 else 0,
      ?_⟩
    push_cast
    rfl
  ext u
  rw [Set.mem_iUnion, Finset.mem_coe, MvPolynomial.mem_support_iff,
    superSchurPoly_eq_sum_schur_mul_skewSchur, coeff_sum]
  simp only [Set.mem_iUnion, Finset.mem_coe, MvPolynomial.mem_support_iff]
  constructor
  · intro hne
    by_contra hnot
    push Not at hnot
    exact hne (Finset.sum_eq_zero fun μ hμ ↦ hnot μ hμ)
  · rintro ⟨μ, hμ, hterm⟩
    intro hsum
    obtain ⟨n₀, hn₀⟩ := hnonneg μ u
    have hn₀_pos : 0 < n₀ := by
      by_contra h0
      have h0' : n₀ = 0 := Nat.eq_zero_of_not_pos h0
      rw [hn₀, h0', Nat.cast_zero] at hterm
      exact hterm rfl
    choose f hf using fun ν : YoungDiagram ↦ hnonneg ν u
    have hcast :
        (∑ ν ∈ lam.subdiagrams,
          (MvPolynomial.rename Sum.inl (diagramSchurPoly k R ν) *
            MvPolynomial.rename Sum.inr
              (skewSchurPoly ℓ R ν.transpose lam.transpose)).coeff u) =
        ((∑ ν ∈ lam.subdiagrams, f ν : ℕ) : R) := by
      push_cast
      exact Finset.sum_congr rfl fun ν _ ↦ hf ν
    rw [hcast, Nat.cast_eq_zero] at hsum
    have hfμ : f μ = 0 := (Finset.sum_eq_zero_iff.mp hsum) μ hμ
    have hEq : (f μ : R) = (n₀ : R) := (hf μ).symm.trans hn₀
    have hEqNat : f μ = n₀ := Nat.cast_injective hEq
    omega

/-- **Schur-product convex-hull decomposition (repaired `\eqref{eq:newton_s_lambda}`, L122–125)**:
The Newton polytope of `superSchurPoly k ℓ R lam` is the convex hull of the union of the Newton
polytopes of `s_μ(x) * s_{(lam / μ)'}(y)` over `μ ⊆ lam` (replacing the broken `P_μ` RHS). -/
theorem newtonPolytope_superSchurPoly_eq_convexHull_iUnion (k ℓ : ℕ) (R : Type*) [CommSemiring R]
    [CharZero R] (lam : YoungDiagram) :
    (superSchurPoly k ℓ R lam).newtonPolytope =
      convexHull ℝ
        (⋃ μ ∈ lam.subdiagrams,
          (MvPolynomial.rename Sum.inl (diagramSchurPoly k R μ) *
            MvPolynomial.rename Sum.inr
              (skewSchurPoly ℓ R μ.transpose lam.transpose)).newtonPolytope) := by
  have hexp :
      (superSchurPoly k ℓ R lam).exponentSupport =
        ⋃ μ ∈ lam.subdiagrams,
          (MvPolynomial.rename Sum.inl (diagramSchurPoly k R μ) *
            MvPolynomial.rename Sum.inr
              (skewSchurPoly ℓ R μ.transpose lam.transpose)).exponentSupport := by
    rw [MvPolynomial.exponentSupport_def, support_superSchurPoly_eq_iUnion_subdiagrams,
      Set.image_iUnion]
    refine Set.iUnion_congr fun μ ↦ ?_
    rw [Set.image_iUnion]
    refine Set.iUnion_congr fun _ ↦ ?_
    rw [MvPolynomial.exponentSupport_def]
  refine Set.Subset.antisymm ?_ ?_
  · rw [MvPolynomial.newtonPolytope_def, hexp]
    refine convexHull_mono (Set.iUnion₂_subset fun μ hμ ↦ ?_)
    exact Set.subset_iUnion₂_of_subset μ hμ (subset_convexHull ℝ _)
  · refine convexHull_min (Set.iUnion₂_subset fun μ hμ ↦ ?_)
      (convex_convexHull ℝ _)
    rw [MvPolynomial.newtonPolytope_def]
    refine convexHull_mono ?_
    rw [hexp]
    exact Set.subset_iUnion₂_of_subset μ hμ (Set.Subset.refl _)

end RadoAndExpansion

end Papers.arxiv_2507_22528
