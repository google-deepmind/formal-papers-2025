module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew W. Scroggs, Pablo D. Brubeck,
   Joseph P. Dean, Jørgen S. Dokken, India Marsden, "DefElement: an encyclopedia of finite
   element definitions", arXiv:2506.20188, https://arxiv.org/abs/2506.20188. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2506_20188.Verification

/-!
# Span Verification, Same-Cell Element Verification, and Cross-Cell Pushforwards

This module formalizes the span-comparison and element-variant verification algorithms from
Section 4 of `arXiv:2506.20188` under standard Lean axioms: row-span rank equivalence under
vertical matrix stacking, the row-wise evaluation matrix and its soundness and completeness on
distinguishing point sets, the literal column-wise evaluation matrix written in the pseudocode,
same-cell variant verification and its soundness (`IsVariant`) and closure-DOF-span sufficiency,
composition of point-evaluation span checks with element verification, and cross-cell element
pushforwards along reference-cell affine isomorphisms.

## Main declarations

* `Papers.arxiv_2506_20188.rowSpanSubmodule`,
  `Papers.arxiv_2506_20188.finrank_rowSpanSubmodule_eq_rank`,
  `Papers.arxiv_2506_20188.rowSpanSubmodule_fromRows`,
  `Papers.arxiv_2506_20188.rank_fromRows_eq_rank_iff`: row-span submodule of a real matrix and
  equivalence between equal row spans and the vertical-stacking rank criterion.
* `Papers.arxiv_2506_20188.evalRowMatrix`, `Papers.arxiv_2506_20188.checkSameSpan`,
  `Papers.arxiv_2506_20188.checkSameSpanShape`,
  `Papers.arxiv_2506_20188.IsDistinguishingPointSet`,
  `Papers.arxiv_2506_20188.checkSameSpan_iff_span_restrict_eq`: row-wise evaluation matrix and
  soundness/completeness of `checkSameSpan` on distinguishing sample sets.
* `Papers.arxiv_2506_20188.literalEvalColMatrix`,
  `Papers.arxiv_2506_20188.literalCheckSameSpan`: literal `n_P × (n · s)` column-wise evaluation
  matrix and vertical-stacking check for formal contrast with the row-wise layout.
* `Papers.arxiv_2506_20188.verifySameCellVariant`,
  `Papers.arxiv_2506_20188.isVariant_of_verifySameCellVariant`,
  `Papers.arxiv_2506_20188.verifySameCellVariant_of_closureDofSpan_eq`,
  `Papers.arxiv_2506_20188.verifySameCellBySpan`,
  `Papers.arxiv_2506_20188.verifySameCellBySpan_iff_verifySameCellVariant`,
  `Papers.arxiv_2506_20188.verifySameCellVariant_of_checkSameSpan`,
  `Papers.arxiv_2506_20188.isVariant_of_checkSameSpan`: same-cell verification, soundness for
  `IsVariant`, closure-span sufficiency, and composition with matrix-rank span checks.
* `Papers.arxiv_2506_20188.PolytopeCellIso`,
  `Papers.arxiv_2506_20188.CiarletElement.pushforward`,
  `Papers.arxiv_2506_20188.idPushforwardEquiv`,
  `Papers.arxiv_2506_20188.CiarletElement.pushforward_idPushforward_locality`,
  `Papers.arxiv_2506_20188.verifyCrossCellVariant`,
  `Papers.arxiv_2506_20188.isVariant_pushforward_of_verifyCrossCellVariant`: reference-cell
  isomorphisms, cross-cell element pushforwards, and cross-cell variant verification soundness.

## Source correspondence

* `main.tex` (`arXiv:2506.20188`, Section 4):
  *  (–, ,
    lines 1912–1961): `PolytopeCellIso`, `CiarletElement.pushforward`,
    `CiarletElement.pushforward_idPushforward_locality`, `verifySameCellVariant`,
    `verifySameCellVariant_refl`, `isVariant_of_verifySameCellVariant`,
    `verifySameCellVariant_of_closureDofSpan_eq`, `verifySameCellBySpan`,
    `verifySameCellBySpan_iff_verifySameCellVariant`, `verifySameCellVariant_of_checkSameSpan`,
    `isVariant_of_checkSameSpan`, `verifyCrossCellVariant`,
    `isVariant_pushforward_of_verifyCrossCellVariant`.
  *  (–, lines 1963–2014):
    `rowSpanSubmodule`, `finrank_rowSpanSubmodule_eq_rank`, `rowSpanSubmodule_fromRows`,
    `rank_fromRows_eq_rank_iff`, `evalRowMatrix`, `checkSameSpan`, `checkSameSpanShape`,
    `IsDistinguishingPointSet`, `checkSameSpan_iff_span_restrict_eq`, `literalEvalColMatrix`,
    `literalCheckSameSpan`.

## Formalization Notes

* In  (lines 1979–1994 of `arXiv:2506.20188`), the pseudocode constructs
  `M_a ∈ ℝ^{n_P × s_a n_a}` and `M_b ∈ ℝ^{n_P × s_b n_b}` with sample points indexing rows and
  functions indexing blocks of columns, yet vertically stacks `M_a` over `M_b` in line 1994 (which
  only type-checks when `n_a = n_b` and tests column-span rather than row-span equality), whereas
  the accompanying prose (lines 2005–2013) describes placing one input function on each row and
  testing row-span equality via vertical stacking. This module proves soundness for the row-wise
  matrix `evalRowMatrix` (`checkSameSpan_iff_span_restrict_eq`) and also defines
  `literalEvalColMatrix` / `literalCheckSameSpan` matching lines 1979–1994.
-/

public section

namespace Papers.arxiv_2506_20188

open scoped Matrix

attribute [local instance] PolytopeCell.entityFintype PolytopeCell.entityDecEq
attribute [local instance] EmbeddedPolytopeCell.entityFintype EmbeddedPolytopeCell.entityDecEq
/-! ### 1. Row-Span Submodule and Vertical-Stacking Rank Equivalence -/

section RowSpanRank

/-- The row-span submodule of a matrix `M : Matrix (Fin m) ι ℝ` in `ι → ℝ`. -/
@[expose] def rowSpanSubmodule {m : ℕ} {ι : Type*} (M : Matrix (Fin m) ι ℝ) : Submodule ℝ (ι → ℝ) :=
  Submodule.span ℝ (Set.range M)

theorem rowSpanSubmodule_def {m : ℕ} {ι : Type*} (M : Matrix (Fin m) ι ℝ) :
    rowSpanSubmodule M = Submodule.span ℝ (Set.range M) := rfl

/-- The `finrank` of `rowSpanSubmodule M` equals `M.rank`. -/
theorem finrank_rowSpanSubmodule_eq_rank {m : ℕ} {ι : Type*} [Fintype ι]
    (M : Matrix (Fin m) ι ℝ) :
    Module.finrank ℝ (rowSpanSubmodule M) = M.rank := by
  rw [rowSpanSubmodule_def, Matrix.rank_eq_finrank_span_row]; rfl

/-- Stacking two matrices vertically (`Matrix.fromRows`) yields the join of their row-span
submodules. -/
theorem rowSpanSubmodule_fromRows {m₁ m₂ : ℕ} {ι : Type*}
    (M₁ : Matrix (Fin m₁) ι ℝ) (M₂ : Matrix (Fin m₂) ι ℝ) :
    Submodule.span ℝ (Set.range (Matrix.fromRows M₁ M₂)) =
      rowSpanSubmodule M₁ ⊔ rowSpanSubmodule M₂ := by
  rw [rowSpanSubmodule_def, rowSpanSubmodule_def, ← Submodule.span_union]
  congr 1
  ext v
  constructor
  · rintro ⟨i | j, rfl⟩
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨j, rfl⟩
  · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨Sum.inl i, rfl⟩
    · exact ⟨Sum.inr j, rfl⟩

/-- Vertical-stacking rank equivalence: two matrices `M₁` and `M₂` with the same column index type
have the same row span if and only if `M₁.rank = M₂.rank` and
`M₁.rank = (Matrix.fromRows M₁ M₂).rank`. -/
theorem rank_fromRows_eq_rank_iff {m₁ m₂ : ℕ} {ι : Type*} [Fintype ι]
    (M₁ : Matrix (Fin m₁) ι ℝ) (M₂ : Matrix (Fin m₂) ι ℝ) :
    M₁.rank = M₂.rank ∧ M₁.rank = (Matrix.fromRows M₁ M₂).rank ↔
      rowSpanSubmodule M₁ = rowSpanSubmodule M₂ := by
  have h1 : M₁.rank = Module.finrank ℝ (rowSpanSubmodule M₁) :=
    (finrank_rowSpanSubmodule_eq_rank M₁).symm
  have h2 : M₂.rank = Module.finrank ℝ (rowSpanSubmodule M₂) :=
    (finrank_rowSpanSubmodule_eq_rank M₂).symm
  have h12 : (Matrix.fromRows M₁ M₂).rank =
      Module.finrank ℝ ↥(rowSpanSubmodule M₁ ⊔ rowSpanSubmodule M₂) := by
    rw [Matrix.rank_eq_finrank_span_row]
    have hrow : Set.range (Matrix.fromRows M₁ M₂).row = Set.range (Matrix.fromRows M₁ M₂) := rfl
    rw [hrow, rowSpanSubmodule_fromRows]
  rw [h1, h2, h12]
  constructor
  · rintro ⟨hr12, hr1sup⟩
    have hsup1 : rowSpanSubmodule M₁ = rowSpanSubmodule M₁ ⊔ rowSpanSubmodule M₂ :=
      Submodule.eq_of_le_of_finrank_eq le_sup_left hr1sup
    have hsup2 : rowSpanSubmodule M₂ = rowSpanSubmodule M₁ ⊔ rowSpanSubmodule M₂ :=
      Submodule.eq_of_le_of_finrank_eq le_sup_right (hr12.symm.trans hr1sup)
    exact hsup1.trans hsup2.symm
  · intro heq
    rw [heq, sup_idem]
    exact ⟨rfl, rfl⟩

end RowSpanRank

/-! ### 2. Row-Wise Evaluation Matrix and Span Verification -/

section SpanVerification

/-- Row-wise evaluation matrix of a family `A : Fin n → (Fin d → ℝ) → (Fin s → ℝ)` at sample points
`P : Fin np → (Fin d → ℝ)`, placing the evaluated components of function `A k` in row `k`. -/
@[expose] def evalRowMatrix {n np s d : ℕ} (P : Fin np → (Fin d → ℝ))
    (A : Fin n → (Fin d → ℝ) → (Fin s → ℝ)) : Matrix (Fin n) (Fin np × Fin s) ℝ :=
  Matrix.of fun k ij ↦ A k (P ij.1) ij.2

theorem evalRowMatrix_def {n np s d : ℕ} (P : Fin np → (Fin d → ℝ))
    (A : Fin n → (Fin d → ℝ) → (Fin s → ℝ)) :
    evalRowMatrix P A = Matrix.of fun k ij ↦ A k (P ij.1) ij.2 := rfl

@[simp, grind =] theorem evalRowMatrix_apply {n np s d : ℕ} (P : Fin np → (Fin d → ℝ))
    (A : Fin n → (Fin d → ℝ) → (Fin s → ℝ)) (k : Fin n) (i : Fin np) (j : Fin s) :
    evalRowMatrix P A k (i, j) = A k (P i) j := rfl

/-- Same-shape span-verification predicate for two families of functions with value size `s`:
checks that `evalRowMatrix P A` and `evalRowMatrix P B` have the same rank and that vertical
stacking does not increase the rank. -/
@[expose] def checkSameSpan {na nb np s d : ℕ} (P : Fin np → (Fin d → ℝ))
    (A : Fin na → (Fin d → ℝ) → (Fin s → ℝ))
    (B : Fin nb → (Fin d → ℝ) → (Fin s → ℝ)) : Prop :=
  (evalRowMatrix P A).rank = (evalRowMatrix P B).rank ∧
    (evalRowMatrix P A).rank = (Matrix.fromRows (evalRowMatrix P A) (evalRowMatrix P B)).rank

theorem checkSameSpan_def {na nb np s d : ℕ} (P : Fin np → (Fin d → ℝ))
    (A : Fin na → (Fin d → ℝ) → (Fin s → ℝ))
    (B : Fin nb → (Fin d → ℝ) → (Fin s → ℝ)) :
    checkSameSpan P A B =
      ((evalRowMatrix P A).rank = (evalRowMatrix P B).rank ∧
        (evalRowMatrix P A).rank =
          (Matrix.fromRows (evalRowMatrix P A) (evalRowMatrix P B)).rank) := rfl

/-- `checkSameSpan P A B` holds iff the row-span submodules of `evalRowMatrix P A` and
`evalRowMatrix P B` are equal. -/
theorem checkSameSpan_iff_rowSpanSubmodule_eq {na nb np s d : ℕ} (P : Fin np → (Fin d → ℝ))
    (A : Fin na → (Fin d → ℝ) → (Fin s → ℝ))
    (B : Fin nb → (Fin d → ℝ) → (Fin s → ℝ)) :
    checkSameSpan P A B ↔
      rowSpanSubmodule (evalRowMatrix P A) = rowSpanSubmodule (evalRowMatrix P B) :=
  rank_fromRows_eq_rank_iff (evalRowMatrix P A) (evalRowMatrix P B)

/-- Reflexivity of `checkSameSpan`. -/
theorem checkSameSpan_refl {n np s d : ℕ} (P : Fin np → (Fin d → ℝ))
    (A : Fin n → (Fin d → ℝ) → (Fin s → ℝ)) : checkSameSpan P A A :=
  (checkSameSpan_iff_rowSpanSubmodule_eq P A A).mpr rfl

/-- General-shape span-verification predicate, first requiring equal value sizes `sa = sb` before
performing the rank check `checkSameSpan`. -/
@[expose] def checkSameSpanShape {na nb np sa sb d : ℕ} (P : Fin np → (Fin d → ℝ))
    (A : Fin na → (Fin d → ℝ) → (Fin sa → ℝ))
    (B : Fin nb → (Fin d → ℝ) → (Fin sb → ℝ)) : Prop :=
  ∃ hs : sa = sb, checkSameSpan P A (hs ▸ B)

theorem checkSameSpanShape_def {na nb np sa sb d : ℕ} (P : Fin np → (Fin d → ℝ))
    (A : Fin na → (Fin d → ℝ) → (Fin sa → ℝ))
    (B : Fin nb → (Fin d → ℝ) → (Fin sb → ℝ)) :
    checkSameSpanShape P A B = ∃ hs : sa = sb, checkSameSpan P A (hs ▸ B) := rfl

@[simp, grind =] theorem checkSameSpanShape_same {na nb np s d : ℕ} (P : Fin np → (Fin d → ℝ))
    (A : Fin na → (Fin d → ℝ) → (Fin s → ℝ))
    (B : Fin nb → (Fin d → ℝ) → (Fin s → ℝ)) :
    checkSameSpanShape P A B ↔ checkSameSpan P A B :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨rfl, h⟩⟩

/-- If `sa ≠ sb`, `checkSameSpanShape P A B` is false. -/
theorem not_checkSameSpanShape_of_ne {na nb np sa sb d : ℕ} (hne : sa ≠ sb)
    (P : Fin np → (Fin d → ℝ))
    (A : Fin na → (Fin d → ℝ) → (Fin sa → ℝ))
    (B : Fin nb → (Fin d → ℝ) → (Fin sb → ℝ)) :
    ¬ checkSameSpanShape P A B :=
  fun ⟨hs, _⟩ ↦ hne hs

/-- A finite point set `P` on an entity `E ⊆ ℝ^d` is **distinguishing** for a function space `U`
if every sample point lies in `E` and any function `f ∈ U` vanishing at all `P i` vanishes
identically on `E`. -/
@[expose] def IsDistinguishingPointSet {np s d : ℕ} (E : Set (Fin d → ℝ))
    (P : Fin np → (Fin d → ℝ))
    (U : Submodule ℝ ((Fin d → ℝ) → (Fin s → ℝ))) : Prop :=
  (∀ i, P i ∈ E) ∧ ∀ f ∈ U, (∀ i, f (P i) = 0) → Set.EqOn f 0 E

theorem isDistinguishingPointSet_def {np s d : ℕ} (E : Set (Fin d → ℝ))
    (P : Fin np → (Fin d → ℝ))
    (U : Submodule ℝ ((Fin d → ℝ) → (Fin s → ℝ))) :
    IsDistinguishingPointSet E P U =
      ((∀ i, P i ∈ E) ∧ ∀ f ∈ U, (∀ i, f (P i) = 0) → Set.EqOn f 0 E) := rfl

/-- Monotonicity of `IsDistinguishingPointSet` in the ambient subspace `U`. -/
theorem IsDistinguishingPointSet.mono {np s d : ℕ} {E : Set (Fin d → ℝ)}
    {P : Fin np → (Fin d → ℝ)} {U V : Submodule ℝ ((Fin d → ℝ) → (Fin s → ℝ))}
    (h : IsDistinguishingPointSet E P V) (hUV : U ≤ V) :
    IsDistinguishingPointSet E P U :=
  ⟨h.1, fun f hf ↦ h.2 f (hUV hf)⟩

/-- Linear evaluation map sending a restricted function `g : E → (Fin s → ℝ)` to its flattened
sample vector `(i, j) ↦ g ⟨P i, hP i⟩ j`. -/
private def restrictEvalMap {np s d : ℕ} {E : Set (Fin d → ℝ)}
    (P : Fin np → (Fin d → ℝ)) (hP : ∀ i, P i ∈ E) :
    (E → (Fin s → ℝ)) →ₗ[ℝ] (Fin np × Fin s → ℝ) :=
  { toFun := fun g ij ↦ g ⟨P ij.1, hP ij.1⟩ ij.2,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- **Soundness and completeness of `checkSameSpan`**: whenever the sample points `P` distinguish
functions in `span(A) ⊔ span(B)` on `E`, `checkSameSpan P A B` holds if and only if the
restrictions of `A` and `B` to `E` span the same subspace of `E → (Fin s → ℝ)`. -/
theorem checkSameSpan_iff_span_restrict_eq {na nb np s d : ℕ}
    (E : Set (Fin d → ℝ)) (P : Fin np → (Fin d → ℝ))
    (A : Fin na → (Fin d → ℝ) → (Fin s → ℝ))
    (B : Fin nb → (Fin d → ℝ) → (Fin s → ℝ))
    (hdist : IsDistinguishingPointSet E P
      (Submodule.span ℝ (Set.range A) ⊔ Submodule.span ℝ (Set.range B))) :
    checkSameSpan P A B ↔
      Submodule.span ℝ (Set.range (fun k ↦ E.domRestrict (A k))) =
        Submodule.span ℝ (Set.range (fun k ↦ E.domRestrict (B k))) := by
  rw [checkSameSpan_iff_rowSpanSubmodule_eq]
  rcases hdist with ⟨hP, hvan⟩
  let ev := restrictEvalMap (s := s) P hP
  let res : ((Fin d → ℝ) → (Fin s → ℝ)) →ₗ[ℝ] (E → (Fin s → ℝ)) := restrictLinearMap E
  set SA : Submodule ℝ (E → (Fin s → ℝ)) :=
    Submodule.span ℝ (Set.range (fun k ↦ E.domRestrict (A k)))
  set SB : Submodule ℝ (E → (Fin s → ℝ)) :=
    Submodule.span ℝ (Set.range (fun k ↦ E.domRestrict (B k)))
  have hmapA : SA.map ev = rowSpanSubmodule (evalRowMatrix P A) := by
    rw [rowSpanSubmodule_def, Submodule.map_span, ← Set.range_comp]; rfl
  have hmapB : SB.map ev = rowSpanSubmodule (evalRowMatrix P B) := by
    rw [rowSpanSubmodule_def, Submodule.map_span, ← Set.range_comp]; rfl
  have hSA_eq : SA = (Submodule.span ℝ (Set.range A)).map res := by
    rw [Submodule.map_span, ← Set.range_comp]; rfl
  have hSB_eq : SB = (Submodule.span ℝ (Set.range B)).map res := by
    rw [Submodule.map_span, ← Set.range_comp]; rfl
  have hinj : ∀ g ∈ SA ⊔ SB, ev g = 0 → g = 0 := by
    intro g hg hevg
    have hsup : SA ⊔ SB =
        (Submodule.span ℝ (Set.range A) ⊔ Submodule.span ℝ (Set.range B)).map res := by
      rw [hSA_eq, hSB_eq, Submodule.map_sup]
    rw [hsup] at hg
    rcases Submodule.mem_map.mp hg with ⟨f, hf, rfl⟩
    have hEqOn : Set.EqOn f 0 E := hvan f hf fun i ↦ funext fun j ↦ congrFun hevg (i, j)
    ext ⟨x, hx⟩ j
    exact congrFun (hEqOn hx) j
  rw [← hmapA, ← hmapB]
  refine ⟨fun heq ↦ le_antisymm ?_ ?_, fun heq ↦ by rw [heq]⟩
  · intro g hg
    have hmem : ev g ∈ SB.map ev := heq ▸ Submodule.mem_map_of_mem hg
    rcases Submodule.mem_map.mp hmem with ⟨g', hg', hgg'⟩
    have hsub : g - g' ∈ SA ⊔ SB :=
      Submodule.sub_mem _ (Submodule.mem_sup_left hg) (Submodule.mem_sup_right hg')
    rwa [sub_eq_zero.mp (hinj (g - g') hsub (by rw [map_sub, hgg', sub_self]))]
  · intro g hg
    have hmem : ev g ∈ SA.map ev := heq.symm ▸ Submodule.mem_map_of_mem hg
    rcases Submodule.mem_map.mp hmem with ⟨g', hg', hgg'⟩
    have hsub : g - g' ∈ SA ⊔ SB :=
      Submodule.sub_mem _ (Submodule.mem_sup_right hg) (Submodule.mem_sup_left hg')
    rwa [sub_eq_zero.mp (hinj (g - g') hsub (by rw [map_sub, hgg', sub_self]))]

end SpanVerification

/-! ### 3. Column-Wise Evaluation Matrix Layout -/

section LiteralAlgorithm

/-- Column-wise evaluation matrix `M_A ∈ ℝ^{n_P × (n · s)}` with sample points indexing rows and
`(function, component)` pairs indexing columns (`M_{i, (k, j)} = A k (P i) j`). -/
@[expose] def literalEvalColMatrix {n np s d : ℕ} (P : Fin np → (Fin d → ℝ))
    (A : Fin n → (Fin d → ℝ) → (Fin s → ℝ)) : Matrix (Fin np) (Fin n × Fin s) ℝ :=
  Matrix.of fun i kj ↦ A kj.1 (P i) kj.2

theorem literalEvalColMatrix_def {n np s d : ℕ} (P : Fin np → (Fin d → ℝ))
    (A : Fin n → (Fin d → ℝ) → (Fin s → ℝ)) :
    literalEvalColMatrix P A = Matrix.of fun i kj ↦ A kj.1 (P i) kj.2 := rfl

@[simp, grind =] theorem literalEvalColMatrix_apply {n np s d : ℕ} (P : Fin np → (Fin d → ℝ))
    (A : Fin n → (Fin d → ℝ) → (Fin s → ℝ)) (i : Fin np) (k : Fin n) (j : Fin s) :
    literalEvalColMatrix P A i (k, j) = A k (P i) j := rfl

/-- Vertical-stacking rank check applied to two equal-sized families (`na = nb = n`) using the
column-wise evaluation matrix `literalEvalColMatrix`. -/
@[expose] def literalCheckSameSpan {n np s d : ℕ} (P : Fin np → (Fin d → ℝ))
    (A B : Fin n → (Fin d → ℝ) → (Fin s → ℝ)) : Prop :=
  (literalEvalColMatrix P A).rank = (literalEvalColMatrix P B).rank ∧
    (literalEvalColMatrix P A).rank =
      (Matrix.fromRows (literalEvalColMatrix P A) (literalEvalColMatrix P B)).rank

theorem literalCheckSameSpan_def {n np s d : ℕ} (P : Fin np → (Fin d → ℝ))
    (A B : Fin n → (Fin d → ℝ) → (Fin s → ℝ)) :
    literalCheckSameSpan P A B =
      ((literalEvalColMatrix P A).rank = (literalEvalColMatrix P B).rank ∧
        (literalEvalColMatrix P A).rank =
          (Matrix.fromRows (literalEvalColMatrix P A) (literalEvalColMatrix P B)).rank) := rfl

end LiteralAlgorithm

/-! ### 4. Same-Cell Element Verification, Soundness, and Span-Check Composition -/

section ElementVerification

variable {d s np : ℕ} {W : Type*} [AddCommGroup W] [Module ℝ W]

/-- Same-cell verification conditions comparing two Ciarlet finite elements `E₀` and `E₁`:
equality of reference cells, equality of local function spaces, equal per-entity DOF counts, and
equality of the restricted spans of basis functions outside `closureSet e` on every sub-entity. -/
@[expose] def verifySameCellVariant (E₀ E₁ : CiarletElement d W) : Prop :=
  ∃ hc : E₀.cell = E₁.cell, E₀.space = E₁.space ∧
    (∀ e : E₁.cell.Entity,
      ((hc ▸ E₀.dual : CiarletDualBasis E₁.cell E₀.space).entityDofIndices e).card =
        (E₁.dual.entityDofIndices e).card) ∧
    ∀ e : E₁.cell.Entity,
      let L₀ : CiarletDualBasis E₁.cell E₀.space := hc ▸ E₀.dual
      Submodule.span ℝ (Set.range fun i : {i : Fin L₀.dim // i ∉ L₀.closureDofIndices e} ↦
        (E₁.cell.entitySet e).domRestrict (L₀.basisFun i.1).1) =
      Submodule.span ℝ (Set.range fun i : {i : Fin E₁.dual.dim // i ∉ E₁.dual.closureDofIndices e} ↦
        (E₁.cell.entitySet e).domRestrict (E₁.dual.basisFun i.1).1)

theorem verifySameCellVariant_def (E₀ E₁ : CiarletElement d W) :
    verifySameCellVariant E₀ E₁ =
      ∃ hc : E₀.cell = E₁.cell, E₀.space = E₁.space ∧
        (∀ e : E₁.cell.Entity,
          ((hc ▸ E₀.dual : CiarletDualBasis E₁.cell E₀.space).entityDofIndices e).card =
            (E₁.dual.entityDofIndices e).card) ∧
        ∀ e : E₁.cell.Entity,
          let L₀ : CiarletDualBasis E₁.cell E₀.space := hc ▸ E₀.dual
          Submodule.span ℝ (Set.range fun i : {i : Fin L₀.dim // i ∉ L₀.closureDofIndices e} ↦
            (E₁.cell.entitySet e).domRestrict (L₀.basisFun i.1).1) =
          Submodule.span ℝ
            (Set.range fun i : {i : Fin E₁.dual.dim // i ∉ E₁.dual.closureDofIndices e} ↦
              (E₁.cell.entitySet e).domRestrict (E₁.dual.basisFun i.1).1) := rfl

/-- Reflexivity of `verifySameCellVariant`. -/
theorem verifySameCellVariant_refl (E : CiarletElement d W) : verifySameCellVariant E E :=
  ⟨rfl, rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- **Soundness of same-cell element verification**: if `verifySameCellVariant E₀ E₁` holds for two
Ciarlet finite elements with values in a real inner product space, then `IsVariant E₀ E₁`. -/
theorem isVariant_of_verifySameCellVariant {W' : Type*}
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W']
    {E₀ E₁ : CiarletElement d W'} (h : verifySameCellVariant E₀ E₁) : IsVariant E₀ E₁ := by
  rcases E₀ with ⟨cell₀, space₀, dual₀⟩; rcases E₁ with ⟨cell₁, space₁, dual₁⟩
  rcases h with ⟨hc, hs, _, hspan⟩; dsimp only at hc hs hspan; subst hc; subst hs
  refine isVariant_of_uncontrolledTrace_eq rfl rfl fun e ↦ ?_
  dsimp only; rw [uncontrolledTrace_eq_span, uncontrolledTrace_eq_span]; exact hspan e

/-- **Closure-span sufficiency for `verifySameCellVariant`**: if `E₀` and `E₁` share the same
reference cell and local function space and have equal closure DOF spans on every sub-entity, then
`verifySameCellVariant E₀ E₁` holds. -/
theorem verifySameCellVariant_of_closureDofSpan_eq {E₀ E₁ : CiarletElement d W}
    (hc : E₀.cell = E₁.cell) (hs : E₀.space = E₁.space)
    (hclosure : ∀ e : E₁.cell.Entity,
      (hc ▸ hs ▸ E₀.dual : CiarletDualBasis E₁.cell E₁.space).closureDofSpan e =
        E₁.dual.closureDofSpan e) :
    verifySameCellVariant E₀ E₁ := by
  rcases E₀ with ⟨cell₀, space₀, dual₀⟩; rcases E₁ with ⟨cell₁, space₁, dual₁⟩
  dsimp only at hc hs hclosure; subst hc; subst hs
  refine ⟨rfl, rfl,
    card_entityDofIndices_eq_of_closureDofSpan_eq dual₀ dual₁ hclosure, fun e ↦ ?_⟩
  dsimp only; rw [← uncontrolledTrace_eq_span, ← uncontrolledTrace_eq_span]
  exact uncontrolledTrace_eq_of_closureDofSpan_eq dual₀ dual₁ e (hclosure e)

/-- Flatten `W`-valued functions on `ℝ^d` into `(Fin s → ℝ)`-valued functions via
`reprW : W ≃ₗ[ℝ] (Fin s → ℝ)`. -/
@[expose] def flattenValueEquiv (reprW : W ≃ₗ[ℝ] (Fin s → ℝ)) :
    ((Fin d → ℝ) → W) ≃ₗ[ℝ] ((Fin d → ℝ) → (Fin s → ℝ)) :=
  { toFun := fun f x ↦ reprW (f x), invFun := fun g x ↦ reprW.symm (g x),
    left_inv := fun f ↦ funext fun x ↦ reprW.symm_apply_apply (f x),
    right_inv := fun g ↦ funext fun x ↦ reprW.apply_symm_apply (g x),
    map_add' := fun f g ↦ funext fun x ↦ reprW.map_add (f x) (g x),
    map_smul' := fun c f ↦ funext fun x ↦ reprW.map_smul c (f x) }

@[simp, grind =] theorem flattenValueEquiv_apply (reprW : W ≃ₗ[ℝ] (Fin s → ℝ))
    (f : (Fin d → ℝ) → W) (x : Fin d → ℝ) : flattenValueEquiv reprW f x = reprW (f x) := rfl

private def flattenRestrictEquiv (E : Set (Fin d → ℝ)) (reprW : W ≃ₗ[ℝ] (Fin s → ℝ)) :
    (E → W) ≃ₗ[ℝ] (E → (Fin s → ℝ)) :=
  { toFun := fun f x ↦ reprW (f x), invFun := fun g x ↦ reprW.symm (g x),
    left_inv := fun f ↦ funext fun x ↦ reprW.symm_apply_apply (f x),
    right_inv := fun g ↦ funext fun x ↦ reprW.apply_symm_apply (g x),
    map_add' := fun f g ↦ funext fun x ↦ reprW.map_add (f x) (g x),
    map_smul' := fun c f ↦ funext fun x ↦ reprW.map_smul c (f x) }

private lemma submodule_eq_of_map_equiv {M N : Type*} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] (e : M ≃ₗ[ℝ] N) {S₁ S₂ : Submodule ℝ M}
    (h : S₁.map e.toLinearMap = S₂.map e.toLinearMap) : S₁ = S₂ := by
  ext x; constructor <;> intro hx
  · rcases Submodule.mem_map.mp (h ▸ Submodule.mem_map_of_mem hx) with ⟨y, hy, hyx⟩
    rwa [← e.injective hyx]
  · rcases Submodule.mem_map.mp (h.symm ▸ Submodule.mem_map_of_mem hx) with ⟨y, hy, hyx⟩
    rwa [← e.injective hyx]

/-- The `reprW`-flattened nodal basis family `Fin L.dim → (Fin d → ℝ) → (Fin s → ℝ)` of `L`. -/
@[expose] noncomputable def flatBasisFamily {cell : PolytopeCell d}
    {space : Submodule ℝ ((Fin d → ℝ) → W)} (reprW : W ≃ₗ[ℝ] (Fin s → ℝ))
    (L : CiarletDualBasis cell space) : Fin L.dim → (Fin d → ℝ) → (Fin s → ℝ) :=
  fun k ↦ flattenValueEquiv reprW (L.basisFun k).1

/-- The finite set of DOF indices of `L` not associated with `closure(e)`. -/
@[expose] def CiarletDualBasis.nonClosureDofIndices {cell : PolytopeCell d}
    {space : Submodule ℝ ((Fin d → ℝ) → W)} (L : CiarletDualBasis cell space)
    (e : cell.Entity) : Finset (Fin L.dim) :=
  Finset.univ.filter fun i ↦ i ∉ L.closureDofIndices e

@[simp, grind =] theorem CiarletDualBasis.mem_nonClosureDofIndices_iff {cell : PolytopeCell d}
    {space : Submodule ℝ ((Fin d → ℝ) → W)} (L : CiarletDualBasis cell space)
    {e : cell.Entity} {i : Fin L.dim} :
    i ∈ L.nonClosureDofIndices e ↔ i ∉ L.closureDofIndices e := by simp [nonClosureDofIndices]

/-- Enumeration equivalence `Fin (L.nonClosureDofIndices e).card ≃ ↥(L.nonClosureDofIndices e)`. -/
@[expose] noncomputable def CiarletDualBasis.nonClosureDofEquiv {cell : PolytopeCell d}
    {space : Submodule ℝ ((Fin d → ℝ) → W)} (L : CiarletDualBasis cell space) (e : cell.Entity) :
    Fin (L.nonClosureDofIndices e).card ≃ L.nonClosureDofIndices e :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe])

/-- The `reprW`-flattened family of nodal basis functions of `L` outside `closure(e)`. -/
@[expose] noncomputable def flatNonClosureBasisFamily {cell : PolytopeCell d}
    {space : Submodule ℝ ((Fin d → ℝ) → W)} (reprW : W ≃ₗ[ℝ] (Fin s → ℝ))
    (L : CiarletDualBasis cell space) (e : cell.Entity) :
    Fin (L.nonClosureDofIndices e).card → (Fin d → ℝ) → (Fin s → ℝ) :=
  fun k ↦ flattenValueEquiv reprW (L.basisFun (L.nonClosureDofEquiv e k).1).1

private lemma span_restrict_flatBasisFamily {cell : PolytopeCell d}
    {space : Submodule ℝ ((Fin d → ℝ) → W)} (reprW : W ≃ₗ[ℝ] (Fin s → ℝ))
    (L : CiarletDualBasis cell space) (E : Set (Fin d → ℝ)) :
    Submodule.span ℝ (Set.range fun k : Fin L.dim ↦ E.domRestrict (flatBasisFamily reprW L k)) =
      (traceSpace space E).map (flattenRestrictEquiv E reprW).toLinearMap := by
  rw [traceSpace_eq_span_basisFun L E, Submodule.map_span, ← Set.range_comp]; rfl

private lemma span_restrict_flatNonClosureBasisFamily {cell : PolytopeCell d}
    {space : Submodule ℝ ((Fin d → ℝ) → W)} (reprW : W ≃ₗ[ℝ] (Fin s → ℝ))
    (L : CiarletDualBasis cell space) (e : cell.Entity) :
    Submodule.span ℝ (Set.range fun k : Fin (L.nonClosureDofIndices e).card ↦
      (cell.entitySet e).domRestrict (flatNonClosureBasisFamily reprW L e k)) =
      (uncontrolledTrace L e).map
        (flattenRestrictEquiv (cell.entitySet e) reprW).toLinearMap := by
  rw [uncontrolledTrace_eq_span L e, Submodule.map_span]; congr 1; ext g; constructor
  · rintro ⟨k, rfl⟩
    let idx := L.nonClosureDofEquiv e k
    exact ⟨(cell.entitySet e).domRestrict (L.basisFun idx.1).1,
      ⟨⟨idx.1, (L.mem_nonClosureDofIndices_iff).mp idx.2⟩, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨⟨i, hi⟩, rfl⟩, rfl⟩
    refine ⟨(L.nonClosureDofEquiv e).symm ⟨i, (L.mem_nonClosureDofIndices_iff).mpr hi⟩, ?_⟩
    simp [flatNonClosureBasisFamily, flattenRestrictEquiv]; rfl

/-- Concrete matrix-rank implementation of same-cell element verification: checks equal reference
cells, equal space dimensions, `checkSameSpan` on `Pcell` for the `reprW`-flattened nodal bases,
equal per-entity DOF counts, and `checkSameSpan` on `Pe e` for the `reprW`-flattened non-closure
basis functions on every sub-entity `e`. -/
@[expose] def verifySameCellBySpan (reprW : W ≃ₗ[ℝ] (Fin s → ℝ)) (E₀ E₁ : CiarletElement d W)
    (Pcell : Fin np → (Fin d → ℝ)) {npe : E₁.cell.Entity → ℕ}
    (Pe : ∀ e : E₁.cell.Entity, Fin (npe e) → (Fin d → ℝ)) : Prop :=
  ∃ hc : E₀.cell = E₁.cell,
    let L₀ : CiarletDualBasis E₁.cell E₀.space := hc ▸ E₀.dual
    E₀.dual.dim = E₁.dual.dim ∧
      checkSameSpan Pcell (flatBasisFamily reprW L₀) (flatBasisFamily reprW E₁.dual) ∧
      (∀ e : E₁.cell.Entity, (L₀.entityDofIndices e).card = (E₁.dual.entityDofIndices e).card) ∧
      ∀ e : E₁.cell.Entity,
        checkSameSpan (Pe e)
          (flatNonClosureBasisFamily reprW L₀ e) (flatNonClosureBasisFamily reprW E₁.dual e)

/-- **Equivalence between matrix-rank span verification and `verifySameCellVariant`**: when `Pcell`
distinguishes `E₀.space ⊔ E₁.space` on `E₁.cell.refCell`, functions in `E₀.space ⊔ E₁.space` are
determined by `E₁.cell.refCell`, and each `Pe e` distinguishes `E₀.space ⊔ E₁.space` on
`E₁.cell.entitySet e`, `verifySameCellBySpan` holds iff `verifySameCellVariant E₀ E₁` holds. -/
theorem verifySameCellBySpan_iff_verifySameCellVariant
    (reprW : W ≃ₗ[ℝ] (Fin s → ℝ)) (E₀ E₁ : CiarletElement d W)
    (Pcell : Fin np → (Fin d → ℝ)) {npe : E₁.cell.Entity → ℕ}
    (Pe : ∀ e : E₁.cell.Entity, Fin (npe e) → (Fin d → ℝ))
    (hPcell : IsDistinguishingPointSet E₁.cell.refCell Pcell
      ((E₀.space ⊔ E₁.space).map (flattenValueEquiv reprW).toLinearMap))
    (href : ∀ f ∈ E₀.space ⊔ E₁.space, Set.EqOn f 0 E₁.cell.refCell → f = 0)
    (hPe : ∀ e : E₁.cell.Entity, IsDistinguishingPointSet (E₁.cell.entitySet e) (Pe e)
      ((E₀.space ⊔ E₁.space).map (flattenValueEquiv reprW).toLinearMap)) :
    verifySameCellBySpan reprW E₀ E₁ Pcell Pe ↔ verifySameCellVariant E₀ E₁ := by
  rcases E₀ with ⟨cell₀, space₀, dual₀⟩; rcases E₁ with ⟨cell₁, space₁, dual₁⟩
  dsimp only at npe Pe hPcell href hPe
  have hle_cell : ∀ (hc : cell₀ = cell₁),
      Submodule.span ℝ (Set.range (flatBasisFamily reprW (hc ▸ dual₀))) ⊔
        Submodule.span ℝ (Set.range (flatBasisFamily reprW dual₁)) ≤
        (space₀ ⊔ space₁).map (flattenValueEquiv reprW).toLinearMap := fun hc ↦ by
    subst hc; refine sup_le ?_ ?_ <;> rw [Submodule.span_le] <;> rintro _ ⟨k, rfl⟩
    · exact Submodule.mem_map_of_mem (Submodule.mem_sup_left (dual₀.basisFun k).2)
    · exact Submodule.mem_map_of_mem (Submodule.mem_sup_right (dual₁.basisFun k).2)
  have hle_ent : ∀ (hc : cell₀ = cell₁) (e : cell₁.Entity),
      Submodule.span ℝ (Set.range (flatNonClosureBasisFamily reprW (hc ▸ dual₀) e)) ⊔
        Submodule.span ℝ (Set.range (flatNonClosureBasisFamily reprW dual₁ e)) ≤
        (space₀ ⊔ space₁).map (flattenValueEquiv reprW).toLinearMap := fun hc e ↦ by
    subst hc; refine sup_le ?_ ?_ <;> rw [Submodule.span_le] <;> rintro _ ⟨k, rfl⟩
    · exact Submodule.mem_map_of_mem (Submodule.mem_sup_left (dual₀.basisFun _).2)
    · exact Submodule.mem_map_of_mem (Submodule.mem_sup_right (dual₁.basisFun _).2)
  constructor
  · rintro ⟨hc, _, hcheck_cell, hcard, hcheck_ent⟩
    dsimp only at hc hcheck_cell hcard hcheck_ent; subst hc
    have hmap_cell := (checkSameSpan_iff_span_restrict_eq cell₀.refCell Pcell
      (flatBasisFamily reprW dual₀) (flatBasisFamily reprW dual₁)
      (hPcell.mono (hle_cell rfl))).mp hcheck_cell
    rw [span_restrict_flatBasisFamily, span_restrict_flatBasisFamily] at hmap_cell
    have htr : traceSpace space₀ cell₀.refCell = traceSpace space₁ cell₀.refCell :=
      submodule_eq_of_map_equiv (flattenRestrictEquiv cell₀.refCell reprW) hmap_cell
    have hsub_le : ∀ (U₀ U₁ : Submodule ℝ ((Fin d → ℝ) → W)),
        U₀ ≤ space₀ ⊔ space₁ → U₁ ≤ space₀ ⊔ space₁ →
        traceSpace U₀ cell₀.refCell = traceSpace U₁ cell₀.refCell → U₀ ≤ U₁ :=
      fun U₀ U₁ hU₀ hU₁ htrU f hf ↦ by
        rcases mem_traceSpace_iff.mp (htrU ▸ mem_traceSpace_iff.mpr ⟨⟨f, hf⟩, rfl⟩) with ⟨g, hg⟩
        have hsub : f - g.1 ∈ space₀ ⊔ space₁ := Submodule.sub_mem _ (hU₀ hf) (hU₁ g.2)
        have hEqOn : Set.EqOn (f - g.1) 0 cell₀.refCell := fun x hx ↦ by
          have hgx : g.1 x = f x := congrFun hg ⟨x, hx⟩; simp [hgx]
        exact sub_eq_zero.mp (href (f - g.1) hsub hEqOn) ▸ g.2
    have hs : space₀ = space₁ := le_antisymm
      (hsub_le space₀ space₁ le_sup_left le_sup_right htr)
      (hsub_le space₁ space₀ le_sup_right le_sup_left htr.symm)
    refine ⟨rfl, hs, hcard, fun e ↦ ?_⟩
    have hmap_ent := (checkSameSpan_iff_span_restrict_eq (cell₀.entitySet e) (Pe e)
      (flatNonClosureBasisFamily reprW dual₀ e) (flatNonClosureBasisFamily reprW dual₁ e)
      ((hPe e).mono (hle_ent rfl e))).mp (hcheck_ent e)
    rw [span_restrict_flatNonClosureBasisFamily, span_restrict_flatNonClosureBasisFamily]
      at hmap_ent
    have hunc : uncontrolledTrace dual₀ e = uncontrolledTrace dual₁ e :=
      submodule_eq_of_map_equiv (flattenRestrictEquiv (cell₀.entitySet e) reprW) hmap_ent
    rwa [uncontrolledTrace_eq_span, uncontrolledTrace_eq_span] at hunc
  · rintro ⟨hc, hs, hcard, hspan⟩
    dsimp only at hc hs hcard hspan; subst hc; subst hs
    refine ⟨rfl, dual₀.dim_eq_of_same_space dual₁, ?_, hcard, fun e ↦ ?_⟩
    · rw [checkSameSpan_iff_span_restrict_eq cell₀.refCell Pcell
        (flatBasisFamily reprW dual₀) (flatBasisFamily reprW dual₁) (hPcell.mono (hle_cell rfl)),
        span_restrict_flatBasisFamily, span_restrict_flatBasisFamily]
    · rw [checkSameSpan_iff_span_restrict_eq (cell₀.entitySet e) (Pe e)
        (flatNonClosureBasisFamily reprW dual₀ e) (flatNonClosureBasisFamily reprW dual₁ e)
        ((hPe e).mono (hle_ent rfl e)),
        span_restrict_flatNonClosureBasisFamily, span_restrict_flatNonClosureBasisFamily,
        uncontrolledTrace_eq_span, uncontrolledTrace_eq_span, hspan e]

/-- **Composition of `checkSameSpan` with same-cell verification**: `verifySameCellBySpan` on
distinguishing sample sets implies `verifySameCellVariant E₀ E₁`. -/
theorem verifySameCellVariant_of_checkSameSpan (reprW : W ≃ₗ[ℝ] (Fin s → ℝ))
    {E₀ E₁ : CiarletElement d W} (Pcell : Fin np → (Fin d → ℝ)) {npe : E₁.cell.Entity → ℕ}
    (Pe : ∀ e : E₁.cell.Entity, Fin (npe e) → (Fin d → ℝ))
    (hPcell : IsDistinguishingPointSet E₁.cell.refCell Pcell
      ((E₀.space ⊔ E₁.space).map (flattenValueEquiv reprW).toLinearMap))
    (href : ∀ f ∈ E₀.space ⊔ E₁.space, Set.EqOn f 0 E₁.cell.refCell → f = 0)
    (hPe : ∀ e : E₁.cell.Entity, IsDistinguishingPointSet (E₁.cell.entitySet e) (Pe e)
      ((E₀.space ⊔ E₁.space).map (flattenValueEquiv reprW).toLinearMap))
    (hcheck : verifySameCellBySpan reprW E₀ E₁ Pcell Pe) : verifySameCellVariant E₀ E₁ :=
  (verifySameCellBySpan_iff_verifySameCellVariant reprW E₀ E₁ Pcell Pe hPcell href hPe).mp hcheck

/-- **End-to-end soundness of point-evaluation element verification**: under a real inner product,
`verifySameCellBySpan` on distinguishing sample sets implies `IsVariant E₀ E₁`. -/
theorem isVariant_of_checkSameSpan {W' : Type*} [NormedAddCommGroup W'] [InnerProductSpace ℝ W']
    (reprW : W' ≃ₗ[ℝ] (Fin s → ℝ)) {E₀ E₁ : CiarletElement d W'}
    (Pcell : Fin np → (Fin d → ℝ)) {npe : E₁.cell.Entity → ℕ}
    (Pe : ∀ e : E₁.cell.Entity, Fin (npe e) → (Fin d → ℝ))
    (hPcell : IsDistinguishingPointSet E₁.cell.refCell Pcell
      ((E₀.space ⊔ E₁.space).map (flattenValueEquiv reprW).toLinearMap))
    (href : ∀ f ∈ E₀.space ⊔ E₁.space, Set.EqOn f 0 E₁.cell.refCell → f = 0)
    (hPe : ∀ e : E₁.cell.Entity, IsDistinguishingPointSet (E₁.cell.entitySet e) (Pe e)
      ((E₀.space ⊔ E₁.space).map (flattenValueEquiv reprW).toLinearMap))
    (hcheck : verifySameCellBySpan reprW E₀ E₁ Pcell Pe) : IsVariant E₀ E₁ :=
  isVariant_of_verifySameCellVariant
    (verifySameCellVariant_of_checkSameSpan reprW Pcell Pe hPcell href hPe hcheck)

end ElementVerification

/-! ### 5. Cross-Cell Reference Isomorphisms and Element Pushforwards -/

section CrossCellVerification

variable {d : ℕ} {W : Type*} [AddCommGroup W] [Module ℝ W]

/-- An affine-geometric isomorphism between two `d`-dimensional reference polytope cells `cell₀`
and `cell₁`, matching reference cell sets, sub-entity sets, dimensions, and closure incidence. -/
structure PolytopeCellIso (cell₀ cell₁ : PolytopeCell d) where
  /-- Affine isomorphism of `ℝ^d` mapping `cell₀` onto `cell₁`. -/
  map : (Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ)
  /-- The affine map sends `cell₀.refCell` onto `cell₁.refCell`. -/
  map_refCell : map '' cell₀.refCell = cell₁.refCell
  /-- Bijection between sub-entities of `cell₀` and sub-entities of `cell₁`. -/
  entityEquiv : cell₀.Entity ≃ cell₁.Entity
  /-- The affine map sends each sub-entity set of `cell₀` onto that of `cell₁`. -/
  map_entitySet : ∀ e, map '' cell₀.entitySet e = cell₁.entitySet (entityEquiv e)
  /-- Sub-entity topological dimensions are preserved. -/
  entityDim_eq : ∀ e, cell₁.entityDim (entityEquiv e) = cell₀.entityDim e
  /-- Sub-entity closure incidence is preserved. -/
  closureSet_eq : ∀ e e',
    e' ∈ cell₀.closureSet e ↔ entityEquiv e' ∈ cell₁.closureSet (entityEquiv e)

/-- Identity `PolytopeCellIso` on a reference polytope cell `cell`. -/
@[expose] def PolytopeCellIso.refl (cell : PolytopeCell d) : PolytopeCellIso cell cell where
  map := AffineEquiv.refl ℝ (Fin d → ℝ); map_refCell := by simp
  entityEquiv := Equiv.refl cell.Entity; map_entitySet _ := by simp
  entityDim_eq _ := rfl; closureSet_eq _ _ := Iff.rfl

/-- Sub-entity locality condition for pushing forward functions along `iso : PolytopeCellIso`. -/
abbrev IsEntityLocalPushforward {cell₀ cell₁ : PolytopeCell d} (iso : PolytopeCellIso cell₀ cell₁)
    (push : ((Fin d → ℝ) → W) → ((Fin d → ℝ) → W)) : Prop :=
  ∀ (p q : (Fin d → ℝ) → W) (e : cell₀.Entity),
    Set.EqOn (push p) (push q) (cell₁.entitySet (iso.entityEquiv e)) →
      Set.EqOn p q (cell₀.entitySet e)

/-- Linear isomorphism between a subspace `space` and its image `space.map push.toLinearMap`
under an ambient linear equivalence `push`. -/
@[expose] def pushSpaceEquiv (space : Submodule ℝ ((Fin d → ℝ) → W))
    (push : ((Fin d → ℝ) → W) ≃ₗ[ℝ] ((Fin d → ℝ) → W)) :
    space ≃ₗ[ℝ] space.map push.toLinearMap :=
  { toFun := fun p ↦ ⟨push p.1, Submodule.mem_map_of_mem p.2⟩,
    invFun := fun q ↦ ⟨push.symm q.1, by
      rcases Submodule.mem_map.mp q.2 with ⟨p, hp, hpq⟩; simpa [← hpq] using hp⟩,
    left_inv := fun p ↦ Subtype.ext (push.symm_apply_apply p.1),
    right_inv := fun q ↦ Subtype.ext (push.apply_symm_apply q.1),
    map_add' := fun p q ↦ Subtype.ext (push.map_add p.1 q.1),
    map_smul' := fun c p ↦ Subtype.ext (push.map_smul c p.1) }

/-- Push forward a Ciarlet finite element `E₀` onto another reference cell `cell₁` along a cell
isomorphism `iso : PolytopeCellIso E₀.cell cell₁` and a sub-entity-local linear function-space
isomorphism `push`. -/
@[expose] def CiarletElement.pushforward {cell₁ : PolytopeCell d} (E₀ : CiarletElement d W)
    (iso : PolytopeCellIso E₀.cell cell₁) (push : ((Fin d → ℝ) → W) ≃ₗ[ℝ] ((Fin d → ℝ) → W))
    (hloc : IsEntityLocalPushforward iso push) : CiarletElement d W where
  cell := cell₁
  space := E₀.space.map push.toLinearMap
  dual :=
    { dim := E₀.dual.dim
      dofs := fun i ↦ (E₀.dual.dofs i).comp (pushSpaceEquiv E₀.space push).symm.toLinearMap
      evalBijective :=
        E₀.dual.evalBijective.comp (pushSpaceEquiv E₀.space push).symm.bijective
      entityOf := fun i ↦ iso.entityEquiv (E₀.dual.entityOf i)
      dof_local := fun i q₁ q₂ hEq ↦ by
        let p₁ := (pushSpaceEquiv E₀.space push).symm q₁
        let p₂ := (pushSpaceEquiv E₀.space push).symm q₂
        have hp₁ : push p₁.1 = q₁.1 := push.apply_symm_apply q₁.1
        have hp₂ : push p₂.1 = q₂.1 := push.apply_symm_apply q₂.1
        exact E₀.dual.dof_local i p₁ p₂
          (hloc p₁.1 p₂.1 (E₀.dual.entityOf i) (by rwa [hp₁, hp₂])) }

@[simp, grind =] theorem CiarletElement.pushforward_cell {cell₁ : PolytopeCell d}
    (E₀ : CiarletElement d W) (iso : PolytopeCellIso E₀.cell cell₁)
    (push : ((Fin d → ℝ) → W) ≃ₗ[ℝ] ((Fin d → ℝ) → W)) (hloc : IsEntityLocalPushforward iso push) :
    (E₀.pushforward iso push hloc).cell = cell₁ := rfl

@[simp, grind =] theorem CiarletElement.pushforward_space {cell₁ : PolytopeCell d}
    (E₀ : CiarletElement d W) (iso : PolytopeCellIso E₀.cell cell₁)
    (push : ((Fin d → ℝ) → W) ≃ₗ[ℝ] ((Fin d → ℝ) → W)) (hloc : IsEntityLocalPushforward iso push) :
    (E₀.pushforward iso push hloc).space = E₀.space.map push.toLinearMap := rfl

/-- The nodal basis functions of `E₀.pushforward iso push hloc` are the `push`-images of the nodal
basis functions of `E₀`. -/
@[simp] theorem CiarletElement.pushforward_basisFun {cell₁ : PolytopeCell d}
    (E₀ : CiarletElement d W) (iso : PolytopeCellIso E₀.cell cell₁)
    (push : ((Fin d → ℝ) → W) ≃ₗ[ℝ] ((Fin d → ℝ) → W)) (hloc : IsEntityLocalPushforward iso push)
    (j : Fin E₀.dual.dim) :
    ((E₀.pushforward iso push hloc).dual.basisFun j).1 = push (E₀.dual.basisFun j).1 := by
  let E₁ := E₀.pushforward iso push hloc
  let j₁ : Fin E₁.dual.dim := j
  let q₁ : E₁.space := pushSpaceEquiv E₀.space push (E₀.dual.basisFun j)
  have heq : E₁.dual.basisFun j₁ = q₁ := by
    apply E₁.dual.evalEquiv.injective; ext i
    exact (E₁.dual.dofs_basisFun i j₁).trans
      ((E₀.dual.dofs_basisFun i j).symm.trans
        (congrArg (E₀.dual.dofs i)
          ((pushSpaceEquiv E₀.space push).symm_apply_apply (E₀.dual.basisFun j)).symm))
  exact congrArg Subtype.val heq

/-- Scalar / identity pushforward `FiniteElement.idPushforward` along `Φ : X ≃ Y` as a
`LinearEquiv`. -/
@[expose] def idPushforwardEquiv {X Y : Type*} (Φ : X ≃ Y) : (X → W) ≃ₗ[ℝ] (Y → W) :=
  LinearEquiv.ofLinearMap
    (FiniteElement.idPushforward (R := ℝ) Φ)
    (FiniteElement.idPushforward (R := ℝ) Φ.symm)
    (FiniteElement.idPushforward_comp_symm (R := ℝ) (V := W) Φ)
    (FiniteElement.idPushforward_symm_comp (R := ℝ) (V := W) Φ)

@[simp, grind =] theorem idPushforwardEquiv_apply {X Y : Type*} (Φ : X ≃ Y) (f : X → W) (y : Y) :
    idPushforwardEquiv Φ f y = f (Φ.symm y) := rfl

/-- The identity pushforward `idPushforwardEquiv iso.map.toEquiv` along `iso : PolytopeCellIso`
satisfies the sub-entity locality condition required by `CiarletElement.pushforward`. -/
theorem CiarletElement.pushforward_idPushforward_locality {cell₀ cell₁ : PolytopeCell d}
    (iso : PolytopeCellIso cell₀ cell₁) :
    IsEntityLocalPushforward (W := W) iso (idPushforwardEquiv (W := W) iso.map.toEquiv) := by
  intro p q e h x hx
  have hx' : iso.map x ∈ cell₁.entitySet (iso.entityEquiv e) := by
    rw [← iso.map_entitySet e]; exact ⟨x, hx, rfl⟩
  simpa [idPushforwardEquiv_apply] using h hx'

/-- Cross-cell verification condition comparing `E₀` (pushed forward to `E₁.cell` along `iso` and
`push`) against `E₁`. -/
@[expose]
def verifyCrossCellVariant (E₀ E₁ : CiarletElement d W) (iso : PolytopeCellIso E₀.cell E₁.cell)
    (push : ((Fin d → ℝ) → W) ≃ₗ[ℝ] ((Fin d → ℝ) → W))
    (hloc : IsEntityLocalPushforward iso push) : Prop :=
  verifySameCellVariant (E₀.pushforward iso push hloc) E₁

theorem verifyCrossCellVariant_def (E₀ E₁ : CiarletElement d W)
    (iso : PolytopeCellIso E₀.cell E₁.cell) (push : ((Fin d → ℝ) → W) ≃ₗ[ℝ] ((Fin d → ℝ) → W))
    (hloc : IsEntityLocalPushforward iso push) :
    verifyCrossCellVariant E₀ E₁ iso push hloc =
      verifySameCellVariant (E₀.pushforward iso push hloc) E₁ := rfl

/-- **Soundness of cross-cell element verification**: if `verifyCrossCellVariant` holds, then `E₁`
is a variant of `E₀.pushforward iso push hloc`. -/
theorem isVariant_pushforward_of_verifyCrossCellVariant {W' : Type*}
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W']
    {E₀ E₁ : CiarletElement d W'} {iso : PolytopeCellIso E₀.cell E₁.cell}
    {push : ((Fin d → ℝ) → W') ≃ₗ[ℝ] ((Fin d → ℝ) → W')}
    {hloc : IsEntityLocalPushforward iso push}
    (h : verifyCrossCellVariant E₀ E₁ iso push hloc) :
    IsVariant (E₀.pushforward iso push hloc) E₁ :=
  isVariant_of_verifySameCellVariant h

end CrossCellVerification

end Papers.arxiv_2506_20188
