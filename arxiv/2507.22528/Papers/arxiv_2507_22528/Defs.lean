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

public import PaperLib.Algebra.Tropical.NewtonPolytope
public import PaperLib.Combinatorics.SymmetricFunction.SkewSchur
public import PaperLib.Combinatorics.Young.SuperTableau
public import PaperLib.Optimization.IntegerProgramming.Basic

import TauCeti.Combinatorics.Enumerative.Partition.Conjugate
import TauCeti.Combinatorics.Young.Diagram
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Symmetric

/-!
# Supersymmetric Schur Polynomials, Hook Inequalities, and Alphabet Splitting

This module sets up the core objects for the formalization of `arXiv:2507.22528v2`
(*Supersymmetric Schur polynomials have saturated Newton polytopes*, Dang Tuan Hiep and
Khai-Hoan Nguyen-Dang):

* **Tableau weights and alphabet splitting**: `tCount`, `uCount`, and `superWeight` on
  `SuperYoungTableau k ℓ lam`, together with the canonical weight-preserving bijection
  `superYoungTableauSplitEquiv` between `SuperYoungTableau k ℓ lam` and triples
  `(μ ≤ lam, P : TauCeti.BoundedSSYT k μ, Q : TauCeti.BoundedSkewSSYT ℓ μ^t lam^t)`.
* **Supersymmetric Schur polynomials and Schur expansion**: `superSchurPoly k ℓ R lam`, the
  classical expansion `superSchurPoly_eq_sum_schur_mul_skewSchur`, independent symmetry in the
  `x`- and `y`-alphabets (`isSymmetric_superSchurPoly_left`, `isSymmetric_superSchurPoly_right`),
  and the `ℓ = 0` specialization (`superYoungTableauZeroRightEquiv`, `superSchurPoly_zero_right`,
  `aeval_zero_right_superSchurPoly`).
* **Hook capacities and inequalities**: `SatisfiesHookInequalities`, `hookCap`,
  `SatisfiesJointHookInequalities`, `HasSaturatedNewtonPolytope`, and variable-renaming invariance
  `hasSaturatedNewtonPolytope_rename_iff`.

## Main declarations

* `tCount`, `uCount`, `superWeight`, `superYoungTableauSplitEquiv`,
  `superYoungTableauZeroRightEquiv`, `superYoungTableauZeroRightEquiv_weight`
* `superSchurPoly`, `superSchurPoly_eq_sum_schur_mul_skewSchur`, `superSchurPoly_zero_right`,
  `aeval_zero_right_superSchurPoly`, `isSymmetric_superSchurPoly_left`,
  `isSymmetric_superSchurPoly_right`
* `SatisfiesHookInequalities`, `hookCap`, `SatisfiesJointHookInequalities`,
  `HasSaturatedNewtonPolytope`, `hasSaturatedNewtonPolytope_rename_iff`

## Source correspondence

Formalization of `SuperSchur.tex` (`arXiv:2507.22528v2`):

* Eq. `\eqref{SchurExpansion}` (L93-95): `superSchurPoly_eq_sum_schur_mul_skewSchur`.
* Definition (L171-177): `SuperYoungTableau` (`PaperLib.Combinatorics.Young.SuperTableau`),
  `tCount`, `uCount`, `superWeight`.
* Definition (L215-230): `SatisfiesHookInequalities`, `hookCap`,
  `SatisfiesJointHookInequalities`.
* Definition `\label{def:S-lambda}` (L271-292): `superSchurPoly`.
* Specialization `\ell = 0` (L332-340): `superYoungTableauZeroRightEquiv`,
  `superYoungTableauZeroRightEquiv_weight`, `superSchurPoly_zero_right`,
  `aeval_zero_right_superSchurPoly`.
* SNP definition (L74-76): `HasSaturatedNewtonPolytope`, `hasSaturatedNewtonPolytope_rename_iff`.

## Formalization notes

See `Papers/arxiv_2507_22528/README.md` (`## Formalization Notes`) and
`Papers/arxiv_2507_22528/Errata.lean` for full details on how `SatisfiesHookInequalities` must be
strengthened to `SatisfiesJointHookInequalities` to characterize the true support of
`superSchurPoly`.
-/

public section

namespace Papers.arxiv_2507_22528

open Finset MvPolynomial TauCeti

/-! ### Super-tableau weights and alphabet splitting -/

section SuperWeight

/-- Multiplicity of the even (`t`-alphabet) letter `i : Fin k` in a `(k, ℓ)`-semistandard
Young tableau `T` of shape `lam`. -/
def tCount {k ℓ : ℕ} {lam : YoungDiagram} (T : SuperYoungTableau k ℓ lam) (i : Fin k) : ℕ :=
  (lam.cells.filter fun c ↦ T c.1 c.2 = i.1).card

/-- Definitional unfolding of `tCount`. -/
theorem tCount_def {k ℓ : ℕ} {lam : YoungDiagram} (T : SuperYoungTableau k ℓ lam) (i : Fin k) :
    tCount T i = (lam.cells.filter fun c ↦ T c.1 c.2 = i.1).card :=
  (rfl)

/-- Multiplicity of the odd (`u`-alphabet) letter `j : Fin ℓ` (`k + j` in `Fin (k + ℓ)`) in a
`(k, ℓ)`-semistandard Young tableau `T` of shape `lam`. -/
def uCount {k ℓ : ℕ} {lam : YoungDiagram} (T : SuperYoungTableau k ℓ lam) (j : Fin ℓ) : ℕ :=
  (lam.cells.filter fun c ↦ T c.1 c.2 = k + j.1).card

/-- Definitional unfolding of `uCount`. -/
theorem uCount_def {k ℓ : ℕ} {lam : YoungDiagram} (T : SuperYoungTableau k ℓ lam) (j : Fin ℓ) :
    uCount T j = (lam.cells.filter fun c ↦ T c.1 c.2 = k + j.1).card :=
  (rfl)

/-- Total content weight vector of `T : SuperYoungTableau k ℓ lam` as a finitely supported exponent
vector on `Fin k ⊕ Fin ℓ`. -/
noncomputable def superWeight {k ℓ : ℕ} {lam : YoungDiagram} (T : SuperYoungTableau k ℓ lam) :
    Fin k ⊕ Fin ℓ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim (tCount T) (uCount T))

/-- Definitional unfolding of `superWeight`. -/
theorem superWeight_def {k ℓ : ℕ} {lam : YoungDiagram} (T : SuperYoungTableau k ℓ lam) :
    superWeight T = Finsupp.equivFunOnFinite.symm (Sum.elim (tCount T) (uCount T)) :=
  (rfl)

/-- Evaluation of `superWeight T` on `Sum.inl i`. -/
@[simp, grind =]
theorem superWeight_inl {k ℓ : ℕ} {lam : YoungDiagram} (T : SuperYoungTableau k ℓ lam) (i : Fin k) :
    superWeight T (Sum.inl i) = tCount T i := by
  rw [superWeight_def]
  rfl

/-- Evaluation of `superWeight T` on `Sum.inr j`. -/
@[simp, grind =]
theorem superWeight_inr {k ℓ : ℕ} {lam : YoungDiagram} (T : SuperYoungTableau k ℓ lam) (j : Fin ℓ) :
    superWeight T (Sum.inr j) = uCount T j := by
  rw [superWeight_def]
  rfl

/-- The sum of all `t`- and `u`-multiplicities of `T : SuperYoungTableau k ℓ lam` equals
`lam.card`. -/
theorem sum_tCount_add_sum_uCount {k ℓ : ℕ} {lam : YoungDiagram} (T : SuperYoungTableau k ℓ lam) :
    ∑ i : Fin k, tCount T i + ∑ j : Fin ℓ, uCount T j = lam.card := by
  have hsum : ∑ n ∈ Finset.range (k + ℓ),
      (lam.cells.filter fun c ↦ T c.1 c.2 = n).card = lam.card := by
    symm
    refine Finset.card_eq_sum_card_fiberwise fun c hc ↦ ?_
    exact Finset.mem_range.mpr (T.entry_lt ((YoungDiagram.mem_cells _).mp hc))
  rw [Finset.sum_range_add] at hsum
  have h1 : ∑ i : Fin k, tCount T i =
      ∑ n ∈ Finset.range k, (lam.cells.filter fun c ↦ T c.1 c.2 = n).card := by
    simp_rw [tCount_def]
    rw [Fin.sum_univ_eq_sum_range (fun n ↦ (lam.cells.filter fun c ↦ T c.1 c.2 = n).card) k]
  have h2 : ∑ j : Fin ℓ, uCount T j =
      ∑ n ∈ Finset.range ℓ, (lam.cells.filter fun c ↦ T c.1 c.2 = k + n).card := by
    simp_rw [uCount_def]
    rw [Fin.sum_univ_eq_sum_range (fun n ↦ (lam.cells.filter fun c ↦ T c.1 c.2 = k + n).card) ℓ]
  omega

/-- The degree sum of `superWeight T` equals `lam.card`. -/
theorem sum_superWeight {k ℓ : ℕ} {lam : YoungDiagram} (T : SuperYoungTableau k ℓ lam) :
    ∑ e : Fin k ⊕ Fin ℓ, superWeight T e = lam.card := by
  rw [Fintype.sum_sum_type]
  simpa only [superWeight_inl, superWeight_inr] using sum_tCount_add_sum_uCount T

end SuperWeight

/-! ### Alphabet-splitting bijection for `(k, ℓ)`-semistandard tableaux -/

section SplitSuperTableau

/-- The subdiagram of `lam` consisting of all cells carrying an even (`< k`) letter in `T`. -/
def splitEvenShape {k ℓ : ℕ} {lam : YoungDiagram} (T : SuperYoungTableau k ℓ lam) :
    YoungDiagram where
  cells := lam.cells.filter fun c ↦ T c.1 c.2 < k
  isLowerSet := by
    rintro c₁ c₂ hc hc₂
    simp only [Finset.coe_filter, YoungDiagram.mem_cells, Set.mem_ofPred_eq] at hc₂ ⊢
    exact ⟨lam.isLowerSet hc hc₂.1, (T.entry_le_of_le hc.1 hc.2 hc₂.1).trans_lt hc₂.2⟩

/-- Membership characterization for `splitEvenShape T`. -/
@[simp, grind =]
theorem mem_splitEvenShape {k ℓ : ℕ} {lam : YoungDiagram} (T : SuperYoungTableau k ℓ lam)
    {c : ℕ × ℕ} :
    c ∈ splitEvenShape T ↔ c ∈ lam ∧ T c.1 c.2 < k :=
  Finset.mem_filter

/-- `splitEvenShape T` is a subdiagram of `lam`. -/
theorem splitEvenShape_le {k ℓ : ℕ} {lam : YoungDiagram} (T : SuperYoungTableau k ℓ lam) :
    splitEvenShape T ≤ lam :=
  fun _ hc ↦ (mem_splitEvenShape T).mp hc |>.1

/-- Restrict `T : SuperYoungTableau k ℓ lam` to its even (`< k`) cells as a `BoundedSSYT k`. -/
def splitEven {k ℓ : ℕ} {lam : YoungDiagram} (T : SuperYoungTableau k ℓ lam) :
    BoundedSSYT k (splitEvenShape T) :=
  let S : _root_.SemistandardYoungTableau (splitEvenShape T) :=
    { entry := fun i j ↦ if (i, j) ∈ splitEvenShape T then T i j else 0
      row_weak' := fun {i j₁ j₂} hj hc₂ ↦ by
        have hc₁ : (i, j₁) ∈ splitEvenShape T :=
          (splitEvenShape T).up_left_mem le_rfl hj.le hc₂
        rw [ite_eq_left hc₁, ite_eq_left hc₂]
        exact T.row_weak hj ((mem_splitEvenShape T).mp hc₂).1
      col_strict' := fun {i₁ i₂ j} hi hc₂ ↦ by
        have hc₁ : (i₁, j) ∈ splitEvenShape T :=
          (splitEvenShape T).up_left_mem hi.le le_rfl hc₂
        rw [ite_eq_left hc₁, ite_eq_left hc₂]
        exact T.col_strict_even hi ((mem_splitEvenShape T).mp hc₂).1
          ((mem_splitEvenShape T).mp hc₂).2
      zeros' := fun hc ↦ ite_eq_right hc }
  ⟨S, fun i j hc ↦ by
    change (if (i, j) ∈ splitEvenShape T then T i j else 0) < k
    rw [ite_eq_left hc]
    exact ((mem_splitEvenShape T).mp hc).2⟩

/-- Coordinate evaluation of `splitEven T`. -/
@[simp, grind =]
theorem splitEven_apply {k ℓ : ℕ} {lam : YoungDiagram} (T : SuperYoungTableau k ℓ lam) (i j : ℕ) :
    (splitEven T).1 i j = if (i, j) ∈ lam ∧ T i j < k then T i j else 0 := by
  change (if (i, j) ∈ splitEvenShape T then T i j else 0) = _
  simp only [mem_splitEvenShape]

/-- Shift and transpose the odd (`≥ k`) cells of `T` into a `BoundedSkewSSYT ℓ` of shape
`lam^t / (splitEvenShape T)^t`. -/
def splitOdd {k ℓ : ℕ} {lam : YoungDiagram} (T : SuperYoungTableau k ℓ lam) :
    BoundedSkewSSYT ℓ (splitEvenShape T).transpose lam.transpose :=
  let inner := (splitEvenShape T).transpose
  let outer := lam.transpose
  let hle : inner ≤ outer := YoungDiagram.transpose_mono (splitEvenShape_le T)
  let S : SkewSemistandardYoungTableau inner outer :=
    { entry := fun j i ↦ if (i, j) ∈ lam ∧ k ≤ T i j then T i j - k else 0
      le := hle
      row_weak' := fun {j i₁ i₂} hi h₁ h₂ ↦ by
        rw [YoungDiagram.mem_transpose] at h₂
        change (i₂, j) ∈ lam at h₂
        have h₂' : k ≤ T i₂ j := by
          by_contra hlt
          exact h₁ (YoungDiagram.mem_transpose.mpr
            ((splitEvenShape T).up_left_mem hi.le le_rfl
              ((mem_splitEvenShape T).mpr ⟨h₂, not_le.mp hlt⟩)))
        have h₁_mem : (i₁, j) ∈ lam := lam.up_left_mem hi.le le_rfl h₂
        have h₁_ge : k ≤ T i₁ j := by
          by_contra hlt
          exact h₁ (YoungDiagram.mem_transpose.mpr
            ((mem_splitEvenShape T).mpr ⟨h₁_mem, not_le.mp hlt⟩))
        rw [ite_eq_left ⟨h₁_mem, h₁_ge⟩, ite_eq_left ⟨h₂, h₂'⟩]
        exact Nat.sub_le_sub_right (T.col_weak hi h₂) k
      col_strict' := fun {j₁ j₂ i} hj h₁ h₂ ↦ by
        rw [YoungDiagram.mem_transpose] at h₂
        change (i, j₂) ∈ lam at h₂
        have h₁_mem : (i, j₁) ∈ lam := lam.up_left_mem le_rfl hj.le h₂
        have h₁_ge : k ≤ T i j₁ := by
          by_contra hlt
          exact h₁ (YoungDiagram.mem_transpose.mpr
            ((mem_splitEvenShape T).mpr ⟨h₁_mem, not_le.mp hlt⟩))
        have hlt_entry : T i j₁ < T i j₂ := T.row_strict_odd hj h₂ h₁_ge
        have h₂_ge : k ≤ T i j₂ := h₁_ge.trans hlt_entry.le
        rw [ite_eq_left ⟨h₁_mem, h₁_ge⟩, ite_eq_left ⟨h₂, h₂_ge⟩]
        omega
      zeros_inner' := fun {j i} hc ↦ by
        rw [YoungDiagram.mem_transpose, mem_splitEvenShape T] at hc
        exact ite_eq_right fun h ↦ absurd hc.2 (not_lt.mpr h.2)
      zeros' := fun {j i} hc ↦ by
        rw [YoungDiagram.mem_transpose] at hc
        exact ite_eq_right fun h ↦ hc h.1 }
  ⟨S, fun j i hc ↦ by
    rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells,
      YoungDiagram.mem_transpose, YoungDiagram.mem_transpose, mem_splitEvenShape T] at hc
    change ((i, j) ∈ lam ∧ ¬ ((i, j) ∈ lam ∧ T i j < k)) at hc
    have hge : k ≤ T i j := by
      by_contra hlt
      exact hc.2 ⟨hc.1, not_le.mp hlt⟩
    change (if (i, j) ∈ lam ∧ k ≤ T i j then T i j - k else 0) < ℓ
    rw [ite_eq_left ⟨hc.1, hge⟩]
    have hlt := T.entry_lt hc.1
    omega⟩

/-- Coordinate evaluation of `splitOdd T`. -/
@[simp, grind =]
theorem splitOdd_apply {k ℓ : ℕ} {lam : YoungDiagram} (T : SuperYoungTableau k ℓ lam) (j i : ℕ) :
    (splitOdd T).1 j i = if (i, j) ∈ lam ∧ k ≤ T i j then T i j - k else 0 :=
  (rfl)

/-- Glue a `BoundedSSYT k μ` and a `BoundedSkewSSYT ℓ μ^t lam^t` (`μ ≤ lam`) into a
`SuperYoungTableau k ℓ lam` by placing `P` on `μ` and `k + Q^t` on `lam \ μ`. -/
def glueSuperTableau {k ℓ : ℕ} {μ lam : YoungDiagram} (hμ : μ ≤ lam) (P : BoundedSSYT k μ)
    (Q : BoundedSkewSSYT ℓ μ.transpose lam.transpose) : SuperYoungTableau k ℓ lam where
  entry i j := if (i, j) ∈ μ then P.1 i j else if (i, j) ∈ lam then k + Q.1 j i else 0
  entry_lt' {i j} hc := by
    by_cases h1 : (i, j) ∈ μ
    · rw [ite_eq_left h1]
      exact (P.entry_lt h1).trans_le (Nat.le_add_right k ℓ)
    · rw [ite_eq_right h1, ite_eq_left hc]
      have hqt : (j, i) ∈ lam.transpose.cells \ μ.transpose.cells := by
        rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells,
          YoungDiagram.mem_transpose, YoungDiagram.mem_transpose]
        exact ⟨hc, h1⟩
      have hq := Q.entry_lt hqt
      omega
  row_weak' {i j₁ j₂} hj h₂ := by
    have h₁ := lam.up_left_mem le_rfl hj.le h₂
    by_cases hm₂ : (i, j₂) ∈ μ
    · rw [ite_eq_left (μ.up_left_mem le_rfl hj.le hm₂), ite_eq_left hm₂]
      exact P.1.row_weak hj hm₂
    · rw [ite_eq_right hm₂, ite_eq_left h₂]
      by_cases hm₁ : (i, j₁) ∈ μ
      · rw [ite_eq_left hm₁]
        exact (P.entry_lt hm₁).le.trans (Nat.le_add_right k _)
      · rw [ite_eq_right hm₁, ite_eq_left h₁]
        exact Nat.add_le_add_left
          (Q.1.col_strict hj (YoungDiagram.mem_transpose.not.mpr hm₁)
            (YoungDiagram.mem_transpose.mpr h₂)).le k
  col_weak' {i₁ i₂ j} hi h₂ := by
    have h₁ := lam.up_left_mem hi.le le_rfl h₂
    by_cases hm₂ : (i₂, j) ∈ μ
    · rw [ite_eq_left (μ.up_left_mem hi.le le_rfl hm₂), ite_eq_left hm₂]
      exact (P.1.col_strict hi hm₂).le
    · rw [ite_eq_right hm₂, ite_eq_left h₂]
      by_cases hm₁ : (i₁, j) ∈ μ
      · rw [ite_eq_left hm₁]
        exact (P.entry_lt hm₁).le.trans (Nat.le_add_right k _)
      · rw [ite_eq_right hm₁, ite_eq_left h₁]
        exact Nat.add_le_add_left (Q.1.row_weak hi (YoungDiagram.mem_transpose.mpr h₂)) k
  row_strict_odd' {i j₁ j₂} hj h₂ hodd := by
    have h₁ := lam.up_left_mem le_rfl hj.le h₂
    have hm₁ : (i, j₁) ∉ μ := by
      intro hm
      rw [ite_eq_left hm] at hodd
      exact absurd (P.entry_lt hm) (not_lt.mpr hodd)
    have hm₂ : (i, j₂) ∉ μ := fun hm ↦ hm₁ (μ.up_left_mem le_rfl hj.le hm)
    rw [ite_eq_right hm₁, ite_eq_left h₁,
      ite_eq_right hm₂, ite_eq_left h₂]
    exact Nat.add_lt_add_left
      (Q.1.col_strict hj (YoungDiagram.mem_transpose.not.mpr hm₁)
        (YoungDiagram.mem_transpose.mpr h₂)) k
  col_strict_even' {i₁ i₂ j} hi h₂ heven := by
    have hm₂ : (i₂, j) ∈ μ := by
      by_contra hnot
      rw [ite_eq_right hnot, ite_eq_left h₂] at heven
      omega
    have hm₁ : (i₁, j) ∈ μ := μ.up_left_mem hi.le le_rfl hm₂
    rw [ite_eq_left hm₁, ite_eq_left hm₂]
    exact P.1.col_strict hi hm₂
  zeros' {i j} hc := by
    rw [ite_eq_right (fun hm ↦ hc (hμ hm)), ite_eq_right hc]

/-- Pointwise evaluation of `glueSuperTableau`. -/
@[simp, grind =]
theorem glueSuperTableau_apply {k ℓ : ℕ} {μ lam : YoungDiagram} (hμ : μ ≤ lam)
    (P : BoundedSSYT k μ) (Q : BoundedSkewSSYT ℓ μ.transpose lam.transpose) (i j : ℕ) :
    glueSuperTableau hμ P Q i j =
      if (i, j) ∈ μ then P.1 i j else if (i, j) ∈ lam then k + Q.1 j i else 0 :=
  (rfl)

/-- `splitEvenShape` of a glued super-tableau recovers the inner diagram `μ`. -/
@[simp]
theorem splitEvenShape_glueSuperTableau {k ℓ : ℕ} {μ lam : YoungDiagram} (hμ : μ ≤ lam)
    (P : BoundedSSYT k μ) (Q : BoundedSkewSSYT ℓ μ.transpose lam.transpose) :
    splitEvenShape (glueSuperTableau hμ P Q) = μ := by
  ext ⟨i, j⟩
  rw [YoungDiagram.mem_cells, mem_splitEvenShape, glueSuperTableau_apply]
  by_cases hm : (i, j) ∈ μ
  · rw [ite_eq_left hm]
    exact ⟨fun _ ↦ hm, fun _ ↦ ⟨hμ hm, P.entry_lt hm⟩⟩
  · rw [ite_eq_right hm]
    constructor
    · rintro ⟨hmem, hlt⟩
      rw [ite_eq_left hmem] at hlt
      omega
    · intro h
      exact absurd h hm

private lemma splitSuperSigma_ext {k ℓ : ℕ} {lam : YoungDiagram}
    {u v : Σ μ : {μ : YoungDiagram // μ ≤ lam},
      BoundedSSYT k μ.1 × BoundedSkewSSYT ℓ μ.1.transpose lam.transpose}
    (h₁ : u.1.1 = v.1.1) (h₂ : ∀ i j, u.2.1.1 i j = v.2.1.1 i j)
    (h₃ : ∀ j i, u.2.2.1 j i = v.2.2.1 j i) : u = v := by
  obtain ⟨⟨μ₁, hμ₁⟩, P₁, Q₁⟩ := u
  obtain ⟨⟨μ₂, hμ₂⟩, P₂, Q₂⟩ := v
  dsimp only at h₁ h₂ h₃
  subst h₁
  exact Sigma.ext (Subtype.ext rfl) (heq_of_eq (Prod.ext
    (Subtype.ext (_root_.SemistandardYoungTableau.ext h₂))
    (Subtype.ext (SkewSemistandardYoungTableau.ext h₃))))

/-- **Alphabet-splitting bijection for `(k, ℓ)`-semistandard Young tableaux**:
`SuperYoungTableau k ℓ lam` is in canonical bijection with triples
`(μ ≤ lam, P : BoundedSSYT k μ, Q : BoundedSkewSSYT ℓ μ^t lam^t)`. -/
def superYoungTableauSplitEquiv (k ℓ : ℕ) (lam : YoungDiagram) :
    SuperYoungTableau k ℓ lam ≃
      Σ μ : {μ : YoungDiagram // μ ≤ lam},
        BoundedSSYT k μ.1 × BoundedSkewSSYT ℓ μ.1.transpose lam.transpose where
  toFun T := ⟨⟨splitEvenShape T, splitEvenShape_le T⟩, (splitEven T, splitOdd T)⟩
  invFun x := glueSuperTableau x.1.2 x.2.1 x.2.2
  left_inv T := SuperYoungTableau.ext fun i j ↦ by
    rw [glueSuperTableau_apply]
    by_cases hmem : (i, j) ∈ lam
    · by_cases hlt : T i j < k
      · have h1 : (i, j) ∈ splitEvenShape T := (mem_splitEvenShape T).mpr ⟨hmem, hlt⟩
        rw [ite_eq_left h1, splitEven_apply, ite_eq_left ⟨hmem, hlt⟩]
      · have hge : k ≤ T i j := not_lt.mp hlt
        have h1 : (i, j) ∉ splitEvenShape T := fun h ↦ absurd ((mem_splitEvenShape T).mp h).2 hlt
        rw [ite_eq_right h1, ite_eq_left hmem, splitOdd_apply,
          ite_eq_left ⟨hmem, hge⟩]
        omega
    · have h1 : (i, j) ∉ splitEvenShape T := fun h ↦ hmem ((mem_splitEvenShape T).mp h).1
      rw [ite_eq_right h1, ite_eq_right hmem, T.zeros hmem]
  right_inv x := splitSuperSigma_ext (splitEvenShape_glueSuperTableau x.1.2 x.2.1 x.2.2)
    (fun i j ↦ by
      dsimp only
      rw [splitEven_apply, glueSuperTableau_apply]
      by_cases hm : (i, j) ∈ x.1.1
      · rw [ite_eq_left hm, ite_eq_left ⟨x.1.2 hm, x.2.1.entry_lt hm⟩]
      · have hP0 : x.2.1.1 i j = 0 := x.2.1.1.zeros hm
        rw [ite_eq_right hm, hP0]
        by_cases hl : (i, j) ∈ lam
        · rw [ite_eq_left hl]
          have hnot : ¬ ((i, j) ∈ lam ∧ k + x.2.2.1 j i < k) := fun h ↦ by omega
          exact ite_eq_right hnot
        · rw [ite_eq_right hl]
          exact ite_eq_right fun h ↦ hl h.1)
    (fun j i ↦ by
      dsimp only
      rw [splitOdd_apply, glueSuperTableau_apply]
      by_cases hm : (i, j) ∈ x.1.1
      · rw [ite_eq_left hm]
        have hnot : ¬ ((i, j) ∈ lam ∧ k ≤ x.2.1.1 i j) := fun h ↦
          (x.2.1.entry_lt hm).not_ge h.2
        rw [ite_eq_right hnot,
          x.2.2.1.zeros_of_mem_inner (YoungDiagram.mem_transpose.mpr hm)]
      · rw [ite_eq_right hm]
        by_cases hl : (i, j) ∈ lam
        · rw [ite_eq_left hl, ite_eq_left ⟨hl, Nat.le_add_right _ _⟩]
          omega
        · rw [ite_eq_right hl]
          have hnot : ¬ ((i, j) ∈ lam ∧ k ≤ 0) := fun h ↦ hl h.1
          rw [ite_eq_right hnot,
            x.2.2.1.zeros (YoungDiagram.mem_transpose.not.mpr hl)])

/-- Forward evaluation of `superYoungTableauSplitEquiv`. -/
@[simp, grind =]
theorem superYoungTableauSplitEquiv_apply (k ℓ : ℕ) (lam : YoungDiagram)
    (T : SuperYoungTableau k ℓ lam) :
    superYoungTableauSplitEquiv k ℓ lam T =
      ⟨⟨splitEvenShape T, splitEvenShape_le T⟩, (splitEven T, splitOdd T)⟩ :=
  (rfl)

/-- Inverse evaluation of `superYoungTableauSplitEquiv`. -/
@[simp, grind =]
theorem superYoungTableauSplitEquiv_symm_apply (k ℓ : ℕ) (lam : YoungDiagram)
    (x : Σ μ : {μ : YoungDiagram // μ ≤ lam},
      BoundedSSYT k μ.1 × BoundedSkewSSYT ℓ μ.1.transpose lam.transpose) :
    (superYoungTableauSplitEquiv k ℓ lam).symm x = glueSuperTableau x.1.2 x.2.1 x.2.2 :=
  (rfl)

/-- The `tCount` of a glued super-tableau equals the weight of its `t`-part `P`. -/
theorem tCount_glueSuperTableau {k ℓ : ℕ} {μ lam : YoungDiagram} (hμ : μ ≤ lam)
    (P : BoundedSSYT k μ) (Q : BoundedSkewSSYT ℓ μ.transpose lam.transpose) (i : Fin k) :
    tCount (glueSuperTableau hμ P Q) i = P.weight i := by
  rw [tCount_def, BoundedSSYT.weight_apply, SemistandardYoungTableau.content_apply]
  refine congrArg Finset.card (Finset.ext fun c ↦ ?_)
  simp only [Finset.mem_filter, YoungDiagram.mem_cells, glueSuperTableau_apply]
  by_cases hm : c ∈ μ
  · simp [hm, hμ hm]
  · by_cases hl : c ∈ lam
    · have hne : k + Q.1 c.2 c.1 ≠ i.1 := by have := i.isLt; omega
      simp [hm, hl, hne]
    · simp [hm, hl]

/-- The `uCount` of a glued super-tableau equals the weight of its `u`-part `Q`. -/
theorem uCount_glueSuperTableau {k ℓ : ℕ} {μ lam : YoungDiagram} (hμ : μ ≤ lam)
    (P : BoundedSSYT k μ) (Q : BoundedSkewSSYT ℓ μ.transpose lam.transpose) (j : Fin ℓ) :
    uCount (glueSuperTableau hμ P Q) j = Q.weight j := by
  rw [uCount_def, BoundedSkewSSYT.weight_apply, SkewSemistandardYoungTableau.content_apply]
  trans (lam.cells.filter fun c ↦ c ∉ μ ∧ Q.1 c.2 c.1 = j.1).card
  · refine congrArg Finset.card (Finset.ext fun c ↦ ?_)
    simp only [Finset.mem_filter, YoungDiagram.mem_cells, glueSuperTableau_apply]
    by_cases hm : c ∈ μ
    · have hne : P.1 c.1 c.2 ≠ k + j.1 := by have := P.entry_lt hm; omega
      simp [hm, hμ hm, hne]
    · by_cases hl : c ∈ lam
      · simp [hm, hl]
      · simp [hm, hl]
  · refine Finset.card_bij (fun c _ ↦ (c.2, c.1)) (fun c hc ↦ ?_) (fun c₁ _ c₂ _ h ↦ ?_)
      (fun d hd ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_sdiff, YoungDiagram.mem_cells,
        YoungDiagram.mem_transpose] at hc ⊢
      exact ⟨⟨hc.1, hc.2.1⟩, hc.2.2⟩
    · exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · simp only [Finset.mem_filter, Finset.mem_sdiff, YoungDiagram.mem_cells,
        YoungDiagram.mem_transpose] at hd ⊢
      exact ⟨(d.2, d.1), ⟨hd.1.1, hd.1.2, hd.2⟩, rfl⟩

/-- `superWeight` of a glued super-tableau decomposes into the disjoint sum of `P.weight` and
`Q.weight`. -/
theorem superWeight_glueSuperTableau {k ℓ : ℕ} {μ lam : YoungDiagram} (hμ : μ ≤ lam)
    (P : BoundedSSYT k μ) (Q : BoundedSkewSSYT ℓ μ.transpose lam.transpose) :
    superWeight (glueSuperTableau hμ P Q) =
      Finsupp.mapDomain Sum.inl P.weight + Finsupp.mapDomain Sum.inr Q.weight := by
  ext (i | j)
  · simp [tCount_glueSuperTableau, Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
      Finsupp.mapDomain_of_notMem_range]
  · simp [uCount_glueSuperTableau, Finsupp.mapDomain_apply_of_injective Sum.inr_injective,
      Finsupp.mapDomain_of_notMem_range]

end SplitSuperTableau

/-! ### Supersymmetric Schur polynomials -/

section SuperSchurPoly

/-- The **supersymmetric Schur polynomial** `S_λ(x, y)` in `k` even (`x`) variables and `ℓ` odd
(`y`) variables over a commutative semiring `R`. -/
noncomputable def superSchurPoly (k ℓ : ℕ) (R : Type*) [CommSemiring R] (lam : YoungDiagram) :
    MvPolynomial (Fin k ⊕ Fin ℓ) R :=
  ∑ T : SuperYoungTableau k ℓ lam, MvPolynomial.monomial (superWeight T) 1

/-- Definitional sum formula for `superSchurPoly`. -/
theorem superSchurPoly_def (k ℓ : ℕ) (R : Type*) [CommSemiring R] (lam : YoungDiagram) :
    superSchurPoly k ℓ R lam =
      ∑ T : SuperYoungTableau k ℓ lam, MvPolynomial.monomial (superWeight T) 1 :=
  (rfl)

/-- Coefficients of `superSchurPoly k ℓ R lam` count `(k, ℓ)`-semistandard tableaux of shape `lam`
and prescribed weight. -/
theorem coeff_superSchurPoly (k ℓ : ℕ) (R : Type*) [CommSemiring R] (lam : YoungDiagram)
    (u : Fin k ⊕ Fin ℓ →₀ ℕ) :
    (superSchurPoly k ℓ R lam).coeff u =
      (Nat.card {T : SuperYoungTableau k ℓ lam // superWeight T = u} : R) := by
  classical
  rw [superSchurPoly_def, coeff_sum]
  simp only [coeff_monomial, Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- `u` belongs to the support of `superSchurPoly k ℓ R lam` (over a `CharZero` semiring `R`)
if and only if there exists a `(k, ℓ)`-semistandard tableau of shape `lam` with weight `u`. -/
theorem mem_support_superSchurPoly_iff {k ℓ : ℕ} {R : Type*} [CommSemiring R] [CharZero R]
    {lam : YoungDiagram} {u : Fin k ⊕ Fin ℓ →₀ ℕ} :
    u ∈ (superSchurPoly k ℓ R lam).support ↔
      ∃ T : SuperYoungTableau k ℓ lam, superWeight T = u := by
  rw [mem_support_iff, coeff_superSchurPoly, Nat.cast_ne_zero, Nat.card_ne_zero]
  exact ⟨fun ⟨⟨T, hT⟩, _⟩ ↦ ⟨T, hT⟩, fun ⟨T, hT⟩ ↦ ⟨⟨⟨T, hT⟩⟩, Subtype.finite⟩⟩

/-- Scalar ring homomorphisms commute with `superSchurPoly`. -/
@[simp]
theorem map_superSchurPoly (k ℓ : ℕ) {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (lam : YoungDiagram) :
    MvPolynomial.map φ (superSchurPoly k ℓ R lam) = superSchurPoly k ℓ S lam := by
  ext u
  rw [MvPolynomial.coeff_map, coeff_superSchurPoly, coeff_superSchurPoly, map_natCast]

/-- Every supersymmetric Schur polynomial `S_λ(x, y)` is homogeneous of degree `lam.card`. -/
theorem isHomogeneous_superSchurPoly (k ℓ : ℕ) (R : Type*) [CommSemiring R] (lam : YoungDiagram) :
    (superSchurPoly k ℓ R lam).IsHomogeneous lam.card := by
  rw [superSchurPoly_def]
  refine IsHomogeneous.sum _ _ _ fun T _ ↦ isHomogeneous_monomial _ ?_
  rw [Finsupp.degree_eq_sum]
  exact sum_superWeight T

/-- If `lam` is not a `(k, ℓ)`-hook partition, then `superSchurPoly k ℓ R lam = 0`. -/
theorem superSchurPoly_eq_zero_of_not_isHookPartition (k ℓ : ℕ) (R : Type*) [CommSemiring R]
    {lam : YoungDiagram} (h : ¬ lam.IsHookPartition k ℓ) :
    superSchurPoly k ℓ R lam = 0 := by
  have : IsEmpty (SuperYoungTableau k ℓ lam) :=
    SuperYoungTableau.isEmpty_of_not_isHookPartition h
  rw [superSchurPoly_def, Fintype.sum_empty]

/-- **Classical Schur expansion of supersymmetric Schur polynomials** (`\eqref{SchurExpansion}`):
`S_λ(x, y) = ∑_{μ ⊆ lam} s_μ(x) * s_{(lam / μ)'}(y)`. -/
theorem superSchurPoly_eq_sum_schur_mul_skewSchur (k ℓ : ℕ) (R : Type*) [CommSemiring R]
    (lam : YoungDiagram) :
    superSchurPoly k ℓ R lam =
      ∑ μ ∈ lam.subdiagrams,
        rename Sum.inl (diagramSchurPoly k R μ) *
          rename Sum.inr (skewSchurPoly ℓ R μ.transpose lam.transpose) := by
  rw [superSchurPoly_def, ← Equiv.sum_comp (superYoungTableauSplitEquiv k ℓ lam).symm,
    Fintype.sum_sigma]
  conv_rhs => rw [Finset.sum_subtype lam.subdiagrams (fun _ ↦ YoungDiagram.mem_subdiagrams)]
  refine Fintype.sum_congr _ _ fun ⟨μ, hμ⟩ ↦ ?_
  rw [Fintype.sum_prod_type, diagramSchurPoly_eq_sum, skewSchurPoly_eq_sum, map_sum, map_sum,
    Finset.sum_mul]
  refine Fintype.sum_congr _ _ fun P ↦ ?_
  rw [Finset.mul_sum]
  refine Fintype.sum_congr _ _ fun Q ↦ ?_
  rw [superYoungTableauSplitEquiv_symm_apply, rename_monomial, rename_monomial,
    superWeight_glueSuperTableau, monomial_mul_monomial, one_mul]

/-- Canonical equivalence between `(k, 0)`-semistandard Young tableaux and `BoundedSSYT k lam`.
-/
def superYoungTableauZeroRightEquiv (k : ℕ) (lam : YoungDiagram) :
    SuperYoungTableau k 0 lam ≃ BoundedSSYT k lam where
  toFun T :=
    ⟨{ entry := fun i j ↦ T i j
       row_weak' := fun {i j₁ j₂} hj hc₂ ↦ T.row_weak hj hc₂
       col_strict' := fun {i₁ i₂ j} hi hc₂ ↦ T.col_strict_even hi hc₂ (T.entry_lt hc₂)
       zeros' := fun hc ↦ T.zeros hc },
      fun _ _ hc ↦ T.entry_lt hc⟩
  invFun S :=
    { entry := S.1
      entry_lt' := fun {i j} hc ↦ S.entry_lt hc
      row_weak' := fun {i j₁ j₂} hj hc₂ ↦ S.1.row_weak hj hc₂
      col_weak' := fun {i₁ i₂ j} hi hc₂ ↦ (S.1.col_strict hi hc₂).le
      row_strict_odd' := fun {i j₁ j₂} hj hc₂ hodd ↦ by
        have h₁ := lam.up_left_mem le_rfl hj.le hc₂
        exact absurd (S.entry_lt h₁) (not_lt.mpr hodd)
      col_strict_even' := fun {i₁ i₂ j} hi hc₂ _ ↦ S.1.col_strict hi hc₂
      zeros' := fun {i j} hc ↦ S.1.zeros hc }
  left_inv _ := SuperYoungTableau.ext fun _ _ ↦ rfl
  right_inv _ := Subtype.ext (_root_.SemistandardYoungTableau.ext fun _ _ ↦ rfl)

/-- Pointwise evaluation of `superYoungTableauZeroRightEquiv`. -/
@[simp, grind =]
theorem superYoungTableauZeroRightEquiv_apply (k : ℕ) (lam : YoungDiagram)
    (T : SuperYoungTableau k 0 lam) (i j : ℕ) :
    (superYoungTableauZeroRightEquiv k lam T).1 i j = T i j := by
  dsimp [superYoungTableauZeroRightEquiv]
  rfl

/-- Inverse pointwise evaluation of `superYoungTableauZeroRightEquiv`. -/
@[simp, grind =]
theorem superYoungTableauZeroRightEquiv_symm_apply (k : ℕ) (lam : YoungDiagram)
    (S : BoundedSSYT k lam) (i j : ℕ) :
    (superYoungTableauZeroRightEquiv k lam).symm S i j = S.1 i j := by
  dsimp [superYoungTableauZeroRightEquiv]
  rfl

/-- The bijection `superYoungTableauZeroRightEquiv` identifies `BoundedSSYT.weight` with
`tCount`. -/
theorem superYoungTableauZeroRightEquiv_weight (k : ℕ) (lam : YoungDiagram)
    (T : SuperYoungTableau k 0 lam) (i : Fin k) :
    (superYoungTableauZeroRightEquiv k lam T).weight i = tCount T i := by
  rw [BoundedSSYT.weight_apply, SemistandardYoungTableau.content_apply, tCount_def]
  dsimp [superYoungTableauZeroRightEquiv]
  rfl

/-- At `ℓ = 0`, `superSchurPoly k 0 R lam` reduces to the classical Schur polynomial
`diagramSchurPoly k R lam` in the `x`-variables. -/
theorem superSchurPoly_zero_right (k : ℕ) (R : Type*) [CommSemiring R] (lam : YoungDiagram) :
    superSchurPoly k 0 R lam = rename Sum.inl (diagramSchurPoly k R lam) := by
  rw [superSchurPoly_eq_sum_schur_mul_skewSchur]
  refine (Finset.sum_eq_single_of_mem lam lam.self_mem_subdiagrams fun μ hμ hne ↦ ?_).trans
    (by simp)
  have hlt : μ.transpose < lam.transpose :=
    lt_of_le_of_ne (YoungDiagram.transpose_mono (YoungDiagram.mem_subdiagrams.mp hμ))
      fun heq ↦ hne (by rw [← μ.transpose_transpose, heq, lam.transpose_transpose])
  have hc : 0 < lam.transpose.card - μ.transpose.card := by
    have : μ.transpose.cells ⊂ lam.transpose.cells := hlt
    have := Finset.card_lt_card this
    change μ.transpose.card < lam.transpose.card at this
    omega
  have hzero : skewSchurPoly 0 R μ.transpose lam.transpose = 0 := by
    ext u
    rw [coeff_skewSchurPoly, AddMonoidAlgebra.coeff_zero]
    suffices h : IsEmpty (BoundedSkewSSYT 0 μ.transpose lam.transpose) by
      simp [Nat.card_eq_fintype_card]
    refine ⟨fun Q ↦ ?_⟩
    have hs := Q.sum_weight
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hs
    omega
  rw [hzero, map_zero, mul_zero]

/-- Specializing every `y`-variable to `0` reduces `superSchurPoly k ℓ R lam` to
`diagramSchurPoly k R lam`. -/
theorem aeval_zero_right_superSchurPoly (k ℓ : ℕ) (R : Type*) [CommSemiring R]
    (lam : YoungDiagram) :
    MvPolynomial.aeval
        (Sum.elim MvPolynomial.X (fun _ : Fin ℓ ↦ (0 : MvPolynomial (Fin k) R)))
        (superSchurPoly k ℓ R lam) =
      diagramSchurPoly k R lam := by
  rw [superSchurPoly_eq_sum_schur_mul_skewSchur, map_sum]
  refine (Finset.sum_eq_single_of_mem lam lam.self_mem_subdiagrams fun μ hμ hne ↦ ?_).trans ?_
  · rw [map_mul, aeval_rename, aeval_rename]
    have hlt : μ.transpose < lam.transpose :=
      lt_of_le_of_ne (YoungDiagram.transpose_mono (YoungDiagram.mem_subdiagrams.mp hμ))
        fun heq ↦ hne (by rw [← μ.transpose_transpose, heq, lam.transpose_transpose])
    have hc : 0 < lam.transpose.card - μ.transpose.card := by
      have : μ.transpose.cells ⊂ lam.transpose.cells := hlt
      have := Finset.card_lt_card this
      change μ.transpose.card < lam.transpose.card at this
      omega
    have hzero :
        MvPolynomial.aeval (fun _ : Fin ℓ ↦ (0 : MvPolynomial (Fin k) R))
          (skewSchurPoly ℓ R μ.transpose lam.transpose) = 0 := by
      refine aeval_eq_zero _ _ fun d hd ↦ ?_
      have hdeg := isHomogeneous_skewSchurPoly hd
      have hne_supp : d.support.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hd0 : d = 0 := Finsupp.support_eq_empty.mp hemp
        rw [hd0, map_zero] at hdeg
        omega
      exact ⟨hne_supp.choose, hne_supp.choose_spec, rfl⟩
    have hcomp :
        (Sum.elim (MvPolynomial.X : Fin k → MvPolynomial (Fin k) R)
          (fun _ : Fin ℓ ↦ (0 : MvPolynomial (Fin k) R)) ∘ Sum.inr) = fun _ ↦ 0 := rfl
    rw [hcomp, hzero, mul_zero]
  · have hcomp :
        (Sum.elim (MvPolynomial.X : Fin k → MvPolynomial (Fin k) R)
          (fun _ : Fin ℓ ↦ (0 : MvPolynomial (Fin k) R)) ∘ Sum.inl) = MvPolynomial.X := rfl
    rw [map_mul, skewSchurPoly_self, map_one, map_one, mul_one, aeval_rename, hcomp]
    exact aeval_X_left_apply (diagramSchurPoly k R lam)

/-- `superSchurPoly k ℓ R lam` is symmetric in the `x`-variables (`Fin k`). -/
theorem isSymmetric_superSchurPoly_left (k ℓ : ℕ) (R : Type*) [CommSemiring R] (lam : YoungDiagram)
    (π : Equiv.Perm (Fin k)) :
    rename (Equiv.sumCongr π (.refl (Fin ℓ))) (superSchurPoly k ℓ R lam) =
      superSchurPoly k ℓ R lam := by
  rw [superSchurPoly_eq_sum_schur_mul_skewSchur, map_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [map_mul, rename_rename, rename_rename]
  have h1 : (⇑(Equiv.sumCongr π (Equiv.refl (Fin ℓ))) ∘ Sum.inl :
      Fin k → Fin k ⊕ Fin ℓ) = Sum.inl ∘ ⇑π := rfl
  have h2 : (⇑(Equiv.sumCongr π (Equiv.refl (Fin ℓ))) ∘ Sum.inr :
      Fin ℓ → Fin k ⊕ Fin ℓ) = Sum.inr := rfl
  rw [h1, h2, ← rename_rename, isSymmetric_diagramSchurPoly k R μ π]

/-- `superSchurPoly k ℓ R lam` is symmetric in the `y`-variables (`Fin ℓ`). -/
theorem isSymmetric_superSchurPoly_right (k ℓ : ℕ) (R : Type*) [CommSemiring R] (lam : YoungDiagram)
    (τ : Equiv.Perm (Fin ℓ)) :
    rename (Equiv.sumCongr (.refl (Fin k)) τ) (superSchurPoly k ℓ R lam) =
      superSchurPoly k ℓ R lam := by
  rw [superSchurPoly_eq_sum_schur_mul_skewSchur, map_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [map_mul, rename_rename, rename_rename]
  have h1 : (⇑(Equiv.sumCongr (Equiv.refl (Fin k)) τ) ∘ Sum.inl :
      Fin k → Fin k ⊕ Fin ℓ) = Sum.inl := rfl
  have h2 : (⇑(Equiv.sumCongr (Equiv.refl (Fin k)) τ) ∘ Sum.inr :
      Fin ℓ → Fin k ⊕ Fin ℓ) = Sum.inr ∘ ⇑τ := rfl
  rw [h1, h2, ← rename_rename, isSymmetric_skewSchurPoly ℓ R μ.transpose lam.transpose τ]

end SuperSchurPoly

/-! ### Hook inequalities, joint hook capacities, and SNP definition -/

section HookInequalities

/-- Paper's initial-segment hook inequalities on `(a, b) : (Fin k → ℕ) × (Fin ℓ → ℕ)` for a Young
diagram `lam`: prefix sums `A_{≤ r} ≤ ∑_{i ≤ r} λ_i`, `B_{≤ s} ≤ ∑_{j ≤ s} lam'_j`, and total size
`|a| + |b| = |lam|`. -/
def SatisfiesHookInequalities (k ℓ : ℕ) (lam : YoungDiagram) (a : Fin k → ℕ) (b : Fin ℓ → ℕ) :
    Prop :=
  (∀ r : Fin k,
    ∑ i ∈ Finset.univ.filter (· ≤ r), a i ≤ ∑ i ∈ Finset.range (r.1 + 1), lam.rowLen i) ∧
  (∀ s : Fin ℓ,
    ∑ j ∈ Finset.univ.filter (· ≤ s), b j ≤ ∑ j ∈ Finset.range (s.1 + 1), lam.colLen j) ∧
  (∑ i : Fin k, a i + ∑ j : Fin ℓ, b j = lam.card)

/-- Definitional unfolding of `SatisfiesHookInequalities`. -/
theorem satisfiesHookInequalities_def (k ℓ : ℕ) (lam : YoungDiagram) (a : Fin k → ℕ)
    (b : Fin ℓ → ℕ) :
    SatisfiesHookInequalities k ℓ lam a b =
      ((∀ r : Fin k,
        ∑ i ∈ Finset.univ.filter (· ≤ r), a i ≤ ∑ i ∈ Finset.range (r.1 + 1), lam.rowLen i) ∧
       (∀ s : Fin ℓ,
        ∑ j ∈ Finset.univ.filter (· ≤ s), b j ≤ ∑ j ∈ Finset.range (s.1 + 1), lam.colLen j) ∧
       (∑ i : Fin k, a i + ∑ j : Fin ℓ, b j = lam.card)) :=
  (rfl)

/-- Defining equivalence for `SatisfiesHookInequalities`. -/
@[simp, grind =]
theorem satisfiesHookInequalities_iff {k ℓ : ℕ} {lam : YoungDiagram} {a : Fin k → ℕ}
    {b : Fin ℓ → ℕ} :
    SatisfiesHookInequalities k ℓ lam a b ↔
      (∀ r : Fin k,
        ∑ i ∈ Finset.univ.filter (· ≤ r), a i ≤ ∑ i ∈ Finset.range (r.1 + 1), lam.rowLen i) ∧
      (∀ s : Fin ℓ,
        ∑ j ∈ Finset.univ.filter (· ≤ s), b j ≤ ∑ j ∈ Finset.range (s.1 + 1), lam.colLen j) ∧
      (∑ i : Fin k, a i + ∑ j : Fin ℓ, b j = lam.card) :=
  Iff.rfl

/-- The `(r, s)`-hook capacity `h_λ(r, s) = |{(i, j) ∈ lam | i < r ∨ j < s}|` of a Young
diagram `lam`. -/
def hookCap (lam : YoungDiagram) (r s : ℕ) : ℕ :=
  (lam.cells.filter fun c : ℕ × ℕ ↦ c.1 < r ∨ c.2 < s).card

/-- Definitional unfolding of `hookCap`. -/
theorem hookCap_def (lam : YoungDiagram) (r s : ℕ) :
    hookCap lam r s = (lam.cells.filter fun c : ℕ × ℕ ↦ c.1 < r ∨ c.2 < s).card :=
  (rfl)

/-- `hookCap lam r s` is bounded above by `lam.card`. -/
theorem hookCap_le_card (lam : YoungDiagram) (r s : ℕ) : hookCap lam r s ≤ lam.card :=
  Finset.card_filter_le _ _

/-- `hookCap lam` is monotone in both arguments. -/
theorem hookCap_mono (lam : YoungDiagram) {r₁ r₂ s₁ s₂ : ℕ} (hr : r₁ ≤ r₂) (hs : s₁ ≤ s₂) :
    hookCap lam r₁ s₁ ≤ hookCap lam r₂ s₂ :=
  Finset.card_le_card fun _ hc ↦ by
    simp only [Finset.mem_filter] at hc ⊢
    exact ⟨hc.1, hc.2.imp (fun h ↦ h.trans_le hr) (fun h ↦ h.trans_le hs)⟩

/-- At `r = 0, s = 0`, `hookCap lam 0 0 = 0`. -/
theorem hookCap_zero_zero (lam : YoungDiagram) : hookCap lam 0 0 = 0 := by
  simp [hookCap_def]

/-- At `s = 0`, `hookCap lam r 0 = ∑ i ∈ Finset.range r, lam.rowLen i`. -/
@[simp]
theorem hookCap_zero_right (lam : YoungDiagram) (r : ℕ) :
    hookCap lam r 0 = ∑ i ∈ Finset.range r, lam.rowLen i := by
  rw [hookCap_def, YoungDiagram.sum_range_rowLen_eq_card_filter_fst]
  refine congrArg Finset.card (Finset.ext fun c ↦ ?_)
  simp

/-- At `r = 0`, `hookCap lam 0 s = ∑ j ∈ Finset.range s, lam.colLen j`. -/
@[simp]
theorem hookCap_zero_left (lam : YoungDiagram) (s : ℕ) :
    hookCap lam 0 s = ∑ j ∈ Finset.range s, lam.colLen j := by
  rw [hookCap_def]
  trans (lam.transpose.cells.filter fun c : ℕ × ℕ ↦ c.1 < s).card
  · refine Finset.card_bij (fun c _ ↦ (c.2, c.1)) (fun c hc ↦ ?_) (fun _ _ _ _ h ↦ ?_)
      (fun c hc ↦ ?_)
    · simp only [Finset.mem_filter, YoungDiagram.mem_cells, YoungDiagram.mem_transpose] at hc ⊢
      exact ⟨hc.1, Or.resolve_left hc.2 (Nat.not_lt_zero _)⟩
    · exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · simp only [Finset.mem_filter, YoungDiagram.mem_cells, YoungDiagram.mem_transpose] at hc ⊢
      exact ⟨(c.2, c.1), ⟨hc.1, Or.inr hc.2⟩, rfl⟩
  · rw [← YoungDiagram.sum_range_rowLen_eq_card_filter_fst lam.transpose s]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [YoungDiagram.rowLen_transpose]

/-- When `lam` is a `(k, ℓ)`-hook partition, `hookCap lam k ℓ = lam.card`. -/
theorem hookCap_eq_card_of_isHookPartition {k ℓ : ℕ} {lam : YoungDiagram}
    (hlam : lam.IsHookPartition k ℓ) : hookCap lam k ℓ = lam.card := by
  rw [hookCap_def, Finset.filter_true_of_mem]
  intro c hc
  by_contra hnot
  push Not at hnot
  have hmem : (k, ℓ) ∈ lam := lam.up_left_mem hnot.1 hnot.2 ((YoungDiagram.mem_cells _).mp hc)
  exact (YoungDiagram.isHookPartition_iff_notMem.mp hlam) hmem

/-- Row-sum formula for `hookCap lam r s`. -/
theorem hookCap_eq_sum_rowLen (lam : YoungDiagram) (r s : ℕ) {N : ℕ} (hN : lam.colLen 0 ≤ N) :
    hookCap lam r s =
      ∑ i ∈ Finset.range N, (if i < r then lam.rowLen i else min (lam.rowLen i) s) := by
  rw [hookCap_def, YoungDiagram.card_filter_cells lam _ hN]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with hi
  · trans (Finset.range (lam.rowLen i)).card
    · refine congrArg Finset.card (Finset.ext fun j ↦ ?_)
      simp [hi]
    · exact Finset.card_range _
  · trans (Finset.range (min (lam.rowLen i) s)).card
    · refine congrArg Finset.card (Finset.ext fun j ↦ ?_)
      simp [hi]
    · exact Finset.card_range _

/-- Sharp joint hook inequality condition characterizing `Supp(S_λ)`: for every subset `I` of `x`
indices and `J` of `y` indices, `∑_{i ∈ I} a_i + ∑_{j ∈ J} b_j ≤ hookCap lam I.card J.card`,
together with `|a| + |b| = |lam|`. -/
def SatisfiesJointHookInequalities (k ℓ : ℕ) (lam : YoungDiagram) (a : Fin k → ℕ)
    (b : Fin ℓ → ℕ) : Prop :=
  (∀ (I : Finset (Fin k)) (J : Finset (Fin ℓ)),
    ∑ i ∈ I, a i + ∑ j ∈ J, b j ≤ hookCap lam I.card J.card) ∧
  (∑ i : Fin k, a i + ∑ j : Fin ℓ, b j = lam.card)

/-- Definitional unfolding of `SatisfiesJointHookInequalities`. -/
theorem satisfiesJointHookInequalities_def (k ℓ : ℕ) (lam : YoungDiagram) (a : Fin k → ℕ)
    (b : Fin ℓ → ℕ) :
    SatisfiesJointHookInequalities k ℓ lam a b =
      ((∀ (I : Finset (Fin k)) (J : Finset (Fin ℓ)),
        ∑ i ∈ I, a i + ∑ j ∈ J, b j ≤ hookCap lam I.card J.card) ∧
       (∑ i : Fin k, a i + ∑ j : Fin ℓ, b j = lam.card)) :=
  (rfl)

/-- Defining equivalence for `SatisfiesJointHookInequalities`. -/
@[simp, grind =]
theorem satisfiesJointHookInequalities_iff {k ℓ : ℕ} {lam : YoungDiagram} {a : Fin k → ℕ}
    {b : Fin ℓ → ℕ} :
    SatisfiesJointHookInequalities k ℓ lam a b ↔
      (∀ (I : Finset (Fin k)) (J : Finset (Fin ℓ)),
        ∑ i ∈ I, a i + ∑ j ∈ J, b j ≤ hookCap lam I.card J.card) ∧
      (∑ i : Fin k, a i + ∑ j : Fin ℓ, b j = lam.card) :=
  Iff.rfl

/-- Any vector satisfying `SatisfiesJointHookInequalities` satisfies `SatisfiesHookInequalities`. -/
theorem SatisfiesJointHookInequalities.satisfiesHookInequalities {k ℓ : ℕ} {lam : YoungDiagram}
    {a : Fin k → ℕ} {b : Fin ℓ → ℕ} (h : SatisfiesJointHookInequalities k ℓ lam a b) :
    SatisfiesHookInequalities k ℓ lam a b := by
  refine ⟨fun r ↦ ?_, fun s ↦ ?_, h.2⟩
  · have hI := h.1 (Finset.univ.filter (· ≤ r)) ∅
    have heq : Finset.univ.filter (· ≤ r) = Finset.Iic r := by ext; simp
    have hcard : (Finset.univ.filter (· ≤ r)).card = r.1 + 1 := by
      rw [heq, Fin.card_Iic]
    simpa only [Finset.sum_empty, add_zero, Finset.card_empty, hookCap_zero_right,
      hcard] using hI
  · have hJ := h.1 ∅ (Finset.univ.filter (· ≤ s))
    have heq : Finset.univ.filter (· ≤ s) = Finset.Iic s := by ext; simp
    have hcard : (Finset.univ.filter (· ≤ s)).card = s.1 + 1 := by
      rw [heq, Fin.card_Iic]
    simpa only [Finset.sum_empty, zero_add, Finset.card_empty, hookCap_zero_left,
      hcard] using hJ

/-- `SatisfiesJointHookInequalities` is invariant under independent coordinate permutations of `a`
and `b`. -/
theorem SatisfiesJointHookInequalities.perm {k ℓ : ℕ} {lam : YoungDiagram} {a : Fin k → ℕ}
    {b : Fin ℓ → ℕ} (h : SatisfiesJointHookInequalities k ℓ lam a b)
    (σ : Equiv.Perm (Fin k)) (τ : Equiv.Perm (Fin ℓ)) :
    SatisfiesJointHookInequalities k ℓ lam (a ∘ σ) (b ∘ τ) := by
  refine ⟨fun I J ↦ ?_, ?_⟩
  · have hsum1 : ∑ i ∈ I, a (σ i) = ∑ i ∈ I.image σ, a i := by
      symm
      exact Finset.sum_image fun _ _ _ _ heq ↦ σ.injective heq
    have hsum2 : ∑ j ∈ J, b (τ j) = ∑ j ∈ J.image τ, b j := by
      symm
      exact Finset.sum_image fun _ _ _ _ heq ↦ τ.injective heq
    simp only [Function.comp_apply]
    rw [hsum1, hsum2, ← Finset.card_image_of_injective I σ.injective,
      ← Finset.card_image_of_injective J τ.injective]
    exact h.1 (I.image σ) (J.image τ)
  · simp only [Function.comp_apply]
    rw [Equiv.sum_comp σ a, Equiv.sum_comp τ b]
    exact h.2

/-- **Saturated Newton Polytope (SNP)** property of a multivariate polynomial `f`:
every integer point of `f.newtonPolytope` lies in `f.exponentSupport`. -/
def HasSaturatedNewtonPolytope {σ R : Type*} [CommSemiring R] (f : MvPolynomial σ R) : Prop :=
  f.newtonPolytope ∩ intPoints σ = f.exponentSupport

/-- Definitional unfolding of `HasSaturatedNewtonPolytope`. -/
theorem hasSaturatedNewtonPolytope_def {σ R : Type*} [CommSemiring R] (f : MvPolynomial σ R) :
    HasSaturatedNewtonPolytope f = (f.newtonPolytope ∩ intPoints σ = f.exponentSupport) :=
  (rfl)

/-- Defining equivalence for `HasSaturatedNewtonPolytope`. -/
@[simp, grind =]
theorem hasSaturatedNewtonPolytope_iff {σ R : Type*} [CommSemiring R] {f : MvPolynomial σ R} :
    HasSaturatedNewtonPolytope f ↔ f.newtonPolytope ∩ intPoints σ = f.exponentSupport :=
  Iff.rfl

/-- Since every point of `f.exponentSupport` is an integer point in `f.newtonPolytope`,
`HasSaturatedNewtonPolytope f` holds if and only if
`f.newtonPolytope ∩ intPoints σ ⊆ f.exponentSupport`. -/
theorem hasSaturatedNewtonPolytope_iff_subset {σ R : Type*} [CommSemiring R]
    {f : MvPolynomial σ R} :
    HasSaturatedNewtonPolytope f ↔ f.newtonPolytope ∩ intPoints σ ⊆ f.exponentSupport := by
  refine ⟨fun h ↦ h.le, fun h ↦ Set.Subset.antisymm h fun x hx ↦ ?_⟩
  rcases mem_exponentSupport_iff.mp hx with ⟨u, hu, rfl⟩
  exact ⟨f.exponentCast_mem_newtonPolytope hu, intCast_mem_intPoints (fun i ↦ (u i : ℤ))⟩

private def renameRealEquiv {σ τ : Type*} (e : σ ≃ τ) : (σ → ℝ) ≃ₗ[ℝ] (τ → ℝ) where
  toFun x := x ∘ e.symm
  invFun y := y ∘ e
  left_inv x := funext fun i ↦ congrArg x (e.symm_apply_apply i)
  right_inv y := funext fun j ↦ congrArg y (e.apply_symm_apply j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma renameRealEquiv_exponentCast {σ τ : Type*} (e : σ ≃ τ) (u : σ →₀ ℕ) :
    renameRealEquiv e (exponentCast u) = exponentCast (Finsupp.mapDomain e u) := by
  ext j
  change (u (e.symm j) : ℝ) = ((Finsupp.mapDomain e u j : ℕ) : ℝ)
  rw [← Finsupp.equivMapDomain_eq_mapDomain, Finsupp.equivMapDomain_apply]

private lemma exponentSupport_rename_equiv {σ τ R : Type*} [CommSemiring R]
    (e : σ ≃ τ) (f : MvPolynomial σ R) :
    (rename e f).exponentSupport = (renameRealEquiv e) '' f.exponentSupport := by
  ext y
  simp only [mem_exponentSupport_iff, Set.mem_image]
  constructor
  · rintro ⟨v, hv, rfl⟩
    let u : σ →₀ ℕ := Finsupp.equivMapDomain e.symm v
    have hmap : Finsupp.mapDomain e u = v := by
      rw [← Finsupp.equivMapDomain_eq_mapDomain]
      ext j
      simp [u]
    have hu : u ∈ f.support := by
      rw [mem_support_iff] at hv ⊢
      rwa [← coeff_rename_mapDomain (⇑e) e.injective f u, hmap]
    refine ⟨exponentCast u, ⟨u, hu, rfl⟩, ?_⟩
    rw [renameRealEquiv_exponentCast, hmap]
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    refine ⟨Finsupp.mapDomain e u, ?_, (renameRealEquiv_exponentCast e u).symm⟩
    rw [mem_support_iff, coeff_rename_mapDomain (⇑e) e.injective]
    exact mem_support_iff.mp hu

/-- Equivalences of variable index types preserve `HasSaturatedNewtonPolytope`. -/
theorem hasSaturatedNewtonPolytope_rename_iff {σ τ R : Type*} [CommSemiring R]
    (e : σ ≃ τ) {f : MvPolynomial σ R} :
    HasSaturatedNewtonPolytope (rename e f) ↔ HasSaturatedNewtonPolytope f := by
  set L := renameRealEquiv e
  have hnewt : (rename e f).newtonPolytope = L '' f.newtonPolytope := by
    rw [newtonPolytope_def, newtonPolytope_def, exponentSupport_rename_equiv]
    exact (LinearMap.image_convexHull L.toLinearMap f.exponentSupport).symm
  have hint : ∀ x : σ → ℝ, L x ∈ intPoints τ ↔ x ∈ intPoints σ := by
    intro x
    simp only [mem_intPoints_iff]
    refine ⟨fun h i ↦ ?_, fun h j ↦ h (e.symm j)⟩
    simpa [L, renameRealEquiv] using h (e i)
  rw [hasSaturatedNewtonPolytope_iff, hasSaturatedNewtonPolytope_iff, hnewt,
    exponentSupport_rename_equiv]
  constructor
  · intro h
    ext x
    have hlx : L x ∈ L '' f.newtonPolytope ∩ intPoints τ ↔ L x ∈ L '' f.exponentSupport := by
      rw [h]
    rw [Set.mem_inter_iff, L.injective.mem_set_image, hint, L.injective.mem_set_image] at hlx
    simpa only [Set.mem_inter_iff] using hlx
  · intro h
    ext y
    obtain ⟨x, rfl⟩ := L.surjective y
    have hx : x ∈ f.newtonPolytope ∩ intPoints σ ↔ x ∈ f.exponentSupport := by rw [h]
    rw [Set.mem_inter_iff] at hx
    rw [Set.mem_inter_iff, L.injective.mem_set_image, hint,
      (renameRealEquiv e).injective.mem_set_image]
    exact hx

end HookInequalities

end Papers.arxiv_2507_22528
