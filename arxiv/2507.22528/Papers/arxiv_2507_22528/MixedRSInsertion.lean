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

public import Papers.arxiv_2507_22528.SuperWordRSK
public import TauCeti.Combinatorics.Young.Corner
public import TauCeti.Combinatorics.Young.StandardTableau.Basic
public import TauCeti.Combinatorics.Young.StandardTableau.Corner

import TauCeti.Combinatorics.Young.Diagram
import TauCeti.Combinatorics.Young.StandardTableau.LatticeWord

/-!
# Berele–Regev `(k, ℓ)`-Mixed Insertion, Recording, and Content Preservation

This module implements Berele–Regev's `(k, ℓ)`-mixed Robinson–Schensted insertion procedure
(`[BR87, §2.5–2.7]`) directly on `(k, ℓ)`-semistandard Young tableaux:

* **Even (`t`-letter, `< k`) insertion** scans left-to-right along each row (`firstGt`) and bumps
  the first strictly larger entry; if the bumped entry is a `t`-letter (`< k`) it continues to the
  next row down, and if the bumped entry is a `u`-letter (`≥ k`) it switches to column insertion in
  the next column to the right.
* **Odd (`u`-letter, `≥ k`) insertion** scans top-to-bottom down each column (`firstGt`) and bumps
  the first strictly larger entry (`≥ k`), continuing column insertion to the next column right.

## Main declarations

* `firstGt`, `lastLt`, `updateCell`, `insertCorner`, `restrictCorner`: array scan, pointwise
  grid update, and corner-diagram operations.
* `colInsertGrid`, `rowInsertGrid`, `ColInsInv`, `RowInsInv`, `colInsertGrid_spec`,
  `rowInsertGrid_spec`: Berele–Regev column- and row-insertion transitions preserving
  `SuperYoungTableau` invariants and exact cell multiplicities.
* `MixedRSState`, `mixedRSInit`, `mixedStepGrid`, `mixedStepCorner`, `mixedStep`,
  `mixedRSState`, `mixedRSInsertion`, `mixedRSRecording`: step-by-step mixed RS insertion and
  recording tableaux for `w : List (Fin k ⊕ Fin ℓ)`.
* `card_shape_mixedRSInsertion`, `shape_mixedRSInsertion_nil`, `tCount_mixedRSInsertion`,
  `uCount_mixedRSInsertion`, `superWeight_mixedRSInsertion`: shape cardinality, empty word, and
  content preservation.

## Source correspondence

Formalization of `SuperSchur.tex` (`arXiv:2507.22528v2`), using
standard Lean axioms:

* Theorem `\label{thm:BR-RS}` (L240–246) and `[BR87, §2.5–2.7]` (L263): `mixedStep`,
  `mixedRSInsertion`, `mixedRSRecording`, `tCount_mixedRSInsertion`, `uCount_mixedRSInsertion`,
  `superWeight_mixedRSInsertion`.
-/

public section

namespace Papers.arxiv_2507_22528

open TauCeti

/-! ### Grid scan, cell update, and corner diagram helpers -/

private def firstGtAux (f : ℕ → ℕ) (x i len : ℕ) : Option ℕ :=
  if _ : i < len then
    if x < f i then some i else firstGtAux f x (i + 1) len
  else none
termination_by len - i

/-- First index `j < len` satisfying `x < f j`, or `none` if `∀ j < len, f j ≤ x`. -/
def firstGt (f : ℕ → ℕ) (len x : ℕ) : Option ℕ :=
  firstGtAux f x 0 len

private lemma firstGtAux_eq_none_iff (f : ℕ → ℕ) (x i len : ℕ) :
    firstGtAux f x i len = none ↔ ∀ j, i ≤ j → j < len → f j ≤ x := by
  fun_induction firstGtAux f x i len with
  | case1 i hlt hgt =>
    simp only [reduceCtorEq, false_iff, not_forall, not_le]
    exact ⟨i, le_rfl, hlt, hgt⟩
  | case2 i hlt hle ih =>
    rw [ih]
    constructor
    · intro h j hij hj
      rcases Nat.eq_or_lt_of_le hij with rfl | hgt
      · exact Nat.le_of_not_lt hle
      · exact h j hgt hj
    · intro h j hj1 hj2
      exact h j (Nat.le_of_succ_le hj1) hj2
  | case3 i hge =>
    simp only [true_iff]
    intro j hij hj
    omega

/-- Characterization of `firstGt f len x = none`. -/
theorem firstGt_eq_none_iff (f : ℕ → ℕ) (len x : ℕ) :
    firstGt f len x = none ↔ ∀ j < len, f j ≤ x := by
  simpa [firstGt] using firstGtAux_eq_none_iff f x 0 len

private lemma firstGtAux_eq_some_iff (f : ℕ → ℕ) (x i len j : ℕ) :
    firstGtAux f x i len = some j ↔ i ≤ j ∧ j < len ∧ x < f j ∧ ∀ m, i ≤ m → m < j → f m ≤ x := by
  fun_induction firstGtAux f x i len with
  | case1 i hlt hgt =>
    simp only [Option.some.injEq]
    constructor
    · rintro rfl
      refine ⟨le_rfl, hlt, hgt, fun m hm1 hm2 ↦ ?_⟩
      omega
    · rintro ⟨hij, _, _, hm⟩
      by_contra hne
      have hlt' : i < j := lt_of_le_of_ne hij hne
      exact absurd (hm i le_rfl hlt') (not_le_of_gt hgt)
  | case2 i hlt hle ih =>
    rw [ih]
    constructor
    · rintro ⟨hij, hj, hxj, hm⟩
      refine ⟨Nat.le_of_succ_le hij, hj, hxj, fun m hm1 hm2 ↦ ?_⟩
      rcases Nat.eq_or_lt_of_le hm1 with rfl | hgt
      · exact Nat.le_of_not_lt hle
      · exact hm m hgt hm2
    · rintro ⟨hij, hj, hxj, hm⟩
      have hne : i ≠ j := by
        rintro rfl
        exact hle hxj
      refine ⟨by omega, hj, hxj, fun m hm1 hm2 ↦ hm m (Nat.le_of_succ_le hm1) hm2⟩
  | case3 i hge =>
    simp only [reduceCtorEq, false_iff, not_and]
    intro hij hj
    omega

/-- Characterization of `firstGt f len x = some j`. -/
theorem firstGt_eq_some_iff (f : ℕ → ℕ) (len x j : ℕ) :
    firstGt f len x = some j ↔ j < len ∧ x < f j ∧ ∀ m < j, f m ≤ x := by
  rw [firstGt, firstGtAux_eq_some_iff]
  simp

/-- Last index `j < len` satisfying `f j < y`, or `none` if `∀ j < len, y ≤ f j`. -/
def lastLt (f : ℕ → ℕ) : ℕ → ℕ → Option ℕ
  | 0, _ => none
  | n + 1, y => if f n < y then some n else lastLt f n y

/-- Characterization of `lastLt f len y = none`. -/
theorem lastLt_eq_none_iff (f : ℕ → ℕ) (len y : ℕ) :
    lastLt f len y = none ↔ ∀ j < len, y ≤ f j := by
  induction len with
  | zero => simp [lastLt]
  | succ n ih =>
    simp only [lastLt]
    split_ifs with hlt
    · simp only [false_iff, not_forall, not_le]
      exact ⟨n, Nat.lt_succ_self n, hlt⟩
    · rw [ih]
      constructor
      · intro h j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt' | rfl
        · exact h j hlt'
        · exact Nat.le_of_not_lt hlt
      · intro h j hj
        exact h j (Nat.lt_succ_of_lt hj)

/-- Characterization of `lastLt f len y = some j`. -/
theorem lastLt_eq_some_iff (f : ℕ → ℕ) (len y j : ℕ) :
    lastLt f len y = some j ↔ j < len ∧ f j < y ∧ ∀ m, j < m → m < len → y ≤ f m := by
  induction len with
  | zero => simp [lastLt]
  | succ n ih =>
    simp only [lastLt]
    split_ifs with hlt
    · simp only [Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨Nat.lt_succ_self n, hlt, fun m hm1 hm2 ↦ by omega⟩
      · rintro ⟨hj, _, hm⟩
        by_contra hne
        exact absurd (hm n (by omega) (Nat.lt_succ_self n)) (not_le_of_gt hlt)
    · rw [ih]
      constructor
      · rintro ⟨hj, hfy, hm⟩
        refine ⟨Nat.lt_succ_of_lt hj, hfy, fun m hm1 hm2 ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hm2 with hlt' | rfl
        · exact hm m hm1 hlt'
        · exact Nat.le_of_not_lt hlt
      · rintro ⟨hj, hfy, hm⟩
        have hne : j ≠ n := by
          rintro rfl
          exact hlt hfy
        exact ⟨by omega, hfy, fun m hm1 hm2 ↦ hm m hm1 (Nat.lt_succ_of_lt hm2)⟩

/-- Round-trip `firstGt → lastLt`: replacing `f j` with `x` turns `firstGt f len x = some j` into
`lastLt f' len (f j) = some j` whenever `f` is weakly increasing after `j`. -/
theorem lastLt_update_eq_some_of_firstGt {f f' : ℕ → ℕ} {len x j : ℕ}
    (hfirst : firstGt f len x = some j)
    (hmono : ∀ m, j < m → m < len → f j ≤ f m)
    (hpt : f' j = x) (hrest : ∀ m, m ≠ j → f' m = f m) :
    lastLt f' len (f j) = some j := by
  obtain ⟨hj, hxj, _⟩ := (firstGt_eq_some_iff f len x j).mp hfirst
  rw [lastLt_eq_some_iff]
  refine ⟨hj, hpt ▸ hxj, fun m hm1 hm2 ↦ ?_⟩
  rw [hrest m (ne_of_gt hm1)]
  exact hmono m hm1 hm2

/-- Round-trip `lastLt → firstGt`: replacing `f j` with `y` turns `lastLt f len y = some j` into
`firstGt f' len (f j) = some j` whenever `f` is weakly increasing up to `j`. -/
theorem firstGt_update_eq_some_of_lastLt {f f' : ℕ → ℕ} {len y j : ℕ}
    (hlast : lastLt f len y = some j)
    (hmono : ∀ m, m < j → f m ≤ f j)
    (hpt : f' j = y) (hrest : ∀ m, m ≠ j → f' m = f m) :
    firstGt f' len (f j) = some j := by
  obtain ⟨hj, hfy, _⟩ := (lastLt_eq_some_iff f len y j).mp hlast
  rw [firstGt_eq_some_iff]
  refine ⟨hj, hpt ▸ hfy, fun m hm ↦ ?_⟩
  rw [hrest m (ne_of_lt hm)]
  exact hmono m hm

/-- Pointwise update of a 2D natural-number grid `T` at cell `(r, c)`. -/
def updateCell (T : ℕ → ℕ → ℕ) (r c v : ℕ) : ℕ → ℕ → ℕ :=
  fun i j ↦ if i = r ∧ j = c then v else T i j

/-- Evaluating `updateCell T r c v` at `(i, j)`. -/
@[simp, grind =]
theorem updateCell_apply (T : ℕ → ℕ → ℕ) (r c v i j : ℕ) :
    updateCell T r c v i j = if i = r ∧ j = c then v else T i j := by rfl

/-- Updating `(r, c)` with `T r c` is the identity. -/
@[simp]
theorem updateCell_self (T : ℕ → ℕ → ℕ) (r c : ℕ) :
    updateCell T r c (T r c) = T := by
  funext i j
  simp only [updateCell_apply]
  split_ifs with h
  · rw [h.1, h.2]
  · rfl

/-- Overwriting `(r, c)` twice keeps the second value. -/
@[simp]
theorem updateCell_updateCell_self (T : ℕ → ℕ → ℕ) (r c v w : ℕ) :
    updateCell (updateCell T r c v) r c w = updateCell T r c w := by
  funext i j
  simp only [updateCell_apply]
  split_ifs <;> rfl

/-- Extending a `YoungDiagram` by an outer corner `(r, c)`. -/
noncomputable def insertCorner (lam : YoungDiagram) (r c : ℕ)
    (hr : 0 < r → (r - 1, c) ∈ lam) (hc : 0 < c → (r, c - 1) ∈ lam) : YoungDiagram where
  cells := insert (r, c) lam.cells
  isLowerSet := by
    intro p q hp hq
    simp only [Finset.coe_insert, Set.mem_insert_iff] at hq ⊢
    rcases hq with rfl | hq_mem
    · by_cases hq_eq : q = (r, c)
      · exact Or.inl hq_eq
      · right
        have hq_le : q.1 ≤ r ∧ q.2 ≤ c := hp
        by_cases h1 : q.1 < r
        · have hmem : (r - 1, c) ∈ lam := hr (by omega)
          exact lam.isLowerSet (Prod.mk_le_mk.mpr ⟨by omega, hq_le.2⟩) hmem
        · have h2 : q.2 < c := by
            rcases Nat.eq_or_lt_of_le hq_le.2 with heq | hlt
            · exact absurd (Prod.ext (by omega) heq) hq_eq
            · exact hlt
          have hmem : (r, c - 1) ∈ lam := hc (by omega)
          exact lam.isLowerSet (Prod.mk_le_mk.mpr ⟨hq_le.1, by omega⟩) hmem
    · right
      exact lam.isLowerSet hp hq_mem

/-- Membership in `insertCorner`. -/
@[simp]
theorem mem_insertCorner_iff (lam : YoungDiagram) {r c : ℕ}
    (hr : 0 < r → (r - 1, c) ∈ lam) (hc : 0 < c → (r, c - 1) ∈ lam) {p : ℕ × ℕ} :
    p ∈ insertCorner lam r c hr hc ↔ p = (r, c) ∨ p ∈ lam := by
  change p ∈ insert (r, c) lam.cells ↔ _
  rw [Finset.mem_insert, YoungDiagram.mem_cells]

/-- `(r, c)` is a corner of `insertCorner lam r c hr hc` whenever `(r, c) ∉ lam`. -/
theorem isCorner_insertCorner (lam : YoungDiagram) {r c : ℕ}
    (hr : 0 < r → (r - 1, c) ∈ lam) (hc : 0 < c → (r, c - 1) ∈ lam) (hnot : (r, c) ∉ lam) :
    (insertCorner lam r c hr hc).IsCorner (r, c) := by
  rw [YoungDiagram.isCorner_def]
  refine ⟨(mem_insertCorner_iff lam hr hc).mpr (Or.inl rfl), ?_, ?_⟩
  · rw [mem_insertCorner_iff]
    rintro (heq | hmem)
    · have := congrArg Prod.snd heq; omega
    · exact hnot (lam.up_left_mem le_rfl (Nat.le_succ c) hmem)
  · rw [mem_insertCorner_iff]
    rintro (heq | hmem)
    · have := congrArg Prod.fst heq; omega
    · exact hnot (lam.up_left_mem (Nat.le_succ r) le_rfl hmem)

/-- Erasing `(r, c)` from `insertCorner lam r c hr hc` recovers `lam`. -/
theorem erase_insertCorner (lam : YoungDiagram) {r c : ℕ}
    (hr : 0 < r → (r - 1, c) ∈ lam) (hc : 0 < c → (r, c - 1) ∈ lam) (hnot : (r, c) ∉ lam) :
    (insertCorner lam r c hr hc).erase (r, c) = lam := by
  apply YoungDiagram.ext
  rw [(isCorner_insertCorner lam hr hc hnot).cells_erase]
  change (insert (r, c) lam.cells).erase (r, c) = lam.cells
  exact Finset.erase_insert hnot

/-- For any corner `c` of `lam`, `(c.1 - 1, c.2) ∈ lam.erase c` whenever `0 < c.1`. -/
theorem mem_erase_up_of_isCorner {lam : YoungDiagram} {c : ℕ × ℕ} (hc : lam.IsCorner c)
    (hr : 0 < c.1) : (c.1 - 1, c.2) ∈ lam.erase c :=
  hc.mem_erase_iff.mpr
    ⟨lam.up_left_mem (Nat.sub_le _ _) le_rfl hc.mem,
      fun h ↦ by have := congrArg Prod.fst h; omega⟩

/-- For any corner `c` of `lam`, `(c.1, c.2 - 1) ∈ lam.erase c` whenever `0 < c.2`. -/
theorem mem_erase_left_of_isCorner {lam : YoungDiagram} {c : ℕ × ℕ} (hc : lam.IsCorner c)
    (hcol : 0 < c.2) : (c.1, c.2 - 1) ∈ lam.erase c :=
  hc.mem_erase_iff.mpr
    ⟨lam.up_left_mem le_rfl (Nat.sub_le _ _) hc.mem,
      fun h ↦ by have := congrArg Prod.snd h; omega⟩

/-- Reinserting a corner `c` into `lam.erase c` recovers `lam`. -/
theorem insertCorner_erase_self {lam : YoungDiagram} {c : ℕ × ℕ} (hc : lam.IsCorner c)
    (hr : 0 < c.1 → (c.1 - 1, c.2) ∈ lam.erase c := mem_erase_up_of_isCorner hc)
    (hcol : 0 < c.2 → (c.1, c.2 - 1) ∈ lam.erase c := mem_erase_left_of_isCorner hc) :
    insertCorner (lam.erase c) c.1 c.2 hr hcol = lam := by
  apply YoungDiagram.ext
  change insert c (lam.erase c).cells = lam.cells
  rw [hc.cells_erase, Finset.insert_erase ((YoungDiagram.mem_cells _).mpr hc.mem)]

/-- Restrict a `SuperYoungTableau` along corner erasure by zeroing out the corner `(c.1, c.2)`. -/
def restrictCorner {k ℓ : ℕ} {lam : YoungDiagram} (T : SuperYoungTableau k ℓ lam)
    {c : ℕ × ℕ} (hc : lam.IsCorner c) : SuperYoungTableau k ℓ (lam.erase c) where
  entry := updateCell T c.1 c.2 0
  entry_lt' {i j} hm := by
    have hm' := hc.mem_erase_iff.mp hm
    simp only [updateCell_apply]
    rw [ite_eq_right (fun h ↦ hm'.2 (Prod.ext h.1 h.2))]
    exact T.entry_lt hm'.1
  row_weak' {i j₁ j₂} hj h2 := by
    have h2' := hc.mem_erase_iff.mp h2
    have h1 := (lam.erase c).up_left_mem le_rfl hj.le h2
    have h1' := hc.mem_erase_iff.mp h1
    simp only [updateCell_apply]
    have hn1 : ¬ (i = c.1 ∧ j₁ = c.2) := fun h ↦ h1'.2 (Prod.ext h.1 h.2)
    have hn2 : ¬ (i = c.1 ∧ j₂ = c.2) := fun h ↦ h2'.2 (Prod.ext h.1 h.2)
    rw [ite_eq_right hn1, ite_eq_right hn2]
    exact T.row_weak hj h2'.1
  col_weak' {i₁ i₂ j} hi h2 := by
    have h2' := hc.mem_erase_iff.mp h2
    have h1 := (lam.erase c).up_left_mem hi.le le_rfl h2
    have h1' := hc.mem_erase_iff.mp h1
    simp only [updateCell_apply]
    have hn1 : ¬ (i₁ = c.1 ∧ j = c.2) := fun h ↦ h1'.2 (Prod.ext h.1 h.2)
    have hn2 : ¬ (i₂ = c.1 ∧ j = c.2) := fun h ↦ h2'.2 (Prod.ext h.1 h.2)
    rw [ite_eq_right hn1, ite_eq_right hn2]
    exact T.col_weak hi h2'.1
  row_strict_odd' {i j₁ j₂} hj h2 hodd := by
    have h2' := hc.mem_erase_iff.mp h2
    have h1 := (lam.erase c).up_left_mem le_rfl hj.le h2
    have h1' := hc.mem_erase_iff.mp h1
    simp only [updateCell_apply] at hodd ⊢
    have hn1 : ¬ (i = c.1 ∧ j₁ = c.2) := fun h ↦ h1'.2 (Prod.ext h.1 h.2)
    have hn2 : ¬ (i = c.1 ∧ j₂ = c.2) := fun h ↦ h2'.2 (Prod.ext h.1 h.2)
    rw [ite_eq_right hn1] at hodd ⊢
    rw [ite_eq_right hn2]
    exact T.row_strict_odd hj h2'.1 hodd
  col_strict_even' {i₁ i₂ j} hi h2 heven := by
    have h2' := hc.mem_erase_iff.mp h2
    have h1 := (lam.erase c).up_left_mem hi.le le_rfl h2
    have h1' := hc.mem_erase_iff.mp h1
    simp only [updateCell_apply] at heven ⊢
    have hn1 : ¬ (i₁ = c.1 ∧ j = c.2) := fun h ↦ h1'.2 (Prod.ext h.1 h.2)
    have hn2 : ¬ (i₂ = c.1 ∧ j = c.2) := fun h ↦ h2'.2 (Prod.ext h.1 h.2)
    rw [ite_eq_right hn2] at heven ⊢
    rw [ite_eq_right hn1]
    exact T.col_strict_even hi h2'.1 heven
  zeros' {i j} hm := by
    simp only [updateCell_apply]
    by_cases heq : i = c.1 ∧ j = c.2
    · exact ite_eq_left heq
    · rw [ite_eq_right heq]
      apply T.zeros
      intro hm_lam
      exact hm (hc.mem_erase_iff.mpr
        ⟨hm_lam, fun h ↦ heq ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩)

/-- Pointwise evaluation of `restrictCorner`. -/
@[simp, grind =]
theorem restrictCorner_apply {k ℓ : ℕ} {lam : YoungDiagram} (T : SuperYoungTableau k ℓ lam)
    {c : ℕ × ℕ} (hc : lam.IsCorner c) (i j : ℕ) :
    restrictCorner T hc i j = updateCell T c.1 c.2 0 i j := by
  rfl

/-! ### Berele–Regev `[BR87, §2.5–2.7]` column and row insertion -/

/-- Column insertion of an odd (`u`) value `u` starting at column `c` of a `(k, ℓ)`-tableau grid
`T` of shape `lam`. Scans column `c` for the first strictly larger entry and bumps rightward. -/
noncomputable def colInsertGrid (u c : ℕ) (lam : YoungDiagram) (T : ℕ → ℕ → ℕ) :
    (ℕ × ℕ) × (ℕ → ℕ → ℕ) :=
  match _ : firstGt (fun i ↦ T i c) (lam.colLen c) u with
  | none => ((lam.colLen c, c), updateCell T (lam.colLen c) c u)
  | some r => colInsertGrid (T r c) (c + 1) lam (updateCell T r c u)
termination_by lam.rowLen 0 - c
decreasing_by
  have hr : r < lam.colLen c := ((firstGt_eq_some_iff _ _ _ _).mp ‹_›).1
  have hmem : (0, c) ∈ lam := lam.up_left_mem (Nat.zero_le r) le_rfl (lam.mem_iff_lt_colLen.mpr hr)
  have hlt : c < lam.rowLen 0 := lam.mem_iff_lt_rowLen.mp hmem
  omega

/-- Row insertion of an even (`t`) value `v` starting at row `r` of a `(k, ℓ)`-tableau grid `T` of
shape `lam`. Scans row `r` for the first strictly larger entry; if the bumped entry `b < k`,
continues row insertion in row `r + 1`, and if `k ≤ b`, switches to `colInsertGrid` in column
`c + 1`. -/
noncomputable def rowInsertGrid (k v r : ℕ) (lam : YoungDiagram) (T : ℕ → ℕ → ℕ) :
    (ℕ × ℕ) × (ℕ → ℕ → ℕ) :=
  match _ : firstGt (fun j ↦ T r j) (lam.rowLen r) v with
  | none => ((r, lam.rowLen r), updateCell T r (lam.rowLen r) v)
  | some c =>
    let b := T r c
    let T' := updateCell T r c v
    if b < k then rowInsertGrid k b (r + 1) lam T' else colInsertGrid b (c + 1) lam T'
termination_by lam.colLen 0 - r
decreasing_by
  have hc : c < lam.rowLen r := ((firstGt_eq_some_iff _ _ _ _).mp ‹_›).1
  have hmem : (r, 0) ∈ lam := lam.up_left_mem le_rfl (Nat.zero_le c) (lam.mem_iff_lt_rowLen.mpr hc)
  have hlt : r < lam.colLen 0 := lam.mem_iff_lt_colLen.mp hmem
  omega

/-- Equation lemma for `colInsertGrid` when `firstGt` returns `none`. -/
theorem colInsertGrid_of_none {u c : ℕ} {lam : YoungDiagram} {T : ℕ → ℕ → ℕ}
    (h : firstGt (fun i ↦ T i c) (lam.colLen c) u = none) :
    colInsertGrid u c lam T = ((lam.colLen c, c), updateCell T (lam.colLen c) c u) := by
  rw [colInsertGrid, h]

/-- Equation lemma for `colInsertGrid` when `firstGt` returns `some r`. -/
theorem colInsertGrid_of_some {u c r : ℕ} {lam : YoungDiagram} {T : ℕ → ℕ → ℕ}
    (h : firstGt (fun i ↦ T i c) (lam.colLen c) u = some r) :
    colInsertGrid u c lam T = colInsertGrid (T r c) (c + 1) lam (updateCell T r c u) := by
  rw [colInsertGrid, h]

/-- Equation lemma for `rowInsertGrid` when `firstGt` returns `none`. -/
theorem rowInsertGrid_of_none {k v r : ℕ} {lam : YoungDiagram} {T : ℕ → ℕ → ℕ}
    (h : firstGt (fun j ↦ T r j) (lam.rowLen r) v = none) :
    rowInsertGrid k v r lam T = ((r, lam.rowLen r), updateCell T r (lam.rowLen r) v) := by
  rw [rowInsertGrid, h]

/-- Equation lemma for `rowInsertGrid` when `firstGt` returns `some c`. -/
theorem rowInsertGrid_of_some {k v r c : ℕ} {lam : YoungDiagram} {T : ℕ → ℕ → ℕ}
    (h : firstGt (fun j ↦ T r j) (lam.rowLen r) v = some c) :
    rowInsertGrid k v r lam T =
      if T r c < k then rowInsertGrid k (T r c) (r + 1) lam (updateCell T r c v)
      else colInsertGrid (T r c) (c + 1) lam (updateCell T r c v) := by
  rw [rowInsertGrid, h]

/-- Invariant for `colInsertGrid u c lam T` on a valid `SuperYoungTableau k ℓ lam`. -/
@[expose] def ColInsInv (k ℓ u c : ℕ) {lam : YoungDiagram} (T : SuperYoungTableau k ℓ lam) :
    Prop :=
  k ≤ u ∧ u < k + ℓ ∧
    ∀ c', c = c' + 1 →
      ∃ r_prev < lam.colLen c', T r_prev c' < u ∧ ((r_prev, c) ∈ lam → u < T r_prev c)

/-- Invariant for `rowInsertGrid k v r lam T` on a valid `SuperYoungTableau k ℓ lam`. -/
@[expose] def RowInsInv (k : ℕ) (v r : ℕ) {k_tot ℓ : ℕ} {lam : YoungDiagram}
    (T : SuperYoungTableau k_tot ℓ lam) : Prop :=
  v < k ∧
    ∀ r', r = r' + 1 →
      ∃ c_prev < lam.rowLen r', T r' c_prev < v ∧ ((r, c_prev) ∈ lam → v < T r c_prev)

/-- Bumping step of `colInsertGrid` preserving `SuperYoungTableau` and propagating `ColInsInv`. -/
theorem colInsertUpdate_superTableau {k ℓ u c r : ℕ} {lam : YoungDiagram}
    (T : SuperYoungTableau k ℓ lam) (hinv : ColInsInv k ℓ u c T)
    (hfirst : firstGt (fun i ↦ T i c) (lam.colLen c) u = some r) :
    ∃ (T' : SuperYoungTableau k ℓ lam),
      (⇑T' = updateCell T r c u) ∧
      ColInsInv k ℓ (T r c) (c + 1) T' := by
  obtain ⟨hku, hull, hbridge⟩ := hinv
  obtain ⟨hr, hub, hle_above⟩ := (firstGt_eq_some_iff _ _ _ _).mp hfirst
  have hrc : (r, c) ∈ lam := lam.mem_iff_lt_colLen.mpr hr
  have hlt_b : T r c < k + ℓ := T.entry_lt hrc
  have hkb : k ≤ T r c := le_trans hku hub.le
  have hleft_lt : ∀ j < c, T r j < u := by
    intro j hj
    obtain ⟨c', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : c ≠ 0)
    obtain ⟨r_prev, hr_prev, hprev_lt, hprev_gt⟩ := hbridge c' rfl
    have hr_le : r ≤ r_prev := by
      by_contra hnot
      have hlt_rp : r_prev < r := lt_of_not_ge hnot
      have hmem_rp : (r_prev, c' + 1) ∈ lam := lam.up_left_mem hlt_rp.le le_rfl hrc
      exact absurd (hle_above r_prev hlt_rp) (not_le_of_gt (hprev_gt hmem_rp))
    have hmem_pc' : (r, c') ∈ lam :=
      lam.up_left_mem le_rfl (Nat.le_succ c') hrc
    have hrc'_lt : T r c' < u :=
      lt_of_le_of_lt (T.col_weak_of_le hr_le (lam.mem_iff_lt_colLen.mpr hr_prev)) hprev_lt
    exact lt_of_le_of_lt (T.row_weak_of_le (by omega) hmem_pc') hrc'_lt
  let T' : SuperYoungTableau k ℓ lam :=
    { entry := updateCell T r c u
      entry_lt' := fun {i j} hm ↦ by
        simp only [updateCell_apply]
        split_ifs
        · exact hull
        · exact T.entry_lt hm
      row_weak' := fun {i j₁ j₂} hj h2 ↦ by
        simp only [updateCell_apply]
        by_cases h1e : i = r ∧ j₁ = c <;> by_cases h2e : i = r ∧ j₂ = c
        · omega
        · rw [ite_eq_left h1e, ite_eq_right h2e]
          rcases h1e with ⟨rfl, rfl⟩
          exact (hub.trans_le (T.row_weak hj h2)).le
        · rw [ite_eq_right h1e, ite_eq_left h2e]
          rcases h2e with ⟨rfl, rfl⟩
          exact (hleft_lt j₁ hj).le
        · rw [ite_eq_right h1e, ite_eq_right h2e]
          exact T.row_weak hj h2
      col_weak' := fun {i₁ i₂ j} hi h2 ↦ by
        simp only [updateCell_apply]
        by_cases h1e : i₁ = r ∧ j = c <;> by_cases h2e : i₂ = r ∧ j = c
        · omega
        · rw [ite_eq_left h1e, ite_eq_right h2e]
          rcases h1e with ⟨rfl, rfl⟩
          exact (hub.trans_le (T.col_weak hi h2)).le
        · rw [ite_eq_right h1e, ite_eq_left h2e]
          rcases h2e with ⟨rfl, rfl⟩
          exact hle_above i₁ hi
        · rw [ite_eq_right h1e, ite_eq_right h2e]
          exact T.col_weak hi h2
      row_strict_odd' := fun {i j₁ j₂} hj h2 hodd ↦ by
        simp only [updateCell_apply] at hodd ⊢
        by_cases h1e : i = r ∧ j₁ = c <;> by_cases h2e : i = r ∧ j₂ = c
        · omega
        · rw [ite_eq_left h1e, ite_eq_right h2e]
          rcases h1e with ⟨rfl, rfl⟩
          exact lt_of_lt_of_le hub (T.row_weak hj h2)
        · rw [ite_eq_right h1e, ite_eq_left h2e]
          rcases h2e with ⟨rfl, rfl⟩
          exact hleft_lt j₁ hj
        · rw [ite_eq_right h1e] at hodd ⊢
          rw [ite_eq_right h2e]
          exact T.row_strict_odd hj h2 hodd
      col_strict_even' := fun {i₁ i₂ j} hi h2 heven ↦ by
        simp only [updateCell_apply] at heven ⊢
        by_cases h1e : i₁ = r ∧ j = c <;> by_cases h2e : i₂ = r ∧ j = c
        · omega
        · rw [ite_eq_right h2e] at heven ⊢
          rw [ite_eq_left h1e]
          rcases h1e with ⟨rfl, rfl⟩
          have hle := T.col_weak hi h2
          omega
        · rw [ite_eq_left h2e] at heven
          omega
        · rw [ite_eq_right h2e] at heven ⊢
          rw [ite_eq_right h1e]
          exact T.col_strict_even hi h2 heven
      zeros' := fun {i j} hnot ↦ by
        simp only [updateCell_apply]
        split_ifs with heq
        · exact absurd (heq.1 ▸ heq.2 ▸ hrc) hnot
        · exact T.zeros hnot }
  refine ⟨T', rfl, hkb, hlt_b, fun c' hc' ↦ ?_⟩
  rcases Nat.succ_inj.mp hc' with rfl
  refine ⟨r, hr, ?_, fun hmem ↦ ?_⟩
  · simp [T', hub]
  · simp only [T', SuperYoungTableau.mk_apply, updateCell_apply]
    rw [ite_eq_right (fun h ↦ by omega)]
    exact T.row_strict_odd (Nat.lt_succ_self c) hmem hkb

/-- Terminal step of `colInsertGrid` preserving `SuperYoungTableau` on `insertCorner`. -/
theorem colInsertFinish_superTableau {k ℓ u c : ℕ} {lam : YoungDiagram}
    (T : SuperYoungTableau k ℓ lam) (hinv : ColInsInv k ℓ u c T)
    (hnone : firstGt (fun i ↦ T i c) (lam.colLen c) u = none) :
    let r := lam.colLen c
    (r, c) ∉ lam ∧ (0 < r → (r - 1, c) ∈ lam) ∧ (0 < c → (r, c - 1) ∈ lam) ∧
    ∃ (hr : 0 < r → (r - 1, c) ∈ lam) (hc : 0 < c → (r, c - 1) ∈ lam)
      (T' : SuperYoungTableau k ℓ (insertCorner lam r c hr hc)),
      ⇑T' = updateCell T r c u := by
  obtain ⟨hku, hull, hbridge⟩ := hinv
  have hle_col := (firstGt_eq_none_iff _ _ _).mp hnone
  let r := lam.colLen c
  have hnot : (r, c) ∉ lam := by
    rw [lam.mem_iff_lt_colLen]
    exact lt_irrefl r
  have hr : 0 < r → (r - 1, c) ∈ lam := fun hrpos ↦
    lam.mem_iff_lt_colLen.mpr (Nat.sub_lt hrpos Nat.one_pos)
  have hc : 0 < c → (r, c - 1) ∈ lam := by
    intro hcpos
    obtain ⟨c', hc'⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hcpos)
    have hcs : c - 1 = c' := by omega
    rw [hcs]
    obtain ⟨r_prev, hr_prev, _, hprev_gt⟩ := hbridge c' hc'
    have hr_le : r ≤ r_prev := by
      by_contra hnot_le
      have hlt_rp : r_prev < r := lt_of_not_ge hnot_le
      have hmem_rp : (r_prev, c) ∈ lam := lam.mem_iff_lt_colLen.mpr hlt_rp
      exact absurd (hle_col r_prev hlt_rp) (not_le_of_gt (hprev_gt hmem_rp))
    exact lam.mem_iff_lt_colLen.mpr (lt_of_le_of_lt hr_le hr_prev)
  have hleft_lt : ∀ j < c, T r j < u := by
    intro j hj
    have hcpos : 0 < c := lt_of_le_of_lt (Nat.zero_le j) hj
    obtain ⟨c', hc'⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hcpos)
    obtain ⟨r_prev, hr_prev, hprev_lt, hprev_gt⟩ := hbridge c' hc'
    have hr_le : r ≤ r_prev := by
      by_contra hnot_le
      have hlt_rp : r_prev < r := lt_of_not_ge hnot_le
      exact absurd (hle_col r_prev hlt_rp)
        (not_le_of_gt (hprev_gt (lam.mem_iff_lt_colLen.mpr hlt_rp)))
    have hmem_c' : (r, c') ∈ lam := lam.mem_iff_lt_colLen.mpr (lt_of_le_of_lt hr_le hr_prev)
    have hrc'_lt : T r c' < u :=
      lt_of_le_of_lt (T.col_weak_of_le hr_le (lam.mem_iff_lt_colLen.mpr hr_prev)) hprev_lt
    exact lt_of_le_of_lt (T.row_weak_of_le (by omega) hmem_c') hrc'_lt
  let lam' := insertCorner lam r c hr hc
  let T' : SuperYoungTableau k ℓ lam' :=
    { entry := updateCell T r c u
      entry_lt' := fun {i j} hm ↦ by
        simp only [updateCell_apply]
        split_ifs with heq
        · exact hull
        · have hmem : (i, j) ∈ lam := by
            rcases (mem_insertCorner_iff lam hr hc).mp hm with hrc | hlam
            · exact absurd ⟨congrArg Prod.fst hrc, congrArg Prod.snd hrc⟩ heq
            · exact hlam
          exact T.entry_lt hmem
      row_weak' := fun {i j₁ j₂} hj h2 ↦ by
        simp only [updateCell_apply]
        rcases (mem_insertCorner_iff lam hr hc).mp h2 with h2_rc | h2_lam
        · have hi : i = r := congrArg Prod.fst h2_rc
          have hj2 : j₂ = c := congrArg Prod.snd h2_rc
          subst hi hj2
          rw [ite_eq_right (fun h ↦ by omega), ite_eq_left ⟨rfl, rfl⟩]
          exact (hleft_lt j₁ hj).le
        · have hnot1 : ¬ (i = r ∧ j₁ = c) := by
            rintro ⟨rfl, rfl⟩
            exact hnot (lam.up_left_mem le_rfl hj.le h2_lam)
          have hnot2 : ¬ (i = r ∧ j₂ = c) := by
            rintro ⟨rfl, rfl⟩
            exact hnot h2_lam
          rw [ite_eq_right hnot1, ite_eq_right hnot2]
          exact T.row_weak hj h2_lam
      col_weak' := fun {i₁ i₂ j} hi h2 ↦ by
        simp only [updateCell_apply]
        rcases (mem_insertCorner_iff lam hr hc).mp h2 with h2_rc | h2_lam
        · have hi2 : i₂ = r := congrArg Prod.fst h2_rc
          have hj : j = c := congrArg Prod.snd h2_rc
          subst hi2 hj
          rw [ite_eq_right (fun h ↦ by omega), ite_eq_left ⟨rfl, rfl⟩]
          exact hle_col i₁ hi
        · have hnot1 : ¬ (i₁ = r ∧ j = c) := by
            rintro ⟨rfl, rfl⟩
            exact hnot (lam.up_left_mem hi.le le_rfl h2_lam)
          have hnot2 : ¬ (i₂ = r ∧ j = c) := by
            rintro ⟨rfl, rfl⟩
            exact hnot h2_lam
          rw [ite_eq_right hnot1, ite_eq_right hnot2]
          exact T.col_weak hi h2_lam
      row_strict_odd' := fun {i j₁ j₂} hj h2 hodd ↦ by
        simp only [updateCell_apply] at hodd ⊢
        rcases (mem_insertCorner_iff lam hr hc).mp h2 with h2_rc | h2_lam
        · have hi : i = r := congrArg Prod.fst h2_rc
          have hj2 : j₂ = c := congrArg Prod.snd h2_rc
          subst hi hj2
          rw [ite_eq_right (fun h ↦ by omega), ite_eq_left ⟨rfl, rfl⟩]
          exact hleft_lt j₁ hj
        · have hnot1 : ¬ (i = r ∧ j₁ = c) := by
            rintro ⟨rfl, rfl⟩
            exact hnot (lam.up_left_mem le_rfl hj.le h2_lam)
          have hnot2 : ¬ (i = r ∧ j₂ = c) := by
            rintro ⟨rfl, rfl⟩
            exact hnot h2_lam
          rw [ite_eq_right hnot1] at hodd ⊢
          rw [ite_eq_right hnot2]
          exact T.row_strict_odd hj h2_lam hodd
      col_strict_even' := fun {i₁ i₂ j} hi h2 heven ↦ by
        simp only [updateCell_apply] at heven ⊢
        rcases (mem_insertCorner_iff lam hr hc).mp h2 with h2_rc | h2_lam
        · have hi2 : i₂ = r := congrArg Prod.fst h2_rc
          have hj : j = c := congrArg Prod.snd h2_rc
          subst hi2 hj
          rw [ite_eq_left ⟨rfl, rfl⟩] at heven
          omega
        · have hnot1 : ¬ (i₁ = r ∧ j = c) := by
            rintro ⟨rfl, rfl⟩
            exact hnot (lam.up_left_mem hi.le le_rfl h2_lam)
          have hnot2 : ¬ (i₂ = r ∧ j = c) := by
            rintro ⟨rfl, rfl⟩
            exact hnot h2_lam
          rw [ite_eq_right hnot2] at heven ⊢
          rw [ite_eq_right hnot1]
          exact T.col_strict_even hi h2_lam heven
      zeros' := fun {i j} hnot' ↦ by
        simp only [updateCell_apply]
        have h1 : ¬ (i = r ∧ j = c) := fun h ↦
          hnot' ((mem_insertCorner_iff lam hr hc).mpr (Or.inl (Prod.ext h.1 h.2)))
        have h2 : (i, j) ∉ lam := fun h ↦
          hnot' ((mem_insertCorner_iff lam hr hc).mpr (Or.inr h))
        rw [ite_eq_right h1, T.zeros h2] }
  exact ⟨hnot, hr, hc, hr, hc, T', rfl⟩

/-- Bumping step of `rowInsertGrid` preserving `SuperYoungTableau` and propagating either
`RowInsInv` (when `T r c < k`) or `ColInsInv` (when `k ≤ T r c`). -/
theorem rowInsertUpdate_superTableau {k ℓ v r c : ℕ} {lam : YoungDiagram}
    (T : SuperYoungTableau k ℓ lam) (hinv : RowInsInv k v r T)
    (hfirst : firstGt (fun j ↦ T r j) (lam.rowLen r) v = some c) :
    ∃ (T' : SuperYoungTableau k ℓ lam),
      (⇑T' = updateCell T r c v) ∧
      (T r c < k → RowInsInv k (T r c) (r + 1) T') ∧
      (k ≤ T r c → ColInsInv k ℓ (T r c) (c + 1) T') := by
  obtain ⟨hvk, hbridge⟩ := hinv
  obtain ⟨hc, hvb, hle_left⟩ := (firstGt_eq_some_iff _ _ _ _).mp hfirst
  have hrc : (r, c) ∈ lam := lam.mem_iff_lt_rowLen.mpr hc
  have hlt_b : T r c < k + ℓ := T.entry_lt hrc
  have habove_lt : ∀ i < r, T i c < v := by
    intro i hi
    obtain ⟨r', hr_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    have hr1 : r = r' + 1 := hr_eq
    obtain ⟨c_prev, hc_prev, hprev_lt, hprev_gt⟩ := hbridge r' hr1
    have hc_le : c ≤ c_prev := by
      by_contra hnot
      have hlt_cp : c_prev < c := lt_of_not_ge hnot
      have hmem_cp : (r' + 1, c_prev) ∈ lam :=
        lam.up_left_mem le_rfl hlt_cp.le (by rw [← hr1]; exact hrc)
      exact absurd (hle_left c_prev hlt_cp) (not_le_of_gt (hprev_gt (by rw [hr1]; exact hmem_cp)))
    have hmem_r'c : (r', c) ∈ lam :=
      lam.up_left_mem (by omega) le_rfl hrc
    have hr'c_lt : T r' c < v :=
      lt_of_le_of_lt (T.row_weak_of_le hc_le (lam.mem_iff_lt_rowLen.mpr hc_prev)) hprev_lt
    exact lt_of_le_of_lt (T.col_weak_of_le (by omega) hmem_r'c) hr'c_lt
  let T' : SuperYoungTableau k ℓ lam :=
    { entry := updateCell T r c v
      entry_lt' := fun {i j} hm ↦ by
        simp only [updateCell_apply]
        split_ifs
        · exact lt_of_lt_of_le hvk (Nat.le_add_right k ℓ)
        · exact T.entry_lt hm
      row_weak' := fun {i j₁ j₂} hj h2 ↦ by
        simp only [updateCell_apply]
        by_cases h1e : i = r ∧ j₁ = c <;> by_cases h2e : i = r ∧ j₂ = c
        · omega
        · rw [ite_eq_left h1e, ite_eq_right h2e]
          rcases h1e with ⟨rfl, rfl⟩
          exact (hvb.trans_le (T.row_weak hj h2)).le
        · rw [ite_eq_right h1e, ite_eq_left h2e]
          rcases h2e with ⟨rfl, rfl⟩
          exact hle_left j₁ hj
        · rw [ite_eq_right h1e, ite_eq_right h2e]
          exact T.row_weak hj h2
      col_weak' := fun {i₁ i₂ j} hi h2 ↦ by
        simp only [updateCell_apply]
        by_cases h1e : i₁ = r ∧ j = c <;> by_cases h2e : i₂ = r ∧ j = c
        · omega
        · rw [ite_eq_left h1e, ite_eq_right h2e]
          rcases h1e with ⟨rfl, rfl⟩
          exact (hvb.trans_le (T.col_weak hi h2)).le
        · rw [ite_eq_right h1e, ite_eq_left h2e]
          rcases h2e with ⟨rfl, rfl⟩
          exact (habove_lt i₁ hi).le
        · rw [ite_eq_right h1e, ite_eq_right h2e]
          exact T.col_weak hi h2
      row_strict_odd' := fun {i j₁ j₂} hj h2 hodd ↦ by
        simp only [updateCell_apply] at hodd ⊢
        by_cases h1e : i = r ∧ j₁ = c <;> by_cases h2e : i = r ∧ j₂ = c
        · omega
        · rw [ite_eq_left h1e] at hodd
          omega
        · rw [ite_eq_right h1e, ite_eq_left h2e]
          rw [ite_eq_right h1e] at hodd
          rcases h2e with ⟨rfl, rfl⟩
          have hle := hle_left j₁ hj
          omega
        · rw [ite_eq_right h1e] at hodd ⊢
          rw [ite_eq_right h2e]
          exact T.row_strict_odd hj h2 hodd
      col_strict_even' := fun {i₁ i₂ j} hi h2 heven ↦ by
        simp only [updateCell_apply] at heven ⊢
        by_cases h1e : i₁ = r ∧ j = c <;> by_cases h2e : i₂ = r ∧ j = c
        · omega
        · rw [ite_eq_right h2e] at heven ⊢
          rw [ite_eq_left h1e]
          rcases h1e with ⟨rfl, rfl⟩
          exact lt_of_lt_of_le hvb (T.col_weak hi h2)
        · rw [ite_eq_right h1e, ite_eq_left h2e]
          rcases h2e with ⟨rfl, rfl⟩
          exact habove_lt i₁ hi
        · rw [ite_eq_right h2e] at heven ⊢
          rw [ite_eq_right h1e]
          exact T.col_strict_even hi h2 heven
      zeros' := fun {i j} hnot ↦ by
        simp only [updateCell_apply]
        split_ifs with heq
        · exact absurd (heq.1 ▸ heq.2 ▸ hrc) hnot
        · exact T.zeros hnot }
  refine ⟨T', rfl, fun hbk ↦ ⟨hbk, fun r' hr' ↦ ?_⟩, fun hkb ↦ ⟨hkb, hlt_b, fun c' hc' ↦ ?_⟩⟩
  · rcases Nat.succ_inj.mp hr' with rfl
    refine ⟨c, hc, ?_, fun hmem ↦ ?_⟩
    · simp [T', hvb]
    · simp only [T', SuperYoungTableau.mk_apply, updateCell_apply]
      rw [ite_eq_right (fun h ↦ by omega)]
      by_cases hev : T (r + 1) c < k
      · exact T.col_strict_even (Nat.lt_succ_self r) hmem hev
      · omega
  · rcases Nat.succ_inj.mp hc' with rfl
    refine ⟨r, lam.mem_iff_lt_colLen.mp hrc, ?_, fun hmem ↦ ?_⟩
    · simp [T', hvb]
    · simp only [T', SuperYoungTableau.mk_apply, updateCell_apply]
      rw [ite_eq_right (fun h ↦ by omega)]
      exact T.row_strict_odd (Nat.lt_succ_self c) hmem hkb

/-- Terminal step of `rowInsertGrid` preserving `SuperYoungTableau` on `insertCorner`. -/
theorem rowInsertFinish_superTableau {k ℓ v r : ℕ} {lam : YoungDiagram}
    (T : SuperYoungTableau k ℓ lam) (hinv : RowInsInv k v r T)
    (hnone : firstGt (fun j ↦ T r j) (lam.rowLen r) v = none) :
    let c := lam.rowLen r
    (r, c) ∉ lam ∧ (0 < r → (r - 1, c) ∈ lam) ∧ (0 < c → (r, c - 1) ∈ lam) ∧
    ∃ (hr : 0 < r → (r - 1, c) ∈ lam) (hc : 0 < c → (r, c - 1) ∈ lam)
      (T' : SuperYoungTableau k ℓ (insertCorner lam r c hr hc)),
      ⇑T' = updateCell T r c v := by
  obtain ⟨hvk, hbridge⟩ := hinv
  have hle_row := (firstGt_eq_none_iff _ _ _).mp hnone
  let c := lam.rowLen r
  have hnot : (r, c) ∉ lam := by
    rw [lam.mem_iff_lt_rowLen]
    exact lt_irrefl c
  have hr : 0 < r → (r - 1, c) ∈ lam := by
    intro hrpos
    obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hrpos)
    have hrs : r - 1 = r' := by omega
    rw [hrs]
    obtain ⟨c_prev, hc_prev, _, hprev_gt⟩ := hbridge r' hr'
    have hc_le : c ≤ c_prev := by
      by_contra hnot_le
      have hlt_cp : c_prev < c := lt_of_not_ge hnot_le
      have hmem_cp : (r, c_prev) ∈ lam := lam.mem_iff_lt_rowLen.mpr hlt_cp
      exact absurd (hle_row c_prev hlt_cp) (not_le_of_gt (hprev_gt hmem_cp))
    exact lam.mem_iff_lt_rowLen.mpr (lt_of_le_of_lt hc_le hc_prev)
  have hc : 0 < c → (r, c - 1) ∈ lam := fun hcpos ↦
    lam.mem_iff_lt_rowLen.mpr (Nat.sub_lt hcpos Nat.one_pos)
  have habove_lt : ∀ i < r, T i c < v := by
    intro i hi
    have hrpos : 0 < r := lt_of_le_of_lt (Nat.zero_le i) hi
    obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hrpos)
    obtain ⟨c_prev, hc_prev, hprev_lt, hprev_gt⟩ := hbridge r' hr'
    have hc_le : c ≤ c_prev := by
      by_contra hnot_le
      have hlt_cp : c_prev < c := lt_of_not_ge hnot_le
      exact absurd (hle_row c_prev hlt_cp)
        (not_le_of_gt (hprev_gt (lam.mem_iff_lt_rowLen.mpr hlt_cp)))
    have hmem_r' : (r', c) ∈ lam := lam.mem_iff_lt_rowLen.mpr (lt_of_le_of_lt hc_le hc_prev)
    have hr'c_lt : T r' c < v :=
      lt_of_le_of_lt (T.row_weak_of_le hc_le (lam.mem_iff_lt_rowLen.mpr hc_prev)) hprev_lt
    exact lt_of_le_of_lt (T.col_weak_of_le (by omega) hmem_r') hr'c_lt
  let lam' := insertCorner lam r c hr hc
  let T' : SuperYoungTableau k ℓ lam' :=
    { entry := updateCell T r c v
      entry_lt' := fun {i j} hm ↦ by
        simp only [updateCell_apply]
        split_ifs with heq
        · exact lt_of_lt_of_le hvk (Nat.le_add_right k ℓ)
        · have hmem : (i, j) ∈ lam := by
            rcases (mem_insertCorner_iff lam hr hc).mp hm with hrc | hlam
            · exact absurd ⟨congrArg Prod.fst hrc, congrArg Prod.snd hrc⟩ heq
            · exact hlam
          exact T.entry_lt hmem
      row_weak' := fun {i j₁ j₂} hj h2 ↦ by
        simp only [updateCell_apply]
        rcases (mem_insertCorner_iff lam hr hc).mp h2 with h2_rc | h2_lam
        · have hi : i = r := congrArg Prod.fst h2_rc
          have hj2 : j₂ = c := congrArg Prod.snd h2_rc
          subst hi hj2
          rw [ite_eq_right (fun h ↦ by omega), ite_eq_left ⟨rfl, rfl⟩]
          exact hle_row j₁ hj
        · have hnot1 : ¬ (i = r ∧ j₁ = c) := by
            rintro ⟨rfl, rfl⟩
            exact hnot (lam.up_left_mem le_rfl hj.le h2_lam)
          have hnot2 : ¬ (i = r ∧ j₂ = c) := by
            rintro ⟨rfl, rfl⟩
            exact hnot h2_lam
          rw [ite_eq_right hnot1, ite_eq_right hnot2]
          exact T.row_weak hj h2_lam
      col_weak' := fun {i₁ i₂ j} hi h2 ↦ by
        simp only [updateCell_apply]
        rcases (mem_insertCorner_iff lam hr hc).mp h2 with h2_rc | h2_lam
        · have hi2 : i₂ = r := congrArg Prod.fst h2_rc
          have hj : j = c := congrArg Prod.snd h2_rc
          subst hi2 hj
          rw [ite_eq_right (fun h ↦ by omega), ite_eq_left ⟨rfl, rfl⟩]
          exact (habove_lt i₁ hi).le
        · have hnot1 : ¬ (i₁ = r ∧ j = c) := by
            rintro ⟨rfl, rfl⟩
            exact hnot (lam.up_left_mem hi.le le_rfl h2_lam)
          have hnot2 : ¬ (i₂ = r ∧ j = c) := by
            rintro ⟨rfl, rfl⟩
            exact hnot h2_lam
          rw [ite_eq_right hnot1, ite_eq_right hnot2]
          exact T.col_weak hi h2_lam
      row_strict_odd' := fun {i j₁ j₂} hj h2 hodd ↦ by
        simp only [updateCell_apply] at hodd ⊢
        rcases (mem_insertCorner_iff lam hr hc).mp h2 with h2_rc | h2_lam
        · have hi : i = r := congrArg Prod.fst h2_rc
          have hj2 : j₂ = c := congrArg Prod.snd h2_rc
          subst hi hj2
          rw [ite_eq_right (fun h ↦ by omega)] at hodd
          have hle := hle_row j₁ hj
          omega
        · have hnot1 : ¬ (i = r ∧ j₁ = c) := by
            rintro ⟨rfl, rfl⟩
            exact hnot (lam.up_left_mem le_rfl hj.le h2_lam)
          have hnot2 : ¬ (i = r ∧ j₂ = c) := by
            rintro ⟨rfl, rfl⟩
            exact hnot h2_lam
          rw [ite_eq_right hnot1] at hodd ⊢
          rw [ite_eq_right hnot2]
          exact T.row_strict_odd hj h2_lam hodd
      col_strict_even' := fun {i₁ i₂ j} hi h2 heven ↦ by
        simp only [updateCell_apply] at heven ⊢
        rcases (mem_insertCorner_iff lam hr hc).mp h2 with h2_rc | h2_lam
        · have hi2 : i₂ = r := congrArg Prod.fst h2_rc
          have hj : j = c := congrArg Prod.snd h2_rc
          subst hi2 hj
          rw [ite_eq_right (fun h ↦ by omega), ite_eq_left ⟨rfl, rfl⟩]
          exact habove_lt i₁ hi
        · have hnot1 : ¬ (i₁ = r ∧ j = c) := by
            rintro ⟨rfl, rfl⟩
            exact hnot (lam.up_left_mem hi.le le_rfl h2_lam)
          have hnot2 : ¬ (i₂ = r ∧ j = c) := by
            rintro ⟨rfl, rfl⟩
            exact hnot h2_lam
          rw [ite_eq_right hnot2] at heven ⊢
          rw [ite_eq_right hnot1]
          exact T.col_strict_even hi h2_lam heven
      zeros' := fun {i j} hnot' ↦ by
        simp only [updateCell_apply]
        have h1 : ¬ (i = r ∧ j = c) := fun h ↦
          hnot' ((mem_insertCorner_iff lam hr hc).mpr (Or.inl (Prod.ext h.1 h.2)))
        have h2 : (i, j) ∉ lam := fun h ↦
          hnot' ((mem_insertCorner_iff lam hr hc).mpr (Or.inr h))
        rw [ite_eq_right h1, T.zeros h2] }
  exact ⟨hnot, hr, hc, hr, hc, T', rfl⟩

private lemma count_updateCell_finset_insert {S : Finset (ℕ × ℕ)} (T : ℕ → ℕ → ℕ)
    {r c u a : ℕ} (hnot : (r, c) ∉ S) :
    ((insert (r, c) S).filter fun p ↦ updateCell T r c u p.1 p.2 = a).card =
      (S.filter fun p ↦ T p.1 p.2 = a).card + (if a = u then 1 else 0) := by
  have h1 : (insert (r, c) S).filter (fun p ↦ updateCell T r c u p.1 p.2 = a) =
      if a = u then insert (r, c) (S.filter fun p ↦ T p.1 p.2 = a)
      else S.filter fun p ↦ T p.1 p.2 = a := by
    ext p
    by_cases hp : p = (r, c)
    · subst hp
      by_cases hau : a = u <;> simp [hnot, updateCell_apply, hau, eq_comm]
    · simp only [Finset.mem_filter, Finset.mem_insert, updateCell_apply]
      have hne : ¬ (p.1 = r ∧ p.2 = c) := fun h ↦ hp (Prod.ext h.1 h.2)
      split_ifs <;> simp [hp]
  rw [h1]
  split_ifs with hau
  · exact Finset.card_insert_of_notMem fun h ↦ hnot (Finset.mem_filter.mp h).1
  · rfl

private lemma count_updateCell_mem {lam : YoungDiagram} (T : ℕ → ℕ → ℕ)
    {r c u a : ℕ} (hmem : (r, c) ∈ lam) :
    (lam.cells.filter fun p ↦ updateCell T r c u p.1 p.2 = a).card + (if a = T r c then 1 else 0) =
      (lam.cells.filter fun p ↦ T p.1 p.2 = a).card + (if a = u then 1 else 0) := by
  let S := lam.cells.erase (r, c)
  have hnotS : (r, c) ∉ S := Finset.notMem_erase _ _
  have hS_ins : insert (r, c) S = lam.cells :=
    Finset.insert_erase ((YoungDiagram.mem_cells _).mpr hmem)
  have hL : (lam.cells.filter fun p ↦ updateCell T r c u p.1 p.2 = a).card =
      (S.filter fun p ↦ T p.1 p.2 = a).card + (if a = u then 1 else 0) := by
    rw [← hS_ins]
    exact count_updateCell_finset_insert T hnotS
  have hR : (lam.cells.filter fun p ↦ T p.1 p.2 = a).card =
      (S.filter fun p ↦ T p.1 p.2 = a).card + (if a = T r c then 1 else 0) := by
    rw [← hS_ins]
    have hself := count_updateCell_finset_insert T (r := r) (c := c) (u := T r c) (a := a) hnotS
    simpa only [updateCell_self] using hself
  omega

private lemma colInsertGrid_spec_aux {k ℓ : ℕ} (lam : YoungDiagram) :
    ∀ d u c (T : SuperYoungTableau k ℓ lam), lam.rowLen 0 - c ≤ d → ColInsInv k ℓ u c T →
      let res := colInsertGrid u c lam T
      let r := res.1.1
      let c' := res.1.2
      (r, c') ∉ lam ∧
      (0 < r → (r - 1, c') ∈ lam) ∧
      (0 < c' → (r, c' - 1) ∈ lam) ∧
      c ≤ c' ∧
      ∃ (hr : 0 < r → (r - 1, c') ∈ lam) (hc : 0 < c' → (r, c' - 1) ∈ lam)
        (T' : SuperYoungTableau k ℓ (insertCorner lam r c' hr hc)),
        ⇑T' = res.2 ∧
        (∀ a : ℕ,
          ((insertCorner lam r c' hr hc).cells.filter fun p ↦ T' p.1 p.2 = a).card =
            (lam.cells.filter fun p ↦ T p.1 p.2 = a).card + (if a = u then 1 else 0)) := by
  intro d
  induction d with
  | zero =>
    intro u c T hle hinv
    have hnone : firstGt (fun i ↦ T i c) (lam.colLen c) u = none := by
      by_contra hne
      rcases Option.ne_none_iff_exists'.mp hne with ⟨r, hr⟩
      have hr_lt := ((firstGt_eq_some_iff _ _ _ _).mp hr).1
      have h0c : (0, c) ∈ lam :=
        lam.up_left_mem (Nat.zero_le r) le_rfl (lam.mem_iff_lt_colLen.mpr hr_lt)
      have hclt := lam.mem_iff_lt_rowLen.mp h0c
      omega
    obtain ⟨hnot, hr, hc, hr', hc', T', hT'⟩ := colInsertFinish_superTableau T hinv hnone
    have hres : colInsertGrid u c lam T =
        ((lam.colLen c, c), updateCell (⇑T) (lam.colLen c) c u) := by
      rw [colInsertGrid, hnone]
    dsimp only
    rw [hres]
    dsimp only
    refine ⟨hnot, hr, hc, le_rfl, hr', hc', T', hT', fun a ↦ ?_⟩
    simp only [hT']
    change ((insert (lam.colLen c, c) lam.cells).filter
        fun p ↦ updateCell (⇑T) (lam.colLen c) c u p.1 p.2 = a).card = _
    exact count_updateCell_finset_insert (⇑T) hnot
  | succ d ih =>
    intro u c T hle hinv
    cases hfirst : firstGt (fun i ↦ T i c) (lam.colLen c) u with
    | none =>
      obtain ⟨hnot, hr, hc, hr', hc', T', hT'⟩ := colInsertFinish_superTableau T hinv hfirst
      have hres : colInsertGrid u c lam T =
          ((lam.colLen c, c), updateCell (⇑T) (lam.colLen c) c u) := by
        rw [colInsertGrid, hfirst]
      dsimp only
      rw [hres]
      dsimp only
      refine ⟨hnot, hr, hc, le_rfl, hr', hc', T', hT', fun a ↦ ?_⟩
      simp only [hT']
      change ((insert (lam.colLen c, c) lam.cells).filter
          fun p ↦ updateCell (⇑T) (lam.colLen c) c u p.1 p.2 = a).card = _
      exact count_updateCell_finset_insert (⇑T) hnot
    | some r =>
      have hr_lt : r < lam.colLen c := ((firstGt_eq_some_iff _ _ _ _).mp hfirst).1
      have hmem : (r, c) ∈ lam := lam.mem_iff_lt_colLen.mpr hr_lt
      have h0c : (0, c) ∈ lam := lam.up_left_mem (Nat.zero_le r) le_rfl hmem
      have hclt : c < lam.rowLen 0 := lam.mem_iff_lt_rowLen.mp h0c
      obtain ⟨T₁, hT₁, hinv₁⟩ := colInsertUpdate_superTableau T hinv hfirst
      have hrec := ih (T r c) (c + 1) T₁ (by omega) hinv₁
      have hgrid : colInsertGrid u c lam T = colInsertGrid (T r c) (c + 1) lam T₁ := by
        conv_lhs => rw [colInsertGrid, hfirst]
        dsimp only
        rw [← hT₁]
      rw [hgrid]
      obtain ⟨hnot, hr, hc, hcle, hr', hc', T', hT', hcnt⟩ := hrec
      refine ⟨hnot, hr, hc, Nat.le_of_succ_le hcle, hr', hc', T', hT', fun a ↦ ?_⟩
      have ha := hcnt a
      have hstep := count_updateCell_mem (⇑T) (a := a) (u := u) hmem
      have hEq : (lam.cells.filter fun p ↦ T₁ p.1 p.2 = a).card =
          (lam.cells.filter fun p ↦ updateCell (⇑T) r c u p.1 p.2 = a).card := by
        congr 1; ext p; simp [hT₁]
      omega

/-- Full specification of `colInsertGrid` on a `SuperYoungTableau` satisfying `ColInsInv`:
returns an outer corner `(r, c') ∉ lam`, a `SuperYoungTableau` on `insertCorner lam r c'`, and
exact multiplicity update `+1` at `u`. -/
theorem colInsertGrid_spec {k ℓ u c : ℕ} {lam : YoungDiagram}
    (T : SuperYoungTableau k ℓ lam) (hinv : ColInsInv k ℓ u c T) :
    let res := colInsertGrid u c lam T
    let r := res.1.1
    let c' := res.1.2
    (r, c') ∉ lam ∧
    (0 < r → (r - 1, c') ∈ lam) ∧
    (0 < c' → (r, c' - 1) ∈ lam) ∧
    c ≤ c' ∧
    ∃ (hr : 0 < r → (r - 1, c') ∈ lam) (hc : 0 < c' → (r, c' - 1) ∈ lam)
      (T' : SuperYoungTableau k ℓ (insertCorner lam r c' hr hc)),
      ⇑T' = res.2 ∧
      (∀ a : ℕ,
        ((insertCorner lam r c' hr hc).cells.filter fun p ↦ T' p.1 p.2 = a).card =
          (lam.cells.filter fun p ↦ T p.1 p.2 = a).card + (if a = u then 1 else 0)) :=
  colInsertGrid_spec_aux lam (lam.rowLen 0 - c) u c T le_rfl hinv

private lemma rowInsertGrid_spec_aux {k ℓ : ℕ} (lam : YoungDiagram) :
    ∀ d v r (T : SuperYoungTableau k ℓ lam), lam.colLen 0 - r ≤ d → RowInsInv k v r T →
      let res := rowInsertGrid k v r lam T
      let r' := res.1.1
      let c' := res.1.2
      (r', c') ∉ lam ∧
      (0 < r' → (r' - 1, c') ∈ lam) ∧
      (0 < c' → (r', c' - 1) ∈ lam) ∧
      ∃ (hr : 0 < r' → (r' - 1, c') ∈ lam) (hc : 0 < c' → (r', c' - 1) ∈ lam)
        (T' : SuperYoungTableau k ℓ (insertCorner lam r' c' hr hc)),
        ⇑T' = res.2 ∧
        (∀ a : ℕ,
          ((insertCorner lam r' c' hr hc).cells.filter fun p ↦ T' p.1 p.2 = a).card =
            (lam.cells.filter fun p ↦ T p.1 p.2 = a).card + (if a = v then 1 else 0)) := by
  intro d
  induction d with
  | zero =>
    intro v r T hle hinv
    have hnone : firstGt (fun j ↦ T r j) (lam.rowLen r) v = none := by
      by_contra hne
      rcases Option.ne_none_iff_exists'.mp hne with ⟨c, hc⟩
      have hc_lt := ((firstGt_eq_some_iff _ _ _ _).mp hc).1
      have hr0 : (r, 0) ∈ lam :=
        lam.up_left_mem le_rfl (Nat.zero_le c) (lam.mem_iff_lt_rowLen.mpr hc_lt)
      have hrlt := lam.mem_iff_lt_colLen.mp hr0
      omega
    obtain ⟨hnot, hr, hc, hr', hc', T', hT'⟩ := rowInsertFinish_superTableau T hinv hnone
    have hres : rowInsertGrid k v r lam T =
        ((r, lam.rowLen r), updateCell (⇑T) r (lam.rowLen r) v) := by
      rw [rowInsertGrid, hnone]
    dsimp only
    rw [hres]
    dsimp only
    refine ⟨hnot, hr, hc, hr', hc', T', hT', fun a ↦ ?_⟩
    simp only [hT']
    change ((insert (r, lam.rowLen r) lam.cells).filter
        fun p ↦ updateCell (⇑T) r (lam.rowLen r) v p.1 p.2 = a).card = _
    exact count_updateCell_finset_insert (⇑T) hnot
  | succ d ih =>
    intro v r T hle hinv
    cases hfirst : firstGt (fun j ↦ T r j) (lam.rowLen r) v with
    | none =>
      obtain ⟨hnot, hr, hc, hr', hc', T', hT'⟩ := rowInsertFinish_superTableau T hinv hfirst
      have hres : rowInsertGrid k v r lam T =
          ((r, lam.rowLen r), updateCell (⇑T) r (lam.rowLen r) v) := by
        rw [rowInsertGrid, hfirst]
      dsimp only
      rw [hres]
      dsimp only
      refine ⟨hnot, hr, hc, hr', hc', T', hT', fun a ↦ ?_⟩
      simp only [hT']
      change ((insert (r, lam.rowLen r) lam.cells).filter
          fun p ↦ updateCell (⇑T) r (lam.rowLen r) v p.1 p.2 = a).card = _
      exact count_updateCell_finset_insert (⇑T) hnot
    | some c =>
      have hc_lt : c < lam.rowLen r := ((firstGt_eq_some_iff _ _ _ _).mp hfirst).1
      have hmem : (r, c) ∈ lam := lam.mem_iff_lt_rowLen.mpr hc_lt
      have hr0 : (r, 0) ∈ lam := lam.up_left_mem le_rfl (Nat.zero_le c) hmem
      have hrlt : r < lam.colLen 0 := lam.mem_iff_lt_colLen.mp hr0
      obtain ⟨T₁, hT₁, hrow, hcol⟩ := rowInsertUpdate_superTableau T hinv hfirst
      by_cases hbk : T r c < k
      · have hgrid : rowInsertGrid k v r lam T = rowInsertGrid k (T r c) (r + 1) lam T₁ := by
          conv_lhs => rw [rowInsertGrid, hfirst]
          dsimp only
          rw [ite_eq_left hbk, ← hT₁]
        rw [hgrid]
        obtain ⟨hnot, hr, hc, hr', hc', T', hT', hcnt⟩ :=
          ih (T r c) (r + 1) T₁ (by omega) (hrow hbk)
        refine ⟨hnot, hr, hc, hr', hc', T', hT', fun a ↦ ?_⟩
        have ha := hcnt a
        have hstep := count_updateCell_mem (⇑T) (a := a) (u := v) hmem
        have hEq : (lam.cells.filter fun p ↦ T₁ p.1 p.2 = a).card =
            (lam.cells.filter fun p ↦ updateCell (⇑T) r c v p.1 p.2 = a).card := by
          congr 1; ext p; simp [hT₁]
        omega
      · have hgrid : rowInsertGrid k v r lam T = colInsertGrid (T r c) (c + 1) lam T₁ := by
          conv_lhs => rw [rowInsertGrid, hfirst]
          dsimp only
          rw [ite_eq_right hbk, ← hT₁]
        rw [hgrid]
        obtain ⟨hnot, hr, hc, _, hr', hc', T', hT', hcnt⟩ :=
          colInsertGrid_spec T₁ (hcol (not_lt.mp hbk))
        refine ⟨hnot, hr, hc, hr', hc', T', hT', fun a ↦ ?_⟩
        have ha := hcnt a
        have hstep := count_updateCell_mem (⇑T) (a := a) (u := v) hmem
        have hEq : (lam.cells.filter fun p ↦ T₁ p.1 p.2 = a).card =
            (lam.cells.filter fun p ↦ updateCell (⇑T) r c v p.1 p.2 = a).card := by
          congr 1; ext p; simp [hT₁]
        omega

/-- Full specification of `rowInsertGrid` on a `SuperYoungTableau` satisfying `RowInsInv`:
returns an outer corner `(r', c') ∉ lam`, a `SuperYoungTableau` on `insertCorner lam r' c'`, and
exact multiplicity update `+1` at `v`. -/
theorem rowInsertGrid_spec {k ℓ v r : ℕ} {lam : YoungDiagram}
    (T : SuperYoungTableau k ℓ lam) (hinv : RowInsInv k v r T) :
    let res := rowInsertGrid k v r lam T
    let r' := res.1.1
    let c' := res.1.2
    (r', c') ∉ lam ∧
    (0 < r' → (r' - 1, c') ∈ lam) ∧
    (0 < c' → (r', c' - 1) ∈ lam) ∧
    ∃ (hr : 0 < r' → (r' - 1, c') ∈ lam) (hc : 0 < c' → (r', c' - 1) ∈ lam)
      (T' : SuperYoungTableau k ℓ (insertCorner lam r' c' hr hc)),
      ⇑T' = res.2 ∧
      (∀ a : ℕ,
        ((insertCorner lam r' c' hr hc).cells.filter fun p ↦ T' p.1 p.2 = a).card =
          (lam.cells.filter fun p ↦ T p.1 p.2 = a).card + (if a = v then 1 else 0)) :=
  rowInsertGrid_spec_aux lam (lam.colLen 0 - r) v r T le_rfl hinv

/-! ### Single-step mixed insertion, recording tableau, and multiplicity preservation -/

/-- The unique standard Young tableau of the empty Young diagram `⊥`. -/
def botSYT : StandardYoungTableau ⊥ where
  toTableau :=
    let : IsEmpty ↥(⊥ : YoungDiagram).cells := ⟨fun c ↦ YoungDiagram.notMem_bot c.1 c.2⟩
    let : IsEmpty (Fin (⊥ : YoungDiagram).card) :=
      ⟨fun x ↦ by have hx := x.2; simp [YoungDiagram.card] at hx⟩
    Equiv.equivOfIsEmpty _ _
  row_strict' _ hc := absurd hc (YoungDiagram.notMem_bot _)
  col_strict' _ hc := absurd hc (YoungDiagram.notMem_bot _)

/-- Combined state of Berele–Regev's `(k, ℓ)`-mixed Robinson–Schensted insertion: a `(k, ℓ)`-hook
Young diagram `lam`, insertion tableau `P : SuperYoungTableau k ℓ lam`, and recording tableau
`Q : StandardYoungTableau lam`. -/
abbrev MixedRSState (k ℓ : ℕ) : Type :=
  Σ lam : {lam : YoungDiagram // lam.IsHookPartition k ℓ},
    SuperYoungTableau k ℓ lam.1 × StandardYoungTableau lam.1

/-- Initial state of mixed RS insertion for the empty word `[]`. -/
def mixedRSInit (k ℓ : ℕ) : MixedRSState k ℓ :=
  ⟨⟨⊥, YoungDiagram.isHookPartition_bot k ℓ⟩,
    SuperYoungTableau.canonical k ℓ ⊥ (YoungDiagram.isHookPartition_bot k ℓ), botSYT⟩

/-- The shape of the initial mixed RS state `mixedRSInit` is `⊥`. -/
@[simp]
theorem shape_mixedRSInit (k ℓ : ℕ) : (mixedRSInit k ℓ).1.1 = ⊥ := by
  rfl

/-- Raw single-letter Berele–Regev mixed insertion grid transition: row insertion (`r = 0`) for
even `t`-letters `Sum.inl i` and column insertion (`c = 0`) for odd `u`-letters `Sum.inr j`. -/
noncomputable def mixedStepGrid (k : ℕ) {ℓ : ℕ} (lam : YoungDiagram) (T : ℕ → ℕ → ℕ)
    (x : Fin k ⊕ Fin ℓ) : (ℕ × ℕ) × (ℕ → ℕ → ℕ) :=
  match x with
  | Sum.inl i => rowInsertGrid k i.1 0 lam T
  | Sum.inr j => colInsertGrid (k + j.1) 0 lam T

/-- Evaluating `mixedStepGrid` on an even `t`-letter `Sum.inl i`. -/
@[simp]
theorem mixedStepGrid_inl (k : ℕ) {ℓ : ℕ} (lam : YoungDiagram) (T : ℕ → ℕ → ℕ) (i : Fin k) :
    mixedStepGrid (ℓ := ℓ) k lam T (Sum.inl i) = rowInsertGrid k i.1 0 lam T := by
  rfl

/-- Evaluating `mixedStepGrid` on an odd `u`-letter `Sum.inr j`. -/
@[simp]
theorem mixedStepGrid_inr (k : ℕ) {ℓ : ℕ} (lam : YoungDiagram) (T : ℕ → ℕ → ℕ) (j : Fin ℓ) :
    mixedStepGrid k lam T (Sum.inr j) = colInsertGrid (k + j.1) 0 lam T := by
  rfl

/-- Specification of `mixedStepGrid` on any `SuperYoungTableau k ℓ lam` and `x : Fin k ⊕ Fin ℓ`. -/
theorem mixedStepGrid_spec {k ℓ : ℕ} {lam : YoungDiagram} (T : SuperYoungTableau k ℓ lam)
    (x : Fin k ⊕ Fin ℓ) :
    let res := mixedStepGrid k lam T x
    let r := res.1.1
    let c := res.1.2
    (r, c) ∉ lam ∧ (0 < r → (r - 1, c) ∈ lam) ∧ (0 < c → (r, c - 1) ∈ lam) ∧
    ∃ (hr : 0 < r → (r - 1, c) ∈ lam) (hc : 0 < c → (r, c - 1) ∈ lam)
      (T' : SuperYoungTableau k ℓ (insertCorner lam r c hr hc)),
      ⇑T' = res.2 ∧
      (∀ a : ℕ,
        ((insertCorner lam r c hr hc).cells.filter fun p ↦ T' p.1 p.2 = a).card =
          (lam.cells.filter fun p ↦ T p.1 p.2 = a).card +
            (if a = superLetterCode x then 1 else 0)) := by
  cases x with
  | inl i =>
    dsimp only [mixedStepGrid]
    rw [superLetterCode_inl]
    exact rowInsertGrid_spec T ⟨i.2, fun _ h ↦ absurd h (Nat.zero_ne_add_one _)⟩
  | inr j =>
    dsimp only [mixedStepGrid]
    rw [superLetterCode_inr]
    obtain ⟨h1, h2, h3, _, h4⟩ := colInsertGrid_spec T
      ⟨Nat.le_add_right k j.1, Nat.add_lt_add_left j.2 k,
        fun _ h ↦ absurd h (Nat.zero_ne_add_one _)⟩
    exact ⟨h1, h2, h3, h4⟩

/-- The corner cell added to `st.1.1` when inserting `x : Fin k ⊕ Fin ℓ` via `mixedStep`. -/
noncomputable def mixedStepCorner (k ℓ : ℕ) (st : MixedRSState k ℓ) (x : Fin k ⊕ Fin ℓ) :
    ℕ × ℕ :=
  (mixedStepGrid k st.1.1 st.2.1 x).1

/-- Definitional unfolding of `mixedStepCorner`. -/
theorem mixedStepCorner_def (k ℓ : ℕ) (st : MixedRSState k ℓ) (x : Fin k ⊕ Fin ℓ) :
    mixedStepCorner k ℓ st x = (mixedStepGrid k st.1.1 st.2.1 x).1 := by
  rfl

/-- Single-step Berele–Regev `(k, ℓ)`-mixed RS transition inserting `x : Fin k ⊕ Fin ℓ` into the
insertion tableau and extending the standard recording tableau at the newly added corner. -/
noncomputable def mixedStep (k ℓ : ℕ) (st : MixedRSState k ℓ) (x : Fin k ⊕ Fin ℓ) :
    MixedRSState k ℓ :=
  let lam := st.1.1
  let T := st.2.1
  let Q := st.2.2
  let res := mixedStepGrid k lam T x
  let c := res.1
  let hspec := mixedStepGrid_spec T x
  let hnot := hspec.1
  let hr := hspec.2.2.2.choose
  let hc := hspec.2.2.2.choose_spec.choose
  let T' := hspec.2.2.2.choose_spec.choose_spec.choose
  let lam' := insertCorner lam c.1 c.2 hr hc
  let hc_corner : lam'.IsCorner c := isCorner_insertCorner lam hr hc hnot
  let herase : lam'.erase c = lam := erase_insertCorner lam hr hc hnot
  let Q' : StandardYoungTableau lam' :=
    StandardYoungTableau.extend hc_corner (castSYT herase.symm Q)
  ⟨⟨lam', T'.isHookPartition⟩, T', Q'⟩

private lemma mixedStep_props (k ℓ : ℕ) (st : MixedRSState k ℓ) (x : Fin k ⊕ Fin ℓ) :
    let st' := mixedStep k ℓ st x
    let c := mixedStepCorner k ℓ st x
    st'.1.1.IsCorner c ∧
    st'.1.1.erase c = st.1.1 ∧
    (∀ hpos : 0 < st'.1.1.card, st'.2.2.maxCell hpos = c) ∧
    (∀ (d : st.1.1.cells) (hd : d.1 ∈ st'.1.1.cells),
      (st'.2.2 ⟨d.1, hd⟩).val = (st.2.2 d).val) ∧
    st'.2.2.rowWord = st.2.2.rowWord ++ [c.1] := by
  dsimp only [mixedStep, mixedStepCorner]
  set c := (mixedStepGrid k st.1.1 st.2.1 x).1
  set hspec := mixedStepGrid_spec st.2.1 x
  set hnot := hspec.1
  set hr := hspec.2.2.2.choose
  set hc := hspec.2.2.2.choose_spec.choose
  set lam' := insertCorner st.1.1 c.1 c.2 hr hc
  set hc_corner : lam'.IsCorner c := isCorner_insertCorner st.1.1 hr hc hnot
  set herase : lam'.erase c = st.1.1 := erase_insertCorner st.1.1 hr hc hnot
  set Q' : StandardYoungTableau lam' :=
    StandardYoungTableau.extend hc_corner (castSYT herase.symm st.2.2)
  refine ⟨hc_corner, herase, fun hpos ↦ ?_, fun d hd ↦ ?_, ?_⟩
  · rw [StandardYoungTableau.maxCell_eq_iff _ _ hc_corner.mem]
    exact StandardYoungTableau.extend_apply_self hc_corner _
  · have hne : d.1 ≠ c := fun heq ↦ by
      have hmem : c ∈ st.1.1 := heq ▸ (YoungDiagram.mem_cells _).mp d.2
      exact hnot hmem
    rw [StandardYoungTableau.extend_apply_val_of_ne hc_corner _ ⟨d.1, hd⟩ hne, castSYT_apply_val]
  · rw [StandardYoungTableau.rowWord_extend hc_corner, castSYT_rowWord]

/-- `mixedStepCorner` does not belong to `st.1.1`. -/
theorem mixedStepCorner_notMem (k ℓ : ℕ) (st : MixedRSState k ℓ) (x : Fin k ⊕ Fin ℓ) :
    mixedStepCorner k ℓ st x ∉ st.1.1 :=
  (mixedStepGrid_spec st.2.1 x).1

/-- The cell set of `(mixedStep k ℓ st x).1.1` inserts `mixedStepCorner` into `st.1.1.cells`. -/
theorem cells_mixedStep (k ℓ : ℕ) (st : MixedRSState k ℓ) (x : Fin k ⊕ Fin ℓ) :
    (mixedStep k ℓ st x).1.1.cells = insert (mixedStepCorner k ℓ st x) st.1.1.cells := by
  rfl

/-- `mixedStepCorner k ℓ st x` is a corner of `(mixedStep k ℓ st x).1.1`. -/
theorem isCorner_mixedStepCorner (k ℓ : ℕ) (st : MixedRSState k ℓ) (x : Fin k ⊕ Fin ℓ) :
    (mixedStep k ℓ st x).1.1.IsCorner (mixedStepCorner k ℓ st x) :=
  (mixedStep_props k ℓ st x).1

/-- Erasing `mixedStepCorner k ℓ st x` from `(mixedStep k ℓ st x).1.1` recovers `st.1.1`. -/
theorem erase_mixedStep (k ℓ : ℕ) (st : MixedRSState k ℓ) (x : Fin k ⊕ Fin ℓ) :
    (mixedStep k ℓ st x).1.1.erase (mixedStepCorner k ℓ st x) = st.1.1 :=
  (mixedStep_props k ℓ st x).2.1

/-- `mixedStep` increases shape cardinality by `1`. -/
theorem card_mixedStep (k ℓ : ℕ) (st : MixedRSState k ℓ) (x : Fin k ⊕ Fin ℓ) :
    (mixedStep k ℓ st x).1.1.card = st.1.1.card + 1 := by
  change (mixedStep k ℓ st x).1.1.cells.card = st.1.1.cells.card + 1
  rw [cells_mixedStep, Finset.card_insert_of_notMem (mixedStepCorner_notMem k ℓ st x)]

/-- Entry grid of `(mixedStep k ℓ st x).2.1` agrees with `(mixedStepGrid k st.1.1 st.2.1 x).2`. -/
theorem mixedStep_entry (k ℓ : ℕ) (st : MixedRSState k ℓ) (x : Fin k ⊕ Fin ℓ) :
    ⇑(mixedStep k ℓ st x).2.1 = (mixedStepGrid k st.1.1 st.2.1 x).2 :=
  (mixedStepGrid_spec st.2.1 x).2.2.2.choose_spec.choose_spec.choose_spec.1

/-- Multiplicity count of value `a` after `mixedStep k ℓ st x`. -/
theorem count_mixedStep (k ℓ : ℕ) (st : MixedRSState k ℓ) (x : Fin k ⊕ Fin ℓ) (a : ℕ) :
    ((mixedStep k ℓ st x).1.1.cells.filter fun p ↦ (mixedStep k ℓ st x).2.1 p.1 p.2 = a).card =
      (st.1.1.cells.filter fun p ↦ st.2.1 p.1 p.2 = a).card +
        (if a = superLetterCode x then 1 else 0) :=
  (mixedStepGrid_spec st.2.1 x).2.2.2.choose_spec.choose_spec.choose_spec.2 a

/-- The maximum-label cell of the recording tableau `(mixedStep k ℓ st x).2.2` is
`mixedStepCorner k ℓ st x`. -/
theorem maxCell_mixedStep_recording (k ℓ : ℕ) (st : MixedRSState k ℓ) (x : Fin k ⊕ Fin ℓ) :
    (mixedStep k ℓ st x).2.2.maxCell (by rw [card_mixedStep]; omega) =
      mixedStepCorner k ℓ st x :=
  (mixedStep_props k ℓ st x).2.2.1 _

/-- On cells of `st.1.1`, the recording tableau `(mixedStep k ℓ st x).2.2` keeps the labels of
`st.2.2`. -/
theorem mixedStep_recording_apply_val_of_mem (k ℓ : ℕ) (st : MixedRSState k ℓ) (x : Fin k ⊕ Fin ℓ)
    (d : st.1.1.cells) (hd : d.1 ∈ (mixedStep k ℓ st x).1.1.cells) :
    ((mixedStep k ℓ st x).2.2 ⟨d.1, hd⟩).val = (st.2.2 d).val :=
  (mixedStep_props k ℓ st x).2.2.2.1 d hd

/-- Row word of `(mixedStep k ℓ st x).2.2`. -/
theorem rowWord_mixedStep_recording (k ℓ : ℕ) (st : MixedRSState k ℓ) (x : Fin k ⊕ Fin ℓ) :
    (mixedStep k ℓ st x).2.2.rowWord =
      st.2.2.rowWord ++ [(mixedStepCorner k ℓ st x).1] :=
  (mixedStep_props k ℓ st x).2.2.2.2

/-- Full mixed RS state obtained by folding `mixedStep` left-to-right over `w`. -/
noncomputable def mixedRSState (k ℓ : ℕ) (w : List (Fin k ⊕ Fin ℓ)) : MixedRSState k ℓ :=
  w.foldl (mixedStep k ℓ) (mixedRSInit k ℓ)

/-- State of `mixedRSState` on the empty word `[]`. -/
@[simp]
theorem mixedRSState_nil (k ℓ : ℕ) : mixedRSState k ℓ [] = mixedRSInit k ℓ := by
  rfl

/-- Step recurrence for `mixedRSState` on `w ++ [x]`. -/
@[simp]
theorem mixedRSState_append_singleton (k ℓ : ℕ) (w : List (Fin k ⊕ Fin ℓ))
    (x : Fin k ⊕ Fin ℓ) :
    mixedRSState k ℓ (w ++ [x]) = mixedStep k ℓ (mixedRSState k ℓ w) x := by
  simp [mixedRSState]

/-- **Berele–Regev `(k, ℓ)`-mixed RS insertion tableau** `P(w)` (with its `(k, ℓ)`-hook shape)
of a word `w : List (Fin k ⊕ Fin ℓ)`. -/
@[expose] noncomputable def mixedRSInsertion (k ℓ : ℕ) (w : List (Fin k ⊕ Fin ℓ)) :
    Σ lam : {lam : YoungDiagram // lam.IsHookPartition k ℓ}, SuperYoungTableau k ℓ lam.1 :=
  ⟨(mixedRSState k ℓ w).1, (mixedRSState k ℓ w).2.1⟩

/-- **Berele–Regev `(k, ℓ)`-mixed RS recording tableau** `Q(w)` of `w : List (Fin k ⊕ Fin ℓ)`. -/
@[expose] noncomputable def mixedRSRecording (k ℓ : ℕ) (w : List (Fin k ⊕ Fin ℓ)) :
    StandardYoungTableau (mixedRSInsertion k ℓ w).1.1 :=
  (mixedRSState k ℓ w).2.2

/-- On the empty word `[]`, the insertion shape is `⊥`. -/
@[simp]
theorem shape_mixedRSInsertion_nil (k ℓ : ℕ) : (mixedRSInsertion k ℓ []).1.1 = ⊥ := by
  rfl

/-- The cardinality of the insertion shape `(mixedRSInsertion k ℓ w).1.1` equals `w.length`. -/
theorem card_shape_mixedRSInsertion (k ℓ : ℕ) (w : List (Fin k ⊕ Fin ℓ)) :
    (mixedRSInsertion k ℓ w).1.1.card = w.length := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w x ih =>
    change (mixedRSState k ℓ (w ++ [x])).1.1.card = (w ++ [x]).length
    rw [mixedRSState_append_singleton, card_mixedStep, List.length_append, List.length_singleton]
    exact congrArg (· + 1) ih

private lemma count_mixedRSState (k ℓ : ℕ) (w : List (Fin k ⊕ Fin ℓ)) (a : ℕ) :
    ((mixedRSState k ℓ w).1.1.cells.filter
        fun p ↦ (mixedRSState k ℓ w).2.1 p.1 p.2 = a).card =
      (w.filter fun x ↦ decide (superLetterCode x = a)).length := by
  induction w using List.reverseRecOn with
  | nil => simp [mixedRSInit]
  | append_singleton w x ih =>
    have hstep := count_mixedStep k ℓ (mixedRSState k ℓ w) x a
    have hcells := congrArg
      (fun s : MixedRSState k ℓ ↦ (s.1.1.cells.filter fun p ↦ s.2.1 p.1 p.2 = a).card)
      (mixedRSState_append_singleton k ℓ w x)
    rw [hcells, hstep, ih, List.filter_append, List.length_append]
    congr 1
    by_cases h : superLetterCode x = a
    · simp [h]
    · have h' : a ≠ superLetterCode x := Ne.symm h
      simp [h, h']

/-- `tCount` of the mixed RS insertion tableau counts occurrences of `Sum.inl i` in `w`. -/
theorem tCount_mixedRSInsertion (k ℓ : ℕ) (w : List (Fin k ⊕ Fin ℓ)) (i : Fin k) :
    tCount (mixedRSInsertion k ℓ w).2 i = w.count (Sum.inl i) := by
  rw [tCount_def]
  change ((mixedRSState k ℓ w).1.1.cells.filter
      fun p ↦ (mixedRSState k ℓ w).2.1 p.1 p.2 = i.1).card = _
  rw [count_mixedRSState, List.count_eq_length_filter]
  congr 1; refine List.filter_congr fun x _ ↦ ?_
  cases x with
  | inl i' =>
    rw [Bool.eq_iff_iff]
    simp only [superLetterCode_inl, decide_eq_true_eq, beq_iff_eq, Sum.inl.injEq, Fin.ext_iff]
  | inr j =>
    have hlt : i.1 < k + j.1 := lt_of_lt_of_le i.2 (Nat.le_add_right k j.1)
    simp [superLetterCode_inr, hlt.ne']

/-- `uCount` of the mixed RS insertion tableau counts occurrences of `Sum.inr j` in `w`. -/
theorem uCount_mixedRSInsertion (k ℓ : ℕ) (w : List (Fin k ⊕ Fin ℓ)) (j : Fin ℓ) :
    uCount (mixedRSInsertion k ℓ w).2 j = w.count (Sum.inr j) := by
  rw [uCount_def]
  change ((mixedRSState k ℓ w).1.1.cells.filter
      fun p ↦ (mixedRSState k ℓ w).2.1 p.1 p.2 = k + j.1).card = _
  rw [count_mixedRSState, List.count_eq_length_filter]
  congr 1; refine List.filter_congr fun x _ ↦ ?_
  cases x with
  | inl i =>
    have hlt : i.1 < k + j.1 := lt_of_lt_of_le i.2 (Nat.le_add_right k j.1)
    simp [superLetterCode_inl, hlt.ne]
  | inr j' =>
    rw [Bool.eq_iff_iff]
    simp only [superLetterCode_inr, decide_eq_true_eq, beq_iff_eq, Sum.inr.injEq, Fin.ext_iff]
    constructor <;> intro h <;> omega

/-- Coordinate evaluation of `superWeight (mixedRSInsertion k ℓ w).2` equals letter count in `w`. -/
@[simp]
theorem superWeight_mixedRSInsertion_apply (k ℓ : ℕ) (w : List (Fin k ⊕ Fin ℓ))
    (e : Fin k ⊕ Fin ℓ) :
    superWeight (mixedRSInsertion k ℓ w).2 e = w.count e := by
  cases e with
  | inl i => simp [tCount_mixedRSInsertion]
  | inr j => simp [uCount_mixedRSInsertion]

/-- Total weight preservation: `superWeight (mixedRSInsertion k ℓ w).2` equals the multiplicity
`Finsupp` of `w`. -/
theorem superWeight_mixedRSInsertion (k ℓ : ℕ) (w : List (Fin k ⊕ Fin ℓ)) :
    superWeight (mixedRSInsertion k ℓ w).2 =
      Finsupp.equivFunOnFinite.symm (fun e ↦ w.count e) := by
  ext e
  simp

end Papers.arxiv_2507_22528
