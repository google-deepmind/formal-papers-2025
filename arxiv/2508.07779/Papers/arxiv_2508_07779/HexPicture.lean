module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deepalakshmi D, Lisa Mathew, "Hexagonal
   Picture Scanning Automata", arXiv:2508.07779v1, https://arxiv.org/abs/2508.07779. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Hexagonal Pictures and Dihedral Symmetry Operations

This module formalizes Section 2 (Preliminaries: hexagonal pictures, bordered hexagonal pictures,
and hexagonal picture languages) and Section 3 (Operations on hexagonal pictures) of
Deepalakshmi D and Lisa Mathew, *Hexagonal Picture Scanning Automata* (`arXiv:2508.07779v1`).

## Main definitions

* `HexCell l m n`: coordinates `(i, j, k)` of cells in a non-empty hexagonal grid of side lengths
  `(l, m, n)`.
* `HexPicture Σ`: non-empty hexagonal pictures over `Σ` (elements of `Σ^{++H}`), together with
  `HexPictureWithEmpty Σ` (`Σ^{**H}`) and the bordered picture `HexPicture.bordered` (`\widehat{p}`
  of size `(l + 1, m + 1, n + 1)`).
* `HexPictureLanguage Σ` and `HexPictureLanguageFamily Σ`: sets and families of non-empty hexagonal
  pictures.
* `opI`, `opR1`..`opR5`, `opr0`..`opr5`: the twelve hexagonal symmetry operations in
  `DihedralGroup 6`, acting on `HexPicture Σ` via `MulAction (DihedralGroup 6) (HexPicture Σ)`,
  on picture languages via `applyLang`, and on language families via `applyFamily`.

## Main results

* `instMulActionDihedralGroupHexPicture`: genuine left group action of `DihedralGroup 6` on
  `HexPicture Σ` matching clockwise rotations `R_n` (`nπ/3`) and reflections `r_n` (across the
  line at angle `nπ/6`).
* Composition and normal-form theorems for both standard function composition (`*` in
  `DihedralGroup 6`) and the left-to-right composition order (`opSeq`) tabulated in Tables 1 and 2
  of `main.tex`.
-/

namespace Papers.arxiv_2508_07779

public section

/-- Coordinates `(i, j, k)` of a cell in a non-empty hexagonal grid of side lengths `(l, m, n)`.
Here `i` indexes vertical columns left-to-right (`0 ≤ i ≤ m + n - 2`), `j` indexes lines of slope
`+30°` (`0 ≤ j ≤ l + n - 2`), and `k` indexes lines of slope `-30°` (`0 ≤ k ≤ l + m - 2`),
subject to `i + j + k + 3 = l + m + n`. -/
@[ext]
structure HexCell (l m n : ℕ) where
  /-- Column index (0-based, left-to-right). -/
  i : ℕ
  /-- Axis-1 line index (0-based, increasing toward angle `120°`). -/
  j : ℕ
  /-- Axis-2 line index (0-based, increasing toward angle `240°`). -/
  k : ℕ
  /-- Upper bound on `i`. -/
  hi : i + 2 ≤ m + n
  /-- Upper bound on `j`. -/
  hj : j + 2 ≤ l + n
  /-- Upper bound on `k`. -/
  hk : k + 2 ≤ l + m
  /-- Plane invariant relating `(i, j, k)` to the side lengths `(l, m, n)`. -/
  hsum : i + j + k + 3 = l + m + n
deriving DecidableEq

/-- Reindex a `HexCell` along equalities of side lengths. -/
@[expose]
def HexCell.cast {l₁ m₁ n₁ l₂ m₂ n₂ : ℕ}
    (hl : l₁ = l₂) (hm : m₁ = m₂) (hn : n₁ = n₂) (c : HexCell l₁ m₁ n₁) :
    HexCell l₂ m₂ n₂ where
  i := c.i
  j := c.j
  k := c.k
  hi := by subst hl; subst hm; subst hn; exact c.hi
  hj := by subst hl; subst hm; subst hn; exact c.hj
  hk := by subst hl; subst hm; subst hn; exact c.hk
  hsum := by subst hl; subst hm; subst hn; exact c.hsum

@[simp]
theorem HexCell.cast_rfl {l m n : ℕ} (c : HexCell l m n) :
    c.cast rfl rfl rfl = c := rfl

/-- A non-empty hexagonal picture of side lengths `(l, m, n)` over an alphabet `Σ`
(an element of `Σ^{++H}` in Section 2 of `main.tex`, with `1 ≤ l`, `1 ≤ m`, `1 ≤ n`). -/
structure HexPicture (α : Type*) where
  /-- Length of the left and right vertical sides. -/
  l : ℕ
  /-- Length of the top-left and bottom-right sides. -/
  m : ℕ
  /-- Length of the top-right and bottom-left sides. -/
  n : ℕ
  /-- Positivity of the side length `l`. -/
  hl : 1 ≤ l
  /-- Positivity of the side length `m`. -/
  hm : 1 ≤ m
  /-- Positivity of the side length `n`. -/
  hn : 1 ≤ n
  /-- Symbol stored at each cell of the hexagonal grid. -/
  val : HexCell l m n → α

/-- Extensionality for `HexPicture`: two pictures are equal iff they have the same side lengths
and agree on every cell. -/
theorem HexPicture.ext {α : Type*} {P Q : HexPicture α}
    (hl : P.l = Q.l) (hm : P.m = Q.m) (hn : P.n = Q.n)
    (hval : ∀ c : HexCell P.l P.m P.n, P.val c = Q.val (c.cast hl hm hn)) : P = Q := by
  cases P with
  | mk l₁ m₁ n₁ hl₁ hm₁ hn₁ val₁ =>
    cases Q with
    | mk l₂ m₂ n₂ hl₂ hm₂ hn₂ val₂ =>
      simp only at hl hm hn
      subst hl; subst hm; subst hn
      congr 1
      funext c
      exact hval c

/-- The collection `Σ^{**H}` of all hexagonal pictures over `Σ`, including the empty picture
`none` (denoted `λ` in Section 2 of `main.tex`). -/
abbrev HexPictureWithEmpty (α : Type*) := Option (HexPicture α)

/-- The empty hexagonal picture `λ ∈ Σ^{**H}`. -/
@[expose]
def emptyHexPicture (α : Type*) : HexPictureWithEmpty α := none

/-- A hexagonal picture language over `Σ` (a subset of `Σ^{++H}`). -/
abbrev HexPictureLanguage (α : Type*) := Set (HexPicture α)

/-- A family of hexagonal picture languages over `Σ`. -/
abbrev HexPictureLanguageFamily (α : Type*) := Set (HexPictureLanguage α)

/-- Constant hexagonal picture of side lengths `(l, m, n)` filled with a single symbol `a`. -/
@[expose]
def HexPicture.const {α : Type*} (l m n : ℕ) (hl : 1 ≤ l) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (a : α) : HexPicture α where
  l := l
  m := m
  n := n
  hl := hl
  hm := hm
  hn := hn
  val := fun _ ↦ a

/-- Vertical side length of a constant hexagonal picture. -/
@[simp] theorem HexPicture.const_l {α : Type*} (l m n : ℕ) (hl : 1 ≤ l) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (a : α) : (HexPicture.const l m n hl hm hn a).l = l := rfl

/-- Top-left side length of a constant hexagonal picture. -/
@[simp] theorem HexPicture.const_m {α : Type*} (l m n : ℕ) (hl : 1 ≤ l) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (a : α) : (HexPicture.const l m n hl hm hn a).m = m := rfl

/-- Top-right side length of a constant hexagonal picture. -/
@[simp] theorem HexPicture.const_n {α : Type*} (l m n : ℕ) (hl : 1 ≤ l) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (a : α) : (HexPicture.const l m n hl hm hn a).n = n := rfl

/-- Cell value of a constant hexagonal picture. -/
@[simp] theorem HexPicture.const_val {α : Type*} (l m n : ℕ) (hl : 1 ≤ l) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (a : α) (c : HexCell l m n) : (HexPicture.const l m n hl hm hn a).val c = a := rfl

/-- Bordered hexagonal picture `\widehat{p}` of size `(l + 1, m + 1, n + 1)` obtained by
surrounding `P` with the border marker `none` (`#`), keeping interior symbols as `some a`
(Section 2, `main.tex` line 218 and Figure 1b). -/
@[expose]
def HexPicture.bordered {α : Type*} (P : HexPicture α) : HexPicture (Option α) where
  l := P.l + 1
  m := P.m + 1
  n := P.n + 1
  hl := by have := P.hl; omega
  hm := by have := P.hm; omega
  hn := by have := P.hn; omega
  val c :=
    if h : 1 ≤ c.i ∧ c.i + 3 ≤ P.m + P.n + 2 ∧
        1 ≤ c.j ∧ c.j + 3 ≤ P.l + P.n + 2 ∧
        1 ≤ c.k ∧ c.k + 3 ≤ P.l + P.m + 2 then
      some (P.val
        { i := c.i - 1
          j := c.j - 1
          k := c.k - 1
          hi := by omega
          hj := by omega
          hk := by omega
          hsum := by have := c.hsum; omega })
    else
      none

/-- Interior cells of `P.bordered` recover the symbols of `P`. -/
theorem HexPicture.bordered_interior {α : Type*} (P : HexPicture α) (c : HexCell P.l P.m P.n) :
    P.bordered.val
      { i := c.i + 1
        j := c.j + 1
        k := c.k + 1
        hi := by have := c.hi; simp only [HexPicture.bordered]; omega
        hj := by have := c.hj; simp only [HexPicture.bordered]; omega
        hk := by have := c.hk; simp only [HexPicture.bordered]; omega
        hsum := by have := c.hsum; simp only [HexPicture.bordered]; omega } = some (P.val c) := by
  have hi := c.hi
  have hj := c.hj
  have hk := c.hk
  have hcond : 1 ≤ c.i + 1 ∧ c.i + 1 + 3 ≤ P.m + P.n + 2 ∧
      1 ≤ c.j + 1 ∧ c.j + 1 + 3 ≤ P.l + P.n + 2 ∧
      1 ≤ c.k + 1 ∧ c.k + 1 + 3 ≤ P.l + P.m + 2 := by omega
  simp [HexPicture.bordered, hcond]

/-- Boundary cells of `P.bordered` (where one coordinate is `0` or maximal) hold `none` (`#`). -/
theorem HexPicture.bordered_boundary {α : Type*} (P : HexPicture α)
    (c : HexCell (P.l + 1) (P.m + 1) (P.n + 1))
    (hb : c.i = 0 ∨ c.i = P.m + P.n ∨ c.j = 0 ∨ c.j = P.l + P.n ∨
      c.k = 0 ∨ c.k = P.l + P.m) :
    P.bordered.val c = none := by
  have hneg : ¬ (1 ≤ c.i ∧ c.i + 3 ≤ P.m + P.n + 2 ∧
      1 ≤ c.j ∧ c.j + 3 ≤ P.l + P.n + 2 ∧
      1 ≤ c.k ∧ c.k + 3 ≤ P.l + P.m + 2) := by omega
  simp only [HexPicture.bordered, hneg, ↓reduceDIte]

/-! ### The twelve hexagonal symmetry operations in `DihedralGroup 6` -/

/-- Identity operation `I = R_0` on hexagonal pictures (`DihedralGroup.r 0`). -/
@[expose, reducible] def opI : DihedralGroup 6 := DihedralGroup.r 0

/-- Clockwise rotation `R_1` by `π/3` (`DihedralGroup.r 1`). -/
@[expose, reducible] def opR1 : DihedralGroup 6 := DihedralGroup.r 1

/-- Clockwise rotation `R_2` by `2π/3` (`DihedralGroup.r 2`). -/
@[expose, reducible] def opR2 : DihedralGroup 6 := DihedralGroup.r 2

/-- Clockwise rotation `R_3` by `π` (`DihedralGroup.r 3`). -/
@[expose, reducible] def opR3 : DihedralGroup 6 := DihedralGroup.r 3

/-- Clockwise rotation `R_4` by `4π/3` (`DihedralGroup.r 4`). -/
@[expose, reducible] def opR4 : DihedralGroup 6 := DihedralGroup.r 4

/-- Clockwise rotation `R_5` by `5π/3` (`DihedralGroup.r 5`). -/
@[expose, reducible] def opR5 : DihedralGroup 6 := DihedralGroup.r 5

/-- Reflection `r_0` across the horizontal line (angle `0`). -/
@[expose, reducible] def opr0 : DihedralGroup 6 := DihedralGroup.sr 0

/-- Reflection `r_1` across the line at angle `π/6`. -/
@[expose, reducible] def opr1 : DihedralGroup 6 := DihedralGroup.sr 1

/-- Reflection `r_2` across the line at angle `2π/6`. -/
@[expose, reducible] def opr2 : DihedralGroup 6 := DihedralGroup.sr 2

/-- Reflection `r_3` across the vertical line (angle `π/2`). -/
@[expose, reducible] def opr3 : DihedralGroup 6 := DihedralGroup.sr 3

/-- Reflection `r_4` across the line at angle `4π/6`. -/
@[expose, reducible] def opr4 : DihedralGroup 6 := DihedralGroup.sr 4

/-- Reflection `r_5` across the line at angle `5π/6`. -/
@[expose, reducible] def opr5 : DihedralGroup 6 := DihedralGroup.sr 5

/-- The set `H = {R_1, R_2, R_3, R_4, R_5, r_0, r_1, r_2, r_3, r_4, r_5}` of the eleven
non-identity hexagonal symmetry operations (Corollary 14, `main.tex` line 1012). -/
@[expose]
def nonIdOps : Set (DihedralGroup 6) :=
  {opR1, opR2, opR3, opR4, opR5, opr0, opr1, opr2, opr3, opr4, opr5}

/-- Left-to-right (diagrammatic) composition `opSeq g h = h * g` ("first apply `g`, then apply
`h`"), which matches the multiplication table in Table 1 (`main.tex` lines 224–257) and the normal
forms in Table 2 (`main.tex` lines 258–287) for clockwise `R_n` and reflection `r_n`. -/
@[expose]
def opSeq (g h : DihedralGroup 6) : DihedralGroup 6 := h * g

/-- Standard composition normal forms for all twelve elements of `DihedralGroup 6` in terms of
the generators `opR1` and `opr1`. -/
theorem op_normal_forms_std :
    opI = opr1 * opr1 ∧
    opR2 = opR1 * opR1 ∧
    opR3 = opR1 * (opR1 * opR1) ∧
    opR4 = (opR1 * opR1) * (opR1 * opR1) ∧
    opR5 = opR1 * ((opR1 * opR1) * (opR1 * opR1)) ∧
    opr0 = opr1 * (opR1 * ((opR1 * opR1) * (opR1 * opR1))) ∧
    opr2 = opr1 * opR1 ∧
    opr3 = opr1 * (opR1 * opR1) ∧
    opr4 = opr1 * (opR1 * (opR1 * opR1)) ∧
    opr5 = opr1 * ((opR1 * opR1) * (opR1 * opR1)) := by
  decide

/-- Left-to-right (Table 1 / Table 2) composition normal forms for all ten derived operations in
Table 2 (`main.tex` lines 258–287). -/
theorem table2_normal_forms_seq :
    opI = opSeq opr1 opr1 ∧
    opR2 = opSeq opR1 opR1 ∧
    opR3 = opSeq opR1 (opSeq opR1 opR1) ∧
    opR4 = opSeq (opSeq opR1 opR1) (opSeq opR1 opR1) ∧
    opR5 = opSeq opR1 (opSeq (opSeq opR1 opR1) (opSeq opR1 opR1)) ∧
    opr0 = opSeq opr1 opR1 ∧
    opr2 = opSeq opr1 (opSeq opR1 (opSeq (opSeq opR1 opR1) (opSeq opR1 opR1))) ∧
    opr3 = opSeq opr1 (opSeq (opSeq opR1 opR1) (opSeq opR1 opR1)) ∧
    opr4 = opSeq opr1 (opSeq opR1 (opSeq opR1 opR1)) ∧
    opr5 = opSeq opr1 (opSeq opR1 opR1) := by
  decide

/-- Discrepancy witness for Table 1 (`main.tex` line 232): under standard right-to-left function
composition of clockwise `R_1` and reflection `r_0`, `R_1 ∘ r_0 = r_5 ≠ r_1`, whereas the
left-to-right order `opSeq R_1 r_0 = r_0 ∘ R_1` equals `r_1`. -/
theorem table1_std_comp_discrepancy :
    opR1 * opr0 = opr5 ∧ opR1 * opr0 ≠ opr1 ∧ opSeq opR1 opr0 = opr1 := by
  decide

/-- Transformed vertical side length `l'` under `g : DihedralGroup 6`. -/
@[expose, reducible]
def sizeL (g : DihedralGroup 6) (l m n : ℕ) : ℕ :=
  match g with
  | DihedralGroup.r ⟨0, _⟩ | DihedralGroup.r ⟨3, _⟩
  | DihedralGroup.sr ⟨0, _⟩ | DihedralGroup.sr ⟨3, _⟩ => l
  | DihedralGroup.r ⟨1, _⟩ | DihedralGroup.r ⟨4, _⟩
  | DihedralGroup.sr ⟨1, _⟩ | DihedralGroup.sr ⟨4, _⟩ => n
  | DihedralGroup.r ⟨2, _⟩ | DihedralGroup.r ⟨5, _⟩
  | DihedralGroup.sr ⟨2, _⟩ | DihedralGroup.sr ⟨5, _⟩ => m

/-- Transformed side length `m'` under `g : DihedralGroup 6`. -/
@[expose, reducible]
def sizeM (g : DihedralGroup 6) (l m n : ℕ) : ℕ :=
  match g with
  | DihedralGroup.r ⟨0, _⟩ | DihedralGroup.r ⟨3, _⟩
  | DihedralGroup.sr ⟨1, _⟩ | DihedralGroup.sr ⟨4, _⟩ => m
  | DihedralGroup.r ⟨1, _⟩ | DihedralGroup.r ⟨4, _⟩
  | DihedralGroup.sr ⟨2, _⟩ | DihedralGroup.sr ⟨5, _⟩ => l
  | DihedralGroup.r ⟨2, _⟩ | DihedralGroup.r ⟨5, _⟩
  | DihedralGroup.sr ⟨0, _⟩ | DihedralGroup.sr ⟨3, _⟩ => n

/-- Transformed side length `n'` under `g : DihedralGroup 6`. -/
@[expose, reducible]
def sizeN (g : DihedralGroup 6) (l m n : ℕ) : ℕ :=
  match g with
  | DihedralGroup.r ⟨0, _⟩ | DihedralGroup.r ⟨3, _⟩
  | DihedralGroup.sr ⟨2, _⟩ | DihedralGroup.sr ⟨5, _⟩ => n
  | DihedralGroup.r ⟨1, _⟩ | DihedralGroup.r ⟨4, _⟩
  | DihedralGroup.sr ⟨0, _⟩ | DihedralGroup.sr ⟨3, _⟩ => m
  | DihedralGroup.r ⟨2, _⟩ | DihedralGroup.r ⟨5, _⟩
  | DihedralGroup.sr ⟨1, _⟩ | DihedralGroup.sr ⟨4, _⟩ => l

private theorem sizeL_pos (g : DihedralGroup 6) {l m n : ℕ}
    (hl : 1 ≤ l) (hm : 1 ≤ m) (hn : 1 ≤ n) : 1 ≤ sizeL g l m n := by
  rcases g with ⟨k, hk⟩ | ⟨k, hk⟩ <;>
    (interval_cases k <;> simp [sizeL, hl, hm, hn])

private theorem sizeM_pos (g : DihedralGroup 6) {l m n : ℕ}
    (hl : 1 ≤ l) (hm : 1 ≤ m) (hn : 1 ≤ n) : 1 ≤ sizeM g l m n := by
  rcases g with ⟨k, hk⟩ | ⟨k, hk⟩ <;>
    (interval_cases k <;> simp [sizeM, hl, hm, hn])

private theorem sizeN_pos (g : DihedralGroup 6) {l m n : ℕ}
    (hl : 1 ≤ l) (hm : 1 ≤ m) (hn : 1 ≤ n) : 1 ≤ sizeN g l m n := by
  rcases g with ⟨k, hk⟩ | ⟨k, hk⟩ <;>
    (interval_cases k <;> simp [sizeN, hl, hm, hn])

/-- Pullback of a cell in the transformed grid `sizeOf g (l, m, n)` back to `HexCell l m n`,
realizing `g⁻¹` on hexagonal lattice coordinates. -/
@[expose]
def pullbackCell (g : DihedralGroup 6) {l m n : ℕ}
    (c : HexCell (sizeL g l m n) (sizeM g l m n) (sizeN g l m n)) :
    HexCell l m n :=
  match g, c with
  | DihedralGroup.r ⟨0, _⟩, c => c
  | DihedralGroup.r ⟨1, _⟩, c =>
    { i := m + n - 2 - c.j
      j := l + n - 2 - c.k
      k := l + m - 2 - c.i
      hi := by have := c.hj; simp only [sizeL, sizeM, sizeN] at this; omega
      hj := by have := c.hk; simp only [sizeL, sizeM, sizeN] at this; omega
      hk := by have := c.hi; simp only [sizeL, sizeM, sizeN] at this; omega
      hsum := by
        have := c.hi; have := c.hj; have := c.hk; have := c.hsum
        simp only [sizeL, sizeM, sizeN] at *; omega }
  | DihedralGroup.r ⟨2, _⟩, c =>
    { i := c.k
      j := c.i
      k := c.j
      hi := by have := c.hk; simp only [sizeL, sizeM, sizeN] at this; omega
      hj := by have := c.hi; simp only [sizeL, sizeM, sizeN] at this; omega
      hk := by have := c.hj; simp only [sizeL, sizeM, sizeN] at this; omega
      hsum := by have := c.hsum; simp only [sizeL, sizeM, sizeN] at this; omega }
  | DihedralGroup.r ⟨3, _⟩, c =>
    { i := m + n - 2 - c.i
      j := l + n - 2 - c.j
      k := l + m - 2 - c.k
      hi := by have := c.hi; simp only [sizeL, sizeM, sizeN] at this; omega
      hj := by have := c.hj; simp only [sizeL, sizeM, sizeN] at this; omega
      hk := by have := c.hk; simp only [sizeL, sizeM, sizeN] at this; omega
      hsum := by
        have := c.hi; have := c.hj; have := c.hk; have := c.hsum
        simp only [sizeL, sizeM, sizeN] at *; omega }
  | DihedralGroup.r ⟨4, _⟩, c =>
    { i := c.j
      j := c.k
      k := c.i
      hi := by have := c.hj; simp only [sizeL, sizeM, sizeN] at this; omega
      hj := by have := c.hk; simp only [sizeL, sizeM, sizeN] at this; omega
      hk := by have := c.hi; simp only [sizeL, sizeM, sizeN] at this; omega
      hsum := by have := c.hsum; simp only [sizeL, sizeM, sizeN] at this; omega }
  | DihedralGroup.r ⟨5, _⟩, c =>
    { i := m + n - 2 - c.k
      j := l + n - 2 - c.i
      k := l + m - 2 - c.j
      hi := by have := c.hk; simp only [sizeL, sizeM, sizeN] at this; omega
      hj := by have := c.hi; simp only [sizeL, sizeM, sizeN] at this; omega
      hk := by have := c.hj; simp only [sizeL, sizeM, sizeN] at this; omega
      hsum := by
        have := c.hi; have := c.hj; have := c.hk; have := c.hsum
        simp only [sizeL, sizeM, sizeN] at *; omega }
  | DihedralGroup.sr ⟨0, _⟩, c =>
    { i := c.i
      j := c.k
      k := c.j
      hi := by have := c.hi; simp only [sizeL, sizeM, sizeN] at this; omega
      hj := by have := c.hk; simp only [sizeL, sizeM, sizeN] at this; omega
      hk := by have := c.hj; simp only [sizeL, sizeM, sizeN] at this; omega
      hsum := by have := c.hsum; simp only [sizeL, sizeM, sizeN] at this; omega }
  | DihedralGroup.sr ⟨1, _⟩, c =>
    { i := m + n - 2 - c.k
      j := l + n - 2 - c.j
      k := l + m - 2 - c.i
      hi := by have := c.hk; simp only [sizeL, sizeM, sizeN] at this; omega
      hj := by have := c.hj; simp only [sizeL, sizeM, sizeN] at this; omega
      hk := by have := c.hi; simp only [sizeL, sizeM, sizeN] at this; omega
      hsum := by
        have := c.hi; have := c.hj; have := c.hk; have := c.hsum
        simp only [sizeL, sizeM, sizeN] at *; omega }
  | DihedralGroup.sr ⟨2, _⟩, c =>
    { i := c.j
      j := c.i
      k := c.k
      hi := by have := c.hj; simp only [sizeL, sizeM, sizeN] at this; omega
      hj := by have := c.hi; simp only [sizeL, sizeM, sizeN] at this; omega
      hk := by have := c.hk; simp only [sizeL, sizeM, sizeN] at this; omega
      hsum := by have := c.hsum; simp only [sizeL, sizeM, sizeN] at this; omega }
  | DihedralGroup.sr ⟨3, _⟩, c =>
    { i := m + n - 2 - c.i
      j := l + n - 2 - c.k
      k := l + m - 2 - c.j
      hi := by have := c.hi; simp only [sizeL, sizeM, sizeN] at this; omega
      hj := by have := c.hk; simp only [sizeL, sizeM, sizeN] at this; omega
      hk := by have := c.hj; simp only [sizeL, sizeM, sizeN] at this; omega
      hsum := by
        have := c.hi; have := c.hj; have := c.hk; have := c.hsum
        simp only [sizeL, sizeM, sizeN] at *; omega }
  | DihedralGroup.sr ⟨4, _⟩, c =>
    { i := c.k
      j := c.j
      k := c.i
      hi := by have := c.hk; simp only [sizeL, sizeM, sizeN] at this; omega
      hj := by have := c.hj; simp only [sizeL, sizeM, sizeN] at this; omega
      hk := by have := c.hi; simp only [sizeL, sizeM, sizeN] at this; omega
      hsum := by have := c.hsum; simp only [sizeL, sizeM, sizeN] at this; omega }
  | DihedralGroup.sr ⟨5, _⟩, c =>
    { i := m + n - 2 - c.j
      j := l + n - 2 - c.i
      k := l + m - 2 - c.k
      hi := by have := c.hj; simp only [sizeL, sizeM, sizeN] at this; omega
      hj := by have := c.hi; simp only [sizeL, sizeM, sizeN] at this; omega
      hk := by have := c.hk; simp only [sizeL, sizeM, sizeN] at this; omega
      hsum := by
        have := c.hi; have := c.hj; have := c.hk; have := c.hsum
        simp only [sizeL, sizeM, sizeN] at *; omega }

/-- Vertical side length after applying `R_4`. -/
@[simp] theorem sizeL_opR4 (l m n : ℕ) : sizeL opR4 l m n = n := rfl

/-- Vertical side length after applying `R_5`. -/
@[simp] theorem sizeL_opR5 (l m n : ℕ) : sizeL opR5 l m n = m := rfl

/-- Coordinate projections of `pullbackCell opR1`. -/
theorem pullbackCell_opR1_coords {l m n : ℕ} (c : HexCell n l m) :
    (pullbackCell opR1 c).i = m + n - 2 - c.j ∧
    (pullbackCell opR1 c).j = l + n - 2 - c.k ∧
    (pullbackCell opR1 c).k = l + m - 2 - c.i := ⟨rfl, rfl, rfl⟩

/-- Coordinate projections of `pullbackCell opR2`. -/
theorem pullbackCell_opR2_coords {l m n : ℕ} (c : HexCell m n l) :
    (pullbackCell opR2 c).i = c.k ∧
    (pullbackCell opR2 c).j = c.i ∧
    (pullbackCell opR2 c).k = c.j := ⟨rfl, rfl, rfl⟩

/-- Coordinate projections of `pullbackCell opR3`. -/
theorem pullbackCell_opR3_coords {l m n : ℕ} (c : HexCell l m n) :
    (pullbackCell opR3 c).i = m + n - 2 - c.i ∧
    (pullbackCell opR3 c).j = l + n - 2 - c.j ∧
    (pullbackCell opR3 c).k = l + m - 2 - c.k := ⟨rfl, rfl, rfl⟩

/-- Coordinate projections of `pullbackCell opR4`. -/
theorem pullbackCell_opR4_coords {l m n : ℕ} (c : HexCell n l m) :
    (pullbackCell opR4 c).i = c.j ∧
    (pullbackCell opR4 c).j = c.k ∧
    (pullbackCell opR4 c).k = c.i := ⟨rfl, rfl, rfl⟩

/-- Coordinate projections of `pullbackCell opR5`. -/
theorem pullbackCell_opR5_coords {l m n : ℕ} (c : HexCell m n l) :
    (pullbackCell opR5 c).i = m + n - 2 - c.k ∧
    (pullbackCell opR5 c).j = l + n - 2 - c.i ∧
    (pullbackCell opR5 c).k = l + m - 2 - c.j := ⟨rfl, rfl, rfl⟩

/-- Coordinate projections of `pullbackCell opr0`. -/
theorem pullbackCell_opr0_coords {l m n : ℕ} (c : HexCell l n m) :
    (pullbackCell opr0 c).i = c.i ∧
    (pullbackCell opr0 c).j = c.k ∧
    (pullbackCell opr0 c).k = c.j := ⟨rfl, rfl, rfl⟩

/-- Coordinate projections of `pullbackCell opr1`. -/
theorem pullbackCell_opr1_coords {l m n : ℕ} (c : HexCell n m l) :
    (pullbackCell opr1 c).i = m + n - 2 - c.k ∧
    (pullbackCell opr1 c).j = l + n - 2 - c.j ∧
    (pullbackCell opr1 c).k = l + m - 2 - c.i := ⟨rfl, rfl, rfl⟩

/-- Coordinate projections of `pullbackCell opr2`. -/
theorem pullbackCell_opr2_coords {l m n : ℕ} (c : HexCell m l n) :
    (pullbackCell opr2 c).i = c.j ∧
    (pullbackCell opr2 c).j = c.i ∧
    (pullbackCell opr2 c).k = c.k := ⟨rfl, rfl, rfl⟩

/-- Coordinate projections of `pullbackCell opr3`. -/
theorem pullbackCell_opr3_coords {l m n : ℕ} (c : HexCell l n m) :
    (pullbackCell opr3 c).i = m + n - 2 - c.i ∧
    (pullbackCell opr3 c).j = l + n - 2 - c.k ∧
    (pullbackCell opr3 c).k = l + m - 2 - c.j := ⟨rfl, rfl, rfl⟩

/-- Coordinate projections of `pullbackCell opr4`. -/
theorem pullbackCell_opr4_coords {l m n : ℕ} (c : HexCell n m l) :
    (pullbackCell opr4 c).i = c.k ∧
    (pullbackCell opr4 c).j = c.j ∧
    (pullbackCell opr4 c).k = c.i := ⟨rfl, rfl, rfl⟩

/-- Coordinate projections of `pullbackCell opr5`. -/
theorem pullbackCell_opr5_coords {l m n : ℕ} (c : HexCell m l n) :
    (pullbackCell opr5 c).i = m + n - 2 - c.j ∧
    (pullbackCell opr5 c).j = l + n - 2 - c.i ∧
    (pullbackCell opr5 c).k = l + m - 2 - c.k := ⟨rfl, rfl, rfl⟩

/-- Every hexagonal symmetry pullback `pullbackCell g` is injective on grid cells. -/
theorem pullbackCell_injective (g : DihedralGroup 6) {l m n : ℕ} :
    Function.Injective (pullbackCell g (l := l) (m := m) (n := n)) := by
  rcases g with ⟨k, hk⟩ | ⟨k, hk⟩
  · interval_cases k
    all_goals
      intro c₁ c₂ heq
      have h1 := congrArg HexCell.i heq
      have h2 := congrArg HexCell.j heq
      have h3 := congrArg HexCell.k heq
      have hi1 := c₁.hi; have hj1 := c₁.hj; have hk1 := c₁.hk
      have hi2 := c₂.hi; have hj2 := c₂.hj; have hk2 := c₂.hk
      dsimp only [pullbackCell, sizeL, sizeM, sizeN] at h1 h2 h3 hi1 hj1 hk1 hi2 hj2 hk2
      exact HexCell.ext (by omega) (by omega) (by omega)
  · interval_cases k
    all_goals
      intro c₁ c₂ heq
      have h1 := congrArg HexCell.i heq
      have h2 := congrArg HexCell.j heq
      have h3 := congrArg HexCell.k heq
      have hi1 := c₁.hi; have hj1 := c₁.hj; have hk1 := c₁.hk
      have hi2 := c₂.hi; have hj2 := c₂.hj; have hk2 := c₂.hk
      dsimp only [pullbackCell, sizeL, sizeM, sizeN] at h1 h2 h3 hi1 hj1 hk1 hi2 hj2 hk2
      exact HexCell.ext (by omega) (by omega) (by omega)

/-- Every hexagonal symmetry pullback `pullbackCell g` is surjective on grid cells. -/
theorem pullbackCell_surjective (g : DihedralGroup 6) {l m n : ℕ} :
    Function.Surjective (pullbackCell g (l := l) (m := m) (n := n)) := by
  intro c
  have h1 := c.hi; have h2 := c.hj; have h3 := c.hk; have h4 := c.hsum
  rcases g with ⟨k, hk⟩ | ⟨k, hk⟩
  · interval_cases k
    · exact ⟨c, rfl⟩
    · refine ⟨⟨l + m - 2 - c.k, m + n - 2 - c.i, l + n - 2 - c.j,
        by dsimp only [sizeM, sizeN]; omega,
        by dsimp only [sizeL, sizeN]; omega,
        by dsimp only [sizeL, sizeM]; omega,
        by dsimp only [sizeL, sizeM, sizeN]; omega⟩,
        HexCell.ext (by dsimp only [pullbackCell]; omega) (by dsimp only [pullbackCell]; omega)
          (by dsimp only [pullbackCell]; omega)⟩
    · refine ⟨⟨c.j, c.k, c.i,
        by dsimp only [sizeM, sizeN]; omega,
        by dsimp only [sizeL, sizeN]; omega,
        by dsimp only [sizeL, sizeM]; omega,
        by dsimp only [sizeL, sizeM, sizeN]; omega⟩, rfl⟩
    · refine ⟨⟨m + n - 2 - c.i, l + n - 2 - c.j, l + m - 2 - c.k,
        by dsimp only [sizeM, sizeN]; omega,
        by dsimp only [sizeL, sizeN]; omega,
        by dsimp only [sizeL, sizeM]; omega,
        by dsimp only [sizeL, sizeM, sizeN]; omega⟩,
        HexCell.ext (by dsimp only [pullbackCell]; omega) (by dsimp only [pullbackCell]; omega)
          (by dsimp only [pullbackCell]; omega)⟩
    · refine ⟨⟨c.k, c.i, c.j,
        by dsimp only [sizeM, sizeN]; omega,
        by dsimp only [sizeL, sizeN]; omega,
        by dsimp only [sizeL, sizeM]; omega,
        by dsimp only [sizeL, sizeM, sizeN]; omega⟩, rfl⟩
    · refine ⟨⟨l + n - 2 - c.j, l + m - 2 - c.k, m + n - 2 - c.i,
        by dsimp only [sizeM, sizeN]; omega,
        by dsimp only [sizeL, sizeN]; omega,
        by dsimp only [sizeL, sizeM]; omega,
        by dsimp only [sizeL, sizeM, sizeN]; omega⟩,
        HexCell.ext (by dsimp only [pullbackCell]; omega) (by dsimp only [pullbackCell]; omega)
          (by dsimp only [pullbackCell]; omega)⟩
  · interval_cases k
    · refine ⟨⟨c.i, c.k, c.j,
        by dsimp only [sizeM, sizeN]; omega,
        by dsimp only [sizeL, sizeN]; omega,
        by dsimp only [sizeL, sizeM]; omega,
        by dsimp only [sizeL, sizeM, sizeN]; omega⟩, rfl⟩
    · refine ⟨⟨l + m - 2 - c.k, l + n - 2 - c.j, m + n - 2 - c.i,
        by dsimp only [sizeM, sizeN]; omega,
        by dsimp only [sizeL, sizeN]; omega,
        by dsimp only [sizeL, sizeM]; omega,
        by dsimp only [sizeL, sizeM, sizeN]; omega⟩,
        HexCell.ext (by dsimp only [pullbackCell]; omega) (by dsimp only [pullbackCell]; omega)
          (by dsimp only [pullbackCell]; omega)⟩
    · refine ⟨⟨c.j, c.i, c.k,
        by dsimp only [sizeM, sizeN]; omega,
        by dsimp only [sizeL, sizeN]; omega,
        by dsimp only [sizeL, sizeM]; omega,
        by dsimp only [sizeL, sizeM, sizeN]; omega⟩, rfl⟩
    · refine ⟨⟨m + n - 2 - c.i, l + m - 2 - c.k, l + n - 2 - c.j,
        by dsimp only [sizeM, sizeN]; omega,
        by dsimp only [sizeL, sizeN]; omega,
        by dsimp only [sizeL, sizeM]; omega,
        by dsimp only [sizeL, sizeM, sizeN]; omega⟩,
        HexCell.ext (by dsimp only [pullbackCell]; omega) (by dsimp only [pullbackCell]; omega)
          (by dsimp only [pullbackCell]; omega)⟩
    · refine ⟨⟨c.k, c.j, c.i,
        by dsimp only [sizeM, sizeN]; omega,
        by dsimp only [sizeL, sizeN]; omega,
        by dsimp only [sizeL, sizeM]; omega,
        by dsimp only [sizeL, sizeM, sizeN]; omega⟩, rfl⟩
    · refine ⟨⟨l + n - 2 - c.j, m + n - 2 - c.i, l + m - 2 - c.k,
        by dsimp only [sizeM, sizeN]; omega,
        by dsimp only [sizeL, sizeN]; omega,
        by dsimp only [sizeL, sizeM]; omega,
        by dsimp only [sizeL, sizeM, sizeN]; omega⟩,
        HexCell.ext (by dsimp only [pullbackCell]; omega) (by dsimp only [pullbackCell]; omega)
          (by dsimp only [pullbackCell]; omega)⟩

/-- Action of a symmetry `g : DihedralGroup 6` on a hexagonal picture `P`. -/
@[expose]
def smulHexPicture {α : Type*} (g : DihedralGroup 6) (P : HexPicture α) : HexPicture α where
  l := sizeL g P.l P.m P.n
  m := sizeM g P.l P.m P.n
  n := sizeN g P.l P.m P.n
  hl := by exact sizeL_pos g P.hl P.hm P.hn
  hm := by exact sizeM_pos g P.hl P.hm P.hn
  hn := by exact sizeN_pos g P.hl P.hm P.hn
  val c := P.val (pullbackCell g c)

private theorem smulHexPicture_one {α : Type*} (P : HexPicture α) :
    smulHexPicture (1 : DihedralGroup 6) P = P := by
  exact HexPicture.ext rfl rfl rfl (fun _ ↦ rfl)

private theorem smulHexPicture_opR1_mul {α : Type*} (h : DihedralGroup 6) (P : HexPicture α) :
    smulHexPicture (opR1 * h) P = smulHexPicture opR1 (smulHexPicture h P) := by
  have close : ∀ (g₁ g₂ : DihedralGroup 6), opR1 * g₁ = g₂ →
      smulHexPicture g₂ P = smulHexPicture opR1 (smulHexPicture g₁ P) →
      smulHexPicture (opR1 * g₁) P = smulHexPicture opR1 (smulHexPicture g₁ P) := by
    intro g₁ g₂ hm heq; rwa [hm]
  rcases h with ⟨k, hk⟩ | ⟨k, hk⟩ <;> interval_cases k
  · refine close opI opR1 (by decide) (HexPicture.ext rfl rfl rfl fun _ ↦ rfl)
  · refine close opR1 opR2 (by decide) (HexPicture.ext rfl rfl rfl fun c ↦ ?_)
    have h1 := c.hi; have h2 := c.hj; have h3 := c.hk
    simp only [smulHexPicture, opR1, opR2, sizeL, sizeM, sizeN, pullbackCell, HexCell.cast]
      at h1 h2 h3 ⊢
    exact congrArg P.val (HexCell.ext (by dsimp only; omega) (by dsimp only; omega)
      (by dsimp only; omega))
  · refine close opR2 opR3 (by decide) (HexPicture.ext rfl rfl rfl fun c ↦ ?_)
    have h1 := c.hi; have h2 := c.hj; have h3 := c.hk
    simp only [smulHexPicture, opR1, opR2, opR3, sizeL, sizeM, sizeN, pullbackCell, HexCell.cast]
      at h1 h2 h3 ⊢
    exact congrArg P.val (HexCell.ext rfl (by dsimp only; omega) (by dsimp only; omega))
  · refine close opR3 opR4 (by decide) (HexPicture.ext rfl rfl rfl fun c ↦ ?_)
    have h1 := c.hi; have h2 := c.hj; have h3 := c.hk
    simp only [smulHexPicture, opR1, opR3, opR4, sizeL, sizeM, sizeN, pullbackCell, HexCell.cast]
      at h1 h2 h3 ⊢
    exact congrArg P.val (HexCell.ext (by dsimp only; omega) (by dsimp only; omega)
      (by dsimp only; omega))
  · refine close opR4 opR5 (by decide) (HexPicture.ext rfl rfl rfl fun c ↦ ?_)
    have h1 := c.hi; have h2 := c.hj; have h3 := c.hk
    simp only [smulHexPicture, opR1, opR4, opR5, sizeL, sizeM, sizeN, pullbackCell, HexCell.cast]
      at h1 h2 h3 ⊢
    exact congrArg P.val (HexCell.ext (by dsimp only; omega) (by dsimp only; omega) rfl)
  · refine close opR5 opI (by decide) (HexPicture.ext rfl rfl rfl fun c ↦ ?_)
    have h1 := c.hi; have h2 := c.hj; have h3 := c.hk
    simp only [smulHexPicture, opI, opR1, opR5, sizeL, sizeM, sizeN, pullbackCell, HexCell.cast]
      at h1 h2 h3 ⊢
    exact congrArg P.val (HexCell.ext (by dsimp only; omega) (by dsimp only; omega)
      (by dsimp only; omega))
  · refine close opr0 opr5 (by decide) (HexPicture.ext rfl rfl rfl fun c ↦ ?_)
    have h1 := c.hi; have h2 := c.hj; have h3 := c.hk
    simp only [smulHexPicture, opR1, opr0, opr5, sizeL, sizeM, sizeN, pullbackCell, HexCell.cast]
      at h1 h2 h3 ⊢
    exact congrArg P.val (HexCell.ext (by dsimp only; omega) rfl rfl)
  · refine close opr1 opr0 (by decide) (HexPicture.ext rfl rfl rfl fun c ↦ ?_)
    have h1 := c.hi; have h2 := c.hj; have h3 := c.hk
    simp only [smulHexPicture, opR1, opr0, opr1, sizeL, sizeM, sizeN, pullbackCell, HexCell.cast]
      at h1 h2 h3 ⊢
    exact congrArg P.val (HexCell.ext (by dsimp only; omega) (by dsimp only; omega)
      (by dsimp only; omega))
  · refine close opr2 opr1 (by decide) (HexPicture.ext rfl rfl rfl fun c ↦ ?_)
    have h1 := c.hi; have h2 := c.hj; have h3 := c.hk
    simp only [smulHexPicture, opR1, opr1, opr2, sizeL, sizeM, sizeN, pullbackCell, HexCell.cast]
      at h1 h2 h3 ⊢
    exact congrArg P.val (HexCell.ext rfl rfl (by dsimp only; omega))
  · refine close opr3 opr2 (by decide) (HexPicture.ext rfl rfl rfl fun c ↦ ?_)
    have h1 := c.hi; have h2 := c.hj; have h3 := c.hk
    simp only [smulHexPicture, opR1, opr2, opr3, sizeL, sizeM, sizeN, pullbackCell, HexCell.cast]
      at h1 h2 h3 ⊢
    exact congrArg P.val (HexCell.ext (by dsimp only; omega) (by dsimp only; omega)
      (by dsimp only; omega))
  · refine close opr4 opr3 (by decide) (HexPicture.ext rfl rfl rfl fun c ↦ ?_)
    have h1 := c.hi; have h2 := c.hj; have h3 := c.hk
    simp only [smulHexPicture, opR1, opr3, opr4, sizeL, sizeM, sizeN, pullbackCell, HexCell.cast]
      at h1 h2 h3 ⊢
    exact congrArg P.val (HexCell.ext (by dsimp only; omega) (by dsimp only; omega)
      (by dsimp only; omega))
  · refine close opr5 opr4 (by decide) (HexPicture.ext rfl rfl rfl fun c ↦ ?_)
    have h1 := c.hi; have h2 := c.hj; have h3 := c.hk
    simp only [smulHexPicture, opR1, opr4, opr5, sizeL, sizeM, sizeN, pullbackCell, HexCell.cast]
      at h1 h2 h3 ⊢
    exact congrArg P.val (HexCell.ext (by dsimp only; omega) (by dsimp only; omega)
      (by dsimp only; omega))

private theorem smulHexPicture_opr0_mul {α : Type*} (h : DihedralGroup 6) (P : HexPicture α) :
    smulHexPicture (opr0 * h) P = smulHexPicture opr0 (smulHexPicture h P) := by
  have close : ∀ (g₁ g₂ : DihedralGroup 6), opr0 * g₁ = g₂ →
      smulHexPicture g₂ P = smulHexPicture opr0 (smulHexPicture g₁ P) →
      smulHexPicture (opr0 * g₁) P = smulHexPicture opr0 (smulHexPicture g₁ P) := by
    intro g₁ g₂ hm heq; rwa [hm]
  rcases h with ⟨k, hk⟩ | ⟨k, hk⟩ <;> interval_cases k
  · refine close opI opr0 (by decide) (HexPicture.ext rfl rfl rfl fun _ ↦ rfl)
  · refine close opR1 opr1 (by decide) (HexPicture.ext rfl rfl rfl fun _ ↦ rfl)
  · refine close opR2 opr2 (by decide) (HexPicture.ext rfl rfl rfl fun _ ↦ rfl)
  · refine close opR3 opr3 (by decide) (HexPicture.ext rfl rfl rfl fun _ ↦ rfl)
  · refine close opR4 opr4 (by decide) (HexPicture.ext rfl rfl rfl fun _ ↦ rfl)
  · refine close opR5 opr5 (by decide) (HexPicture.ext rfl rfl rfl fun _ ↦ rfl)
  · refine close opr0 opI (by decide) (HexPicture.ext rfl rfl rfl fun _ ↦ rfl)
  · refine close opr1 opR1 (by decide) (HexPicture.ext rfl rfl rfl fun _ ↦ rfl)
  · refine close opr2 opR2 (by decide) (HexPicture.ext rfl rfl rfl fun _ ↦ rfl)
  · refine close opr3 opR3 (by decide) (HexPicture.ext rfl rfl rfl fun _ ↦ rfl)
  · refine close opr4 opR4 (by decide) (HexPicture.ext rfl rfl rfl fun _ ↦ rfl)
  · refine close opr5 opR5 (by decide) (HexPicture.ext rfl rfl rfl fun _ ↦ rfl)

private theorem smulHexPicture_opR1_pow_mul {α : Type*} (k : ℕ) (h : DihedralGroup 6)
    (P : HexPicture α) :
    smulHexPicture (opR1 ^ k * h) P =
      smulHexPicture (opR1 ^ k) (smulHexPicture h P) := by
  induction k with
  | zero => simp [smulHexPicture_one]
  | succ k ih =>
    have hpow : opR1 ^ (k + 1) = opR1 * opR1 ^ k := pow_succ' opR1 k
    rw [hpow, mul_assoc, smulHexPicture_opR1_mul, ih, ← smulHexPicture_opR1_mul]

private theorem smulHexPicture_mul {α : Type*} (g h : DihedralGroup 6) (P : HexPicture α) :
    smulHexPicture (g * h) P = smulHexPicture g (smulHexPicture h P) := by
  rcases g with k | k
  · have hg : DihedralGroup.r k = opR1 ^ k.val := by
      simp only [opR1, DihedralGroup.r_one_pow, ZMod.natCast_zmod_val]
    rw [hg, smulHexPicture_opR1_pow_mul]
  · have hg : DihedralGroup.sr k = opr0 * opR1 ^ k.val := by
      simp only [opr0, opR1, DihedralGroup.r_one_pow, DihedralGroup.sr_mul_r, zero_add,
        ZMod.natCast_zmod_val]
    rw [hg, mul_assoc, smulHexPicture_opr0_mul, smulHexPicture_opR1_pow_mul,
      ← smulHexPicture_opr0_mul]

/-- Left `MulAction` of `DihedralGroup 6` on non-empty hexagonal pictures `HexPicture Σ`. -/
instance instMulActionDihedralGroupHexPicture {α : Type*} :
    MulAction (DihedralGroup 6) (HexPicture α) where
  smul := smulHexPicture
  one_smul P := by exact smulHexPicture_one P
  mul_smul g h P := by exact smulHexPicture_mul g h P

@[simp]
theorem smul_l {α : Type*} (g : DihedralGroup 6) (P : HexPicture α) :
    (g • P).l = sizeL g P.l P.m P.n := rfl

@[simp]
theorem smul_m {α : Type*} (g : DihedralGroup 6) (P : HexPicture α) :
    (g • P).m = sizeM g P.l P.m P.n := rfl

@[simp]
theorem smul_n {α : Type*} (g : DihedralGroup 6) (P : HexPicture α) :
    (g • P).n = sizeN g P.l P.m P.n := rfl

/-- Picture-wise application of `g : DihedralGroup 6` to a hexagonal picture language `L`. -/
@[expose]
def applyLang {α : Type*} (g : DihedralGroup 6) (L : HexPictureLanguage α) :
    HexPictureLanguage α :=
  (fun P ↦ g • P) '' L

/-- Language-wise application of `g : DihedralGroup 6` to a family of hexagonal picture
languages `ℱ`. -/
@[expose]
def applyFamily {α : Type*} (g : DihedralGroup 6) (ℱ : HexPictureLanguageFamily α) :
    HexPictureLanguageFamily α :=
  applyLang g '' ℱ

@[simp]
theorem applyLang_one {α : Type*} (L : HexPictureLanguage α) :
    applyLang (1 : DihedralGroup 6) L = L := by
  ext P
  simp [applyLang]

@[simp]
theorem applyLang_mul {α : Type*} (g h : DihedralGroup 6) (L : HexPictureLanguage α) :
    applyLang (g * h) L = applyLang g (applyLang h L) := by
  ext P
  simp [applyLang, mul_smul]

theorem mem_applyLang_iff {α : Type*} {g : DihedralGroup 6} {L : HexPictureLanguage α}
    {P : HexPicture α} : P ∈ applyLang g L ↔ g⁻¹ • P ∈ L := by
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    simpa [inv_smul_smul] using hQ
  · intro h
    exact ⟨g⁻¹ • P, h, smul_inv_smul g P⟩

theorem applyLang_inv_applyLang {α : Type*} (g : DihedralGroup 6) (L : HexPictureLanguage α) :
    applyLang g⁻¹ (applyLang g L) = L := by
  rw [← applyLang_mul, inv_mul_cancel, applyLang_one]

theorem applyLang_applyLang_inv {α : Type*} (g : DihedralGroup 6) (L : HexPictureLanguage α) :
    applyLang g (applyLang g⁻¹ L) = L := by
  rw [← applyLang_mul, mul_inv_cancel, applyLang_one]

@[simp]
theorem applyFamily_one {α : Type*} (ℱ : HexPictureLanguageFamily α) :
    applyFamily (1 : DihedralGroup 6) ℱ = ℱ := by
  ext L
  simp [applyFamily]

@[simp]
theorem applyFamily_mul {α : Type*} (g h : DihedralGroup 6) (ℱ : HexPictureLanguageFamily α) :
    applyFamily (g * h) ℱ = applyFamily g (applyFamily h ℱ) := by
  ext L
  simp [applyFamily, applyLang_mul]

theorem mem_applyFamily_iff {α : Type*} {g : DihedralGroup 6} {ℱ : HexPictureLanguageFamily α}
    {L : HexPictureLanguage α} : L ∈ applyFamily g ℱ ↔ applyLang g⁻¹ L ∈ ℱ := by
  constructor
  · rintro ⟨K, hK, rfl⟩
    simpa [applyLang_inv_applyLang] using hK
  · intro h
    exact ⟨applyLang g⁻¹ L, h, applyLang_applyLang_inv g L⟩

theorem applyFamily_inv_applyFamily {α : Type*} (g : DihedralGroup 6)
    (ℱ : HexPictureLanguageFamily α) :
    applyFamily g⁻¹ (applyFamily g ℱ) = ℱ := by
  rw [← applyFamily_mul, inv_mul_cancel, applyFamily_one]

theorem applyFamily_applyFamily_inv {α : Type*} (g : DihedralGroup 6)
    (ℱ : HexPictureLanguageFamily α) :
    applyFamily g (applyFamily g⁻¹ ℱ) = ℱ := by
  rw [← applyFamily_mul, mul_inv_cancel, applyFamily_one]

theorem applyFamily_eq_iff {α : Type*} {g : DihedralGroup 6}
    {ℱ₁ ℱ₂ : HexPictureLanguageFamily α} :
    applyFamily g ℱ₁ = ℱ₂ ↔ ℱ₁ = applyFamily g⁻¹ ℱ₂ := by
  constructor
  · rintro rfl
    rw [applyFamily_inv_applyFamily]
  · rintro rfl
    rw [applyFamily_applyFamily_inv]

theorem applyFamily_union {α : Type*} (g : DihedralGroup 6)
    (ℱ₁ ℱ₂ : HexPictureLanguageFamily α) :
    applyFamily g (ℱ₁ ∪ ℱ₂) = applyFamily g ℱ₁ ∪ applyFamily g ℱ₂ :=
  Set.image_union _ _ _

theorem applyFamily_iUnion {α : Type*} {ι : Sort*} (g : DihedralGroup 6)
    (ℱ : ι → HexPictureLanguageFamily α) :
    applyFamily g (⋃ i, ℱ i) = ⋃ i, applyFamily g (ℱ i) :=
  Set.image_iUnion

/-- Concrete geometric witness for Table 1's composition order: on a non-square `(1, 1, 2)`
picture over any nonempty alphabet, `(opR1 • opr0 • P)` has size `(1, 2, 1)` whereas
`(opr1 • P)` has size `(2, 1, 1)`. -/
theorem table1_action_discrepancy {α : Type*} (a : α) :
    let P := HexPicture.const 1 1 2 le_rfl le_rfl (by omega) a
    opR1 • (opr0 • P) = opr5 • P ∧ opR1 • (opr0 • P) ≠ opr1 • P := by
  intro P
  refine ⟨by rw [← mul_smul]; rfl, ?_⟩
  intro h
  have hl := congrArg HexPicture.l h
  rw [← mul_smul] at hl
  have h1 : (opR1 * opr0) = opr5 := by decide
  rw [h1] at hl
  simp [P, HexPicture.const, opr5, opr1, sizeL] at hl

end

end Papers.arxiv_2508_07779
