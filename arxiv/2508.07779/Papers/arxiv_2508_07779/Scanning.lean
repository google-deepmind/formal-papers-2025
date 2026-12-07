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

public import Papers.arxiv_2508_07779.HexPicture
import Mathlib.Data.List.Basic

/-!
# Twelve-Direction Geometric Scanning of Hexagonal Pictures

This module formalizes the twelve scanning direction modes `D` (GHBFA, Section 3 of `main.tex`)
and `D'` (GHRFA, Section 4 of `main.tex`), their partition into `D_1`, `D_2`, `D_3`, the
direction-to-symmetry correspondence `f_d` (`main.tex` lines 455–501), and direct geometric
boustrophedon and returning line scans on `HexPicture`.

## Main definitions

* `ScanDir`: the twelve geometric scanning directions `(initial arrow, first turn sense)` in
  1-to-1 correspondence with both `D` and `D'`.
* `dHBFA` / `dHRFA`: the standard vertical scanning mode `(s↓, CCW)` (`downCCW`).
* `dirSetD1`, `dirSetD2`, `dirSetD3`: the partition of all twelve directions into the three axis
  classes `D_1`, `D_2`, `D_3` (`main.tex` lines 643–669).
* `dirOp` (`f_d`): the bijection `ScanDir → DihedralGroup 6` from `main.tex` lines 455–501.
* `scanCellLines`, `HexPicture.lines`, `scanBoustrophedon`, `scanReturning`: genuine geometric
  line-by-line scans along all twelve directions, together with cell-level scan traces
  `scanBoustrophedonCells` and `scanReturningCells`.

## Main results

* `scanCellLines_dHBFA_pullback` & `lines_dHBFA_smul_dirOp`: geometric equivariance proving
  directly from coordinates that scanning `P` in direction `d` reads the exact same lines as
  scanning `dirOp d • P` in standard direction `dHBFA`.
* `scanBoustrophedon_eq_dHBFA_smul` & `scanReturning_eq_dHRFA_smul`: equivariance of
  boustrophedon and returning scan words under `dirOp d`.
* `lines_dHBFA_smul_opr0` & `scanReturning_dHRFA_smul_opR3`: exact behavior of vertical scans
  under horizontal reflection `r_0` (reversing each line) and `180°` rotation `R_3` (reversing the
  entire returning scan word).
* `scanCellLines_flatten_nodup` & `mem_scanCellLines_flatten`: every cell of `HexCell l m n` is
  visited exactly once in any scanning direction `d`.
-/

namespace Papers.arxiv_2508_07779

public section

/-- The twelve geometric scanning directions on hexagonal pictures, indexed by
`(initial scan direction, first turn orientation)`. Each constructor corresponds 1-to-1 to a
2×2 matrix in `D` (`main.tex` lines 293–331, 455–501) and a 1×2 matrix in `D'` (`main.tex`
lines 614–669). -/
inductive ScanDir : Type
  /-- `[[s↓, ↺], [↻, ↑]]` / `(s↓, ↺)`: Axis 0 (`i` asc, `k` asc), `f_d = R_0 = I`, in `D_1`. -/
  | downCCW
  /-- `[[s↗, ↻], [↺, ↙]]` / `(s↗, ↻)` (`30°`, CW): Axis 1 (`j` desc, `i` asc), `f_d = r_5`. -/
  | upRightCW
  /-- `[[↺, ↖], [s↘, ↻]]` / `(s↘, ↺)` (`330°`, CCW): Axis 2 (`k` desc, `j` desc), `f_d = R_1`. -/
  | downRightCCW
  /-- `[[↻, ↓], [s↑, ↺]]` / `(s↑, ↻)`: Axis 0 (`i` asc, `k` desc), `f_d = r_0`, in `D_1`. -/
  | upCW
  /-- `[[↺, ↙], [s↗, ↻]]` / `(s↗, ↺)` (`30°`, CCW): Axis 1 (`j` asc, `i` asc), `f_d = R_2`. -/
  | upRightCCW
  /-- `[[↘, ↺], [↻, s↖]]` / `(↻, s↖)` (`150°`, CW): Axis 2 (`k` desc, `j` asc), `f_d = r_1`. -/
  | upLeftCW
  /-- `[[↗, ↺], [↻, s↙]]` / `(↻, s↙)` (`210°`, CW): Axis 1 (`j` asc, `i` desc), `f_d = r_2`. -/
  | downLeftCW
  /-- `[[↓, ↻], [↺, s↑]]` / `(↺, s↑)`: Axis 0 (`i` desc, `k` desc), `f_d = R_3`, in `D_1`. -/
  | upCCW
  /-- `[[↻, s↖], [↘, ↺]]` / `(↺, s↖)` (`150°`, CCW): Axis 2 (`k` asc, `j` asc), `f_d = R_4`. -/
  | upLeftCCW
  /-- `[[↺, s↓], [↑, ↻]]` / `(↻, s↓)`: Axis 0 (`i` desc, `k` asc), `f_d = r_3`, in `D_1`. -/
  | downCW
  /-- `[[s↙, ↺], [↻, ↗]]` / `(s↙, ↺)` (`210°`, CCW): Axis 1 (`j` desc, `i` desc), `f_d = R_5`. -/
  | downLeftCCW
  /-- `[[s↘, ↻], [↺, ↖]]` / `(s↘, ↻)` (`330°`, CW): Axis 2 (`k` asc, `j` desc), `f_d = r_4`. -/
  | downRightCW
deriving DecidableEq

/-- Standard HBFA scanning direction `d_{HBFA} = [[s↓, ↺], [↻, ↑]]` (`main.tex` line 346). -/
@[expose] def dHBFA : ScanDir := ScanDir.downCCW

/-- Standard HRFA scanning direction `d_{HRFA} = (s↓, ↺)` (`main.tex` line 611, 689). -/
@[expose] def dHRFA : ScanDir := ScanDir.downCCW

/-- Vertical direction class `D_1` (`main.tex` lines 643–651). -/
@[expose]
def dirSetD1 : Set ScanDir :=
  {ScanDir.downCW, ScanDir.upCCW, ScanDir.upCW, ScanDir.downCCW}

/-- Axis-2 direction class `D_2` (slope `-30°` / `150°`, `main.tex` lines 652–660). -/
@[expose]
def dirSetD2 : Set ScanDir :=
  {ScanDir.downRightCW, ScanDir.upLeftCCW, ScanDir.upLeftCW, ScanDir.downRightCCW}

/-- Axis-1 direction class `D_3` (slope `+30°` / `210°`, `main.tex` lines 661–669). -/
@[expose]
def dirSetD3 : Set ScanDir :=
  {ScanDir.downLeftCCW, ScanDir.downLeftCW, ScanDir.upRightCCW, ScanDir.upRightCW}

/-- Standard HBFA and HRFA scanning modes share the same direction `ScanDir.downCCW`. -/
theorem dHRFA_eq_dHBFA : dHRFA = dHBFA := rfl

/-- Standard direction `dHBFA` is `ScanDir.downCCW`. -/
theorem dHBFA_eq_downCCW : dHBFA = ScanDir.downCCW := rfl

/-- Membership characterization for the vertical direction class `D_1`. -/
theorem mem_dirSetD1_iff {d : ScanDir} :
    d ∈ dirSetD1 ↔
      d = .downCW ∨ d = .upCCW ∨ d = .upCW ∨ d = .downCCW := by
  simp [dirSetD1]

/-- Membership characterization for the Axis-2 direction class `D_2`. -/
theorem mem_dirSetD2_iff {d : ScanDir} :
    d ∈ dirSetD2 ↔
      d = .downRightCW ∨ d = .upLeftCCW ∨ d = .upLeftCW ∨ d = .downRightCCW := by
  simp [dirSetD2]

/-- Membership characterization for the Axis-1 direction class `D_3`. -/
theorem mem_dirSetD3_iff {d : ScanDir} :
    d ∈ dirSetD3 ↔
      d = .downLeftCCW ∨ d = .downLeftCW ∨ d = .upRightCCW ∨ d = .upRightCW := by
  simp [dirSetD3]

/-- `ScanDir.downCCW` belongs to `D_1`. -/
theorem downCCW_mem_dirSetD1 : ScanDir.downCCW ∈ dirSetD1 := by simp [dirSetD1]

/-- `dHRFA` belongs to `D_1`. -/
theorem dHRFA_mem_dirSetD1 : dHRFA ∈ dirSetD1 := downCCW_mem_dirSetD1

/-- `ScanDir.downRightCW` belongs to `D_2`. -/
theorem downRightCW_mem_dirSetD2 : ScanDir.downRightCW ∈ dirSetD2 := by simp [dirSetD2]

/-- `ScanDir.upLeftCCW` belongs to `D_2`. -/
theorem upLeftCCW_mem_dirSetD2 : ScanDir.upLeftCCW ∈ dirSetD2 := by simp [dirSetD2]

/-- `ScanDir.upLeftCW` belongs to `D_2`. -/
theorem upLeftCW_mem_dirSetD2 : ScanDir.upLeftCW ∈ dirSetD2 := by simp [dirSetD2]

/-- `ScanDir.downRightCCW` belongs to `D_2`. -/
theorem downRightCCW_mem_dirSetD2 : ScanDir.downRightCCW ∈ dirSetD2 := by simp [dirSetD2]

/-- `ScanDir.downLeftCCW` belongs to `D_3`. -/
theorem downLeftCCW_mem_dirSetD3 : ScanDir.downLeftCCW ∈ dirSetD3 := by simp [dirSetD3]

/-- `ScanDir.downLeftCW` belongs to `D_3`. -/
theorem downLeftCW_mem_dirSetD3 : ScanDir.downLeftCW ∈ dirSetD3 := by simp [dirSetD3]

/-- `ScanDir.upRightCCW` belongs to `D_3`. -/
theorem upRightCCW_mem_dirSetD3 : ScanDir.upRightCCW ∈ dirSetD3 := by simp [dirSetD3]

/-- `ScanDir.upRightCW` belongs to `D_3`. -/
theorem upRightCW_mem_dirSetD3 : ScanDir.upRightCW ∈ dirSetD3 := by simp [dirSetD3]

/-- The symmetry operation `f_d ∈ DihedralGroup 6` associated to each scanning direction `d`
in the correspondence table of `main.tex` lines 455–501. -/
@[expose]
def dirOp : ScanDir → DihedralGroup 6
  | .downCCW => opI
  | .upRightCW => opr5
  | .downRightCCW => opR1
  | .upCW => opr0
  | .upRightCCW => opR2
  | .upLeftCW => opr1
  | .downLeftCW => opr2
  | .upCCW => opR3
  | .upLeftCCW => opR4
  | .downCW => opr3
  | .downLeftCCW => opR5
  | .downRightCW => opr4

/-- The standard direction `ScanDir.downCCW` corresponds to the identity operation `1`. -/
@[simp] theorem dirOp_downCCW : dirOp ScanDir.downCCW = 1 := rfl

/-- Inverse of `dirOp`, mapping each element of `DihedralGroup 6` back to its scanning
direction. -/
@[expose]
def opDir : DihedralGroup 6 → ScanDir
  | DihedralGroup.r ⟨0, _⟩ => .downCCW
  | DihedralGroup.r ⟨1, _⟩ => .downRightCCW
  | DihedralGroup.r ⟨2, _⟩ => .upRightCCW
  | DihedralGroup.r ⟨3, _⟩ => .upCCW
  | DihedralGroup.r ⟨4, _⟩ => .upLeftCCW
  | DihedralGroup.r ⟨5, _⟩ => .downLeftCCW
  | DihedralGroup.sr ⟨0, _⟩ => .upCW
  | DihedralGroup.sr ⟨1, _⟩ => .upLeftCW
  | DihedralGroup.sr ⟨2, _⟩ => .downLeftCW
  | DihedralGroup.sr ⟨3, _⟩ => .downCW
  | DihedralGroup.sr ⟨4, _⟩ => .downRightCW
  | DihedralGroup.sr ⟨5, _⟩ => .upRightCW

theorem opDir_dirOp (d : ScanDir) : opDir (dirOp d) = d := by
  cases d <;> rfl

theorem dirOp_opDir (g : DihedralGroup 6) : dirOp (opDir g) = g := by
  rcases g with ⟨k, hk⟩ | ⟨k, hk⟩ <;> (interval_cases k <;> rfl)

theorem dirOp_bijective : Function.Bijective dirOp :=
  Function.bijective_iff_has_inverse.mpr ⟨opDir, opDir_dirOp, dirOp_opDir⟩

/-- Equivalence between the twelve scanning directions `ScanDir` and `DihedralGroup 6`. -/
@[expose]
def scanDirEquivDihedral : ScanDir ≃ DihedralGroup 6 where
  toFun := dirOp
  invFun := opDir
  left_inv := opDir_dirOp
  right_inv := dirOp_opDir

/-- Finite enumeration of the twelve scanning directions. -/
instance instFintypeScanDir : Fintype ScanDir :=
  Fintype.ofEquiv (DihedralGroup 6) scanDirEquivDihedral.symm

theorem dirSet_partition : dirSetD1 ∪ dirSetD2 ∪ dirSetD3 = Set.univ := by
  ext d
  cases d <;> simp [dirSetD1, dirSetD2, dirSetD3]

/-! ### Direct geometric line extraction on `HexCell l m n` -/

/-- Cells of vertical column `i` (`0 ≤ i ≤ m + n - 2`) ordered top-to-bottom (`↓`, `k` asc). -/
@[expose]
def axis0Cells (l m n : ℕ) (hl : 1 ≤ l) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (i : ℕ) (hi : i + 2 ≤ m + n) : List (HexCell l m n) :=
  (List.range (min (l + m - 2) (l + m + n - 3 - i) + 1 - ((m - 1) - i))).attach.map fun ⟨t, ht⟩ ↦
    { i := i
      j := l + m + n - 3 - i - (((m - 1) - i) + t)
      k := ((m - 1) - i) + t
      hi := hi
      hj := by have := List.mem_range.mp ht; omega
      hk := by have := List.mem_range.mp ht; omega
      hsum := by have := List.mem_range.mp ht; omega }

/-- Cells of Axis-1 line `j` (`0 ≤ j ≤ l + n - 2`) ordered toward `+30°` (`i` ascending). -/
@[expose]
def axis1Cells (l m n : ℕ) (hl : 1 ≤ l) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (j : ℕ) (hj : j + 2 ≤ l + n) : List (HexCell l m n) :=
  (List.range (min (m + n - 2) (l + m + n - 3 - j) + 1 - ((n - 1) - j))).attach.map fun ⟨t, ht⟩ ↦
    { i := ((n - 1) - j) + t
      j := j
      k := l + m + n - 3 - j - (((n - 1) - j) + t)
      hi := by have := List.mem_range.mp ht; omega
      hj := hj
      hk := by have := List.mem_range.mp ht; omega
      hsum := by have := List.mem_range.mp ht; omega }

/-- Cells of Axis-2 line `k` (`0 ≤ k ≤ l + m - 2`) ordered toward `150°` (`j` ascending). -/
@[expose]
def axis2Cells (l m n : ℕ) (hl : 1 ≤ l) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (k : ℕ) (hk : k + 2 ≤ l + m) : List (HexCell l m n) :=
  (List.range (min (l + n - 2) (l + m + n - 3 - k) + 1 - ((l - 1) - k))).attach.map fun ⟨t, ht⟩ ↦
    { i := l + m + n - 3 - k - (((l - 1) - k) + t)
      j := ((l - 1) - k) + t
      k := k
      hi := by have := List.mem_range.mp ht; omega
      hj := by have := List.mem_range.mp ht; omega
      hk := hk
      hsum := by have := List.mem_range.mp ht; omega }

/-- All vertical column cell-lists (`i` ascending from `0` to `m + n - 2`), each top-to-bottom. -/
@[expose]
def axis0CellLines (l m n : ℕ) (hl : 1 ≤ l) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    List (List (HexCell l m n)) :=
  (List.range (m + n - 1)).attach.map fun ⟨i, hi⟩ ↦
    axis0Cells l m n hl hm hn i (by have := List.mem_range.mp hi; omega)

/-- All Axis-1 line cell-lists (`j` ascending from `0` to `l + n - 2`), each toward `+30°`. -/
@[expose]
def axis1CellLines (l m n : ℕ) (hl : 1 ≤ l) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    List (List (HexCell l m n)) :=
  (List.range (l + n - 1)).attach.map fun ⟨j, hj⟩ ↦
    axis1Cells l m n hl hm hn j (by have := List.mem_range.mp hj; omega)

/-- All Axis-2 line cell-lists (`k` ascending from `0` to `l + m - 2`), each toward `150°`. -/
@[expose]
def axis2CellLines (l m n : ℕ) (hl : 1 ≤ l) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    List (List (HexCell l m n)) :=
  (List.range (l + m - 1)).attach.map fun ⟨k, hk⟩ ↦
    axis2Cells l m n hl hm hn k (by have := List.mem_range.mp hk; omega)

/-- The ordered list of parallel lines of cells of a `(l, m, n)` hexagonal grid for each of the
twelve scanning directions `d : ScanDir` (all oriented in `d`'s initial scan direction). -/
@[expose]
def scanCellLines (d : ScanDir) (l m n : ℕ) (hl : 1 ≤ l) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    List (List (HexCell l m n)) :=
  match d with
  | .downCCW => axis0CellLines l m n hl hm hn
  | .upCW => (axis0CellLines l m n hl hm hn).map List.reverse
  | .downCW => (axis0CellLines l m n hl hm hn).reverse
  | .upCCW => ((axis0CellLines l m n hl hm hn).map List.reverse).reverse
  | .upRightCCW => axis1CellLines l m n hl hm hn
  | .downLeftCW => (axis1CellLines l m n hl hm hn).map List.reverse
  | .upRightCW => (axis1CellLines l m n hl hm hn).reverse
  | .downLeftCCW => ((axis1CellLines l m n hl hm hn).map List.reverse).reverse
  | .upLeftCCW => axis2CellLines l m n hl hm hn
  | .downRightCW => (axis2CellLines l m n hl hm hn).map List.reverse
  | .upLeftCW => (axis2CellLines l m n hl hm hn).reverse
  | .downRightCCW => ((axis2CellLines l m n hl hm hn).map List.reverse).reverse

private theorem axis0Cells_ne_nil (l m n : ℕ) (hl : 1 ≤ l) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (i : ℕ) (hi : i + 2 ≤ m + n) : axis0Cells l m n hl hm hn i hi ≠ [] := by
  simp only [axis0Cells, ne_eq, List.map_eq_nil_iff, List.attach_eq_nil_iff, List.range_eq_nil]
  omega

private theorem axis1Cells_ne_nil (l m n : ℕ) (hl : 1 ≤ l) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (j : ℕ) (hj : j + 2 ≤ l + n) : axis1Cells l m n hl hm hn j hj ≠ [] := by
  simp only [axis1Cells, ne_eq, List.map_eq_nil_iff, List.attach_eq_nil_iff, List.range_eq_nil]
  omega

private theorem axis2Cells_ne_nil (l m n : ℕ) (hl : 1 ≤ l) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (k : ℕ) (hk : k + 2 ≤ l + m) : axis2Cells l m n hl hm hn k hk ≠ [] := by
  simp only [axis2Cells, ne_eq, List.map_eq_nil_iff, List.attach_eq_nil_iff, List.range_eq_nil]
  omega

theorem scanCellLines_ne_nil (d : ScanDir) (l m n : ℕ) (hl : 1 ≤ l) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    scanCellLines d l m n hl hm hn ≠ [] := by
  cases d <;>
    simp only [scanCellLines, axis0CellLines, axis1CellLines, axis2CellLines, ne_eq,
      List.reverse_eq_nil_iff, List.map_eq_nil_iff, List.attach_eq_nil_iff, List.range_eq_nil] <;>
    omega

theorem scanCellLines_mem_ne_nil (d : ScanDir) (l m n : ℕ) (hl : 1 ≤ l) (hm : 1 ≤ m) (hn : 1 ≤ n)
    {line : List (HexCell l m n)} (hline : line ∈ scanCellLines d l m n hl hm hn) :
    line ≠ [] := by
  cases d <;>
    simp only [scanCellLines, axis0CellLines, axis1CellLines, axis2CellLines,
      List.mem_reverse, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hline
  · rcases hline with ⟨i, hi, rfl⟩; exact axis0Cells_ne_nil l m n hl hm hn i _
  · rcases hline with ⟨j, hj, rfl⟩; exact axis1Cells_ne_nil l m n hl hm hn j _
  · rcases hline with ⟨_, ⟨k, hk, rfl⟩, rfl⟩
    simp [axis2Cells_ne_nil l m n hl hm hn k _]
  · rcases hline with ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    simp [axis0Cells_ne_nil l m n hl hm hn i _]
  · rcases hline with ⟨j, hj, rfl⟩; exact axis1Cells_ne_nil l m n hl hm hn j _
  · rcases hline with ⟨k, hk, rfl⟩; exact axis2Cells_ne_nil l m n hl hm hn k _
  · rcases hline with ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    simp [axis1Cells_ne_nil l m n hl hm hn j _]
  · rcases hline with ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    simp [axis0Cells_ne_nil l m n hl hm hn i _]
  · rcases hline with ⟨k, hk, rfl⟩; exact axis2Cells_ne_nil l m n hl hm hn k _
  · rcases hline with ⟨i, hi, rfl⟩; exact axis0Cells_ne_nil l m n hl hm hn i _
  · rcases hline with ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    simp [axis1Cells_ne_nil l m n hl hm hn j _]
  · rcases hline with ⟨_, ⟨k, hk, rfl⟩, rfl⟩
    simp [axis2Cells_ne_nil l m n hl hm hn k _]

/-! ### Exact coordinate equivariance of `scanCellLines` under `dirOp` -/

private theorem list_map_list_map_ext {β γ : Type*} (f : β → γ)
    (xs : List (List β)) (ys : List (List γ))
    (hlen : xs.length = ys.length)
    (helem : ∀ p (hp1 : p < xs.length) (hp2 : p < ys.length),
      (xs[p]).map f = ys[p]) :
    xs.map (List.map f) = ys := by
  apply List.ext_getElem (by simpa using hlen)
  intro p hp1 hp2
  rw [List.getElem_map]
  exact helem p (by simpa using hp1) hp2

private theorem cell_map_ext {l' m' n' l m n : ℕ}
    (f : HexCell l' m' n' → HexCell l m n)
    (xs : List (HexCell l' m' n')) (ys : List (HexCell l m n))
    (hlen : xs.length = ys.length)
    (hcoord : ∀ t (ht1 : t < xs.length) (ht2 : t < ys.length),
      (f xs[t]).i = ys[t].i ∧ (f xs[t]).j = ys[t].j ∧ (f xs[t]).k = ys[t].k) :
    xs.map f = ys := by
  apply List.ext_getElem (by simpa using hlen)
  intro t ht1 ht2
  rw [List.getElem_map]
  obtain ⟨hi, hj, hk⟩ := hcoord t (by simpa using ht1) ht2
  exact HexCell.ext hi hj hk

private theorem pullback_axis_eq {l' m' n' l m n : ℕ}
    (f : HexCell l' m' n' → HexCell l m n)
    (xs : List (List (HexCell l' m' n'))) (ys : List (List (HexCell l m n)))
    (houter : xs.length = ys.length)
    (hinner : ∀ p (hp1 : p < xs.length) (hp2 : p < ys.length), (xs[p]).length = (ys[p]).length)
    (hcoord : ∀ p (hp1 : p < xs.length) (hp2 : p < ys.length)
      t (ht1 : t < (xs[p]).length) (ht2 : t < (ys[p]).length),
      (f (xs[p])[t]).i = (ys[p])[t].i ∧
      (f (xs[p])[t]).j = (ys[p])[t].j ∧
      (f (xs[p])[t]).k = (ys[p])[t].k) :
    xs.map (List.map f) = ys :=
  list_map_list_map_ext f xs ys houter fun p hp1 hp2 ↦
    cell_map_ext f xs[p] ys[p] (hinner p hp1 hp2) (hcoord p hp1 hp2)

private theorem pullback_downCCW (l m n : ℕ) (hl : 1 ≤ l) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (axis0CellLines l m n hl hm hn).map (List.map (pullbackCell opI)) =
      axis0CellLines l m n hl hm hn :=
  pullback_axis_eq _ _ _ rfl (fun _ _ _ ↦ rfl) (fun _ _ _ _ _ _ ↦ ⟨rfl, rfl, rfl⟩)

private theorem pullback_upRightCW (l m n : ℕ) (hl : 1 ≤ l) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (axis0CellLines m l n hm hl hn).map (List.map (pullbackCell opr5)) =
      (axis1CellLines l m n hl hm hn).reverse := by
  refine pullback_axis_eq _ _ _
    (by simp only [axis0CellLines, axis1CellLines, List.length_map, List.length_reverse,
      List.length_attach, List.length_range])
    (fun p hp1 hp2 ↦ by
      have hp1' := hp1; have hp2' := hp2
      simp only [axis0CellLines, axis1CellLines, axis0Cells, axis1Cells, List.getElem_map,
        List.getElem_reverse, List.getElem_attach, List.getElem_range, List.length_map,
        List.length_reverse, List.length_attach, List.length_range] at hp1' hp2' ⊢; omega)
    (fun p hp1 hp2 t ht1 ht2 ↦ ?_)
  rw [(pullbackCell_opr5_coords _).1, (pullbackCell_opr5_coords _).2.1,
    (pullbackCell_opr5_coords _).2.2]
  have hp1' := hp1; have hp2' := hp2
  simp only [axis0CellLines, axis1CellLines, axis0Cells, axis1Cells, List.getElem_map,
    List.getElem_reverse, List.getElem_attach, List.getElem_range, List.length_map,
    List.length_reverse, List.length_attach, List.length_range] at hp1' hp2' ht1 ht2 ⊢
  omega

private theorem pullback_downRightCCW (l m n : ℕ) (hl : 1 ≤ l) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (axis0CellLines n l m hn hl hm).map (List.map (pullbackCell opR1)) =
      ((axis2CellLines l m n hl hm hn).map List.reverse).reverse := by
  refine pullback_axis_eq _ _ _
    (by simp only [axis0CellLines, axis2CellLines, List.length_map, List.length_reverse,
      List.length_attach, List.length_range])
    (fun p hp1 hp2 ↦ by
      have hp1' := hp1; have hp2' := hp2
      simp only [axis0CellLines, axis2CellLines, axis0Cells, axis2Cells, List.getElem_map,
        List.getElem_reverse, List.getElem_attach, List.getElem_range, List.length_map,
        List.length_reverse, List.length_attach, List.length_range] at hp1' hp2' ⊢; omega)
    (fun p hp1 hp2 t ht1 ht2 ↦ ?_)
  rw [(pullbackCell_opR1_coords _).1, (pullbackCell_opR1_coords _).2.1,
    (pullbackCell_opR1_coords _).2.2]
  have hp1' := hp1; have hp2' := hp2
  simp only [axis0CellLines, axis2CellLines, axis0Cells, axis2Cells, List.getElem_map,
    List.getElem_reverse, List.getElem_attach, List.getElem_range, List.length_map,
    List.length_reverse, List.length_attach, List.length_range] at hp1' hp2' ht1 ht2 ⊢
  omega

private theorem pullback_upCW (l m n : ℕ) (hl : 1 ≤ l) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (axis0CellLines l n m hl hn hm).map (List.map (pullbackCell opr0)) =
      (axis0CellLines l m n hl hm hn).map List.reverse := by
  refine pullback_axis_eq _ _ _
    (by simp only [axis0CellLines, List.length_map, List.length_attach, List.length_range]; omega)
    (fun p hp1 hp2 ↦ by
      have hp1' := hp1; have hp2' := hp2
      simp only [axis0CellLines, axis0Cells, List.getElem_map, List.getElem_attach,
        List.getElem_range, List.length_map, List.length_reverse, List.length_attach,
        List.length_range] at hp1' hp2' ⊢; omega)
    (fun p hp1 hp2 t ht1 ht2 ↦ ?_)
  rw [(pullbackCell_opr0_coords _).1, (pullbackCell_opr0_coords _).2.1,
    (pullbackCell_opr0_coords _).2.2]
  have hp1' := hp1; have hp2' := hp2
  simp only [axis0CellLines, axis0Cells, List.getElem_map, List.getElem_reverse,
    List.getElem_attach, List.getElem_range, List.length_map, List.length_reverse,
    List.length_attach, List.length_range] at hp1' hp2' ht1 ht2 ⊢
  exact ⟨trivial, by omega, by omega⟩

private theorem pullback_upRightCCW (l m n : ℕ) (hl : 1 ≤ l) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (axis0CellLines m n l hm hn hl).map (List.map (pullbackCell opR2)) =
      axis1CellLines l m n hl hm hn := by
  refine pullback_axis_eq _ _ _
    (by simp only [axis0CellLines, axis1CellLines, List.length_map, List.length_attach,
      List.length_range]; omega)
    (fun p hp1 hp2 ↦ by
      have hp1' := hp1; have hp2' := hp2
      simp only [axis0CellLines, axis1CellLines, axis0Cells, axis1Cells, List.getElem_map,
        List.getElem_attach, List.getElem_range, List.length_map, List.length_attach,
        List.length_range] at hp1' hp2' ⊢; omega)
    (fun p hp1 hp2 t ht1 ht2 ↦ ?_)
  rw [(pullbackCell_opR2_coords _).1, (pullbackCell_opR2_coords _).2.1,
    (pullbackCell_opR2_coords _).2.2]
  have hp1' := hp1; have hp2' := hp2
  simp only [axis0CellLines, axis1CellLines, axis0Cells, axis1Cells, List.getElem_map,
    List.getElem_attach, List.getElem_range, List.length_map, List.length_attach,
    List.length_range] at hp1' hp2' ht1 ht2 ⊢
  exact ⟨trivial, trivial, by omega⟩

private theorem pullback_upLeftCW (l m n : ℕ) (hl : 1 ≤ l) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (axis0CellLines n m l hn hm hl).map (List.map (pullbackCell opr1)) =
      (axis2CellLines l m n hl hm hn).reverse := by
  refine pullback_axis_eq _ _ _
    (by simp only [axis0CellLines, axis2CellLines, List.length_map, List.length_reverse,
      List.length_attach, List.length_range]; omega)
    (fun p hp1 hp2 ↦ by
      have hp1' := hp1; have hp2' := hp2
      simp only [axis0CellLines, axis2CellLines, axis0Cells, axis2Cells, List.getElem_map,
        List.getElem_reverse, List.getElem_attach, List.getElem_range, List.length_map,
        List.length_reverse, List.length_attach, List.length_range] at hp1' hp2' ⊢; omega)
    (fun p hp1 hp2 t ht1 ht2 ↦ ?_)
  rw [(pullbackCell_opr1_coords _).1, (pullbackCell_opr1_coords _).2.1,
    (pullbackCell_opr1_coords _).2.2]
  have hp1' := hp1; have hp2' := hp2
  simp only [axis0CellLines, axis2CellLines, axis0Cells, axis2Cells, List.getElem_map,
    List.getElem_reverse, List.getElem_attach, List.getElem_range, List.length_map,
    List.length_reverse, List.length_attach, List.length_range] at hp1' hp2' ht1 ht2 ⊢
  omega

private theorem pullback_downLeftCW (l m n : ℕ) (hl : 1 ≤ l) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (axis0CellLines m l n hm hl hn).map (List.map (pullbackCell opr2)) =
      (axis1CellLines l m n hl hm hn).map List.reverse := by
  refine pullback_axis_eq _ _ _
    (by simp only [axis0CellLines, axis1CellLines, List.length_map, List.length_attach,
      List.length_range])
    (fun p hp1 hp2 ↦ by
      have hp1' := hp1; have hp2' := hp2
      simp only [axis0CellLines, axis1CellLines, axis0Cells, axis1Cells, List.getElem_map,
        List.getElem_attach, List.getElem_range, List.length_map, List.length_reverse,
        List.length_attach, List.length_range] at hp1' hp2' ⊢; omega)
    (fun p hp1 hp2 t ht1 ht2 ↦ ?_)
  rw [(pullbackCell_opr2_coords _).1, (pullbackCell_opr2_coords _).2.1,
    (pullbackCell_opr2_coords _).2.2]
  have hp1' := hp1; have hp2' := hp2
  simp only [axis0CellLines, axis1CellLines, axis0Cells, axis1Cells, List.getElem_map,
    List.getElem_reverse, List.getElem_attach, List.getElem_range, List.length_map,
    List.length_reverse, List.length_attach, List.length_range] at hp1' hp2' ht1 ht2 ⊢
  exact ⟨by omega, trivial, by omega⟩

private theorem pullback_upCCW (l m n : ℕ) (hl : 1 ≤ l) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (axis0CellLines l m n hl hm hn).map (List.map (pullbackCell opR3)) =
      ((axis0CellLines l m n hl hm hn).map List.reverse).reverse := by
  refine pullback_axis_eq _ _ _
    (by simp only [axis0CellLines, List.length_map, List.length_reverse, List.length_attach,
      List.length_range])
    (fun p hp1 hp2 ↦ by
      have hp1' := hp1; have hp2' := hp2
      simp only [axis0CellLines, axis0Cells, List.getElem_map, List.getElem_reverse,
        List.getElem_attach, List.getElem_range, List.length_map, List.length_reverse,
        List.length_attach, List.length_range] at hp1' hp2' ⊢; omega)
    (fun p hp1 hp2 t ht1 ht2 ↦ ?_)
  rw [(pullbackCell_opR3_coords _).1, (pullbackCell_opR3_coords _).2.1,
    (pullbackCell_opR3_coords _).2.2]
  have hp1' := hp1; have hp2' := hp2
  simp only [axis0CellLines, axis0Cells, List.getElem_map, List.getElem_reverse,
    List.getElem_attach, List.getElem_range, List.length_map, List.length_reverse,
    List.length_attach, List.length_range] at hp1' hp2' ht1 ht2 ⊢
  omega

private theorem pullback_upLeftCCW (l m n : ℕ) (hl : 1 ≤ l) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (axis0CellLines n l m hn hl hm).map (List.map (pullbackCell opR4)) =
      axis2CellLines l m n hl hm hn := by
  refine pullback_axis_eq _ _ _
    (by simp only [axis0CellLines, axis2CellLines, List.length_map, List.length_attach,
      List.length_range])
    (fun p hp1 hp2 ↦ by
      have hp1' := hp1; have hp2' := hp2
      simp only [axis0CellLines, axis2CellLines, axis0Cells, axis2Cells, List.getElem_map,
        List.getElem_attach, List.getElem_range, List.length_map, List.length_attach,
        List.length_range] at hp1' hp2' ⊢; omega)
    (fun p hp1 hp2 t ht1 ht2 ↦ ?_)
  rw [(pullbackCell_opR4_coords _).1, (pullbackCell_opR4_coords _).2.1,
    (pullbackCell_opR4_coords _).2.2]
  have hp1' := hp1; have hp2' := hp2
  simp only [axis0CellLines, axis2CellLines, axis0Cells, axis2Cells, List.getElem_map,
    List.getElem_attach, List.getElem_range, List.length_map, List.length_attach,
    List.length_range] at hp1' hp2' ht1 ht2 ⊢
  exact ⟨by omega, trivial, trivial⟩

private theorem pullback_downCW (l m n : ℕ) (hl : 1 ≤ l) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (axis0CellLines l n m hl hn hm).map (List.map (pullbackCell opr3)) =
      (axis0CellLines l m n hl hm hn).reverse := by
  refine pullback_axis_eq _ _ _
    (by simp only [axis0CellLines, List.length_map, List.length_reverse, List.length_attach,
      List.length_range]; omega)
    (fun p hp1 hp2 ↦ by
      have hp1' := hp1; have hp2' := hp2
      simp only [axis0CellLines, axis0Cells, List.getElem_map, List.getElem_reverse,
        List.getElem_attach, List.getElem_range, List.length_map, List.length_reverse,
        List.length_attach, List.length_range] at hp1' hp2' ⊢; omega)
    (fun p hp1 hp2 t ht1 ht2 ↦ ?_)
  rw [(pullbackCell_opr3_coords _).1, (pullbackCell_opr3_coords _).2.1,
    (pullbackCell_opr3_coords _).2.2]
  have hp1' := hp1; have hp2' := hp2
  simp only [axis0CellLines, axis0Cells, List.getElem_map, List.getElem_reverse,
    List.getElem_attach, List.getElem_range, List.length_map, List.length_reverse,
    List.length_attach, List.length_range] at hp1' hp2' ht1 ht2 ⊢
  omega

private theorem pullback_downLeftCCW (l m n : ℕ) (hl : 1 ≤ l) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (axis0CellLines m n l hm hn hl).map (List.map (pullbackCell opR5)) =
      ((axis1CellLines l m n hl hm hn).map List.reverse).reverse := by
  refine pullback_axis_eq _ _ _
    (by simp only [axis0CellLines, axis1CellLines, List.length_map, List.length_reverse,
      List.length_attach, List.length_range]; omega)
    (fun p hp1 hp2 ↦ by
      have hp1' := hp1; have hp2' := hp2
      simp only [axis0CellLines, axis1CellLines, axis0Cells, axis1Cells, List.getElem_map,
        List.getElem_reverse, List.getElem_attach, List.getElem_range, List.length_map,
        List.length_reverse, List.length_attach, List.length_range] at hp1' hp2' ⊢; omega)
    (fun p hp1 hp2 t ht1 ht2 ↦ ?_)
  rw [(pullbackCell_opR5_coords _).1, (pullbackCell_opR5_coords _).2.1,
    (pullbackCell_opR5_coords _).2.2]
  have hp1' := hp1; have hp2' := hp2
  simp only [axis0CellLines, axis1CellLines, axis0Cells, axis1Cells, List.getElem_map,
    List.getElem_reverse, List.getElem_attach, List.getElem_range, List.length_map,
    List.length_reverse, List.length_attach, List.length_range] at hp1' hp2' ht1 ht2 ⊢
  omega

private theorem pullback_downRightCW (l m n : ℕ) (hl : 1 ≤ l) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (axis0CellLines n m l hn hm hl).map (List.map (pullbackCell opr4)) =
      (axis2CellLines l m n hl hm hn).map List.reverse := by
  refine pullback_axis_eq _ _ _
    (by simp only [axis0CellLines, axis2CellLines, List.length_map, List.length_attach,
      List.length_range]; omega)
    (fun p hp1 hp2 ↦ by
      have hp1' := hp1; have hp2' := hp2
      simp only [axis0CellLines, axis2CellLines, axis0Cells, axis2Cells, List.getElem_map,
        List.getElem_attach, List.getElem_range, List.length_map, List.length_reverse,
        List.length_attach, List.length_range] at hp1' hp2' ⊢; omega)
    (fun p hp1 hp2 t ht1 ht2 ↦ ?_)
  rw [(pullbackCell_opr4_coords _).1, (pullbackCell_opr4_coords _).2.1,
    (pullbackCell_opr4_coords _).2.2]
  have hp1' := hp1; have hp2' := hp2
  simp only [axis0CellLines, axis2CellLines, axis0Cells, axis2Cells, List.getElem_map,
    List.getElem_reverse, List.getElem_attach, List.getElem_range, List.length_map,
    List.length_reverse, List.length_attach, List.length_range] at hp1' hp2' ht1 ht2 ⊢
  exact ⟨by omega, by omega, trivial⟩

/-- Pulling back the standard `dHBFA` cell-lines of `dirOp d • P` recovers the direct geometric
cell-lines of `P` in direction `d`. -/
theorem scanCellLines_dHBFA_pullback (d : ScanDir) (l m n : ℕ)
    (hl : 1 ≤ l) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hl' : 1 ≤ sizeL (dirOp d) l m n) (hm' : 1 ≤ sizeM (dirOp d) l m n)
    (hn' : 1 ≤ sizeN (dirOp d) l m n) :
    (scanCellLines dHBFA (sizeL (dirOp d) l m n) (sizeM (dirOp d) l m n)
        (sizeN (dirOp d) l m n) hl' hm' hn').map (List.map (pullbackCell (dirOp d))) =
      scanCellLines d l m n hl hm hn := by
  cases d
  · exact pullback_downCCW l m n hl hm hn
  · exact pullback_upRightCW l m n hl hm hn
  · exact pullback_downRightCCW l m n hl hm hn
  · exact pullback_upCW l m n hl hm hn
  · exact pullback_upRightCCW l m n hl hm hn
  · exact pullback_upLeftCW l m n hl hm hn
  · exact pullback_downLeftCW l m n hl hm hn
  · exact pullback_upCCW l m n hl hm hn
  · exact pullback_upLeftCCW l m n hl hm hn
  · exact pullback_downCW l m n hl hm hn
  · exact pullback_downLeftCCW l m n hl hm hn
  · exact pullback_downRightCW l m n hl hm hn

/-! ### Complete coverage and duplicate-freeness of `scanCellLines` -/

private theorem flatten_map_list_map {β γ : Type*} (f : β → γ) (ls : List (List β)) :
    (ls.map (List.map f)).flatten = ls.flatten.map f := by
  induction ls with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.flatten_cons, List.map_append, ih]

private theorem axis0CellLines_flatten_nodup (l m n : ℕ) (hl : 1 ≤ l) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (axis0CellLines l m n hl hm hn).flatten.Nodup := by
  rw [List.nodup_flatten]
  refine ⟨?_, ?_⟩
  · intro line hline
    simp only [axis0CellLines, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hline
    rcases hline with ⟨i, hi, rfl⟩
    unfold axis0Cells
    refine List.Nodup.map ?_ (List.nodup_attach.mpr List.nodup_range)
    intro ⟨t₁, _⟩ ⟨t₂, _⟩ heq
    have hk : ((m - 1) - i) + t₁ = ((m - 1) - i) + t₂ := congrArg HexCell.k heq
    exact Subtype.ext (Nat.add_left_cancel hk)
  · unfold axis0CellLines
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (List.nodup_attach.mpr List.nodup_range)
    intro ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ _ _ hne c hc₁ hc₂
    simp only [axis0Cells, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hc₁ hc₂
    rcases hc₁ with ⟨_, _, rfl⟩
    rcases hc₂ with ⟨_, _, heq⟩
    have hi := congrArg HexCell.i heq
    exact hne (Subtype.ext hi.symm)

private theorem mem_axis0CellLines_flatten (l m n : ℕ) (hl : 1 ≤ l) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (c : HexCell l m n) : c ∈ (axis0CellLines l m n hl hm hn).flatten := by
  rw [List.mem_flatten]
  refine ⟨axis0Cells l m n hl hm hn c.i c.hi, ?_, ?_⟩
  · simp only [axis0CellLines, List.mem_map, List.mem_attach, true_and, Subtype.exists]
    exact ⟨c.i, List.mem_range.mpr (by have := c.hi; omega), rfl⟩
  · simp only [axis0Cells, List.mem_map, List.mem_attach, true_and, Subtype.exists]
    have hi := c.hi
    have hj := c.hj
    have hk := c.hk
    have hsum := c.hsum
    refine ⟨c.k - ((m - 1) - c.i), List.mem_range.mpr (by omega), ?_⟩
    exact HexCell.ext rfl (by dsimp only; omega) (by dsimp only; omega)

/-- Every cell of `HexCell l m n` appears without repetition in `scanCellLines d`. -/
theorem scanCellLines_flatten_nodup (d : ScanDir) (l m n : ℕ)
    (hl : 1 ≤ l) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (scanCellLines d l m n hl hm hn).flatten.Nodup := by
  have hl' : 1 ≤ sizeL (dirOp d) l m n := (dirOp d • HexPicture.const l m n hl hm hn ()).hl
  have hm' : 1 ≤ sizeM (dirOp d) l m n := (dirOp d • HexPicture.const l m n hl hm hn ()).hm
  have hn' : 1 ≤ sizeN (dirOp d) l m n := (dirOp d • HexPicture.const l m n hl hm hn ()).hn
  rw [← scanCellLines_dHBFA_pullback d l m n hl hm hn hl' hm' hn', flatten_map_list_map]
  exact List.Nodup.map (pullbackCell_injective (dirOp d))
    (axis0CellLines_flatten_nodup _ _ _ hl' hm' hn')

/-- Every cell of `HexCell l m n` is visited by `scanCellLines d`. -/
theorem mem_scanCellLines_flatten (d : ScanDir) (l m n : ℕ)
    (hl : 1 ≤ l) (hm : 1 ≤ m) (hn : 1 ≤ n) (c : HexCell l m n) :
    c ∈ (scanCellLines d l m n hl hm hn).flatten := by
  have hl' : 1 ≤ sizeL (dirOp d) l m n := (dirOp d • HexPicture.const l m n hl hm hn ()).hl
  have hm' : 1 ≤ sizeM (dirOp d) l m n := (dirOp d • HexPicture.const l m n hl hm hn ()).hm
  have hn' : 1 ≤ sizeN (dirOp d) l m n := (dirOp d • HexPicture.const l m n hl hm hn ()).hn
  rw [← scanCellLines_dHBFA_pullback d l m n hl hm hn hl' hm' hn', flatten_map_list_map,
    List.mem_map]
  obtain ⟨c', hc'⟩ := pullbackCell_surjective (dirOp d) c
  exact ⟨c', mem_axis0CellLines_flatten _ _ _ hl' hm' hn' c', hc'⟩

/-! ### Boustrophedon and returning line scans -/

/-- Reverse every odd-indexed (0-based, i.e., 1-based even-indexed) line in a list of lines.
This transforms returning line order into boustrophedon line order and vice versa. -/
@[expose]
def boustrophedonLinesAux {α : Type*} : Bool → List (List α) → List (List α)
  | _, [] => []
  | false, x :: xs => x :: boustrophedonLinesAux true xs
  | true, x :: xs => x.reverse :: boustrophedonLinesAux false xs

/-- Apply boustrophedon alternation (reversing lines at 0-based odd indices `1, 3, 5, ...`). -/
@[expose]
def boustrophedonLines {α : Type*} (ls : List (List α)) : List (List α) :=
  boustrophedonLinesAux false ls

/-- Base case of `boustrophedonLinesAux` on an empty list of lines. -/
@[simp] theorem boustrophedonLinesAux_nil {α : Type*} (b : Bool) :
    boustrophedonLinesAux b ([] : List (List α)) = [] := rfl

/-- Forward step of `boustrophedonLinesAux` keeps the head line unreversed. -/
@[simp] theorem boustrophedonLinesAux_false_cons {α : Type*} (x : List α) (xs : List (List α)) :
    boustrophedonLinesAux false (x :: xs) = x :: boustrophedonLinesAux true xs := rfl

/-- Backward step of `boustrophedonLinesAux` reverses the head line. -/
@[simp] theorem boustrophedonLinesAux_true_cons {α : Type*} (x : List α) (xs : List (List α)) :
    boustrophedonLinesAux true (x :: xs) = x.reverse :: boustrophedonLinesAux false xs := rfl

/-- Express `boustrophedonLines` via `boustrophedonLinesAux false`. -/
theorem boustrophedonLines_eq_aux {α : Type*} (ls : List (List α)) :
    boustrophedonLines ls = boustrophedonLinesAux false ls := rfl

/-- Flattening `boustrophedonLinesAux b ls` is a permutation of `ls.flatten`. -/
theorem boustrophedonLinesAux_flatten_perm {β : Type*} (b : Bool) (ls : List (List β)) :
    (boustrophedonLinesAux b ls).flatten.Perm ls.flatten := by
  induction ls generalizing b with
  | nil => exact List.Perm.refl _
  | cons x xs ih =>
    cases b
    · simp only [boustrophedonLinesAux_false_cons, List.flatten_cons]
      exact (ih true).append_left x
    · simp only [boustrophedonLinesAux_true_cons, List.flatten_cons]
      exact (List.reverse_perm x).append (ih false)

theorem boustrophedonLinesAux_map {α β : Type*} (f : α → β) (b : Bool) (ls : List (List α)) :
    boustrophedonLinesAux b (ls.map (List.map f)) =
      (boustrophedonLinesAux b ls).map (List.map f) := by
  induction ls generalizing b with
  | nil => rfl
  | cons x xs ih =>
    cases b
    · simp [boustrophedonLinesAux, ih]
    · simp [boustrophedonLinesAux, List.map_reverse, ih]

theorem boustrophedonLines_map {α β : Type*} (f : α → β) (ls : List (List α)) :
    boustrophedonLines (ls.map (List.map f)) = (boustrophedonLines ls).map (List.map f) :=
  boustrophedonLinesAux_map f false ls

theorem boustrophedonLinesAux_involutive {α : Type*} (b : Bool) (ls : List (List α)) :
    boustrophedonLinesAux b (boustrophedonLinesAux b ls) = ls := by
  induction ls generalizing b with
  | nil => rfl
  | cons x xs ih =>
    cases b <;> simp [boustrophedonLinesAux, ih]

theorem boustrophedonLines_involutive {α : Type*} (ls : List (List α)) :
    boustrophedonLines (boustrophedonLines ls) = ls :=
  boustrophedonLinesAux_involutive false ls

/-- Join a list of lines with the border marker `none` (`#`) between consecutive lines, wrapping
elements of each line with `some`. -/
@[expose]
def intercalateBorder {α : Type*} : List (List α) → List (Option α)
  | [] => []
  | [x] => x.map some
  | x :: y :: xs => x.map some ++ [none] ++ intercalateBorder (y :: xs)

/-- `intercalateBorder` on an empty list of lines. -/
@[simp] theorem intercalateBorder_nil {α : Type*} :
    intercalateBorder ([] : List (List α)) = [] := rfl

/-- `intercalateBorder` on a single line. -/
@[simp] theorem intercalateBorder_singleton {α : Type*} (w : List α) :
    intercalateBorder [w] = w.map some := rfl

/-- `intercalateBorder` on two or more lines inserts a `none` border marker between them. -/
theorem intercalateBorder_cons_cons {α : Type*} (x y : List α) (xs : List (List α)) :
    intercalateBorder (x :: y :: xs) = x.map some ++ [none] ++ intercalateBorder (y :: xs) := rfl

/-- Dropping border markers `none` from `intercalateBorder ls` recovers `ls.flatten`. -/
theorem filterMap_intercalateBorder {β : Type*} (ls : List (List β)) :
    (intercalateBorder ls).filterMap id = ls.flatten := by
  induction ls with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => simp [intercalateBorder_singleton]
    | cons y ys =>
      rw [intercalateBorder_cons_cons, List.filterMap_append, List.filterMap_append, ih]
      simp

theorem intercalateBorder_map {α β : Type*} (f : α → β) (ls : List (List α)) :
    intercalateBorder (ls.map (List.map f)) = (intercalateBorder ls).map (Option.map f) := by
  induction ls with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => simp [intercalateBorder, List.map_map]
    | cons y ys =>
      simp only [List.map_cons, intercalateBorder, List.map_append, List.map_nil,
        Option.map_none]
      rw [← ih]
      simp [List.map_map]

private theorem intercalateBorder_concat {α : Type*} (zs : List (List α)) (w : List α)
    (hzs : zs ≠ []) :
    intercalateBorder (zs ++ [w]) = intercalateBorder zs ++ [none] ++ w.map some := by
  induction zs with
  | nil => exact absurd rfl hzs
  | cons u us ihu =>
    cases us with
    | nil => simp [intercalateBorder]
    | cons v vs =>
      rw [List.cons_append, List.cons_append]
      simp only [intercalateBorder]
      rw [← List.cons_append, ihu (by simp)]
      simp [List.append_assoc]

theorem intercalateBorder_reverse {α : Type*} (ls : List (List α)) :
    intercalateBorder (ls.map List.reverse).reverse = (intercalateBorder ls).reverse := by
  induction ls with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => simp [intercalateBorder, List.map_reverse]
    | cons y ys =>
      rw [List.map_cons, List.reverse_cons, intercalateBorder_concat _ _ (by simp), ih]
      simp [intercalateBorder, List.map_reverse, List.append_assoc]

/-- The ordered list of symbol-lines of a hexagonal picture `P` in scanning direction `d`. -/
@[expose]
def HexPicture.lines {α : Type*} (d : ScanDir) (P : HexPicture α) : List (List α) :=
  (scanCellLines d P.l P.m P.n P.hl P.hm P.hn).map (List.map P.val)

/-- Sequence of cells and border markers (`none` = `#`) visited in a boustrophedon scan of a
`(l, m, n)` hexagonal grid in direction `d`. -/
@[expose]
def scanBoustrophedonCells (d : ScanDir) (l m n : ℕ) (hl : 1 ≤ l) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    List (Option (HexCell l m n)) :=
  intercalateBorder (boustrophedonLines (scanCellLines d l m n hl hm hn))

/-- Sequence of cells and border markers (`none` = `#`) visited in a returning scan of a
`(l, m, n)` hexagonal grid in direction `d`. -/
@[expose]
def scanReturningCells (d : ScanDir) (l m n : ℕ) (hl : 1 ≤ l) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    List (Option (HexCell l m n)) :=
  intercalateBorder (scanCellLines d l m n hl hm hn)

/-- The 1D scan word over `Option α` (`some a` for `a ∈ Σ`, `none` for `#`) read by a GHBFA
scanning `P` in direction `d`. -/
@[expose]
def scanBoustrophedon {α : Type*} (d : ScanDir) (P : HexPicture α) : List (Option α) :=
  intercalateBorder (boustrophedonLines (P.lines d))

/-- The 1D scan word over `Option α` (`some a` for `a ∈ Σ`, `none` for `#`) read by a GHRFA
scanning `P` in direction `d`. -/
@[expose]
def scanReturning {α : Type*} (d : ScanDir) (P : HexPicture α) : List (Option α) :=
  intercalateBorder (P.lines d)

/-- Express `scanBoustrophedon` via `intercalateBorder` and `boustrophedonLines`. -/
theorem scanBoustrophedon_eq_intercalate {α : Type*} (d : ScanDir) (P : HexPicture α) :
    scanBoustrophedon d P = intercalateBorder (boustrophedonLines (P.lines d)) := rfl

/-- Express `scanReturning` via `intercalateBorder`. -/
theorem scanReturning_eq_intercalate {α : Type*} (d : ScanDir) (P : HexPicture α) :
    scanReturning d P = intercalateBorder (P.lines d) := rfl

/-- Non-border cells visited during a boustrophedon scan have no duplicates. -/
theorem scanBoustrophedonCells_filterMap_nodup (d : ScanDir) (l m n : ℕ)
    (hl : 1 ≤ l) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ((scanBoustrophedonCells d l m n hl hm hn).filterMap id).Nodup := by
  unfold scanBoustrophedonCells boustrophedonLines
  rw [filterMap_intercalateBorder]
  exact (boustrophedonLinesAux_flatten_perm false _).nodup_iff.mpr
    (scanCellLines_flatten_nodup d l m n hl hm hn)

/-- Every grid cell appears as `some c` in `scanBoustrophedonCells`. -/
theorem mem_scanBoustrophedonCells (d : ScanDir) (l m n : ℕ)
    (hl : 1 ≤ l) (hm : 1 ≤ m) (hn : 1 ≤ n) (c : HexCell l m n) :
    some c ∈ scanBoustrophedonCells d l m n hl hm hn := by
  have hmem : c ∈ (scanBoustrophedonCells d l m n hl hm hn).filterMap id := by
    unfold scanBoustrophedonCells boustrophedonLines
    rw [filterMap_intercalateBorder]
    exact (boustrophedonLinesAux_flatten_perm false _).mem_iff.mpr
      (mem_scanCellLines_flatten d l m n hl hm hn c)
  rw [List.mem_filterMap] at hmem
  rcases hmem with ⟨x, hx, hxc⟩
  cases x with
  | none => cases hxc
  | some y =>
    simp only [id_eq, Option.some.injEq] at hxc
    simpa [hxc] using hx

/-- Non-border cells visited during a returning scan have no duplicates. -/
theorem scanReturningCells_filterMap_nodup (d : ScanDir) (l m n : ℕ)
    (hl : 1 ≤ l) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ((scanReturningCells d l m n hl hm hn).filterMap id).Nodup := by
  unfold scanReturningCells
  rw [filterMap_intercalateBorder]
  exact scanCellLines_flatten_nodup d l m n hl hm hn

/-- Every grid cell appears as `some c` in `scanReturningCells`. -/
theorem mem_scanReturningCells (d : ScanDir) (l m n : ℕ)
    (hl : 1 ≤ l) (hm : 1 ≤ m) (hn : 1 ≤ n) (c : HexCell l m n) :
    some c ∈ scanReturningCells d l m n hl hm hn := by
  have hmem : c ∈ (scanReturningCells d l m n hl hm hn).filterMap id := by
    unfold scanReturningCells
    rw [filterMap_intercalateBorder]
    exact mem_scanCellLines_flatten d l m n hl hm hn c
  rw [List.mem_filterMap] at hmem
  rcases hmem with ⟨x, hx, hxc⟩
  cases x with
  | none => cases hxc
  | some y =>
    simp only [id_eq, Option.some.injEq] at hxc
    simpa [hxc] using hx

theorem scanBoustrophedon_eq_map_cells {α : Type*} (d : ScanDir) (P : HexPicture α) :
    scanBoustrophedon d P =
      (scanBoustrophedonCells d P.l P.m P.n P.hl P.hm P.hn).map (Option.map P.val) := by
  simp only [scanBoustrophedon, scanBoustrophedonCells, HexPicture.lines,
    boustrophedonLines_map, intercalateBorder_map]

theorem scanReturning_eq_map_cells {α : Type*} (d : ScanDir) (P : HexPicture α) :
    scanReturning d P =
      (scanReturningCells d P.l P.m P.n P.hl P.hm P.hn).map (Option.map P.val) := by
  simp only [scanReturning, scanReturningCells, HexPicture.lines, intercalateBorder_map]

/-- Geometric equivariance of lines: scanning `dirOp d • P` in standard direction `dHBFA`
produces the exact same sequence of symbol-lines as scanning `P` in direction `d`. -/
theorem lines_dHBFA_smul_dirOp {α : Type*} (d : ScanDir) (P : HexPicture α) :
    (dirOp d • P).lines dHBFA = P.lines d := by
  have hcb := scanCellLines_dHBFA_pullback d P.l P.m P.n P.hl P.hm P.hn
    (dirOp d • P).hl (dirOp d • P).hm (dirOp d • P).hn
  calc
    (dirOp d • P).lines dHBFA
        = (scanCellLines dHBFA (sizeL (dirOp d) P.l P.m P.n) (sizeM (dirOp d) P.l P.m P.n)
            (sizeN (dirOp d) P.l P.m P.n) (dirOp d • P).hl (dirOp d • P).hm (dirOp d • P).hn).map
            (List.map (fun c ↦ P.val (pullbackCell (dirOp d) c))) := rfl
    _ = ((scanCellLines dHBFA (sizeL (dirOp d) P.l P.m P.n) (sizeM (dirOp d) P.l P.m P.n)
            (sizeN (dirOp d) P.l P.m P.n) (dirOp d • P).hl (dirOp d • P).hm (dirOp d • P).hn).map
            (List.map (pullbackCell (dirOp d)))).map (List.map P.val) := by
          rw [List.map_map]
          congr 1
          funext line
          simp [List.map_map]
    _ = P.lines d := by
          rw [hcb]
          rfl

/-- Boustrophedon scan equivariance (`main.tex` line 504): scanning `P` in direction `d` produces
the exact same boustrophedon word as scanning `dirOp d • P` in direction `dHBFA`. -/
theorem scanBoustrophedon_eq_dHBFA_smul {α : Type*} (d : ScanDir) (P : HexPicture α) :
    scanBoustrophedon d P = scanBoustrophedon dHBFA (dirOp d • P) := by
  simp only [scanBoustrophedon, lines_dHBFA_smul_dirOp]

/-- Returning scan equivariance: scanning `P` in direction `d` produces the exact same returning
word as scanning `dirOp d • P` in direction `dHRFA`. -/
theorem scanReturning_eq_dHRFA_smul {α : Type*} (d : ScanDir) (P : HexPicture α) :
    scanReturning d P = scanReturning dHRFA (dirOp d • P) := by
  unfold scanReturning
  exact congrArg intercalateBorder (lines_dHBFA_smul_dirOp d P).symm

/-- Horizontal reflection `r_0` reverses every vertical column of `P` in standard direction
`dHBFA` / `dHRFA`. -/
theorem lines_dHBFA_smul_opr0 {α : Type*} (P : HexPicture α) :
    (opr0 • P).lines dHBFA = (P.lines dHBFA).map List.reverse := by
  have h := lines_dHBFA_smul_dirOp ScanDir.upCW P
  change (opr0 • P).lines dHBFA =
    ((axis0CellLines P.l P.m P.n P.hl P.hm P.hn).map List.reverse).map (List.map P.val) at h
  rw [h]
  dsimp only [HexPicture.lines, dHBFA, scanCellLines]
  rw [List.map_map, List.map_map]
  congr 1
  funext line
  simp [List.map_reverse]

/-- `180°` rotation `R_3` reverses both the order of columns and every column in standard
direction `dHRFA`, hence reverses the entire returning scan word. -/
theorem scanReturning_dHRFA_smul_opR3 {α : Type*} (P : HexPicture α) :
    scanReturning dHRFA (opR3 • P) = (scanReturning dHRFA P).reverse := by
  have h := lines_dHBFA_smul_dirOp ScanDir.upCCW P
  have hlines : (opR3 • P).lines dHRFA = ((P.lines dHRFA).map List.reverse).reverse := by
    change (opR3 • P).lines dHRFA =
      (((axis0CellLines P.l P.m P.n P.hl P.hm P.hn).map List.reverse).reverse).map
        (List.map P.val) at h
    rw [h, List.map_reverse]
    dsimp only [HexPicture.lines, dHRFA, scanCellLines]
    rw [List.map_map, List.map_map]
    congr 2
    funext line
    simp [List.map_reverse]
  simp only [scanReturning, hlines, intercalateBorder_reverse]

/-- Length of the first vertical column of `P` equals `P.l`. -/
theorem first_line_length_dHBFA {α : Type*} (P : HexPicture α) :
    ∃ rest,
      P.lines dHBFA =
        (axis0Cells P.l P.m P.n P.hl P.hm P.hn 0 (by have := P.hm; have := P.hn; omega)).map
          P.val :: rest ∧
      ((axis0Cells P.l P.m P.n P.hl P.hm P.hn 0 (by have := P.hm; have := P.hn; omega)).map
        P.val).length = P.l := by
  have hmn : 0 < P.m + P.n - 1 := by have := P.hm; have := P.hn; omega
  have hlen : (axis0Cells P.l P.m P.n P.hl P.hm P.hn 0
      (by have := P.hm; have := P.hn; omega)).length = P.l := by
    simp only [axis0Cells, List.length_map, List.length_attach, List.length_range]
    have := P.hl; have := P.hm; have := P.hn; omega
  have hr : ∃ k, P.m + P.n - 1 = k + 1 := ⟨P.m + P.n - 2, by omega⟩
  rcases hr with ⟨k, hk⟩
  refine ⟨((List.range k).map Nat.succ).attach.map
      (fun ⟨i, hi⟩ ↦ (axis0Cells P.l P.m P.n P.hl P.hm P.hn i
        (by have := List.mem_map.mp hi; rcases this with ⟨t, ht, rfl⟩
            have := List.mem_range.mp ht; omega)).map P.val), ?_, by simp [hlen]⟩
  apply List.ext_getElem
  · simp [HexPicture.lines, scanCellLines, dHBFA, axis0CellLines, hk]
  · intro idx h1 h2
    simp only [HexPicture.lines, scanCellLines, dHBFA, axis0CellLines, List.length_map,
      List.length_attach, List.length_range] at h1
    cases idx with
    | zero =>
      simp [HexPicture.lines, scanCellLines, dHBFA, axis0CellLines]
    | succ idx =>
      simp [HexPicture.lines, scanCellLines, dHBFA, axis0CellLines]

theorem lines_ne_nil {α : Type*} (d : ScanDir) (P : HexPicture α) : P.lines d ≠ [] := by
  simp [HexPicture.lines, scanCellLines_ne_nil]

theorem lines_mem_ne_nil {α : Type*} (d : ScanDir) (P : HexPicture α)
    {w : List α} (hw : w ∈ P.lines d) : w ≠ [] := by
  simp only [HexPicture.lines, List.mem_map] at hw
  rcases hw with ⟨line, hline, rfl⟩
  simp [scanCellLines_mem_ne_nil d P.l P.m P.n P.hl P.hm P.hn hline]

theorem scanReturning_ne_nil {α : Type*} (d : ScanDir) (P : HexPicture α) :
    scanReturning d P ≠ [] := by
  unfold scanReturning
  have hne := lines_ne_nil d P
  cases h : P.lines d with
  | nil => exact absurd h hne
  | cons w ws =>
    have hw : w ≠ [] := lines_mem_ne_nil d P (by simp [h])
    cases ws with
    | nil => simp [intercalateBorder, hw]
    | cons w' ws' => simp [intercalateBorder]

end

end Papers.arxiv_2508_07779
