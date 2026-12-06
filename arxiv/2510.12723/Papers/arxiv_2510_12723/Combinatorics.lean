module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditya Khanna, "Transition Matrices between
   Plethystic Bases of Polysymmetric Functions via Bijective Methods", arXiv:2510.12723v1,
   https://arxiv.org/abs/2510.12723. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import TauCeti.RepresentationTheory.Symmetric.ClassSize
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Sort
import Mathlib.Data.PNat.Basic

/-!
# Polycompositions, Types, and Multiplicative Weights

This module develops the combinatorial objects of Section 1.2, Section 1.4, and Section 3.4 of
`arXiv:2510.12723v1`: blocks (`PolyBlock`), polycompositions (`PolyComp n`), types (`PolyType n`),
sorting (`psort`), Adams scaling (`adams`), restricted families (`IsSquarefree`, `IsTypeP`,
`IsTypeE`, `IsTypeH`, `IsDyadic`, `IsDyadicPrime`, `IsDyadicStar`), last-block size `lastSize`,
composition/polycomposition weights `compProdZ` ($Z_\alpha$) and `polyCompProdZ` ($Z_\delta$), and
the tensor centralizer weight `zTensor` ($z_\tau^\otimes$).

## Main declarations

- `Papers.arxiv_2510_12723.PolyBlock`: a block $d^r$ of degree $d \ge 1$ and multiplicity
  $r \ge 1$.
- `Papers.arxiv_2510_12723.PolyComp`: polycompositions of $n$ ($\mathrm{PCom}(n)$).
- `Papers.arxiv_2510_12723.PolyType`: types (polypartitions) of $n$ ($\mathrm{Typ}(n)$).
- `Papers.arxiv_2510_12723.psort`: sorting each multiplicity layer weakly decreasingly.
- `Papers.arxiv_2510_12723.compProdZ`, `Papers.arxiv_2510_12723.polyCompProdZ`,
  `Papers.arxiv_2510_12723.zTensor`: multiplicative weights $Z_\alpha$, $Z_\delta$,
  $z_\tau^\otimes$.

## Source correspondence

Source file: `psymTM_draft7.tex`:
- Section 1.2 (lines 208-221): `PolyBlock`, `PolyComp`, `PolyType`, `psort`, `PolyComp.adams`,
  `PolyComp.layer`, `PolyComp.lastSize`.
- Section 1.4 (lines 266-294): `PolyComp.IsSquarefree`, `PolyComp.IsTypeP`, `PolyComp.IsTypeE`,
  `PolyComp.IsTypeH`, `PolyComp.IsDyadic`, `PolyComp.IsDyadicPrime`, `PolyComp.IsDyadicStar`,
  `PolyComp.lastSize`, `zTensor`.
- Section 3.4 (lines 666-695): `compProdZ`, `polyCompProdZ`.
-/

public section

namespace Papers.arxiv_2510_12723

open Finset

/-! ### Blocks -/

/-- A block $d^r$ consisting of a positive degree `deg` and a positive multiplicity `mult`. -/
@[ext]
structure PolyBlock where
  /-- Degree of the block. -/
  deg : ℕ+
  /-- Multiplicity of the block. -/
  mult : ℕ+
  deriving DecidableEq

namespace PolyBlock

/-- Weighted size `deg * mult` of a block $d^r$. -/
@[expose] def size (b : PolyBlock) : ℕ := (b.deg : ℕ) * (b.mult : ℕ)

theorem size_def (b : PolyBlock) : b.size = (b.deg : ℕ) * (b.mult : ℕ) := rfl

/-- Weighted size of a block is strictly positive. -/
@[simp]
theorem size_pos (b : PolyBlock) : 0 < b.size :=
  Nat.mul_pos b.deg.pos b.mult.pos

/-- Total order on `PolyBlock` sorting by multiplicity increasing and degree decreasing. -/
instance instLinearOrder : LinearOrder PolyBlock where
  le a b := a.mult < b.mult ∨ (a.mult = b.mult ∧ b.deg ≤ a.deg)
  le_refl a := Or.inr ⟨rfl, le_rfl⟩
  le_trans a b c hab hbc := by
    rcases hab with h1 | ⟨h1e, h1d⟩ <;> rcases hbc with h2 | ⟨h2e, h2d⟩
    · exact Or.inl (lt_trans h1 h2)
    · exact Or.inl (h2e ▸ h1)
    · exact Or.inl (h1e ▸ h2)
    · exact Or.inr ⟨h1e.trans h2e, le_trans h2d h1d⟩
  le_antisymm a b hab hba := by
    rcases hab with h1 | ⟨h1e, h1d⟩ <;> rcases hba with h2 | ⟨h2e, h2d⟩
    · exact absurd (lt_trans h1 h2) (lt_irrefl _)
    · exact absurd h1 (h2e ▸ lt_irrefl _)
    · exact absurd h2 (h1e ▸ lt_irrefl _)
    · exact PolyBlock.ext (le_antisymm h2d h1d) h1e
  le_total a b := by
    rcases lt_trichotomy a.mult b.mult with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases le_total a.deg b.deg with hd | hd
      · exact Or.inr (Or.inr ⟨h.symm, hd⟩)
      · exact Or.inl (Or.inr ⟨h, hd⟩)
    · exact Or.inr (Or.inl h)
  toDecidableLE a b :=
    inferInstanceAs (Decidable (a.mult < b.mult ∨ (a.mult = b.mult ∧ b.deg ≤ a.deg)))

theorem mult_le_of_le {a b : PolyBlock} (h : a ≤ b) : a.mult ≤ b.mult := by
  rcases h with hlt | ⟨heq, _⟩
  · exact hlt.le
  · exact heq.le

end PolyBlock

/-! ### Polycompositions -/

/-- A polycomposition of `n` is a sequence of blocks `(d_1, r_1), ..., (d_k, r_k)` with weakly
increasing multiplicities `r_1 ≤ ... ≤ r_k` and total weighted size `∑ d_i r_i = n`. -/
@[ext]
structure PolyComp (n : ℕ) where
  /-- Blocks in weakly increasing multiplicity order. -/
  blocks : List PolyBlock
  /-- Multiplicities increase weakly along `blocks`. -/
  mult_sorted : (blocks.map PolyBlock.mult).Pairwise (· ≤ ·)
  /-- Sum of block sizes `deg * mult` equals `n`. -/
  sum_size : (blocks.map PolyBlock.size).sum = n
  deriving DecidableEq

namespace PolyComp

/-- The empty polycomposition of `0`. -/
@[expose] def empty : PolyComp 0 where
  blocks := []
  mult_sorted := List.Pairwise.nil
  sum_size := rfl

@[simp]
theorem empty_blocks : (empty).blocks = [] := rfl

instance : Unique (PolyComp 0) where
  default := empty
  uniq δ := by
    ext
    cases h : δ.blocks with
    | nil => rfl
    | cons b bs =>
      have hs := δ.sum_size
      rw [h, List.map_cons, List.sum_cons] at hs
      have hpos := b.size_pos
      omega

/-- A single-block polycomposition `d^r` of `d * r`. -/
@[expose] def single (d r : ℕ+) : PolyComp ((d : ℕ) * (r : ℕ)) where
  blocks := [⟨d, r⟩]
  mult_sorted := List.pairwise_singleton _ _
  sum_size := by simp [PolyBlock.size]

@[simp]
theorem single_blocks (d r : ℕ+) : (single d r).blocks = [⟨d, r⟩] := rfl

/-- Length `ℓ(δ)`: number of blocks in `δ`. -/
@[expose] def length {n : ℕ} (δ : PolyComp n) : ℕ := δ.blocks.length

theorem length_def {n : ℕ} (δ : PolyComp n) : δ.length = δ.blocks.length := rfl

@[simp]
theorem length_empty : (empty).length = 0 := rfl

@[simp]
theorem length_single (d r : ℕ+) : (single d r).length = 1 := rfl

/-- Cast a polycomposition across a size equality. -/
@[expose] def cast {m n : ℕ} (h : m = n) (δ : PolyComp m) : PolyComp n where
  blocks := δ.blocks
  mult_sorted := δ.mult_sorted
  sum_size := h ▸ δ.sum_size

@[simp]
theorem cast_blocks {m n : ℕ} (h : m = n) (δ : PolyComp m) : (δ.cast h).blocks = δ.blocks :=
  rfl

@[simp]
theorem cast_length {m n : ℕ} (h : m = n) (δ : PolyComp m) : (δ.cast h).length = δ.length :=
  rfl

/-- Concatenate two polycompositions when all blocks in `δ₁` have multiplicity at most those in
`δ₂`. -/
@[expose] def append {m n : ℕ} (δ₁ : PolyComp m) (δ₂ : PolyComp n)
    (hle : ∀ a ∈ δ₁.blocks, ∀ b ∈ δ₂.blocks, a.mult ≤ b.mult) : PolyComp (m + n) where
  blocks := δ₁.blocks ++ δ₂.blocks
  mult_sorted := by
    rw [List.map_append, List.pairwise_append]
    refine ⟨δ₁.mult_sorted, δ₂.mult_sorted, ?_⟩
    rintro r₁ hr₁ r₂ hr₂
    rw [List.mem_map] at hr₁ hr₂
    rcases hr₁ with ⟨a, ha, rfl⟩
    rcases hr₂ with ⟨b, hb, rfl⟩
    exact hle a ha b hb
  sum_size := by rw [List.map_append, List.sum_append, δ₁.sum_size, δ₂.sum_size]

@[simp]
theorem append_blocks {m n : ℕ} (δ₁ : PolyComp m) (δ₂ : PolyComp n)
    (hle : ∀ a ∈ δ₁.blocks, ∀ b ∈ δ₂.blocks, a.mult ≤ b.mult) :
    (δ₁.append δ₂ hle).blocks = δ₁.blocks ++ δ₂.blocks := rfl

@[simp]
theorem append_length {m n : ℕ} (δ₁ : PolyComp m) (δ₂ : PolyComp n)
    (hle : ∀ a ∈ δ₁.blocks, ∀ b ∈ δ₂.blocks, a.mult ≤ b.mult) :
    (δ₁.append δ₂ hle).length = δ₁.length + δ₂.length :=
  List.length_append

/-- The list of degrees in multiplicity layer `r` (`δ|^r`). -/
@[expose] def layerList {n : ℕ} (δ : PolyComp n) (r : ℕ+) : List ℕ :=
  (δ.blocks.filter (·.mult == r)).map fun b ↦ (b.deg : ℕ)

theorem layerList_def {n : ℕ} (δ : PolyComp n) (r : ℕ+) :
    δ.layerList r = (δ.blocks.filter (·.mult == r)).map fun b ↦ (b.deg : ℕ) := rfl

/-- Sum of degrees in multiplicity layer `r` (`|δ|^r|`). -/
@[expose] def layerSum {n : ℕ} (δ : PolyComp n) (r : ℕ+) : ℕ :=
  (δ.layerList r).sum

theorem layerSum_def {n : ℕ} (δ : PolyComp n) (r : ℕ+) :
    δ.layerSum r = (δ.layerList r).sum := rfl

theorem layerList_pos {n : ℕ} (δ : PolyComp n) (r : ℕ+) {d : ℕ} (hd : d ∈ δ.layerList r) :
    0 < d := by
  simp only [layerList, List.mem_map, List.mem_filter, beq_iff_eq] at hd
  rcases hd with ⟨b, ⟨_, _⟩, rfl⟩
  exact b.deg.pos

/-- The composition `δ|^r` formed by the degrees of multiplicity `r`. -/
@[expose] def layer {n : ℕ} (δ : PolyComp n) (r : ℕ+) : Composition (δ.layerSum r) where
  blocks := δ.layerList r
  blocks_pos := δ.layerList_pos r
  blocks_sum := rfl

@[simp]
theorem layer_blocks {n : ℕ} (δ : PolyComp n) (r : ℕ+) :
    (δ.layer r).blocks = δ.layerList r :=
  rfl

theorem length_le_size {n : ℕ} (δ : PolyComp n) : δ.blocks.length ≤ n := by
  have hle : ∀ l : List PolyBlock, l.length ≤ (l.map PolyBlock.size).sum := by
    intro l
    induction l with
    | nil => simp
    | cons b bs ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      have := b.size_pos
      omega
  exact (hle δ.blocks).trans_eq δ.sum_size

theorem mem_blocks_mult_le {n : ℕ} (δ : PolyComp n) {b : PolyBlock} (hb : b ∈ δ.blocks) :
    (b.mult : ℕ) ≤ n := by
  have hle : b.size ≤ (δ.blocks.map PolyBlock.size).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem hb)
  rw [δ.sum_size] at hle
  exact le_trans (Nat.le_mul_of_pos_left _ b.deg.pos) hle

theorem mem_blocks_deg_le {n : ℕ} (δ : PolyComp n) {b : PolyBlock} (hb : b ∈ δ.blocks) :
    (b.deg : ℕ) ≤ n := by
  have hle : b.size ≤ (δ.blocks.map PolyBlock.size).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem hb)
  rw [δ.sum_size] at hle
  exact le_trans (Nat.le_mul_of_pos_right _ b.mult.pos) hle

/-- Decode a bounded length-indexed tuple of pairs into a list of blocks. -/
def codeOfTuple {n : ℕ} (p : Σ k : Fin (n + 1), Fin k.1 → (Fin n × Fin n)) :
    List PolyBlock :=
  List.ofFn fun i : Fin p.1.1 ↦
    ⟨⟨(p.2 i).1.1 + 1, Nat.succ_pos _⟩, ⟨(p.2 i).2.1 + 1, Nat.succ_pos _⟩⟩

theorem codeOfTuple_length {n : ℕ}
    (p : Σ k : Fin (n + 1), Fin k.1 → (Fin n × Fin n)) :
    (codeOfTuple p).length = p.1.1 :=
  List.length_ofFn

theorem mem_blocks_deg_sub_one_lt {n : ℕ} (δ : PolyComp n) (i : Fin δ.blocks.length) :
    (δ.blocks[i.1].deg : ℕ) - 1 < n := by
  have h1 : 0 < (δ.blocks[i.1].deg : ℕ) := δ.blocks[i.1].deg.pos
  have h2 : (δ.blocks[i.1].deg : ℕ) ≤ n := δ.mem_blocks_deg_le (List.getElem_mem i.isLt)
  omega

theorem mem_blocks_mult_sub_one_lt {n : ℕ} (δ : PolyComp n) (i : Fin δ.blocks.length) :
    (δ.blocks[i.1].mult : ℕ) - 1 < n := by
  have h1 : 0 < (δ.blocks[i.1].mult : ℕ) := δ.blocks[i.1].mult.pos
  have h2 : (δ.blocks[i.1].mult : ℕ) ≤ n := δ.mem_blocks_mult_le (List.getElem_mem i.isLt)
  omega

theorem codeOfTuple_encode_eq {n : ℕ} (δ : PolyComp n) :
    codeOfTuple ⟨⟨δ.blocks.length, Nat.lt_succ_of_le δ.length_le_size⟩,
      fun i ↦ ⟨⟨(δ.blocks[i.1].deg : ℕ) - 1, mem_blocks_deg_sub_one_lt δ i⟩,
        ⟨(δ.blocks[i.1].mult : ℕ) - 1, mem_blocks_mult_sub_one_lt δ i⟩⟩⟩ = δ.blocks := by
  apply List.ext_getElem
  · simp [codeOfTuple_length]
  · intro i _ _
    simp only [codeOfTuple, List.getElem_ofFn]
    apply PolyBlock.ext
    · exact PNat.eq (Nat.sub_add_cancel δ.blocks[i].deg.pos)
    · exact PNat.eq (Nat.sub_add_cancel δ.blocks[i].mult.pos)

/-- Equivalence realizing `PolyComp n` as a subtype of a finite type. -/
def codeEquiv (n : ℕ) :
    PolyComp n ≃ {p : Σ k : Fin (n + 1), Fin k.1 → (Fin n × Fin n) //
      ((codeOfTuple p).map PolyBlock.mult).Pairwise (· ≤ ·) ∧
        ((codeOfTuple p).map PolyBlock.size).sum = n} where
  toFun δ :=
    ⟨⟨⟨δ.blocks.length, Nat.lt_succ_of_le δ.length_le_size⟩,
      fun i ↦ ⟨⟨(δ.blocks[i.1].deg : ℕ) - 1, mem_blocks_deg_sub_one_lt δ i⟩,
        ⟨(δ.blocks[i.1].mult : ℕ) - 1, mem_blocks_mult_sub_one_lt δ i⟩⟩⟩,
      by
        rw [codeOfTuple_encode_eq]
        exact ⟨δ.mult_sorted, δ.sum_size⟩⟩
  invFun p := ⟨codeOfTuple p.1, p.2.1, p.2.2⟩
  left_inv δ := by
    ext1
    exact codeOfTuple_encode_eq δ
  right_inv p := by
    apply Subtype.ext
    refine Sigma.ext (Fin.ext (codeOfTuple_length p.1)) ?_
    refine Function.hfunext (congrArg Fin (codeOfTuple_length p.1)) fun i j hij ↦ ?_
    have hij_val : i.1 = j.1 := by
      simpa using (Fin.heq_ext_iff (codeOfTuple_length p.1)).mp hij
    apply heq_of_eq
    simp only [codeOfTuple, List.getElem_ofFn]
    apply Prod.ext <;> exact Fin.ext (by simp [hij_val])

instance instFintype (n : ℕ) : Fintype (PolyComp n) :=
  Fintype.ofEquiv _ (codeEquiv n).symm

theorem adams_sum_size_list (r : ℕ+) (l : List PolyBlock) :
    ((l.map fun b ↦ ⟨b.deg, r * b.mult⟩).map PolyBlock.size).sum =
      (r : ℕ) * (l.map PolyBlock.size).sum := by
  induction l with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons, List.sum_cons, ih, PolyBlock.size, PNat.mul_coe]
    ring

/-- Adams scaling `δ^r` multiplies every block multiplicity in `δ` by `r`. -/
@[expose] def adams {n : ℕ} (r : ℕ+) (δ : PolyComp n) : PolyComp ((r : ℕ) * n) where
  blocks := δ.blocks.map fun b ↦ ⟨b.deg, r * b.mult⟩
  mult_sorted := by
    rw [List.map_map]
    have hcomp :
        (PolyBlock.mult ∘ fun b ↦ (⟨b.deg, r * b.mult⟩ : PolyBlock)) =
          (r * ·) ∘ PolyBlock.mult := rfl
    rw [hcomp, ← List.map_map]
    exact δ.mult_sorted.map _ fun _ _ hab ↦ Nat.mul_le_mul_left (r : ℕ) hab
  sum_size := (adams_sum_size_list r δ.blocks).trans (congrArg _ δ.sum_size)

@[simp]
theorem adams_blocks {n : ℕ} (r : ℕ+) (δ : PolyComp n) :
    (δ.adams r).blocks = δ.blocks.map fun b ↦ ⟨b.deg, r * b.mult⟩ :=
  rfl

@[simp]
theorem adams_length {n : ℕ} (r : ℕ+) (δ : PolyComp n) :
    (δ.adams r).length = δ.length :=
  List.length_map _

/-- Last-block size `L(δ)` (`0` when `δ` is empty). -/
@[expose] def lastSize {n : ℕ} (δ : PolyComp n) : ℕ :=
  δ.blocks.getLast?.elim 0 PolyBlock.size

theorem lastSize_def {n : ℕ} (δ : PolyComp n) :
    δ.lastSize = δ.blocks.getLast?.elim 0 PolyBlock.size := rfl

@[simp]
theorem lastSize_empty : (empty).lastSize = 0 := rfl

@[simp]
theorem lastSize_single (d r : ℕ+) : (single d r).lastSize = (d : ℕ) * (r : ℕ) := rfl

theorem blocks_nonempty_of_pos {n : ℕ} (hn : 0 < n) (δ : PolyComp n) : δ.blocks ≠ [] := by
  intro h
  have hs := δ.sum_size
  rw [h, List.map_nil, List.sum_nil] at hs
  omega

theorem lastSize_pos {n : ℕ} (hn : 0 < n) (δ : PolyComp n) : 0 < δ.lastSize := by
  have hne := δ.blocks_nonempty_of_pos hn
  simp only [lastSize]
  rw [List.getLast?_eq_some_getLast hne]
  exact (δ.blocks.getLast hne).size_pos

theorem lastSize_eq_getLast {n : ℕ} (δ : PolyComp n) (hne : δ.blocks ≠ []) :
    δ.lastSize = (δ.blocks.getLast hne).size := by
  simp [lastSize, List.getLast?_eq_some_getLast hne]

/-! ### Restricted families of polycompositions -/

/-- `PCom_sqf(n)`: polycompositions whose blocks all have multiplicity `1`. -/
@[expose] def IsSquarefree {n : ℕ} (δ : PolyComp n) : Prop :=
  ∀ b ∈ δ.blocks, b.mult = 1

/-- `PCom_P(n)`: polycompositions of the form `α^1 β^2`. -/
@[expose] def IsTypeP {n : ℕ} (δ : PolyComp n) : Prop :=
  ∀ b ∈ δ.blocks, b.mult = 1 ∨ b.mult = 2

/-- `PCom_E(n)`: polycompositions of the form `α^1 (b)^2` with at most one block of multiplicity
`2`. -/
@[expose] def IsTypeE {n : ℕ} (δ : PolyComp n) : Prop :=
  δ.IsTypeP ∧ (δ.blocks.filter (·.mult == 2)).length ≤ 1

/-- `PCom_H(n)`: polycompositions of the form `(a)^1 β^2` with at most one block of multiplicity
`1`. -/
@[expose] def IsTypeH {n : ℕ} (δ : PolyComp n) : Prop :=
  δ.IsTypeP ∧ (δ.blocks.filter (·.mult == 1)).length ≤ 1

/-- `PCom_dya(n)`: dyadic polycompositions whose multiplicities are powers of `2`. -/
@[expose] def IsDyadic {n : ℕ} (δ : PolyComp n) : Prop :=
  ∀ b ∈ δ.blocks, ∃ k ≤ (b.mult : ℕ), (b.mult : ℕ) = 2 ^ k

/-- `PCom'_dya(n)`: dyadic polycompositions with at most one part in each multiplicity layer. -/
@[expose] def IsDyadicPrime {n : ℕ} (δ : PolyComp n) : Prop :=
  δ.IsDyadic ∧ ∀ b ∈ δ.blocks, (δ.layerList b.mult).length ≤ 1

/-- `PCom*_dya(n)`: nonempty polycompositions having a unique multiplicity that is a power of
`2`. -/
@[expose] def IsDyadicStar {n : ℕ} (δ : PolyComp n) : Prop :=
  δ.blocks ≠ [] ∧ ∃ k ≤ n, ∀ b ∈ δ.blocks, (b.mult : ℕ) = 2 ^ k

theorem isSquarefree_iff {n : ℕ} {δ : PolyComp n} :
    δ.IsSquarefree ↔ ∀ b ∈ δ.blocks, b.mult = 1 := Iff.rfl

theorem isTypeP_iff {n : ℕ} {δ : PolyComp n} :
    δ.IsTypeP ↔ ∀ b ∈ δ.blocks, b.mult = 1 ∨ b.mult = 2 := Iff.rfl

theorem isTypeE_iff {n : ℕ} {δ : PolyComp n} :
    δ.IsTypeE ↔ δ.IsTypeP ∧ (δ.blocks.filter (·.mult == 2)).length ≤ 1 := Iff.rfl

theorem isTypeH_iff {n : ℕ} {δ : PolyComp n} :
    δ.IsTypeH ↔ δ.IsTypeP ∧ (δ.blocks.filter (·.mult == 1)).length ≤ 1 := Iff.rfl

theorem isDyadic_iff {n : ℕ} {δ : PolyComp n} :
    δ.IsDyadic ↔ ∀ b ∈ δ.blocks, ∃ k ≤ (b.mult : ℕ), (b.mult : ℕ) = 2 ^ k := Iff.rfl

theorem isDyadicPrime_iff {n : ℕ} {δ : PolyComp n} :
    δ.IsDyadicPrime ↔ δ.IsDyadic ∧ ∀ b ∈ δ.blocks, (δ.layerList b.mult).length ≤ 1 := Iff.rfl

theorem isDyadicStar_iff {n : ℕ} {δ : PolyComp n} :
    δ.IsDyadicStar ↔ δ.blocks ≠ [] ∧ ∃ k ≤ n, ∀ b ∈ δ.blocks, (b.mult : ℕ) = 2 ^ k := Iff.rfl

instance instDecidablePredIsSquarefree (n : ℕ) : DecidablePred (IsSquarefree (n := n)) :=
  fun δ ↦ inferInstanceAs (Decidable (∀ b ∈ δ.blocks, b.mult = 1))

instance instDecidablePredIsTypeP (n : ℕ) : DecidablePred (IsTypeP (n := n)) :=
  fun δ ↦ inferInstanceAs (Decidable (∀ b ∈ δ.blocks, b.mult = 1 ∨ b.mult = 2))

instance instDecidablePredIsTypeE (n : ℕ) : DecidablePred (IsTypeE (n := n)) :=
  fun δ ↦ inferInstanceAs (Decidable (δ.IsTypeP ∧ (δ.blocks.filter (·.mult == 2)).length ≤ 1))

instance instDecidablePredIsTypeH (n : ℕ) : DecidablePred (IsTypeH (n := n)) :=
  fun δ ↦ inferInstanceAs (Decidable (δ.IsTypeP ∧ (δ.blocks.filter (·.mult == 1)).length ≤ 1))

instance instDecidablePredIsDyadic (n : ℕ) : DecidablePred (IsDyadic (n := n)) :=
  fun δ ↦ inferInstanceAs
    (Decidable (∀ b ∈ δ.blocks, ∃ k ≤ (b.mult : ℕ), (b.mult : ℕ) = 2 ^ k))

instance instDecidablePredIsDyadicPrime (n : ℕ) : DecidablePred (IsDyadicPrime (n := n)) :=
  fun δ ↦ inferInstanceAs
    (Decidable (δ.IsDyadic ∧ ∀ b ∈ δ.blocks, (δ.layerList b.mult).length ≤ 1))

instance instDecidablePredIsDyadicStar (n : ℕ) : DecidablePred (IsDyadicStar (n := n)) :=
  fun δ ↦ inferInstanceAs
    (Decidable (δ.blocks ≠ [] ∧ ∃ k ≤ n, ∀ b ∈ δ.blocks, (b.mult : ℕ) = 2 ^ k))

theorem isDyadic_iff_exists_pow {n : ℕ} {δ : PolyComp n} :
    δ.IsDyadic ↔ ∀ b ∈ δ.blocks, ∃ k : ℕ, (b.mult : ℕ) = 2 ^ k := by
  constructor
  · intro h b hb
    rcases h b hb with ⟨k, _, hk⟩
    exact ⟨k, hk⟩
  · intro h b hb
    rcases h b hb with ⟨k, hk⟩
    exact ⟨k, hk ▸ Nat.le_of_lt (Nat.lt_pow_self (by decide : 1 < 2)), hk⟩

theorem isDyadicPrime_iff_forall_layer {n : ℕ} {δ : PolyComp n} :
    δ.IsDyadicPrime ↔ δ.IsDyadic ∧ ∀ r : ℕ+, (δ.layerList r).length ≤ 1 := by
  constructor
  · rintro ⟨hdya, hlen⟩
    refine ⟨hdya, fun r ↦ ?_⟩
    by_cases hr : ∃ b ∈ δ.blocks, b.mult = r
    · rcases hr with ⟨b, hb, rfl⟩
      exact hlen b hb
    · have hnil : δ.layerList r = [] := by
        simp only [layerList, List.map_eq_nil_iff, List.filter_eq_nil_iff, beq_iff_eq]
        intro b hb hbm
        exact hr ⟨b, hb, hbm⟩
      simp [hnil]
  · rintro ⟨hdya, hlen⟩
    exact ⟨hdya, fun b _ ↦ hlen b.mult⟩

theorem isDyadicStar_iff_exists_pow {n : ℕ} {δ : PolyComp n} :
    δ.IsDyadicStar ↔ δ.blocks ≠ [] ∧ ∃ k : ℕ, ∀ b ∈ δ.blocks, (b.mult : ℕ) = 2 ^ k := by
  constructor
  · rintro ⟨hne, k, _, hk⟩
    exact ⟨hne, k, hk⟩
  · rintro ⟨hne, k, hk⟩
    refine ⟨hne, k, ?_, hk⟩
    rcases List.exists_mem_of_ne_nil _ hne with ⟨b, hb⟩
    have hklt : k < 2 ^ k := Nat.lt_pow_self (by decide : 1 < 2)
    have hkeq : (b.mult : ℕ) = 2 ^ k := hk b hb
    have hble : (b.mult : ℕ) ≤ n := δ.mem_blocks_mult_le hb
    omega

theorem IsSquarefree.isTypeP {n : ℕ} {δ : PolyComp n} (h : δ.IsSquarefree) : δ.IsTypeP :=
  fun b hb ↦ Or.inl (h b hb)

theorem IsSquarefree.isDyadic {n : ℕ} {δ : PolyComp n} (h : δ.IsSquarefree) : δ.IsDyadic :=
  fun b hb ↦ ⟨0, Nat.zero_le _, by simp [h b hb]⟩

theorem IsTypeP.isDyadic {n : ℕ} {δ : PolyComp n} (h : δ.IsTypeP) : δ.IsDyadic := by
  intro b hb
  rcases h b hb with h1 | h2
  · exact ⟨0, Nat.zero_le _, by simp [h1]⟩
  · exact ⟨1, by simp [h2], by simp [h2]⟩

theorem IsTypeE.isTypeP {n : ℕ} {δ : PolyComp n} (h : δ.IsTypeE) : δ.IsTypeP := h.1
theorem IsTypeH.isTypeP {n : ℕ} {δ : PolyComp n} (h : δ.IsTypeH) : δ.IsTypeP := h.1
theorem IsDyadicPrime.isDyadic {n : ℕ} {δ : PolyComp n} (h : δ.IsDyadicPrime) : δ.IsDyadic := h.1

theorem IsDyadicStar.isDyadic {n : ℕ} {δ : PolyComp n} (h : δ.IsDyadicStar) : δ.IsDyadic := by
  rw [isDyadic_iff_exists_pow]
  rcases isDyadicStar_iff_exists_pow.mp h with ⟨_, k, hk⟩
  exact fun b hb ↦ ⟨k, hk b hb⟩

/-- Embed a composition `α` as the square-free polycomposition `α^1`. -/
@[expose] def ofComposition {n : ℕ} (α : Composition n) : PolyComp n where
  blocks := α.blocks.pmap (fun d hd ↦ ⟨⟨d, hd⟩, 1⟩) (fun _ h ↦ α.blocks_pos h)
  mult_sorted := by
    have hmap :
        (α.blocks.pmap (fun d hd ↦ (⟨⟨d, hd⟩, 1⟩ : PolyBlock))
          (fun _ h ↦ α.blocks_pos h)).map PolyBlock.mult =
          List.replicate α.blocks.length 1 := by
      apply List.ext_getElem <;> simp
    rw [hmap]
    exact List.pairwise_replicate.mpr (Or.inr le_rfl)
  sum_size := by
    have hmap :
        (α.blocks.pmap (fun d hd ↦ (⟨⟨d, hd⟩, 1⟩ : PolyBlock))
          (fun _ h ↦ α.blocks_pos h)).map PolyBlock.size = α.blocks := by
      apply List.ext_getElem <;> simp [PolyBlock.size]
    rw [hmap]
    exact α.blocks_sum

theorem ofComposition_blocks {n : ℕ} (α : Composition n) :
    (ofComposition α).blocks =
      α.blocks.pmap (fun d hd ↦ ⟨⟨d, hd⟩, 1⟩) (fun _ h ↦ α.blocks_pos h) := rfl

@[simp]
theorem ofComposition_length {n : ℕ} (α : Composition n) :
    (ofComposition α).length = α.length := by
  simp [length, ofComposition, Composition.length]

theorem ofComposition_isSquarefree {n : ℕ} (α : Composition n) :
    (ofComposition α).IsSquarefree := by
  intro b hb
  simp only [ofComposition, List.mem_pmap] at hb
  rcases hb with ⟨_, _, _, rfl⟩
  rfl

@[simp]
theorem ofComposition_layerList_one {n : ℕ} (α : Composition n) :
    (ofComposition α).layerList 1 = α.blocks := by
  have hflt :
      (ofComposition α).blocks.filter (·.mult == 1) = (ofComposition α).blocks := by
    rw [List.filter_eq_self]
    intro b hb
    simp [ofComposition_isSquarefree α b hb]
  rw [layerList, hflt]
  apply List.ext_getElem <;> simp [ofComposition]

@[simp]
theorem ofComposition_layerSum_one {n : ℕ} (α : Composition n) :
    (ofComposition α).layerSum 1 = n := by
  simp [layerSum]

/-- Equivalence between `Composition n` and square-free polycompositions of `n`. -/
@[expose]
def squarefreeEquiv (n : ℕ) : Composition n ≃ {δ : PolyComp n // δ.IsSquarefree} where
  toFun α := ⟨ofComposition α, ofComposition_isSquarefree α⟩
  invFun δ :=
    { blocks := δ.1.blocks.map fun b ↦ (b.deg : ℕ)
      blocks_pos := by
        intro d hd
        rw [List.mem_map] at hd
        rcases hd with ⟨b, _, rfl⟩
        exact b.deg.pos
      blocks_sum := by
        have hmap :
            (δ.1.blocks.map fun b ↦ (b.deg : ℕ)) = δ.1.blocks.map PolyBlock.size := by
          apply List.ext_getElem
          · simp
          · intro i hi1 _
            have hi : i < δ.1.blocks.length := by simpa using hi1
            have hm := δ.2 δ.1.blocks[i] (List.getElem_mem hi)
            simp [PolyBlock.size, hm]
        rw [hmap]
        exact δ.1.sum_size }
  left_inv α := by
    ext1
    apply List.ext_getElem <;> simp [ofComposition]
  right_inv δ := by
    ext1; ext1
    apply List.ext_getElem
    · simp [ofComposition]
    · intro i _ hi2
      have hm := δ.2 δ.1.blocks[i] (List.getElem_mem hi2)
      apply PolyBlock.ext
      · apply PNat.eq; simp [ofComposition]
      · apply PNat.eq; simp [ofComposition, hm]

private theorem pow_sum_deg_eq (c : ℕ) (l : List PolyBlock)
    (h : ∀ b ∈ l, (b.mult : ℕ) = c) :
    c * (l.map fun b ↦ (b.deg : ℕ)).sum = (l.map PolyBlock.size).sum := by
  induction l with
  | nil => simp
  | cons b bs ih =>
    have hb := h b (by simp)
    have hbs := ih fun x hx ↦ h x (by simp [hx])
    simp only [List.map_cons, List.sum_cons, PolyBlock.size, hb]
    rw [Nat.mul_add, hbs]
    ring

theorem isDyadicStar_iff_exists_adams {n : ℕ} (hn : 0 < n) (δ : PolyComp n) :
    δ.IsDyadicStar ↔
      ∃ r : ℕ+, (∃ k : ℕ, (r : ℕ) = 2 ^ k) ∧ ∃ m : ℕ, ∃ h : (r : ℕ) * m = n,
        ∃ α : Composition m, δ = ((ofComposition α).adams r).cast h := by
  constructor
  · intro h
    rcases isDyadicStar_iff_exists_pow.mp h with ⟨_, k, hk⟩
    let r : ℕ+ := ⟨2 ^ k, Nat.two_pow_pos k⟩
    refine ⟨r, ⟨k, rfl⟩, (δ.blocks.map fun b ↦ (b.deg : ℕ)).sum, ?_, ?_, ?_⟩
    · exact (pow_sum_deg_eq (r : ℕ) δ.blocks hk).trans δ.sum_size
    · exact
        { blocks := δ.blocks.map fun b ↦ (b.deg : ℕ)
          blocks_pos := by
            intro d hd
            rw [List.mem_map] at hd
            rcases hd with ⟨b, _, rfl⟩
            exact b.deg.pos
          blocks_sum := rfl }
    · ext1
      rw [cast_blocks, adams_blocks]
      apply List.ext_getElem
      · simp [ofComposition]
      · intro i hi1 _
        have hi : i < δ.blocks.length := by simpa using hi1
        have hm : (δ.blocks[i].mult : ℕ) = (r : ℕ) := hk δ.blocks[i] (List.getElem_mem hi)
        apply PolyBlock.ext
        · apply PNat.eq; simp [ofComposition]
        · apply PNat.eq; simp [ofComposition, hm]
  · rintro ⟨r, ⟨k, hr⟩, m, hm, α, rfl⟩
    refine isDyadicStar_iff_exists_pow.mpr ⟨blocks_nonempty_of_pos hn _, k, fun b hb ↦ ?_⟩
    rw [cast_blocks, adams_blocks, List.mem_map] at hb
    rcases hb with ⟨b', hb', rfl⟩
    have hb1 : b'.mult = 1 := ofComposition_isSquarefree α b' hb'
    simp [hb1, hr]

end PolyComp

/-! ### Types (Polypartitions) and Sorting -/

/-- A type (polypartition) of `n` is a polycomposition whose degrees in each multiplicity layer
are weakly decreasing. Equivalently, `blocks` is sorted under `PolyBlock.instLinearOrder`. -/
@[ext]
structure PolyType (n : ℕ) where
  /-- Underlying polycomposition with weakly decreasing degrees per multiplicity layer. -/
  toPolyComp : PolyComp n
  /-- Blocks are ordered by increasing multiplicity and decreasing degree. -/
  sorted : toPolyComp.blocks.Pairwise (· ≤ ·)
  deriving DecidableEq

namespace PolyType

/-- Equivalence between `PolyType n` and sorted polycompositions of `n`. -/
def equivSubtype (n : ℕ) : PolyType n ≃ {δ : PolyComp n // δ.blocks.Pairwise (· ≤ ·)} where
  toFun τ := ⟨τ.toPolyComp, τ.sorted⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintype (n : ℕ) : Fintype (PolyType n) :=
  Fintype.ofEquiv _ (equivSubtype n).symm

/-- The empty type of `0`. -/
@[expose] def empty : PolyType 0 where
  toPolyComp := PolyComp.empty
  sorted := List.Pairwise.nil

@[simp]
theorem empty_toPolyComp : (empty).toPolyComp = PolyComp.empty := rfl

instance : Unique (PolyType 0) where
  default := empty
  uniq τ := by
    ext1
    exact Unique.uniq _ τ.toPolyComp

/-- The partition `τ|^r` of degrees in multiplicity layer `r`. -/
@[expose] def layerPartition {n : ℕ} (τ : PolyType n) (r : ℕ+) :
    Nat.Partition (τ.toPolyComp.layerSum r) :=
  Nat.Partition.ofComposition _ (τ.toPolyComp.layer r)

theorem layerPartition_def {n : ℕ} (τ : PolyType n) (r : ℕ+) :
    τ.layerPartition r = Nat.Partition.ofComposition _ (τ.toPolyComp.layer r) := rfl

theorem layerPartition_parts {n : ℕ} (τ : PolyType n) (r : ℕ+) :
    (τ.layerPartition r).parts = (τ.toPolyComp.layerList r : Multiset ℕ) := rfl

theorem blocks_eq_of_perm {n : ℕ} {τ₁ τ₂ : PolyType n}
    (h : τ₁.toPolyComp.blocks.Perm τ₂.toPolyComp.blocks) : τ₁ = τ₂ := by
  ext1; ext1
  exact h.eq_of_pairwise' τ₁.sorted τ₂.sorted

end PolyType

/-- Sort each multiplicity layer of a polycomposition `δ` in weakly decreasing order (`psort(δ)`).
-/
@[expose] def psort {n : ℕ} (δ : PolyComp n) : PolyType n where
  toPolyComp :=
    { blocks := δ.blocks.mergeSort (· ≤ ·)
      mult_sorted := by
        rw [List.pairwise_map]
        exact (δ.blocks.sortedLE_mergeSort).pairwise.imp fun h ↦ PolyBlock.mult_le_of_le h
      sum_size := by
        have hp : (δ.blocks.mergeSort (· ≤ ·)).Perm δ.blocks :=
          List.mergeSort_perm δ.blocks (· ≤ ·)
        exact (hp.map PolyBlock.size).sum_eq.trans δ.sum_size }
  sorted := (δ.blocks.sortedLE_mergeSort).pairwise

theorem psort_perm {n : ℕ} (δ : PolyComp n) : (psort δ).toPolyComp.blocks.Perm δ.blocks :=
  List.mergeSort_perm δ.blocks (· ≤ ·)

@[simp]
theorem psort_length {n : ℕ} (δ : PolyComp n) : (psort δ).toPolyComp.length = δ.length :=
  (psort_perm δ).length_eq

theorem psort_eq_iff_perm {n : ℕ} {δ₁ δ₂ : PolyComp n} :
    psort δ₁ = psort δ₂ ↔ δ₁.blocks.Perm δ₂.blocks := by
  constructor
  · intro h
    have hb : (psort δ₁).toPolyComp.blocks = (psort δ₂).toPolyComp.blocks := by rw [h]
    exact (psort_perm δ₁).symm.trans (hb ▸ psort_perm δ₂)
  · intro h
    exact PolyType.blocks_eq_of_perm ((psort_perm δ₁).trans (h.trans (psort_perm δ₂).symm))

@[simp]
theorem psort_toPolyComp_eq_self {n : ℕ} (τ : PolyType n) : psort τ.toPolyComp = τ :=
  PolyType.blocks_eq_of_perm (psort_perm τ.toPolyComp)

theorem psort_layerSum {n : ℕ} (δ : PolyComp n) (r : ℕ+) :
    (psort δ).toPolyComp.layerSum r = δ.layerSum r := by
  simp only [PolyComp.layerSum, PolyComp.layerList]
  exact (((psort_perm δ).filter _).map _).sum_eq

theorem psort_layer_parts {n : ℕ} (δ : PolyComp n) (r : ℕ+) :
    ((psort δ).layerPartition r).parts = (Nat.Partition.ofComposition _ (δ.layer r)).parts := by
  simp only [PolyType.layerPartition, Nat.Partition.ofComposition_parts, PolyComp.layer_blocks,
    PolyComp.layerList, Multiset.coe_eq_coe]
  exact ((psort_perm δ).filter _).map _

@[simp]
theorem psort_isSquarefree_iff {n : ℕ} (δ : PolyComp n) :
    (psort δ).toPolyComp.IsSquarefree ↔ δ.IsSquarefree := by
  simp only [PolyComp.IsSquarefree]
  exact ⟨fun h b hb ↦ h b ((psort_perm δ).symm.subset hb),
    fun h b hb ↦ h b ((psort_perm δ).subset hb)⟩

@[simp]
theorem psort_isTypeP_iff {n : ℕ} (δ : PolyComp n) :
    (psort δ).toPolyComp.IsTypeP ↔ δ.IsTypeP := by
  simp only [PolyComp.IsTypeP]
  exact ⟨fun h b hb ↦ h b ((psort_perm δ).symm.subset hb),
    fun h b hb ↦ h b ((psort_perm δ).subset hb)⟩

@[simp]
theorem psort_isTypeE_iff {n : ℕ} (δ : PolyComp n) :
    (psort δ).toPolyComp.IsTypeE ↔ δ.IsTypeE := by
  simp only [PolyComp.IsTypeE, psort_isTypeP_iff, ((psort_perm δ).filter _).length_eq]

@[simp]
theorem psort_isTypeH_iff {n : ℕ} (δ : PolyComp n) :
    (psort δ).toPolyComp.IsTypeH ↔ δ.IsTypeH := by
  simp only [PolyComp.IsTypeH, psort_isTypeP_iff, ((psort_perm δ).filter _).length_eq]

@[simp]
theorem psort_isDyadic_iff {n : ℕ} (δ : PolyComp n) :
    (psort δ).toPolyComp.IsDyadic ↔ δ.IsDyadic := by
  simp only [PolyComp.IsDyadic]
  exact ⟨fun h b hb ↦ h b ((psort_perm δ).symm.subset hb),
    fun h b hb ↦ h b ((psort_perm δ).subset hb)⟩

@[simp]
theorem psort_isDyadicPrime_iff {n : ℕ} (δ : PolyComp n) :
    (psort δ).toPolyComp.IsDyadicPrime ↔ δ.IsDyadicPrime := by
  simp only [PolyComp.isDyadicPrime_iff_forall_layer, psort_isDyadic_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun r ↦ ?_
  simp only [PolyComp.layerList, List.length_map, ((psort_perm δ).filter _).length_eq]

@[simp]
theorem psort_isDyadicStar_iff {n : ℕ} (δ : PolyComp n) :
    (psort δ).toPolyComp.IsDyadicStar ↔ δ.IsDyadicStar := by
  simp only [PolyComp.isDyadicStar_iff_exists_pow]
  refine and_congr ?_ ?_
  · rw [← List.length_pos_iff_ne_nil, ← List.length_pos_iff_ne_nil, (psort_perm δ).length_eq]
  · exact exists_congr fun k ↦
      ⟨fun h b hb ↦ h b ((psort_perm δ).symm.subset hb),
       fun h b hb ↦ h b ((psort_perm δ).subset hb)⟩

/-! ### Multiplicative Weights: $Z_\alpha$, $Z_\delta$, and $z_\tau^\otimes$ -/

/-- Prefix-sum product `Z_α = α_1 (α_1 + α_2) ⋯ (α_1 + ⋯ + α_l)` of a composition `α` (`1` for
the empty composition). -/
@[expose] def compProdZ {n : ℕ} (α : Composition n) : ℕ :=
  ∏ i : Fin α.length, (α.blocks.take (i.1 + 1)).sum

theorem compProdZ_def {n : ℕ} (α : Composition n) :
    compProdZ α = ∏ i : Fin α.length, (α.blocks.take (i.1 + 1)).sum := rfl

private def listPrefixProd (acc : ℕ) : List ℕ → ℕ
  | [] => 1
  | x :: xs => (acc + x) * listPrefixProd (acc + x) xs

private theorem listPrefixProd_pos (acc : ℕ) (l : List ℕ) (hl : ∀ x ∈ l, 0 < x) :
    0 < listPrefixProd acc l := by
  induction l generalizing acc with
  | nil => simp [listPrefixProd]
  | cons x xs ih =>
    simp only [listPrefixProd]
    exact Nat.mul_pos (Nat.add_pos_right acc (hl x (by simp)))
      (ih (acc + x) fun y hy ↦ hl y (by simp [hy]))

private theorem listPrefixProd_eq_prod_take (acc : ℕ) (l : List ℕ) :
    listPrefixProd acc l = ∏ i : Fin l.length, (acc + ((l.take (i.1 + 1)).sum)) := by
  induction l generalizing acc with
  | nil => simp [listPrefixProd]
  | cons x xs ih =>
    simp only [listPrefixProd, List.length_cons, Fin.prod_univ_succ, Fin.val_zero,
      Fin.val_succ, List.take_succ_cons, List.take_zero, List.sum_nil, List.sum_cons,
      Nat.add_zero]
    congr 1
    rw [ih (acc + x)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    ring

private theorem compProdZ_eq_listPrefixProd {n : ℕ} (α : Composition n) :
    compProdZ α = listPrefixProd 0 α.blocks := by
  simp [compProdZ, Composition.length, listPrefixProd_eq_prod_take]

theorem compProdZ_congr {m n : ℕ} {α : Composition m} {β : Composition n}
    (h : α.blocks = β.blocks) : compProdZ α = compProdZ β := by
  rw [compProdZ_eq_listPrefixProd, compProdZ_eq_listPrefixProd, h]

@[simp]
theorem compProdZ_pos {n : ℕ} (α : Composition n) : 0 < compProdZ α := by
  rw [compProdZ_eq_listPrefixProd]
  exact listPrefixProd_pos 0 α.blocks fun _ h ↦ α.blocks_pos h

@[simp]
theorem compProdZ_zero (α : Composition 0) : compProdZ α = 1 := by
  have h : α.length = 0 := by
    cases hb : α.blocks with
    | nil => simp [Composition.length, hb]
    | cons x xs =>
      have hs := α.blocks_sum
      have hx := α.blocks_pos (hb ▸ List.mem_cons_self)
      rw [hb, List.sum_cons] at hs
      omega
  simp [compProdZ, h]

@[simp]
theorem compProdZ_single (n : ℕ) (hn : 0 < n) :
    compProdZ (Composition.single n hn) = n := by
  rw [compProdZ_eq_listPrefixProd]
  simp [Composition.single, listPrefixProd]

/-- Multiplicative weight `Z_δ = ∏_r Z_{δ|^r}` over active multiplicity layers of `δ`. For
square-free `δ = α^1`, `Z_δ = Z_α`; for `δ = α^1 β^2`, `Z_δ = Z_α Z_β`. -/
@[expose] def polyCompProdZ {n : ℕ} (δ : PolyComp n) : ℕ :=
  ∏ r ∈ (δ.blocks.map PolyBlock.mult).toFinset, compProdZ (δ.layer r)

theorem polyCompProdZ_def {n : ℕ} (δ : PolyComp n) :
    polyCompProdZ δ = ∏ r ∈ (δ.blocks.map PolyBlock.mult).toFinset, compProdZ (δ.layer r) := rfl

@[simp]
theorem polyCompProdZ_pos {n : ℕ} (δ : PolyComp n) : 0 < polyCompProdZ δ :=
  Finset.prod_pos fun r _ ↦ compProdZ_pos (δ.layer r)

theorem polyCompProdZ_eq_prod_of_subset {n : ℕ} (δ : PolyComp n) {s : Finset ℕ+}
    (hs : (δ.blocks.map PolyBlock.mult).toFinset ⊆ s) :
    polyCompProdZ δ = ∏ r ∈ s, compProdZ (δ.layer r) := by
  refine Finset.prod_subset hs fun r _ hr ↦ ?_
  have hnil : δ.layerList r = [] := by
    simp only [PolyComp.layerList, List.map_eq_nil_iff, List.filter_eq_nil_iff, beq_iff_eq]
    intro b hb hbm
    exact hr (List.mem_toFinset.mpr (List.mem_map.mpr ⟨b, hb, hbm⟩))
  have hlen : (δ.layer r).length = 0 := by simp [Composition.length, hnil]
  simp [compProdZ, hlen]

@[simp]
theorem polyCompProdZ_ofComposition {n : ℕ} (α : Composition n) :
    polyCompProdZ (PolyComp.ofComposition α) = compProdZ α := by
  rw [polyCompProdZ_eq_prod_of_subset (s := {1})]
  · rw [Finset.prod_singleton]
    exact compProdZ_congr (PolyComp.ofComposition_layerList_one α)
  · intro r hr
    simp only [List.mem_toFinset, List.mem_map] at hr
    rcases hr with ⟨b, hb, rfl⟩
    simp [PolyComp.ofComposition_isSquarefree α b hb]

theorem polyCompProdZ_of_isSquarefree {n : ℕ} {δ : PolyComp n} (h : δ.IsSquarefree) :
    polyCompProdZ δ = compProdZ (δ.layer 1) := by
  rw [polyCompProdZ_eq_prod_of_subset (s := {1})]
  · simp
  · intro r hr
    simp only [List.mem_toFinset, List.mem_map] at hr
    rcases hr with ⟨b, hb, rfl⟩
    simp [h b hb]

/-- Tensor centralizer weight `z_τ^⊗ = ∏_{r ≥ 1} z_{τ|^r}` of a type `τ`. -/
@[expose] def zTensor {n : ℕ} (τ : PolyType n) : ℕ :=
  ∏ r ∈ (τ.toPolyComp.blocks.map PolyBlock.mult).toFinset, TauCeti.zPart (τ.layerPartition r)

theorem zTensor_def {n : ℕ} (τ : PolyType n) :
    zTensor τ = ∏ r ∈ (τ.toPolyComp.blocks.map PolyBlock.mult).toFinset,
      TauCeti.zPart (τ.layerPartition r) := rfl

@[simp]
theorem zTensor_pos {n : ℕ} (τ : PolyType n) : 0 < zTensor τ :=
  Finset.prod_pos fun r _ ↦ TauCeti.zPart_pos (τ.layerPartition r)

theorem zTensor_eq_prod_of_subset {n : ℕ} (τ : PolyType n) {s : Finset ℕ+}
    (hs : (τ.toPolyComp.blocks.map PolyBlock.mult).toFinset ⊆ s) :
    zTensor τ = ∏ r ∈ s, TauCeti.zPart (τ.layerPartition r) := by
  refine Finset.prod_subset hs fun r _ hr ↦ ?_
  have hnil : τ.toPolyComp.layerList r = [] := by
    simp only [PolyComp.layerList, List.map_eq_nil_iff, List.filter_eq_nil_iff, beq_iff_eq]
    intro b hb hbm
    exact hr (List.mem_toFinset.mpr (List.mem_map.mpr ⟨b, hb, hbm⟩))
  have hparts : (τ.layerPartition r).parts = 0 := by
    simp [PolyType.layerPartition, hnil]
  rw [TauCeti.zPart_def, hparts]
  simp

theorem zTensor_of_isSquarefree {n : ℕ} {τ : PolyType n} (h : τ.toPolyComp.IsSquarefree) :
    zTensor τ = TauCeti.zPart (τ.layerPartition 1) := by
  rw [zTensor_eq_prod_of_subset (s := {1})]
  · simp
  · intro r hr
    simp only [List.mem_toFinset, List.mem_map] at hr
    rcases hr with ⟨b, hb, rfl⟩
    simp [h b hb]

end Papers.arxiv_2510_12723
