module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Bergsträßer, Ryan Cotterell, Anthony
   W. Lin, "Transformers are Inherently Succinct", arXiv:2510.19315 (v3),
   https://arxiv.org/abs/2510.19315. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_19315.Defs
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith

/-!
# Constant-Size `2^n`-Bit Binary Counter Tiling Instance

This module constructs a fixed 15-tile Wang tile set `binaryCounterTiles` whose `2^n`-tiling
instance `binaryCounterTiling n` (for every `n > 0`) is solvable (`hasExpTiling_binaryCounter`)
and forces every valid `2^n`-tiling to have height at least `2^(2^n) + 1`
(`binaryCounter_height_ge`).

This provides the concrete `2^n`-tiling family used in the proof of Theorems 14 and 16
(`thm:ltl-succinct`, `thm:automata-succinct`) and Corollary 17 (RNN succinctness) of
`arXiv:2510.19315v3`, with constant tile-set size independent of `n`.
-/

public section

namespace Papers.arxiv_2510_19315

open Cslib

/-! ### The 15-Tile Binary Counter Palette -/

/-- Encoding of a bit as a vertical tile color: `false ↦ 1`, `true ↦ 2` (disjoint from `0`). -/
@[expose] def bitColor (b : Bool) : ℕ := if b then 2 else 1

/-- Encoding of a carry bit as a horizontal tile color: `false ↦ 3`, `true ↦ 4`. -/
@[expose] def carryColor (c : Bool) : ℕ := if c then 4 else 3

/-- The fixed 15 Wang tiles implementing a `2^n`-bit binary counter from `0` to `2^(2^n) - 1`. -/
@[expose] def binaryCounterTiles : List WangTile :=
  [ -- Row 0 (bottom wall `bottom = 0`, outputs all `bitColor false = 1`, horizontal color `1`)
    ⟨1, 0, 0, 1⟩, ⟨1, 0, 1, 1⟩, ⟨1, 0, 1, 0⟩,
    -- Top row (`top = 0`, reads all `bitColor true = 2`, horizontal color `2`)
    ⟨0, 2, 0, 2⟩, ⟨0, 2, 2, 2⟩, ⟨0, 2, 2, 0⟩,
    -- Increment row, leftmost column (`left = 0`, implicit carry-in `true`)
    ⟨2, 1, 0, 3⟩, ⟨1, 2, 0, 4⟩,
    -- Increment row, interior columns (`left, right ∈ {3, 4}`)
    ⟨1, 1, 3, 3⟩, ⟨2, 2, 3, 3⟩, ⟨2, 1, 4, 3⟩, ⟨1, 2, 4, 4⟩,
    -- Increment row, rightmost column (`right = 0`, carry-out must be `false`)
    ⟨1, 1, 3, 0⟩, ⟨2, 2, 3, 0⟩, ⟨2, 1, 4, 0⟩ ]

/-- Target top-right corner tile of `binaryCounterTiles`. -/
@[expose] def binaryCounterFinalTile : WangTile := ⟨0, 2, 2, 0⟩

/-- The target corner tile belongs to the 15-tile binary counter palette. -/
theorem binaryCounterFinalTile_mem_tiles : binaryCounterFinalTile ∈ binaryCounterTiles := by
  decide

/-- The `2^n`-tiling instance for the `2^n`-bit binary counter (`n > 0`). -/
@[expose, simps] def binaryCounterTiling (n : ℕ) : ExpTilingInstance where
  n := n
  tiles := binaryCounterTiles
  finalTile := binaryCounterFinalTile

/-! ### Bitwise Arithmetic Helpers for Incrementing by 1 -/

/-- Incoming carry at bit index `i` when computing `v + 1`: `true` iff all bits `< i` of `v`
are `true`. -/
private def incCarry (v i : ℕ) : Bool :=
  decide (∀ k < i, v.testBit k = true)

private theorem incCarry_zero (v : ℕ) : incCarry v 0 = true := by
  simp [incCarry]

private theorem incCarry_succ (v i : ℕ) :
    incCarry v (i + 1) = (incCarry v i && v.testBit i) := by
  rw [Bool.eq_iff_iff]
  simp only [incCarry, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨fun k hk ↦ h k (Nat.lt_succ_of_lt hk), h i (Nat.lt_succ_self i)⟩
  · rintro ⟨h1, h2⟩ k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact h1 k hlt
    · exact h2

private theorem testBit_succ_eq_xor (v i : ℕ) :
    (v + 1).testBit i = xor (v.testBit i) (incCarry v i) := by
  induction i generalizing v with
  | zero =>
    simp only [incCarry_zero, Bool.xor_true, Nat.testBit_zero]
    cases h : v % 2 == 1 <;> simp_all <;> omega
  | succ i ih =>
    rw [incCarry_succ]
    have hdiv : (v + 1) / 2 = v / 2 + (if v % 2 = 1 then 1 else 0) := by
      split_ifs <;> omega
    rw [Nat.testBit_succ, Nat.testBit_succ, hdiv]
    have h0 : v.testBit 0 = decide (v % 2 = 1) := by simp [Nat.testBit_zero]
    have hcarry_shift : incCarry v (i + 1) = (v.testBit 0 && incCarry (v / 2) i) := by
      rw [Bool.eq_iff_iff]
      simp only [incCarry, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · intro h
        refine ⟨h 0 (Nat.zero_lt_succ i), fun k hk ↦ ?_⟩
        rw [← Nat.testBit_succ]
        exact h (k + 1) (Nat.succ_lt_succ hk)
      · rintro ⟨hz, hrest⟩ k hk
        cases k with
        | zero => exact hz
        | succ k =>
          rw [Nat.testBit_succ]
          exact hrest k (Nat.lt_of_succ_lt_succ hk)
    rw [← incCarry_succ, hcarry_shift]
    by_cases hv : v % 2 = 1
    · have ht0 : v.testBit 0 = true := by simp [h0, hv]
      simp [hv, ht0, ih (v / 2)]
    · have ht0 : v.testBit 0 = false := by simp [h0, hv]
      simp [hv, ht0]

private theorem exists_testBit_false_of_lt_two_pow_sub_one {W v : ℕ} (hv : v < 2 ^ W - 1) :
    ∃ k < W, v.testBit k = false := by
  by_contra hall
  push Not at hall
  have htrue : ∀ k < W, v.testBit k = true := by
    intro k hk
    cases h : v.testBit k
    · exact absurd h (hall k hk)
    · rfl
  have hge : 2 ^ W - 1 ≤ v := by
    have hmod : v % 2 ^ W = 2 ^ W - 1 := by
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_mod_two_pow]
      by_cases hk : k < W
      · simp [hk, htrue k hk, Nat.testBit_two_pow_sub_one]
      · simp [hk, Nat.testBit_two_pow_sub_one]
    have := Nat.mod_le v (2 ^ W)
    omega
  omega

private theorem incCarry_eq_false_at_top {W v : ℕ} (hW : 0 < W) (hv : v < 2 ^ W - 1) :
    (incCarry v (W - 1) && v.testBit (W - 1)) = false := by
  rw [← incCarry_succ, show W - 1 + 1 = W by omega]
  simp only [incCarry, decide_eq_false_iff_not, not_forall]
  obtain ⟨k, hk, hfalse⟩ := exists_testBit_false_of_lt_two_pow_sub_one hv
  exact ⟨k, hk, by simp [hfalse]⟩

/-! ### Existence of a Valid Binary-Counter Tiling -/

/-- Tile placed at column `i : Fin W` and row `j : Fin (2 ^ W + 1)` of the canonical
binary-counter tiling (for `W ≥ 2`). -/
private def counterTileAt (W : ℕ) (i : Fin W) (j : Fin (2 ^ W + 1)) : WangTile :=
  if j.val = 0 then
    if i.val = 0 then ⟨1, 0, 0, 1⟩
    else if i.val + 1 = W then ⟨1, 0, 1, 0⟩
    else ⟨1, 0, 1, 1⟩
  else if j.val = 2 ^ W then
    if i.val = 0 then ⟨0, 2, 0, 2⟩
    else if i.val + 1 = W then ⟨0, 2, 2, 0⟩
    else ⟨0, 2, 2, 2⟩
  else
    let v := j.val - 1
    let b := v.testBit i.val
    let cIn := incCarry v i.val
    let bOut := xor b cIn
    let cOut := b && cIn
    if i.val = 0 then ⟨bitColor bOut, bitColor b, 0, carryColor cOut⟩
    else if i.val + 1 = W then ⟨bitColor bOut, bitColor b, carryColor cIn, 0⟩
    else ⟨bitColor bOut, bitColor b, carryColor cIn, carryColor cOut⟩

private theorem counterTileAt_mem {W : ℕ} (hW : 2 ≤ W) (i : Fin W) (j : Fin (2 ^ W + 1)) :
    counterTileAt W i j ∈ binaryCounterTiles := by
  unfold counterTileAt
  split_ifs with hj0 hi0 hiL hjT hi0' hiL' hi0'' hiL''
  · simp [binaryCounterTiles]
  · simp [binaryCounterTiles]
  · simp [binaryCounterTiles]
  · simp [binaryCounterTiles]
  · simp [binaryCounterTiles]
  · simp [binaryCounterTiles]
  · have hc : incCarry (j.val - 1) i.val = true := by rw [hi0'']; exact incCarry_zero _
    simp only [hc, Bool.xor_true, Bool.and_true]
    cases (j.val - 1).testBit i.val <;> simp [bitColor, carryColor, binaryCounterTiles]
  · have hv : j.val - 1 < 2 ^ W - 1 := by omega
    have hi_eq : i.val = W - 1 := by omega
    have hno : (incCarry (j.val - 1) i.val && (j.val - 1).testBit i.val) = false := by
      rw [hi_eq]; exact incCarry_eq_false_at_top (by omega) hv
    cases hb : (j.val - 1).testBit i.val <;> cases hc : incCarry (j.val - 1) i.val <;>
      simp_all [bitColor, carryColor, binaryCounterTiles]
  · cases hb : (j.val - 1).testBit i.val <;> cases hc : incCarry (j.val - 1) i.val <;>
      simp [hb, hc, bitColor, carryColor, binaryCounterTiles]

private theorem counterTileAt_top {W : ℕ} (i : Fin W) (j : Fin (2 ^ W + 1))
    (hj : j.val < 2 ^ W) :
    (counterTileAt W i j).top = bitColor (j.val.testBit i.val) := by
  unfold counterTileAt
  by_cases hj0 : j.val = 0
  · simp only [hj0, ↓reduceIte]
    split_ifs <;> simp [bitColor]
  · have hjT : j.val ≠ 2 ^ W := by omega
    simp only [hj0, hjT, ↓reduceIte]
    have hbit : xor ((j.val - 1).testBit i.val) (incCarry (j.val - 1) i.val) =
        j.val.testBit i.val := by
      rw [← testBit_succ_eq_xor, Nat.sub_add_cancel (by omega)]
    split_ifs <;> simp [hbit]

private theorem counterTileAt_bottom {W : ℕ} (i : Fin W) (j : Fin (2 ^ W + 1))
    (hj : 0 < j.val) :
    (counterTileAt W i j).bottom = bitColor ((j.val - 1).testBit i.val) := by
  unfold counterTileAt
  have hj0 : j.val ≠ 0 := by omega
  simp only [hj0, ↓reduceIte]
  by_cases hjT : j.val = 2 ^ W
  · simp only [hjT, ↓reduceIte]
    have h1 : (2 ^ W - 1).testBit i.val = true := by
      rw [Nat.testBit_two_pow_sub_one]
      exact decide_eq_true i.isLt
    split_ifs <;> simp [bitColor, h1]
  · simp only [hjT, ↓reduceIte]
    split_ifs <;> rfl

/-- **Existence of a strict binary-counter tiling**: for every `n > 0`, `binaryCounterTiling n`
admits a valid `2^n`-tiling of height `2^(2^n) + 1` whose interior horizontal colors are all
non-zero. -/
theorem binaryCounter_exists_strict {n : ℕ} (hn : 0 < n) :
    ∃ (m : ℕ) (hm : 0 < m) (R : WangTile.Rectangle binaryCounterTiles (2 ^ n) m),
      R.tile ⟨2 ^ n - 1, Nat.sub_lt (Nat.two_pow_pos n) Nat.one_pos⟩
        ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ = binaryCounterFinalTile ∧
      (∀ i : Fin (2 ^ n),
        (R.tile i ⟨0, hm⟩).bottom = 0 ∧
        (R.tile i ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩).top = 0) ∧
      (∀ j : Fin m,
        (R.tile ⟨0, Nat.two_pow_pos n⟩ j).left = 0 ∧
        (R.tile ⟨2 ^ n - 1, Nat.sub_lt (Nat.two_pow_pos n) Nat.one_pos⟩ j).right = 0) ∧
      (∀ (i : Fin (2 ^ n)) (j : Fin m), i.val + 1 < 2 ^ n → (R.tile i j).right ≠ 0) := by
  set W := 2 ^ n
  have hW2 : 2 ≤ W := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  let R : WangTile.Rectangle binaryCounterTiles W (2 ^ W + 1) :=
    { tile := counterTileAt W
      mem := fun i j ↦ counterTileAt_mem hW2 i j
      horizontal := fun i j hi ↦ by
        have hi_ne_last : i.val + 1 ≠ W := by omega
        have hisucc_ne0 : i.val + 1 ≠ 0 := by omega
        unfold counterTileAt
        by_cases hj0 : j.val = 0
        · simp only [hj0, ↓reduceIte, hi_ne_last, hisucc_ne0]
          split_ifs <;> rfl
        · by_cases hjT : j.val = 2 ^ W
          · simp only [hjT, ↓reduceIte, hi_ne_last, hisucc_ne0]
            split_ifs <;> rfl
          · simp only [hj0, hjT, ↓reduceIte, hi_ne_last, hisucc_ne0]
            have hcarry : incCarry (j.val - 1) (i.val + 1) =
                ((j.val - 1).testBit i.val && incCarry (j.val - 1) i.val) := by
              rw [incCarry_succ, Bool.and_comm]
            split_ifs <;> simp [hcarry]
      vertical := fun i j hj ↦ by
        rw [counterTileAt_top i j (by omega),
          counterTileAt_bottom i ⟨j.val + 1, hj⟩ (Nat.succ_pos _)]
        simp }
  refine ⟨2 ^ W + 1, Nat.succ_pos _, R, ?_, ?_, ?_, ?_⟩
  · have h2 : W - 1 ≠ 0 := by omega
    have h3 : W - 1 + 1 = W := by omega
    change counterTileAt W ⟨W - 1, _⟩ ⟨2 ^ W + 1 - 1, _⟩ = binaryCounterFinalTile
    simp [binaryCounterFinalTile, counterTileAt, h2, h3]
  · intro i
    constructor
    · simp only [R, counterTileAt, ↓reduceIte]
      split_ifs <;> rfl
    · have h1 : 2 ^ W ≠ 0 := Nat.ne_of_gt (Nat.two_pow_pos W)
      simp only [R, counterTileAt, Nat.add_sub_cancel, h1, ↓reduceIte]
      split_ifs <;> rfl
  · intro j
    constructor
    · simp only [R, counterTileAt]
      split_ifs <;> rfl
    · have h2 : W - 1 ≠ 0 := by omega
      have h3 : W - 1 + 1 = W := by omega
      change (counterTileAt W ⟨W - 1, _⟩ j).right = 0
      simp only [counterTileAt, h2, h3, ↓reduceIte]
      split_ifs <;> rfl
  · intro i j hi
    have hne : i.val + 1 ≠ W := by omega
    have hcarry_ne : ∀ b : Bool, carryColor b ≠ 0 := fun b ↦ by cases b <;> decide
    simp only [R, counterTileAt, hne, ↓reduceIte]
    split_ifs <;> simp [hcarry_ne]

/-- **Solvability of `binaryCounterTiling n`**: for every `n > 0`, `binaryCounterTiling n`
admits a valid `2^n`-tiling of height `2^(2^n) + 1`. -/
theorem hasExpTiling_binaryCounter {n : ℕ} (hn : 0 < n) :
    HasExpTiling (binaryCounterTiling n) := by
  have hfin_mem : binaryCounterFinalTile ∈ binaryCounterTiles := by
    simp [binaryCounterFinalTile, binaryCounterTiles]
  obtain ⟨m, hm, R, hfin, hbt, hlr, _⟩ := binaryCounter_exists_strict hn
  exact ⟨hn, hfin_mem, m, hm, R, hfin, hbt, hlr⟩

/-! ### Doubly Exponential Lower Bound on Tiling Height -/

private lemma bot_tile_of_bottom_zero {t : WangTile}
    (ht : t ∈ binaryCounterTiles) (hb : t.bottom = 0) :
    t.top = 1 := by
  simp only [binaryCounterTiles, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> simp_all

private lemma top_tile_of_left_two {t : WangTile}
    (ht : t ∈ binaryCounterTiles) (hl : t.left = 2) :
    t.bottom = 2 ∧ (t.right = 2 ∨ t.right = 0) := by
  simp only [binaryCounterTiles, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> simp_all

private lemma inc_leftmost_tile {t : WangTile} {b : Bool}
    (ht : t ∈ binaryCounterTiles) (hl : t.left = 0) (hb : t.bottom = bitColor b)
    (hnotTop : t.top ≠ 0) :
    t.top = bitColor (xor b true) ∧ t.right = carryColor (b && true) := by
  simp only [binaryCounterTiles, List.mem_cons, List.not_mem_nil, or_false] at ht
  cases b <;>
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl <;>
    simp_all [bitColor, carryColor]

private lemma inc_nonleft_tile {t : WangTile} {b c : Bool}
    (ht : t ∈ binaryCounterTiles) (hl : t.left = carryColor c) (hb : t.bottom = bitColor b) :
    t.top = bitColor (xor b c) ∧
      (t.right = carryColor (b && c) ∨ (t.right = 0 ∧ (b && c) = false)) := by
  simp only [binaryCounterTiles, List.mem_cons, List.not_mem_nil, or_false] at ht
  cases b <;> cases c <;>
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl <;>
    simp_all [bitColor, carryColor]

private lemma top_row_or_inc_left {t : WangTile}
    (ht : t ∈ binaryCounterTiles) (hl : t.left = 0) (hb : t.bottom = 1 ∨ t.bottom = 2) :
    (t = ⟨0, 2, 0, 2⟩) ∨ t.top ≠ 0 := by
  simp only [binaryCounterTiles, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> simp_all

/-- **Doubly exponential height lower bound**: every valid `2^n`-tiling of
`binaryCounterTiling n` (for `n > 0`) whose interior horizontal edges are non-zero has height
`m ≥ 2^(2^n) + 1`. -/
theorem binaryCounter_height_ge {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (R : WangTile.Rectangle binaryCounterTiles (2 ^ n) m)
    (hbot : ∀ i : Fin (2 ^ n), (R.tile i ⟨0, hm⟩).bottom = 0)
    (htop : ∀ i : Fin (2 ^ n), (R.tile i ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩).top = 0)
    (hlr : ∀ j : Fin m,
      (R.tile ⟨0, Nat.two_pow_pos n⟩ j).left = 0 ∧
      (R.tile ⟨2 ^ n - 1, Nat.sub_lt (Nat.two_pow_pos n) Nat.one_pos⟩ j).right = 0)
    (hmid : ∀ (i : Fin (2 ^ n)) (j : Fin m), i.val + 1 < 2 ^ n → (R.tile i j).right ≠ 0) :
    2 ^ (2 ^ n) + 1 ≤ m := by
  have hWpos : 0 < 2 ^ n := Nat.two_pow_pos n
  -- Prove by induction on `v < 2^(2^n)` that row `v` exists and its top colors encode `v`.
  have hrow : ∀ v < 2 ^ (2 ^ n), ∃ hv : v < m,
      ∀ i : Fin (2 ^ n), (R.tile i ⟨v, hv⟩).top = bitColor (v.testBit i.val) := by
    intro v
    induction v with
    | zero =>
      intro _
      refine ⟨hm, fun i ↦ ?_⟩
      have h1 := bot_tile_of_bottom_zero (R.mem i ⟨0, hm⟩) (hbot i)
      simpa [bitColor] using h1
    | succ v ih =>
      intro hv_lt
      obtain ⟨hv_m, hv_bits⟩ := ih (Nat.lt_of_succ_lt hv_lt)
      have hv_ne_last : v ≠ m - 1 := by
        intro heq
        have h0 := htop ⟨0, hWpos⟩
        have hb := hv_bits ⟨0, hWpos⟩
        have hfin : (⟨v, hv_m⟩ : Fin m) = ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ := Fin.ext heq
        rw [hfin] at hb
        rw [h0] at hb
        unfold bitColor at hb
        split_ifs at hb
      have hv1_m : v + 1 < m := by omega
      let j1 : Fin m := ⟨v + 1, hv1_m⟩
      have hbot1 : ∀ i : Fin (2 ^ n), (R.tile i j1).bottom = bitColor (v.testBit i.val) := by
        intro i
        rw [← R.vertical i ⟨v, hv_m⟩ hv1_m, hv_bits i]
      -- Row `v + 1` cannot be a top row because `v < 2^(2^n) - 1` has at least one `0`-bit.
      have hnot_top0 : (R.tile ⟨0, hWpos⟩ j1).top ≠ 0 := by
        have hbot0 : (R.tile ⟨0, hWpos⟩ j1).bottom = 1 ∨ (R.tile ⟨0, hWpos⟩ j1).bottom = 2 := by
          rw [hbot1 ⟨0, hWpos⟩]
          cases v.testBit 0 <;> simp [bitColor]
        rcases top_row_or_inc_left (R.mem ⟨0, hWpos⟩ j1) (hlr j1).1 hbot0 with htopL | hne
        · exfalso
          obtain ⟨k, hkW, hkfalse⟩ :=
            exists_testBit_false_of_lt_two_pow_sub_one (W := 2 ^ n) (v := v) (by omega)
          have hall2 : ∀ r (hr : r < 2 ^ n),
              (R.tile ⟨r, hr⟩ j1).bottom = 2 ∧
                (r + 1 < 2 ^ n → (R.tile ⟨r, hr⟩ j1).right = 2) := by
            intro r
            induction r with
            | zero =>
              intro _
              exact ⟨by rw [htopL], fun _ ↦ by rw [htopL]⟩
            | succ r ihr =>
              intro hr
              have hr' : r < 2 ^ n := Nat.lt_of_succ_lt hr
              have hright_r : (R.tile ⟨r, hr'⟩ j1).right = 2 := (ihr hr').2 hr
              have hleft_s : (R.tile ⟨r + 1, hr⟩ j1).left = 2 := by
                rw [← R.horizontal ⟨r, hr'⟩ j1 hr, hright_r]
              obtain ⟨hb2, hr20⟩ := top_tile_of_left_two (R.mem ⟨r + 1, hr⟩ j1) hleft_s
              refine ⟨hb2, fun hnext ↦ ?_⟩
              exact hr20.resolve_right (hmid ⟨r + 1, hr⟩ j1 hnext)
          have hk2 := (hall2 k hkW).1
          rw [hbot1 ⟨k, hkW⟩, hkfalse] at hk2
          simp [bitColor] at hk2
        · exact hne
      -- Row `v + 1` is an increment row computing `v + 1` bit-by-bit with carry propagation.
      have hcols : ∀ r (hr : r < 2 ^ n),
          (R.tile ⟨r, hr⟩ j1).top = bitColor ((v + 1).testBit r) ∧
            (r + 1 < 2 ^ n → (R.tile ⟨r, hr⟩ j1).right = carryColor (incCarry v (r + 1))) := by
        intro r
        induction r with
        | zero =>
          intro hr
          obtain ⟨htop0, hright0⟩ := inc_leftmost_tile (R.mem ⟨0, hr⟩ j1) (hlr j1).1
            (hbot1 ⟨0, hr⟩) hnot_top0
          refine ⟨?_, fun _ ↦ ?_⟩
          · rw [htop0, testBit_succ_eq_xor, incCarry_zero]
          · rw [hright0, incCarry_succ, incCarry_zero, Bool.and_true, Bool.true_and]
        | succ r ihr =>
          intro hr
          have hr' : r < 2 ^ n := Nat.lt_of_succ_lt hr
          have hright_r : (R.tile ⟨r, hr'⟩ j1).right = carryColor (incCarry v (r + 1)) :=
            (ihr hr').2 hr
          have hleft_s : (R.tile ⟨r + 1, hr⟩ j1).left = carryColor (incCarry v (r + 1)) := by
            rw [← R.horizontal ⟨r, hr'⟩ j1 hr, hright_r]
          obtain ⟨htop_s, hright_s⟩ := inc_nonleft_tile (R.mem ⟨r + 1, hr⟩ j1) hleft_s
            (hbot1 ⟨r + 1, hr⟩)
          refine ⟨?_, fun hnext ↦ ?_⟩
          · rw [htop_s, testBit_succ_eq_xor]
          · have hne0 := hmid ⟨r + 1, hr⟩ j1 hnext
            have hrc : (R.tile ⟨r + 1, hr⟩ j1).right =
                carryColor (v.testBit (r + 1) && incCarry v (r + 1)) :=
              hright_s.resolve_right (fun h ↦ hne0 h.1)
            rw [hrc, Bool.and_comm, ← incCarry_succ]
      exact ⟨hv1_m, fun i ↦ (hcols i.val i.isLt).1⟩
  obtain ⟨hlast_m, hlast_bits⟩ :=
    hrow (2 ^ (2 ^ n) - 1) (Nat.sub_lt (Nat.two_pow_pos (2 ^ n)) Nat.one_pos)
  have hne : 2 ^ (2 ^ n) - 1 ≠ m - 1 := by
    intro heq
    have h0 := htop ⟨0, hWpos⟩
    have hb := hlast_bits ⟨0, hWpos⟩
    have hfin : (⟨2 ^ (2 ^ n) - 1, hlast_m⟩ : Fin m) = ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ :=
      Fin.ext heq
    rw [hfin] at hb
    rw [h0] at hb
    unfold bitColor at hb
    split_ifs at hb
  have _ := hn
  omega

end Papers.arxiv_2510_19315
