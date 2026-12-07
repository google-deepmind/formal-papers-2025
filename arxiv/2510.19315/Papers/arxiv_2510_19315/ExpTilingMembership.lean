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
import CslibFrontier.Algorithms.Reachability.Savitch
import CslibFrontier.Computability.Complexity.Classes.Space.Quantitative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Space.Reachability
import CslibFrontier.Foundations.Data.BitString.ShortWords
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith

/-!
# Exponential-Space Membership of the `2^n`-Tiling Problem

This module proves the upper bound of Proposition 7 (`prop:tiling`) of `arXiv:2510.19315v3`:
`ExpTilingProblem ∈ Cslib.Complexity.EXPSPACE encExpTilingInstance`.

A row of `W = 2^n` tiles from `inst.tiles` is represented as a fixed-width bitstring of length
`2 + W * b`, where `b = inst.tiles.length.size + 1` bits encode each tile index in binary and
the leading 2 bits tag `src` (`00`), row states (`01`), and `dst` (`11`). Savitch's midpoint
recursion (`Cslib.Reachability.computableInO_savitch`) decides reachability from `src` to `dst`
within deterministic space `2 ^ poly(|inst|)`.
-/

public section

namespace Papers.arxiv_2510_19315

open Cslib Cslib.Complexity Cslib.Reachability Turing.MultiTapeTM

/-! ### Row Bitstring Encoding and Edge Relation -/

/-- Default dummy Wang tile for totalized list lookups. -/
private def dummyTile : WangTile := ⟨0, 0, 0, 0⟩

/-- Fixed bit-width per tile index in a row bitstring: `|T|.size + 1 ≥ 1`. -/
private def tileBitWidth (inst : ExpTilingInstance) : ℕ := inst.tiles.length.size + 1

/-- Bit-width of a Savitch graph node for `(inst, W)`. -/
private def rowBitWidth (inst : ExpTilingInstance) (W : ℕ) : ℕ :=
  2 + W * tileBitWidth inst

/-- Decode the `i`-th tile index (capped at `inst.tiles.length`) from a row bitstring `u`. -/
private def decodeTileIdx (inst : ExpTilingInstance) (u : List Bool) (i : ℕ) : ℕ :=
  let b := tileBitWidth inst
  Cslib.BitString.boundedBinaryValue inst.tiles.length ((u.drop (2 + i * b)).take b)

/-- Decode the `i`-th tile from a row bitstring `u`. -/
private def decodeTile (inst : ExpTilingInstance) (u : List Bool) (i : ℕ) : WangTile :=
  inst.tiles.getD (decodeTileIdx inst u i) dummyTile

/-- Whether a bitstring `u` is a well-formed row node of width `W` satisfying horizontal
boundary and matching constraints. -/
private def isValidRow (inst : ExpTilingInstance) (W : ℕ) (u : List Bool) : Bool :=
  decide (0 < W) &&
    decide (u.length = rowBitWidth inst W) &&
    !(u.getD 0 true) && u.getD 1 false &&
    ((List.range W).all fun i ↦ decide (decodeTileIdx inst u i < inst.tiles.length)) &&
    decide ((decodeTile inst u 0).left = 0) &&
    decide ((decodeTile inst u (W - 1)).right = 0) &&
    ((List.range (W - 1)).all fun i ↦
      decide ((decodeTile inst u i).right = (decodeTile inst u (i + 1)).left))

/-- Whether every tile in row `u` has `bottom = 0`. -/
private def isBottomRow (inst : ExpTilingInstance) (W : ℕ) (u : List Bool) : Bool :=
  (List.range W).all fun i ↦ decide ((decodeTile inst u i).bottom = 0)

/-- Whether every tile in row `u` has `top = 0` and the rightmost tile equals `inst.finalTile`. -/
private def isTopRow (inst : ExpTilingInstance) (W : ℕ) (u : List Bool) : Bool :=
  ((List.range W).all fun i ↦ decide ((decodeTile inst u i).top = 0)) &&
    decide (decodeTile inst u (W - 1) = inst.finalTile)

/-- Whether row `u` matches row `v` vertically across all `W` columns. -/
private def matchesVertically (inst : ExpTilingInstance) (W : ℕ) (u v : List Bool) : Bool :=
  (List.range W).all fun i ↦ decide ((decodeTile inst u i).top = (decodeTile inst v i).bottom)

/-- Directed edge relation on `rowBitWidth inst W`-bit words for Savitch reachability:
- `src (all false) → row₀` when `0 < inst.n`, `inst.finalTile ∈ inst.tiles`, and `row₀` is a
  valid bottom row;
- `row_j → row_{j+1}` when both are valid rows matching vertically;
- `row_{m-1} → dst (all true)` when `row_{m-1}` is a valid top row ending at `inst.finalTile`. -/
private def tilingEdge (par : ExpTilingInstance × ℕ) (u v : List Bool) : Bool :=
  let inst := par.1
  let W := par.2
  let isSrc := decide (u.length = rowBitWidth inst W) && u.all (!·)
  let isDst := decide (v.length = rowBitWidth inst W) && v.all id
  (isSrc && decide (0 < inst.n) && decide (inst.finalTile ∈ inst.tiles) &&
      isValidRow inst W v && isBottomRow inst W v) ||
    (isValidRow inst W u && isValidRow inst W v && matchesVertically inst W u v) ||
    (isValidRow inst W u && isTopRow inst W u && isDst)

/-- Encode a row of tile indices `f : Fin W → ℕ` (each `< inst.tiles.length`) as a row node
bitstring with tag `[false, true]`. -/
private def encodeRow (inst : ExpTilingInstance) {W : ℕ} (f : Fin W → ℕ) : List Bool :=
  let b := tileBitWidth inst
  [false, true] ++ ((List.finRange W).flatMap fun i ↦ Cslib.BitString.binaryWord b (f i))

private theorem length_encodeRow (inst : ExpTilingInstance) {W : ℕ} (f : Fin W → ℕ)
    (hf : ∀ i, f i < inst.tiles.length) :
    (encodeRow inst f).length = rowBitWidth inst W := by
  have hlt : ∀ i : Fin W, f i < 2 ^ tileBitWidth inst := by
    intro i
    have h1 : inst.tiles.length < 2 ^ inst.tiles.length.size := Nat.lt_size_self _
    have h2 : 2 ^ inst.tiles.length.size ≤ 2 ^ tileBitWidth inst :=
      Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)
    have := hf i
    omega
  have hflat : ∀ (l : List (Fin W)),
      (l.flatMap fun i ↦ Cslib.BitString.binaryWord (tileBitWidth inst) (f i)).length =
        l.length * tileBitWidth inst := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append,
        Cslib.BitString.length_binaryWord (hlt x), ih,
        List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
  simp [encodeRow, rowBitWidth, hflat]
  omega

private theorem drop_take_flatMap_fixed {α β : Type*} (b : ℕ) (g : α → List β) (l : List α)
    (hg : ∀ x ∈ l, (g x).length = b) {i : ℕ} (hi : i < l.length) :
    ((l.flatMap g).drop (i * b)).take b = g (l[i]) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    have hgx : (g x).length = b := hg x List.mem_cons_self
    cases i with
    | zero =>
      simp only [Nat.zero_mul, List.drop_zero, List.flatMap_cons, List.getElem_cons_zero]
      rw [List.take_left' hgx]
    | succ i =>
      have hmul : (i + 1) * b = b + i * b := by ring
      rw [hmul, List.flatMap_cons, ← List.drop_drop, List.drop_left' hgx]
      exact ih (fun y hy ↦ hg y (List.mem_cons_of_mem x hy)) (Nat.lt_of_succ_lt_succ hi)

private theorem decodeTileIdx_encodeRow (inst : ExpTilingInstance) {W : ℕ} (f : Fin W → ℕ)
    (hf : ∀ i, f i < inst.tiles.length) (i : Fin W) :
    decodeTileIdx inst (encodeRow inst f) i.val = f i := by
  have hlt : ∀ j : Fin W, f j < 2 ^ tileBitWidth inst := by
    intro j
    have h1 : inst.tiles.length < 2 ^ inst.tiles.length.size := Nat.lt_size_self _
    have h2 : 2 ^ inst.tiles.length.size ≤ 2 ^ tileBitWidth inst :=
      Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)
    have := hf j
    omega
  dsimp only [decodeTileIdx, encodeRow]
  have hdrop : (([false, true] ++ (List.finRange W).flatMap
      (fun j ↦ Cslib.BitString.binaryWord (tileBitWidth inst) (f j))).drop
      (2 + i.val * tileBitWidth inst)) =
      ((List.finRange W).flatMap
        (fun j ↦ Cslib.BitString.binaryWord (tileBitWidth inst) (f j))).drop
        (i.val * tileBitWidth inst) := by
    rw [Nat.add_comm, ← List.drop_drop]
    simp
  rw [hdrop]
  have hslice := drop_take_flatMap_fixed (i := i.val) (tileBitWidth inst)
    (fun j : Fin W ↦ Cslib.BitString.binaryWord (tileBitWidth inst) (f j))
    (List.finRange W) (fun j _ ↦ Cslib.BitString.length_binaryWord (hlt j)) (by simp)
  simp only [List.getElem_finRange] at hslice
  rw [hslice, Cslib.BitString.boundedBinaryValue_eq, Cslib.BitString.binaryValue_binaryWord]
  exact Nat.min_eq_right (Nat.le_of_lt (hf i))

private theorem getLastD_eq_getElem {α : Type*} (l : List α) (d : α) (hl : l ≠ []) :
    l.getLastD d = l[l.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hl) Nat.one_pos) := by
  induction l with
  | nil => exact absurd rfl hl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      simpa using ih (List.cons_ne_nil y ys)

/-! ### Equivalence Between `HasExpTiling` and Savitch Reachability -/

private theorem tilingEdge_step_rel (inst : ExpTilingInstance) :
    let W := 2 ^ inst.n
    let w := rowBitWidth inst W
    savitch (tilingEdge (inst, W)) w w
        (List.replicate w false) (List.replicate w true) = true ↔
      HasExpTiling inst := by
  intro W w
  have hw2 : 2 ≤ w := by simp [w, rowBitWidth]
  have hWpos : 0 < W := Nat.two_pow_pos inst.n
  set rel : List Bool → List Bool → Prop :=
    fun a b ↦ a.length = w ∧ b.length = w ∧ tilingEdge (inst, W) a b = true
  have hsrc_len : (List.replicate w false).length = w := List.length_replicate
  have hdst_len : (List.replicate w true).length = w := List.length_replicate
  rw [savitch_iff hsrc_len hdst_len]
  have hcard : {u : List Bool | Relation.ReflTransGen rel (List.replicate w false) u}.encard ≤
      2 ^ w + 1 := by
    refine (Set.encard_le_encard fun u hu ↦ ?_).trans
      ((Cslib.BitString.encard_setOf_length_eq w).le.trans le_self_add)
    induction hu with
    | refl => exact hsrc_len
    | tail _ hstep _ => exact hstep.2.1
  rw [← Relation.reflTransGen_iff_relatesWithinSteps_of_encard_le hcard]
  constructor
  · intro hreach
    -- Extract a non-empty list of valid rows from a path `src →+ dst`.
    have hne_sd : List.replicate w false ≠ List.replicate w true := by
      intro h
      have h0 := congrArg (fun l ↦ l.getD 0 true) h
      rw [getD_eq_getElem _ _ (by simp; omega), getD_eq_getElem _ _ (by simp; omega)] at h0
      simp at h0
    have hpath : ∃ rows : List (List Bool),
        rows ≠ [] ∧
        0 < inst.n ∧ inst.finalTile ∈ inst.tiles ∧
        (∀ r ∈ rows, isValidRow inst W r = true) ∧
        isBottomRow inst W (rows.headD []) = true ∧
        isTopRow inst W (rows.getLastD []) = true ∧
        ∀ (j : ℕ) (hj : j + 1 < rows.length),
          matchesVertically inst W (rows[j]'(by omega)) (rows[j + 1]'hj) = true := by
      -- Induct on `ReflTransGen` tracking that any node reachable from `src` is either `src`,
      -- `dst` (with a witness), or a valid row reachable from a valid bottom row.
      suffices hinv : ∀ u, Relation.ReflTransGen rel (List.replicate w false) u →
          u = List.replicate w false ∨
          (isValidRow inst W u = true ∧ 0 < inst.n ∧ inst.finalTile ∈ inst.tiles ∧
            ∃ rows : List (List Bool), rows ≠ [] ∧ rows.getLastD [] = u ∧
              (∀ r ∈ rows, isValidRow inst W r = true) ∧
              isBottomRow inst W (rows.headD []) = true ∧
              ∀ (j : ℕ) (hj : j + 1 < rows.length),
                matchesVertically inst W (rows[j]'(by omega)) (rows[j + 1]'hj) = true) ∨
          (u = List.replicate w true ∧ 0 < inst.n ∧ inst.finalTile ∈ inst.tiles ∧
            ∃ rows : List (List Bool), rows ≠ [] ∧
              (∀ r ∈ rows, isValidRow inst W r = true) ∧
              isBottomRow inst W (rows.headD []) = true ∧
              isTopRow inst W (rows.getLastD []) = true ∧
              ∀ (j : ℕ) (hj : j + 1 < rows.length),
                matchesVertically inst W (rows[j]'(by omega)) (rows[j + 1]'hj) = true) by
        rcases hinv _ hreach with hsd | ⟨hval, _⟩ |
          ⟨_, hn, hfin, rows, hne, hall, hbot, htop, hvert⟩
        · exact absurd hsd.symm hne_sd
        · exfalso
          simp only [isValidRow, Bool.and_eq_true, Bool.not_eq_true'] at hval
          have h0 : (List.replicate w true).getD 0 true = false := hval.1.1.1.1.1.2
          rw [getD_eq_getElem _ _ (by simp; omega)] at h0
          simp at h0
        · exact ⟨rows, hne, hn, hfin, hall, hbot, htop, hvert⟩
      intro u hu
      induction hu with
      | refl => exact Or.inl rfl
      | @tail a b _ hstep ih =>
        rcases hstep with ⟨ha_len, hb_len, hedge⟩
        have hnot_src_of_valid : ∀ x, isValidRow inst W x = true → x.all (!·) = false := by
          intro x hx
          simp only [isValidRow, Bool.and_eq_true] at hx
          have h1 : x.getD 1 false = true := hx.1.1.1.1.2
          have hxlen : 1 < x.length := by
            have := of_decide_eq_true hx.1.1.1.1.1.1.2
            omega
          rw [getD_eq_getElem x false hxlen] at h1
          rw [Bool.eq_false_iff]
          intro hall
          have := List.all_eq_true.mp hall (x[1]'hxlen) (List.getElem_mem hxlen)
          simp [h1] at this
        have hnot_valid_src : isValidRow inst W (List.replicate w false) = false := by
          rw [Bool.eq_false_iff]
          intro hv
          simp only [isValidRow, Bool.and_eq_true] at hv
          have h1 : (List.replicate w false).getD 1 false = true := hv.1.1.1.1.2
          rw [getD_eq_getElem _ _ (by omega)] at h1
          simp at h1
        have hnot_valid_dst : isValidRow inst W (List.replicate w true) = false := by
          rw [Bool.eq_false_iff]
          intro hv
          simp only [isValidRow, Bool.and_eq_true, Bool.not_eq_true'] at hv
          have h0 : (List.replicate w true).getD 0 true = false := hv.1.1.1.1.1.2
          rw [getD_eq_getElem _ _ (by omega)] at h0
          simp at h0
        have heq_dst_of_all : ∀ x, x.length = w → x.all id = true → x = List.replicate w true := by
          intro x hx hall
          apply List.ext_getElem (by simp [hx])
          intro i h1 h2
          simp only [List.getElem_replicate]
          exact List.all_eq_true.mp hall (x[i]'h1) (List.getElem_mem h1)
        rcases ih with rfl | ⟨ha_val, hn, hfin, rows, hne, hlast, hall, hbot, hvert⟩ | ⟨rfl, _⟩
        · simp only [tilingEdge, hnot_valid_src, Bool.false_and, Bool.or_false,
            Bool.and_eq_true, decide_eq_true_eq] at hedge
          rcases hedge with ⟨⟨⟨⟨_, hn⟩, hfin⟩, hb_val⟩, hb_bot⟩
          exact Or.inr (Or.inl ⟨hb_val, hn, hfin, [b], by simp, by simp, by simp [hb_val],
            by simp [hb_bot], fun j hj ↦ by simp at hj⟩)
        · have hnot_src : a.all (!·) = false := hnot_src_of_valid a ha_val
          simp only [tilingEdge, hnot_src, Bool.and_false, Bool.false_and, Bool.false_or,
            Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hedge
          rcases hedge with ⟨⟨_, hb_val⟩, hmatch⟩ | ⟨⟨_, ha_top⟩, ⟨_, hb_all⟩⟩
          · refine Or.inr (Or.inl ⟨hb_val, hn, hfin, rows ++ [b], by simp, by simp, ?_, ?_, ?_⟩)
            · intro r hr
              rcases List.mem_append.mp hr with hr | hr
              · exact hall r hr
              · simp only [List.mem_singleton] at hr; exact hr ▸ hb_val
            · cases rows with
              | nil => exact absurd rfl hne
              | cons r rs => simpa using hbot
            · intro j hj
              simp only [List.length_append, List.length_singleton] at hj
              by_cases hj' : j + 1 < rows.length
              · rw [List.getElem_append_left (by omega), List.getElem_append_left hj']
                exact hvert j hj'
              · have hjeq : j = rows.length - 1 := by omega
                have hpos : 0 < rows.length := List.length_pos_of_ne_nil hne
                rw [List.getElem_append_left (by omega),
                  List.getElem_append_right (by omega)]
                have hlast_eq : rows[j]'(by omega) = a := by
                  have hgd := getLastD_eq_getElem rows [] hne
                  rw [hlast] at hgd
                  simpa [hjeq] using hgd.symm
                have hidx0 : j + 1 - rows.length = 0 := by omega
                simp [hlast_eq, hidx0, hmatch]
          · refine Or.inr (Or.inr ⟨heq_dst_of_all b hb_len hb_all, hn, hfin, rows, hne, hall,
              hbot, hlast.symm ▸ ha_top, hvert⟩)
        · exfalso
          have hnot_src : (List.replicate w true).all (!·) = false := by
            rw [Bool.eq_false_iff]
            intro h
            have := List.all_eq_true.mp h true (List.mem_replicate.mpr ⟨by omega, rfl⟩)
            simp at this
          simp [tilingEdge, hnot_src, hnot_valid_dst] at hedge
    rcases hpath with ⟨rows, hne, hn, hfin, hall, hbot, htop, hvert⟩
    have hm : 0 < rows.length := List.length_pos_of_ne_nil hne
    have hrow_valid : ∀ j : Fin rows.length, isValidRow inst W (rows[j]) = true :=
      fun j ↦ hall _ (List.getElem_mem j.isLt)
    have hidx_lt : ∀ (i : Fin W) (j : Fin rows.length),
        decodeTileIdx inst (rows[j]) i.val < inst.tiles.length := by
      intro i j
      have hv := hrow_valid j
      simp only [isValidRow, Bool.and_eq_true, List.all_eq_true, List.mem_range,
        decide_eq_true_eq] at hv
      exact hv.1.1.1.2 i.val i.isLt
    let R : WangTile.Rectangle inst.tiles W rows.length :=
      { tile := fun i j ↦ decodeTile inst (rows[j]) i.val
        mem := fun i j ↦ by
          unfold decodeTile
          rw [getD_eq_getElem _ _ (hidx_lt i j)]
          exact List.getElem_mem (hidx_lt i j)
        horizontal := fun i j hi ↦ by
          have hv := hrow_valid j
          simp only [isValidRow, Bool.and_eq_true, List.all_eq_true, List.mem_range,
            decide_eq_true_eq] at hv
          exact hv.2 i.val (by omega)
        vertical := fun i j hj ↦ by
          have hm' := hvert j.val hj
          simp only [matchesVertically, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hm'
          exact hm' i.val i.isLt }
    refine ⟨hn, hfin, rows.length, hm, R, ?_, ?_, ?_⟩
    · simp only [isTopRow, Bool.and_eq_true, decide_eq_true_eq] at htop
      have hlast : rows.getLastD [] = rows[rows.length - 1]'(Nat.sub_lt hm Nat.one_pos) :=
        getLastD_eq_getElem rows [] hne
      have htop2 := htop.2
      rw [hlast] at htop2
      exact htop2
    · intro i
      constructor
      · simp only [isBottomRow, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hbot
        have hhead : rows.headD [] = rows[0]'hm := by
          cases rows with
          | nil => exact absurd rfl hne
          | cons _ _ => rfl
        have hbot_i := hbot i.val i.isLt
        rw [hhead] at hbot_i
        exact hbot_i
      · simp only [isTopRow, Bool.and_eq_true, List.all_eq_true, List.mem_range,
          decide_eq_true_eq] at htop
        have hlast : rows.getLastD [] = rows[rows.length - 1]'(Nat.sub_lt hm Nat.one_pos) :=
          getLastD_eq_getElem rows [] hne
        have htop_i := htop.1 i.val i.isLt
        rw [hlast] at htop_i
        exact htop_i
    · intro j
      have hv := hrow_valid j
      simp only [isValidRow, Bool.and_eq_true, decide_eq_true_eq] at hv
      exact ⟨hv.1.1.2, hv.1.2⟩
  · -- Soundness: a valid tiling of height `m` gives a `ReflTransGen` path `src → row₀ → ... → dst`.
    rintro ⟨hn, hfin, m, hm, R, hfin_eq, hbt, hlr⟩
    classical
    have hex_idx : ∀ (i : Fin W) (j : Fin m),
        ∃ k < inst.tiles.length, inst.tiles[k]? = some (R.tile i j) := by
      intro i j
      obtain ⟨k, hk, heq⟩ := List.getElem_of_mem (R.mem i j)
      exact ⟨k, hk, by rw [List.getElem?_eq_getElem hk, heq]⟩
    let rowFn (j : Fin m) (i : Fin W) : ℕ := Classical.choose (hex_idx i j)
    have hrowFn_lt : ∀ j i, rowFn j i < inst.tiles.length :=
      fun j i ↦ (Classical.choose_spec (hex_idx i j)).1
    have hrowFn_tile : ∀ j i, inst.tiles.getD (rowFn j i) dummyTile = R.tile i j := by
      intro j i
      have hspec := (Classical.choose_spec (hex_idx i j)).2
      rw [List.getD_eq_getElem?_getD, hspec]
      rfl
    let rowWord (j : Fin m) : List Bool := encodeRow inst (rowFn j)
    have hrowWord_len : ∀ j, (rowWord j).length = w :=
      fun j ↦ length_encodeRow inst (rowFn j) (hrowFn_lt j)
    have hdecode : ∀ j (i : Fin W), decodeTile inst (rowWord j) i.val = R.tile i j := by
      intro j i
      unfold decodeTile
      rw [decodeTileIdx_encodeRow inst (rowFn j) (hrowFn_lt j) i, hrowFn_tile j i]
    have hvalid : ∀ j, isValidRow inst W (rowWord j) = true := by
      intro j
      simp only [isValidRow, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
        List.mem_range, decide_eq_true_eq]
      refine ⟨⟨⟨⟨⟨⟨⟨hWpos, hrowWord_len j⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · simp [rowWord, encodeRow]
      · simp [rowWord, encodeRow]
      · intro i hi
        rw [decodeTileIdx_encodeRow inst (rowFn j) (hrowFn_lt j) ⟨i, hi⟩]
        exact hrowFn_lt j ⟨i, hi⟩
      · rw [hdecode j ⟨0, hWpos⟩]; exact (hlr j).1
      · rw [hdecode j ⟨W - 1, Nat.sub_lt hWpos Nat.one_pos⟩]; exact (hlr j).2
      · intro i hi
        rw [hdecode j ⟨i, by omega⟩, hdecode j ⟨i + 1, by omega⟩]
        exact R.horizontal ⟨i, by omega⟩ j (by simp; omega)
    have hstep0 : rel (List.replicate w false) (rowWord ⟨0, hm⟩) := by
      refine ⟨hsrc_len, hrowWord_len _, ?_⟩
      simp only [tilingEdge, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      refine Or.inl (Or.inl ⟨⟨⟨⟨⟨hsrc_len, by simp⟩, hn⟩, hfin⟩, hvalid ⟨0, hm⟩⟩, ?_⟩)
      simp only [isBottomRow, List.all_eq_true, List.mem_range, decide_eq_true_eq]
      intro i hi
      rw [hdecode ⟨0, hm⟩ ⟨i, hi⟩]
      exact (hbt ⟨i, hi⟩).1
    have hreach_j : ∀ j (hj : j < m),
        Relation.ReflTransGen rel (List.replicate w false) (rowWord ⟨j, hj⟩) := by
      intro j
      induction j with
      | zero => intro _; exact Relation.ReflTransGen.single hstep0
      | succ j ih =>
        intro hj
        refine Relation.ReflTransGen.tail (ih (Nat.lt_of_succ_lt hj)) ?_
        refine ⟨hrowWord_len _, hrowWord_len _, ?_⟩
        simp only [tilingEdge, Bool.or_eq_true, Bool.and_eq_true]
        refine Or.inl (Or.inr ⟨⟨hvalid ⟨j, Nat.lt_of_succ_lt hj⟩, hvalid ⟨j + 1, hj⟩⟩, ?_⟩)
        simp only [matchesVertically, List.all_eq_true, List.mem_range, decide_eq_true_eq]
        intro i hi
        rw [hdecode ⟨j, Nat.lt_of_succ_lt hj⟩ ⟨i, hi⟩, hdecode ⟨j + 1, hj⟩ ⟨i, hi⟩]
        exact R.vertical ⟨i, hi⟩ ⟨j, Nat.lt_of_succ_lt hj⟩ hj
    refine Relation.ReflTransGen.tail (hreach_j (m - 1) (Nat.sub_lt hm Nat.one_pos)) ?_
    refine ⟨hrowWord_len _, hdst_len, ?_⟩
    simp only [tilingEdge, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    refine Or.inr ⟨⟨hvalid _, ?_⟩, ⟨hdst_len, by simp⟩⟩
    simp only [isTopRow, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq]
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · rw [hdecode _ ⟨i, hi⟩]; exact (hbt ⟨i, hi⟩).2
    · rw [hdecode _ ⟨W - 1, Nat.sub_lt hWpos Nat.one_pos⟩]; exact hfin_eq

/-! ### Polynomial-Time Edge Test and EXPSPACE Membership -/

private theorem polyTime_inst_n :
    ComputableInPolyTime ExpTilingInstance.n encExpTilingInstance encUnary := by
  have h : ExpTilingInstance.n = fun I ↦ (I.n, (I.tiles, I.finalTile)).1 := rfl
  rw [h]
  exact (ComputableInPolyTime.fst encUnary (encPair (encList encWangTile) encWangTile)).comp
    (ComputableInPolyTime.of_eq (encIn := encExpTilingInstance)
      (encOut := encPair encUnary (encPair (encList encWangTile) encWangTile)) fun _ ↦ rfl)

private theorem polyTime_inst_tiles :
    ComputableInPolyTime ExpTilingInstance.tiles encExpTilingInstance (encList encWangTile) := by
  have h : ExpTilingInstance.tiles = fun I ↦ (I.n, (I.tiles, I.finalTile)).2.1 := rfl
  rw [h]
  exact ((ComputableInPolyTime.fst (encList encWangTile) encWangTile).comp
    (ComputableInPolyTime.snd encUnary (encPair (encList encWangTile) encWangTile))).comp
    (ComputableInPolyTime.of_eq (encIn := encExpTilingInstance)
      (encOut := encPair encUnary (encPair (encList encWangTile) encWangTile)) fun _ ↦ rfl)

private theorem polyTime_inst_finalTile :
    ComputableInPolyTime ExpTilingInstance.finalTile encExpTilingInstance encWangTile := by
  have h : ExpTilingInstance.finalTile = fun I ↦ (I.n, (I.tiles, I.finalTile)).2.2 := rfl
  rw [h]
  exact ((ComputableInPolyTime.snd (encList encWangTile) encWangTile).comp
    (ComputableInPolyTime.snd encUnary (encPair (encList encWangTile) encWangTile))).comp
    (ComputableInPolyTime.of_eq (encIn := encExpTilingInstance)
      (encOut := encPair encUnary (encPair (encList encWangTile) encWangTile)) fun _ ↦ rfl)

private theorem polyTime_tile_top :
    ComputableInPolyTime WangTile.top encWangTile encNat :=
  (ComputableInPolyTime.fst encNat (encPair encNat (encPair encNat encNat))).comp
    (ComputableInPolyTime.of_eq (encIn := encWangTile)
      (encOut := encPair encNat (encPair encNat (encPair encNat encNat))) fun _ ↦ rfl)

private theorem polyTime_tile_bottom :
    ComputableInPolyTime WangTile.bottom encWangTile encNat :=
  ((ComputableInPolyTime.fst encNat (encPair encNat encNat)).comp
    (ComputableInPolyTime.snd encNat (encPair encNat (encPair encNat encNat)))).comp
    (ComputableInPolyTime.of_eq (encIn := encWangTile)
      (encOut := encPair encNat (encPair encNat (encPair encNat encNat))) fun _ ↦ rfl)

private theorem polyTime_tile_left :
    ComputableInPolyTime WangTile.left encWangTile encNat :=
  ((ComputableInPolyTime.fst encNat encNat).comp
    ((ComputableInPolyTime.snd encNat (encPair encNat encNat)).comp
      (ComputableInPolyTime.snd encNat (encPair encNat (encPair encNat encNat))))).comp
    (ComputableInPolyTime.of_eq (encIn := encWangTile)
      (encOut := encPair encNat (encPair encNat (encPair encNat encNat))) fun _ ↦ rfl)

private theorem polyTime_tile_right :
    ComputableInPolyTime WangTile.right encWangTile encNat :=
  ((ComputableInPolyTime.snd encNat encNat).comp
    ((ComputableInPolyTime.snd encNat (encPair encNat encNat)).comp
      (ComputableInPolyTime.snd encNat (encPair encNat (encPair encNat encNat))))).comp
    (ComputableInPolyTime.of_eq (encIn := encWangTile)
      (encOut := encPair encNat (encPair encNat (encPair encNat encNat))) fun _ ↦ rfl)

private abbrev encTilingPar : ExpTilingInstance × ℕ ↪ List Bool :=
  encPair encExpTilingInstance encUnary

private theorem polyTime_tileBitWidth :
    ComputableInPolyTime tileBitWidth encExpTilingInstance encUnary := by
  have hlen : ComputableInPolyTime (fun I : ExpTilingInstance ↦ I.tiles.length)
      encExpTilingInstance encUnary :=
    (ComputableInPolyTime.length encWangTile).comp polyTime_inst_tiles
  have hsize : ComputableInPolyTime (fun I : ExpTilingInstance ↦ I.tiles.length.size)
      encExpTilingInstance encUnary :=
    ComputableInPolyTime.binary_size.comp (ComputableInPolyTime.unary_to_binary.comp hlen)
  unfold tileBitWidth
  exact ComputableInPolyTime.unary_add.comp (hsize.prod (ComputableInPolyTime.const 1))

private theorem polyTime_rowBitWidth :
    ComputableInPolyTime (fun p : ExpTilingInstance × ℕ ↦ rowBitWidth p.1 p.2)
      encTilingPar encUnary := by
  unfold rowBitWidth
  have hb := polyTime_tileBitWidth.comp (ComputableInPolyTime.fst encExpTilingInstance encUnary)
  have hW := ComputableInPolyTime.snd encExpTilingInstance encUnary
  exact ComputableInPolyTime.unary_add.comp
    ((ComputableInPolyTime.const 2).prod (ComputableInPolyTime.unary_mul.comp (hW.prod hb)))

private theorem polyTime_decodeTileIdx :
    ComputableInPolyTime (fun q : (ExpTilingInstance × List Bool) × ℕ ↦
      decodeTileIdx q.1.1 q.1.2 q.2)
      (encPair (encPair encExpTilingInstance encBits) encUnary) encUnary := by
  unfold decodeTileIdx
  have hI : ComputableInPolyTime (fun q : (ExpTilingInstance × List Bool) × ℕ ↦ q.1.1)
      (encPair (encPair encExpTilingInstance encBits) encUnary) encExpTilingInstance :=
    (ComputableInPolyTime.fst encExpTilingInstance encBits).comp
      (ComputableInPolyTime.fst (encPair encExpTilingInstance encBits) encUnary)
  have hu : ComputableInPolyTime (fun q : (ExpTilingInstance × List Bool) × ℕ ↦ q.1.2)
      (encPair (encPair encExpTilingInstance encBits) encUnary) encBits :=
    (ComputableInPolyTime.snd encExpTilingInstance encBits).comp
      (ComputableInPolyTime.fst (encPair encExpTilingInstance encBits) encUnary)
  have hi : ComputableInPolyTime (fun q : (ExpTilingInstance × List Bool) × ℕ ↦ q.2)
      (encPair (encPair encExpTilingInstance encBits) encUnary) encUnary :=
    ComputableInPolyTime.snd (encPair encExpTilingInstance encBits) encUnary
  have hb := polyTime_tileBitWidth.comp hI
  have hcap := (ComputableInPolyTime.length encWangTile).comp (polyTime_inst_tiles.comp hI)
  have hoff := ComputableInPolyTime.unary_add.comp
    ((ComputableInPolyTime.const 2).prod (ComputableInPolyTime.unary_mul.comp (hi.prod hb)))
  have hslice := ComputableInPolyTime.bitsTakeWithInput
    (ComputableInPolyTime.bitsDropWithInput hu hoff) hb
  exact ComputableInPolyTime.bitsBoundedBinaryValueWithInput hcap hslice

private theorem polyTime_decodeTile :
    ComputableInPolyTime (fun q : (ExpTilingInstance × List Bool) × ℕ ↦
      decodeTile q.1.1 q.1.2 q.2)
      (encPair (encPair encExpTilingInstance encBits) encUnary) encWangTile := by
  unfold decodeTile
  have htiles := polyTime_inst_tiles.comp
    ((ComputableInPolyTime.fst encExpTilingInstance encBits).comp
      (ComputableInPolyTime.fst (encPair encExpTilingInstance encBits) encUnary))
  exact ComputableInPolyTime.listGetDWithInput htiles polyTime_decodeTileIdx dummyTile

private theorem polyTime_decodeTile_top :
    ComputableInPolyTime (fun q : (ExpTilingInstance × List Bool) × ℕ ↦
      (decodeTile q.1.1 q.1.2 q.2).top)
      (encPair (encPair encExpTilingInstance encBits) encUnary) encNat :=
  polyTime_tile_top.comp polyTime_decodeTile

private theorem polyTime_decodeTile_bottom :
    ComputableInPolyTime (fun q : (ExpTilingInstance × List Bool) × ℕ ↦
      (decodeTile q.1.1 q.1.2 q.2).bottom)
      (encPair (encPair encExpTilingInstance encBits) encUnary) encNat :=
  polyTime_tile_bottom.comp polyTime_decodeTile

private theorem polyTime_decodeTile_left :
    ComputableInPolyTime (fun q : (ExpTilingInstance × List Bool) × ℕ ↦
      (decodeTile q.1.1 q.1.2 q.2).left)
      (encPair (encPair encExpTilingInstance encBits) encUnary) encNat :=
  polyTime_tile_left.comp polyTime_decodeTile

private theorem polyTime_decodeTile_right :
    ComputableInPolyTime (fun q : (ExpTilingInstance × List Bool) × ℕ ↦
      (decodeTile q.1.1 q.1.2 q.2).right)
      (encPair (encPair encExpTilingInstance encBits) encUnary) encNat :=
  polyTime_tile_right.comp polyTime_decodeTile

private abbrev encRowQ := encPair encTilingPar encBits

private theorem polyTime_rowQ_I :
    ComputableInPolyTime (fun q : (ExpTilingInstance × ℕ) × List Bool ↦ q.1.1)
      encRowQ encExpTilingInstance :=
  (ComputableInPolyTime.fst encExpTilingInstance encUnary).comp
    (ComputableInPolyTime.fst encTilingPar encBits)

private theorem polyTime_rowQ_W :
    ComputableInPolyTime (fun q : (ExpTilingInstance × ℕ) × List Bool ↦ q.1.2)
      encRowQ encUnary :=
  (ComputableInPolyTime.snd encExpTilingInstance encUnary).comp
    (ComputableInPolyTime.fst encTilingPar encBits)

private theorem polyTime_rowQ_u :
    ComputableInPolyTime (fun q : (ExpTilingInstance × ℕ) × List Bool ↦ q.2)
      encRowQ encBits :=
  ComputableInPolyTime.snd encTilingPar encBits

private theorem polyTime_rowQ_inBounds :
    ComputableInPolyTime (fun q : (ExpTilingInstance × ℕ) × List Bool ↦
      (List.range q.1.2).all fun i ↦ decide (decodeTileIdx q.1.1 q.2 i < q.1.1.tiles.length))
      encRowQ encBool := by
  refine ComputableInPolyTime.allWithInput (encA := encUnary)
    (ComputableInPolyTime.range.comp polyTime_rowQ_W) ?_
  have hIu : ComputableInPolyTime
      (fun p : ((ExpTilingInstance × ℕ) × List Bool) × ℕ ↦ (p.1.1.1, p.1.2))
      (encPair encRowQ encUnary) (encPair encExpTilingInstance encBits) :=
    (polyTime_rowQ_I.comp (ComputableInPolyTime.fst encRowQ encUnary)).prod
      (polyTime_rowQ_u.comp (ComputableInPolyTime.fst encRowQ encUnary))
  have hidx := polyTime_decodeTileIdx.comp (hIu.prod (ComputableInPolyTime.snd encRowQ encUnary))
  have hlen := (ComputableInPolyTime.length encWangTile).comp
    (polyTime_inst_tiles.comp (polyTime_rowQ_I.comp (ComputableInPolyTime.fst encRowQ encUnary)))
  exact ComputableInPolyTime.unary_lt.comp (hidx.prod hlen)

private theorem polyTime_rowQ_horiz :
    ComputableInPolyTime (fun q : (ExpTilingInstance × ℕ) × List Bool ↦
      (List.range (q.1.2 - 1)).all fun i ↦
        decide ((decodeTile q.1.1 q.2 i).right = (decodeTile q.1.1 q.2 (i + 1)).left))
      encRowQ encBool := by
  have hWm1 := ComputableInPolyTime.unary_sub.comp
    (polyTime_rowQ_W.prod (ComputableInPolyTime.const 1))
  refine ComputableInPolyTime.allWithInput (encA := encUnary)
    (ComputableInPolyTime.range.comp hWm1) ?_
  have hq := ComputableInPolyTime.fst encRowQ encUnary
  have hi := ComputableInPolyTime.snd encRowQ encUnary
  have hIu := (polyTime_rowQ_I.comp hq).prod (polyTime_rowQ_u.comp hq)
  have hip1 := ComputableInPolyTime.unary_add.comp (hi.prod (ComputableInPolyTime.const 1))
  have hL := polyTime_decodeTile_right.comp (hIu.prod hi)
  have hR := polyTime_decodeTile_left.comp (hIu.prod hip1)
  exact ComputableInPolyTime.decide_eq' hL hR

private theorem polyTime_isValidRow :
    ComputableInPolyTime (fun q : (ExpTilingInstance × ℕ) × List Bool ↦
      isValidRow q.1.1 q.1.2 q.2)
      encRowQ encBool := by
  unfold isValidRow
  have hP := ComputableInPolyTime.fst encTilingPar encBits
  have hIu := polyTime_rowQ_I.prod polyTime_rowQ_u
  have h1 := ComputableInPolyTime.unary_lt.comp
    ((ComputableInPolyTime.const 0).prod polyTime_rowQ_W)
  have h2 := ComputableInPolyTime.decide_eq'
    (ComputableInPolyTime.length_bits.comp polyTime_rowQ_u) (polyTime_rowBitWidth.comp hP)
  have h3 := ComputableInPolyTime.bool_not.comp
    (ComputableInPolyTime.bitsGetDWithInput polyTime_rowQ_u (ComputableInPolyTime.const 0) true)
  have h4 := ComputableInPolyTime.bitsGetDWithInput polyTime_rowQ_u
    (ComputableInPolyTime.const 1) false
  have h6L := polyTime_decodeTile_left.comp (hIu.prod (ComputableInPolyTime.const 0))
  have h6 := ComputableInPolyTime.decide_eq' h6L (ComputableInPolyTime.const (encOut := encNat) 0)
  have hWm1 := ComputableInPolyTime.unary_sub.comp
    (polyTime_rowQ_W.prod (ComputableInPolyTime.const 1))
  have h7L := polyTime_decodeTile_right.comp (hIu.prod hWm1)
  have h7 := ComputableInPolyTime.decide_eq' h7L (ComputableInPolyTime.const (encOut := encNat) 0)
  exact ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.bool_and'
            (ComputableInPolyTime.bool_and'
              (ComputableInPolyTime.bool_and' h1 h2) h3) h4)
          polyTime_rowQ_inBounds) h6) h7) polyTime_rowQ_horiz

private theorem polyTime_isBottomRow :
    ComputableInPolyTime (fun q : (ExpTilingInstance × ℕ) × List Bool ↦
      isBottomRow q.1.1 q.1.2 q.2)
      encRowQ encBool := by
  unfold isBottomRow
  refine ComputableInPolyTime.allWithInput (encA := encUnary)
    (ComputableInPolyTime.range.comp polyTime_rowQ_W) ?_
  have hq := ComputableInPolyTime.fst encRowQ encUnary
  have hi := ComputableInPolyTime.snd encRowQ encUnary
  have hIu := (polyTime_rowQ_I.comp hq).prod (polyTime_rowQ_u.comp hq)
  have hbot := polyTime_decodeTile_bottom.comp (hIu.prod hi)
  exact ComputableInPolyTime.decide_eq' hbot (ComputableInPolyTime.const (encOut := encNat) 0)

private theorem polyTime_isTopRow :
    ComputableInPolyTime (fun q : (ExpTilingInstance × ℕ) × List Bool ↦
      isTopRow q.1.1 q.1.2 q.2)
      encRowQ encBool := by
  unfold isTopRow
  have hallTop : ComputableInPolyTime (fun q : (ExpTilingInstance × ℕ) × List Bool ↦
      (List.range q.1.2).all fun i ↦ decide ((decodeTile q.1.1 q.2 i).top = 0))
      encRowQ encBool := by
    refine ComputableInPolyTime.allWithInput (encA := encUnary)
      (ComputableInPolyTime.range.comp polyTime_rowQ_W) ?_
    have hq := ComputableInPolyTime.fst encRowQ encUnary
    have hi := ComputableInPolyTime.snd encRowQ encUnary
    have hIu := (polyTime_rowQ_I.comp hq).prod (polyTime_rowQ_u.comp hq)
    have htop := polyTime_decodeTile_top.comp (hIu.prod hi)
    exact ComputableInPolyTime.decide_eq' htop (ComputableInPolyTime.const (encOut := encNat) 0)
  have hWm1 := ComputableInPolyTime.unary_sub.comp
    (polyTime_rowQ_W.prod (ComputableInPolyTime.const 1))
  have hfinL := polyTime_decodeTile.comp ((polyTime_rowQ_I.prod polyTime_rowQ_u).prod hWm1)
  have hfin := ComputableInPolyTime.decide_eq' hfinL (polyTime_inst_finalTile.comp polyTime_rowQ_I)
  exact ComputableInPolyTime.bool_and' hallTop hfin

private theorem polyTime_matchesVertically :
    ComputableInPolyTime
      (fun q : (ExpTilingInstance × ℕ) × List Bool × List Bool ↦
        matchesVertically q.1.1 q.1.2 q.2.1 q.2.2)
      (encEdgeArgs encTilingPar) encBool := by
  unfold matchesVertically encEdgeArgs
  have hP := ComputableInPolyTime.fst encTilingPar (encPair encBits encBits)
  have hI := (ComputableInPolyTime.fst encExpTilingInstance encUnary).comp hP
  have hW := (ComputableInPolyTime.snd encExpTilingInstance encUnary).comp hP
  have hu := (ComputableInPolyTime.fst encBits encBits).comp
    (ComputableInPolyTime.snd encTilingPar (encPair encBits encBits))
  have hv := (ComputableInPolyTime.snd encBits encBits).comp
    (ComputableInPolyTime.snd encTilingPar (encPair encBits encBits))
  refine ComputableInPolyTime.allWithInput (encA := encUnary)
    (ComputableInPolyTime.range.comp hW) ?_
  have hq := ComputableInPolyTime.fst (encPair encTilingPar (encPair encBits encBits)) encUnary
  have hi := ComputableInPolyTime.snd (encPair encTilingPar (encPair encBits encBits)) encUnary
  have hIu := (hI.comp hq).prod (hu.comp hq)
  have hIv := (hI.comp hq).prod (hv.comp hq)
  have hL := polyTime_decodeTile_top.comp (hIu.prod hi)
  have hR := polyTime_decodeTile_bottom.comp (hIv.prod hi)
  exact ComputableInPolyTime.decide_eq' hL hR

private theorem polyTime_tilingEdge :
    ComputableInPolyTime
      (fun q : (ExpTilingInstance × ℕ) × List Bool × List Bool ↦
        tilingEdge q.1 q.2.1 q.2.2)
      (encEdgeArgs encTilingPar) encBool := by
  unfold tilingEdge
  have hP := ComputableInPolyTime.fst encTilingPar (encPair encBits encBits)
  have hI := (ComputableInPolyTime.fst encExpTilingInstance encUnary).comp hP
  have hu := (ComputableInPolyTime.fst encBits encBits).comp
    (ComputableInPolyTime.snd encTilingPar (encPair encBits encBits))
  have hv := (ComputableInPolyTime.snd encBits encBits).comp
    (ComputableInPolyTime.snd encTilingPar (encPair encBits encBits))
  have hisSrc : ComputableInPolyTime
      (fun q : (ExpTilingInstance × ℕ) × List Bool × List Bool ↦
        decide (q.2.1.length = rowBitWidth q.1.1 q.1.2) && q.2.1.all (!·))
      (encEdgeArgs encTilingPar) encBool :=
    ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.decide_eq' (ComputableInPolyTime.length_bits.comp hu)
        (polyTime_rowBitWidth.comp hP))
      (ComputableInPolyTime.bitsAllWithInput hu
        (ComputableInPolyTime.bool_not.comp
          (ComputableInPolyTime.snd (encEdgeArgs encTilingPar) encBool)))
  have hisDst : ComputableInPolyTime
      (fun q : (ExpTilingInstance × ℕ) × List Bool × List Bool ↦
        decide (q.2.2.length = rowBitWidth q.1.1 q.1.2) && q.2.2.all id)
      (encEdgeArgs encTilingPar) encBool :=
    ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.decide_eq' (ComputableInPolyTime.length_bits.comp hv)
        (polyTime_rowBitWidth.comp hP))
      (ComputableInPolyTime.bitsAllWithInput hv
        (ComputableInPolyTime.snd (encEdgeArgs encTilingPar) encBool))
  have hnpos := ComputableInPolyTime.unary_lt.comp
    ((ComputableInPolyTime.const 0).prod (polyTime_inst_n.comp hI))
  have hfinMem : ComputableInPolyTime
      (fun q : (ExpTilingInstance × ℕ) × List Bool × List Bool ↦
        decide (q.1.1.finalTile ∈ q.1.1.tiles)) (encEdgeArgs encTilingPar) encBool :=
    ComputableInPolyTime.decide_mem (polyTime_inst_tiles.comp hI)
      (polyTime_inst_finalTile.comp hI)
  have hvalU := polyTime_isValidRow.comp (hP.prod hu)
  have hvalV := polyTime_isValidRow.comp (hP.prod hv)
  have hbotV := polyTime_isBottomRow.comp (hP.prod hv)
  have htopU := polyTime_isTopRow.comp (hP.prod hu)
  exact ComputableInPolyTime.bool_or'
    (ComputableInPolyTime.bool_or'
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.bool_and'
            (ComputableInPolyTime.bool_and' hisSrc hnpos) hfinMem) hvalV) hbotV)
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and' hvalU hvalV) polyTime_matchesVertically))
    (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hvalU htopU) hisDst)

/-- **Upper bound of Proposition 7 (`prop:tiling`)**: the `2^n`-tiling problem lies in
`EXPSPACE`. -/
theorem expTilingProblem_mem_EXPSPACE :
    ExpTilingProblem ∈ Cslib.Complexity.EXPSPACE encExpTilingInstance := by
  -- Step 1: Prepare Savitch arguments `(par, w, w, src, dst)` in exponential time/space via
  -- padding `(inst, 2 ^ inst.n)`.
  let mkArgs (p : ExpTilingInstance × ℕ) :
      (ExpTilingInstance × ℕ) × ℕ × ℕ × List Bool × List Bool :=
    let w := rowBitWidth p.1 p.2
    (p, w, w, List.replicate w false, List.replicate w true)
  have hmkArgs : ComputableInPolyTime mkArgs encTilingPar (encArgs encTilingPar) := by
    unfold mkArgs encArgs
    have hw := polyTime_rowBitWidth
    have hsrc := (ComputableInPolyTime.bitsReplicate false).comp hw
    have hdst := (ComputableInPolyTime.bitsReplicate true).comp hw
    exact (ComputableInPolyTime.id' (encIn := encTilingPar)).prod
      (hw.prod (hw.prod (hsrc.prod hdst)))
  obtain ⟨Cin, Din, hinO⟩ := hmkArgs.exists_computableInO_pad polyTime_inst_n
  obtain ⟨Te, Se, -, hSe, hedgeO⟩ := polyTime_tilingEdge.exists_computableInO
  obtain ⟨cs, ds, hcs⟩ := hSe.exists_le
  -- Step 2: Run Savitch's midpoint recursion on `tilingEdge`.
  have hsav := computableInO_savitch hedgeO hinO
    (fun inst ↦ List.length_replicate) (fun inst ↦ List.length_replicate)
  have hset : ExpTilingProblem =
      { inst | savitch (tilingEdge (inst, 2 ^ inst.n))
        (rowBitWidth inst (2 ^ inst.n)) (rowBitWidth inst (2 ^ inst.n))
        (List.replicate (rowBitWidth inst (2 ^ inst.n)) false)
        (List.replicate (rowBitWidth inst (2 ^ inst.n)) true) = true } := by
    ext inst
    exact (tilingEdge_step_rel inst).symm
  rw [hset]
  -- Step 3: Bound the Savitch space usage by `2 ^ poly(|inst|)`.
  have hinst_n_le : ∀ inst : ExpTilingInstance, inst.n ≤ (encExpTilingInstance inst).length := by
    intro inst
    change inst.n ≤ (encPair encUnary (encPair (encList encWangTile) encWangTile)
      (inst.n, (inst.tiles, inst.finalTile))).length
    simp only [length_encPair, encUnary_apply, List.length_replicate]
    omega
  have hb_le : ∀ inst : ExpTilingInstance,
      tileBitWidth inst ≤ (encExpTilingInstance inst).length + 1 := by
    intro inst
    have hlen : inst.tiles.length ≤ (encList encWangTile inst.tiles).length := by
      induction inst.tiles with
      | nil => simp
      | cons _ _ ih => simp [encList_cons, length_frame]; omega
    have hsize : inst.tiles.length.size ≤ inst.tiles.length := Nat.size_le_self _
    have henc : (encList encWangTile inst.tiles).length ≤ (encExpTilingInstance inst).length := by
      change (encList encWangTile inst.tiles).length ≤
        (encPair encUnary (encPair (encList encWangTile) encWangTile)
          (inst.n, (inst.tiles, inst.finalTile))).length
      simp only [length_encPair]
      omega
    unfold tileBitWidth
    omega
  -- Choose a polynomial exponent `E(L) = E'(L) + 2` dominating every term in the Savitch bound.
  let E' (L : ℕ) : ℕ := Cin + cs + (Din + ds + 4) * (3 * L + 7)
  let E (L : ℕ) : ℕ := E' L + 2
  have hE_poly : Cslib.PolynomiallyBounded E := by
    dsimp only [E, E']
    fun_prop
  refine DSPACE_two_pow_subset_EXPSPACE hE_poly
    (setOf_mem_DSPACE_of_computableInO hsav fun inst ↦ ?_)
  set L := (encExpTilingInstance inst).length
  set W := 2 ^ inst.n
  set w := rowBitWidth inst W
  have hnL : inst.n ≤ L := hinst_n_le inst
  have hbL : tileBitWidth inst ≤ L + 1 := hb_le inst
  have hWL : W ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hnL
  have hL2 : L + 1 ≤ 2 ^ L := Nat.lt_two_pow_self
  have hw_le : w ≤ 2 ^ (2 * L + 2) := by
    have h1 : W * tileBitWidth inst ≤ 2 ^ L * 2 ^ L := Nat.mul_le_mul hWL (hbL.trans hL2)
    have h2 : 2 ^ L * 2 ^ L = 2 ^ (2 * L) := by rw [← pow_add, two_mul]
    have h3 : 2 ≤ 2 ^ (2 * L + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (2 * L + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h4 : 2 ^ (2 * L) ≤ 2 ^ (2 * L + 1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have h5 : 2 ^ (2 * L + 1) + 2 ^ (2 * L + 1) = 2 ^ (2 * L + 2) := by ring
    dsimp only [w, rowBitWidth]
    omega
  have hpar_le : (encTilingPar (inst, W)).length ≤ 2 ^ (2 * L + 2) := by
    simp only [encTilingPar, length_encPair, encUnary_apply, List.length_replicate]
    have h2L : 2 * L + 1 ≤ 2 * 2 ^ L := by omega
    have h3 : 2 * 2 ^ L + 2 ^ L ≤ 2 ^ (2 * L + 2) := by
      have : 4 * 2 ^ L = 2 ^ (L + 2) := by ring
      have : 2 ^ (L + 2) ≤ 2 ^ (2 * L + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    omega
  have hedge_le : edgeMax Se (inst, W) w ≤ cs * (5 * 2 ^ (2 * L + 2) + 4) ^ ds := by
    refine listMax_le fun u hu ↦ listMax_le fun v hv ↦ ?_
    refine (hcs _).trans (Nat.mul_le_mul_left cs (Nat.pow_le_pow_left ?_ ds))
    have hpar_len : 2 * L + 1 + W ≤ 2 ^ (2 * L + 2) := by
      have h' := hpar_le
      simp only [encTilingPar, length_encPair, encUnary_apply, List.length_replicate] at h'
      exact h'
    simp only [encEdgeArgs, length_encPair, encBits_apply, encUnary_apply, List.length_replicate,
      Cslib.BitString.mem_enumList.mp hu, Cslib.BitString.mem_enumList.mp hv]
    omega
  have hbase_le : 5 * 2 ^ (2 * L + 2) + 4 ≤ 2 ^ (2 * L + 5) := by
    have hpow : 2 ^ (2 * L + 5) = 8 * 2 ^ (2 * L + 2) := by ring
    have hge4 : 4 ≤ 2 ^ (2 * L + 2) :=
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (2 * L + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hpow_edge : (5 * 2 ^ (2 * L + 2) + 4) ^ ds ≤ 2 ^ (ds * (2 * L + 5)) := by
    calc (5 * 2 ^ (2 * L + 2) + 4) ^ ds
        ≤ (2 ^ (2 * L + 5)) ^ ds := Nat.pow_le_pow_left hbase_le ds
      _ = 2 ^ (ds * (2 * L + 5)) := by rw [← pow_mul, Nat.mul_comm]
  have hSin_le : Cin * 2 ^ (Din * inst.n) * (L + 1) ^ Din ≤
      Cin * 2 ^ (Din * (2 * L)) := by
    have h1 : 2 ^ (Din * inst.n) ≤ 2 ^ (Din * L) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left Din hnL)
    have h2 : (L + 1) ^ Din ≤ 2 ^ (Din * L) := by
      calc (L + 1) ^ Din ≤ (2 ^ L) ^ Din := Nat.pow_le_pow_left hL2 Din
        _ = 2 ^ (Din * L) := by rw [← pow_mul, Nat.mul_comm]
    calc Cin * 2 ^ (Din * inst.n) * (L + 1) ^ Din
        ≤ Cin * 2 ^ (Din * L) * 2 ^ (Din * L) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left Cin h1) h2
      _ = Cin * 2 ^ (Din * (2 * L)) := by
          rw [Nat.mul_assoc, ← pow_add, show Din * L + Din * L = Din * (2 * L) by ring]
  -- Combine all four terms cleanly into `2 ^ E L = 4 * 2 ^ (E' L)`.
  have h1 : Cin * 2 ^ (Din * inst.n) * (L + 1) ^ Din ≤ 2 ^ E' L := by
    refine hSin_le.trans ?_
    calc Cin * 2 ^ (Din * (2 * L))
        ≤ 2 ^ Cin * 2 ^ (Din * (2 * L)) := Nat.mul_le_mul_right _ (Nat.lt_two_pow_self.le)
      _ = 2 ^ (Cin + Din * (2 * L)) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ E' L := Nat.pow_le_pow_right (by norm_num) (by dsimp only [E']; nlinarith)
  have h2 : (w + 1) * (w + w + 1) ≤ 2 ^ E' L := by
    have hq : (w + 1) * (w + w + 1) ≤ 2 ^ (4 * L + 7) := by
      have ha : w + 1 ≤ 2 ^ (2 * L + 3) := by
        have : 2 ^ (2 * L + 3) = 2 * 2 ^ (2 * L + 2) := by ring
        have : 1 ≤ 2 ^ (2 * L + 2) := Nat.one_le_two_pow
        omega
      have hb : w + w + 1 ≤ 2 ^ (2 * L + 4) := by
        have : 2 ^ (2 * L + 4) = 4 * 2 ^ (2 * L + 2) := by ring
        have : 1 ≤ 2 ^ (2 * L + 2) := Nat.one_le_two_pow
        omega
      calc (w + 1) * (w + w + 1)
          ≤ 2 ^ (2 * L + 3) * 2 ^ (2 * L + 4) := Nat.mul_le_mul ha hb
        _ = 2 ^ (4 * L + 7) := by rw [← pow_add]; congr 1; omega
    exact hq.trans (Nat.pow_le_pow_right (by norm_num) (by dsimp only [E']; nlinarith))
  have h3 : (encTilingPar (inst, W)).length ≤ 2 ^ E' L :=
    hpar_le.trans (Nat.pow_le_pow_right (by norm_num) (by dsimp only [E']; nlinarith))
  have h4 : edgeMax Se (inst, W) w ≤ 2 ^ E' L := by
    refine hedge_le.trans ?_
    calc cs * (5 * 2 ^ (2 * L + 2) + 4) ^ ds
        ≤ 2 ^ cs * 2 ^ (ds * (2 * L + 5)) :=
          Nat.mul_le_mul (Nat.lt_two_pow_self.le) hpow_edge
      _ = 2 ^ (cs + ds * (2 * L + 5)) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ E' L := Nat.pow_le_pow_right (by norm_num) (by dsimp only [E']; nlinarith)
  have h4pow : 2 ^ E' L + 2 ^ E' L + 2 ^ E' L + 2 ^ E' L = 2 ^ E L := by
    dsimp only [E]
    rw [pow_add]
    ring
  omega

end Papers.arxiv_2510_19315
