module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Kucherov, Yakov Nekrich, "Online
   computation of normalized substring complexity", arXiv:2510.16454,
   https://arxiv.org/abs/2510.16454. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.List.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Ping-Pong Shadow-Half Tree for Worst-Case Order Maintenance

This module formalizes the height-indexed **Ping-Pong Shadow-Half Tree** `PPNode H`, a purely
functional 32-way balanced tag tree of height `H` (16 children on the left half `side = false` and
16 children on the right half `side = true` at every internal node) supporting:
* `insertAtLeaf`: inserting a new handle immediately after an existing handle in its leaf bucket
  in `O(H)` atomic steps,
* `advanceAtDepth`: advancing (or starting) the incremental shadow-half rebalance job at one depth
  `d < H` along a leaf's root-to-leaf path by up to `S = 16` element moves in `O(H)` atomic steps,
* `comparePos`: comparing two handles in `O(1)` worst-case time via their flat `(tag, loc)` pair.

When `advanceAtDepth` is executed across all depths `d = 0, 1, ..., H - 1` after an insertion (in
particular, spread one depth per step over `H` external insertions in `OrderMaintenance.lean`),
every leaf bucket stays bounded by `cap 0 = 32`, every internal node at height `h` stays bounded
by `cap h = 32 * 2^h`, and every individual micro-step preserves the in-order element sequence
`toList` identically.

## Main definitions
* `PPJob`: incremental shadow-half rebalance job state `(moved, ins)`.
* `PPNode h`: height-`h` ping-pong shadow-half tree.
* `canonTag`, `canonTagLeft`, `slotOf`: exact power-of-2 canonical target tag arithmetic.
* `PPNode.insertAtLeaf`, `PPNode.advanceSelf`, `PPNode.stepAtDepth`, `PPNode.insertAndRebalance`.
* `PingPongTree H`: bundled tree together with its `O(1)` lookup table `pos : Array (ℕ × ℕ)`.

## Main results
* `PPNode.toList_popExtreme`: popping the rightmost/leftmost element matches `List.dropLast`/`tail`.
* `PPNode.toList_pushCanon`: inserting at a frontier-bounded canonical slot preserves `toList`.
* `PPNode.toList_moveOne`: every atomic rebalance move leaves `toList` identically equal.
* `PPNode.valid_insertAndRebalance`: full preservation of capacity, leaf bound `≤ 32`, idle-half
  purity, frontier monotonicity, and single-writer exclusivity.
* `PingPongTree.stepCost_le`: exact `O(H)` worst-case atomic step bound per depth-step.
-/

namespace Papers.arxiv_2510_16454

public section

/-! ### Capacity, Tag, and Canonical Slot Arithmetic -/

/-- Node capacity at height `h`: `cap h = 32 * 2^h` (so `cap 0 = 32`, `cap (h + 1) = 2 * cap h`). -/
@[expose] def ppCap (h : ℕ) : ℕ := 32 * 2 ^ h

lemma ppCap_zero : ppCap 0 = 32 := rfl

lemma ppCap_succ (h : ℕ) : ppCap (h + 1) = 2 * ppCap h := by
  simp only [ppCap, pow_succ]; ring

lemma ppCap_pos (h : ℕ) : 0 < ppCap h := by
  unfold ppCap; positivity

lemma ppCap_div_two (h : ℕ) : ppCap h / 2 = 16 * 2 ^ h := by
  unfold ppCap; omega

lemma ppCap_div_four (h : ℕ) : ppCap h / 4 = 8 * 2 ^ h := by
  unfold ppCap; omega

/-- Child slot index in `Fin 32` for half `side` (`false` = `0..15`, `true` = `16..31`) and
offset `d : Fin 16`. -/
@[expose] def halfSlot (side : Bool) (d : Fin 16) : Fin 32 :=
  ⟨(if side then 16 else 0) + d.val, by cases side <;> simp <;> omega⟩

@[simp] lemma halfSlot_val_false (d : Fin 16) : (halfSlot false d).val = d.val := by
  simp [halfSlot]

@[simp] lemma halfSlot_val_true (d : Fin 16) : (halfSlot true d).val = 16 + d.val := by
  simp [halfSlot]

lemma halfSlot_injective (side : Bool) : Function.Injective (halfSlot side) := by
  intro d₁ d₂ h
  have hv := congrArg Fin.val h
  cases side <;> simp only [halfSlot_val_false, halfSlot_val_true] at hv <;>
    exact Fin.ext (by omega)

lemma halfSlot_ne_neg (side : Bool) (d₁ d₂ : Fin 16) :
    halfSlot side d₁ ≠ halfSlot (!side) d₂ := by
  intro h
  have hv := congrArg Fin.val h
  cases side <;> simp at hv <;> omega

lemma fin32_eq_halfSlot (i : Fin 32) :
    (∃ d : Fin 16, i = halfSlot false d) ∨ (∃ d : Fin 16, i = halfSlot true d) := by
  by_cases h : i.val < 16
  · exact Or.inl ⟨⟨i.val, h⟩, Fin.ext (by simp)⟩
  · exact Or.inr ⟨⟨i.val - 16, by omega⟩, Fin.ext (by simp; omega)⟩

/-- Exact offset in `[0 .. 16^(h+1) - 1]` for move index `m < 2 * ppCap (h + 1)`:
* at `h = 0` (height 1): `m / 8` (8 elements per leaf bucket),
* at `h ≥ 1` (height `h + 1 ≥ 2`): `m * 8 ^ (h - 1)` (exact power-of-2 spacing, zero rounding!). -/
@[expose] def ppOffset (h m : ℕ) : ℕ :=
  match h with
  | 0 => m / 8
  | h' + 1 => m * 8 ^ h'

lemma ppOffset_mono (h : ℕ) {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) :
    ppOffset h m₁ ≤ ppOffset h m₂ := by
  cases h with
  | zero => exact Nat.div_le_div_right hle
  | succ h' => exact Nat.mul_le_mul_right _ hle

lemma ppOffset_lt (h m : ℕ) (hm : m < 2 * ppCap (h + 1)) :
    ppOffset h m < 16 ^ (h + 1) := by
  cases h with
  | zero =>
    simp only [ppOffset, ppCap] at hm ⊢; omega
  | succ h' =>
    simp only [ppOffset, ppCap] at hm ⊢
    have h1 : 2 * (32 * 2 ^ (h' + 1 + 1)) = 256 * 2 ^ h' := by
      rw [pow_succ, pow_succ]; ring
    rw [h1] at hm
    have h2 : 256 * 2 ^ h' * 8 ^ h' = 16 ^ (h' + 1 + 1) := by
      have : (16 : ℕ) = 2 * 8 := by norm_num
      rw [pow_succ, pow_succ, this, mul_pow]; ring
    calc m * 8 ^ h' < (256 * 2 ^ h') * 8 ^ h' :=
          Nat.mul_lt_mul_of_pos_right hm (by positivity)
      _ = 16 ^ (h' + 1 + 1) := h2

/-- Canonical slot index in `[0 .. 16^(h+1) - 1]` written by move `m` when draining `srcSide`:
* `srcSide = false` (`0 → 1`): right-to-left `16^(h+1) - 1 - ppOffset h m`,
* `srcSide = true` (`1 → 0`): left-to-right `ppOffset h m`. -/
@[expose] def slotOf (h : ℕ) (srcSide : Bool) (m : ℕ) : ℕ :=
  if srcSide then ppOffset h m else 16 ^ (h + 1) - 1 - ppOffset h m

lemma slotOf_lt (h : ℕ) (srcSide : Bool) (m : ℕ) (hm : m < 2 * ppCap (h + 1)) :
    slotOf h srcSide m < 16 ^ (h + 1) := by
  have hlt := ppOffset_lt h m hm
  have hpos : 0 < 16 ^ (h + 1) := by positivity
  unfold slotOf
  cases srcSide <;> simp <;> omega

lemma slotOf_anti_false (h : ℕ) {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) :
    slotOf h false m₂ ≤ slotOf h false m₁ := by
  simp only [slotOf, Bool.false_eq_true, ↓reduceIte]
  have := ppOffset_mono h hle
  omega

lemma slotOf_mono_true (h : ℕ) {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) :
    slotOf h true m₁ ≤ slotOf h true m₂ := by
  simp only [slotOf, ↓reduceIte]
  exact ppOffset_mono h hle

/-- Canonical left-side tag (`side = false` at every level `< h`) corresponding to base-16 index
`idx < 16 ^ h`. -/
@[expose] def canonTagLeft : (h : ℕ) → ℕ → ℕ
  | 0, _ => 0
  | h + 1, idx => (idx / 16 ^ h) * 32 ^ h + canonTagLeft h (idx % 16 ^ h)

lemma canonTagLeft_lt : ∀ (h idx : ℕ), idx < 16 ^ h → canonTagLeft h idx < 32 ^ h
  | 0, _, _ => by simp [canonTagLeft]
  | h + 1, idx, hidx => by
    simp only [canonTagLeft]
    have hq : idx / 16 ^ h < 16 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      simpa [pow_succ, mul_comm] using hidx
    have hr : idx % 16 ^ h < 16 ^ h := Nat.mod_lt _ (by positivity)
    have ih := canonTagLeft_lt h (idx % 16 ^ h) hr
    have h32 : 32 ^ (h + 1) = 32 * 32 ^ h := by rw [pow_succ, mul_comm]
    rw [h32]
    nlinarith

lemma canonTagLeft_div_lt_16 : ∀ (h idx : ℕ), idx < 16 ^ (h + 1) →
    canonTagLeft (h + 1) idx / 32 ^ h = idx / 16 ^ h ∧
    canonTagLeft (h + 1) idx % 32 ^ h = canonTagLeft h (idx % 16 ^ h) := by
  intro h idx hidx
  have hr : idx % 16 ^ h < 16 ^ h := Nat.mod_lt _ (by positivity)
  have hlt := canonTagLeft_lt h (idx % 16 ^ h) hr
  have h32pos : 0 < 32 ^ h := by positivity
  simp only [canonTagLeft]
  constructor
  · rw [mul_comm (idx / 16 ^ h) (32 ^ h), Nat.mul_add_div h32pos,
      Nat.div_eq_of_lt hlt, Nat.add_zero]
  · rw [mul_comm (idx / 16 ^ h) (32 ^ h), Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

lemma canonTagLeft_mono : ∀ (h : ℕ) {a b : ℕ}, a ≤ b → b < 16 ^ h →
    canonTagLeft h a ≤ canonTagLeft h b
  | 0, _, _, _, _ => le_rfl
  | h + 1, a, b, hab, hb => by
    simp only [canonTagLeft]
    have h16 : 0 < 16 ^ h := by positivity
    have hq : a / 16 ^ h ≤ b / 16 ^ h := Nat.div_le_div_right hab
    rcases hq.eq_or_lt with hqeq | hqlt
    · rw [hqeq]
      have hrm : a % 16 ^ h ≤ b % 16 ^ h := by
        have ha := Nat.div_add_mod a (16 ^ h)
        have hbm := Nat.div_add_mod b (16 ^ h)
        rw [hqeq] at ha; omega
      exact Nat.add_le_add_left (canonTagLeft_mono h hrm (Nat.mod_lt _ h16)) _
    · have ha_r := canonTagLeft_lt h (a % 16 ^ h) (Nat.mod_lt _ h16)
      have hmul : (a / 16 ^ h + 1) * 32 ^ h ≤ (b / 16 ^ h) * 32 ^ h :=
        Nat.mul_le_mul_right _ hqlt
      nlinarith

lemma canonTagLeft_strictMono : ∀ (h : ℕ) {a b : ℕ}, a < b → b < 16 ^ h →
    canonTagLeft h a < canonTagLeft h b
  | 0, _, _, hab, hb => by simp at hb; omega
  | h + 1, a, b, hab, hb => by
    simp only [canonTagLeft]
    have h16 : 0 < 16 ^ h := by positivity
    have hq : a / 16 ^ h ≤ b / 16 ^ h := Nat.div_le_div_right (le_of_lt hab)
    rcases hq.eq_or_lt with hqeq | hqlt
    · rw [hqeq]
      have hrm : a % 16 ^ h < b % 16 ^ h := by
        have ha := Nat.div_add_mod a (16 ^ h)
        have hbm := Nat.div_add_mod b (16 ^ h)
        rw [hqeq] at ha; omega
      exact Nat.add_lt_add_left (canonTagLeft_strictMono h hrm (Nat.mod_lt _ h16)) _
    · have ha_r := canonTagLeft_lt h (a % 16 ^ h) (Nat.mod_lt _ h16)
      have hmul : (a / 16 ^ h + 1) * 32 ^ h ≤ (b / 16 ^ h) * 32 ^ h :=
        Nat.mul_le_mul_right _ hqlt
      nlinarith

/-- Canonical leaf tag at height `h + 1` in half `destSide` for canonical index `idx < 16^(h+1)`. -/
@[expose] def canonTag (h : ℕ) (destSide : Bool) (idx : ℕ) : ℕ :=
  ((if destSide then 16 else 0) + idx / 16 ^ h) * 32 ^ h + canonTagLeft h (idx % 16 ^ h)

lemma canonTag_lt (h : ℕ) (destSide : Bool) (idx : ℕ) (hidx : idx < 16 ^ (h + 1)) :
    canonTag h destSide idx < 32 ^ (h + 1) := by
  simp only [canonTag]
  have hq : idx / 16 ^ h < 16 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    simpa [pow_succ, mul_comm] using hidx
  have hr : canonTagLeft h (idx % 16 ^ h) < 32 ^ h :=
    canonTagLeft_lt h _ (Nat.mod_lt _ (by positivity))
  have h32 : 32 ^ (h + 1) = 32 * 32 ^ h := by rw [pow_succ, mul_comm]
  rw [h32]
  cases destSide <;> simp <;> nlinarith

lemma canonTag_div_mod (h : ℕ) (destSide : Bool) (idx : ℕ) :
    canonTag h destSide idx / 32 ^ h = (if destSide then 16 else 0) + idx / 16 ^ h ∧
    canonTag h destSide idx % 32 ^ h = canonTagLeft h (idx % 16 ^ h) := by
  have hr : canonTagLeft h (idx % 16 ^ h) < 32 ^ h :=
    canonTagLeft_lt h _ (Nat.mod_lt _ (by positivity))
  have h32pos : 0 < 32 ^ h := by positivity
  simp only [canonTag]
  constructor
  · rw [mul_comm _ (32 ^ h), Nat.mul_add_div h32pos, Nat.div_eq_of_lt hr, Nat.add_zero]
  · rw [mul_comm _ (32 ^ h), Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

lemma canonTag_mono (h : ℕ) (destSide : Bool) {a b : ℕ} (hab : a ≤ b) :
    canonTag h destSide a ≤ canonTag h destSide b := by
  simp only [canonTag]
  have h16 : 0 < 16 ^ h := by positivity
  have hq : a / 16 ^ h ≤ b / 16 ^ h := Nat.div_le_div_right hab
  rcases hq.eq_or_lt with hqeq | hqlt
  · rw [hqeq]
    have hrm : a % 16 ^ h ≤ b % 16 ^ h := by
      have ha := Nat.div_add_mod a (16 ^ h)
      have hbm := Nat.div_add_mod b (16 ^ h)
      rw [hqeq] at ha; omega
    exact Nat.add_le_add_left (canonTagLeft_mono h hrm (Nat.mod_lt _ h16)) _
  · have ha_r := canonTagLeft_lt h (a % 16 ^ h) (Nat.mod_lt _ h16)
    have hmul : ((if destSide then 16 else 0) + a / 16 ^ h + 1) * 32 ^ h ≤
        ((if destSide then 16 else 0) + b / 16 ^ h) * 32 ^ h :=
      Nat.mul_le_mul_right _ (by omega)
    nlinarith

/-! ### Exact Power-of-2 Counting Bounds for Canonical Block Hits -/

private lemma nodup_length_le_of_subset {l₁ l₂ : List ℕ}
    (hnd : l₁.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) : l₁.length ≤ l₂.length := by
  induction l₁ generalizing l₂ with
  | nil => exact Nat.zero_le _
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    have ha : a ∈ l₂ := hsub a List.mem_cons_self
    have hrest : ∀ x ∈ rest, x ∈ l₂.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => hnd.1 (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem _ hx))
    have hle := ih hnd.2 hrest
    have hlen : (l₂.erase a).length + 1 = l₂.length := by
      rw [List.length_erase_of_mem ha]
      have := List.length_pos_of_mem ha; omega
    simp only [List.length_cons]; omega

/-- Number of moves `m < moved` whose `ppOffset h m` falls in the aligned block
`[q * 16^k, (q + 1) * 16^k)` (where `k ≤ h`). -/
@[expose] def blockHits (h k q moved : ℕ) : ℕ :=
  (List.range moved).countP fun m => decide (ppOffset h m / 16 ^ k = q)

/-- Exact bound on the number of moves `m < moved` landing in any height-`k` block (`k ≤ h`) of a
height-`h + 1` ping-pong job: at most `max 1 (ppCap k / 4)` when `k = h`, and at most
`max 1 (ppCap k / 32)` when `k < h`! -/
lemma blockHits_le_of_eq (h q moved : ℕ) :
    blockHits h h q moved ≤ ppCap h / 4 := by
  unfold blockHits
  cases h with
  | zero =>
    have hsub : ((List.range moved).filter fun m => decide (m / 8 = q)).Nodup :=
      List.nodup_range.filter _
    have hsub2 : ∀ m ∈ (List.range moved).filter (fun m => decide (m / 8 = q)),
        m ∈ (List.range 8).map (fun r => 8 * q + r) := by
      intro m hm
      rw [List.mem_filter, decide_eq_true_eq] at hm
      rw [List.mem_map]
      refine ⟨m % 8, List.mem_range.mpr (Nat.mod_lt m (by omega)), ?_⟩
      have := Nat.div_add_mod m 8; rw [hm.2] at this; omega
    have hle := nodup_length_le_of_subset hsub hsub2
    rw [List.countP_eq_length_filter]
    simpa [ppOffset, ppCap] using hle
  | succ h' =>
    set D := 16 * 2 ^ h'
    have hD_pos : 0 < D := by positivity
    have h16_eq : 16 ^ (h' + 1) = D * 8 ^ h' := by
      have : (16 : ℕ) = 2 * 8 := by norm_num
      rw [pow_succ, this, mul_pow]; dsimp [D]; ring
    have hdiv_eq : ∀ m, ppOffset (h' + 1) m / 16 ^ (h' + 1) = m / D := by
      intro m
      simp only [ppOffset, h16_eq]
      exact Nat.mul_div_mul_right m D (by positivity)
    have hsub : ((List.range moved).filter fun m => decide (m / D = q)).Nodup :=
      List.nodup_range.filter _
    have hsub2 : ∀ m ∈ (List.range moved).filter (fun m => decide (m / D = q)),
        m ∈ (List.range D).map (fun r => D * q + r) := by
      intro m hm
      rw [List.mem_filter, decide_eq_true_eq] at hm
      rw [List.mem_map]
      refine ⟨m % D, List.mem_range.mpr (Nat.mod_lt m hD_pos), ?_⟩
      have := Nat.div_add_mod m D; rw [hm.2] at this; omega
    have hle := nodup_length_le_of_subset hsub hsub2
    rw [List.countP_eq_length_filter]
    have hcongr : (List.range moved).filter
        (fun m => decide (ppOffset (h' + 1) m / 16 ^ (h' + 1) = q)) =
        (List.range moved).filter (fun m => decide (m / D = q)) := by
      congr 1; ext m; simp [hdiv_eq]
    rw [hcongr]
    have hcap : ppCap (h' + 1) / 4 = D := by
      rw [ppCap_div_four, pow_succ]; dsimp [D]; ring
    rw [hcap]
    simpa using hle

/-- Stronger bound when `k < h` (at least 2 levels below the active writer at height `h + 1`):
at most `max 1 (ppCap k / 32)` moves ever land in a height-`k` block! -/
lemma blockHits_le_of_lt {h k : ℕ} (hkh : k < h) (q moved : ℕ) :
    blockHits h k q moved ≤ max 1 (ppCap k / 32) := by
  unfold blockHits
  obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
  by_cases hle_pow : 16 ^ k ≤ 8 ^ h'
  · rw [List.countP_eq_length_filter]
    have hnodup : ((List.range moved).filter
        fun m => decide (ppOffset (h' + 1) m / 16 ^ k = q)).Nodup :=
      List.nodup_range.filter _
    have hsub : ∀ m₁ m₂,
        m₁ ∈ (List.range moved).filter (fun m => decide (ppOffset (h' + 1) m / 16 ^ k = q)) →
        m₂ ∈ (List.range moved).filter (fun m => decide (ppOffset (h' + 1) m / 16 ^ k = q)) →
        m₁ = m₂ := by
      intro m₁ m₂ hm₁ hm₂
      rw [List.mem_filter, decide_eq_true_eq] at hm₁ hm₂
      simp only [ppOffset] at hm₁ hm₂
      have h16 : 0 < 16 ^ k := by positivity
      have h1 := Nat.div_add_mod (m₁ * 8 ^ h') (16 ^ k)
      have h2 := Nat.div_add_mod (m₂ * 8 ^ h') (16 ^ k)
      rw [hm₁.2] at h1; rw [hm₂.2] at h2
      have hm1_mod := Nat.mod_lt (m₁ * 8 ^ h') h16
      have hm2_mod := Nat.mod_lt (m₂ * 8 ^ h') h16
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have : m₁ * 8 ^ h' + 8 ^ h' ≤ m₂ * 8 ^ h' := by
          have := Nat.mul_le_mul_right (8 ^ h') hlt; linarith
        omega
      · have : m₂ * 8 ^ h' + 8 ^ h' ≤ m₁ * 8 ^ h' := by
          have := Nat.mul_le_mul_right (8 ^ h') hgt; linarith
        omega
    have hlen : ((List.range moved).filter
        (fun m => decide (ppOffset (h' + 1) m / 16 ^ k = q))).length ≤ 1 := by
      cases hf : (List.range moved).filter (fun m => decide (ppOffset (h' + 1) m / 16 ^ k = q)) with
      | nil => simp
      | cons a rest =>
        cases rest with
        | nil => simp
        | cons b rest' =>
          have ha : a ∈ a :: b :: rest' := by simp
          have hb : b ∈ a :: b :: rest' := by simp
          rw [← hf] at ha hb
          have hab := hsub a b ha hb
          rw [hf, List.nodup_cons] at hnodup
          exact absurd (hab ▸ by simp) hnodup.1
    exact le_trans hlen (le_max_left _ _)
  · have hlt_pow : 8 ^ h' < 16 ^ k := Nat.lt_of_not_ge hle_pow
    have h34 : 3 * h' < 4 * k := by
      have h8 : 8 ^ h' = 2 ^ (3 * h') := by rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul]
      have h16 : 16 ^ k = 2 ^ (4 * k) := by rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul]
      rw [h8, h16] at hlt_pow
      exact (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt_pow
    set D := 2 ^ (4 * k - 3 * h')
    have hD_pos : 0 < D := by positivity
    have h16_eq : 16 ^ k = D * 8 ^ h' := by
      have h8 : 8 ^ h' = 2 ^ (3 * h') := by rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul]
      have h16 : 16 ^ k = 2 ^ (4 * k) := by rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul]
      rw [h8, h16]; dsimp [D]; rw [← pow_add]; congr 1; omega
    have hdiv_eq : ∀ m, ppOffset (h' + 1) m / 16 ^ k = m / D := by
      intro m; simp only [ppOffset, h16_eq]; exact Nat.mul_div_mul_right m D (by positivity)
    have hsub : ((List.range moved).filter fun m => decide (m / D = q)).Nodup :=
      List.nodup_range.filter _
    have hsub2 : ∀ m ∈ (List.range moved).filter (fun m => decide (m / D = q)),
        m ∈ (List.range D).map (fun r => D * q + r) := by
      intro m hm
      rw [List.mem_filter, decide_eq_true_eq] at hm
      rw [List.mem_map]
      refine ⟨m % D, List.mem_range.mpr (Nat.mod_lt m hD_pos), ?_⟩
      have := Nat.div_add_mod m D; rw [hm.2] at this; omega
    have hle := nodup_length_le_of_subset hsub hsub2
    rw [List.countP_eq_length_filter]
    have hcongr : (List.range moved).filter
        (fun m => decide (ppOffset (h' + 1) m / 16 ^ k = q)) =
        (List.range moved).filter (fun m => decide (m / D = q)) := by
      congr 1; ext m; simp [hdiv_eq]
    rw [hcongr]
    have hD_le : D ≤ ppCap k / 32 := by
      have hcap32 : ppCap k / 32 = 2 ^ k := by unfold ppCap; omega
      rw [hcap32]; dsimp [D]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    exact le_trans (by simpa using hle) (le_trans hD_le (le_max_right _ _))

/-! ### Height-Indexed Ping-Pong Shadow-Half Tree `PPNode` -/

/-- State of an active incremental shadow-half rebalance job on an internal node. -/
@[ext] structure PPJob where
  /-- Number of elements already moved from `side` into `!side`. -/
  moved : ℕ
  /-- Number of external insertions into this node since the job started. -/
  ins : ℕ
  deriving DecidableEq

/-- Internal node of a ping-pong shadow-half tree storing total count `cnt`,
current active/source half `side`, optional incremental rebalance job `job`,
and 32 optional children `ch : Fin 32 → Option Child`. -/
@[ext] structure PPBranch (Child : Type) where
  /-- Cached total number of elements in this subtree. -/
  cnt : ℕ
  /-- Active source half (`false` = slots `0..15`, `true` = slots `16..31`). -/
  side : Bool
  /-- Optional active incremental migration job into the shadow half. -/
  job : Option PPJob
  /-- Array of 32 optional child subtrees. -/
  ch : Fin 32 → Option Child

/-- Height-indexed 32-way ping-pong shadow-half tree:
* at height `0`: a leaf bucket `List ℕ` of element IDs (size `≤ 32`),
* at height `h + 1`: a `PPBranch (PPNode h)`. -/
@[expose] def PPNode : ℕ → Type
  | 0 => List ℕ
  | h + 1 => PPBranch (PPNode h)

namespace PPNode

/-- Leaf node constructor (`PPNode 0 = List ℕ`). -/
@[match_pattern] abbrev leaf (elems : List ℕ) : PPNode 0 := elems

/-- Internal branch node constructor (`PPNode (h + 1) = PPBranch (PPNode h)`). -/
@[match_pattern] abbrev branch {h : ℕ} (cnt : ℕ) (side : Bool) (job : Option PPJob)
    (ch : Fin 32 → Option (PPNode h)) : PPNode (h + 1) :=
  PPBranch.mk cnt side job ch

/-- Cached element count of a node (`0` for `none`). -/
@[expose] def cntOf : {h : ℕ} → PPNode h → ℕ
  | 0, leaf es => es.length
  | _ + 1, branch c _ _ _ => c

/-- Count of an optional child node. -/
@[expose] def optCnt {h : ℕ} : Option (PPNode h) → ℕ
  | none => 0
  | some t => t.cntOf

/-- Total count in one half (`side = false` for `0..15`, `side = true` for `16..31`). -/
@[expose] def halfCnt {h : ℕ} (ch : Fin 32 → Option (PPNode h)) (side : Bool) : ℕ :=
  (List.finRange 16).foldl (fun acc d => acc + optCnt (ch (halfSlot side d))) 0

/-- Total count across all 32 children. -/
@[expose] def allCnt {h : ℕ} (ch : Fin 32 → Option (PPNode h)) : ℕ :=
  (List.finRange 32).foldl (fun acc i => acc + optCnt (ch i)) 0

lemma foldl_add_eq_sum {α : Type*} (l : List α) (f : α → ℕ) (init : ℕ) :
    l.foldl (fun acc a => acc + f a) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    omega

lemma halfCnt_eq_sum {h : ℕ} (ch : Fin 32 → Option (PPNode h)) (side : Bool) :
    halfCnt ch side = ((List.finRange 16).map fun d => optCnt (ch (halfSlot side d))).sum := by
  simpa [halfCnt] using foldl_add_eq_sum (List.finRange 16)
    (fun d => optCnt (ch (halfSlot side d))) 0

lemma allCnt_eq_sum {h : ℕ} (ch : Fin 32 → Option (PPNode h)) :
    allCnt ch = ((List.finRange 32).map fun i => optCnt (ch i)).sum := by
  simpa [allCnt] using foldl_add_eq_sum (List.finRange 32) (fun i => optCnt (ch i)) 0

lemma finRange32_eq_halves :
    List.finRange 32 =
      (List.finRange 16).map (halfSlot false) ++ (List.finRange 16).map (halfSlot true) := by
  refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
  simp only [List.getElem_finRange]
  by_cases h : i < 16
  · rw [List.getElem_append_left (by simp; omega)]
    simp [halfSlot]
  · rw [List.getElem_append_right (by simp; omega)]
    simp only [List.length_map, List.length_finRange, List.getElem_map, List.getElem_finRange]
    exact Fin.ext (by simp [halfSlot]; omega)

lemma allCnt_eq_halfCnt_add {h : ℕ} (ch : Fin 32 → Option (PPNode h)) :
    allCnt ch = halfCnt ch false + halfCnt ch true := by
  rw [allCnt_eq_sum, finRange32_eq_halves, List.map_append, List.sum_append,
    List.map_map, List.map_map, halfCnt_eq_sum, halfCnt_eq_sum]
  rfl

lemma halfCnt_eq_zero_iff {h : ℕ} (ch : Fin 32 → Option (PPNode h)) (side : Bool)
    (hpos : ∀ i t, ch i = some t → 0 < t.cntOf) :
    halfCnt ch side = 0 ↔ ∀ d : Fin 16, ch (halfSlot side d) = none := by
  rw [halfCnt_eq_sum, List.sum_eq_zero_iff]
  constructor
  · intro h0 d
    have hmem : optCnt (ch (halfSlot side d)) ∈
        (List.finRange 16).map (fun d => optCnt (ch (halfSlot side d))) :=
      List.mem_map.mpr ⟨d, List.mem_finRange d, rfl⟩
    have hzero := h0 _ hmem
    cases hc : ch (halfSlot side d) with
    | none => rfl
    | some t =>
      have := hpos _ _ hc
      simp [optCnt, hc] at hzero; omega
  · intro hall x hx
    rcases List.mem_map.mp hx with ⟨d, _, rfl⟩
    rw [hall d]; rfl

lemma optCnt_le_halfCnt {h : ℕ} (ch : Fin 32 → Option (PPNode h)) (side : Bool) (d : Fin 16) :
    optCnt (ch (halfSlot side d)) ≤ halfCnt ch side := by
  rw [halfCnt_eq_sum]
  exact List.single_le_sum (fun _ _ => Nat.zero_le _) _
    (List.mem_map.mpr ⟨d, List.mem_finRange d, rfl⟩)

lemma optCnt_le_allCnt {h : ℕ} (ch : Fin 32 → Option (PPNode h)) (i : Fin 32) :
    optCnt (ch i) ≤ allCnt ch := by
  rw [allCnt_eq_sum]
  exact List.single_le_sum (fun _ _ => Nat.zero_le _) _
    (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)

/-- Helper: updating one slot `i` in `ch` changes `allCnt` by the exact child difference. -/
lemma allCnt_update {h : ℕ} (ch : Fin 32 → Option (PPNode h)) (i : Fin 32)
    (v : Option (PPNode h)) :
    allCnt (Function.update ch i v) + optCnt (ch i) = allCnt ch + optCnt v := by
  rw [allCnt_eq_sum, allCnt_eq_sum]
  have haux : ∀ (l : List (Fin 32)), l.Nodup →
      (i ∈ l → (l.map fun j => optCnt (Function.update ch i v j)).sum + optCnt (ch i) =
        (l.map fun j => optCnt (ch j)).sum + optCnt v) ∧
      (i ∉ l → (l.map fun j => optCnt (Function.update ch i v j)).sum =
        (l.map fun j => optCnt (ch j)).sum) := by
    intro l
    induction l with
    | nil => intro _; exact ⟨by simp, fun _ => rfl⟩
    | cons a rest ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      obtain ⟨ih1, ih2⟩ := ih hnd.2
      constructor
      · intro hmem
        rcases List.mem_cons.mp hmem with rfl | hrest
        · simp only [List.map_cons, List.sum_cons, Function.update_self, ih2 hnd.1]; omega
        · have hne : a ≠ i := fun h => hnd.1 (h ▸ hrest)
          simp only [List.map_cons, List.sum_cons, Function.update_of_ne hne]
          have := ih1 hrest; omega
      · intro hnot
        have hne : a ≠ i := fun h => hnot (h ▸ List.mem_cons_self)
        have hnot' : i ∉ rest := fun h => hnot (List.mem_cons_of_mem _ h)
        simp only [List.map_cons, List.sum_cons, Function.update_of_ne hne, ih2 hnot']
  exact (haux (List.finRange 32) (List.nodup_finRange 32)).1 (List.mem_finRange i)

lemma halfCnt_update_same {h : ℕ} (ch : Fin 32 → Option (PPNode h)) (side : Bool) (d : Fin 16)
    (v : Option (PPNode h)) :
    halfCnt (Function.update ch (halfSlot side d) v) side + optCnt (ch (halfSlot side d)) =
      halfCnt ch side + optCnt v := by
  rw [halfCnt_eq_sum, halfCnt_eq_sum]
  have haux : ∀ (l : List (Fin 16)), l.Nodup →
      (d ∈ l →
        (l.map fun j => optCnt (Function.update ch (halfSlot side d) v (halfSlot side j))).sum +
          optCnt (ch (halfSlot side d)) =
        (l.map fun j => optCnt (ch (halfSlot side j))).sum + optCnt v) ∧
      (d ∉ l →
        (l.map fun j => optCnt (Function.update ch (halfSlot side d) v (halfSlot side j))).sum =
        (l.map fun j => optCnt (ch (halfSlot side j))).sum) := by
    intro l
    induction l with
    | nil => intro _; exact ⟨by simp, fun _ => rfl⟩
    | cons a rest ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      obtain ⟨ih1, ih2⟩ := ih hnd.2
      constructor
      · intro hmem
        rcases List.mem_cons.mp hmem with rfl | hrest
        · simp only [List.map_cons, List.sum_cons, Function.update_self, ih2 hnd.1]; omega
        · have hne : halfSlot side a ≠ halfSlot side d :=
            fun h => hnd.1 (halfSlot_injective side h ▸ hrest)
          simp only [List.map_cons, List.sum_cons, Function.update_of_ne hne]
          have := ih1 hrest; omega
      · intro hnot
        have hne : halfSlot side a ≠ halfSlot side d :=
          fun h => hnot (halfSlot_injective side h ▸ List.mem_cons_self)
        have hnot' : d ∉ rest := fun h => hnot (List.mem_cons_of_mem _ h)
        simp only [List.map_cons, List.sum_cons, Function.update_of_ne hne, ih2 hnot']
  exact (haux (List.finRange 16) (List.nodup_finRange 16)).1 (List.mem_finRange d)

lemma halfCnt_update_other {h : ℕ} (ch : Fin 32 → Option (PPNode h)) (side : Bool) (d : Fin 16)
    (v : Option (PPNode h)) :
    halfCnt (Function.update ch (halfSlot (!side) d) v) side = halfCnt ch side := by
  rw [halfCnt_eq_sum, halfCnt_eq_sum]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  have hne : halfSlot side j ≠ halfSlot (!side) d := halfSlot_ne_neg side j d
  rw [Function.update_of_ne hne]

/-- In-order element sequence stored in a `PPNode h`. -/
@[expose] def toList : {h : ℕ} → PPNode h → List ℕ
  | 0, leaf es => es
  | _ + 1, branch _ _ _ ch =>
    (List.finRange 32).flatMap fun i => match ch i with | none => [] | some t => t.toList

/-- Optional child `toList`. -/
@[expose] def optToList {h : ℕ} : Option (PPNode h) → List ℕ
  | none => []
  | some t => t.toList

/-- In-order list of one half of `ch`. -/
@[expose] def halfToList {h : ℕ} (ch : Fin 32 → Option (PPNode h)) (side : Bool) : List ℕ :=
  (List.finRange 16).flatMap fun d => optToList (ch (halfSlot side d))

lemma toList_branch_eq_halves {h : ℕ} (c : ℕ) (s : Bool) (j : Option PPJob)
    (ch : Fin 32 → Option (PPNode h)) :
    (branch c s j ch).toList = halfToList ch false ++ halfToList ch true := by
  simp only [toList, finRange32_eq_halves, List.flatMap_append, List.flatMap_map, halfToList]
  rfl

/-- All occupied leaf tags `< 32^h` in a `PPNode h`, in strictly increasing order. -/
@[expose] def leafEntries : {h : ℕ} → PPNode h → List (ℕ × List ℕ)
  | 0, leaf es => [(0, es)]
  | h + 1, branch _ _ _ ch =>
    (List.finRange 32).flatMap fun i =>
      match ch i with
      | none => []
      | some t => t.leafEntries.map fun (tag, es) => (i.val * 32 ^ h + tag, es)

/-- Optional child `leafEntries`. -/
@[expose] def optLeafEntries {h : ℕ} : Option (PPNode h) → List (ℕ × List ℕ)
  | none => []
  | some t => t.leafEntries

lemma leafEntries_flatMap_snd : ∀ {h : ℕ} (t : PPNode h),
    t.leafEntries.flatMap Prod.snd = t.toList
  | 0, leaf es => by simp [leafEntries, toList]
  | h + 1, branch _ _ _ ch => by
    simp only [leafEntries, toList, List.flatMap_assoc]
    congr 1; funext i
    cases hc : ch i with
    | none => simp
    | some t =>
      simp only [List.flatMap_map]
      exact leafEntries_flatMap_snd t

lemma leafEntries_tag_lt : ∀ {h : ℕ} (t : PPNode h) (tag : ℕ) (es : List ℕ),
    (tag, es) ∈ t.leafEntries → tag < 32 ^ h
  | 0, leaf _, tag, es, hmem => by
    simp only [leafEntries, List.mem_singleton, Prod.mk.injEq] at hmem
    omega
  | h + 1, branch _ _ _ ch, tag, es, hmem => by
    simp only [leafEntries, List.mem_flatMap] at hmem
    rcases hmem with ⟨i, _, hi⟩
    cases hc : ch i with
    | none => simp [hc] at hi
    | some t =>
      simp only [hc, List.mem_map, Prod.mk.injEq] at hi
      rcases hi with ⟨⟨tag', es'⟩, hmem', rfl, rfl⟩
      have hlt := leafEntries_tag_lt t tag' es' hmem'
      have h32 : 32 ^ (h + 1) = 32 * 32 ^ h := by rw [pow_succ, mul_comm]
      rw [h32]; nlinarith [i.isLt]

/-- All leaf tags in `t.leafEntries` are strictly increasing. -/
lemma leafEntries_pairwise_lt : ∀ {h : ℕ} (t : PPNode h),
    t.leafEntries.Pairwise fun a b => a.1 < b.1
  | 0, leaf _ => by simp [leafEntries]
  | h + 1, branch _ _ _ ch => by
    simp only [leafEntries]
    -- Use `List.pairwise_flatMap`? Prove via induction on a pairwise-increasing list of `Fin 32`!
    have haux : ∀ (l : List (Fin 32)), l.Pairwise (fun a b => a.val < b.val) →
        (l.flatMap fun i => match ch i with
          | none => []
          | some t => t.leafEntries.map fun (tag, es) => (i.val * 32 ^ h + tag, es)).Pairwise
          fun a b => a.1 < b.1 := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a rest ih =>
        intro hpw
        rw [List.pairwise_cons] at hpw
        rw [List.flatMap_cons, List.pairwise_append]
        refine ⟨?_, ih hpw.2, ?_⟩
        · cases hc : ch a with
          | none => simp
          | some t =>
            rw [List.pairwise_map]
            exact (leafEntries_pairwise_lt t).imp fun {x y} hxy => by dsimp; omega
        · intro x hx y hy
          cases hc : ch a with
          | none => simp [hc] at hx
          | some t =>
            simp only [hc, List.mem_map] at hx
            rcases hx with ⟨⟨tx, ex⟩, hmx, rfl⟩
            have htx := leafEntries_tag_lt t tx ex hmx
            simp only [List.mem_flatMap] at hy
            rcases hy with ⟨b, hb, hmy⟩
            cases hcb : ch b with
            | none => simp [hcb] at hmy
            | some tb =>
              simp only [hcb, List.mem_map] at hmy
              rcases hmy with ⟨⟨ty, ey⟩, _, rfl⟩
              have hab : a.val < b.val := hpw.1 b hb
              dsimp only
              have hmul : (a.val + 1) * 32 ^ h ≤ b.val * 32 ^ h :=
                Nat.mul_le_mul_right _ hab
              nlinarith
    refine haux (List.finRange 32) ?_
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp [hij]

/-! ### Lookup Table Synchronization (`PosSync`) -/

/-- Update `(tag, loc)` entries in `pos` for every element of leaf bucket `es` at leaf `tag`. -/
@[expose] def setBucketPos (pos : Array (ℕ × ℕ)) (tag : ℕ) (es : List ℕ) : Array (ℕ × ℕ) :=
  (es.zipIdx).foldl (fun arr (e, idx) => arr.set! e (tag, idx)) pos

lemma setBucketPos_size (pos : Array (ℕ × ℕ)) (tag : ℕ) (es : List ℕ) :
    (setBucketPos pos tag es).size = pos.size := by
  unfold setBucketPos
  generalize es.zipIdx = pairs
  induction pairs generalizing pos with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.foldl_cons, ih, Array.size_set!]

private lemma mem_of_mem_zipIdx : ∀ {l : List ℕ} {k : ℕ} {p : ℕ × ℕ},
    p ∈ l.zipIdx k → p.1 ∈ l
  | [], _, _, hp => by simp at hp
  | a :: rest, k, p, hp => by
    simp only [List.zipIdx_cons, List.mem_cons] at hp
    rcases hp with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_mem_zipIdx h)

lemma setBucketPos_get_of_notMem (pos : Array (ℕ × ℕ)) (tag : ℕ) (es : List ℕ) {x : ℕ}
    (hnot : x ∉ es) :
    (setBucketPos pos tag es)[x]? = pos[x]? := by
  unfold setBucketPos
  have haux : ∀ (pairs : List (ℕ × ℕ)) (arr : Array (ℕ × ℕ)),
      (∀ p ∈ pairs, p.1 ≠ x) →
        (pairs.foldl (fun a p => a.set! p.1 (tag, p.2)) arr)[x]? = arr[x]? := by
    intro pairs
    induction pairs with
    | nil => intro _ _; rfl
    | cons p rest ih =>
      intro arr hne
      simp only [List.foldl_cons]
      rw [ih _ (fun q hq => hne q (List.mem_cons_of_mem _ hq))]
      have hp : p.1 ≠ x := hne p List.mem_cons_self
      simp [hp]
  refine haux es.zipIdx pos fun p hp heq => hnot (heq ▸ mem_of_mem_zipIdx hp)

lemma setBucketPos_get_of_mem (pos : Array (ℕ × ℕ)) (tag : ℕ) (es : List ℕ) (hnd : es.Nodup)
    {i : ℕ} (hi : i < es.length) (hsz : es[i] < pos.size) :
    (setBucketPos pos tag es)[es[i]]? = some (tag, i) := by
  unfold setBucketPos
  have haux : ∀ (l : List ℕ) (k : ℕ) (arr : Array (ℕ × ℕ)),
      l.Nodup → ∀ (j : ℕ) (hj : j < l.length), l[j] < arr.size →
        ((l.zipIdx k).foldl (fun a p => a.set! p.1 (tag, p.2)) arr)[l[j]]? = some (tag, k + j) := by
    intro l
    induction l with
    | nil => intro _ _ _ j hj; simp at hj
    | cons a rest ih =>
      intro k arr hnd j hj hlt
      rw [List.nodup_cons] at hnd
      simp only [List.zipIdx_cons, List.foldl_cons]
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, Nat.add_zero] at hlt ⊢
        have hnot : ∀ p ∈ rest.zipIdx (k + 1), p.1 ≠ a :=
          fun p hp heq => hnd.1 (heq ▸ mem_of_mem_zipIdx hp)
        have hpres : ∀ (pairs : List (ℕ × ℕ)) (arr' : Array (ℕ × ℕ)),
            (∀ p ∈ pairs, p.1 ≠ a) →
            (pairs.foldl (fun arr'' p => arr''.set! p.1 (tag, p.2)) arr')[a]? = arr'[a]? := by
          intro pairs
          induction pairs with
          | nil => intro _ _; rfl
          | cons p ps ihp =>
            intro arr' hne
            simp only [List.foldl_cons]
            rw [ihp _ (fun q hq => hne q (List.mem_cons_of_mem _ hq))]
            have hp : p.1 ≠ a := hne p List.mem_cons_self
            simp [hp]
        rw [hpres _ _ hnot, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
        simp [hlt]
      | succ j' =>
        simp only [List.getElem_cons_succ] at hlt ⊢
        have hsz' : rest[j']'(by simp at hj; omega) < (arr.set! a (tag, k)).size := by
          rw [Array.size_set!]; exact hlt
        have hres := ih (k + 1) (arr.set! a (tag, k)) hnd.2 j' (by simp at hj; omega) hsz'
        simpa [Nat.add_assoc, Nat.add_comm 1 j'] using hres
  simpa using haux es 0 pos hnd i hi hsz

/-- Lexicographic order predicate on `(tag, loc)` pairs. -/
@[expose] def posLt (a b : ℕ × ℕ) : Bool :=
  a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)

lemma posLt_iff (a b : ℕ × ℕ) :
    posLt a b = true ↔ a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2) := by
  simp [posLt]

/-- `pos` is synchronized with `t : PPNode h`: for every `(tag, es) ∈ t.leafEntries` and every
`idx < es.length`, `pos[es[idx]]? = some (tag, idx)`. -/
@[expose] def PosSync {h : ℕ} (t : PPNode h) (pos : Array (ℕ × ℕ)) : Prop :=
  t.toList.Nodup ∧
  ∀ tag es, (tag, es) ∈ t.leafEntries →
    ∀ (idx : ℕ) (hidx : idx < es.length), pos[es[idx]]? = some (tag, idx)

/-- **O(1) Comparison Correctness**: under `PosSync t pos`, comparing `pos[x]!` and `pos[y]!`
via `posLt` agrees 100% with the exact order of `x` and `y` in `t.toList`! -/
theorem posLt_iff_idxOf_lt {h : ℕ} {t : PPNode h} {pos : Array (ℕ × ℕ)}
    (hsync : PosSync t pos) {x y : ℕ} (hx : x ∈ t.toList) (hy : y ∈ t.toList) :
    posLt (pos.getD x (0, 0)) (pos.getD y (0, 0)) = true ↔
      t.toList.idxOf x < t.toList.idxOf y := by
  have hnd := hsync.1
  have hflat := leafEntries_flatMap_snd t
  have hpw := leafEntries_pairwise_lt t
  -- Find leaf entries `(tx, ex)` and `(ty, ey)` containing `x` and `y`.
  have hx' : x ∈ t.leafEntries.flatMap Prod.snd := hflat.symm ▸ hx
  have hy' : y ∈ t.leafEntries.flatMap Prod.snd := hflat.symm ▸ hy
  rw [List.mem_flatMap] at hx' hy'
  rcases hx' with ⟨⟨tx, ex⟩, hmx, hxex⟩
  rcases hy' with ⟨⟨ty, ey⟩, hmy, hyey⟩
  obtain ⟨ix, hix, rfl⟩ := List.getElem_of_mem hxex
  obtain ⟨iy, hiy, rfl⟩ := List.getElem_of_mem hyey
  have hpx := hsync.2 tx ex hmx ix hix
  have hpy := hsync.2 ty ey hmy iy hiy
  have hgx : pos.getD ex[ix] (0, 0) = (tx, ix) := by
    rw [Array.getD_eq_getD_getElem?, hpx]; rfl
  have hgy : pos.getD ey[iy] (0, 0) = (ty, iy) := by
    rw [Array.getD_eq_getD_getElem?, hpy]; rfl
  rw [hgx, hgy, posLt_iff]
  -- Locate positions of `ex[ix]` and `ey[iy]` inside `t.leafEntries.flatMap Prod.snd`.
  obtain ⟨bx, hbx, hbx_eq⟩ := List.getElem_of_mem hmx
  obtain ⟨by_, hby, hby_eq⟩ := List.getElem_of_mem hmy
  -- Prove a general flatMap ordering helper!
  have hord : ∀ (L : List (ℕ × List ℕ)) (hndL : (L.flatMap Prod.snd).Nodup)
      (hpwL : L.Pairwise fun a b => a.1 < b.1)
      (b₁ b₂ : ℕ) (hb₁ : b₁ < L.length) (hb₂ : b₂ < L.length)
      (i₁ i₂ : ℕ) (hi₁ : i₁ < L[b₁].2.length) (hi₂ : i₂ < L[b₂].2.length),
      (L[b₁].1 < L[b₂].1 ∨ (L[b₁].1 = L[b₂].1 ∧ i₁ < i₂)) ↔
        (L.flatMap Prod.snd).idxOf L[b₁].2[i₁] < (L.flatMap Prod.snd).idxOf L[b₂].2[i₂] := by
    intro L
    induction L with
    | nil => intro _ _ b₁ _ hb₁; simp at hb₁
    | cons p rest ih =>
      intro hndL hpwL b₁ b₂ hb₁ hb₂ i₁ i₂ hi₁ hi₂
      simp only [List.flatMap_cons] at hndL ⊢
      rw [List.nodup_append] at hndL
      rw [List.pairwise_cons] at hpwL
      cases b₁ with
      | zero =>
        cases b₂ with
        | zero =>
          simp only [List.getElem_cons_zero, lt_self_iff_false, true_and, false_or] at hi₁ hi₂ ⊢
          rw [List.idxOf_append_of_mem (List.getElem_mem hi₁),
            List.idxOf_append_of_mem (List.getElem_mem hi₂),
            hndL.1.idxOf_getElem, hndL.1.idxOf_getElem]
        | succ b₂' =>
          have hb₂' : b₂' < rest.length := by simp at hb₂; omega
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hi₁ hi₂ ⊢
          have hlt_tag : p.1 < rest[b₂'].1 := hpwL.1 _ (List.getElem_mem hb₂')
          have hmem2 : rest[b₂'].2[i₂] ∈ rest.flatMap Prod.snd :=
            List.mem_flatMap.mpr ⟨rest[b₂'], List.getElem_mem hb₂', List.getElem_mem hi₂⟩
          have hnot2 : rest[b₂'].2[i₂] ∉ p.2 := fun h => hndL.2.2 _ h _ hmem2 rfl
          rw [List.idxOf_append_of_mem (List.getElem_mem hi₁),
            List.idxOf_append_of_notMem hnot2, hndL.1.idxOf_getElem]
          simp [hlt_tag]; omega
      | succ b₁' =>
        have hb₁' : b₁' < rest.length := by simp at hb₁; omega
        cases b₂ with
        | zero =>
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hi₁ hi₂ ⊢
          have hlt_tag : p.1 < rest[b₁'].1 := hpwL.1 _ (List.getElem_mem hb₁')
          have hmem1 : rest[b₁'].2[i₁] ∈ rest.flatMap Prod.snd :=
            List.mem_flatMap.mpr ⟨rest[b₁'], List.getElem_mem hb₁', List.getElem_mem hi₁⟩
          have hnot1 : rest[b₁'].2[i₁] ∉ p.2 := fun h => hndL.2.2 _ h _ hmem1 rfl
          rw [List.idxOf_append_of_notMem hnot1,
            List.idxOf_append_of_mem (List.getElem_mem hi₂), hndL.1.idxOf_getElem]
          have h1 : ¬ (rest[b₁'].1 < p.1) := not_lt_of_gt hlt_tag
          have h2 : rest[b₁'].1 ≠ p.1 := ne_of_gt hlt_tag
          simp [h1, h2]; omega
        | succ b₂' =>
          have hb₂' : b₂' < rest.length := by simp at hb₂; omega
          simp only [List.getElem_cons_succ] at hi₁ hi₂ ⊢
          have hmem1 : rest[b₁'].2[i₁] ∈ rest.flatMap Prod.snd :=
            List.mem_flatMap.mpr ⟨rest[b₁'], List.getElem_mem hb₁', List.getElem_mem hi₁⟩
          have hmem2 : rest[b₂'].2[i₂] ∈ rest.flatMap Prod.snd :=
            List.mem_flatMap.mpr ⟨rest[b₂'], List.getElem_mem hb₂', List.getElem_mem hi₂⟩
          have hnot1 : rest[b₁'].2[i₁] ∉ p.2 := fun h => hndL.2.2 _ h _ hmem1 rfl
          have hnot2 : rest[b₂'].2[i₂] ∉ p.2 := fun h => hndL.2.2 _ h _ hmem2 rfl
          rw [List.idxOf_append_of_notMem hnot1, List.idxOf_append_of_notMem hnot2,
            Nat.add_lt_add_iff_left]
          exact ih hndL.2.1 hpwL.2 b₁' b₂' hb₁' hb₂' i₁ i₂ hi₁ hi₂
  have hres := hord t.leafEntries (hflat.symm ▸ hnd) hpw bx by_ hbx hby ix iy
    (by simp [hbx_eq, hix]) (by simp [hby_eq, hiy])
  simp only [hbx_eq, hby_eq, hflat] at hres
  exact hres

/-! ### Core Tree Operations and Exact Atomic Step Accounting -/

/-- Insert `newId` right after `x` in list `es` (or at the back if `x` is absent). -/
@[expose] def insertAfterList (x newId : ℕ) : List ℕ → List ℕ
  | [] => [newId]
  | a :: rest => if a = x then a :: newId :: rest else a :: insertAfterList x newId rest

lemma insertAfterList_length (x newId : ℕ) (es : List ℕ) :
    (insertAfterList x newId es).length = es.length + 1 := by
  induction es with
  | nil => rfl
  | cons a rest ih =>
    simp only [insertAfterList]
    split_ifs <;> simp [ih]

lemma insertAfterList_eq_of_mem {x newId : ℕ} {es : List ℕ} (hnd : es.Nodup) (hx : x ∈ es) :
    ∃ pre suf, es = pre ++ [x] ++ suf ∧ insertAfterList x newId es = pre ++ [x, newId] ++ suf := by
  induction es with
  | nil => cases hx
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    by_cases hax : a = x
    · subst hax
      refine ⟨[], rest, by simp, ?_⟩
      simp [insertAfterList]
    · have hxr : x ∈ rest := (List.mem_cons.mp hx).resolve_left (Ne.symm hax)
      obtain ⟨pre, suf, h1, h2⟩ := ih hnd.2 hxr
      refine ⟨a :: pre, suf, by simp [h1], ?_⟩
      simp [insertAfterList, hax, h2]

/-- Insert `newId` after `x` at leaf `tag < 32^h`, incrementing `cnt` along the path and updating
`pos` for the leaf bucket. Returns `(updatedTree, updatedPos, steps)`. -/
@[expose] def insertAtLeaf : {h : ℕ} → PPNode h → ℕ → ℕ → ℕ → Array (ℕ × ℕ) →
    PPNode h × Array (ℕ × ℕ) × ℕ
  | 0, leaf es, baseTag, x, newId, pos =>
    let es' := insertAfterList x newId es
    let pos' := setBucketPos pos baseTag es'
    (leaf es', pos', 2 * es'.length + 1)
  | h + 1, branch cnt side job ch, baseTag, x, newId, pos =>
    let tag := baseTag % 32 ^ (h + 1)
    let i : Fin 32 := ⟨(tag / 32 ^ h) % 32, Nat.mod_lt _ (by omega)⟩
    let subTag := tag % 32 ^ h
    let fullBase := (baseTag / 32 ^ (h + 1)) * 32 ^ (h + 1) + i.val * 32 ^ h + subTag
    match ch i with
    | none => (branch cnt side job ch, pos, 1)
    | some child =>
      let (child', pos', st) := insertAtLeaf child fullBase x newId pos
      (branch (cnt + 1) side job (Function.update ch i (some child')), pos', st + 2)

/-- Find the rightmost (`findMax = true`) or leftmost (`findMax = false`) non-empty slot in `Fin 16`
for half `side` of `ch`. -/
@[expose] def findSlotInHalf {h : ℕ} (ch : Fin 32 → Option (PPNode h)) (side : Bool)
    (findMax : Bool) : Option (Fin 16) :=
  let order := if findMax then (List.finRange 16).reverse else List.finRange 16
  order.find? fun d => (ch (halfSlot side d)).isSome

/-- Find the rightmost (`findMax = true`) or leftmost (`findMax = false`) non-empty slot
in `Fin 32`. -/
@[expose] def findSlotAll {h : ℕ} (ch : Fin 32 → Option (PPNode h))
    (findMax : Bool) : Option (Fin 32) :=
  let order := if findMax then (List.finRange 32).reverse else List.finRange 32
  order.find? fun i => (ch i).isSome

/-- Pop the rightmost (`popMax = true`) or leftmost (`popMax = false`) element from `t : PPNode h`.
Automatically deletes empty subtrees (returning `none`) and flips `side` / clears `job` if an
active node's source half becomes empty!
Returns `(poppedElem, updatedOptNode, updatedPos, steps)`. -/
@[expose] def popExtreme : {h : ℕ} → PPNode h → ℕ → Bool → Array (ℕ × ℕ) →
    Option (ℕ × Option (PPNode h) × Array (ℕ × ℕ) × ℕ)
  | 0, leaf es, baseTag, popMax, pos =>
    if popMax then
      match es.reverse with
      | [] => none
      | e :: revRest =>
        let es' := revRest.reverse
        if es'.isEmpty then some (e, none, pos, 2)
        else some (e, some (leaf es'), setBucketPos pos baseTag es', 2 * es.length + 2)
    else
      match es with
      | [] => none
      | e :: rest =>
        if rest.isEmpty then some (e, none, pos, 2)
        else some (e, some (leaf rest), setBucketPos pos baseTag rest, 2 * es.length + 2)
  | h + 1, branch cnt side job ch, baseTag, popMax, pos =>
    match findSlotAll ch popMax with
    | none => none
    | some i =>
      match ch i with
      | none => none
      | some child =>
        let childBase := baseTag + i.val * 32 ^ h
        match popExtreme child childBase popMax pos with
        | none => none
        | some (e, child', pos', st) =>
          let ch' := Function.update ch i child'
          let cnt' := cnt - 1
          if cnt' == 0 then
            some (e, none, pos', st + 34)
          else
            -- If an active job's source half just became empty, finish the job cleanly!
            let (side', job') :=
              match job with
              | none => (side, none)
              | some _ =>
                if (findSlotInHalf ch' side true).isNone then (!side, none) else (side, job)
            some (e, some (branch cnt' side' job' ch'), pos', st + 50)

/-- Push element `e` at canonical-left-side tag `subTag < 32^h` (where every digit `< 16`, i.e.,
`side = false` at every internal level!), prepending (`toFront = true`) or appending
(`toFront = false`) to the destination leaf bucket. Creates fresh idle (`side = false, job = none`)
nodes along missing path slots! Returns `(updatedNode, updatedPos, steps)`. -/
@[expose] def pushCanon : {h : ℕ} → Option (PPNode h) → ℕ → ℕ → ℕ → Bool → Array (ℕ × ℕ) →
    PPNode h × Array (ℕ × ℕ) × ℕ
  | 0, optT, baseTag, _subTag, e, toFront, pos =>
    let es := match optT with | none => [] | some (leaf l) => l
    let es' := if toFront then e :: es else es ++ [e]
    (leaf es', setBucketPos pos baseTag es', 2 * es'.length + 2)
  | h + 1, optT, baseTag, subTag, e, toFront, pos =>
    let i : Fin 32 := ⟨(subTag / 32 ^ h) % 32, Nat.mod_lt _ (by omega)⟩
    let remTag := subTag % 32 ^ h
    let childBase := baseTag + i.val * 32 ^ h
    match optT with
    | none =>
      let (child', pos', st) := pushCanon none childBase remTag e toFront pos
      let ch' := Function.update (fun _ : Fin 32 => (none : Option (PPNode h))) i (some child')
      (branch 1 false none ch', pos', st + 4)
    | some (branch cnt side job ch) =>
      let (child', pos', st) := pushCanon (ch i) childBase remTag e toFront pos
      let ch' := Function.update ch i (some child')
      (branch (cnt + 1) side job ch', pos', st + 4)

/-- Perform ONE atomic shadow-half move on an active internal node `branch cnt side (some j) ch`
at height `h + 1` (with `baseTag` divisible by `32^(h+1)`):
1. Pop the extreme element from `side` (`popMax = !side`),
2. Push it into canonical target slot `canonTag h (!side) (slotOf h side j.moved)` inside `!side`,
3. Increment `j.moved` (and finish job if `side` is now empty). -/
@[expose] def moveOne {h : ℕ} (t : PPNode (h + 1)) (baseTag : ℕ) (pos : Array (ℕ × ℕ)) :
    PPNode (h + 1) × Array (ℕ × ℕ) × ℕ :=
  match t with
  | branch cnt side none ch => (branch cnt side none ch, pos, 1)
  | branch cnt side (some j) ch =>
    let findMax := !side
    match findSlotInHalf ch side findMax with
    | none => (branch cnt (!side) none ch, pos, 18)
    | some d =>
      let srcSlot := halfSlot side d
      match ch srcSlot with
      | none => (branch cnt (!side) none ch, pos, 18)
      | some srcChild =>
        let srcBase := baseTag + srcSlot.val * 32 ^ h
        match popExtreme srcChild srcBase findMax pos with
        | none => (branch cnt side (some j) ch, pos, 18)
        | some (e, srcChild', pos1, st1) =>
          let ch1 := Function.update ch srcSlot srcChild'
          let cIdx := slotOf h side j.moved
          let dstDigit : Fin 16 := ⟨(cIdx / 16 ^ h) % 16, Nat.mod_lt _ (by omega)⟩
          let dstSlot := halfSlot (!side) dstDigit
          let dstSubTag := canonTagLeft h (cIdx % 16 ^ h)
          let dstBase := baseTag + dstSlot.val * 32 ^ h
          let (dstChild', pos2, st2) :=
            pushCanon (ch1 dstSlot) dstBase dstSubTag e findMax pos1
          let ch2 := Function.update ch1 dstSlot (some dstChild')
          let j' : PPJob := { moved := j.moved + 1, ins := j.ins }
          let (side', job') :=
            if (findSlotInHalf ch2 side findMax).isNone then (!side, none)
            else (side, some j')
          (branch cnt side' job' ch2, pos2, st1 + st2 + 40)

/-- Run up to `k` iterations of `moveOne` on a height-`h + 1` node, accumulating atomic steps. -/
@[expose] def moveMany {h : ℕ} : ℕ → PPNode (h + 1) → ℕ → Array (ℕ × ℕ) →
    PPNode (h + 1) × Array (ℕ × ℕ) × ℕ
  | 0, t, _, pos => (t, pos, 0)
  | k + 1, t, baseTag, pos =>
    let (t1, pos1, st1) := moveOne t baseTag pos
    let (t2, pos2, st2) := moveMany k t1 baseTag pos1
    (t2, pos2, st1 + st2)

/-- Advance (or start, if child `i` reached `ppCap h / 2`) the shadow-half job on internal node
`t : PPNode (h + 1)` when an insertion happened inside child `i`. Runs `S = 16` moves. -/
@[expose] def advanceSelf {h : ℕ} (t : PPNode (h + 1)) (baseTag : ℕ) (i : Fin 32)
    (pos : Array (ℕ × ℕ)) : PPNode (h + 1) × Array (ℕ × ℕ) × ℕ :=
  match t with
  | branch cnt side (some j) ch =>
    let tInc := branch cnt side (some { moved := j.moved, ins := j.ins + 1 }) ch
    let (t', pos', st) := moveMany 16 tInc baseTag pos
    (t', pos', st + 2)
  | branch cnt side none ch =>
    if optCnt (ch i) ≥ ppCap h / 2 then
      let tStart := branch cnt side (some { moved := 0, ins := 0 }) ch
      let (t', pos', st) := moveMany 16 tStart baseTag pos
      (t', pos', st + 4)
    else
      (branch cnt side none ch, pos, 2)

/-- Execute `advanceSelf` at exact depth `d` along leaf tag `tag` (where depth `0` is the root at
height `h`, depth `d` is at height `h - d`). -/
@[expose] def stepAtDepth : {h : ℕ} → (d : ℕ) → PPNode h → ℕ → ℕ → Array (ℕ × ℕ) →
    PPNode h × Array (ℕ × ℕ) × ℕ
  | 0, _, t, _, _, pos => (t, pos, 1)
  | h + 1, 0, t, baseTag, tag, pos =>
    let i : Fin 32 := ⟨((tag % 32 ^ (h + 1)) / 32 ^ h) % 32, Nat.mod_lt _ (by omega)⟩
    advanceSelf t baseTag i pos
  | h + 1, d + 1, branch cnt side job ch, baseTag, tag, pos =>
    let i : Fin 32 := ⟨((tag % 32 ^ (h + 1)) / 32 ^ h) % 32, Nat.mod_lt _ (by omega)⟩
    match ch i with
    | none => (branch cnt side job ch, pos, 1)
    | some child =>
      let childBase := baseTag + i.val * 32 ^ h
      let (child', pos', st) := stepAtDepth d child childBase (tag % 32 ^ h) pos
      (branch cnt side job (Function.update ch i (some child')), pos', st + 2)

/-- Top-down sweep running `stepAtDepth d` for `d = 0, 1, ..., h - 1` (identical to stepping
root-to-leaf one depth at a time!). -/
@[expose] def sweepTopDown : {h : ℕ} → PPNode h → ℕ → ℕ → Array (ℕ × ℕ) →
    PPNode h × Array (ℕ × ℕ) × ℕ
  | 0, t, _, _, pos => (t, pos, 1)
  | h + 1, t, baseTag, tag, pos =>
    let i : Fin 32 := ⟨((tag % 32 ^ (h + 1)) / 32 ^ h) % 32, Nat.mod_lt _ (by omega)⟩
    let (t1, pos1, st1) := advanceSelf t baseTag i pos
    match t1 with
    | branch cnt side job ch =>
      match ch i with
      | none => (branch cnt side job ch, pos1, st1 + 1)
      | some child =>
        let childBase := baseTag + i.val * 32 ^ h
        let (child', pos2, st2) := sweepTopDown child childBase (tag % 32 ^ h) pos1
        (branch cnt side job (Function.update ch i (some child')), pos2, st1 + st2 + 2)

/-- Equivalence between sequential `stepAtDepth 0 .. h-1` and top-down `sweepTopDown`! -/
@[expose] def runDepthsFrom {h : ℕ} : ℕ → ℕ → PPNode h → ℕ → ℕ → Array (ℕ × ℕ) →
    PPNode h × Array (ℕ × ℕ)
  | _, 0, t, _, _, pos => (t, pos)
  | d, k + 1, t, baseTag, tag, pos =>
    let (t1, pos1, _) := stepAtDepth d t baseTag tag pos
    runDepthsFrom (d + 1) k t1 baseTag tag pos1

lemma runDepthsFrom_succ_child {h : ℕ} (d k : ℕ) (cnt : ℕ) (side : Bool) (job : Option PPJob)
    (ch : Fin 32 → Option (PPNode h)) (baseTag tag : ℕ) (pos : Array (ℕ × ℕ)) :
    let i : Fin 32 := ⟨((tag % 32 ^ (h + 1)) / 32 ^ h) % 32, Nat.mod_lt _ (by omega)⟩
    runDepthsFrom (d + 1) k (branch cnt side job ch) baseTag tag pos =
      match ch i with
      | none => (branch cnt side job ch, pos)
      | some child =>
        let (child', pos') := runDepthsFrom d k child (baseTag + i.val * 32 ^ h) (tag % 32 ^ h) pos
        (branch cnt side job (Function.update ch i (some child')), pos') := by
  intro i
  induction k generalizing d ch pos with
  | zero =>
    simp only [runDepthsFrom]
    cases hc : ch i with
    | none => rfl
    | some child =>
      have hupd : Function.update ch i (some child) = ch := by
        ext j; by_cases hji : j = i
        · subst hji; simp [hc]
        · simp [hji]
      simp [hupd]
  | succ k' ih =>
    simp only [runDepthsFrom, stepAtDepth]
    cases hc : ch i with
    | none =>
      have ih0 := ih (d + 1) ch pos
      simpa [i, hc] using ih0
    | some child =>
      dsimp only
      set res1 := stepAtDepth d child (baseTag + i.val * 32 ^ h) (tag % 32 ^ h) pos
      have ih1 := ih (d + 1) (Function.update ch i (some res1.1)) res1.2.1
      simp only [i, Function.update_self] at ih1
      rw [ih1]
      refine Prod.ext (PPBranch.ext rfl rfl rfl (funext fun j => ?_)) rfl
      by_cases hji : j = i
      · subst hji; simp [i, res1]
      · simp [i, hji]

/-- Running `stepAtDepth` sequentially for depths `0, 1, ..., h - 1` produces the exact same tree
and position array as `sweepTopDown`! -/
theorem runDepthsFrom_eq_sweepTopDown : ∀ {h : ℕ} (t : PPNode h) (baseTag tag : ℕ)
    (pos : Array (ℕ × ℕ)),
    runDepthsFrom 0 h t baseTag tag pos =
      let r := sweepTopDown t baseTag tag pos
      (r.1, r.2.1)
  | 0, t, _, _, pos => by simp [runDepthsFrom, sweepTopDown]
  | h + 1, t, baseTag, tag, pos => by
    simp only [runDepthsFrom, stepAtDepth, sweepTopDown]
    set i : Fin 32 := ⟨((tag % 32 ^ (h + 1)) / 32 ^ h) % 32, Nat.mod_lt _ (by omega)⟩
    set r1 := advanceSelf t baseTag i pos
    cases hr1 : r1.1 with
    | mk cnt side job ch =>
      have hsub := runDepthsFrom_succ_child 0 h cnt side job ch baseTag tag r1.2.1
      dsimp only at hsub
      rw [hsub]
      cases hc : ch i with
      | none => simp [hc]
      | some child =>
        simp only [hc]
        rw [runDepthsFrom_eq_sweepTopDown child (baseTag + i.val * 32 ^ h) (tag % 32 ^ h) r1.2.1]

lemma ppCap_eq (h : ℕ) : ppCap h = 32 * 2 ^ h := rfl

lemma halfSlot_val_eq (side : Bool) (d : Fin 16) :
    (halfSlot side d).val = (if side then 16 else 0) + d.val := rfl

lemma slotOf_eq (h : ℕ) (srcSide : Bool) (m : ℕ) :
    slotOf h srcSide m = if srcSide then ppOffset h m else 16 ^ (h + 1) - 1 - ppOffset h m := rfl

lemma canonTagLeft_zero (idx : ℕ) : canonTagLeft 0 idx = 0 := rfl

lemma canonTagLeft_succ (h idx : ℕ) :
    canonTagLeft (h + 1) idx = (idx / 16 ^ h) * 32 ^ h + canonTagLeft h (idx % 16 ^ h) := rfl

lemma canonTag_eq (h : ℕ) (destSide : Bool) (idx : ℕ) :
    canonTag h destSide idx =
      ((if destSide then 16 else 0) + idx / 16 ^ h) * 32 ^ h +
        canonTagLeft h (idx % 16 ^ h) := rfl

lemma blockHits_eq (h k q moved : ℕ) :
    blockHits h k q moved =
      (List.range moved).countP fun m => decide (ppOffset h m / 16 ^ k = q) := rfl

lemma cntOf_leaf (es : List ℕ) : (leaf es).cntOf = es.length := rfl

lemma cntOf_branch {h : ℕ} (c : ℕ) (side : Bool) (job : Option PPJob)
    (ch : Fin 32 → Option (PPNode h)) : (branch c side job ch).cntOf = c := rfl

lemma optCnt_eq {h : ℕ} (o : Option (PPNode h)) :
    optCnt o = match o with | none => 0 | some t => t.cntOf := rfl

lemma optCnt_none {h : ℕ} : optCnt (none : Option (PPNode h)) = 0 := rfl

lemma optCnt_some {h : ℕ} (t : PPNode h) : optCnt (some t) = t.cntOf := rfl

lemma toList_leaf (es : List ℕ) : (leaf es).toList = es := rfl

lemma toList_branch {h : ℕ} (c : ℕ) (side : Bool) (job : Option PPJob)
    (ch : Fin 32 → Option (PPNode h)) :
    (branch c side job ch).toList = (List.finRange 32).flatMap fun i => optToList (ch i) := rfl

lemma optToList_eq {h : ℕ} (o : Option (PPNode h)) :
    optToList o = match o with | none => [] | some t => t.toList := rfl

lemma optToList_none {h : ℕ} : optToList (none : Option (PPNode h)) = [] := rfl

lemma optToList_some {h : ℕ} (t : PPNode h) : optToList (some t) = t.toList := rfl

lemma halfToList_eq {h : ℕ} (ch : Fin 32 → Option (PPNode h)) (side : Bool) :
    halfToList ch side = (List.finRange 16).flatMap fun d => optToList (ch (halfSlot side d)) :=
  rfl

lemma leafEntries_leaf (es : List ℕ) : (leaf es).leafEntries = [(0, es)] := rfl

lemma leafEntries_branch {h : ℕ} (c : ℕ) (side : Bool) (job : Option PPJob)
    (ch : Fin 32 → Option (PPNode h)) :
    (branch c side job ch).leafEntries =
      (List.finRange 32).flatMap fun i =>
        match ch i with
        | none => []
        | some t => t.leafEntries.map fun (tag, es) => (i.val * 32 ^ h + tag, es) := rfl

lemma insertAfterList_nil (x newId : ℕ) : insertAfterList x newId [] = [newId] := rfl

lemma insertAfterList_cons (x newId a : ℕ) (rest : List ℕ) :
    insertAfterList x newId (a :: rest) =
      if a = x then a :: newId :: rest else a :: insertAfterList x newId rest := rfl

lemma findSlotInHalf_eq {h : ℕ} (ch : Fin 32 → Option (PPNode h)) (side findMax : Bool) :
    findSlotInHalf ch side findMax =
      (if findMax then (List.finRange 16).reverse else List.finRange 16).find? fun d =>
        (ch (halfSlot side d)).isSome := rfl

lemma findSlotAll_eq {h : ℕ} (ch : Fin 32 → Option (PPNode h)) (findMax : Bool) :
    findSlotAll ch findMax =
      (if findMax then (List.finRange 32).reverse else List.finRange 32).find? fun i =>
        (ch i).isSome := rfl

lemma insertAtLeaf_leaf (es : List ℕ) (baseTag x newId : ℕ) (pos : Array (ℕ × ℕ)) :
    insertAtLeaf (leaf es) baseTag x newId pos =
      let es' := insertAfterList x newId es
      (leaf es', setBucketPos pos baseTag es', 2 * es'.length + 1) := rfl

lemma insertAtLeaf_branch {h : ℕ} (cnt : ℕ) (side : Bool) (job : Option PPJob)
    (ch : Fin 32 → Option (PPNode h)) (baseTag x newId : ℕ) (pos : Array (ℕ × ℕ)) :
    insertAtLeaf (branch cnt side job ch) baseTag x newId pos =
      let tag := baseTag % 32 ^ (h + 1)
      let i : Fin 32 := ⟨(tag / 32 ^ h) % 32, Nat.mod_lt _ (by omega)⟩
      let fullBase := (baseTag / 32 ^ (h + 1)) * 32 ^ (h + 1) + i.val * 32 ^ h + tag % 32 ^ h
      match ch i with
      | none => (branch cnt side job ch, pos, 1)
      | some child =>
        let (child', pos', st) := insertAtLeaf child fullBase x newId pos
        (branch (cnt + 1) side job (Function.update ch i (some child')), pos', st + 2) := rfl

lemma popExtreme_leaf (es : List ℕ) (baseTag : ℕ) (popMax : Bool) (pos : Array (ℕ × ℕ)) :
    popExtreme (leaf es) baseTag popMax pos =
      if popMax then
        match es.reverse with
        | [] => none
        | e :: revRest =>
          let es' := revRest.reverse
          if es'.isEmpty then some (e, none, pos, 2)
          else some (e, some (leaf es'), setBucketPos pos baseTag es', 2 * es.length + 2)
      else
        match es with
        | [] => none
        | e :: rest =>
          if rest.isEmpty then some (e, none, pos, 2)
          else some (e, some (leaf rest), setBucketPos pos baseTag rest, 2 * es.length + 2) := rfl

lemma popExtreme_branch {h : ℕ} (cnt : ℕ) (side : Bool) (job : Option PPJob)
    (ch : Fin 32 → Option (PPNode h)) (baseTag : ℕ) (popMax : Bool) (pos : Array (ℕ × ℕ)) :
    popExtreme (branch cnt side job ch) baseTag popMax pos =
      match findSlotAll ch popMax with
      | none => none
      | some i =>
        match ch i with
        | none => none
        | some child =>
          match popExtreme child (baseTag + i.val * 32 ^ h) popMax pos with
          | none => none
          | some (e, child', pos', st) =>
            let ch' := Function.update ch i child'
            if cnt - 1 == 0 then some (e, none, pos', st + 34)
            else
              let (side', job') := match job with
                | none => (side, none)
                | some _ =>
                  if (findSlotInHalf ch' side true).isNone then (!side, none) else (side, job)
              some (e, some (branch (cnt - 1) side' job' ch'), pos', st + 50) := rfl

lemma pushCanon_leaf (optT : Option (PPNode 0)) (baseTag subTag e : ℕ) (toFront : Bool)
    (pos : Array (ℕ × ℕ)) :
    pushCanon optT baseTag subTag e toFront pos =
      let es := match optT with | none => [] | some (leaf l) => l
      let es' := if toFront then e :: es else es ++ [e]
      (leaf es', setBucketPos pos baseTag es', 2 * es'.length + 2) := rfl

lemma pushCanon_branch {h : ℕ} (optT : Option (PPNode (h + 1))) (baseTag subTag e : ℕ)
    (toFront : Bool) (pos : Array (ℕ × ℕ)) :
    pushCanon optT baseTag subTag e toFront pos =
      let i : Fin 32 := ⟨(subTag / 32 ^ h) % 32, Nat.mod_lt _ (by omega)⟩
      let childBase := baseTag + i.val * 32 ^ h
      match optT with
      | none =>
        let (child', pos', st) := pushCanon none childBase (subTag % 32 ^ h) e toFront pos
        (branch 1 false none (Function.update (fun _ => none) i (some child')), pos', st + 4)
      | some (branch cnt side job ch) =>
        let (child', pos', st) := pushCanon (ch i) childBase (subTag % 32 ^ h) e toFront pos
        (branch (cnt + 1) side job (Function.update ch i (some child')), pos', st + 4) := rfl

lemma moveOne_eq {h : ℕ} (cnt : ℕ) (side : Bool) (job : Option PPJob)
    (ch : Fin 32 → Option (PPNode h)) (baseTag : ℕ) (pos : Array (ℕ × ℕ)) :
    moveOne (branch cnt side job ch) baseTag pos =
      match job with
      | none => (branch cnt side none ch, pos, 1)
      | some j =>
        let findMax := !side
        match findSlotInHalf ch side findMax with
        | none => (branch cnt (!side) none ch, pos, 18)
        | some d =>
          let srcSlot := halfSlot side d
          match ch srcSlot with
          | none => (branch cnt (!side) none ch, pos, 18)
          | some srcChild =>
            match popExtreme srcChild (baseTag + srcSlot.val * 32 ^ h) findMax pos with
            | none => (branch cnt side (some j) ch, pos, 18)
            | some (e, srcChild', pos1, st1) =>
              let ch1 := Function.update ch srcSlot srcChild'
              let cIdx := slotOf h side j.moved
              let dstDigit : Fin 16 := ⟨(cIdx / 16 ^ h) % 16, Nat.mod_lt _ (by omega)⟩
              let dstSlot := halfSlot (!side) dstDigit
              let (dstChild', pos2, st2) :=
                pushCanon (ch1 dstSlot) (baseTag + dstSlot.val * 32 ^ h)
                  (canonTagLeft h (cIdx % 16 ^ h)) e findMax pos1
              let ch2 := Function.update ch1 dstSlot (some dstChild')
              let (side', job') :=
                if (findSlotInHalf ch2 side findMax).isNone then (!side, none)
                else (side, some { moved := j.moved + 1, ins := j.ins })
              (branch cnt side' job' ch2, pos2, st1 + st2 + 40) := by
  cases job <;> rfl

lemma moveMany_zero {h : ℕ} (t : PPNode (h + 1)) (baseTag : ℕ) (pos : Array (ℕ × ℕ)) :
    moveMany 0 t baseTag pos = (t, pos, 0) := rfl

lemma moveMany_succ {h : ℕ} (k : ℕ) (t : PPNode (h + 1)) (baseTag : ℕ) (pos : Array (ℕ × ℕ)) :
    moveMany (k + 1) t baseTag pos =
      let (t1, pos1, st1) := moveOne t baseTag pos
      let (t2, pos2, st2) := moveMany k t1 baseTag pos1
      (t2, pos2, st1 + st2) := rfl

lemma advanceSelf_eq {h : ℕ} (cnt : ℕ) (side : Bool) (job : Option PPJob)
    (ch : Fin 32 → Option (PPNode h)) (baseTag : ℕ) (i : Fin 32) (pos : Array (ℕ × ℕ)) :
    advanceSelf (branch cnt side job ch) baseTag i pos =
      match job with
      | some j =>
        let (t', pos', st) :=
          moveMany 16 (branch cnt side (some { moved := j.moved, ins := j.ins + 1 }) ch) baseTag pos
        (t', pos', st + 2)
      | none =>
        if optCnt (ch i) ≥ ppCap h / 2 then
          let (t', pos', st) :=
            moveMany 16 (branch cnt side (some { moved := 0, ins := 0 }) ch) baseTag pos
          (t', pos', st + 4)
        else (branch cnt side none ch, pos, 2) := by
  cases job <;> rfl

lemma stepAtDepth_leaf (d : ℕ) (t : PPNode 0) (baseTag tag : ℕ) (pos : Array (ℕ × ℕ)) :
    stepAtDepth d t baseTag tag pos = (t, pos, 1) := rfl

lemma stepAtDepth_branch_zero {h : ℕ} (t : PPNode (h + 1)) (baseTag tag : ℕ)
    (pos : Array (ℕ × ℕ)) :
    stepAtDepth 0 t baseTag tag pos =
      advanceSelf t baseTag ⟨((tag % 32 ^ (h + 1)) / 32 ^ h) % 32, Nat.mod_lt _ (by omega)⟩ pos :=
  rfl

lemma stepAtDepth_branch_succ {h : ℕ} (d cnt : ℕ) (side : Bool) (job : Option PPJob)
    (ch : Fin 32 → Option (PPNode h)) (baseTag tag : ℕ) (pos : Array (ℕ × ℕ)) :
    stepAtDepth (d + 1) (branch cnt side job ch) baseTag tag pos =
      let i : Fin 32 := ⟨((tag % 32 ^ (h + 1)) / 32 ^ h) % 32, Nat.mod_lt _ (by omega)⟩
      match ch i with
      | none => (branch cnt side job ch, pos, 1)
      | some child =>
        let (child', pos', st) := stepAtDepth d child (baseTag + i.val * 32 ^ h) (tag % 32 ^ h) pos
        (branch cnt side job (Function.update ch i (some child')), pos', st + 2) := rfl

end PPNode

end

end Papers.arxiv_2510_16454
