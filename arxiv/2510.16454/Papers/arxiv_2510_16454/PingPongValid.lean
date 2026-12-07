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

public import Papers.arxiv_2510_16454.PingPongOps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Full Inductive Invariant and Worst-Case `O(H)` Preservation for `PingPongTree`

Proves the complete Ping-Pong shadow-half tree invariant (`PPNode.NodeInv`), showing that leaf
buckets never exceed `32`, `MoveFrontier` holds at every active node, and single-writer exclusivity
keeps every locked descendant idle on its left half until the active ancestor permanently exits it.

## Main definitions
* `PPNode.slotHits`: exact count of canonical shadow-half moves landing in a height-`k` block.
* `PPNode.PPMode`: normal vs. ancestor-locked verification mode.
* `PPNode.NodeInv`: unified inductive invariant covering both steady-state and mid-sweep trees.

## Main results
* `PPNode.insertAtLeaf_spec`: exact `toList`, `CntOk`, and `PosSync` specification for
  `insertAtLeaf`.
* `PPNode.NodeInv.leafCapOk`: every `NodeInv` tree obeys leaf bucket capacity `≤ 32`.
* `PPNode.NodeInv.locked_to_normal`: locked subtrees transition cleanly to normal validity upon
  ancestor exit or job completion.
* `PPNode.NodeInv.of_depth_ge`: once sweep depth reaches tree height, `NodeInv` collapses to
  steady-state `Valid`.
-/

namespace Papers.arxiv_2510_16454

public section

namespace PPNode

/-! ### Tag Monotonicity and Directional Block-Hit Bounds -/

lemma canonTagLeft_mono : ∀ {h a b : ℕ}, a ≤ b → b < 16 ^ h →
    canonTagLeft h a ≤ canonTagLeft h b
  | 0, _, _, _, _ => le_rfl
  | h + 1, a, b, hab, hlt => by
    have hq_le : a / 16 ^ h ≤ b / 16 ^ h := Nat.div_le_div_right hab
    have hqb : b / 16 ^ h < 16 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      simpa [pow_succ, mul_comm] using hlt
    have hqa : a / 16 ^ h < 16 := lt_of_le_of_lt hq_le hqb
    simp only [canonTagLeft_succ]
    by_cases heq : a / 16 ^ h = b / 16 ^ h
    · rw [heq]
      have hrem : a % 16 ^ h ≤ b % 16 ^ h := by
        have h1 := Nat.div_add_mod a (16 ^ h)
        have h2 := Nat.div_add_mod b (16 ^ h)
        rw [heq] at h1; omega
      have hsub := canonTagLeft_mono hrem (Nat.mod_lt b (by positivity))
      omega
    · have hltq : a / 16 ^ h < b / 16 ^ h := lt_of_le_of_ne hq_le heq
      have hca := canonTagLeft_lt h (a % 16 ^ h) (Nat.mod_lt a (by positivity))
      have hmul : (a / 16 ^ h + 1) * 32 ^ h ≤ (b / 16 ^ h) * 32 ^ h :=
        Nat.mul_le_mul_right _ hltq
      nlinarith

lemma canonTag_mono {h a b : ℕ} (side : Bool) (hab : a ≤ b) (hlt : b < 16 ^ (h + 1)) :
    canonTag h side a ≤ canonTag h side b := by
  have hq_le : a / 16 ^ h ≤ b / 16 ^ h := Nat.div_le_div_right hab
  have hqb : b / 16 ^ h < 16 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    simpa [pow_succ, mul_comm] using hlt
  have hqa : a / 16 ^ h < 16 := lt_of_le_of_lt hq_le hqb
  simp only [canonTag_eq]
  by_cases heq : a / 16 ^ h = b / 16 ^ h
  · rw [heq]
    have hrem : a % 16 ^ h ≤ b % 16 ^ h := by
      have h1 := Nat.div_add_mod a (16 ^ h)
      have h2 := Nat.div_add_mod b (16 ^ h)
      rw [heq] at h1; omega
    have hsub := canonTagLeft_mono hrem (Nat.mod_lt b (by positivity))
    omega
  · have hltq : a / 16 ^ h < b / 16 ^ h := lt_of_le_of_ne hq_le heq
    have hca := canonTagLeft_lt h (a % 16 ^ h) (Nat.mod_lt a (by positivity))
    have hslot_lt : (if side then 16 + a / 16 ^ h else a / 16 ^ h) <
        (if side then 16 + b / 16 ^ h else b / 16 ^ h) := by
      cases side <;> simp <;> omega
    have hmul : ((if side then 16 + a / 16 ^ h else a / 16 ^ h) + 1) * 32 ^ h ≤
        (if side then 16 + b / 16 ^ h else b / 16 ^ h) * 32 ^ h :=
      Nat.mul_le_mul_right _ hslot_lt
    nlinarith

lemma fin32_eq_halfSlot_side (side : Bool) (i : Fin 32) :
    (∃ d : Fin 16, i = halfSlot side d) ∨ (∃ d : Fin 16, i = halfSlot (!side) d) := by
  rcases fin32_eq_halfSlot i with ⟨d, hi⟩ | ⟨d, hi⟩
  · cases side
    · exact Or.inl ⟨d, hi⟩
    · exact Or.inr ⟨d, hi⟩
  · cases side
    · exact Or.inr ⟨d, hi⟩
    · exact Or.inl ⟨d, hi⟩

lemma slotOf_mono {h : ℕ} (side : Bool) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    if side then slotOf h side m₁ ≤ slotOf h side m₂
    else slotOf h side m₂ ≤ slotOf h side m₁ := by
  have hoff := ppOffset_mono h hm
  cases side <;> simp only [slotOf_eq, Bool.false_eq_true, ↓reduceIte] <;> omega

/-- Number of moves `m < moved` whose directional canonical target `slotOf h side m` lands in the
height-`k` block `q` (`slotOf h side m / 16 ^ k = q`). -/
@[expose] def slotHits (h : ℕ) (side : Bool) (k q moved : ℕ) : ℕ :=
  ((List.range moved).filter fun m => slotOf h side m / 16 ^ k == q).length

lemma slotHits_zero (h : ℕ) (side : Bool) (k q : ℕ) : slotHits h side k q 0 = 0 := rfl

lemma slotHits_succ (h : ℕ) (side : Bool) (k q moved : ℕ) :
    slotHits h side k q (moved + 1) =
      slotHits h side k q moved + if slotOf h side moved / 16 ^ k = q then 1 else 0 := by
  simp only [slotHits, List.range_succ, List.filter_append, List.length_append, List.filter_cons,
    List.filter_nil]
  split_ifs with h1 h2 h2 <;> simp_all

lemma slotHits_mono {h : ℕ} {side : Bool} {k q m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    slotHits h side k q m₁ ≤ slotHits h side k q m₂ := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction r with
  | zero => simp
  | succ r ih =>
    rw [← Nat.add_assoc, slotHits_succ]
    omega

lemma div_sub_one_sub {N B x : ℕ} (hB : 0 < B) (hdiv : B ∣ N) (hx : x < N) :
    (N - 1 - x) / B = N / B - 1 - x / B := by
  obtain ⟨K, rfl⟩ := hdiv
  have hK : 0 < K := by
    rcases Nat.eq_zero_or_pos K with rfl | hpos
    · simp at hx
    · exact hpos
  have hq : x / B < K := (Nat.div_lt_iff_lt_mul hB).mpr (by simpa [mul_comm] using hx)
  have hrem : x % B < B := Nat.mod_lt x hB
  have h1 : B * K - 1 - x = B * (K - 1 - x / B) + (B - 1 - x % B) := by
    have hdm := Nat.div_add_mod x B
    have hmul : B * (K - 1 - x / B) + B * (x / B) + B = B * K := by
      have : (K - 1 - x / B) + x / B + 1 = K := by omega
      calc B * (K - 1 - x / B) + B * (x / B) + B
          = B * ((K - 1 - x / B) + x / B + 1) := by ring
        _ = B * K := by rw [this]
    omega
  rw [h1, Nat.mul_add_div hB, Nat.div_eq_of_lt (a := B - 1 - x % B) (by omega), Nat.add_zero,
    Nat.mul_div_right K hB]

lemma slotHits_eq_blockHits {h : ℕ} (side : Bool) {k q moved : ℕ} (hk : k ≤ h + 1)
    (hm : moved ≤ 2 * ppCap (h + 1)) :
    slotHits h side k q moved =
      if side then blockHits h k q moved
      else if q < 16 ^ (h + 1 - k) then blockHits h k (16 ^ (h + 1 - k) - 1 - q) moved else 0 := by
  cases side
  · simp only [Bool.false_eq_true, ↓reduceIte, slotHits, blockHits_eq, List.countP_eq_length_filter]
    by_cases hq : q < 16 ^ (h + 1 - k)
    · simp only [hq, ↓reduceIte]
      refine congrArg List.length (List.filter_congr fun m hmem => ?_)
      have hmlt : m < moved := List.mem_range.mp hmem
      have hoff : ppOffset h m < 16 ^ (h + 1) := ppOffset_lt h m (lt_of_lt_of_le hmlt hm)
      have hpow : 16 ^ k ∣ 16 ^ (h + 1) := Nat.pow_dvd_pow 16 hk
      have hdiv_pow : 16 ^ (h + 1) / 16 ^ k = 16 ^ (h + 1 - k) := by
        rw [Nat.pow_div hk (by positivity)]
      have hd := div_sub_one_sub (by positivity : 0 < 16 ^ k) hpow hoff
      rw [hdiv_pow] at hd
      have hlt_q : ppOffset h m / 16 ^ k < 16 ^ (h + 1 - k) := by
        rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel hk]
        exact hoff
      simp only [slotOf_eq, Bool.false_eq_true, ↓reduceIte, hd]
      exact Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq, decide_eq_true_eq]; omega)
    · simp only [hq, ↓reduceIte, List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro m hmem
      have hmlt : m < moved := List.mem_range.mp hmem
      have hslot : slotOf h false m < 16 ^ (h + 1) := slotOf_lt h false m (lt_of_lt_of_le hmlt hm)
      have hlt_q : slotOf h false m / 16 ^ k < 16 ^ (h + 1 - k) := by
        rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel hk]
        exact hslot
      simp only [beq_iff_eq]; omega
  · simp only [↓reduceIte, slotHits, blockHits_eq, slotOf_eq, List.countP_eq_length_filter]
    refine congrArg List.length (List.filter_congr fun m _ => ?_)
    exact Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq, decide_eq_true_eq])

lemma slotHits_le_of_eq (h : ℕ) (side : Bool) (q moved : ℕ) (hm : moved ≤ 2 * ppCap (h + 1)) :
    slotHits h side h q moved ≤ ppCap h / 4 := by
  rw [slotHits_eq_blockHits side (by omega) hm]
  cases side
  · simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs
    · exact blockHits_le_of_eq h _ moved
    · exact Nat.zero_le _
  · exact blockHits_le_of_eq h q moved

lemma slotHits_le_of_lt (h : ℕ) (side : Bool) {k : ℕ} (hk : k < h) (q moved : ℕ)
    (hm : moved ≤ 2 * ppCap (h + 1)) :
    slotHits h side k q moved ≤ max 1 (ppCap k / 32) := by
  rw [slotHits_eq_blockHits side (by omega) hm]
  cases side
  · simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs
    · exact blockHits_le_of_lt hk _ moved
    · exact Nat.zero_le _
  · exact blockHits_le_of_lt hk q moved

lemma slotHits_le_quarter (h : ℕ) (side : Bool) {k : ℕ} (hk : k ≤ h) (q moved : ℕ)
    (hm : moved ≤ 2 * ppCap (h + 1)) :
    slotHits h side k q moved ≤ ppCap k / 4 := by
  rcases eq_or_lt_of_le hk with rfl | hlt
  · exact slotHits_le_of_eq k side q moved hm
  · have h1 := slotHits_le_of_lt h side hlt q moved hm
    have hcap : 32 ≤ ppCap k := by
      simp only [ppCap_eq]; exact Nat.le_mul_of_pos_right 32 (by positivity)
    omega

/-- Partition identity: summing `slotHits` at height `k` over all 16 sub-blocks of `(k + 1, q)`
equals `slotHits` at height `k + 1` for block `q`! -/
lemma sum_slotHits_children (h : ℕ) (side : Bool) (k q moved : ℕ) :
    ((List.finRange 16).map fun d => slotHits h side k (16 * q + d.val) moved).sum =
      slotHits h side (k + 1) q moved := by
  induction moved with
  | zero => simp [slotHits_zero]
  | succ m ih =>
    have hmap : ∀ (l : List (Fin 16)),
        (l.map fun d => slotHits h side k (16 * q + d.val) (m + 1)).sum =
        (l.map fun d => slotHits h side k (16 * q + d.val) m).sum +
        (l.map fun d =>
          if slotOf h side m / 16 ^ k = 16 * q + d.val then 1 else 0).sum := by
      intro l
      induction l with
      | nil => simp
      | cons a rest ih' =>
        simp only [List.map_cons, List.sum_cons]
        rw [slotHits_succ, ih']; omega
    rw [hmap (List.finRange 16), ih, slotHits_succ]
    refine congrArg (slotHits h side (k + 1) q m + ·) ?_
    set x := slotOf h side m / 16 ^ k
    have hdiv : slotOf h side m / 16 ^ (k + 1) = x / 16 := by
      rw [pow_succ, Nat.div_div_eq_div_mul]
    rw [hdiv]
    by_cases hxq : x / 16 = q
    · simp only [hxq, ↓reduceIte]
      set d0 : Fin 16 := ⟨x % 16, Nat.mod_lt x (by omega)⟩
      have huniq : ∀ d : Fin 16, (x = 16 * q + d.val) ↔ d = d0 := by
        intro d; constructor
        · intro heq; ext; dsimp [d0]; omega
        · intro rfl; dsimp [d0]; rw [← hxq]; exact (Nat.div_add_mod x 16).symm
      have haux : ∀ (l : List (Fin 16)), l.Nodup →
          (l.map fun d => if x = 16 * q + d.val then 1 else 0).sum =
            if d0 ∈ l then 1 else 0 := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons a rest ih' =>
          intro hnd; rw [List.nodup_cons] at hnd
          simp only [List.map_cons, List.sum_cons, ih' hnd.2, List.mem_cons]
          by_cases had : a = d0
          · subst had
            have h1 : x = 16 * q + d0.val := (huniq d0).mpr rfl
            simp [h1, hnd.1]
          · have h1 : x ≠ 16 * q + a.val := fun h => had ((huniq a).mp h)
            simp [h1, Ne.symm had]
      rw [haux (List.finRange 16) (List.nodup_finRange 16)]
      simp only [List.mem_finRange, ↓reduceIte]
    · simp only [hxq, ↓reduceIte]
      have hzero : ∀ d ∈ List.finRange 16, (if x = 16 * q + d.val then 1 else 0) = 0 := by
        intro d _
        have hne : x ≠ 16 * q + d.val := by intro heq; apply hxq; omega
        simp [hne]
      rw [List.sum_eq_zero]
      intro v hv
      rcases List.mem_map.mp hv with ⟨d, hd, rfl⟩
      exact hzero d hd

/-- Arithmetic cornerstone: any child `u` of a locked node `w` (with `slack ≤ 16`) satisfies
`u.cntOf < ppCap k' / 2`, so `w` NEVER triggers a job while locked (or upon exit)! -/
lemma locked_child_lt_half_cap {hA k' q moved slack uCnt : ℕ} {sideA : Bool}
    (hk' : k' < hA) (hm : moved ≤ 2 * ppCap (hA + 1)) (hsl : slack ≤ 16)
    (d : Fin 16)
    (hbound : 16 * uCnt ≤ 16 * slotHits hA sideA k' (16 * q + d.val) moved +
      slotHits hA sideA (k' + 1) q moved + slack) :
    uCnt < ppCap k' / 2 := by
  have h1 := slotHits_le_of_lt hA sideA hk' (16 * q + d.val) moved hm
  have h2 := slotHits_le_quarter hA sideA (Nat.succ_le_of_lt hk') q moved hm
  have hcap_succ : ppCap (k' + 1) = 2 * ppCap k' := by simp [ppCap_eq, pow_succ]; ring
  simp only [Nat.succ_eq_add_one, hcap_succ] at h2
  cases k' with
  | zero =>
    have hcap0 : ppCap 0 = 32 := rfl
    rw [hcap0] at h1 h2 ⊢
    have h1' : slotHits hA sideA 0 (16 * q + d.val) moved ≤ 1 := by
      have : max 1 (32 / 32) = 1 := by decide
      omega
    omega
  | succ k'' =>
    have hcap_ge : 64 ≤ ppCap (k'' + 1) := by
      have hpow : 2 ≤ 2 ^ (k'' + 1) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (k'' + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      simp only [ppCap_eq]; omega
    have h1' : slotHits hA sideA (k'' + 1) (16 * q + d.val) moved ≤ ppCap (k'' + 1) / 32 := by
      have : max 1 (ppCap (k'' + 1) / 32) ≤ ppCap (k'' + 1) / 32 := max_le (by omega) le_rfl
      omega
    omega

/-- Any active height-`(h+1)` node satisfying `15 * ins + 1 ≤ ppCap (h + 1)` keeps source children
`< ppCap h` and destination children `< ppCap h / 2`. -/
lemma active_ins_bounds {h ins : ℕ} (hins : 15 * ins + 1 ≤ ppCap (h + 1)) :
    ppCap h / 2 + ins < ppCap h ∧ ppCap h / 4 + ins < ppCap h / 2 := by
  have hcap_succ : ppCap (h + 1) = 2 * ppCap h := by simp [ppCap_eq, pow_succ]; ring
  have hcap_ge : 32 ≤ ppCap h := by
    simp only [ppCap_eq]; exact Nat.le_mul_of_pos_right 32 (by positivity)
  omega

/-! ### Exact `insertAtLeaf` Specification -/

/-- Exact functional, count, `toList`, leaf-tag, and `PosSync` specification for `insertAtLeaf`. -/
theorem insertAtLeaf_spec : ∀ {h : ℕ} (t : PPNode h) (subBase relTag x newId : ℕ)
    (pos : Array (ℕ × ℕ)),
    32 ^ h ∣ subBase →
    relTag < 32 ^ h →
    CntOk t →
    t.toList.Nodup →
    newId < pos.size →
    newId ∉ t.toList →
    (∃ es, (relTag, es) ∈ t.leafEntries ∧ x ∈ es) →
    (∀ tag es, (tag, es) ∈ t.leafEntries → ∀ idx (hidx : idx < es.length), es[idx] < pos.size) →
    (∀ tag es, (tag, es) ∈ t.leafEntries →
      ∀ idx (hidx : idx < es.length), pos[es[idx]]? = some (subBase + tag, idx)) →
    let r := insertAtLeaf t (subBase + relTag) x newId pos
    r.1.toList = insertAfterList x newId t.toList ∧
    CntOk r.1 ∧
    r.1.cntOf = t.cntOf + 1 ∧
    r.2.1.size = pos.size ∧
    (∀ z, z ∉ r.1.toList → r.2.1[z]? = pos[z]?) ∧
    (∀ tag es', (tag, es') ∈ r.1.leafEntries → ∃ es, (tag, es) ∈ t.leafEntries) ∧
    (∀ tag es, (tag, es) ∈ r.1.leafEntries →
      ∀ idx (hidx : idx < es.length), r.2.1[es[idx]]? = some (subBase + tag, idx))
  | 0, leaf es, subBase, relTag, x, newId, pos, _, hrel, _, hnd, hnew_sz, hnew_not, hx_mem, hsz,
    _ => by
    have hrel0 : relTag = 0 := by simp at hrel; omega
    subst hrel0
    obtain ⟨es0, hes0, hx0⟩ := hx_mem
    simp only [leafEntries_leaf, List.mem_singleton, Prod.mk.injEq] at hes0
    rw [hes0.2] at hx0
    obtain ⟨pre, suf, hes_eq, hins_eq⟩ := insertAfterList_eq_of_mem (es := es) hnd hx0
    have hnd' : (insertAfterList x newId es).Nodup := by
      have h1 : es.Nodup := hnd
      rw [hes_eq] at h1
      rw [hins_eq]
      have hnew_pre : newId ∉ pre := fun hm => hnew_not (by rw [toList_leaf, hes_eq]; simp [hm])
      have hnew_x : newId ≠ x := fun heq => hnew_not (by rw [toList_leaf, hes_eq]; simp [heq])
      have hnew_suf : newId ∉ suf := fun hm => hnew_not (by rw [toList_leaf, hes_eq]; simp [hm])
      simp only [List.nodup_append, List.nodup_cons, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false, List.nodup_nil, and_true] at h1 ⊢
      refine ⟨⟨h1.1.1, ⟨⟨Ne.symm hnew_x, h1.1.2.1⟩, fun a ha b hb => ?_⟩⟩, h1.2.1,
        fun a ha b hb => ?_⟩
      · rcases hb with rfl | rfl
        · exact h1.1.2.2 a ha b rfl
        · intro heq; exact hnew_pre (heq ▸ ha)
      · rcases ha with hpre | (ha | ha)
        · exact h1.2.2 a (Or.inl hpre) b hb
        · exact h1.2.2 a (Or.inr ha) b hb
        · intro heq; rw [← ha, heq] at hnew_suf; exact hnew_suf hb
    have hsz' : ∀ idx (hidx : idx < (insertAfterList x newId es).length),
        (insertAfterList x newId es)[idx] < pos.size := by
      intro idx hidx
      set v := (insertAfterList x newId es)[idx]
      have hmem : v ∈ pre ++ [x, newId] ++ suf := hins_eq ▸ List.getElem_mem hidx
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with (h1 | (h1 | h1)) | h1
      · have hm : v ∈ es := by rw [hes_eq]; simp [h1]
        obtain ⟨j, hj, hje⟩ := List.getElem_of_mem hm
        rw [← hje]; exact hsz 0 es (by simp [leafEntries_leaf]) j hj
      · have hm : v ∈ es := by rw [hes_eq]; simp [h1]
        obtain ⟨j, hj, hje⟩ := List.getElem_of_mem hm
        rw [← hje]; exact hsz 0 es (by simp [leafEntries_leaf]) j hj
      · rw [h1]; exact hnew_sz
      · have hm : v ∈ es := by rw [hes_eq]; simp [h1]
        obtain ⟨j, hj, hje⟩ := List.getElem_of_mem hm
        rw [← hje]; exact hsz 0 es (by simp [leafEntries_leaf]) j hj
    rw [insertAtLeaf_leaf]; dsimp only
    rw [Nat.add_zero]
    refine ⟨rfl, ?_, ?_, setBucketPos_size pos subBase _, ?_, ?_, ?_⟩
    · simp only [cntOk_leaf_iff]; rw [hins_eq]; simp
    · simp only [cntOf_leaf, insertAfterList_length]
    · intro z hz; exact setBucketPos_get_of_notMem pos subBase _ (by simpa [toList_leaf,
      toList_branch] using hz)
    · intro tag es_out hmem
      simp only [leafEntries_leaf, List.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩
      exact ⟨es, by simp [leafEntries_leaf]⟩
    · intro tag es_out hmem idx hidx
      simp only [leafEntries_leaf, List.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩
      rw [Nat.add_zero]
      exact setBucketPos_get_of_mem pos subBase _ hnd' hidx (hsz' idx hidx)
  | h + 1, branch cnt side job ch, subBase, relTag, x, newId, pos, hdvd, hrel, hOk, hnd, hnew_sz,
    hnew_not, hx_mem, hsz, hsync => by
    rcases hOk with ⟨hcnt_eq, hcnt_pos, hch_ok⟩
    have hmod_top : (subBase + relTag) % 32 ^ (h + 1) = relTag := by
      obtain ⟨K, rfl⟩ := hdvd
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrel]
    have hdiv_top : (subBase + relTag) / 32 ^ (h + 1) * 32 ^ (h + 1) = subBase := by
      obtain ⟨K, rfl⟩ := hdvd
      rw [Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hrel, Nat.add_zero, mul_comm]
    have hq_lt : relTag / 32 ^ h < 32 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      simpa [pow_succ, mul_comm] using hrel
    set i : Fin 32 := ⟨(relTag / 32 ^ h) % 32, Nat.mod_lt _ (by omega)⟩
    have hi_val : i.val = relTag / 32 ^ h := Nat.mod_eq_of_lt hq_lt
    set remTag := relTag % 32 ^ h
    have hrem_lt : remTag < 32 ^ h := Nat.mod_lt _ (by positivity)
    have hdecomp : i.val * 32 ^ h + remTag = relTag := by
      rw [hi_val, mul_comm]; exact Nat.div_add_mod relTag (32 ^ h)
    have hfull_eq : (subBase + relTag) / 32 ^ (h + 1) * 32 ^ (h + 1) +
        i.val * 32 ^ h + remTag = (subBase + i.val * 32 ^ h) + remTag := by
      rw [hdiv_top]
    have hdvd_child : 32 ^ h ∣ subBase + i.val * 32 ^ h := by
      obtain ⟨K, rfl⟩ := hdvd
      refine ⟨32 * K + i.val, ?_⟩
      rw [pow_succ]; ring
    -- Since `(relTag, es) ∈ leafEntries`, `ch i` MUST be `some child` containing `(remTag, es)`!
    obtain ⟨es_x, hmem_x, hx_in_es⟩ := hx_mem
    have hci_exists : ∃ child, ch i = some child ∧ (remTag, es_x) ∈ child.leafEntries := by
      simp only [leafEntries_branch, List.mem_flatMap] at hmem_x
      rcases hmem_x with ⟨j, _, hj⟩
      cases hcj : ch j with
      | none => simp [hcj] at hj
      | some tj =>
        simp only [hcj, List.mem_map, Prod.mk.injEq] at hj
        rcases hj with ⟨⟨tag', es'⟩, hmt, htag_eq, rfl⟩
        have ht'_lt := leafEntries_tag_lt tj tag' es' hmt
        have hji : j = i := by
          ext; rw [hi_val]
          have : (j.val * 32 ^ h + tag') / 32 ^ h = j.val := by
            rw [mul_comm, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt ht'_lt, Nat.add_zero]
          rw [← htag_eq, this]
        subst hji
        have hrem_eq : tag' = remTag := by omega
        exact ⟨tj, hcj, hrem_eq ▸ hmt⟩
    rcases hci_exists with ⟨child, hci, hrem_mem⟩
    have hsplit := flatMap_finRange_split (fun j => optToList (ch j)) i
    have hchild_nd : child.toList.Nodup := by
      have hnd' : ((List.finRange 32).flatMap fun j => optToList (ch j)).Nodup := hnd
      rw [hsplit, List.nodup_append, List.nodup_append] at hnd'
      simpa [optToList_eq, hci] using hnd'.1.2.1
    have hchild_new_not : newId ∉ child.toList := by
      intro hm; apply hnew_not
      exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i, by simpa [optToList_eq, hci] using hm⟩
    have hchild_sz : ∀ tag es, (tag, es) ∈ child.leafEntries →
        ∀ idx (hidx : idx < es.length), es[idx] < pos.size := by
      intro tag es hmt idx hidx
      exact hsz (i.val * 32 ^ h + tag) es (by
        simp only [leafEntries_branch, List.mem_flatMap]
        exact ⟨i, List.mem_finRange i, by simpa [hci] using hmt⟩) idx hidx
    have hchild_sync : ∀ tag es, (tag, es) ∈ child.leafEntries →
        ∀ idx (hidx : idx < es.length),
          pos[es[idx]]? = some (subBase + i.val * 32 ^ h + tag, idx) := by
      intro tag es hmt idx hidx
      simpa [Nat.add_assoc] using hsync (i.val * 32 ^ h + tag) es (by
        simp only [leafEntries_branch, List.mem_flatMap]
        exact ⟨i, List.mem_finRange i, by simpa [hci] using hmt⟩) idx hidx
    have ih := insertAtLeaf_spec child (subBase + i.val * 32 ^ h) remTag x newId pos
      hdvd_child hrem_lt (hch_ok i child hci) hchild_nd hnew_sz hchild_new_not
      ⟨es_x, hrem_mem, hx_in_es⟩ hchild_sz hchild_sync
    rcases hins : insertAtLeaf child (subBase + i.val * 32 ^ h + remTag) x newId pos with
      ⟨child', pos', st'⟩
    rw [hins] at ih
    dsimp only at ih
    rcases ih with ⟨ih_list, ih_ok, ih_cnt, ih_sz, ih_out, ih_tags, ih_sync⟩
    set ch' := Function.update ch i (some child')
    have hupd_flat : (branch (cnt + 1) side job ch').toList =
        ((List.finRange 32).take i.val).flatMap (fun j => optToList (ch j)) ++ child'.toList ++
        ((List.finRange 32).drop (i.val + 1)).flatMap (fun j => optToList (ch j)) := by
      have heq_fn : (fun j => optToList (ch' j)) =
          Function.update (fun j => optToList (ch j)) i child'.toList := by
        ext j; by_cases hji : j = i
        · subst hji; simp [ch', optToList_eq]
        · simp [ch', hji]
      change (List.finRange 32).flatMap (fun j => optToList (ch' j)) = _
      rw [heq_fn, flatMap_finRange_update]
    have hx_mem_child : x ∈ child.toList := by
      rw [← leafEntries_flatMap_snd child, List.mem_flatMap]
      exact ⟨(remTag, es_x), hrem_mem, hx_in_es⟩
    have hx_not_take : x ∉ ((List.finRange 32).take i.val).flatMap (fun j => optToList (ch j)) := by
      have hnd' : ((List.finRange 32).flatMap fun j => optToList (ch j)).Nodup := hnd
      rw [hsplit, List.nodup_append, List.nodup_append] at hnd'
      intro hm
      exact hnd'.1.2.2 x hm x (by simpa [optToList_eq, hci] using hx_mem_child) rfl
    have hins_append : ∀ (l₁ l₂ : List ℕ), x ∉ l₁ → x ∈ l₂ →
        insertAfterList x newId (l₁ ++ l₂) = l₁ ++ insertAfterList x newId l₂ := by
      intro l₁ l₂ hnot _
      induction l₁ with
      | nil => rfl
      | cons a rest ihr =>
        have hax : a ≠ x := fun h => hnot (by simp [h])
        have hnr : x ∉ rest := fun h => hnot (List.mem_cons_of_mem _ h)
        simp [insertAfterList_cons, hax, ihr hnr]
    have hins_append_right : ∀ (l₁ l₂ : List ℕ), x ∈ l₁ → l₁.Nodup →
        insertAfterList x newId (l₁ ++ l₂) = insertAfterList x newId l₁ ++ l₂ := by
      intro l₁ l₂ hmem hnd1
      induction l₁ with
      | nil => cases hmem
      | cons a rest ihr =>
        rw [List.nodup_cons] at hnd1
        by_cases hax : a = x
        · subst hax; simp [insertAfterList_cons]
        · have hxr : x ∈ rest := (List.mem_cons.mp hmem).resolve_left (Ne.symm hax)
          simp [insertAfterList_cons, hax, ihr hxr hnd1.2]
    have hall_upd : allCnt ch' = cnt + 1 := by
      have h1 := allCnt_update ch i (some child')
      simp only [optCnt_eq, hci, ih_cnt] at h1
      change allCnt ch' + child.cntOf = allCnt ch + (child.cntOf + 1) at h1
      omega
    rw [insertAtLeaf_branch]; dsimp only
    simp only [hmod_top, hdiv_top]
    have hci' : ch ⟨relTag / 32 ^ h % 32, Nat.mod_lt _ (by omega)⟩ = some child := hci
    rw [hci']; dsimp only
    have hins' : insertAtLeaf child (subBase + i.val * 32 ^ h + remTag) x newId pos =
        (child', pos', st') := hins
    rw [show subBase + ↑(⟨relTag / 32 ^ h % 32, Nat.mod_lt _ (by omega)⟩ : Fin 32) * 32 ^ h +
        relTag % 32 ^ h = subBase + i.val * 32 ^ h + remTag from rfl, hins']
    dsimp only
    refine ⟨?_, ?_, by simp [cntOf_branch], ih_sz, ?_, ?_, ?_⟩
    · rw [hupd_flat, ih_list]
      have htop : (branch cnt side job ch).toList =
          ((List.finRange 32).take i.val).flatMap (fun j => optToList (ch j)) ++ child.toList ++
          ((List.finRange 32).drop (i.val + 1)).flatMap (fun j => optToList (ch j)) := by
        simpa [toList_leaf, toList_branch, optToList_eq, hci] using hsplit
      conv_rhs =>
        rw [htop, List.append_assoc,
          hins_append _ _ hx_not_take (List.mem_append_left _ hx_mem_child),
          hins_append_right _ _ hx_mem_child hchild_nd]
      rw [List.append_assoc]
    · refine ⟨hall_upd.symm, by omega, fun j tj hjt => ?_⟩
      change ch' j = some tj at hjt
      by_cases hji : j = i
      · subst hji; simp only [ch', Function.update_self, Option.some.injEq] at hjt
        exact hjt ▸ ih_ok
      · simp only [ch', Function.update_of_ne hji] at hjt; exact hch_ok j tj hjt
    · intro z hz
      apply ih_out
      intro hzc; apply hz
      rw [hupd_flat]; exact List.mem_append_left _ (List.mem_append_right _ hzc)
    · intro tag es' hmem
      simp only [leafEntries_branch, List.mem_flatMap] at hmem
      rcases hmem with ⟨j, _, hj⟩
      change (tag, es') ∈ match ch' j with
        | none => []
        | some t => t.leafEntries.map fun (p : ℕ × List ℕ) => (j.val * 32 ^ h + p.1, p.2) at hj
      by_cases hji : j = i
      · subst hji
        simp only [ch', Function.update_self, List.mem_map, Prod.mk.injEq] at hj
        rcases hj with ⟨⟨t0, e0⟩, hmt0, rfl, rfl⟩
        obtain ⟨e_old, he_old⟩ := ih_tags t0 e0 hmt0
        exact ⟨e_old, by
          simp only [leafEntries_branch, List.mem_flatMap]
          exact ⟨i, List.mem_finRange i, by simpa [hci] using he_old⟩⟩
      · simp only [ch', Function.update_of_ne hji] at hj
        cases hcj : ch j with
        | none => simp [hcj] at hj
        | some tj =>
          simp only [hcj, List.mem_map, Prod.mk.injEq] at hj
          rcases hj with ⟨⟨t0, e0⟩, hmt0, rfl, rfl⟩
          exact ⟨e0, by
            simp only [leafEntries_branch, List.mem_flatMap]
            exact ⟨j, List.mem_finRange j, by simpa [hcj] using hmt0⟩⟩
    · intro tag es' hmem idx hidx
      simp only [leafEntries_branch, List.mem_flatMap] at hmem
      rcases hmem with ⟨j, _, hj⟩
      change (tag, es') ∈ match ch' j with
        | none => []
        | some t => t.leafEntries.map fun (p : ℕ × List ℕ) => (j.val * 32 ^ h + p.1, p.2) at hj
      by_cases hji : j = i
      · subst hji
        simp only [ch', Function.update_self, List.mem_map, Prod.mk.injEq] at hj
        rcases hj with ⟨⟨t0, e0⟩, hmt0, rfl, rfl⟩
        simpa [Nat.add_assoc] using ih_sync t0 e0 hmt0 idx hidx
      · simp only [ch', Function.update_of_ne hji] at hj
        cases hcj : ch j with
        | none => simp [hcj] at hj
        | some tj =>
          simp only [hcj, List.mem_map, Prod.mk.injEq] at hj
          rcases hj with ⟨⟨t0, e0⟩, hmt0, rfl, rfl⟩
          have hmem_j : e0[idx] ∈ tj.toList := by
            rw [← leafEntries_flatMap_snd tj, List.mem_flatMap]
            exact ⟨(t0, e0), hmt0, List.getElem_mem hidx⟩
          have hnot_c' : e0[idx] ∉ child'.toList := by
            rw [ih_list]
            obtain ⟨p1, s1, h1, h2⟩ := insertAfterList_eq_of_mem hchild_nd hx_mem_child
            rw [h2]
            intro hm
            have hdisj : ∀ (l : List (Fin 32)), l.Nodup →
                (l.flatMap fun k => optToList (ch k)).Nodup →
                ∀ a b, a ∈ l → b ∈ l → a ≠ b → ∀ z, z ∈ optToList (ch a) →
                  z ∉ optToList (ch b) := by
              intro l
              induction l with
              | nil => intro _ _ _ _ ha; cases ha
              | cons u us ihd =>
                intro hndu hndf a b ha hb hab z hza hzb
                rw [List.nodup_cons] at hndu
                rw [List.flatMap_cons, List.nodup_append] at hndf
                rcases List.mem_cons.mp ha with rfl | ha' <;>
                  rcases List.mem_cons.mp hb with rfl | hb'
                · exact hab rfl
                · exact hndf.2.2 z hza z (List.mem_flatMap.mpr ⟨b, hb', hzb⟩) rfl
                · exact hndf.2.2 z hzb z (List.mem_flatMap.mpr ⟨a, ha', hza⟩) rfl
                · exact ihd hndu.2 hndf.2.1 a b ha' hb' hab z hza hzb
            have hnot_c : e0[idx] ∉ child.toList := by
              simpa [optToList_eq, hci] using
                hdisj (List.finRange 32) (List.nodup_finRange 32) hnd j i
                  (List.mem_finRange j) (List.mem_finRange i) hji (e0[idx])
                  (by simpa [optToList_eq, hcj] using hmem_j)
            have hne_new : e0[idx] ≠ newId := by
              intro heq; apply hnew_not
              exact List.mem_flatMap.mpr ⟨j, List.mem_finRange j,
                by simpa [optToList_eq, hcj, heq] using hmem_j⟩
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with (h | (h | h)) | h
            · exact hnot_c (by rw [h1]; simp [h])
            · exact hnot_c (by rw [h1]; simp [h])
            · exact hne_new h
            · exact hnot_c (by rw [h1]; simp [h])
          rw [ih_out _ hnot_c']
          exact hsync (j.val * 32 ^ h + t0) e0 (by
            simp only [leafEntries_branch, List.mem_flatMap]
            exact ⟨j, List.mem_finRange j, by simpa [hcj] using hmt0⟩) idx hidx

/-! ### Unified Inductive Invariant (`PPMode`, `NodeInv`) -/

/-- Verification mode for a `PPNode k`: either `.normal` (free of any enclosing ancestor write
cursor) or `.locked hA sideA movedA slack q` (currently on the active write-cursor path of an
ancestor at height `hA + 1`, with residual insertion slack `slack ≤ 16`). -/
inductive PPMode
  | normal
  | locked (hA : ℕ) (sideA : Bool) (movedA slack q : ℕ)

/-- Block `q` is strictly ahead of cursor `curBlock` in write direction `side`. -/
@[expose] def BlockAhead (side : Bool) (curBlock q : ℕ) : Prop :=
  if side then curBlock < q else q < curBlock

/-- Block `q` has already been permanently exited by cursor `curBlock` in write direction `side`. -/
@[expose] def BlockExited (side : Bool) (curBlock q : ℕ) : Prop :=
  if side then q < curBlock else curBlock < q

lemma trichotomy_block (side : Bool) (curBlock q : ℕ) :
    BlockAhead side curBlock q ∨ q = curBlock ∨ BlockExited side curBlock q := by
  cases side <;> simp only [BlockAhead, BlockExited, Bool.false_eq_true, ↓reduceIte] <;> omega

/-- Whether `pend` represents an unswept pending insertion at the current node (depth `0`). -/
@[expose] def isPendingRoot : Option (ℕ × ℕ) → Bool
  | some (0, _) => true
  | _ => false

/-- Route a pending sweep `(d, tag)` at height `h + 1` down to child slot `i : Fin 32`. -/
@[expose] def childPend (h : ℕ) (pend : Option (ℕ × ℕ)) (i : Fin 32) : Option (ℕ × ℕ) :=
  match pend with
  | none => none
  | some (d, tag) =>
    let ti : Fin 32 := ⟨((tag % 32 ^ (h + 1)) / 32 ^ h) % 32, Nat.mod_lt _ (by omega)⟩
    if i = ti then
      match d with
      | 0 => some (0, tag % 32 ^ h)
      | d' + 1 => some (d', tag % 32 ^ h)
    else none

/-- **Unified Ping-Pong Inductive Invariant**:
- In `.normal` mode (`pend = none`): steady-state valid subtree; `pend = some (d, tag)` allows a
  single pending insertion along `tag` from depth `d` downward.
- In `.locked hA sideA movedA slack q` mode: subtree sits on the write-cursor path of an active
  height-`(hA + 1)` ancestor (`side = false, job = none`, right half empty, child counts bounded by
  `16 * cnt ≤ 16 * slotHits_child + slotHits_self + slack`), guaranteeing single-writer exclusivity
  and automatic transition to `.normal` once the ancestor exits or finishes! -/
@[expose] def NodeInv : {h : ℕ} → PPMode → Option (ℕ × ℕ) → PPNode h → Prop
  | 0, _, _, leaf es => CntOk (leaf es) ∧ es.length ≤ ppCap 0
  | h + 1, .locked hA sideA movedA slack q, pend, branch cnt side job ch =>
    h + 1 ≤ hA ∧ movedA ≤ 2 * ppCap (hA + 1) ∧ slack ≤ 16 ∧
    CntOk (branch cnt side job ch) ∧
    side = false ∧ job = none ∧
    (∀ d : Fin 16, ch (halfSlot true d) = none) ∧
    let curBlock := slotOf hA sideA movedA / 16 ^ h
    ∀ d : Fin 16,
      let s := halfSlot false d
      let qd := 16 * q + d.val
      16 * optCnt (ch s) ≤ 16 * slotHits hA sideA h qd movedA +
        slotHits hA sideA (h + 1) q movedA + slack ∧
      ∀ c, ch s = some c →
        ¬ BlockAhead sideA curBlock qd ∧
        (BlockExited sideA curBlock qd → NodeInv .normal (childPend h pend s) c) ∧
        (qd = curBlock → NodeInv (.locked hA sideA movedA slack qd) (childPend h pend s) c)
  | h + 1, .normal, pend, branch cnt side none ch =>
    CntOk (branch cnt side none ch) ∧
    cnt ≤ ppCap (h + 1) ∧
    (∀ d : Fin 16, ch (halfSlot (!side) d) = none) ∧
    ∀ d : Fin 16,
      let s := halfSlot side d
      let cp := childPend h pend s
      optCnt (ch s) < ppCap h / 2 + (if isPendingRoot pend ∧ cp.isSome then 1 else 0) ∧
      ∀ c, ch s = some c → NodeInv .normal cp c
  | h + 1, .normal, pend, branch cnt side (some j) ch =>
    let pf := if isPendingRoot pend then 1 else 0
    CntOk (branch cnt side (some j) ch) ∧
    cnt ≤ ppCap (h + 1) ∧
    0 < halfCnt ch side ∧
    16 * (j.ins + 1) ≤ j.moved ∧
    halfCnt ch side + j.moved ≤ ppCap (h + 1) + j.ins + pf ∧
    MoveFrontier side j ch ∧
    (∀ d : Fin 16,
      let s := halfSlot side d
      optCnt (ch s) ≤ ppCap h / 2 + j.ins + pf ∧
      ∀ c, ch s = some c → NodeInv .normal (childPend h pend s) c) ∧
    (let curDigit := slotOf h side j.moved / 16 ^ h
     ∀ d : Fin 16,
       let s := halfSlot (!side) d
       let cp := childPend h pend s
       optCnt (ch s) ≤ slotHits h side h d.val j.moved + j.ins + pf ∧
       ∀ c, ch s = some c →
         ¬ BlockAhead side curDigit d.val ∧
         (BlockExited side curDigit d.val → NodeInv .normal cp c) ∧
         (d.val = curDigit →
           NodeInv (.locked h side j.moved (if isPendingRoot pend ∧ cp.isSome then 16 else 0) d.val)
             cp c))

/-- Steady-state validity for a `PPNode h`. -/
abbrev Valid {h : ℕ} (t : PPNode h) : Prop := NodeInv .normal none t

lemma NodeInv.cntOk : ∀ {h : ℕ} {mode : PPMode} {pend : Option (ℕ × ℕ)} {t : PPNode h},
    NodeInv mode pend t → CntOk t
  | 0, _, _, leaf _, h => h.1
  | _ + 1, .locked _ _ _ _ _, _, branch _ _ _ _, h => h.2.2.2.1
  | _ + 1, .normal, _, branch _ _ none _, h => h.1
  | _ + 1, .normal, _, branch _ _ (some _) _, h => h.1

lemma NodeInv.leafCapOk : ∀ {h : ℕ} {mode : PPMode} {pend : Option (ℕ × ℕ)} {t : PPNode h},
    NodeInv mode pend t → LeafCapOk 32 t
  | 0, _, _, leaf _, h => h.2
  | h + 1, .locked hA sideA movedA slack q, pend, branch cnt side job ch, hinv => by
    rcases hinv with ⟨_, _, _, _, _, _, hright, hleft⟩
    intro i c hci
    rcases fin32_eq_halfSlot i with ⟨d, hi⟩ | ⟨d, hi⟩
    · subst hi
      have hc := (hleft d).2 c hci
      rcases trichotomy_block sideA (slotOf hA sideA movedA / 16 ^ h) (16 * q + d.val) with
        ha | heq | hex
      · exact absurd ha hc.1
      · exact NodeInv.leafCapOk (hc.2.2 heq)
      · exact NodeInv.leafCapOk (hc.2.1 hex)
    · subst hi; simp [hright d] at hci
  | h + 1, .normal, pend, branch cnt side none ch, hinv => by
    rcases hinv with ⟨_, _, hother, hside⟩
    intro i c hci
    rcases fin32_eq_halfSlot_side side i with ⟨d, hi⟩ | ⟨d, hi⟩
    · subst hi; exact NodeInv.leafCapOk ((hside d).2 c hci)
    · subst hi; simp [hother d] at hci
  | h + 1, .normal, pend, branch cnt side (some j) ch, hinv => by
    rcases hinv with ⟨_, _, _, _, _, _, hsrc, hdst⟩
    intro i c hci
    rcases fin32_eq_halfSlot_side side i with ⟨d, hi⟩ | ⟨d, hi⟩
    · subst hi; exact NodeInv.leafCapOk ((hsrc d).2 c hci)
    · subst hi
      have hc := (hdst d).2 c hci
      rcases trichotomy_block side (slotOf h side j.moved / 16 ^ h) d.val with ha | heq | hex
      · exact absurd ha hc.1
      · exact NodeInv.leafCapOk (hc.2.2 heq)
      · exact NodeInv.leafCapOk (hc.2.1 hex)

/-- Monotonicity of `NodeInv` in `slack` (locked mode) and `pend` (`none → pend`). -/
lemma NodeInv.mono_slack : ∀ {h hA movedA s₁ s₂ q : ℕ} {sideA : Bool}
    {pend : Option (ℕ × ℕ)} {t : PPNode h},
    s₁ ≤ s₂ → s₂ ≤ 16 →
    NodeInv (.locked hA sideA movedA s₁ q) pend t →
    NodeInv (.locked hA sideA movedA s₂ q) pend t
  | 0, _, _, _, _, _, _, _, leaf _, _, _, hinv => hinv
  | h + 1, hA, movedA, s₁, s₂, q, sideA, pend, branch cnt side job ch, hs, hs2, hinv => by
    rcases hinv with ⟨hh, hm, _, hOk, hsf, hjn, hright, hleft⟩
    refine ⟨hh, hm, hs2, hOk, hsf, hjn, hright, fun d => ?_⟩
    obtain ⟨hcnt, hc⟩ := hleft d
    refine ⟨by omega, fun c hcs => ?_⟩
    obtain ⟨hna, hex, hcur⟩ := hc c hcs
    exact ⟨hna, hex, fun heq => NodeInv.mono_slack hs hs2 (hcur heq)⟩

lemma NodeInv.mono_pend : ∀ {h : ℕ} {mode : PPMode} {pend : Option (ℕ × ℕ)} {t : PPNode h},
    NodeInv mode none t → NodeInv mode pend t
  | 0, _, _, leaf _, hinv => hinv
  | h + 1, .locked hA sideA movedA slack q, pend, branch cnt side job ch, hinv => by
    rcases hinv with ⟨hh, hm, hsl, hOk, hsf, hjn, hright, hleft⟩
    refine ⟨hh, hm, hsl, hOk, hsf, hjn, hright, fun d => ?_⟩
    obtain ⟨hcnt, hc⟩ := hleft d
    refine ⟨hcnt, fun c hcs => ?_⟩
    obtain ⟨hna, hex, hcur⟩ := hc c hcs
    exact ⟨hna, fun he => NodeInv.mono_pend (hex he), fun he => NodeInv.mono_pend (hcur he)⟩
  | h + 1, .normal, pend, branch cnt side none ch, hinv => by
    rcases hinv with ⟨hOk, hcap, hother, hside⟩
    refine ⟨hOk, hcap, hother, fun d => ?_⟩
    obtain ⟨hcnt, hc⟩ := hside d
    simp only [isPendingRoot, Bool.false_eq_true, false_and, ↓reduceIte, Nat.add_zero] at hcnt
    refine ⟨by split_ifs <;> omega, fun c hcs => NodeInv.mono_pend (hc c hcs)⟩
  | h + 1, .normal, pend, branch cnt side (some j) ch, hinv => by
    rcases hinv with ⟨hOk, hcap, hpos, hmov, hwork, hfr, hsrc, hdst⟩
    simp only [isPendingRoot, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hwork
    refine ⟨hOk, hcap, hpos, hmov, ?_, hfr, fun d => ?_, fun d => ?_⟩
    · split_ifs <;> omega
    · obtain ⟨hcnt, hc⟩ := hsrc d
      simp only [isPendingRoot, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcnt
      exact ⟨by split_ifs <;> omega, fun c hcs => NodeInv.mono_pend (hc c hcs)⟩
    · obtain ⟨hcnt, hc⟩ := hdst d
      simp only [isPendingRoot, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcnt
      refine ⟨by split_ifs <;> omega, fun c hcs => ?_⟩
      obtain ⟨hna, hex, hcur⟩ := hc c hcs
      refine ⟨hna, fun he => NodeInv.mono_pend (hex he), fun he => ?_⟩
      have h0 :
          NodeInv (.locked h side j.moved 0 d.val) (childPend h pend (halfSlot (!side) d)) c :=
        NodeInv.mono_pend (by simpa [isPendingRoot, childPend] using hcur he)
      split_ifs
      · exact NodeInv.mono_slack (by omega) (by omega) h0
      · exact h0

/-- Transition from `.locked` (with any `slack ≤ 16`) to `.normal` when the writing ancestor exits
or finishes! -/
lemma NodeInv.locked_to_normal : ∀ {h hA movedA slack q : ℕ} {sideA : Bool}
    {pend : Option (ℕ × ℕ)} {t : PPNode h},
    NodeInv (.locked hA sideA movedA slack q) pend t →
    NodeInv .normal pend t
  | 0, _, _, _, _, _, _, leaf _, hinv => hinv
  | h + 1, hA, movedA, slack, q, sideA, pend, branch cnt side job ch, hinv => by
    rcases hinv with ⟨hh, hm, hsl, hOk, rfl, rfl, hright, hleft⟩
    -- Compute `cnt ≤ ppCap (h + 1)` by summing the 16 child inequalities!
    have hcnt_le : cnt ≤ ppCap (h + 1) := by
      rcases hOk with ⟨hcnt_all, _, _⟩
      have hsum_all : cnt = halfCnt ch false := by
        rw [hcnt_all, allCnt_eq_halfCnt_add]
        have hr0 : halfCnt ch true = 0 := by
          rw [halfCnt_eq_sum]; simp [hright, optCnt_eq]
        omega
      have h16_sum : 16 * halfCnt ch false ≤
          16 * ((List.finRange 16).map fun d =>
            slotHits hA sideA h (16 * q + d.val) movedA).sum +
          16 * (slotHits hA sideA (h + 1) q movedA + slack) := by
        rw [halfCnt_eq_sum]
        have haux : ∀ (l : List (Fin 16)),
            16 * (l.map fun d => optCnt (ch (halfSlot false d))).sum ≤
              16 * (l.map fun d => slotHits hA sideA h (16 * q + d.val) movedA).sum +
              l.length * (slotHits hA sideA (h + 1) q movedA + slack) := by
          intro l
          induction l with
          | nil => simp
          | cons d rest ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons]
            have hd := (hleft d).1
            nlinarith
        simpa using haux (List.finRange 16)
      rw [sum_slotHits_children] at h16_sum
      have hq_le := slotHits_le_quarter hA sideA hh q movedA hm
      have hcap_ge : 64 ≤ ppCap (h + 1) := by
        have : 2 ≤ 2 ^ (h + 1) := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (h + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        simp only [ppCap_eq]; omega
      omega
    refine ⟨hOk, hcnt_le, hright, fun d => ?_⟩
    obtain ⟨hbd, hc⟩ := hleft d
    have hlt := locked_child_lt_half_cap (Nat.lt_of_succ_le hh) hm hsl d hbd
    refine ⟨by omega, fun c hcs => ?_⟩
    obtain ⟨hna, hex, hcur⟩ := hc c hcs
    rcases trichotomy_block sideA (slotOf hA sideA movedA / 16 ^ h) (16 * q + d.val) with
      ha | heq | he
    · exact absurd ha hna
    · exact NodeInv.locked_to_normal (hcur heq)
    · exact hex he

/-- Once the sweep depth `d` reaches or exceeds tree height `h`, `NodeInv` collapses to
`pend = none` (steady-state valid)! -/
lemma NodeInv.of_depth_ge : ∀ {h d tag : ℕ} {mode : PPMode} {t : PPNode h},
    h ≤ d → NodeInv mode (some (d, tag)) t → NodeInv mode none t
  | 0, _, _, _, leaf _, _, hinv => hinv
  | h + 1, d, tag, .locked hA sideA movedA slack q, branch cnt side job ch, hd, hinv => by
    obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ d by omega)
    rcases hinv with ⟨hh, hm, hsl, hOk, hsf, hjn, hright, hleft⟩
    refine ⟨hh, hm, hsl, hOk, hsf, hjn, hright, fun j => ?_⟩
    obtain ⟨hbd, hc⟩ := hleft j
    refine ⟨hbd, fun c hcs => ?_⟩
    obtain ⟨hna, hex, hcur⟩ := hc c hcs
    have hcp : ∀ {m : PPMode}, NodeInv m (childPend h (some (1 + d', tag)) (halfSlot false j)) c →
        NodeInv m none c := by
      intro m hm'
      simp only [childPend] at hm'
      split_ifs at hm'
      · rw [Nat.add_comm] at hm'
        exact NodeInv.of_depth_ge (by omega) hm'
      · exact hm'
    exact ⟨hna, fun he => hcp (hex he), fun he => hcp (hcur he)⟩
  | h + 1, d, tag, .normal, branch cnt side none ch, hd, hinv => by
    obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ d by omega)
    have hroot : isPendingRoot (some (1 + d', tag)) = false := by
      rw [Nat.add_comm]; rfl
    rcases hinv with ⟨hOk, hcap, hother, hside⟩
    refine ⟨hOk, hcap, hother, fun j => ?_⟩
    obtain ⟨hbd, hc⟩ := hside j
    simp only [hroot, Bool.false_eq_true, false_and, ↓reduceIte, Nat.add_zero] at hbd
    refine ⟨by simpa [isPendingRoot] using hbd, fun c hcs => ?_⟩
    have hm' := hc c hcs
    simp only [childPend] at hm'
    split_ifs at hm'
    · rw [Nat.add_comm] at hm'
      exact NodeInv.of_depth_ge (by omega) hm'
    · exact hm'
  | h + 1, d, tag, .normal, branch cnt side (some j) ch, hd, hinv => by
    obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ d by omega)
    have hroot : isPendingRoot (some (1 + d', tag)) = false := by
      rw [Nat.add_comm]; rfl
    rcases hinv with ⟨hOk, hcap, hpos, hmov, hwork, hfr, hsrc, hdst⟩
    simp only [hroot, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hwork
    refine ⟨hOk, hcap, hpos, hmov, by simpa [isPendingRoot] using hwork, hfr, fun k => ?_,
      fun k => ?_⟩
    · obtain ⟨hbd, hc⟩ := hsrc k
      simp only [hroot, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hbd
      refine ⟨by simpa [isPendingRoot] using hbd, fun c hcs => ?_⟩
      have hm' := hc c hcs
      simp only [childPend] at hm'
      split_ifs at hm'
      · rw [Nat.add_comm] at hm'
        exact NodeInv.of_depth_ge (by omega) hm'
      · exact hm'
    · obtain ⟨hbd, hc⟩ := hdst k
      simp only [hroot, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hbd
      refine ⟨by simpa [isPendingRoot] using hbd, fun c hcs => ?_⟩
      obtain ⟨hna, hex, hcur⟩ := hc c hcs
      simp only [hroot, Bool.false_eq_true, false_and, ↓reduceIte] at hcur
      have hcp : ∀ {m : PPMode}, NodeInv m (childPend h (some (1 +
        d', tag)) (halfSlot (!side) k)) c →
          NodeInv m none c := by
        intro m hm'
        simp only [childPend] at hm'
        split_ifs at hm'
        · rw [Nat.add_comm] at hm'
          exact NodeInv.of_depth_ge (by omega) hm'
        · exact hm'
      refine ⟨hna, fun he => hcp (hex he), fun he => ?_⟩
      simpa [isPendingRoot, childPend] using hcp (hcur he)

/-- Predicate stating that a mode has zero locked slack (always `True` for `.normal`). -/
@[expose] def PPMode.ZeroSlack : PPMode → Prop
  | .locked _ _ _ s _ => s = 0
  | .normal => True

/-- Every child of a steady-state valid (or `pend = none`, `slack = 0`) node has count strictly
less than `ppCap h`, so an insertion into any child never exceeds `ppCap h`! -/
lemma child_cntOf_lt_cap_of_none {h : ℕ} {mode : PPMode} {t : PPNode (h + 1)}
    (hinv : NodeInv mode none t) (hsl : mode.ZeroSlack) :
    match t with
    | branch _ _ _ ch => ∀ i c, ch i = some c → c.cntOf < ppCap h := by
  cases t with
  | mk cnt side job ch =>
    intro i c hci
    cases mode with
    | locked hA sideA movedA slack q =>
      dsimp only [PPMode.ZeroSlack] at hsl; subst hsl
      rcases hinv with ⟨hh, hm, _, _, _, _, hright, hleft⟩
      rcases fin32_eq_halfSlot i with ⟨d, hi⟩ | ⟨d, hi⟩
      · subst hi
        have hlt := locked_child_lt_half_cap (Nat.lt_of_succ_le hh) hm (by omega) d (hleft d).1
        simp only [optCnt_eq, hci] at hlt
        omega
      · subst hi; simp [hright d] at hci
    | normal =>
      cases job with
      | none =>
        rcases hinv with ⟨_, _, hother, hside⟩
        rcases fin32_eq_halfSlot_side side i with ⟨d, hi⟩ | ⟨d, hi⟩
        · subst hi
          have hbd := (hside d).1
          simp only [isPendingRoot, Bool.false_eq_true, false_and, ↓reduceIte, optCnt_eq,
            hci] at hbd
          omega
        · subst hi; simp [hother d] at hci
      | some j =>
        rcases hinv with ⟨_, _, hpos, hmov, hwork, _, hsrc, hdst⟩
        simp only [isPendingRoot, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hwork
        have hins : 15 * j.ins + 1 ≤ ppCap (h + 1) := by omega
        obtain ⟨h1, h2⟩ := active_ins_bounds hins
        rcases fin32_eq_halfSlot_side side i with ⟨d, hi⟩ | ⟨d, hi⟩
        · subst hi
          have hbd := (hsrc d).1
          simp only [isPendingRoot, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, optCnt_eq,
            hci] at hbd
          omega
        · subst hi
          have hbd := (hdst d).1
          simp only [isPendingRoot, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, optCnt_eq,
            hci] at hbd
          have hhits := slotHits_le_of_eq h side d.val j.moved (by
            have hcap_succ : ppCap (h + 1) = 2 * ppCap h := by simp [ppCap_eq, pow_succ]; ring
            omega)
          omega

lemma blockAhead_eq (side : Bool) (curBlock q : ℕ) :
    BlockAhead side curBlock q ↔ (if side then curBlock < q else q < curBlock) := Iff.rfl

lemma blockExited_eq (side : Bool) (curBlock q : ℕ) :
    BlockExited side curBlock q ↔ (if side then q < curBlock else curBlock < q) := Iff.rfl

lemma isPendingRoot_eq (pend : Option (ℕ × ℕ)) :
    isPendingRoot pend = match pend with | some (0, _) => true | _ => false := rfl

lemma isPendingRoot_none : isPendingRoot none = false := rfl

lemma isPendingRoot_some_zero (tag : ℕ) : isPendingRoot (some (0, tag)) = true := rfl

lemma isPendingRoot_some_succ (d tag : ℕ) : isPendingRoot (some (d + 1, tag)) = false := rfl

lemma childPend_eq (h : ℕ) (pend : Option (ℕ × ℕ)) (i : Fin 32) :
    childPend h pend i =
      match pend with
      | none => none
      | some (d, tag) =>
        let ti : Fin 32 := ⟨((tag % 32 ^ (h + 1)) / 32 ^ h) % 32, Nat.mod_lt _ (by omega)⟩
        if i = ti then
          match d with
          | 0 => some (0, tag % 32 ^ h)
          | d' + 1 => some (d', tag % 32 ^ h)
        else none := rfl

lemma childPend_none (h : ℕ) (i : Fin 32) : childPend h none i = none := rfl

lemma childPend_some (h d tag : ℕ) (i : Fin 32) :
    childPend h (some (d, tag)) i =
      let ti : Fin 32 := ⟨((tag % 32 ^ (h + 1)) / 32 ^ h) % 32, Nat.mod_lt _ (by omega)⟩
      if i = ti then
        match d with
        | 0 => some (0, tag % 32 ^ h)
        | d' + 1 => some (d', tag % 32 ^ h)
      else none := rfl

lemma PPMode.zeroSlack_normal : PPMode.ZeroSlack .normal ↔ True := Iff.rfl

lemma PPMode.zeroSlack_locked (hA : ℕ) (sideA : Bool) (movedA s q : ℕ) :
    PPMode.ZeroSlack (.locked hA sideA movedA s q) ↔ s = 0 := Iff.rfl

end PPNode

end

end Papers.arxiv_2510_16454
