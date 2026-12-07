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

public import Papers.arxiv_2510_16454.PingPongStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sweep Preservation and Live `O(H)` `PingPongState` Wrapper

Proves `insertAtLeaf_nodeInv` and `stepAtDepth_spec`, and packages the live 1-depth-per-step
`PingPongState H` structure with `O(1)` worst-case `compare` and `O(H)` worst-case `insertLeaf` /
`stepRebalance`.

## Main definitions
* `PingPongState`: live worst-case `O(H)` order-maintenance tree state with `O(1)` `compare`.

## Main results
* `PPNode.insertAtLeaf_nodeInv`: `insertAtLeaf` transitions steady-state `Valid` to depth-0 pending.
* `PPNode.stepAtDepth_spec`: each single-depth step preserves `toList`, `PosSync`, `NodeInv`, and
  takes `≤ 864 * h + 2790` atomic steps.
* `PingPongState.compare_iff_idxOf_lt`: live `O(1)` comparison correctness across all sweep phases.
-/

namespace Papers.arxiv_2510_16454

public section

namespace PPNode

/-! ### `insertAtLeaf_nodeInv` and `stepAtDepth_spec` -/

/-- **`insertAtLeaf` Invariant Transition**: inserting into a steady-state (`pend = none`,
`slack = 0`) node with `t.cntOf < ppCap h` produces a depth-0 pending tree (`some (0, relTag)`)
with slack `16` on locked nodes! -/
theorem insertAtLeaf_nodeInv : ∀ {h : ℕ} {mode : PPMode} (t : PPNode h)
    (subBase relTag x newId : ℕ) (pos : Array (ℕ × ℕ)),
    32 ^ h ∣ subBase →
    relTag < 32 ^ h →
    t.cntOf < ppCap h →
    mode.ZeroSlack →
    NodeInv mode none t →
    t.toList.Nodup →
    newId < pos.size →
    newId ∉ t.toList →
    (∃ es, (relTag, es) ∈ t.leafEntries ∧ x ∈ es) →
    (∀ tag es, (tag, es) ∈ t.leafEntries → ∀ idx (hidx : idx < es.length), es[idx] < pos.size) →
    (∀ tag es, (tag, es) ∈ t.leafEntries →
      ∀ idx (hidx : idx < es.length), pos[es[idx]]? = some (subBase + tag, idx)) →
    let r := insertAtLeaf t (subBase + relTag) x newId pos
    NodeInv (match mode with | .normal => .normal | .locked hA sA mA _ q => .locked hA sA mA 16 q)
      (some (0, relTag)) r.1
  | 0, mode, leaf es, subBase, relTag, x, newId, pos, hdvd, hrel, hcap, _, hinv, hnd, hnew_sz,
    hnew_not, hx_mem, hsz, hsync => by
    have hsp := insertAtLeaf_spec (leaf es) subBase relTag x newId pos hdvd hrel hinv.cntOk hnd
      hnew_sz hnew_not hx_mem hsz hsync
    rcases hsp with ⟨_, hok', hcnt', _, _, _, _⟩
    simp only [cntOf_leaf] at hcap hcnt'
    cases mode <;> exact ⟨hok', by
      have : (insertAtLeaf (leaf es) (subBase + relTag) x newId pos).1.cntOf =
          ((insertAtLeaf (leaf es) (subBase + relTag) x newId pos).1 : List ℕ).length := rfl
      omega⟩
  | h + 1, mode, branch cnt side job ch, subBase, relTag, x, newId, pos, hdvd, hrel, hcap, hsl,
    hinv, hnd, hnew_sz, hnew_not, hx_mem, hsz, hsync => by
    have hsp := insertAtLeaf_spec (branch cnt side job ch) subBase relTag x newId pos hdvd hrel
      hinv.cntOk hnd hnew_sz hnew_not hx_mem hsz hsync
    have hmod_top : (subBase + relTag) % 32 ^ (h + 1) = relTag := by
      obtain ⟨K, rfl⟩ := hdvd; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrel]
    have hdiv_top : (subBase + relTag) / 32 ^ (h + 1) * 32 ^ (h + 1) = subBase := by
      obtain ⟨K, rfl⟩ := hdvd
      rw [Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hrel, Nat.add_zero, mul_comm]
    have hq_lt : relTag / 32 ^ h < 32 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]; simpa [pow_succ, mul_comm] using hrel
    set i : Fin 32 := ⟨(relTag / 32 ^ h) % 32, Nat.mod_lt _ (by omega)⟩
    have hi_val : i.val = relTag / 32 ^ h := Nat.mod_eq_of_lt hq_lt
    set remTag := relTag % 32 ^ h
    have hrem_lt : remTag < 32 ^ h := Nat.mod_lt _ (by positivity)
    have hdvd_child : 32 ^ h ∣ subBase + i.val * 32 ^ h := by
      obtain ⟨K, rfl⟩ := hdvd; refine ⟨32 * K + i.val, ?_⟩; rw [pow_succ]; ring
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
        have htag_rem : tag' = remTag := by
          have hdiv := Nat.div_add_mod relTag (32 ^ h)
          rw [← hi_val] at hdiv
          change 32 ^ h * i.val + remTag = relTag at hdiv
          have hmul : 32 ^ h * i.val = i.val * 32 ^ h := mul_comm _ _
          omega
        exact ⟨tj, hcj, htag_rem ▸ hmt⟩
    rcases hci_exists with ⟨child, hci, hrem_mem⟩
    have hchild_cap := child_cntOf_lt_cap_of_none hinv hsl i child hci
    have hsplit := flatMap_finRange_split (fun j => optToList (ch j)) i
    have hchild_nd : child.toList.Nodup := by
      have hnd' : ((List.finRange 32).flatMap fun j => optToList (ch j)).Nodup := hnd
      rw [hsplit, List.nodup_append, List.nodup_append] at hnd'
      simpa [optToList_eq, hci] using hnd'.1.2.1
    have hchild_new_not : newId ∉ child.toList := fun hm =>
      hnew_not (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, by simpa [optToList_eq,
        hci] using hm⟩)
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
    rcases hins_c : insertAtLeaf child (subBase + i.val * 32 ^ h + remTag) x newId pos with
      ⟨child', pos', st'⟩
    have hsp_c := insertAtLeaf_spec child (subBase + i.val * 32 ^ h) remTag x newId pos
      hdvd_child hrem_lt (by rcases hinv.cntOk with ⟨_, _, hch⟩; exact hch i child hci)
      hchild_nd hnew_sz hchild_new_not ⟨es_x, hrem_mem, hx_in_es⟩ hchild_sz hchild_sync
    rw [hins_c] at hsp_c
    dsimp only at hsp_c
    rcases hsp_c with ⟨_, _, hcnt_c', _, _, htags_c', _⟩
    set ch' := Function.update ch i (some child')
    have htop_eq : (insertAtLeaf (branch cnt side job ch) (subBase + relTag) x newId pos).1 =
        branch (cnt + 1) side job ch' := by
      rw [insertAtLeaf_branch]; dsimp only
      simp only [hmod_top, hdiv_top]
      have hci' : ch ⟨relTag / 32 ^ h % 32, Nat.mod_lt _ (by omega)⟩ = some child := hci
      rw [hci']; dsimp only
      rw [show subBase + ↑(⟨relTag / 32 ^ h % 32, Nat.mod_lt _ (by omega)⟩ : Fin 32) * 32 ^ h +
          relTag % 32 ^ h = subBase + i.val * 32 ^ h + remTag from rfl, hins_c]
    have hok' : CntOk (branch (cnt + 1) side job ch') := htop_eq ▸ hsp.2.1
    have hopt_ch' : ∀ j : Fin 32, optCnt (ch' j) = optCnt (ch j) + if j = i then 1 else 0 := by
      intro j; by_cases hji : j = i
      · subst hji; simp [ch', optCnt_eq, hci, hcnt_c']
      · simp [ch', hji]
    have hcp_val : ∀ j : Fin 32,
        childPend h (some (0, relTag)) j = if j = i then some (0, remTag) else none := by
      intro j
      simp only [childPend_eq, Nat.mod_eq_of_lt hrel]
      rfl
    have hchild_ih : ∀ (cmode : PPMode),
        cmode.ZeroSlack →
        NodeInv cmode none child →
        NodeInv (match cmode with
          | .normal => .normal
          | .locked hA sA mA _ q => .locked hA sA mA 16 q) (some (0, remTag)) child' := by
      intro cmode hcsl hc_inv
      have h1 := insertAtLeaf_nodeInv child (subBase + i.val * 32 ^ h) remTag x newId pos
        hdvd_child hrem_lt hchild_cap hcsl hc_inv hchild_nd hnew_sz hchild_new_not
        ⟨es_x, hrem_mem, hx_in_es⟩ hchild_sz hchild_sync
      rwa [hins_c] at h1
    dsimp only; rw [htop_eq]
    cases mode with
    | locked hA sideA movedA slack q =>
      rw [PPMode.zeroSlack_locked] at hsl; subst hsl
      rcases hinv with ⟨hh, hm, _, _, rfl, rfl, hright, hleft⟩
      have hi_not_right : ∀ d : Fin 16, halfSlot true d ≠ i := by
        intro d heq; rw [← heq] at hci; simp [hright d] at hci
      refine ⟨hh, hm, le_rfl, hok', rfl, rfl, fun d => by
        simp [ch', Function.update_of_ne (hi_not_right d), hright d], fun d => ?_⟩
      obtain ⟨hbd, hc⟩ := hleft d
      refine ⟨by rw [hopt_ch']; split_ifs <;> omega, fun c' hc' => ?_⟩
      by_cases hdi : halfSlot false d = i
      · rw [hdi] at hc' ⊢
        simp only [ch', Function.update_self, Option.some.injEq] at hc'; subst hc'
        obtain ⟨hna, hex, hcur⟩ := hc child (hdi ▸ hci)
        simp only [hcp_val, ↓reduceIte]
        exact ⟨hna, fun he => hchild_ih .normal trivial (hex he),
          fun he => hchild_ih (.locked hA sideA movedA 0 _) rfl (hcur he)⟩
      · simp only [ch', Function.update_of_ne hdi] at hc'
        obtain ⟨hna, hex, hcur⟩ := hc c' hc'
        simp only [hcp_val, hdi, ↓reduceIte]
        exact ⟨hna, hex, fun he => NodeInv.mono_slack (by omega) le_rfl (hcur he)⟩
    | normal =>
      cases job with
      | none =>
        rcases hinv with ⟨_, _, hother, hside⟩
        have hi_not_other : ∀ d : Fin 16, halfSlot (!side) d ≠ i := by
          intro d heq; rw [← heq] at hci; simp [hother d] at hci
        refine ⟨hok', by simp [cntOf_branch] at hcap; omega, fun d => by
          simp [ch', Function.update_of_ne (hi_not_other d), hother d], fun d => ?_⟩
        obtain ⟨hbd, hc⟩ := hside d
        simp only [isPendingRoot_eq, Bool.false_eq_true, false_and, ↓reduceIte, Nat.add_zero] at hbd
        by_cases hdi : halfSlot side d = i
        · refine ⟨by
            rw [hdi] at hbd ⊢
            have h1 := hopt_ch' i
            simp only [↓reduceIte] at h1
            rw [h1, hcp_val]
            simp only [↓reduceIte, isPendingRoot_eq, Option.isSome_some, and_self]
            omega,
            fun c' hc' => ?_⟩
          rw [hdi] at hc' ⊢
          simp only [ch', Function.update_self, Option.some.injEq] at hc'; subst hc'
          simp only [hcp_val, ↓reduceIte]
          exact hchild_ih .normal trivial (hc child (hdi ▸ hci))
        · refine ⟨by simp only [hopt_ch', hcp_val, hdi, ↓reduceIte, isPendingRoot_eq,
              Option.isSome_none, Bool.false_eq_true, and_false, Nat.add_zero]; exact hbd,
            fun c' hc' => ?_⟩
          simp only [ch', Function.update_of_ne hdi] at hc'
          simp only [hcp_val, hdi, ↓reduceIte]
          exact hc c' hc'
      | some j =>
        rcases hinv with ⟨_, _, hpos, hmov, hwork, hfr, hsrc, hdst⟩
        simp only [isPendingRoot_eq, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hwork
        have hhalf_le : halfCnt ch' side ≤ halfCnt ch side + 1 := by
          rcases fin32_eq_halfSlot_side side i with ⟨d0, hi⟩ | ⟨d0, hi⟩
          · have h1 := halfCnt_update_same ch side d0 (some child')
            rw [← hi] at h1
            change halfCnt ch' side + optCnt (ch i) =
              halfCnt ch side + optCnt (some child') at h1
            simp only [optCnt_eq, hci, hcnt_c'] at h1
            omega
          · have h1 := halfCnt_update_other ch side d0 (some child')
            rw [← hi] at h1
            change halfCnt ch' side = halfCnt ch side at h1
            omega
        have hhalf_pos : 0 < halfCnt ch' side := by
          have haux : ∀ (l : List (Fin 16)),
              (l.map fun d => optCnt (ch (halfSlot side d))).sum ≤
                (l.map fun d => optCnt (ch' (halfSlot side d))).sum := by
            intro l
            induction l with
            | nil => simp
            | cons a rest ihr =>
              simp only [List.map_cons, List.sum_cons]
              have := hopt_ch' (halfSlot side a); omega
          have := haux (List.finRange 16)
          rw [← halfCnt_eq_sum, ← halfCnt_eq_sum] at this
          omega
        have hfr' : MoveFrontier side j ch' := by
          refine ⟨hfr.1, fun d tc htc tag0 es0 hmt0 => ?_⟩
          by_cases hdi : halfSlot (!side) d = i
          · rw [hdi] at htc
            simp only [ch', Function.update_self, Option.some.injEq] at htc; subst htc
            obtain ⟨e_old, he_old⟩ := htags_c' tag0 es0 hmt0
            exact hfr.2 d child (hdi ▸ hci) tag0 e_old he_old
          · simp only [ch', Function.update_of_ne hdi] at htc
            exact hfr.2 d tc htc tag0 es0 hmt0
        refine ⟨hok', by simp [cntOf_branch] at hcap; omega, hhalf_pos, hmov,
          by simp [isPendingRoot_eq]; omega, hfr', fun d => ?_, fun d => ?_⟩
        · obtain ⟨hbd, hc⟩ := hsrc d
          simp only [isPendingRoot_eq, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hbd
          refine ⟨by rw [hopt_ch']; simp only [isPendingRoot_eq, ↓reduceIte]; split_ifs <;> omega,
            fun c' hc' => ?_⟩
          by_cases hdi : halfSlot side d = i
          · rw [hdi] at hc' ⊢
            simp only [ch', Function.update_self, Option.some.injEq] at hc'; subst hc'
            simp only [hcp_val, ↓reduceIte]
            exact hchild_ih .normal trivial (hc child (hdi ▸ hci))
          · simp only [ch', Function.update_of_ne hdi] at hc'
            simp only [hcp_val, hdi, ↓reduceIte]
            exact hc c' hc'
        · obtain ⟨hbd, hc⟩ := hdst d
          simp only [isPendingRoot_eq, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hbd
          refine ⟨by rw [hopt_ch']; simp only [isPendingRoot_eq, ↓reduceIte]; split_ifs <;> omega,
            fun c' hc' => ?_⟩
          by_cases hdi : halfSlot (!side) d = i
          · rw [hdi] at hc' ⊢
            simp only [ch', Function.update_self, Option.some.injEq] at hc'; subst hc'
            obtain ⟨hna, hex, hcur⟩ := hc child (hdi ▸ hci)
            simp only [hcp_val, ↓reduceIte]
            refine ⟨hna, fun he => hchild_ih .normal trivial (hex he), fun he => ?_⟩
            simpa [isPendingRoot_eq] using hchild_ih (.locked h side j.moved 0 _) rfl
              (by simpa [isPendingRoot_eq, childPend_eq] using hcur he)
          · simp only [ch', Function.update_of_ne hdi] at hc'
            obtain ⟨hna, hex, hcur⟩ := hc c' hc'
            simp only [hcp_val, hdi, ↓reduceIte]
            refine ⟨hna, hex, fun he => ?_⟩
            simpa [isPendingRoot_eq] using (by simpa [isPendingRoot_eq, childPend_eq] using hcur he)

/-- Helper: in any `.locked hA side moved s q` subtree at height `m ≤ hA` with
`q = slotOf hA side moved / 16 ^ m`, every leaf tag lies on the frontier side of
`canonTagLeft m (slotOf hA side moved % 16 ^ m)`. -/
lemma leafEntries_frontier_of_locked :
    ∀ {m hA moved q0 s0 : ℕ} {side : Bool} {p0 : Option (ℕ × ℕ)} {w : PPNode m},
    m ≤ hA →
    q0 = slotOf hA side moved / 16 ^ m →
    NodeInv (.locked hA side moved s0 q0) p0 w →
    ∀ tg e0, (tg, e0) ∈ w.leafEntries →
      if !side then canonTagLeft m (slotOf hA side moved % 16 ^ m) ≤ tg
      else tg ≤ canonTagLeft m (slotOf hA side moved % 16 ^ m)
  | 0, _, _, _, _, side, _, leaf _, _, _, _, tg, e0, hmt => by
    simp only [leafEntries, List.mem_singleton] at hmt
    rcases Prod.mk.inj hmt with ⟨rfl, _⟩
    cases side <;> simp [canonTagLeft]
  | m + 1, hA, moved, q0, s0, side, p0, branch wc ws wj wch, hm_le, hq0, hlw, tg, e0, hmt => by
    set cIdx := slotOf hA side moved
    rcases hlw with ⟨_, _, _, _, _, _, hwr, hwl⟩
    simp only [leafEntries_branch, List.mem_flatMap] at hmt
    rcases hmt with ⟨slot, _, hslot⟩
    rcases fin32_eq_halfSlot slot with ⟨d1, hs1⟩ | ⟨d1, hs1⟩
    · subst hs1
      cases hwc1 : wch (halfSlot false d1) with
      | none => simp [hwc1] at hslot
      | some c1 =>
        simp only [hwc1, List.mem_map, Prod.mk.injEq] at hslot
        rcases hslot with ⟨⟨tg1, e1⟩, hmt1, rfl, rfl⟩
        have htg1_lt := leafEntries_tag_lt c1 tg1 e1 hmt1
        obtain ⟨hdiv1, hmod1⟩ := canonTagLeft_div_mod m cIdx
        set sub1 := canonTagLeft (m + 1) (cIdx % 16 ^ (m + 1))
        have hsub1_decomp : sub1 = ((cIdx / 16 ^ m) % 16) * 32 ^ m +
            canonTagLeft m (cIdx % 16 ^ m) := by
          have := (Nat.div_add_mod sub1 (32 ^ m)).symm
          rw [hdiv1, hmod1, mul_comm] at this; exact this
        have hsub1_lt := canonTagLeft_lt m (cIdx % 16 ^ m) (Nat.mod_lt _ (by positivity))
        have hqd1 : 16 * q0 + ((cIdx / 16 ^ m) % 16) = cIdx / 16 ^ m := by
          have hdiv : q0 = (cIdx / 16 ^ m) / 16 := by
            rw [hq0, pow_succ, Nat.div_div_eq_div_mul]
          rw [hdiv]; exact Nat.div_add_mod (cIdx / 16 ^ m) 16
        obtain ⟨hna1, _, hcur1⟩ := (hwl d1).2 c1 hwc1
        change if !side then sub1 ≤ (halfSlot false d1).val * 32 ^ m + tg1
          else (halfSlot false d1).val * 32 ^ m + tg1 ≤ sub1
        rw [hsub1_decomp]
        rcases trichotomy_block side (cIdx / 16 ^ m) (16 * q0 + d1.val) with
          ha1 | heq1 | hex1
        · exact absurd ha1 hna1
        · have hd1_eq : d1.val = (cIdx / 16 ^ m) % 16 := by omega
          have hrec := leafEntries_frontier_of_locked (Nat.le_of_succ_le hm_le) heq1 (hcur1 heq1)
            tg1 e1 hmt1
          change if !side then canonTagLeft m (cIdx % 16 ^ m) ≤ tg1
            else tg1 ≤ canonTagLeft m (cIdx % 16 ^ m) at hrec
          simp only [halfSlot_val_false, hd1_eq]
          cases side <;> simp only [Bool.not_false, Bool.not_true, ↓reduceIte,
            Bool.false_eq_true] at hrec ⊢ <;> omega
        · cases side
          · simp only [blockExited_eq, Bool.false_eq_true, ↓reduceIte] at hex1
            simp only [Bool.not_false, ↓reduceIte, halfSlot_val_false]
            have hlt1 : (cIdx / 16 ^ m) % 16 < d1.val := by omega
            have hmul : ((cIdx / 16 ^ m) % 16 + 1) * 32 ^ m ≤ d1.val * 32 ^ m :=
              Nat.mul_le_mul_right _ hlt1
            nlinarith
          · simp only [blockExited_eq, ↓reduceIte] at hex1
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, halfSlot_val_false]
            have hlt1 : d1.val < (cIdx / 16 ^ m) % 16 := by omega
            have hmul : (d1.val + 1) * 32 ^ m ≤ ((cIdx / 16 ^ m) % 16) * 32 ^ m :=
              Nat.mul_le_mul_right _ hlt1
            nlinarith
    · subst hs1; simp [hwr d1] at hslot

/-- **Master `stepAtDepth` Specification**: every single-depth sweep step preserves `toList`,
`cntOf`, `PosSync`, advances the pending depth `d ↦ d + 1` in `NodeInv`, and takes at most
`864 * h + 2790` atomic steps! -/
theorem stepAtDepth_spec : ∀ {h : ℕ} (d : ℕ) {mode : PPMode} (t : PPNode h) (baseTag relTag : ℕ)
    (pos : Array (ℕ × ℕ)),
    mode.ZeroSlack →
    NodeInv mode (some (d, relTag)) t →
    t.toList.Nodup →
    (∀ tg es, (tg, es) ∈ t.leafEntries → ∀ idx (hidx : idx < es.length), es[idx] < pos.size) →
    (∀ tg es, (tg, es) ∈ t.leafEntries →
      ∀ idx (hidx : idx < es.length), pos[es[idx]]? = some (baseTag + tg, idx)) →
    let res := stepAtDepth d t baseTag relTag pos
    res.1.toList = t.toList ∧
    res.1.cntOf = t.cntOf ∧
    NodeInv mode (some (d + 1, relTag)) res.1 ∧
    res.2.1.size = pos.size ∧
    (∀ x, x ∉ t.toList → res.2.1[x]? = pos[x]?) ∧
    (∀ tg es, (tg, es) ∈ res.1.leafEntries →
      ∀ idx (hidx : idx < es.length), res.2.1[es[idx]]? = some (baseTag + tg, idx)) ∧
    res.2.2 ≤ 864 * h + 2790
  | 0, _, _, leaf es, _, _, pos, _, hinv, _, _, hsync =>
    ⟨rfl, rfl, hinv, rfl, fun _ _ => rfl, hsync, by simp [stepAtDepth_leaf]⟩
  | h + 1, 0, mode, t, baseTag, relTag, pos, hsl, hinv, hnd, hsz, hsync => by
    have hadv := advanceSelf_nodeInv t baseTag pos hsl hinv hnd hsz hsync
    rcases hadv with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    rw [stepAtDepth_branch_zero]
    exact ⟨h1, h2, h3, h4, h5, h6, by omega⟩
  | h + 1, d + 1, mode, branch cnt side job ch, baseTag, relTag, pos, hsl, hinv, hnd, hsz,
    hsync => by
    set i : Fin 32 := ⟨((relTag % 32 ^ (h + 1)) / 32 ^ h) % 32, Nat.mod_lt _ (by omega)⟩
    have hcp_succ : ∀ j : Fin 32,
        childPend h (some (d + 2, relTag)) j =
          if j = i then some (d + 1, relTag % 32 ^ h) else none := by
      intro j; simp only [childPend_eq]; rfl
    have hcp_cur : ∀ j : Fin 32,
        childPend h (some (d + 1, relTag)) j =
          if j = i then some (d, relTag % 32 ^ h) else none := by
      intro j; simp only [childPend_eq]; rfl
    have hnr1 : isPendingRoot (some (d + 1, relTag)) = false := rfl
    have hnr2 : isPendingRoot (some (d + 2, relTag)) = false := rfl
    rw [stepAtDepth_branch_succ]; dsimp only
    cases hci : ch i with
    | none =>
      dsimp only
      refine ⟨rfl, rfl, ?_, rfl, fun _ _ => rfl, hsync, by omega⟩
      have hcp_eq_some : ∀ j c, ch j = some c →
          childPend h (some (d + 2, relTag)) j = childPend h (some (d + 1, relTag)) j := by
        intro j c hcj
        have hji : j ≠ i := fun heq => by rw [heq, hci] at hcj; cases hcj
        simp only [hcp_succ, hcp_cur, hji, ↓reduceIte]
      cases mode with
      | locked hA sideA movedA slack q =>
        rcases hinv with ⟨hh, hm, hsl', hOk, hsf, hjn, hright, hleft⟩
        refine ⟨hh, hm, hsl', hOk, hsf, hjn, hright, fun k => ⟨(hleft k).1, fun c hcs => ?_⟩⟩
        rw [hcp_eq_some _ c hcs]; exact (hleft k).2 c hcs
      | normal =>
        cases job with
        | none =>
          rcases hinv with ⟨hOk, hcap, hother, hside⟩
          refine ⟨hOk, hcap, hother, fun k => ?_⟩
          refine ⟨by simpa [hnr1, hnr2] using (hside k).1,
            fun c hcs => by rw [hcp_eq_some _ c hcs]; exact (hside k).2 c hcs⟩
        | some j =>
          rcases hinv with ⟨hOk, hcap, hpos, hmov, hwork, hfr, hsrc, hdst⟩
          refine ⟨hOk, hcap, hpos, hmov, by simpa [hnr1, hnr2] using hwork, hfr, fun k => ?_,
            fun k => ?_⟩
          · exact ⟨by simpa [hnr1, hnr2] using (hsrc k).1,
              fun c hcs => by rw [hcp_eq_some _ c hcs]; exact (hsrc k).2 c hcs⟩
          · refine ⟨by simpa [hnr1, hnr2] using (hdst k).1, fun c hcs => ?_⟩
            obtain ⟨h1, h2, h3⟩ := (hdst k).2 c hcs
            rw [hcp_eq_some _ c hcs]
            exact ⟨h1, h2, fun he => by simpa [hnr1, hnr2] using h3 he⟩
    | some child =>
      dsimp only
      have hsplit := flatMap_finRange_split (fun k => optToList (ch k)) i
      have hchild_nd : child.toList.Nodup := by
        have hnd' : ((List.finRange 32).flatMap fun k => optToList (ch k)).Nodup := hnd
        rw [hsplit, List.nodup_append, List.nodup_append] at hnd'
        simpa [optToList_eq, hci] using hnd'.1.2.1
      have hchild_sz : ∀ tg es, (tg, es) ∈ child.leafEntries →
          ∀ idx (hidx : idx < es.length), es[idx] < pos.size := by
        intro tg es hmt idx hidx
        exact hsz (i.val * 32 ^ h + tg) es (by
          simp only [leafEntries_branch, List.mem_flatMap]
          exact ⟨i, List.mem_finRange i, by simpa [hci] using hmt⟩) idx hidx
      have hchild_sync : ∀ tg es, (tg, es) ∈ child.leafEntries →
          ∀ idx (hidx : idx < es.length),
            pos[es[idx]]? = some (baseTag + i.val * 32 ^ h + tg, idx) := by
        intro tg es hmt idx hidx
        simpa [Nat.add_assoc] using hsync (i.val * 32 ^ h + tg) es (by
          simp only [leafEntries_branch, List.mem_flatMap]
          exact ⟨i, List.mem_finRange i, by simpa [hci] using hmt⟩) idx hidx
      have hchild_ex : ∃ cmode : PPMode,
          cmode.ZeroSlack ∧ NodeInv cmode (some (d, relTag % 32 ^ h)) child := by
        cases mode with
        | locked hA sideA movedA slack q =>
          rw [PPMode.zeroSlack_locked] at hsl; subst hsl
          rcases hinv with ⟨_, _, _, _, _, _, hright, hleft⟩
          rcases fin32_eq_halfSlot i with ⟨k, hi⟩ | ⟨k, hi⟩
          · have hc := (hleft k).2 child (hi ▸ hci)
            rw [← hi, hcp_cur] at hc; simp only [↓reduceIte] at hc
            rcases trichotomy_block sideA (slotOf hA sideA movedA / 16 ^ h) (16 * q + k.val) with
              h1 | h2 | h3
            · exact absurd h1 hc.1
            · exact ⟨.locked hA sideA movedA 0 _, rfl, hc.2.2 h2⟩
            · exact ⟨.normal, trivial, hc.2.1 h3⟩
          · rw [hi] at hci; simp [hright k] at hci
        | normal =>
          cases job with
          | none =>
            rcases hinv with ⟨_, _, hother, hside⟩
            rcases fin32_eq_halfSlot_side side i with ⟨k, hi⟩ | ⟨k, hi⟩
            · have hc := (hside k).2 child (hi ▸ hci)
              rw [← hi, hcp_cur] at hc; simp only [↓reduceIte] at hc
              exact ⟨.normal, trivial, hc⟩
            · rw [hi] at hci; simp [hother k] at hci
          | some j =>
            rcases hinv with ⟨_, _, _, _, _, _, hsrc, hdst⟩
            rcases fin32_eq_halfSlot_side side i with ⟨k, hi⟩ | ⟨k, hi⟩
            · have hc := (hsrc k).2 child (hi ▸ hci)
              rw [← hi, hcp_cur] at hc; simp only [↓reduceIte] at hc
              exact ⟨.normal, trivial, hc⟩
            · have hc := (hdst k).2 child (hi ▸ hci)
              rw [← hi, hcp_cur] at hc; simp only [↓reduceIte] at hc
              rcases trichotomy_block side (slotOf h side j.moved / 16 ^ h) k.val with
                h1 | h2 | h3
              · exact absurd h1 hc.1
              · exact ⟨.locked h side j.moved 0 _, rfl, by simpa [hnr1] using hc.2.2 h2⟩
              · exact ⟨.normal, trivial, hc.2.1 h3⟩
      rcases hchild_ex with ⟨cmode, hcm_sl, hcm_inv⟩
      have ih_core := stepAtDepth_spec d child (baseTag + i.val * 32 ^ h) (relTag % 32 ^ h) pos
        hcm_sl hcm_inv hchild_nd hchild_sz hchild_sync
      rcases hst_c : stepAtDepth d child (baseTag + i.val * 32 ^ h) (relTag % 32 ^ h) pos with
        ⟨child', pos', st'⟩
      rw [hst_c] at ih_core
      dsimp only at ih_core
      rcases ih_core with ⟨ih_list, ih_cnt, _, ih_sz, ih_out, ih_sync, ih_st⟩
      set ch' := Function.update ch i (some child')
      have hupd_flat : (branch cnt side job ch').toList = (branch cnt side job ch).toList := by
        have heq_fn : (fun k => optToList (ch' k)) =
            Function.update (fun k => optToList (ch k)) i child'.toList := by
          ext k; by_cases hki : k = i
          · subst hki; simp [ch', optToList_eq]
          · simp [ch', hki]
        change (List.finRange 32).flatMap (fun k => optToList (ch' k)) =
          (List.finRange 32).flatMap (fun k => optToList (ch k))
        rw [heq_fn, flatMap_finRange_update, hsplit, ih_list]
        simp [optToList_eq, hci]
      have hopt_eq : ∀ k : Fin 32, optCnt (ch' k) = optCnt (ch k) := by
        intro k; by_cases hki : k = i
        · subst hki; simp [ch', optCnt_eq, hci, ih_cnt]
        · simp [ch', hki]
      have hall_eq : allCnt ch' = allCnt ch := by
        rw [allCnt_eq_sum, allCnt_eq_sum]; congr 1; exact List.map_congr_left fun k _ => hopt_eq k
      have hhalf_eq : ∀ s : Bool, halfCnt ch' s = halfCnt ch s := by
        intro s; rw [halfCnt_eq_sum, halfCnt_eq_sum]
        congr 1; exact List.map_congr_left fun k _ => hopt_eq _
      have hadv_any : ∀ (m : PPMode),
          m.ZeroSlack →
          NodeInv m (some (d, relTag % 32 ^ h)) child →
          NodeInv m (some (d + 1, relTag % 32 ^ h)) child' := by
        intro m hms hm_inv
        have h1 := stepAtDepth_spec d child (baseTag + i.val * 32 ^ h) (relTag % 32 ^ h) pos
          hms hm_inv hchild_nd hchild_sz hchild_sync
        rw [hst_c] at h1; exact h1.2.2.1
      have hok' : CntOk (branch cnt side job ch') := by
        rcases hinv.cntOk with ⟨hcnt_all, hcnt_pos, hch_ok⟩
        refine ⟨by rw [hall_eq]; exact hcnt_all, hcnt_pos, fun k tk htk => ?_⟩
        by_cases hki : k = i
        · subst hki; simp only [ch', Function.update_self, Option.some.injEq] at htk
          exact htk ▸ (hadv_any cmode hcm_sl hcm_inv).cntOk
        · simp only [ch', Function.update_of_ne hki] at htk; exact hch_ok k tk htk
      simp only
      refine ⟨hupd_flat, rfl, ?_, ih_sz, ?_, ?_, by omega⟩
      · cases mode with
        | locked hA sideA movedA slack q =>
          rw [PPMode.zeroSlack_locked] at hsl; subst hsl
          rcases hinv with ⟨hh, hm, _, _, rfl, rfl, hright, hleft⟩
          have hi_not_r : ∀ k : Fin 16, halfSlot true k ≠ i := by
            intro k heq; rw [← heq] at hci; simp [hright k] at hci
          refine ⟨hh, hm, by omega, hok', rfl, rfl,
            fun k => by simp [ch', Function.update_of_ne (hi_not_r k), hright k], fun k => ?_⟩
          refine ⟨by rw [hopt_eq]; exact (hleft k).1, fun c' hc' => ?_⟩
          by_cases hki : halfSlot false k = i
          · rw [hki] at hc' ⊢
            simp only [ch', Function.update_self, Option.some.injEq] at hc'; subst hc'
            obtain ⟨hna, hex, hcur⟩ := (hleft k).2 child (hki ▸ hci)
            rw [hki, hcp_cur] at hex hcur; simp only [↓reduceIte] at hex hcur
            simp only [hcp_succ, ↓reduceIte]
            exact ⟨hna, fun he => hadv_any .normal trivial (hex he),
              fun he => hadv_any (.locked hA sideA movedA 0 _) rfl (hcur he)⟩
          · simp only [ch', Function.update_of_ne hki] at hc'
            simp only [hcp_succ, hki, ↓reduceIte]
            have hprev := (hleft k).2 c' hc'
            simp only [hcp_cur, hki, ↓reduceIte] at hprev
            exact hprev
        | normal =>
          cases job with
          | none =>
            rcases hinv with ⟨_, hcap, hother, hside⟩
            have hi_not_o : ∀ k : Fin 16, halfSlot (!side) k ≠ i := by
              intro k heq; rw [← heq] at hci; simp [hother k] at hci
            refine ⟨hok', hcap,
              fun k => by simp [ch', Function.update_of_ne (hi_not_o k), hother k], fun k => ?_⟩
            refine ⟨by rw [hopt_eq]; simpa [hnr1, hnr2] using (hside k).1, fun c' hc' => ?_⟩
            by_cases hki : halfSlot side k = i
            · rw [hki] at hc' ⊢
              simp only [ch', Function.update_self, Option.some.injEq] at hc'; subst hc'
              have hc := (hside k).2 child (hki ▸ hci)
              rw [hki, hcp_cur] at hc; simp only [↓reduceIte] at hc
              simp only [hcp_succ, ↓reduceIte]
              exact hadv_any .normal trivial hc
            · simp only [ch', Function.update_of_ne hki] at hc'
              simp only [hcp_succ, hki, ↓reduceIte]
              have hc := (hside k).2 c' hc'
              simp only [hcp_cur, hki, ↓reduceIte] at hc
              exact hc
          | some j =>
            rcases hinv with ⟨_, hcap, hpos, hmov, hwork, hfr, hsrc, hdst⟩
            have hfr' : MoveFrontier side j ch' := by
              refine ⟨hfr.1, fun k tc htc tag0 es0 hmt0 => ?_⟩
              by_cases hki : halfSlot (!side) k = i
              · rw [hki] at htc
                simp only [ch', Function.update_self, Option.some.injEq] at htc; subst htc
                set cIdx := slotOf h side j.moved
                have hcIdx_lt : cIdx < 16 ^ (h + 1) := slotOf_lt h side j.moved hfr.1
                have hq_lt : cIdx / 16 ^ h < 16 := by
                  rw [Nat.div_lt_iff_lt_mul (by positivity)]
                  simpa [pow_succ, mul_comm] using hcIdx_lt
                have hdst_eq : canonTag h (!side) cIdx =
                    (halfSlot (!side) ⟨cIdx / 16 ^ h, hq_lt⟩).val * 32 ^ h +
                      canonTagLeft h (cIdx % 16 ^ h) := by
                  cases side <;> simp [canonTag_eq, halfSlot_val_true, halfSlot_val_false]
                have hsub_lt : canonTagLeft h (cIdx % 16 ^ h) < 32 ^ h :=
                  canonTagLeft_lt h _ (Nat.mod_lt _ (by positivity))
                have htag0_lt := leafEntries_tag_lt child' tag0 es0 hmt0
                obtain ⟨hna, _, hcur⟩ := (hdst k).2 child (hki ▸ hci)
                rcases trichotomy_block side (cIdx / 16 ^ h) k.val with ha | heq | hex
                · exact absurd ha hna
                · rw [hki, hcp_cur] at hcur; simp only [↓reduceIte] at hcur
                  have hlc' : NodeInv (.locked h side j.moved 0 k.val)
                      (some (d + 1, relTag % 32 ^ h)) child' :=
                    hadv_any (.locked h side j.moved 0 k.val) rfl (by simpa [hnr1] using hcur heq)
                  have hfr_sub := leafEntries_frontier_of_locked le_rfl heq hlc' tag0 es0 hmt0
                  change if !side then canonTagLeft h (cIdx % 16 ^ h) ≤ tag0
                    else tag0 ≤ canonTagLeft h (cIdx % 16 ^ h) at hfr_sub
                  rw [hdst_eq]
                  have hslot_eq : (halfSlot (!side) k).val =
                      (halfSlot (!side) ⟨cIdx / 16 ^ h, hq_lt⟩).val := by
                    cases side <;> simp [halfSlot_val_true, halfSlot_val_false, heq]
                  rw [hslot_eq]
                  set pref := (halfSlot (!side) ⟨cIdx / 16 ^ h, hq_lt⟩).val * 32 ^ h
                  cases side <;> simp only [Bool.not_false, Bool.not_true, ↓reduceIte,
                    Bool.false_eq_true] at hfr_sub ⊢ <;> omega
                · rw [hdst_eq]
                  cases side
                  · simp only [blockExited_eq, Bool.false_eq_true, ↓reduceIte] at hex
                    simp only [Bool.not_false, ↓reduceIte, halfSlot_val_true]
                    have hmul : (16 + cIdx / 16 ^ h + 1) * 32 ^ h ≤ (16 + k.val) * 32 ^ h :=
                      Nat.mul_le_mul_right _ (by omega)
                    have hadd : (16 + cIdx / 16 ^ h + 1) * 32 ^ h =
                        (16 + cIdx / 16 ^ h) * 32 ^ h + 32 ^ h := by ring
                    omega
                  · simp only [blockExited_eq, ↓reduceIte] at hex
                    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, halfSlot_val_false]
                    have hmul : (k.val + 1) * 32 ^ h ≤ (cIdx / 16 ^ h) * 32 ^ h :=
                      Nat.mul_le_mul_right _ hex
                    have hadd : (k.val + 1) * 32 ^ h = k.val * 32 ^ h + 32 ^ h := by ring
                    omega
              · simp only [ch', Function.update_of_ne hki] at htc
                exact hfr.2 k tc htc tag0 es0 hmt0
            refine ⟨hok', hcap, by rw [hhalf_eq]; exact hpos, hmov,
              by rw [hhalf_eq]; simpa [hnr1, hnr2] using hwork, hfr', fun k => ?_, fun k => ?_⟩
            · refine ⟨by rw [hopt_eq]; simpa [hnr1, hnr2] using (hsrc k).1, fun c' hc' => ?_⟩
              by_cases hki : halfSlot side k = i
              · rw [hki] at hc' ⊢
                simp only [ch', Function.update_self, Option.some.injEq] at hc'; subst hc'
                have hc := (hsrc k).2 child (hki ▸ hci)
                rw [hki, hcp_cur] at hc; simp only [↓reduceIte] at hc
                simp only [hcp_succ, ↓reduceIte]
                exact hadv_any .normal trivial hc
              · simp only [ch', Function.update_of_ne hki] at hc'
                simp only [hcp_succ, hki, ↓reduceIte]
                have hc := (hsrc k).2 c' hc'
                simp only [hcp_cur, hki, ↓reduceIte] at hc
                exact hc
            · refine ⟨by rw [hopt_eq]; simpa [hnr1, hnr2] using (hdst k).1, fun c' hc' => ?_⟩
              by_cases hki : halfSlot (!side) k = i
              · rw [hki] at hc' ⊢
                simp only [ch', Function.update_self, Option.some.injEq] at hc'; subst hc'
                obtain ⟨hna, hex, hcur⟩ := (hdst k).2 child (hki ▸ hci)
                rw [hki, hcp_cur] at hex hcur; simp only [↓reduceIte] at hex hcur
                simp only [hcp_succ, ↓reduceIte]
                exact ⟨hna, fun he => hadv_any .normal trivial (hex he),
                  fun he => by
                    simpa [hnr2] using
                      hadv_any (.locked h side j.moved 0 k.val) rfl
                        (by simpa [hnr1] using hcur he)⟩
              · simp only [ch', Function.update_of_ne hki] at hc'
                simp only [hcp_succ, hki, ↓reduceIte]
                obtain ⟨hna, hex, hcur⟩ := (hdst k).2 c' hc'
                simp only [hcp_cur, hki, ↓reduceIte] at hex hcur
                exact ⟨hna, hex, fun he => by simpa [hnr1, hnr2] using hcur he⟩
      · -- `pos'` unchanged outside `t.toList`!
        intro x hx
        apply ih_out
        intro hxc; apply hx
        exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i, by simpa [optToList_eq, hci] using hxc⟩
      · -- `PosSync` on `(branch cnt side job ch')`!
        intro tg es hmem idx hidx
        simp only [leafEntries_branch, List.mem_flatMap] at hmem
        rcases hmem with ⟨k, _, hk⟩
        by_cases hki : k = i
        · subst hki
          simp only [ch', Function.update_self, List.mem_map, Prod.mk.injEq] at hk
          rcases hk with ⟨⟨t0, e0⟩, hmt0, rfl, rfl⟩
          simpa [Nat.add_assoc] using ih_sync t0 e0 hmt0 idx hidx
        · simp only [ch', Function.update_of_ne hki] at hk
          cases hck : ch k with
          | none => simp [hck] at hk
          | some tk =>
            simp only [hck, List.mem_map, Prod.mk.injEq] at hk
            rcases hk with ⟨⟨t0, e0⟩, hmt0, rfl, rfl⟩
            have hmem_tk : e0[idx] ∈ tk.toList := by
              rw [← leafEntries_flatMap_snd tk, List.mem_flatMap]
              exact ⟨(t0, e0), hmt0, List.getElem_mem hidx⟩
            have hdisj : ∀ (l : List (Fin 32)), l.Nodup →
                (l.flatMap fun m => optToList (ch m)).Nodup →
                ∀ a b, a ∈ l → b ∈ l → a ≠ b → ∀ z, z ∈ optToList (ch a) →
                  z ∉ optToList (ch b) := by
              intro l
              induction l with
              | nil => intro _ _ _ _ ha; cases ha
              | cons u us ih =>
                intro hndu hndf a b ha hb hab z hza hzb
                rw [List.nodup_cons] at hndu
                rw [List.flatMap_cons, List.nodup_append] at hndf
                rcases List.mem_cons.mp ha with rfl | ha' <;>
                  rcases List.mem_cons.mp hb with rfl | hb'
                · exact hab rfl
                · exact hndf.2.2 z hza z (List.mem_flatMap.mpr ⟨b, hb', hzb⟩) rfl
                · exact hndf.2.2 z hzb z (List.mem_flatMap.mpr ⟨a, ha', hza⟩) rfl
                · exact ih hndu.2 hndf.2.1 a b ha' hb' hab z hza hzb
            have hnot_c : e0[idx] ∉ child.toList := by
              simpa [optToList_eq, hci] using
                hdisj (List.finRange 32) (List.nodup_finRange 32) hnd k i
                  (List.mem_finRange k) (List.mem_finRange i) hki (e0[idx])
                  (by simpa [optToList_eq, hck] using hmem_tk)
            rw [ih_out _ hnot_c]
            exact hsync (k.val * 32 ^ h + t0) e0 (by
              simp only [leafEntries_branch, List.mem_flatMap]
              exact ⟨k, List.mem_finRange k, by simpa [hck] using hmt0⟩) idx hidx

end PPNode

/-! ### Packaged Live Worst-Case `O(H)` `PingPongState H` -/

/-- Live worst-case `O(H)` order-maintenance tree of height `H`, supporting:
- `compare x y` in `O(1)` worst-case time (at EVERY sweep phase `0 .. H`!),
- `insertLeaf x newId` in `≤ 2 * H + 67` atomic steps (when `phase = 0` and `count < ppCap H`),
- `stepRebalance` in `≤ 864 * H + 2790` atomic steps (advancing 1 depth per step until `phase =
  0`). -/
structure PingPongState (H : ℕ) where
  /-- Root 32-way ping-pong shadow-half tree of height `H`. -/
  tree : PPNode H
  /-- Synchronized element position table `(leafTag, indexInLeaf)` for `O(1)` compare. -/
  pos : Array (ℕ × ℕ)
  /-- Leaf tag targeted by the currently active top-down rebalancing sweep. -/
  activeTag : ℕ
  /-- Current depth phase (`0 .. H`) of the incremental top-down sweep (`0` = idle). -/
  phase : ℕ

namespace PingPongState

/-- Initial single-element `PPNode H` containing only `[e]` at canonical leaf tag `0`. -/
@[expose] def singletonNode : (H : ℕ) → ℕ → PPNode H
  | 0, e => PPNode.leaf [e]
  | h + 1, e =>
    PPNode.branch 1 false none
      (Function.update (fun _ : Fin 32 => (none : Option (PPNode h))) ⟨0, by omega⟩
        (some (singletonNode h e)))

/-- Construct an initial 1-element `PingPongState H` with `pos` capacity `capPos > e`. -/
@[expose] def singleton (H e capPos : ℕ) : PingPongState H :=
  let arr := (Array.replicate capPos (0, 0)).set! e (0, 0)
  { tree := singletonNode H e, pos := arr, activeTag := 0, phase := 0 }

lemma singleton_pos_size (H e capPos : ℕ) : (singleton H e capPos).pos.size = capPos := by
  simp [singleton]

lemma singleton_phase (H e capPos : ℕ) : (singleton H e capPos).phase = 0 := rfl

/-- `O(1)` worst-case comparison of two elements `x, y` via their synchronized `(leafTag, offset)`
pairs in `s.pos`. -/
@[expose] def compare {H : ℕ} (s : PingPongState H) (x y : ℕ) : Bool :=
  PPNode.posLt (s.pos.getD x (0, 0)) (s.pos.getD y (0, 0))

/-- Extend `s.pos` by one slot `(0, 0)` (for fresh element ID allocation) in `O(1)` amortized /
pre-allocated capacity. -/
@[expose] def growPos {H : ℕ} (s : PingPongState H) : PingPongState H :=
  { s with pos := s.pos.push (0, 0) }

/-- Insert `newId` right after `x` in `s.tree` (called when `s.phase = 0`), returning
`(updatedState, atomicSteps)`. Runs in `≤ 2 * H + 67` steps! -/
@[expose] def insertLeaf {H : ℕ} (s : PingPongState H) (x newId : ℕ) :
    PingPongState H × ℕ :=
  let tag := (s.pos[x]?.getD (0, 0)).1
  let (t', pos', st) := PPNode.insertAtLeaf s.tree tag x newId s.pos
  ({ tree := t', pos := pos', activeTag := tag, phase := if H = 0 then 0 else 1 }, st)

/-- Execute one single-depth rebalancing step (called `H` times after `insertLeaf`), returning
`(updatedState, atomicSteps)`. Runs in `≤ 864 * H + 2790` steps! -/
@[expose] def stepRebalance {H : ℕ} (s : PingPongState H) : PingPongState H × ℕ :=
  if s.phase = 0 then
    (s, 1)
  else
    let d := s.phase - 1
    let (t', pos', st) := PPNode.stepAtDepth d s.tree 0 s.activeTag s.pos
    let phase' := if s.phase ≥ H then 0 else s.phase + 1
    ({ tree := t', pos := pos', activeTag := s.activeTag, phase := phase' }, st)

/-- Full invariant of `PingPongState H`, live across all phases `0 .. H`! -/
@[expose] def Inv {H : ℕ} (s : PingPongState H) : Prop :=
  s.phase ≤ H ∧
  s.tree.toList.Nodup ∧
  (∀ x ∈ s.tree.toList, x < s.pos.size) ∧
  PPNode.PosSync s.tree s.pos ∧
  if s.phase = 0 then PPNode.Valid s.tree
  else PPNode.NodeInv .normal (some (s.phase - 1, s.activeTag)) s.tree

lemma Inv.posSync {H : ℕ} {s : PingPongState H} (h : s.Inv) : PPNode.PosSync s.tree s.pos :=
  h.2.2.2.1

/-- **Live `O(1)` Comparison Correctness**: at EVERY phase `0 .. H`, `s.compare x y = true` iff
`x` strictly precedes `y` in `s.tree.toList`! -/
theorem compare_iff_idxOf_lt {H : ℕ} {s : PingPongState H} (h : s.Inv)
    {x y : ℕ} (hx : x ∈ s.tree.toList) (hy : y ∈ s.tree.toList) :
    s.compare x y = true ↔ s.tree.toList.idxOf x < s.tree.toList.idxOf y :=
  PPNode.posLt_iff_idxOf_lt h.2.2.2.1 hx hy

lemma singletonNode_spec : ∀ (H e : ℕ),
    (singletonNode H e).toList = [e] ∧
    (singletonNode H e).cntOf = 1 ∧
    (singletonNode H e).leafEntries = [(0, [e])] ∧
    PPNode.Valid (singletonNode H e)
  | 0, e => ⟨rfl, rfl, rfl, ⟨by simp [singletonNode, PPNode.CntOk],
      by simp [singletonNode, ppCap]⟩⟩
  | h + 1, e => by
    obtain ⟨hlist, hcnt, hle, hval⟩ := singletonNode_spec h e
    set i0 : Fin 32 := ⟨0, by omega⟩
    set ch0 := Function.update (fun _ : Fin 32 => (none : Option (PPNode h))) i0
      (some (singletonNode h e))
    have hflat : (PPNode.branch 1 false none ch0).toList = [e] := by
      have heq : (fun j : Fin 32 => match ch0 j with | none => [] | some t => t.toList) =
          Function.update (fun _ : Fin 32 => []) i0 [e] := by
        ext j; by_cases hji : j = i0
        · subst hji; simp [ch0, hlist]
        · simp [ch0, hji]
      change (List.finRange 32).flatMap
        (fun j : Fin 32 => match ch0 j with | none => [] | some t => t.toList) = [e]
      rw [heq, PPNode.flatMap_finRange_update]
      have hnil : ∀ l : List (Fin 32), l.flatMap (fun _ => ([] : List ℕ)) = [] := fun l =>
        List.flatMap_eq_nil_iff.mpr fun _ _ => rfl
      rw [hnil, hnil]; simp
    have hle_eq : (PPNode.branch 1 false none ch0).leafEntries = [(0, [e])] := by
      have heq : (fun j : Fin 32 => match ch0 j with
            | none => ([] : List (ℕ × List ℕ))
            | some t => t.leafEntries.map fun (t0, e0) => (j.val * 32 ^ h + t0, e0)) =
          Function.update (fun _ : Fin 32 => ([] : List (ℕ × List ℕ))) i0 [(0, [e])] := by
        ext j; by_cases hji : j = i0
        · subst hji; simp [ch0, hle, i0]
        · simp [ch0, hji]
      change (List.finRange 32).flatMap (fun j : Fin 32 => match ch0 j with
            | none => []
            | some t => t.leafEntries.map fun (t0, e0) => (j.val * 32 ^ h + t0, e0)) = [(0, [e])]
      rw [heq, PPNode.flatMap_finRange_update]
      have hnil : ∀ l : List (Fin 32), l.flatMap (fun _ => ([] : List (ℕ × List ℕ))) = [] :=
        fun l => List.flatMap_eq_nil_iff.mpr fun _ _ => rfl
      rw [hnil, hnil]; simp
    have hall1 : PPNode.allCnt ch0 = 1 := by
      have h1 := PPNode.allCnt_update (fun _ : Fin 32 => (none : Option (PPNode h))) i0
        (some (singletonNode h e))
      have h0 : PPNode.allCnt (fun _ : Fin 32 => (none : Option (PPNode h))) = 0 := by
        rw [PPNode.allCnt_eq_sum]; simp [PPNode.optCnt_eq]
      simp only [h0, PPNode.optCnt_eq, hcnt] at h1
      change PPNode.allCnt ch0 + 0 = 0 + 1 at h1; omega
    have hok : PPNode.CntOk (PPNode.branch 1 false none ch0) := by
      refine ⟨hall1.symm, by omega, fun j tj hjt => ?_⟩
      by_cases hji : j = i0
      · subst hji; simp only [ch0, Function.update_self, Option.some.injEq] at hjt
        exact hjt ▸ hval.cntOk
      · simp [ch0, hji] at hjt
    have hcap1 : 1 ≤ ppCap (h + 1) := by
      have : 1 ≤ 2 ^ (h + 1) := Nat.one_le_pow _ _ (by omega)
      simp only [PPNode.ppCap_eq]; omega
    change (PPNode.branch 1 false none ch0).toList = [e] ∧
      (PPNode.branch 1 false none ch0).cntOf = 1 ∧
      (PPNode.branch 1 false none ch0).leafEntries = [(0, [e])] ∧
      PPNode.Valid (PPNode.branch 1 false none ch0)
    refine ⟨hflat, rfl, hle_eq, hok, hcap1, fun d => ?_, fun d => ?_⟩
    · have hne : halfSlot true d ≠ i0 := by
        intro heq; have := congrArg Fin.val heq; simp [halfSlot_val_true, i0] at this
      exact Function.update_of_ne hne _ _
    · by_cases hd0 : d.val = 0
      · have hs : halfSlot false d = i0 := by ext; simp [halfSlot_val_false, hd0, i0]
        refine ⟨by
          rw [hs]
          simp only [ch0, Function.update_self, PPNode.optCnt_eq, hcnt, PPNode.isPendingRoot_eq,
            Bool.false_eq_true, false_and, ↓reduceIte, Nat.add_zero]
          have : 32 ≤ ppCap h := by
            simp only [PPNode.ppCap_eq]; exact Nat.le_mul_of_pos_right 32 (by positivity)
          omega,
          fun c hc => by
            rw [hs] at hc
            simp only [ch0, Function.update_self, Option.some.injEq] at hc
            simpa [PPNode.childPend_eq] using hc ▸ hval⟩
      · have hne : halfSlot false d ≠ i0 := by
          intro heq
          have hv : (halfSlot false d).val = i0.val := congrArg Fin.val heq
          rw [halfSlot_val_false] at hv
          exact hd0 hv
        refine ⟨by
          simp only [ch0, Function.update_of_ne hne, PPNode.optCnt_eq, PPNode.isPendingRoot_eq,
            Bool.false_eq_true, false_and, ↓reduceIte, Nat.add_zero]
          have : 32 ≤ ppCap h := by
            simp only [PPNode.ppCap_eq]; exact Nat.le_mul_of_pos_right 32 (by positivity)
          omega,
          fun _ h0 => by simp [ch0, Function.update_of_ne hne] at h0⟩

theorem singleton_inv (H e capPos : ℕ) (he : e < capPos) :
    (singleton H e capPos).Inv ∧ (singleton H e capPos).tree.toList = [e] := by
  obtain ⟨hlist, _, hle, hval⟩ := singletonNode_spec H e
  have hnd : (singletonNode H e).toList.Nodup := by simp [hlist]
  refine ⟨⟨Nat.zero_le H, hnd, ?_, ⟨hnd, ?_⟩, by simp [singleton, hval]⟩,
    by simp [singleton, hlist]⟩
  · intro x hx; simp only [singleton, hlist, List.mem_singleton] at hx; subst hx
    simp [singleton, he]
  · intro tag es hmem idx hidx
    simp only [singleton, hle, List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩
    have hidx0 : idx = 0 := by simp at hidx; omega
    subst hidx0
    simp only [singleton, List.getElem_cons_zero]
    rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_self]
    simp [he]

lemma growPos_inv {H : ℕ} {s : PingPongState H} (h : s.Inv) :
    s.growPos.Inv ∧ s.growPos.tree = s.tree ∧ s.growPos.pos.size = s.pos.size + 1 := by
  rcases h with ⟨hph, hnd, hsz, hsync, hni⟩
  refine ⟨⟨hph, hnd, fun x hx => by simp [growPos]; have := hsz x hx; omega, ⟨hnd, ?_⟩, hni⟩,
    rfl, by simp [growPos]⟩
  intro tag es hmem idx hidx
  have hmem_l : es[idx] ∈ s.tree.toList := by
    rw [← PPNode.leafEntries_flatMap_snd s.tree, List.mem_flatMap]
    exact ⟨(tag, es), hmem, List.getElem_mem hidx⟩
  have hlt := hsz _ hmem_l
  have hne : es[idx] ≠ s.pos.size := Nat.ne_of_lt hlt
  simp only [growPos, Array.getElem?_push, hne, ↓reduceIte]
  exact hsync.2 tag es hmem idx hidx

/-- **Worst-Case `O(H)` `insertLeaf` Specification**: inserts `newId` right after `x` in `toList`,
preserves `Inv` (entering phase `1` when `H > 0`), and takes `≤ 2 * H + 67` atomic steps! -/
theorem insertLeaf_spec {H : ℕ} {s : PingPongState H} (h : s.Inv)
    (hph0 : s.phase = 0)
    (hcap : s.tree.cntOf < ppCap H)
    {x newId : ℕ} (hx : x ∈ s.tree.toList)
    (hnew_sz : newId < s.pos.size) (hnew_not : newId ∉ s.tree.toList) :
    let (s', st) := s.insertLeaf x newId
    s'.Inv ∧
    s'.tree.toList = PPNode.insertAfterList x newId s.tree.toList ∧
    s'.tree.cntOf = s.tree.cntOf + 1 ∧
    s'.pos.size = s.pos.size ∧
    s'.phase = (if H = 0 then 0 else 1) ∧
    st ≤ 2 * H + 67 := by
  rcases h with ⟨_, hnd, hsz, hsync, hval⟩
  simp only [hph0, ↓reduceIte] at hval
  have hx_le : ∃ tag es, (tag, es) ∈ s.tree.leafEntries ∧ x ∈ es := by
    rw [← PPNode.leafEntries_flatMap_snd s.tree, List.mem_flatMap] at hx
    rcases hx with ⟨⟨tag, es⟩, hmem, hxe⟩
    exact ⟨tag, es, hmem, hxe⟩
  rcases hx_le with ⟨tag, es, hmem_tag, hxe⟩
  have htag_lt : tag < 32 ^ H := PPNode.leafEntries_tag_lt s.tree tag es hmem_tag
  have hpos_x : (s.pos[x]?.getD (0, 0)).1 = tag := by
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hxe
    have h1 := hsync.2 tag es hmem_tag idx hidx
    rw [hget] at h1
    simp [h1]
  have hsz_le : ∀ tg e0, (tg, e0) ∈ s.tree.leafEntries →
      ∀ idx (hidx : idx < e0.length), e0[idx] < s.pos.size := by
    intro tg e0 hmt idx hidx
    apply hsz
    rw [← PPNode.leafEntries_flatMap_snd s.tree, List.mem_flatMap]
    exact ⟨(tg, e0), hmt, List.getElem_mem hidx⟩
  have hsync0 : ∀ tg e0, (tg, e0) ∈ s.tree.leafEntries →
      ∀ idx (hidx : idx < e0.length), s.pos[e0[idx]]? = some (0 + tg, idx) := by
    intro tg e0 hmt idx hidx; rw [Nat.zero_add]; exact hsync.2 tg e0 hmt idx hidx
  have hsp := PPNode.insertAtLeaf_spec s.tree 0 tag x newId s.pos (dvd_zero _) htag_lt hval.cntOk
    hnd hnew_sz hnew_not ⟨es, hmem_tag, hxe⟩ hsz_le hsync0
  have hni := PPNode.insertAtLeaf_nodeInv (mode := .normal) s.tree 0 tag x newId s.pos
    (dvd_zero _) htag_lt hcap trivial hval hnd hnew_sz hnew_not ⟨es, hmem_tag, hxe⟩ hsz_le hsync0
  have hst := PPNode.insertAtLeaf_steps_le s.tree tag x newId s.pos hval.leafCapOk
  simp only [Nat.zero_add] at hsp hni
  rcases hins : PPNode.insertAtLeaf s.tree tag x newId s.pos with ⟨t', pos', st'⟩
  rw [hins] at hsp hni hst
  dsimp only at hsp hni hst
  rcases hsp with ⟨hlist', _, hcnt', hpos_sz', _, _, hsync'⟩
  have hnd' : t'.toList.Nodup := by
    rw [hlist']
    obtain ⟨pre, suf, h1, h2⟩ := PPNode.insertAfterList_eq_of_mem hnd hx
    rw [h2]; rw [h1] at hnd
    have hnp : newId ∉ pre := fun hm => hnew_not (by rw [h1]; simp [hm])
    have hnx : newId ≠ x := fun heq => hnew_not (by rw [h1]; simp [heq])
    have hns : newId ∉ suf := fun hm => hnew_not (by rw [h1]; simp [hm])
    simp only [List.nodup_append, List.nodup_cons, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false, List.nodup_nil, and_true] at hnd ⊢
    refine ⟨⟨hnd.1.1, ⟨⟨Ne.symm hnx, hnd.1.2.1⟩, fun a ha b hb => ?_⟩⟩, hnd.2.1,
      fun a ha b hb => ?_⟩
    · rcases hb with rfl | rfl
      · exact hnd.1.2.2 a ha b rfl
      · intro heq; exact hnp (heq ▸ ha)
    · rcases ha with hpre | (ha | ha)
      · exact hnd.2.2 a (Or.inl hpre) b hb
      · exact hnd.2.2 a (Or.inr ha) b hb
      · intro heq; rw [← ha, heq] at hns; exact hns hb
  have hsz' : ∀ z ∈ t'.toList, z < pos'.size := by
    intro z hz; rw [hpos_sz']
    rw [hlist'] at hz
    obtain ⟨pre, suf, h1, h2⟩ := PPNode.insertAfterList_eq_of_mem hnd hx
    rw [h2] at hz
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with (h | (h | h)) | h
    · exact hsz z (by rw [h1]; simp [h])
    · exact hsz z (by rw [h1]; simp [h])
    · exact h ▸ hnew_sz
    · exact hsz z (by rw [h1]; simp [h])
  dsimp only [insertLeaf]
  rw [hpos_x, hins]; dsimp only
  refine ⟨⟨by dsimp only; split_ifs <;> omega, hnd', hsz', ⟨hnd', hsync'⟩, ?_⟩,
    hlist', hcnt', hpos_sz', rfl, hst⟩
  by_cases hH0 : H = 0
  · subst hH0; simp only [↓reduceIte]; exact hni
  · simp only [hH0, ↓reduceIte, Nat.one_ne_zero, Nat.sub_self]; exact hni

/-- **Worst-Case `O(H)` `stepRebalance` Specification**: preserves `toList` identically, preserves
`Inv`, advances `phase` by 1 (wrapping `H ↦ 0` to steady-state `Valid`!), and takes at most
`864 * H + 2790` atomic steps! -/
theorem stepRebalance_spec {H : ℕ} {s : PingPongState H} (h : s.Inv) :
    let (s', st) := s.stepRebalance
    s'.Inv ∧
    s'.tree.toList = s.tree.toList ∧
    s'.tree.cntOf = s.tree.cntOf ∧
    s'.pos.size = s.pos.size ∧
    s'.phase = (if s.phase = 0 ∨ s.phase ≥ H then 0 else s.phase + 1) ∧
    st ≤ 864 * H + 2790 := by
  rcases h with ⟨hph_le, hnd, hsz, hsync, hni⟩
  dsimp only [stepRebalance]
  by_cases hph0 : s.phase = 0
  · rw [ite_eq_left_iff.mpr fun h => absurd hph0 h]
    dsimp only
    refine ⟨⟨hph_le, hnd, hsz, hsync, by simpa [hph0] using hni⟩, rfl, rfl, rfl,
      by simp [hph0], by omega⟩
  · rw [ite_eq_right_iff.mpr fun h => absurd h hph0]
    simp only [hph0, ↓reduceIte] at hni
    have hsz_le : ∀ tg e0, (tg, e0) ∈ s.tree.leafEntries →
        ∀ idx (hidx : idx < e0.length), e0[idx] < s.pos.size := by
      intro tg e0 hmt idx hidx
      apply hsz
      rw [← PPNode.leafEntries_flatMap_snd s.tree, List.mem_flatMap]
      exact ⟨(tg, e0), hmt, List.getElem_mem hidx⟩
    have hsync0 : ∀ tg e0, (tg, e0) ∈ s.tree.leafEntries →
        ∀ idx (hidx : idx < e0.length), s.pos[e0[idx]]? = some (0 + tg, idx) := by
      intro tg e0 hmt idx hidx; rw [Nat.zero_add]; exact hsync.2 tg e0 hmt idx hidx
    have hst := PPNode.stepAtDepth_spec (mode := .normal) (s.phase - 1) s.tree 0 s.activeTag s.pos
      trivial hni hnd hsz_le hsync0
    rcases hrun : PPNode.stepAtDepth (s.phase - 1) s.tree 0 s.activeTag s.pos with ⟨t', pos', st'⟩
    rw [hrun] at hst
    dsimp only at hst ⊢
    rcases hst with ⟨hlist', hcnt', hni', hpos_sz', _, hsync', hst_le⟩
    have hsync'' : PPNode.PosSync t' pos' :=
      ⟨hlist' ▸ hnd, fun tg e0 hmt idx hidx => by
        simpa [Nat.zero_add] using hsync' tg e0 hmt idx hidx⟩
    refine ⟨⟨by dsimp only; split_ifs <;> omega, hlist' ▸ hnd,
      fun x hx => hpos_sz' ▸ hsz x (hlist' ▸ hx), hsync'', ?_⟩,
      hlist', hcnt', hpos_sz', by simp [hph0], hst_le⟩
    by_cases hdone : s.phase ≥ H
    · simp only [hdone, ↓reduceIte]
      exact PPNode.NodeInv.of_depth_ge (by omega) hni'
    · simp only [hdone, ↓reduceIte, show s.phase + 1 ≠ 0 by omega, Nat.add_sub_cancel]
      have hsub : s.phase - 1 + 1 = s.phase := by omega
      rwa [hsub] at hni'

end PingPongState

end

end Papers.arxiv_2510_16454
