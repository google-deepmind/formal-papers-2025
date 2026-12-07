module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Fisac, "Markov's conjecture on
   integral necklaces", arXiv:2501.15550, https://arxiv.org/abs/2501.15550v3, DOI:
   https://doi.org/10.1112/blms.70178. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_15550.WordNonLinkingDichotomy
public import Papers.arxiv_2501_15550.WordNonLinkingConverse

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-!
# Forward Combinatorial Buser–Semmler Classification

This module proves the forward direction of the combinatorial planar-boundary non-linking
classification (Buser–Semmler, Theorem 6.2): every primitive, cyclically reduced, non-linking word
over `{a, b, a⁻¹, b⁻¹}` is, up to a `D_4` generator renaming and cyclic rotation, equal to `[a]`,
the commutator `[a, b, a⁻¹, b⁻¹]`, or `posSmallVarWord ns` for a list `ns` of positive integers
representing a necklace in `NecklaceN`. Combining with the dichotomy from
`WordNonLinkingDichotomy` and the converse direction from `WordNonLinkingConverse`, we obtain the
full bidirectional characterization `isPrimitive_and_isNonLinkingWord_iff`.

All results in this module are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2501_15550

public section

open scoped BigOperators

/-! ## 1. Classification of Positive Non-Linking Words -/

private def cycFactor (w : List Letter) (hw : w ≠ []) (i s : ℕ) : List Letter :=
  (List.range s).map fun k ↦ forwardRay w hw (i + k)

private theorem cycFactor_succ_right (w : List Letter) (hw : w ≠ []) (i s : ℕ) :
    cycFactor w hw i (s + 1) = cycFactor w hw i s ++ [forwardRay w hw (i + s)] := by
  simp [cycFactor, List.range_succ]

private theorem cycFactor_succ_left (w : List Letter) (hw : w ≠ []) (i s : ℕ) :
    cycFactor w hw i (s + 1) = forwardRay w hw i :: cycFactor w hw (i + 1) s := by
  simp only [cycFactor, List.range_succ_eq_map, List.map_cons, List.map_map, add_zero]
  congr 1; refine List.map_congr_left fun k _ ↦ ?_
  simp only [Function.comp_apply]; congr 1; omega

private theorem cycFactor_add (w : List Letter) (hw : w ≠ []) (i s₁ s₂ : ℕ) :
    cycFactor w hw i (s₁ + s₂) = cycFactor w hw i s₁ ++ cycFactor w hw (i + s₁) s₂ := by
  induction s₂ with
  | zero => simp [cycFactor]
  | succ s₂ ih =>
    rw [← add_assoc, cycFactor_succ_right, ih, cycFactor_succ_right, List.append_assoc, add_assoc]

private theorem count_cycFactor_succ_right (w : List Letter) (hw : w ≠ []) (c : Letter) (i s : ℕ) :
    (cycFactor w hw i (s + 1)).count c =
      (cycFactor w hw i s).count c + if forwardRay w hw (i + s) = c then 1 else 0 := by
  rw [cycFactor_succ_right, List.count_append, List.count_singleton]
  simp [beq_iff_eq]

private theorem count_cycFactor_succ_left (w : List Letter) (hw : w ≠ []) (c : Letter) (i s : ℕ) :
    (cycFactor w hw i (s + 1)).count c =
      (if forwardRay w hw i = c then 1 else 0) + (cycFactor w hw (i + 1) s).count c := by
  rw [cycFactor_succ_left, List.count_cons]
  simp [beq_iff_eq, add_comm]

private theorem count_cycFactor_add (w : List Letter) (hw : w ≠ []) (c : Letter) (i s₁ s₂ : ℕ) :
    (cycFactor w hw i (s₁ + s₂)).count c =
      (cycFactor w hw i s₁).count c + (cycFactor w hw (i + s₁) s₂).count c := by
  rw [cycFactor_add, List.count_append]

private theorem count_cycFactor_le_of_le (w : List Letter) (hw : w ≠ []) (c : Letter)
    (i : ℕ) {s₁ s₂ : ℕ} (h : s₁ ≤ s₂) :
    (cycFactor w hw i s₁).count c ≤ (cycFactor w hw i s₂).count c := by
  rw [show s₂ = s₁ + (s₂ - s₁) by omega, count_cycFactor_add]; omega

private theorem count_cycFactor_add_ab {w : List Letter} (hw : w ≠ [])
    (hpos : ∀ x ∈ w, x = letA ∨ x = letB) (i s : ℕ) :
    (cycFactor w hw i s).count letA + (cycFactor w hw i s).count letB = s := by
  induction s with
  | zero => simp [cycFactor]
  | succ s ih =>
    rw [count_cycFactor_succ_right, count_cycFactor_succ_right]
    have hmem : forwardRay w hw (i + s) ∈ w := by rw [forwardRay_apply]; exact List.getElem_mem _
    rcases hpos _ hmem with h | h <;>
      simp only [h, ↓reduceIte, letA_ne_letB, Ne.symm letA_ne_letB] <;> omega

private theorem no_apa_and_bpb {w : List Letter} (hnl : IsNonLinkingWord w)
    (hpos : ∀ x ∈ w, x = letA ∨ x = letB) (i j m : ℕ)
    (hi0 : forwardRay w hnl.isCycReduced.ne_nil i = letB)
    (him : forwardRay w hnl.isCycReduced.ne_nil (i + m + 1) = letB)
    (hj0 : forwardRay w hnl.isCycReduced.ne_nil j = letA)
    (hjm : forwardRay w hnl.isCycReduced.ne_nil (j + m + 1) = letA)
    (hmid : ∀ k < m, forwardRay w hnl.isCycReduced.ne_nil (i + 1 + k) =
      forwardRay w hnl.isCycReduced.ne_nil (j + 1 + k)) : False := by
  have hw := hnl.isCycReduced.ne_nil
  set N := w.length
  have hN : 0 < N := List.length_pos_of_ne_nil hw
  set i' := i + m + 1; set j' := j + m + 1
  set ui := backwardRay (w.rotate i') (by simpa [List.rotate_eq_nil_iff] using hw)
  set vi := forwardRay (w.rotate i') (by simpa [List.rotate_eq_nil_iff] using hw)
  set uj := backwardRay (w.rotate j') (by simpa [List.rotate_eq_nil_iff] using hw)
  set vj := forwardRay (w.rotate j') (by simpa [List.rotate_eq_nil_iff] using hw)
  have hvi0 : vi 0 = letB := by
    dsimp only [vi]; rw [forwardRay_rotate w hw, zero_add]; exact him
  have hvj0 : vj 0 = letA := by
    dsimp only [vj]; rw [forwardRay_rotate w hw, zero_add]; exact hjm
  have hv_lt : rayLt vi vj :=
    rayLt_of_letterRank_lt (by rw [hvi0, hvj0, letterRank_letB, letterRank_letA]; decide)
  have hbwd_eq : ∀ (a k : ℕ), k ≤ m →
      backwardRay (w.rotate (a + m + 1)) (by simpa [List.rotate_eq_nil_iff] using hw) k =
        letterInv (forwardRay w hw (a + m - k)) := by
    intro a k hk
    rw [backwardRay_rotate w hw (a + m + 1) k, forwardRay_apply]; congr 2
    have hq := Nat.div_add_mod k N; have hr := Nat.mod_lt k hN
    have heq : a + m + 1 + N - 1 - k % N = (a + m - k) + (k / N + 1) * N := by
      have : (k / N + 1) * N = N * (k / N) + N := by ring
      omega
    rw [heq, Nat.add_mul_mod_self_right]
  have hui_m : ui m = letBInv := by
    dsimp only [ui, i']; rw [hbwd_eq i m le_rfl, Nat.add_sub_cancel, hi0, letterInv_letB]
  have huj_m : uj m = letAInv := by
    dsimp only [uj, j']; rw [hbwd_eq j m le_rfl, Nat.add_sub_cancel, hj0, letterInv_letA]
  by_cases hm0 : m = 0
  · subst hm0
    have hl : RaysLink uj vj ui vi := by
      rw [raysLink_comm_right]
      exact raysLink_of_lt_lt_lt
        (rayLt_of_letterRank_lt (by rw [huj_m, hvi0, letterRank_letAInv, letterRank_letB]; decide))
        hv_lt
        (rayLt_of_letterRank_lt (by rw [hvj0, hui_m, letterRank_letA, letterRank_letBInv]; decide))
    exact not_raysLink_of_nl hnl j' i' hl
  · have hpre : ∀ k < m, ui k = uj k := by
      intro k hk; dsimp only [ui, uj, i', j']
      rw [hbwd_eq i k (by omega), hbwd_eq j k (by omega)]; congr 1
      rw [show i + m - k = i + 1 + (m - 1 - k) by omega,
        show j + m - k = j + 1 + (m - 1 - k) by omega]
      exact hmid (m - 1 - k) (by omega)
    have hu_pos : ∀ k, ui k = letAInv ∨ ui k = letBInv := fun k ↦ by
      simp only [ui, backwardRay_rotate w hw i' k]
      rcases hpos (w[(i' + w.length - 1 - k % w.length) % w.length]'(Nat.mod_lt _ hN))
        (List.getElem_mem _) with h | h <;> simp [h]
    have hu_lt : rayLt ui uj := by
      rw [rayLt_def]
      refine ⟨m, hpre, ?_⟩
      simp only [hm0, ↓reduceIte, ← hpre (m - 1) (by omega), hui_m, huj_m]
      rcases hu_pos (m - 1) with hp | hp <;>
        rw [hp, stepRank_def, stepRank_def] <;>
        simp only [letterRank_letAInv, letterRank_letBInv] <;> decide
    have h0eq : ui 0 = uj 0 := hpre 0 (Nat.pos_of_ne_zero hm0)
    rcases hu_pos 0 with h0 | h0
    · exact not_raysLink_of_nl hnl i' j' (raysLink_of_lt_lt_lt hu_lt
        (rayLt_of_letterRank_lt (by
          change (letterRank (uj 0)).val < (letterRank (vi 0)).val
          rw [← h0eq, h0, hvi0, letterRank_letAInv, letterRank_letB]; decide)) hv_lt)
    · have hl : RaysLink vi ui vj uj :=
        raysLink_of_lt_lt_lt hv_lt
          (rayLt_of_letterRank_lt (by rw [hvj0, h0, letterRank_letA, letterRank_letBInv]; decide))
          hu_lt
      rw [raysLink_comm_left, raysLink_comm_right] at hl
      exact not_raysLink_of_nl hnl i' j' hl

private theorem isBalanced_of_isNonLinkingWord_pos {w : List Letter} (hnl : IsNonLinkingWord w)
    (hpos : ∀ x ∈ w, x = letA ∨ x = letB) (i j s : ℕ) :
    (cycFactor w hnl.isCycReduced.ne_nil i s).count letB ≤
      (cycFactor w hnl.isCycReduced.ne_nil j s).count letB + 1 := by
  have hw := hnl.isCycReduced.ne_nil
  by_contra hbad
  have hex : ∃ s, ∃ i j, (cycFactor w hw j s).count letB + 2 ≤ (cycFactor w hw i s).count letB :=
    ⟨s, i, j, by omega⟩
  classical
  set s0 := Nat.find hex
  obtain ⟨i0, j0, hdiff⟩ := Nat.find_spec hex
  change (cycFactor w hw j0 s0).count letB + 2 ≤ (cycFactor w hw i0 s0).count letB at hdiff
  have hmin : ∀ t < s0, ∀ p q,
      (cycFactor w hw p t).count letB ≤ (cycFactor w hw q t).count letB + 1 := fun t ht p q ↦ by
    by_contra h; exact Nat.find_min hex ht ⟨p, q, by omega⟩
  have hs0_ge2 : 2 ≤ s0 := by have := count_cycFactor_add_ab hw hpos i0 s0; omega
  set m := s0 - 2
  have hs0_eq : s0 = m + 1 + 1 := by omega
  rw [hs0_eq] at hdiff
  have hpref := hmin (m + 1) (by omega) i0 j0
  have hsuff := hmin (m + 1) (by omega) (i0 + 1) (j0 + 1)
  have hci_r := count_cycFactor_succ_right w hw letB i0 (m + 1)
  have hcj_r := count_cycFactor_succ_right w hw letB j0 (m + 1)
  have hci_l := count_cycFactor_succ_left w hw letB i0 (m + 1)
  have hcj_l := count_cycFactor_succ_left w hw letB j0 (m + 1)
  have hi_last : forwardRay w hw (i0 + (m + 1)) = letB := by
    by_contra hne; simp only [hne, ↓reduceIte] at hci_r; split_ifs at hcj_r <;> omega
  have hj_last : forwardRay w hw (j0 + (m + 1)) = letA := by
    have hne : forwardRay w hw (j0 + (m + 1)) ≠ letB := fun heq ↦ by
      simp only [heq, ↓reduceIte] at hcj_r
      by_cases h : forwardRay w hw (i0 + (m + 1)) = letB <;> simp only [h, ↓reduceIte] at hci_r <;>
        omega
    exact (hpos _ (by rw [forwardRay_apply]; exact List.getElem_mem _)).resolve_right hne
  have hi_first : forwardRay w hw i0 = letB := by
    by_contra hne; simp only [hne, ↓reduceIte] at hci_l; split_ifs at hcj_l <;> omega
  have hj_first : forwardRay w hw j0 = letA := by
    have hne : forwardRay w hw j0 ≠ letB := fun heq ↦ by
      simp only [heq, ↓reduceIte] at hcj_l
      by_cases h : forwardRay w hw i0 = letB <;> simp only [h, ↓reduceIte] at hci_l <;> omega
    exact (hpos _ (by rw [forwardRay_apply]; exact List.getElem_mem _)).resolve_right hne
  have hmid_eq : (cycFactor w hw (i0 + 1) m).count letB =
      (cycFactor w hw (j0 + 1) m).count letB := by
    have h1 := count_cycFactor_succ_right w hw letB (i0 + 1) m
    have h2 := count_cycFactor_succ_right w hw letB (j0 + 1) m
    rw [show i0 + 1 + m = i0 + (m + 1) by omega, hi_last] at h1
    rw [show j0 + 1 + m = j0 + (m + 1) by omega, hj_last] at h2
    simp only [↓reduceIte, hi_first, hj_first, letA_ne_letB] at h1 h2 hci_l hcj_l
    omega
  have hmid_all : ∀ k < m, forwardRay w hw (i0 + 1 + k) = forwardRay w hw (j0 + 1 + k) := by
    by_contra hne_all; push Not at hne_all
    set k0 := Nat.find hne_all
    obtain ⟨hk0_lt, hk0_ne⟩ := Nat.find_spec hne_all
    have hk0_pre : ∀ t < k0, forwardRay w hw (i0 + 1 + t) = forwardRay w hw (j0 + 1 + t) :=
      fun t ht ↦ by by_contra h; exact Nat.find_min hne_all ht ⟨by omega, h⟩
    have hpre_cnt : (cycFactor w hw (i0 + 1) k0).count letB =
        (cycFactor w hw (j0 + 1) k0).count letB := congrArg (List.count letB) (by
      simp only [cycFactor]; exact List.map_congr_left fun t ht ↦ hk0_pre t (List.mem_range.mp ht))
    rcases hpos (forwardRay w hw (i0 + 1 + k0))
        (by rw [forwardRay_apply]; exact List.getElem_mem _) with hki | hki <;>
      rcases hpos (forwardRay w hw (j0 + 1 + k0))
        (by rw [forwardRay_apply]; exact List.getElem_mem _) with hkj | hkj
    · exact hk0_ne (hki.trans hkj.symm)
    · have hdecomp_i : (cycFactor w hw (i0 + 1) m).count letB =
          (cycFactor w hw (i0 + 1) k0).count letB +
          (cycFactor w hw (i0 + 1 + k0 + 1) (m - k0 - 1)).count letB := by
        conv_lhs => rw [show m = k0 + ((m - k0 - 1) + 1) by omega, count_cycFactor_add,
          count_cycFactor_succ_left]
        rw [hki]; simp [letA_ne_letB]
      have hdecomp_j : (cycFactor w hw (j0 + 1) m).count letB =
          (cycFactor w hw (j0 + 1) k0).count letB + 1 +
          (cycFactor w hw (j0 + 1 + k0 + 1) (m - k0 - 1)).count letB := by
        conv_lhs => rw [show m = k0 + ((m - k0 - 1) + 1) by omega, count_cycFactor_add,
          count_cycFactor_succ_left]
        rw [hkj]; simp; omega
      have hsuf_i : (cycFactor w hw (i0 + 1 + k0 + 1) (m - k0)).count letB =
          (cycFactor w hw (i0 + 1 + k0 + 1) (m - k0 - 1)).count letB + 1 := by
        rw [show m - k0 = (m - k0 - 1) + 1 by omega, count_cycFactor_succ_right,
          show i0 + 1 + k0 + 1 + (m - k0 - 1) = i0 + (m + 1) by omega, hi_last]; simp
      have hsuf_j : (cycFactor w hw (j0 + 1 + k0 + 1) (m - k0)).count letB =
          (cycFactor w hw (j0 + 1 + k0 + 1) (m - k0 - 1)).count letB := by
        rw [show m - k0 = (m - k0 - 1) + 1 by omega, count_cycFactor_succ_right,
          show j0 + 1 + k0 + 1 + (m - k0 - 1) = j0 + (m + 1) by omega, hj_last]
        simp [letA_ne_letB]
      have hbd := hmin (m - k0) (by omega) (i0 + 1 + k0 + 1) (j0 + 1 + k0 + 1)
      omega
    · have hpi : (cycFactor w hw i0 (k0 + 2)).count letB =
          (cycFactor w hw (i0 + 1) k0).count letB + 2 := by
        rw [show k0 + 2 = (k0 + 1) + 1 by omega, count_cycFactor_succ_left, hi_first,
          count_cycFactor_succ_right, hki]; simp; omega
      have hpj : (cycFactor w hw j0 (k0 + 2)).count letB =
          (cycFactor w hw (j0 + 1) k0).count letB := by
        rw [show k0 + 2 = (k0 + 1) + 1 by omega, count_cycFactor_succ_left, hj_first,
          count_cycFactor_succ_right, hkj]; simp [letA_ne_letB]
      have hbd := hmin (k0 + 2) (by omega) i0 j0
      omega
    · exact hk0_ne (hki.trans hkj.symm)
  exact no_apa_and_bpb hnl hpos i0 j0 m hi_first (by simpa [add_assoc] using hi_last)
    hj_first (by simpa [add_assoc] using hj_last) hmid_all

private theorem isBalanced_a_of_isNonLinkingWord_pos {w : List Letter} (hnl : IsNonLinkingWord w)
    (hpos : ∀ x ∈ w, x = letA ∨ x = letB) (i j s : ℕ) :
    (cycFactor w hnl.isCycReduced.ne_nil i s).count letA ≤
      (cycFactor w hnl.isCycReduced.ne_nil j s).count letA + 1 := by
  have hb := isBalanced_of_isNonLinkingWord_pos hnl hpos j i s
  have ha1 := count_cycFactor_add_ab hnl.isCycReduced.ne_nil hpos i s
  have ha2 := count_cycFactor_add_ab hnl.isCycReduced.ne_nil hpos j s
  omega

private theorem split_leading_letB :
    ∀ t : List Letter, ∃ (n : ℕ) (rest : List Letter),
      t = List.replicate n letB ++ rest ∧
      (∀ hr : rest ≠ [], rest[0]'(List.length_pos_of_ne_nil hr) ≠ letB)
  | [] => ⟨0, [], rfl, fun hr ↦ absurd rfl hr⟩
  | c :: t => by
    by_cases hc : c = letB
    · obtain ⟨n, rest, hsplit, hhead⟩ := split_leading_letB t
      exact ⟨n + 1, rest, by rw [hc, hsplit, List.replicate_succ, List.cons_append], hhead⟩
    · exact ⟨0, c :: t, rfl, fun _ ↦ hc⟩

private theorem exists_posSmallVarWord_of_list :
    ∀ (L : ℕ) (l : List Letter), l.length ≤ L →
      (∀ x ∈ l, x = letA ∨ x = letB) → (hl : l ≠ []) →
      l[0]'(List.length_pos_of_ne_nil hl) = letA → l.getLast hl = letB →
      (∀ k : ℕ, (hk : k + 1 < l.length) → ¬ (l[k]'(by omega) = letA ∧ l[k + 1]'hk = letA)) →
      ∃ ns : List ℕ, (∀ n ∈ ns, 1 ≤ n) ∧ l = posSmallVarWord ns
  | 0, l, hlen, _, hl, _, _, _ =>
    absurd (List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hlen)) hl
  | L + 1, l, hlen, hpos, hl, h0, hlast, hnoAA => by
    cases l with
    | nil => exact absurd rfl hl
    | cons c t =>
      have hc : c = letA := h0; subst hc
      have ht_ne : t ≠ [] := fun ht ↦ by subst ht; simp at hlast
      have ht0 : t[0]'(List.length_pos_of_ne_nil ht_ne) = letB := by
        have hne : t[0]'(List.length_pos_of_ne_nil ht_ne) ≠ letA := fun h ↦
          hnoAA 0 (by simp [List.length_pos_of_ne_nil ht_ne]) ⟨rfl, h⟩
        exact (hpos _ (List.mem_cons_of_mem _ (List.getElem_mem _))).resolve_left hne
      have ht_last : t.getLast ht_ne = letB := by simpa [List.getLast_cons ht_ne] using hlast
      obtain ⟨n, rest, ht_split, hrest_head⟩ := split_leading_letB t
      have hn_pos : 1 ≤ n := by
        by_contra hn0; have hn0' : n = 0 := by omega
        have ht_eq : t = rest := by simpa [hn0'] using ht_split
        subst ht_eq; exact hrest_head ht_ne ht0
      by_cases hrest : rest = []
      · refine ⟨[n], by simpa using hn_pos, ?_⟩
        rw [posSmallVarWord_def]; simp [ht_split, hrest]
      · have ht_len : t.length = n + rest.length := by
          rw [ht_split, List.length_append, List.length_replicate]
        have hrest_len : rest.length ≤ L := by simp only [List.length_cons] at hlen; omega
        have hrest_pos : ∀ x ∈ rest, x = letA ∨ x = letB := fun x hx ↦
          hpos x (List.mem_cons_of_mem _ (ht_split ▸ List.mem_append_right _ hx))
        have hrest0 : rest[0]'(List.length_pos_of_ne_nil hrest) = letA :=
          (hrest_pos _ (List.getElem_mem _)).resolve_right (hrest_head hrest)
        have hrest_last : rest.getLast hrest = letB := by
          have h1 : (List.replicate n letB ++ rest).getLast (by simp [hrest]) =
              rest.getLast hrest :=
            List.getLast_append_of_ne_nil _ hrest
          rw [← h1]; simpa only [← ht_split] using ht_last
        have hrest_noAA : ∀ k : ℕ, (hk : k + 1 < rest.length) →
            ¬ (rest[k]'(by omega) = letA ∧ rest[k + 1]'hk = letA) := by
          intro k hk ⟨h1, h2⟩
          have hk' : (n + k + 1) + 1 < (letA :: t).length := by simp only [List.length_cons]; omega
          have heq1 : (letA :: t)[n + k + 1]'(by omega) = rest[k]'(by omega) := by
            simp only [List.getElem_cons_succ, ht_split]
            rw [List.getElem_append_right (by simp)]; simp
          have heq2 : (letA :: t)[n + k + 1 + 1]'hk' = rest[k + 1]'hk := by
            simp only [List.getElem_cons_succ, ht_split]
            rw [List.getElem_append_right (by simp; omega)]
            simp [show n + k + 1 - n = k + 1 by omega]
          exact hnoAA (n + k + 1) hk' ⟨heq1.trans h1, heq2.trans h2⟩
        obtain ⟨ns', hns'_pos, hns'_eq⟩ := exists_posSmallVarWord_of_list L rest hrest_len
          hrest_pos hrest hrest0 hrest_last hrest_noAA
        refine ⟨n :: ns', fun x hx ↦ (List.mem_cons.mp hx).elim (· ▸ hn_pos) (hns'_pos x), ?_⟩
        rw [posSmallVarWord_def, List.flatMap_cons, ← posSmallVarWord_def, ← hns'_eq,
          List.cons_append, ← ht_split]

private theorem posSmallVarWord_cons (n : ℕ) (ns : List ℕ) :
    posSmallVarWord (n :: ns) = (letA :: List.replicate n letB) ++ posSmallVarWord ns := by
  rw [posSmallVarWord_def, List.flatMap_cons, ← posSmallVarWord_def]

private theorem posSmallVarWord_length (ns : List ℕ) :
    (posSmallVarWord ns).length = ∑ k ∈ Finset.range ns.length, (ns[k]?.getD 0 + 1) := by
  induction ns with
  | nil => simp [posSmallVarWord_def]
  | cons n ns ih =>
    rw [posSmallVarWord_cons, List.length_append, List.length_cons, List.length_replicate, ih,
      List.length_cons, Finset.sum_range_succ']
    simp [add_comm]

private theorem posSmallVarWord_getElem_block (ns : List ℕ) (k : ℕ) (hk : k < ns.length)
    (t : ℕ) (ht : t < ns[k]'hk + 1) :
    (posSmallVarWord ns)[(∑ j ∈ Finset.range k, (ns[j]?.getD 0 + 1)) + t]'(by
      have hlen := posSmallVarWord_length ns
      have hsplit : ∑ j ∈ Finset.range ns.length, (ns[j]?.getD 0 + 1) =
          (∑ j ∈ Finset.range k, (ns[j]?.getD 0 + 1)) + (ns[k]'hk + 1) +
          ∑ j ∈ Finset.range (ns.length - k - 1), (ns[k + 1 + j]?.getD 0 + 1) := by
        conv_lhs => rw [show ns.length = (k + 1) + (ns.length - k - 1) by omega,
          Finset.sum_range_add, Finset.sum_range_succ]
        simp [List.getElem?_eq_getElem hk, add_assoc]
      omega) = if t = 0 then letA else letB := by
  induction ns generalizing k with
  | nil => simp at hk
  | cons n ns ih =>
    cases k with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, zero_add, posSmallVarWord_cons]
      rw [List.getElem_append_left (by simp; simpa using ht)]
      cases t <;> simp
    | succ k' =>
      have hk' : k' < ns.length := by simpa using hk
      have hpref : ∑ j ∈ Finset.range (k' + 1), ((n :: ns)[j]?.getD 0 + 1) =
          (n + 1) + ∑ j ∈ Finset.range k', (ns[j]?.getD 0 + 1) := by
        rw [Finset.sum_range_succ']; simp [add_comm]
      simp only [posSmallVarWord_cons]
      rw [List.getElem_append_right (by simp [hpref]; omega)]
      have hsub : (∑ j ∈ Finset.range (k' + 1), ((n :: ns)[j]?.getD 0 + 1)) + t -
          (letA :: List.replicate n letB).length =
          (∑ j ∈ Finset.range k', (ns[j]?.getD 0 + 1)) + t := by simp [hpref]; omega
      simpa only [hsub] using ih k' hk' (by simpa using ht)

private theorem hasSmallVariationList_of_balanced_posSmallVarWord {ns : List ℕ} (hns : ns ≠ [])
    (hw : posSmallVarWord ns ≠ [])
    (hbal : ∀ i j s : ℕ,
      (cycFactor (posSmallVarWord ns) hw i s).count letA ≤
      (cycFactor (posSmallVarWord ns) hw j s).count letA + 1) :
    HasSmallVariationList (ns.map Int.ofNat) := by
  set w := posSmallVarWord ns
  have hr : 0 < ns.length := List.length_pos_of_ne_nil hns
  have hw_len : w.length = ∑ j ∈ Finset.range ns.length, (ns[j]?.getD 0 + 1) :=
    posSmallVarWord_length ns
  let blockLen : ℕ → ℕ := fun k ↦ ns[k % ns.length]'(Nat.mod_lt _ hr) + 1
  let blockPos : ℕ → ℕ := fun k ↦ ∑ j ∈ Finset.range k, blockLen j
  have hpos_mod : ∀ k : ℕ, blockPos k % w.length =
      ∑ j ∈ Finset.range (k % ns.length), (ns[j]?.getD 0 + 1) := by
    intro k
    have hperiod : ∀ m : ℕ, blockPos (m + ns.length) = blockPos m + w.length := by
      intro m; simp only [blockPos, Finset.sum_range_add]; congr 1; rw [hw_len]
      have hbij : ∑ x ∈ Finset.range ns.length, blockLen (m + x) =
          ∑ x ∈ Finset.range ns.length, blockLen x := by
        refine Finset.sum_bij (fun x _ ↦ (m + x) % ns.length)
          (fun x _ ↦ Finset.mem_range.mpr (Nat.mod_lt _ hr)) ?_ ?_
          (fun x _ ↦ by simp only [blockLen, Nat.mod_mod])
        · intro x hx y hy heq
          have hx' := Finset.mem_range.mp hx; have hy' := Finset.mem_range.mp hy
          have hxy := Nat.ModEq.add_left_cancel' m heq
          rwa [Nat.ModEq, Nat.mod_eq_of_lt hx', Nat.mod_eq_of_lt hy'] at hxy
        · intro y hy; have hy' := Finset.mem_range.mp hy; have hm := Nat.mod_lt m hr
          refine ⟨(y + ns.length - m % ns.length) % ns.length,
            Finset.mem_range.mpr (Nat.mod_lt _ hr), ?_⟩
          rw [Nat.add_mod, Nat.mod_mod, Nat.add_mod_mod,
            show m % ns.length + (y + ns.length - m % ns.length) = y + ns.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hy']
      rw [hbij]
      exact Finset.sum_congr rfl fun j hj ↦ by
        have hj' := Finset.mem_range.mp hj
        simp [blockLen, Nat.mod_eq_of_lt hj', List.getElem?_eq_getElem hj']
    have hmul : ∀ q rem : ℕ, blockPos (rem + q * ns.length) = blockPos rem + q * w.length := by
      intro q rem; induction q with
      | zero => simp
      | succ q ih =>
        rw [show rem + (q + 1) * ns.length = (rem + q * ns.length) + ns.length by ring,
          hperiod, ih]; ring
    have hdiv := Nat.div_add_mod k ns.length
    have hk_eq : k = k % ns.length + (k / ns.length) * ns.length := by
      have : ns.length * (k / ns.length) = (k / ns.length) * ns.length := Nat.mul_comm _ _
      omega
    conv_lhs => rw [hk_eq, hmul, Nat.add_mul_mod_self_right]
    have hsmall : blockPos (k % ns.length) = ∑ j ∈ Finset.range (k % ns.length),
        (ns[j]?.getD 0 + 1) := Finset.sum_congr rfl fun j hj ↦ by
      have hj' : j < ns.length := lt_trans (Finset.mem_range.mp hj) (Nat.mod_lt k hr)
      simp [blockLen, Nat.mod_eq_of_lt hj', List.getElem?_eq_getElem hj']
    rw [hsmall]; refine Nat.mod_eq_of_lt ?_; rw [hw_len]
    have hlt := Nat.mod_lt k hr
    have hsplit : ∑ j ∈ Finset.range ns.length, (ns[j]?.getD 0 + 1) =
        (∑ j ∈ Finset.range (k % ns.length), (ns[j]?.getD 0 + 1)) +
        (ns[k % ns.length]?.getD 0 + 1) +
        ∑ j ∈ Finset.range (ns.length - k % ns.length - 1),
          (ns[k % ns.length + 1 + j]?.getD 0 + 1) := by
      conv_lhs => rw [show ns.length = (k % ns.length + 1) + (ns.length - k % ns.length - 1) by
        omega, Finset.sum_range_add, Finset.sum_range_succ]
    omega
  have hray_block : ∀ (k t : ℕ), t < blockLen k →
      forwardRay w hw (blockPos k + t) = if t = 0 then letA else letB := by
    intro k t ht
    have hmod_lt : k % ns.length < ns.length := Nat.mod_lt k hr
    have hpref_lt : (∑ j ∈ Finset.range (k % ns.length), (ns[j]?.getD 0 + 1)) + t < w.length := by
      rw [hw_len]
      have hsplit : ∑ j ∈ Finset.range ns.length, (ns[j]?.getD 0 + 1) =
          (∑ j ∈ Finset.range (k % ns.length), (ns[j]?.getD 0 + 1)) +
          (ns[k % ns.length]'hmod_lt + 1) +
          ∑ j ∈ Finset.range (ns.length - k % ns.length - 1),
            (ns[k % ns.length + 1 + j]?.getD 0 + 1) := by
        conv_lhs => rw [show ns.length = (k % ns.length + 1) + (ns.length - k % ns.length - 1) by
          omega, Finset.sum_range_add, Finset.sum_range_succ]
        simp [List.getElem?_eq_getElem hmod_lt, add_assoc]
      change t < ns[k % ns.length]'hmod_lt + 1 at ht; omega
    have hidx : (blockPos k + t) % w.length =
        (∑ j ∈ Finset.range (k % ns.length), (ns[j]?.getD 0 + 1)) + t := by
      rw [Nat.add_mod, hpos_mod k, Nat.add_mod_mod, Nat.mod_eq_of_lt hpref_lt]
    rw [forwardRay_apply]; simp only [hidx]
    exact posSmallVarWord_getElem_block ns (k % ns.length) hmod_lt t ht
  have hray_start : ∀ k : ℕ, forwardRay w hw (blockPos k) = letA := fun k ↦ by
    simpa using hray_block k 0 (by simp [blockLen])
  have hcnt_one : ∀ k : ℕ, (cycFactor w hw (blockPos k) (blockLen k)).count letA = 1 := by
    intro k
    rw [show blockLen k = (blockLen k - 1) + 1 by dsimp only [blockLen]; omega,
      count_cycFactor_succ_left, hray_start k]
    simp only [↓reduceIte]
    have hzero : (cycFactor w hw (blockPos k + 1) (blockLen k - 1)).count letA = 0 := by
      rw [List.count_eq_zero]; intro hmem
      simp only [cycFactor, List.mem_map, List.mem_range] at hmem
      rcases hmem with ⟨t, ht, heq⟩
      rw [show blockPos k + 1 + t = blockPos k + (t + 1) by omega,
        hray_block k (t + 1) (by omega)] at heq
      exact letA_ne_letB (by simpa using heq.symm)
    omega
  have hpos_add : ∀ i₀ m : ℕ,
      blockPos (i₀ + m) = blockPos i₀ + ∑ t ∈ Finset.range m, blockLen (i₀ + t) := fun i₀ m ↦ by
    simp [blockPos, Finset.sum_range_add]
  have hcnt_blocks : ∀ i₀ m : ℕ,
      (cycFactor w hw (blockPos i₀) (∑ t ∈ Finset.range m, blockLen (i₀ + t))).count letA = m := by
    intro i₀ m; induction m with
    | zero => simp [cycFactor]
    | succ m ih => rw [Finset.sum_range_succ, count_cycFactor_add, ih, ← hpos_add, hcnt_one]
  rw [hasSmallVariationList_iff]
  refine ⟨by simpa using hns, fun s i₀ j₀ ↦ ?_⟩
  have hsum_eq : ∀ p : ℕ,
      cyclicBlockSum (ns.map Int.ofNat) p s =
        ((∑ t ∈ Finset.range (s + 1), ns[(p + t) % ns.length]'(Nat.mod_lt _ hr) : ℕ) : ℤ) := by
    intro p; rw [cyclicBlockSum_of_ne_nil (by simpa using hns)]; push_cast
    exact Finset.sum_congr rfl fun t _ ↦ by simp
  have hbound : ∀ p q : ℕ,
      (∑ t ∈ Finset.range (s + 1), ns[(p + t) % ns.length]'(Nat.mod_lt _ hr)) ≤
      (∑ t ∈ Finset.range (s + 1), ns[(q + t) % ns.length]'(Nat.mod_lt _ hr)) + 1 := by
    intro p q; by_contra hgt
    set Sp := ∑ t ∈ Finset.range (s + 1), ns[(p + t) % ns.length]'(Nat.mod_lt _ hr)
    set Sq := ∑ t ∈ Finset.range (s + 1), ns[(q + t) % ns.length]'(Nat.mod_lt _ hr)
    have hLp : ∑ t ∈ Finset.range (s + 1), blockLen (p + t) = Sp + (s + 1) := by
      simp only [blockLen, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
        mul_one, Sp]
    have hLq : ∑ t ∈ Finset.range (s + 1), blockLen (q + t) = Sq + (s + 1) := by
      simp only [blockLen, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
        mul_one, Sq]
    set L := Sq + s + 2
    have hf1 : (cycFactor w hw (blockPos q) L).count letA = s + 2 := by
      rw [show L = (∑ t ∈ Finset.range (s + 1), blockLen (q + t)) + 1 by omega,
        count_cycFactor_succ_right, hcnt_blocks q (s + 1), ← hpos_add, hray_start]; simp
    have hf2_full : (cycFactor w hw (blockPos p + 1) (Sp + s)).count letA = s := by
      have h1 := hcnt_blocks p (s + 1)
      rw [hLp, show Sp + (s + 1) = (Sp + s) + 1 by omega, count_cycFactor_succ_left,
        hray_start p] at h1
      simp only [↓reduceIte] at h1; omega
    have hf2 : (cycFactor w hw (blockPos p + 1) L).count letA ≤ s :=
      le_trans (count_cycFactor_le_of_le w hw letA (blockPos p + 1) (by omega)) (le_of_eq hf2_full)
    have hbal_pq : (cycFactor w hw (blockPos q) L).count letA ≤
        (cycFactor w hw (blockPos p + 1) L).count letA + 1 := hbal (blockPos q) (blockPos p + 1) L
    omega
  rw [hsum_eq i₀.1, hsum_eq j₀.1, abs_le]
  have h1 := hbound i₀.1 j₀.1; have h2 := hbound j₀.1 i₀.1; omega

private theorem posSmallVarWord_flatten_replicate (d : ℕ) (u : List ℕ) :
    posSmallVarWord (List.replicate d u).flatten =
      (List.replicate d (posSmallVarWord u)).flatten := by
  induction d with
  | zero => simp [posSmallVarWord_def]
  | succ d ih =>
    rw [List.replicate_succ, List.flatten_cons, posSmallVarWord_append, ih,
      List.replicate_succ, List.flatten_cons]

private theorem isPrimitive_of_isPrimitive_posSmallVarWord {ns : List ℕ}
    (hprim : (posSmallVarWord ns).IsPrimitive) : (ns.map Int.ofNat).IsPrimitive := by
  rw [isPrimitive_map_of_injective (fun _ _ h ↦ Int.ofNat.inj h), isPrimitive_iff_not_concat_pow]
  rw [isPrimitive_iff_not_concat_pow] at hprim
  refine ⟨fun h ↦ hprim.1 (by simp [h, posSmallVarWord_def]), fun u d hd hflat ↦ ?_⟩
  apply hprim.2 (posSmallVarWord u) d hd
  rw [← posSmallVarWord_flatten_replicate, hflat]

private theorem exists_renaming_isRotated_of_pos {w : List Letter}
    (hprim : w.IsPrimitive) (hnl : IsNonLinkingWord w)
    (hpos : ∀ x ∈ w, x = letA ∨ x = letB) :
    ∃ σ : GenRenaming,
      (w.map σ ~r [letA]) ∨
      (∃ ns : List ℕ, (∀ n ∈ ns, 1 ≤ n) ∧
        ((ns.map Int.ofNat : List ℤ) : Cycle ℤ) ∈ NecklaceN ∧
        w.map σ ~r posSmallVarWord ns) := by
  by_cases hB : letB ∈ w
  · by_cases hA : letA ∈ w
    · have haux : ∀ (u : List Letter), u.IsPrimitive → (hu_nl : IsNonLinkingWord u) →
          (∀ x ∈ u, x = letA ∨ x = letB) → letA ∈ u →
          (∀ i : ℕ, ¬ (forwardRay u hu_nl.isCycReduced.ne_nil i = letA ∧
            forwardRay u hu_nl.isCycReduced.ne_nil (i + 1) = letA)) →
          ∃ ns : List ℕ, (∀ n ∈ ns, 1 ≤ n) ∧
            ((ns.map Int.ofNat : List ℤ) : Cycle ℤ) ∈ NecklaceN ∧ u ~r posSmallVarWord ns := by
        intro u hu_prim hu_nl hu_pos huA hu_noAA
        rw [List.mem_iff_getElem] at huA; obtain ⟨idx, hidx, hgetA⟩ := huA
        set u' := u.rotate idx
        have hu'_prim : u'.IsPrimitive := (isPrimitive_rotate idx).mpr hu_prim
        have hu'_nl : IsNonLinkingWord u' := (isNonLinkingWord_rotate u idx).mpr hu_nl
        have hu'_pos : ∀ x ∈ u', x = letA ∨ x = letB := fun x hx ↦ hu_pos x (List.mem_rotate.mp hx)
        have hu'_ne : u' ≠ [] := hu'_nl.isCycReduced.ne_nil
        have hu'_0 : u'[0]'(List.length_pos_of_ne_nil hu'_ne) = letA := by
          simp only [u', List.getElem_rotate, zero_add, Nat.mod_eq_of_lt hidx, hgetA]
        have hu'_noAA_ray : ∀ i : ℕ, ¬ (forwardRay u' hu'_ne i = letA ∧
            forwardRay u' hu'_ne (i + 1) = letA) := fun i ⟨h1, h2⟩ ↦ by
          rw [forwardRay_rotate u hu_nl.isCycReduced.ne_nil] at h1 h2
          exact hu_noAA (i + idx) ⟨h1, by simpa [add_right_comm] using h2⟩
        have hu'_last : u'.getLast hu'_ne = letB := by
          have hpos_len : 0 < u'.length := List.length_pos_of_ne_nil hu'_ne
          rw [List.getLast_eq_getElem]
          have hneA : u'[u'.length - 1]'(by omega) ≠ letA := fun hA_last ↦
            hu'_noAA_ray (u'.length - 1) ⟨by
              simp only [forwardRay_apply, Nat.mod_eq_of_lt (by omega : u'.length - 1 < u'.length)]
              exact hA_last, by
              simp only [forwardRay_apply, show u'.length - 1 + 1 = u'.length by omega,
                Nat.mod_self]
              exact hu'_0⟩
          exact (hu'_pos _ (List.getElem_mem _)).resolve_left hneA
        have hu'_noAA_adj : ∀ k : ℕ, (hk : k + 1 < u'.length) →
            ¬ (u'[k]'(by omega) = letA ∧ u'[k + 1]'hk = letA) := fun k hk ⟨h1, h2⟩ ↦
          hu'_noAA_ray k ⟨by
              simp only [forwardRay_apply, Nat.mod_eq_of_lt (by omega : k < u'.length)]
              exact h1,
            by simp only [forwardRay_apply, Nat.mod_eq_of_lt hk]; exact h2⟩
        obtain ⟨ns, hns_pos, hns_eq⟩ := exists_posSmallVarWord_of_list u'.length u' le_rfl
          hu'_pos hu'_ne hu'_0 hu'_last hu'_noAA_adj
        have hns_ne : ns ≠ [] := fun h ↦ by
          subst h; simp only [posSmallVarWord_def, List.flatMap_nil] at hns_eq; exact hu'_ne hns_eq
        have hbal : ∀ i j s : ℕ,
            (cycFactor (posSmallVarWord ns) (hns_eq ▸ hu'_ne) i s).count letA ≤
            (cycFactor (posSmallVarWord ns) (hns_eq ▸ hu'_ne) j s).count letA + 1 := fun i j s ↦ by
          have := isBalanced_a_of_isNonLinkingWord_pos hu'_nl hu'_pos i j s
          simpa only [hns_eq] using this
        have hsv := hasSmallVariationList_of_balanced_posSmallVarWord hns_ne (hns_eq ▸ hu'_ne) hbal
        have hprim_ns := isPrimitive_of_isPrimitive_posSmallVarWord (hns_eq ▸ hu'_prim)
        have hmemN : ((ns.map Int.ofNat : List ℤ) : Cycle ℤ) ∈ NecklaceN := by
          rw [mem_necklaceN_iff, hasSmallVariation_ofList, isPrimitiveNecklace_ofList]
          refine ⟨hsv, hprim_ns, Or.inl fun x hx ↦ ?_⟩
          rw [Cycle.mem_coe_iff, List.mem_map] at hx
          rcases hx with ⟨n, hn, rfl⟩
          change (0 : ℤ) < (n : ℤ); have := hns_pos n hn; omega
        exact ⟨ns, hns_pos, hmemN, ⟨idx, hns_eq⟩⟩
      by_cases hAA : ∃ i : ℕ, forwardRay w hnl.isCycReduced.ne_nil i = letA ∧
          forwardRay w hnl.isCycReduced.ne_nil (i + 1) = letA
      · obtain ⟨i0, hi0, hi1⟩ := hAA
        have hnoBB : ∀ j : ℕ, ¬ (forwardRay w hnl.isCycReduced.ne_nil j = letB ∧
            forwardRay w hnl.isCycReduced.ne_nil (j + 1) = letB) := fun j ⟨hj0, hj1⟩ ↦
          no_apa_and_bpb hnl hpos j i0 0 hj0 (by simpa using hj1) hi0 (by simpa using hi1)
            (fun k hk ↦ absurd hk (Nat.not_lt_zero _))
        have hprim' : (w.map renSwapAB).IsPrimitive := (renSwapAB.isPrimitive_map w).mpr hprim
        have hnl' : IsNonLinkingWord (w.map renSwapAB) :=
          (renSwapAB.isNonLinkingWord_map w).mpr hnl
        have hpos' : ∀ x ∈ w.map renSwapAB, x = letA ∨ x = letB := fun x hx ↦ by
          rw [List.mem_map] at hx; rcases hx with ⟨y, hy, rfl⟩
          rcases hpos y hy with rfl | rfl
          · exact Or.inr renSwapAB_letA
          · exact Or.inl renSwapAB_letB
        have hA' : letA ∈ w.map renSwapAB := List.mem_map.mpr ⟨letB, hB, renSwapAB_letB⟩
        have hnoAA' : ∀ j : ℕ, ¬ (forwardRay (w.map renSwapAB) hnl'.isCycReduced.ne_nil j = letA ∧
            forwardRay (w.map renSwapAB) hnl'.isCycReduced.ne_nil (j + 1) = letA) := by
          intro j ⟨hj0, hj1⟩
          have hfw : ∀ k, forwardRay (w.map renSwapAB) hnl'.isCycReduced.ne_nil k =
              renSwapAB (forwardRay w hnl.isCycReduced.ne_nil k) := fun k ↦ by
            simp only [forwardRay_apply, List.length_map, List.getElem_map]
          rw [hfw j] at hj0; rw [hfw (j + 1)] at hj1
          exact hnoBB j ⟨renSwapAB.bijective.1 (hj0.trans renSwapAB_letB.symm),
            renSwapAB.bijective.1 (hj1.trans renSwapAB_letB.symm)⟩
        obtain ⟨ns, hns_pos, hmemN, hrot⟩ := haux (w.map renSwapAB) hprim' hnl' hpos' hA' hnoAA'
        exact ⟨renSwapAB, Or.inr ⟨ns, hns_pos, hmemN, hrot⟩⟩
      · push Not at hAA
        obtain ⟨ns, hns_pos, hmemN, hrot⟩ :=
          haux w hprim hnl hpos hA (fun i ⟨h1, h2⟩ ↦ hAA i h1 h2)
        have hid : w.map renId = w := by
          conv_rhs => rw [← List.map_id w]
          exact List.map_congr_left fun x _ ↦ renId_apply x
        exact ⟨renId, Or.inr ⟨ns, hns_pos, hmemN, by rwa [hid]⟩⟩
    · have hwB : w = [letB] :=
        eq_singleton_of_isPrimitive_of_forall_eq hprim fun x hx ↦
          (hpos x hx).resolve_left (fun h ↦ hA (h ▸ hx))
      exact ⟨renSwapAB, Or.inl (by rw [hwB]; simp [renSwapAB_letB])⟩
  · have hwA : w = [letA] :=
      eq_singleton_of_isPrimitive_of_forall_eq hprim fun x hx ↦
        (hpos x hx).resolve_right (fun h ↦ hB (h ▸ hx))
    exact ⟨renId, Or.inl (by rw [hwA]; simp)⟩

/-! ## 2. Main Combinatorial Buser–Semmler Classification Theorems -/

/-- Forward direction of combinatorial Buser–Semmler (Theorem 6.2): every primitive, cyclically
reduced, non-linking word `w` is, after some `GenRenaming` `σ` and cyclic rotation, equal to
`[letA]`, `[letA, letB, letAInv, letBInv]`, or `posSmallVarWord ns` for some `ns : List ℕ` with all
entries `≥ 1` and `((ns.map Int.ofNat : List ℤ) : Cycle ℤ) ∈ NecklaceN`. -/
theorem exists_renaming_isRotated_of_isNonLinkingWord {w : List Letter}
    (hprim : w.IsPrimitive) (hnl : IsNonLinkingWord w) :
    ∃ σ : GenRenaming,
      (w.map σ ~r [letA]) ∨
      (w.map σ ~r [letA, letB, letAInv, letBInv]) ∨
      (∃ ns : List ℕ, (∀ n ∈ ns, 1 ≤ n) ∧
        ((ns.map Int.ofNat : List ℤ) : Cycle ℤ) ∈ NecklaceN ∧
        w.map σ ~r posSmallVarWord ns) := by
  obtain ⟨σ₁, hcomm | hpos⟩ := dichotomy_pos_or_commutator hprim hnl
  · exact ⟨σ₁, Or.inr (Or.inl hcomm)⟩
  · have hprim₁ : (w.map σ₁).IsPrimitive := (σ₁.isPrimitive_map w).mpr hprim
    have hnl₁ : IsNonLinkingWord (w.map σ₁) := (σ₁.isNonLinkingWord_map w).mpr hnl
    obtain ⟨σ₂, hres⟩ := exists_renaming_isRotated_of_pos hprim₁ hnl₁ hpos
    refine ⟨renComp σ₂ σ₁, ?_⟩
    have hmap : w.map (renComp σ₂ σ₁) = (w.map σ₁).map σ₂ := by
      rw [List.map_map]; exact List.map_congr_left fun x _ ↦ renComp_apply σ₂ σ₁ x
    rw [hmap]
    rcases hres with h1 | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inr h3)

/-- Bidirectional combinatorial Buser–Semmler classification (Theorem 6.2): a word `w` over
`{a, b, a⁻¹, b⁻¹}` is primitive and non-linking if and only if, after some `D_4` generator renaming
and cyclic rotation, it equals `[letA]`, `[letA, letB, letAInv, letBInv]`, or `posSmallVarWord ns`
for a list `ns` of positive integers representing a necklace in `NecklaceN`. -/
theorem isPrimitive_and_isNonLinkingWord_iff {w : List Letter} :
    w.IsPrimitive ∧ IsNonLinkingWord w ↔
      ∃ σ : GenRenaming,
        (w.map σ ~r [letA]) ∨
        (w.map σ ~r [letA, letB, letAInv, letBInv]) ∨
        (∃ ns : List ℕ, (∀ n ∈ ns, 1 ≤ n) ∧
          ((ns.map Int.ofNat : List ℤ) : Cycle ℤ) ∈ NecklaceN ∧
          w.map σ ~r posSmallVarWord ns) := by
  constructor
  · rintro ⟨hprim, hnl⟩
    exact exists_renaming_isRotated_of_isNonLinkingWord hprim hnl
  · rintro ⟨σ, h1 | h2 | ⟨ns, hpos, hmem, hrot⟩⟩
    · obtain ⟨hp, _, hn⟩ := isNonLinkingWord_singleton_letA
      exact ⟨(σ.isPrimitive_map w).mp ((isPrimitive_of_isRotated h1).mpr hp),
        (σ.isNonLinkingWord_map w).mp ((isNonLinkingWord_of_isRotated h1).mpr hn)⟩
    · obtain ⟨hp, _, hn⟩ := isNonLinkingWord_commutator
      exact ⟨(σ.isPrimitive_map w).mp ((isPrimitive_of_isRotated h2).mpr hp),
        (σ.isNonLinkingWord_map w).mp ((isNonLinkingWord_of_isRotated h2).mpr hn)⟩
    · obtain ⟨hp, _, hn⟩ := isNonLinkingWord_posSmallVarWord hpos hmem
      exact ⟨(σ.isPrimitive_map w).mp ((isPrimitive_of_isRotated hrot).mpr hp),
        (σ.isNonLinkingWord_map w).mp ((isNonLinkingWord_of_isRotated hrot).mpr hn)⟩

end

end Papers.arxiv_2501_15550
