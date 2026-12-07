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

public import Papers.arxiv_2510_16454.ComplexityBounds

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Online Updating of the Substring Count Array and Pullback Distances

This module formalizes Section 4 (up to Lemma 4) of Kucherov and Nekrich (`arXiv:2510.16454`):
* Lemma 2 (`lem1`): how $c_{wx}[k]$ updates from $c_w[k]$ relative to $\alpha(wx)$.
* Lemma 3 (`lem2`): $\alpha_{i+1} \le \alpha_i + 1$, the trichotomy
  $\alpha_{i+1} \le L_i + 1 \lor \alpha_{i+1} = R_i + 1$, and exact evolution of the borders
  $(L_i, R_i)$.
* Algorithm `update` (`updateTruncated`): correctness of maintaining the truncated array
  $c[1..R_i]$ online.
* Lemma 4 (`lem:rollbacks`): $\sum \{ \alpha_{i-1} - \alpha_i \mid \alpha_i \le \alpha_{i-1} \}
  \le n$.

## Main definitions

* `Papers.«arxiv-2510.16454».updateStep`: one step of Algorithm `update` on the truncated count
  array `c[1..R]`.
* `Papers.«arxiv-2510.16454».runUpdate`: online execution of Algorithm `update` over a word.
* `Papers.«arxiv-2510.16454».pullbackSet`: the set of pullback indices
  $\{ i \in [2..n] \mid \alpha_i \le \alpha_{i-1} \}$.

## Main results

* `Papers.«arxiv-2510.16454».lemma2_append_substrCount`: Lemma 2.
* `Papers.«arxiv-2510.16454».lemma3_alpha_append`: Lemma 3 (i)–(ii).
* `Papers.«arxiv-2510.16454».lemma3_border_evolution`: exact update rules for $(L, R)$.
* `Papers.«arxiv-2510.16454».runUpdate_correct`: correctness of Algorithm `update`.
* `Papers.«arxiv-2510.16454».lemma4_sum_pullback_distances`: Lemma 4.

## References

* G. Kucherov and Y. Nekrich, *Online computation of normalized substring complexity*,
  arXiv:2510.16454 (2025).
-/

namespace Papers.arxiv_2510_16454

public section

variable {α : Type*}

private lemma take_pred_append_singleton (w : List α) (a : α) :
    (w ++ [a]).take ((w ++ [a]).length - 1) = w := by
  simp

/-- **Lemma 2 (`lem1`)**: Appending a letter `a` to `w` leaves $c_w[k]$ unchanged for
$1 \le k < \alpha(wa)$ and increments $c_w[k]$ by $1$ for $\alpha(wa) \le k \le |w| + 1$. -/
theorem lemma2_append_substrCount [DecidableEq α] (w : List α) (a : α) :
    (∀ k, 1 ≤ k → k < alpha (w ++ [a]) → substrCount (w ++ [a]) k = substrCount w k) ∧
    (∀ k, alpha (w ++ [a]) ≤ k → k ≤ w.length + 1 →
      substrCount (w ++ [a]) k = substrCount w k + 1) := by
  have hlen : (w ++ [a]).length = w.length + 1 := by simp
  have hw1 : 1 ≤ (w ++ [a]).length := by omega
  have htake : (w ++ [a]).take ((w ++ [a]).length - 1) = w := take_pred_append_singleton w a
  constructor
  · intro k hk1 hka
    have hkl : k ≤ w.length + 1 := le_trans (le_of_lt hka) (by rw [← hlen]; exact alpha_le_length _)
    have hmem : (w ++ [a]).drop (w.length + 1 - k) ∈ substrSet w k := by
      have h := mem_substrSet_take_pred_of_lt_alpha hka
      rwa [htake, hlen] at h
    rw [substrCount_eq_card, substrCount_eq_card]
    rw [substrSet_append_eq w a hkl, Finset.insert_eq_of_mem hmem]
  · intro k hak hkl
    have hnot : (w ++ [a]).drop (w.length + 1 - k) ∉ substrSet w k := by
      have h := suffix_notMem_take_pred_of_alpha_le hak (by omega) hw1
      rwa [htake, hlen] at h
    rw [substrCount_eq_card, substrCount_eq_card]
    rw [substrSet_append_eq w a hkl, Finset.card_insert_of_notMem hnot]

/-- **Lemma 3 (`lem2`)**: For any non-empty word `w` and letter `a`:
(i) $\alpha(wa) \le \alpha(w) + 1$;
(ii) either $\alpha(wa) \le L(w) + 1$ or $\alpha(wa) = R(w) + 1$. -/
theorem lemma3_alpha_append [DecidableEq α] (w : List α) (a : α) (hw : 1 ≤ w.length) :
    alpha (w ++ [a]) ≤ alpha w + 1 ∧
    (alpha (w ++ [a]) ≤ leftBorder w + 1 ∨ alpha (w ++ [a]) = rightBorder w + 1) := by
  have hpart1 : alpha (w ++ [a]) ≤ alpha w + 1 := by
    have ha1 : 1 ≤ alpha w := alpha_pos hw
    have ha_le : alpha w ≤ w.length := alpha_le_length w
    apply alpha_le_of_notMem (by omega) (by simp; omega)
    rw [take_pred_append_singleton]
    intro hmem
    rcases mem_substrSet_iff.mp hmem with ⟨i, hi, hsub⟩
    apply alpha_suffix_notMem hw
    refine mem_substrSet_iff.mpr ⟨i, ?_, ?_⟩
    · rw [List.length_take]; omega
    · rw [substrAt_take_eq (by omega)]
      apply List.ext_getElem
      · rw [length_substrAt (by omega), List.length_drop]; omega
      · intro j hj₁ hj₂
        rw [length_substrAt (by omega)] at hj₁
        rw [substrAt_getElem hj₁ (by omega), List.getElem_drop]
        have hv : (substrAt w i (alpha w + 1))[j]'(by rw [length_substrAt hi]; omega) =
            ((w ++ [a]).drop ((w ++ [a]).length - (alpha w + 1)))[j]'(by
              rw [List.length_drop, List.length_append, List.length_singleton]; omega) := by
          simp only [hsub]
        rw [substrAt_getElem (by omega) hi, List.getElem_drop,
          List.getElem_append_left (by simp; omega)] at hv
        convert hv using 2
        simp
  refine ⟨hpart1, ?_⟩
  by_contra hneither
  push Not at hneither
  rcases hneither with ⟨hgtL, hneR⟩
  have hleR : alpha (w ++ [a]) ≤ rightBorder w := by
    have : alpha w ≤ rightBorder w := le_max_left _ _
    omega
  set k := alpha (w ++ [a]) - 1
  have hk_ge_L : leftBorder w + 1 ≤ k := by omega
  have hk_lt_R : k < rightBorder w := by omega
  have hL1 : 1 ≤ leftBorder w := leftBorder_pos hw
  have hRn : rightBorder w ≤ w.length := rightBorder_le_length w
  obtain ⟨_, h2_w, _, _, _, _⟩ := theorem1_substrCount_shape w hw
  obtain ⟨h2a, h2b⟩ := lemma2_append_substrCount w a
  have hc_prev : substrCount (w ++ [a]) (k - 1) = substrCount w (k - 1) :=
    h2a (k - 1) (by omega) (by omega)
  have hc_k : substrCount (w ++ [a]) k = substrCount w k :=
    h2a k (by omega) (by omega)
  have hc_next : substrCount (w ++ [a]) (k + 1) = substrCount w (k + 1) + 1 :=
    h2b (k + 1) (by omega) (by omega)
  have heq1 : substrCount w (k - 1) = substrCount w k := by
    have h := h2_w (k - 1) (by omega) (by omega)
    have hadd : k - 1 + 1 = k := by omega
    rwa [hadd] at h
  have heq2 : substrCount w k = substrCount w (k + 1) :=
    h2_w k (by omega) hk_lt_R
  -- Now in w ++ [a]: c[k - 1] = c[k] < c[k + 1], contradicting Theorem 1 for w ++ [a]!
  have hw' : 1 ≤ (w ++ [a]).length := by simp
  obtain ⟨h1', h2', h3', _, _, _⟩ := theorem1_substrCount_shape (w ++ [a]) hw'
  by_cases hkmL : k - 1 < leftBorder (w ++ [a])
  · have := h1' (k - 1) (by omega) hkmL
    have hadd : k - 1 + 1 = k := by omega
    rw [hadd] at this
    omega
  · by_cases hkR' : k < rightBorder (w ++ [a])
    · have := h2' k (by omega) hkR'
      omega
    · have := h3' k (by omega) (by simp; omega)
      omega

/-- Exact evolution of the interval borders $(L, R)$ when appending a letter `a` to a non-empty
word `w` (Section 4, line 212). -/
theorem lemma3_border_evolution [DecidableEq α] (w : List α) (a : α) (hw : 1 ≤ w.length) :
    (alpha (w ++ [a]) = rightBorder w + 1 →
      leftBorder (w ++ [a]) = leftBorder w ∧ rightBorder (w ++ [a]) = rightBorder w + 1) ∧
    (alpha (w ++ [a]) = leftBorder w + 1 → leftBorder w < rightBorder w →
      leftBorder (w ++ [a]) = leftBorder w + 1 ∧ rightBorder (w ++ [a]) = rightBorder w) ∧
    (alpha (w ++ [a]) ≤ leftBorder w →
      leftBorder (w ++ [a]) = leftBorder w ∧ rightBorder (w ++ [a]) = rightBorder w) := by
  have hw' : 1 ≤ (w ++ [a]).length := by simp
  have hL1 : 1 ≤ leftBorder w := leftBorder_pos hw
  have hLR : leftBorder w ≤ rightBorder w := leftBorder_le_rightBorder w
  have hRn : rightBorder w ≤ w.length := rightBorder_le_length w
  obtain ⟨h1, h2, h3, _, _, _⟩ := theorem1_substrCount_shape w hw
  obtain ⟨h1', h2', h3', _, _, _⟩ := theorem1_substrCount_shape (w ++ [a]) hw'
  obtain ⟨h2a, h2b⟩ := lemma2_append_substrCount w a
  -- Uniquely characterize R(w') via monotonicity up to R and strict decrease after R.
  have hR_unique : ∀ r, 1 ≤ r → r ≤ (w ++ [a]).length →
      (∀ j, 1 ≤ j → j < r → substrCount (w ++ [a]) j ≤ substrCount (w ++ [a]) (j + 1)) →
      (r < (w ++ [a]).length → substrCount (w ++ [a]) (r + 1) < substrCount (w ++ [a]) r) →
      rightBorder (w ++ [a]) = r := by
    intro r hr1 hrn hle hdec
    have hR'n : rightBorder (w ++ [a]) ≤ (w ++ [a]).length := rightBorder_le_length _
    by_contra hne
    by_cases hlt : rightBorder (w ++ [a]) < r
    · have hdec' := h3' (rightBorder (w ++ [a])) le_rfl (by omega)
      have hle' := hle (rightBorder (w ++ [a])) (rightBorder_pos hw') hlt
      omega
    · have hgt : r < rightBorder (w ++ [a]) := by omega
      have hdec' := hdec (by omega)
      by_cases hrL : r < leftBorder (w ++ [a])
      · have := h1' r hr1 hrL; omega
      · have := h2' r (by omega) hgt; omega
  have hL_unique : ∀ l, 1 ≤ l → l ≤ rightBorder (w ++ [a]) →
      (∀ j, 1 ≤ j → j < l → substrCount (w ++ [a]) j < substrCount (w ++ [a]) (j + 1)) →
      (l < rightBorder (w ++ [a]) → substrCount (w ++ [a]) l = substrCount (w ++ [a]) (l + 1)) →
      leftBorder (w ++ [a]) = l := by
    intro l hl1 hlR hinc hflat
    have hL'R' : leftBorder (w ++ [a]) ≤ rightBorder (w ++ [a]) := leftBorder_le_rightBorder _
    by_contra hne
    by_cases hlt : leftBorder (w ++ [a]) < l
    · have hf := h2' (leftBorder (w ++ [a])) le_rfl (by omega)
      have hi := hinc (leftBorder (w ++ [a])) (leftBorder_pos hw') hlt
      omega
    · have hgt : l < leftBorder (w ++ [a]) := by omega
      have hi := h1' l hl1 hgt
      have hf := hflat (by omega)
      omega
  refine ⟨?_, ?_, ?_⟩
  · intro haR
    have hR' : rightBorder (w ++ [a]) = rightBorder w + 1 := by
      apply hR_unique (rightBorder w + 1) (by omega) (by simp; omega)
      · intro j hj1 hjR
        by_cases hjlt : j < rightBorder w
        · rw [h2a j hj1 (by omega), h2a (j + 1) (by omega) (by omega)]
          by_cases hjL : j < leftBorder w
          · exact le_of_lt (h1 j hj1 hjL)
          · exact le_of_eq (h2 j (by omega) hjlt)
        · have hjeq : j = rightBorder w := by omega
          subst hjeq
          rw [h2a (rightBorder w) hj1 (by omega),
            h2b (rightBorder w + 1) (by omega) (by omega)]
          by_cases hRn' : rightBorder w < w.length
          · have := h3 (rightBorder w) le_rfl hRn'; omega
          · have hR_eq_n : rightBorder w = w.length := by omega
            rw [hR_eq_n, substrCount_length, substrCount_of_gt (by omega)]
      · intro hlt
        rw [h2b (rightBorder w + 1) (by omega) (by omega),
          h2b (rightBorder w + 2) (by omega) (by simp at hlt; omega)]
        by_cases hlt_n : rightBorder w + 1 < w.length
        · have hdec := h3 (rightBorder w + 1) (by omega) hlt_n
          rw [show rightBorder w + 1 + 1 = rightBorder w + 2 by omega] at hdec
          omega
        · have hR_eq : rightBorder w + 1 = w.length := by simp at hlt; omega
          rw [hR_eq, show rightBorder w + 2 = w.length + 1 by omega]
          rw [substrCount_length, substrCount_of_gt (by omega)]
          omega
    refine ⟨?_, hR'⟩
    apply hL_unique (leftBorder w) hL1 (by omega)
    · intro j hj1 hjL
      rw [h2a j hj1 (by omega), h2a (j + 1) (by omega) (by omega)]
      exact h1 j hj1 hjL
    · intro _
      by_cases hLR' : leftBorder w < rightBorder w
      · rw [h2a (leftBorder w) hL1 (by omega), h2a (leftBorder w + 1) (by omega) (by omega)]
        exact h2 (leftBorder w) le_rfl hLR'
      · have hLeq : leftBorder w = rightBorder w := by omega
        rw [hLeq, h2a (rightBorder w) (by omega) (by omega),
          h2b (rightBorder w + 1) (by omega) (by omega)]
        by_cases hRn' : rightBorder w < w.length
        · have := h3 (rightBorder w) le_rfl hRn'; omega
        · have hR_eq_n : rightBorder w = w.length := by omega
          rw [hR_eq_n, substrCount_length, substrCount_of_gt (by omega)]
  · intro haL hLR_lt
    have hR' : rightBorder (w ++ [a]) = rightBorder w := by
      apply hR_unique (rightBorder w) (by omega) (by simp; omega)
      · intro j hj1 hjR
        by_cases hjlt : j + 1 < leftBorder w + 1
        · rw [h2a j hj1 (by omega), h2a (j + 1) (by omega) (by omega)]
          exact le_of_lt (h1 j hj1 (by omega))
        · by_cases hjeq : j = leftBorder w
          · subst hjeq
            rw [h2a (leftBorder w) hj1 (by omega), h2b (leftBorder w + 1) (by omega) (by omega)]
            have := h2 (leftBorder w) le_rfl hLR_lt; omega
          · rw [h2b j (by omega) (by omega), h2b (j + 1) (by omega) (by omega)]
            have := h2 j (by omega) hjR; omega
      · intro _
        rw [h2b (rightBorder w) (by omega) (by omega),
          h2b (rightBorder w + 1) (by omega) (by omega)]
        by_cases hRn' : rightBorder w < w.length
        · have := h3 (rightBorder w) le_rfl hRn'; omega
        · have hR_eq_n : rightBorder w = w.length := by omega
          rw [hR_eq_n, substrCount_length, substrCount_of_gt (by omega)]
          omega
    refine ⟨?_, hR'⟩
    apply hL_unique (leftBorder w + 1) (by omega) (by omega)
    · intro j hj1 hjL
      by_cases hjlt : j < leftBorder w
      · rw [h2a j hj1 (by omega), h2a (j + 1) (by omega) (by omega)]
        exact h1 j hj1 hjlt
      · have hjeq : j = leftBorder w := by omega
        subst hjeq
        rw [h2a (leftBorder w) hj1 (by omega), h2b (leftBorder w + 1) (by omega) (by omega)]
        have := h2 (leftBorder w) le_rfl hLR_lt; omega
    · intro hlt
      rw [h2b (leftBorder w + 1) (by omega) (by omega),
        h2b (leftBorder w + 2) (by omega) (by omega)]
      have heq := h2 (leftBorder w + 1) (by omega) (by omega)
      rw [show leftBorder w + 1 + 1 = leftBorder w + 2 by omega] at heq
      omega
  · intro haL
    have hR' : rightBorder (w ++ [a]) = rightBorder w := by
      apply hR_unique (rightBorder w) (by omega) (by simp; omega)
      · intro j hj1 hjR
        by_cases hja : j + 1 < alpha (w ++ [a])
        · rw [h2a j hj1 (by omega), h2a (j + 1) (by omega) (by omega)]
          exact le_of_lt (h1 j hj1 (by omega))
        · by_cases hja2 : j < alpha (w ++ [a])
          · rw [h2a j hj1 hja2, h2b (j + 1) (by omega) (by omega)]
            have := h1 j hj1 (by omega); omega
          · rw [h2b j (by omega) (by omega), h2b (j + 1) (by omega) (by omega)]
            by_cases hjL : j < leftBorder w
            · have := h1 j hj1 hjL; omega
            · have := h2 j (by omega) hjR; omega
      · intro _
        rw [h2b (rightBorder w) (by omega) (by omega),
          h2b (rightBorder w + 1) (by omega) (by omega)]
        by_cases hRn' : rightBorder w < w.length
        · have := h3 (rightBorder w) le_rfl hRn'; omega
        · have hR_eq_n : rightBorder w = w.length := by omega
          rw [hR_eq_n, substrCount_length, substrCount_of_gt (by omega)]
          omega
    refine ⟨?_, hR'⟩
    apply hL_unique (leftBorder w) hL1 (by omega)
    · intro j hj1 hjL
      by_cases hja : j + 1 < alpha (w ++ [a])
      · rw [h2a j hj1 (by omega), h2a (j + 1) (by omega) (by omega)]
        exact h1 j hj1 hjL
      · by_cases hja2 : j < alpha (w ++ [a])
        · rw [h2a j hj1 hja2, h2b (j + 1) (by omega) (by omega)]
          have := h1 j hj1 hjL; omega
        · rw [h2b j (by omega) (by omega), h2b (j + 1) (by omega) (by omega)]
          have := h1 j hj1 hjL; omega
    · intro hlt
      rw [h2b (leftBorder w) (by omega) (by omega),
        h2b (leftBorder w + 1) (by omega) (by omega)]
      have := h2 (leftBorder w) le_rfl (by omega); omega

/-! ### Algorithm `update` (`updateStep` / `runUpdate`) -/

/-- One step of Algorithm `update` (Section 4, lines 221–228) on the truncated count array
`c[1..R]` (represented 0-indexed as `c : List ℕ` of length `R`, with `c[k - 1] = c_w[k]`). -/
@[expose] def updateStep (c : List ℕ) (alphaNext : ℕ) : List ℕ :=
  if alphaNext = c.length + 1 then
    c ++ [c.getLastD 0]
  else
    c.mapIdx (fun idx v => if alphaNext ≤ idx + 1 then v + 1 else v)

/-- Execute Algorithm `update` online over `w`, returning the truncated array `c[1..R]` for `w`
(or `[]` if `w` is empty). -/
@[expose] def runUpdate [DecidableEq α] (w : List α) : List ℕ :=
  match w with
  | [] => []
  | a :: rest =>
    (List.range' 1 rest.length).foldl
      (fun c i => updateStep c (prefixAlpha (a :: rest) (i + 1))) [1]

private lemma take_succ_eq_append {w : List α} {i : ℕ} (hi : i < w.length) :
    w.take (i + 1) = w.take i ++ [w[i]'hi] := by
  rw [List.take_succ_eq_append_getElem hi]

private lemma getLastD_eq_getElem_sub_one (l : List ℕ) (hl : 1 ≤ l.length) :
    l.getLastD 0 = l[l.length - 1]'(by omega) := by
  induction l with
  | nil => simp at hl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      simpa using ih (by simp)

lemma updateStep_correct [DecidableEq α] (w : List α) (a : α) (hw : 1 ≤ w.length) (c : List ℕ)
    (hlen : c.length = rightBorder w)
    (hval : ∀ k (hk1 : 1 ≤ k) (hkR : k ≤ c.length), c[k - 1]'(by omega) = substrCount w k) :
    let c' := updateStep c (alpha (w ++ [a]))
    c'.length = rightBorder (w ++ [a]) ∧
    ∀ k (hk1 : 1 ≤ k) (hkR : k ≤ c'.length),
      c'[k - 1]'(by omega) = substrCount (w ++ [a]) k := by
  dsimp only
  have hR1 : 1 ≤ rightBorder w := rightBorder_pos hw
  have hRn : rightBorder w ≤ w.length := rightBorder_le_length w
  obtain ⟨h2a, h2b⟩ := lemma2_append_substrCount w a
  obtain ⟨_, h3ii⟩ := lemma3_alpha_append w a hw
  obtain ⟨hev1, hev2, hev3⟩ := lemma3_border_evolution w a hw
  suffices h : ∀ l : List ℕ, l = updateStep c (alpha (w ++ [a])) →
      l.length = rightBorder (w ++ [a]) ∧
      ∀ k (hk1 : 1 ≤ k) (hkR : k ≤ l.length),
        l[k - 1]'(by omega) = substrCount (w ++ [a]) k from
    h _ rfl
  intro l hl
  by_cases haR : alpha (w ++ [a]) = c.length + 1
  · have hdef : l = c ++ [c.getLastD 0] := by
      rw [hl]; simp [updateStep, haR]
    subst hdef
    have haR' : alpha (w ++ [a]) = rightBorder w + 1 := by omega
    have hR' : rightBorder (w ++ [a]) = rightBorder w + 1 := (hev1 haR').2
    refine ⟨by simp [hlen, hR'], ?_⟩
    intro k hk1 hkR
    rw [List.length_append, List.length_singleton] at hkR
    by_cases hklt : k ≤ c.length
    · rw [List.getElem_append_left (by omega), hval k hk1 hklt,
        h2a k hk1 (by omega)]
    · have hkeq : k = c.length + 1 := by omega
      subst hkeq
      rw [List.getElem_append_right (by omega)]
      simp only [Nat.add_sub_cancel, Nat.sub_self, List.getElem_singleton]
      have hlast : c.getLastD 0 = c[c.length - 1]'(by omega) :=
        getLastD_eq_getElem_sub_one c (by omega)
      rw [hlast, hval c.length (by omega) le_rfl, hlen]
      rw [h2b (rightBorder w + 1) (by omega) (by omega)]
      by_cases hlt_n : rightBorder w < w.length
      · obtain ⟨_, _, h3, _, _, _⟩ := theorem1_substrCount_shape w hw
        have := h3 (rightBorder w) le_rfl hlt_n
        omega
      · have hR_eq_n : rightBorder w = w.length := by omega
        rw [hR_eq_n, substrCount_length, substrCount_of_gt (by omega)]
  · have hdef : l = c.mapIdx (fun idx v => if alpha (w ++ [a]) ≤ idx + 1 then v + 1 else v) := by
      rw [hl]; simp [updateStep, haR]
    subst hdef
    have ha_le : alpha (w ++ [a]) ≤ leftBorder w + 1 := by
      rcases h3ii with h | h
      · exact h
      · omega
    have hR' : rightBorder (w ++ [a]) = rightBorder w := by
      by_cases haL : alpha (w ++ [a]) ≤ leftBorder w
      · exact (hev3 haL).2
      · have hLR_lt : leftBorder w < rightBorder w := by
          have hLR := leftBorder_le_rightBorder w
          omega
        exact (hev2 (by omega) hLR_lt).2
    refine ⟨by simp [hlen, hR'], ?_⟩
    intro k hk1 hkR
    rw [List.length_mapIdx] at hkR
    rw [List.getElem_mapIdx]
    have hsub : k - 1 + 1 = k := by omega
    rw [hsub, hval k hk1 hkR]
    split_ifs with hge
    · exact (h2b k hge (by omega)).symm
    · exact (h2a k hk1 (by omega)).symm

/-- Correctness of Algorithm `update` (`runUpdate`): for every non-empty word `w`, `runUpdate w`
has length $R(w)$ and stores $c_w[k]$ at 0-based index $k - 1$ for all $1 \le k \le R(w)$. -/
theorem runUpdate_correct [DecidableEq α] (w : List α) (hw : 1 ≤ w.length) :
    (runUpdate w).length = rightBorder w ∧
    ∀ k (hk1 : 1 ≤ k) (hkR : k ≤ (runUpdate w).length),
      (runUpdate w)[k - 1]'(by omega) = substrCount w k := by
  cases w with
  | nil => simp at hw
  | cons a rest =>
    have hinv : ∀ m (hm : m ≤ rest.length),
        let c := (List.range' 1 m).foldl
          (fun c i => updateStep c (prefixAlpha (a :: rest) (i + 1))) [1]
        c.length = rightBorder ((a :: rest).take (m + 1)) ∧
        ∀ k (hk1 : 1 ≤ k) (hkR : k ≤ c.length),
          c[k - 1]'(by omega) = substrCount ((a :: rest).take (m + 1)) k := by
      intro m
      induction m with
      | zero =>
        intro _
        dsimp only
        simp only [List.range'_zero, List.foldl_nil, List.take_succ_cons, List.take_zero]
        have hR1 : rightBorder [a] = 1 := by
          have h1 : 1 ≤ rightBorder [a] := rightBorder_pos (by simp)
          have h2 : rightBorder [a] ≤ ([a] : List α).length := rightBorder_le_length [a]
          simp at h2; omega
        refine ⟨by simp [hR1], ?_⟩
        intro k hk1 hkR
        simp only [List.length_singleton] at hkR
        have hkeq : k = 1 := by omega
        subst hkeq
        have hsc : substrCount [a] 1 = 1 := by
          simpa using substrCount_length [a]
        simp [hsc]
      | succ m ih =>
        intro hm
        dsimp only
        have hrange : List.range' 1 (m + 1) = List.range' 1 m ++ [1 + m] := by
          rw [List.range'_concat]; simp
        have hfold : (List.range' 1 (m + 1)).foldl
            (fun c i => updateStep c (prefixAlpha (a :: rest) (i + 1))) [1] =
            updateStep ((List.range' 1 m).foldl
              (fun c i => updateStep c (prefixAlpha (a :: rest) (i + 1))) [1])
              (prefixAlpha (a :: rest) (m + 1 + 1)) := by
          rw [hrange, List.foldl_append, List.foldl_cons, List.foldl_nil,
            show 1 + m + 1 = m + 1 + 1 by omega]
        obtain ⟨hlen, hval⟩ := ih (by omega)
        have htake_eq : (a :: rest).take (m + 1 + 1) =
            (a :: rest).take (m + 1) ++ [(a :: rest)[m + 1]'(by simp; omega)] :=
          take_succ_eq_append (by simp; omega)
        have hstep := updateStep_correct ((a :: rest).take (m + 1))
          ((a :: rest)[m + 1]'(by simp; omega)) (by simp) _ hlen hval
        have hpa : prefixAlpha (a :: rest) (m + 1 + 1) =
            alpha ((a :: rest).take (m + 1) ++ [(a :: rest)[m + 1]'(by simp; omega)]) := by
          rw [prefixAlpha_eq_alpha_take, htake_eq]
        rw [hpa] at hfold
        refine ⟨by rw [hfold, htake_eq]; exact hstep.1, ?_⟩
        intro k hk1 hkR
        have hkR' : k ≤ (updateStep ((List.range' 1 m).foldl
            (fun c i => updateStep c (prefixAlpha (a :: rest) (i + 1))) [1])
            (alpha ((a :: rest).take (m + 1) ++
              [(a :: rest)[m + 1]'(by simp; omega)]))).length := by
          rwa [← hfold]
        have h2 : (updateStep ((List.range' 1 m).foldl
            (fun c i => updateStep c (prefixAlpha (a :: rest) (i + 1))) [1])
            (alpha ((a :: rest).take (m + 1) ++ [(a :: rest)[m + 1]'(by simp; omega)])))[k - 1]'(
              by omega) = substrCount ((a :: rest).take (m + 1 + 1)) k :=
          (hstep.2 k hk1 hkR').trans (by rw [htake_eq])
        simpa only [hfold] using h2
    obtain ⟨hlen, hval⟩ := hinv rest.length le_rfl
    have htake_all : (a :: rest).take (rest.length + 1) = a :: rest :=
      List.take_of_length_le (by simp)
    refine ⟨by rwa [htake_all] at hlen, ?_⟩
    intro k hk1 hkR
    exact (hval k hk1 hkR).trans (by rw [htake_all])

/-! ### Lemma 4 (`lem:rollbacks`): Sum of Pullback Distances -/

/-- The set of pullback indices $\{ i \in [2..|w|] \mid \alpha_i \le \alpha_{i-1} \}$. -/
@[expose] def pullbackSet [DecidableEq α] (w : List α) : Finset ℕ :=
  (Finset.Icc 2 w.length).filter (fun i => prefixAlpha w i ≤ prefixAlpha w (i - 1))

lemma mem_pullbackSet_iff [DecidableEq α] {w : List α} {i : ℕ} :
    i ∈ pullbackSet w ↔ 2 ≤ i ∧ i ≤ w.length ∧ prefixAlpha w i ≤ prefixAlpha w (i - 1) := by
  simp only [pullbackSet, Finset.mem_filter, Finset.mem_Icc, and_assoc]

lemma pullbackSet_of_length_zero [DecidableEq α] {w : List α} (h : w.length = 0) :
    pullbackSet w = ∅ := by
  simp [pullbackSet, h]

private lemma prefixAlpha_step [DecidableEq α] (w : List α) {i : ℕ}
    (hi2 : 2 ≤ i) (hiw : i ≤ w.length) :
    prefixAlpha w i ≤ prefixAlpha w (i - 1) + 1 := by
  rw [prefixAlpha_eq_alpha_take, prefixAlpha_eq_alpha_take]
  have htake : w.take i = w.take (i - 1) ++ [w[i - 1]'(by omega)] := by
    have h := take_succ_eq_append (w := w) (i := i - 1) (by omega)
    have hadd : i - 1 + 1 = i := by omega
    rwa [hadd] at h
  rw [htake]
  exact (lemma3_alpha_append (w.take (i - 1)) (w[i - 1]'(by omega))
    (by rw [List.length_take]; omega)).1

/-- **Lemma 4 (`lem:rollbacks`)**: The sum of pullback distances
$\sum \{ \alpha_{i-1} - \alpha_i \mid 2 \le i \le n,\; \alpha_i \le \alpha_{i-1} \}$ is at
most $n = |w|$. -/
theorem lemma4_sum_pullback_distances [DecidableEq α] (w : List α) :
    ∑ i ∈ pullbackSet w, (prefixAlpha w (i - 1) - prefixAlpha w i) ≤ w.length := by
  have hbound : ∀ m, m ≤ w.length →
      ∑ i ∈ (Finset.Icc 2 m).filter (fun i => prefixAlpha w i ≤ prefixAlpha w (i - 1)),
        (prefixAlpha w (i - 1) - prefixAlpha w i) + prefixAlpha w m ≤ m := by
    intro m
    induction m with
    | zero =>
      intro _
      simp [prefixAlpha_zero]
    | succ m ih =>
      intro hm
      by_cases hm0 : m = 0
      · subst hm0
        have hα1 : prefixAlpha w 1 = 1 := by
          have h1 : 1 ≤ prefixAlpha w 1 := alpha_pos (by rw [List.length_take]; omega)
          have h2 : prefixAlpha w 1 ≤ (w.take 1).length := alpha_le_length _
          rw [List.length_take] at h2
          omega
        simp [hα1]
      · have hm1 : 1 ≤ m := by omega
        have hprev := ih (by omega)
        have hIcc : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        have hnotmem : m + 1 ∉ Finset.Icc 2 m := by simp
        rw [hIcc, Finset.filter_insert]
        have hstep := prefixAlpha_step w (i := m + 1) (by omega) hm
        simp only [Nat.add_sub_cancel] at hstep ⊢
        split_ifs with hpb
        · rw [Finset.sum_insert (fun h => hnotmem (Finset.mem_filter.mp h).1)]
          simp only [Nat.add_sub_cancel]
          omega
        · omega
  have h := hbound w.length le_rfl
  unfold pullbackSet
  omega

end

end Papers.arxiv_2510_16454
