module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benoit Cloitre, "A study of a family of
   self-referential sequences", arXiv:2506.18103 (v2), https://arxiv.org/abs/2506.18103.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_18103.Defs

import Mathlib.Algebra.BigOperators.Fin

/-!
# Complete $k$-ary Tree Forests and the Ruskey–Deugau Formula (Section 6.1)

Formalizes Section 6.1 (`ruskey-deugau`) of Benoit Cloitre, *A study of a family of
self-referential sequences* (`arXiv:2506.18103v2`), proving the Ruskey–Deugau identity
$$S(k + 1, 1, k + 1)(n) = n + k \cdot a_{0,k}(n) \qquad (k \ge 2,\; n \ge 1),$$
where $a_{0,k}(n)$ is the number of leaves in the canonical greedy forest `greedyKaryForest k n`
of complete $k$-ary trees with $n$ total nodes. We also prove `canonical_leaves_eq_ruskeyLeafCount`,
showing that every `IsCanonicalForest` with `n` total nodes has the same height profile and
total leaf count `ruskeyLeafCount k n`.
-/

public section

namespace Papers.arxiv_2506_18103

/-- Predicate characterizing whether the greedy step merges the leading `k` equal-height trees
of `F` under a new root rather than prepending a new leaf. -/
@[expose] def IsMergeStep (k : ℕ) (F : List (CompleteKaryTree k)) : Prop :=
  ∃ (hk0 : 0 < k) (hlen : k ≤ F.length),
    ∀ i : Fin k, (F[i.1]'(Nat.lt_of_lt_of_le i.2 hlen)).height =
      (F[0]'(Nat.lt_of_lt_of_le hk0 hlen)).height

/-- One greedy insertion step in the Ruskey–Deugau complete $k$-ary tree forest construction:
if the forest begins with $k$ trees of equal height, merge them under a new root; otherwise
prepend a new leaf. -/
@[expose] def greedyKaryStep (k : ℕ) (F : List (CompleteKaryTree k)) :
    List (CompleteKaryTree k) :=
  if hk : ∃ (hk0 : 0 < k) (hlen : k ≤ F.length),
      ∀ i : Fin k, (F[i.1]'(Nat.lt_of_lt_of_le i.2 hlen)).height =
        (F[0]'(Nat.lt_of_lt_of_le hk0 hlen)).height then
    CompleteKaryTree.node
      (fun i : Fin k ↦ F[i.1]'(Nat.lt_of_lt_of_le i.2 hk.choose_spec.choose)) :: F.drop k
  else
    CompleteKaryTree.leaf :: F

/-- The canonical greedy forest of complete $k$-ary trees on $n$ nodes. -/
def greedyKaryForest (k : ℕ) : ℕ → List (CompleteKaryTree k)
  | 0 => []
  | n + 1 => greedyKaryStep k (greedyKaryForest k n)

/-- Total number of leaves in `greedyKaryForest k n` (denoted $a_{0,k}(n)$ in Theorem 6.1). -/
def ruskeyLeafCount (k n : ℕ) : ℕ :=
  ((greedyKaryForest k n).map CompleteKaryTree.leaves).sum

/-- Canonical (height-ordered balanced) forest invariant for complete $k$-ary tree forests:
every tree is balanced, tree heights are non-decreasing along the list, every height appears
at most `k` times, and every height strictly above some tree appears strictly fewer than `k`
times. -/
@[expose] def IsCanonicalForest (k : ℕ) (F : List (CompleteKaryTree k)) : Prop :=
  (∀ t ∈ F, t.IsBalanced) ∧
  (F.Pairwise fun t₁ t₂ ↦ t₁.height ≤ t₂.height) ∧
  (∀ h : ℕ, F.countP (fun t ↦ decide (t.height = h)) ≤ k) ∧
  (∀ h : ℕ, (∃ t ∈ F, t.height < h) → F.countP (fun t ↦ decide (t.height = h)) < k)

private lemma list_ofFn_sum : ∀ {k : ℕ} (f : Fin k → ℕ), (List.ofFn f).sum = ∑ i : Fin k, f i
  | 0, f => by simp
  | k + 1, f => by
    rw [List.ofFn_succ, List.sum_cons, Fin.sum_univ_succ, list_ofFn_sum (fun i ↦ f i.succ)]

private lemma take_map_sum_eq_fin_sum {k : ℕ} (F : List (CompleteKaryTree k)) (hlen : k ≤ F.length)
    (g : CompleteKaryTree k → ℕ) :
    ((F.take k).map g).sum = ∑ i : Fin k, g (F[i.1]'(Nat.lt_of_lt_of_le i.2 hlen)) := by
  have hofFn : (F.take k).map g =
      List.ofFn (fun i : Fin k ↦ g (F[i.1]'(Nat.lt_of_lt_of_le i.2 hlen))) := by
    apply List.ext_getElem
    · simp [Nat.min_eq_left hlen]
    · intro j hj1 hj2; simp
  rw [hofFn, list_ofFn_sum]

/-- Every greedy insertion step increases the total node count of the forest by `1`. -/
theorem nodes_sum_greedyKaryStep (k : ℕ) (F : List (CompleteKaryTree k)) :
    ((greedyKaryStep k F).map CompleteKaryTree.nodes).sum =
      (F.map CompleteKaryTree.nodes).sum + 1 := by
  unfold greedyKaryStep
  split_ifs with hcond
  · obtain ⟨_, hlen, _⟩ := hcond
    have hsum_F : (F.map CompleteKaryTree.nodes).sum =
        ((F.take k).map CompleteKaryTree.nodes).sum +
          ((F.drop k).map CompleteKaryTree.nodes).sum := by
      conv_lhs => rw [← List.take_append_drop k F]
      rw [List.map_append, List.sum_append]
    simp only [List.map_cons, CompleteKaryTree.nodes_node, List.sum_cons, hsum_F,
      take_map_sum_eq_fin_sum F hlen CompleteKaryTree.nodes]
    omega
  · simp [Nat.add_comm]

/-- For every `k` and `n`, `greedyKaryForest k n` has a total of `n` nodes. -/
theorem nodes_sum_greedyKaryForest (k n : ℕ) :
    ((greedyKaryForest k n).map CompleteKaryTree.nodes).sum = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [greedyKaryForest, nodes_sum_greedyKaryStep, ih]

private lemma leaves_sum_greedyKaryStep (k : ℕ) (F : List (CompleteKaryTree k))
    [Decidable (IsMergeStep k F)] :
    ((greedyKaryStep k F).map CompleteKaryTree.leaves).sum =
      (F.map CompleteKaryTree.leaves).sum + if IsMergeStep k F then 0 else 1 := by
  by_cases hcond : IsMergeStep k F
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h), add_zero]
    unfold greedyKaryStep
    split_ifs with h1
    · obtain ⟨_, hlen, _⟩ := h1
      have hsum_F : (F.map CompleteKaryTree.leaves).sum =
          ((F.take k).map CompleteKaryTree.leaves).sum +
            ((F.drop k).map CompleteKaryTree.leaves).sum := by
        conv_lhs => rw [← List.take_append_drop k F]
        rw [List.map_append, List.sum_append]
      simp only [List.map_cons, CompleteKaryTree.leaves_node, List.sum_cons, hsum_F,
        take_map_sum_eq_fin_sum F hlen CompleteKaryTree.leaves]
    · exact absurd hcond h1
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond)]
    unfold greedyKaryStep
    split_ifs with h1
    · exact absurd h1 hcond
    · simp [Nat.add_comm]

private lemma isCanonicalForest_sublist {k : ℕ} {F₁ F₂ : List (CompleteKaryTree k)}
    (hsub : List.Sublist F₁ F₂) (hF₂ : IsCanonicalForest k F₂) : IsCanonicalForest k F₁ := by
  refine ⟨fun t ht ↦ hF₂.1 t (hsub.mem ht), hF₂.2.1.sublist hsub, fun h ↦ ?_, fun h hex ↦ ?_⟩
  · exact (List.Sublist.countP_le hsub).trans (hF₂.2.2.1 h)
  · obtain ⟨t, ht, hth⟩ := hex
    exact lt_of_le_of_lt (List.Sublist.countP_le hsub) (hF₂.2.2.2 h ⟨t, hsub.mem ht, hth⟩)

private lemma countP_take_of_height_eq {k : ℕ} {F : List (CompleteKaryTree k)}
    (hlen : k ≤ F.length) {h₀ : ℕ}
    (heq : ∀ i : Fin k, (F[i.1]'(Nat.lt_of_lt_of_le i.2 hlen)).height = h₀) :
    (F.take k).countP (fun t ↦ decide (t.height = h₀)) = k := by
  have hall : ∀ t ∈ F.take k, decide (t.height = h₀) = true := by
    intro t ht
    rw [List.mem_iff_getElem] at ht
    obtain ⟨j, hj, rfl⟩ := ht
    simp only [List.length_take, Nat.lt_min] at hj
    rw [List.getElem_take, decide_eq_true_eq]
    exact heq ⟨j, hj.1⟩
  rw [List.countP_eq_length.mpr hall, List.length_take, Nat.min_eq_left hlen]

private lemma isCanonicalForest_greedyKaryStep {k : ℕ} (hk : 2 ≤ k)
    {F : List (CompleteKaryTree k)} (hF : IsCanonicalForest k F) :
    IsCanonicalForest k (greedyKaryStep k F) := by
  have hk0 : 0 < k := by omega
  unfold greedyKaryStep
  split_ifs with hcond
  · obtain ⟨_, hlen, heq⟩ := hcond
    set h₀ := (F[0]'(Nat.lt_of_lt_of_le hk0 hlen)).height
    set t_new := CompleteKaryTree.node (fun i : Fin k ↦ F[i.1]'(Nat.lt_of_lt_of_le i.2 hlen))
    have ht_bal : t_new.IsBalanced :=
      ⟨fun i ↦ hF.1 _ (List.getElem_mem _), fun i j ↦ by rw [heq i, heq j]⟩
    have ht_height : t_new.height = h₀ + 1 := by
      have hsup : (Finset.univ.sup fun i : Fin k ↦
          (F[i.1]'(Nat.lt_of_lt_of_le i.2 hlen)).height) = h₀ := by
        apply le_antisymm
        · exact Finset.sup_le fun i _ ↦ by rw [heq i]
        · exact Finset.le_sup (f := fun i : Fin k ↦
            (F[i.1]'(Nat.lt_of_lt_of_le i.2 hlen)).height)
            (Finset.mem_univ (⟨0, hk0⟩ : Fin k))
      simp only [t_new, CompleteKaryTree.height_node, hsup]
      omega
    have hdrop_gt : ∀ t ∈ F.drop k, h₀ + 1 ≤ t.height := by
      intro t ht
      rw [List.mem_iff_getElem] at ht
      obtain ⟨j, hj, rfl⟩ := ht
      simp only [List.length_drop] at hj
      rw [List.getElem_drop]
      have hle : h₀ ≤ (F[k + j]'(by omega)).height :=
        (List.pairwise_iff_getElem.mp hF.2.1) 0 (k + j) (by omega) (by omega) (by omega)
      by_contra hlt
      have hheq : (F[k + j]'(by omega)).height = h₀ := by omega
      have hcnt_F := hF.2.2.1 h₀
      rw [← List.take_append_drop k F, List.countP_append,
        countP_take_of_height_eq hlen heq] at hcnt_F
      have hdrop_pos : 0 < (F.drop k).countP (fun s ↦ decide (s.height = h₀)) := by
        rw [List.countP_pos_iff]
        refine ⟨(F.drop k)[j]'(by simp; omega), List.getElem_mem _, ?_⟩
        rw [List.getElem_drop, decide_eq_true_eq]
        exact hheq
      omega
    have hdrop_can : IsCanonicalForest k (F.drop k) :=
      isCanonicalForest_sublist (List.drop_sublist k F) hF
    have hF0_mem : F[0]'(Nat.lt_of_lt_of_le hk0 hlen) ∈ F := List.getElem_mem _
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht'
      · exact ht_bal
      · exact hdrop_can.1 t ht'
    · exact List.pairwise_cons.mpr
        ⟨fun t ht ↦ by rw [ht_height]; exact hdrop_gt t ht, hdrop_can.2.1⟩
    · intro h
      rw [List.countP_cons]
      by_cases hh : h = h₀ + 1
      · subst hh
        have hlt_F : F.countP (fun t ↦ decide (t.height = h₀ + 1)) < k :=
          hF.2.2.2 (h₀ + 1) ⟨F[0]'(Nat.lt_of_lt_of_le hk0 hlen), hF0_mem, by
            change h₀ < h₀ + 1; omega⟩
        have hle_drop : (F.drop k).countP (fun t ↦ decide (t.height = h₀ + 1)) ≤
            F.countP (fun t ↦ decide (t.height = h₀ + 1)) :=
          List.Sublist.countP_le (List.drop_sublist k F)
        rw [ht_height, decide_eq_true rfl]
        simp only [↓reduceIte]
        omega
      · have hne_beq : decide (t_new.height = h) = false := decide_eq_false (by omega)
        rw [hne_beq]
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        exact hdrop_can.2.2.1 h
    · intro h hex
      obtain ⟨t, ht, hth⟩ := hex
      have hh_gt : h₀ + 1 < h := by
        rcases List.mem_cons.mp ht with rfl | ht'
        · omega
        · have := hdrop_gt t ht'
          omega
      rw [List.countP_cons]
      have hne_beq : decide (t_new.height = h) = false := decide_eq_false (by omega)
      rw [hne_beq]
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      have hle_drop : (F.drop k).countP (fun s ↦ decide (s.height = h)) ≤
          F.countP (fun s ↦ decide (s.height = h)) :=
        List.Sublist.countP_le (List.drop_sublist k F)
      exact lt_of_le_of_lt hle_drop
        (hF.2.2.2 h ⟨F[0]'(Nat.lt_of_lt_of_le hk0 hlen), hF0_mem, by change h₀ < h; omega⟩)
  · have hlt_all : ∀ h : ℕ, F.countP (fun t ↦ decide (t.height = h)) < k := by
      intro h
      cases F with
      | nil => simp [hk0]
      | cons t₀ F' =>
        by_cases hgt : t₀.height < h
        · exact hF.2.2.2 h ⟨t₀, List.mem_cons_self .., hgt⟩
        · by_cases hlt : h < t₀.height
          · have hzero : (t₀ :: F').countP (fun t ↦ decide (t.height = h)) = 0 := by
              rw [List.countP_eq_zero]
              intro t ht
              rw [decide_eq_true_eq]
              rcases List.mem_cons.mp ht with rfl | ht'
              · omega
              · have hle := (List.pairwise_cons.mp hF.2.1).1 t ht'
                omega
            rw [hzero]
            exact hk0
          · have heq_h : h = t₀.height := by omega
            subst heq_h
            by_contra hge
            have hcnt_ge : k ≤ (t₀ :: F').countP (fun t ↦ decide (t.height = t₀.height)) := by
              omega
            have hlen : k ≤ (t₀ :: F').length := hcnt_ge.trans List.countP_le_length
            have heq_prefix : ∀ i : Fin k,
                ((t₀ :: F')[i.1]'(Nat.lt_of_lt_of_le i.2 hlen)).height =
                  ((t₀ :: F')[0]'(Nat.lt_of_lt_of_le hk0 hlen)).height := by
              intro i
              by_contra hne_i
              simp only [List.getElem_cons_zero] at hne_i
              have hi_ne0 : i.1 ≠ 0 := by
                intro hi0
                simp [hi0] at hne_i
              have hle_i : t₀.height ≤
                  ((t₀ :: F')[i.1]'(Nat.lt_of_lt_of_le i.2 hlen)).height := by
                have hp := (List.pairwise_iff_getElem.mp hF.2.1) 0 i.1 (by omega)
                  (Nat.lt_of_lt_of_le i.2 hlen) (by omega)
                have h0_eq : (t₀ :: F')[0]'(Nat.lt_of_lt_of_le hk0 hlen) = t₀ := rfl
                rwa [h0_eq] at hp
              have hgt_i : t₀.height <
                  ((t₀ :: F')[i.1]'(Nat.lt_of_lt_of_le i.2 hlen)).height := by omega
              have hdrop_zero : ((t₀ :: F').drop i.1).countP
                  (fun t ↦ decide (t.height = t₀.height)) = 0 := by
                rw [List.countP_eq_zero]
                intro s hs
                rw [List.mem_iff_getElem] at hs
                obtain ⟨j, hj, rfl⟩ := hs
                rw [List.length_drop] at hj
                have hi_lt : i.1 < k := i.2
                have hi_le : i.1 ≤ (t₀ :: F').length := Nat.le_of_lt (Nat.lt_of_lt_of_le i.2 hlen)
                have hij : i.1 + j < (t₀ :: F').length := by omega
                rw [List.getElem_drop, decide_eq_true_eq]
                rcases Nat.eq_zero_or_pos j with rfl | hj_pos
                · simp only [Nat.add_zero]
                  omega
                · have hle_ij : ((t₀ :: F')[i.1]'(Nat.lt_of_lt_of_le i.2 hlen)).height ≤
                      ((t₀ :: F')[i.1 + j]'hij).height :=
                    (List.pairwise_iff_getElem.mp hF.2.1) i.1 (i.1 + j)
                      (Nat.lt_of_lt_of_le i.2 hlen) hij (by omega)
                  omega
              have hcnt_le_i :
                  (t₀ :: F').countP (fun t ↦ decide (t.height = t₀.height)) ≤ i.1 := by
                rw [← List.take_append_drop i.1 (t₀ :: F'), List.countP_append, hdrop_zero,
                  add_zero]
                exact List.countP_le_length.trans (by simp)
              have hi_lt : i.1 < k := i.2
              omega
            exact hcond ⟨hk0, hlen, heq_prefix⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht'
      · exact CompleteKaryTree.isBalanced_leaf k
      · exact hF.1 t ht'
    · exact List.pairwise_cons.mpr ⟨fun t _ ↦ Nat.zero_le _, hF.2.1⟩
    · intro h
      rw [List.countP_cons]
      have hlt := hlt_all h
      split_ifs <;> omega
    · intro h hex
      obtain ⟨t, ht, hth⟩ := hex
      have hh_pos : 0 < h := by
        cases List.mem_cons.mp ht with
        | inl h0 => subst h0; simp only [CompleteKaryTree.height_leaf] at hth; exact hth
        | inr ht' => omega
      rw [List.countP_cons]
      have hne_beq : decide ((CompleteKaryTree.leaf : CompleteKaryTree k).height = h) = false :=
        decide_eq_false (by simp only [CompleteKaryTree.height_leaf]; omega)
      rw [hne_beq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact hlt_all h

/-- For every `k ≥ 2` and `n`, `greedyKaryForest k n` satisfies `IsCanonicalForest k`. -/
theorem isCanonicalForest_greedyKaryForest {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    IsCanonicalForest k (greedyKaryForest k n) := by
  induction n with
  | zero =>
    rw [greedyKaryForest]
    refine ⟨fun _ h ↦ by simp at h, List.Pairwise.nil, fun _ ↦ by simp,
      fun _ ⟨_, h, _⟩ ↦ by simp at h⟩
  | succ n ih => exact isCanonicalForest_greedyKaryStep hk ih

private lemma canonical_nodes_bound {k : ℕ} (hk : 2 ≤ k) :
    ∀ (H : ℕ) {F : List (CompleteKaryTree k)}, IsCanonicalForest k F →
      (∀ t ∈ F, t.height ≤ H) →
      (k - 1) * (F.map CompleteKaryTree.nodes).sum + 1 < k ^ (H + 2)
  | 0, F, hF, hle => by
    have hk0 : 0 < k := by omega
    have hsum_eq : (F.map CompleteKaryTree.nodes).sum = F.length := by
      induction F with
      | nil => simp
      | cons t ts ih =>
        have hh0 : t.height = 0 := Nat.eq_zero_of_le_zero (hle t (List.mem_cons_self ..))
        obtain ⟨hn, _⟩ := CompleteKaryTree.balanced_nodes_and_leaves hk0
          (hF.1 t (List.mem_cons_self ..))
        rw [hh0, zero_add, pow_one] at hn
        have ht1 : t.nodes = 1 := by
          have : 1 ≤ k - 1 := by omega
          have : (k - 1) + 1 = k := by omega
          nlinarith
        rw [List.map_cons, List.sum_cons, List.length_cons, ht1,
          ih (isCanonicalForest_sublist (List.sublist_cons_self t ts) hF)
            (fun s hs ↦ hle s (List.mem_cons_of_mem t hs))]
        omega
    have hlen_le : F.length ≤ k := by
      have hall0 : ∀ t ∈ F, decide (t.height = 0) = true := fun t ht ↦
        decide_eq_true (Nat.eq_zero_of_le_zero (hle t ht))
      rw [← List.countP_eq_length.mpr hall0]; exact hF.2.2.1 0
    have hmul : (k - 1) * F.length ≤ (k - 1) * k := Nat.mul_le_mul_left _ hlen_le
    rw [hsum_eq, show k ^ (0 + 2) = k * k by ring]
    zify [show 1 ≤ k by omega] at hmul ⊢; nlinarith
  | H + 1, F, hF, hle => by
    have hk0 : 0 < k := by omega
    let F_le := F.filter (fun t ↦ decide (t.height ≤ H))
    let F_eq := F.filter (fun t ↦ decide (t.height = H + 1))
    have hsplit : (F.map CompleteKaryTree.nodes).sum =
        (F_le.map CompleteKaryTree.nodes).sum + (F_eq.map CompleteKaryTree.nodes).sum := by
      induction F with
      | nil => simp [F_le, F_eq]
      | cons t ts ih =>
        have hts_can := isCanonicalForest_sublist (List.sublist_cons_self t ts) hF
        have hts_le : ∀ s ∈ ts, s.height ≤ H + 1 := fun s hs ↦ hle s (List.mem_cons_of_mem t hs)
        have ht_le := hle t (List.mem_cons_self ..)
        dsimp only [F_le, F_eq] at ih ⊢
        rw [List.filter_cons, List.filter_cons]
        by_cases htH : t.height ≤ H
        · rw [decide_eq_true htH, decide_eq_false (by omega : ¬ t.height = H + 1)]
          simp only [↓reduceIte, Bool.false_eq_true, List.map_cons, List.sum_cons,
            ih hts_can hts_le]; omega
        · rw [decide_eq_false htH, decide_eq_true (by omega : t.height = H + 1)]
          simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons,
            ih hts_can hts_le]; omega
    have hpow_pos : 1 ≤ k ^ (H + 2) := Nat.one_le_pow _ _ hk0
    have heq_mul : (k - 1) * (F_eq.map CompleteKaryTree.nodes).sum =
        F_eq.length * (k ^ (H + 2) - 1) := by
      have hsum_mul : ∀ L : List (CompleteKaryTree k),
          (∀ t ∈ L, (k - 1) * t.nodes = k ^ (H + 2) - 1) →
          (k - 1) * (L.map CompleteKaryTree.nodes).sum = L.length * (k ^ (H + 2) - 1) := by
        intro L
        induction L with
        | nil => intro _; simp
        | cons s ss ihs =>
          intro hL
          rw [List.map_cons, List.sum_cons, Nat.mul_add, List.length_cons,
            hL s (List.mem_cons_self ..),
            ihs (fun u hu ↦ hL u (List.mem_cons_of_mem s hu)), Nat.succ_mul, Nat.add_comm]
      refine hsum_mul F_eq fun t ht ↦ ?_
      have ht_h : t.height = H + 1 := decide_eq_true_eq.mp (List.mem_filter.mp ht).2
      obtain ⟨hn, _⟩ := CompleteKaryTree.balanced_nodes_and_leaves hk0
        (hF.1 t (List.mem_filter.mp ht).1)
      rw [ht_h, show H + 1 + 1 = H + 2 by omega] at hn; omega
    have hpow3 : k ^ (H + 1 + 2) = k ^ (H + 2) + (k - 1) * k ^ (H + 2) := by
      rw [show H + 1 + 2 = (H + 2) + 1 by omega, pow_succ']; zify [show 1 ≤ k by omega]; ring
    rw [hsplit, Nat.mul_add, heq_mul, hpow3]
    cases hFle : F_le with
    | nil =>
      simp only [List.map_nil, List.sum_nil, mul_zero, zero_add]
      have hlen_eq : F_eq.length ≤ k := by
        simpa only [F_eq, List.countP_eq_length_filter] using hF.2.2.1 (H + 1)
      have hmul_le : F_eq.length * (k ^ (H + 2) - 1) ≤ k * (k ^ (H + 2) - 1) :=
        Nat.mul_le_mul_right _ hlen_eq
      zify [show 1 ≤ k by omega, hpow_pos] at hmul_le ⊢; nlinarith
    | cons t₀ ts₀ =>
      have ht₀_mem_Fle : t₀ ∈ F_le := by rw [hFle]; exact List.mem_cons_self ..
      have ht₀_le : t₀.height ≤ H := decide_eq_true_eq.mp (List.mem_filter.mp ht₀_mem_Fle).2
      have hlen_eq : F_eq.length ≤ k - 1 := by
        have hlt : F_eq.length < k := by
          simpa only [F_eq, List.countP_eq_length_filter] using
            hF.2.2.2 (H + 1) ⟨t₀, (List.mem_filter.mp ht₀_mem_Fle).1, by omega⟩
        omega
      have ih_bound : (k - 1) * (F_le.map CompleteKaryTree.nodes).sum + 1 < k ^ (H + 2) :=
        canonical_nodes_bound hk H (isCanonicalForest_sublist List.filter_sublist hF)
          (fun s hs ↦ decide_eq_true_eq.mp (List.mem_filter.mp hs).2)
      rw [hFle] at ih_bound
      have hmul_le : F_eq.length * (k ^ (H + 2) - 1) ≤ (k - 1) * (k ^ (H + 2) - 1) :=
        Nat.mul_le_mul_right _ hlen_eq
      zify [show 1 ≤ k by omega, hpow_pos] at ih_bound hmul_le ⊢; nlinarith

private lemma canonical_height_eq_of_nodes_eq {k : ℕ} (hk : 2 ≤ k) :
    ∀ (m : ℕ) {F G : List (CompleteKaryTree k)}, F.length + G.length = m →
      IsCanonicalForest k F → IsCanonicalForest k G →
      (F.map CompleteKaryTree.nodes).sum = (G.map CompleteKaryTree.nodes).sum →
      F.map CompleteKaryTree.height = G.map CompleteKaryTree.height ∧
        (F.map CompleteKaryTree.leaves).sum = (G.map CompleteKaryTree.leaves).sum
  | m, F, G, _, hF, hG, hnodes => by
    have hk0 : 0 < k := by omega
    rcases List.eq_nil_or_concat F with rfl | ⟨F', t₁, rfl⟩
    · cases G with
      | nil => simp
      | cons t₂ G' => have := CompleteKaryTree.one_le_nodes t₂; simp at hnodes; omega
    · rcases List.eq_nil_or_concat G with rfl | ⟨G', t₂, rfl⟩
      · have := CompleteKaryTree.one_le_nodes t₁; simp at hnodes; omega
      · rw [List.concat_eq_append] at hF hnodes ⊢
        rw [List.concat_eq_append] at hG hnodes ⊢
        have ht₁_bal : t₁.IsBalanced := hF.1 t₁ (by simp)
        have ht₂_bal : t₂.IsBalanced := hG.1 t₂ (by simp)
        have hmax : ∀ {L : List (CompleteKaryTree k)} {t : CompleteKaryTree k},
            IsCanonicalForest k (L ++ [t]) → ∀ s ∈ L ++ [t], s.height ≤ t.height := by
          intro L t hL s hs
          rcases List.mem_append.mp hs with hs' | hs'
          · exact (List.pairwise_append.mp hL.2.1).2.2 s hs' t (List.mem_singleton_self _)
          · rw [List.mem_singleton.mp hs']
        have hlt_contra : ∀ {L₁ L₂ : List (CompleteKaryTree k)} {s₂ : CompleteKaryTree k},
            IsCanonicalForest k L₁ → s₂.IsBalanced → 1 ≤ s₂.height →
            (L₁.map CompleteKaryTree.nodes).sum = ((L₂ ++ [s₂]).map CompleteKaryTree.nodes).sum →
            ∀ (hmax1 : ∀ s ∈ L₁, s.height ≤ s₂.height - 1), False := by
          intro L₁ L₂ s₂ hL₁ hs₂ hs₂_pos heq hmax1
          have hb := canonical_nodes_bound hk (s₂.height - 1) hL₁ hmax1
          obtain ⟨hn₂, _⟩ := CompleteKaryTree.balanced_nodes_and_leaves hk0 hs₂
          have hsub : s₂.height - 1 + 2 = s₂.height + 1 := by omega
          rw [hsub, ← hn₂] at hb
          have hle_sum : s₂.nodes ≤ ((L₂ ++ [s₂]).map CompleteKaryTree.nodes).sum := by simp
          have hk1 : 1 ≤ k - 1 := by omega
          nlinarith
        have hheq : t₁.height = t₂.height := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact hlt_contra hF ht₂_bal (by omega) hnodes
              (fun s hs ↦ by have := hmax hF s hs; omega)
          · exact hlt_contra hG ht₁_bal (by omega) hnodes.symm
              (fun s hs ↦ by have := hmax hG s hs; omega)
        obtain ⟨hn₁, hl₁⟩ := CompleteKaryTree.balanced_nodes_and_leaves hk0 ht₁_bal
        obtain ⟨hn₂, hl₂⟩ := CompleteKaryTree.balanced_nodes_and_leaves hk0 ht₂_bal
        rw [hheq] at hn₁ hl₁
        have hnodes_t : t₁.nodes = t₂.nodes := by
          have hk1 : 1 ≤ k - 1 := by omega
          nlinarith
        have hleaves_t : t₁.leaves = t₂.leaves := by rw [hl₁, hl₂]
        simp only [List.map_append, List.map_singleton, List.sum_append,
          List.sum_singleton] at hnodes ⊢
        obtain ⟨ih_h, ih_l⟩ := canonical_height_eq_of_nodes_eq hk (F'.length + G'.length)
          rfl (isCanonicalForest_sublist (List.sublist_append_left F' [t₁]) hF)
          (isCanonicalForest_sublist (List.sublist_append_left G' [t₂]) hG) (by omega)
        exact ⟨by rw [ih_h, hheq], by omega⟩

/-- Uniqueness of the leaf count among canonical complete $k$-ary tree forests: any canonical
forest `F` with `n` total nodes has the exact same height profile and total leaf count
`ruskeyLeafCount k n` as `greedyKaryForest k n`. -/
theorem canonical_leaves_eq_ruskeyLeafCount {k n : ℕ} (hk : 2 ≤ k)
    {F : List (CompleteKaryTree k)} (hF : IsCanonicalForest k F)
    (hnodes : (F.map CompleteKaryTree.nodes).sum = n) :
    (F.map CompleteKaryTree.leaves).sum = ruskeyLeafCount k n := by
  exact (canonical_height_eq_of_nodes_eq hk _ rfl hF
    (isCanonicalForest_greedyKaryForest hk n)
    (hnodes.trans (nodes_sum_greedyKaryForest k n).symm)).2

private lemma isCanonicalForest_promote {k : ℕ} (hk : 2 ≤ k)
    {F : List (CompleteKaryTree k)} (hF : IsCanonicalForest k F) :
    IsCanonicalForest k (F.map CompleteKaryTree.promote) := by
  have hk0 : 0 < k := by omega
  have hcnt : ∀ h' : ℕ, (F.map CompleteKaryTree.promote).countP
      (fun t ↦ decide (t.height = h' + 1)) = F.countP (fun s ↦ decide (s.height = h')) := by
    intro h'; rw [List.countP_map]; congr 1; funext s; simp [CompleteKaryTree.height_promote hk0]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht; obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
    exact CompleteKaryTree.isBalanced_promote (hF.1 s hs)
  · rw [List.pairwise_map]
    refine hF.2.1.imp fun {a b} hab ↦ ?_
    rw [CompleteKaryTree.height_promote hk0, CompleteKaryTree.height_promote hk0]; omega
  · intro h
    cases h with
    | zero =>
      have hzero : (F.map CompleteKaryTree.promote).countP
          (fun t ↦ decide (t.height = 0)) = 0 := by
        rw [List.countP_eq_zero]; intro t ht; obtain ⟨s, _, rfl⟩ := List.mem_map.mp ht
        rw [CompleteKaryTree.height_promote hk0, decide_eq_true_eq]; omega
      rw [hzero]; exact Nat.zero_le k
    | succ h' => rw [hcnt h']; exact hF.2.2.1 h'
  · intro h hex; obtain ⟨t, ht, hth⟩ := hex; obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
    rw [CompleteKaryTree.height_promote hk0] at hth
    cases h with
    | zero => omega
    | succ h' => rw [hcnt h']; exact hF.2.2.2 h' ⟨s, hs, by omega⟩

private lemma isCanonicalForest_demote {k : ℕ} (hk : 2 ≤ k)
    {F : List (CompleteKaryTree k)} (hF : IsCanonicalForest k F)
    (hpos : ∀ t ∈ F, 1 ≤ t.height) :
    IsCanonicalForest k (F.map (CompleteKaryTree.demote (by omega : 0 < k))) := by
  have hk0 : 0 < k := by omega
  have hcnt_eq : ∀ h : ℕ, (F.map (CompleteKaryTree.demote hk0)).countP
      (fun t ↦ decide (t.height = h)) = F.countP (fun s ↦ decide (s.height = h + 1)) := by
    intro h
    induction F with
    | nil => simp
    | cons s ss ihs =>
      have hss_can := isCanonicalForest_sublist (List.sublist_cons_self s ss) hF
      have hs1 := CompleteKaryTree.height_demote hk0 (hF.1 s (List.mem_cons_self ..))
        (hpos s (List.mem_cons_self ..))
      simp only [List.map_cons, List.countP_cons,
        ihs hss_can (fun u hu ↦ hpos u (List.mem_cons_of_mem s hu))]
      congr 2
      by_cases h1 : s.height = h + 1
      · simp [h1, show (s.demote hk0).height = h by omega]
      · simp [h1, show (s.demote hk0).height ≠ h by omega]
  refine ⟨fun t ht ↦ ?_, ?_, fun h ↦ by rw [hcnt_eq h]; exact hF.2.2.1 (h + 1), fun h hex ↦ ?_⟩
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
    exact CompleteKaryTree.isBalanced_demote hk0 (hF.1 s hs)
  · rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem (fun {a b} ha hb hab ↦ ?_) hF.2.1
    have ha1 := CompleteKaryTree.height_demote hk0 (hF.1 a ha) (hpos a ha)
    have hb1 := CompleteKaryTree.height_demote hk0 (hF.1 b hb) (hpos b hb)
    omega
  · obtain ⟨t, ht, hth⟩ := hex
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
    have hs1 := CompleteKaryTree.height_demote hk0 (hF.1 s hs) (hpos s hs)
    rw [hcnt_eq h]
    exact hF.2.2.2 (h + 1) ⟨s, hs, by omega⟩

private lemma nodes_sum_map_promote {k : ℕ} (F : List (CompleteKaryTree k)) :
    ((F.map CompleteKaryTree.promote).map CompleteKaryTree.nodes).sum =
      F.length + k * (F.map CompleteKaryTree.nodes).sum := by
  induction F with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, CompleteKaryTree.nodes_promote, List.sum_cons, List.length_cons,
      ih, Nat.mul_add]; omega

private lemma nodes_sum_map_demote {k : ℕ} (hk0 : 0 < k) {F : List (CompleteKaryTree k)}
    (hF : IsCanonicalForest k F) (hpos : ∀ t ∈ F, 1 ≤ t.height) :
    (F.map CompleteKaryTree.nodes).sum =
      (F.map (CompleteKaryTree.demote hk0)).length +
        k * ((F.map (CompleteKaryTree.demote hk0)).map CompleteKaryTree.nodes).sum := by
  induction F with
  | nil => simp
  | cons t ts ih =>
    have ht_dem := CompleteKaryTree.nodes_of_demote hk0
      (hF.1 t (List.mem_cons_self ..)) (hpos t (List.mem_cons_self ..))
    have ih' := ih (isCanonicalForest_sublist (List.sublist_cons_self t ts) hF)
      (fun u hu ↦ hpos u (List.mem_cons_of_mem t hu))
    simp only [List.map_cons, List.sum_cons, List.length_cons, ht_dem, ih', Nat.mul_add]; omega

private lemma nodes_add_mul_leaves_of_isCanonicalForest {k : ℕ} (hk0 : 0 < k)
    {F : List (CompleteKaryTree k)} (hF : IsCanonicalForest k F) :
    (F.map CompleteKaryTree.nodes).sum + k * (F.map CompleteKaryTree.leaves).sum =
      k * (F.map CompleteKaryTree.nodes).sum + F.length := by
  induction F with
  | nil => simp
  | cons t ts ih =>
    have ht := CompleteKaryTree.balanced_nodes_add_mul_leaves hk0
      (hF.1 t (List.mem_cons_self ..))
    have ih' := ih (isCanonicalForest_sublist (List.sublist_cons_self t ts) hF)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add] at ih' ⊢; omega

private def ruskeyCand (k m : ℕ) : ℕ :=
  m + k * ruskeyLeafCount k m

private lemma ruskeyCand_eq_mul_add_length {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    ruskeyCand k m = k * m + (greedyKaryForest k m).length := by
  have hrel := nodes_add_mul_leaves_of_isCanonicalForest (by omega : 0 < k)
    (isCanonicalForest_greedyKaryForest hk m)
  rwa [nodes_sum_greedyKaryForest] at hrel

private lemma mem_prefixSet_ruskeyCand_iff {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    ((n + 1 : ℕ) : ℤ) ∈
        prefixSet (fun m : ℕ ↦ (ruskeyCand k m : ℤ)) n ↔
      IsMergeStep k (greedyKaryForest k n) := by
  have hk0 : 0 < k := by omega
  rw [mem_prefixSet]
  constructor
  · rintro ⟨m, hm, hval⟩
    rw [Finset.mem_Icc] at hm
    have hcand : ruskeyCand k m = n + 1 := by exact_mod_cast hval
    let Fp := (greedyKaryForest k m).map CompleteKaryTree.promote
    have hFp_can := isCanonicalForest_promote hk (isCanonicalForest_greedyKaryForest hk m)
    have hFp_nodes : (Fp.map CompleteKaryTree.nodes).sum = n + 1 := by
      dsimp only [Fp]
      rw [nodes_sum_map_promote, nodes_sum_greedyKaryForest, ← hcand,
        ruskeyCand_eq_mul_add_length hk m]; omega
    obtain ⟨hh_eq, _⟩ := canonical_height_eq_of_nodes_eq hk _ rfl
      (isCanonicalForest_greedyKaryForest hk (n + 1)) hFp_can
      (by rw [nodes_sum_greedyKaryForest, hFp_nodes])
    have hall_pos : ∀ t ∈ greedyKaryForest k (n + 1), 1 ≤ t.height := by
      intro t ht
      have hmem : t.height ∈ (greedyKaryForest k (n + 1)).map CompleteKaryTree.height :=
        List.mem_map_of_mem ht
      rw [hh_eq] at hmem
      obtain ⟨u, hu, hut⟩ := List.mem_map.mp hmem
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp hu
      rw [← hut, CompleteKaryTree.height_promote hk0]; omega
    by_contra hnot_merge
    have hstep : greedyKaryForest k (n + 1) = CompleteKaryTree.leaf :: greedyKaryForest k n := by
      rw [greedyKaryForest]; unfold greedyKaryStep
      split_ifs with hcond
      · exact absurd hcond hnot_merge
      · rfl
    have hleaf_pos := hall_pos CompleteKaryTree.leaf (by rw [hstep]; exact List.mem_cons_self ..)
    simp at hleaf_pos
  · intro hmerge
    have hall_pos : ∀ t ∈ greedyKaryForest k (n + 1), 1 ≤ t.height := by
      have hstep : greedyKaryForest k (n + 1) =
          CompleteKaryTree.node (fun i : Fin k ↦
            (greedyKaryForest k n)[i.1]'(Nat.lt_of_lt_of_le i.2 hmerge.choose_spec.choose)) ::
            (greedyKaryForest k n).drop k := by
        rw [greedyKaryForest]; unfold greedyKaryStep
        split_ifs with hcond
        · rfl
        · exact absurd hmerge hcond
      rw [hstep]
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht'
      · simp
      · have hcan_n := isCanonicalForest_greedyKaryForest hk n
        have hik_le : k ≤ (greedyKaryForest k n).length := hmerge.choose_spec.choose
        have heq_k := hmerge.choose_spec.choose_spec
        by_cases hh0 : ((greedyKaryForest k n)[0]'(Nat.lt_of_lt_of_le hk0 hik_le)).height = 0
        · have heq0 : ∀ i : Fin k,
              ((greedyKaryForest k n)[i.1]'(Nat.lt_of_lt_of_le i.2 hik_le)).height = 0 :=
            fun i ↦ (heq_k i).trans hh0
          have hcnt_F := hcan_n.2.2.1 0
          rw [← List.take_append_drop k (greedyKaryForest k n), List.countP_append,
            countP_take_of_height_eq hik_le heq0] at hcnt_F
          have hdrop0 :
              ((greedyKaryForest k n).drop k).countP (fun s ↦ decide (s.height = 0)) = 0 := by
            omega
          have ht0 := List.countP_eq_zero.mp hdrop0 t ht'
          rw [decide_eq_true_eq] at ht0; omega
        · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ht'
          rw [List.length_drop] at hj
          have hkj : k + j < (greedyKaryForest k n).length := by omega
          rw [List.getElem_drop]
          have h0le := (List.pairwise_iff_getElem.mp hcan_n.2.1) 0 (k + j) (by omega) hkj (by omega)
          omega
    let Fn1 := greedyKaryForest k (n + 1)
    let Fd := Fn1.map (CompleteKaryTree.demote hk0)
    have hFn1_can := isCanonicalForest_greedyKaryForest hk (n + 1)
    have hFd_can := isCanonicalForest_demote hk hFn1_can hall_pos
    have hn1_eq : n + 1 = Fd.length + k * (Fd.map CompleteKaryTree.nodes).sum := by
      rw [← nodes_sum_greedyKaryForest k (n + 1)]; exact nodes_sum_map_demote hk0 hFn1_can hall_pos
    generalize hm_def : (Fd.map CompleteKaryTree.nodes).sum = m at hFd_can hn1_eq
    obtain ⟨hh_eq, _⟩ := canonical_height_eq_of_nodes_eq hk _ rfl hFd_can
      (isCanonicalForest_greedyKaryForest hk m) (by rw [nodes_sum_greedyKaryForest, hm_def])
    have hlen_eq : Fd.length = (greedyKaryForest k m).length := by
      have hlen_map := congrArg List.length hh_eq
      simp only [List.length_map] at hlen_map
      dsimp only [Fd, Fn1]
      rw [List.length_map]
      exact hlen_map
    have hcand_m : ruskeyCand k m = n + 1 := by
      rw [ruskeyCand_eq_mul_add_length hk m, ← hlen_eq]; omega
    have hm_pos : 1 ≤ m := by
      by_contra hm0
      have hm_eq0 : m = 0 := by omega
      have hlen0 : (greedyKaryForest k m).length = 0 := by rw [hm_eq0]; rfl
      rw [← hlen_eq] at hlen0; rw [hlen0, hm_eq0] at hn1_eq; omega
    have hm_le : m ≤ n := by
      have hFd_len : 1 ≤ Fd.length := by
        dsimp only [Fd, Fn1]; rw [List.length_map, greedyKaryForest]; unfold greedyKaryStep
        split_ifs <;> simp
      have hlen1 : 1 ≤ (greedyKaryForest k m).length := by rw [← hlen_eq]; exact hFd_len
      have hkm : 2 * m ≤ k * m := Nat.mul_le_mul_right m hk
      rw [ruskeyCand_eq_mul_add_length hk m] at hcand_m; omega
    exact ⟨m, Finset.mem_Icc.mpr ⟨hm_pos, hm_le⟩, by exact_mod_cast hcand_m⟩

/-- **Theorem 6.1 (Ruskey–Deugau complete $k$-ary tree forest leaf identity)**:
For all $k \ge 2$ and $n \ge 1$, the sequence $b_k(n) = S(k+1, 1, k+1)$ satisfies
$b_k(n) = n + k \cdot a_{0,k}(n)$, where $a_{0,k}(n) = \mathrm{ruskeyLeafCount}\; k\; n$ is the
total number of leaves in the canonical forest of complete $k$-ary trees with $n$ nodes. -/
theorem ruskey_deugau_formula {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    cloitreSeq ((k : ℤ) + 1) 1 ((k : ℤ) + 1) n =
      (n : ℤ) + (k : ℤ) * (ruskeyLeafCount k n : ℤ) := by
  classical
  have hcast : ∀ m : ℕ,
      (m : ℤ) + (k : ℤ) * (ruskeyLeafCount k m : ℤ) = (ruskeyCand k m : ℤ) := fun m ↦ by
    dsimp only [ruskeyCand]; push_cast; ring
  rw [hcast n]
  refine (eq_cloitreSeq_of_rec (a := fun m ↦ (ruskeyCand k m : ℤ)) ?_ ?_ n hn).symm
  · have hno : ¬ IsMergeStep k ([] : List (CompleteKaryTree k)) := by
      rintro ⟨_, hlen, _⟩; simp at hlen; omega
    have h1 : ruskeyLeafCount k 1 = 1 := by
      rw [ruskeyLeafCount, greedyKaryForest, greedyKaryForest, greedyKaryStep]
      split_ifs with hcond
      · exact absurd hcond hno
      · simp
    dsimp only [ruskeyCand]; rw [h1]; push_cast; ring
  · intro m hm
    obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
    have hr1 : 1 ≤ r := by omega
    rw [Nat.add_sub_cancel]
    have hstep : ruskeyLeafCount k (r + 1) =
        ruskeyLeafCount k r + if IsMergeStep k (greedyKaryForest k r) then 0 else 1 := by
      simpa only [ruskeyLeafCount, greedyKaryForest] using
        leaves_sum_greedyKaryStep k (greedyKaryForest k r)
    by_cases hhit : ((r + 1 : ℕ) : ℤ) ∈ prefixSet (fun m ↦ (ruskeyCand k m : ℤ)) r
    · have hm_step := (mem_prefixSet_ruskeyCand_iff hk hr1).mp hhit
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hhit h)]
      dsimp only [ruskeyCand]
      rw [hstep, ite_eq_left_iff.mpr (fun h ↦ absurd hm_step h)]; push_cast; ring
    · have hm_step : ¬ IsMergeStep k (greedyKaryForest k r) :=
        fun h ↦ hhit ((mem_prefixSet_ruskeyCand_iff hk hr1).mpr h)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hhit)]
      dsimp only [ruskeyCand]
      rw [hstep, ite_eq_right_iff.mpr (fun h ↦ absurd h hm_step)]; push_cast; ring

end Papers.arxiv_2506_18103
