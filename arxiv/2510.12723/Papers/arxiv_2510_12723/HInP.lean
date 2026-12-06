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

public import Papers.arxiv_2510_12723.BarTableaux
public import Papers.arxiv_2510_12723.PermCycles
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The Power-Sum Expansion of Complete Homogeneous Polysymmetric Functions

Formalizes Section 3.4 (`ssec:H-P`, `prop:H-P`, `psymTM_draft7.tex` lines 697-734) of
`arXiv:2510.12723v1` inside `namespace Papers.arxiv_2510_12723` under standard Lean axioms:

- `phiEquiv`: the monomial-preserving reading-order bijection between `ChoiceSeq d × WBT d` and
  `(α : Composition d) × KAlpha α × MarkedPRBT (PolyComp.ofComposition α)` (`phiEquiv_monom`,
  `phiEquiv_bars_perm`, `phiEquiv_symm_isStrict_iff`, `phiEquiv_symm_numRows_of_isStrict`).
- `prop:H-P` in factorial form (`[CommRing R]`), `1 / Z_δ` rational form
  (`[CommRing R] [Algebra ℚ R]`), Adams-scaled form for `evalBlock (HGen R) b`, and
  partition harmonic-mean form via `sum_inv_compProdZ_eq_inv_zPart` (`lem:z-harmonic`).
-/

public section

namespace Papers.arxiv_2510_12723

open Equiv Finset
open scoped Nat

/-! ### Reading-Order Cell Indexing and WBT Bar Splitting -/

private def finSumConsEquiv (a : ℕ) (l : List ℕ) : Fin a ⊕ Fin l.sum ≃ Fin (a :: l).sum :=
  finSumFinEquiv.trans (finCongr List.sum_cons.symm)

private def cellOrderEquiv : (bars : List Bar) → CellMark bars ≃ Fin (bars.map Bar.lenNat).sum
  | [] =>
    { toFun := fun m ↦ Fin.elim0 ⟨m.row, m.row_lt⟩
      invFun := fun i ↦ Fin.elim0 i
      left_inv := fun m ↦ absurd m.row_lt (by simp)
      right_inv := fun i ↦ Fin.elim0 i }
  | b :: bs =>
    let ih := cellOrderEquiv bs
    let e := finSumConsEquiv b.lenNat (bs.map Bar.lenNat)
    { toFun := fun ⟨r, hr, col, hcol⟩ ↦ match r with
        | 0 => e (Sum.inl ⟨col, hcol⟩)
        | r + 1 => e (Sum.inr (ih ⟨r, Nat.lt_of_succ_lt_succ hr, col, hcol⟩))
      invFun := fun i ↦ match e.symm i with
        | Sum.inl c => ⟨0, Nat.succ_pos _, c.1, c.2⟩
        | Sum.inr j => let m := ih.symm j; ⟨m.row + 1, Nat.succ_lt_succ m.row_lt, m.col, m.col_lt⟩
      left_inv := fun ⟨r, hr, col, hcol⟩ ↦ match r with
        | 0 => by dsimp only; rw [Equiv.symm_apply_apply]
        | r + 1 => by
          dsimp only; rw [Equiv.symm_apply_apply]; dsimp only; rw [ih.symm_apply_apply]
      right_inv := fun i ↦ by
        rcases h : e.symm i with c | j
        · dsimp only; rw [h]; have hinv := e.apply_symm_apply i; rwa [h] at hinv
        · dsimp only; rw [h]
          change e (Sum.inr (ih (ih.symm j))) = i
          rw [ih.apply_symm_apply]; have hinv := e.apply_symm_apply i; rwa [h] at hinv }

private theorem markedRBT_eq {d : ℕ} {M₁ M₂ : MarkedRBT d}
    (hb : M₁.toRBT.toWBT.bars = M₂.toRBT.toWBT.bars) (hm : M₁.mark.1 = M₂.mark.1) : M₁ = M₂ := by
  rcases M₁ with ⟨⟨⟨b₁, _, _⟩, _⟩, ⟨_, _⟩⟩; rcases M₂ with ⟨⟨⟨b₂, _, _⟩, _⟩, ⟨_, _⟩⟩
  dsimp only at hb hm; subst hb hm; rfl

private theorem sigma_wbtMark_eq {n : ℕ} {p₁ p₂ : Σ T : WBT n, CellMark T.bars}
    (hb : p₁.1.bars = p₂.1.bars) (hr : p₁.2.row = p₂.2.row) (hc : p₁.2.col = p₂.2.col) :
    p₁ = p₂ := by
  rcases p₁ with ⟨⟨_, _, _⟩, ⟨_, _, _, _⟩⟩; rcases p₂ with ⟨⟨_, _, _⟩, ⟨_, _, _, _⟩⟩
  dsimp only at hb hr hc; subst hb hr hc; rfl

private theorem sigma_splitRes_eq {n : ℕ}
    {q₁ q₂ : Σ l : { l : ℕ // 1 ≤ l ∧ l ≤ n }, MarkedRBT l.1 × WBT (n - l.1)}
    (hl : q₁.1.1 = q₂.1.1) (hbM : q₁.2.1.toRBT.toWBT.bars = q₂.2.1.toRBT.toWBT.bars)
    (hmM : q₁.2.1.mark.1 = q₂.2.1.mark.1) (hbT : q₁.2.2.bars = q₂.2.2.bars) : q₁ = q₂ := by
  rcases q₁ with ⟨⟨_, _, _⟩, _, _⟩; rcases q₂ with ⟨⟨_, _, _⟩, _, _⟩
  dsimp only at hl hbM hmM hbT; subst hl
  exact Sigma.ext rfl (heq_of_eq (Prod.ext (markedRBT_eq hbM hmM) (WBT.ext hbT)))

private theorem pairwise_filter_le_append_gt {l : List Bar} (hl : l.Pairwise (· ≤ ·)) (B : Bar) :
    l.filter (· ≤ B) ++ l.filter (B < ·) = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.pairwise_cons.mp hl
    by_cases hle : x ≤ B
    · simp [hle, not_lt_of_ge hle, ih hxs]
    · have hgt : B < x := lt_of_not_ge hle
      have h1 : xs.filter (· ≤ B) = [] := List.filter_eq_nil_iff.mpr fun y hy ↦ by
        simp [not_le_of_gt (lt_of_lt_of_le hgt (hx y hy))]
      have h2 : xs.filter (B < ·) = xs := List.filter_eq_self.mpr fun y hy ↦ by
        simp [lt_of_lt_of_le hgt (hx y hy)]
      simp [hle, hgt, h1, h2]

private theorem split_bars_spec {T_bars : List Bar} (hs : T_bars.Pairwise (· ≤ ·))
    {r : ℕ} (hr : r < T_bars.length) :
    T_bars = T_bars.take r ++ (T_bars.drop r).takeWhile (· == T_bars[r]'hr) ++
        (T_bars.drop r).dropWhile (· == T_bars[r]'hr) ∧
      ((T_bars.drop r).takeWhile (· == T_bars[r]'hr) =
        (T_bars[r]'hr) :: (T_bars.drop (r + 1)).takeWhile (· == T_bars[r]'hr)) ∧
      (∀ x ∈ (T_bars.drop r).takeWhile (· == T_bars[r]'hr), x = T_bars[r]'hr) ∧
      (∀ a ∈ T_bars.take r, a ≤ T_bars[r]'hr) ∧
      (∀ b ∈ (T_bars.drop r).dropWhile (· == T_bars[r]'hr), T_bars[r]'hr < b) := by
  set B := T_bars[r]'hr
  have h1 : T_bars.take r ++ T_bars.drop r = T_bars := List.take_append_drop r T_bars
  have h2 : (T_bars.drop r).takeWhile (· == B) ++ (T_bars.drop r).dropWhile (· == B) =
      T_bars.drop r := List.takeWhile_append_dropWhile
  have hrest : T_bars.drop r = B :: T_bars.drop (r + 1) := List.drop_eq_getElem_cons hr
  have hsame : (T_bars.drop r).takeWhile (· == B) =
      B :: (T_bars.drop (r + 1)).takeWhile (· == B) := by
    rw [hrest, List.takeWhile_cons, beq_self_eq_true]; rfl
  have htw : ∀ l : List Bar, ∀ x ∈ l.takeWhile (· == B), x = B := fun l ↦ by
    induction l with
    | nil => simp
    | cons y ys ih =>
      intro x hx; rw [List.takeWhile_cons] at hx
      by_cases hy : (y == B) = true
      · rw [hy] at hx
        exact (List.mem_cons.mp hx).elim (· ▸ beq_iff_eq.mp hy) (ih x)
      · simp [hy] at hx
  have habove : ∀ a ∈ T_bars.take r, a ≤ B := fun a ha ↦
    (List.pairwise_append.mp (show (T_bars.take r ++ (B :: T_bars.drop (r + 1))).Pairwise (· ≤ ·)
      from (hrest ▸ h1).symm ▸ hs)).2.2 a ha B List.mem_cons_self
  have hrest_sorted : (T_bars.drop r).Pairwise (· ≤ ·) := hs.sublist (List.drop_sublist r T_bars)
  have hrest_ge : ∀ x ∈ T_bars.drop r, B ≤ x := fun x hx ↦ by
    rw [hrest] at hx hrest_sorted
    exact (List.mem_cons.mp hx).elim (· ▸ le_rfl) ((List.pairwise_cons.mp hrest_sorted).1 x)
  have hdw : ∀ (l : List Bar), l.Pairwise (· ≤ ·) → (∀ x ∈ l, B ≤ x) →
      ∀ b ∈ l.dropWhile (· == B), B < b := fun l ↦ by
    induction l with
    | nil => simp
    | cons y ys ih =>
      intro hs' hle b hb; rw [List.dropWhile_cons] at hb
      by_cases hy : (y == B) = true
      · rw [hy] at hb
        exact ih (List.pairwise_cons.mp hs').2 (fun x hx ↦ hle x (List.mem_cons_of_mem _ hx)) b hb
      · have hBy : B < y := lt_of_le_of_ne (hle y List.mem_cons_self)
          (Ne.symm fun h ↦ hy (beq_iff_eq.mpr h))
        rcases List.mem_cons.mp (by simpa [hy] using hb) with rfl | hys
        exacts [hBy, lt_of_lt_of_le hBy ((List.pairwise_cons.mp hs').1 b hys)]
  exact ⟨by rw [List.append_assoc, h2, h1], hsame, htw _, habove, hdw _ hrest_sorted hrest_ge⟩

private theorem wbt_insert_sorted {bars : List Bar} (hs : bars.Pairwise (· ≤ ·))
    {same : List Bar} (hsame : same.Pairwise (· ≤ ·)) (B : Bar) (heq : ∀ x ∈ same, x = B) :
    (bars.filter (· ≤ B) ++ same ++ bars.filter (B < ·)).Pairwise (· ≤ ·) := by
  refine List.pairwise_append.mpr ⟨List.pairwise_append.mpr ⟨hs.filter _, hsame, fun a ha s hs' ↦
    by rw [heq s hs']; exact of_decide_eq_true (List.mem_filter.mp ha).2⟩,
    hs.filter _, fun x hx b hb ↦ ?_⟩
  have hBb : B < b := of_decide_eq_true (List.mem_filter.mp hb).2
  rcases List.mem_append.mp hx with ha | hs'
  · exact le_of_lt (lt_of_le_of_lt (of_decide_eq_true (List.mem_filter.mp ha).2) hBb)
  · rw [heq x hs']; exact le_of_lt hBb

private theorem takeWhile_append_eq_left {same below : List Bar} (hne : same ≠ [])
    (B : Bar) (h1 : ∀ x ∈ same, x = B) (h2 : ∀ b ∈ below, B < b) :
    (same ++ below).takeWhile (· == B) = same := by
  induction same with
  | nil => exact absurd rfl hne
  | cons s ss ih =>
    rw [List.cons_append, List.takeWhile_cons, beq_iff_eq.mpr (h1 s List.mem_cons_self)]
    cases ss with
    | nil => cases below with | nil => simp | cons b _ =>
      simp [beq_false_of_ne (ne_of_gt (h2 b List.mem_cons_self))]
    | cons _ _ =>
      simpa using ih (List.cons_ne_nil _ _) fun x hx ↦ h1 x (List.mem_cons_of_mem _ hx)

private theorem dropWhile_append_eq_right {same below : List Bar} (hne : same ≠ [])
    (B : Bar) (h1 : ∀ x ∈ same, x = B) (h2 : ∀ b ∈ below, B < b) :
    (same ++ below).dropWhile (· == B) = below := by
  have h := List.takeWhile_append_dropWhile (l := same ++ below) (p := (· == B))
  rw [takeWhile_append_eq_left hne B h1 h2] at h; exact (List.append_right_inj same).mp h

private def wbtSplitEquiv (n : ℕ) (_hn : 0 < n) :
    (Σ T : WBT n, CellMark T.bars) ≃
      Σ l : { l : ℕ // 1 ≤ l ∧ l ≤ n }, MarkedRBT l × WBT (n - l) where
  toFun p :=
    let T := p.1; let m := p.2; let B := T.bars[m.row]'m.row_lt
    let above := T.bars.take m.row; let rest := T.bars.drop m.row
    let same := rest.takeWhile (· == B); let below := rest.dropWhile (· == B)
    have hspec := split_bars_spec T.sorted m.row_lt
    let l := (same.map Bar.lenNat).sum
    have hbars_eq : T.bars = above ++ same ++ below := hspec.1
    have hsum_split : (above.map Bar.lenNat).sum + l + (below.map Bar.lenNat).sum = n := by
      have h := T.sum_len
      rwa [hbars_eq, List.map_append, List.map_append, List.sum_append, List.sum_append] at h
    have hl1 : 1 ≤ l := by
      change 1 ≤ (same.map Bar.lenNat).sum
      rw [show same = B :: (T.bars.drop (m.row + 1)).takeWhile (· == B) from hspec.2.1,
        List.map_cons, List.sum_cons]
      exact Nat.le_add_right_of_le B.lenNat_pos
    have hsame_sorted : same.Pairwise (· ≤ ·) :=
      (List.pairwise_append.mp (List.pairwise_append.mp (hbars_eq ▸ T.sorted)).1).2.1
    have hrem_sorted : (above ++ below).Pairwise (· ≤ ·) := T.sorted.sublist
      (hbars_eq ▸ List.append_assoc above same below ▸
        List.Sublist.append (List.Sublist.refl above) (List.sublist_append_right same below))
    have hrem_sum : ((above ++ below).map Bar.lenNat).sum = n - l := by
      rw [List.map_append, List.sum_append]; omega
    let M_rbt : RBT l :=
      ⟨⟨same, hsame_sorted, rfl⟩, (WBT.isRect_iff _).mpr fun b₁ hb₁ b₂ hb₂ ↦
        (hspec.2.2.1 b₁ hb₁).trans (hspec.2.2.1 b₂ hb₂).symm⟩
    have hmb : M_rbt.markBound = B.lenNat := by
      rw [RBT.markBound_def]
      rw [show M_rbt.toWBT.bars =
        B :: (T.bars.drop (m.row + 1)).takeWhile (· == B) from hspec.2.1]
    ⟨⟨l, hl1, by omega⟩, ⟨M_rbt, ⟨m.col, hmb.symm ▸ m.col_lt⟩⟩,
      ⟨above ++ below, hrem_sorted, hrem_sum⟩⟩
  invFun q :=
    let l := q.1.1; let hl1 := q.1.2.1; let M := q.2.1; let T_rem := q.2.2
    let same := M.toRBT.toWBT.bars
    have hne : same ≠ [] := WBT.bars_nonempty_of_pos hl1 M.toRBT.toWBT
    let B := same.head hne
    have heq : ∀ x ∈ same, x = B := fun x hx ↦
      (WBT.isRect_iff _).mp M.toRBT.isRect x hx B (List.head_mem hne)
    let above := T_rem.bars.filter (· ≤ B); let below := T_rem.bars.filter (B < ·)
    let bars := above ++ same ++ below
    have hsum : (bars.map Bar.lenNat).sum = n := by
      have h1 : (above.map Bar.lenNat).sum + (below.map Bar.lenNat).sum = n - l := by
        rw [← List.sum_append, ← List.map_append, pairwise_filter_le_append_gt T_rem.sorted B,
          T_rem.sum_len]
      have h2 : (same.map Bar.lenNat).sum = l := M.toRBT.toWBT.sum_len
      dsimp [bars]; rw [List.map_append, List.map_append, List.sum_append, List.sum_append]
      have := q.1.2.2; omega
    let T : WBT n := ⟨bars, wbt_insert_sorted T_rem.sorted M.toRBT.toWBT.sorted B heq, hsum⟩
    have hrow : above.length < bars.length := by
      have := List.length_pos_iff.mpr hne; dsimp [bars]; simp only [List.length_append]; omega
    have hbar_at : bars[above.length]'hrow = B := by
      have hspos := List.length_pos_iff.mpr hne
      have hs0 : same[0]'hspos = B := (List.head_eq_getElem_zero hne).symm
      dsimp [bars]; simp only [List.append_assoc, List.getElem_append_right (le_refl _),
        Nat.sub_self, List.getElem_append_left hspos, hs0]
    have hmb : M.toRBT.markBound = B.lenNat := by
      cases hs : same with
      | nil => exact absurd hs hne
      | cons b _ =>
        have hBb : b = B := heq b (hs ▸ List.mem_cons_self)
        rw [RBT.markBound_def]; simp [same, hs, hBb]
    ⟨T, ⟨above.length, hrow, M.mark.1, by
      change M.mark.1 < bars[above.length].lenNat; rw [hbar_at, ← hmb]; exact M.mark.2⟩⟩
  left_inv p := by
    rcases p with ⟨T, m⟩
    have hspec := split_bars_spec T.sorted m.row_lt
    set B := T.bars[m.row]'m.row_lt; set above := T.bars.take m.row
    set same := (T.bars.drop m.row).takeWhile (· == B)
    set below := (T.bars.drop m.row).dropWhile (· == B)
    have hne : same ≠ [] := by rw [hspec.2.1]; exact List.cons_ne_nil _ _
    have hB' : same.head hne = B := hspec.2.2.1 _ (List.head_mem hne)
    have hflt1 : (above ++ below).filter (· ≤ B) = above := by
      rw [List.filter_append, List.filter_eq_self.mpr fun a ha ↦ by simp [hspec.2.2.2.1 a ha],
        List.filter_eq_nil_iff.mpr fun b hb ↦ by simp [not_le_of_gt (hspec.2.2.2.2 b hb)],
        List.append_nil]
    have hflt2 : (above ++ below).filter (B < ·) = below := by
      rw [List.filter_append, List.filter_eq_nil_iff.mpr fun a ha ↦ by
        simp [not_lt_of_ge (hspec.2.2.2.1 a ha)], List.filter_eq_self.mpr fun b hb ↦ by
        simp [hspec.2.2.2.2 b hb], List.nil_append]
    have hbars_eq : (above ++ below).filter (· ≤ same.head hne) ++ same ++
        (above ++ below).filter (same.head hne < ·) = T.bars := by
      rw [hB', hflt1, hflt2]; exact hspec.1.symm
    have hrow_eq : ((above ++ below).filter (· ≤ same.head hne)).length = m.row := by
      rw [hB', hflt1]; exact List.length_take_of_le m.row_lt.le
    exact sigma_wbtMark_eq hbars_eq hrow_eq rfl
  right_inv q := by
    rcases q with ⟨⟨l, hl1, _⟩, M, T_rem⟩
    set same := M.toRBT.toWBT.bars
    have hne : same ≠ [] := WBT.bars_nonempty_of_pos hl1 M.toRBT.toWBT
    set B := same.head hne
    have heq : ∀ x ∈ same, x = B := fun x hx ↦
      (WBT.isRect_iff _).mp M.toRBT.isRect x hx B (List.head_mem hne)
    set above := T_rem.bars.filter (· ≤ B); set below := T_rem.bars.filter (B < ·)
    let bars := above ++ same ++ below
    have hrow : above.length < bars.length := by
      have := List.length_pos_iff.mpr hne; dsimp [bars]; simp only [List.length_append]; omega
    have hbar_at : bars[above.length]'hrow = B := by
      have hspos := List.length_pos_iff.mpr hne
      have hs0 : same[0]'hspos = B := (List.head_eq_getElem_zero hne).symm
      dsimp [bars]; simp only [List.append_assoc, List.getElem_append_right (le_refl _),
        Nat.sub_self, List.getElem_append_left hspos, hs0]
    have htake : bars.take above.length = above := by
      dsimp [bars]; rw [List.append_assoc, List.take_left]
    have hdrop : bars.drop above.length = same ++ below := by
      dsimp [bars]; rw [List.append_assoc, List.drop_left]
    have htw' : (bars.drop above.length).takeWhile (· == bars[above.length]'hrow) = same := by
      rw [hdrop, hbar_at]
      exact takeWhile_append_eq_left hne B heq
        fun _ hb ↦ of_decide_eq_true (List.mem_filter.mp hb).2
    have hdw' : (bars.drop above.length).dropWhile (· == bars[above.length]'hrow) = below := by
      rw [hdrop, hbar_at]
      exact dropWhile_append_eq_right hne B heq
        fun _ hb ↦ of_decide_eq_true (List.mem_filter.mp hb).2
    have hl_eq : ((bars.drop above.length).takeWhile
        (· == bars[above.length]'hrow) |>.map Bar.lenNat).sum = l := by
      rw [htw']; exact M.toRBT.toWBT.sum_len
    have htrem_eq : bars.take above.length ++ (bars.drop above.length).dropWhile
        (· == bars[above.length]'hrow) = T_rem.bars := by
      rw [htake, hdw']; exact pairwise_filter_le_append_gt T_rem.sorted B
    exact sigma_splitRes_eq hl_eq htw' rfl htrem_eq

private theorem wbtSplitEquiv_bars_perm {n : ℕ} (hn : 0 < n) (p : Σ T : WBT n, CellMark T.bars) :
    p.1.bars.Perm
      ((wbtSplitEquiv n hn p).2.1.toRBT.toWBT.bars ++ (wbtSplitEquiv n hn p).2.2.bars) := by
  have h := (split_bars_spec p.1.sorted p.2.row_lt).1
  rw [h, List.append_assoc]
  exact List.perm_append_comm.trans
    (by rw [List.append_assoc]; exact List.Perm.append_left _ List.perm_append_comm)

/-! ### Choice Sequences, Canonical Cycle Lists, and Inductive Bijection -/

private def choiceSeqSplit (n l : ℕ) (hl1 : 1 ≤ l) (hln : l ≤ n) :
    ChoiceSeq n ≃ Fin n × ((j : Fin (l - 1)) → Fin ((n - 1) - j.1)) × ChoiceSeq (n - l) where
  toFun c :=
    ((c ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩).cast (Nat.sub_add_cancel (by omega)),
      fun j ↦ ⟨(c ⟨n - 2 - j.1, by omega⟩).1, by
        have hc : (c ⟨n - 2 - j.1, by omega⟩).1 < (n - 2 - j.1) + 1 := (c _).isLt; omega⟩,
      fun i ↦ c ⟨i.1, by omega⟩)
  invFun p i :=
    if h1 : i.1 < n - l then ⟨(p.2.2 ⟨i.1, h1⟩).1, (p.2.2 ⟨i.1, h1⟩).isLt⟩
    else if h2 : i.1 < n - 1 then
      ⟨(p.2.1 ⟨n - 2 - i.1, by omega⟩).1, by
        have hf : (p.2.1 ⟨n - 2 - i.1, by omega⟩).1 < (n - 1) - (n - 2 - i.1) := (p.2.1 _).isLt
        omega⟩
    else ⟨p.1.1, by have := p.1.isLt; omega⟩
  left_inv c := funext fun i ↦ Fin.ext <| by
    dsimp only; split_ifs with h1 h2
    · rfl
    · exact congrArg (fun k : Fin n ↦ (c k).1) (Fin.ext (by dsimp only; omega))
    · exact congrArg (fun k : Fin n ↦ (c k).1) (Fin.ext (by dsimp only; omega))
  right_inv p := by
    rcases p with ⟨pos, f, cSub⟩
    refine Prod.ext (Fin.ext ?_)
      (Prod.ext (funext fun j ↦ Fin.ext ?_) (funext fun i ↦ Fin.ext ?_))
    · simp [show ¬ (n - 1 < n - l) by omega]
    · have h1 : ¬ (n - 2 - j.1 < n - l) := by omega
      have h2 : n - 2 - j.1 < n - 1 := by omega
      dsimp only; rw [dite_eq_right h1, dite_eq_left h2]
      exact congrArg (fun k : Fin (l - 1) ↦ (f k).1) (Fin.ext (by dsimp only; omega))
    · simp [i.isLt]

@[ext] private structure CycleRBTItem (n : ℕ) where
  len : ℕ
  cyc : List (Fin n)
  cyc_len : cyc.length = len
  rbt : MarkedRBT len

private def CycleRBTItem.map {m n : ℕ} (f : Fin m → Fin n) (x : CycleRBTItem m) :
    CycleRBTItem n :=
  ⟨x.len, x.cyc.map f, by simp [x.cyc_len], x.rbt⟩

private theorem CycleRBTItem.map_cast_rfl {n : ℕ} (h : n = n) (x : CycleRBTItem n) :
    x.map (Fin.cast h) = x :=
  CycleRBTItem.ext rfl (by simp [CycleRBTItem.map]) HEq.rfl

@[ext] private structure CanonCycleRBTs (n : ℕ) where
  items : List (CycleRBTItem n)
  isCanon : IsCanonCycleLists (items.map CycleRBTItem.cyc)

private instance instUniqueCanonCycleRBTsZero : Unique (CanonCycleRBTs 0) where
  default := ⟨[], ⟨by simp, by simp, List.sortedGT_nil, List.nodup_nil, fun x ↦ Fin.elim0 x⟩⟩
  uniq r := by
    ext1; cases h : r.items with
    | nil => rfl
    | cons x _ =>
      have := r.isCanon.nonempty x.cyc (h ▸ List.mem_map_of_mem List.mem_cons_self)
      rcases List.exists_mem_of_ne_nil _ this with ⟨z, _⟩; exact Fin.elim0 z

private theorem canonCycleRBTs_last_spec {n : ℕ} (hn : 0 < n) (r : CanonCycleRBTs n) :
    r.items ≠ [] ∧ ∀ hne : r.items ≠ [],
      let last := r.items.getLast hne
      ∃ hcyc : last.cyc ≠ [], last.cyc.head hcyc = ⟨0, hn⟩ ∧ 1 ≤ last.len ∧ last.len ≤ n := by
  let cs := r.items.map CycleRBTItem.cyc
  have hmem0 : ⟨0, hn⟩ ∈ cs.flatten := r.isCanon.mem_flatten ⟨0, hn⟩
  have hne_cs : cs ≠ [] := fun h ↦ by simp [h] at hmem0
  have hne : r.items ≠ [] := fun h ↦ hne_cs (by simp [cs, h])
  refine ⟨hne, fun hne' ↦ ?_⟩
  let last := r.items.getLast hne'
  have hlast_cs : last.cyc = cs.getLast hne_cs := (List.getLast_map hne_cs).symm
  have hcyc : last.cyc ≠ [] := r.isCanon.nonempty _ (hlast_cs ▸ List.getLast_mem hne_cs)
  refine ⟨hcyc, ?_, by rw [← last.cyc_len]; exact List.length_pos_iff.mpr hcyc, ?_⟩
  · obtain ⟨cyc₀, hcyc₀, h0⟩ := List.mem_flatten.mp hmem0
    have hcyc₀_ne := r.isCanon.nonempty cyc₀ hcyc₀
    have hhead₀ : cyc₀.head hcyc₀_ne = ⟨0, hn⟩ :=
      Fin.ext (Nat.eq_zero_of_le_zero (r.isCanon.head_min cyc₀ hcyc₀ hcyc₀_ne ⟨0, hn⟩ h0))
    by_cases hlast : cyc₀ = cs.getLast hne_cs
    · exact Option.some.inj (by rw [← List.head?_eq_some_head hcyc, hlast_cs, ← hlast,
        List.head?_eq_some_head hcyc₀_ne, hhead₀])
    · have hmem_dl : cyc₀ ∈ cs.dropLast := by
        have hs := List.dropLast_append_getLast hne_cs
        rw [← hs, List.mem_append, List.mem_singleton] at hcyc₀
        exact hcyc₀.resolve_right hlast
      have hfm : cs.filterMap List.head? = cs.dropLast.filterMap List.head? ++
          [(cs.getLast hne_cs).head (r.isCanon.nonempty _ (List.getLast_mem hne_cs))] := by
        conv_lhs => rw [← List.dropLast_append_getLast hne_cs]
        simp [List.filterMap_append,
          List.head?_eq_some_head (r.isCanon.nonempty _ (List.getLast_mem hne_cs))]
      have hgt := (List.pairwise_append.mp (hfm ▸ r.isCanon.heads_sortedGT.pairwise)).2.2 ⟨0, hn⟩
        (List.mem_filterMap.mpr ⟨cyc₀, hmem_dl, by rw [List.head?_eq_some_head hcyc₀_ne, hhead₀]⟩)
        _ List.mem_cons_self
      exact absurd (Fin.lt_def.mp hgt) (Nat.not_lt_zero _)
  · rw [← last.cyc_len]
    have hnd := (List.nodup_flatten.mp r.isCanon.flatten_nodup).1 _
      (hlast_cs ▸ List.getLast_mem hne_cs)
    calc last.cyc.length = last.cyc.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
      _ = n := Finset.card_fin n

private def natToFin (n : ℕ) (hn : 0 < n) (x : ℕ) : Fin n :=
  if hx : x < n then ⟨x, hx⟩ else ⟨0, hn⟩

private theorem natToFin_coe {n : ℕ} (hn : 0 < n) {x : ℕ} (hx : x < n) :
    (natToFin n hn x).1 = x := by simp [natToFin, hx]

private theorem isCanon_lift {m n : ℕ} (hn : 0 < n) {S_rem : Finset (Fin n)}
    (_hS : S_rem.card = m) (e : Fin m ≃o ↥S_rem) {cs_rem : List (List (Fin m))}
    (hcan : IsCanonCycleLists cs_rem) {C₁ : List (Fin n)} (hC₁_ne : C₁ ≠ []) (hC₁_nd : C₁.Nodup)
    (hC₁_head : C₁.head hC₁_ne = ⟨0, hn⟩) (hS_eq : S_rem = Finset.univ \ C₁.toFinset) :
    IsCanonCycleLists (cs_rem.map (List.map (fun y ↦ (e y).1)) ++ [C₁]) := by
  have f_inj : Function.Injective (fun y : Fin m ↦ (e y).1) :=
    Subtype.val_injective.comp e.injective
  have hfm : ∀ l : List (List (Fin m)),
      (l.map (List.map (fun y ↦ (e y).1))).filterMap List.head? =
        (l.filterMap List.head?).map (fun y ↦ (e y).1) :=
    List.rec rfl fun u _ ih ↦ by cases u <;> simp [List.filterMap_cons, ih]
  have hflat : ∀ l : List (List (Fin m)),
      (l.map (List.map (fun y ↦ (e y).1))).flatten = l.flatten.map (fun y ↦ (e y).1) :=
    List.rec rfl fun u _ ih ↦ by
      rw [List.map_cons, List.flatten_cons, List.flatten_cons, List.map_append, ih]
  refine ⟨fun u hu ↦ ?_, fun u hu hu_ne y hy ↦ ?_, ?_, ?_, fun x ↦ ?_⟩
  · rcases List.mem_append.mp hu with hu' | hu'
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu'; simp [hcan.nonempty v hv]
    · exact List.mem_singleton.mp hu' ▸ hC₁_ne
  · rcases List.mem_append.mp hu with hu' | hu'
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu'; obtain ⟨z, hzv, rfl⟩ := List.mem_map.mp hy
      rw [List.head_map]; exact Subtype.coe_le_coe.mpr (e.le_iff_le.mpr
        (hcan.head_min v hv (hcan.nonempty v hv) z hzv))
    · have huc : u = C₁ := List.mem_singleton.mp hu'
      subst huc; rw [hC₁_head]; exact Nat.zero_le y.1
  · rw [List.filterMap_append, hfm, show [C₁].filterMap List.head? = [C₁.head hC₁_ne] by
      simp [List.head?_eq_some_head hC₁_ne], hC₁_head]
    refine (List.pairwise_append.mpr ⟨List.pairwise_map.mpr
      (hcan.heads_sortedGT.pairwise.imp fun hgt ↦ e.lt_iff_lt.mpr hgt),
      List.pairwise_singleton _ _, fun a ha b hb ↦ ?_⟩).sortedGT
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp ha; rw [List.mem_singleton.mp hb]
    have hz_mem : (e z).1 ∈ Finset.univ \ C₁.toFinset := hS_eq ▸ (e z).2
    rw [Finset.mem_sdiff, List.mem_toFinset] at hz_mem
    have hne0 : (e z).1 ≠ ⟨0, hn⟩ := fun h0 ↦
      hz_mem.2 (h0 ▸ hC₁_head ▸ List.head_mem hC₁_ne)
    exact Fin.lt_def.mpr (Nat.pos_of_ne_zero fun h0 ↦ hne0 (Fin.ext h0))
  · rw [List.flatten_append, List.flatten_singleton, hflat, List.nodup_append']
    refine ⟨hcan.flatten_nodup.map f_inj, hC₁_nd, fun x hx₁ hx₂ ↦ ?_⟩
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hx₁
    have hz_mem : (e z).1 ∈ Finset.univ \ C₁.toFinset := hS_eq ▸ (e z).2
    rw [Finset.mem_sdiff, List.mem_toFinset] at hz_mem; exact hz_mem.2 hx₂
  · rw [List.mem_flatten]
    by_cases hxC : x ∈ C₁
    · exact ⟨C₁, List.mem_append_right _ List.mem_cons_self, hxC⟩
    · have hxS : x ∈ S_rem := by
        rw [hS_eq, Finset.mem_sdiff, List.mem_toFinset]; exact ⟨mem_univ _, hxC⟩
      obtain ⟨v, hv, hxv⟩ := List.mem_flatten.mp (hcan.mem_flatten (e.symm ⟨x, hxS⟩))
      exact ⟨v.map (fun y ↦ (e y).1), List.mem_append_left _ (List.mem_map_of_mem hv),
        List.mem_map.mpr ⟨e.symm ⟨x, hxS⟩, hxv, congrArg Subtype.val (e.apply_symm_apply _)⟩⟩

private theorem isCanon_drop {m n : ℕ} (hpos : 0 < m) {S_rem : Finset (Fin n)}
    (_hS : S_rem.card = m) (e : Fin m ≃o ↥S_rem) {cs_init : List (List (Fin n))}
    {C₁ : List (Fin n)} (hcan : IsCanonCycleLists (cs_init ++ [C₁]))
    (hS_eq : S_rem = Finset.univ \ C₁.toFinset) :
    let g : Fin n → Fin m := fun x ↦ if hx : x ∈ S_rem then e.symm ⟨x, hx⟩ else ⟨0, hpos⟩
    IsCanonCycleLists (cs_init.map (List.map g)) := by
  intro g
  have hsub_S : ∀ x ∈ cs_init.flatten, x ∈ S_rem := fun x hx ↦ by
    have hnd := List.nodup_append.mp (by simpa using hcan.flatten_nodup)
    rw [hS_eq, Finset.mem_sdiff, List.mem_toFinset]
    exact ⟨mem_univ _, fun hy ↦ hnd.2.2 x hx x hy rfl⟩
  have hg_mem : ∀ {x : Fin n} (hx : x ∈ S_rem), g x = e.symm ⟨x, hx⟩ := fun hx ↦ dite_eq_left hx
  have hg_inj : ∀ x ∈ cs_init.flatten, ∀ y ∈ cs_init.flatten, g x = g y → x = y := by
    intro x hx y hy hxy
    rw [hg_mem (hsub_S x hx), hg_mem (hsub_S y hy)] at hxy
    exact congrArg Subtype.val (e.symm.injective hxy)
  have hfm : ∀ l : List (List (Fin n)),
      (l.map (List.map g)).filterMap List.head? = (l.filterMap List.head?).map g :=
    List.rec rfl fun u _ ih ↦ by cases u <;> simp [List.filterMap_cons, ih]
  have hflat : ∀ l : List (List (Fin n)), (l.map (List.map g)).flatten = l.flatten.map g :=
    List.rec rfl fun u _ ih ↦ by
      rw [List.map_cons, List.flatten_cons, List.flatten_cons, List.map_append, ih]
  refine ⟨fun u hu ↦ ?_, fun u hu hu_ne y hy ↦ ?_, ?_, ?_, fun z ↦ ?_⟩
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu; simp [hcan.nonempty v (List.mem_append_left _ hv)]
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu; obtain ⟨x, hxv, rfl⟩ := List.mem_map.mp hy
    have hv_ne := hcan.nonempty v (List.mem_append_left _ hv)
    have hxh : v.head hv_ne ∈ cs_init.flatten := List.mem_flatten.mpr ⟨v, hv, List.head_mem hv_ne⟩
    have hxf : x ∈ cs_init.flatten := List.mem_flatten.mpr ⟨v, hv, hxv⟩
    rw [List.head_map, hg_mem (hsub_S _ hxh), hg_mem (hsub_S _ hxf)]
    exact e.symm.le_iff_le.mpr (Subtype.mk_le_mk.mpr
      (hcan.head_min v (List.mem_append_left _ hv) hv_ne x hxv))
  · rw [hfm]
    have hfm_sub : (cs_init.filterMap List.head?).Pairwise (· > ·) :=
      (List.pairwise_append.mp (List.filterMap_append ▸ hcan.heads_sortedGT.pairwise)).1
    have hfm_mem : ∀ a ∈ cs_init.filterMap List.head?, a ∈ S_rem := fun a ha ↦ by
      obtain ⟨v, hv, hva⟩ := List.mem_filterMap.mp ha
      have hv_ne := hcan.nonempty v (List.mem_append_left _ hv)
      rw [List.head?_eq_some_head hv_ne] at hva
      exact hsub_S a (List.mem_flatten.mpr ⟨v, hv, Option.some.inj hva ▸ List.head_mem hv_ne⟩)
    refine (List.pairwise_map.mpr (List.Pairwise.imp_of_mem (fun {a b} ha hb hab ↦ ?_)
      hfm_sub)).sortedGT
    rw [hg_mem (hfm_mem a ha), hg_mem (hfm_mem b hb)]; exact e.symm.lt_iff_lt.mpr hab
  · rw [hflat]; exact (List.nodup_append.mp (by simpa using hcan.flatten_nodup)).1.map_on hg_inj
  · rw [hflat, List.mem_map]
    have hzS : (e z).1 ∈ S_rem := (e z).2
    have hz' : (e z).1 ∈ Finset.univ \ C₁.toFinset := Eq.mp (congrArg ((e z).1 ∈ ·) hS_eq) hzS
    have hz_nC : (e z).1 ∉ C₁ := fun h ↦
      (Finset.mem_sdiff.mp hz').2 (List.mem_toFinset.mpr h)
    have hfl := hcan.mem_flatten (e z).1
    rw [List.flatten_append, List.flatten_singleton, List.mem_append] at hfl
    exact ⟨(e z).1, hfl.resolve_right hz_nC, by rw [hg_mem hzS, e.symm_apply_apply]⟩

private theorem sigma_canonSplit_eq {n : ℕ}
    {q₁ q₂ : Σ l : { l : ℕ // 1 ≤ l ∧ l ≤ n },
      { xs : List ℕ // xs.length = l.1 - 1 ∧ xs.Nodup ∧ ∀ x ∈ xs, x ∈ (Finset.range n).erase 0 } ×
        MarkedRBT l.1 × CanonCycleRBTs (n - l.1)}
    (hl : q₁.1.1 = q₂.1.1) (hxs : q₁.2.1.1 = q₂.2.1.1)
    (hbM : q₁.2.2.1.toRBT.toWBT.bars = q₂.2.2.1.toRBT.toWBT.bars)
    (hmM : q₁.2.2.1.mark.1 = q₂.2.2.1.mark.1)
    (hrem : ∀ h : n - q₁.1.1 = n - q₂.1.1,
      q₁.2.2.2.items.map (CycleRBTItem.map (Fin.cast h)) = q₂.2.2.2.items) : q₁ = q₂ := by
  rcases q₁ with ⟨⟨_, _, _⟩, _, _, r₁⟩; rcases q₂ with ⟨⟨_, _, _⟩, _, _, r₂⟩
  dsimp only at hl hxs hbM hmM; subst hl
  have hr : r₁ = r₂ := CanonCycleRBTs.ext <| by
    have h := hrem rfl
    rwa [List.map_congr_left (fun x _ ↦ x.map_cast_rfl rfl), List.map_id'] at h
  exact Sigma.ext rfl (heq_of_eq (Prod.ext (Subtype.ext hxs)
    (Prod.ext (markedRBT_eq hbM hmM) hr)))

private def mkCycleWithZero (n : ℕ) (hn : 0 < n) (xs : List ℕ) : List (Fin n) :=
  ⟨0, hn⟩ :: xs.map (natToFin n hn)

private theorem mkCycleWithZero_length {n l : ℕ} (hn : 0 < n) (hl : 1 ≤ l)
    {xs : List ℕ} (hxs : xs.length = l - 1) : (mkCycleWithZero n hn xs).length = l := by
  simp [mkCycleWithZero, hxs]; omega

private theorem mkCycleWithZero_nodup {n : ℕ} (hn : 0 < n) {xs : List ℕ}
    (hnd : xs.Nodup) (hmem : ∀ x ∈ xs, x ∈ (Finset.range n).erase 0) :
    (mkCycleWithZero n hn xs).Nodup :=
  List.nodup_cons.mpr ⟨fun hm ↦ by
    obtain ⟨x, hx, h0⟩ := List.mem_map.mp hm; have hxm := hmem x hx
    have h0v := congrArg Fin.val h0
    rw [natToFin_coe hn (Finset.mem_range.mp (Finset.mem_erase.mp hxm).2)] at h0v
    exact (Finset.mem_erase.mp hxm).1 h0v,
    hnd.map_on fun x hx y hy hxy ↦ by
      have h := congrArg Fin.val hxy
      rwa [natToFin_coe hn (Finset.mem_range.mp (Finset.mem_erase.mp (hmem x hx)).2),
        natToFin_coe hn (Finset.mem_range.mp (Finset.mem_erase.mp (hmem y hy)).2)] at h⟩

private theorem card_univ_sdiff_eq {n l : ℕ} {C : List (Fin n)}
    (hnd : C.Nodup) (hlen : C.length = l) : (Finset.univ \ C.toFinset).card = n - l := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
    List.toFinset_card_of_nodup hnd, hlen]

private theorem isCanon_drop_items {m n : ℕ} (hpos : 0 < m) {S_rem : Finset (Fin n)}
    (hS : S_rem.card = m) (e : Fin m ≃o ↥S_rem) {init : List (CycleRBTItem n)}
    {last : CycleRBTItem n}
    (hcan : IsCanonCycleLists (init.map CycleRBTItem.cyc ++ [last.cyc]))
    (hS_eq : S_rem = Finset.univ \ last.cyc.toFinset) :
    IsCanonCycleLists ((init.map (CycleRBTItem.map fun x ↦
      if hx : x ∈ S_rem then e.symm ⟨x, hx⟩ else ⟨0, hpos⟩)).map CycleRBTItem.cyc) := by
  rw [List.map_map]; have hc := isCanon_drop hpos hS e hcan hS_eq
  dsimp only at hc; rwa [List.map_map] at hc

private theorem isCanon_lift_items {m n : ℕ} (hn : 0 < n) {S_rem : Finset (Fin n)}
    (hS : S_rem.card = m) (e : Fin m ≃o ↥S_rem) {items : List (CycleRBTItem m)}
    (hcan : IsCanonCycleLists (items.map CycleRBTItem.cyc)) {last : CycleRBTItem n}
    (hC₁_ne : last.cyc ≠ []) (hC₁_nd : last.cyc.Nodup)
    (hC₁_head : last.cyc.head hC₁_ne = ⟨0, hn⟩)
    (hS_eq : S_rem = Finset.univ \ last.cyc.toFinset) :
    IsCanonCycleLists
      ((items.map (CycleRBTItem.map fun y ↦ (e y).1) ++ [last]).map CycleRBTItem.cyc) := by
  rw [List.map_append, List.map_singleton, List.map_map]
  have hc := isCanon_lift hn hS e hcan hC₁_ne hC₁_nd hC₁_head hS_eq
  rwa [List.map_map] at hc

private def emptyCanonCycleRBTs (m : ℕ) (hm : m = 0) : CanonCycleRBTs m :=
  ⟨[], ⟨by simp, by simp, List.sortedGT_nil, List.nodup_nil,
    fun x ↦ absurd x.isLt (by omega)⟩⟩

private theorem list_map_eq_self {α : Type*} {f : α → α} {l : List α} (h : ∀ x ∈ l, f x = x) :
    l.map f = l := (List.map_congr_left h).trans (List.map_id' _)

private def canonLast {n : ℕ} (hn : 0 < n) (r : CanonCycleRBTs n) : CycleRBTItem n :=
  r.items.getLast (canonCycleRBTs_last_spec hn r).1

private theorem canonLast_spec {n : ℕ} (hn : 0 < n) (r : CanonCycleRBTs n) :
    ∃ hcyc : (canonLast hn r).cyc ≠ [], (canonLast hn r).cyc.head hcyc = ⟨0, hn⟩ ∧
      1 ≤ (canonLast hn r).len ∧ (canonLast hn r).len ≤ n := (canonCycleRBTs_last_spec hn r).2 _

private theorem canonLast_cyc_nodup {n : ℕ} (hn : 0 < n) (r : CanonCycleRBTs n) :
    (canonLast hn r).cyc.Nodup :=
  (List.nodup_flatten.mp r.isCanon.flatten_nodup).1 (canonLast hn r).cyc
    (List.mem_map.mpr ⟨canonLast hn r, List.getLast_mem _, rfl⟩)

private def canonSplitToFun (n : ℕ) (hn : 0 < n) (r : CanonCycleRBTs n) :
    Σ l : { l : ℕ // 1 ≤ l ∧ l ≤ n },
      { xs : List ℕ // xs.length = l.1 - 1 ∧ xs.Nodup ∧
          ∀ x ∈ xs, x ∈ (Finset.range n).erase 0 } ×
        MarkedRBT l.1 × CanonCycleRBTs (n - l.1) :=
  let hspec := canonCycleRBTs_last_spec hn r; let hne : r.items ≠ [] := hspec.1
  let last := canonLast hn r; let init := r.items.dropLast; let hl_spec := canonLast_spec hn r
  let hcyc_ne : last.cyc ≠ [] := hl_spec.1
  let hhead : last.cyc.head hcyc_ne = ⟨0, hn⟩ := hl_spec.2.1
  let xs : List ℕ := last.cyc.tail.map Fin.val
  let hnd_cyc : last.cyc.Nodup := canonLast_cyc_nodup hn r
  let hxs_len : xs.length = last.len - 1 := by simp [xs, List.length_tail, last.cyc_len]
  let hxs_nd : xs.Nodup := (List.nodup_cons.mp (List.cons_head_tail hcyc_ne ▸ hnd_cyc)).2.map
    Fin.val_injective
  let hxs_mem : ∀ x ∈ xs, x ∈ (Finset.range n).erase 0 := fun x hx ↦ by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    refine Finset.mem_erase.mpr ⟨fun hy0 ↦ ?_, Finset.mem_range.mpr y.isLt⟩
    have h0nd := (List.nodup_cons.mp (List.cons_head_tail hcyc_ne ▸ hnd_cyc)).1
    rw [show y = ⟨0, hn⟩ from Fin.ext hy0, ← hhead] at hy; exact h0nd hy
  let r_rem : CanonCycleRBTs (n - last.len) :=
    if hpos : 0 < n - last.len then
      let S_rem : Finset (Fin n) := Finset.univ \ last.cyc.toFinset
      let hS : S_rem.card = n - last.len := card_univ_sdiff_eq hnd_cyc last.cyc_len
      let e := S_rem.orderIsoOfFin hS
      let g : Fin n → Fin (n - last.len) :=
        fun x ↦ if hx : x ∈ S_rem then e.symm ⟨x, hx⟩ else ⟨0, hpos⟩
      let hcan : IsCanonCycleLists (init.map CycleRBTItem.cyc ++ [last.cyc]) := by
        have h := r.isCanon; rw [← List.dropLast_append_getLast hne] at h
        simpa [init, last, canonLast, List.map_append] using h
      ⟨init.map (CycleRBTItem.map g), isCanon_drop_items hpos hS e hcan rfl⟩
    else emptyCanonCycleRBTs (n - last.len) (by omega)
  ⟨⟨last.len, hl_spec.2.2.1, hl_spec.2.2.2⟩, ⟨xs, hxs_len, hxs_nd, hxs_mem⟩, last.rbt, r_rem⟩

private def canonSplitInvFun (n : ℕ) (hn : 0 < n)
    (q : Σ l : { l : ℕ // 1 ≤ l ∧ l ≤ n },
      { xs : List ℕ // xs.length = l.1 - 1 ∧ xs.Nodup ∧
          ∀ x ∈ xs, x ∈ (Finset.range n).erase 0 } ×
        MarkedRBT l.1 × CanonCycleRBTs (n - l.1)) : CanonCycleRBTs n :=
  let l := q.1.1; let xs := q.2.1; let M := q.2.2.1; let r_rem := q.2.2.2
  let C₁ := mkCycleWithZero n hn xs.1
  let hC₁_len : C₁.length = l := mkCycleWithZero_length hn q.1.2.1 xs.2.1
  let hC₁_nd : C₁.Nodup := mkCycleWithZero_nodup hn xs.2.2.1 xs.2.2.2
  let S_rem : Finset (Fin n) := Finset.univ \ C₁.toFinset
  let hS : S_rem.card = n - l := card_univ_sdiff_eq hC₁_nd hC₁_len
  let e := S_rem.orderIsoOfFin hS
  ⟨r_rem.items.map (CycleRBTItem.map fun y ↦ (e y).1) ++ [⟨l, C₁, hC₁_len, M⟩],
    isCanon_lift_items hn hS e r_rem.isCanon (List.cons_ne_nil _ _) hC₁_nd rfl rfl⟩

private theorem canonSplitInvFun_items {n : ℕ} (hn : 0 < n)
    (l : ℕ) (hl1 : 1 ≤ l) (hln : l ≤ n)
    (xs : { xs : List ℕ // xs.length = l - 1 ∧ xs.Nodup ∧
      ∀ x ∈ xs, x ∈ (Finset.range n).erase 0 })
    (M : MarkedRBT l) (r_rem : CanonCycleRBTs (n - l)) :
    (canonSplitInvFun n hn ⟨⟨l, hl1, hln⟩, xs, M, r_rem⟩).items =
      r_rem.items.map (CycleRBTItem.map fun y ↦
        ((Finset.univ \ (mkCycleWithZero n hn xs.1).toFinset).orderIsoOfFin
          (card_univ_sdiff_eq (mkCycleWithZero_nodup hn xs.2.2.1 xs.2.2.2)
            (mkCycleWithZero_length hn hl1 xs.2.1)) y).1) ++
        [⟨l, mkCycleWithZero n hn xs.1, mkCycleWithZero_length hn hl1 xs.2.1, M⟩] := rfl

private theorem canonSplitToFun_rem_cast_pos {n m : ℕ} (hn : 0 < n) (r : CanonCycleRBTs n)
    (hpos : 0 < n - (canonLast hn r).len) (h : n - (canonSplitToFun n hn r).1.1 = m)
    (h' : n - (canonLast hn r).len = m) :
    (canonSplitToFun n hn r).2.2.2.items.map (CycleRBTItem.map (Fin.cast h)) =
      (r.items.dropLast.map (CycleRBTItem.map fun x ↦
        if hx : x ∈ Finset.univ \ (canonLast hn r).cyc.toFinset then
          ((Finset.univ \ (canonLast hn r).cyc.toFinset).orderIsoOfFin
            (card_univ_sdiff_eq (canonLast_cyc_nodup hn r)
              (canonLast hn r).cyc_len)).symm ⟨x, hx⟩
        else ⟨0, hpos⟩)).map (CycleRBTItem.map (Fin.cast h')) := by
  dsimp only [canonSplitToFun]; rw [dite_eq_left hpos]

private def canonCycleRBTsSplit (n : ℕ) (hn : 0 < n) :
    CanonCycleRBTs n ≃
      Σ l : { l : ℕ // 1 ≤ l ∧ l ≤ n },
        { xs : List ℕ // xs.length = l.1 - 1 ∧ xs.Nodup ∧
            ∀ x ∈ xs, x ∈ (Finset.range n).erase 0 } ×
          MarkedRBT l.1 × CanonCycleRBTs (n - l.1) where
  toFun := canonSplitToFun n hn
  invFun := canonSplitInvFun n hn
  left_inv r := by
    ext1; dsimp only [canonSplitToFun]
    have hspec := canonCycleRBTs_last_spec hn r; have hne : r.items ≠ [] := hspec.1
    set last := canonLast hn r; set init := r.items.dropLast
    have hl_spec := canonLast_spec hn r; have hcyc_ne := hl_spec.1; have hhead := hl_spec.2.1
    rw [canonSplitInvFun_items hn last.len hl_spec.2.2.1 hl_spec.2.2.2]
    have hC₁ : mkCycleWithZero n hn (last.cyc.tail.map Fin.val) = last.cyc := by
      dsimp [mkCycleWithZero]; rw [List.map_map]
      rw [show natToFin n hn ∘ Fin.val = id from funext fun x ↦ Fin.ext (natToFin_coe hn x.isLt),
        List.map_id, ← hhead, List.cons_head_tail]
    have hnd_cyc := canonLast_cyc_nodup hn r
    have hlast_eq : ∀ (hlen : (mkCycleWithZero n hn (last.cyc.tail.map Fin.val)).length =
        last.len), (⟨last.len, _, hlen, last.rbt⟩ : CycleRBTItem n) = last :=
      fun _ ↦ CycleRBTItem.ext rfl hC₁ HEq.rfl
    rw [hlast_eq _]
    by_cases hpos : 0 < n - last.len
    · rw [dite_eq_left hpos]; dsimp only
      have hS := card_univ_sdiff_eq hnd_cyc last.cyc_len
      have hcan_fl : (init.map CycleRBTItem.cyc ++ [last.cyc]).flatten.Nodup := by
        have h := r.isCanon.flatten_nodup
        rwa [← List.dropLast_append_getLast hne, List.map_append, List.map_singleton] at h
      have hinit_mem : ∀ x ∈ init, ∀ z ∈ x.cyc, z ∈ Finset.univ \ last.cyc.toFinset :=
        fun x hx z hz ↦ by
          have hdisj := (List.nodup_append.mp (by simpa using hcan_fl)).2.2
          rw [Finset.mem_sdiff, List.mem_toFinset]
          exact ⟨mem_univ _, fun hy ↦
            hdisj z (List.mem_flatten.mpr ⟨x.cyc, List.mem_map_of_mem hx, hz⟩) z hy rfl⟩
      conv_rhs => rw [← List.dropLast_append_getLast hne]
      refine congrArg (· ++ [last]) ?_
      change (init.map _).map _ = init; rw [List.map_map]
      refine list_map_eq_self fun x hx ↦ ?_; ext1; · rfl
      · dsimp [CycleRBTItem.map]; rw [List.map_map]; refine list_map_eq_self fun z hz ↦ ?_
        have hzS := hinit_mem x hx z hz
        have he_eq : ∀ {S₁ S₂ : Finset (Fin n)} (hS₁ : S₁.card = n - last.len)
            (hS₂ : S₂.card = n - last.len) (hSS : S₁ = S₂) (w : ↥S₁),
            S₂.orderEmbOfFin hS₂ ((S₁.orderIsoOfFin hS₁).symm w) = w.1 := by
          intro S₁ S₂ hS₁ hS₂ hSS w; subst hSS; rw [← Finset.coe_orderIsoOfFin_apply]
          exact congrArg Subtype.val ((S₁.orderIsoOfFin hS₁).apply_symm_apply w)
        simp only [Function.comp_apply]; split_ifs with h
        · exact he_eq hS _ (congrArg (fun c ↦ Finset.univ \ c.toFinset) hC₁.symm) ⟨z, h⟩
        · exact absurd hzS h
      · exact HEq.rfl
    · rw [dite_eq_right hpos]; dsimp [emptyCanonCycleRBTs]; rw [List.map_nil]
      have hnil : init = [] := by
        by_contra hne_i; obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil init hne_i
        obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil _ (r.isCanon.nonempty x.cyc
          (List.mem_map_of_mem (List.dropLast_subset _ hx)))
        have hfl := r.isCanon.flatten_nodup
        rw [← List.dropLast_append_getLast hne, List.map_append, List.map_singleton,
          List.flatten_append, List.flatten_singleton, List.nodup_append] at hfl
        have hz_n : z ∉ last.cyc := fun hy ↦
          hfl.2.2 z (List.mem_flatten.mpr ⟨x.cyc, List.mem_map_of_mem hx, hz⟩) z hy rfl
        have hS0 : (Finset.univ \ last.cyc.toFinset).card = 0 := by
          rw [card_univ_sdiff_eq hnd_cyc last.cyc_len]; omega
        rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hS0
        exact hz_n (List.mem_toFinset.mp (hS0 (mem_univ z)))
      exact (congrArg (· ++ [last]) hnil.symm).trans (List.dropLast_append_getLast hne)
  right_inv q := by
    rcases q with ⟨⟨l, hl1, hln⟩, ⟨xs, hxs_len, hxs_nd, hxs_mem⟩, M, r_rem⟩
    let C₁ := mkCycleWithZero n hn xs; let S_rem : Finset (Fin n) := Finset.univ \ C₁.toFinset
    have hC₁_len := mkCycleWithZero_length hn hl1 hxs_len
    have hC₁_nd := mkCycleWithZero_nodup hn hxs_nd hxs_mem
    have hS := card_univ_sdiff_eq hC₁_nd hC₁_len; let e := S_rem.orderIsoOfFin hS
    let init := r_rem.items.map (CycleRBTItem.map fun y ↦ (e y).1)
    let last : CycleRBTItem n := ⟨l, C₁, hC₁_len, M⟩
    let r := canonSplitInvFun n hn ⟨⟨l, hl1, hln⟩, ⟨xs, hxs_len, hxs_nd, hxs_mem⟩, M, r_rem⟩
    have hgl : canonLast hn r = last := List.getLast_concat
    have hdl : r.items.dropLast = init := List.dropLast_concat
    refine sigma_canonSplit_eq (by change (canonLast hn r).len = l; rw [hgl])
      (by change (canonLast hn r).cyc.tail.map Fin.val = xs
          rw [hgl]; dsimp [last, C₁, mkCycleWithZero]; rw [List.map_map]
          exact list_map_eq_self fun x hx ↦
            natToFin_coe hn (Finset.mem_range.mp (Finset.mem_erase.mp (hxs_mem x hx)).2))
      (by change (canonLast hn r).rbt.toRBT.toWBT.bars = M.toRBT.toWBT.bars; rw [hgl])
      (by change (canonLast hn r).rbt.mark.1 = M.mark.1; rw [hgl]) fun hlen ↦ ?_
    by_cases hpos : 0 < n - l
    · have hpos' : 0 < n - (canonLast hn r).len := by rw [hgl]; exact hpos
      rw [canonSplitToFun_rem_cast_pos hn r hpos' hlen hlen, hdl, List.map_map, List.map_map]
      dsimp only; refine list_map_eq_self fun x _ ↦ ?_; ext1; · rfl
      · dsimp [CycleRBTItem.map]; rw [List.map_map, List.map_map]
        refine list_map_eq_self fun y _ ↦ ?_; simp only [Function.comp_apply]
        have hcast : ∀ {l' : ℕ} (hl' : l' = l) (hpos' : 0 < n - l')
            (hS' : (Finset.univ \ (canonLast hn r).cyc.toFinset).card = n - l')
            (hcast_eq : n - l' = n - (canonSplitToFun n hn r).1.1) (z : Fin (n - l)),
            Fin.cast (hcast_eq.trans hlen) (if h : (e z).1 ∈ Finset.univ \
              (canonLast hn r).cyc.toFinset then
              ((Finset.univ \ (canonLast hn r).cyc.toFinset).orderIsoOfFin
                hS').symm ⟨(e z).1, h⟩ else ⟨0, hpos'⟩) = z := by
          intro l' hl' hpos' hS' hcast_eq z; subst hl'
          have hmemz : (e z).1 ∈ Finset.univ \ (canonLast hn r).cyc.toFinset := by
            rw [hgl]; exact (e z).2
          rw [dite_eq_left hmemz]
          have hC : (canonLast hn r).cyc = C₁ := by rw [hgl]
          have he_eq : ∀ {S₁ S₂ : Finset (Fin n)} (hS₁ : S₁.card = n - l')
              (hS₂ : S₂.card = n - l') (hSS : S₁ = S₂) (w : ↥S₁),
              ((S₂.orderIsoOfFin hS₂).symm ⟨w.1, hSS ▸ w.2⟩) = (S₁.orderIsoOfFin hS₁).symm w := by
            intro S₁ S₂ hS₁ hS₂ hSS w; subst hSS; rfl
          rw [he_eq hS hS' (by rw [hC]) (e z), e.symm_apply_apply z]; rfl
        exact hcast (by rw [hgl]) hpos' _ rfl y
      · rfl
    · have hpos' : ¬ 0 < n - (canonLast hn r).len := by rw [hgl]; exact hpos
      have h0 : n - l = 0 := Nat.eq_zero_of_not_pos hpos
      have hnil : r_rem.items = [] := by
        cases h : r_rem.items with
        | nil => rfl
        | cons x _ =>
          have := r_rem.isCanon.nonempty x.cyc (h ▸ List.mem_map_of_mem List.mem_cons_self)
          obtain ⟨z, _⟩ := List.exists_mem_of_ne_nil _ this
          exact absurd (lt_of_lt_of_le z.isLt h0.le) (Nat.not_lt_zero _)
      rw [show (canonSplitToFun n hn r).2.2.2.items = [] from by
        dsimp only [canonSplitToFun]; rw [dite_eq_right hpos']; rfl, List.map_nil, hnil]

private def choiceActRangeEquiv (n : ℕ) (hn : 0 < n) (l : ℕ) :
    ((j : Fin (l - 1)) → Fin ((n - 1) - j.1)) ≃
      { xs : List ℕ // xs.length = l - 1 ∧ xs.Nodup ∧
        ∀ x ∈ xs, x ∈ (Finset.range n).erase 0 } :=
  have hcard : ((Finset.range n).erase 0).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hn), Finset.card_range]
  (Equiv.piCongrRight fun _ ↦ finCongr (by rw [hcard])).trans
    (choiceActEquiv (l - 1) ((Finset.range n).erase 0))

private def step0Equiv (n : ℕ) (hn : 0 < n) :
    (ChoiceSeq n × WBT n) ≃
      Σ l : { l : ℕ // 1 ≤ l ∧ l ≤ n },
        ((j : Fin (l.1 - 1)) → Fin ((n - 1) - j.1)) ×
          MarkedRBT l.1 × (ChoiceSeq (n - l.1) × WBT (n - l.1)) where
  toFun p :=
    let c := p.1; let T := p.2
    let pos := (c ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).cast (Nat.sub_add_cancel hn)
    let m := (cellOrderEquiv T.bars).symm (pos.cast T.sum_len.symm)
    let w := wbtSplitEquiv n hn ⟨T, m⟩
    let sp := choiceSeqSplit n w.1.1 w.1.2.1 w.1.2.2 c
    ⟨w.1, sp.2.1, w.2.1, sp.2.2, w.2.2⟩
  invFun q :=
    let tm := (wbtSplitEquiv n hn).symm ⟨q.1, q.2.2.1, q.2.2.2.2⟩
    let pos : Fin n := (cellOrderEquiv tm.1.bars tm.2).cast tm.1.sum_len
    ((choiceSeqSplit n q.1.1 q.1.2.1 q.1.2.2).symm (pos, q.2.1, q.2.2.2.1), tm.1)
  left_inv p := by
    rcases p with ⟨c, T⟩
    let pos := (c ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).cast (Nat.sub_add_cancel hn)
    let m := (cellOrderEquiv T.bars).symm (pos.cast T.sum_len.symm)
    have haux : ∀ (l : { l : ℕ // 1 ≤ l ∧ l ≤ n }) (tm : Σ T' : WBT n, CellMark T'.bars),
        tm = ⟨T, m⟩ →
        ((choiceSeqSplit n l.1 l.2.1 l.2.2).symm ((cellOrderEquiv tm.1.bars tm.2).cast
          tm.1.sum_len, (choiceSeqSplit n l.1 l.2.1 l.2.2 c).2.1,
          (choiceSeqSplit n l.1 l.2.1 l.2.2 c).2.2), tm.1) = (c, T) := fun l tm htm ↦ by
      subst htm; dsimp only
      have hpos : (cellOrderEquiv T.bars m).cast T.sum_len =
          (choiceSeqSplit n l.1 l.2.1 l.2.2 c).1 := by
        dsimp only [m]; rw [Equiv.apply_symm_apply]; exact Fin.ext rfl
      refine Prod.ext ?_ rfl
      change (choiceSeqSplit n l.1 l.2.1 l.2.2).symm (_, _, _) = c
      rw [hpos]; exact (choiceSeqSplit n l.1 l.2.1 l.2.2).symm_apply_apply c
    exact haux _ _ ((wbtSplitEquiv n hn).left_inv ⟨T, m⟩)
  right_inv q := by
    rcases q with ⟨l, f, M, cSub, T_rem⟩
    let tm := (wbtSplitEquiv n hn).symm ⟨l, M, T_rem⟩
    let pos : Fin n := (cellOrderEquiv tm.1.bars tm.2).cast tm.1.sum_len
    let c := (choiceSeqSplit n l.1 l.2.1 l.2.2).symm (pos, f, cSub)
    have hc1 : (c ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).cast (Nat.sub_add_cancel hn) = pos :=
      congrArg Prod.fst ((choiceSeqSplit n l.1 l.2.1 l.2.2).apply_symm_apply (pos, f, cSub))
    have hm : (cellOrderEquiv tm.1.bars).symm
        (((c ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).cast (Nat.sub_add_cancel hn)).cast
          tm.1.sum_len.symm) = tm.2 := by rw [hc1]; simp [pos]
    have haux : ∀ w : Σ l' : { l' : ℕ // 1 ≤ l' ∧ l' ≤ n }, MarkedRBT l'.1 × WBT (n - l'.1),
        w = ⟨l, M, T_rem⟩ →
        (⟨w.1, (choiceSeqSplit n w.1.1 w.1.2.1 w.1.2.2 c).2.1, w.2.1,
          (choiceSeqSplit n w.1.1 w.1.2.1 w.1.2.2 c).2.2, w.2.2⟩ :
          Σ l : { l : ℕ // 1 ≤ l ∧ l ≤ n },
            ((j : Fin (l.1 - 1)) → Fin ((n - 1) - j.1)) ×
              MarkedRBT l.1 × ChoiceSeq (n - l.1) × WBT (n - l.1)) =
          ⟨l, f, M, cSub, T_rem⟩ := fun w hw ↦ by
      subst hw
      have hsp := (choiceSeqSplit n l.1 l.2.1 l.2.2).apply_symm_apply (pos, f, cSub)
      exact Sigma.ext rfl (heq_of_eq (Prod.ext (congrArg (fun p ↦ p.2.1) hsp)
        (Prod.ext rfl (Prod.ext (congrArg (fun p ↦ p.2.2) hsp) rfl))))
    exact haux _ (by rw [hm]; exact (wbtSplitEquiv n hn).right_inv ⟨l, M, T_rem⟩)

private def phiCanonRBTsEquiv : (n : ℕ) → (ChoiceSeq n × WBT n) ≃ CanonCycleRBTs n
  | 0 =>
    { toFun := fun _ ↦ default, invFun := fun _ ↦ (fun i ↦ Fin.elim0 i, WBT.empty)
      left_inv := fun ⟨_, T⟩ ↦ Prod.ext (funext fun i ↦ Fin.elim0 i)
        (Subsingleton.elim WBT.empty T)
      right_inv := fun r ↦ Subsingleton.elim _ r }
  | n + 1 =>
    let hn : 0 < n + 1 := Nat.succ_pos n
    (step0Equiv (n + 1) hn).trans ((Equiv.sigmaCongrRight fun l ↦
      ⟨fun ⟨f, M, r⟩ ↦
        ⟨choiceActRangeEquiv (n + 1) hn l.1 f, M, phiCanonRBTsEquiv (n + 1 - l.1) r⟩,
       fun ⟨xs, M, r'⟩ ↦ ⟨(choiceActRangeEquiv (n + 1) hn l.1).symm xs, M,
         (phiCanonRBTsEquiv (n + 1 - l.1)).symm r'⟩,
       fun ⟨_, _, _⟩ ↦ by simp, fun ⟨_, _, _⟩ ↦ by simp⟩).trans
      (canonCycleRBTsSplit (n + 1) hn).symm)
termination_by n => n
decreasing_by all_goals exact Nat.sub_lt (Nat.succ_pos n) l.2.1

private theorem phiCanonRBTsEquiv_bars_perm :
    (n : ℕ) → (p : ChoiceSeq n × WBT n) →
      ((phiCanonRBTsEquiv n p).items.map fun x ↦ x.rbt.toRBT.toWBT.bars).flatten.Perm p.2.bars
  | 0, ⟨_, T⟩ => by
    rw [Subsingleton.elim T WBT.empty, WBT.empty_bars, phiCanonRBTsEquiv]
    change ([] : List Bar).Perm []; exact List.Perm.refl _
  | n + 1, ⟨c, T⟩ => by
    have hn : 0 < n + 1 := Nat.succ_pos n
    set pos := (c ⟨n, Nat.lt_succ_self n⟩).cast (Nat.sub_add_cancel hn)
    set m := (cellOrderEquiv T.bars).symm (pos.cast T.sum_len.symm)
    set w := wbtSplitEquiv (n + 1) hn ⟨T, m⟩
    have hsucc : ((phiCanonRBTsEquiv (n + 1) (c, T)).items.map fun x ↦
        x.rbt.toRBT.toWBT.bars).flatten =
        ((phiCanonRBTsEquiv (n + 1 - w.1.1)
          ((choiceSeqSplit (n + 1) w.1.1 w.1.2.1 w.1.2.2 c).2.2, w.2.2)).items.map
          fun x ↦ x.rbt.toRBT.toWBT.bars).flatten ++ w.2.1.toRBT.toWBT.bars := by
      have h1 : step0Equiv (n + 1) hn (c, T) =
          ⟨w.1, (choiceSeqSplit (n + 1) w.1.1 w.1.2.1 w.1.2.2 c).2.1, w.2.1,
            (choiceSeqSplit (n + 1) w.1.1 w.1.2.1 w.1.2.2 c).2.2, w.2.2⟩ := rfl
      rw [phiCanonRBTsEquiv, Equiv.trans_apply, Equiv.trans_apply, h1]
      rw [Equiv.sigmaCongrRight_apply]
      dsimp only [Equiv.coe_fn_mk, Equiv.symm_trans_apply, canonCycleRBTsSplit,
        Equiv.coe_fn_symm_mk, canonSplitInvFun]
      rw [List.map_append, List.map_singleton, List.flatten_append, List.flatten_singleton,
        List.map_map]; rfl
    rw [hsucc]
    have ih := phiCanonRBTsEquiv_bars_perm (n + 1 - w.1.1)
      ((choiceSeqSplit (n + 1) w.1.1 w.1.2.1 w.1.2.2 c).2.2, w.2.2)
    exact (List.perm_append_comm.trans (List.Perm.append_left _ ih)).trans
      (wbtSplitEquiv_bars_perm hn ⟨T, m⟩).symm
termination_by n _ => n
decreasing_by exact Nat.sub_lt (Nat.succ_pos n) w.1.2.1

private def markedRbtCast {a b : ℕ} (h : a = b) (M : MarkedRBT a) : MarkedRBT b := h ▸ M

private theorem markedRbtCast_bars {a b : ℕ} (h : a = b) (M : MarkedRBT a) :
    (markedRbtCast h M).toRBT.toWBT.bars = M.toRBT.toWBT.bars := by subst h; rfl

private theorem markedRbtCast_mark {a b : ℕ} (h : a = b) (M : MarkedRBT a) :
    (markedRbtCast h M).mark.1 = M.mark.1 := by subst h; rfl

private theorem markedRBT_heq {a b : ℕ} (h : a = b) {M₁ : MarkedRBT a} {M₂ : MarkedRBT b}
    (hb : M₁.toRBT.toWBT.bars = M₂.toRBT.toWBT.bars) (hm : M₁.mark.1 = M₂.mark.1) :
    HEq M₁ M₂ := by subst h; exact heq_of_eq (markedRBT_eq hb hm)

private def canonRBTsToSigma (n : ℕ) (r : CanonCycleRBTs n) :
    Σ α : Composition n, KAlpha α × MarkedPRBT (PolyComp.ofComposition α) :=
  let cs := r.items.map CycleRBTItem.cyc
  let α : Composition n :=
    { blocks := cs.map List.length
      blocks_pos := fun {d} hd ↦ by
        rcases List.mem_map.mp hd with ⟨c, hc, rfl⟩
        exact List.length_pos_iff.mpr (r.isCanon.nonempty c hc)
      blocks_sum := by
        rw [← List.length_flatten, ← List.toFinset_card_of_nodup r.isCanon.flatten_nodup]
        have hu : cs.flatten.toFinset = Finset.univ :=
          Finset.eq_univ_iff_forall.mpr fun x ↦ List.mem_toFinset.mpr (r.isCanon.mem_flatten x)
        rw [hu, Finset.card_univ, Fintype.card_fin] }
  let π := (kAlphaEquivCanonCycleList α).symm ⟨cs, r.isCanon, rfl⟩
  let T' : MarkedPRBT (PolyComp.ofComposition α) := ⟨fun i ↦
    have hi : i.1 < r.items.length := by
      have := i.isLt; simpa [PolyComp.ofComposition_blocks, α, cs] using this
    have hdeg : r.items[i.1].len = ((PolyComp.ofComposition α).blocks[i.1].deg : ℕ) := by
      simp [PolyComp.ofComposition_blocks, α, cs, r.items[i.1].cyc_len]
    markedRbtCast hdeg r.items[i.1].rbt⟩
  ⟨α, π, T'⟩

private def sigmaToCanonRBTs (n : ℕ)
    (q : Σ α : Composition n, KAlpha α × MarkedPRBT (PolyComp.ofComposition α)) :
    CanonCycleRBTs n :=
  let cList := kAlphaEquivCanonCycleList q.1 q.2.1
  let hlen : cList.cycles.length = (PolyComp.ofComposition q.1).blocks.length := by
    simpa [PolyComp.ofComposition_blocks] using congrArg List.length cList.lengths_eq
  let items : List (CycleRBTItem n) :=
    List.ofFn fun i : Fin (PolyComp.ofComposition q.1).blocks.length ↦
      ⟨((PolyComp.ofComposition q.1).blocks[i.1].deg : ℕ), cList.cycles[i.1]'(by omega), by
        have h := congrArg (fun l : List ℕ ↦ l[i.1]?) cList.lengths_eq
        simp only [List.getElem?_map, List.getElem?_eq_getElem (i.2.trans_eq hlen.symm),
          Option.map_some] at h
        have hi_α : i.1 < q.1.blocks.length := by simpa [PolyComp.ofComposition_blocks] using i.2
        rw [List.getElem?_eq_getElem hi_α] at h
        simpa [PolyComp.ofComposition_blocks] using Option.some.inj h, q.2.2 i⟩
  let hmap : items.map CycleRBTItem.cyc = cList.cycles := by
    apply List.ext_getElem
    · simp [items, hlen]
    · intro i _ _; simp [items]
  ⟨items, hmap ▸ cList.isCanon⟩

private theorem canonRBTsToSigma_cycles (n : ℕ) (r : CanonCycleRBTs n) :
    (kAlphaEquivCanonCycleList (canonRBTsToSigma n r).1 (canonRBTsToSigma n r).2.1).cycles =
      r.items.map CycleRBTItem.cyc :=
  congrArg CanonCycleList.cycles ((kAlphaEquivCanonCycleList _).apply_symm_apply _)

private theorem canonRBTsToSigma_tab (n : ℕ) (r : CanonCycleRBTs n)
    (i : Fin (PolyComp.ofComposition (canonRBTsToSigma n r).1).blocks.length) :
    ((canonRBTsToSigma n r).2.2 i).toRBT.toWBT.bars =
      (r.items[i.1]'(by
        have hi := i.isLt
        simpa [canonRBTsToSigma, PolyComp.ofComposition_blocks] using hi)).rbt.toRBT.toWBT.bars ∧
    ((canonRBTsToSigma n r).2.2 i).mark.1 =
      (r.items[i.1]'(by
        have hi := i.isLt
        simpa [canonRBTsToSigma, PolyComp.ofComposition_blocks] using hi)).rbt.mark.1 :=
  ⟨markedRbtCast_bars _ _, markedRbtCast_mark _ _⟩

private theorem sigmaToCanonRBTs_getElem_rbt {n : ℕ}
    (q : Σ α : Composition n, KAlpha α × MarkedPRBT (PolyComp.ofComposition α))
    (i : ℕ) (hi1 : i < (sigmaToCanonRBTs n q).items.length)
    (hi2 : i < (PolyComp.ofComposition q.1).blocks.length) :
    ((sigmaToCanonRBTs n q).items[i]'hi1).rbt.toRBT.toWBT.bars =
      (q.2.2 ⟨i, hi2⟩).toRBT.toWBT.bars ∧
    ((sigmaToCanonRBTs n q).items[i]'hi1).rbt.mark.1 = (q.2.2 ⟨i, hi2⟩).mark.1 := by
  dsimp only [sigmaToCanonRBTs] at hi1 ⊢; rw [List.getElem_ofFn]; exact ⟨rfl, rfl⟩

private def canonCycleRBTsEquivSigma (n : ℕ) :
    CanonCycleRBTs n ≃ Σ α : Composition n, KAlpha α × MarkedPRBT (PolyComp.ofComposition α) where
  toFun := canonRBTsToSigma n
  invFun := sigmaToCanonRBTs n
  left_inv r := by
    ext1; apply List.ext_getElem
    · simp [sigmaToCanonRBTs, canonRBTsToSigma, PolyComp.ofComposition_blocks]
    · intro i hi1 hi2; dsimp only [sigmaToCanonRBTs] at hi1 ⊢
      have hk := canonRBTsToSigma_cycles n r
      have hi' : i < (PolyComp.ofComposition (canonRBTsToSigma n r).1).blocks.length := by
        simpa [canonRBTsToSigma, PolyComp.ofComposition_blocks] using hi2
      simp only [List.getElem_ofFn]; ext1
      · simp [canonRBTsToSigma, PolyComp.ofComposition_blocks, r.items[i].cyc_len]
      · have hq := congrArg (fun l : List (List (Fin n)) ↦ l[i]?) hk
        have hcl : i < (kAlphaEquivCanonCycleList
            (canonRBTsToSigma n r).1 (canonRBTsToSigma n r).2.1).cycles.length := by
          rw [hk, List.length_map]; exact hi2
        rw [List.getElem?_eq_getElem hcl, List.getElem?_eq_getElem (by simpa using hi2),
          List.getElem_map] at hq
        exact Option.some.inj hq
      · exact markedRBT_heq
          (by simp [canonRBTsToSigma, PolyComp.ofComposition_blocks, r.items[i].cyc_len])
          (canonRBTsToSigma_tab n r ⟨i, hi'⟩).1 (canonRBTsToSigma_tab n r ⟨i, hi'⟩).2
  right_inv q := by
    rcases q with ⟨α, π, T'⟩
    let r := sigmaToCanonRBTs n ⟨α, π, T'⟩; let cList := kAlphaEquivCanonCycleList α π
    have hmap_cyc : r.items.map CycleRBTItem.cyc = cList.cycles := by
      dsimp only [r, sigmaToCanonRBTs]
      have hlen : cList.cycles.length = (PolyComp.ofComposition α).blocks.length := by
        simpa [PolyComp.ofComposition_blocks] using congrArg List.length cList.lengths_eq
      apply List.ext_getElem
      · simp [hlen]
      · intro i _ _; simp [cList]
    have hα : (canonRBTsToSigma n r).1 = α := by
      ext1; dsimp only [canonRBTsToSigma]; rw [hmap_cyc, cList.lengths_eq]
    have haux : ∀ {α₁ α₂ : Composition n} (hα : α₁ = α₂) {π₁ : KAlpha α₁} {π₂ : KAlpha α₂}
        (hc : (kAlphaEquivCanonCycleList α₁ π₁).cycles = (kAlphaEquivCanonCycleList α₂ π₂).cycles)
        {T₁ : MarkedPRBT (PolyComp.ofComposition α₁)}
        {T₂ : MarkedPRBT (PolyComp.ofComposition α₂)}
        (ht : ∀ i : Fin (PolyComp.ofComposition α₁).blocks.length,
          (T₁ i).toRBT.toWBT.bars = (T₂ ⟨i.1, by rw [← hα]; exact i.2⟩).toRBT.toWBT.bars ∧
          (T₁ i).mark.1 = (T₂ ⟨i.1, by rw [← hα]; exact i.2⟩).mark.1),
        (⟨α₁, π₁, T₁⟩ : Σ α : Composition n, KAlpha α × MarkedPRBT (PolyComp.ofComposition α)) =
          ⟨α₂, π₂, T₂⟩ := by
      intro α₁ α₂ hα' π₁ π₂ hc T₁ T₂ ht; subst hα'
      exact Sigma.ext rfl (heq_of_eq (Prod.ext
        ((kAlphaEquivCanonCycleList α₁).injective (CanonCycleList.ext hc))
        (by ext1; funext i; exact markedRBT_eq (ht i).1 (ht i).2)))
    refine haux hα ((canonRBTsToSigma_cycles n r).trans hmap_cyc) fun i ↦ ?_
    have hi2 : i.1 < (PolyComp.ofComposition α).blocks.length :=
      (congrArg (fun γ ↦ i.1 < (PolyComp.ofComposition γ).blocks.length) hα).mp i.2
    exact ⟨(canonRBTsToSigma_tab n r i).1.trans
        (sigmaToCanonRBTs_getElem_rbt ⟨α, π, T'⟩ i.1 _ hi2).1,
      (canonRBTsToSigma_tab n r i).2.trans
        (sigmaToCanonRBTs_getElem_rbt ⟨α, π, T'⟩ i.1 _ hi2).2⟩

/-! ### Public Reading-Order Bijection `phiEquiv` and Structural Lemmas -/

/-- Reading-order bijection
`phi : ChoiceSeq d × WBT d ≃ (α : Composition d) × KAlpha α × MarkedPRBT (α^1)`
of Section 3.4 of `arXiv:2510.12723v1`. -/
def phiEquiv (d : ℕ) :
    (ChoiceSeq d × WBT d) ≃
      Σ α : Composition d, KAlpha α × MarkedPRBT (PolyComp.ofComposition α) :=
  (phiCanonRBTsEquiv d).trans (canonCycleRBTsEquivSigma d)

private theorem canonCycleRBTsEquivSigma_bars (n : ℕ) (r : CanonCycleRBTs n) :
    (List.ofFn fun i ↦ ((canonCycleRBTsEquivSigma n r).2.2 i).toRBT.toWBT.bars).flatten =
      (r.items.map fun x ↦ x.rbt.toRBT.toWBT.bars).flatten := by
  congr 1; apply List.ext_getElem
  · simp [canonCycleRBTsEquivSigma, canonRBTsToSigma, PolyComp.ofComposition_blocks]
  · intro i _ _
    simp only [List.getElem_ofFn, List.getElem_map, canonCycleRBTsEquivSigma, canonRBTsToSigma,
      Equiv.coe_fn_mk]
    exact markedRbtCast_bars _ _

/-- The component bars of `phiEquiv d p` form a permutation of `p.2.bars`. -/
theorem phiEquiv_bars_perm (d : ℕ) (p : ChoiceSeq d × WBT d) :
    (List.ofFn fun i ↦ ((phiEquiv d p).2.2 i).toRBT.toWBT.bars).flatten.Perm p.2.bars := by
  rw [phiEquiv, Equiv.trans_apply, canonCycleRBTsEquivSigma_bars]
  exact phiCanonRBTsEquiv_bars_perm d p

/-- The bars of `((phiEquiv d).symm q).2` form a permutation of the flattened component bars
of `q.2.2`. -/
theorem phiEquiv_symm_bars_perm (d : ℕ)
    (q : Σ α : Composition d, KAlpha α × MarkedPRBT (PolyComp.ofComposition α)) :
    ((phiEquiv d).symm q).2.bars.Perm
      (List.ofFn fun i ↦ (q.2.2 i).toRBT.toWBT.bars).flatten := by
  have h := (phiEquiv_bars_perm d ((phiEquiv d).symm q)).symm
  have happ : phiEquiv d ((phiEquiv d).symm q) = q := (phiEquiv d).apply_symm_apply q
  have hfl :
      (List.ofFn fun i ↦ ((phiEquiv d ((phiEquiv d).symm q)).2.2 i).toRBT.toWBT.bars).flatten =
        (List.ofFn fun i ↦ (q.2.2 i).toRBT.toWBT.bars).flatten := by rw [happ]
  rwa [hfl] at h

private theorem markedPRBT_monom_eq_sum_bars {n : ℕ} (α : Composition n)
    (T' : MarkedPRBT (PolyComp.ofComposition α)) :
    T'.monom = ((List.ofFn fun i ↦ (T' i).toRBT.toWBT.bars).flatten.map Bar.monom).sum := by
  symm
  rw [List.map_flatten, List.sum_flatten, List.map_ofFn, List.map_ofFn, List.sum_ofFn,
    MarkedPRBT.monom_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hm1 : (PolyComp.ofComposition α).blocks[i.1].mult = 1 :=
    PolyComp.ofComposition_isSquarefree α _ (List.getElem_mem i.isLt)
  rw [hm1, PNat.one_coe, one_smul, MarkedRBT.monom_def, RBT.monom_def, WBT.monom_def]; rfl

/-- `phiEquiv` preserves monomial exponent vectors. -/
@[simp] theorem phiEquiv_monom (d : ℕ) (p : ChoiceSeq d × WBT d) :
    (phiEquiv d p).2.2.monom = p.2.monom := by
  rw [markedPRBT_monom_eq_sum_bars, WBT.monom_def]
  exact ((phiEquiv_bars_perm d p).map Bar.monom).sum_eq

/-- `(phiEquiv d).symm` preserves monomial exponent vectors. -/
@[simp] theorem phiEquiv_symm_monom (d : ℕ)
    (q : Σ α : Composition d, KAlpha α × MarkedPRBT (PolyComp.ofComposition α)) :
    ((phiEquiv d).symm q).2.monom = q.2.2.monom := by
  have h := (phiEquiv_monom d ((phiEquiv d).symm q)).symm
  have happ : phiEquiv d ((phiEquiv d).symm q) = q := (phiEquiv d).apply_symm_apply q
  have hmon : (phiEquiv d ((phiEquiv d).symm q)).2.2.monom = q.2.2.monom := by rw [happ]
  rwa [hmon] at h

private theorem markedRBT_numRows_eq_one_of_nodup {n : ℕ} (hn : 0 < n) (M : MarkedRBT n)
    (hnd : M.toRBT.toWBT.bars.Nodup) : M.numRows = 1 := by
  rw [MarkedRBT.numRows_apply]
  have hne := WBT.bars_nonempty_of_pos hn M.toRBT.toWBT
  cases hb : M.toRBT.toWBT.bars with
  | nil => exact absurd hb hne
  | cons x xs =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      have hxy : x = y := (WBT.isRect_iff _).mp M.toRBT.isRect x
        (hb ▸ List.mem_cons_self) y (hb ▸ List.mem_cons_of_mem _ List.mem_cons_self)
      rw [hb] at hnd
      exact absurd (hxy ▸ List.mem_cons_self) (List.nodup_cons.mp hnd).1

/-- `((phiEquiv d).symm q).2` is a strict bar tableau iff every component `MarkedRBT` has `1` row
and all component bars are pairwise distinct. -/
theorem phiEquiv_symm_isStrict_iff (d : ℕ)
    (q : Σ α : Composition d, KAlpha α × MarkedPRBT (PolyComp.ofComposition α)) :
    ((phiEquiv d).symm q).2.IsStrict ↔
      (∀ i, (q.2.2 i).numRows = 1) ∧
        ((List.ofFn fun i ↦ (q.2.2 i).toRBT.toWBT.bars).flatten.Nodup) := by
  rw [WBT.isStrict_iff_nodup, (phiEquiv_symm_bars_perm d q).nodup_iff]
  refine ⟨fun hnd ↦ ⟨fun i ↦ ?_, hnd⟩, fun h ↦ h.2⟩
  exact markedRBT_numRows_eq_one_of_nodup ((PolyComp.ofComposition q.1).blocks[i.1].deg).pos
    (q.2.2 i) ((List.nodup_flatten.mp hnd).1 _ (List.mem_ofFn.mpr ⟨i, rfl⟩))

/-- When `((phiEquiv d).symm q).2` is strict, its row count equals `q.1.length`. -/
theorem phiEquiv_symm_numRows_of_isStrict (d : ℕ)
    (q : Σ α : Composition d, KAlpha α × MarkedPRBT (PolyComp.ofComposition α))
    (h : ((phiEquiv d).symm q).2.IsStrict) :
    ((phiEquiv d).symm q).2.numRows = q.1.length := by
  obtain ⟨hrows, _⟩ := (phiEquiv_symm_isStrict_iff d q).mp h
  rw [WBT.numRows_apply, (phiEquiv_symm_bars_perm d q).length_eq, List.length_flatten,
    List.map_ofFn]
  simp_rw [Function.comp_def, ← MarkedRBT.numRows_apply, hrows, List.sum_ofFn, Finset.sum_const,
    Finset.card_fin, smul_eq_mul, mul_one, ← PolyComp.length_def, PolyComp.ofComposition_length]

/-! ### Proposition `prop:H-P` in Factorial, Rational, Adams, and Partition Forms -/

/-- **Proposition (`prop:H-P`, factorial form over any `CommRing`)**:
`d! H_d = ∑_{δ ∈ PCom_sqf(d)} |K_δ| P_δ`. -/
theorem factorial_smul_HGen_eq_sum_PGen (R : Type*) [CommRing R] (d : ℕ) :
    (d ! : R) • HGen R d = ∑ δ : { δ : PolyComp d // δ.IsSquarefree },
      (Fintype.card (KAlpha ((PolyComp.squarefreeEquiv d).symm δ)) : R) •
        evalComp (PGen R) δ.1 := by
  classical
  let fibA (e : MonoExp) : Finset (ChoiceSeq d × WBT d) :=
    (Finset.univ : Finset (ChoiceSeq d)) ×ˢ wbtFiber d e
  let fibB (e : MonoExp) :
      Finset (Σ γ : Composition d, KAlpha γ × MarkedPRBT (PolyComp.ofComposition γ)) :=
    Finset.univ.sigma fun γ : Composition d ↦
      (Finset.univ : Finset (KAlpha γ)) ×ˢ markedPrbtFiber (PolyComp.ofComposition γ) e
  have hA : ∀ (a : ChoiceSeq d × WBT d) e, a ∈ fibA e ↔ a.2.monom = e := fun a e ↦ by
    simp [fibA]
  have hB : ∀ (b : Σ γ : Composition d, KAlpha γ × MarkedPRBT (PolyComp.ofComposition γ)) e,
      b ∈ fibB e ↔ b.2.2.monom = e := fun b e ↦ by simp [fibB]
  have hrhs_eq : (∑ δ : { δ : PolyComp d // δ.IsSquarefree },
      (Fintype.card (KAlpha ((PolyComp.squarefreeEquiv d).symm δ)) : R) •
        evalComp (PGen R) δ.1) =
      ∑ γ : Composition d,
        (Fintype.card (KAlpha γ) : R) • evalComp (PGen R) (PolyComp.ofComposition γ) := by
    refine Fintype.sum_equiv (PolyComp.squarefreeEquiv d).symm _ _ fun δ ↦ ?_
    have hδ : PolyComp.ofComposition ((PolyComp.squarefreeEquiv d).symm δ) = δ.1 :=
      congrArg Subtype.val ((PolyComp.squarefreeEquiv d).apply_symm_apply δ)
    rw [hδ]
  rw [hrhs_eq]
  refine PSym.eq_of_fiber_equiv fibA fibB hA hB (fun _ ↦ (1 : R)) (fun _ ↦ (1 : R))
    (fun e ↦ ?_) (fun e ↦ ?_) (phiEquiv d) (phiEquiv_monom d) (fun _ ↦ rfl)
  · rw [SetLike.val_smul, MvPowerSeries.coeff_smul, coeff_HGen_eq_card_wbtFiber,
      Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_product, Finset.card_univ,
      card_choiceSeq, Nat.cast_mul]
  · change ((PSym R).val (∑ γ : Composition d, _)).coeff e = _
    rw [map_sum, map_sum]
    simp_rw [Subalgebra.val_apply, SetLike.val_smul, MvPowerSeries.coeff_smul,
      coeff_evalComp_PGen_eq_card_markedPrbtFiber]
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_sigma]
    simp only [Finset.card_product, Finset.card_univ, Nat.cast_sum, Nat.cast_mul]

/-- **Proposition (`prop:H-P`, rational `1 / Z_δ` form)**:
`H_d = ∑_{δ ∈ PCom_sqf(d)} P_δ / Z_δ`. -/
theorem HGen_eq_sum_PGen (R : Type*) [CommRing R] [Algebra ℚ R] (d : ℕ) :
    HGen R d = ∑ δ : { δ : PolyComp d // δ.IsSquarefree },
      algebraMap ℚ R ((polyCompProdZ δ.1 : ℚ)⁻¹) • evalComp (PGen R) δ.1 := by
  have hfac := congrArg (algebraMap ℚ R (d ! : ℚ)⁻¹ • ·) (factorial_smul_HGen_eq_sum_PGen R d)
  have hd0 : (d ! : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero d
  have hlhs : algebraMap ℚ R (d ! : ℚ)⁻¹ • ((d ! : R) • HGen R d) = HGen R d := by
    rw [← map_natCast (algebraMap ℚ R), smul_smul, ← map_mul,
      inv_mul_cancel₀ hd0, map_one, one_smul]
  rw [hlhs, Finset.smul_sum] at hfac
  refine hfac.trans (Finset.sum_congr rfl fun δ _ ↦ ?_)
  set α := (PolyComp.squarefreeEquiv d).symm δ
  have hδ : δ.1 = PolyComp.ofComposition α :=
    (congrArg Subtype.val ((PolyComp.squarefreeEquiv d).apply_symm_apply δ)).symm
  have hz0 : (compProdZ α : ℚ) ≠ 0 := by exact_mod_cast (compProdZ_pos α).ne'
  have hcard : (Fintype.card (KAlpha α) : ℚ) * (compProdZ α : ℚ) = (d ! : ℚ) := by
    exact_mod_cast card_KAlpha_mul_compProdZ α
  have hq : (d ! : ℚ)⁻¹ * (Fintype.card (KAlpha α) : ℚ) = (polyCompProdZ δ.1 : ℚ)⁻¹ := by
    rw [hδ, polyCompProdZ_ofComposition]; field_simp; exact hcard
  rw [smul_smul, ← map_natCast (algebraMap ℚ R), ← map_mul, hq]

/-- **Proposition (`prop:H-P`, indexed by `Composition d`)**:
`H_d = ∑_{α ∈ Com(d)} P_{α^1} / Z_α`. -/
theorem HGen_eq_sum_comp_PGen (R : Type*) [CommRing R] [Algebra ℚ R] (d : ℕ) :
    HGen R d = ∑ α : Composition d,
      algebraMap ℚ R ((compProdZ α : ℚ)⁻¹) • evalComp (PGen R) (PolyComp.ofComposition α) := by
  rw [HGen_eq_sum_PGen]
  refine (Fintype.sum_equiv (PolyComp.squarefreeEquiv d) _ _ fun α ↦ ?_).symm
  have hα : (PolyComp.squarefreeEquiv d α).1 = PolyComp.ofComposition α := rfl
  rw [hα, polyCompProdZ_ofComposition]

/-- **Proposition (`prop:H-P`, Adams-scaled factorial form)** for `evalBlock (HGen R) b`. -/
theorem factorial_smul_evalBlock_HGen_eq_sum_PGen (R : Type*) [CommRing R] (b : PolyBlock) :
    ((b.deg : ℕ)! : R) • evalBlock (HGen R) b =
      ∑ δ : { δ : PolyComp (b.deg : ℕ) // δ.IsSquarefree },
        (Fintype.card (KAlpha ((PolyComp.squarefreeEquiv (b.deg : ℕ)).symm δ)) : R) •
          evalComp (PGen R) (δ.1.adams b.mult) := by
  rw [evalBlock_def (HGen R) b, ← map_smul, factorial_smul_HGen_eq_sum_PGen R b.deg, map_sum]
  refine Finset.sum_congr rfl fun δ _ ↦ ?_; rw [map_smul, evalComp_adams]

/-- **Proposition (`prop:H-P`, Adams-scaled rational form)** for `adamsHom r (HGen R d)`. -/
theorem adamsHom_HGen_eq_sum_PGen (R : Type*) [CommRing R] [Algebra ℚ R] (r : ℕ+) (d : ℕ) :
    adamsHom r (HGen R d) = ∑ δ : { δ : PolyComp d // δ.IsSquarefree },
      algebraMap ℚ R ((polyCompProdZ δ.1 : ℚ)⁻¹) • evalComp (PGen R) (δ.1.adams r) := by
  rw [HGen_eq_sum_PGen, map_sum]
  refine Finset.sum_congr rfl fun δ _ ↦ ?_; rw [map_smul, evalComp_adams]

/-- **Proposition (`prop:H-P`, Adams-scaled rational form)** for `evalBlock (HGen R) b`. -/
theorem evalBlock_HGen_eq_sum_PGen (R : Type*) [CommRing R] [Algebra ℚ R] (b : PolyBlock) :
    evalBlock (HGen R) b = ∑ δ : { δ : PolyComp (b.deg : ℕ) // δ.IsSquarefree },
      algebraMap ℚ R ((polyCompProdZ δ.1 : ℚ)⁻¹) •
        evalComp (PGen R) (δ.1.adams b.mult) := by
  rw [evalBlock_def]; exact adamsHom_HGen_eq_sum_PGen R b.mult b.deg

/-- Canonical composition obtained by sorting the parts of `μ : Nat.Partition d` weakly
decreasingly. -/
def compOfPartition {d : ℕ} (μ : Nat.Partition d) : Composition d where
  blocks := μ.parts.sort (· ≥ ·)
  blocks_pos := fun hx ↦ μ.parts_pos ((Multiset.mem_sort _).mp hx)
  blocks_sum := by rw [← Multiset.sum_coe, Multiset.sort_eq, μ.parts_sum]

theorem compOfPartition_blocks {d : ℕ} (μ : Nat.Partition d) :
    (compOfPartition μ).blocks = μ.parts.sort (· ≥ ·) := by rfl

@[simp] theorem ofComposition_compOfPartition {d : ℕ} (μ : Nat.Partition d) :
    Nat.Partition.ofComposition d (compOfPartition μ) = μ := by
  ext1; simp [Nat.Partition.ofComposition_parts, compOfPartition_blocks]

/-- Canonical square-free `PolyType d` associated with a partition `μ : Nat.Partition d`. -/
def polyTypeOfPartition {d : ℕ} (μ : Nat.Partition d) : PolyType d :=
  psort (PolyComp.ofComposition (compOfPartition μ))

theorem polyTypeOfPartition_def {d : ℕ} (μ : Nat.Partition d) :
    polyTypeOfPartition μ = psort (PolyComp.ofComposition (compOfPartition μ)) := by rfl

theorem polyTypeOfPartition_isSquarefree {d : ℕ} (μ : Nat.Partition d) :
    (polyTypeOfPartition μ).toPolyComp.IsSquarefree := by
  rw [polyTypeOfPartition_def, psort_isSquarefree_iff]
  exact PolyComp.ofComposition_isSquarefree _

@[simp] theorem polyTypeOfPartition_layerPartition_one_parts {d : ℕ} (μ : Nat.Partition d) :
    ((polyTypeOfPartition μ).layerPartition 1).parts = μ.parts := by
  rw [polyTypeOfPartition_def, psort_layer_parts, Nat.Partition.ofComposition_parts,
    PolyComp.layer_blocks, PolyComp.ofComposition_layerList_one, compOfPartition_blocks,
    Multiset.sort_eq]

theorem psort_ofComposition_eq_polyTypeOfPartition {d : ℕ} (α : Composition d) :
    psort (PolyComp.ofComposition α) =
      polyTypeOfPartition (Nat.Partition.ofComposition d α) := by
  rw [polyTypeOfPartition_def, psort_eq_iff_perm, PolyComp.ofComposition_blocks,
    PolyComp.ofComposition_blocks]
  have hp : α.blocks.Perm (compOfPartition (Nat.Partition.ofComposition d α)).blocks := by
    rw [← Multiset.coe_eq_coe, compOfPartition_blocks, Multiset.sort_eq,
      Nat.Partition.ofComposition_parts]
  exact hp.pmap _

/-- **Proposition (`prop:H-P`, partition harmonic-mean form)** via `lem:z-harmonic`:
`H_d = ∑_{μ ∈ Par(d)} P_{(μ)^1} / z_μ`. -/
theorem HGen_eq_sum_partition_PGen (R : Type*) [CommRing R] [Algebra ℚ R] (d : ℕ) :
    HGen R d = ∑ μ : Nat.Partition d,
      algebraMap ℚ R ((TauCeti.zPart μ : ℚ)⁻¹) • evalType (PGen R) (polyTypeOfPartition μ) := by
  rw [HGen_eq_sum_comp_PGen]
  rw [← Fintype.sum_fiberwise (fun α : Composition d ↦ Nat.Partition.ofComposition d α)]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have hconst : ∀ α : { α : Composition d // Nat.Partition.ofComposition d α = μ },
      evalComp (PGen R) (PolyComp.ofComposition α.1) =
        evalType (PGen R) (polyTypeOfPartition μ) := fun α ↦ by
    rw [evalComp_eq_evalType_psort, psort_ofComposition_eq_polyTypeOfPartition, α.2]
  have hsum_eq : (∑ α : { α : Composition d // Nat.Partition.ofComposition d α = μ },
      algebraMap ℚ R ((compProdZ α.1 : ℚ)⁻¹) • evalComp (PGen R) (PolyComp.ofComposition α.1)) =
      (∑ α : { α : Composition d // Nat.Partition.ofComposition d α = μ },
        algebraMap ℚ R ((compProdZ α.1 : ℚ)⁻¹)) •
        evalType (PGen R) (polyTypeOfPartition μ) := by
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun α _ ↦ by rw [hconst α]
  rw [hsum_eq, ← map_sum, sum_inv_compProdZ_eq_inv_zPart]

end Papers.arxiv_2510_12723
