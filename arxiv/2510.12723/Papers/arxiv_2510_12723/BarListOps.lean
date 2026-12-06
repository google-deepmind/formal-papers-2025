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

/-!
# Sorted Bar-List and Weak Bar Tableau Operations

Reusable pair-detection, pair-erasure, head-erasure, and sorted insertion operations on weakly
ordered `Bar` lists and `WBT m` tableaux for `arXiv:2510.12723v1` inside
`namespace Papers.arxiv_2510_12723` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2510_12723

/-- Insert `B` into a weakly increasing `Bar` list. -/
def insertSortedWeak (B : Bar) : List Bar → List Bar
  | [] => [B]
  | x :: xs => if B ≤ x then B :: x :: xs else x :: insertSortedWeak B xs

@[simp]
theorem insertSortedWeak_nil (B : Bar) : insertSortedWeak B [] = [B] := by rfl

private theorem insertSortedWeak_mem (B : Bar) (bs : List Bar) {y : Bar} :
    y ∈ insertSortedWeak B bs ↔ y = B ∨ y ∈ bs := by
  induction bs with
  | nil => simp [insertSortedWeak]
  | cons z zs ih =>
    dsimp only [insertSortedWeak]; split_ifs
    · simp [List.mem_cons]
    · simp only [List.mem_cons, ih]; tauto

private theorem insertSortedWeak_pairwise (B : Bar) :
    ∀ {bs : List Bar}, bs.Pairwise (· ≤ ·) → (insertSortedWeak B bs).Pairwise (· ≤ ·)
  | [], _ => List.pairwise_singleton _ _
  | x :: xs, hs => by
    dsimp only [insertSortedWeak]; split_ifs with hBx
    · exact List.pairwise_cons.mpr ⟨fun y hy ↦ by
        rcases List.mem_cons.mp hy with rfl | hy'
        exacts [hBx, le_trans hBx ((List.pairwise_cons.mp hs).1 y hy')], hs⟩
    · have hxs := (List.pairwise_cons.mp hs).2
      refine List.pairwise_cons.mpr ⟨fun y hy ↦ ?_, insertSortedWeak_pairwise B hxs⟩
      rcases (insertSortedWeak_mem B xs).mp hy with rfl | hy'
      exacts [le_of_not_ge hBx, (List.pairwise_cons.mp hs).1 y hy']

private theorem insertSortedWeak_sum {M : Type*} [AddCommMonoid M] (f : Bar → M) (B : Bar) :
    ∀ bs : List Bar, ((insertSortedWeak B bs).map f).sum = f B + (bs.map f).sum
  | [] => by simp [insertSortedWeak]
  | x :: xs => by
    dsimp only [insertSortedWeak]; split_ifs
    · simp
    · rw [List.map_cons, List.sum_cons, insertSortedWeak_sum f B xs]; simp [add_left_comm]

private theorem insertSortedWeak_length (B : Bar) :
    ∀ bs : List Bar, (insertSortedWeak B bs).length = bs.length + 1
  | [] => rfl
  | x :: xs => by
    dsimp only [insertSortedWeak]; split_ifs <;> simp [insertSortedWeak_length B xs]

/-- Return the first adjacent equal pair in a `Bar` list, if any. -/
def firstAdjPair? : List Bar → Option Bar
  | [] | [_] => none
  | a :: b :: rest => if a = b then some a else firstAdjPair? (b :: rest)

@[simp]
theorem firstAdjPair_singleton (B : Bar) : firstAdjPair? [B] = none := by rfl

/-- For a sorted `Bar` list, `firstAdjPair? bs = none` iff `bs` has no duplicates. -/
theorem firstAdjPair_none_iff_nodup :
    ∀ bs : List Bar, bs.Pairwise (· ≤ ·) → (firstAdjPair? bs = none ↔ bs.Nodup)
  | [], _ => by simp [firstAdjPair?]
  | [_], _ => by simp [firstAdjPair?]
  | a :: b :: rest, hs => by
    have hpa := List.pairwise_cons.mp hs
    have hpb := hpa.2
    dsimp only [firstAdjPair?]
    by_cases hab : a = b
    · subst hab; simp [List.nodup_cons]
    · simp only [hab, ↓reduceIte, firstAdjPair_none_iff_nodup (b :: rest) hpb]
      conv_rhs => rw [List.nodup_cons]
      refine ⟨fun hnd ↦ ⟨fun hmem ↦ ?_, hnd⟩, fun ⟨_, hnd⟩ ↦ hnd⟩
      rcases List.mem_cons.mp hmem with rfl | htail
      · exact hab rfl
      · exact hab (le_antisymm (hpa.1 b List.mem_cons_self)
          ((List.pairwise_cons.mp hpb).1 a htail))

/-- If `firstAdjPair? bs = some U`, then `U` occurs at least twice in `bs`. -/
theorem firstAdjPair_some_count_ge_two :
    ∀ {bs : List Bar} {U : Bar}, firstAdjPair? bs = some U → 2 ≤ bs.count U
  | [], _, h | [_], _, h => by simp [firstAdjPair?] at h
  | a :: b :: rest, U, h => by
    dsimp only [firstAdjPair?] at h; split_ifs at h with hab
    · subst hab; obtain rfl := Option.some.inj h; simp
    · have ih := firstAdjPair_some_count_ge_two h
      rw [List.count_cons]; omega

/-- In a sorted `Bar` list, `firstAdjPair? bs = some U` yields the minimum repeated bar. -/
theorem firstAdjPair_some_min_dup :
    ∀ {bs : List Bar} {U : Bar}, bs.Pairwise (· ≤ ·) → firstAdjPair? bs = some U →
      ∀ x, 2 ≤ bs.count x → U ≤ x
  | [], _, _, h | [_], _, _, h => by simp [firstAdjPair?] at h
  | a :: b :: rest, U, hs, h => by
    have hpa := List.pairwise_cons.mp hs
    dsimp only [firstAdjPair?] at h; split_ifs at h with hab
    · subst hab; obtain rfl := Option.some.inj h; intro x hx
      have hxin : x ∈ a :: a :: rest := List.count_pos_iff.mp (by omega)
      rcases List.mem_cons.mp hxin with rfl | hx'
      · exact le_rfl
      · exact hpa.1 x hx'
    · intro x hx
      have hne : a ≠ x := by
        rintro rfl
        have h1 : 1 ≤ (b :: rest).count a := by rw [List.count_cons_self] at hx; omega
        have hain : a ∈ b :: rest := List.count_pos_iff.mp h1
        rcases List.mem_cons.mp hain with rfl | htail
        · exact hab rfl
        · exact hab (le_antisymm (hpa.1 b List.mem_cons_self)
            ((List.pairwise_cons.mp hpa.2).1 a htail))
      rw [List.count_cons_of_ne hne] at hx
      exact firstAdjPair_some_min_dup hpa.2 h x hx

private theorem firstAdjPair_eq_of_pairwise {bs : List Bar} (hs : bs.Pairwise (· ≤ ·))
    {U : Bar} (hc : 2 ≤ bs.count U) (hmin : ∀ x, 2 ≤ bs.count x → U ≤ x) :
    firstAdjPair? bs = some U := by
  cases h : firstAdjPair? bs with
  | none =>
    have hnd := (firstAdjPair_none_iff_nodup bs hs).mp h
    have hle := List.nodup_iff_count_le_one.mp hnd U
    omega
  | some V =>
    have hV_c := firstAdjPair_some_count_ge_two h
    have hV_m := firstAdjPair_some_min_dup hs h
    have hUV : U = V := le_antisymm (hmin V hV_c) (hV_m U hc)
    rw [hUV]

/-- Remove two copies of `U` from `bs`. -/
def erasePairOnce (U : Bar) (bs : List Bar) : List Bar :=
  (bs.erase U).erase U

private theorem erasePairOnce_pairwise {U : Bar} {bs : List Bar} (hs : bs.Pairwise (· ≤ ·)) :
    (erasePairOnce U bs).Pairwise (· ≤ ·) := by
  rw [erasePairOnce]
  exact (hs.sublist List.erase_sublist).sublist List.erase_sublist

private theorem insertSortedWeak_erase_pair {B : Bar} :
    ∀ {bs : List Bar}, bs.Pairwise (· ≤ ·) → B ∈ bs →
      insertSortedWeak B (bs.erase B) = bs
  | [], _, h => absurd h List.not_mem_nil
  | x :: xs, hs, hmem => by
    have hxs := (List.pairwise_cons.mp hs).2
    by_cases hBx : B = x
    · subst hBx; rw [List.erase_cons_head]
      cases xs with
      | nil => rfl
      | cons y ys =>
        have hBy : B ≤ y := (List.pairwise_cons.mp hs).1 y List.mem_cons_self
        simp [insertSortedWeak, hBy]
    · rw [List.erase_cons_tail (by simp [Ne.symm hBx])]
      have hxB : x < B := lt_of_le_of_ne ((List.pairwise_cons.mp hs).1 B
        ((List.mem_cons.mp hmem).elim (fun h ↦ absurd h hBx) id)) (Ne.symm hBx)
      have hnle : ¬ B ≤ x := not_le_of_gt hxB
      dsimp only [insertSortedWeak]; rw [ite_eq_right hnle]
      exact congrArg (x :: ·) (insertSortedWeak_erase_pair hxs
        ((List.mem_cons.mp hmem).elim (fun h ↦ absurd h hBx) id))

/-- Inserting two copies of `B` after erasing a pair of `B`s restores a sorted `Bar` list. -/
theorem insertSortedWeak_twice_erasePairOnce {B : Bar} {bs : List Bar}
    (hs : bs.Pairwise (· ≤ ·)) (hc : 2 ≤ bs.count B) :
    insertSortedWeak B (insertSortedWeak B (erasePairOnce B bs)) = bs := by
  have h1 : B ∈ bs := List.count_pos_iff.mp (by omega)
  have h2 : B ∈ bs.erase B := by rw [← List.count_pos_iff, List.count_erase_self]; omega
  rw [erasePairOnce, insertSortedWeak_erase_pair (hs.sublist List.erase_sublist) h2,
    insertSortedWeak_erase_pair hs h1]

/-- Erasing a pair of `B`s after inserting two copies of `B` restores `bs`. -/
theorem erasePairOnce_insertSortedWeak_twice (B : Bar) (bs : List Bar) :
    erasePairOnce B (insertSortedWeak B (insertSortedWeak B bs)) = bs := by
  have he : ∀ (x : Bar) (l : List Bar), (insertSortedWeak x l).erase x = l := fun x l ↦ by
    induction l with
    | nil => simp [insertSortedWeak]
    | cons y ys ih =>
      dsimp only [insertSortedWeak]; split_ifs with hxy
      · simp
      · have hne : y ≠ x := fun h ↦ hxy (h ▸ le_rfl)
        rw [List.erase_cons_tail (by simp [hne]), ih]
  rw [erasePairOnce, he B (insertSortedWeak B bs), he B bs]

private theorem insertSortedWeak_count_self (B : Bar) (bs : List Bar) :
    (insertSortedWeak B bs).count B = bs.count B + 1 := by
  induction bs with
  | nil => simp [insertSortedWeak]
  | cons y ys ih =>
    dsimp only [insertSortedWeak]; split_ifs with hBy
    · simp
    · have hne : y ≠ B := fun h ↦ hBy (h ▸ le_rfl)
      rw [List.count_cons_of_ne hne, List.count_cons_of_ne hne, ih]

private theorem insertSortedWeak_count_of_ne {B U : Bar} (h : U ≠ B) (bs : List Bar) :
    (insertSortedWeak B bs).count U = bs.count U := by
  induction bs with
  | nil => simp [insertSortedWeak, h.symm]
  | cons y ys ih =>
    dsimp only [insertSortedWeak]; split_ifs
    · rw [List.count_cons_of_ne h.symm]
    · by_cases hyU : y = U
      · subst hyU; rw [List.count_cons_self, List.count_cons_self, ih]
      · rw [List.count_cons_of_ne hyU, List.count_cons_of_ne hyU, ih]

/-- Erasing a pair of `U`s preserves counts of all bars `x ≠ U`. -/
theorem erasePairOnce_count_of_ne {U x : Bar} (h : x ≠ U) (bs : List Bar) :
    (erasePairOnce U bs).count x = bs.count x := by
  rw [erasePairOnce, List.count_erase_of_ne h, List.count_erase_of_ne h]

private theorem erasePairOnce_sum {M : Type*} [AddCommMonoid M] (f : Bar → M) {U : Bar}
    {bs : List Bar} (hc : 2 ≤ bs.count U) :
    ((erasePairOnce U bs).map f).sum + f U + f U = (bs.map f).sum := by
  have h1 : U ∈ bs := List.count_pos_iff.mp (by omega)
  have h2 : U ∈ bs.erase U := by rw [← List.count_pos_iff, List.count_erase_self]; omega
  have hp1 : (U :: bs.erase U).Perm bs := (List.perm_cons_erase h1).symm
  have hp2 : (U :: (bs.erase U).erase U).Perm (bs.erase U) := (List.perm_cons_erase h2).symm
  have hsum1 := (hp1.map f).sum_eq
  have hsum2 := (hp2.map f).sum_eq
  rw [List.map_cons, List.sum_cons] at hsum1 hsum2
  rw [erasePairOnce, ← hsum1, ← hsum2]
  abel

private theorem erasePairOnce_length {U : Bar} {bs : List Bar} (hc : 2 ≤ bs.count U) :
    (erasePairOnce U bs).length + 2 = bs.length := by
  have h1 : U ∈ bs := List.count_pos_iff.mp (by omega)
  have h2 : U ∈ bs.erase U := by rw [← List.count_pos_iff, List.count_erase_self]; omega
  rw [erasePairOnce, List.length_erase_of_mem h2, List.length_erase_of_mem h1]
  have hlen_le : bs.count U ≤ bs.length := List.count_le_length
  omega

private theorem nodup_head_lt_of_mem {B x : Bar} {bs : List Bar} (hs : (B :: bs).Pairwise (· ≤ ·))
    (hnd : (B :: bs).Nodup) (hx : x ∈ bs) : B < x := by
  have hle : B ≤ x := (List.pairwise_cons.mp hs).1 x hx
  have hne : B ≠ x := fun h ↦ ((List.nodup_cons.mp hnd).1) (h ▸ hx)
  exact lt_of_le_of_ne hle hne

/-- Drop the head bar of a nonempty `WBT m`. -/
def wbtEraseHeadNodup {m : ℕ} (W : WBT m) (hne : W.bars ≠ []) :
    WBT (m - (W.bars.head hne).lenNat) where
  bars := W.bars.tail
  sorted := W.sorted.sublist (List.tail_sublist W.bars)
  sum_len := by
    have hcons : W.bars.head hne :: W.bars.tail = W.bars := List.cons_head_tail hne
    have hs := W.sum_len
    rw [← hcons, List.map_cons, List.sum_cons] at hs
    omega

/-- The `.bars` list of `wbtEraseHeadNodup W hne` is `W.bars.tail`. -/
theorem wbt_erase_head_nodup_bars {m : ℕ} (W : WBT m) (hne : W.bars ≠ []) :
    (wbtEraseHeadNodup W hne).bars = W.bars.tail := by rfl

/-- Head erasure preserves `Nodup` of the bar list. -/
theorem wbt_erase_head_nodup_flag {m : ℕ} (W : WBT m) (hne : W.bars ≠ [])
    (hnd : W.bars.Nodup) : (wbtEraseHeadNodup W hne).bars.Nodup := by
  rcases W with ⟨bars, _, _⟩
  cases bars with
  | nil => exact absurd rfl hne
  | cons b bs => exact (List.nodup_cons.mp hnd).2

/-- Insert a single bar `B` into a weak bar tableau `W`. -/
def wbtInsert (B : Bar) {m : ℕ} (W : WBT m) : WBT (m + B.lenNat) where
  bars := insertSortedWeak B W.bars
  sorted := insertSortedWeak_pairwise B W.sorted
  sum_len := by rw [insertSortedWeak_sum, W.sum_len, add_comm]

/-- The `.bars` list of `wbtInsert B W` is `insertSortedWeak B W.bars`. -/
theorem wbt_insert_bars (B : Bar) {m : ℕ} (W : WBT m) :
    (wbtInsert B W).bars = insertSortedWeak B W.bars := by rfl

/-- Insert two copies of `B` into a weak bar tableau `W`. -/
def wbtInsertTwice (B : Bar) {m : ℕ} (W : WBT m) : WBT (m + 2 * B.lenNat) where
  bars := insertSortedWeak B (insertSortedWeak B W.bars)
  sorted := insertSortedWeak_pairwise B (insertSortedWeak_pairwise B W.sorted)
  sum_len := by rw [insertSortedWeak_sum, insertSortedWeak_sum, W.sum_len]; ring

/-- The `.bars` list of `wbtInsertTwice B W` is double sorted insertion. -/
theorem wbt_insert_twice_bars (B : Bar) {m : ℕ} (W : WBT m) :
    (wbtInsertTwice B W).bars = insertSortedWeak B (insertSortedWeak B W.bars) := by rfl

/-- Erase one matching pair of `U`s from `W`. -/
def wbtErasePair (U : Bar) {m : ℕ} (W : WBT m) (hc : 2 ≤ W.bars.count U) :
    WBT (m - 2 * U.lenNat) where
  bars := erasePairOnce U W.bars
  sorted := erasePairOnce_pairwise W.sorted
  sum_len := by
    have hs := erasePairOnce_sum Bar.lenNat hc
    rw [W.sum_len] at hs; omega

/-- The `.bars` list of `wbtErasePair U W hc` is `erasePairOnce U W.bars`. -/
theorem wbt_erase_pair_bars (U : Bar) {m : ℕ} (W : WBT m) (hc : 2 ≤ W.bars.count U) :
    (wbtErasePair U W hc).bars = erasePairOnce U W.bars := by rfl

/-- Twice the length of a repeated bar `U` in `W` is at most `m`. -/
theorem wbt_len_twice_le_of_count {m : ℕ} (W : WBT m) {U : Bar}
    (hc : 2 ≤ W.bars.count U) : 2 * U.lenNat ≤ m := by
  have hs := erasePairOnce_sum Bar.lenNat hc
  rw [W.sum_len] at hs; omega

/-- A weak bar tableau of degree `0` has an empty bar list. -/
theorem wbt_bars_eq_nil_of_zero {m : ℕ} (hm : m = 0) (W : WBT m) : W.bars = [] := by
  subst hm; have hs := W.sum_len
  cases h : W.bars with
  | nil => rfl
  | cons b bs =>
    rw [h, List.map_cons, List.sum_cons] at hs
    exact absurd hs (by have := b.lenNat_pos; omega)

/-- Head erasure decomposes `W.monom`. -/
theorem wbt_erase_head_nodup_monom {m : ℕ} (W : WBT m) (hne : W.bars ≠ []) :
    (W.bars.head hne).monom + (wbtEraseHeadNodup W hne).monom = W.monom := by
  rw [WBT.monom_def (wbtEraseHeadNodup W hne), WBT.monom_def W, wbtEraseHeadNodup]
  dsimp only; conv_rhs => rw [← List.cons_head_tail hne, List.map_cons, List.sum_cons]

/-- Bar insertion adds `B.monom` to `W.monom`. -/
theorem wbt_insert_monom (B : Bar) {m : ℕ} (W : WBT m) :
    (wbtInsert B W).monom = B.monom + W.monom := by
  rw [WBT.monom_def, WBT.monom_def, wbtInsert]; exact insertSortedWeak_sum Bar.monom B W.bars

/-- Bar insertion increments `numRows` by `1`. -/
theorem wbt_insert_numRows (B : Bar) {m : ℕ} (W : WBT m) :
    (wbtInsert B W).numRows = W.numRows + 1 := by
  rw [WBT.numRows_apply, WBT.numRows_apply, wbtInsert]; exact insertSortedWeak_length B W.bars

/-- Double bar insertion adds `2 • B.monom` to `W.monom`. -/
theorem wbt_insert_twice_monom (B : Bar) {m : ℕ} (W : WBT m) :
    (wbtInsertTwice B W).monom = 2 • B.monom + W.monom := by
  rw [WBT.monom_def (wbtInsertTwice B W), WBT.monom_def W, wbtInsertTwice]; dsimp only
  rw [insertSortedWeak_sum, insertSortedWeak_sum, two_smul, add_assoc]

/-- Double bar insertion increments `numRows` by `2`. -/
theorem wbt_insert_twice_numRows (B : Bar) {m : ℕ} (W : WBT m) :
    (wbtInsertTwice B W).numRows = W.numRows + 2 := by
  rw [WBT.numRows_apply (wbtInsertTwice B W), WBT.numRows_apply W, wbtInsertTwice]; dsimp only
  rw [insertSortedWeak_length, insertSortedWeak_length]

/-- Pair erasure splits `W.monom` into `(wbtErasePair U W hc).monom + 2 • U.monom`. -/
theorem wbt_erase_pair_monom (U : Bar) {m : ℕ} (W : WBT m) (hc : 2 ≤ W.bars.count U) :
    (wbtErasePair U W hc).monom + 2 • U.monom = W.monom := by
  rw [WBT.monom_def (wbtErasePair U W hc), WBT.monom_def W, wbtErasePair]; dsimp only
  rw [two_smul, ← add_assoc]; exact erasePairOnce_sum Bar.monom hc

/-- Pair erasure decrements `numRows` by `2`. -/
theorem wbt_erase_pair_numRows (U : Bar) {m : ℕ} (W : WBT m) (hc : 2 ≤ W.bars.count U) :
    (wbtErasePair U W hc).numRows + 2 = W.numRows := by
  rw [WBT.numRows_apply (wbtErasePair U W hc), WBT.numRows_apply W, wbtErasePair]
  exact erasePairOnce_length hc

/-- The head bar length is at most `m`. -/
theorem wbt_erase_head_nodup_len {m : ℕ} (W : WBT m) (hne : W.bars ≠ []) :
    (W.bars.head hne).lenNat ≤ m := by
  have hs := W.sum_len; rw [← List.cons_head_tail hne, List.map_cons, List.sum_cons] at hs; omega

/-- In a duplicate-free `WBT m`, the head bar is strictly smaller than every tail bar. -/
theorem wbt_bars_head_lt_of_nodup {m : ℕ} (W : WBT m) (hne : W.bars ≠ [])
    (hnd : W.bars.Nodup) {x : Bar} (hx : x ∈ W.bars.tail) : W.bars.head hne < x := by
  rcases List.exists_cons_of_ne_nil hne with ⟨b, bs, hb⟩
  have hsort := W.sorted; rw [hb] at hsort hnd
  simp only [hb, List.head_cons, List.tail_cons] at hx ⊢
  exact nodup_head_lt_of_mem hsort hnd hx

/-- Inserting `U < W.bars.head` prepends `U` to `W.bars`. -/
theorem wbt_insert_head_lt_bars {m : ℕ} (W : WBT m) (hne : W.bars ≠ []) {U : Bar}
    (hUB : U < W.bars.head hne) : (wbtInsert U W).bars = U :: W.bars := by
  rw [wbtInsert]; dsimp only
  rcases List.exists_cons_of_ne_nil hne with ⟨b, bs, hb⟩
  simp only [hb, List.head_cons] at hUB ⊢
  simp [insertSortedWeak, hUB.le]

/-- Inserting `U < W.bars.head` into a duplicate-free `WBT` preserves `Nodup`. -/
theorem wbt_insert_head_lt_nodup {m : ℕ} (W : WBT m) (hne : W.bars ≠ [])
    (hnd : W.bars.Nodup) {U : Bar} (hUB : U < W.bars.head hne) :
    (wbtInsert U W).bars.Nodup := by
  rw [wbt_insert_head_lt_bars W hne hUB, List.nodup_cons]
  refine ⟨fun hmem ↦ ?_, hnd⟩
  rcases List.exists_cons_of_ne_nil hne with ⟨b, bs, hb⟩
  have hsort := W.sorted; rw [hb] at hsort hmem
  simp only [hb, List.head_cons] at hUB
  rcases List.mem_cons.mp hmem with rfl | htail
  · exact absurd rfl hUB.ne
  · exact absurd ((List.pairwise_cons.mp hsort).1 U htail) (not_le_of_gt hUB)

/-- Reinserting the head bar into `W.bars.tail` recovers `W.bars`. -/
theorem wbt_insert_head_erase_head {m : ℕ} (W : WBT m) (hne : W.bars ≠ []) :
    insertSortedWeak (W.bars.head hne) W.bars.tail = W.bars := by
  rcases List.exists_cons_of_ne_nil hne with ⟨b, bs, hb⟩
  have hsort := W.sorted; rw [hb] at hsort
  simp only [hb, List.head_cons, List.tail_cons]
  cases bs with
  | nil => rfl
  | cons y ys =>
    have hby : b ≤ y := (List.pairwise_cons.mp hsort).1 y List.mem_cons_self
    simp [insertSortedWeak, hby]

/-- Inserting two copies of `B ≤ U` makes `B` the first adjacent repeated pair. -/
theorem wbt_insert_twice_firstAdjPair {B : Bar} {bs : List Bar}
    (hs : bs.Pairwise (· ≤ ·))
    (hmin : firstAdjPair? bs = none ∨ ∃ U, firstAdjPair? bs = some U ∧ B ≤ U) :
    firstAdjPair? (insertSortedWeak B (insertSortedWeak B bs)) = some B := by
  refine firstAdjPair_eq_of_pairwise
    (insertSortedWeak_pairwise B (insertSortedWeak_pairwise B hs)) ?_ ?_
  · rw [insertSortedWeak_count_self, insertSortedWeak_count_self]; omega
  · intro x hx
    by_cases hxB : x = B
    · rw [hxB]
    · rw [insertSortedWeak_count_of_ne hxB, insertSortedWeak_count_of_ne hxB] at hx
      rcases hmin with hnone | ⟨U, hU, hBU⟩
      · have hle1 := List.nodup_iff_count_le_one.mp
          ((firstAdjPair_none_iff_nodup bs hs).mp hnone) x; omega
      · exact hBU.trans (firstAdjPair_some_min_dup hs hU x hx)

end Papers.arxiv_2510_12723
