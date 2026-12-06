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
public import Papers.arxiv_2510_12723.HEPStackSlash

/-!
# Dyadic Polycomposition Layers and `H` in `E^+` (`prop:HinE+`, Section 5.1)

Formalizes the dyadic layer decomposition `DyadicCompSBTs` / `dyadicCompEquiv` and Section 5.1
(`prop:HinE+`, `psymTM_draft7.tex` lines 1403–1437) of `arXiv:2510.12723v1` inside
`namespace Papers.arxiv_2510_12723` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2510_12723

open Finset

/-! ### Private Binary and List Helpers -/

/-- The dyadic multiplicity `2^k` viewed in `ℕ+`. -/
def twoPowPNat (k : ℕ) : ℕ+ := ⟨2 ^ k, Nat.two_pow_pos k⟩

@[simp]
theorem twoPowPNat_coe (k : ℕ) : (twoPowPNat k : ℕ) = 2 ^ k := by
  unfold twoPowPNat; rfl

theorem twoPowPNat_inj {k₁ k₂ : ℕ} (h : twoPowPNat k₁ = twoPowPNat k₂) : k₁ = k₂ :=
  Nat.pow_right_injective (by decide : 1 < 2) (congrArg PNat.val h)

theorem sum_fin_getElem_add_local {α M : Type*} [AddCommMonoid M] (l : List α)
    (f : α → M) : (∑ i : Fin l.length, f l[i.1]) = (l.map f).sum := by
  induction l with | nil => simp | cons _ _ ih => simp [Fin.sum_univ_succ, ih]

theorem sum_fin_eq_map_finRange_local {M : Type*} [AddCommMonoid M] (n : ℕ)
    (f : Fin n → M) : (∑ i : Fin n, f i) = ((List.finRange n).map f).sum := by
  rw [← sum_fin_getElem_add_local (List.finRange n)]
  exact Finset.sum_equiv (Fin.castOrderIso (by simp)).toEquiv (fun _ ↦ by simp) fun i _ ↦ by simp

private theorem sum_fin_eq_range_val {d : ℕ} (f : ℕ → ℕ) :
    (∑ k : Fin d, f k.1) = ∑ k ∈ Finset.range d, f k := by
  induction d with
  | zero => simp
  | succ d ih => rw [Fin.sum_univ_castSucc, Finset.sum_range_succ, ← ih]; rfl

private theorem sum_range_pow_testBit :
    ∀ (N n : ℕ), n < 2 ^ N → (∑ k ∈ Finset.range N, if n.testBit k then 2 ^ k else 0) = n
  | 0, n, hn => by simp [Nat.lt_one_iff.mp hn]
  | N + 1, n, hn => by
    rw [Finset.sum_range_succ']
    have hdiv : n / 2 < 2 ^ N := by rw [Nat.pow_succ'] at hn; omega
    have h0 : (if n.testBit 0 then 2 ^ 0 else 0) = n % 2 := by
      simp only [Nat.testBit_zero, Nat.pow_zero]
      cases Nat.mod_two_eq_zero_or_one n with | inl h => simp [h] | inr h => simp [h]
    have hrec : ∀ k, (if n.testBit (k + 1) then 2 ^ (k + 1) else 0) =
        2 * (if (n / 2).testBit k then 2 ^ k else 0) := fun k ↦ by
      have htb : n.testBit (k + 1) = (n / 2).testBit k := by simp [Nat.testBit_succ]
      rw [htb, Nat.pow_succ']; split_ifs <;> ring
    simp_rw [h0, hrec, ← Finset.mul_sum, sum_range_pow_testBit N (n / 2) hdiv]; omega

private theorem sum_fin_pow_testBit {d n : ℕ} (hn : n ≤ d) :
    (∑ k : Fin d, if n.testBit k.1 then 2 ^ k.1 else 0) = n := by
  rw [sum_fin_eq_range_val (fun k ↦ if n.testBit k then 2 ^ k else 0)]
  exact sum_range_pow_testBit d n (lt_of_le_of_lt hn (Nat.lt_pow_self (by decide : 1 < 2)))

private theorem testBit_sum_range_ite :
    ∀ (N : ℕ) (f : ℕ → Bool) (i : ℕ),
      (∑ k ∈ Finset.range N, if f k then 2 ^ k else 0).testBit i =
        if i < N then f i else false
  | 0, _, i => by simp
  | N + 1, f, i => by
    rw [Finset.sum_range_succ']
    have hrec : ∀ k, (if f (k + 1) then 2 ^ (k + 1) else 0) =
        2 * (if f (k + 1) then 2 ^ k else 0) := fun k ↦ by
      rw [Nat.pow_succ']; split_ifs <;> ring
    simp_rw [hrec, ← Finset.mul_sum]
    set M := ∑ k ∈ Finset.range N, if f (k + 1) then 2 ^ k else 0
    have hbit : 2 * M + (if f 0 then 2 ^ 0 else 0) = Nat.bit (f 0) M := by
      cases f 0 <;> simp [Nat.bit, Nat.two_mul]
    rw [hbit]
    cases i with
    | zero => simp
    | succ i =>
      rw [Nat.testBit_bit_succ, testBit_sum_range_ite N (fun k ↦ f (k + 1)) i]
      by_cases hi : i < N
      · rw [ite_eq_left hi, ite_eq_left (Nat.succ_lt_succ hi)]
      · rw [ite_eq_right hi, ite_eq_right (show ¬ i + 1 < N + 1 by omega)]

private theorem testBit_sum_fin_ite {d : ℕ} (f : Fin d → Bool) (k : Fin d) :
    (∑ j : Fin d, if f j then 2 ^ j.1 else 0).testBit k.1 = f k := by
  let g : ℕ → Bool := fun i ↦ if h : i < d then f ⟨i, h⟩ else false
  have heq : (∑ j : Fin d, if f j then 2 ^ j.1 else 0) =
      ∑ i ∈ Finset.range d, if g i then 2 ^ i else 0 := by
    have hval : (∑ j : Fin d, if f j then 2 ^ j.1 else 0) =
        ∑ j : Fin d, if g j.1 then 2 ^ j.1 else 0 :=
      Finset.sum_congr rfl fun j _ ↦ by simp [g, j.isLt]
    rw [hval, sum_fin_eq_range_val (fun i ↦ if g i then 2 ^ i else 0)]
  rw [heq, testBit_sum_range_ite d g k.1, ite_eq_left k.isLt]; simp [g, k.isLt]

private theorem finRange_succ_last (m : ℕ) :
    List.finRange (m + 1) = (List.finRange m).map Fin.castSucc ++ [Fin.last m] := by
  apply List.ext_getElem
  · simp
  · intro i hi1 _
    by_cases him : i < m
    · rw [List.getElem_finRange, List.getElem_append_left (by simpa), List.getElem_map,
        List.getElem_finRange]; rfl
    · have him' : i = m := by simp only [List.length_finRange] at hi1; omega
      subst him'; rw [List.getElem_finRange, List.getElem_append_right (by simp)]; ext; simp

private theorem filter_split_pow {α : Type*} (f : α → ℕ) (m : ℕ) :
    ∀ (xs : List α), (xs.map f).Pairwise (· ≤ ·) → (∀ x ∈ xs, f x ≤ 2 ^ m) →
      xs.filter (fun x ↦ decide (f x < 2 ^ m)) ++ xs.filter (fun x ↦ f x == 2 ^ m) = xs
  | [], _, _ => rfl
  | x :: xs, hsort, hle => by
    have hxle : f x ≤ 2 ^ m := hle x List.mem_cons_self
    have hsort' : (xs.map f).Pairwise (· ≤ ·) := (List.pairwise_cons.mp hsort).2
    have hle' : ∀ y ∈ xs, f y ≤ 2 ^ m := fun y hy ↦ hle y (List.mem_cons_of_mem _ hy)
    by_cases hxlt : f x < 2 ^ m
    · have hxne : (f x == 2 ^ m) = false := beq_false_of_ne hxlt.ne
      rw [List.filter_cons, List.filter_cons, ite_eq_left (decide_eq_true hxlt),
        ite_eq_right (by simp [hxne]), List.cons_append]
      exact congrArg (x :: ·) (filter_split_pow f m xs hsort' hle')
    · have hxeq : f x = 2 ^ m := le_antisymm hxle (Nat.le_of_not_lt hxlt)
      have hall : ∀ y ∈ xs, f y = 2 ^ m := fun y hy ↦ le_antisymm (hle' y hy)
        (hxeq ▸ (List.pairwise_cons.mp hsort).1 (f y) (List.mem_map_of_mem hy))
      have hnil : xs.filter (fun y ↦ decide (f y < 2 ^ m)) = [] :=
        List.filter_eq_nil_iff.mpr fun y hy ↦ by simp [hall y hy]
      have hself : xs.filter (fun y ↦ f y == 2 ^ m) = xs :=
        List.filter_eq_self.mpr fun y hy ↦ by simp [hall y hy]
      rw [List.filter_cons, List.filter_cons, ite_eq_right (by simp [hxlt]),
        ite_eq_left (by simp [hxeq]), hnil, hself, List.nil_append]

private theorem flatMap_filter_pow_eq_self {α : Type*} (f : α → ℕ) :
    ∀ (m : ℕ) (xs : List α), (xs.map f).Pairwise (· ≤ ·) →
      (∀ x ∈ xs, ∃ k < m, f x = 2 ^ k) →
      ((List.finRange m).flatMap fun k ↦ xs.filter fun x ↦ f x == 2 ^ k.1) = xs
  | 0, xs, _, hm => by
    cases xs with | nil => simp | cons x _ => rcases hm x List.mem_cons_self with ⟨_, hk, _⟩; omega
  | m + 1, xs, hsort, hm => by
    rw [finRange_succ_last, List.flatMap_append, List.flatMap_singleton, List.flatMap_map]
    set xs₁ := xs.filter (fun x ↦ decide (f x < 2 ^ m))
    have hle : ∀ x ∈ xs, f x ≤ 2 ^ m := fun x hx ↦ by
      rcases hm x hx with ⟨k, hk, hxk⟩
      exact hxk ▸ Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.lt_succ_iff.mp hk)
    have hsort₁ : (xs₁.map f).Pairwise (· ≤ ·) := (hsort.sublist (List.filter_sublist.map f))
    have hm₁ : ∀ x ∈ xs₁, ∃ k < m, f x = 2 ^ k := fun x hx ↦ by
      rw [List.mem_filter] at hx; rcases hm x hx.1 with ⟨k, _, hxk⟩
      have hlt : (2 : ℕ) ^ k < 2 ^ m := hxk ▸ decide_eq_true_eq.mp hx.2
      exact ⟨k, (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt, hxk⟩
    have hflt : ∀ k : Fin m, xs.filter (fun x ↦ f x == 2 ^ k.1) =
        xs₁.filter (fun x ↦ f x == 2 ^ k.1) := fun k ↦ by
      symm; rw [List.filter_filter]; refine List.filter_congr fun x _ ↦ ?_
      have hklt : 2 ^ k.1 < 2 ^ m := Nat.pow_lt_pow_right (by decide : 1 < 2) k.isLt
      by_cases hfx : f x = 2 ^ k.1 <;> simp [hfx, hklt]
    have hfst : ((List.finRange m).flatMap fun k : Fin m ↦
        xs.filter fun x ↦ f x == 2 ^ (Fin.castSucc k).1) = xs₁ := by
      have hcongr : (fun k : Fin m ↦ xs.filter fun x ↦ f x == 2 ^ (Fin.castSucc k).1) =
          (fun k : Fin m ↦ xs₁.filter fun x ↦ f x == 2 ^ k.1) := funext hflt
      rw [hcongr]; exact flatMap_filter_pow_eq_self f m xs₁ hsort₁ hm₁
    change ((List.finRange m).flatMap fun a ↦ xs.filter fun x ↦ f x == 2 ^ a.castSucc.1) ++
        xs.filter (fun x ↦ f x == 2 ^ (Fin.last m).1) = xs
    rw [hfst, Fin.val_last]; exact filter_split_pow f m xs hsort hle

private theorem pairwise_flatMap_finRange {α : Type*} (r : α → α → Prop)
    (f : ℕ → List α) (hwithin : ∀ k, (f k).Pairwise r)
    (hbetween : ∀ k₁ k₂, k₁ < k₂ → ∀ a ∈ f k₁, ∀ b ∈ f k₂, r a b) :
    ∀ m : ℕ, ((List.finRange m).flatMap fun k : Fin m ↦ f k.1).Pairwise r
  | 0 => by simp
  | m + 1 => by
    rw [finRange_succ_last, List.flatMap_append, List.flatMap_singleton, List.flatMap_map]
    change (((List.finRange m).flatMap fun a : Fin m ↦ f a.1) ++ f m).Pairwise r
    refine List.pairwise_append.mpr ⟨pairwise_flatMap_finRange r f hwithin hbetween m, hwithin m,
      fun a ha b hb ↦ ?_⟩
    rw [List.mem_flatMap] at ha; rcases ha with ⟨k, _, hak⟩
    exact hbetween k.1 m k.isLt a hak b hb

private theorem filter_flatMap_finRange_eq {α : Type*} (d : ℕ) (f : Fin d → List α)
    (p : Fin d → α → Bool) (hmatch : ∀ k₁ k₂ : Fin d, ∀ x ∈ f k₁, p k₂ x = decide (k₁ = k₂))
    (k₀ : Fin d) :
    ((List.finRange d).flatMap f).filter (p k₀) = f k₀ := by
  rw [List.filter_flatMap]
  have hcongr : (List.finRange d).map (fun k ↦ (f k).filter (p k₀)) =
      (List.finRange d).map (fun k ↦ if k = k₀ then f k₀ else []) := by
    refine List.map_congr_left fun k _ ↦ ?_
    by_cases hk : k = k₀
    · subst hk; rw [ite_eq_left rfl, List.filter_eq_self]
      intro x hx; simp [hmatch k k x hx]
    · rw [ite_eq_right hk, List.filter_eq_nil_iff]
      intro x hx; simp [hmatch k k₀ x hx, hk]
  have hflat : ∀ (l : List (Fin d)) (g : Fin d → List α),
      l.flatMap g = (l.map g).flatten := fun l g ↦
    by induction l with | nil => rfl | cons _ _ ih => simp [ih]
  rw [hflat, hcongr, ← hflat]; clear hcongr hmatch hflat
  have haux : ∀ (l : List (Fin d)), l.Nodup → k₀ ∈ l →
      (l.flatMap fun k ↦ if k = k₀ then f k₀ else []) = f k₀ := fun l ↦ by
    induction l with
    | nil => intro _ hk; exact absurd hk List.not_mem_nil
    | cons k l ih =>
      intro hnd hk; obtain ⟨hkl, hnd'⟩ := List.nodup_cons.mp hnd; rw [List.flatMap_cons]
      rcases List.mem_cons.mp hk with rfl | hk'
      · have hnil : (l.flatMap fun j ↦ if j = k₀ then f k₀ else []) = [] :=
          List.flatMap_eq_nil_iff.mpr fun j hj ↦ by simp [show j ≠ k₀ from fun h ↦ hkl (h ▸ hj)]
        rw [ite_eq_left rfl, hnil, List.append_nil]
      · have hne : k ≠ k₀ := fun h ↦ hkl (h ▸ hk')
        rw [ite_eq_right hne, List.nil_append]; exact ih hnd' hk'
  exact haux (List.finRange d) (List.nodup_finRange d) (List.mem_finRange k₀)

private theorem flatMap_sum_eq_sum_fin {ι α : Type*} (l : List ι) (f : ι → List α)
    {M : Type*} [AddCommMonoid M] (g : α → M) :
    ((l.flatMap f).map g).sum = (l.map fun k ↦ ((f k).map g).sum).sum := by
  induction l with | nil => simp | cons _ _ ih => simp [List.flatMap_cons, ih]

private theorem neg_one_pow_succ_local {R : Type*} [CommRing R] (k : ℕ) :
    (-1 : R) ^ (k + 1) = - (-1 : R) ^ k := by rw [pow_succ, mul_neg_one]

/-! ### Dyadic Polycomposition Layers and `DyadicCompSBTs` Equivalence -/

private abbrev BlockSBT := Σ b : PolyBlock, SBT (b.deg : ℕ)

private theorem blockSBT_eq {x y : BlockSBT} (hb : x.1 = y.1)
    (hs : x.2.toWBT.bars = y.2.toWBT.bars) : x = y := by
  rcases x with ⟨bx, sx⟩; rcases y with ⟨by_, sy⟩
  dsimp only at hb hs; subst hb; exact congrArg (Sigma.mk bx) (SBT.ext (WBT.ext hs))

private theorem psbt_tabs_congr {d : ℕ} {δ : PolyComp d} (P : PSBT δ)
    {i j : Fin δ.blocks.length} (hij : i.1 = j.1) : (P i).toWBT.bars = (P j).toWBT.bars := by
  obtain rfl : i = j := Fin.ext hij; rfl

private theorem psbt_tabs_monom_congr {d : ℕ} {δ : PolyComp d} (P : PSBT δ)
    {i j : Fin δ.blocks.length} (hij : i.1 = j.1) : (P i).monom = (P j).monom := by
  obtain rfl : i = j := Fin.ext hij; rfl

private theorem compSbt_tabs_bars_congr {m : ℕ} (C : CompSBT m) {i j : Fin C.comp.length}
    (hij : i.1 = j.1) : (C.tabs i).toWBT.bars = (C.tabs j).toWBT.bars := by
  obtain rfl : i = j := Fin.ext hij; rfl

private theorem dyadic_psbt_heq {d : ℕ} {δ₁ δ₂ : {δ : PolyComp d // δ.IsDyadic}} (hδ : δ₁ = δ₂)
    (P₁ : PSBT δ₁.1) (P₂ : PSBT δ₂.1)
    (hb : ∀ i : Fin δ₁.1.blocks.length, (P₁ i).toWBT.bars =
      (P₂ ⟨i.1, congrArg (fun x ↦ x.1.blocks.length) hδ ▸ i.2⟩).toWBT.bars) :
    HEq P₁ P₂ := by
  cases hδ; exact heq_of_eq (PSBT.ext (funext fun i ↦ SBT.ext (WBT.ext (hb i))))

private theorem dyadic_block_lt {d : ℕ} (δ : {δ : PolyComp d // δ.IsDyadic})
    {b : PolyBlock} (hb : b ∈ δ.1.blocks) :
    ∃ k : Fin d, b.mult = twoPowPNat k.1 := by
  rcases PolyComp.isDyadic_iff_exists_pow.mp δ.2 b hb with ⟨k, hk⟩
  have hle : (b.mult : ℕ) ≤ d := δ.1.mem_blocks_mult_le hb
  have hlt : k < 2 ^ k := Nat.lt_pow_self (by decide : 1 < 2)
  exact ⟨⟨k, by omega⟩, PNat.eq hk⟩

private structure DyadicList (d : ℕ) where
  blocks : List BlockSBT
  mult_sorted : (blocks.map fun x ↦ x.1.mult).Pairwise (· ≤ ·)
  sum_size : (blocks.map fun x ↦ x.1.size).sum = d
  dyadic : ∀ x ∈ blocks, ∃ k : Fin d, x.1.mult = twoPowPNat k.1

private theorem DyadicList.ext {d : ℕ} {L₁ L₂ : DyadicList d} (h : L₁.blocks = L₂.blocks) :
    L₁ = L₂ := by
  cases L₁; cases L₂; dsimp only at h; subst h; rfl

private noncomputable def dyadicListMonom {d : ℕ} (L : DyadicList d) : MonoExp :=
  (L.blocks.map fun x ↦ (x.1.mult : ℕ) • x.2.monom).sum

private def dyadicListToPolyComp {d : ℕ} (L : DyadicList d) : {δ : PolyComp d // δ.IsDyadic} :=
  ⟨{ blocks := L.blocks.map Sigma.fst
     mult_sorted := by rw [List.map_map]; exact L.mult_sorted
     sum_size := by rw [List.map_map]; exact L.sum_size },
   by
     rw [PolyComp.isDyadic_iff_exists_pow]; intro b hb
     rw [List.mem_map] at hb; rcases hb with ⟨x, hx, rfl⟩
     rcases L.dyadic x hx with ⟨k, hk⟩; exact ⟨k.1, congrArg PNat.val hk⟩⟩

private theorem dyadicListToPolyComp_blocks_length {d : ℕ} (L : DyadicList d) :
    (dyadicListToPolyComp L).1.blocks.length = L.blocks.length := by simp [dyadicListToPolyComp]

private theorem dyadicListToPolyComp_blocks_getElem {d : ℕ} (L : DyadicList d) (i : ℕ)
    (hi₁ : i < (dyadicListToPolyComp L).1.blocks.length) (hi₂ : i < L.blocks.length) :
    (dyadicListToPolyComp L).1.blocks[i]'hi₁ = L.blocks[i].1 := by simp [dyadicListToPolyComp]

private def psbtToDyadicList_toFun {d : ℕ} (p : Σ δ : {δ : PolyComp d // δ.IsDyadic}, PSBT δ.1) :
    DyadicList d where
  blocks := List.ofFn fun i : Fin p.1.1.blocks.length ↦ ⟨p.1.1.blocks[i.1], p.2 i⟩
  mult_sorted := by
    have hm : ((List.ofFn fun i : Fin p.1.1.blocks.length ↦
        (⟨p.1.1.blocks[i.1], p.2 i⟩ : BlockSBT)).map fun x ↦ x.1.mult) =
        p.1.1.blocks.map PolyBlock.mult := by apply List.ext_getElem <;> simp
    rw [hm]; exact p.1.1.mult_sorted
  sum_size := by
    have hs : ((List.ofFn fun i : Fin p.1.1.blocks.length ↦
        (⟨p.1.1.blocks[i.1], p.2 i⟩ : BlockSBT)).map fun x ↦ x.1.size) =
        p.1.1.blocks.map PolyBlock.size := by apply List.ext_getElem <;> simp
    rw [hs]; exact p.1.1.sum_size
  dyadic := fun x hx ↦ by
    rw [List.mem_ofFn] at hx; rcases hx with ⟨i, rfl⟩
    exact dyadic_block_lt p.1 (List.getElem_mem i.isLt)

private theorem psbtToDyadicList_toFun_blocks_getElem {d : ℕ}
    (p : Σ δ : {δ : PolyComp d // δ.IsDyadic}, PSBT δ.1) (i : ℕ)
    (h₁ : i < (psbtToDyadicList_toFun p).blocks.length) (h₂ : i < p.1.1.blocks.length) :
    (psbtToDyadicList_toFun p).blocks[i]'h₁ = ⟨p.1.1.blocks[i]'h₂, p.2 ⟨i, h₂⟩⟩ := by
  simp [psbtToDyadicList_toFun]

private def psbtToDyadicListEquiv (d : ℕ) :
    (Σ δ : {δ : PolyComp d // δ.IsDyadic}, PSBT δ.1) ≃ DyadicList d where
  toFun := psbtToDyadicList_toFun
  invFun L :=
    ⟨dyadicListToPolyComp L,
     ⟨fun i ↦
       let hi : i.1 < L.blocks.length := by
         rw [← dyadicListToPolyComp_blocks_length L]; exact i.isLt
       (L.blocks[i.1]'hi).2.cast (by rw [dyadicListToPolyComp_blocks_getElem L i.1 i.isLt hi])⟩⟩
  left_inv p := by
    have hδ : dyadicListToPolyComp (psbtToDyadicList_toFun p) = p.1 := by
      ext1; ext1; apply List.ext_getElem <;> simp [dyadicListToPolyComp, psbtToDyadicList_toFun]
    refine Sigma.ext hδ (dyadic_psbt_heq hδ _ _ fun i ↦ ?_)
    have hi : i.1 < (psbtToDyadicList_toFun p).blocks.length := by
      simpa [dyadicListToPolyComp_blocks_length] using i.isLt
    have hip : i.1 < p.1.1.blocks.length := by
      simpa [psbtToDyadicList_toFun] using hi
    change (SBT.cast _ ((psbtToDyadicList_toFun p).blocks[i.1]'hi).2).toWBT.bars = _
    rw [SBT.cast_toWBT, WBT.cast_bars, psbtToDyadicList_toFun_blocks_getElem p i.1 hi hip]
  right_inv L := DyadicList.ext <| by
    apply List.ext_getElem
    · rw [psbtToDyadicList_toFun, List.length_ofFn, dyadicListToPolyComp_blocks_length]
    · intro i hi1 hi2; simp only [psbtToDyadicList_toFun, List.getElem_ofFn]
      exact blockSBT_eq (dyadicListToPolyComp_blocks_getElem _ i _ hi2)
        (by simp [SBT.cast_toWBT, WBT.cast_bars])

private theorem psbtToDyadicListEquiv_monom (d : ℕ)
    (p : Σ δ : {δ : PolyComp d // δ.IsDyadic}, PSBT δ.1) :
    dyadicListMonom (psbtToDyadicListEquiv d p) = p.2.monom := by
  rw [dyadicListMonom, PSBT.monom_def, sum_fin_eq_map_finRange_local]
  change ((psbtToDyadicList_toFun p).blocks.map fun x ↦ (x.1.mult : ℕ) • x.2.monom).sum = _
  congr 1; apply List.ext_getElem
  · simp [psbtToDyadicList_toFun]
  · intro i hi1 hi2
    have hbl : i < (psbtToDyadicList_toFun p).blocks.length := by simpa using hi1
    have hi : i < p.1.1.blocks.length := by simpa using hi2
    rw [List.getElem_map, List.getElem_map, psbtToDyadicList_toFun_blocks_getElem p i hbl hi]
    dsimp only
    rw [List.getElem_finRange]
    exact congrArg (_ • ·) (psbt_tabs_monom_congr p.2 (i := ⟨i, hi⟩) (j := ⟨i, hi⟩) rfl)

private theorem psbtToDyadicListEquiv_length (d : ℕ)
    (p : Σ δ : {δ : PolyComp d // δ.IsDyadic}, PSBT δ.1) :
    (psbtToDyadicListEquiv d p).blocks.length = p.1.1.length := by
  simp [psbtToDyadicListEquiv, psbtToDyadicList_toFun, PolyComp.length_def]

/-- Decomposition of a dyadic `PSBT` into `CompSBT` layers indexed by dyadic power `2^k`. -/
structure DyadicCompSBTs (d : ℕ) where
  /-- The `CompSBT` at dyadic layer `2^k`. -/
  layers : (k : Fin d) → Σ m : ℕ, CompSBT m
  /-- Total degree identity `∑ k, 2^k * deg(layer k) = d`. -/
  sum_deg : (∑ k : Fin d, 2 ^ k.1 * (layers k).1) = d

namespace DyadicCompSBTs

theorem ext_layers {d : ℕ} {L₁ L₂ : DyadicCompSBTs d} (h : L₁.layers = L₂.layers) :
    L₁ = L₂ := by cases L₁; cases L₂; subst h; rfl

theorem ext_layer_fn {d : ℕ} {L₁ L₂ : DyadicCompSBTs d}
    (h : ∀ k : Fin d, L₁.layers k = L₂.layers k) : L₁ = L₂ :=
  ext_layers (funext h)

/-- Total number of blocks across all dyadic layers of `L`. -/
@[expose] def length {d : ℕ} (L : DyadicCompSBTs d) : ℕ :=
  ∑ k : Fin d, (L.layers k).2.length

/-- Monomial weight `∑ k, 2^k • (L.layers k).2.monom` of `L`. -/
@[expose] noncomputable def monom {d : ℕ} (L : DyadicCompSBTs d) : MonoExp :=
  ∑ k : Fin d, (2 ^ k.1) • (L.layers k).2.monom

end DyadicCompSBTs

private def compSbtToBlockSBTs {m : ℕ} (k : ℕ) (C : CompSBT m) : List BlockSBT :=
  List.ofFn fun i : Fin C.comp.length ↦
    ⟨⟨⟨C.comp.blocks[i.1], C.comp.blocks_pos' i.1 i.2⟩, twoPowPNat k⟩, C.tabs i⟩

private theorem compSbtToBlockSBTs_mult {m : ℕ} (k : ℕ) (C : CompSBT m)
    {x : BlockSBT} (hx : x ∈ compSbtToBlockSBTs k C) : x.1.mult = twoPowPNat k := by
  rw [compSbtToBlockSBTs, List.mem_ofFn] at hx; rcases hx with ⟨i, rfl⟩; rfl

private theorem compSbtToBlockSBTs_sum_size {m : ℕ} (k : ℕ) (C : CompSBT m) :
    ((compSbtToBlockSBTs k C).map fun x ↦ x.1.size).sum = 2 ^ k * m := by
  have hmap : ((compSbtToBlockSBTs k C).map fun x ↦ x.1.size) =
      C.comp.blocks.map (fun a ↦ a * 2 ^ k) := by
    apply List.ext_getElem
    · simp [compSbtToBlockSBTs, Composition.length]
    · intro i _ _; simp [compSbtToBlockSBTs]; rfl
  have hmul : (C.comp.blocks.map fun a ↦ a * 2 ^ k).sum = C.comp.blocks.sum * 2 ^ k := by
    induction C.comp.blocks with | nil => simp | cons a as ih => simp [ih, Nat.add_mul]
  rw [hmap, hmul, C.comp.blocks_sum, mul_comm]

private def listToCompSBT (k : ℕ) (xs : List BlockSBT)
    (_hk : ∀ x ∈ xs, x.1.mult = twoPowPNat k) : Σ m : ℕ, CompSBT m :=
  ⟨(xs.map fun x ↦ (x.1.deg : ℕ)).sum,
   { comp :=
       { blocks := xs.map fun x ↦ (x.1.deg : ℕ)
         blocks_pos := fun {a} ha ↦ by
           rw [List.mem_map] at ha; rcases ha with ⟨x, _, rfl⟩; exact x.1.deg.pos
         blocks_sum := rfl }
     tabs := fun i ↦ (xs[i.1]'(by simpa [Composition.length] using i.2)).2.cast (by simp) }⟩

private theorem listToCompSBT_fst_eq_sum_size (k : ℕ) (xs : List BlockSBT)
    (hk : ∀ x ∈ xs, x.1.mult = twoPowPNat k) :
    2 ^ k * (listToCompSBT k xs hk).1 = (xs.map fun x ↦ x.1.size).sum := by
  dsimp only [listToCompSBT]
  have hmul : 2 ^ k * (xs.map fun x ↦ (x.1.deg : ℕ)).sum =
      (xs.map fun x ↦ 2 ^ k * (x.1.deg : ℕ)).sum := by
    induction xs with
    | nil => simp
    | cons a as ih =>
      rw [List.map_cons, List.sum_cons, Nat.mul_add, ih fun x hx ↦ hk x (List.mem_cons_of_mem _ hx),
        List.map_cons, List.sum_cons]
  rw [hmul]; congr 1; apply List.ext_getElem
  · simp
  · intro i _ hi2; have hi : i < xs.length := by simpa using hi2
    simp only [List.getElem_map]
    change 2 ^ k * (xs[i].1.deg : ℕ) = (xs[i].1.deg : ℕ) * (xs[i].1.mult : ℕ)
    rw [hk xs[i] (List.getElem_mem hi), twoPowPNat_coe, mul_comm]

private theorem listToCompSBT_snd_length (k : ℕ) (xs : List BlockSBT)
    (hk : ∀ x ∈ xs, x.1.mult = twoPowPNat k) :
    (listToCompSBT k xs hk).2.length = xs.length := by
  simp [listToCompSBT, CompSBT.length_def, Composition.length]

private theorem listToCompSBT_snd_monom (k : ℕ) (xs : List BlockSBT)
    (hk : ∀ x ∈ xs, x.1.mult = twoPowPNat k) :
    (2 ^ k) • (listToCompSBT k xs hk).2.monom =
      (xs.map fun x ↦ (x.1.mult : ℕ) • x.2.monom).sum := by
  rw [CompSBT.monom_def, Finset.smul_sum, sum_fin_eq_map_finRange_local]
  have hlen : (listToCompSBT k xs hk).2.comp.length = xs.length := by
    simp [listToCompSBT, Composition.length]
  congr 1; apply List.ext_getElem
  · simp [hlen]
  · intro i hi1 hi2; have hi : i < xs.length := by simpa using hi2
    have hmult := hk xs[i] (List.getElem_mem hi)
    rw [List.getElem_map, List.getElem_map, List.getElem_finRange]
    dsimp only [listToCompSBT]
    simp only [SBT.monom_cast, hmult, twoPowPNat_coe]; rfl

private theorem sigma_compSBT_heq {m₁ m₂ : ℕ} (hm : m₁ = m₂) (C₁ : CompSBT m₁) (C₂ : CompSBT m₂)
    (hb : C₁.comp.blocks = C₂.comp.blocks)
    (ht : ∀ i : Fin C₁.comp.length,
      (C₁.tabs i).toWBT.bars =
        (C₂.tabs ⟨i.1, by simp only [Composition.length]; rw [← hb]; exact i.2⟩).toWBT.bars) :
    (⟨m₁, C₁⟩ : Σ m : ℕ, CompSBT m) = ⟨m₂, C₂⟩ := by
  subst hm; exact congrArg (Sigma.mk m₁) (CompSBT.ext (Composition.ext hb) ht)

private theorem compSbtToBlockSBTs_getElem {m : ℕ} (k : ℕ) (C : CompSBT m) (i : ℕ)
    (h₁ : i < (compSbtToBlockSBTs k C).length) (h₂ : i < C.comp.length) :
    ((compSbtToBlockSBTs k C)[i]'h₁).2.toWBT.bars = (C.tabs ⟨i, h₂⟩).toWBT.bars := by
  have hget : (compSbtToBlockSBTs k C)[i]'h₁ =
      ⟨⟨⟨C.comp.blocks[i]'h₂, C.comp.blocks_pos' i h₂⟩, twoPowPNat k⟩, C.tabs ⟨i, h₂⟩⟩ := by
    unfold compSbtToBlockSBTs at h₁ ⊢; exact List.getElem_ofFn h₁
  exact congrArg (fun x ↦ x.2.toWBT.bars) hget

private theorem listToCompSBT_compSbtToBlockSBTs (k : ℕ) (p : Σ m : ℕ, CompSBT m) :
    listToCompSBT k (compSbtToBlockSBTs k p.2) (fun _ h ↦ compSbtToBlockSBTs_mult k p.2 h) = p := by
  rcases p with ⟨m, C⟩
  set L := listToCompSBT k (compSbtToBlockSBTs k C) (fun _ h ↦ compSbtToBlockSBTs_mult k C h)
  have hcomp : L.2.comp.blocks = C.comp.blocks := by
    apply List.ext_getElem <;> simp [L, listToCompSBT, compSbtToBlockSBTs, Composition.length]
  have hm : L.1 = m := by
    change L.2.comp.blocks.sum = m
    rw [hcomp, C.comp.blocks_sum]
  refine sigma_compSBT_heq hm _ C hcomp fun i ↦ ?_
  have hi : i.1 < (compSbtToBlockSBTs k C).length := by
    simpa [L, listToCompSBT, Composition.length] using i.isLt
  have hiC : i.1 < C.comp.length := by
    simpa [compSbtToBlockSBTs] using hi
  change (SBT.cast _ ((compSbtToBlockSBTs k C)[i.1]'hi).2).toWBT.bars = _
  rw [SBT.cast_toWBT, WBT.cast_bars, compSbtToBlockSBTs_getElem k C i.1 hi hiC]

private theorem compSbtToBlockSBTs_listToCompSBT (k : ℕ) (xs : List BlockSBT)
    (hk : ∀ x ∈ xs, x.1.mult = twoPowPNat k) :
    compSbtToBlockSBTs k (listToCompSBT k xs hk).2 = xs := by
  apply List.ext_getElem
  · simp [compSbtToBlockSBTs, listToCompSBT, Composition.length]
  · intro i hi1 hi2
    have hlt : i < (xs.map fun x ↦ (x.1.deg : ℕ)).length := by simpa using hi2
    simp only [compSbtToBlockSBTs, List.getElem_ofFn, listToCompSBT]
    have hdeg : (⟨(xs.map fun x ↦ (x.1.deg : ℕ))[i]'hlt, by simp⟩ : ℕ+) = xs[i].1.deg :=
      PNat.eq (by simp)
    exact blockSBT_eq (PolyBlock.ext hdeg (hk xs[i] (List.getElem_mem hi2)).symm)
      (by simp [SBT.cast_toWBT, WBT.cast_bars])

private theorem dyadicList_split {d : ℕ} (L : DyadicList d) :
    L.blocks = (List.finRange d).flatMap
      fun k : Fin d ↦ L.blocks.filter fun x ↦ x.1.mult == twoPowPNat k.1 := by
  have hsort : (L.blocks.map fun x : BlockSBT ↦ (x.1.mult : ℕ)).Pairwise (· ≤ ·) :=
    List.pairwise_map.mpr ((List.pairwise_map.mp L.mult_sorted).imp fun h ↦
      show (_ : ℕ) ≤ _ from h)
  have h := flatMap_filter_pow_eq_self (fun x : BlockSBT ↦ (x.1.mult : ℕ)) d L.blocks hsort
    (fun x hx ↦ by rcases L.dyadic x hx with ⟨k, hk⟩; exact ⟨k.1, k.isLt, congrArg PNat.val hk⟩)
  have hcongr : (fun k : Fin d ↦ L.blocks.filter fun x ↦ (x.1.mult : ℕ) == 2 ^ k.1) =
      (fun k : Fin d ↦ L.blocks.filter fun x ↦ x.1.mult == twoPowPNat k.1) := funext fun k ↦
    List.filter_congr fun x _ ↦ by
      by_cases hxm : x.1.mult = twoPowPNat k.1
      · simp [hxm]
      · have hne : (x.1.mult : ℕ) ≠ 2 ^ k.1 := fun hval ↦ hxm (PNat.eq hval)
        simp [hxm, hne]
  rw [hcongr] at h; exact h.symm

private def dyadicListToCompSBTsEquiv (d : ℕ) : DyadicList d ≃ DyadicCompSBTs d where
  toFun L :=
    { layers := fun k ↦
        listToCompSBT k.1 (L.blocks.filter fun x ↦ x.1.mult == twoPowPNat k.1)
          (fun _ hx ↦ beq_iff_eq.mp (List.mem_filter.mp hx).2)
      sum_deg := by
        calc (∑ k : Fin d, 2 ^ k.1 * (listToCompSBT k.1 _ _).1)
            = ∑ k : Fin d, ((L.blocks.filter fun x ↦ x.1.mult == twoPowPNat k.1).map
                fun x ↦ x.1.size).sum :=
              Finset.sum_congr rfl fun k _ ↦ listToCompSBT_fst_eq_sum_size k.1 _ _
          _ = ((List.finRange d).map fun k : Fin d ↦
                ((L.blocks.filter fun x ↦ x.1.mult == twoPowPNat k.1).map
                  fun x ↦ x.1.size).sum).sum := sum_fin_eq_map_finRange_local d _
          _ = (L.blocks.map fun x ↦ x.1.size).sum := by
              conv_rhs => rw [dyadicList_split L, flatMap_sum_eq_sum_fin]
          _ = d := L.sum_size }
  invFun C :=
    { blocks := (List.finRange d).flatMap fun k : Fin d ↦ compSbtToBlockSBTs k.1 (C.layers k).2
      mult_sorted := by
        rw [List.map_flatMap]
        have hcomp : (fun k : Fin d ↦ (compSbtToBlockSBTs k.1 (C.layers k).2).map
            fun x ↦ x.1.mult) = fun k : Fin d ↦ if h : k.1 < d then
              (compSbtToBlockSBTs k.1 (C.layers ⟨k.1, h⟩).2).map fun x ↦ x.1.mult else [] :=
          funext fun k ↦ by simp [k.isLt]
        have hw : ∀ k : ℕ, ((if h : k < d then
            (compSbtToBlockSBTs k (C.layers ⟨k, h⟩).2).map fun x ↦ x.1.mult else [])).Pairwise
            (· ≤ ·) := fun k ↦ by
          by_cases hk : k < d
          · rw [dite_eq_left hk, List.pairwise_iff_getElem]; intro i j hi hj _
            rw [List.getElem_map, List.getElem_map]
            rw [compSbtToBlockSBTs_mult k (C.layers ⟨k, hk⟩).2
              (List.getElem_mem (by simpa using hi)),
              compSbtToBlockSBTs_mult k (C.layers ⟨k, hk⟩).2 (List.getElem_mem (by simpa using hj))]
          · rw [dite_eq_right hk]; exact List.Pairwise.nil
        have hb : ∀ k₁ k₂ : ℕ, k₁ < k₂ →
            ∀ a ∈ (if h : k₁ < d then
              (compSbtToBlockSBTs k₁ (C.layers ⟨k₁, h⟩).2).map fun x ↦ x.1.mult else []),
            ∀ b ∈ (if h : k₂ < d then
              (compSbtToBlockSBTs k₂ (C.layers ⟨k₂, h⟩).2).map fun x ↦ x.1.mult else []),
            a ≤ b := fun k₁ k₂ hk₁₂ a ha b hb ↦ by
          by_cases h₁ : k₁ < d <;> by_cases h₂ : k₂ < d
          · simp only [dite_eq_left h₁, dite_eq_left h₂, List.mem_map] at ha hb
            rcases ha with ⟨xa, hxa, rfl⟩; rcases hb with ⟨xb, hxb, rfl⟩
            rw [compSbtToBlockSBTs_mult k₁ _ hxa, compSbtToBlockSBTs_mult k₂ _ hxb]
            exact Nat.pow_le_pow_right (by decide : 0 < 2) hk₁₂.le
          · simp [h₂] at hb
          · simp [h₁] at ha
          · simp [h₁] at ha
        simpa [hcomp] using pairwise_flatMap_finRange (· ≤ ·)
          (fun k ↦ if h : k < d then
            (compSbtToBlockSBTs k (C.layers ⟨k, h⟩).2).map fun x ↦ x.1.mult else []) hw hb d
      sum_size := by
        rw [flatMap_sum_eq_sum_fin, ← sum_fin_eq_map_finRange_local]
        calc (∑ k : Fin d, ((compSbtToBlockSBTs k.1 (C.layers k).2).map fun x ↦ x.1.size).sum)
            = ∑ k : Fin d, 2 ^ k.1 * (C.layers k).1 :=
              Finset.sum_congr rfl fun k _ ↦ compSbtToBlockSBTs_sum_size k.1 _
          _ = d := C.sum_deg
      dyadic := fun x hx ↦ by
        rw [List.mem_flatMap] at hx; rcases hx with ⟨k, _, hxk⟩
        exact ⟨k, compSbtToBlockSBTs_mult k.1 _ hxk⟩ }
  left_inv L := by
    have hcongr : (List.finRange d).flatMap (fun k : Fin d ↦
        compSbtToBlockSBTs k.1 (listToCompSBT k.1
          (L.blocks.filter fun x ↦ x.1.mult == twoPowPNat k.1)
          (fun _ hx ↦ beq_iff_eq.mp (List.mem_filter.mp hx).2)).2) =
        (List.finRange d).flatMap fun k : Fin d ↦
          L.blocks.filter fun x ↦ x.1.mult == twoPowPNat k.1 := by
      congr 1; funext k; exact compSbtToBlockSBTs_listToCompSBT k.1 _ _
    cases L with | mk blocks hsort hsum hdya =>
    dsimp only; congr 1
    exact hcongr.trans (dyadicList_split ⟨blocks, hsort, hsum, hdya⟩).symm
  right_inv C := by
    apply DyadicCompSBTs.ext_layer_fn; intro k; dsimp only
    have hmatch : ∀ k₁ k₂ : Fin d, ∀ x ∈ compSbtToBlockSBTs k₁.1 (C.layers k₁).2,
        (x.1.mult == twoPowPNat k₂.1) = decide (k₁ = k₂) := fun k₁ k₂ x hx ↦ by
      rw [compSbtToBlockSBTs_mult k₁.1 _ hx]
      by_cases h : k₁ = k₂
      · subst h; simp
      · have hne : twoPowPNat k₁.1 ≠ twoPowPNat k₂.1 := fun hpow ↦ h (Fin.ext (twoPowPNat_inj hpow))
        simp [h, beq_false_of_ne hne]
    have hflt : (((List.finRange d).flatMap fun k₁ : Fin d ↦
        compSbtToBlockSBTs k₁.1 (C.layers k₁).2).filter fun x ↦ x.1.mult == twoPowPNat k.1) =
        compSbtToBlockSBTs k.1 (C.layers k).2 :=
      filter_flatMap_finRange_eq d (fun k₁ ↦ compSbtToBlockSBTs k₁.1 (C.layers k₁).2)
        (fun k₂ x ↦ x.1.mult == twoPowPNat k₂.1) hmatch k
    have hlt_eq : ∀ (xs ys : List BlockSBT) (_ : xs = ys)
        (hx : ∀ x ∈ xs, x.1.mult = twoPowPNat k.1) (hy : ∀ x ∈ ys, x.1.mult = twoPowPNat k.1),
        listToCompSBT k.1 xs hx = listToCompSBT k.1 ys hy := by
      rintro xs _ rfl _ _; rfl
    rw [hlt_eq _ _ hflt _ (fun _ h ↦ compSbtToBlockSBTs_mult k.1 (C.layers k).2 h)]
    exact listToCompSBT_compSbtToBlockSBTs k.1 (C.layers k)

/-- Bijection between dyadic `PSBT`s of degree `d` and `DyadicCompSBTs d`. -/
def dyadicCompEquiv (d : ℕ) :
    (Σ δ : {δ : PolyComp d // δ.IsDyadic}, PSBT δ.1) ≃ DyadicCompSBTs d :=
  (psbtToDyadicListEquiv d).trans (dyadicListToCompSBTsEquiv d)

theorem dyadicCompEquiv_monom (d : ℕ)
    (p : Σ δ : {δ : PolyComp d // δ.IsDyadic}, PSBT δ.1) :
    (dyadicCompEquiv d p).monom = p.2.monom := by
  rw [← psbtToDyadicListEquiv_monom d p]
  set L := psbtToDyadicListEquiv d p
  change (dyadicListToCompSBTsEquiv d L).monom = dyadicListMonom L
  rw [DyadicCompSBTs.monom]
  calc (∑ k : Fin d, (2 ^ k.1) • ((dyadicListToCompSBTsEquiv d L).layers k).2.monom)
      = ∑ k : Fin d, ((L.blocks.filter fun x ↦ x.1.mult == twoPowPNat k.1).map
          fun x ↦ (x.1.mult : ℕ) • x.2.monom).sum :=
        Finset.sum_congr rfl fun k _ ↦ listToCompSBT_snd_monom k.1
          (L.blocks.filter fun x ↦ x.1.mult == twoPowPNat k.1)
          (fun _ hx ↦ beq_iff_eq.mp (List.mem_filter.mp hx).2)
    _ = ((List.finRange d).map fun k : Fin d ↦
          ((L.blocks.filter fun x ↦ x.1.mult == twoPowPNat k.1).map
            fun x ↦ (x.1.mult : ℕ) • x.2.monom).sum).sum := sum_fin_eq_map_finRange_local d _
    _ = dyadicListMonom L := by
        rw [dyadicListMonom]; conv_rhs => rw [dyadicList_split L, flatMap_sum_eq_sum_fin]

theorem dyadicCompEquiv_length (d : ℕ)
    (p : Σ δ : {δ : PolyComp d // δ.IsDyadic}, PSBT δ.1) :
    (dyadicCompEquiv d p).length = p.1.1.length := by
  rw [← psbtToDyadicListEquiv_length d p]
  set L := psbtToDyadicListEquiv d p
  change (dyadicListToCompSBTsEquiv d L).length = L.blocks.length
  rw [DyadicCompSBTs.length]
  calc (∑ k : Fin d, ((dyadicListToCompSBTsEquiv d L).layers k).2.length)
      = ∑ k : Fin d, (L.blocks.filter fun x ↦ x.1.mult == twoPowPNat k.1).length :=
        Finset.sum_congr rfl fun k _ ↦ listToCompSBT_snd_length k.1
          (L.blocks.filter fun x ↦ x.1.mult == twoPowPNat k.1)
          (fun _ hx ↦ beq_iff_eq.mp (List.mem_filter.mp hx).2)
    _ = ((List.finRange d).map fun k : Fin d ↦
          (L.blocks.filter fun x ↦ x.1.mult == twoPowPNat k.1).length).sum :=
        sum_fin_eq_map_finRange_local d _
    _ = L.blocks.length := by
        conv_rhs => rw [dyadicList_split L, List.length_flatMap]

theorem dyadicCompEquiv_symm_monom (d : ℕ) (C : DyadicCompSBTs d) :
    ((dyadicCompEquiv d).symm C).2.monom = C.monom := by
  rw [← dyadicCompEquiv_monom, (dyadicCompEquiv d).apply_symm_apply C]

theorem dyadicCompEquiv_symm_length (d : ℕ) (C : DyadicCompSBTs d) :
    ((dyadicCompEquiv d).symm C).1.1.length = C.length := by
  rw [← dyadicCompEquiv_length, (dyadicCompEquiv d).apply_symm_apply C]

private theorem dyadicCompEquiv_isDyadicPrime_iff (d : ℕ)
    (p : Σ δ : {δ : PolyComp d // δ.IsDyadic}, PSBT δ.1) :
    p.1.1.IsDyadicPrime ↔ ∀ k : Fin d, ((dyadicCompEquiv d p).layers k).2.length ≤ 1 := by
  rw [PolyComp.isDyadicPrime_iff]
  set L := psbtToDyadicListEquiv d p
  have hblocks : p.1.1.blocks = L.blocks.map Sigma.fst := by
    apply List.ext_getElem <;> simp [L, psbtToDyadicListEquiv, psbtToDyadicList_toFun]
  have hlayer : ∀ k : Fin d,
      (p.1.1.layerList (twoPowPNat k.1)).length = ((dyadicCompEquiv d p).layers k).2.length := by
    intro k
    change (p.1.1.layerList (twoPowPNat k.1)).length =
      ((dyadicListToCompSBTsEquiv d (psbtToDyadicListEquiv d p)).layers k).2.length
    rw [PolyComp.layerList_def, List.length_map, hblocks, List.filter_map, List.length_map]
    exact (listToCompSBT_snd_length k.1 (L.blocks.filter fun x ↦ x.1.mult == twoPowPNat k.1)
      (fun _ hx ↦ beq_iff_eq.mp (List.mem_filter.mp hx).2)).symm
  constructor
  · intro ⟨_, hlen⟩ k
    rw [← hlayer k]
    by_cases hmem : ∃ b ∈ p.1.1.blocks, b.mult = twoPowPNat k.1
    · rcases hmem with ⟨b, hb, hbm⟩; rw [← hbm]; exact hlen b hb
    · have hnil : p.1.1.layerList (twoPowPNat k.1) = [] := by
        rw [PolyComp.layerList_def, List.map_eq_nil_iff, List.filter_eq_nil_iff]
        intro b hb hbeq; exact hmem ⟨b, hb, beq_iff_eq.mp hbeq⟩
      simp [hnil]
  · intro hlen; refine ⟨p.1.2, fun b hb ↦ ?_⟩
    rcases dyadic_block_lt p.1 hb with ⟨k, hk⟩; rw [hk, hlayer k]; exact hlen k

/-- Fiber of dyadic `PSBT`s of degree `d` with monomial weight `e`. -/
noncomputable def dyadicPsbtFiber (d : ℕ) (e : MonoExp) :
    Finset (Σ δ : {δ : PolyComp d // δ.IsDyadic}, PSBT δ.1) :=
  (Finset.univ : Finset {δ : PolyComp d // δ.IsDyadic}).sigma fun δ ↦ psbtFiber δ.1 e

@[simp]
theorem mem_dyadicPsbtFiber_iff {d : ℕ}
    {p : Σ δ : {δ : PolyComp d // δ.IsDyadic}, PSBT δ.1} {e : MonoExp} :
    p ∈ dyadicPsbtFiber d e ↔ p.2.monom = e := by
  simp [dyadicPsbtFiber]

private noncomputable def dyadicPrimePsbtFiber (d : ℕ) (e : MonoExp) :
    Finset (Σ δ : {δ : PolyComp d // δ.IsDyadicPrime}, PSBT δ.1) :=
  (Finset.univ : Finset {δ : PolyComp d // δ.IsDyadicPrime}).sigma fun δ ↦ psbtFiber δ.1 e

@[simp]
private theorem mem_dyadicPrimePsbtFiber_iff {d : ℕ}
    {p : Σ δ : {δ : PolyComp d // δ.IsDyadicPrime}, PSBT δ.1} {e : MonoExp} :
    p ∈ dyadicPrimePsbtFiber d e ↔ p.2.monom = e := by
  simp [dyadicPrimePsbtFiber]

theorem coeff_sum_dyadic_evalComp_EPlusGen (R : Type*) [CommRing R]
    (d : ℕ) (e : MonoExp) :
    (∑ δ : {δ : PolyComp d // δ.IsDyadic},
        (-1 : R) ^ δ.1.length • evalComp (EPlusGen R) δ.1).1.coeff e =
      ∑ p ∈ dyadicPsbtFiber d e, (-1 : R) ^ p.1.1.length := by
  rw [← Subalgebra.val_apply (PSym R), map_sum, map_sum]
  simp_rw [Subalgebra.val_apply, SetLike.val_smul, MvPowerSeries.coeff_smul,
    coeff_evalComp_EPlusGen_eq_sum_psbtFiber, Finset.mul_sum, mul_one,
    dyadicPsbtFiber, Finset.sum_sigma]

private theorem coeff_sum_dyadicPrime_evalComp_EPlusGen (R : Type*) [CommRing R]
    (d : ℕ) (e : MonoExp) :
    (∑ δ : {δ : PolyComp d // δ.IsDyadicPrime}, evalComp (EPlusGen R) δ.1).1.coeff e =
      ∑ _p ∈ dyadicPrimePsbtFiber d e, (1 : R) := by
  rw [← Subalgebra.val_apply (PSym R), map_sum, map_sum]
  simp_rw [Subalgebra.val_apply, coeff_evalComp_EPlusGen_eq_sum_psbtFiber,
    dyadicPrimePsbtFiber, Finset.sum_sigma]

/-! ### Section 5.1: `E^+`-Expansion of `H` (`prop:HinE+`) -/

private noncomputable def wbtBitExp {d : ℕ} (T : WBT d) (k : Fin d) : MonoExp :=
  Finsupp.ofSupportFinite
    (fun p ↦ if (T.monom p).testBit k.1 then 1 else 0)
    (Set.Finite.subset T.monom.support.finite_toSet fun p hp ↦ by
      rw [Function.mem_support, ne_eq] at hp
      by_contra hnot
      have h0 : T.monom p = 0 := Finsupp.notMem_support_iff.mp hnot
      simp [h0] at hp)

private theorem wbtBitExp_apply {d : ℕ} (T : WBT d) (k : Fin d) (p : ℕ+ × ℕ+) :
    wbtBitExp T k p = if (T.monom p).testBit k.1 then 1 else 0 :=
  congrFun Finsupp.ofSupportFinite_coe p

private noncomputable def sbtOfWbtBit {d : ℕ} (T : WBT d) (k : Fin d) :
    Σ m : ℕ, CompSBT m :=
  let e : MonoExp := wbtBitExp T k
  have hle1 : ∀ p ∈ e.support, e p ≤ 1 := fun p _ ↦ by
    dsimp only [e]; rw [wbtBitExp_apply]; split_ifs <;> decide
  if he : e = 0 then ⟨0, CompSBT.empty⟩
  else
    let S : SBT (monoDeg e) := SBT.ofMonom (monoDeg e) e ⟨rfl, hle1⟩
    have hpos : 0 < monoDeg e := Nat.pos_of_ne_zero fun hz ↦
      he (monoDeg_eq_zero_iff.mp hz)
    ⟨monoDeg e,
      { comp := Composition.single (monoDeg e) hpos
        tabs := fun _ ↦ S.cast (by simp [Composition.single]) }⟩

private theorem sbtOfWbtBit_length_le_one {d : ℕ} (T : WBT d) (k : Fin d) :
    (sbtOfWbtBit T k).2.length ≤ 1 := by
  dsimp only [sbtOfWbtBit]
  by_cases he : wbtBitExp T k = 0
  · rw [dite_eq_left he, CompSBT.length_def, Composition.length, CompSBT.empty_comp_blocks]; simp
  · rw [dite_eq_right he, CompSBT.length_def, Composition.length]; simp [Composition.single]

private theorem sbtOfWbtBit_monom_apply {d : ℕ} (T : WBT d) (k : Fin d) (p : ℕ+ × ℕ+) :
    (sbtOfWbtBit T k).2.monom p = if (T.monom p).testBit k.1 then 1 else 0 := by
  dsimp only [sbtOfWbtBit]
  by_cases he : wbtBitExp T k = 0
  · rw [dite_eq_left he, CompSBT.monom_empty, Finsupp.coe_zero, Pi.zero_apply]
    have hp0 := congrFun (congrArg DFunLike.coe he) p
    rw [wbtBitExp_apply] at hp0; exact hp0.symm
  · rw [dite_eq_right he, CompSBT.monom_def]; dsimp only
    simp_rw [SBT.monom_cast, SBT.monom_ofMonom]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    have hlen1 : ∀ hpos : 0 < monoDeg (wbtBitExp T k),
        (Composition.single (monoDeg (wbtBitExp T k)) hpos).length = 1 := fun _ ↦ by
      simp [Composition.length, Composition.single]
    rw [hlen1, one_smul, wbtBitExp_apply]

private theorem wbt_monom_apply_le {d : ℕ} (T : WBT d) (p : ℕ+ × ℕ+) : T.monom p ≤ d := by
  have h1 : T.monom p ≤ (p.1 : ℕ) * T.monom p := Nat.le_mul_of_pos_left _ p.1.pos
  have h2 : (p.1 : ℕ) * T.monom p ≤ T.monom.sum fun q v ↦ (q.1 : ℕ) * v := by
    by_cases hp : p ∈ T.monom.support
    · rw [Finsupp.sum]
      exact Finset.single_le_sum (f := fun q ↦ (q.1 : ℕ) * T.monom q) (fun _ _ ↦ Nat.zero_le _) hp
    · simp [Finsupp.notMem_support_iff.mp hp]
  have h3 : (T.monom.sum fun q v ↦ (q.1 : ℕ) * v) = d := by
    have hw : (T.monom.sum fun q v ↦ (q.1 : ℕ) * v) = monoDeg T.monom := by
      rw [monoDeg_eq_weight, Finsupp.weight_apply]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      change (q.1 : ℕ) * T.monom q = T.monom q * (q.1 : ℕ); exact mul_comm _ _
    rw [hw, T.monoDeg_monom]
  exact h1.trans (h2.trans_eq h3)

private theorem monoDeg_finset_sum {ι : Type*} (s : Finset ι) (g : ι → MonoExp) :
    monoDeg (∑ i ∈ s, g i) = ∑ i ∈ s, monoDeg (g i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [monoDeg_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, monoDeg_add, ih]

private theorem sbtOfWbtBit_sum_deg {d : ℕ} (T : WBT d) :
    (∑ k : Fin d, 2 ^ k.1 * (sbtOfWbtBit T k).1) = d := by
  have hm : ∀ k : Fin d, (sbtOfWbtBit T k).1 = monoDeg (sbtOfWbtBit T k).2.monom := fun k ↦ by
    rw [CompSBT.monoDeg_monom]
  simp_rw [hm, ← monoDeg_smul, ← monoDeg_finset_sum, ← T.monoDeg_monom]
  congr 1; ext p; rw [Finset.sum_apply']
  simp_rw [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, sbtOfWbtBit_monom_apply]
  conv_rhs => rw [← sum_fin_pow_testBit (wbt_monom_apply_le T p)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs <;> ring

private noncomputable def wbtToDyadicComp {d : ℕ} (T : WBT d) : DyadicCompSBTs d where
  layers k := sbtOfWbtBit T k
  sum_deg := sbtOfWbtBit_sum_deg T

private theorem wbtToDyadicComp_monom {d : ℕ} (T : WBT d) :
    (wbtToDyadicComp T).monom = T.monom := by
  rw [DyadicCompSBTs.monom]; ext p; rw [Finset.sum_apply']
  simp_rw [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, wbtToDyadicComp, sbtOfWbtBit_monom_apply]
  conv_rhs => rw [← sum_fin_pow_testBit (wbt_monom_apply_le T p)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs <;> ring

private theorem dyadicPrimeComp_monom_apply {d : ℕ} (C : DyadicCompSBTs d)
    (hlen : ∀ k : Fin d, (C.layers k).2.length ≤ 1) (k : Fin d) (p : ℕ+ × ℕ+) :
    (C.layers k).2.monom p = if (C.layers k).2.monom p = 0 then 0 else 1 := by
  have hk := hlen k
  cases hl : (C.layers k).2.comp.length with
  | zero =>
    have hm0 : (C.layers k).1 = 0 := ((C.layers k).2.length_eq_zero_iff).mp (by
      rw [CompSBT.length_def, hl])
    have hc0 : (C.layers k).2.monom = 0 :=
      monoDeg_eq_zero_iff.mp (hm0 ▸ (C.layers k).2.monoDeg_monom)
    simp [hc0]
  | succ n =>
    have hn0 : n = 0 := by rw [CompSBT.length_def, hl] at hk; omega
    subst hn0
    rw [CompSBT.monom_def]
    let i₀ : Fin (C.layers k).2.comp.length := ⟨0, by rw [hl]; exact Nat.one_pos⟩
    have hsum : (∑ i : Fin (C.layers k).2.comp.length, ((C.layers k).2.tabs i).monom) =
        ((C.layers k).2.tabs i₀).monom := by
      refine Finset.sum_eq_single i₀ (fun i _ hi ↦ absurd (Fin.ext (by omega)) hi) fun h ↦
        absurd (Finset.mem_univ i₀) h
    rw [hsum]
    by_cases hp : p ∈ ((C.layers k).2.tabs i₀).monom.support
    · have hle1 := ((C.layers k).2.tabs i₀).monom_le_one p hp
      have hpos : 0 < ((C.layers k).2.tabs i₀).monom p :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
      have heq1 : ((C.layers k).2.tabs i₀).monom p = 1 := by omega
      simp [heq1]
    · have hp0 := Finsupp.notMem_support_iff.mp hp
      simp [hp0]

private theorem dyadicCompSBTs_monoDeg_monom {d : ℕ} (C : DyadicCompSBTs d) :
    monoDeg C.monom = d := by
  rw [DyadicCompSBTs.monom, monoDeg_eq_weight, map_sum]
  simp_rw [← monoDeg_eq_weight, monoDeg_smul, CompSBT.monoDeg_monom]
  exact C.sum_deg

private theorem dyadicPrimeComp_eq_wbtToDyadicComp {d : ℕ} (C : DyadicCompSBTs d)
    (hlen : ∀ k : Fin d, (C.layers k).2.length ≤ 1) :
    wbtToDyadicComp (WBT.ofMonom d C.monom (dyadicCompSBTs_monoDeg_monom C)) = C := by
  apply DyadicCompSBTs.ext_layer_fn; intro k
  set T := WBT.ofMonom d C.monom (dyadicCompSBTs_monoDeg_monom C)
  have hmonom : (sbtOfWbtBit T k).2.monom = (C.layers k).2.monom := by
    ext p
    have hTp : T.monom p = ∑ j : Fin d,
        if (C.layers j).2.monom p = 0 then 0 else 2 ^ j.1 := by
      rw [WBT.monom_ofMonom, DyadicCompSBTs.monom, Finset.sum_apply']
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, dyadicPrimeComp_monom_apply C hlen j p]
      by_cases hj : (C.layers j).2.monom p = 0 <;> simp [hj]
    have htest := testBit_sum_fin_ite (fun j ↦ !decide ((C.layers j).2.monom p = 0)) k
    have hTp' : T.monom p = ∑ j : Fin d,
        if (!decide ((C.layers j).2.monom p = 0)) then 2 ^ j.1 else 0 := by
      rw [hTp]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : (C.layers j).2.monom p = 0 <;> simp [hj]
    rw [sbtOfWbtBit_monom_apply, hTp', htest, dyadicPrimeComp_monom_apply C hlen k p]
    by_cases hk : (C.layers k).2.monom p = 0 <;> simp [hk]
  have hm : (sbtOfWbtBit T k).1 = (C.layers k).1 := by
    rw [← (sbtOfWbtBit T k).2.monoDeg_monom, hmonom, (C.layers k).2.monoDeg_monom]
  have hlen1 := sbtOfWbtBit_length_le_one T k
  have hlen2 := hlen k
  rcases eq_or_ne (C.layers k).1 0 with h0 | hpos
  · have hlenA : (sbtOfWbtBit T k).2.comp.length = 0 :=
      CompSBT.length_def _ ▸ (sbtOfWbtBit T k).2.length_eq_zero_iff.mpr (hm.trans h0)
    have hlenB : (C.layers k).2.comp.length = 0 :=
      CompSBT.length_def _ ▸ (C.layers k).2.length_eq_zero_iff.mpr h0
    have hcomp : (sbtOfWbtBit T k).2.comp.blocks = (C.layers k).2.comp.blocks := by
      rw [List.eq_nil_of_length_eq_zero hlenA, List.eq_nil_of_length_eq_zero hlenB]
    exact sigma_compSBT_heq hm _ _ hcomp fun i ↦
      absurd (Nat.lt_of_lt_of_eq i.isLt hlenA) (Nat.not_lt_zero _)
  · have hpos1 : 0 < (sbtOfWbtBit T k).2.length :=
      Nat.pos_of_ne_zero (mt (sbtOfWbtBit T k).2.length_eq_zero_iff.mp (hm ▸ hpos))
    have hpos2 : 0 < (C.layers k).2.length :=
      Nat.pos_of_ne_zero (mt (C.layers k).2.length_eq_zero_iff.mp hpos)
    have hlA : (sbtOfWbtBit T k).2.comp.length = 1 := by rw [← CompSBT.length_def]; omega
    have hlB : (C.layers k).2.comp.length = 1 := by rw [← CompSBT.length_def]; omega
    have hblocksA : (sbtOfWbtBit T k).2.comp.blocks = [(sbtOfWbtBit T k).1] := by
      obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hlA
      have hs := (sbtOfWbtBit T k).2.comp.blocks_sum
      rw [ha, List.sum_singleton] at hs; rw [ha, hs]
    have hblocksB : (C.layers k).2.comp.blocks = [(C.layers k).1] := by
      obtain ⟨c, hc⟩ := List.length_eq_one_iff.mp hlB
      have hs := (C.layers k).2.comp.blocks_sum
      rw [hc, List.sum_singleton] at hs; rw [hc, hs]
    have hcomp : (sbtOfWbtBit T k).2.comp.blocks = (C.layers k).2.comp.blocks := by
      rw [hblocksA, hblocksB, hm]
    refine sigma_compSBT_heq hm _ _ hcomp fun i ↦ ?_
    let j : Fin (C.layers k).2.comp.length :=
      ⟨i.1, by simp only [Composition.length]; rw [← hcomp]; exact i.2⟩
    have hS1 : ((sbtOfWbtBit T k).2.tabs i).monom = (sbtOfWbtBit T k).2.monom := by
      rw [CompSBT.monom_def]
      symm; refine Finset.sum_eq_single i
        (fun i' _ hi' ↦ absurd (Fin.ext (by
          have hi2 := Nat.lt_of_lt_of_eq i.2 hlA
          have hi2' := Nat.lt_of_lt_of_eq i'.2 hlA; omega)) hi')
        fun hi ↦ absurd (Finset.mem_univ i) hi
    have hS2 : ((C.layers k).2.tabs j).monom = (C.layers k).2.monom := by
      rw [CompSBT.monom_def]
      symm; refine Finset.sum_eq_single j
        (fun j' _ hj' ↦ absurd (Fin.ext (by
          have hj2 := Nat.lt_of_lt_of_eq j.2 hlB
          have hj2' := Nat.lt_of_lt_of_eq j'.2 hlB; omega)) hj')
        fun hj ↦ absurd (Finset.mem_univ j) hj
    have hi_deg : (sbtOfWbtBit T k).2.comp.blocks[i.1] = (sbtOfWbtBit T k).1 := by
      have hi0 : i.1 = 0 := by have hi2 := Nat.lt_of_lt_of_eq i.2 hlA; omega
      simp [hblocksA, hi0]
    have hj_deg : (C.layers k).2.comp.blocks[j.1] = (C.layers k).1 := by
      have hj0 : j.1 = 0 := by have hj2 := Nat.lt_of_lt_of_eq j.2 hlB; omega
      simp [hblocksB, hj0]
    have hScast : (((sbtOfWbtBit T k).2.tabs i).cast (hi_deg.trans hm)).monom =
        (((C.layers k).2.tabs j).cast hj_deg).monom := by
      rw [SBT.monom_cast, SBT.monom_cast, hS1, hmonom, ← hS2]
    have hSBT : ((sbtOfWbtBit T k).2.tabs i).cast (hi_deg.trans hm) =
        ((C.layers k).2.tabs j).cast hj_deg := SBT.ext_monom hScast
    have hbars := congrArg (fun S : SBT (C.layers k).1 ↦ S.toWBT.bars) hSBT
    rw [SBT.cast_toWBT, WBT.cast_bars, SBT.cast_toWBT, WBT.cast_bars] at hbars
    exact hbars

/-- Bijection between `WBT d` and `Σ δ : {δ : PolyComp d // δ.IsDyadicPrime}, PSBT δ.1`
via binary expansion of bar multiplicities (`prop:HinE+`). -/
noncomputable def wbtToDyadicPrimeEquiv (d : ℕ) :
    WBT d ≃ Σ δ : {δ : PolyComp d // δ.IsDyadicPrime}, PSBT δ.1 where
  toFun T :=
    let q := (dyadicCompEquiv d).symm (wbtToDyadicComp T)
    have hprime : q.1.1.IsDyadicPrime := by
      rw [dyadicCompEquiv_isDyadicPrime_iff, (dyadicCompEquiv d).apply_symm_apply]
      exact fun k ↦ sbtOfWbtBit_length_le_one T k
    ⟨⟨q.1.1, hprime⟩, q.2⟩
  invFun p := WBT.ofMonom d p.2.monom p.2.monoDeg_monom
  left_inv T := by
    apply WBT.ext_monom; rw [WBT.monom_ofMonom]
    exact (dyadicCompEquiv_symm_monom d (wbtToDyadicComp T)).trans (wbtToDyadicComp_monom T)
  right_inv p := by
    let p' : Σ δ : {δ : PolyComp d // δ.IsDyadic}, PSBT δ.1 := ⟨⟨p.1.1, p.1.2.isDyadic⟩, p.2⟩
    have hlen : ∀ k : Fin d, ((dyadicCompEquiv d p').layers k).2.length ≤ 1 :=
      (dyadicCompEquiv_isDyadicPrime_iff d p').mp p.1.2
    have hT_eq : WBT.ofMonom d p.2.monom p.2.monoDeg_monom =
        WBT.ofMonom d (dyadicCompEquiv d p').monom
          (dyadicCompSBTs_monoDeg_monom (dyadicCompEquiv d p')) :=
      WBT.ext_monom (by rw [WBT.monom_ofMonom, WBT.monom_ofMonom, dyadicCompEquiv_monom])
    have hC : wbtToDyadicComp (WBT.ofMonom d p.2.monom p.2.monoDeg_monom) =
        dyadicCompEquiv d p' := by
      rw [hT_eq]
      exact dyadicPrimeComp_eq_wbtToDyadicComp (dyadicCompEquiv d p') hlen
    set q := (dyadicCompEquiv d).symm (wbtToDyadicComp (WBT.ofMonom d p.2.monom p.2.monoDeg_monom))
    have hq : q = p' := by rw [show q = (dyadicCompEquiv d).symm (dyadicCompEquiv d p') from
      congrArg (dyadicCompEquiv d).symm hC, (dyadicCompEquiv d).symm_apply_apply]
    have hδ : (⟨q.1.1, by rw [dyadicCompEquiv_isDyadicPrime_iff,
        (dyadicCompEquiv d).apply_symm_apply]; exact fun k ↦ sbtOfWbtBit_length_le_one _ k⟩ :
        {δ : PolyComp d // δ.IsDyadicPrime}) = p.1 :=
      Subtype.ext (congrArg (fun x ↦ x.1.1) hq)
    exact Sigma.ext hδ (Sigma.ext_iff.mp hq).2

@[simp]
theorem wbtToDyadicPrimeEquiv_monom (d : ℕ) (T : WBT d) :
    (wbtToDyadicPrimeEquiv d T).2.monom = T.monom := by
  dsimp only [wbtToDyadicPrimeEquiv, Equiv.coe_fn_mk]
  exact (dyadicCompEquiv_symm_monom d (wbtToDyadicComp T)).trans (wbtToDyadicComp_monom T)

@[simp]
theorem wbtToDyadicPrimeEquiv_symm_monom (d : ℕ)
    (p : Σ δ : {δ : PolyComp d // δ.IsDyadicPrime}, PSBT δ.1) :
    ((wbtToDyadicPrimeEquiv d).symm p).monom = p.2.monom :=
  WBT.monom_ofMonom d p.2.monom p.2.monoDeg_monom

/-- **Proposition (`prop:HinE+`)**: for `d ≥ 0`,
`H_d = ∑_{δ ∈ PCom'_dya(d)} E^+_δ`. -/
theorem HGen_eq_sum_dyadicPrime_EPlusGen (R : Type*) [CommRing R] (d : ℕ) :
    HGen R d = ∑ δ : {δ : PolyComp d // δ.IsDyadicPrime}, evalComp (EPlusGen R) δ.1 :=
  PSym.eq_of_fiber_equiv (wbtFiber d) (dyadicPrimePsbtFiber d)
    (fun _ _ ↦ mem_wbtFiber_iff) (fun _ _ ↦ mem_dyadicPrimePsbtFiber_iff)
    (fun _ ↦ (1 : R)) (fun _ ↦ (1 : R))
    (coeff_HGen_eq_sum_wbtFiber d) (coeff_sum_dyadicPrime_evalComp_EPlusGen R d)
    (wbtToDyadicPrimeEquiv d) (wbtToDyadicPrimeEquiv_monom d) (fun _ ↦ rfl)

/-- Adams-scaled block form of `prop:HinE+`:
`H_{d^r} = ∑_{δ ∈ PCom'_dya(d)} E^+_{δ^r}`. -/
theorem evalBlock_HGen_eq_sum_dyadicPrime_EPlusGen (R : Type*) [CommRing R] (b : PolyBlock) :
    evalBlock (HGen R) b =
      ∑ δ : {δ : PolyComp (b.deg : ℕ) // δ.IsDyadicPrime},
        evalComp (EPlusGen R) (δ.1.adams b.mult) := by
  rw [evalBlock_def, HGen_eq_sum_dyadicPrime_EPlusGen R (b.deg : ℕ), map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ (evalComp_adams (EPlusGen R) b.mult _).symm


end Papers.arxiv_2510_12723
