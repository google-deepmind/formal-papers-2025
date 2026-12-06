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

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Rat.Defs
public import Mathlib.GroupTheory.Perm.Cycle.Concrete
public import Papers.arxiv_2510_12723.Combinatorics
public import TauCeti.GroupTheory.Perm.Partition
public import TauCeti.RepresentationTheory.Symmetric.ClassSize
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.List.Sort
import Mathlib.Tactic.FieldSimp

/-!
# Choice Sequences, Canonical Cycle Form, and the Harmonic Mean Lemma

Formalizes Sections 3.4, 3.5, and 4.5 of `arXiv:2510.12723v1`: `ChoiceSeq`, `choiceSelect`,
`choiceAct`, `choiceActEquiv`, `cycleOfChoiceSeq`, `canonCycleLists`, `IsCanonCycleLists`,
`cycComp`, `CanonCycleList`, `KAlpha`, `lem:z-harmonic` (`compProdZ` vs `TauCeti.zPart`),
`PermOnSet`, `cycCompOnSet`, `KAlphaSet`, and cycle helpers (`cycIndex`, `cycleBarSeq`,
`cycleBars`, `rotateRight`, `rotateToMin`, `splitCycle`, `canonicalizeCycles`).

## Source (`psymTM_draft7.tex`)
Sec 3.4 (663-695, 709-733): `canonCycleLists`, `cycComp`, `KAlpha`, `lem:z-harmonic`, `ChoiceSeq`.
Secs 3.5 & 4.5 (1044-1067): `PermOnSet`, `KAlphaSet`, `cycIndex`, `cycleBarSeq`. No errata.
-/

public section

namespace Papers.arxiv_2510_12723

open Equiv Equiv.Perm Finset
open scoped Nat

/-! ### Choice Sequences and Sequential Set Selection -/

/-- Choice sequences of length `n`: tuples `(c_{n-1}, ..., c_0)` with `c_i : Fin (i + 1)`. -/
abbrev ChoiceSeq (n : ℕ) : Type := (i : Fin n) → Fin (i.1 + 1)
/-- There are `n!` choice sequences of length `n`. -/
theorem card_choiceSeq (n : ℕ) : Fintype.card (ChoiceSeq n) = n ! := by
  rw [Fintype.card_pi]; simp only [Fintype.card_fin]
  induction n <;> simp_all [Fin.prod_univ_castSucc, Nat.factorial_succ, mul_comm]
/-- Select the `c`-th smallest entry of `S : Finset ℕ` (0-indexed, so `0` gives the minimum). -/
def choiceSelect (S : Finset ℕ) (c : Fin S.card) : ℕ := S.orderEmbOfFin rfl c
@[simp] theorem choiceSelect_mem (S : Finset ℕ) (c : Fin S.card) : choiceSelect S c ∈ S :=
  S.orderEmbOfFin_mem rfl c
theorem choiceSelect_strictMono (S : Finset ℕ) : StrictMono (choiceSelect S) :=
  (S.orderEmbOfFin rfl).strictMono
theorem choiceSelect_injective (S : Finset ℕ) : Function.Injective (choiceSelect S) :=
  (S.orderEmbOfFin rfl).injective
theorem choiceSelect_zero (S : Finset ℕ) (h : 0 < S.card) :
    choiceSelect S ⟨0, h⟩ = S.min' (card_pos.mp h) := S.orderEmbOfFin_zero rfl h
theorem min'_le_choiceSelect (S : Finset ℕ) (c : Fin S.card) :
    S.min' ⟨choiceSelect S c, choiceSelect_mem S c⟩ ≤ choiceSelect S c :=
  min'_le S _ (choiceSelect_mem S c)
/-- Rank (0-indexed position in increasing order) of `x ∈ S` inside `Fin S.card`. -/
def choiceRank (S : Finset ℕ) (x : ℕ) (hx : x ∈ S) : Fin S.card :=
  (S.orderIsoOfFin rfl).symm ⟨x, hx⟩
@[simp] theorem choiceSelect_choiceRank (S : Finset ℕ) (x : ℕ) (hx : x ∈ S) :
    choiceSelect S (choiceRank S x hx) = x :=
  congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨x, hx⟩)
@[simp] theorem choiceRank_choiceSelect (S : Finset ℕ) (c : Fin S.card) :
    choiceRank S (choiceSelect S c) (choiceSelect_mem S c) = c :=
  (S.orderIsoOfFin rfl).symm_apply_apply c
theorem choiceRank_zero_iff (S : Finset ℕ) (x : ℕ) (hx : x ∈ S) :
    choiceRank S x hx = ⟨0, card_pos.mpr ⟨x, hx⟩⟩ ↔ x = S.min' ⟨x, hx⟩ :=
  ⟨fun h ↦ by simpa [choiceSelect_zero] using congrArg (choiceSelect S) h,
   fun h ↦ choiceSelect_injective S (by rwa [choiceSelect_choiceRank, choiceSelect_zero])⟩
/-- Predicate ensuring a list of 0-indexed choice positions is in bounds for sequential removal. -/
def ValidChoiceList (m : ℕ) (cs : List ℕ) : Prop := ∀ i : Fin cs.length, cs[i.1] < m - i.1
/-- Sequential action `cs ↻ S` of 0-indexed positions on `S : Finset ℕ`. -/
def choiceListAct : List ℕ → Finset ℕ → List ℕ
  | [], _ => []
  | c :: cs, S => if hc : c < S.card then
      let a := choiceSelect S ⟨c, hc⟩; a :: choiceListAct cs (S.erase a) else []
/-- Remaining elements of `S` after sequentially removing the elements selected by `cs`. -/
def choiceListRem : List ℕ → Finset ℕ → Finset ℕ
  | [], S => S
  | c :: cs, S => if hc : c < S.card then
      choiceListRem cs (S.erase (choiceSelect S ⟨c, hc⟩)) else S
private theorem choiceListAct_spec {cs : List ℕ} {S : Finset ℕ} (h : ValidChoiceList S.card cs) :
    (choiceListAct cs S).length = cs.length ∧ (∀ x ∈ choiceListAct cs S, x ∈ S) ∧
      (choiceListAct cs S).Nodup ∧ choiceListRem cs S = S \ (choiceListAct cs S).toFinset := by
  induction cs generalizing S with | nil => simp [choiceListAct, choiceListRem] | cons c cs ih =>
  have hc : c < S.card := by simpa using h ⟨0, Nat.succ_pos _⟩
  obtain ⟨hlen, hsub, hnd, hrem⟩ := ih fun i ↦ by
    rw [card_erase_of_mem (choiceSelect_mem S ⟨c, hc⟩)]
    simpa [Nat.sub_sub, Nat.add_comm] using h ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩
  simp only [choiceListAct, choiceListRem, hc, ↓reduceDIte]
  refine ⟨by simp [hlen], fun _ hx ↦ (List.mem_cons.mp hx).elim (· ▸ choiceSelect_mem S _)
      (fun hx' ↦ erase_subset _ _ (hsub _ hx')),
    List.nodup_cons.mpr ⟨fun hm ↦ notMem_erase _ _ (hsub _ hm), hnd⟩, ?_⟩
  rw [hrem, List.toFinset_cons]; ext x; simp only [mem_sdiff, mem_erase, mem_insert, not_or]; tauto
theorem choiceListAct_length {cs : List ℕ} {S : Finset ℕ} (h : ValidChoiceList S.card cs) :
    (choiceListAct cs S).length = cs.length := (choiceListAct_spec h).1
theorem choiceListAct_subset {cs : List ℕ} {S : Finset ℕ} (h : ValidChoiceList S.card cs)
    {x : ℕ} (hx : x ∈ choiceListAct cs S) : x ∈ S := (choiceListAct_spec h).2.1 x hx
theorem choiceListAct_nodup {cs : List ℕ} {S : Finset ℕ} (h : ValidChoiceList S.card cs) :
    (choiceListAct cs S).Nodup := (choiceListAct_spec h).2.2.1
theorem choiceListRem_eq_sdiff {cs : List ℕ} {S : Finset ℕ} (h : ValidChoiceList S.card cs) :
    choiceListRem cs S = S \ (choiceListAct cs S).toFinset := (choiceListAct_spec h).2.2.2
/-- List of `l` elements sequentially selected from `S` by `f`. -/
def choiceAct (l : ℕ) (S : Finset ℕ) (f : (j : Fin l) → Fin (S.card - j.1)) : List ℕ :=
  choiceListAct (List.ofFn fun j : Fin l ↦ (f j).1) S
/-- Remaining finset of `S` after sequentially selecting `l` elements via `f`. -/
def choiceActRem (l : ℕ) (S : Finset ℕ) (f : (j : Fin l) → Fin (S.card - j.1)) : Finset ℕ :=
  choiceListRem (List.ofFn fun j : Fin l ↦ (f j).1) S
section
variable (l : ℕ) (S : Finset ℕ) (f : (j : Fin l) → Fin (S.card - j.1))
private theorem validChoiceList_ofFn :
    ValidChoiceList S.card (List.ofFn fun j : Fin l ↦ (f j).1) :=
  fun i ↦ by simp [(f ⟨i.1, by simpa using i.isLt⟩).isLt]
theorem choiceAct_length : (choiceAct l S f).length = l :=
  (choiceListAct_length (validChoiceList_ofFn l S f)).trans List.length_ofFn
theorem choiceAct_mem {x : ℕ} (hx : x ∈ choiceAct l S f) : x ∈ S :=
  choiceListAct_subset (validChoiceList_ofFn l S f) hx
theorem choiceAct_nodup : (choiceAct l S f).Nodup :=
  choiceListAct_nodup (validChoiceList_ofFn l S f)
theorem choiceActRem_eq_sdiff : choiceActRem l S f = S \ (choiceAct l S f).toFinset :=
  choiceListRem_eq_sdiff (validChoiceList_ofFn l S f)
theorem choiceActRem_card : (choiceActRem l S f).card = S.card - l := by
  rw [choiceActRem_eq_sdiff, card_sdiff_of_subset fun _ hx ↦ choiceAct_mem l S f
    (List.mem_toFinset.mp hx), List.toFinset_card_of_nodup (choiceAct_nodup l S f),
    choiceAct_length]
end
private theorem card_erase_choiceSelect (S : Finset ℕ) (c : Fin S.card) (k : ℕ) :
    S.card - (k + 1) = (S.erase (choiceSelect S c)).card - k := by
  rw [card_erase_of_mem (choiceSelect_mem S c), Nat.sub_sub, Nat.add_comm]
private theorem choiceAct_succ (l : ℕ) (S : Finset ℕ)
    (f : (j : Fin (l + 1)) → Fin (S.card - j.1)) :
    choiceAct (l + 1) S f = choiceSelect S ((f 0).cast (Nat.sub_zero S.card)) ::
      choiceAct l (S.erase (choiceSelect S ((f 0).cast (Nat.sub_zero S.card))))
        (fun j ↦ (f j.succ).cast (card_erase_choiceSelect S _ j.1)) := by
  simp only [choiceAct, List.ofFn_succ, choiceListAct,
    dite_eq_left (by simpa using (f 0).isLt : (f 0).1 < S.card)]; rfl
/-- Recursive inverse helper converting a duplicate-free list in `S` to choice positions. -/
def choiceActInv : (l : ℕ) → (S : Finset ℕ) → (xs : List ℕ) →
    xs.length = l → xs.Nodup → (∀ x ∈ xs, x ∈ S) → (j : Fin l) → Fin (S.card - j.1)
  | 0, _, _, _, _, _, j => Fin.elim0 j
  | _ + 1, _, [], hlen, _, _, _ => by simp at hlen
  | l + 1, S, a :: xt, hlen, hnd, hmem, j =>
    if hj : j.1 = 0 then (choiceRank S a (hmem a List.mem_cons_self)).cast (by simp [hj])
    else have hnd' := List.nodup_cons.mp hnd
      (choiceActInv l (S.erase a) xt (by simpa using hlen) hnd'.2 (fun x hx ↦ mem_erase.mpr
        ⟨fun h ↦ hnd'.1 (h ▸ hx), hmem x (List.mem_cons_of_mem _ hx)⟩) ⟨j.1 - 1, by omega⟩).cast
        (by rw [card_erase_of_mem (hmem a List.mem_cons_self)]; dsimp only; omega)
private theorem choiceActInv_eq_cons {l : ℕ} {S : Finset ℕ} {xs : List ℕ} {a : ℕ} {xt : List ℕ}
    (heq : xs = a :: xt) (hl : xs.length = l + 1) (hnd : xs.Nodup) (hm : ∀ x ∈ xs, x ∈ S)
    (ha : a ∈ S) (hlt : xt.length = l) (hndt : xt.Nodup) (hmt : ∀ x ∈ xt, x ∈ S.erase a) :
    (choiceActInv (l + 1) S xs hl hnd hm 0).1 = (choiceRank S a ha).1 ∧
      ∀ j : Fin l, (choiceActInv (l + 1) S xs hl hnd hm j.succ).1 =
        (choiceActInv l (S.erase a) xt hlt hndt hmt j).1 := by subst heq; exact ⟨rfl, fun _ ↦ rfl⟩
private theorem choiceAct_congr {l : ℕ} {S₁ S₂ : Finset ℕ} (hS : S₁ = S₂)
    (f₁ : (j : Fin l) → Fin (S₁.card - j.1)) (f₂ : (j : Fin l) → Fin (S₂.card - j.1))
    (hf : ∀ j, (f₁ j).1 = (f₂ j).1) : choiceAct l S₁ f₁ = choiceAct l S₂ f₂ := by
  subst hS; congr 1; funext j; exact Fin.ext (hf j)
/-- Bijection between sequential choice tuples of length `l` and duplicate-free `l`-element
lists inside `S : Finset ℕ`. -/
def choiceActEquiv (l : ℕ) (S : Finset ℕ) :
    ((j : Fin l) → Fin (S.card - j.1)) ≃
      { xs : List ℕ // xs.length = l ∧ xs.Nodup ∧ ∀ x ∈ xs, x ∈ S } where
  toFun f := ⟨choiceAct l S f, choiceAct_length l S f, choiceAct_nodup l S f,
    fun _ h ↦ choiceAct_mem l S f h⟩
  invFun xs := choiceActInv l S xs.1 xs.2.1 xs.2.2.1 xs.2.2.2
  left_inv f := by
    induction l generalizing S with | zero => exact funext fun j ↦ Fin.elim0 j | succ l ih =>
    funext j; dsimp only
    obtain ⟨h0, hs⟩ := choiceActInv_eq_cons (choiceAct_succ l S f) (choiceAct_length _ _ _)
      (choiceAct_nodup _ _ _) (fun _ h ↦ choiceAct_mem _ _ _ h) (choiceSelect_mem S _)
      (choiceAct_length _ _ _) (choiceAct_nodup _ _ _) (fun _ h ↦ choiceAct_mem _ _ _ h)
    exact Fin.cases (Fin.ext (by rw [h0, choiceRank_choiceSelect]; rfl))
      (fun j' ↦ Fin.ext (by rw [hs, congrArg Fin.val (congrFun (ih _ _) j')]; rfl)) j
  right_inv xs := by
    rcases xs with ⟨xs, hlen, hnd, hmem⟩; ext1
    induction l generalizing S xs with
    | zero => cases xs with | nil => rfl | cons => simp at hlen
    | succ l ih =>
      rcases xs with - | ⟨a, xt⟩; · simp at hlen
      obtain ⟨ha_nd, hnd'⟩ := List.nodup_cons.mp hnd
      have hmem' : ∀ x ∈ xt, x ∈ S.erase a := fun x hx ↦
        mem_erase.mpr ⟨fun hxa ↦ ha_nd (hxa ▸ hx), hmem x (List.mem_cons_of_mem _ hx)⟩
      obtain ⟨h0, hs⟩ := choiceActInv_eq_cons rfl hlen hnd hmem (hmem a List.mem_cons_self)
        (by simpa using hlen) hnd' hmem'
      dsimp only; rw [choiceAct_succ]
      have ha : choiceSelect S ((choiceActInv (l + 1) S (a :: xt) hlen hnd hmem 0).cast
          (Nat.sub_zero S.card)) = a :=
        (congrArg (choiceSelect S) (Fin.ext h0)).trans (choiceSelect_choiceRank _ _ _)
      exact congrArg₂ List.cons ha ((choiceAct_congr (by rw [ha])
        (fun j ↦ (choiceActInv (l + 1) S (a :: xt) hlen hnd hmem j.succ).cast
          (card_erase_choiceSelect S _ j.1))
        (choiceActInv l (S.erase a) xt (by simpa using hlen) hnd' hmem') hs).trans
        (ih (S.erase a) xt (by simpa using hlen) hnd' hmem'))
/-- Construct a cycle starting with the smallest element of `S` followed by `l - 1` entries
chosen from `c : ChoiceSeq n` (`S.card ≤ n`), returning `(cycle, remaining)`. -/
def cycleOfChoiceSeq {n : ℕ} (c : ChoiceSeq n) (S : Finset ℕ) (hSn : S.card ≤ n)
    (l : ℕ) (_hl1 : 1 ≤ l) (_hlS : l ≤ S.card) : List ℕ × Finset ℕ :=
  let f : (j : Fin l) → Fin (S.card - j.1) := fun j ↦
    if hj : j.1 = 0 then ⟨0, by have := j.isLt; omega⟩
    else have := j.isLt
      have hc : (c ⟨S.card - 1 - j.1, by omega⟩).1 < S.card - 1 - j.1 + 1 := (c _).isLt
      ⟨(c ⟨S.card - 1 - j.1, by omega⟩).1, by omega⟩
  (choiceAct l S f, choiceActRem l S f)
section
variable {n : ℕ} (c : ChoiceSeq n) (S : Finset ℕ) (hSn : S.card ≤ n)
  (l : ℕ) (hl1 : 1 ≤ l) (hlS : l ≤ S.card)
@[simp] theorem cycleOfChoiceSeq_fst_length :
    (cycleOfChoiceSeq c S hSn l hl1 hlS).1.length = l := choiceAct_length l S _
theorem cycleOfChoiceSeq_fst_nodup :
    (cycleOfChoiceSeq c S hSn l hl1 hlS).1.Nodup := choiceAct_nodup l S _
theorem cycleOfChoiceSeq_fst_mem {x : ℕ} (hx : x ∈ (cycleOfChoiceSeq c S hSn l hl1 hlS).1) :
    x ∈ S := choiceAct_mem l S _ hx
theorem cycleOfChoiceSeq_snd_eq_sdiff :
    (cycleOfChoiceSeq c S hSn l hl1 hlS).2 = S \ (cycleOfChoiceSeq c S hSn l hl1 hlS).1.toFinset :=
  choiceActRem_eq_sdiff l S _
theorem cycleOfChoiceSeq_fst_head : (cycleOfChoiceSeq c S hSn l hl1 hlS).1.head? =
    some (S.min' (card_pos.mp (Nat.lt_of_lt_of_le hl1 hlS))) := by
  obtain ⟨l', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
  exact (congrArg List.head? (choiceAct_succ l' S _)).trans (congrArg some (choiceSelect_zero S _))
end

/-! ### Canonical Cycle Decomposition -/

section PermListHelpers
variable {ι : Type*} [DecidableEq ι]
private theorem flatten_map_eq {α β : Type*} (f : α → List β) (l : List α) :
    (l.map f).flatten = l.flatMap f := by induction l <;> simp [*]
private theorem prod_formPerm_apply_of_notMem {cs : List (List ι)} {x : ι} (hx : x ∉ cs.flatten) :
    (cs.map List.formPerm).prod x = x := by
  induction cs with | nil => simp | cons _ _ ih => simp_all [List.formPerm_apply_of_notMem]
private theorem prod_formPerm_apply_of_mem {cs : List (List ι)} (hnd : cs.flatten.Nodup)
    {cyc : List ι} (hc : cyc ∈ cs) {x : ι} (hx : x ∈ cyc) :
    (cs.map List.formPerm).prod x = cyc.formPerm x := by
  induction cs with | nil => simp at hc | cons _ _ ih =>
  have hnd' := List.nodup_flatten.mp hnd
  simp only [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply]
  rcases List.mem_cons.mp hc with rfl | hc'
  · rw [prod_formPerm_apply_of_notMem fun h ↦
      let ⟨_, hc₁, hxc₁⟩ := List.mem_flatten.mp h; List.rel_of_pairwise_cons hnd'.2 hc₁ hx hxc₁]
  · rw [ih hnd.of_append_right hc']
    exact List.formPerm_apply_of_notMem fun h0 ↦
      List.rel_of_pairwise_cons hnd'.2 hc' h0 (List.formPerm_apply_mem_of_mem hx)
private theorem prod_formPerm_zpow_apply {cs : List (List ι)} (hnd : cs.flatten.Nodup)
    {cyc : List ι} (hc : cyc ∈ cs) {x : ι} (hx : x ∈ cyc) (k : ℤ) :
    ((cs.map List.formPerm).prod ^ k) x = (cyc.formPerm ^ k) x := by
  have hnat (n : ℕ) {y} (hy : y ∈ cyc) :
      ((cs.map List.formPerm).prod ^ n) y = (cyc.formPerm ^ n) y := by
    induction n with | zero => rfl | succ n ih =>
    simp only [pow_succ', Equiv.Perm.mul_apply, ih]
    exact prod_formPerm_apply_of_mem hnd hc
      (by simpa [zpow_natCast] using List.form_perm_zpow_apply_mem_imp_mem cyc y hy n)
  cases k with
  | ofNat n => simp [Int.ofNat_eq_natCast, hnat n hx]
  | negSucc n =>
    rw [zpow_negSucc, zpow_negSucc, Equiv.Perm.inv_eq_iff_eq, hnat (n + 1) (by
      simpa [zpow_negSucc] using List.form_perm_zpow_apply_mem_imp_mem cyc x hx (Int.negSucc n))]
    simp
private theorem sameCycle_prod_formPerm_iff {cs : List (List ι)} (hnd : cs.flatten.Nodup)
    {cyc : List ι} (hc : cyc ∈ cs) (hc_nd : cyc.Nodup) {x y : ι} (hx : x ∈ cyc) :
    (cs.map List.formPerm).prod.SameCycle x y ↔ y ∈ cyc := by
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun hy ↦ ?_⟩
  · rw [← hk, prod_formPerm_zpow_apply hnd hc hx k]
    exact List.form_perm_zpow_apply_mem_imp_mem cyc x hx k
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
    rcases cyc with - | ⟨m, tl⟩; · simp at hi
    have h0 t (ht : t < (m :: tl).length) :
        ((cs.map List.formPerm).prod ^ (t : ℤ)) (m :: tl)[0] = (m :: tl)[t] := by
      rw [prod_formPerm_zpow_apply hnd hc (List.getElem_mem (Nat.zero_lt_succ _)), zpow_natCast,
        List.getElem_cons_zero, List.formPerm_pow_apply_head m tl hc_nd t]
      simp only [Nat.mod_eq_of_lt ht]
    exact ⟨(j : ℤ) - i, by
      rw [← h0 i hi, ← Equiv.Perm.mul_apply, ← zpow_add, sub_add_cancel, h0 j hj]⟩
private theorem prod_formPerm_perm_eq {cs₁ cs₂ : List (List ι)} (h : cs₁.Perm cs₂)
    (hnd : cs₂.flatten.Nodup) : (cs₁.map List.formPerm).prod = (cs₂.map List.formPerm).prod := by
  induction h with
  | nil => rfl
  | @cons _ _ _ _ ih => simp [ih hnd.of_append_right]
  | @swap x y _ =>
    have hdisj : Equiv.Perm.Disjoint x.formPerm y.formPerm := Equiv.Perm.disjoint_iff_eq_or_eq.mpr
      fun z ↦ if hzx : z ∈ x then Or.inr (List.formPerm_apply_of_notMem fun hzy ↦
        (List.pairwise_cons.mp (List.nodup_flatten.mp hnd).2).1 y List.mem_cons_self hzx hzy)
      else Or.inl (List.formPerm_apply_of_notMem hzx)
    simp only [List.map_cons, List.prod_cons, ← mul_assoc]; rw [hdisj.commute.eq]
  | @trans _ _ _ _ h₂₃ ih₁ ih₂ => exact (ih₁ (h₂₃.flatten.nodup_iff.mpr hnd)).trans (ih₂ hnd)
end PermListHelpers
section CanonicalCycles
variable {ι : Type*} [LinearOrder ι]
/-- Predicate holding when `m : ι` is the minimum element of its `π`-cycle. -/
@[expose] def orbitMinPred (π : Equiv.Perm ι) (m : ι) : Prop := ∀ y : ι, π.SameCycle m y → m ≤ y
/-- Every element belongs to the cycle of a unique orbit minimum. -/
theorem exists_orbitMinPred [Finite ι] (π : Equiv.Perm ι) (x : ι) :
    ∃ m : ι, orbitMinPred π m ∧ π.SameCycle m x := by
  cases nonempty_fintype ι; let S := univ.filter (π.SameCycle x)
  have hm := (mem_filter.mp (S.min'_mem ⟨x, mem_filter.mpr ⟨mem_univ _, SameCycle.rfl⟩⟩)).2
  exact ⟨S.min' _, fun y hy ↦ min'_le S y (mem_filter.mpr ⟨mem_univ _, hm.trans hy⟩), hm.symm⟩
/-- An orbit minimum is unique within its cycle. -/
theorem orbitMinPred_unique {π : Equiv.Perm ι} {m₁ m₂ : ι}
    (h₁ : orbitMinPred π m₁) (h₂ : orbitMinPred π m₂) (hs : π.SameCycle m₁ m₂) : m₁ = m₂ :=
  le_antisymm (h₁ m₂ hs) (h₂ m₁ hs.symm)
variable [Fintype ι]
instance instDecidablePredOrbitMinPred (π : Equiv.Perm ι) : DecidablePred (orbitMinPred π) :=
  fun _ ↦ Fintype.decidableForallFintype
/-- Cycle list `[x, π x, π^2 x, ...]` starting at `x`, including `[x]` for fixed points. -/
def orbitList (π : Equiv.Perm ι) (x : ι) : List ι := if π x = x then [x] else π.toList x
section
variable (π : Equiv.Perm ι) (x : ι)
theorem orbitList_ne_nil : orbitList π x ≠ [] := by
  unfold orbitList; split_ifs with h <;> simp [Equiv.Perm.toList_eq_nil_iff, h]
theorem orbitList_nodup : (orbitList π x).Nodup := by
  unfold orbitList; split_ifs <;> simp [Equiv.Perm.nodup_toList]
@[simp] theorem orbitList_head? : (orbitList π x).head? = some x := by
  unfold orbitList; split_ifs with h; · rfl
  have hx := mem_support.mpr h; rw [List.head?_eq_getElem?]
  simp [List.getElem?_eq_getElem (Equiv.Perm.length_toList_pos_of_mem_support π x hx),
    Equiv.Perm.toList_getElem_zero π x hx]
theorem orbitList_head : (orbitList π x).head (orbitList_ne_nil π x) = x :=
  Option.some.inj ((List.head?_eq_some_head _).symm.trans (orbitList_head? π x))
theorem mem_orbitList_iff (y : ι) : y ∈ orbitList π x ↔ π.SameCycle x y := by
  unfold orbitList; split_ifs with h
  · simp only [List.mem_singleton]
    exact ⟨fun hy ↦ hy ▸ SameCycle.rfl, fun hxy ↦ (hxy.eq_of_left h).symm⟩
  · rw [Equiv.Perm.mem_toList_iff, mem_support]; exact ⟨And.left, fun hxy ↦ ⟨hxy, h⟩⟩
@[simp] theorem formPerm_orbitList : (orbitList π x).formPerm = π.cycleOf x := by
  unfold orbitList; split_ifs with h
  · simp [(cycleOf_eq_one_iff π).mpr h]
  · exact Equiv.Perm.formPerm_toList π x
end
/-- Canonical cycle decomposition of `π : Equiv.Perm ι`: cycles ordered by decreasing minimum
element, each starting at its minimum element (including fixed points as length-`1` cycles). -/
@[expose]
def canonCycleLists (π : Equiv.Perm ι) : List (List ι) :=
  ((univ.filter (orbitMinPred π)).sort (· ≥ ·)).map (orbitList π)
/-- Predicate characterizing canonical cycle lists covering `ι`. -/
structure IsCanonCycleLists (cs : List (List ι)) : Prop where
  /-- Every cycle is nonempty. -/
  nonempty : ∀ cyc ∈ cs, cyc ≠ []
  /-- The first entry of each cycle is its minimum element. -/
  head_min : ∀ cyc ∈ cs, ∀ (hc : cyc ≠ []), ∀ x ∈ cyc, cyc.head hc ≤ x
  /-- Cycle minima strictly decrease from left to right. -/
  heads_sortedGT : (cs.filterMap List.head?).SortedGT
  /-- Cycles are duplicate-free and pairwise disjoint. -/
  flatten_nodup : cs.flatten.Nodup
  /-- Every element of `ι` appears in some cycle. -/
  mem_flatten : ∀ x : ι, x ∈ cs.flatten
/-- `canonCycleLists π` satisfies `IsCanonCycleLists`. -/
theorem canonCycleLists_isCanon (π : Equiv.Perm ι) : IsCanonCycleLists (canonCycleLists π) := by
  set ms := (univ.filter (orbitMinPred π)).sort (· ≥ ·)
  have hms : ∀ m ∈ ms, orbitMinPred π m := fun m hm ↦ (mem_filter.mp ((mem_sort _).mp hm)).2
  refine ⟨fun _ hc ↦ let ⟨m, _, hm⟩ := List.mem_map.mp hc; hm ▸ orbitList_ne_nil π m,
    fun _ hc _ x hx ↦ ?_, ?_, ?_, fun x ↦ ?_⟩
  · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hc
    rw [orbitList_head]; exact hms m hm x ((mem_orbitList_iff π m x).mp hx)
  · have hsome : ∀ l : List ι, List.filterMap some l = l := fun l ↦ by induction l <;> simp [*]
    rw [canonCycleLists, List.filterMap_map, show List.head? ∘ orbitList π = some from
      funext (orbitList_head? π), hsome ms]; exact sortedGT_sort _
  · rw [canonCycleLists, flatten_map_eq]
    refine List.nodup_flatMap.mpr ⟨fun m _ ↦ orbitList_nodup π m, List.pairwise_iff_getElem.mpr
      fun i j hi hj hij x hx₁ hx₂ ↦ hij.ne ((sort_nodup _ _).getElem_inj_iff.mp
        (orbitMinPred_unique (hms _ (List.getElem_mem hi)) (hms _ (List.getElem_mem hj))
          (((mem_orbitList_iff π ms[i] x).mp hx₁).trans
            ((mem_orbitList_iff π ms[j] x).mp hx₂).symm)))⟩
  · obtain ⟨m, hm, hmx⟩ := exists_orbitMinPred π x
    exact List.mem_flatten.mpr ⟨orbitList π m, List.mem_map.mpr ⟨m, (mem_sort _).mpr
      (mem_filter.mpr ⟨mem_univ _, hm⟩), rfl⟩, (mem_orbitList_iff π m x).mpr hmx⟩
/-- The product of `List.formPerm` over `canonCycleLists π` reconstructs `π`. -/
theorem formPerm_prod_canonCycleLists (π : Equiv.Perm ι) :
    ((canonCycleLists π).map List.formPerm).prod = π := by
  have h := canonCycleLists_isCanon π; ext x
  obtain ⟨cyc, hcyc, hx⟩ := List.mem_flatten.mp (h.mem_flatten x)
  rw [prod_formPerm_apply_of_mem h.flatten_nodup hcyc hx]
  obtain ⟨m, _, rfl⟩ := List.mem_map.mp hcyc
  rw [formPerm_orbitList]; exact ((mem_orbitList_iff π m x).mp hx).cycleOf_apply
private theorem orbitList_prod_formPerm {cs : List (List ι)} (hnd : cs.flatten.Nodup)
    {cyc : List ι} (hc : cyc ∈ cs) (hne : cyc ≠ []) :
    orbitList ((cs.map List.formPerm).prod) (cyc.head hne) = cyc := by
  set π := (cs.map List.formPerm).prod; have hc_nd := (List.nodup_flatten.mp hnd).1 cyc hc
  rcases cyc with - | ⟨m, _ | ⟨a, tl⟩⟩; · exact absurd rfl hne
  · have hpm : π m = m := by rw [prod_formPerm_apply_of_mem hnd hc List.mem_cons_self]; simp
    simp [orbitList, hpm]
  · have hm : m ∈ m :: a :: tl := List.mem_cons_self
    have hpm : π m ≠ m := by rw [prod_formPerm_apply_of_mem hnd hc hm]; exact
      (List.formPerm_apply_mem_ne_self_iff _ hc_nd _ hm).mpr (by simp)
    have hlen : (π.toList m).length = (m :: a :: tl).length := by
      rw [Equiv.Perm.length_toList, show (π.cycleOf m).support = (m :: a :: tl).toFinset by
        ext y; rw [Equiv.Perm.mem_support_cycleOf_iff' hpm, List.mem_toFinset]
        exact sameCycle_prod_formPerm_iff hnd hc hc_nd hm, List.toFinset_card_of_nodup hc_nd]
    simp only [List.head_cons, orbitList, hpm, ↓reduceIte]
    apply List.ext_getElem hlen; intro k hk _
    rw [Equiv.Perm.getElem_toList _ _ k hk, ← zpow_natCast, prod_formPerm_zpow_apply hnd hc hm k,
      zpow_natCast, List.formPerm_pow_apply_head m (a :: tl) hc_nd k]
    rw [hlen] at hk; simp only [Nat.mod_eq_of_lt hk]
/-- Canonical cycle lists are uniquely recovered from their permutation product. -/
theorem canonCycleLists_formPerm_prod {cs : List (List ι)} (h : IsCanonCycleLists cs) :
    canonCycleLists ((cs.map List.formPerm).prod) = cs := by
  set π := (cs.map List.formPerm).prod
  have hnd := (List.nodup_flatten.mp h.flatten_nodup).1
  have hheads : univ.filter (orbitMinPred π) = (cs.filterMap List.head?).toFinset := by
    ext m; simp only [mem_filter, mem_univ, true_and, List.mem_toFinset, List.mem_filterMap]
    refine ⟨fun hm ↦ ?_, fun ⟨cyc, hc, hmc⟩ y hy ↦ ?_⟩
    · obtain ⟨cyc, hc, hmc⟩ := List.mem_flatten.mp (h.mem_flatten m); have hne := h.nonempty cyc hc
      exact ⟨cyc, hc, by rw [List.head?_eq_some_head hne, le_antisymm (h.head_min cyc hc hne m hmc)
        (hm _ ((sameCycle_prod_formPerm_iff h.flatten_nodup hc (hnd cyc hc) hmc).mpr
          (List.head_mem hne)))]⟩
    · have hne := h.nonempty cyc hc; rw [List.head?_eq_some_head hne] at hmc
      rw [← Option.some.inj hmc] at hy ⊢; exact h.head_min cyc hc hne y
        ((sameCycle_prod_formPerm_iff h.flatten_nodup hc (hnd cyc hc) (List.head_mem hne)).mp hy)
  rw [canonCycleLists, show (univ.filter (orbitMinPred π)).sort (· ≥ ·) = cs.filterMap List.head?
      from hheads ▸ (List.toFinset_sort (· ≥ ·) h.heads_sortedGT.nodup).mpr
        (h.heads_sortedGT.pairwise.imp le_of_lt)]
  have hrec : ∀ cs' : List (List ι), (∀ c ∈ cs', ∃ hne, orbitList π (c.head hne) = c) →
      (cs'.filterMap List.head?).map (orbitList π) = cs' := fun cs' ↦ by
    induction cs' with | nil => exact fun _ ↦ rfl | cons _ _ ih =>
    intro hcs'; obtain ⟨hne, hco⟩ := hcs' _ List.mem_cons_self
    simp [List.head?_eq_some_head hne, hco, ih fun _ hc' ↦ hcs' _ (List.mem_cons_of_mem _ hc')]
  exact hrec cs fun c hc ↦ ⟨h.nonempty c hc, orbitList_prod_formPerm h.flatten_nodup hc _⟩
end CanonicalCycles

/-! ### Cycle Composition, $K_\alpha$, and the $Z_\alpha$ Harmonic Mean Lemma -/

private theorem sum_length_canonCycleLists {ι : Type*} [Fintype ι] [LinearOrder ι]
    (π : Equiv.Perm ι) : ((canonCycleLists π).map List.length).sum = Fintype.card ι := by
  have h := canonCycleLists_isCanon π
  rw [← List.length_flatten, ← List.toFinset_card_of_nodup h.flatten_nodup]
  congr 1; exact eq_univ_iff_forall.mpr fun x ↦ List.mem_toFinset.mpr (h.mem_flatten x)
/-- Cycle-length composition `cycC(π)` of `π : Equiv.Perm (Fin n)`. -/
@[expose] def cycComp {n : ℕ} (π : Equiv.Perm (Fin n)) : Composition n where
  blocks := (canonCycleLists π).map List.length
  blocks_pos := by intro _ hd; rcases List.mem_map.mp hd with ⟨cyc, hc, rfl⟩
                   exact List.length_pos_iff.mpr ((canonCycleLists_isCanon π).nonempty cyc hc)
  blocks_sum := by simpa [Fintype.card_fin] using sum_length_canonCycleLists π
@[simp] theorem cycComp_blocks {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (cycComp π).blocks = (canonCycleLists π).map List.length := rfl
@[simp] theorem cycComp_length {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (cycComp π).length = (canonCycleLists π).length := by simp [Composition.length]
/-- The underlying partition parts of `cycComp π` equal `π.partition.parts`. -/
theorem ofComposition_cycComp {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (Nat.Partition.ofComposition n (cycComp π)).parts = π.partition.parts := by
  rw [Nat.Partition.ofComposition_parts, cycComp_blocks, ← fullCycleType_def]
  let minOf (x : Fin n) :=
    (univ.filter (π.SameCycle x)).min' ⟨x, mem_filter.mpr ⟨mem_univ _, SameCycle.rfl⟩⟩
  have hsame : ∀ x, π.SameCycle x (minOf x) := fun x ↦ (mem_filter.mp (min'_mem _ _)).2
  have hm_iff x y : π.SameCycle x y ↔ minOf x = minOf y := ⟨fun hxy ↦ by
    have hf : univ.filter (π.SameCycle x) = univ.filter (π.SameCycle y) :=
      filter_congr fun z _ ↦ ⟨hxy.symm.trans, hxy.trans⟩
    simp [minOf, hf], fun h ↦ (hsame x).trans (h ▸ (hsame y).symm)⟩
  have hmin_id {m} (hm : orbitMinPred π m) : minOf m = m :=
    le_antisymm (min'_le _ m (mem_filter.mpr ⟨mem_univ _, SameCycle.rfl⟩)) (hm _ (hsame m))
  rw [fullCycleType_eq_map_card_filter π minOf hm_iff]
  have himg : univ.image minOf = univ.filter (orbitMinPred π) := by
    ext m; simp only [mem_image, mem_univ, true_and, mem_filter]
    exact ⟨fun ⟨x, hx⟩ y hy ↦ by subst hx; exact min'_le _ y (mem_filter.mpr
      ⟨mem_univ _, (hsame x).trans hy⟩), fun hm ↦ ⟨m, hmin_id hm⟩⟩
  have hfib m (hm : m ∈ univ.filter (orbitMinPred π)) :
      (univ.filter fun x ↦ minOf x = m).card = (orbitList π m).length := by
    rw [← List.toFinset_card_of_nodup (orbitList_nodup π m)]; congr 1; ext x
    simp only [mem_filter, mem_univ, true_and, List.mem_toFinset, mem_orbitList_iff, hm_iff m x]
    rw [hmin_id (mem_filter.mp hm).2, eq_comm]
  change (Multiset.ofList (canonCycleLists π)).map List.length = _
  rw [canonCycleLists, ← Multiset.map_coe, Multiset.map_map, sort_eq]; simp only [Function.comp_def]
  convert Multiset.map_congr (congrArg Finset.val himg.symm) fun m hm ↦
    (hfib m (by simpa [himg] using hm)).symm
/-- Transported partition equality for `cycComp π`. -/
theorem ofComposition_cycComp_cast {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Equiv.cast (congrArg Nat.Partition (Fintype.card_fin n).symm)
      (Nat.Partition.ofComposition n (cycComp π)) = π.partition :=
  Nat.Partition.ext
    ((TauCeti.parts_equivCast (Fintype.card_fin n).symm _).trans (ofComposition_cycComp π))
/-- Canonical cycle decomposition with prescribed cycle lengths `α : Composition n`. -/
@[ext] structure CanonCycleList {n : ℕ} (α : Composition n) where
  /-- Disjoint cycles ordered by decreasing minimum element, each starting with its minimum. -/
  cycles : List (List (Fin n))
  /-- Canonical cycle decomposition properties. -/
  isCanon : IsCanonCycleLists cycles
  /-- Cycle lengths match the blocks of `α`. -/
  lengths_eq : cycles.map List.length = α.blocks
/-- The permutation in `Equiv.Perm (Fin n)` represented by a `CanonCycleList α`. -/
def CanonCycleList.toPerm {n : ℕ} {α : Composition n} (c : CanonCycleList α) : Equiv.Perm (Fin n) :=
  (c.cycles.map List.formPerm).prod
/-- `K_α`: permutations in `Equiv.Perm (Fin n)` with canonical cycle composition `α`. -/
abbrev KAlpha {n : ℕ} (α : Composition n) : Type := { π : Equiv.Perm (Fin n) // cycComp π = α }
/-- Bijection between `KAlpha α` and `CanonCycleList α`. -/
def kAlphaEquivCanonCycleList {n : ℕ} (α : Composition n) : KAlpha α ≃ CanonCycleList α where
  toFun π := ⟨canonCycleLists π.1, canonCycleLists_isCanon π.1, by simp [← cycComp_blocks, π.2]⟩
  invFun c := ⟨c.toPerm, by
    ext1; simp [CanonCycleList.toPerm, canonCycleLists_formPerm_prod c.isCanon, c.lengths_eq]⟩
  left_inv π := Subtype.ext (formPerm_prod_canonCycleLists π.1)
  right_inv c := CanonCycleList.ext (canonCycleLists_formPerm_prod c.isCanon)
instance instFintypeCanonCycleList {n : ℕ} (α : Composition n) : Fintype (CanonCycleList α) :=
  Fintype.ofEquiv (KAlpha α) (kAlphaEquivCanonCycleList α)
/-- Appending a block of size `d` to a composition of `m` multiplies `compProdZ` by `m + d`. -/
theorem compProdZ_append_singleton {m d : ℕ} (α : Composition (m + d)) (α₀ : Composition m)
    (h : α.blocks = α₀.blocks ++ [d]) : compProdZ α = compProdZ α₀ * (m + d) := by
  change (∏ i : Fin α.length, (α.blocks.take (i.1 + 1)).sum) =
    (∏ i : Fin α₀.length, (α₀.blocks.take (i.1 + 1)).sum) * (m + d)
  rw [Fin.prod_univ_eq_prod_range fun i ↦ (α.blocks.take (i + 1)).sum,
    Fin.prod_univ_eq_prod_range fun i ↦ (α₀.blocks.take (i + 1)).sum,
    show α.length = α₀.length + 1 by simp [Composition.length, h], prod_range_succ, h,
    List.take_of_length_le (by simp [Composition.length]), List.sum_append, List.sum_singleton,
    α₀.blocks_sum, prod_congr rfl fun i hi ↦ by
      rw [List.take_append_of_le_length (mem_range.mp hi)]]
/-- Cast a `Composition m` along an equality `m = n`. -/
@[expose] def compCast {m n : ℕ} (h : m = n) (α : Composition m) : Composition n where
  blocks := α.blocks; blocks_pos := α.blocks_pos; blocks_sum := h ▸ α.blocks_sum
@[simp] theorem compCast_blocks {m n : ℕ} (h : m = n) (α : Composition m) :
    (compCast h α).blocks = α.blocks := rfl
@[ext] private structure CanonCycleSub {n : ℕ} (S : Finset (Fin n)) (bs : List ℕ) where
  cycles : List (List (Fin n))
  nonempty : ∀ cyc ∈ cycles, cyc ≠ []
  head_min : ∀ cyc ∈ cycles, ∀ (hc : cyc ≠ []), ∀ x ∈ cyc, cyc.head hc ≤ x
  heads_sortedGT : (cycles.filterMap List.head?).SortedGT
  flatten_nodup : cycles.flatten.Nodup
  mem_flatten : ∀ x : Fin n, x ∈ cycles.flatten ↔ x ∈ S
  lengths_eq : cycles.map List.length = bs
private abbrev remFinset {n k : ℕ} (S : Finset (Fin n)) (hSne : S.Nonempty)
    (e : Fin k ↪ ↥(S.erase (S.min' hSne))) : Finset (Fin n) :=
  S \ (S.min' hSne :: List.ofFn fun i ↦ (e i).1).toFinset
private theorem canonCycleSub_heq {n : ℕ} {S₁ S₂ : Finset (Fin n)} {bs : List ℕ} (hS : S₁ = S₂)
    {c₁ : CanonCycleSub S₁ bs} {c₂ : CanonCycleSub S₂ bs} (hc : c₁.cycles = c₂.cycles) :
    HEq c₁ c₂ := by subst hS; exact heq_of_eq (CanonCycleSub.ext hc)
private theorem ofFn_cons_nodup {n k : ℕ} {S : Finset (Fin n)} (hSne : S.Nonempty)
    (e : Fin k ↪ ↥(S.erase (S.min' hSne))) : (S.min' hSne :: List.ofFn fun i ↦ (e i).1).Nodup :=
  List.nodup_cons.mpr ⟨fun hm ↦ let ⟨i, hi⟩ := List.mem_ofFn.mp hm; (mem_erase.mp (e i).2).1 hi,
    List.nodup_ofFn.mpr (Subtype.val_injective.comp e.injective)⟩
private theorem ofFn_cons_subset {n k : ℕ} {S : Finset (Fin n)} (hSne : S.Nonempty)
    (e : Fin k ↪ ↥(S.erase (S.min' hSne))) :
    (S.min' hSne :: List.ofFn fun i ↦ (e i).1).toFinset ⊆ S := fun _ hx ↦
  (List.mem_cons.mp (List.mem_toFinset.mp hx)).elim (· ▸ min'_mem S hSne) fun hx' ↦
    let ⟨i, hi⟩ := List.mem_ofFn.mp hx'; hi ▸ erase_subset _ _ (e i).2
private theorem filterMap_head_dropLast {α : Type*} {cs : List (List α)} (hne : cs ≠ [])
    (hc : cs.getLast hne ≠ []) : cs.filterMap List.head? =
    cs.dropLast.filterMap List.head? ++ [(cs.getLast hne).head hc] := by
  conv_lhs => rw [← List.dropLast_append_getLast hne]
  simp [List.filterMap_append, List.head?_eq_some_head hc]
private theorem canonCycleSub_last_head {n : ℕ} {S : Finset (Fin n)} {bs : List ℕ}
    (c : CanonCycleSub S bs) (hne : c.cycles ≠ []) (hSne : S.Nonempty) :
    (c.cycles.getLast hne).head (c.nonempty _ (List.getLast_mem hne)) = S.min' hSne := by
  set m₀ := S.min' hSne
  obtain ⟨cyc₀, hc₀, hm₀⟩ := List.mem_flatten.mp ((c.mem_flatten m₀).mpr (min'_mem S hSne))
  have hc₀_ne := c.nonempty cyc₀ hc₀
  have hhead₀ : cyc₀.head hc₀_ne = m₀ := le_antisymm (c.head_min cyc₀ hc₀ hc₀_ne m₀ hm₀) (min'_le
    S _ ((c.mem_flatten _).mp (List.mem_flatten.mpr ⟨cyc₀, hc₀, List.head_mem hc₀_ne⟩)))
  by_cases hlast : cyc₀ = c.cycles.getLast hne; · subst hlast; exact hhead₀
  have hsort := List.pairwise_append.mp
    (filterMap_head_dropLast hne (c.nonempty _ (List.getLast_mem hne)) ▸ c.heads_sortedGT.pairwise)
  exact absurd (hsort.2.2 m₀ (List.mem_filterMap.mpr ⟨cyc₀, by
    rw [← List.dropLast_append_getLast hne] at hc₀; simpa [hlast] using hc₀,
    by rw [List.head?_eq_some_head hc₀_ne, hhead₀]⟩) _ List.mem_cons_self) (not_lt_of_ge
    (min'_le S _ ((c.mem_flatten _).mp (List.mem_flatten.mpr ⟨_, List.getLast_mem hne,
      List.head_mem _⟩))))
private theorem getLast_length_of_map_append {α : Type*} {cs : List (List α)} {init : List ℕ}
    {d : ℕ} (hne : cs ≠ []) (h : cs.map List.length = init ++ [d]) :
    (cs.getLast hne).length = d := by
  have h1 : (cs.map List.length).getLast? = some d := by rw [h, List.getLast?_concat]
  rw [List.getLast?_eq_some_getLast (mt List.map_eq_nil_iff.mp hne)] at h1
  simpa [List.getLast_map] using Option.some.inj h1
private def canonCycleSubAppendEquiv {n : ℕ} (S : Finset (Fin n)) (init : List ℕ) (k : ℕ)
    (hSne : S.Nonempty) : CanonCycleSub S (init ++ [k + 1]) ≃
      Σ e : Fin k ↪ ↥(S.erase (S.min' hSne)), CanonCycleSub (remFinset S hSne e) init :=
  let m₀ := S.min' hSne
  let toF (c : CanonCycleSub S (init ++ [k + 1])) :
      Σ e : Fin k ↪ ↥(S.erase m₀), CanonCycleSub (remFinset S hSne e) init :=
    have hne : c.cycles ≠ [] := fun h0 ↦ by simpa [h0] using congrArg List.length c.lengths_eq
    let csInit := c.cycles.dropLast; let cyc := c.cycles.getLast hne
    have hsplit := List.dropLast_append_getLast hne
    have hcyc_ne := c.nonempty cyc (List.getLast_mem hne)
    have hcyc_cons : m₀ :: cyc.tail = cyc := by
      rw [← show _ = m₀ from canonCycleSub_last_head c hne hSne, List.cons_head_tail]
    have hcons_nd : (m₀ :: cyc.tail).Nodup :=
      hcyc_cons.symm ▸ (List.nodup_flatten.mp c.flatten_nodup).1 cyc (List.getLast_mem hne)
    have htail_len : cyc.tail.length = k := by
      simp [cyc, getLast_length_of_map_append hne c.lengths_eq]
    let e : Fin k ↪ ↥(S.erase m₀) := ⟨fun i ↦ have hi : i.1 < cyc.tail.length := by omega
      ⟨cyc.tail[i.1]'hi, mem_erase.mpr ⟨fun hxm ↦ (List.nodup_cons.mp hcons_nd).1
        (hxm ▸ List.getElem_mem hi), (c.mem_flatten _).mp (List.mem_flatten.mpr ⟨cyc,
          List.getLast_mem hne, List.tail_subset _ (List.getElem_mem hi)⟩)⟩⟩, fun _ _ hij ↦
      Fin.ext ((List.nodup_cons.mp hcons_nd).2.getElem_inj_iff.mp (congrArg Subtype.val hij))⟩
    have hcyc_eq : m₀ :: List.ofFn (fun i ↦ (e i).1) = cyc :=
      hcyc_cons ▸ congrArg (m₀ :: ·) (List.ext_getElem (by simp [htail_len]) (by simp [e]))
    have hflat : csInit.flatten ++ cyc = c.cycles.flatten := by
      simpa using congrArg List.flatten hsplit
    ⟨e, ⟨csInit, fun u hu ↦ c.nonempty u (hsplit ▸ List.mem_append_left _ hu),
      fun u hu ↦ c.head_min u (hsplit ▸ List.mem_append_left _ hu),
      (List.pairwise_append.mp
        (filterMap_head_dropLast hne hcyc_ne ▸ c.heads_sortedGT.pairwise)).1.sortedGT,
      (hflat ▸ c.flatten_nodup).of_append_left, fun x ↦ by
        rw [mem_sdiff, List.mem_toFinset, hcyc_eq, ← c.mem_flatten, ← hflat, List.mem_append]
        exact ⟨fun hx ↦ ⟨Or.inl hx, fun h ↦ List.disjoint_of_nodup_append
          (hflat ▸ c.flatten_nodup) hx h⟩, fun h ↦ h.1.elim id (absurd · h.2)⟩,
      by rw [List.map_dropLast, c.lengths_eq, List.dropLast_concat]⟩⟩
  let invF (s : Σ e : Fin k ↪ ↥(S.erase m₀), CanonCycleSub (remFinset S hSne e) init) :
      CanonCycleSub S (init ++ [k + 1]) :=
    let e := s.1; let cs₀ := s.2; let cyc := m₀ :: List.ofFn fun i ↦ (e i).1
    have hflat : (cs₀.cycles ++ [cyc]).flatten = cs₀.cycles.flatten ++ cyc := by simp
    ⟨cs₀.cycles ++ [cyc], fun u hu ↦ (List.mem_append.mp hu).elim (cs₀.nonempty u) fun h ↦
        List.mem_singleton.mp h ▸ List.cons_ne_nil _ _,
      fun u hu ↦ (List.mem_append.mp hu).elim (cs₀.head_min u) fun h ↦ List.mem_singleton.mp h ▸
        fun _ _ hx ↦ min'_le S _ (ofFn_cons_subset hSne e (List.mem_toFinset.mpr hx)), by
        rw [List.filterMap_append, show [cyc].filterMap List.head? = [m₀] from rfl]
        refine (List.pairwise_append.mpr ⟨cs₀.heads_sortedGT.pairwise,
          List.pairwise_singleton _ _, fun a ha b hb ↦ ?_⟩).sortedGT
        obtain ⟨u, hu, hua⟩ := List.mem_filterMap.mp ha
        have haS := mem_sdiff.mp ((cs₀.mem_flatten a).mp (List.mem_flatten.mpr ⟨u, hu,
          Option.some.inj ((List.head?_eq_some_head (cs₀.nonempty u hu)).symm.trans hua) ▸
            List.head_mem _⟩))
        exact List.mem_singleton.mp hb ▸ lt_of_le_of_ne (min'_le S a haS.1)
          fun h0 ↦ haS.2 (List.mem_toFinset.mpr (h0 ▸ List.mem_cons_self)), by
        rw [hflat, List.nodup_append']; exact ⟨cs₀.flatten_nodup, ofFn_cons_nodup hSne e,
          fun x h₁ h₂ ↦ (mem_sdiff.mp ((cs₀.mem_flatten x).mp h₁)).2 (List.mem_toFinset.mpr h₂)⟩,
      fun x ↦ by rw [hflat, List.mem_append, cs₀.mem_flatten, mem_sdiff, List.mem_toFinset]
                 exact ⟨fun hx ↦ hx.elim (·.1) fun h ↦ ofFn_cons_subset hSne e
                   (List.mem_toFinset.mpr h), fun h ↦ by_cases Or.inr fun hn ↦ Or.inl ⟨h, hn⟩⟩,
      by simp [cs₀.lengths_eq, cyc]⟩
  { toFun := toF, invFun := invF
    left_inv := fun c ↦ by
      ext1; have hne : c.cycles ≠ [] := fun h0 ↦ by
        simpa [h0] using congrArg List.length c.lengths_eq
      have htail : List.ofFn (fun i : Fin k ↦ ((toF c).1 i).1) = (c.cycles.getLast hne).tail :=
        List.ext_getElem (by simp [getLast_length_of_map_append hne c.lengths_eq]) (by simp [toF])
      dsimp [invF]; change c.cycles.dropLast ++ [m₀ :: List.ofFn _] = c.cycles
      rw [htail, ← show _ = m₀ from canonCycleSub_last_head c hne hSne, List.cons_head_tail,
        List.dropLast_append_getLast hne]
    right_inv := fun ⟨e, cs₀⟩ ↦ by
      have h1 : (toF (invF ⟨e, cs₀⟩)).1 = e :=
        Function.Embedding.ext fun i ↦ Subtype.ext (by dsimp [toF, invF]; simp)
      exact Sigma.ext h1 (canonCycleSub_heq (by rw [h1]) (by simp [toF, invF])) }
private theorem card_canonCycleSub_mul :
    ∀ (bs : List ℕ) (n : ℕ) (S : Finset (Fin n)) (α : Composition S.card), α.blocks = bs →
      Finite (CanonCycleSub S bs) ∧ Nat.card (CanonCycleSub S bs) * compProdZ α = S.card ! := by
  intro bs; refine List.reverseRecOn bs ?_ ?_
  · intro n S α h; have hS : S.card = 0 := by simpa [h] using α.blocks_sum.symm
    let eu : CanonCycleSub S [] ≃ Unit := ⟨fun _ ↦ (), fun _ ↦ ⟨[], by simp, by simp,
      List.sortedGT_nil, List.nodup_nil, fun x ↦ by simp [card_eq_zero.mp hS], rfl⟩,
      fun c ↦ CanonCycleSub.ext (List.map_eq_nil_iff.mp c.lengths_eq).symm, fun () ↦ rfl⟩
    exact ⟨Finite.of_equiv Unit eu.symm, by rw [Nat.card_congr eu, Nat.card_unique, one_mul,
      compProdZ_congr (compCast_blocks hS α).symm, compProdZ_zero, hS]; simp⟩
  · intro init d ih n S α h
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero
      (α.blocks_pos (h ▸ List.mem_append_right _ List.mem_cons_self)).ne'
    have hSsum : S.card = init.sum + (k + 1) := by
      have hs := α.blocks_sum; rwa [h, List.sum_append, List.sum_singleton, eq_comm] at hs
    have hSne : S.Nonempty := card_pos.mp (by omega)
    let T := Fin k ↪ ↥(S.erase (S.min' hSne))
    let α₀ : Composition init.sum :=
      ⟨init, fun {_} hx ↦ α.blocks_pos (h ▸ List.mem_append_left _ hx), rfl⟩
    have hih (e : T) : Finite (CanonCycleSub (remFinset S hSne e) init) ∧
        Nat.card (CanonCycleSub (remFinset S hSne e) init) * compProdZ α₀ = (init.sum)! := by
      have hcard' : (remFinset S hSne e).card = init.sum := by
        rw [card_sdiff_of_subset (ofFn_cons_subset hSne e), List.toFinset_card_of_nodup
          (ofFn_cons_nodup hSne e), List.length_cons, List.length_ofFn, hSsum]; omega
      obtain ⟨hfin, hmul⟩ := ih n (remFinset S hSne e) (compCast hcard'.symm α₀) rfl
      exact ⟨hfin, by rwa [compProdZ_congr (compCast_blocks _ _), hcard'] at hmul⟩
    have hcomp : compProdZ α = compProdZ α₀ * S.card := by
      have h' := compProdZ_append_singleton (compCast hSsum α) α₀
        (by simpa using (compCast_blocks hSsum α).trans h)
      rwa [compProdZ_congr (compCast_blocks hSsum α), ← hSsum] at h'
    have (x : T) := (hih x).1
    refine ⟨Finite.of_equiv _ (canonCycleSubAppendEquiv S init k hSne).symm, ?_⟩
    rw [Nat.card_congr (canonCycleSubAppendEquiv S init k hSne), Nat.card_sigma, hcomp,
      ← mul_assoc, sum_mul, sum_congr rfl fun x _ ↦ (hih x).2, sum_const, card_univ,
      Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin,
      card_erase_of_mem (min'_mem S hSne), smul_eq_mul, ← (by omega : S.card - 1 - k = init.sum),
      mul_comm ((S.card - 1).descFactorial k) _, Nat.factorial_mul_descFactorial (by omega),
      ← Nat.mul_factorial_pred (card_pos.mpr hSne).ne', mul_comm]
private def canonCycleListEquivSub {n : ℕ} (α : Composition n) :
    CanonCycleList α ≃ CanonCycleSub (univ : Finset (Fin n)) α.blocks where
  toFun c := ⟨c.cycles, c.isCanon.nonempty, c.isCanon.head_min, c.isCanon.heads_sortedGT,
    c.isCanon.flatten_nodup, fun x ↦ by simp [c.isCanon.mem_flatten x], c.lengths_eq⟩
  invFun c := ⟨c.cycles, ⟨c.nonempty, c.head_min, c.heads_sortedGT, c.flatten_nodup,
    fun x ↦ (c.mem_flatten x).mpr (mem_univ x)⟩, c.lengths_eq⟩
  left_inv _ := rfl; right_inv _ := rfl
/-- **Lemma (`lem:z-harmonic`, part 1)**: `|K_α| * Z_α = n!`. -/
theorem card_KAlpha_mul_compProdZ {n : ℕ} (α : Composition n) :
    Fintype.card (KAlpha α) * compProdZ α = n ! := by
  have h := (card_canonCycleSub_mul α.blocks n univ (compCast (card_fin n).symm α) rfl).2
  rw [compProdZ_congr (compCast_blocks _ _), card_fin] at h
  rwa [← Nat.card_congr (canonCycleListEquivSub α),
    ← Nat.card_congr (kAlphaEquivCanonCycleList α), Nat.card_eq_fintype_card] at h
/-- `Z_α` divides `n!`. -/
theorem compProdZ_dvd_factorial {n : ℕ} (α : Composition n) : compProdZ α ∣ n ! :=
  ⟨Fintype.card (KAlpha α), by rw [← card_KAlpha_mul_compProdZ α, mul_comm]⟩
/-- Quotient form of Lemma (`lem:z-harmonic`, part 1): `|K_α| = n! / Z_α`. -/
theorem card_KAlpha_eq_factorial_div {n : ℕ} (α : Composition n) :
    Fintype.card (KAlpha α) = n ! / compProdZ α :=
  (Nat.div_eq_of_eq_mul_left (compProdZ_pos α) (card_KAlpha_mul_compProdZ α).symm).symm
private theorem kAlpha_heq {n : ℕ} {α₁ α₂ : Composition n} (h : α₁ = α₂)
    {π₁ : KAlpha α₁} {π₂ : KAlpha α₂} (hv : π₁.1 = π₂.1) : HEq π₁ π₂ := by
  subst h; exact heq_of_eq (Subtype.ext hv)
/-- **Lemma (`lem:z-harmonic`, part 2, cardinality form)**: summing `|K_α|` over compositions `α`
sorting to `μ` gives the number of permutations in `S_n` of cycle partition `μ`. -/
theorem sum_card_KAlpha_ofComposition {n : ℕ} (μ : Nat.Partition n) :
    (∑ α : { α : Composition n // Nat.Partition.ofComposition n α = μ },
        Fintype.card (KAlpha α.1)) =
      Fintype.card { π : Equiv.Perm (Fin n) // π.partition.parts = μ.parts } := by
  rw [← Fintype.card_sigma]; exact Fintype.card_congr
    { toFun := fun ⟨α, π⟩ ↦ ⟨π.1, (ofComposition_cycComp π.1).symm.trans
        (congrArg Nat.Partition.parts (by rw [π.2, α.2]))⟩
      invFun := fun π ↦ ⟨⟨cycComp π.1, Nat.Partition.ext ((ofComposition_cycComp π.1).trans π.2)⟩,
        ⟨π.1, rfl⟩⟩
      left_inv := fun ⟨_, π⟩ ↦ Sigma.ext (Subtype.ext π.2) (kAlpha_heq π.2 rfl)
      right_inv := fun _ ↦ rfl }
/-- **Lemma (`lem:z-harmonic`, part 2, harmonic mean form)**:
`∑_{sort(α) = μ} 1 / Z_α = 1 / z_μ`. -/
theorem sum_inv_compProdZ_eq_inv_zPart {n : ℕ} (μ : Nat.Partition n) :
    (∑ α : { α : Composition n // Nat.Partition.ofComposition n α = μ },
        (compProdZ α.1 : ℚ)⁻¹) = (TauCeti.zPart μ : ℚ)⁻¹ := by
  have hn : (n ! : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hzμ : (TauCeti.zPart μ : ℚ) ≠ 0 := by exact_mod_cast (TauCeti.zPart_pos μ).ne'
  have hsum (α : { α : Composition n // Nat.Partition.ofComposition n α = μ }) :
      (compProdZ α.1 : ℚ)⁻¹ = (Fintype.card (KAlpha α.1) : ℚ) * (n ! : ℚ)⁻¹ := by
    have hz : (compProdZ α.1 : ℚ) ≠ 0 := by exact_mod_cast (compProdZ_pos α.1).ne'
    field_simp; exact_mod_cast (card_KAlpha_mul_compProdZ α.1).symm.trans (mul_comm _ _)
  rw [sum_congr rfl fun α _ ↦ hsum α, ← sum_mul, ← Nat.cast_sum, sum_card_KAlpha_ofComposition]
  field_simp; exact_mod_cast (by simpa [Nat.card_eq_fintype_card] using
    TauCeti.card_partition_parts_mul_zPart_fin n μ)

/-! ### Set-Relabeled Permutations and Cycle Manipulation Helpers -/

/-- Symmetric group `S_{|S|}^S` on an arbitrary `S : Finset ℕ`. -/
abbrev PermOnSet (S : Finset ℕ) : Type := Equiv.Perm { x : ℕ // x ∈ S }
/-- Order-preserving transport between `Equiv.Perm (Fin S.card)` and `PermOnSet S`. -/
def permOnSetEquiv (S : Finset ℕ) : Equiv.Perm (Fin S.card) ≃ PermOnSet S :=
  Equiv.permCongr (S.orderIsoOfFin rfl).toEquiv
private theorem permCongr_swap {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    (e : ι₁ ≃ ι₂) (a b : ι₁) : e.permCongr (Equiv.swap a b) = Equiv.swap (e a) (e b) := by
  ext z; simp only [permCongr_apply, swap_apply_def]; split_ifs <;> simp_all [e.symm_apply_eq]
private theorem permCongr_prod {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂) (l : List (Equiv.Perm ι₁)) :
    e.permCongr l.prod = (l.map e.permCongr).prod := by
  induction l with | nil => ext z; simp | cons _ _ ih => simp [Equiv.permCongr_mul, ih]
private theorem formPerm_map {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    (e : ι₁ ≃ ι₂) : ∀ l : List ι₁, (l.map e).formPerm = e.permCongr l.formPerm
  | [] | [_] => by ext z; simp
  | _ :: b :: l => by
    rw [List.map_cons, List.map_cons, List.formPerm_cons_cons, List.formPerm_cons_cons,
      ← List.map_cons, formPerm_map e (b :: l), Equiv.permCongr_mul, permCongr_swap]
/-- Order-preserving relabeling commutes with `canonCycleLists`. -/
theorem canonCycleLists_permCongr {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [LinearOrder ι₁] [LinearOrder ι₂] (e : ι₁ ≃o ι₂) (π : Equiv.Perm ι₁) :
    canonCycleLists (e.toEquiv.permCongr π) = (canonCycleLists π).map (List.map e) := by
  have h := canonCycleLists_isCanon π
  have hfm : ∀ l : List (List ι₁), (l.map (List.map e)).filterMap List.head? =
      (l.filterMap List.head?).map e :=
    List.rec rfl fun u _ ih ↦ by cases u <;> simp [List.filterMap_cons, ih]
  have hflat : ∀ l : List (List ι₁), (l.map (List.map e)).flatten = l.flatten.map e :=
    List.rec rfl fun u _ ih ↦ by
      rw [List.map_cons, List.flatten_cons, List.flatten_cons, List.map_append, ih]
  have hcan : IsCanonCycleLists ((canonCycleLists π).map (List.map e)) := by
    refine ⟨fun _ hc ↦ by obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hc; simp [h.nonempty u hu],
      fun _ hc _ _ hy ↦ ?_, (hfm _).symm ▸ (List.pairwise_map.mpr
        (h.heads_sortedGT.pairwise.imp fun hgt ↦ e.lt_iff_lt.mpr hgt)).sortedGT,
      (hflat _).symm ▸ h.flatten_nodup.map e.injective, fun y ↦ ?_⟩
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hc; obtain ⟨x, hxu, rfl⟩ := List.mem_map.mp hy
      rw [List.head_map, e.le_iff_le]; exact h.head_min u hu (h.nonempty u hu) x hxu
    · obtain ⟨u, hu, hyu⟩ := List.mem_flatten.mp (h.mem_flatten (e.symm y))
      exact List.mem_flatten.mpr ⟨_, List.mem_map_of_mem hu,
        List.mem_map.mpr ⟨_, hyu, e.apply_symm_apply y⟩⟩
  rw [← show (((canonCycleLists π).map (List.map e)).map List.formPerm).prod =
      e.toEquiv.permCongr π by
    rw [List.map_map, show List.formPerm ∘ List.map e = e.toEquiv.permCongr ∘ List.formPerm from
      funext (formPerm_map _), ← List.map_map, ← permCongr_prod, formPerm_prod_canonCycleLists],
    canonCycleLists_formPerm_prod hcan]
/-- Cycle composition `cycC(π)` for `π : PermOnSet S`. -/
@[expose] def cycCompOnSet {S : Finset ℕ} (π : PermOnSet S) : Composition S.card where
  blocks := (canonCycleLists π).map List.length
  blocks_pos := by intro _ hd; rcases List.mem_map.mp hd with ⟨c, hc, rfl⟩
                   exact List.length_pos_iff.mpr ((canonCycleLists_isCanon π).nonempty c hc)
  blocks_sum := by simpa [Fintype.card_coe] using sum_length_canonCycleLists π
@[simp] theorem cycCompOnSet_blocks {S : Finset ℕ} (π : PermOnSet S) :
    (cycCompOnSet π).blocks = (canonCycleLists π).map List.length := rfl
/-- `cycCompOnSet π` equals `cycComp` of the order-transported permutation on `Fin S.card`. -/
theorem cycCompOnSet_eq_cycComp {S : Finset ℕ} (π : PermOnSet S) :
    cycCompOnSet π = cycComp ((permOnSetEquiv S).symm π) := by
  ext1; simp only [cycCompOnSet_blocks, cycComp_blocks]
  conv_lhs => rw [← (permOnSetEquiv S).apply_symm_apply π]
  dsimp [permOnSetEquiv]; rw [canonCycleLists_permCongr, List.map_map]
  exact List.map_congr_left fun _ _ ↦ List.length_map _
/-- `K_α^S`: permutations on `S : Finset ℕ` with canonical cycle composition `α`. -/
abbrev KAlphaSet (S : Finset ℕ) (α : Composition S.card) : Type :=
  { π : PermOnSet S // cycCompOnSet π = α }
/-- Equivalence between `KAlpha α` and `KAlphaSet S α`. -/
def kAlphaEquivKAlphaSet (S : Finset ℕ) (α : Composition S.card) : KAlpha α ≃ KAlphaSet S α where
  toFun π := ⟨permOnSetEquiv S π.1, by simp [cycCompOnSet_eq_cycComp, π.2]⟩
  invFun π := ⟨(permOnSetEquiv S).symm π.1, by simp [← cycCompOnSet_eq_cycComp, π.2]⟩
  left_inv π := Subtype.ext ((permOnSetEquiv S).symm_apply_apply π.1)
  right_inv π := Subtype.ext ((permOnSetEquiv S).apply_symm_apply π.1)
/-- `|K_α^S| = |K_α|`. -/
theorem card_KAlphaSet (S : Finset ℕ) (α : Composition S.card) :
    Fintype.card (KAlphaSet S α) = Fintype.card (KAlpha α) :=
  Fintype.card_congr (kAlphaEquivKAlphaSet S α).symm
/-- `|K_α^S| * Z_α = |S|!`. -/
theorem card_KAlphaSet_mul_compProdZ (S : Finset ℕ) (α : Composition S.card) :
    Fintype.card (KAlphaSet S α) * compProdZ α = S.card ! :=
  card_KAlphaSet S α ▸ card_KAlpha_mul_compProdZ α
/-- Natural-number cycle list of `π : PermOnSet S`. -/
@[expose]
def canonCycleListsNat {S : Finset ℕ} (π : PermOnSet S) : List (List ℕ) :=
  (canonCycleLists π).map (List.map Subtype.val)
/-- Optional cyc-index (first entry of a bar-sequence `s`). -/
def cycIndex? {ι : Type*} (s : List ι) : Option ι := s.head?
/-- Cyc-index of a bar-sequence of natural numbers (returns `0` on `[]`). -/
@[expose] def cycIndex (s : List ℕ) : ℕ := s.headD 0
@[simp] theorem cycIndex_cons (a : ℕ) (s : List ℕ) : cycIndex (a :: s) = a := rfl
/-- Extract the `j`-th bar-sequence `s_B(C)` of length `d` from cycle `cyc` (0-indexed). -/
def cycleBarSeq {ι : Type*} (d j : ℕ) (cyc : List ι) : List ι := (cyc.drop (j * d)).take d
/-- Partition a cycle into consecutive bar-sequences of length `d`. -/
def cycleBars {ι : Type*} (d : ℕ) : List ι → List (List ι)
  | [] => []
  | a :: l => if d = 0 then [] else (a :: l).take d :: cycleBars d ((a :: l).drop d)
termination_by xs => xs.length
decreasing_by simp only [List.length_drop, List.length_cons]; omega
/-- Flattening `cycleBars d xs` recovers `xs` when `0 < d`. -/
theorem cycleBars_flatten {ι : Type*} {d : ℕ} (hd : 0 < d) (xs : List ι) :
    (cycleBars d xs).flatten = xs := by fun_induction cycleBars d xs with
  | case1 => rfl | case2 _ _ h => exact absurd h hd.ne'
  | case3 a l _ ih => simp [ih, List.take_append_drop]
/-- Cyclically shift `l` right by `k` positions so index `0` moves to index `k % l.length`. -/
@[expose]
def rotateRight {ι : Type*} (l : List ι) (k : ℕ) : List ι := l.rotate (l.length - k % l.length)
theorem rotateRight_length {ι : Type*} (l : List ι) (k : ℕ) :
    (rotateRight l k).length = l.length := by simp [rotateRight]
theorem rotateRight_formPerm {ι : Type*} [DecidableEq ι] (l : List ι) (hnd : l.Nodup) (k : ℕ) :
    (rotateRight l k).formPerm = l.formPerm := List.formPerm_rotate l hnd _
theorem rotateRight_getElem {ι : Type*} (l : List ι) (hle : 0 < l.length) (k : ℕ) :
    (rotateRight l k)[k % l.length]'(by rw [rotateRight_length]; exact Nat.mod_lt _ hle) =
      l[0]'hle := by simp [rotateRight, Nat.add_sub_cancel' (Nat.mod_lt k hle).le]
/-- Cyclically rotate a nonempty list so its minimum element appears first. -/
@[expose]
def rotateToMin {ι : Type*} [LinearOrder ι] : List ι → List ι
  | [] => []
  | a :: l => (a :: l).rotate ((a :: l).idxOf (l.foldl min a))
private theorem foldl_min_mem {ι : Type*} [LinearOrder ι] (a : ι) (l : List ι) :
    l.foldl min a ∈ a :: l := by induction l generalizing a with | nil => simp | cons b l ih =>
  simp only [List.foldl_cons]; rcases List.mem_cons.mp (ih (min a b)) with hm | hm
  · rw [hm]; exact (min_choice a b).elim (fun h ↦ by simp [h]) (fun h ↦ by simp [h])
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)
private theorem foldl_min_le {ι : Type*} [LinearOrder ι] (a : ι) (l : List ι) :
    ∀ x ∈ a :: l, l.foldl min a ≤ x := by
  induction l generalizing a with | nil => simp | cons b l ih =>
  intro x hx; simp only [List.foldl_cons]; have h₁ := ih (min a b) _ List.mem_cons_self
  exact (List.mem_cons.mp hx).elim (· ▸ h₁.trans (min_le_left _ _)) fun hx' ↦
    (List.mem_cons.mp hx').elim (· ▸ h₁.trans (min_le_right _ _)) (ih _ x ∘ List.mem_cons_of_mem _)
/-- Rotating a cycle to its minimum preserves `List.formPerm`. -/
theorem rotateToMin_formPerm {ι : Type*} [DecidableEq ι] [LinearOrder ι] (l : List ι)
    (hnd : l.Nodup) : (rotateToMin l).formPerm = l.formPerm := by
  cases l with | nil => rfl | cons a l => exact List.formPerm_rotate (a :: l) hnd _
/-- The head of `rotateToMin l` is the minimum element of `l`. -/
theorem rotateToMin_head_le {ι : Type*} [LinearOrder ι] (l : List ι) (hne : l ≠ []) :
    ∀ x ∈ rotateToMin l, (rotateToMin l).head (by
      cases l with | nil => exact absurd rfl hne | cons _ _ => simp [rotateToMin]) ≤ x := by
  rcases l with - | ⟨a, l⟩; · exact absurd rfl hne
  intro x hx; have hlt := List.idxOf_lt_length_iff.mpr (foldl_min_mem a l)
  have hhead : (rotateToMin (a :: l)).head (by simp [rotateToMin]) = l.foldl min a := by
    simp only [rotateToMin, List.head_eq_getElem_zero, List.getElem_rotate, Nat.zero_add,
      Nat.mod_eq_of_lt hlt, List.getElem_idxOf]
  simpa [hhead] using foldl_min_le a l x (List.mem_rotate.mp hx)
/-- Split a cycle at index `k` into `(cyc.take k, cyc.drop k)`. -/
def splitCycle {ι : Type*} (k : ℕ) (cyc : List ι) : List ι × List ι := (cyc.take k, cyc.drop k)
@[simp] theorem splitCycle_append {ι : Type*} (k : ℕ) (cyc : List ι) :
    (splitCycle k cyc).1 ++ (splitCycle k cyc).2 = cyc := List.take_append_drop k cyc
/-- Canonicalize a list of nonempty disjoint cycles by rotating each cycle to its minimum entry
and sorting cycles by decreasing head entry. -/
def canonicalizeCycles {ι : Type*} [LinearOrder ι] (cs : List (List ι)) : List (List ι) :=
  ((cs.filter (· ≠ [])).map rotateToMin).mergeSort fun a b ↦
    match a.head?, b.head? with | some x, some y => decide (y ≤ x) | _, _ => true
/-- Canonicalizing a list of nonempty disjoint cycles preserves its product permutation. -/
theorem canonicalizeCycles_formPerm_prod {ι : Type*} [LinearOrder ι] (cs : List (List ι))
    (hne : ∀ cyc ∈ cs, cyc ≠ []) (hnd : cs.flatten.Nodup) :
    ((canonicalizeCycles cs).map List.formPerm).prod = (cs.map List.formPerm).prod := by
  have hcs₁ : (cs.filter (· ≠ [])).map rotateToMin = cs.map rotateToMin := by
    rw [List.filter_eq_self.mpr fun c hc ↦ by simpa using hne c hc]
  have hcs₁_nd : (cs.map rotateToMin).flatten.Nodup := by
    rw [flatten_map_eq]; refine List.nodup_flatMap.mpr ⟨fun cyc hc ↦ ?_, ?_⟩
    · cases cyc with
      | nil => exact absurd rfl (hne [] hc)
      | cons _ _ => exact List.nodup_rotate.mpr ((List.nodup_flatten.mp hnd).1 _ hc)
    · refine List.Pairwise.imp (fun {a b} hab x hxa hxb ↦ ?_) (List.nodup_flatten.mp hnd).2
      have hmem : ∀ (u : List ι) (y : ι), y ∈ rotateToMin u → y ∈ u := fun u y hy ↦ by
        cases u with | nil => simp [rotateToMin] at hy | cons _ _ => exact List.mem_rotate.mp hy
      exact hab (hmem a x hxa) (hmem b x hxb)
  rw [canonicalizeCycles, hcs₁, prod_formPerm_perm_eq (List.mergeSort_perm _ _) hcs₁_nd,
    List.map_map]; congr 1
  exact List.map_congr_left fun cyc hc ↦
    rotateToMin_formPerm cyc ((List.nodup_flatten.mp hnd).1 _ hc)

end Papers.arxiv_2510_12723
