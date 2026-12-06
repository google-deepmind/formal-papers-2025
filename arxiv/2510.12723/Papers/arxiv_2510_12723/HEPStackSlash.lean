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
# Stack-or-Slash Involutions and `H`/`E` Expansions (`ssec:H-E`)

Formalizes Section 3.2 (`psymTM_draft7.tex`, lines 492-574) of `arXiv:2510.12723v1` on `PSym R`
under standard Lean axioms:

- Composition-indexed tableau spaces `CompWBT m` and `CompSBT m`, their equivalences with
  square-free `PWBT` and `PSBT` fibers via `PolyComp.squarefreeEquiv`, and finite monomial
  fibers `compWbtFiber` and `compSbtFiber`.
- Reusable weak and strict stack-or-slash involutions `weakStackOrSlash` and
  `strictStackOrSlash`, preserving scanning order, monomial weight, and total bar count,
  shifting composition length by `± 1` on non-fixed points, and identifying fixed-point fibers
  with `SBT m` and `WBT m` respectively.
- Proposition `prop:H-E,E-H` (`HGen_eq_sum_squarefree_EGen` and `EGen_eq_sum_squarefree_HGen`)
  over any commutative ring `R`, together with `Composition`-indexed and Adams-scaled block
  corollaries (`evalBlock_HGen_eq_sum_squarefree_EGen`, `evalBlock_EGen_eq_sum_squarefree_HGen`).
-/

public section

namespace Papers.arxiv_2510_12723

open Finset MvPowerSeries

/-! ### Private Group-List Engine and `PolyComp.squarefreeEquiv` Helpers -/

private theorem sum_fin_getElem_add {α M : Type*} [AddCommMonoid M] (l : List α) (f : α → M) :
    (∑ i : Fin l.length, f l[i.1]) = (l.map f).sum := by
  induction l with | nil => simp | cons _ _ ih => simp [Fin.sum_univ_succ, ih]

private theorem sum_fin_eq_map_finRange {M : Type*} [AddCommMonoid M] (n : ℕ) (f : Fin n → M) :
    (∑ i : Fin n, f i) = ((List.finRange n).map f).sum := by
  rw [← sum_fin_getElem_add (List.finRange n)]
  exact Finset.sum_equiv (Fin.castOrderIso (by simp)).toEquiv (fun _ ↦ by simp) fun i _ ↦ by simp

private theorem getElem_congr_idx {α : Type*} (l : List α) {i j : ℕ} (hi : i < l.length)
    (hj : j < l.length) (h : i = j) : l[i]'hi = l[j]'hj := by subst h; rfl

private theorem flatten_map_eq_flatMap {α β : Type*} (l : List α) (f : α → List β) :
    (l.map f).flatten = l.flatMap f := by
  induction l with | nil => rfl | cons _ _ ih => simp [ih]

private theorem flatten_map_singleton {α : Type*} (l : List α) :
    (l.map fun x ↦ [x]).flatten = l := by
  induction l with | nil => rfl | cons _ _ ih => simp [ih]

private theorem eq_map_singleton_flatten {α : Type*} (gs : List (List α))
    (h : ∀ g ∈ gs, g.length = 1) : gs.flatten.map (fun x ↦ [x]) = gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp (h g List.mem_cons_self)
    simp [ih fun g' hg' ↦ h g' (List.mem_cons_of_mem _ hg')]

private theorem sqfEquiv_val {m : ℕ} (α : Composition m) :
    (PolyComp.squarefreeEquiv m α).1 = PolyComp.ofComposition α := rfl

private theorem sqfEquiv_symm_blocks {m : ℕ} (δ : {δ : PolyComp m // δ.IsSquarefree}) :
    ((PolyComp.squarefreeEquiv m).symm δ).blocks = δ.1.blocks.map fun b ↦ (b.deg : ℕ) := rfl

private theorem sqfEquiv_blocks_length {m : ℕ} (α : Composition m) :
    (PolyComp.squarefreeEquiv m α).1.blocks.length = α.length := by
  rw [sqfEquiv_val, PolyComp.ofComposition_blocks, List.length_pmap]

private theorem sqfEquiv_blocks_deg {m : ℕ} (α : Composition m) {i : ℕ}
    (hi₁ : i < (PolyComp.squarefreeEquiv m α).1.blocks.length) (hi₂ : i < α.length) :
    (((PolyComp.squarefreeEquiv m α).1.blocks[i]'hi₁).deg : ℕ) = α.blocks[i]'hi₂ := by
  simp only [sqfEquiv_val, PolyComp.ofComposition_blocks, List.getElem_pmap, PNat.mk_coe]

private theorem sqfEquiv_symm_length {m : ℕ} (δ : {δ : PolyComp m // δ.IsSquarefree}) :
    ((PolyComp.squarefreeEquiv m).symm δ).length = δ.1.blocks.length := by
  rw [Composition.length, sqfEquiv_symm_blocks, List.length_map]

private theorem sqfEquiv_symm_blocks_getElem {m : ℕ} (δ : {δ : PolyComp m // δ.IsSquarefree})
    {i : ℕ} (hi₁ : i < ((PolyComp.squarefreeEquiv m).symm δ).length)
    (hi₂ : i < δ.1.blocks.length) :
    ((PolyComp.squarefreeEquiv m).symm δ).blocks[i]'hi₁ = ((δ.1.blocks[i]'hi₂).deg : ℕ) := by
  simp only [sqfEquiv_symm_blocks, List.getElem_map]

private def stackSlashGroups (rel : Bar → Bar → Prop) [DecidableRel rel] :
    List (List Bar) → List (List Bar)
  | [] => []
  | [] :: gs => [] :: gs
  | [b] :: [] => [[b]]
  | [b₁] :: [] :: gs => [b₁] :: [] :: gs
  | [b₁] :: (b₂ :: bs) :: gs =>
      if rel b₁ b₂ then (b₁ :: b₂ :: bs) :: gs
      else [b₁] :: stackSlashGroups rel ((b₂ :: bs) :: gs)
  | (b₁ :: b₂ :: bs) :: gs => [b₁] :: (b₂ :: bs) :: gs

private theorem stackSlashGroups_head_eq (rel : Bar → Bar → Prop) [DecidableRel rel]
    (b : Bar) (bs : List Bar) (gs : List (List Bar)) (hne : ∀ g ∈ gs, g ≠ []) :
    ∃ bs' gs', stackSlashGroups rel ((b :: bs) :: gs) = (b :: bs') :: gs' := by
  cases bs with
  | cons b₂ bs₂ => exact ⟨[], (b₂ :: bs₂) :: gs, rfl⟩
  | nil => cases gs with
    | nil => exact ⟨[], [], rfl⟩
    | cons g gs' =>
      obtain ⟨b₂, bs₂, rfl⟩ := List.exists_cons_of_ne_nil (hne g List.mem_cons_self)
      by_cases h : rel b b₂
      · exact ⟨b₂ :: bs₂, gs', by simp [stackSlashGroups, h]⟩
      · exact ⟨[], stackSlashGroups rel ((b₂ :: bs₂) :: gs'), by simp [stackSlashGroups, h]⟩

private theorem stackSlashGroups_flatten (rel : Bar → Bar → Prop) [DecidableRel rel] :
    ∀ gs : List (List Bar), (stackSlashGroups rel gs).flatten = gs.flatten
  | [] | [] :: _ | [_] :: [] | [_] :: [] :: _ => rfl
  | [b₁] :: (b₂ :: bs) :: gs => by
    dsimp only [stackSlashGroups]; split_ifs
    exacts [by simp, by simp [stackSlashGroups_flatten rel ((b₂ :: bs) :: gs)]]
  | (_ :: _ :: _) :: _ => by simp [stackSlashGroups]

private theorem stackSlashGroups_invariant (rel : Bar → Bar → Prop) [DecidableRel rel]
    (htrans : ∀ {a b c}, rel a b → rel b c → rel a c) :
    ∀ gs : List (List Bar), (∀ g ∈ gs, g ≠ []) → (∀ g ∈ gs, g.Pairwise rel) →
      (∀ g ∈ stackSlashGroups rel gs, g ≠ []) ∧
        (∀ g ∈ stackSlashGroups rel gs, g.Pairwise rel)
  | [], hne, hs | [_] :: [], hne, hs => ⟨hne, hs⟩
  | [] :: _, hne, _ => absurd rfl (hne [] List.mem_cons_self)
  | [_] :: [] :: _, hne, _ => absurd rfl (hne [] (List.mem_cons_of_mem _ List.mem_cons_self))
  | (b₁ :: b₂ :: bs) :: gs, hne, hs => by
    have hp := List.pairwise_cons.mp (hs _ List.mem_cons_self)
    refine ⟨fun g hg ↦ ?_, fun g hg ↦ ?_⟩ <;> simp only [stackSlashGroups, List.mem_cons] at hg
    · rcases hg with rfl | rfl | hg
      exacts [List.cons_ne_nil _ _, List.cons_ne_nil _ _, hne g (List.mem_cons_of_mem _ hg)]
    · rcases hg with rfl | rfl | hg
      exacts [List.pairwise_singleton _ _, hp.2, hs g (List.mem_cons_of_mem _ hg)]
  | [b₁] :: (b₂ :: bs) :: gs, hne, hs => by
    have h2 : (b₂ :: bs).Pairwise rel := hs _ (List.mem_cons_of_mem _ List.mem_cons_self)
    by_cases h : rel b₁ b₂
    · refine ⟨fun g hg ↦ ?_, fun g hg ↦ ?_⟩ <;>
        simp only [stackSlashGroups, h, ↓reduceIte, List.mem_cons] at hg
      · rcases hg with rfl | hg
        exacts [List.cons_ne_nil _ _, hne g (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hg))]
      · rcases hg with rfl | hg
        · refine List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, h2⟩
          rcases List.mem_cons.mp hx with rfl | hx'
          exacts [h, htrans h ((List.pairwise_cons.mp h2).1 x hx')]
        · exact hs g (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hg))
    · have ih := stackSlashGroups_invariant rel htrans ((b₂ :: bs) :: gs)
        (fun g hg ↦ hne g (List.mem_cons_of_mem _ hg))
        (fun g hg ↦ hs g (List.mem_cons_of_mem _ hg))
      refine ⟨fun g hg ↦ ?_, fun g hg ↦ ?_⟩ <;>
        simp only [stackSlashGroups, h, ↓reduceIte, List.mem_cons] at hg
      · rcases hg with rfl | hg; exacts [List.cons_ne_nil _ _, ih.1 g hg]
      · rcases hg with rfl | hg; exacts [List.pairwise_singleton _ _, ih.2 g hg]

private theorem stackSlashGroups_involutive (rel : Bar → Bar → Prop) [DecidableRel rel] :
    ∀ gs : List (List Bar), (∀ g ∈ gs, g ≠ []) → (∀ g ∈ gs, g.Pairwise rel) →
      stackSlashGroups rel (stackSlashGroups rel gs) = gs
  | [], _, _ | [_] :: [], _, _ => rfl
  | [] :: _, hne, _ => absurd rfl (hne [] List.mem_cons_self)
  | [_] :: [] :: _, hne, _ => absurd rfl (hne [] (List.mem_cons_of_mem _ List.mem_cons_self))
  | (b₁ :: b₂ :: _) :: _, _, hs => by
    have hr : rel b₁ b₂ :=
      (List.pairwise_cons.mp (hs _ List.mem_cons_self)).1 b₂ List.mem_cons_self
    simp [stackSlashGroups, hr]
  | [b₁] :: (b₂ :: bs) :: gs, hne, hs => by
    by_cases h : rel b₁ b₂
    · simp [stackSlashGroups, h]
    · obtain ⟨bs', gs', hrec⟩ := stackSlashGroups_head_eq rel b₂ bs gs
        (fun g hg ↦ hne g (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hg)))
      have ih := stackSlashGroups_involutive rel ((b₂ :: bs) :: gs)
        (fun g hg ↦ hne g (List.mem_cons_of_mem _ hg))
        (fun g hg ↦ hs g (List.mem_cons_of_mem _ hg))
      calc stackSlashGroups rel (stackSlashGroups rel ([b₁] :: (b₂ :: bs) :: gs))
        _ = stackSlashGroups rel ([b₁] :: (b₂ :: bs') :: gs') := by
            simp [stackSlashGroups, h, hrec]
        _ = [b₁] :: stackSlashGroups rel ((b₂ :: bs') :: gs') := by simp [stackSlashGroups, h]
        _ = [b₁] :: (b₂ :: bs) :: gs := by rw [← hrec, ih]

private theorem stackSlashGroups_length (rel : Bar → Bar → Prop) [DecidableRel rel] :
    ∀ gs : List (List Bar), (∀ g ∈ gs, g ≠ []) → stackSlashGroups rel gs = gs ∨
      ((stackSlashGroups rel gs).length = gs.length + 1 ∨
        gs.length = (stackSlashGroups rel gs).length + 1)
  | [], _ | [_] :: [], _ => Or.inl rfl
  | [] :: _, hne => absurd rfl (hne [] List.mem_cons_self)
  | [_] :: [] :: _, hne => absurd rfl (hne [] (List.mem_cons_of_mem _ List.mem_cons_self))
  | (_ :: _ :: _) :: _, _ => Or.inr (Or.inl (by simp [stackSlashGroups]))
  | [b₁] :: (b₂ :: bs) :: gs, hne => by
    by_cases h : rel b₁ b₂
    · exact Or.inr (Or.inr (by simp [stackSlashGroups, h]))
    · rcases stackSlashGroups_length rel ((b₂ :: bs) :: gs)
        (fun g hg ↦ hne g (List.mem_cons_of_mem _ hg)) with heq | hlen | hlen
      · exact Or.inl (by simp [stackSlashGroups, h, heq])
      · exact Or.inr (Or.inl (by simp [stackSlashGroups, h, hlen]))
      · exact Or.inr (Or.inr (by simp [stackSlashGroups, h, hlen]))

private theorem stackSlashGroups_fixed_iff (rel : Bar → Bar → Prop) [DecidableRel rel]
    (hanti : ∀ {a b c}, ¬ rel a b → ¬ rel b c → ¬ rel a c) :
    ∀ gs : List (List Bar), (∀ g ∈ gs, g ≠ []) → (stackSlashGroups rel gs = gs ↔
      (∀ g ∈ gs, g.length = 1) ∧ gs.flatten.Pairwise (fun a b ↦ ¬ rel a b))
  | [], _ | [_] :: [], _ => by simp [stackSlashGroups]
  | [] :: _, hne => absurd rfl (hne [] List.mem_cons_self)
  | [_] :: [] :: _, hne => absurd rfl (hne [] (List.mem_cons_of_mem _ List.mem_cons_self))
  | (_ :: _ :: _) :: _, _ => ⟨fun h ↦ by simp [stackSlashGroups] at h,
     fun ⟨hl, _⟩ ↦ absurd (hl _ List.mem_cons_self) (by simp)⟩
  | [b₁] :: (b₂ :: bs) :: gs, hne => by
    by_cases h : rel b₁ b₂
    · exact ⟨fun heq ↦ by simp [stackSlashGroups, h] at heq,
        fun ⟨_, hp⟩ ↦ absurd h ((List.pairwise_cons.mp hp).1 b₂ List.mem_cons_self)⟩
    · have ih := stackSlashGroups_fixed_iff rel hanti ((b₂ :: bs) :: gs)
        (fun g hg ↦ hne g (List.mem_cons_of_mem _ hg))
      simp only [stackSlashGroups, h, ↓reduceIte, List.cons.injEq, true_and]
      rw [ih]; refine ⟨?_, fun ⟨hl, hp⟩ ↦ ⟨fun g hg ↦ hl g (List.mem_cons_of_mem _ hg),
        (List.pairwise_cons.mp hp).2⟩⟩
      rintro ⟨hlen, hp⟩; refine ⟨fun g hg ↦ ?_, List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, hp⟩⟩
      · rcases List.mem_cons.mp hg with rfl | hg'; exacts [rfl, hlen g hg']
      · rw [List.flatten_cons, List.cons_append] at hx hp
        rcases List.mem_cons.mp hx with rfl | hx'
        exacts [h, hanti h ((List.pairwise_cons.mp hp).1 x hx')]

private theorem pwbt_heq {m : ℕ} {δ₁ δ₂ : {δ : PolyComp m // δ.IsSquarefree}} (hδ : δ₁ = δ₂)
    (P₁ : PWBT δ₁.1) (P₂ : PWBT δ₂.1) (hb : ∀ i : Fin δ₁.1.blocks.length,
      (P₁ i).bars = (P₂ ⟨i.1, congrArg (fun x ↦ x.1.blocks.length) hδ ▸ i.2⟩).bars) :
    HEq P₁ P₂ := by cases hδ; exact heq_of_eq (PWBT.ext (funext fun i ↦ WBT.ext (hb i)))

private theorem psbt_heq {m : ℕ} {δ₁ δ₂ : {δ : PolyComp m // δ.IsSquarefree}} (hδ : δ₁ = δ₂)
    (P₁ : PSBT δ₁.1) (P₂ : PSBT δ₂.1) (hb : ∀ i : Fin δ₁.1.blocks.length, (P₁ i).toWBT.bars =
      (P₂ ⟨i.1, congrArg (fun x ↦ x.1.blocks.length) hδ ▸ i.2⟩).toWBT.bars) :
    HEq P₁ P₂ := by
  cases hδ; exact heq_of_eq (PSBT.ext (funext fun i ↦ SBT.ext (WBT.ext (hb i))))

private theorem neg_one_pow_succ_eq {R : Type*} [CommRing R] (k : ℕ) :
    (-1 : R) ^ (k + 1) = - (-1 : R) ^ k := by rw [pow_succ, mul_neg_one]

/-! ### Composition-Indexed Tableau Spaces (`CompWBT`, `CompSBT`) -/

/-- A composition of weak bar tableaux summing to `m`: a composition `comp` of `m` together
with a `WBT` of size `comp.blocks[i]` for each part `i`. -/
structure CompWBT (m : ℕ) where
  /-- Underlying composition of `m`. -/
  comp : Composition m
  /-- Component weak bar tableaux indexed by the parts of `comp`. -/
  tabs : (i : Fin comp.length) → WBT comp.blocks[i.1]
  deriving DecidableEq

namespace CompWBT

private theorem tabs_bars_congr {m : ℕ} (T : CompWBT m) {i j : Fin T.comp.length}
    (h : i.1 = j.1) : (T.tabs i).bars = (T.tabs j).bars := by
  obtain rfl : i = j := Fin.ext h; rfl

/-- Extensionality for `CompWBT m` via composition equality and component row lists. -/
@[ext (iff := false)] theorem ext {m : ℕ} {T₁ T₂ : CompWBT m} (hc : T₁.comp = T₂.comp)
    (ht : ∀ i : Fin T₁.comp.length,
      (T₁.tabs i).bars = (T₂.tabs ⟨i.1, hc ▸ i.2⟩).bars) : T₁ = T₂ := by
  cases T₁; cases T₂; dsimp only at hc ht; subst hc; congr 1; funext i; exact WBT.ext (ht i)

/-- The unique empty `CompWBT` of size `0`. -/
def empty : CompWBT 0 := ⟨⟨[], by simp, rfl⟩, fun i ↦ Fin.elim0 i⟩
@[simp] theorem empty_comp_blocks : (empty).comp.blocks = [] := by rfl
instance instUniqueZero : Unique (CompWBT 0) where
  default := empty
  uniq T := ext (Composition.ext ((T.comp.blocks_eq_nil.mpr rfl).trans empty_comp_blocks.symm))
    fun i ↦ absurd (i.2.trans_eq (T.comp.length_eq_zero.mpr rfl)) (Nat.not_lt_zero _)

/-- Number of component tableaux `ℓ(T)` (length of `T.comp`). -/
def length {m : ℕ} (T : CompWBT m) : ℕ := T.comp.length
theorem length_def {m : ℕ} (T : CompWBT m) : T.length = T.comp.length := by rfl
theorem length_apply {m : ℕ} (T : CompWBT m) : T.length = T.comp.length := by rfl
theorem length_eq_zero_iff {m : ℕ} (T : CompWBT m) : T.length = 0 ↔ m = 0 := T.comp.length_eq_zero

/-- Total number of bars `B(T) = ∑_i ℓ(T_i)` across all component WBTs. -/
def totalBars {m : ℕ} (T : CompWBT m) : ℕ := ∑ i : Fin T.comp.length, (T.tabs i).numRows
theorem totalBars_def {m : ℕ} (T : CompWBT m) :
    T.totalBars = ∑ i : Fin T.comp.length, (T.tabs i).numRows := by rfl
@[simp] theorem totalBars_empty : (empty).totalBars = 0 := by simp [totalBars, empty]

/-- All bars of `T` listed in scanning order (left-to-right, top-to-bottom). -/
def scanBars {m : ℕ} (T : CompWBT m) : List Bar :=
  (List.finRange T.comp.length).flatMap fun i ↦ (T.tabs i).bars
theorem scanBars_def {m : ℕ} (T : CompWBT m) :
    T.scanBars = (List.finRange T.comp.length).flatMap fun i ↦ (T.tabs i).bars := by rfl
@[simp] theorem scanBars_length {m : ℕ} (T : CompWBT m) : T.scanBars.length = T.totalBars := by
  rw [scanBars, List.length_flatMap, totalBars, ← Fin.sum_univ_def]
  exact sum_congr rfl fun i _ ↦ (WBT.numRows_apply (T.tabs i)).symm

/-- Monomial exponent vector `x_T = ∑_i x_{T_i}` of a `CompWBT m`. -/
noncomputable def monom {m : ℕ} (T : CompWBT m) : MonoExp :=
  ∑ i : Fin T.comp.length, (T.tabs i).monom
theorem monom_def {m : ℕ} (T : CompWBT m) :
    T.monom = ∑ i : Fin T.comp.length, (T.tabs i).monom := by rfl
@[simp] theorem monom_empty : (empty).monom = 0 := by simp [monom, empty]
theorem monom_eq_scanBars {m : ℕ} (T : CompWBT m) : T.monom = (T.scanBars.map Bar.monom).sum := by
  rw [monom, scanBars, ← flatten_map_eq_flatMap, List.map_flatten, List.sum_flatten,
    sum_fin_eq_map_finRange]
  simp only [List.map_map, Function.comp_def, WBT.monom_def]
@[simp] theorem monoDeg_monom {m : ℕ} (T : CompWBT m) : monoDeg T.monom = m := by
  rw [monom, monoDeg_eq_weight, map_sum]; simp_rw [← monoDeg_eq_weight, WBT.monoDeg_monom]
  exact (sum_fin_getElem_add T.comp.blocks id).trans (by simp)

theorem tabs_bars_nonempty {m : ℕ} (T : CompWBT m) (i : Fin T.comp.length) :
    (T.tabs i).bars ≠ [] := (T.tabs i).bars_nonempty_of_pos (T.comp.blocks_pos' i.1 i.2)
theorem tabs_numRows_pos {m : ℕ} (T : CompWBT m) (i : Fin T.comp.length) :
    0 < (T.tabs i).numRows := by
  rw [WBT.numRows_apply, List.length_pos_iff_ne_nil]; exact T.tabs_bars_nonempty i

/-- List of bar lists of the component WBTs of `T`. -/
def toGroups {m : ℕ} (T : CompWBT m) : List (List Bar) :=
  (List.finRange T.comp.length).map fun i ↦ (T.tabs i).bars
theorem toGroups_def {m : ℕ} (T : CompWBT m) :
    T.toGroups = (List.finRange T.comp.length).map fun i ↦ (T.tabs i).bars := by rfl
@[simp] theorem toGroups_length {m : ℕ} (T : CompWBT m) : T.toGroups.length = T.comp.length := by
  simp [T.toGroups_def]
@[simp] theorem toGroups_flatten {m : ℕ} (T : CompWBT m) : T.toGroups.flatten = T.scanBars := by
  rw [T.toGroups_def, flatten_map_eq_flatMap, scanBars]
theorem toGroups_ne_nil {m : ℕ} (T : CompWBT m) {g : List Bar} (hg : g ∈ T.toGroups) :
    g ≠ [] := by
  rw [toGroups, List.mem_map] at hg; rcases hg with ⟨i, _, rfl⟩; exact T.tabs_bars_nonempty i
theorem toGroups_sorted {m : ℕ} (T : CompWBT m) {g : List Bar} (hg : g ∈ T.toGroups) :
    g.Pairwise (· ≤ ·) := by
  rw [toGroups, List.mem_map] at hg; rcases hg with ⟨i, _, rfl⟩; exact (T.tabs i).sorted
theorem toGroups_sum_len {m : ℕ} (T : CompWBT m) :
    (T.toGroups.flatten.map Bar.lenNat).sum = m := by
  rw [toGroups, List.map_flatten, List.sum_flatten]
  simp only [List.map_map, Function.comp_def]; rw [← sum_fin_eq_map_finRange]
  exact (sum_congr rfl fun i _ ↦ (T.tabs i).sum_len).trans
    ((sum_fin_getElem_add T.comp.blocks id).trans (by simp))
theorem ext_toGroups {m : ℕ} {T₁ T₂ : CompWBT m} (h : T₁.toGroups = T₂.toGroups) : T₁ = T₂ := by
  have hmap (T : CompWBT m) :
      T.toGroups.map (fun g ↦ (g.map Bar.lenNat).sum) = T.comp.blocks := by
    rw [toGroups, List.map_map]; refine List.ext_getElem (by simp) fun i _ hi₂ ↦ ?_
    simp only [List.getElem_map, Function.comp_def]
    exact (T.tabs _).sum_len.trans (getElem_congr_idx T.comp.blocks _ hi₂ (by simp))
  have hc : T₁.comp = T₂.comp := Composition.ext (by rw [← hmap T₁, ← hmap T₂, h])
  refine ext hc fun i ↦ ?_; have hg := congrArg (fun gs : List (List Bar) ↦ gs[i.1]?) h
  rw [List.getElem?_eq_getElem (by simp), List.getElem?_eq_getElem (by simp [← hc])] at hg
  have hg' := Option.some.inj hg
  have hi₂' : i.1 < (List.finRange T₂.comp.length).length := by simp [← hc]
  simp only [toGroups, List.getElem_map] at hg'
  exact (tabs_bars_congr T₁ (by simp)).trans
    (hg'.trans (tabs_bars_congr T₂ (i := (List.finRange T₂.comp.length)[i.1]'hi₂') (by simp)))

/-- Reconstruct a `CompWBT m` from a list of nonempty sorted bar lists of total length `m`. -/
def ofGroups (m : ℕ) (gs : List (List Bar)) (hne : ∀ g ∈ gs, g ≠ [])
    (hsorted : ∀ g ∈ gs, g.Pairwise (· ≤ ·)) (hsum : (gs.flatten.map Bar.lenNat).sum = m) :
    CompWBT m where
  comp :=
    { blocks := gs.map fun g ↦ (g.map Bar.lenNat).sum
      blocks_pos := fun {d} hd ↦ by
        rw [List.mem_map] at hd; rcases hd with ⟨g, hg, rfl⟩
        obtain ⟨b, _, hgb⟩ := List.exists_cons_of_ne_nil (hne g hg)
        rw [hgb, List.map_cons, List.sum_cons]; exact Nat.add_pos_left b.lenNat_pos _
      blocks_sum := by
        change (gs.map (List.sum ∘ List.map Bar.lenNat)).sum = m
        rw [← List.map_map, ← List.sum_flatten, ← List.map_flatten]; exact hsum }
  tabs i := ⟨gs[i.1]'(by simpa [Composition.length] using i.2),
    hsorted _ (List.getElem_mem _), by simp⟩

@[simp] theorem ofGroups_comp_blocks (m : ℕ) (gs : List (List Bar)) (hne : ∀ g ∈ gs, g ≠ [])
    (hsorted : ∀ g ∈ gs, g.Pairwise (· ≤ ·)) (hsum : (gs.flatten.map Bar.lenNat).sum = m) :
    (ofGroups m gs hne hsorted hsum).comp.blocks = gs.map fun g ↦ (g.map Bar.lenNat).sum := by rfl
@[simp] theorem toGroups_ofGroups (m : ℕ) (gs : List (List Bar)) (hne : ∀ g ∈ gs, g ≠ [])
    (hsorted : ∀ g ∈ gs, g.Pairwise (· ≤ ·)) (hsum : (gs.flatten.map Bar.lenNat).sum = m) :
    (ofGroups m gs hne hsorted hsum).toGroups = gs := by
  rw [toGroups]
  exact List.ext_getElem (by simp [Composition.length]) fun _ _ _ ↦ by simp [ofGroups]
@[simp] theorem ofGroups_toGroups {m : ℕ} (T : CompWBT m) :
    ofGroups m T.toGroups (fun _ h ↦ T.toGroups_ne_nil h) (fun _ h ↦ T.toGroups_sorted h)
      T.toGroups_sum_len = T := ext_toGroups (toGroups_ofGroups _ T.toGroups _ _ _)
@[simp] theorem ofGroups_scanBars (m : ℕ) (gs : List (List Bar)) (hne : ∀ g ∈ gs, g ≠ [])
    (hsorted : ∀ g ∈ gs, g.Pairwise (· ≤ ·)) (hsum : (gs.flatten.map Bar.lenNat).sum = m) :
    (ofGroups m gs hne hsorted hsum).scanBars = gs.flatten := by
  rw [← toGroups_flatten, toGroups_ofGroups]

/-- Build a `CompWBT m` of single-bar tableaux from a list of bars of total length `m`. -/
def ofSingleBars (m : ℕ) (bs : List Bar) (hsum : (bs.map Bar.lenNat).sum = m) : CompWBT m :=
  ofGroups m (bs.map fun b ↦ [b])
    (fun _ hg ↦ by
      rw [List.mem_map] at hg; rcases hg with ⟨_, _, rfl⟩; exact List.cons_ne_nil _ _)
    (fun _ hg ↦ by
      rw [List.mem_map] at hg; rcases hg with ⟨_, _, rfl⟩; exact List.pairwise_singleton _ _)
    (by rw [flatten_map_singleton]; exact hsum)
@[simp] theorem ofSingleBars_toGroups (m : ℕ) (bs : List Bar)
    (hsum : (bs.map Bar.lenNat).sum = m) :
    (ofSingleBars m bs hsum).toGroups = bs.map fun b ↦ [b] := by
  rw [ofSingleBars, toGroups_ofGroups]
@[simp] theorem ofSingleBars_scanBars (m : ℕ) (bs : List Bar)
    (hsum : (bs.map Bar.lenNat).sum = m) :
    (ofSingleBars m bs hsum).scanBars = bs := by
  rw [ofSingleBars, ofGroups_scanBars, flatten_map_singleton]
@[simp] theorem ofSingleBars_comp_blocks (m : ℕ) (bs : List Bar)
    (hsum : (bs.map Bar.lenNat).sum = m) :
    (ofSingleBars m bs hsum).comp.blocks = bs.map Bar.lenNat := by
  rw [ofSingleBars, ofGroups_comp_blocks, List.map_map]; simp [Function.comp_def]
theorem ofSingleBars_length (m : ℕ) (bs : List Bar) (hsum : (bs.map Bar.lenNat).sum = m) :
    (ofSingleBars m bs hsum).length = bs.length := by
  rw [length_apply, Composition.length, ofSingleBars_comp_blocks, List.length_map]
theorem ofSingleBars_totalBars (m : ℕ) (bs : List Bar) (hsum : (bs.map Bar.lenNat).sum = m) :
    (ofSingleBars m bs hsum).totalBars = bs.length := by
  rw [← scanBars_length, ofSingleBars_scanBars]
theorem ofSingleBars_monom (m : ℕ) (bs : List Bar) (hsum : (bs.map Bar.lenNat).sum = m) :
    (ofSingleBars m bs hsum).monom = (bs.map Bar.monom).sum := by
  rw [monom_eq_scanBars, ofSingleBars_scanBars]

/-- Equivalence between `CompWBT m` and `(δ : {δ : PolyComp m // δ.IsSquarefree}) × PWBT δ.1`
via `PolyComp.squarefreeEquiv m`. -/
def pwbtEquiv (m : ℕ) : CompWBT m ≃ Σ δ : {δ : PolyComp m // δ.IsSquarefree}, PWBT δ.1 where
  toFun T :=
    ⟨PolyComp.squarefreeEquiv m T.comp,
      ⟨fun i ↦ (T.tabs ⟨i.1, by rw [← sqfEquiv_blocks_length T.comp]; exact i.2⟩).cast
        (sqfEquiv_blocks_deg T.comp i.2 _).symm⟩⟩
  invFun p :=
    ⟨(PolyComp.squarefreeEquiv m).symm p.1,
      fun i ↦ (p.2 ⟨i.1, by rw [← sqfEquiv_symm_length p.1]; exact i.2⟩).cast
        (sqfEquiv_symm_blocks_getElem p.1 i.2 _).symm⟩
  left_inv T := ext ((PolyComp.squarefreeEquiv m).left_inv T.comp) fun _ ↦ by simp [WBT.cast_bars]
  right_inv p := Sigma.ext ((PolyComp.squarefreeEquiv m).right_inv p.1)
    (pwbt_heq ((PolyComp.squarefreeEquiv m).right_inv p.1) _ _ fun _ ↦ by simp [WBT.cast_bars])

theorem pwbtEquiv_fst (m : ℕ) (T : CompWBT m) :
    (pwbtEquiv m T).1 = PolyComp.squarefreeEquiv m T.comp := by rfl
theorem pwbtEquiv_symm_comp (m : ℕ) (p : Σ δ : {δ : PolyComp m // δ.IsSquarefree}, PWBT δ.1) :
    ((pwbtEquiv m).symm p).comp = (PolyComp.squarefreeEquiv m).symm p.1 := by rfl
@[simp] theorem pwbtEquiv_length (m : ℕ) (T : CompWBT m) :
    (pwbtEquiv m T).1.1.length = T.length := by
  rw [pwbtEquiv_fst, PolyComp.length_def, sqfEquiv_blocks_length T.comp, length_def]
@[simp] theorem pwbtEquiv_totalBars (m : ℕ) (T : CompWBT m) :
    (pwbtEquiv m T).2.totalBars = T.totalBars := by
  rw [PWBT.totalBars_def, totalBars]
  refine Finset.sum_equiv (Fin.castOrderIso (sqfEquiv_blocks_length T.comp)).toEquiv
    (fun _ ↦ by simp) fun i _ ↦ ?_
  simp only [pwbtEquiv, Equiv.coe_fn_mk, WBT.numRows_apply, WBT.cast_bars]; congr 2
@[simp] theorem pwbtEquiv_monom (m : ℕ) (T : CompWBT m) : (pwbtEquiv m T).2.monom = T.monom := by
  rw [PWBT.monom_def, monom]
  refine Finset.sum_equiv (Fin.castOrderIso (sqfEquiv_blocks_length T.comp)).toEquiv
    (fun _ ↦ by simp) fun i _ ↦ ?_
  have hm := (PolyComp.squarefreeEquiv m T.comp).2 _
    (List.getElem_mem (by rw [← pwbtEquiv_fst m T]; exact i.2))
  simp only [pwbtEquiv, Equiv.coe_fn_mk, WBT.monom_cast]
  rw [hm, PNat.val_ofNat, one_smul]; congr 2
@[simp] theorem pwbtEquiv_symm_length (m : ℕ)
    (p : Σ δ : {δ : PolyComp m // δ.IsSquarefree}, PWBT δ.1) :
    ((pwbtEquiv m).symm p).length = p.1.1.length := by
  rw [← pwbtEquiv_length, (pwbtEquiv m).apply_symm_apply]
@[simp] theorem pwbtEquiv_symm_totalBars (m : ℕ)
    (p : Σ δ : {δ : PolyComp m // δ.IsSquarefree}, PWBT δ.1) :
    ((pwbtEquiv m).symm p).totalBars = p.2.totalBars := by
  rw [← pwbtEquiv_totalBars, (pwbtEquiv m).apply_symm_apply]
@[simp] theorem pwbtEquiv_symm_monom (m : ℕ)
    (p : Σ δ : {δ : PolyComp m // δ.IsSquarefree}, PWBT δ.1) :
    ((pwbtEquiv m).symm p).monom = p.2.monom := by
  rw [← pwbtEquiv_monom, (pwbtEquiv m).apply_symm_apply]

end CompWBT

/-- Finite fiber of `CompWBT m` having monomial exponent vector `e`. -/
noncomputable def compWbtFiber (m : ℕ) (e : MonoExp) : Finset (CompWBT m) :=
  ((Finset.univ : Finset {δ : PolyComp m // δ.IsSquarefree}).sigma fun δ ↦ pwbtFiber δ.1 e).map
    (CompWBT.pwbtEquiv m).symm.toEmbedding
@[simp] theorem mem_compWbtFiber_iff {m : ℕ} {T : CompWBT m} {e : MonoExp} :
    T ∈ compWbtFiber m e ↔ T.monom = e := by
  unfold compWbtFiber; rw [Finset.mem_map_equiv, Equiv.symm_symm, Finset.mem_sigma]
  simp only [Finset.mem_univ, mem_pwbtFiber_iff, true_and, CompWBT.pwbtEquiv_monom]

private theorem coeff_sum_sqf_evalComp_aux {R : Type*} [CommRing R] {m : ℕ}
    {β : PolyComp m → Type} {α : Type}
    (F : ℕ → PSym R) (fibB : ∀ δ : PolyComp m, MonoExp → Finset (β δ))
    (eqv : α ≃ Σ δ : {δ : PolyComp m // δ.IsSquarefree}, β δ.1)
    (fibA : MonoExp → Finset α)
    (hfibA : ∀ e, fibA e =
      ((Finset.univ : Finset {δ : PolyComp m // δ.IsSquarefree}).sigma fun δ ↦ fibB δ.1 e).map
        eqv.symm.toEmbedding)
    (w : ∀ δ : PolyComp m, β δ → R) (wA : α → R)
    (hw : ∀ δ (T : β δ.1), (-1 : R) ^ δ.1.length * w δ.1 T = wA (eqv.symm ⟨δ, T⟩))
    (hF : ∀ δ : PolyComp m, ∀ e, (evalComp F δ).1.coeff e = ∑ T ∈ fibB δ e, w δ T)
    (e : MonoExp) :
    (∑ δ : {δ : PolyComp m // δ.IsSquarefree}, (-1 : R) ^ δ.1.length • evalComp F δ.1).1.coeff e =
      ∑ T ∈ fibA e, wA T := by
  rw [← Subalgebra.val_apply (PSym R), map_sum, map_sum]
  simp_rw [Subalgebra.val_apply, SetLike.val_smul, MvPowerSeries.coeff_smul, hF, Finset.mul_sum]
  rw [hfibA e, Finset.sum_map, Finset.sum_sigma]
  exact Finset.sum_congr rfl fun δ _ ↦ Finset.sum_congr rfl fun T _ ↦ hw δ T

theorem coeff_sum_squarefree_evalComp_HGen (R : Type*) [CommRing R] (m : ℕ) (e : MonoExp) :
    (∑ δ : {δ : PolyComp m // δ.IsSquarefree},
        (-1 : R) ^ δ.1.length • evalComp (HGen R) δ.1).1.coeff e =
      ∑ T ∈ compWbtFiber m e, (-1 : R) ^ T.length :=
  coeff_sum_sqf_evalComp_aux (HGen R) pwbtFiber (CompWBT.pwbtEquiv m) (compWbtFiber m)
    (fun _ ↦ rfl) (fun _ _ ↦ (1 : R)) (fun T ↦ (-1 : R) ^ T.length)
    (fun _ _ ↦ by rw [mul_one, CompWBT.pwbtEquiv_symm_length])
    (fun _ _ ↦ coeff_evalComp_HGen_eq_sum_pwbtFiber _ _) e

/-! ### Composition-Indexed Strict Bar Tableaux (`CompSBT`) -/

/-- A composition of strict bar tableaux summing to `m`: a composition `comp` of `m` together
with an `SBT` of size `comp.blocks[i]` for each part `i`. -/
structure CompSBT (m : ℕ) where
  /-- Underlying composition of `m`. -/
  comp : Composition m
  /-- Component strict bar tableaux indexed by the parts of `comp`. -/
  tabs : (i : Fin comp.length) → SBT comp.blocks[i.1]
  deriving DecidableEq

namespace CompSBT

/-- Underlying `CompWBT m` of a `CompSBT m`. -/
def toCompWBT {m : ℕ} (T : CompSBT m) : CompWBT m := ⟨T.comp, fun i ↦ (T.tabs i).toWBT⟩
@[simp] theorem toCompWBT_comp {m : ℕ} (T : CompSBT m) : T.toCompWBT.comp = T.comp := by rfl
theorem toCompWBT_tabs_bars {m : ℕ} (T : CompSBT m) {i : Fin T.toCompWBT.comp.length}
    {j : Fin T.comp.length} (hij : i.1 = j.1) :
    (T.toCompWBT.tabs i).bars = (T.tabs j).toWBT.bars := by obtain rfl : i = j := Fin.ext hij; rfl
theorem toCompWBT_injective (m : ℕ) : Function.Injective (toCompWBT (m := m)) := by
  rintro ⟨c₁, f₁⟩ ⟨c₂, f₂⟩ h; dsimp only [toCompWBT] at h
  have hc : c₁ = c₂ := congrArg CompWBT.comp h; subst hc
  injection h with _ htabs; congr 1; funext i; exact SBT.ext (congrFun htabs i)

/-- Extensionality for `CompSBT m` via composition equality and component row lists. -/
@[ext (iff := false)] theorem ext {m : ℕ} {T₁ T₂ : CompSBT m} (hc : T₁.comp = T₂.comp)
    (ht : ∀ i : Fin T₁.comp.length,
      (T₁.tabs i).toWBT.bars = (T₂.tabs ⟨i.1, hc ▸ i.2⟩).toWBT.bars) : T₁ = T₂ :=
  toCompWBT_injective m (CompWBT.ext hc ht)

/-- The unique empty `CompSBT` of size `0`. -/
def empty : CompSBT 0 := ⟨⟨[], by simp, rfl⟩, fun i ↦ Fin.elim0 i⟩
@[simp] theorem empty_comp_blocks : (empty).comp.blocks = [] := by rfl
theorem empty_toCompWBT : (empty).toCompWBT = CompWBT.empty :=
  CompWBT.ext (Composition.ext rfl) fun i ↦ absurd i.2 (Nat.not_lt_zero _)
instance instUniqueZero : Unique (CompSBT 0) where
  default := empty
  uniq T := toCompWBT_injective 0 ((Unique.uniq CompWBT.instUniqueZero T.toCompWBT).trans
    (Unique.uniq CompWBT.instUniqueZero empty.toCompWBT).symm)

/-- Number of component tableaux `ℓ(T)` (length of `T.comp`). -/
def length {m : ℕ} (T : CompSBT m) : ℕ := T.comp.length
theorem length_def {m : ℕ} (T : CompSBT m) : T.length = T.comp.length := by rfl
theorem length_apply {m : ℕ} (T : CompSBT m) : T.length = T.comp.length := by rfl
theorem toCompWBT_length {m : ℕ} (T : CompSBT m) : T.toCompWBT.length = T.length := by
  rw [CompWBT.length_def, length_def, toCompWBT_comp]
theorem length_eq_zero_iff {m : ℕ} (T : CompSBT m) : T.length = 0 ↔ m = 0 := T.comp.length_eq_zero

/-- Total number of bars `B(T) = ∑_i ℓ(T_i)` across all component SBTs. -/
def totalBars {m : ℕ} (T : CompSBT m) : ℕ := T.toCompWBT.totalBars
theorem totalBars_def {m : ℕ} (T : CompSBT m) :
    T.totalBars = ∑ i : Fin T.comp.length, (T.tabs i).numRows := by
  rw [totalBars, CompWBT.totalBars_def]
  let e := (Fin.castOrderIso (congrArg Composition.length T.toCompWBT_comp)).toEquiv
  exact Finset.sum_equiv e (fun _ ↦ by simp) fun i _ ↦ by
    rw [WBT.numRows_apply, SBT.numRows_apply, T.toCompWBT_tabs_bars (i := i) (j := e i) rfl]
theorem toCompWBT_totalBars {m : ℕ} (T : CompSBT m) :
    T.toCompWBT.totalBars = T.totalBars := by rfl
@[simp] theorem totalBars_empty : (empty).totalBars = 0 := by
  rw [← toCompWBT_totalBars, empty_toCompWBT, CompWBT.totalBars_empty]

/-- Sign `psgn(T) = (-1)^{B(T)}` of a `CompSBT m`. -/
def psgn (R : Type*) [CommRing R] {m : ℕ} (T : CompSBT m) : R := (-1 : R) ^ T.totalBars
theorem psgn_def (R : Type*) [CommRing R] {m : ℕ} (T : CompSBT m) :
    T.psgn R = (-1 : R) ^ T.totalBars := by rfl
@[simp] theorem psgn_empty (R : Type*) [CommRing R] : (empty).psgn R = 1 := by simp [psgn]
theorem psgn_eq_prod_sgn (R : Type*) [CommRing R] {m : ℕ} (T : CompSBT m) :
    T.psgn R = ∏ i : Fin T.comp.length, (T.tabs i).sgn R := by
  rw [psgn_def, totalBars_def, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [SBT.numRows_apply, ← SBT.sgn_def]

/-- All bars of `T` listed in scanning order. -/
def scanBars {m : ℕ} (T : CompSBT m) : List Bar := T.toCompWBT.scanBars
theorem scanBars_def {m : ℕ} (T : CompSBT m) : T.scanBars = T.toCompWBT.scanBars := by rfl
theorem toCompWBT_scanBars {m : ℕ} (T : CompSBT m) : T.toCompWBT.scanBars = T.scanBars := by rfl
@[simp] theorem scanBars_length {m : ℕ} (T : CompSBT m) : T.scanBars.length = T.totalBars := by
  rw [← toCompWBT_scanBars, CompWBT.scanBars_length, toCompWBT_totalBars]

/-- Monomial exponent vector `x_T` of a `CompSBT m`. -/
noncomputable def monom {m : ℕ} (T : CompSBT m) : MonoExp := T.toCompWBT.monom
theorem monom_def {m : ℕ} (T : CompSBT m) :
    T.monom = ∑ i : Fin T.comp.length, (T.tabs i).monom := by
  rw [monom, CompWBT.monom_def]; exact Finset.sum_congr rfl fun i _ ↦ SBT.monom_toWBT (T.tabs i)
theorem toCompWBT_monom {m : ℕ} (T : CompSBT m) : T.toCompWBT.monom = T.monom := by rfl
@[simp] theorem monom_empty : (empty).monom = 0 := by
  rw [← toCompWBT_monom, empty_toCompWBT, CompWBT.monom_empty]
theorem monom_eq_scanBars {m : ℕ} (T : CompSBT m) :
    T.monom = (T.scanBars.map Bar.monom).sum := T.toCompWBT.monom_eq_scanBars
@[simp] theorem monoDeg_monom {m : ℕ} (T : CompSBT m) : monoDeg T.monom = m :=
  T.toCompWBT.monoDeg_monom

theorem tabs_bars_nonempty {m : ℕ} (T : CompSBT m) (i : Fin T.comp.length) :
    (T.tabs i).toWBT.bars ≠ [] :=
  (T.tabs i).toWBT.bars_nonempty_of_pos (T.comp.blocks_pos' i.1 i.2)
theorem tabs_numRows_pos {m : ℕ} (T : CompSBT m) (i : Fin T.comp.length) :
    0 < (T.tabs i).numRows := by
  rw [SBT.numRows_apply, List.length_pos_iff_ne_nil]; exact T.tabs_bars_nonempty i

/-- List of bar lists of the component SBTs of `T`. -/
def toGroups {m : ℕ} (T : CompSBT m) : List (List Bar) := T.toCompWBT.toGroups
theorem toGroups_def {m : ℕ} (T : CompSBT m) : T.toGroups = T.toCompWBT.toGroups := by rfl
theorem toCompWBT_toGroups {m : ℕ} (T : CompSBT m) : T.toCompWBT.toGroups = T.toGroups := by rfl
@[simp] theorem toGroups_length {m : ℕ} (T : CompSBT m) : T.toGroups.length = T.comp.length := by
  rw [toGroups, CompWBT.toGroups_length, toCompWBT_comp]
@[simp] theorem toGroups_flatten {m : ℕ} (T : CompSBT m) : T.toGroups.flatten = T.scanBars := by
  rw [toGroups, CompWBT.toGroups_flatten, toCompWBT_scanBars]
theorem toGroups_ne_nil {m : ℕ} (T : CompSBT m) {g : List Bar} (hg : g ∈ T.toGroups) : g ≠ [] :=
  T.toCompWBT.toGroups_ne_nil hg
theorem toGroups_sorted {m : ℕ} (T : CompSBT m) {g : List Bar} (hg : g ∈ T.toGroups) :
    g.Pairwise (· < ·) := by
  rw [toGroups, CompWBT.toGroups_def, List.mem_map] at hg; rcases hg with ⟨i, _, rfl⟩
  let j : Fin T.comp.length := ⟨i.1, by rw [← T.toCompWBT_comp]; exact i.2⟩
  rw [T.toCompWBT_tabs_bars (i := i) (j := j) rfl]
  exact (WBT.isStrict_iff _).mp (T.tabs j).strict
theorem toGroups_sum_len {m : ℕ} (T : CompSBT m) :
    (T.toGroups.flatten.map Bar.lenNat).sum = m := T.toCompWBT.toGroups_sum_len
theorem ext_toGroups {m : ℕ} {T₁ T₂ : CompSBT m} (h : T₁.toGroups = T₂.toGroups) : T₁ = T₂ :=
  toCompWBT_injective m (CompWBT.ext_toGroups h)

/-- Reconstruct a `CompSBT m` from a list of nonempty strictly sorted bar lists of total
length `m`. -/
def ofGroups (m : ℕ) (gs : List (List Bar)) (hne : ∀ g ∈ gs, g ≠ [])
    (hsorted : ∀ g ∈ gs, g.Pairwise (· < ·)) (hsum : (gs.flatten.map Bar.lenNat).sum = m) :
    CompSBT m :=
  let W := CompWBT.ofGroups m gs hne (fun g hg ↦ (hsorted g hg).imp le_of_lt) hsum
  ⟨W.comp, fun i ↦ ⟨W.tabs i, by
    have hi : i.1 < gs.length := by simpa [W, Composition.length] using i.2
    have hW : (W.tabs i).bars = gs[i.1]'hi := by simp [W, CompWBT.ofGroups]
    exact (WBT.isStrict_iff _).mpr (by rw [hW]; exact hsorted _ (List.getElem_mem hi))⟩⟩

@[simp] theorem ofGroups_toCompWBT (m : ℕ) (gs : List (List Bar)) (hne : ∀ g ∈ gs, g ≠ [])
    (hsorted : ∀ g ∈ gs, g.Pairwise (· < ·)) (hsum : (gs.flatten.map Bar.lenNat).sum = m) :
    (ofGroups m gs hne hsorted hsum).toCompWBT =
      CompWBT.ofGroups m gs hne (fun g hg ↦ (hsorted g hg).imp le_of_lt) hsum :=
  CompWBT.ext rfl fun _ ↦ rfl
@[simp] theorem ofGroups_comp_blocks (m : ℕ) (gs : List (List Bar)) (hne : ∀ g ∈ gs, g ≠ [])
    (hsorted : ∀ g ∈ gs, g.Pairwise (· < ·)) (hsum : (gs.flatten.map Bar.lenNat).sum = m) :
    (ofGroups m gs hne hsorted hsum).comp.blocks = gs.map fun g ↦ (g.map Bar.lenNat).sum := by
  rw [← toCompWBT_comp, ofGroups_toCompWBT, CompWBT.ofGroups_comp_blocks]
@[simp] theorem toGroups_ofGroups (m : ℕ) (gs : List (List Bar)) (hne : ∀ g ∈ gs, g ≠ [])
    (hsorted : ∀ g ∈ gs, g.Pairwise (· < ·)) (hsum : (gs.flatten.map Bar.lenNat).sum = m) :
    (ofGroups m gs hne hsorted hsum).toGroups = gs := by
  rw [toGroups, ofGroups_toCompWBT, CompWBT.toGroups_ofGroups]
@[simp] theorem ofGroups_toGroups {m : ℕ} (T : CompSBT m) :
    ofGroups m T.toGroups (fun _ h ↦ T.toGroups_ne_nil h) (fun _ h ↦ T.toGroups_sorted h)
      T.toGroups_sum_len = T := ext_toGroups (toGroups_ofGroups _ T.toGroups _ _ _)
@[simp] theorem ofGroups_scanBars (m : ℕ) (gs : List (List Bar)) (hne : ∀ g ∈ gs, g ≠ [])
    (hsorted : ∀ g ∈ gs, g.Pairwise (· < ·)) (hsum : (gs.flatten.map Bar.lenNat).sum = m) :
    (ofGroups m gs hne hsorted hsum).scanBars = gs.flatten := by
  rw [← toGroups_flatten, toGroups_ofGroups]

/-- Build a `CompSBT m` of single-bar tableaux from a list of bars of total length `m`. -/
def ofSingleBars (m : ℕ) (bs : List Bar) (hsum : (bs.map Bar.lenNat).sum = m) : CompSBT m :=
  ofGroups m (bs.map fun b ↦ [b])
    (fun _ hg ↦ by
      rw [List.mem_map] at hg; rcases hg with ⟨_, _, rfl⟩; exact List.cons_ne_nil _ _)
    (fun _ hg ↦ by
      rw [List.mem_map] at hg; rcases hg with ⟨_, _, rfl⟩; exact List.pairwise_singleton _ _)
    (by rw [flatten_map_singleton]; exact hsum)
@[simp] theorem ofSingleBars_toCompWBT (m : ℕ) (bs : List Bar)
    (hsum : (bs.map Bar.lenNat).sum = m) :
    (ofSingleBars m bs hsum).toCompWBT = CompWBT.ofSingleBars m bs hsum := by
  rw [ofSingleBars, ofGroups_toCompWBT]; rfl
@[simp] theorem ofSingleBars_toGroups (m : ℕ) (bs : List Bar)
    (hsum : (bs.map Bar.lenNat).sum = m) :
    (ofSingleBars m bs hsum).toGroups = bs.map fun b ↦ [b] := by
  rw [ofSingleBars, toGroups_ofGroups]
@[simp] theorem ofSingleBars_scanBars (m : ℕ) (bs : List Bar)
    (hsum : (bs.map Bar.lenNat).sum = m) :
    (ofSingleBars m bs hsum).scanBars = bs := by
  rw [ofSingleBars, ofGroups_scanBars, flatten_map_singleton]
@[simp] theorem ofSingleBars_comp_blocks (m : ℕ) (bs : List Bar)
    (hsum : (bs.map Bar.lenNat).sum = m) :
    (ofSingleBars m bs hsum).comp.blocks = bs.map Bar.lenNat := by
  rw [ofSingleBars, ofGroups_comp_blocks, List.map_map]; simp [Function.comp_def]
theorem ofSingleBars_length (m : ℕ) (bs : List Bar) (hsum : (bs.map Bar.lenNat).sum = m) :
    (ofSingleBars m bs hsum).length = bs.length := by
  rw [← toCompWBT_length, ofSingleBars_toCompWBT, CompWBT.ofSingleBars_length]
theorem ofSingleBars_totalBars (m : ℕ) (bs : List Bar) (hsum : (bs.map Bar.lenNat).sum = m) :
    (ofSingleBars m bs hsum).totalBars = bs.length := by
  rw [← toCompWBT_totalBars, ofSingleBars_toCompWBT, CompWBT.ofSingleBars_totalBars]
theorem ofSingleBars_monom (m : ℕ) (bs : List Bar) (hsum : (bs.map Bar.lenNat).sum = m) :
    (ofSingleBars m bs hsum).monom = (bs.map Bar.monom).sum := by
  rw [← toCompWBT_monom, ofSingleBars_toCompWBT, CompWBT.ofSingleBars_monom]
theorem ofSingleBars_psgn (R : Type*) [CommRing R] (m : ℕ) (bs : List Bar)
    (hsum : (bs.map Bar.lenNat).sum = m) :
    (ofSingleBars m bs hsum).psgn R = (-1 : R) ^ bs.length := by
  rw [psgn_def, ofSingleBars_totalBars]

/-- Equivalence between `CompSBT m` and `(δ : {δ : PolyComp m // δ.IsSquarefree}) × PSBT δ.1`
via `PolyComp.squarefreeEquiv m`. -/
def psbtEquiv (m : ℕ) : CompSBT m ≃ Σ δ : {δ : PolyComp m // δ.IsSquarefree}, PSBT δ.1 where
  toFun T :=
    ⟨PolyComp.squarefreeEquiv m T.comp,
      ⟨fun i ↦ (T.tabs ⟨i.1, by rw [← sqfEquiv_blocks_length T.comp]; exact i.2⟩).cast
        (sqfEquiv_blocks_deg T.comp i.2 _).symm⟩⟩
  invFun p :=
    ⟨(PolyComp.squarefreeEquiv m).symm p.1,
      fun i ↦ (p.2 ⟨i.1, by rw [← sqfEquiv_symm_length p.1]; exact i.2⟩).cast
        (sqfEquiv_symm_blocks_getElem p.1 i.2 _).symm⟩
  left_inv T := ext ((PolyComp.squarefreeEquiv m).left_inv T.comp) fun _ ↦ by
    simp [SBT.cast_toWBT, WBT.cast_bars]
  right_inv p := Sigma.ext ((PolyComp.squarefreeEquiv m).right_inv p.1)
    (psbt_heq ((PolyComp.squarefreeEquiv m).right_inv p.1) _ _ fun _ ↦ by
      simp [SBT.cast_toWBT, WBT.cast_bars])

theorem psbtEquiv_fst (m : ℕ) (T : CompSBT m) :
    (psbtEquiv m T).1 = PolyComp.squarefreeEquiv m T.comp := by rfl
theorem psbtEquiv_symm_comp (m : ℕ) (p : Σ δ : {δ : PolyComp m // δ.IsSquarefree}, PSBT δ.1) :
    ((psbtEquiv m).symm p).comp = (PolyComp.squarefreeEquiv m).symm p.1 := by rfl
@[simp] theorem psbtEquiv_length (m : ℕ) (T : CompSBT m) :
    (psbtEquiv m T).1.1.length = T.length := by
  rw [psbtEquiv_fst, PolyComp.length_def, sqfEquiv_blocks_length T.comp, length_def]
@[simp] theorem psbtEquiv_totalBars (m : ℕ) (T : CompSBT m) :
    (psbtEquiv m T).2.totalBars = T.totalBars := by
  rw [PSBT.totalBars_def, totalBars_def]
  refine Finset.sum_equiv (Fin.castOrderIso (sqfEquiv_blocks_length T.comp)).toEquiv
    (fun _ ↦ by simp) fun i _ ↦ ?_
  simp only [psbtEquiv, Equiv.coe_fn_mk, SBT.numRows_apply, SBT.cast_toWBT, WBT.cast_bars]
  congr 2
@[simp] theorem psbtEquiv_psgn (R : Type*) [CommRing R] (m : ℕ) (T : CompSBT m) :
    (psbtEquiv m T).2.psgn R = T.psgn R := by rw [PSBT.psgn_def, psgn_def, psbtEquiv_totalBars]
@[simp] theorem psbtEquiv_monom (m : ℕ) (T : CompSBT m) :
    (psbtEquiv m T).2.monom = T.monom := by
  rw [PSBT.monom_def, monom_def]
  refine Finset.sum_equiv (Fin.castOrderIso (sqfEquiv_blocks_length T.comp)).toEquiv
    (fun _ ↦ by simp) fun i _ ↦ ?_
  have hm := (PolyComp.squarefreeEquiv m T.comp).2 _
    (List.getElem_mem (by rw [← psbtEquiv_fst m T]; exact i.2))
  simp only [psbtEquiv, Equiv.coe_fn_mk, SBT.monom_cast]
  rw [hm, PNat.val_ofNat, one_smul]; congr 2
@[simp] theorem psbtEquiv_symm_length (m : ℕ)
    (p : Σ δ : {δ : PolyComp m // δ.IsSquarefree}, PSBT δ.1) :
    ((psbtEquiv m).symm p).length = p.1.1.length := by
  rw [← psbtEquiv_length, (psbtEquiv m).apply_symm_apply]
@[simp] theorem psbtEquiv_symm_totalBars (m : ℕ)
    (p : Σ δ : {δ : PolyComp m // δ.IsSquarefree}, PSBT δ.1) :
    ((psbtEquiv m).symm p).totalBars = p.2.totalBars := by
  rw [← psbtEquiv_totalBars, (psbtEquiv m).apply_symm_apply]
@[simp] theorem psbtEquiv_symm_psgn (R : Type*) [CommRing R] (m : ℕ)
    (p : Σ δ : {δ : PolyComp m // δ.IsSquarefree}, PSBT δ.1) :
    ((psbtEquiv m).symm p).psgn R = p.2.psgn R := by
  rw [psgn_def, psbtEquiv_symm_totalBars, PSBT.psgn_def]
@[simp] theorem psbtEquiv_symm_monom (m : ℕ)
    (p : Σ δ : {δ : PolyComp m // δ.IsSquarefree}, PSBT δ.1) :
    ((psbtEquiv m).symm p).monom = p.2.monom := by
  rw [← psbtEquiv_monom, (psbtEquiv m).apply_symm_apply]

end CompSBT

/-- Finite fiber of `CompSBT m` having monomial exponent vector `e`. -/
noncomputable def compSbtFiber (m : ℕ) (e : MonoExp) : Finset (CompSBT m) :=
  ((Finset.univ : Finset {δ : PolyComp m // δ.IsSquarefree}).sigma fun δ ↦ psbtFiber δ.1 e).map
    (CompSBT.psbtEquiv m).symm.toEmbedding
@[simp] theorem mem_compSbtFiber_iff {m : ℕ} {T : CompSBT m} {e : MonoExp} :
    T ∈ compSbtFiber m e ↔ T.monom = e := by
  unfold compSbtFiber; rw [Finset.mem_map_equiv, Equiv.symm_symm, Finset.mem_sigma]
  simp only [Finset.mem_univ, mem_psbtFiber_iff, true_and, CompSBT.psbtEquiv_monom]

theorem coeff_sum_squarefree_evalComp_EGen (R : Type*) [CommRing R] (m : ℕ) (e : MonoExp) :
    (∑ δ : {δ : PolyComp m // δ.IsSquarefree},
        (-1 : R) ^ δ.1.length • evalComp (EGen R) δ.1).1.coeff e =
      ∑ T ∈ compSbtFiber m e, (-1 : R) ^ T.length * T.psgn R :=
  coeff_sum_sqf_evalComp_aux (EGen R) psbtFiber (CompSBT.psbtEquiv m) (compSbtFiber m)
    (fun _ ↦ rfl) (fun _ T ↦ T.psgn R) (fun T ↦ (-1 : R) ^ T.length * T.psgn R)
    (fun _ _ ↦ by rw [CompSBT.psbtEquiv_symm_length, CompSBT.psbtEquiv_symm_psgn])
    (fun _ _ ↦ coeff_evalComp_EGen_eq_sum_psbtFiber _ _) e

theorem coeff_sum_squarefree_evalComp_EPlusGen (R : Type*) [CommRing R] (m : ℕ) (e : MonoExp) :
    (∑ δ : {δ : PolyComp m // δ.IsSquarefree},
        (-1 : R) ^ δ.1.length • evalComp (EPlusGen R) δ.1).1.coeff e =
      ∑ T ∈ compSbtFiber m e, (-1 : R) ^ T.length :=
  coeff_sum_sqf_evalComp_aux (EPlusGen R) psbtFiber (CompSBT.psbtEquiv m) (compSbtFiber m)
    (fun _ ↦ rfl) (fun _ _ ↦ (1 : R)) (fun T ↦ (-1 : R) ^ T.length)
    (fun _ _ ↦ by rw [mul_one, CompSBT.psbtEquiv_symm_length])
    (fun _ _ ↦ coeff_evalComp_EPlusGen_eq_sum_psbtFiber _ _) e

/-! ### Weak Stack-or-Slash Involution (`weakStackOrSlash`) -/

/-- Weak stack-or-slash involution on `CompWBT m`: finds the first adjacent pair `(B, B')`
in scanning order satisfying `B ≤ B'` (`B'.len < B.len ∨ (B.len = B'.len ∧ B.label ≤ B'.label)`),
splitting the tableau after `B` if they lie in the same `WBT` or merging them if they lie in
consecutive `WBT`s. -/
def weakStackOrSlash {m : ℕ} (T : CompWBT m) : CompWBT m :=
  let hinv := stackSlashGroups_invariant (· ≤ ·) (fun h₁ h₂ ↦ le_trans h₁ h₂) T.toGroups
    (fun _ h ↦ T.toGroups_ne_nil h) (fun _ h ↦ T.toGroups_sorted h)
  CompWBT.ofGroups m (stackSlashGroups (· ≤ ·) T.toGroups) hinv.1 hinv.2
    ((congrArg (fun l ↦ (l.map Bar.lenNat).sum)
      (stackSlashGroups_flatten (· ≤ ·) T.toGroups)).trans T.toGroups_sum_len)

private theorem weakStackOrSlash_toGroups {m : ℕ} (T : CompWBT m) :
    (weakStackOrSlash T).toGroups = stackSlashGroups (· ≤ ·) T.toGroups := by
  rw [weakStackOrSlash, CompWBT.toGroups_ofGroups]

@[simp] theorem weakStackOrSlash_involutive {m : ℕ} (T : CompWBT m) :
    weakStackOrSlash (weakStackOrSlash T) = T := by
  apply CompWBT.ext_toGroups; rw [weakStackOrSlash_toGroups, weakStackOrSlash_toGroups]
  exact stackSlashGroups_involutive (· ≤ ·) T.toGroups
    (fun _ h ↦ T.toGroups_ne_nil h) (fun _ h ↦ T.toGroups_sorted h)
@[simp] theorem weakStackOrSlash_scanBars {m : ℕ} (T : CompWBT m) :
    (weakStackOrSlash T).scanBars = T.scanBars := by
  rw [← CompWBT.toGroups_flatten, weakStackOrSlash_toGroups,
    stackSlashGroups_flatten, CompWBT.toGroups_flatten]
@[simp] theorem weakStackOrSlash_monom {m : ℕ} (T : CompWBT m) :
    (weakStackOrSlash T).monom = T.monom := by
  rw [CompWBT.monom_eq_scanBars, weakStackOrSlash_scanBars, ← CompWBT.monom_eq_scanBars]
@[simp] theorem weakStackOrSlash_totalBars {m : ℕ} (T : CompWBT m) :
    (weakStackOrSlash T).totalBars = T.totalBars := by
  rw [← CompWBT.scanBars_length, weakStackOrSlash_scanBars, CompWBT.scanBars_length]
@[simp] theorem weakStackOrSlash_zero (T : CompWBT 0) : weakStackOrSlash T = T :=
  Subsingleton.elim (weakStackOrSlash T) T

theorem weakStackOrSlash_length_ne {m : ℕ} {T : CompWBT m} (h : weakStackOrSlash T ≠ T) :
    (weakStackOrSlash T).length = T.length + 1 ∨
      T.length = (weakStackOrSlash T).length + 1 := by
  rcases stackSlashGroups_length (· ≤ ·) T.toGroups (fun _ hg ↦ T.toGroups_ne_nil hg) with
    heq | hlen | hlen
  · exact absurd (CompWBT.ext_toGroups ((weakStackOrSlash_toGroups T).trans heq)) h
  · exact Or.inl (by rwa [CompWBT.length_apply, CompWBT.length_apply,
      ← CompWBT.toGroups_length (weakStackOrSlash T), ← CompWBT.toGroups_length T,
      weakStackOrSlash_toGroups])
  · exact Or.inr (by rwa [CompWBT.length_apply, CompWBT.length_apply,
      ← CompWBT.toGroups_length (weakStackOrSlash T), ← CompWBT.toGroups_length T,
      weakStackOrSlash_toGroups])

theorem weakStackOrSlash_neg_pow_length (R : Type*) [CommRing R] {m : ℕ} {T : CompWBT m}
    (h : weakStackOrSlash T ≠ T) :
    (-1 : R) ^ (weakStackOrSlash T).length = - (-1 : R) ^ T.length := by
  rcases weakStackOrSlash_length_ne h with h1 | h2
  exacts [by rw [h1, neg_one_pow_succ_eq], by rw [h2, neg_one_pow_succ_eq, neg_neg]]

theorem weakStackOrSlash_fixed_iff {m : ℕ} (T : CompWBT m) :
    weakStackOrSlash T = T ↔ (∀ i : Fin T.comp.length, (T.tabs i).numRows = 1) ∧
      T.scanBars.Pairwise (fun a b ↦ b < a) := by
  have hgs : weakStackOrSlash T = T ↔ stackSlashGroups (· ≤ ·) T.toGroups = T.toGroups :=
    ⟨fun h ↦ by rw [← weakStackOrSlash_toGroups, h],
     fun h ↦ CompWBT.ext_toGroups ((weakStackOrSlash_toGroups T).trans h)⟩
  rw [hgs, stackSlashGroups_fixed_iff (· ≤ ·)
    (fun h₁ h₂ ↦ not_le.mpr (lt_trans (not_le.mp h₂) (not_le.mp h₁)))
    T.toGroups (fun _ h ↦ T.toGroups_ne_nil h), CompWBT.toGroups_flatten]
  simp only [CompWBT.toGroups_def, List.mem_map, List.mem_finRange, true_and,
    forall_exists_index, forall_apply_eq_imp_iff, WBT.numRows_apply, not_le]

theorem weakStackOrSlash_fixed_reverse_iff {m : ℕ} (T : CompWBT m) :
    weakStackOrSlash T = T ↔ (∀ i : Fin T.comp.length, (T.tabs i).numRows = 1) ∧
      T.scanBars.reverse.Pairwise (· < ·) := by
  rw [weakStackOrSlash_fixed_iff T, List.pairwise_reverse]

theorem weakStackOrSlash_fixed_length_eq_totalBars {m : ℕ} {T : CompWBT m}
    (h : weakStackOrSlash T = T) : T.length = T.totalBars := by
  have h1 := ((weakStackOrSlash_fixed_iff T).mp h).1
  rw [CompWBT.totalBars_def, Finset.sum_congr rfl fun i _ ↦ h1 i,
    Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one, CompWBT.length_apply]

theorem weakStackOrSlash_ofSingleBars_iff (m : ℕ) (bs : List Bar)
    (hsum : (bs.map Bar.lenNat).sum = m) :
    weakStackOrSlash (CompWBT.ofSingleBars m bs hsum) = CompWBT.ofSingleBars m bs hsum ↔
      bs.Pairwise (fun a b ↦ b < a) := by
  rw [weakStackOrSlash_fixed_iff, CompWBT.ofSingleBars_scanBars, and_iff_right_iff_imp]
  intro _ i; let T := CompWBT.ofSingleBars m bs hsum
  have hgi : (T.tabs i).bars = T.toGroups[i.1]'(by rw [CompWBT.toGroups_length]; exact i.2) := by
    simp only [CompWBT.toGroups_def, List.getElem_map]; exact CompWBT.tabs_bars_congr T (by simp)
  rw [WBT.numRows_apply, hgi]
  have hg' : T.toGroups[i.1]'(by rw [CompWBT.toGroups_length]; exact i.2) =
      [bs[i.1]'(by simpa [T, Composition.length] using i.2)] := by simp [T]
  rw [hg']; rfl

/-- Bijection between fixed points of `weakStackOrSlash` on `CompWBT m` and `SBT m`,
given by reading single-bar tableaux from right to left (`scanBars.reverse`). -/
def weakStackOrSlashFixedEquiv (m : ℕ) :
    {T : CompWBT m // weakStackOrSlash T = T} ≃ SBT m where
  toFun T :=
    let bs := T.1.scanBars.reverse
    have hlt : bs.Pairwise (· < ·) := ((weakStackOrSlash_fixed_reverse_iff T.1).mp T.2).2
    ⟨⟨bs, hlt.imp le_of_lt, ((List.reverse_perm T.1.scanBars).map Bar.lenNat).sum_eq.trans
      (by rw [← CompWBT.toGroups_flatten]; exact T.1.toGroups_sum_len)⟩,
      by rw [WBT.isStrict_iff]; exact hlt⟩
  invFun S :=
    let bs := S.toWBT.bars.reverse
    have hsum : (bs.map Bar.lenNat).sum = m :=
      ((List.reverse_perm S.toWBT.bars).map Bar.lenNat).sum_eq.trans S.toWBT.sum_len
    ⟨CompWBT.ofSingleBars m bs hsum, (weakStackOrSlash_ofSingleBars_iff m bs hsum).mpr
      (List.pairwise_reverse.mpr (by simpa [bs] using (WBT.isStrict_iff S.toWBT).mp S.strict))⟩
  left_inv T := Subtype.ext <| CompWBT.ext_toGroups <| by
    simp only [CompWBT.ofSingleBars_toGroups, List.reverse_reverse]
    exact eq_map_singleton_flatten T.1.toGroups fun g hg ↦ by
      rw [CompWBT.toGroups_def, List.mem_map] at hg; rcases hg with ⟨i, _, rfl⟩
      rw [← WBT.numRows_apply]; exact ((weakStackOrSlash_fixed_iff T.1).mp T.2).1 i
  right_inv S := SBT.ext (WBT.ext (by simp))

@[simp] theorem weakStackOrSlashFixedEquiv_bars (m : ℕ)
    (T : {T : CompWBT m // weakStackOrSlash T = T}) :
    (weakStackOrSlashFixedEquiv m T).toWBT.bars = T.1.scanBars.reverse := by rfl
@[simp] theorem weakStackOrSlashFixedEquiv_monom (m : ℕ)
    (T : {T : CompWBT m // weakStackOrSlash T = T}) :
    (weakStackOrSlashFixedEquiv m T).monom = T.1.monom := by
  rw [SBT.monom_def, WBT.monom_def, weakStackOrSlashFixedEquiv_bars, CompWBT.monom_eq_scanBars]
  exact ((List.reverse_perm T.1.scanBars).map Bar.monom).sum_eq
theorem weakStackOrSlashFixedEquiv_numRows (m : ℕ)
    (T : {T : CompWBT m // weakStackOrSlash T = T}) :
    (weakStackOrSlashFixedEquiv m T).numRows = T.1.totalBars := by
  simp [weakStackOrSlashFixedEquiv]
theorem weakStackOrSlashFixedEquiv_length_eq_numRows (m : ℕ)
    (T : {T : CompWBT m // weakStackOrSlash T = T}) :
    (weakStackOrSlashFixedEquiv m T).numRows = T.1.length := by
  rw [weakStackOrSlashFixedEquiv_numRows, weakStackOrSlash_fixed_length_eq_totalBars T.2]
theorem weakStackOrSlashFixedEquiv_sgn (R : Type*) [CommRing R] (m : ℕ)
    (T : {T : CompWBT m // weakStackOrSlash T = T}) :
    (weakStackOrSlashFixedEquiv m T).sgn R = (-1 : R) ^ T.1.length := by
  rw [SBT.sgn_def, ← SBT.numRows_apply, weakStackOrSlashFixedEquiv_length_eq_numRows]
@[simp] theorem weakStackOrSlashFixedEquiv_symm_scanBars (m : ℕ) (S : SBT m) :
    ((weakStackOrSlashFixedEquiv m).symm S).1.scanBars = S.toWBT.bars.reverse :=
  CompWBT.ofSingleBars_scanBars m S.toWBT.bars.reverse
    (((List.reverse_perm S.toWBT.bars).map Bar.lenNat).sum_eq.trans S.toWBT.sum_len)
@[simp] theorem weakStackOrSlashFixedEquiv_symm_monom (m : ℕ) (S : SBT m) :
    ((weakStackOrSlashFixedEquiv m).symm S).1.monom = S.monom := by
  rw [← weakStackOrSlashFixedEquiv_monom, (weakStackOrSlashFixedEquiv m).apply_symm_apply S]
@[simp] theorem weakStackOrSlashFixedEquiv_symm_length (m : ℕ) (S : SBT m) :
    ((weakStackOrSlashFixedEquiv m).symm S).1.length = S.numRows := by
  rw [← weakStackOrSlashFixedEquiv_length_eq_numRows,
    (weakStackOrSlashFixedEquiv m).apply_symm_apply S]
@[simp] theorem weakStackOrSlashFixedEquiv_symm_totalBars (m : ℕ) (S : SBT m) :
    ((weakStackOrSlashFixedEquiv m).symm S).1.totalBars = S.numRows := by
  rw [← weakStackOrSlashFixedEquiv_numRows, (weakStackOrSlashFixedEquiv m).apply_symm_apply S]

/-! ### Strict Stack-or-Slash Involution (`strictStackOrSlash`) -/

/-- Strict stack-or-slash involution on `CompSBT m`: finds the first adjacent pair `(B, B')`
in scanning order satisfying `B < B'` (`B'.len < B.len ∨ (B.len = B'.len ∧ B.label < B'.label)`),
splitting the tableau after `B` if they lie in the same `SBT` or merging them if they lie in
consecutive `SBT`s. -/
def strictStackOrSlash {m : ℕ} (T : CompSBT m) : CompSBT m :=
  let hinv := stackSlashGroups_invariant (· < ·) (fun h₁ h₂ ↦ lt_trans h₁ h₂) T.toGroups
    (fun _ h ↦ T.toGroups_ne_nil h) (fun _ h ↦ T.toGroups_sorted h)
  CompSBT.ofGroups m (stackSlashGroups (· < ·) T.toGroups) hinv.1 hinv.2
    ((congrArg (fun l ↦ (l.map Bar.lenNat).sum)
      (stackSlashGroups_flatten (· < ·) T.toGroups)).trans T.toGroups_sum_len)

private theorem strictStackOrSlash_toGroups {m : ℕ} (T : CompSBT m) :
    (strictStackOrSlash T).toGroups = stackSlashGroups (· < ·) T.toGroups := by
  rw [strictStackOrSlash, CompSBT.toGroups_ofGroups]

@[simp] theorem strictStackOrSlash_involutive {m : ℕ} (T : CompSBT m) :
    strictStackOrSlash (strictStackOrSlash T) = T := by
  apply CompSBT.ext_toGroups; rw [strictStackOrSlash_toGroups, strictStackOrSlash_toGroups]
  exact stackSlashGroups_involutive (· < ·) T.toGroups
    (fun _ h ↦ T.toGroups_ne_nil h) (fun _ h ↦ T.toGroups_sorted h)
@[simp] theorem strictStackOrSlash_scanBars {m : ℕ} (T : CompSBT m) :
    (strictStackOrSlash T).scanBars = T.scanBars := by
  rw [← CompSBT.toGroups_flatten, strictStackOrSlash_toGroups,
    stackSlashGroups_flatten, CompSBT.toGroups_flatten]
@[simp] theorem strictStackOrSlash_monom {m : ℕ} (T : CompSBT m) :
    (strictStackOrSlash T).monom = T.monom := by
  rw [CompSBT.monom_eq_scanBars, strictStackOrSlash_scanBars, ← CompSBT.monom_eq_scanBars]
@[simp] theorem strictStackOrSlash_totalBars {m : ℕ} (T : CompSBT m) :
    (strictStackOrSlash T).totalBars = T.totalBars := by
  rw [← CompSBT.scanBars_length, strictStackOrSlash_scanBars, CompSBT.scanBars_length]
@[simp] theorem strictStackOrSlash_psgn (R : Type*) [CommRing R] {m : ℕ} (T : CompSBT m) :
    (strictStackOrSlash T).psgn R = T.psgn R := by
  rw [CompSBT.psgn_def, CompSBT.psgn_def, strictStackOrSlash_totalBars]
@[simp] theorem strictStackOrSlash_zero (T : CompSBT 0) : strictStackOrSlash T = T :=
  Subsingleton.elim (strictStackOrSlash T) T

theorem strictStackOrSlash_length_ne {m : ℕ} {T : CompSBT m} (h : strictStackOrSlash T ≠ T) :
    (strictStackOrSlash T).length = T.length + 1 ∨
      T.length = (strictStackOrSlash T).length + 1 := by
  rcases stackSlashGroups_length (· < ·) T.toGroups (fun _ hg ↦ T.toGroups_ne_nil hg) with
    heq | hlen | hlen
  · exact absurd (CompSBT.ext_toGroups ((strictStackOrSlash_toGroups T).trans heq)) h
  · exact Or.inl (by rwa [CompSBT.length_apply, CompSBT.length_apply,
      ← CompSBT.toGroups_length (strictStackOrSlash T), ← CompSBT.toGroups_length T,
      strictStackOrSlash_toGroups])
  · exact Or.inr (by rwa [CompSBT.length_apply, CompSBT.length_apply,
      ← CompSBT.toGroups_length (strictStackOrSlash T), ← CompSBT.toGroups_length T,
      strictStackOrSlash_toGroups])

theorem strictStackOrSlash_neg_pow_length (R : Type*) [CommRing R] {m : ℕ} {T : CompSBT m}
    (h : strictStackOrSlash T ≠ T) :
    (-1 : R) ^ (strictStackOrSlash T).length = - (-1 : R) ^ T.length := by
  rcases strictStackOrSlash_length_ne h with h1 | h2
  exacts [by rw [h1, neg_one_pow_succ_eq], by rw [h2, neg_one_pow_succ_eq, neg_neg]]

theorem strictStackOrSlash_fixed_iff {m : ℕ} (T : CompSBT m) :
    strictStackOrSlash T = T ↔ (∀ i : Fin T.comp.length, (T.tabs i).numRows = 1) ∧
      T.scanBars.Pairwise (fun a b ↦ b ≤ a) := by
  have hgs : strictStackOrSlash T = T ↔ stackSlashGroups (· < ·) T.toGroups = T.toGroups :=
    ⟨fun h ↦ by rw [← strictStackOrSlash_toGroups, h],
     fun h ↦ CompSBT.ext_toGroups ((strictStackOrSlash_toGroups T).trans h)⟩
  rw [hgs, stackSlashGroups_fixed_iff (· < ·)
    (fun h₁ h₂ ↦ not_lt.mpr (le_trans (not_lt.mp h₂) (not_lt.mp h₁)))
    T.toGroups (fun _ h ↦ T.toGroups_ne_nil h), CompSBT.toGroups_flatten,
    CompSBT.toGroups_def, CompWBT.toGroups_def]
  simp only [List.mem_map, List.mem_finRange, true_and,
    forall_exists_index, forall_apply_eq_imp_iff, SBT.numRows_apply, not_lt]
  refine and_congr_left fun _ ↦ ?_
  have hlen : T.toCompWBT.comp.length = T.comp.length :=
    congrArg Composition.length T.toCompWBT_comp
  refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
  · let i' : Fin T.toCompWBT.comp.length := ⟨i.1, by rw [hlen]; exact i.2⟩
    rw [← T.toCompWBT_tabs_bars (i := i') (j := i) rfl]; exact h i'
  · let j : Fin T.comp.length := ⟨i.1, by rw [← hlen]; exact i.2⟩
    rw [T.toCompWBT_tabs_bars (i := i) (j := j) rfl]; exact h j

theorem strictStackOrSlash_fixed_reverse_iff {m : ℕ} (T : CompSBT m) :
    strictStackOrSlash T = T ↔ (∀ i : Fin T.comp.length, (T.tabs i).numRows = 1) ∧
      T.scanBars.reverse.Pairwise (· ≤ ·) := by
  rw [strictStackOrSlash_fixed_iff T, List.pairwise_reverse]

theorem strictStackOrSlash_fixed_length_eq_totalBars {m : ℕ} {T : CompSBT m}
    (h : strictStackOrSlash T = T) : T.length = T.totalBars := by
  have h1 := ((strictStackOrSlash_fixed_iff T).mp h).1
  rw [CompSBT.totalBars_def, Finset.sum_congr rfl fun i _ ↦ h1 i,
    Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one, CompSBT.length_apply]

theorem strictStackOrSlash_fixed_psgn_mul (R : Type*) [CommRing R] {m : ℕ} {T : CompSBT m}
    (h : strictStackOrSlash T = T) : (-1 : R) ^ T.length * T.psgn R = 1 := by
  rw [CompSBT.psgn_def, strictStackOrSlash_fixed_length_eq_totalBars h, ← mul_pow,
    neg_one_mul, neg_neg, one_pow]

theorem strictStackOrSlash_ofSingleBars_iff (m : ℕ) (bs : List Bar)
    (hsum : (bs.map Bar.lenNat).sum = m) :
    strictStackOrSlash (CompSBT.ofSingleBars m bs hsum) = CompSBT.ofSingleBars m bs hsum ↔
      bs.Pairwise (fun a b ↦ b ≤ a) := by
  rw [strictStackOrSlash_fixed_iff, CompSBT.ofSingleBars_scanBars, and_iff_right_iff_imp]
  intro _ i; let T := CompSBT.ofSingleBars m bs hsum
  have hgi : (T.tabs i).toWBT.bars =
      T.toGroups[i.1]'(by rw [CompSBT.toGroups_length]; exact i.2) := by
    let i' : Fin T.toCompWBT.comp.length := ⟨i.1, by rw [T.toCompWBT_comp]; exact i.2⟩
    rw [← T.toCompWBT_tabs_bars (i := i') (j := i) rfl]
    simp only [CompSBT.toGroups_def, CompWBT.toGroups_def, List.getElem_map]
    exact CompWBT.tabs_bars_congr T.toCompWBT (by dsimp only [i']; simp)
  rw [SBT.numRows_apply, hgi]
  have hg' : T.toGroups[i.1]'(by rw [CompSBT.toGroups_length]; exact i.2) =
      [bs[i.1]'(by simpa [T, Composition.length] using i.2)] := by simp [T]
  rw [hg']; rfl

/-- Bijection between fixed points of `strictStackOrSlash` on `CompSBT m` and `WBT m`,
given by reading single-bar tableaux from right to left (`scanBars.reverse`). -/
def strictStackOrSlashFixedEquiv (m : ℕ) :
    {T : CompSBT m // strictStackOrSlash T = T} ≃ WBT m where
  toFun T :=
    let bs := T.1.scanBars.reverse
    ⟨bs, ((strictStackOrSlash_fixed_reverse_iff T.1).mp T.2).2,
      ((List.reverse_perm T.1.scanBars).map Bar.lenNat).sum_eq.trans
        (by rw [← CompSBT.toGroups_flatten]; exact T.1.toGroups_sum_len)⟩
  invFun W :=
    let bs := W.bars.reverse
    have hsum : (bs.map Bar.lenNat).sum = m :=
      ((List.reverse_perm W.bars).map Bar.lenNat).sum_eq.trans W.sum_len
    ⟨CompSBT.ofSingleBars m bs hsum, (strictStackOrSlash_ofSingleBars_iff m bs hsum).mpr
      (List.pairwise_reverse.mpr (by simpa [bs] using W.sorted))⟩
  left_inv T := Subtype.ext <| CompSBT.ext_toGroups <| by
    simp only [CompSBT.ofSingleBars_toGroups, List.reverse_reverse]
    exact eq_map_singleton_flatten T.1.toGroups fun g hg ↦ by
      rw [CompSBT.toGroups_def, CompWBT.toGroups_def, List.mem_map] at hg
      rcases hg with ⟨i, _, rfl⟩
      let j : Fin T.1.comp.length := ⟨i.1, by rw [← T.1.toCompWBT_comp]; exact i.2⟩
      rw [T.1.toCompWBT_tabs_bars (i := i) (j := j) rfl, ← SBT.numRows_apply]
      exact ((strictStackOrSlash_fixed_iff T.1).mp T.2).1 j
  right_inv W := WBT.ext (by simp)

@[simp] theorem strictStackOrSlashFixedEquiv_bars (m : ℕ)
    (T : {T : CompSBT m // strictStackOrSlash T = T}) :
    (strictStackOrSlashFixedEquiv m T).bars = T.1.scanBars.reverse := by rfl
@[simp] theorem strictStackOrSlashFixedEquiv_monom (m : ℕ)
    (T : {T : CompSBT m // strictStackOrSlash T = T}) :
    (strictStackOrSlashFixedEquiv m T).monom = T.1.monom := by
  rw [WBT.monom_def, strictStackOrSlashFixedEquiv_bars, CompSBT.monom_eq_scanBars]
  exact ((List.reverse_perm T.1.scanBars).map Bar.monom).sum_eq
theorem strictStackOrSlashFixedEquiv_numRows (m : ℕ)
    (T : {T : CompSBT m // strictStackOrSlash T = T}) :
    (strictStackOrSlashFixedEquiv m T).numRows = T.1.totalBars := by
  simp [strictStackOrSlashFixedEquiv]
theorem strictStackOrSlashFixedEquiv_length_eq_numRows (m : ℕ)
    (T : {T : CompSBT m // strictStackOrSlash T = T}) :
    (strictStackOrSlashFixedEquiv m T).numRows = T.1.length := by
  rw [strictStackOrSlashFixedEquiv_numRows, strictStackOrSlash_fixed_length_eq_totalBars T.2]
@[simp] theorem strictStackOrSlashFixedEquiv_symm_scanBars (m : ℕ) (W : WBT m) :
    ((strictStackOrSlashFixedEquiv m).symm W).1.scanBars = W.bars.reverse :=
  CompSBT.ofSingleBars_scanBars m W.bars.reverse
    (((List.reverse_perm W.bars).map Bar.lenNat).sum_eq.trans W.sum_len)
@[simp] theorem strictStackOrSlashFixedEquiv_symm_monom (m : ℕ) (W : WBT m) :
    ((strictStackOrSlashFixedEquiv m).symm W).1.monom = W.monom := by
  rw [← strictStackOrSlashFixedEquiv_monom, (strictStackOrSlashFixedEquiv m).apply_symm_apply W]
@[simp] theorem strictStackOrSlashFixedEquiv_symm_length (m : ℕ) (W : WBT m) :
    ((strictStackOrSlashFixedEquiv m).symm W).1.length = W.numRows := by
  rw [← strictStackOrSlashFixedEquiv_length_eq_numRows,
    (strictStackOrSlashFixedEquiv m).apply_symm_apply W]
@[simp] theorem strictStackOrSlashFixedEquiv_symm_totalBars (m : ℕ) (W : WBT m) :
    ((strictStackOrSlashFixedEquiv m).symm W).1.totalBars = W.numRows := by
  rw [← strictStackOrSlashFixedEquiv_numRows, (strictStackOrSlashFixedEquiv m).apply_symm_apply W]
@[simp] theorem strictStackOrSlashFixedEquiv_symm_psgn (R : Type*) [CommRing R]
    (m : ℕ) (W : WBT m) :
    ((strictStackOrSlashFixedEquiv m).symm W).1.psgn R = (-1 : R) ^ W.numRows := by
  rw [CompSBT.psgn_def, strictStackOrSlashFixedEquiv_symm_totalBars m W]

/-! ### `H` and `E` Transition Expansions (`prop:H-E,E-H`) and Adams Corollaries -/

/-- Proposition `prop:H-E,E-H` (1): `H_d = ∑_{δ ∈ PCom_sqf(d)} (-1)^{ℓ(δ)} E_δ`. -/
theorem HGen_eq_sum_squarefree_EGen (R : Type*) [CommRing R] (d : ℕ) :
    HGen R d = ∑ δ : {δ : PolyComp d // δ.IsSquarefree},
      (-1 : R) ^ δ.1.length • evalComp (EGen R) δ.1 :=
  (PSym.eq_of_fiber_involution_equiv (compSbtFiber d) (wbtFiber d)
    (fun _ _ ↦ mem_compSbtFiber_iff) (fun _ _ ↦ mem_wbtFiber_iff)
    (fun T ↦ (-1 : R) ^ T.length * T.psgn R) (fun _ ↦ (1 : R))
    (coeff_sum_squarefree_evalComp_EGen R d) (coeff_HGen_eq_sum_wbtFiber d)
    strictStackOrSlash strictStackOrSlash_involutive strictStackOrSlash_monom
    (fun T hne ↦ by
      rw [strictStackOrSlash_psgn, strictStackOrSlash_neg_pow_length R hne, neg_mul])
    (strictStackOrSlashFixedEquiv d) (strictStackOrSlashFixedEquiv_monom d)
    (fun T ↦ (strictStackOrSlash_fixed_psgn_mul R T.2).symm)).symm

/-- Proposition `prop:H-E,E-H` (2): `E_d = ∑_{δ ∈ PCom_sqf(d)} (-1)^{ℓ(δ)} H_δ`. -/
theorem EGen_eq_sum_squarefree_HGen (R : Type*) [CommRing R] (d : ℕ) :
    EGen R d = ∑ δ : {δ : PolyComp d // δ.IsSquarefree},
      (-1 : R) ^ δ.1.length • evalComp (HGen R) δ.1 :=
  (PSym.eq_of_fiber_involution_equiv (compWbtFiber d) (sbtFiber d)
    (fun _ _ ↦ mem_compWbtFiber_iff) (fun _ _ ↦ mem_sbtFiber_iff)
    (fun T ↦ (-1 : R) ^ T.length) (fun T ↦ T.sgn R)
    (coeff_sum_squarefree_evalComp_HGen R d) (coeff_EGen_eq_sum_sbtFiber d)
    weakStackOrSlash weakStackOrSlash_involutive weakStackOrSlash_monom
    (fun _ hne ↦ weakStackOrSlash_neg_pow_length R hne)
    (weakStackOrSlashFixedEquiv d) (weakStackOrSlashFixedEquiv_monom d)
    (weakStackOrSlashFixedEquiv_sgn R d)).symm

/-- Composition-indexed form of `prop:H-E,E-H` (1):
`H_d = ∑_{α ∈ Com(d)} (-1)^{ℓ(α)} E_{α^1}`. -/
theorem HGen_eq_sum_composition_EGen (R : Type*) [CommRing R] (d : ℕ) :
    HGen R d = ∑ α : Composition d,
      (-1 : R) ^ α.length • evalComp (EGen R) (PolyComp.ofComposition α) := by
  rw [HGen_eq_sum_squarefree_EGen R d]
  exact (Fintype.sum_equiv (PolyComp.squarefreeEquiv d) _ _ fun α ↦ by
    rw [sqfEquiv_val, PolyComp.ofComposition_length]).symm

/-- Composition-indexed form of `prop:H-E,E-H` (2):
`E_d = ∑_{α ∈ Com(d)} (-1)^{ℓ(α)} H_{α^1}`. -/
theorem EGen_eq_sum_composition_HGen (R : Type*) [CommRing R] (d : ℕ) :
    EGen R d = ∑ α : Composition d,
      (-1 : R) ^ α.length • evalComp (HGen R) (PolyComp.ofComposition α) := by
  rw [EGen_eq_sum_squarefree_HGen R d]
  exact (Fintype.sum_equiv (PolyComp.squarefreeEquiv d) _ _ fun α ↦ by
    rw [sqfEquiv_val, PolyComp.ofComposition_length]).symm

/-- Adams-scaled `H`-in-`E` block expansion:
`H_{d^r} = ∑_{δ ∈ PCom_sqf(d)} (-1)^{ℓ(δ)} E_{δ^r}`. -/
theorem evalBlock_HGen_eq_sum_squarefree_EGen (R : Type*) [CommRing R] (b : PolyBlock) :
    evalBlock (HGen R) b = ∑ δ : {δ : PolyComp (b.deg : ℕ) // δ.IsSquarefree},
      (-1 : R) ^ δ.1.length • evalComp (EGen R) (δ.1.adams b.mult) := by
  rw [evalBlock_def, HGen_eq_sum_squarefree_EGen R (b.deg : ℕ), map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, evalComp_adams]

/-- Adams-scaled `E`-in-`H` block expansion:
`E_{d^r} = ∑_{δ ∈ PCom_sqf(d)} (-1)^{ℓ(δ)} H_{δ^r}`. -/
theorem evalBlock_EGen_eq_sum_squarefree_HGen (R : Type*) [CommRing R] (b : PolyBlock) :
    evalBlock (EGen R) b = ∑ δ : {δ : PolyComp (b.deg : ℕ) // δ.IsSquarefree},
      (-1 : R) ^ δ.1.length • evalComp (HGen R) (δ.1.adams b.mult) := by
  rw [evalBlock_def, EGen_eq_sum_squarefree_HGen R (b.deg : ℕ), map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, evalComp_adams]

/-- Adams-scaled composition-indexed `H`-in-`E` block expansion:
`H_{d^r} = ∑_{α ∈ Com(d)} (-1)^{ℓ(α)} E_{(α)^r}`. -/
theorem evalBlock_HGen_eq_sum_composition_EGen (R : Type*) [CommRing R] (b : PolyBlock) :
    evalBlock (HGen R) b = ∑ α : Composition (b.deg : ℕ),
      (-1 : R) ^ α.length • evalComp (EGen R) ((PolyComp.ofComposition α).adams b.mult) := by
  rw [evalBlock_def, HGen_eq_sum_composition_EGen R (b.deg : ℕ), map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, evalComp_adams]

/-- Adams-scaled composition-indexed `E`-in-`H` block expansion:
`E_{d^r} = ∑_{α ∈ Com(d)} (-1)^{ℓ(α)} H_{(α)^r}`. -/
theorem evalBlock_EGen_eq_sum_composition_HGen (R : Type*) [CommRing R] (b : PolyBlock) :
    evalBlock (EGen R) b = ∑ α : Composition (b.deg : ℕ),
      (-1 : R) ^ α.length • evalComp (HGen R) ((PolyComp.ofComposition α).adams b.mult) := by
  rw [evalBlock_def, EGen_eq_sum_composition_HGen R (b.deg : ℕ), map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, evalComp_adams]

end Papers.arxiv_2510_12723
