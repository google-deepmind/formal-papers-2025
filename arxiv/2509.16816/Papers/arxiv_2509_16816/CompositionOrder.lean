module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehul Bafna, Shaghik Amirian, "Computation
   of Graph Polynomials via Tree Decomposition: Theory, Algorithms, and Python Implementation",
   arXiv:2509.16816 (v2), https://arxiv.org/abs/2509.16816. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_16816.Defs

import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.IntervalCases

/-!
# Path Decompositions, Nice Path Decompositions, Composition Orders, and DP Engine

Formalizes Section 3 and the general state-transformation engine of Section 4 of Bafna and Amirian
(`arXiv:2509.16816v2`) under standard Lean axioms:

1. **Nice path decompositions and composition orders**: bridges between signed nice path orders
   and bag-level nice path decompositions (`isNicePathDecomposition_of_isNicePathOrder`,
   Definition 6), projection of composition orders to nice path orders
   (`IsCompositionOrder.isNicePathOrder`, Definition 7(2)), the length identity `t = 2|V| + |E|`
   (`IsCompositionOrder.length_eq`, Definition 7(4)), and prefix invariants
   (`IsCompositionOrder.validPrefix_init`, `ValidPrefix.step`, `ValidPrefix.final_eq`).
2. **General composition-order state-transformation engine**: algebraic and support lemmas for
   `mergePairs`, `stepDPTable`, `sum_powerset_insert`, and `runCompDP_fold` over `ι →₀ R`.
3. **Worked examples from Section 3**: Figures 4–6 (`fig4Graph`, `fig5PathDecomp`,
   `fig4Graph_pathwidth_eq_two`, `fig6Graph`, `fig6NiceOrder`, `fig6CompOrder`).
-/

public section

namespace Papers.arxiv_2509_16816

open SimpleGraph

section NicePathAndCompositionOrder

private def stepBag {V : Type*} [DecidableEq V] (B : Finset V) : SignedVertex V → Finset V
  | .intro v => insert v B
  | .forget v => B.erase v

private lemma card_sdiff_stepBag {V : Type*} [DecidableEq V] (B : Finset V) (s : SignedVertex V)
    (hs : match s with | .intro v => v ∉ B | .forget v => v ∈ B) :
    (stepBag B s \ B).card + (B \ stepBag B s).card = 1 := by
  cases s with
  | intro v => simp [stepBag,
      show insert v B \ B = {v} by ext x; by_cases hx : x = v <;> simp [hx, hs],
      show B \ insert v B = ∅ by ext x; by_cases hx : x = v <;> simp [hx]]
  | forget v => simp [stepBag,
      show B.erase v \ B = ∅ by ext x; by_cases hx : x = v <;> simp [hx],
      show B \ B.erase v = {v} by ext x; by_cases hx : x = v <;> simp [hx, hs]]

private def foldBag {V : Type*} [DecidableEq V] (st : Finset V)
    (seq : List (SignedVertex V)) : Finset V := seq.foldl stepBag st

private lemma foldBag_append_singleton {V : Type*} [DecidableEq V] (st : Finset V)
    (xs : List (SignedVertex V)) (s : SignedVertex V) :
    foldBag st (xs ++ [s]) = stepBag (foldBag st xs) s := List.foldl_concat _ _ _ _

private lemma mem_foldBag_of_mem_of_not_forget {V : Type*} [DecidableEq V]
    {t : List (SignedVertex V)} {v : V} :
    ∀ {st : Finset V}, v ∈ st → SignedVertex.forget v ∉ t → v ∈ foldBag st t := by
  induction t with
  | nil => exact fun hv _ ↦ hv
  | cons s _ ih =>
    intro st hv hout; refine ih ?_ (fun h ↦ hout (List.mem_cons_of_mem s h))
    cases s with
    | intro _ => exact Finset.mem_insert_of_mem hv
    | forget _ => exact Finset.mem_erase.mpr ⟨fun h ↦ hout (h ▸ List.mem_cons_self), hv⟩

private lemma mem_foldBag_of_intro_of_not_forget {V : Type*} [DecidableEq V]
    {t : List (SignedVertex V)} {v : V} :
    ∀ {st : Finset V}, SignedVertex.intro v ∈ t → SignedVertex.forget v ∉ t → v ∈ foldBag st t := by
  induction t with
  | nil => intro _ hin; simp at hin
  | cons s xs ih =>
    intro st hin hout
    have hout' : SignedVertex.forget v ∉ xs := fun h ↦ hout (List.mem_cons_of_mem s h)
    rcases List.mem_cons.mp hin with rfl | hin'
    · exact mem_foldBag_of_mem_of_not_forget (st := insert v st)
        (Finset.mem_insert_self v st) hout'
    · exact ih hin' hout'

private lemma signedBagList_length {V : Type*} [DecidableEq V] (l : List (SignedVertex V)) :
    (signedBagList l).length = l.length + 1 := by
  induction l with | nil => rfl | cons s _ ih => cases s <;> simp [ih]

private lemma signedBagList_headD {V : Type*} [DecidableEq V] (l : List (SignedVertex V)) :
    (signedBagList l).headD ∅ = foldBag ∅ l.reverse := by
  induction l with | nil => rfl | cons s rest ih => cases s with
    | intro _ => rw [signedBagList_cons_intro, List.headD_cons, ih, List.reverse_cons,
        foldBag_append_singleton]; rfl
    | forget _ => rw [signedBagList_cons_forget, List.headD_cons, ih, List.reverse_cons,
        foldBag_append_singleton]; rfl

private lemma signedBagList_getElem? {V : Type*} [DecidableEq V] (l : List (SignedVertex V))
    {m : ℕ} (hm : m ≤ l.length) : (signedBagList l)[m]? = some (foldBag ∅ (l.drop m).reverse) := by
  induction l generalizing m with
  | nil => cases m with | zero => rfl | succ => simp at hm
  | cons s rest ih =>
    cases m with
    | zero => simp only [List.drop_zero, ← signedBagList_headD]; cases s <;> rfl
    | succ m' =>
      have hm' : m' ≤ rest.length := by simpa using hm
      rw [show (signedBagList (s :: rest))[m' + 1]? = (signedBagList rest)[m']? by cases s <;> rfl,
        ih hm', List.drop_succ_cons]

private lemma headD_signedBagList_mem_append {V : Type*} [DecidableEq V]
    (L₁ L₂ : List (SignedVertex V)) : (signedBagList L₂).headD ∅ ∈ signedBagList (L₁ ++ L₂) := by
  have hhead : (signedBagList L₂).headD ∅ ∈ signedBagList L₂ := by
    cases L₂ with | nil => simp | cons s _ => cases s <;> simp
  induction L₁ with
  | nil => exact hhead | cons s _ ih => cases s <;> exact List.mem_cons_of_mem _ ih

private lemma eq_of_count_eq_one {α : Type*} [DecidableEq α] {l : List α} {x : α}
    (hcnt : l.count x = 1) {i j : ℕ} (hi : l[i]? = some x) (hj : l[j]? = some x) : i = j := by
  induction l generalizing i j with
  | nil => simp at hi
  | cons y ys ih =>
    rcases i with _ | i' <;> rcases j with _ | j'
    · rfl
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst y
      simp only [List.count_cons, beq_self_eq_true, ↓reduceIte] at hcnt
      have : 0 < ys.count x := List.count_pos_iff.mpr (List.mem_of_getElem? hj); omega
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hj; subst y
      simp only [List.count_cons, beq_self_eq_true, ↓reduceIte] at hcnt
      have : 0 < ys.count x := List.count_pos_iff.mpr (List.mem_of_getElem? hi); omega
    · simp only [List.getElem?_cons_succ] at hi hj; simp only [List.count_cons] at hcnt
      split_ifs at hcnt
      · have : 0 < ys.count x := List.count_pos_iff.mpr (List.mem_of_getElem? hi); omega
      · exact congrArg Nat.succ (ih hcnt hi hj)

private lemma exists_getElem?_of_count_eq_one {α : Type*} [DecidableEq α] {l : List α} {x : α}
    (hcnt : l.count x = 1) : ∃ i < l.length, l[i]? = some x := by
  obtain ⟨i, hi, hi_eq⟩ := List.getElem_of_mem (List.count_pos_iff.mp (hcnt ▸ Nat.zero_lt_one))
  exact ⟨i, hi, (List.getElem?_eq_getElem hi).trans (congrArg some hi_eq)⟩

private lemma mem_foldBag_take_iff {V : Type*} [DecidableEq V] (seq : List (SignedVertex V)) (v : V)
    (hcnt_in : seq.count (.intro v) = 1) (hcnt_out : seq.count (.forget v) = 1)
    {a c : ℕ} (hac : a < c) (ha_eq : seq[a]? = some (.intro v)) (hc_eq : seq[c]? =
      some (.forget v)) :
    ∀ r ≤ seq.length, v ∈ foldBag ∅ (seq.take r) ↔ a < r ∧ r ≤ c := by
  intro r hr; induction r with
  | zero => simp [foldBag]
  | succ r' ih =>
    have hr' : r' < seq.length := Nat.lt_of_succ_le hr
    rw [List.take_add_one, List.getElem?_eq_getElem hr', Option.toList_some,
      foldBag_append_singleton]
    have hB := ih (Nat.le_of_lt hr')
    by_cases hra : r' = a
    · subst hra; have : seq[r'] = .intro v :=
        Option.some.inj ((List.getElem?_eq_getElem hr').symm.trans ha_eq)
      rw [this, stepBag]; simp [show r' < r' + 1 ∧ r' + 1 ≤ c by omega]
    · by_cases hrc : r' = c
      · subst hrc; have : seq[r'] = .forget v :=
          Option.some.inj ((List.getElem?_eq_getElem hr').symm.trans hc_eq)
        rw [this, stepBag]; simp
      · cases htok : seq[r'] with
        | intro w =>
          have hwv : w ≠ v := fun h ↦ hra (eq_of_count_eq_one hcnt_in ((List.getElem?_eq_getElem
            hr').trans (congrArg some (htok ▸ congrArg SignedVertex.intro h))) ha_eq)
          simp [stepBag, hwv.symm, hB]; omega
        | forget w =>
          have hwv : w ≠ v := fun h ↦ hrc (eq_of_count_eq_one hcnt_out ((List.getElem?_eq_getElem
            hr').trans (congrArg some (htok ▸ congrArg SignedVertex.forget h))) hc_eq)
          simp [stepBag, hwv.symm, hB]; omega

/-- **Definition 6 (Bridge from signed order to bag sequence)**: every valid signed nice path
order `seq` of `G` yields a bag-level nice path decomposition via `signedBagList seq.reverse`. -/
theorem isNicePathDecomposition_of_isNicePathOrder {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {seq : List (SignedVertex V)} (hseq : IsNicePathOrder G seq) :
    ∃ (k : ℕ) (X : Fin k → Finset V), IsNicePathDecomposition G X := by
  rw [isNicePathOrder_iff] at hseq; obtain ⟨hcnt, hord, hedge⟩ := hseq
  let bags := signedBagList seq.reverse
  have hlen : bags.length = seq.length + 1 := by simp [bags, signedBagList_length]
  let X : Fin bags.length → Finset V := fun i ↦ bags[i]
  have hbag_eq : ∀ i : Fin bags.length, X i = foldBag ∅ (seq.take (seq.length - i.1)) := fun i ↦ by
    have h1 := signedBagList_getElem? seq.reverse (m := i.1) (by rw [List.length_reverse]; omega)
    rw [List.reverse_drop, List.reverse_reverse, List.length_reverse] at h1
    exact Option.some.inj ((List.getElem?_eq_getElem i.2).symm.trans h1)
  have hv_spec : ∀ v : V, ∃ a c : ℕ, a < c ∧ c < seq.length ∧
      seq[a]? = some (.intro v) ∧ seq[c]? = some (.forget v) ∧
      (∀ i : Fin bags.length, v ∈ X i ↔ a < seq.length - i.1 ∧ seq.length - i.1 ≤ c) := fun v ↦ by
    obtain ⟨a, _, ha⟩ := exists_getElem?_of_count_eq_one (hcnt v).1
    obtain ⟨c, hc, hce⟩ := exists_getElem?_of_count_eq_one (hcnt v).2
    have hac := hord a c v ha hce
    refine ⟨a, c, hac, hc, ha, hce, fun i ↦ ?_⟩; rw [hbag_eq i]
    exact mem_foldBag_take_iff seq v (hcnt v).1 (hcnt v).2 hac ha hce _ (by omega)
  refine ⟨bags.length, X, ?_⟩; rw [isNicePathDecomposition_iff]
  refine ⟨⟨by omega, ?_, ?_, ?_⟩, by omega, ?_, ?_, ?_⟩
  · ext v; simp only [Set.mem_iUnion, Finset.mem_coe, Set.mem_univ, iff_true]
    obtain ⟨a, c, _, _, _, _, hiff⟩ := hv_spec v
    refine ⟨⟨seq.length - (a + 1), by omega⟩, (hiff _).mpr ⟨by dsimp; omega, by dsimp; omega⟩⟩
  · intro u v hadj; obtain ⟨B, hB_mem, hu, hv⟩ := hedge hadj
    obtain ⟨i, hi_lt, hi_eq⟩ := List.getElem_of_mem hB_mem
    exact ⟨⟨i, hi_lt⟩, by simp [show X ⟨i, hi_lt⟩ = B from hi_eq, hu, hv]⟩
  · intro i j l hij hjl v ⟨hvi, hvl⟩; obtain ⟨a, c, _, _, _, _, hiff⟩ := hv_spec v
    rw [Finset.mem_coe, hiff] at hvi hvl ⊢; exact ⟨by omega, by omega⟩
  · ext v; obtain ⟨a, c, _, _, _, _, hiff⟩ := hv_spec v
    simp only [Finset.notMem_empty, iff_false, hiff]; omega
  · ext v; obtain ⟨a, c, _, _, _, _, hiff⟩ := hv_spec v
    simp only [Finset.notMem_empty, iff_false, hiff]; omega
  · intro i hi; let r := seq.length - (i + 1); have hr_lt : r < seq.length := by omega
    let i₁ : Fin bags.length := ⟨i, Nat.lt_of_succ_lt hi⟩; let i₂ : Fin bags.length := ⟨i + 1, hi⟩
    change (X i₁ \ X i₂).card + (X i₂ \ X i₁).card = 1
    rw [show X i₁ = stepBag (X i₂) seq[r] by
      rw [hbag_eq i₁, hbag_eq i₂]
      change foldBag ∅ (seq.take (seq.length - i)) =
        stepBag (foldBag ∅ (seq.take (seq.length - (i + 1)))) seq[r]
      rw [show seq.length - i = r + 1 by omega, List.take_add_one, List.getElem?_eq_getElem hr_lt,
        Option.toList_some, foldBag_append_singleton]]
    refine card_sdiff_stepBag (X i₂) seq[r] ?_
    cases htok : seq[r] with
    | intro v =>
      obtain ⟨a, c, _, _, ha, _, hiff⟩ := hv_spec v
      have := eq_of_count_eq_one (hcnt v).1 ((List.getElem?_eq_getElem hr_lt).trans (congrArg some
        htok)) ha; dsimp only; rw [hiff]; change ¬(a < r ∧ r ≤ c); omega
    | forget v =>
      obtain ⟨a, c, _, _, _, hce, hiff⟩ := hv_spec v
      have := eq_of_count_eq_one (hcnt v).2 ((List.getElem?_eq_getElem hr_lt).trans (congrArg some
        htok)) hce; dsimp only; rw [hiff]; change a < r ∧ r ≤ c; omega

private lemma filterMap_toSignedVertex_count {V : Type*} [DecidableEq V]
    (l : List (CompToken V)) (s : SignedVertex V) :
    (l.filterMap CompToken.toSignedVertex?).count s =
      match s with | .intro v => l.count (.addVertex v) | .forget v => l.count (.delVertex v) := by
  induction l with
  | nil => cases s <;> rfl
  | cons x _ ih =>
    cases x <;> cases s <;>
      simp only [List.filterMap_cons, CompToken.toSignedVertex?_addVertex,
        CompToken.toSignedVertex?_delVertex, CompToken.toSignedVertex?_addEdge,
        List.count_cons, beq_iff_eq, SignedVertex.intro.injEq, SignedVertex.forget.injEq,
        CompToken.addVertex.injEq, CompToken.delVertex.injEq, reduceCtorEq, ↓reduceIte,
        Nat.add_zero, ih]

private lemma filterMap_toSignedVertex_intro_lt_forget {V : Type*} (l : List (CompToken V)) (v : V)
    (hord : ∀ a c : ℕ, l[a]? = some (.addVertex v) → l[c]? = some (.delVertex v) → a < c)
    {i j : ℕ} (hi : (l.filterMap CompToken.toSignedVertex?)[i]? = some (.intro v))
    (hj : (l.filterMap CompToken.toSignedVertex?)[j]? = some (.forget v)) : i < j := by
  induction l generalizing i j with
  | nil => simp at hi
  | cons tok rest ih =>
    have hrest : ∀ a c : ℕ, rest[a]? = some (CompToken.addVertex v) →
        rest[c]? = some (CompToken.delVertex v) → a < c :=
      fun a c ha hc ↦ Nat.succ_lt_succ_iff.mp (hord (a + 1) (c + 1) ha hc)
    cases tok with
    | addEdge _ =>
      rw [List.filterMap_cons, CompToken.toSignedVertex?_addEdge] at hi hj; exact ih hrest hi hj
    | addVertex _ =>
      rw [List.filterMap_cons, CompToken.toSignedVertex?_addVertex] at hi hj
      cases j with
      | zero => simp at hj
      | succ _ => cases i with | zero => omega | succ _ => exact Nat.succ_lt_succ (ih hrest hi hj)
    | delVertex w =>
      rw [List.filterMap_cons, CompToken.toSignedVertex?_delVertex] at hi hj
      cases i with
      | zero => simp at hi
      | succ _ =>
        cases j with
        | succ _ => exact Nat.succ_lt_succ (ih hrest hi hj)
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq, SignedVertex.forget.injEq] at hj
          subst hj; obtain ⟨tok', hmem, heq⟩ := List.mem_filterMap.mp (List.mem_of_getElem? hi)
          cases tok' with
          | addEdge _ => rw [CompToken.toSignedVertex?_addEdge] at heq; simp at heq
          | delVertex _ => rw [CompToken.toSignedVertex?_delVertex] at heq; simp at heq
          | addVertex u =>
            rw [CompToken.toSignedVertex?_addVertex] at heq
            simp only [Option.some.injEq, SignedVertex.intro.injEq] at heq; subst heq
            obtain ⟨a, ha_lt, ha_eq⟩ := List.getElem_of_mem hmem
            have := hord (a + 1) 0
              (by simpa [List.getElem?_eq_getElem ha_lt] using ha_eq) rfl; omega

private lemma mem_foldBag_prefix_of_endpoint {V : Type*} [DecidableEq V]
    {ord : List (CompToken V)}
    (hverts : ∀ w : V, ord.count (.addVertex w) = 1 ∧ ord.count (.delVertex w) = 1)
    {k : ℕ} (hk_lt : k < ord.length) {w : V}
    (hw : (∃ a < k, ord[a]? = some (.addVertex w)) ∧ (∃ c > k, ord[c]? = some (.delVertex w))) :
    w ∈ foldBag ∅ ((ord.take k).filterMap CompToken.toSignedVertex?) := by
  obtain ⟨⟨a, ha_lt, ha_eq⟩, ⟨c, _, hc_eq⟩⟩ := hw
  have htake_len : (ord.take k).length = k := List.length_take_of_le (Nat.le_of_lt hk_lt)
  refine mem_foldBag_of_intro_of_not_forget (List.mem_filterMap.mpr ⟨.addVertex w,
    List.mem_of_getElem? ((List.getElem?_take_of_lt ha_lt).trans ha_eq),
    CompToken.toSignedVertex?_addVertex w⟩) fun hmem ↦ ?_
  obtain ⟨tok, hmem', heq⟩ := List.mem_filterMap.mp hmem
  cases tok with
  | addVertex _ => rw [CompToken.toSignedVertex?_addVertex] at heq; simp at heq
  | addEdge _ => rw [CompToken.toSignedVertex?_addEdge] at heq; simp at heq
  | delVertex z =>
    rw [CompToken.toSignedVertex?_delVertex] at heq
    simp only [Option.some.injEq, SignedVertex.forget.injEq] at heq; subst heq
    obtain ⟨c', hc'_lt, hc'_eq⟩ := List.getElem_of_mem hmem'
    have hc'_ord : ord[c']? = some (.delVertex z) := by
      rw [← List.getElem?_take_of_lt (htake_len ▸ hc'_lt)]
      exact (List.getElem?_eq_getElem hc'_lt).trans (congrArg some hc'_eq)
    have := eq_of_count_eq_one (hverts z).2 hc'_ord hc_eq; omega

/-- **Definition 7(2)**: Removing all edge tokens from a valid composition order `ord` of `G`
produces a valid signed nice path order of `G`. -/
theorem IsCompositionOrder.isNicePathOrder {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [Fintype ↑G.edgeSet] {ord : List (CompToken V)} (hord : IsCompositionOrder G ord) :
    IsNicePathOrder G (ord.filterMap CompToken.toSignedVertex?) := by
  rw [isCompositionOrder_iff] at hord; obtain ⟨hperm, hverts, hedge, hab⟩ := hord
  rw [isNicePathOrder_iff]
  refine ⟨fun v ↦ ⟨by simpa [filterMap_toSignedVertex_count] using (hverts v).1,
      by simpa [filterMap_toSignedVertex_count] using (hverts v).2⟩,
    fun i j v hi hj ↦ filterMap_toSignedVertex_intro_lt_forget ord v (fun a c ↦ hab a c v) hi hj,
    fun u v hadj ↦ ?_⟩
  obtain ⟨tok, hmem, heq⟩ := List.mem_filterMap.mp
    (hperm.mem_iff.mpr (Finset.mem_toList.mpr (G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr hadj))))
  cases tok with
  | addVertex _ => rw [CompToken.toEdge?_addVertex] at heq; simp at heq
  | delVertex _ => rw [CompToken.toEdge?_delVertex] at heq; simp at heq
  | addEdge _ =>
    rw [CompToken.toEdge?_addEdge] at heq; simp only [Option.some.injEq] at heq; subst heq
    obtain ⟨k, hk_lt, hk_eq⟩ := List.getElem_of_mem hmem
    have hk_eq' : ord[k]? = some (.addEdge s(u, v)) :=
      (List.getElem?_eq_getElem hk_lt).trans (congrArg some hk_eq)
    let pref := (ord.take k).filterMap CompToken.toSignedVertex?
    refine ⟨foldBag ∅ pref, ?_,
      mem_foldBag_prefix_of_endpoint hverts hk_lt (hedge k s(u, v) hk_eq' u (Sym2.mem_mk_left u v)),
      mem_foldBag_prefix_of_endpoint hverts hk_lt
        (hedge k s(u, v) hk_eq' v (Sym2.mem_mk_right u v))⟩
    rw [show ord.filterMap CompToken.toSignedVertex? =
        pref ++ (ord.drop k).filterMap CompToken.toSignedVertex? by
          rw [← List.filterMap_append, List.take_append_drop], List.reverse_append,
      show foldBag ∅ pref = (signedBagList pref.reverse).headD ∅ by
        rw [signedBagList_headD, List.reverse_reverse]]
    exact headD_signedBagList_mem_append _ _

/-- **Definition 7(4)**: Every composition order of `G = (V, E)` has length `2|V| + |E|`. -/
theorem IsCompositionOrder.length_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype ↑G.edgeSet] {ord : List (CompToken V)}
    (hord : IsCompositionOrder G ord) : ord.length = 2 * Fintype.card V + G.edgeFinset.card := by
  rw [isCompositionOrder_iff] at hord; obtain ⟨hperm, hverts, _, _⟩ := hord
  have h1 : ∀ u : V, (∑ x : V, if u = x then 1 else 0) = 1 := fun u ↦ by simp
  have hlen_eq : ∀ l : List (CompToken V), l.length = (l.filterMap CompToken.toEdge?).length +
      ∑ v : V, (l.count (.addVertex v) + l.count (.delVertex v)) := fun l ↦ by
    induction l with
    | nil => simp
    | cons x _ ih => cases x with
      | addVertex u => simp only [List.length_cons, List.filterMap_cons,
          CompToken.toEdge?_addVertex, List.count_cons, beq_iff_eq, CompToken.addVertex.injEq,
          reduceCtorEq, ↓reduceIte, Nat.add_zero, Finset.sum_add_distrib, h1, ih]; omega
      | delVertex u => simp only [List.length_cons, List.filterMap_cons,
          CompToken.toEdge?_delVertex, List.count_cons, beq_iff_eq, CompToken.delVertex.injEq,
          reduceCtorEq, ↓reduceIte, Nat.add_zero, Finset.sum_add_distrib, h1, ih]; omega
      | addEdge _ => simp only [List.length_cons, List.filterMap_cons, CompToken.toEdge?_addEdge,
          List.count_cons, beq_iff_eq, reduceCtorEq, ↓reduceIte, Nat.add_zero, ih]; omega
  rw [hlen_eq ord, hperm.length_eq, Finset.length_toList]
  simp only [fun v ↦ (hverts v).1, fun v ↦ (hverts v).2, Finset.sum_const, Finset.card_univ,
    smul_eq_mul]; omega

/-- A full valid composition order satisfies `ValidPrefix` from the initial empty trace. -/
theorem IsCompositionOrder.validPrefix_init {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype ↑G.edgeSet] {ord : List (CompToken V)}
    (hord : IsCompositionOrder G ord) : ValidPrefix G ⟨∅, ∅, ∅⟩ ord := by
  rw [isCompositionOrder_iff] at hord
  exact
    { active_sub_seen := Finset.empty_subset _, edges_sub_graph := Finset.empty_subset _
      edges_sub_seen := fun _ h ↦ absurd h (Finset.notMem_empty _)
      edges_perm := by simpa using hord.1
      add_vert_spec := fun v ↦ by simp only [Finset.notMem_empty, ↓reduceIte]; exact (hord.2.1 v).1
      del_vert_spec := fun v ↦ by
        simp only [Finset.empty_sdiff, Finset.notMem_empty, ↓reduceIte]; exact (hord.2.1 v).2
      edge_endpoints_active := fun i e hi u hu ↦
        let ⟨⟨a, ha, hva⟩, ⟨c, hc, hvc⟩⟩ := hord.2.2.1 i e hi u hu
        ⟨Or.inr ⟨a, ha, hva⟩, c, hc, hvc⟩
      add_before_del := hord.2.2.2 }

private lemma mkValidPrefixTail {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype ↑G.edgeSet] {st st' : CompTrace V} {tok : CompToken V}
    {rem : List (CompToken V)} (hp : ValidPrefix G st (tok :: rem))
    (hact : st'.activeBag ⊆ st'.seenVerts) (hedg : st'.seenEdges ⊆ G.edgeFinset)
    (hseen : ∀ e ∈ st'.seenEdges, ∀ u ∈ e, u ∈ st'.seenVerts)
    (hperm : (rem.filterMap CompToken.toEdge?).Perm (G.edgeFinset \ st'.seenEdges).toList)
    (hadd : ∀ v : V, rem.count (.addVertex v) = (if v ∈ st'.seenVerts then 0 else 1))
    (hdel : ∀ v : V, rem.count (.delVertex v) =
      (if v ∈ st'.seenVerts \ st'.activeBag then 0 else 1))
    (hshift : ∀ u : V, (u ∈ st.activeBag ∨ tok = .addVertex u) →
      (∃ c : ℕ, rem[c]? = some (.delVertex u)) → u ∈ st'.activeBag) : ValidPrefix G st' rem where
  active_sub_seen := hact; edges_sub_graph := hedg; edges_sub_seen := hseen; edges_perm := hperm
  add_vert_spec := hadd; del_vert_spec := hdel
  edge_endpoints_active := fun i e hi u hu ↦ by
    obtain ⟨h1, c, hc, hvc⟩ := hp.edge_endpoints_active (i + 1) e hi u hu
    obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    refine ⟨?_, c', by omega, hvc⟩
    rcases h1 with hact_u | ⟨a, ha, hva⟩
    · exact Or.inl (hshift u (Or.inl hact_u) ⟨c', hvc⟩)
    · cases a with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hva
                exact Or.inl (hshift u (Or.inr hva) ⟨c', hvc⟩)
      | succ a' => exact Or.inr ⟨a', by omega, hva⟩
  add_before_del := fun a c w ha hc ↦ by have := hp.add_before_del (a + 1) (c + 1) w ha hc; omega

private lemma count_cons_ne {α : Type*} [DecidableEq α] {tok x : α} {rem : List α} (h : tok ≠ x) :
    (tok :: rem).count x = rem.count x := by simp [h]

private lemma count_cons_eq_of_ne {α V : Type*} [DecidableEq α] {tok : α} {rem : List α}
    {f : V → α} (h : ∀ w, tok ≠ f w) {n : V → ℕ} (hs : ∀ w, (tok :: rem).count (f w) = n w)
    (w : V) : rem.count (f w) = n w := by rw [← count_cons_ne (h w)]; exact hs w

/-- Advancing one token preserves `ValidPrefix` and certifies the local preconditions of each
operation (`v ∉ seenVerts` on `+v`; `v ∈ activeBag` and all incident `seenVerts`-edges already
in `seenEdges` on `-v`; `e ∈ G.edgeFinset \ seenEdges` and endpoints in `activeBag` on `e`). -/
theorem ValidPrefix.step {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype ↑G.edgeSet] {st : CompTrace V} {tok : CompToken V}
    {rem : List (CompToken V)} (hp : ValidPrefix G st (tok :: rem)) :
    ValidPrefix G (stepCompTrace st tok) rem ∧
      match tok with
      | .addVertex v => v ∉ st.seenVerts
      | .delVertex v => v ∈ st.activeBag ∧ ∀ u ∈ st.seenVerts, G.Adj u v → s(u, v) ∈ st.seenEdges
      | .addEdge e => e ∈ G.edgeFinset ∧ e ∉ st.seenEdges ∧ ∀ u ∈ e, u ∈ st.activeBag := by
  cases tok with
  | addVertex v =>
    have hcnt := hp.add_vert_spec v
    simp only [List.count_cons, beq_self_eq_true, ↓reduceIte] at hcnt
    have hv_not : v ∉ st.seenVerts := by
      by_cases hv : v ∈ st.seenVerts <;> simp [hv] at hcnt; exact hv
    have hadd : ∀ w, rem.count (.addVertex w) = if w ∈ insert v st.seenVerts then 0 else 1 := by
      intro w; have hw := hp.add_vert_spec w; simp only [List.count_cons, beq_iff_eq] at hw
      by_cases hvw : v = w
      · subst hvw; simp [hv_not] at hw ⊢; omega
      · simp only [CompToken.addVertex.injEq, hvw, ↓reduceIte, Nat.add_zero, Finset.mem_insert,
          Ne.symm hvw, false_or] at hw ⊢; exact hw
    have hdel : ∀ w, rem.count (.delVertex w) =
        if w ∈ insert v st.seenVerts \ insert v st.activeBag then 0 else 1 := fun w ↦ by
      rw [← count_cons_ne (by simp : CompToken.addVertex v ≠ .delVertex w), hp.del_vert_spec w,
        show insert v st.seenVerts \ insert v st.activeBag = st.seenVerts \ st.activeBag by
          ext x; by_cases hxv : x = v <;> simp [hxv, hv_not]]
    have hshift : ∀ u, (u ∈ st.activeBag ∨ CompToken.addVertex v = .addVertex u) →
        (∃ c : ℕ, rem[c]? = some (.delVertex u)) → u ∈ insert v st.activeBag := fun u hu _ ↦
      hu.elim Finset.mem_insert_of_mem (fun h ↦ by cases h; exact Finset.mem_insert_self v _)
    refine ⟨mkValidPrefixTail hp (Finset.insert_subset_insert v hp.active_sub_seen)
      hp.edges_sub_graph (fun e he u hu ↦ Finset.mem_insert_of_mem (hp.edges_sub_seen e he u hu))
      (by simpa [List.filterMap_cons, CompToken.toEdge?_addVertex] using hp.edges_perm)
      (by simpa [stepCompTrace_addVertex] using hadd)
      (by simpa [stepCompTrace_addVertex] using hdel)
      (by simpa [stepCompTrace_addVertex] using hshift), hv_not⟩
  | delVertex v =>
    have hdcnt := hp.del_vert_spec v
    simp only [List.count_cons, beq_self_eq_true, ↓reduceIte] at hdcnt
    have hv_seen : v ∈ st.seenVerts := by
      by_contra hns; have hacnt := hp.add_vert_spec v
      rw [count_cons_ne (by simp)] at hacnt; simp only [hns, ↓reduceIte] at hacnt
      obtain ⟨a, ha_lt, ha_eq⟩ :=
        List.getElem_of_mem (List.count_pos_iff.mp (hacnt ▸ Nat.zero_lt_one))
      have := hp.add_before_del (a + 1) 0 v
        (by simpa [List.getElem?_eq_getElem ha_lt] using ha_eq) rfl; omega
    have hv_act : v ∈ st.activeBag := by
      by_contra hna; have : v ∈ st.seenVerts \ st.activeBag := Finset.mem_sdiff.mpr ⟨hv_seen, hna⟩
      simp [this] at hdcnt
    have hv_done : ∀ u ∈ st.seenVerts, G.Adj u v → s(u, v) ∈ st.seenEdges := by
      intro u _ hadj; by_contra hnot
      have hperm := hp.edges_perm; rw [List.filterMap_cons, CompToken.toEdge?_delVertex] at hperm
      obtain ⟨t, ht_mem, ht_eq⟩ := List.mem_filterMap.mp (hperm.mem_iff.mpr
        (Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨G.mem_edgeFinset.mpr hadj, hnot⟩)))
      cases t with
      | addVertex _ => rw [CompToken.toEdge?_addVertex] at ht_eq; simp at ht_eq
      | delVertex _ => rw [CompToken.toEdge?_delVertex] at ht_eq; simp at ht_eq
      | addEdge _ =>
        rw [CompToken.toEdge?_addEdge] at ht_eq; simp only [Option.some.injEq] at ht_eq; subst ht_eq
        obtain ⟨i, hi_lt, hi_eq⟩ := List.getElem_of_mem ht_mem
        obtain ⟨_, c, _, hvc⟩ := hp.edge_endpoints_active (i + 1) s(u, v)
          (by simpa [List.getElem?_eq_getElem hi_lt] using hi_eq) v (Sym2.mem_mk_right u v)
        rcases c with _ | _
        · omega
        · have : 1 ≤ rem.count (.delVertex v) := List.count_pos_iff.mpr (List.mem_of_getElem? hvc)
          have hnsd : v ∉ st.seenVerts \ st.activeBag := fun h ↦ (Finset.mem_sdiff.mp h).2 hv_act
          simp only [hnsd, ↓reduceIte] at hdcnt; omega
    have hdel : ∀ w, rem.count (.delVertex w) =
        if w ∈ st.seenVerts \ st.activeBag.erase v then 0 else 1 := fun w ↦ by
      have hw := hp.del_vert_spec w; simp only [List.count_cons, beq_iff_eq] at hw
      by_cases hvw : v = w
      · subst hvw
        have hnsd : v ∉ st.seenVerts \ st.activeBag := fun h ↦ (Finset.mem_sdiff.mp h).2 hv_act
        have hsd' : v ∈ st.seenVerts \ st.activeBag.erase v :=
          Finset.mem_sdiff.mpr ⟨hv_seen, Finset.notMem_erase v _⟩
        simp only [↓reduceIte, hnsd, hsd'] at hw ⊢; omega
      · have hmem : w ∈ st.seenVerts \ st.activeBag.erase v ↔ w ∈ st.seenVerts \ st.activeBag := by
          simp [Ne.symm hvw]
        simp only [CompToken.delVertex.injEq, hvw, ↓reduceIte, Nat.add_zero, hmem] at hw ⊢; exact hw
    have hshift : ∀ u, (u ∈ st.activeBag ∨ CompToken.delVertex v = .addVertex u) →
        (∃ c : ℕ, rem[c]? = some (.delVertex u)) → u ∈ st.activeBag.erase v := by
      rintro u (hact | htok) ⟨_, hvc'⟩
      · refine Finset.mem_erase.mpr ⟨?_, hact⟩; rintro rfl
        have : 1 ≤ rem.count (.delVertex u) := List.count_pos_iff.mpr (List.mem_of_getElem? hvc')
        have hnsd : u ∉ st.seenVerts \ st.activeBag := fun h ↦ (Finset.mem_sdiff.mp h).2 hv_act
        simp only [hnsd, ↓reduceIte] at hdcnt; omega
      · simp at htok
    refine ⟨mkValidPrefixTail hp ((Finset.erase_subset v st.activeBag).trans hp.active_sub_seen)
      hp.edges_sub_graph hp.edges_sub_seen
      (by simpa [List.filterMap_cons, CompToken.toEdge?_delVertex] using hp.edges_perm)
      (count_cons_eq_of_ne (by simp) hp.add_vert_spec)
      (by simpa [stepCompTrace_delVertex] using hdel)
      (by simpa [stepCompTrace_delVertex] using hshift), hv_act, hv_done⟩
  | addEdge e =>
    have he_mem : e ∈ G.edgeFinset \ st.seenEdges := by
      rw [← Finset.mem_toList, ← hp.edges_perm.mem_iff, List.filterMap_cons,
        CompToken.toEdge?_addEdge]; exact List.mem_cons_self
    obtain ⟨heG, he_not_seen⟩ := Finset.mem_sdiff.mp he_mem
    have he_act : ∀ u ∈ e, u ∈ st.activeBag := fun u hu ↦
      (hp.edge_endpoints_active 0 e rfl u hu).1.elim id (fun ⟨_, ha, _⟩ ↦ by omega)
    have hperm' : (rem.filterMap CompToken.toEdge?).Perm
        (G.edgeFinset \ insert e st.seenEdges).toList := by
      have hperm0 := hp.edges_perm; rw [List.filterMap_cons, CompToken.toEdge?_addEdge] at hperm0
      obtain ⟨he_nr, hnd⟩ := List.nodup_cons.mp (hperm0.nodup_iff.mpr (Finset.nodup_toList _))
      rw [List.perm_ext_iff_of_nodup hnd (Finset.nodup_toList _)]
      intro x; have hx := hperm0.mem_iff (a := x)
      simp only [List.mem_cons, Finset.mem_toList, Finset.mem_sdiff, Finset.mem_insert] at hx ⊢
      exact ⟨fun hxr ↦ ⟨(hx.mp (Or.inr hxr)).1,
        fun h ↦ h.elim (fun heq ↦ he_nr (heq ▸ hxr)) (hx.mp (Or.inr hxr)).2⟩,
        fun ⟨hxG, hx_n⟩ ↦ (hx.mpr ⟨hxG, fun h ↦ hx_n (Or.inr h)⟩).resolve_left
          (fun heq ↦ hx_n (Or.inl heq))⟩
    refine ⟨mkValidPrefixTail hp hp.active_sub_seen (Finset.insert_subset heG hp.edges_sub_graph)
      (fun e' he' u hu ↦ (Finset.mem_insert.mp he').elim
        (fun h ↦ hp.active_sub_seen (he_act u (h ▸ hu))) (fun h ↦ hp.edges_sub_seen e' h u hu))
      (by simpa [stepCompTrace_addEdge] using hperm')
      (count_cons_eq_of_ne (by simp) hp.add_vert_spec)
      (count_cons_eq_of_ne (by simp) hp.del_vert_spec)
      (fun u hu _ ↦ hu.elim id (fun h ↦ by simp at h)), heG, he_not_seen, he_act⟩

/-- At the end of a valid composition order (`rem = []`), all vertices have been seen, the
active bag is empty, and all edges of `G` have been inserted. -/
theorem ValidPrefix.final_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype ↑G.edgeSet] {st : CompTrace V} (hp : ValidPrefix G st []) :
    st.seenVerts = Finset.univ ∧ st.activeBag = ∅ ∧ st.seenEdges = G.edgeFinset := by
  refine ⟨by ext v; have h := hp.add_vert_spec v; simp only [List.count_nil, Finset.mem_univ,
    iff_true] at h ⊢; by_contra hv; simp [hv] at h, ?_, ?_⟩
  · ext v; have h := hp.del_vert_spec v; simp only [List.count_nil, Finset.notMem_empty,
      iff_false] at h ⊢; intro hv_act
    have : v ∉ st.seenVerts \ st.activeBag := fun hs ↦ (Finset.mem_sdiff.mp hs).2 hv_act
    simp [this] at h
  · have hperm := hp.edges_perm; simp only [List.filterMap_nil, List.nil_perm] at hperm
    exact Finset.Subset.antisymm hp.edges_sub_graph (Finset.sdiff_eq_empty_iff_subset.mp
      (by ext e; rw [← Finset.mem_toList, hperm]; simp))

end NicePathAndCompositionOrder

section CompositionDP

/-- Distributivity of `mergePairs` over list concatenation. -/
theorem mergePairs_append {ι R : Type*} [DecidableEq ι] [AddCommMonoid R]
    (l₁ l₂ : List (ι × R)) : mergePairs (l₁ ++ l₂) = mergePairs l₁ + mergePairs l₂ := by
  induction l₁ with | nil => simp | cons p _ ih => rcases p with ⟨y, f⟩; simp [ih, add_assoc]

/-- Permutation invariance of `mergePairs`. -/
theorem mergePairs_perm {ι R : Type*} [DecidableEq ι] [AddCommMonoid R]
    {l₁ l₂ : List (ι × R)} (h : l₁.Perm l₂) : mergePairs l₁ = mergePairs l₂ := by
  induction h with
  | nil => rfl | cons p _ ih => rcases p with ⟨y, f⟩; simp [ih]
  | swap p q _ =>
    rcases p with ⟨y₁, f₁⟩; rcases q with ⟨y₂, f₂⟩; simp only [mergePairs_cons]; ac_rfl
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Mapping a list to zero-weighted pairs collapses to `0` under `mergePairs`. -/
theorem mergePairs_map_zero {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    {γ : Type*} (l : List γ) (g : γ → α) : mergePairs (l.map fun x ↦ (g x, (0 : β))) = 0 := by
  induction l with | nil => rfl | cons _ _ ih => simp [mergePairs_cons, ih]

/-- Support bound for `mergePairs` when all emitted keys belong to `T`. -/
theorem mergePairs_support_subset {ι R : Type*} [DecidableEq ι] [AddCommMonoid R]
    {T : Finset ι} : ∀ {l : List (ι × R)}, (∀ p ∈ l, p.1 ∈ T) → (mergePairs l).support ⊆ T
  | [], _ => by simp
  | p :: ps, h => by
    rw [mergePairs_cons]; exact Finsupp.support_add.trans (Finset.union_subset
      (Finsupp.support_single_subset.trans
        (Finset.singleton_subset_iff.mpr (h p List.mem_cons_self)))
      (mergePairs_support_subset fun q hq ↦ h q (List.mem_cons_of_mem p hq)))

/-- Pointwise evaluation of `stepDPTable step Z` at an output index `y'`. -/
theorem stepDPTable_apply {ι R : Type*} [DecidableEq ι] [AddCommMonoid R]
    (step : ι → R → List (ι × R)) (Z : ι →₀ R) (y' : ι) :
    stepDPTable step Z y' = Z.sum fun y f ↦ (mergePairs (step y f)) y' := by
  rw [stepDPTable_eq_sum, Finsupp.sum_apply]

/-- `stepDPTable` maps the zero state table to `0`. -/
@[simp] theorem stepDPTable_zero {ι R : Type*} [DecidableEq ι] [AddCommMonoid R]
    (step : ι → R → List (ι × R)) : stepDPTable step (0 : ι →₀ R) = 0 := by
  rw [stepDPTable_eq_sum, Finsupp.sum_zero_index]

/-- `stepDPTable` on a singleton table `Finsupp.single y f`, assuming zero-weight preservation. -/
theorem stepDPTable_single {ι R : Type*} [DecidableEq ι] [AddCommMonoid R]
    (step : ι → R → List (ι × R)) (h0 : ∀ y, mergePairs (step y 0) = 0) (y : ι) (f : R) :
    stepDPTable step (Finsupp.single y f) = mergePairs (step y f) := by
  rw [stepDPTable_eq_sum]; exact Finsupp.sum_single_index (h0 y)

/-- Additivity of `stepDPTable` across state tables when `step` is additive in the weight. -/
theorem stepDPTable_add {ι R : Type*} [DecidableEq ι] [AddCommMonoid R]
    (step : ι → R → List (ι × R)) (h0 : ∀ y, mergePairs (step y 0) = 0)
    (hadd : ∀ y f₁ f₂,
      mergePairs (step y (f₁ + f₂)) = mergePairs (step y f₁) + mergePairs (step y f₂))
    (Z₁ Z₂ : ι →₀ R) : stepDPTable step (Z₁ + Z₂) = stepDPTable step Z₁ + stepDPTable step Z₂ := by
  rw [stepDPTable_eq_sum, stepDPTable_eq_sum, stepDPTable_eq_sum]
  exact Finsupp.sum_add_index (fun y _ ↦ h0 y) (fun y _ f₁ f₂ ↦ hadd y f₁ f₂)

/-- Finite-sum linearity of `stepDPTable` across indexed state tables. -/
theorem stepDPTable_sum {α ι R : Type*} [DecidableEq ι] [AddCommMonoid R]
    (step : ι → R → List (ι × R)) (h0 : ∀ y, mergePairs (step y 0) = 0)
    (hadd : ∀ y f₁ f₂,
      mergePairs (step y (f₁ + f₂)) = mergePairs (step y f₁) + mergePairs (step y f₂))
    (s : Finset α) (g : α → ι →₀ R) :
    stepDPTable step (∑ a ∈ s, g a) = ∑ a ∈ s, stepDPTable step (g a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, stepDPTable_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, stepDPTable_add step h0 hadd, ih, Finset.sum_insert ha]

/-- Support propagation through `stepDPTable`. -/
theorem stepDPTable_support_subset {ι R : Type*} [DecidableEq ι] [AddCommMonoid R]
    (step : ι → R → List (ι × R)) {S T : Finset ι} {Z : ι →₀ R} (hsupp : Z.support ⊆ S)
    (hstep : ∀ y ∈ S, ∀ p ∈ step y (Z y), p.1 ∈ T) : (stepDPTable step Z).support ⊆ T := by
  rw [stepDPTable_eq_sum]; exact Finsupp.support_sum.trans
    (Finset.biUnion_subset.mpr fun y hy ↦ mergePairs_support_subset (hstep y (hsupp hy)))

/-- Splitting a sum over `(insert x A).powerset` (`x ∉ A`) into subsets without and with `x`. -/
theorem sum_powerset_insert {α M : Type*} [DecidableEq α] [AddCommMonoid M]
    (A : Finset α) (x : α) (hx : x ∉ A) (g : Finset α → M) :
    ∑ S ∈ (insert x A).powerset, g S = ∑ S ∈ A.powerset, (g S + g (insert x S)) := by
  have hdisj : Disjoint A.powerset (A.powerset.image (insert x)) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      obtain ⟨S, _, heq⟩ := Finset.mem_image.mp h2
      exact hx (Finset.mem_powerset.mp h1 (heq ▸ Finset.mem_insert_self x S))
  have hinj : Set.InjOn (insert x) (A.powerset : Set (Finset α)) := fun S₁ h₁ S₂ h₂ heq ↦ by
    have hx₁ : x ∉ S₁ := fun h ↦ hx (Finset.mem_powerset.mp h₁ h)
    have hx₂ : x ∉ S₂ := fun h ↦ hx (Finset.mem_powerset.mp h₂ h)
    ext y; have hy := Finset.ext_iff.mp heq y; simp only [Finset.mem_insert] at hy
    by_cases hyx : y = x
    · subst hyx; simp [hx₁, hx₂]
    · simpa [hyx] using hy
  rw [Finset.powerset_insert A x, Finset.sum_union hdisj, Finset.sum_image hinj,
    ← Finset.sum_add_distrib]

/-- Prefix-invariant induction principle for `runCompDP` along a valid composition order. -/
theorem runCompDP_fold {V ι R : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι] [AddCommMonoid R]
    (sys : CompDPSystem V ι R) (inv : CompTrace V → (ι →₀ R))
    (hinit : inv ⟨∅, ∅, ∅⟩ = sys.init)
    (hstep : ∀ {G : SimpleGraph V} [DecidableRel G.Adj] {st : CompTrace V}
      {tok : CompToken V} {rem : List (CompToken V)}, ValidPrefix G st (tok :: rem) →
      (match tok with
        | .addVertex v => stepDPTable (sys.addVertex v) (inv st)
        | .delVertex v => stepDPTable (sys.delVertex v) (inv st)
        | .addEdge e => stepDPTable (sys.addEdge e) (inv st)) = inv (stepCompTrace st tok))
    {G : SimpleGraph V} [DecidableRel G.Adj] {ord : List (CompToken V)}
    (hord : IsCompositionOrder G ord) :
    ∃ st : CompTrace V, ValidPrefix G st [] ∧ runCompDP sys ord = inv st := by
  rw [runCompDP_eq_foldl, ← hinit]
  suffices hgen : ∀ (rem : List (CompToken V)) (st : CompTrace V), ValidPrefix G st rem →
      ∃ st' : CompTrace V, ValidPrefix G st' [] ∧ rem.foldl (fun Z tok ↦ match tok with
        | .addVertex v => stepDPTable (sys.addVertex v) Z
        | .delVertex v => stepDPTable (sys.delVertex v) Z
        | .addEdge e => stepDPTable (sys.addEdge e) Z) (inv st) = inv st' from
    hgen ord ⟨∅, ∅, ∅⟩ hord.validPrefix_init
  intro rem; induction rem with
  | nil => intro st hp; exact ⟨st, hp, rfl⟩
  | cons tok _ ih =>
    intro st hp; have ⟨hp', _⟩ := hp.step
    simp only [List.foldl_cons, hstep hp]; exact ih (stepCompTrace st tok) hp'

end CompositionDP

section WorkedExamplesSec3

/-- **Figure 4**: 10-vertex, 9-edge subdivided 3-claw graph on `{v₁, …, v₁₀}` (`0,…,9 : Fin 10`). -/
@[expose] def fig4Graph : SimpleGraph (Fin 10) :=
  graphOfEdges 10 [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (2, 7), (3, 8), (3, 9)]

instance instDecidableAdjFig4Graph : DecidableRel fig4Graph.Adj := decidableAdjGraphOfEdges _ _

/-- **Figure 5**: 8-bag path decomposition of `fig4Graph` of width `2` (`pw = 2`). -/
@[expose] def fig5PathDecomp : Fin 8 → Finset (Fin 10)
  | 0 => {1, 4} | 1 => {1, 5} | 2 => {1, 0} | 3 => {0, 2}
  | 4 => {0, 2, 6} | 5 => {0, 2, 7} | 6 => {0, 3, 8} | 7 => {0, 3, 9}

/-- **Figure 5 verification**: `fig5PathDecomp` is a width-`2` path decomposition of `fig4Graph`. -/
theorem fig4_isPathDecompositionOfWidthLe :
    fig4Graph.IsPathDecompositionOfWidthLe (fun i ↦ (fig5PathDecomp i : Set (Fin 10))) 2 := by
  classical
  refine ⟨⟨by omega, ?_, ?_, ?_⟩, ?_⟩
  · ext v; simp only [Set.mem_iUnion, Finset.mem_coe, Set.mem_univ, iff_true]; fin_cases v
    all_goals first
      | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩
      | exact ⟨3, by decide⟩ | exact ⟨4, by decide⟩ | exact ⟨5, by decide⟩
      | exact ⟨6, by decide⟩ | exact ⟨7, by decide⟩
  · intro u v hadj; fin_cases u <;> fin_cases v <;>
      first
        | exact absurd hadj (by decide) | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩
        | exact ⟨2, by decide⟩ | exact ⟨3, by decide⟩ | exact ⟨4, by decide⟩
        | exact ⟨5, by decide⟩ | exact ⟨6, by decide⟩ | exact ⟨7, by decide⟩
  · intro i j l hij hjl v ⟨hvi, hvl⟩; simp only [Finset.mem_coe] at hvi hvl ⊢
    fin_cases i <;> fin_cases j <;> fin_cases l <;> (revert hij hjl v; decide)
  · intro i; refine ⟨(fig5PathDecomp i).finite_toSet, ?_⟩
    rw [Set.ncard_coe_finset]; fin_cases i <;> decide

/-- **Figure 5 exact pathwidth**: `fig4Graph.pathwidth = 2`, proved from `fig5PathDecomp` and
the induced embedding of `SimpleGraph.subdividedClawGraph`. -/
theorem fig4Graph_pathwidth_eq_two : fig4Graph.pathwidth = 2 := by
  apply le_antisymm
  · exact SimpleGraph.pathwidth_le_iff.mpr
      ⟨8, fun i ↦ (fig5PathDecomp i : Set (Fin 10)), fig4_isPathDecompositionOfWidthLe⟩
  · let f : Unit ⊕ (Fin 3 × Bool) → Fin 10
      | .inl () => 0 | .inr (0, false) => 1 | .inr (0, true) => 4 | .inr (1, false) => 2
      | .inr (1, true) => 6 | .inr (2, false) => 3 | .inr (2, true) => 8
    let emb : SimpleGraph.subdividedClawGraph ↪g fig4Graph :=
      { toEmbedding := ⟨f, by intro x y hxy; fin_cases x <;> fin_cases y <;> revert hxy <;> decide⟩
        map_rel_iff' := by intro x y; fin_cases x <;> fin_cases y <;> decide }
    exact SimpleGraph.pathwidth_subdividedClawGraph.symm.trans_le emb.pathwidth_le

/-- **Figure 6**: 6-vertex, 7-edge graph on `{v₁, …, v₆}` (`0, …, 5 : Fin 6`). -/
@[expose] def fig6Graph : SimpleGraph (Fin 6) :=
  graphOfEdges 6 [(0, 1), (1, 2), (0, 2), (1, 3), (3, 4), (3, 5), (4, 5)]

instance instDecidableAdjFig6Graph : DecidableRel fig6Graph.Adj := decidableAdjGraphOfEdges _ _

/-- **Section 3.2 nice path order of Figure 6**:
`(+v₁, +v₃, +v₂, -v₁, -v₃, +v₄, -v₂, +v₅, +v₆, -v₄, -v₅, -v₆)`. -/
@[expose] def fig6NiceOrder : List (SignedVertex (Fin 6)) :=
  [.intro 0, .intro 2, .intro 1, .forget 0, .forget 2, .intro 3,
   .forget 1, .intro 4, .intro 5, .forget 3, .forget 4, .forget 5]

/-- **Section 3.2 composition order of Figure 6**:
`(+v₁, +v₃, {v₁,v₃}, +v₂, {v₁,v₂}, {v₂,v₃}, -v₁, -v₃, +v₄, {v₂,v₄}, -v₂, +v₅, {v₄,v₅}, +v₆,`
` {v₄,v₆}, -v₄, {v₅,v₆}, -v₅, -v₆)`. -/
@[expose] def fig6CompOrder : List (CompToken (Fin 6)) :=
  [.addVertex 0, .addVertex 2, .addEdge s(0, 2), .addVertex 1, .addEdge s(0, 1), .addEdge s(1, 2),
   .delVertex 0, .delVertex 2, .addVertex 3, .addEdge s(1, 3), .delVertex 1, .addVertex 4,
   .addEdge s(3, 4), .addVertex 5, .addEdge s(3, 5), .delVertex 3, .addEdge s(4, 5),
   .delVertex 4, .delVertex 5]

/-- `fig6CompOrder` is a valid composition order of `fig6Graph` of length `19 = 2·6 + 7`. -/
theorem fig6_isCompositionOrder : IsCompositionOrder fig6Graph fig6CompOrder := by
  have hedge_eq : fig6Graph.edgeFinset =
      {s(0, 1), s(1, 2), s(0, 2), s(1, 3), s(3, 4), s(3, 5), s(4, 5)} := by
    ext e; induction e using Sym2.ind with | h a b => fin_cases a <;> fin_cases b <;> decide
  rw [isCompositionOrder_iff]
  refine ⟨?_, fun v ↦ by fin_cases v <;> simp [fig6CompOrder], ?_, ?_⟩
  · rw [hedge_eq, List.perm_ext_iff_of_nodup (by decide) (Finset.nodup_toList _)]; intro x
    simp only [List.filterMap, CompToken.toEdge?_addVertex, CompToken.toEdge?_delVertex,
      CompToken.toEdge?_addEdge, fig6CompOrder, Finset.mem_toList, Finset.mem_insert,
      Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false]; tauto
  · intro i e hi u hu; rcases (by omega : i < 19 ∨ 19 ≤ i) with hi' | hi'
    · interval_cases i <;>
        simp only [fig6CompOrder, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq, CompToken.addEdge.injEq, reduceCtorEq] at hi <;>
        subst hi <;> rcases Sym2.mem_iff.mp hu with rfl | rfl <;> refine ⟨?_, ?_⟩
      all_goals first
        | exact ⟨0, by omega, rfl⟩ | exact ⟨1, by omega, rfl⟩ | exact ⟨3, by omega, rfl⟩
        | exact ⟨8, by omega, rfl⟩ | exact ⟨11, by omega, rfl⟩ | exact ⟨13, by omega, rfl⟩
        | exact ⟨6, by omega, rfl⟩ | exact ⟨7, by omega, rfl⟩ | exact ⟨10, by omega, rfl⟩
        | exact ⟨15, by omega, rfl⟩ | exact ⟨17, by omega, rfl⟩ | exact ⟨18, by omega, rfl⟩
    · simp_all [fig6CompOrder]
  · intro a c v ha hc
    have hlt : ∀ {n x}, fig6CompOrder[n]? = some x → n < 19 := fun {n _} h ↦ by
      by_contra hg; rw [List.getElem?_eq_none (by simp [fig6CompOrder]; omega)] at h; cases h
    have ha19 := hlt ha; have hc19 := hlt hc
    fin_cases v <;>
      · interval_cases a <;> simp [fig6CompOrder] at ha
        interval_cases c <;> simp [fig6CompOrder] at hc; omega

/-- `fig6NiceOrder` is a valid signed nice path order of `fig6Graph`. -/
theorem fig6_isNicePathOrder : IsNicePathOrder fig6Graph fig6NiceOrder := by
  have h : fig6NiceOrder = fig6CompOrder.filterMap CompToken.toSignedVertex? := by
    simp only [fig6NiceOrder, fig6CompOrder, List.filterMap, CompToken.toSignedVertex?_addVertex,
      CompToken.toSignedVertex?_delVertex, CompToken.toSignedVertex?_addEdge]
  exact h ▸ fig6_isCompositionOrder.isNicePathOrder

end WorkedExamplesSec3

end Papers.arxiv_2509_16816
