module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R Keerthan, B Srivathsan, R Venkatesh,
   Sagar Verma, "Deterministic Suffix-reading Automata", arXiv:2505.09353,
   https://arxiv.org/abs/2505.09353. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_09353.ComplexityGadget
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card

/-!
# Forward Vertex-Cover-to-DSA Construction and Full Gadget Equivalence (Section 7)

Given a vertex cover `C` of size `≤ k'` in an `n`-vertex graph `(Fin n, edges)`, this module
constructs an explicit language-equivalent DSA `coverDSA` for `gadgetDFAInstance n edges k'` of
total size `≤ (k' + 1) * 2θ + (2θ - 1)`, and combines it with `gadgetDFAInstance_reverse` to
establish the full iff `gadgetDFAInstance_mem_iff`.
-/

public section

namespace Papers.arxiv_2505_09353

private inductive GadgetQ {n : ℕ} (C : Finset (Fin n)) : Type
  | init : GadgetQ C
  | acc : GadgetQ C
  | sink : GadgetQ C
  | vtx : { v : Fin n // v ∈ C } → GadgetQ C
  deriving DecidableEq

private def gadgetQEquiv {n : ℕ} (C : Finset (Fin n)) :
    GadgetQ C ≃ Fin 3 ⊕ { v : Fin n // v ∈ C } where
  toFun
    | .init => Sum.inl 0
    | .acc => Sum.inl 1
    | .sink => Sum.inl 2
    | .vtx v => Sum.inr v
  invFun
    | Sum.inl ⟨0, _⟩ => .init
    | Sum.inl ⟨1, _⟩ => .acc
    | Sum.inl ⟨2, _⟩ => .sink
    | Sum.inr v => .vtx v
  left_inv q := by cases q <;> rfl
  right_inv s := by
    rcases s with ⟨i, hi⟩ | v
    · interval_cases i <;> rfl
    · rfl

private local instance instFintypeGadgetQ {n : ℕ} (C : Finset (Fin n)) : Fintype (GadgetQ C) :=
  Fintype.ofEquiv _ (gadgetQEquiv C).symm

private theorem card_gadgetQ {n : ℕ} (C : Finset (Fin n)) :
    Fintype.card (GadgetQ C) = C.card + 3 := by
  rw [Fintype.card_congr (gadgetQEquiv C), Fintype.card_sum, Fintype.card_fin,
    Fintype.card_coe]
  omega

/-- Adjacent vertex of `u` along edge `e` (if `e` is incident to `u`), as `Option (Fin n)`. -/
private def edgeOtherFin {n : ℕ} {edges : List (ℕ × ℕ)}
    (hedges_wf : ∀ e ∈ edges, e.1 < e.2 ∧ e.2 < n)
    (e : Fin edges.length) (u : Fin n) : Option (Fin n) :=
  let ep := edges[e.val]
  have hwf := hedges_wf ep (List.getElem_mem e.isLt)
  if ep.1 = u.val then some ⟨ep.2, hwf.2⟩
  else if ep.2 = u.val then some ⟨ep.1, by omega⟩
  else none

private theorem gStep_v_symE_eq_edgeOther {n : ℕ} {edges : List (ℕ × ℕ)} {kPrime : ℕ}
    (hedges_wf : ∀ e ∈ edges, e.1 < e.2 ∧ e.2 < n) (u : Fin n) (e : Fin edges.length) :
    (gadgetDFAInstance n edges kPrime).toDFA.step (gStateV n edges kPrime u)
      (gSymE n edges kPrime e) =
      match edgeOtherFin hedges_wf e u with
      | some w => gStateV n edges kPrime w
      | none => gStateSink n edges kPrime := by
  dsimp only [edgeOtherFin]
  split_ifs with h1 h2
  · have hwf := hedges_wf edges[e.val] (List.getElem_mem e.isLt)
    exact gStep_v_symE_fst hedges_wf u ⟨edges[e.val].2, hwf.2⟩ e (Prod.ext h1 rfl)
  · have hwf := hedges_wf edges[e.val] (List.getElem_mem e.isLt)
    exact gStep_v_symE_snd hedges_wf u ⟨edges[e.val].1, by omega⟩ e (Prod.ext rfl h2)
  · exact gStep_v_symE_other hedges_wf u e h1 h2

private theorem edgeOtherFin_mem_cover {n : ℕ} {edges : List (ℕ × ℕ)}
    (hedges_wf : ∀ e ∈ edges, e.1 < e.2 ∧ e.2 < n)
    {C : Finset (Fin n)}
    (hC_vc : ∀ e ∈ edges, (∃ u ∈ C, u.val = e.1) ∨ (∃ v ∈ C, v.val = e.2))
    {e : Fin edges.length} {u w : Fin n} (hu : u ∉ C)
    (ho : edgeOtherFin hedges_wf e u = some w) : w ∈ C := by
  dsimp only [edgeOtherFin] at ho
  have hmem := List.getElem_mem e.isLt
  rcases hC_vc _ hmem with ⟨x, hxC, hx⟩ | ⟨y, hyC, hy⟩
  · split_ifs at ho with h1 h2
    · exact absurd ((Fin.ext (h1.symm.trans hx.symm) : u = x) ▸ hxC) hu
    · injection ho with hw; subst hw
      have : (⟨edges[e.val].1, by have := hedges_wf _ hmem; omega⟩ : Fin n) = x :=
        Fin.ext hx.symm
      rwa [this]
  · split_ifs at ho with h1 h2
    · injection ho with hw; subst hw
      have : (⟨edges[e.val].2, (hedges_wf _ hmem).2⟩ : Fin n) = y := Fin.ext hy.symm
      rwa [this]
    · exact absurd ((Fin.ext (h2.symm.trans hy.symm) : u = y) ▸ hyC) hu

/-- Length-1 transitions of the cover DSA `A_C`. -/
private def coverStep1 {n : ℕ} {edges : List (ℕ × ℕ)} {kPrime : ℕ}
    (hedges_wf : ∀ e ∈ edges, e.1 < e.2 ∧ e.2 < n)
    (C : Finset (Fin n)) (q : GadgetQ C)
    (a : Fin (gadgetDFAInstance n edges kPrime).numAlpha) : Option (GadgetQ C) :=
  match q with
  | .acc => none
  | .sink => none
  | .init =>
    if ha : a.val < n then
      if hv : (⟨a.val, ha⟩ : Fin n) ∈ C then some (.vtx ⟨⟨a.val, ha⟩, hv⟩) else none
    else some .sink
  | .vtx ⟨v, _⟩ =>
    if ha1 : a.val < n then some .sink
    else if ha2 : a.val < n + edges.length then
      match edgeOtherFin hedges_wf ⟨a.val - n, by omega⟩ v with
      | some w => if hw : w ∈ C then some (.vtx ⟨w, hw⟩) else none
      | none => some .sink
    else if a.val = n + edges.length then some .acc
    else some .sink

/-- Length-2 transitions of the cover DSA `A_C`. -/
private def coverStep2 {n : ℕ} {edges : List (ℕ × ℕ)} {kPrime : ℕ}
    (hedges_wf : ∀ e ∈ edges, e.1 < e.2 ∧ e.2 < n)
    {C : Finset (Fin n)}
    (hC_vc : ∀ e ∈ edges, (∃ u ∈ C, u.val = e.1) ∨ (∃ v ∈ C, v.val = e.2))
    (q : GadgetQ C)
    (a b : Fin (gadgetDFAInstance n edges kPrime).numAlpha) : Option (GadgetQ C) :=
  match q with
  | .acc => none
  | .sink => none
  | .init =>
    if ha : a.val < n then
      if hu : (⟨a.val, ha⟩ : Fin n) ∈ C then none
      else
        if hb1 : b.val < n then some .sink
        else if hb2 : b.val < n + edges.length then
          match ho : edgeOtherFin hedges_wf ⟨b.val - n, by omega⟩ ⟨a.val, ha⟩ with
          | some w => some (.vtx ⟨w, edgeOtherFin_mem_cover hedges_wf hC_vc hu ho⟩)
          | none => none
        else if b.val = n + edges.length then some .acc
        else none
    else none
  | .vtx ⟨v, _⟩ =>
    if ha1 : n ≤ a.val then
      if ha2 : a.val < n + edges.length then
        match edgeOtherFin hedges_wf ⟨a.val - n, by omega⟩ v with
        | some u =>
          if hu : u ∈ C then none
          else if hb1 : n ≤ b.val then
            if hb2 : b.val < n + edges.length then
              match ho : edgeOtherFin hedges_wf ⟨b.val - n, by omega⟩ u with
              | some w => some (.vtx ⟨w, edgeOtherFin_mem_cover hedges_wf hC_vc hu ho⟩)
              | none => some .sink
            else none
          else none
        | none => none
      else none
    else none

/-- The cover DSA `A_C` associated with vertex cover `C` of size `≤ k'`. -/
private def coverDSA {n : ℕ} {edges : List (ℕ × ℕ)} {kPrime : ℕ}
    (hedges_wf : ∀ e ∈ edges, e.1 < e.2 ∧ e.2 < n)
    {C : Finset (Fin n)}
    (hC_vc : ∀ e ∈ edges, (∃ u ∈ C, u.val = e.1) ∨ (∃ v ∈ C, v.val = e.2)) :
    DSA (Fin (gadgetDFAInstance n edges kPrime).numAlpha) (GadgetQ C) :=
  let α := Fin (gadgetDFAInstance n edges kPrime).numAlpha
  let tr1 : Finset (Transition α (GadgetQ C)) :=
    (Finset.univ : Finset (GadgetQ C × α)).biUnion fun qa =>
      match coverStep1 hedges_wf C qa.1 qa.2 with
      | some dst => {⟨qa.1, [qa.2], dst⟩}
      | none => ∅
  let tr2 : Finset (Transition α (GadgetQ C)) :=
    (Finset.univ : Finset (GadgetQ C × α × α)).biUnion fun qab =>
      match coverStep2 hedges_wf hC_vc qab.1 qab.2.1 qab.2.2 with
      | some dst => {⟨qab.1, [qab.2.1, qab.2.2], dst⟩}
      | none => ∅
  { init := .init
    accept := { .acc }
    transitions := tr1 ∪ tr2
    nonempty_label := by
      intro t ht
      rcases Finset.mem_union.1 ht with h1 | h2
      · obtain ⟨⟨q, a⟩, _, hmem⟩ := Finset.mem_biUnion.1 h1
        cases hc : coverStep1 hedges_wf C q a with
        | none => rw [hc] at hmem; simp at hmem
        | some dst =>
          rw [hc] at hmem; simp only [Finset.mem_singleton] at hmem; subst hmem; simp
      · obtain ⟨⟨q, a, b⟩, _, hmem⟩ := Finset.mem_biUnion.1 h2
        cases hc : coverStep2 hedges_wf hC_vc q a b with
        | none => rw [hc] at hmem; simp at hmem
        | some dst =>
          rw [hc] at hmem; simp only [Finset.mem_singleton] at hmem; subst hmem; simp
    deterministic := by
      intro t₁ ht₁ t₂ ht₂ hsrc hlbl
      have hchar : ∀ t ∈ tr1 ∪ tr2,
          (∃ a, t.label = [a] ∧ coverStep1 hedges_wf C t.src a = some t.dst) ∨
          (∃ a b, t.label = [a, b] ∧ coverStep2 hedges_wf hC_vc t.src a b = some t.dst) := by
        intro t ht
        rcases Finset.mem_union.1 ht with h1 | h2
        · obtain ⟨⟨q, a⟩, _, hmem⟩ := Finset.mem_biUnion.1 h1
          cases hc : coverStep1 hedges_wf C q a with
          | none => rw [hc] at hmem; simp at hmem
          | some dst =>
            rw [hc] at hmem; simp only [Finset.mem_singleton] at hmem; subst hmem
            exact Or.inl ⟨a, rfl, hc⟩
        · obtain ⟨⟨q, a, b⟩, _, hmem⟩ := Finset.mem_biUnion.1 h2
          cases hc : coverStep2 hedges_wf hC_vc q a b with
          | none => rw [hc] at hmem; simp at hmem
          | some dst =>
            rw [hc] at hmem; simp only [Finset.mem_singleton] at hmem; subst hmem
            exact Or.inr ⟨a, b, rfl, hc⟩
      rcases hchar t₁ ht₁ with ⟨a₁, hl₁, hc₁⟩ | ⟨a₁, b₁, hl₁, hc₁⟩ <;>
        rcases hchar t₂ ht₂ with ⟨a₂, hl₂, hc₂⟩ | ⟨a₂, b₂, hl₂, hc₂⟩
      · rw [hl₁, hl₂] at hlbl; injection hlbl with ha
        rw [hsrc, ha] at hc₁; exact Option.some.inj (hc₁.symm.trans hc₂)
      · rw [hl₁, hl₂] at hlbl; cases hlbl
      · rw [hl₁, hl₂] at hlbl; cases hlbl
      · rw [hl₁, hl₂] at hlbl; injection hlbl with ha htail; injection htail with hb
        rw [hsrc, ha, hb] at hc₁; exact Option.some.inj (hc₁.symm.trans hc₂) }

private theorem mem_transitions_coverDSA {n : ℕ} {edges : List (ℕ × ℕ)} {kPrime : ℕ}
    (hedges_wf : ∀ e ∈ edges, e.1 < e.2 ∧ e.2 < n)
    {C : Finset (Fin n)}
    (hC_vc : ∀ e ∈ edges, (∃ u ∈ C, u.val = e.1) ∨ (∃ v ∈ C, v.val = e.2))
    (t : Transition (Fin (gadgetDFAInstance n edges kPrime).numAlpha) (GadgetQ C)) :
    t ∈ (coverDSA (kPrime := kPrime) hedges_wf hC_vc).transitions ↔
      (∃ a, t.label = [a] ∧ coverStep1 hedges_wf C t.src a = some t.dst) ∨
      (∃ a b, t.label = [a, b] ∧ coverStep2 hedges_wf hC_vc t.src a b = some t.dst) := by
  dsimp only [coverDSA]
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨⟨q, a⟩, h⟩ | ⟨⟨q, a, b⟩, h⟩)
    · cases hc : coverStep1 hedges_wf C q a with
      | none => rw [hc] at h; simp at h
      | some dst =>
        rw [hc] at h; simp only [Finset.mem_singleton] at h; subst h; left; exact ⟨a, rfl, hc⟩
    · cases hc : coverStep2 hedges_wf hC_vc q a b with
      | none => rw [hc] at h; simp at h
      | some dst =>
        rw [hc] at h; simp only [Finset.mem_singleton] at h; subst h; right
        exact ⟨a, b, rfl, hc⟩
  · rintro (⟨a, hl, hc⟩ | ⟨a, b, hl, hc⟩)
    · left; refine ⟨(t.src, a), ?_⟩; rw [hc]; simp only [Finset.mem_singleton]
      exact Transition.ext rfl hl rfl
    · right; refine ⟨(t.src, a, b), ?_⟩; rw [hc]; simp only [Finset.mem_singleton]
      exact Transition.ext rfl hl rfl

private theorem mem_out_coverDSA {n : ℕ} {edges : List (ℕ × ℕ)} {kPrime : ℕ}
    (hedges_wf : ∀ e ∈ edges, e.1 < e.2 ∧ e.2 < n)
    {C : Finset (Fin n)}
    (hC_vc : ∀ e ∈ edges, (∃ u ∈ C, u.val = e.1) ∨ (∃ v ∈ C, v.val = e.2))
    (q : GadgetQ C) (u : List (Fin (gadgetDFAInstance n edges kPrime).numAlpha)) :
    u ∈ (coverDSA (kPrime := kPrime) hedges_wf hC_vc).out q ↔
      (∃ a, u = [a] ∧ (coverStep1 hedges_wf C q a).isSome) ∨
      (∃ a b, u = [a, b] ∧ (coverStep2 hedges_wf hC_vc q a b).isSome) := by
  rw [DSA.mem_out]
  constructor
  · rintro ⟨dst, ht⟩
    rcases (mem_transitions_coverDSA hedges_wf hC_vc _).1 ht with ⟨a, hl, hc⟩ | ⟨a, b, hl, hc⟩
    · exact Or.inl ⟨a, hl, by rw [hc]; rfl⟩
    · exact Or.inr ⟨a, b, hl, by rw [hc]; rfl⟩
  · rintro (⟨a, rfl, hs⟩ | ⟨a, b, rfl, hs⟩)
    · obtain ⟨dst, hc⟩ := Option.isSome_iff_exists.1 hs
      exact ⟨dst, (mem_transitions_coverDSA hedges_wf hC_vc _).2 (Or.inl ⟨a, rfl, hc⟩)⟩
    · obtain ⟨dst, hc⟩ := Option.isSome_iff_exists.1 hs
      exact ⟨dst, (mem_transitions_coverDSA hedges_wf hC_vc _).2 (Or.inr ⟨a, b, rfl, hc⟩)⟩

private theorem coverDSA_isMove_one {n : ℕ} {edges : List (ℕ × ℕ)} {kPrime : ℕ}
    (hedges_wf : ∀ e ∈ edges, e.1 < e.2 ∧ e.2 < n)
    {C : Finset (Fin n)}
    (hC_vc : ∀ e ∈ edges, (∃ u ∈ C, u.val = e.1) ∨ (∃ v ∈ C, v.val = e.2))
    {q dst : GadgetQ C} {a : Fin (gadgetDFAInstance n edges kPrime).numAlpha}
    (hc : coverStep1 hedges_wf C q a = some dst) :
    (coverDSA (kPrime := kPrime) hedges_wf hC_vc).IsMove ⟨q, [a], dst⟩ [a] := by
  refine ⟨(mem_transitions_coverDSA hedges_wf hC_vc _).2 (Or.inl ⟨a, rfl, hc⟩), ?_, ?_⟩
  · refine ⟨DSA.mem_out.2 ⟨dst,
        (mem_transitions_coverDSA hedges_wf hC_vc _).2 (Or.inl ⟨a, rfl, hc⟩)⟩,
      List.suffix_refl [a], fun l _ hls => hls.length_le⟩
  · intro u hu hne l hl hlu
    have hu' : u = [] := by
      cases u with
      | nil => rfl
      | cons x xs =>
        obtain ⟨t, ht⟩ := hu; injection ht with hx hrest
        cases xs with
        | nil => exact absurd (congrArg (fun z => [z]) hx) hne
        | cons _ _ => cases hrest
    subst hu'
    exact (coverDSA (kPrime := kPrime) hedges_wf hC_vc).ne_nil_of_mem_out hl
      (List.suffix_nil.1 hlu)

private theorem coverDSA_isMove_two {n : ℕ} {edges : List (ℕ × ℕ)} {kPrime : ℕ}
    (hedges_wf : ∀ e ∈ edges, e.1 < e.2 ∧ e.2 < n)
    {C : Finset (Fin n)}
    (hC_vc : ∀ e ∈ edges, (∃ u ∈ C, u.val = e.1) ∨ (∃ v ∈ C, v.val = e.2))
    {q dst : GadgetQ C} {a b : Fin (gadgetDFAInstance n edges kPrime).numAlpha}
    (hno1 : coverStep1 hedges_wf C q a = none)
    (hc2 : coverStep2 hedges_wf hC_vc q a b = some dst) :
    (coverDSA (kPrime := kPrime) hedges_wf hC_vc).IsMove ⟨q, [a, b], dst⟩ [a, b] := by
  refine ⟨(mem_transitions_coverDSA hedges_wf hC_vc _).2 (Or.inr ⟨a, b, rfl, hc2⟩), ?_, ?_⟩
  · refine ⟨DSA.mem_out.2 ⟨dst,
        (mem_transitions_coverDSA hedges_wf hC_vc _).2 (Or.inr ⟨a, b, rfl, hc2⟩)⟩,
      List.suffix_refl [a, b], fun l _ hls => hls.length_le⟩
  · intro u hu hne l hl hlu
    have hu_cases : u = [] ∨ u = [a] := by
      rcases hu with ⟨t, ht⟩
      cases u with
      | nil => exact Or.inl rfl
      | cons x xs =>
        injection ht with hx hrest
        cases xs with
        | nil => exact Or.inr (congrArg (fun z => [z]) hx)
        | cons y ys =>
          injection hrest with hy hrest2
          cases ys with
          | nil => exact absurd (by rw [hx, hy]) hne
          | cons _ _ => cases hrest2
    rcases hu_cases with rfl | rfl
    · exact (coverDSA (kPrime := kPrime) hedges_wf hC_vc).ne_nil_of_mem_out hl
        (List.suffix_nil.1 hlu)
    · rcases (mem_out_coverDSA hedges_wf hC_vc q l).1 hl with ⟨c, rfl, hs⟩ | ⟨c, d, rfl, _⟩
      · have hc : c = a := by
          obtain ⟨pre, hpre⟩ := hlu
          cases pre with
          | nil => injection hpre
          | cons _ _ => have := congrArg List.length hpre; simp at this
        subst hc; rw [hno1] at hs; cases hs
      · have := hlu.length_le; simp at this

private theorem coverDSA_isMove_skip_one {n : ℕ} {edges : List (ℕ × ℕ)} {kPrime : ℕ}
    (hedges_wf : ∀ e ∈ edges, e.1 < e.2 ∧ e.2 < n)
    {C : Finset (Fin n)}
    (hC_vc : ∀ e ∈ edges, (∃ u ∈ C, u.val = e.1) ∨ (∃ v ∈ C, v.val = e.2))
    {q dst : GadgetQ C} {a b : Fin (gadgetDFAInstance n edges kPrime).numAlpha}
    (hno1 : coverStep1 hedges_wf C q a = none)
    (hno2 : coverStep2 hedges_wf hC_vc q a b = none)
    (hc1 : coverStep1 hedges_wf C q b = some dst) :
    (coverDSA (kPrime := kPrime) hedges_wf hC_vc).IsMove ⟨q, [b], dst⟩ [a, b] := by
  refine ⟨(mem_transitions_coverDSA hedges_wf hC_vc _).2 (Or.inl ⟨b, rfl, hc1⟩), ?_, ?_⟩
  · refine ⟨DSA.mem_out.2 ⟨dst,
        (mem_transitions_coverDSA hedges_wf hC_vc _).2 (Or.inl ⟨b, rfl, hc1⟩)⟩,
      ⟨[a], rfl⟩, fun l hl hls => ?_⟩
    rcases (mem_out_coverDSA hedges_wf hC_vc q l).1 hl with ⟨c, rfl, _⟩ | ⟨c, d, rfl, hs⟩
    · exact le_refl 1
    · have heq : [c, d] = [a, b] := by
        obtain ⟨pre, hpre⟩ := hls
        cases pre with
        | nil => exact hpre
        | cons _ _ => have := congrArg List.length hpre; simp at this
      injection heq with hca hrest; injection hrest with hdb
      subst hca; subst hdb; rw [hno2] at hs; cases hs
  · intro u hu hne l hl hlu
    have hu_cases : u = [] ∨ u = [a] := by
      rcases hu with ⟨t, ht⟩
      cases u with
      | nil => exact Or.inl rfl
      | cons x xs =>
        injection ht with hx hrest
        cases xs with
        | nil => exact Or.inr (congrArg (fun z => [z]) hx)
        | cons y ys =>
          injection hrest with hy hrest2
          cases ys with
          | nil => exact absurd (by rw [hx, hy]) hne
          | cons _ _ => cases hrest2
    rcases hu_cases with rfl | rfl
    · exact (coverDSA (kPrime := kPrime) hedges_wf hC_vc).ne_nil_of_mem_out hl
        (List.suffix_nil.1 hlu)
    · rcases (mem_out_coverDSA hedges_wf hC_vc q l).1 hl with ⟨c, rfl, hs⟩ | ⟨c, d, rfl, _⟩
      · have hc : c = a := by
          obtain ⟨pre, hpre⟩ := hlu
          cases pre with
          | nil => injection hpre
          | cons _ _ => have := congrArg List.length hpre; simp at this
        subst hc; rw [hno1] at hs; cases hs
      · have := hlu.length_le; simp at this

private theorem coverDSA_hasNoMovePrefix_singleton {n : ℕ} {edges : List (ℕ × ℕ)} {kPrime : ℕ}
    (hedges_wf : ∀ e ∈ edges, e.1 < e.2 ∧ e.2 < n)
    {C : Finset (Fin n)}
    (hC_vc : ∀ e ∈ edges, (∃ u ∈ C, u.val = e.1) ∨ (∃ v ∈ C, v.val = e.2))
    {q : GadgetQ C} {a : Fin (gadgetDFAInstance n edges kPrime).numAlpha}
    (hno1 : coverStep1 hedges_wf C q a = none) :
    (coverDSA (kPrime := kPrime) hedges_wf hC_vc).HasNoMovePrefix q [a] := by
  rw [DSA.hasNoMovePrefix_iff]
  intro p hp l hl hlp
  rcases (mem_out_coverDSA hedges_wf hC_vc q l).1 hl with ⟨c, rfl, hs⟩ | ⟨c, d, rfl, _⟩
  · have hp_eq : p = [a] :=
      eq_of_isPrefix_of_length_eq hp (List.prefix_refl [a]) (le_antisymm hp.length_le hlp.length_le)
    subst hp_eq
    have hca : c = a := by
      obtain ⟨pre, hpre⟩ := hlp
      cases pre with
      | nil => injection hpre
      | cons _ _ => have := congrArg List.length hpre; simp at this
    subst hca; rw [hno1] at hs; cases hs
  · have := hlp.length_le.trans hp.length_le; simp at this

private def coverStateMap {n : ℕ} {edges : List (ℕ × ℕ)} {kPrime : ℕ} {C : Finset (Fin n)} :
    GadgetQ C → Fin (gadgetDFAInstance n edges kPrime).numStates
  | .init => gStateInit n edges kPrime
  | .acc => gStateAcc n edges kPrime
  | .sink => gStateSink n edges kPrime
  | .vtx ⟨v, _⟩ => gStateV n edges kPrime v

/-- Exact statewise language equivalence between `coverDSA` and `(gadgetDFAInstance ...).toDFA`. -/
private theorem coverDSA_acceptsFrom {n : ℕ} {edges : List (ℕ × ℕ)} {kPrime : ℕ}
    (hedges_wf : ∀ e ∈ edges, e.1 < e.2 ∧ e.2 < n)
    {C : Finset (Fin n)}
    (hC_vc : ∀ e ∈ edges, (∃ u ∈ C, u.val = e.1) ∨ (∃ v ∈ C, v.val = e.2))
    (w : List (Fin (gadgetDFAInstance n edges kPrime).numAlpha)) (q : GadgetQ C) :
    w ∈ (coverDSA (kPrime := kPrime) hedges_wf hC_vc).AcceptsFrom q ↔
      w ∈ (gadgetDFAInstance n edges kPrime).toDFA.acceptsFrom (coverStateMap q) := by
  induction hlen : w.length using Nat.strong_induction_on generalizing w q with
  | ind m ih =>
    cases q with
    | acc =>
      rw [coverStateMap, gAcceptsFrom_acc hedges_wf]
      have hstop : (coverDSA (kPrime := kPrime) hedges_wf hC_vc).HasNoMovePrefix .acc w := by
        rw [DSA.hasNoMovePrefix_iff]
        intro _ _ l hl _
        rcases (mem_out_coverDSA hedges_wf hC_vc .acc l).1 hl with ⟨_, _, hs⟩ | ⟨_, _, _, hs⟩ <;>
          simp [coverStep1, coverStep2] at hs
      rw [DSA.mem_acceptsFrom_of_hasNoMovePrefix hstop]
      simp [coverDSA]
    | sink =>
      rw [coverStateMap]
      have hstop : (coverDSA (kPrime := kPrime) hedges_wf hC_vc).HasNoMovePrefix .sink w := by
        rw [DSA.hasNoMovePrefix_iff]
        intro _ _ l hl _
        rcases (mem_out_coverDSA hedges_wf hC_vc .sink l).1 hl with ⟨_, _, hs⟩ | ⟨_, _, _, hs⟩ <;>
          simp [coverStep1, coverStep2] at hs
      rw [DSA.mem_acceptsFrom_of_hasNoMovePrefix hstop]
      have hnoM := gAcceptsFrom_sink (n := n) (edges := edges) (kPrime := kPrime) hedges_wf w
      simp [coverDSA, hnoM]
    | init =>
      cases w with
      | nil =>
        rw [DSA.mem_acceptsFrom_nil, DFA.mem_acceptsFrom, DFA.evalFrom_nil, coverStateMap,
          gAccept_iff]
        have hne : gStateInit n edges kPrime ≠ gStateAcc n edges kPrime := by
          intro h; have := congrArg Fin.val h; simp [gStateInit_val, gStateAcc_val] at this
        simp [coverDSA, hne]
      | cons a rest =>
        by_cases ha : a.val < n
        · let u : Fin n := ⟨a.val, ha⟩
          have ha_eq : a = gSymV n edges kPrime u := Fin.ext (gSymV_val n edges kPrime u).symm
          by_cases hu : u ∈ C
          · have hc1 : coverStep1 hedges_wf C .init a = some (.vtx ⟨u, hu⟩) := by
              simp [coverStep1, ha, u, hu]
            have hmv := coverDSA_isMove_one hedges_wf hC_vc hc1
            change [a] ++ rest ∈ _ ↔ _
            rw [DSA.mem_acceptsFrom_of_isMove rfl hmv]
            have hih := ih rest.length (by simp at hlen; omega) rest (.vtx ⟨u, hu⟩) rfl
            rw [hih, DFA.mem_acceptsFrom, DFA.mem_acceptsFrom, DFA.evalFrom_cons]
            dsimp only [coverStateMap]
            rw [ha_eq, gStep_init_symV hedges_wf u]
          · have hno1 : coverStep1 hedges_wf C .init a = none := by
              simp [coverStep1, ha, u, hu]
            cases rest with
            | nil =>
              rw [DSA.mem_acceptsFrom_of_hasNoMovePrefix
                (coverDSA_hasNoMovePrefix_singleton hedges_wf hC_vc hno1)]
              rw [DFA.mem_acceptsFrom, coverStateMap, DFA.evalFrom_cons, ha_eq,
                gStep_init_symV hedges_wf u, DFA.evalFrom_nil, gAccept_iff]
              have hne : gStateV n edges kPrime u ≠ gStateAcc n edges kPrime := by
                intro h; have := congrArg Fin.val h; simp [gStateV_val, gStateAcc_val] at this
                omega
              simp [hne]
            | cons b rest' =>
              change [a, b] ++ rest' ∈ _ ↔ _
              by_cases hb1 : b.val < n
              · have hc2 : coverStep2 hedges_wf hC_vc .init a b = some .sink := by
                  simp [coverStep2, ha, u, hu, hb1]
                have hmv := coverDSA_isMove_two hedges_wf hC_vc hno1 hc2
                rw [DSA.mem_acceptsFrom_of_isMove rfl hmv]
                have hih := ih rest'.length (by simp at hlen; omega) rest' .sink rfl
                rw [hih, DFA.mem_acceptsFrom, DFA.mem_acceptsFrom, DFA.evalFrom_cons]
                dsimp only [coverStateMap]
                rw [ha_eq, gStep_init_symV hedges_wf u, DFA.evalFrom_cons,
                  show b = gSymV n edges kPrime ⟨b.val, hb1⟩ from
                    Fin.ext (gSymV_val n edges kPrime ⟨b.val, hb1⟩).symm,
                  gStep_v_symV hedges_wf u ⟨b.val, hb1⟩]
              · by_cases hb2 : b.val < n + edges.length
                · let eIdx : Fin edges.length := ⟨b.val - n, by omega⟩
                  have hb_eq : b = gSymE n edges kPrime eIdx := by
                    apply Fin.ext; rw [gSymE_val]; dsimp only [eIdx]; omega
                  cases ho : edgeOtherFin hedges_wf eIdx u with
                  | some wv =>
                    have hwC : wv ∈ C := edgeOtherFin_mem_cover hedges_wf hC_vc hu ho
                    have hc2 : coverStep2 hedges_wf hC_vc .init a b = some (.vtx ⟨wv, hwC⟩) := by
                      dsimp only [coverStep2]
                      simp only [ha, ↓reduceDIte, u, hu, hb1, hb2]
                      split
                      · rename_i w' ho'
                        have := ho.symm.trans ho'; injection this with hww; subst hww; rfl
                      · rename_i ho'; rw [ho] at ho'; cases ho'
                    have hmv := coverDSA_isMove_two hedges_wf hC_vc hno1 hc2
                    rw [DSA.mem_acceptsFrom_of_isMove rfl hmv]
                    have hih := ih rest'.length (by simp at hlen; omega) rest' (.vtx ⟨wv, hwC⟩) rfl
                    rw [hih, DFA.mem_acceptsFrom, DFA.mem_acceptsFrom, DFA.evalFrom_cons]
                    dsimp only [coverStateMap]
                    rw [ha_eq, gStep_init_symV hedges_wf u, DFA.evalFrom_cons,
                      hb_eq, gStep_v_symE_eq_edgeOther hedges_wf u eIdx, ho]
                  | none =>
                    have hno2 : coverStep2 hedges_wf hC_vc .init a b = none := by
                      dsimp only [coverStep2]
                      simp only [ha, ↓reduceDIte, u, hu, hb1, hb2]
                      split
                      · rename_i _ ho'; rw [ho] at ho'; cases ho'
                      · rfl
                    have hc1b : coverStep1 hedges_wf C .init b = some .sink := by
                      simp [coverStep1, hb1]
                    have hmv := coverDSA_isMove_skip_one hedges_wf hC_vc hno1 hno2 hc1b
                    rw [DSA.mem_acceptsFrom_of_isMove rfl hmv]
                    have hih := ih rest'.length (by simp at hlen; omega) rest' .sink rfl
                    rw [hih, DFA.mem_acceptsFrom, DFA.mem_acceptsFrom, DFA.evalFrom_cons]
                    dsimp only [coverStateMap]
                    rw [ha_eq, gStep_init_symV hedges_wf u, DFA.evalFrom_cons,
                      hb_eq, gStep_v_symE_eq_edgeOther hedges_wf u eIdx, ho]
                · by_cases hb3 : b.val = n + edges.length
                  · have hc2 : coverStep2 hedges_wf hC_vc .init a b = some .acc := by
                      simp [coverStep2, ha, u, hu, hb3]
                    have hmv := coverDSA_isMove_two hedges_wf hC_vc hno1 hc2
                    rw [DSA.mem_acceptsFrom_of_isMove rfl hmv]
                    have hih := ih rest'.length (by simp at hlen; omega) rest' .acc rfl
                    rw [hih, DFA.mem_acceptsFrom, DFA.mem_acceptsFrom, DFA.evalFrom_cons]
                    dsimp only [coverStateMap]
                    rw [ha_eq, gStep_init_symV hedges_wf u, DFA.evalFrom_cons,
                      show b = gSymDollar n edges kPrime from
                        Fin.ext (hb3.trans (gSymDollar_val n edges kPrime).symm),
                      gStep_v_symDollar hedges_wf u]
                  · have hno2 : coverStep2 hedges_wf hC_vc .init a b = none := by
                      simp [coverStep2, ha, u, hu, hb1, hb2, hb3]
                    have hc1b : coverStep1 hedges_wf C .init b = some .sink := by
                      simp [coverStep1, hb1]
                    have hmv := coverDSA_isMove_skip_one hedges_wf hC_vc hno1 hno2 hc1b
                    rw [DSA.mem_acceptsFrom_of_isMove rfl hmv]
                    have hih := ih rest'.length (by simp at hlen; omega) rest' .sink rfl
                    have hblt : b.val < n + edges.length + 1 + gadgetTheta n edges.length := by
                      rw [← gadgetDFAInstance_numAlpha n edges kPrime]; exact b.isLt
                    let dIdx : Fin (gadgetTheta n edges.length) :=
                      ⟨b.val - (n + edges.length + 1), by omega⟩
                    have hb_eq : b = gSymD n edges kPrime dIdx := by
                      apply Fin.ext; rw [gSymD_val]; dsimp only [dIdx]; omega
                    rw [hih, DFA.mem_acceptsFrom, DFA.mem_acceptsFrom, DFA.evalFrom_cons]
                    dsimp only [coverStateMap]
                    rw [ha_eq, gStep_init_symV hedges_wf u, DFA.evalFrom_cons,
                      hb_eq, gStep_v_symD hedges_wf u dIdx]
        · have hc1 : coverStep1 hedges_wf C .init a = some .sink := by simp [coverStep1, ha]
          have hmv := coverDSA_isMove_one hedges_wf hC_vc hc1
          change [a] ++ rest ∈ _ ↔ _
          rw [DSA.mem_acceptsFrom_of_isMove rfl hmv]
          have hih := ih rest.length (by simp at hlen; omega) rest .sink rfl
          rw [hih, DFA.mem_acceptsFrom, DFA.mem_acceptsFrom, DFA.evalFrom_cons]
          dsimp only [coverStateMap]
          rw [gStep_init_nonV hedges_wf a (by omega)]
    | vtx vC =>
      rcases vC with ⟨v, hvC⟩
      cases w with
      | nil =>
        rw [DSA.mem_acceptsFrom_nil, DFA.mem_acceptsFrom, DFA.evalFrom_nil, coverStateMap,
          gAccept_iff]
        have hne : gStateV n edges kPrime v ≠ gStateAcc n edges kPrime := by
          intro h; have := congrArg Fin.val h; simp [gStateV_val, gStateAcc_val] at this; omega
        simp [coverDSA, hne]
      | cons a rest =>
        by_cases ha1 : a.val < n
        · have hc1 : coverStep1 hedges_wf C (.vtx ⟨v, hvC⟩) a = some .sink := by
            simp [coverStep1, ha1]
          have hmv := coverDSA_isMove_one hedges_wf hC_vc hc1
          change [a] ++ rest ∈ _ ↔ _
          rw [DSA.mem_acceptsFrom_of_isMove rfl hmv]
          have hih := ih rest.length (by simp at hlen; omega) rest .sink rfl
          rw [hih, DFA.mem_acceptsFrom, DFA.mem_acceptsFrom, DFA.evalFrom_cons]
          dsimp only [coverStateMap]
          rw [show a = gSymV n edges kPrime ⟨a.val, ha1⟩ from
              Fin.ext (gSymV_val n edges kPrime ⟨a.val, ha1⟩).symm,
            gStep_v_symV hedges_wf v ⟨a.val, ha1⟩]
        · by_cases ha2 : a.val < n + edges.length
          · let eIdx : Fin edges.length := ⟨a.val - n, by omega⟩
            have ha_eq : a = gSymE n edges kPrime eIdx := by
              apply Fin.ext; rw [gSymE_val]; dsimp only [eIdx]; omega
            cases ho : edgeOtherFin hedges_wf eIdx v with
            | none =>
              have hc1 : coverStep1 hedges_wf C (.vtx ⟨v, hvC⟩) a = some .sink := by
                dsimp only [coverStep1]; simp only [ha1, ↓reduceDIte, ha2]
                have heq : (⟨a.val - n, by omega⟩ : Fin edges.length) = eIdx := rfl
                rw [heq, ho]
              have hmv := coverDSA_isMove_one hedges_wf hC_vc hc1
              change [a] ++ rest ∈ _ ↔ _
              rw [DSA.mem_acceptsFrom_of_isMove rfl hmv]
              have hih := ih rest.length (by simp at hlen; omega) rest .sink rfl
              rw [hih, DFA.mem_acceptsFrom, DFA.mem_acceptsFrom, DFA.evalFrom_cons]
              dsimp only [coverStateMap]
              rw [ha_eq, gStep_v_symE_eq_edgeOther hedges_wf v eIdx, ho]
            | some u =>
              by_cases hu : u ∈ C
              · have hc1 : coverStep1 hedges_wf C (.vtx ⟨v, hvC⟩) a = some (.vtx ⟨u, hu⟩) := by
                  dsimp only [coverStep1]; simp only [ha1, ↓reduceDIte, ha2]
                  have heq : (⟨a.val - n, by omega⟩ : Fin edges.length) = eIdx := rfl
                  rw [heq, ho]; simp [hu]
                have hmv := coverDSA_isMove_one hedges_wf hC_vc hc1
                change [a] ++ rest ∈ _ ↔ _
                rw [DSA.mem_acceptsFrom_of_isMove rfl hmv]
                have hih := ih rest.length (by simp at hlen; omega) rest (.vtx ⟨u, hu⟩) rfl
                rw [hih, DFA.mem_acceptsFrom, DFA.mem_acceptsFrom, DFA.evalFrom_cons]
                dsimp only [coverStateMap]
                rw [ha_eq, gStep_v_symE_eq_edgeOther hedges_wf v eIdx, ho]
              · have hno1 : coverStep1 hedges_wf C (.vtx ⟨v, hvC⟩) a = none := by
                  dsimp only [coverStep1]; simp only [ha1, ↓reduceDIte, ha2]
                  have heq : (⟨a.val - n, by omega⟩ : Fin edges.length) = eIdx := rfl
                  rw [heq, ho]; simp [hu]
                cases rest with
                | nil =>
                  rw [DSA.mem_acceptsFrom_of_hasNoMovePrefix
                    (coverDSA_hasNoMovePrefix_singleton hedges_wf hC_vc hno1)]
                  rw [DFA.mem_acceptsFrom, coverStateMap, DFA.evalFrom_cons, ha_eq,
                    gStep_v_symE_eq_edgeOther hedges_wf v eIdx, ho, DFA.evalFrom_nil, gAccept_iff]
                  have hne : gStateV n edges kPrime u ≠ gStateAcc n edges kPrime := by
                    intro h; have := congrArg Fin.val h; simp [gStateV_val, gStateAcc_val] at this
                    omega
                  simp [hne]
                | cons b rest' =>
                  change [a, b] ++ rest' ∈ _ ↔ _
                  by_cases hb1 : b.val < n
                  · have hno2 : coverStep2 hedges_wf hC_vc (.vtx ⟨v, hvC⟩) a b = none := by
                      dsimp only [coverStep2]
                      simp only [show n ≤ a.val by omega, ↓reduceDIte, ha2]
                      have heq : (⟨a.val - n, by omega⟩ : Fin edges.length) = eIdx := rfl
                      rw [heq, ho]; simp [hu, show ¬ (n ≤ b.val) by omega]
                    have hc1b : coverStep1 hedges_wf C (.vtx ⟨v, hvC⟩) b = some .sink := by
                      simp [coverStep1, hb1]
                    have hmv := coverDSA_isMove_skip_one hedges_wf hC_vc hno1 hno2 hc1b
                    rw [DSA.mem_acceptsFrom_of_isMove rfl hmv]
                    have hih := ih rest'.length (by simp at hlen; omega) rest' .sink rfl
                    rw [hih, DFA.mem_acceptsFrom, DFA.mem_acceptsFrom, DFA.evalFrom_cons]
                    dsimp only [coverStateMap]
                    rw [ha_eq, gStep_v_symE_eq_edgeOther hedges_wf v eIdx, ho,
                      DFA.evalFrom_cons, show b = gSymV n edges kPrime ⟨b.val, hb1⟩ from
                        Fin.ext (gSymV_val n edges kPrime ⟨b.val, hb1⟩).symm,
                      gStep_v_symV hedges_wf u ⟨b.val, hb1⟩]
                  · by_cases hb2 : b.val < n + edges.length
                    · let eIdx2 : Fin edges.length := ⟨b.val - n, by omega⟩
                      have hb_eq : b = gSymE n edges kPrime eIdx2 := by
                        apply Fin.ext; rw [gSymE_val]; dsimp only [eIdx2]; omega
                      cases ho2 : edgeOtherFin hedges_wf eIdx2 u with
                      | some wv =>
                        have hwC : wv ∈ C := edgeOtherFin_mem_cover hedges_wf hC_vc hu ho2
                        have hc2 : coverStep2 hedges_wf hC_vc (.vtx ⟨v, hvC⟩) a b =
                            some (.vtx ⟨wv, hwC⟩) := by
                          dsimp only [coverStep2]
                          simp only [show n ≤ a.val by omega, ↓reduceDIte, ha2,
                            show n ≤ b.val by omega, hb2]
                          have he1 : (⟨a.val - n, by omega⟩ : Fin edges.length) = eIdx := rfl
                          rw [he1, ho]; simp only [hu, ↓reduceDIte]
                          split
                          · rename_i w' ho'
                            have := ho2.symm.trans ho'; injection this with hww; subst hww; rfl
                          · rename_i ho'; rw [ho2] at ho'; cases ho'
                        have hmv := coverDSA_isMove_two hedges_wf hC_vc hno1 hc2
                        rw [DSA.mem_acceptsFrom_of_isMove rfl hmv]
                        have hih :=
                          ih rest'.length (by simp at hlen; omega) rest' (.vtx ⟨wv, hwC⟩) rfl
                        rw [hih, DFA.mem_acceptsFrom, DFA.mem_acceptsFrom, DFA.evalFrom_cons]
                        dsimp only [coverStateMap]
                        rw [ha_eq, gStep_v_symE_eq_edgeOther hedges_wf v eIdx,
                          ho, DFA.evalFrom_cons, hb_eq,
                          gStep_v_symE_eq_edgeOther hedges_wf u eIdx2, ho2]
                      | none =>
                        have hc2 : coverStep2 hedges_wf hC_vc (.vtx ⟨v, hvC⟩) a b = some .sink := by
                          dsimp only [coverStep2]
                          simp only [show n ≤ a.val by omega, ↓reduceDIte, ha2,
                            show n ≤ b.val by omega, hb2]
                          have he1 : (⟨a.val - n, by omega⟩ : Fin edges.length) = eIdx := rfl
                          rw [he1, ho]; simp only [hu, ↓reduceDIte]
                          split
                          · rename_i _ ho'; rw [ho2] at ho'; cases ho'
                          · rfl
                        have hmv := coverDSA_isMove_two hedges_wf hC_vc hno1 hc2
                        rw [DSA.mem_acceptsFrom_of_isMove rfl hmv]
                        have hih := ih rest'.length (by simp at hlen; omega) rest' .sink rfl
                        rw [hih, DFA.mem_acceptsFrom, DFA.mem_acceptsFrom, DFA.evalFrom_cons]
                        dsimp only [coverStateMap]
                        rw [ha_eq, gStep_v_symE_eq_edgeOther hedges_wf v eIdx,
                          ho, DFA.evalFrom_cons, hb_eq,
                          gStep_v_symE_eq_edgeOther hedges_wf u eIdx2, ho2]
                    · have hno2 : coverStep2 hedges_wf hC_vc (.vtx ⟨v, hvC⟩) a b = none := by
                        dsimp only [coverStep2]
                        simp only [show n ≤ a.val by omega, ↓reduceDIte, ha2]
                        have he1 : (⟨a.val - n, by omega⟩ : Fin edges.length) = eIdx := rfl
                        rw [he1, ho]; simp [hu, hb2]
                      by_cases hb3 : b.val = n + edges.length
                      · have hc1b : coverStep1 hedges_wf C (.vtx ⟨v, hvC⟩) b = some .acc := by
                          simp [coverStep1, hb3]
                        have hmv := coverDSA_isMove_skip_one hedges_wf hC_vc hno1 hno2 hc1b
                        rw [DSA.mem_acceptsFrom_of_isMove rfl hmv]
                        have hih := ih rest'.length (by simp at hlen; omega) rest' .acc rfl
                        rw [hih, DFA.mem_acceptsFrom, DFA.mem_acceptsFrom, DFA.evalFrom_cons]
                        dsimp only [coverStateMap]
                        rw [ha_eq, gStep_v_symE_eq_edgeOther hedges_wf v eIdx,
                          ho, DFA.evalFrom_cons,
                          show b = gSymDollar n edges kPrime from
                            Fin.ext (hb3.trans (gSymDollar_val n edges kPrime).symm),
                          gStep_v_symDollar hedges_wf u]
                      · have hc1b : coverStep1 hedges_wf C (.vtx ⟨v, hvC⟩) b = some .sink := by
                          simp [coverStep1, hb1, hb2, hb3]
                        have hmv := coverDSA_isMove_skip_one hedges_wf hC_vc hno1 hno2 hc1b
                        rw [DSA.mem_acceptsFrom_of_isMove rfl hmv]
                        have hih := ih rest'.length (by simp at hlen; omega) rest' .sink rfl
                        have hblt : b.val < n + edges.length + 1 + gadgetTheta n edges.length := by
                          rw [← gadgetDFAInstance_numAlpha n edges kPrime]; exact b.isLt
                        let dIdx : Fin (gadgetTheta n edges.length) :=
                          ⟨b.val - (n + edges.length + 1), by omega⟩
                        have hb_eq : b = gSymD n edges kPrime dIdx := by
                          apply Fin.ext; rw [gSymD_val]; dsimp only [dIdx]; omega
                        rw [hih, DFA.mem_acceptsFrom, DFA.mem_acceptsFrom, DFA.evalFrom_cons]
                        dsimp only [coverStateMap]
                        rw [ha_eq, gStep_v_symE_eq_edgeOther hedges_wf v eIdx,
                          ho, DFA.evalFrom_cons, hb_eq, gStep_v_symD hedges_wf u dIdx]
          · by_cases ha3 : a.val = n + edges.length
            · have hc1 : coverStep1 hedges_wf C (.vtx ⟨v, hvC⟩) a = some .acc := by
                simp [coverStep1, ha3]
              have hmv := coverDSA_isMove_one hedges_wf hC_vc hc1
              change [a] ++ rest ∈ _ ↔ _
              rw [DSA.mem_acceptsFrom_of_isMove rfl hmv]
              have hih := ih rest.length (by simp at hlen; omega) rest .acc rfl
              rw [hih, DFA.mem_acceptsFrom, DFA.mem_acceptsFrom, DFA.evalFrom_cons]
              dsimp only [coverStateMap]
              rw [show a = gSymDollar n edges kPrime from
                  Fin.ext (ha3.trans (gSymDollar_val n edges kPrime).symm),
                gStep_v_symDollar hedges_wf v]
            · have hc1 : coverStep1 hedges_wf C (.vtx ⟨v, hvC⟩) a = some .sink := by
                simp [coverStep1, ha1, ha2, ha3]
              have hmv := coverDSA_isMove_one hedges_wf hC_vc hc1
              change [a] ++ rest ∈ _ ↔ _
              rw [DSA.mem_acceptsFrom_of_isMove rfl hmv]
              have hih := ih rest.length (by simp at hlen; omega) rest .sink rfl
              have halt : a.val < n + edges.length + 1 + gadgetTheta n edges.length := by
                rw [← gadgetDFAInstance_numAlpha n edges kPrime]; exact a.isLt
              let dIdx : Fin (gadgetTheta n edges.length) :=
                ⟨a.val - (n + edges.length + 1), by omega⟩
              have ha_eq : a = gSymD n edges kPrime dIdx := by
                apply Fin.ext; rw [gSymD_val]; dsimp only [dIdx]; omega
              rw [hih, DFA.mem_acceptsFrom, DFA.mem_acceptsFrom, DFA.evalFrom_cons]
              dsimp only [coverStateMap]
              rw [ha_eq, gStep_v_symD hedges_wf v dIdx]

/-- Total size bound on `coverDSA`: at most `(|C| + 1) * 2θ + (2θ - 1)`. -/
private theorem coverDSA_totalSize_le {n : ℕ} {edges : List (ℕ × ℕ)} {kPrime : ℕ}
    (hedges_wf : ∀ e ∈ edges, e.1 < e.2 ∧ e.2 < n)
    {C : Finset (Fin n)}
    (hC_vc : ∀ e ∈ edges, (∃ u ∈ C, u.val = e.1) ∨ (∃ v ∈ C, v.val = e.2))
    (hC_card : C.card ≤ kPrime) :
    (coverDSA (kPrime := kPrime) hedges_wf hC_vc).totalSize ≤
      (gadgetDFAInstance n edges kPrime).k := by
  let A := coverDSA (kPrime := kPrime) hedges_wf hC_vc
  let m := edges.length
  let theta := gadgetTheta n m
  let α := Fin (gadgetDFAInstance n edges kPrime).numAlpha
  let isDTrans : Transition α (GadgetQ C) → Bool := fun t =>
    match t.label with
    | [a] => decide (n + m + 1 ≤ a.val)
    | _ => false
  let trD := A.transitions.filter fun t => isDTrans t = true
  let trNonD := A.transitions.filter fun t => isDTrans t = false
  have hpart : A.transitions = trD ∪ trNonD := by
    ext t; simp only [trD, trNonD, Finset.mem_union, Finset.mem_filter]
    cases isDTrans t <;> simp
  have hdisj : Disjoint trD trNonD :=
    Finset.disjoint_filter.2 fun _ _ h1 h2 => by rw [h1] at h2; cases h2
  have hcard_split : A.transitions.card = trD.card + trNonD.card := by
    rw [hpart, Finset.card_union_of_disjoint hdisj]
  have hsum_split : ∑ t ∈ A.transitions, t.label.length =
      (∑ t ∈ trD, t.label.length) + ∑ t ∈ trNonD, t.label.length := by
    rw [hpart, Finset.sum_union hdisj]
  have hD_len1 : ∀ t ∈ trD, t.label.length = 1 := by
    intro t ht
    have hD := (Finset.mem_filter.1 ht).2
    dsimp only [isDTrans] at hD
    cases hl : t.label with
    | nil => rw [hl] at hD; cases hD
    | cons a rest =>
      cases rest with
      | nil => rfl
      | cons _ _ => rw [hl] at hD; cases hD
  have hD_card : trD.card ≤ (C.card + 1) * theta := by
    let proj : Transition α (GadgetQ C) → Option { v : Fin n // v ∈ C } × Fin theta := fun t =>
      let qKey := match t.src with | .vtx v => some v | _ => none
      let dKey : Fin theta :=
        match t.label with
        | [a] =>
          if h : n + m + 1 ≤ a.val then
            ⟨a.val - (n + m + 1), by
              have hlt := a.isLt
              have hnumA := gadgetDFAInstance_numAlpha n edges kPrime
              have hteq : gadgetTheta n edges.length = theta := rfl
              omega⟩
          else ⟨0, gadgetTheta_pos n m⟩
        | _ => ⟨0, gadgetTheta_pos n m⟩
      (qKey, dKey)
    have hinj : Set.InjOn proj (trD : Set _) := by
      intro t₁ ht₁ t₂ ht₂ heq
      rw [Finset.mem_coe, Finset.mem_filter] at ht₁ ht₂
      have hsrc1 : t₁.src = .init ∨ ∃ v, t₁.src = .vtx v := by
        rcases (mem_transitions_coverDSA hedges_wf hC_vc t₁).1 ht₁.1 with
          ⟨a, _, hc⟩ | ⟨a, b, _, hc⟩
        · cases h : t₁.src with
          | init => exact Or.inl rfl
          | acc => simp [coverStep1, h] at hc
          | sink => simp [coverStep1, h] at hc
          | vtx v => exact Or.inr ⟨v, rfl⟩
        · cases h : t₁.src with
          | init => exact Or.inl rfl
          | acc => simp [coverStep2, h] at hc
          | sink => simp [coverStep2, h] at hc
          | vtx v => exact Or.inr ⟨v, rfl⟩
      have hsrc2 : t₂.src = .init ∨ ∃ v, t₂.src = .vtx v := by
        rcases (mem_transitions_coverDSA hedges_wf hC_vc t₂).1 ht₂.1 with
          ⟨a, _, hc⟩ | ⟨a, b, _, hc⟩
        · cases h : t₂.src with
          | init => exact Or.inl rfl
          | acc => simp [coverStep1, h] at hc
          | sink => simp [coverStep1, h] at hc
          | vtx v => exact Or.inr ⟨v, rfl⟩
        · cases h : t₂.src with
          | init => exact Or.inl rfl
          | acc => simp [coverStep2, h] at hc
          | sink => simp [coverStep2, h] at hc
          | vtx v => exact Or.inr ⟨v, rfl⟩
      have hsrc_eq : t₁.src = t₂.src := by
        have hq := congrArg Prod.fst heq
        rcases hsrc1 with h1 | ⟨v₁, h1⟩ <;> rcases hsrc2 with h2 | ⟨v₂, h2⟩
        · exact h1.trans h2.symm
        · simp [proj, h1, h2] at hq
        · simp [proj, h1, h2] at hq
        · simp only [proj, h1, h2, Option.some.injEq] at hq; rw [h1, h2, hq]
      have hlbl_eq : t₁.label = t₂.label := by
        have hD1 := ht₁.2; have hD2 := ht₂.2
        dsimp only [isDTrans] at hD1 hD2
        cases hl1 : t₁.label with
        | nil => rw [hl1] at hD1; cases hD1
        | cons a₁ r₁ =>
          cases r₁ with
          | cons _ _ => rw [hl1] at hD1; cases hD1
          | nil =>
            cases hl2 : t₂.label with
            | nil => rw [hl2] at hD2; cases hD2
            | cons a₂ r₂ =>
              cases r₂ with
              | cons _ _ => rw [hl2] at hD2; cases hD2
              | nil =>
                rw [hl1] at hD1; rw [hl2] at hD2
                have ha1 : n + m + 1 ≤ a₁.val := of_decide_eq_true hD1
                have ha2 : n + m + 1 ≤ a₂.val := of_decide_eq_true hD2
                have hd := congrArg (fun x => (Prod.snd x).val) heq
                simp only [proj, hl1, hl2, ha1, ha2, ↓reduceDIte] at hd
                exact congrArg (fun x => [x]) (Fin.ext (by omega))
      exact Transition.ext hsrc_eq hlbl_eq
        (A.deterministic t₁ ht₁.1 t₂ ht₂.1 hsrc_eq hlbl_eq)
    have hcard := Finset.card_le_card_of_injOn proj (fun _ _ => Finset.mem_univ _) hinj
    simpa only [Finset.card_univ, Fintype.card_prod, Fintype.card_option, Fintype.card_coe,
      Fintype.card_fin] using hcard
  have hD_sum : ∑ t ∈ trD, t.label.length = trD.card := by
    rw [Finset.sum_congr rfl hD_len1, Finset.sum_const, smul_eq_mul, mul_one]
  have hNonD_len : ∀ t ∈ trNonD, t.label.length ≤ 2 := by
    intro t ht
    rcases (mem_transitions_coverDSA hedges_wf hC_vc t).1 (Finset.mem_filter.1 ht).1 with
      ⟨a, hl, _⟩ | ⟨a, b, hl, _⟩ <;> simp [hl]
  have hNonD_sum : ∑ t ∈ trNonD, t.label.length ≤ 2 * trNonD.card := by
    calc ∑ t ∈ trNonD, t.label.length ≤ ∑ _ ∈ trNonD, 2 := Finset.sum_le_sum hNonD_len
      _ = 2 * trNonD.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  let trI1 := trNonD.filter fun t => decide (t.src = .init ∧ t.label.length = 1)
  let trI2 := trNonD.filter fun t => decide (t.src = .init ∧ t.label.length = 2)
  let trV1 := trNonD.filter fun t => decide (t.src ≠ .init ∧ t.label.length = 1)
  let trV2 := trNonD.filter fun t => decide (t.src ≠ .init ∧ t.label.length = 2)
  have hNonD_sub : trNonD ⊆ trI1 ∪ trI2 ∪ trV1 ∪ trV2 := by
    intro t ht
    simp only [trI1, trI2, trV1, trV2, Finset.mem_union, Finset.mem_filter, decide_eq_true_eq]
    rcases (mem_transitions_coverDSA hedges_wf hC_vc t).1 (Finset.mem_filter.1 ht).1 with
      ⟨_, hl, _⟩ | ⟨_, _, hl, _⟩
    · by_cases h : t.src = .init
      · left; left; left; exact ⟨ht, h, by simp [hl]⟩
      · left; right; exact ⟨ht, h, by simp [hl]⟩
    · by_cases h : t.src = .init
      · left; left; right; exact ⟨ht, h, by simp [hl]⟩
      · right; exact ⟨ht, h, by simp [hl]⟩
  have hI1_card : trI1.card ≤ n + m + 1 := by
    let f : Transition α (GadgetQ C) → Fin (n + m + 1) := fun t =>
      match t.label with
      | [a] => if h : a.val < n + m + 1 then ⟨a.val, h⟩ else ⟨0, by omega⟩
      | _ => ⟨0, by omega⟩
    have hinj : Set.InjOn f (trI1 : Set _) := by
      intro t₁ ht₁ t₂ ht₂ heq
      rw [Finset.mem_coe, Finset.mem_filter, decide_eq_true_eq] at ht₁ ht₂
      have ht₁' := Finset.mem_filter.1 ht₁.1
      have ht₂' := Finset.mem_filter.1 ht₂.1
      have hsrc : t₁.src = t₂.src := ht₁.2.1.trans ht₂.2.1.symm
      cases hl1 : t₁.label with
      | nil => simp [hl1] at ht₁
      | cons a₁ r₁ =>
        cases r₁ with
        | cons _ _ => simp [hl1] at ht₁
        | nil =>
          cases hl2 : t₂.label with
          | nil => simp [hl2] at ht₂
          | cons a₂ r₂ =>
            cases r₂ with
            | cons _ _ => simp [hl2] at ht₂
            | nil =>
              have hD1 := ht₁'.2; have hD2 := ht₂'.2
              dsimp only [isDTrans] at hD1 hD2; rw [hl1] at hD1; rw [hl2] at hD2
              have ha1 : a₁.val < n + m + 1 := by
                have := decide_eq_false_iff_not.1 hD1; omega
              have ha2 : a₂.val < n + m + 1 := by
                have := decide_eq_false_iff_not.1 hD2; omega
              have hval := congrArg Fin.val heq
              simp only [f, hl1, hl2, ha1, ha2, ↓reduceDIte] at hval
              have hlbl : t₁.label = t₂.label := by
                rw [hl1, hl2]; exact congrArg (fun x => [x]) (Fin.ext hval)
              exact Transition.ext hsrc hlbl (A.deterministic t₁ ht₁'.1 t₂ ht₂'.1 hsrc hlbl)
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
  have hI2_card : trI2.card ≤ n * (n + m + 1) := by
    by_cases hn0 : n = 0
    · have hemp : trI2 = ∅ := by
        ext t; simp only [trI2, Finset.mem_filter, decide_eq_true_eq, Finset.notMem_empty,
          iff_false, not_and]
        intro ht hsrc hlen2
        rcases (mem_transitions_coverDSA hedges_wf hC_vc t).1 (Finset.mem_filter.1 ht).1 with
          ⟨_, hl, _⟩ | ⟨a, b, hl, hc⟩
        · simp [hl] at hlen2
        · rw [hsrc] at hc; simp [coverStep2, hn0] at hc
      rw [hemp]; simp
    · have hn_pos : 0 < n := by omega
      let g : Transition α (GadgetQ C) → Fin n × Fin (n + m + 1) := fun t =>
        match t.label with
        | [a, b] =>
          if h : a.val < n ∧ b.val < n + m + 1 then (⟨a.val, h.1⟩, ⟨b.val, h.2⟩)
          else (⟨0, hn_pos⟩, ⟨0, by omega⟩)
        | _ => (⟨0, hn_pos⟩, ⟨0, by omega⟩)
      have hinj : Set.InjOn g (trI2 : Set _) := by
        intro t₁ ht₁ t₂ ht₂ heq
        rw [Finset.mem_coe, Finset.mem_filter, decide_eq_true_eq] at ht₁ ht₂
        have ht₁' := Finset.mem_filter.1 ht₁.1; have ht₂' := Finset.mem_filter.1 ht₂.1
        have hsrc : t₁.src = t₂.src := ht₁.2.1.trans ht₂.2.1.symm
        rcases (mem_transitions_coverDSA hedges_wf hC_vc t₁).1 ht₁'.1 with
          ⟨_, hl1, _⟩ | ⟨a₁, b₁, hl1, hc1⟩
        · simp [hl1] at ht₁
        rcases (mem_transitions_coverDSA hedges_wf hC_vc t₂).1 ht₂'.1 with
          ⟨_, hl2, _⟩ | ⟨a₂, b₂, hl2, hc2⟩
        · simp [hl2] at ht₂
        have hbnd : ∀ a b dst, coverStep2 (kPrime := kPrime) hedges_wf hC_vc .init a b = some dst →
            a.val < n ∧ b.val < n + m + 1 := by
          intro a b dst hc
          dsimp only [coverStep2] at hc
          split_ifs at hc with h1 h2 h3 h4 h5
          all_goals try cases hc
          · exact ⟨h1, by omega⟩
          · exact ⟨h1, by omega⟩
          · exact ⟨h1, by omega⟩
        have h1 := hbnd a₁ b₁ t₁.dst (ht₁.2.1 ▸ hc1)
        have h2 := hbnd a₂ b₂ t₂.dst (ht₂.2.1 ▸ hc2)
        have h1v := congrArg (fun p => p.1.val) heq
        have h2v := congrArg (fun p => p.2.val) heq
        simp only [g, hl1, hl2, h1, h2, and_self, ↓reduceDIte] at h1v h2v
        have hlbl : t₁.label = t₂.label := by
          rw [hl1, hl2]; exact congrArg₂ (fun x y => [x, y]) (Fin.ext h1v) (Fin.ext h2v)
        exact Transition.ext hsrc hlbl (A.deterministic t₁ ht₁'.1 t₂ ht₂'.1 hsrc hlbl)
      simpa only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] using
        Finset.card_le_card_of_injOn g (fun _ _ => Finset.mem_univ _) hinj
  have hV1_card : trV1.card ≤ n * (n + m + 1) := by
    by_cases hn0 : n = 0
    · have hemp : trV1 = ∅ := by
        ext t; simp only [trV1, Finset.mem_filter, decide_eq_true_eq, Finset.notMem_empty,
          iff_false, not_and]
        intro ht hne _
        rcases (mem_transitions_coverDSA hedges_wf hC_vc t).1 (Finset.mem_filter.1 ht).1 with
          ⟨_, _, hc⟩ | ⟨_, _, _, hc⟩
        · cases h : t.src with
          | init => exact hne h
          | acc => simp [coverStep1, h] at hc
          | sink => simp [coverStep1, h] at hc
          | vtx v => exact absurd v.1.isLt (by omega)
        · cases h : t.src with
          | init => exact hne h
          | acc => simp [coverStep2, h] at hc
          | sink => simp [coverStep2, h] at hc
          | vtx v => exact absurd v.1.isLt (by omega)
      rw [hemp]; simp
    · have hn_pos : 0 < n := by omega
      let g : Transition α (GadgetQ C) → Fin n × Fin (n + m + 1) := fun t =>
        let v := match t.src with | .vtx u => u.1 | _ => ⟨0, hn_pos⟩
        let a := match t.label with
          | [x] => if h : x.val < n + m + 1 then ⟨x.val, h⟩ else ⟨0, by omega⟩
          | _ => ⟨0, by omega⟩
        (v, a)
      have hinj : Set.InjOn g (trV1 : Set _) := by
        intro t₁ ht₁ t₂ ht₂ heq
        rw [Finset.mem_coe, Finset.mem_filter, decide_eq_true_eq] at ht₁ ht₂
        have ht₁' := Finset.mem_filter.1 ht₁.1; have ht₂' := Finset.mem_filter.1 ht₂.1
        rcases (mem_transitions_coverDSA hedges_wf hC_vc t₁).1 ht₁'.1 with
          ⟨a₁, hl1, hc1⟩ | ⟨_, _, hl1, _⟩
        · rcases (mem_transitions_coverDSA hedges_wf hC_vc t₂).1 ht₂'.1 with
            ⟨a₂, hl2, hc2⟩ | ⟨_, _, hl2, _⟩
          · have hsrc1 : ∃ v₁, t₁.src = .vtx v₁ := by
              cases h : t₁.src with
              | init => exact absurd h ht₁.2.1
              | acc => simp [coverStep1, h] at hc1
              | sink => simp [coverStep1, h] at hc1
              | vtx v₁ => exact ⟨v₁, rfl⟩
            have hsrc2 : ∃ v₂, t₂.src = .vtx v₂ := by
              cases h : t₂.src with
              | init => exact absurd h ht₂.2.1
              | acc => simp [coverStep1, h] at hc2
              | sink => simp [coverStep1, h] at hc2
              | vtx v₂ => exact ⟨v₂, rfl⟩
            obtain ⟨v₁, hv₁⟩ := hsrc1; obtain ⟨v₂, hv₂⟩ := hsrc2
            have hD1 := ht₁'.2; have hD2 := ht₂'.2
            dsimp only [isDTrans] at hD1 hD2; rw [hl1] at hD1; rw [hl2] at hD2
            have ha1 : a₁.val < n + m + 1 := by have := decide_eq_false_iff_not.1 hD1; omega
            have ha2 : a₂.val < n + m + 1 := by have := decide_eq_false_iff_not.1 hD2; omega
            have h1v := congrArg Prod.fst heq
            have h2v := congrArg (fun p => p.2.val) heq
            simp only [g, hv₁, hv₂, hl1, hl2, ha1, ha2, ↓reduceDIte] at h1v h2v
            have hsrc : t₁.src = t₂.src := by
              rw [hv₁, hv₂]; exact congrArg GadgetQ.vtx (Subtype.ext h1v)
            have hlbl : t₁.label = t₂.label := by
              rw [hl1, hl2]; exact congrArg (fun x => [x]) (Fin.ext h2v)
            exact Transition.ext hsrc hlbl (A.deterministic t₁ ht₁'.1 t₂ ht₂'.1 hsrc hlbl)
          · simp [hl2] at ht₂
        · simp [hl1] at ht₁
      simpa only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] using
        Finset.card_le_card_of_injOn g (fun _ _ => Finset.mem_univ _) hinj
  have hV2_card : trV2.card ≤ n * (m * m) := by
    have hbnd_v2 : ∀ v a b dst,
        coverStep2 (kPrime := kPrime) hedges_wf hC_vc (.vtx v) a b = some dst →
        n ≤ a.val ∧ a.val < n + m ∧ n ≤ b.val ∧ b.val < n + m := by
      intro v a b dst hc
      dsimp only [coverStep2] at hc
      by_cases h1 : n ≤ a.val
      · simp only [h1, ↓reduceDIte] at hc
        by_cases h2 : a.val < n + m
        · simp only [show a.val < n + edges.length from h2, ↓reduceDIte] at hc
          cases ho : edgeOtherFin hedges_wf ⟨a.val - n, by omega⟩ v.1 with
          | none => rw [ho] at hc; cases hc
          | some u =>
            rw [ho] at hc; dsimp only at hc
            by_cases h3 : u ∈ C
            · simp only [h3, ↓reduceDIte] at hc; cases hc
            · simp only [h3, ↓reduceDIte] at hc
              by_cases h4 : n ≤ b.val
              · simp only [h4, ↓reduceDIte] at hc
                by_cases h5 : b.val < n + m
                · exact ⟨h1, h2, h4, h5⟩
                · simp only [show ¬ (b.val < n + edges.length) from h5, ↓reduceDIte] at hc
                  cases hc
              · simp only [h4, ↓reduceDIte] at hc; cases hc
        · simp only [show ¬ (a.val < n + edges.length) from h2, ↓reduceDIte] at hc; cases hc
      · simp only [h1, ↓reduceDIte] at hc; cases hc
    by_cases hnm : n = 0 ∨ m = 0
    · have hemp : trV2 = ∅ := by
        ext t; simp only [trV2, Finset.mem_filter, decide_eq_true_eq, Finset.notMem_empty,
          iff_false, not_and]
        intro ht hne hlen2
        rcases (mem_transitions_coverDSA hedges_wf hC_vc t).1 (Finset.mem_filter.1 ht).1 with
          ⟨_, hl, _⟩ | ⟨a, b, _, hc⟩
        · simp [hl] at hlen2
        · cases h : t.src with
          | init => exact hne h
          | acc => simp [coverStep2, h] at hc
          | sink => simp [coverStep2, h] at hc
          | vtx v =>
            have hb := hbnd_v2 v a b t.dst (h ▸ hc)
            rcases hnm with hn0 | hm0
            · exact absurd v.1.isLt (by omega)
            · omega
      rw [hemp]; simp
    · have hn_pos : 0 < n := by omega
      have hm_pos : 0 < m := by omega
      let g : Transition α (GadgetQ C) → Fin n × (Fin m × Fin m) := fun t =>
        let v := match t.src with | .vtx u => u.1 | _ => ⟨0, hn_pos⟩
        let ab : Fin m × Fin m :=
          match t.label with
          | [a, b] =>
            if h : n ≤ a.val ∧ a.val < n + m ∧ n ≤ b.val ∧ b.val < n + m then
              (⟨a.val - n, by omega⟩, ⟨b.val - n, by omega⟩)
            else (⟨0, hm_pos⟩, ⟨0, hm_pos⟩)
          | _ => (⟨0, hm_pos⟩, ⟨0, hm_pos⟩)
        (v, ab)
      have hinj : Set.InjOn g (trV2 : Set _) := by
        intro t₁ ht₁ t₂ ht₂ heq
        rw [Finset.mem_coe, Finset.mem_filter, decide_eq_true_eq] at ht₁ ht₂
        have ht₁' := Finset.mem_filter.1 ht₁.1; have ht₂' := Finset.mem_filter.1 ht₂.1
        rcases (mem_transitions_coverDSA hedges_wf hC_vc t₁).1 ht₁'.1 with
          ⟨_, hl1, _⟩ | ⟨a₁, b₁, hl1, hc1⟩
        · simp [hl1] at ht₁
        rcases (mem_transitions_coverDSA hedges_wf hC_vc t₂).1 ht₂'.1 with
          ⟨_, hl2, _⟩ | ⟨a₂, b₂, hl2, hc2⟩
        · simp [hl2] at ht₂
        have hsrc1 : ∃ v₁, t₁.src = .vtx v₁ := by
          cases h : t₁.src with
          | init => exact absurd h ht₁.2.1
          | acc => simp [coverStep2, h] at hc1
          | sink => simp [coverStep2, h] at hc1
          | vtx v₁ => exact ⟨v₁, rfl⟩
        have hsrc2 : ∃ v₂, t₂.src = .vtx v₂ := by
          cases h : t₂.src with
          | init => exact absurd h ht₂.2.1
          | acc => simp [coverStep2, h] at hc2
          | sink => simp [coverStep2, h] at hc2
          | vtx v₂ => exact ⟨v₂, rfl⟩
        obtain ⟨v₁, hv₁⟩ := hsrc1; obtain ⟨v₂, hv₂⟩ := hsrc2
        have h1 := hbnd_v2 v₁ a₁ b₁ t₁.dst (hv₁ ▸ hc1)
        have h2 := hbnd_v2 v₂ a₂ b₂ t₂.dst (hv₂ ▸ hc2)
        have h1v := congrArg Prod.fst heq
        have h2a := congrArg (fun p => p.2.1.val) heq
        have h2b := congrArg (fun p => p.2.2.val) heq
        simp only [g, hv₁, hv₂, hl1, hl2, h1, h2, and_self, ↓reduceDIte] at h1v h2a h2b
        have hsrc : t₁.src = t₂.src := by
          rw [hv₁, hv₂]; exact congrArg GadgetQ.vtx (Subtype.ext h1v)
        have hlbl : t₁.label = t₂.label := by
          rw [hl1, hl2]
          exact congrArg₂ (fun x y => [x, y]) (Fin.ext (by omega)) (Fin.ext (by omega))
        exact Transition.ext hsrc hlbl (A.deterministic t₁ ht₁'.1 t₂ ht₂'.1 hsrc hlbl)
      simpa only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] using
        Finset.card_le_card_of_injOn g (fun _ _ => Finset.mem_univ _) hinj
  have hNonD_card : trNonD.card ≤ (n + 1) * (n + m + 1) + n * (n + m + 1 + m * m) := by
    have hsub := Finset.card_le_card hNonD_sub
    have hu1 := Finset.card_union_le (trI1 ∪ trI2 ∪ trV1) trV2
    have hu2 := Finset.card_union_le (trI1 ∪ trI2) trV1
    have hu3 := Finset.card_union_le trI1 trI2
    have hmul : (n + 1) * (n + m + 1) + n * (n + m + 1 + m * m) =
        (n + m + 1) + n * (n + m + 1) + n * (n + m + 1) + n * (m * m) := by ring
    omega
  have hC_le_n : C.card ≤ n := by
    simpa only [Fintype.card_fin] using Finset.card_le_univ C
  rw [DSA.totalSize_eq, card_gadgetQ C, hcard_split, hsum_split, hD_sum, gadgetDFAInstance_k]
  change C.card + 3 + (trD.card + trNonD.card) +
      (trD.card + ∑ t ∈ trNonD, t.label.length) ≤
    (kPrime + 1) * (2 * theta) + (2 * theta - 1)
  have hD_mul : 2 * ((C.card + 1) * theta) ≤ (kPrime + 1) * (2 * theta) := by
    have h1 : (C.card + 1) * (2 * theta) ≤ (kPrime + 1) * (2 * theta) :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : 2 * ((C.card + 1) * theta) = (C.card + 1) * (2 * theta) := by ring
    omega
  have htheta_def : theta =
      (n + 3) + 3 * ((n + 1) * (n + m + 1) + n * (n + m + 1 + m * m)) + 1 := gadgetTheta_eq n m
  omega

/-- **Forward soundness of the Vertex-Cover reduction**: any vertex cover `C` of size `≤ kPrime`
yields a DSA language equivalent to `M_G` of total size `≤ (kPrime + 1) * 2θ + (2θ - 1)`. -/
public theorem gadgetDFAInstance_forward {n : ℕ} {edges : List (ℕ × ℕ)} {kPrime : ℕ}
    (hedges_wf : ∀ e ∈ edges, e.1 < e.2 ∧ e.2 < n)
    {C : Finset (Fin n)}
    (hC_vc : ∀ e ∈ edges, (∃ u ∈ C, u.val = e.1) ∨ (∃ v ∈ C, v.val = e.2))
    (hC_card : C.card ≤ kPrime) :
    gadgetDFAInstance n edges kPrime ∈ DSAMinimization := by
  rw [mem_DSAMinimization_iff]
  refine ⟨GadgetQ C, inferInstance, coverDSA (kPrime := kPrime) hedges_wf hC_vc, ?_,
    coverDSA_totalSize_le hedges_wf hC_vc hC_card⟩
  ext w
  rw [DSA.language_eq_acceptsFrom_init]
  change w ∈ (coverDSA (kPrime := kPrime) hedges_wf hC_vc).AcceptsFrom .init ↔ _
  rw [coverDSA_acceptsFrom hedges_wf hC_vc w .init, coverStateMap, ← gStart_eq]; rfl

/-- **Full gadget equivalence (`gadgetDFAInstance_mem_iff`)**: for any well-formed graph on
`n ≥ 3` vertices with a universal apex `n - 3` and two leaves `n - 2, n - 1`,
`gadgetDFAInstance n edges kPrime ∈ DSAMinimization` iff `(Fin n, edges)` has a vertex cover of
size `≤ kPrime`. -/
public theorem gadgetDFAInstance_mem_iff {n : ℕ} {edges : List (ℕ × ℕ)} {kPrime : ℕ}
    (hn : 3 ≤ n)
    (hedges_wf : ∀ e ∈ edges, e.1 < e.2 ∧ e.2 < n)
    (hedges_star : (∀ i < n - 3, (i, n - 3) ∈ edges) ∧
      (n - 3, n - 2) ∈ edges ∧ (n - 3, n - 1) ∈ edges) :
    gadgetDFAInstance n edges kPrime ∈ DSAMinimization ↔
      ∃ C : Finset (Fin n),
        (∀ e ∈ edges, (∃ u ∈ C, u.val = e.1) ∨ (∃ v ∈ C, v.val = e.2)) ∧
        C.card ≤ kPrime :=
  ⟨gadgetDFAInstance_reverse hn hedges_wf hedges_star,
    fun ⟨_, hC_vc, hC_card⟩ => gadgetDFAInstance_forward hedges_wf hC_vc hC_card⟩

end Papers.arxiv_2505_09353
